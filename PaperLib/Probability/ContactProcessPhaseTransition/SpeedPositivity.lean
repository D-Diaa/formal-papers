module

public import PaperLib.Probability.ContactProcessPhaseTransition.HybridEdge
public import PaperLib.Probability.ContactProcessPhaseTransition.PhaseTransition
public import PaperLib.Probability.ContactProcessPhaseTransition.SubcriticalExtinction

/-!
# Strict Positivity of the Supercritical Edge Speed

This module proves that the asymptotic half-line right-edge speed
`ProbabilityTheory.edgeSpeed rate` is strictly positive for every supercritical infection rate
`contactCritRate intLineGraph 0 < ENNReal.ofReal rate`.

The proof decomposes `rate = rate₁ + δ` with `λ_c < rate₁` and `δ > 0`, couples the
rate-`rate₁` and rate-`rate` processes via `ProbabilityTheory.superposeSample`, interpolates
across integer epochs `0 ≤ k ≤ n` via `ProbabilityTheory.hybridRightEdge`, and applies an
deterministic monotonicity lemma (`max b c - b ≤ max a c - a` for `a ≤ b`) on the single-step
jump event `stepJumpEvent` to obtain the uniform lower bound
`Real.exp (-2 - rate₁) * (1 - Real.exp (-δ)) ≤ edgeSpeed (rate₁ + δ)`.

## Main declarations
* `ProbabilityTheory.edgeSpeed_ge_of_add`,
  `ProbabilityTheory.edgeSpeed_pos_of_contactCritRate_lt`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Step-jump decoupling and strict positivity of `edgeSpeed` -/

section StepJumpBound

private theorem superposeSample_inl {V : Type*} (rate₁ δ : ℝ)
    (ω₁ ω₂ : ContactGraphicalSample V) (u : V) :
    superposeSample rate₁ δ ω₁ ω₂ (.inl u) = ω₁ (.inl u) := rfl

private def stepJumpGood (rate₁ δ : ℝ) (z : ℤ)
    (q : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) : Prop :=
  (∀ m : ℕ, streamArrival 1 m (q.1 (.inl z)) ∉ Set.Ioc (0 : ℝ) 1) ∧
  (∀ m : ℕ, streamArrival 1 m (q.1 (.inl (z + 1))) ∉ Set.Ioc (0 : ℝ) 1) ∧
  (∀ m : ℕ, streamArrival rate₁ m (q.1 (.inr (z, z + 1))) ∉ Set.Ioc (0 : ℝ) 1) ∧
  (∃ m : ℕ, streamArrival δ m (q.2 (.inr (z, z + 1))) ∈ Set.Ioc (0 : ℝ) 1)

private def stepJumpEvent (rate₁ δ : ℝ) (k : ℕ) :
    Set (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) :=
  {p | let z := halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2)
       (∀ m : ℕ, streamArrival 1 m (p.1 (.inl z)) ∉ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ∧
       (∀ m : ℕ,
         streamArrival 1 m (p.1 (.inl (z + 1))) ∉ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ∧
       (∀ m : ℕ,
         streamArrival rate₁ m (p.1 (.inr (z, z + 1))) ∉ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ∧
       (∃ m : ℕ,
         streamArrival δ m (p.2 (.inr (z, z + 1))) ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1))}

private theorem measurableSet_stepJumpGood_comp {α : Type*} [MeasurableSpace α]
    (rate₁ δ a b : ℝ) {zfn : α → ℤ} {g₁ g₂ : α → ContactGraphicalSample ℤ}
    (hz : Measurable zfn) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    MeasurableSet {q : α |
      (∀ m : ℕ, streamArrival 1 m (g₁ q (.inl (zfn q))) ∉ Set.Ioc a b) ∧
      (∀ m : ℕ, streamArrival 1 m (g₁ q (.inl (zfn q + 1))) ∉ Set.Ioc a b) ∧
      (∀ m : ℕ, streamArrival rate₁ m (g₁ q (.inr (zfn q, zfn q + 1))) ∉ Set.Ioc a b) ∧
      (∃ m : ℕ, streamArrival δ m (g₂ q (.inr (zfn q, zfn q + 1))) ∈ Set.Ioc a b)} := by
  have heq : {q : α |
      (∀ m : ℕ, streamArrival 1 m (g₁ q (.inl (zfn q))) ∉ Set.Ioc a b) ∧
      (∀ m : ℕ, streamArrival 1 m (g₁ q (.inl (zfn q + 1))) ∉ Set.Ioc a b) ∧
      (∀ m : ℕ, streamArrival rate₁ m (g₁ q (.inr (zfn q, zfn q + 1))) ∉ Set.Ioc a b) ∧
      (∃ m : ℕ, streamArrival δ m (g₂ q (.inr (zfn q, zfn q + 1))) ∈ Set.Ioc a b)} =
      ⋃ z : ℤ,
        (zfn ⁻¹' {z}) ∩
        (⋂ m : ℕ, ((fun q ↦ streamArrival 1 m (g₁ q (.inl z))) ⁻¹' Set.Ioc a b)ᶜ) ∩
        (⋂ m : ℕ,
          ((fun q ↦ streamArrival 1 m (g₁ q (.inl (z + 1)))) ⁻¹' Set.Ioc a b)ᶜ) ∩
        (⋂ m : ℕ, ((fun q ↦ streamArrival rate₁ m
          (g₁ q (.inr (z, z + 1)))) ⁻¹' Set.Ioc a b)ᶜ) ∩
        (⋃ m : ℕ,
          (fun q ↦ streamArrival δ m (g₂ q (.inr (z, z + 1)))) ⁻¹' Set.Ioc a b) := by
    ext q; simp [Set.mem_iUnion, Set.mem_iInter, and_assoc]
  rw [heq]
  refine MeasurableSet.iUnion fun z ↦ ?_
  have hm1 (m : ℕ) : Measurable fun q ↦ streamArrival 1 m (g₁ q (.inl z)) :=
    (measurable_streamArrival 1 m).comp ((measurable_pi_apply _).comp hg₁)
  have hm2 (m : ℕ) : Measurable fun q ↦ streamArrival 1 m (g₁ q (.inl (z + 1))) :=
    (measurable_streamArrival 1 m).comp ((measurable_pi_apply _).comp hg₁)
  have hm3 (m : ℕ) : Measurable fun q ↦ streamArrival rate₁ m (g₁ q (.inr (z, z + 1))) :=
    (measurable_streamArrival rate₁ m).comp ((measurable_pi_apply _).comp hg₁)
  have hm4 (m : ℕ) : Measurable fun q ↦ streamArrival δ m (g₂ q (.inr (z, z + 1))) :=
    (measurable_streamArrival δ m).comp ((measurable_pi_apply _).comp hg₂)
  exact ((((hz (measurableSet_singleton z)).inter
    (MeasurableSet.iInter fun m ↦ (measurableSet_Ioc.preimage (hm1 m)).compl)).inter
    (MeasurableSet.iInter fun m ↦ (measurableSet_Ioc.preimage (hm2 m)).compl)).inter
    (MeasurableSet.iInter fun m ↦ (measurableSet_Ioc.preimage (hm3 m)).compl)).inter
    (MeasurableSet.iUnion fun m ↦ measurableSet_Ioc.preimage (hm4 m))

private theorem measurableSet_stepJumpEvent (rate₁ δ : ℝ) (k : ℕ) :
    MeasurableSet (stepJumpEvent rate₁ δ k) :=
  measurableSet_stepJumpGood_comp rate₁ δ (k : ℝ) ((k : ℝ) + 1)
    ((measurable_halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0).comp
      (measurable_superposeSample rate₁ δ))
    measurable_fst measurable_snd

private theorem poissonStreamMeasure_noArrival_Ioc_zero_one {r : ℝ} (hr : 0 < r) :
    poissonStreamMeasure
        {w : ℕ → ℝ | ∀ m : ℕ, streamArrival r m w ∉ Set.Ioc (0 : ℝ) 1} =
      ENNReal.ofReal (Real.exp (-r)) := by
  have heq : {w : ℕ → ℝ | ∀ m : ℕ, streamArrival r m w ∉ Set.Ioc (0 : ℝ) 1} =
      {w : ℕ → ℝ | ¬ ∃ m : ℕ, streamArrival r m w ∈ Set.Ioc (0 : ℝ) 1} := by
    ext w; simp
  rw [heq, poissonStreamMeasure_noArrival_Ioc hr zero_le_one, mul_one]

private theorem measure_stepJumpGood_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁)
    (hδ : 0 < δ) (z : ℤ) :
    ((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ))
        {q | stepJumpGood rate₁ δ z q} =
      ENNReal.ofReal (Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))) := by
  let P := contactGraphicalMeasure ℤ
  let A1 : Set (ℕ → ℝ) := {w | ∀ m : ℕ, streamArrival 1 m w ∉ Set.Ioc (0 : ℝ) 1}
  let A2 : Set (ℕ → ℝ) := {w | ∀ m : ℕ, streamArrival rate₁ m w ∉ Set.Ioc (0 : ℝ) 1}
  let B : Set (ℕ → ℝ) := {w | ∃ m : ℕ, streamArrival δ m w ∈ Set.Ioc (0 : ℝ) 1}
  have hA1 : MeasurableSet A1 := by
    have heq : A1 = ⋂ m : ℕ, (streamArrival 1 m ⁻¹' Set.Ioc (0 : ℝ) 1)ᶜ := by
      ext w; simp [A1]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      (measurableSet_Ioc.preimage (measurable_streamArrival 1 m)).compl
  have hA2 : MeasurableSet A2 := by
    have heq : A2 = ⋂ m : ℕ, (streamArrival rate₁ m ⁻¹' Set.Ioc (0 : ℝ) 1)ᶜ := by
      ext w; simp [A2]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      (measurableSet_Ioc.preimage (measurable_streamArrival rate₁ m)).compl
  have hB : MeasurableSet B := by
    have heq : B = ⋃ m : ℕ, streamArrival δ m ⁻¹' Set.Ioc (0 : ℝ) 1 := by ext w; simp [B]
    rw [heq]
    exact MeasurableSet.iUnion fun m ↦ measurableSet_Ioc.preimage (measurable_streamArrival δ m)
  let S1 : Set (ContactGraphicalSample ℤ) :=
    {ω₁ | ω₁ (.inl z) ∈ A1 ∧ ω₁ (.inl (z + 1)) ∈ A1 ∧
      ω₁ (.inr (z, z + 1)) ∈ A2}
  let S2 : Set (ContactGraphicalSample ℤ) := {ω₂ | ω₂ (.inr (z, z + 1)) ∈ B}
  have hprod : {q | stepJumpGood rate₁ δ z q} = S1 ×ˢ S2 := by
    ext ⟨ω₁, ω₂⟩; simp [stepJumpGood, S1, S2, A1, A2, B, and_assoc]
  rw [hprod, Measure.prod_prod]
  let idx1 : ContactStreamIndex ℤ := .inl z
  let idx2 : ContactStreamIndex ℤ := .inl (z + 1)
  let idx3 : ContactStreamIndex ℤ := .inr (z, z + 1)
  let F : Finset (ContactStreamIndex ℤ) := {idx1, idx2, idx3}
  let E : ContactStreamIndex ℤ → Set (ℕ → ℝ) := fun i ↦ if i = idx3 then A2 else A1
  have hS1_eq : S1 = (F : Set (ContactStreamIndex ℤ)).pi E := by
    ext ω₁
    simp only [S1, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_singleton, E, idx1, idx2, idx3]
    constructor
    · rintro ⟨h1, h2, h3⟩ i (rfl | rfl | rfl)
      · simpa using h1
      · simpa using h2
      · simpa using h3
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using h (.inl z) (Or.inl rfl)
      · simpa using h (.inl (z + 1)) (Or.inr (Or.inl rfl))
      · simpa using h (.inr (z, z + 1)) (Or.inr (Or.inr rfl))
  have h12 : idx1 ≠ idx2 := fun h ↦ by have := Sum.inl.inj h; omega
  have h13 : idx1 ≠ idx3 := by simp [idx1, idx3]
  have h23 : idx2 ≠ idx3 := by simp [idx2, idx3]
  have hP1 : P S1 = ENNReal.ofReal (Real.exp (-2 - rate₁)) := by
    dsimp only [P]
    rw [hS1_eq, contactGraphicalMeasure_def,
      Measure.infinitePi_pi _ fun i _ ↦ by dsimp [E]; split_ifs <;> [exact hA2; exact hA1]]
    rw [show F = insert idx1 (insert idx2 {idx3}) from rfl,
      Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
      Finset.prod_singleton]
    simp only [E, h13, h23, ↓reduceIte]
    rw [poissonStreamMeasure_noArrival_Ioc_zero_one one_pos,
      poissonStreamMeasure_noArrival_Ioc_zero_one hr₁,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hP2 : P S2 = ENNReal.ofReal (1 - Real.exp (-δ)) := by
    have hpre : S2 = Function.eval (.inr (z, z + 1) : ContactStreamIndex ℤ) ⁻¹' B := rfl
    have hmp : MeasurePreserving (Function.eval (.inr (z, z + 1) : ContactStreamIndex ℤ))
        P poissonStreamMeasure :=
      ⟨measurable_pi_apply _, by
        dsimp only [P]
        rw [contactGraphicalMeasure_def]; exact Measure.infinitePi_map_eval _ _⟩
    rw [hpre, hmp.measure_preimage hB.nullMeasurableSet]
    have hcompl := prob_compl_eq_one_sub (μ := poissonStreamMeasure) hB
    have hBc : Bᶜ = {w | ∀ m : ℕ, streamArrival δ m w ∉ Set.Ioc (0 : ℝ) 1} := by
      ext w; simp [B]
    rw [hBc, poissonStreamMeasure_noArrival_Ioc_zero_one hδ] at hcompl
    have hsub := congrArg (1 - ·) hcompl
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hsub
    rw [← hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  rw [hP1, hP2, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem exists_streamArrival_shiftStream_mem_Ioc_iff {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ}
    (hdiv : Tendsto (fun n ↦ TauCeti.Probability.arrival streamNNReal n w) atTop atTop)
    (k : ℕ) (hno : ∀ m : ℕ, streamArrival r m w ≠ ((k : ℝ≥0) : ℝ)) :
    (∃ m : ℕ, streamArrival r m w ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
      (∃ m : ℕ, streamArrival r m (shiftStream (Real.toNNReal r * (k : ℝ≥0)) w) ∈
        Set.Ioc (0 : ℝ) 1) := by
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨m, hgt, hle⟩
    have hτ : 0 ≤ streamArrival r m w - (k : ℝ) := by linarith
    obtain ⟨n, hn⟩ := (mem_range_streamArrival_shiftStream_iff hdiv hr (k : ℝ≥0) hno
      (τ := streamArrival r m w - (k : ℝ)) hτ).mpr ⟨m, by simp⟩
    exact ⟨n, by linarith, by linarith⟩
  · rintro ⟨m, hpos, hle1⟩
    obtain ⟨n, hn⟩ :=
      (mem_range_streamArrival_shiftStream_iff hdiv hr (k : ℝ≥0) hno hpos.le).mp ⟨m, rfl⟩
    exact ⟨n, by simp at hn; linarith, by simp at hn; linarith⟩

private def stepJumpInd (rate₁ δ : ℝ) (k : ℕ)
    (x₁ x₂ y₁ y₂ : ContactGraphicalSample ℤ) : ℝ≥0∞ :=
  @ite _ (stepJumpGood rate₁ δ (halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0
    (superposeSample rate₁ δ x₁ x₂)) (y₁, y₂)) (Classical.propDecidable _) 1 0

private theorem measurable_stepJumpInd (rate₁ δ : ℝ) (k : ℕ) :
    Measurable fun q : (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) ×
      (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) ↦
      stepJumpInd rate₁ δ k q.1.1 q.1.2 q.2.1 q.2.2 :=
  measurable_const.ite (measurableSet_stepJumpGood_comp rate₁ δ 0 1
    ((measurable_halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0).comp
      ((measurable_superposeSample rate₁ δ).comp measurable_fst))
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)) measurable_const

private lemma lintegral_prod_indep_four {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P]
    {X₁ Y₁ X₂ Y₂ : α → α} (hX₁ : Measurable X₁) (hY₁ : Measurable Y₁)
    (hX₂ : Measurable X₂) (hY₂ : Measurable Y₂)
    (hind₁ : IndepFun X₁ Y₁ P) (hmp₁ : MeasurePreserving Y₁ P P)
    (hind₂ : IndepFun X₂ Y₂ P) (hmp₂ : MeasurePreserving Y₂ P P)
    {G : (α × α) × (α × α) → ℝ≥0∞} (hG : Measurable G)
    {c : ℝ≥0∞} (hc : ∀ x₁ x₂, ∫⁻ q, G ((x₁, x₂), q) ∂(P.prod P) = c) :
    ∫⁻ p, G ((X₁ p.1, X₂ p.2), (Y₁ p.1, Y₂ p.2)) ∂(P.prod P) = c := by
  have hmap1 : P.map (fun ω ↦ (X₁ ω, Y₁ ω)) = (P.map X₁).prod P := by
    rw [hind₁.map_prod_eq_prod_map_map hX₁.aemeasurable hY₁.aemeasurable, hmp₁.map_eq]
  have hmap2 : P.map (fun ω ↦ (X₂ ω, Y₂ ω)) = (P.map X₂).prod P := by
    rw [hind₂.map_prod_eq_prod_map_map hX₂.aemeasurable hY₂.aemeasurable, hmp₂.map_eq]
  have hcomp : Measurable fun p : α × α ↦ G ((X₁ p.1, X₂ p.2), (Y₁ p.1, Y₂ p.2)) :=
    hG.comp (((hX₁.comp measurable_fst).prodMk (hX₂.comp measurable_snd)).prodMk
      ((hY₁.comp measurable_fst).prodMk (hY₂.comp measurable_snd)))
  have hprob1 : (P.map X₁) Set.univ = 1 := by
    rw [Measure.map_apply hX₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hprob2 : (P.map X₂) Set.univ = 1 := by
    rw [Measure.map_apply hX₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  calc ∫⁻ p, G ((X₁ p.1, X₂ p.2), (Y₁ p.1, Y₂ p.2)) ∂(P.prod P)
      = ∫⁻ ω₁, (∫⁻ ω₂, G ((X₁ ω₁, X₂ ω₂), (Y₁ ω₁, Y₂ ω₂)) ∂P)
          ∂P :=
        lintegral_prod _ hcomp.aemeasurable
    _ = ∫⁻ ω₁, (∫⁻ x₂, (∫⁻ y₂, G ((X₁ ω₁, x₂), (Y₁ ω₁, y₂)) ∂P)
          ∂(P.map X₂)) ∂P := by
        refine lintegral_congr fun ω₁ ↦ ?_
        have hF2 : Measurable fun q : α × α ↦ G ((X₁ ω₁, q.1), (Y₁ ω₁, q.2)) :=
          hG.comp ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd))
        calc ∫⁻ ω₂, G ((X₁ ω₁, X₂ ω₂), (Y₁ ω₁, Y₂ ω₂)) ∂P
            = ∫⁻ q, G ((X₁ ω₁, q.1), (Y₁ ω₁, q.2))
                ∂(P.map (fun ω ↦ (X₂ ω, Y₂ ω))) :=
              (lintegral_map hF2 (hX₂.prodMk hY₂)).symm
          _ = ∫⁻ q, G ((X₁ ω₁, q.1), (Y₁ ω₁, q.2))
                ∂((P.map X₂).prod P) := by rw [hmap2]
          _ = ∫⁻ x₂, (∫⁻ y₂, G ((X₁ ω₁, x₂), (Y₁ ω₁, y₂)) ∂P)
                ∂(P.map X₂) :=
              lintegral_prod _ hF2.aemeasurable
    _ = ∫⁻ x₂,
          (∫⁻ ω₁, (∫⁻ y₂, G ((X₁ ω₁, x₂), (Y₁ ω₁, y₂)) ∂P) ∂P)
          ∂(P.map X₂) := by
        refine lintegral_lintegral_swap ?_
        have h1 : Measurable fun q : (α × α) × α ↦
            G ((X₁ q.1.1, q.1.2), (Y₁ q.1.1, q.2)) :=
          hG.comp (((hX₁.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk
            ((hY₁.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
        exact h1.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ x₂,
          (∫⁻ x₁, (∫⁻ y₁, (∫⁻ y₂, G ((x₁, x₂), (y₁, y₂)) ∂P) ∂P)
            ∂(P.map X₁)) ∂(P.map X₂) := by
        refine lintegral_congr fun x₂ ↦ ?_
        have hF1 : Measurable fun q : α × α ↦
            ∫⁻ y₂, G ((q.1, x₂), (q.2, y₂)) ∂P := by
          have h1 : Measurable fun r : (α × α) × α ↦ G ((r.1.1, x₂), (r.1.2, r.2)) :=
            hG.comp (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
          exact h1.lintegral_prod_right'
        calc ∫⁻ ω₁, (∫⁻ y₂, G ((X₁ ω₁, x₂), (Y₁ ω₁, y₂)) ∂P) ∂P
            = ∫⁻ q, (∫⁻ y₂, G ((q.1, x₂), (q.2, y₂)) ∂P)
                ∂(P.map (fun ω ↦ (X₁ ω, Y₁ ω))) :=
              (lintegral_map hF1 (hX₁.prodMk hY₁)).symm
          _ = ∫⁻ q, (∫⁻ y₂, G ((q.1, x₂), (q.2, y₂)) ∂P)
                ∂((P.map X₁).prod P) := by rw [hmap1]
          _ = ∫⁻ x₁, (∫⁻ y₁, (∫⁻ y₂, G ((x₁, x₂), (y₁, y₂)) ∂P) ∂P)
                ∂(P.map X₁) :=
              lintegral_prod _ hF1.aemeasurable
    _ = ∫⁻ x₂, (∫⁻ x₁, c ∂(P.map X₁)) ∂(P.map X₂) := by
        refine lintegral_congr fun x₂ ↦ lintegral_congr fun x₁ ↦ ?_
        have hFz : Measurable fun q : α × α ↦ G ((x₁, x₂), q) :=
          hG.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_prod (fun q : α × α ↦ G ((x₁, x₂), q)) hFz.aemeasurable,
          hc x₁ x₂]
    _ = c := by
        rw [lintegral_const, hprob2, mul_one, lintegral_const, hprob1, mul_one]

private lemma lintegral_prod_indep_fst {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P]
    {X Y : α → α} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (hmp : MeasurePreserving Y P P)
    {F : (α × α) × α → ℝ≥0∞} (hF : Measurable F)
    {g : α × α → ℝ≥0∞} (hg : Measurable g)
    (hinner : ∀ u ω₂, ∫⁻ v, F ((u, ω₂), v) ∂P = g (u, ω₂)) :
    ∫⁻ p, F ((X p.1, p.2), Y p.1) ∂(P.prod P) = ∫⁻ p, g (X p.1, p.2) ∂(P.prod P) := by
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod P := by
    rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hmp.map_eq]
  have hF_comp : Measurable fun p : α × α ↦ F ((X p.1, p.2), Y p.1) :=
    hF.comp (((hX.comp measurable_fst).prodMk measurable_snd).prodMk (hY.comp measurable_fst))
  have hg_comp : Measurable fun p : α × α ↦ g (X p.1, p.2) :=
    hg.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  calc ∫⁻ p, F ((X p.1, p.2), Y p.1) ∂(P.prod P)
      = ∫⁻ ω₂, (∫⁻ ω₁, F ((X ω₁, ω₂), Y ω₁) ∂P) ∂P :=
        lintegral_prod_symm _ hF_comp.aemeasurable
    _ = ∫⁻ ω₂, (∫⁻ u, (∫⁻ v, F ((u, ω₂), v) ∂P) ∂(P.map X)) ∂P := by
        refine lintegral_congr fun ω₂ ↦ ?_
        have hF2 : Measurable fun q : α × α ↦ F ((q.1, ω₂), q.2) :=
          hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        calc ∫⁻ ω₁, F ((X ω₁, ω₂), Y ω₁) ∂P
            = ∫⁻ q, F ((q.1, ω₂), q.2) ∂(P.map (fun ω ↦ (X ω, Y ω))) :=
              (lintegral_map hF2 (hX.prodMk hY)).symm
          _ = ∫⁻ q, F ((q.1, ω₂), q.2) ∂((P.map X).prod P) := by rw [hmap]
          _ = ∫⁻ u, (∫⁻ v, F ((u, ω₂), v) ∂P) ∂(P.map X) :=
              lintegral_prod _ hF2.aemeasurable
    _ = ∫⁻ ω₂, (∫⁻ u, g (u, ω₂) ∂(P.map X)) ∂P := by
        refine lintegral_congr fun ω₂ ↦ lintegral_congr fun u ↦ hinner u ω₂
    _ = ∫⁻ ω₂, (∫⁻ ω₁, g (X ω₁, ω₂) ∂P) ∂P := by
        refine lintegral_congr fun ω₂ ↦ ?_
        exact lintegral_map (hg.comp (measurable_id.prodMk measurable_const)) hX
    _ = ∫⁻ p, g (X p.1, p.2) ∂(P.prod P) :=
        (lintegral_prod_symm _ hg_comp.aemeasurable).symm

private lemma ae_indicator_stepJumpEvent_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁)
    (hδ : 0 < δ) (k : ℕ) :
    (stepJumpEvent rate₁ δ k).indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[
        (contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)]
      fun p ↦ stepJumpInd rate₁ δ k
        (truncateSample (V := ℤ) rate₁ (k : ℝ≥0) p.1)
        (truncateSample (V := ℤ) δ (k : ℝ≥0) p.2)
        (timeShiftSample (V := ℤ) rate₁ (k : ℝ≥0) p.1)
        (timeShiftSample (V := ℤ) δ (k : ℝ≥0) p.2) := by
  let P := contactGraphicalMeasure ℤ
  have hmp1 := MeasureTheory.measurePreserving_fst (μ := P) (ν := P)
  have hmp2 := MeasureTheory.measurePreserving_snd (μ := P) (ν := P)
  filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp2.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp1.quasiMeasurePreserving.ae
      (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate₁ (Nat.cast_nonneg k)),
    hmp2.quasiMeasurePreserving.ae
      (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) δ (Nat.cast_nonneg k))]
      with p h1 h2 hno1 hno2
  have hx_eq : halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0
      (superposeSample rate₁ δ
        (truncateSample (V := ℤ) rate₁ (k : ℝ≥0) p.1)
        (truncateSample (V := ℤ) δ (k : ℝ≥0) p.2)) =
      halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2) :=
    halfLineRightEdge_superpose_truncate_both hr₁ hδ h1 h2 k 0
  have hshift_rec : ∀ z : ℤ,
      (∀ m : ℕ, streamArrival 1 m (p.1 (.inl z)) ∉ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
        (∀ m : ℕ, streamArrival 1 m
          ((timeShiftSample (V := ℤ) rate₁ (k : ℝ≥0) p.1) (.inl z)) ∉
          Set.Ioc (0 : ℝ) 1) := fun z ↦ by
    have hno_z : ∀ m : ℕ, streamArrival 1 m (p.1 (.inl z)) ≠ ((k : ℝ≥0) : ℝ) :=
      fun m hm ↦ hno1.1 z ⟨m, by dsimp only; rw [recoveryArrival_def]; simpa using hm⟩
    have h := not_congr (exists_streamArrival_shiftStream_mem_Ioc_iff one_pos
      (h1 (.inl z)).2 k hno_z)
    rw [timeShiftSample_inl]
    simpa only [not_exists, Real.toNNReal_one, one_mul] using h
  have hshift_arr1 : ∀ z : ℤ,
      (∀ m : ℕ, streamArrival rate₁ m (p.1 (.inr (z, z + 1))) ∉
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
        (∀ m : ℕ, streamArrival rate₁ m
          ((timeShiftSample (V := ℤ) rate₁ (k : ℝ≥0) p.1) (.inr (z, z + 1))) ∉
          Set.Ioc (0 : ℝ) 1) :=
    fun z ↦ by
      have hno_z : ∀ m : ℕ,
          streamArrival rate₁ m (p.1 (.inr (z, z + 1))) ≠ ((k : ℝ≥0) : ℝ) :=
        fun m hm ↦ hno1.2 z (z + 1)
          ⟨m, by dsimp only; rw [arrowArrival_def]; exact Prod.ext (by simpa using hm) rfl⟩
      have h := not_congr (exists_streamArrival_shiftStream_mem_Ioc_iff hr₁
        (h1 (.inr (z, z + 1))).2 k hno_z)
      rw [timeShiftSample_inr]
      simpa only [not_exists] using h
  have hshift_arr2 : ∀ z : ℤ,
      (∃ m : ℕ, streamArrival δ m (p.2 (.inr (z, z + 1))) ∈
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
        (∃ m : ℕ, streamArrival δ m
          ((timeShiftSample (V := ℤ) δ (k : ℝ≥0) p.2) (.inr (z, z + 1))) ∈
          Set.Ioc (0 : ℝ) 1) :=
    fun z ↦ by
      have hno_z : ∀ m : ℕ,
          streamArrival δ m (p.2 (.inr (z, z + 1))) ≠ ((k : ℝ≥0) : ℝ) :=
        fun m hm ↦ hno2.2 z (z + 1)
          ⟨m, by dsimp only; rw [arrowArrival_def]; exact Prod.ext (by simpa using hm) rfl⟩
      rw [timeShiftSample_inr]
      exact exists_streamArrival_shiftStream_mem_Ioc_iff hδ (h2 (.inr (z, z + 1))).2 k hno_z
  have hiff : p ∈ stepJumpEvent rate₁ δ k ↔
      stepJumpGood rate₁ δ (halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0
        (superposeSample rate₁ δ
          (truncateSample (V := ℤ) rate₁ (k : ℝ≥0) p.1)
          (truncateSample (V := ℤ) δ (k : ℝ≥0) p.2)))
        (timeShiftSample (V := ℤ) rate₁ (k : ℝ≥0) p.1,
          timeShiftSample (V := ℤ) δ (k : ℝ≥0) p.2) := by
    rw [hx_eq]
    simp only [stepJumpEvent, Set.mem_ofPred_eq, stepJumpGood]
    rw [hshift_rec, hshift_rec, hshift_arr1, hshift_arr2]
  dsimp only [stepJumpInd]
  by_cases hp : p ∈ stepJumpEvent rate₁ δ k
  · rw [Set.indicator_of_mem hp, ite_eq_left (hiff.mp hp)]
  · rw [Set.indicator_of_notMem hp, ite_eq_right (mt hiff.mpr hp)]

private lemma lintegral_stepJumpInd_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁)
    (hδ : 0 < δ) (k : ℕ) (x₁ x₂ : ContactGraphicalSample ℤ) :
    ∫⁻ q, stepJumpInd rate₁ δ k x₁ x₂ q.1 q.2
        ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)) =
      ENNReal.ofReal (Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))) := by
  let z := halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ x₁ x₂)
  have hind : (fun q : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
      stepJumpInd rate₁ δ k x₁ x₂ q.1 q.2) =
      ({q | stepJumpGood rate₁ δ z q}).indicator
        (1 : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℝ≥0∞) := by
    funext q
    dsimp only [stepJumpInd, z]
    by_cases hq : stepJumpGood rate₁ δ z q
    · rw [ite_eq_left hq, Set.indicator_of_mem hq]; rfl
    · rw [ite_eq_right hq, Set.indicator_of_notMem hq]
  have hm_z : MeasurableSet {q | stepJumpGood rate₁ δ z q} :=
    measurableSet_stepJumpGood_comp rate₁ δ 0 1 measurable_const measurable_fst measurable_snd
  rw [show ∫⁻ q, stepJumpInd rate₁ δ k x₁ x₂ q.1 q.2
        ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)) =
      ∫⁻ q, ({q | stepJumpGood rate₁ δ z q}).indicator
        (1 : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℝ≥0∞) q
        ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)) from
      congrArg (lintegral _) hind,
    lintegral_indicator_one hm_z, measure_stepJumpGood_eq hr₁ hδ z]

private theorem measure_stepJumpEvent_eq {rate₁ δ : ℝ} (hr₁ : 0 < rate₁)
    (hδ : 0 < δ) (k : ℕ) :
    ((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ))
        (stepJumpEvent rate₁ δ k) =
      ENNReal.ofReal (Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))) := by
  let P := contactGraphicalMeasure ℤ
  calc (P.prod P) (stepJumpEvent rate₁ δ k)
      = ∫⁻ p, (stepJumpEvent rate₁ δ k).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) p ∂(P.prod P) :=
        (lintegral_indicator_one (measurableSet_stepJumpEvent rate₁ δ k)).symm
    _ = ∫⁻ p, stepJumpInd rate₁ δ k
          (truncateSample (V := ℤ) rate₁ (k : ℝ≥0) p.1)
          (truncateSample (V := ℤ) δ (k : ℝ≥0) p.2)
          (timeShiftSample (V := ℤ) rate₁ (k : ℝ≥0) p.1)
          (timeShiftSample (V := ℤ) δ (k : ℝ≥0) p.2) ∂(P.prod P) :=
        lintegral_congr_ae (ae_indicator_stepJumpEvent_eq hr₁ hδ k)
    _ = ENNReal.ofReal (Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))) :=
        lintegral_prod_indep_four
          (G := fun q ↦ stepJumpInd rate₁ δ k q.1.1 q.1.2 q.2.1 q.2.2)
          (measurable_truncateSample rate₁ (k : ℝ≥0))
          (measurable_timeShiftSample rate₁ (k : ℝ≥0))
          (measurable_truncateSample δ (k : ℝ≥0))
          (measurable_timeShiftSample δ (k : ℝ≥0))
          (indepFun_truncateSample_timeShiftSample rate₁ (k : ℝ≥0))
          (measurePreserving_timeShiftSample rate₁ (k : ℝ≥0))
          (indepFun_truncateSample_timeShiftSample δ (k : ℝ≥0))
          (measurePreserving_timeShiftSample δ (k : ℝ≥0))
          (measurable_stepJumpInd rate₁ δ k)
          (lintegral_stepJumpInd_eq hr₁ hδ k)

private theorem max_sub_le_max_sub_of_le {a b c : ℤ} (hab : a ≤ b) :
    max b c - b ≤ max a c - a := by
  omega

private theorem ae_hybrid_step_lower_bound {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {n k : ℕ} (hkn : k < n) :
    let m := n - (k + 1)
    let xk : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℤ := fun p ↦
      halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2)
    ∀ᵐ p ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ)),
      (stepJumpEvent rate₁ δ k).indicator
        (fun p ↦ (halfLineRightEdge rate₁ 0 (m : ℝ) (xk p + 1)
            (timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1) : ℝ) -
          (halfLineRightEdge rate₁ 0 (m : ℝ) (xk p)
            (timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1) : ℝ)) p ≤
      (hybridRightEdge rate₁ δ n (k + 1) p : ℝ) -
        (hybridRightEdge rate₁ δ n k p : ℝ) := by
  let P := contactGraphicalMeasure ℤ
  let m := n - (k + 1)
  have hmp1 := MeasureTheory.measurePreserving_fst (μ := P) (ν := P)
  have hmp2 := MeasureTheory.measurePreserving_snd (μ := P) (ν := P)
  have hmpsup := measurePreserving_superposeSample (V := ℤ) hr₁ hδ
  have hmpsh : MeasurePreserving
      (fun p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
        timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1) (P.prod P) P :=
    (measurePreserving_timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0)).comp hmp1
  have hall_z : ∀ᵐ ω ∂P, ∀ z : ℤ,
      (halfLineInfected rate₁ 0 (m : ℝ) z ω).Nonempty ∧
      BddAbove (halfLineInfected rate₁ 0 (m : ℝ) z ω) :=
    ae_all_iff.mpr fun z ↦ by
      filter_upwards [ae_halfLineRightEdge_bounds hr₁ (Nat.cast_nonneg m) z] with ω h
      exact ⟨h.1, h.2.1⟩
  filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp2.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
    hmp1.quasiMeasurePreserving.ae
      (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate₁ (Nat.cast_nonneg k)),
    hmp1.quasiMeasurePreserving.ae
      (ae_noMarkAt_canonicalHarrisEnv (V := ℤ) rate₁ (Nat.cast_nonneg (k + 1))),
    hmpsup.quasiMeasurePreserving.ae
      (ae_halfLineRightEdge_bounds (add_pos hr₁ hδ) (Nat.cast_nonneg k) 0),
    ae_hybridRightEdge_bounds hr₁ hδ hkn.le,
    ae_hybridRightEdge_bounds hr₁ hδ hkn,
    ae_hybridRightEdge_le_succ hr₁ hδ hkn,
    hmpsh.quasiMeasurePreserving.ae hall_z]
      with p h1 h2 hnok hnok1 hRk hHk hHk1 hle hsh_all
  by_cases hE : p ∈ stepJumpEvent rate₁ δ k
  · rw [Set.indicator_of_mem hE]
    let x := halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2)
    let ω' := timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1
    let envS := canonicalHarrisEnv (rate₁ + δ) (superposeSample rate₁ δ p.1 p.2)
    have htime : ((k + 1 : ℕ) : ℝ) + (m : ℝ) = (n : ℝ) := by
      have : k + 1 + m = n := by omega
      exact_mod_cast this
    have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hk1_le_n : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hshift_path : ∀ z v : ℤ,
        (canonicalHarrisEnv rate₁ ω').HasOpenPath intLineGraph rate₁ 0 z (m : ℝ) v ↔
          (canonicalHarrisEnv rate₁ p.1).HasOpenPath intLineGraph rate₁
            ((k + 1 : ℕ) : ℝ) z (n : ℝ) v :=
      fun z v ↦ by
        have h := hasOpenPath_timeShiftSample_iff (G := intLineGraph) hr₁
          (t := ((k + 1 : ℕ) : ℝ≥0)) h1 hnok1 (s := 0) (s' := (m : ℝ))
          le_rfl (u := z) (v := v)
        simpa only [NNReal.coe_natCast, add_zero, htime] using h
    have hx_mem : x ∈ halfLineInfected (rate₁ + δ) 0 (k : ℝ) 0
        (superposeSample rate₁ δ p.1 p.2) :=
      (mem_halfLineInfected_halfLineRightEdge hRk.1 hRk.2.1).1
    have hx_max : ∀ w ∈ halfLineInfected (rate₁ + δ) 0 (k : ℝ) 0
        (superposeSample rate₁ δ p.1 p.2), w ≤ x :=
      (mem_halfLineInfected_halfLineRightEdge hRk.1 hRk.2.1).2
    rcases hE with ⟨hrec_x, hrec_x1, hno_arr1, ⟨j, hj1, hj2⟩⟩
    have hx1_mem : x + 1 ∈ halfLineInfected (rate₁ + δ) 0 ((k + 1 : ℕ) : ℝ) 0
        (superposeSample rate₁ δ p.1 p.2) := by
      rcases hx_mem with ⟨u, hu, h0x⟩
      let τ := streamArrival δ j (p.2 (.inr (x, x + 1)))
      have hτ_k : (k : ℝ) ≤ τ := hj1.le
      have hτ_k1 : τ ≤ ((k + 1 : ℕ) : ℝ) := by simpa [Nat.cast_succ] using hj2
      have hfree_x : envS.IsRecoveryFree x (k : ℝ) τ := by
        rw [HarrisEnv.isRecoveryFree_iff]
        intro s hs hrec
        rw [mem_recoveries_canonicalHarrisEnv_iff] at hrec
        rcases hrec with ⟨l, hl⟩
        rw [recoveryArrival_def, superposeSample_inl] at hl
        rcases hs.1.eq_or_lt with rfl | hpos
        · exact hnok.1 x ⟨l, by dsimp only; rw [recoveryArrival_def]; exact hl⟩
        · exact hrec_x l ⟨hl.symm ▸ hpos, hl.symm ▸ hs.2.trans hj2⟩
      have hfree_x1 : envS.IsRecoveryFree (x + 1) τ ((k + 1 : ℕ) : ℝ) := by
        rw [HarrisEnv.isRecoveryFree_iff]
        intro s hs hrec
        rw [mem_recoveries_canonicalHarrisEnv_iff] at hrec
        rcases hrec with ⟨l, hl⟩
        rw [recoveryArrival_def, superposeSample_inl] at hl
        exact hrec_x1 l ⟨hl.symm ▸ lt_of_lt_of_le hj1 hs.1,
          hl.symm ▸ (by simpa [Nat.cast_succ] using hs.2)⟩
      have harr_sup : envS.HasActiveArrow intLineGraph (rate₁ + δ) x (x + 1) τ := by
        refine (hasActiveArrow_superposeSample_iff hr₁ hδ
          (fun i l ↦ (h1 i).1 l |>.le) (fun i l ↦ (h2 i).1 l |>.le)
          (tendsto_streamPartialSum_of_mem_goodGraphicalSet h1)
          (tendsto_streamPartialSum_of_mem_goodGraphicalSet h2)).mpr (Or.inr ?_)
        rw [hasActiveArrow_canonicalHarrisEnv_iff]
        exact ⟨(intLineGraph_adj_iff_eq_add_or_sub x (x + 1)).mpr (Or.inl rfl), hδ, j, rfl⟩
      have hk_x1 : envS.HasOpenPath intLineGraph (rate₁ + δ)
          (k : ℝ) x ((k + 1 : ℕ) : ℝ) (x + 1) :=
        .arrowStep hτ_k hτ_k1 hfree_x harr_sup (.residence hτ_k1 hfree_x1)
      exact ⟨u, hu, h0x.trans hk_x1⟩
    let S_pt : Set ℤ :=
      {v | (canonicalHarrisEnv rate₁ ω').HasOpenPath intLineGraph rate₁ 0 (x + 1) (m : ℝ) v}
    let S_le : Set ℤ := halfLineInfected rate₁ 0 (m : ℝ) x ω'
    let S_le1 : Set ℤ := halfLineInfected rate₁ 0 (m : ℝ) (x + 1) ω'
    have hSle1_eq : S_le1 = S_le ∪ S_pt := by
      ext v
      simp only [S_le1, S_le, S_pt, mem_halfLineInfected_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, hp⟩
        rcases lt_or_eq_of_le hu with hlt | rfl
        · exact Or.inl ⟨u, by omega, hp⟩
        · exact Or.inr hp
      · rintro (⟨u, hu, hp⟩ | hp)
        · exact ⟨u, by omega, hp⟩
        · exact ⟨x + 1, le_rfl, hp⟩
    have hS_A_sub : hybridInfected rate₁ δ n k p ⊆ S_le := by
      rintro v ⟨w, hw, hwn⟩
      obtain ⟨z, hkz, hzn⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid hk_le_k1 hk1_le_n).mp hwn
      have hz_le : z ≤ x := by
        refine hasOpenPath_le_of_no_right_arrow (y := x) ?_ hkz (hx_max w hw)
        intro τ hτ harr
        rw [hasActiveArrow_canonicalHarrisEnv_iff] at harr
        rcases harr with ⟨_, _, l, hl⟩
        rcases hτ.1.eq_or_lt with rfl | hpos
        · exact hnok.2 x (x + 1)
            ⟨l, by dsimp only; rw [arrowArrival_def]; exact Prod.ext hl rfl⟩
        · exact hno_arr1 l
            ⟨hl.symm ▸ hpos, hl.symm ▸ (by simpa [Nat.cast_succ] using hτ.2)⟩
      exact ⟨z, hz_le, (hshift_path z v).mpr hzn⟩
    have hS_pt_sub : S_pt ⊆ hybridInfected rate₁ δ n (k + 1) p := by
      intro v hv
      exact ⟨x + 1, hx1_mem, (hshift_path (x + 1) v).mp hv⟩
    have hR_le : halfLineRightEdge rate₁ 0 (m : ℝ) x ω' = sSup S_le :=
      halfLineRightEdge_of_nonempty_bddAbove (hsh_all x).1 (hsh_all x).2
    have hR_le1 : halfLineRightEdge rate₁ 0 (m : ℝ) (x + 1) ω' = sSup S_le1 :=
      halfLineRightEdge_of_nonempty_bddAbove (hsh_all (x + 1)).1 (hsh_all (x + 1)).2
    have hR_k : hybridRightEdge rate₁ δ n k p = sSup (hybridInfected rate₁ δ n k p) :=
      hybridRightEdge_of_nonempty_bddAbove hHk.1 hHk.2.1
    have hR_k1 : hybridRightEdge rate₁ δ n (k + 1) p =
        sSup (hybridInfected rate₁ δ n (k + 1) p) :=
      hybridRightEdge_of_nonempty_bddAbove hHk1.1 hHk1.2.1
    have hdiff_int : halfLineRightEdge rate₁ 0 (m : ℝ) (x + 1) ω' -
          halfLineRightEdge rate₁ 0 (m : ℝ) x ω' ≤
        hybridRightEdge rate₁ δ n (k + 1) p - hybridRightEdge rate₁ δ n k p := by
      by_cases hpt : S_pt.Nonempty
      · have hSle1_bdd : BddAbove (S_le ∪ S_pt) := by
          rw [← hSle1_eq]; exact (hsh_all (x + 1)).2
        have hpt_bdd : BddAbove S_pt := hSle1_bdd.mono Set.subset_union_right
        let a := sSup (hybridInfected rate₁ δ n k p)
        let b := sSup S_le
        let c := sSup S_pt
        have hab : a ≤ b := csSup_le_csSup (hsh_all x).2 hHk.1 hS_A_sub
        have hle1_eq : sSup S_le1 = max b c := by
          rw [hSle1_eq]
          refine le_antisymm (csSup_le (Set.Nonempty.inl (hsh_all x).1) ?_) ?_
          · rintro v (hv | hv)
            · exact (le_csSup (hsh_all x).2 hv).trans (le_max_left _ _)
            · exact (le_csSup hpt_bdd hv).trans (le_max_right _ _)
          · exact max_le
              (csSup_le_csSup hSle1_bdd (hsh_all x).1 Set.subset_union_left)
              (csSup_le_csSup hSle1_bdd hpt Set.subset_union_right)
        have ha_le : a ≤ sSup (hybridInfected rate₁ δ n (k + 1) p) := by
          dsimp only [a]; rw [← hR_k, ← hR_k1]; exact hle
        have hk1_ge : max a c ≤ sSup (hybridInfected rate₁ δ n (k + 1) p) :=
          max_le ha_le (csSup_le_csSup hHk1.2.1 hpt hS_pt_sub)
        rw [hR_le, hR_le1, hR_k, hR_k1, hle1_eq]
        have hstep := max_sub_le_max_sub_of_le (c := c) hab
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hpt
        rw [hR_le, hR_le1, hSle1_eq, hpt, Set.union_empty, sub_self]
        omega
    exact_mod_cast hdiff_int
  · rw [Set.indicator_of_notMem hE]
    have : (hybridRightEdge rate₁ δ n k p : ℝ) ≤
        (hybridRightEdge rate₁ δ n (k + 1) p : ℝ) := by
      exact_mod_cast hle
    linarith

private theorem forall_streamArrival_truncateStream_notMem_Ioc_iff {r : ℝ} (hr : 0 < r)
    {w : ℕ → ℝ}
    (hdiv : Tendsto (fun n ↦ TauCeti.Probability.arrival streamNNReal n w) atTop atTop)
    (k : ℕ) :
    (∀ l : ℕ, streamArrival r l
        (truncateStream (Real.toNNReal r * ((k + 1 : ℕ) : ℝ≥0)) w) ∉
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
      (∀ l : ℕ, streamArrival r l w ∉ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
  simp only [Set.mem_Ioc]
  constructor
  · intro h l ⟨h1l, h2l⟩
    have hle : streamArrival r l w ≤ (((k + 1 : ℕ) : ℝ≥0) : ℝ) := by
      simpa [Nat.cast_succ] using h2l
    obtain ⟨l', hl'⟩ :=
      (mem_range_streamArrival_truncateStream_iff hdiv hr ((k + 1 : ℕ) : ℝ≥0) hle).mpr
        ⟨l, rfl⟩
    exact h l' ⟨hl'.symm ▸ h1l, hl'.symm ▸ h2l⟩
  · intro h l ⟨h1l, h2l⟩
    have hle : streamArrival r l
        (truncateStream (Real.toNNReal r * ((k + 1 : ℕ) : ℝ≥0)) w) ≤
          (((k + 1 : ℕ) : ℝ≥0) : ℝ) := by
      simpa [Nat.cast_succ] using h2l
    obtain ⟨l', hl'⟩ :=
      (mem_range_streamArrival_truncateStream_iff hdiv hr ((k + 1 : ℕ) : ℝ≥0) hle).mp
        ⟨l, rfl⟩
    exact h l' ⟨hl'.symm ▸ h1l, hl'.symm ▸ h2l⟩

private theorem stepJumpEvent_truncate_fst_iff {rate₁ δ : ℝ} (hr₁ : 0 < rate₁)
    (hδ : 0 < δ) {p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ}
    (h1 : p.1 ∈ goodGraphicalSet ℤ) (h2 : p.2 ∈ goodGraphicalSet ℤ) (k : ℕ) :
    (truncateSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1, p.2) ∈ stepJumpEvent rate₁ δ k ↔
      p ∈ stepJumpEvent rate₁ δ k := by
  simp only [stepJumpEvent, Set.mem_ofPred_eq]
  rw [halfLineRightEdge_superpose_truncate_fst hr₁ hδ h1 h2 (Nat.le_succ k) 0]
  have hrec : ∀ z : ℤ,
      (∀ l : ℕ, streamArrival 1 l
          ((truncateSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1) (.inl z)) ∉
            Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
        (∀ l : ℕ, streamArrival 1 l (p.1 (.inl z)) ∉
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := fun z ↦ by
    rw [truncateSample_inl]
    simpa only [Real.toNNReal_one, one_mul] using
      forall_streamArrival_truncateStream_notMem_Ioc_iff one_pos (h1 (.inl z)).2 k
  have harr : ∀ z : ℤ,
      (∀ l : ℕ, streamArrival rate₁ l
          ((truncateSample rate₁ ((k + 1 : ℕ) : ℝ≥0) p.1) (.inr (z, z + 1))) ∉
            Set.Ioc (k : ℝ) ((k : ℝ) + 1)) ↔
        (∀ l : ℕ, streamArrival rate₁ l (p.1 (.inr (z, z + 1))) ∉
          Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := fun z ↦ by
    rw [truncateSample_inr]
    exact forall_streamArrival_truncateStream_notMem_Ioc_iff hr₁ (h1 (.inr (z, z + 1))).2 k
  rw [hrec, hrec, harr]

private def hybridStepKernel (rate₁ δ : ℝ) (k m : ℕ)
    (p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ)
    (ω : ContactGraphicalSample ℤ) : ℝ≥0∞ :=
  let x := halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2)
  (stepJumpEvent rate₁ δ k).indicator (fun _ ↦
    ENNReal.ofReal ((halfLineRightEdge rate₁ 0 (m : ℝ) (x + 1) ω : ℝ) -
      (halfLineRightEdge rate₁ 0 (m : ℝ) x ω : ℝ))) p

private theorem measurable_hybridStepKernel (rate₁ δ : ℝ) (k m : ℕ) :
    Measurable fun q : (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) ×
      ContactGraphicalSample ℤ ↦ hybridStepKernel rate₁ δ k m q.1 q.2 := by
  let xk : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℤ := fun p ↦
    halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2)
  have hxk : Measurable xk :=
    (measurable_halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0).comp
      (measurable_superposeSample rate₁ δ)
  have hdiff_meas : ∀ z : ℤ, Measurable fun ω : ContactGraphicalSample ℤ ↦
      (halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω : ℝ) -
        (halfLineRightEdge rate₁ 0 (m : ℝ) z ω : ℝ) := fun z ↦
    ((measurable_of_countable _).comp
      (measurable_halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1))).sub
      ((measurable_of_countable _).comp (measurable_halfLineRightEdge rate₁ 0 (m : ℝ) z))
  have hinner : Measurable fun q : (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) ×
      ContactGraphicalSample ℤ ↦
      ENNReal.ofReal ((halfLineRightEdge rate₁ 0 (m : ℝ) (xk q.1 + 1) q.2 : ℝ) -
        (halfLineRightEdge rate₁ 0 (m : ℝ) (xk q.1) q.2 : ℝ)) := by
    intro A hA
    have hpre : (fun q : (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) ×
        ContactGraphicalSample ℤ ↦
        ENNReal.ofReal ((halfLineRightEdge rate₁ 0 (m : ℝ) (xk q.1 + 1) q.2 : ℝ) -
          (halfLineRightEdge rate₁ 0 (m : ℝ) (xk q.1) q.2 : ℝ))) ⁻¹' A =
        ⋃ z : ℤ, ((xk ∘ Prod.fst) ⁻¹' {z}) ∩
          (Prod.snd ⁻¹' ((fun ω ↦ ENNReal.ofReal
            ((halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω : ℝ) -
              (halfLineRightEdge rate₁ 0 (m : ℝ) z ω : ℝ))) ⁻¹' A)) := by
      ext ⟨p, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun z ↦
      ((hxk.comp measurable_fst) (measurableSet_singleton z)).inter
        (((ENNReal.measurable_ofReal.comp (hdiff_meas z)).comp measurable_snd) hA)
  have hFeq : (fun q : (ContactGraphicalSample ℤ × ContactGraphicalSample ℤ) ×
      ContactGraphicalSample ℤ ↦ hybridStepKernel rate₁ δ k m q.1 q.2) =
      (Prod.fst ⁻¹' stepJumpEvent rate₁ δ k).indicator fun q ↦
        ENNReal.ofReal ((halfLineRightEdge rate₁ 0 (m : ℝ) (xk q.1 + 1) q.2 : ℝ) -
          (halfLineRightEdge rate₁ 0 (m : ℝ) (xk q.1) q.2 : ℝ)) := by
    funext q
    dsimp only [hybridStepKernel, xk]
    by_cases h : q.1 ∈ stepJumpEvent rate₁ δ k
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa using h)]
  rw [hFeq]
  exact hinner.indicator ((measurableSet_stepJumpEvent rate₁ δ k).preimage measurable_fst)

private theorem integral_hybrid_step_ge {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    {n k : ℕ} (hkn : k < n) :
    Real.exp (-2 - rate₁) * (1 - Real.exp (-δ)) ≤
      (∫ p, (hybridRightEdge rate₁ δ n (k + 1) p : ℝ)
          ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ))) -
        (∫ p, (hybridRightEdge rate₁ δ n k p : ℝ)
          ∂((contactGraphicalMeasure ℤ).prod (contactGraphicalMeasure ℤ))) := by
  let P := contactGraphicalMeasure ℤ
  let m := n - (k + 1)
  let xk : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℤ := fun p ↦
    halfLineRightEdge (rate₁ + δ) 0 (k : ℝ) 0 (superposeSample rate₁ δ p.1 p.2)
  let Y := timeShiftSample (V := ℤ) rate₁ ((k + 1 : ℕ) : ℝ≥0)
  let X := truncateSample (V := ℤ) rate₁ ((k + 1 : ℕ) : ℝ≥0)
  let lhs : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℝ :=
    (stepJumpEvent rate₁ δ k).indicator fun p ↦
      (halfLineRightEdge rate₁ 0 (m : ℝ) (xk p + 1) (Y p.1) : ℝ) -
        (halfLineRightEdge rate₁ 0 (m : ℝ) (xk p) (Y p.1) : ℝ)
  let rhs : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ → ℝ := fun p ↦
    (hybridRightEdge rate₁ δ n (k + 1) p : ℝ) - (hybridRightEdge rate₁ δ n k p : ℝ)
  have hrhs_int : Integrable rhs (P.prod P) :=
    (integrable_hybridRightEdge hr₁ hδ hkn).sub (integrable_hybridRightEdge hr₁ hδ hkn.le)
  have hmp1 := MeasureTheory.measurePreserving_fst (μ := P) (ν := P)
  have hmp2 := MeasureTheory.measurePreserving_snd (μ := P) (ν := P)
  have hae_F : (fun p ↦ ENNReal.ofReal (lhs p)) =ᵐ[P.prod P]
      fun p ↦ hybridStepKernel rate₁ δ k m (X p.1, p.2) (Y p.1) := by
    filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
      hmp2.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ))] with p h1 h2
    have hxk_eq : xk (X p.1, p.2) = xk p :=
      halfLineRightEdge_superpose_truncate_fst hr₁ hδ h1 h2 (Nat.le_succ k) 0
    have hE_iff := stepJumpEvent_truncate_fst_iff hr₁ hδ h1 h2 k
    dsimp only [lhs, hybridStepKernel]
    by_cases hp : p ∈ stepJumpEvent rate₁ δ k
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hE_iff.mpr hp)]
      change ENNReal.ofReal
          ((halfLineRightEdge rate₁ 0 (m : ℝ) (xk p + 1) (Y p.1) : ℝ) -
            (halfLineRightEdge rate₁ 0 (m : ℝ) (xk p) (Y p.1) : ℝ)) =
        ENNReal.ofReal
          ((halfLineRightEdge rate₁ 0 (m : ℝ) (xk (X p.1, p.2) + 1) (Y p.1) : ℝ) -
            (halfLineRightEdge rate₁ 0 (m : ℝ) (xk (X p.1, p.2)) (Y p.1) : ℝ))
      rw [hxk_eq]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hE_iff.mp hp),
        ENNReal.ofReal_zero]
  have hint_diff_one : ∀ z : ℤ,
      ∫⁻ ω, ENNReal.ofReal ((halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω : ℝ) -
        (halfLineRightEdge rate₁ 0 (m : ℝ) z ω : ℝ)) ∂P = 1 := fun z ↦ by
    have hnn : 0 ≤ᵐ[P] fun ω ↦ (halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω : ℝ) -
        (halfLineRightEdge rate₁ 0 (m : ℝ) z ω : ℝ) := by
      filter_upwards [ae_halfLineRightEdge_bounds hr₁ (Nat.cast_nonneg m) z,
        ae_halfLineRightEdge_bounds hr₁ (Nat.cast_nonneg m) (z + 1)] with ω h1 h2
      have hle : halfLineRightEdge rate₁ 0 (m : ℝ) z ω ≤
          halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω := by
        rw [halfLineRightEdge_of_nonempty_bddAbove h1.1 h1.2.1,
          halfLineRightEdge_of_nonempty_bddAbove h2.1 h2.2.1]
        exact csSup_le_csSup h2.2.1 h1.1 (halfLineInfected_mono (by omega) _)
      have hleR : (halfLineRightEdge rate₁ 0 (m : ℝ) z ω : ℝ) ≤
          (halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω : ℝ) := by exact_mod_cast hle
      exact sub_nonneg.mpr hleR
    have hint : Integrable (fun ω ↦ (halfLineRightEdge rate₁ 0 (m : ℝ) (z + 1) ω : ℝ) -
        (halfLineRightEdge rate₁ 0 (m : ℝ) z ω : ℝ)) P :=
      (integrable_halfLineRightEdge hr₁ (Nat.cast_nonneg m) (z + 1)).sub
        (integrable_halfLineRightEdge hr₁ (Nat.cast_nonneg m) z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_sub (integrable_halfLineRightEdge hr₁ (Nat.cast_nonneg m) (z + 1))
        (integrable_halfLineRightEdge hr₁ (Nat.cast_nonneg m) z),
      integral_halfLineRightEdge_add hr₁ (Nat.cast_nonneg m) (z + 1),
      integral_halfLineRightEdge_add hr₁ (Nat.cast_nonneg m) z]
    push_cast
    have h1 : (∫ ω, (halfLineRightEdge rate₁ 0 (m : ℝ) 0 ω : ℝ) ∂P) + ((z : ℝ) + 1) -
        ((∫ ω, (halfLineRightEdge rate₁ 0 (m : ℝ) 0 ω : ℝ) ∂P) + (z : ℝ)) = 1 := by
      ring
    rw [h1, ENNReal.ofReal_one]
  have hlint_lhs : ∫⁻ p, ENNReal.ofReal (lhs p) ∂(P.prod P) =
      ENNReal.ofReal (Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))) := by
    have hae_E : (fun p : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
        (stepJumpEvent rate₁ δ k).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (X p.1, p.2)) =ᵐ[P.prod P]
        (stepJumpEvent rate₁ δ k).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      filter_upwards [hmp1.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ)),
        hmp2.quasiMeasurePreserving.ae (ae_mem_goodGraphicalSet (V := ℤ))] with p h1 h2
      have hE_iff := stepJumpEvent_truncate_fst_iff hr₁ hδ h1 h2 k
      by_cases hp : p ∈ stepJumpEvent rate₁ δ k
      · rw [Set.indicator_of_mem (hE_iff.mpr hp), Set.indicator_of_mem hp]
      · rw [Set.indicator_of_notMem (mt hE_iff.mp hp), Set.indicator_of_notMem hp]
    have hstep := lintegral_prod_indep_fst
      (measurable_truncateSample rate₁ ((k + 1 : ℕ) : ℝ≥0))
      (measurable_timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0))
      (indepFun_truncateSample_timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0))
      (measurePreserving_timeShiftSample rate₁ ((k + 1 : ℕ) : ℝ≥0))
      (measurable_hybridStepKernel rate₁ δ k m)
      (measurable_const.indicator (measurableSet_stepJumpEvent rate₁ δ k))
      (fun u ω₂ ↦ by
        dsimp only [hybridStepKernel]
        by_cases hE : (u, ω₂) ∈ stepJumpEvent rate₁ δ k
        · simp only [Set.indicator_of_mem hE]
          exact hint_diff_one (xk (u, ω₂))
        · simp only [Set.indicator_of_notMem hE, lintegral_const, zero_mul])
    calc ∫⁻ p, ENNReal.ofReal (lhs p) ∂(P.prod P)
        = ∫⁻ p, hybridStepKernel rate₁ δ k m (X p.1, p.2) (Y p.1) ∂(P.prod P) :=
          lintegral_congr_ae hae_F
      _ = ∫⁻ p, (stepJumpEvent rate₁ δ k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X p.1, p.2)
            ∂(P.prod P) := hstep
      _ = ∫⁻ p, (stepJumpEvent rate₁ δ k).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) p ∂(P.prod P) :=
          lintegral_congr_ae hae_E
      _ = (P.prod P) (stepJumpEvent rate₁ δ k) :=
          lintegral_indicator_one (measurableSet_stepJumpEvent rate₁ δ k)
      _ = ENNReal.ofReal (Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))) :=
          measure_stepJumpEvent_eq hr₁ hδ k
  have hrhs_nn : 0 ≤ᵐ[P.prod P] rhs := by
    filter_upwards [ae_hybridRightEdge_le_succ hr₁ hδ hkn] with p hle
    have hleR : (hybridRightEdge rate₁ δ n k p : ℝ) ≤
        (hybridRightEdge rate₁ δ n (k + 1) p : ℝ) := by
      exact_mod_cast hle
    exact sub_nonneg.mpr hleR
  have hle_lint : ∫⁻ p, ENNReal.ofReal (lhs p) ∂(P.prod P) ≤
      ∫⁻ p, ENNReal.ofReal (rhs p) ∂(P.prod P) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_hybrid_step_lower_bound hr₁ hδ hkn] with p hp
    exact ENNReal.ofReal_le_ofReal hp
  rw [hlint_lhs, ← ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn] at hle_lint
  have hreal := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hrhs_nn)).mp hle_lint
  have hsub : ∫ p, rhs p ∂(P.prod P) =
      (∫ p, (hybridRightEdge rate₁ δ n (k + 1) p : ℝ) ∂(P.prod P)) -
        (∫ p, (hybridRightEdge rate₁ δ n k p : ℝ) ∂(P.prod P)) :=
    integral_sub (integrable_hybridRightEdge hr₁ hδ hkn)
      (integrable_hybridRightEdge hr₁ hδ hkn.le)
  rw [hsub] at hreal
  exact hreal

theorem edgeSpeed_ge_of_add {rate₁ δ : ℝ} (hr₁ : 0 < rate₁) (hδ : 0 < δ)
    (hpos₁ : 0 < (contactGraphicalMeasure ℤ).real
      (globalSurvivalEvent intLineGraph rate₁ {0})) :
    Real.exp (-2 - rate₁) * (1 - Real.exp (-δ)) ≤ edgeSpeed (rate₁ + δ) := by
  let P := contactGraphicalMeasure ℤ
  let c := Real.exp (-2 - rate₁) * (1 - Real.exp (-δ))
  have hpos₂ : 0 < P.real (globalSurvivalEvent intLineGraph (rate₁ + δ) {0}) := by
    refine lt_of_lt_of_le hpos₁ ?_
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq,
      contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactTheta_mono le_rfl (by linarith) Finset.Subset.rfl
  have hbound : ∀ n : ℕ, 0 < n →
      c ≤ (∫ ω, (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0 ω : ℝ) ∂P) /
        (n : ℝ) := by
    intro n hn
    have hsum : (n : ℝ) * c ≤
        (∫ p, (hybridRightEdge rate₁ δ n n p : ℝ) ∂(P.prod P)) -
        (∫ p, (hybridRightEdge rate₁ δ n 0 p : ℝ) ∂(P.prod P)) := by
      have htele := Finset.sum_range_sub
        (fun k ↦ ∫ p, (hybridRightEdge rate₁ δ n k p : ℝ) ∂(P.prod P)) n
      rw [← htele]
      calc (n : ℝ) * c = ∑ _k ∈ Finset.range n, c := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n,
              ((∫ p, (hybridRightEdge rate₁ δ n (k + 1) p : ℝ) ∂(P.prod P)) -
               (∫ p, (hybridRightEdge rate₁ δ n k p : ℝ) ∂(P.prod P))) :=
            Finset.sum_le_sum fun k hk ↦
              integral_hybrid_step_ge hr₁ hδ (Finset.mem_range.mp hk)
    have h0_eq : ∫ p, (hybridRightEdge rate₁ δ n 0 p : ℝ) ∂(P.prod P) =
        ∫ ω, (halfLineRightEdge rate₁ 0 (n : ℝ) 0 ω : ℝ) ∂P := by
      have hae : (fun p ↦ (hybridRightEdge rate₁ δ n 0 p : ℝ)) =ᵐ[P.prod P]
          fun p ↦ (halfLineRightEdge rate₁ 0 (n : ℝ) 0 p.1 : ℝ) := by
        filter_upwards [ae_hybridRightEdge_zero_eq hr₁ hδ n] with p hp
        exact_mod_cast hp
      have hmp := MeasureTheory.measurePreserving_fst (μ := P) (ν := P)
      have hsm : AEStronglyMeasurable
          (fun ω ↦ (halfLineRightEdge rate₁ 0 (n : ℝ) 0 ω : ℝ)) P :=
        (integrable_halfLineRightEdge hr₁ (Nat.cast_nonneg n) 0).aestronglyMeasurable
      calc ∫ p, (hybridRightEdge rate₁ δ n 0 p : ℝ) ∂(P.prod P)
          = ∫ p, (halfLineRightEdge rate₁ 0 (n : ℝ) 0 p.1 : ℝ) ∂(P.prod P) :=
            integral_congr_ae hae
        _ = ∫ ω, (halfLineRightEdge rate₁ 0 (n : ℝ) 0 ω : ℝ)
              ∂(Measure.map Prod.fst (P.prod P)) :=
            (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsm)).symm
        _ = ∫ ω, (halfLineRightEdge rate₁ 0 (n : ℝ) 0 ω : ℝ) ∂P := by rw [hmp.map_eq]
    have hn_eq : ∫ p, (hybridRightEdge rate₁ δ n n p : ℝ) ∂(P.prod P) =
        ∫ ω, (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0 ω : ℝ) ∂P := by
      have hae : (fun p ↦ (hybridRightEdge rate₁ δ n n p : ℝ)) =ᵐ[P.prod P]
          fun p ↦ (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0
            (superposeSample rate₁ δ p.1 p.2) : ℝ) := by
        filter_upwards [ae_hybridRightEdge_self_eq hr₁ hδ n] with p hp
        exact_mod_cast hp
      have hmp : MeasurePreserving
          (fun z : ContactGraphicalSample ℤ × ContactGraphicalSample ℤ ↦
            superposeSample rate₁ δ z.1 z.2) (P.prod P) P :=
        measurePreserving_superposeSample (V := ℤ) hr₁ hδ
      have hsm : AEStronglyMeasurable
          (fun ω ↦ (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0 ω : ℝ)) P :=
        (integrable_halfLineRightEdge (add_pos hr₁ hδ)
          (Nat.cast_nonneg n) 0).aestronglyMeasurable
      calc ∫ p, (hybridRightEdge rate₁ δ n n p : ℝ) ∂(P.prod P)
          = ∫ p, (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0
              (superposeSample rate₁ δ p.1 p.2) : ℝ) ∂(P.prod P) :=
            integral_congr_ae hae
        _ = ∫ ω, (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0 ω : ℝ)
              ∂(Measure.map (fun z ↦ superposeSample rate₁ δ z.1 z.2) (P.prod P)) :=
            (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hsm)).symm
        _ = ∫ ω, (halfLineRightEdge (rate₁ + δ) 0 (n : ℝ) 0 ω : ℝ) ∂P := by
            rw [hmp.map_eq]
    rw [h0_eq, hn_eq] at hsum
    have hnn₁ : 0 ≤ ∫ ω, (halfLineRightEdge rate₁ 0 (n : ℝ) 0 ω : ℝ) ∂P :=
      integral_halfLineRightEdge_nonneg_of_pos_theta hr₁ hpos₁ n
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hnR]
    linarith
  have hlim := tendsto_integral_halfLineRightEdge_div (add_pos hr₁ hδ) hpos₂
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hbound)

theorem edgeSpeed_pos_of_contactCritRate_lt {rate : ℝ}
    (hrate : contactCritRate intLineGraph 0 < ENNReal.ofReal rate) :
    0 < edgeSpeed rate := by
  have hlt_top := contactCritRate_intLineGraph_lt_top 0
  have hhalf := half_le_contactCritRate_intLineGraph 0
  have hc_lt : (contactCritRate intLineGraph 0).toReal < rate :=
    (ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne).mp hrate
  have hc_ge : (1 : ℝ) / 2 ≤ (contactCritRate intLineGraph 0).toReal := by
    have h1 := ENNReal.toReal_mono hlt_top.ne hhalf
    simpa using h1
  let rate₁ := ((contactCritRate intLineGraph 0).toReal + rate) / 2
  let δ := (rate - (contactCritRate intLineGraph 0).toReal) / 2
  have hr₁ : 0 < rate₁ := by dsimp [rate₁]; linarith
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsum : rate₁ + δ = rate := by dsimp [rate₁, δ]; ring
  have hcrit₁ : contactCritRate intLineGraph 0 < ENNReal.ofReal rate₁ :=
    (ENNReal.lt_ofReal_iff_toReal_lt hlt_top.ne).mpr (by dsimp [rate₁]; linarith)
  have hpos₁ :
      0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate₁ {0}) := by
    rw [contactGraphicalMeasure_real_globalSurvivalEvent_singleton_eq]
    exact contactThetaVert_pos_of_contactCritRate_lt intLineGraph hr₁.le hcrit₁
  have hge := edgeSpeed_ge_of_add hr₁ hδ hpos₁
  rw [hsum] at hge
  have hpos_const : 0 < Real.exp (-2 - rate₁) * (1 - Real.exp (-δ)) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  exact lt_of_lt_of_le hpos_const hge

end StepJumpBound

end ProbabilityTheory
