/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.PartialInformation
public import PaperLib.Probability.Decision.BlackwellComparison

import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Blackwell Sufficiency and Finite-Alphabet Attainment of BROJA Unique Information

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module connects
BROJA unique information (`InformationTheory.brojaUniqueInfo`) and Blackwell sufficiency
(`ProbabilityTheory.IsBlackwellSufficient`) on standard Borel spaces and finite alphabets: general
standard-Borel vanishing under Markov-kernel stochastic degradation, finite-alphabet compactness
attainment of the BROJA infimum over `brojaCouplings`, exact finite-alphabet characterizations of
vanishing unique information via Markov degradation and Blackwell sufficiency, random-variable
specializations, and concrete `Bool` witnesses.

## Main results

* `InformationTheory.brojaUniqueInfo_eq_zero_of_exists_markovKernel`,
  `InformationTheory.brojaUniqueInfo_eq_zero_of_isBlackwellSufficient`,
  `InformationTheory.brojaUniqueInfoRV_eq_zero_of_isBlackwellSufficient`:
  vanishing unique information under Markov degradation and Blackwell sufficiency on standard Borel
  spaces.
* `InformationTheory.exists_mem_brojaCouplings_condMutualInfoMeasure_eq_brojaUniqueInfo`,
  `InformationTheory.exists_mem_brojaCouplings_toReal_condMutualInfoMeasure_eq_brojaUniqueInfoReal`:
  finite-alphabet compactness attainment of the BROJA infimum in `ℝ≥0∞` and `ℝ`.
* `InformationTheory.brojaUniqueInfo_eq_zero_iff_exists_markovKernel`,
  `InformationTheory.brojaUniqueInfo_eq_zero_iff_isBlackwellSufficient`,
  `InformationTheory.brojaUniqueInfoRV_eq_zero_iff_isBlackwellSufficient`:
  exact finite-alphabet characterizations of vanishing unique information via Markov degradation and
  Blackwell sufficiency.
* `InformationTheory.exists_bool_blackwellSufficient_brojaUniqueInfo_zero_and_pos`:
  non-degenerate `Bool` witnesses for Blackwell sufficiency and its failure.

## References

* D. Blackwell, "Comparison of experiments," in *Proceedings of the Second Berkeley Symposium on
  Mathematical Statistics and Probability*, pp. 93--102, 1951.
  DOI: `10.1525/9780520411586-009`.
* D. Blackwell, "Equivalent comparisons of experiments,"
  *Ann. Math. Statist.* 24(2):265--272, 1953. DOI: `10.1214/aoms/1177729032`.
* N. Bertschinger, J. Rauh, E. Olbrich, J. Jost, and N. Ay, "Quantifying unique information,"
  *Entropy* 16(4):2161--2183, 2014. DOI: `10.3390/e16042161`.

## Tags

information theory, unique information, Blackwell sufficiency, BROJA,
partial information decomposition
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Private Helpers -/

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

private lemma map_fst_eq_fst {Y A B W : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace W] (P : Measure (Y × A × B))
    {g : Y × A × B → Y × W} (hg : Measurable g) (h1 : ∀ p, (g p).1 = p.1) :
    (P.map g).fst = P.fst := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hg]
  congr 1; funext p; exact h1 p

private lemma map_triple_proj {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    {f : α × β × γ → δ} (hf : Measurable f) :
    (P.map fun ω ↦ (Y ω, A ω, B ω)).map f = P.map fun ω ↦ f (Y ω, A ω, B ω) :=
  AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hY.prodMk (hA.prodMk hB))

private lemma map_compProd_fst_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {f : X → Z} (hf : Measurable f) : (μ ⊗ₘ κ).map (fun q : X × Y ↦ f q.1) = μ.map f := by
  ext s hs
  have hcomp : Measurable fun q : X × Y ↦ f q.1 := hf.comp measurable_fst
  rw [Measure.map_apply hcomp hs, Measure.map_apply hf hs, Measure.compProd_apply (hcomp hs)]
  refine (lintegral_congr fun x ↦ ?_).trans (lintegral_indicator_one (hf hs))
  by_cases hx : f x ∈ s
  · rw [show Prod.mk x ⁻¹' ((fun q : X × Y ↦ f q.1) ⁻¹' s) = Set.univ by ext; simp [hx]]
    simp [hx]
  · rw [show Prod.mk x ⁻¹' ((fun q : X × Y ↦ f q.1) ⁻¹' s) = ∅ by ext; simp [hx]]
    simp [hx]

private lemma condKernel_congr {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] {μ₁ μ₂ : Measure (X × W)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    μ₁.condKernel = μ₂.condKernel := by subst h; rfl

private lemma condMutualInfoRV_compProd_comap_fst_eq_zero {Z X W : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (Q : Measure (Z × X)) [IsProbabilityMeasure Q] (κ : Kernel Z W) [IsMarkovKernel κ] :
    condMutualInfoRV (fun q : (Z × X) × W ↦ q.1.2) (fun q ↦ q.2) (fun q ↦ q.1.1)
      (Q ⊗ₘ Kernel.comap κ Prod.fst measurable_fst) = 0 := by
  let μ := Q ⊗ₘ Kernel.comap κ Prod.fst measurable_fst
  let ρ := μ.map fun q : (Z × X) × W ↦ (q.1.1, (q.1.2, q.2))
  have : IsProbabilityMeasure ρ := isProb_map (by fun_prop)
  have hfst : ρ.fst = Q.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact map_compProd_fst_comp Q _ measurable_fst
  let η : Kernel Z (X × W) := Kernel.prod Q.condKernel κ
  have hdis : ρ = ρ.fst ⊗ₘ η := by
    rw [hfst]; ext s hs
    have hψ : Measurable fun q : (Z × X) × W ↦ (q.1.1, (q.1.2, q.2)) := by fun_prop
    rw [Measure.map_apply hψ hs, Measure.compProd_apply hs, Measure.compProd_apply (hψ hs)]
    conv_lhs => rw [← Q.disintegrate Q.condKernel]
    rw [Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hψ hs))]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    exact lintegral_congr fun x ↦ by rw [Kernel.comap_apply]; rfl
  have hae := eq_condKernel_of_measure_eq_compProd η hdis
  rw [condMutualInfoRV_def]
  exact (lintegral_congr_ae (hae.mono fun z hz ↦ by
    rw [← hz, Kernel.prod_apply, mutualInfo_prod])).trans lintegral_zero

/-! ### Section 1: General Standard-Borel Blackwell Sufficiency -/

section BlackwellGeneral

variable {Y A B Ω α β γ : Type*}
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]

/-- General standard-Borel sufficient condition for vanishing unique information: if $P_{Y,A}$
arises by composing $P_{B \mid Y}$ with a Markov kernel $M : \mathrm{Kernel}\; B\; A$, then
$\mathrm{UI}_P(Y : A \setminus B) = 0$. -/
theorem brojaUniqueInfo_eq_zero_of_exists_markovKernel (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] (M : Kernel B A) [IsMarkovKernel M]
    (hdeg : P.map (fun p ↦ (p.1, p.2.1)) =
      P.fst ⊗ₘ (M ∘ₖ (P.map fun p ↦ (p.1, p.2.2)).condKernel)) : brojaUniqueInfo P = 0 := by
  -- Step 1: Extend the swapped `(Y, B)` marginal along `M` and push forward to `Y × A × B`.
  let PYB := P.map fun p : Y × A × B ↦ (p.1, p.2.2)
  let PYB_swap := PYB.map Prod.swap
  have : IsProbabilityMeasure PYB := isProb_map (by fun_prop)
  have : IsProbabilityMeasure PYB_swap := isProb_map measurable_swap.aemeasurable
  have hfstB : PYB.fst = P.fst := map_fst_eq_fst P (by fun_prop) fun _ ↦ rfl
  let κ : Kernel (B × Y) A := Kernel.comap M Prod.fst measurable_fst
  let μ : Measure ((B × Y) × A) := PYB_swap ⊗ₘ κ
  let φ : (B × Y) × A → Y × A × B := fun q ↦ (q.1.2, q.2, q.1.1)
  have hφ : Measurable φ :=
    measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst)
  let Q : Measure (Y × A × B) := μ.map φ
  have : IsProbabilityMeasure Q := isProb_map hφ.aemeasurable
  -- Step 2: Verify that `Q` preserves both the `(Y, B)` and `(Y, A)` marginals of `P`.
  have hQB : Q.map (fun p ↦ (p.1, p.2.2)) = PYB := by
    rw [Measure.map_map (by fun_prop) hφ]
    change μ.map (fun q : (B × Y) × A ↦ Prod.swap q.1) = PYB
    rw [map_compProd_fst_comp PYB_swap _ measurable_swap,
      Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have hQA : Q.map (fun p ↦ (p.1, p.2.1)) = P.map (fun p ↦ (p.1, p.2.1)) := by
    rw [hdeg, Measure.map_map (by fun_prop) hφ, ← hfstB]
    ext s hs
    have hψ : Measurable fun q : (B × Y) × A ↦ (q.1.2, q.2) := by fun_prop
    change (μ.map fun q : (B × Y) × A ↦ (q.1.2, q.2)) s = _
    rw [Measure.map_apply hψ hs, Measure.compProd_apply (hψ hs), Measure.compProd_apply hs]
    have hswap_eq : PYB_swap = (PYB.fst ⊗ₘ PYB.condKernel).map Prod.swap := by
      rw [PYB.disintegrate PYB.condKernel]
    let g : B × Y → ℝ≥0∞ :=
      fun p ↦ κ p (Prod.mk p ⁻¹' ((fun q : (B × Y) × A ↦ (q.1.2, q.2)) ⁻¹' s))
    have hg : Measurable g := Kernel.measurable_kernel_prodMk_left (hψ hs)
    change ∫⁻ p, g p ∂PYB_swap = _
    rw [hswap_eq, lintegral_map hg measurable_swap,
      Measure.lintegral_compProd (show Measurable fun a : Y × B ↦ g a.swap from
        hg.comp measurable_swap)]
    refine lintegral_congr fun y ↦ ?_
    rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
    exact lintegral_congr fun b ↦ by dsimp [g, κ]; rfl
  -- Step 3: Conditional independence under `Q` yields `I_Q(Y; A | B) = 0`, bounding `UI`.
  have hQ_cmi : condMutualInfoMeasure Q = 0 := by
    have h0 := condMutualInfoRV_compProd_comap_fst_eq_zero PYB_swap M
    rwa [← condMutualInfoMeasure_map_eq_condMutualInfoRV (P := μ)
      (Y' := fun q : (B × Y) × A ↦ q.1.2) (A' := fun q ↦ q.2) (B' := fun q ↦ q.1.1)
      (by fun_prop) (by fun_prop) (by fun_prop)] at h0
  rw [← le_zero_iff]
  exact (brojaUniqueInfo_le_of_mem_brojaCouplings
    (mem_brojaCouplings_iff.2 ⟨inferInstance, hQA, hQB⟩)).trans (le_of_eq hQ_cmi)

/-- If the $B$-channel is Blackwell sufficient for the $A$-channel, then
$\mathrm{UI}_P(Y : A \setminus B) = 0$. -/
theorem brojaUniqueInfo_eq_zero_of_isBlackwellSufficient (P : Measure (Y × A × B))
    [IsProbabilityMeasure P]
    (hB : ProbabilityTheory.IsBlackwellSufficient
      (P.map fun p ↦ (p.1, p.2.2)).condKernel (P.map fun p ↦ (p.1, p.2.1)).condKernel) :
    brojaUniqueInfo P = 0 := by
  rcases ProbabilityTheory.isBlackwellSufficient_iff.1 hB with ⟨M, _, hcomp⟩
  have : IsProbabilityMeasure (P.map fun p : Y × A × B ↦ (p.1, p.2.1)) := isProb_map (by fun_prop)
  have hfstA : (P.map fun p : Y × A × B ↦ (p.1, p.2.1)).fst = P.fst :=
    map_fst_eq_fst P (by fun_prop) fun _ ↦ rfl
  refine brojaUniqueInfo_eq_zero_of_exists_markovKernel P M ?_
  rw [← hcomp, ← hfstA, (P.map fun p ↦ (p.1, p.2.1)).disintegrate _]

/-- Random-variable form: if $P_{B \mid Y}$ is Blackwell sufficient for $P_{A \mid Y}$, then
$\mathrm{UI}_P(Y : A \setminus B) = 0$. -/
theorem brojaUniqueInfoRV_eq_zero_of_isBlackwellSufficient {Y : Ω → α} {A : Ω → β} {B : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P)
    (hsuff : ProbabilityTheory.IsBlackwellSufficient
      (P.map fun ω ↦ (Y ω, B ω)).condKernel (P.map fun ω ↦ (Y ω, A ω)).condKernel) :
    brojaUniqueInfoRV Y A B P = 0 := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  have hYA := map_triple_proj hY hA hB (f := fun p : α × β × γ ↦ (p.1, p.2.1)) (by fun_prop)
  have hYB := map_triple_proj hY hA hB (f := fun p : α × β × γ ↦ (p.1, p.2.2)) (by fun_prop)
  rw [brojaUniqueInfoRV_def]
  apply brojaUniqueInfo_eq_zero_of_isBlackwellSufficient
  rwa [condKernel_congr hYA, condKernel_congr hYB]

end BlackwellGeneral

/-! ### Section 2: Finite-Alphabet Compactness Attainment and Blackwell Equivalence -/

section FiniteAttainmentAndBlackwell

private lemma measureReal_map_singleton_eq_sum_range {S T F : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype F]
    (Q : Measure S) [IsFiniteMeasure Q] {f : S → T} (hf : Measurable f) (z : T)
    (g : F → S) (hg : Function.Injective g) (hpre : f ⁻¹' {z} = Set.range g) :
    (Q.map f).real {z} = ∑ i : F, Q.real {g i} := by
  classical
  have hset : f ⁻¹' ({z} : Set T) = ((Finset.univ.image g : Finset S) : Set S) := by
    simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hpre
  rw [Measure.real, Measure.map_apply hf (measurableSet_singleton z), hset,
    ← sum_measure_singleton, Finset.sum_image (fun _ _ _ _ h ↦ hg h),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top Q _]
  rfl

private lemma measureReal_singleton_sum_YAB {Y A B : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) [IsFiniteMeasure Q] :
    (∀ y a, (Q.map fun p ↦ (p.1, p.2.1)).real {(y, a)} = ∑ b : B, Q.real {(y, a, b)}) ∧
      (∀ y b, (Q.map fun p ↦ (p.1, p.2.2)).real {(y, b)} = ∑ a : A, Q.real {(y, a, b)}) := by
  refine ⟨fun y a ↦ ?_, fun y b ↦ ?_⟩
  · refine measureReal_map_singleton_eq_sum_range Q (by fun_prop) (y, a)
      (fun b ↦ (y, a, b)) (fun _ _ h ↦ by simpa using h) ?_
    ext ⟨y', a', b'⟩; simp [eq_comm]
  · refine measureReal_map_singleton_eq_sum_range Q (by fun_prop) (y, b)
      (fun a ↦ (y, a, b)) (fun _ _ h ↦ by simpa using h) ?_
    ext ⟨y', a', b'⟩; simp [eq_comm]

private def measureOfWeights {S : Type*} [Fintype S] [MeasurableSpace S] (q : S → ℝ) : Measure S :=
  ∑ s : S, ENNReal.ofReal (q s) • Measure.dirac s

private lemma measureOfWeights_real_singleton {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (s : S) :
    (measureOfWeights q).real {s} = q s := by
  classical
  have h1 : measureOfWeights q {s} = ENNReal.ofReal (q s) := by
    have hs : measureOfWeights q {s} = ∑ t : S, ENNReal.ofReal (q t) * Measure.dirac t {s} := by
      simp [measureOfWeights]
    rw [hs, Finset.sum_eq_single s]
    · simp
    · intro t _ ht; simp [Measure.dirac_apply' _ (measurableSet_singleton s), ht]
    · simp
  rw [Measure.real, h1, ENNReal.toReal_ofReal (hq s)]

private lemma isProb_measureOfWeights {S : Type*} [Fintype S] [MeasurableSpace S] {q : S → ℝ}
    (hq0 : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) : IsProbabilityMeasure (measureOfWeights q) := by
  refine ⟨?_⟩
  calc measureOfWeights q Set.univ
      = ∑ s : S, ENNReal.ofReal (q s) := by simp [measureOfWeights]
    _ = ENNReal.ofReal (∑ s : S, q s) := (ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hq0 s).symm
    _ = 1 := by rw [hq1, ENNReal.ofReal_one]

private def cmiWeightFn {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    (q : Y × A × B → ℝ) : ℝ :=
  (∑ yb : Y × B, Real.negMulLog (∑ a : A, q (yb.1, a, yb.2))) +
    (∑ ab : A × B, Real.negMulLog (∑ y : Y, q (y, ab.1, ab.2))) -
    (∑ s : Y × A × B, Real.negMulLog (q s)) -
    (∑ b : B, Real.negMulLog (∑ ya : Y × A, q (ya.1, ya.2, b)))

private lemma continuous_cmiWeightFn {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B] :
    Continuous (cmiWeightFn (Y := Y) (A := A) (B := B)) := by
  unfold cmiWeightFn
  fun_prop

private def brojaSimplex {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    (mYA : Y × A → ℝ) (mYB : Y × B → ℝ) : Set (Y × A × B → ℝ) :=
  {q | (∀ s, 0 ≤ q s) ∧ (∑ s, q s = 1) ∧
    (∀ y a, ∑ b : B, q (y, a, b) = mYA (y, a)) ∧
    (∀ y b, ∑ a : A, q (y, a, b) = mYB (y, b))}

private lemma isCompact_brojaSimplex {Y A B : Type*} [Fintype Y] [Fintype A] [Fintype B]
    (mYA : Y × A → ℝ) (mYB : Y × B → ℝ) : IsCompact (brojaSimplex mYA mYB) := by
  have hsub : brojaSimplex mYA mYB ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun q hq s _ ↦
    ⟨hq.1 s, hq.2.1 ▸ Finset.single_le_sum (fun t _ ↦ hq.1 t) (Finset.mem_univ s)⟩
  have hc1 : IsClosed {q : Y × A × B → ℝ | ∀ s, 0 ≤ q s} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
  have hc2 : IsClosed {q : Y × A × B → ℝ | ∑ s, q s = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc3 : IsClosed {q : Y × A × B → ℝ | ∀ y a, ∑ b : B, q (y, a, b) = mYA (y, a)} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun y ↦ ?_; rw [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_eq (by fun_prop) continuous_const
  have hc4 : IsClosed {q : Y × A × B → ℝ | ∀ y b, ∑ a : A, q (y, a, b) = mYB (y, b)} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun y ↦ ?_; rw [Set.ofPred_forall]
    exact isClosed_iInter fun b ↦ isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (hc1.inter (hc2.inter (hc3.inter hc4))) hsub

private lemma cmi_real_eq_weight_formula {Y A B : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) [IsProbabilityMeasure Q] :
    cmiWeightFn (fun s ↦ Q.real {s}) = (condMutualInfoMeasure Q).toReal := by
  classical
  dsimp [cmiWeightFn]
  rw [toReal_condMutualInfoMeasure_eq_condMutualInfoRVReal Q,
    condMutualInfoRVReal_eq_joint measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
      measurable_snd.snd.aemeasurable]
  simp only [shannonEntropyRVReal_def, shannonEntropyReal_def]
  have h1 : ∑ yb : Y × B, Real.negMulLog (∑ a : A, Q.real {(yb.1, a, yb.2)}) =
      ∑ yb : Y × B, Real.negMulLog ((Q.map fun p : Y × A × B ↦ (p.1, p.2.2)).real {yb}) :=
    Finset.sum_congr rfl fun ⟨y, b⟩ _ ↦ by rw [(measureReal_singleton_sum_YAB Q).2 y b]
  have h2 : ∑ ab : A × B, Real.negMulLog (∑ y : Y, Q.real {(y, ab.1, ab.2)}) =
      ∑ ab : A × B, Real.negMulLog ((Q.map fun p : Y × A × B ↦ (p.2.1, p.2.2)).real {ab}) :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
      congr 1
      refine (measureReal_map_singleton_eq_sum_range Q (by fun_prop) (a, b)
        (fun y ↦ (y, a, b)) (fun _ _ h ↦ by simpa using h) ?_).symm
      ext ⟨y', a', b'⟩; simp [eq_comm]
  have h3 : ∑ s : Y × A × B, Real.negMulLog (Q.real {s}) =
      ∑ t : (Y × A) × B,
        Real.negMulLog ((Q.map fun p : Y × A × B ↦ ((p.1, p.2.1), p.2.2)).real {t}) := by
    rw [← shannonEntropyReal_def, ← shannonEntropyReal_def]
    exact (shannonEntropyReal_map_equiv MeasurableEquiv.prodAssoc.symm Q).symm
  have h4 : ∑ b : B, Real.negMulLog (∑ ya : Y × A, Q.real {(ya.1, ya.2, b)}) =
      ∑ b : B, Real.negMulLog ((Q.map fun p : Y × A × B ↦ p.2.2).real {b}) :=
    Finset.sum_congr rfl fun b _ ↦ by
      congr 1
      refine (measureReal_map_singleton_eq_sum_range Q (by fun_prop) b
        (fun ya : Y × A ↦ (ya.1, ya.2, b))
        (fun ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
        ?_).symm
      ext ⟨y', a', b'⟩; simp [eq_comm]
  rw [h1, h2, h3, h4]

private def discreteCondKernel {Y A B : Type*}
    [MeasurableSpace Y] [Fintype A] [MeasurableSpace A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) (a₀ : A) : Kernel B A where
  toFun b :=
    if (Q.map fun p ↦ p.2.2) {b} = 0 then Measure.dirac a₀
    else ∑ a : A, (((Q.map fun p ↦ p.2.2) {b})⁻¹ *
      (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a)}) • Measure.dirac a
  measurable' := Measurable.of_discrete

private lemma isMarkovKernel_discreteCondKernel {Y A B : Type*}
    [MeasurableSpace Y] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) [IsFiniteMeasure Q] (a₀ : A) :
    IsMarkovKernel (discreteCondKernel Q a₀) := by
  classical
  refine ⟨fun b ↦ ⟨?_⟩⟩
  dsimp [discreteCondKernel]
  split_ifs with hb
  · simp
  · have heval :
        (∑ a : A, (((Q.map fun p ↦ p.2.2) {b})⁻¹ *
            (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a)}) • Measure.dirac a) Set.univ =
          ((Q.map fun p ↦ p.2.2) {b})⁻¹ *
            ∑ a : A, (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a)} := by
      simp [Finset.mul_sum]
    have hsum : ∑ a : A, (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a)} =
        (Q.map fun p ↦ p.2.2) {b} := by
      have hmBA : Measurable fun p : Y × A × B ↦ (p.2.2, p.2.1) := by fun_prop
      have hset : (fun p : Y × A × B ↦ p.2.2) ⁻¹' ({b} : Set B) =
          ⋃ a : A, (fun p : Y × A × B ↦ (p.2.2, p.2.1)) ⁻¹' ({(b, a)} : Set (B × A)) := by
        ext ⟨y, a, b'⟩; simp [eq_comm]
      have hdisj : Pairwise fun a₁ a₂ : A ↦ Disjoint
          ((fun p : Y × A × B ↦ (p.2.2, p.2.1)) ⁻¹' ({(b, a₁)} : Set (B × A)))
          ((fun p : Y × A × B ↦ (p.2.2, p.2.1)) ⁻¹' ({(b, a₂)} : Set (B × A))) :=
        fun a₁ a₂ hne ↦ Set.disjoint_left.2 fun p h1 h2 ↦
          hne ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
      rw [Measure.map_apply (μ := Q) (by fun_prop) (measurableSet_singleton b), hset,
        measure_iUnion hdisj fun a ↦ hmBA (measurableSet_singleton _), tsum_fintype]
      exact Finset.sum_congr rfl fun a _ ↦
        Measure.map_apply (μ := Q) hmBA (measurableSet_singleton (b, a))
    rw [heval, hsum, ENNReal.inv_mul_cancel hb (measure_ne_top _ _)]

private lemma discreteCondKernel_apply_singleton_of_ne_zero {Y A B : Type*}
    [MeasurableSpace Y] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) (a₀ : A) {b : B} (a : A)
    (hb : (Q.map fun p ↦ p.2.2) {b} ≠ 0) :
    discreteCondKernel Q a₀ b {a} =
      ((Q.map fun p ↦ p.2.2) {b})⁻¹ * (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a)} := by
  classical
  dsimp [discreteCondKernel]
  rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim]
  have heval :
      (∑ a' : A, (((Q.map fun p ↦ p.2.2) {b})⁻¹ *
          (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a')}) • Measure.dirac a') {a} =
        ∑ a' : A, (((Q.map fun p ↦ p.2.2) {b})⁻¹ *
          (Q.map fun p ↦ (p.2.2, p.2.1)) {(b, a')}) * Measure.dirac a' {a} := by
    simp
  rw [heval, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [Measure.dirac_apply' _ (measurableSet_singleton a), ha']
  · simp

/-- **Finite-alphabet compactness attainment**: on finite nonempty alphabets, the BROJA infimum
$\mathrm{UI}_P(Y : A \setminus B)$ is attained by a probability coupling $Q \in \Delta_P$. -/
theorem exists_mem_brojaCouplings_condMutualInfoMeasure_eq_brojaUniqueInfo {Y A B : Type*}
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    ∃ (Q : Measure (Y × A × B)) (_ : IsProbabilityMeasure Q),
      Q ∈ brojaCouplings P ∧ condMutualInfoMeasure Q = brojaUniqueInfo P := by
  classical
  cases nonempty_fintype Y; cases nonempty_fintype A; cases nonempty_fintype B
  -- Step 1: Identify couplings with the compact simplex `brojaSimplex mYA mYB` and minimize.
  let mYA : Y × A → ℝ := fun s ↦ (P.map fun p : Y × A × B ↦ (p.1, p.2.1)).real {s}
  let mYB : Y × B → ℝ := fun s ↦ (P.map fun p : Y × A × B ↦ (p.1, p.2.2)).real {s}
  have hsum_one : ∀ Q : Measure (Y × A × B), [IsProbabilityMeasure Q] →
      ∑ s : Y × A × B, Q.real {s} = 1 := fun Q _ ↦ by
    change ∑ s : Y × A × B, (Q {s}).toReal = 1
    rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top Q _, sum_measure_singleton]; simp
  have hqP_mem : (fun s ↦ P.real {s}) ∈ brojaSimplex mYA mYB :=
    ⟨fun _ ↦ measureReal_nonneg, hsum_one P,
      fun y a ↦ ((measureReal_singleton_sum_YAB P).1 y a).symm,
      fun y b ↦ ((measureReal_singleton_sum_YAB P).2 y b).symm⟩
  obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
    (isCompact_brojaSimplex mYA mYB).exists_isMinOn ⟨_, hqP_mem⟩ continuous_cmiWeightFn.continuousOn
  -- Step 2: Reconstruct the minimizing measure `QStar` and verify `QStar ∈ brojaCouplings P`.
  let QStar : Measure (Y × A × B) := measureOfWeights qStar
  have : IsProbabilityMeasure QStar := isProb_measureOfWeights hqStar_mem.1 hqStar_mem.2.1
  have hQStar_mem : QStar ∈ brojaCouplings P := by
    rw [mem_brojaCouplings_iff]; refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.ext_iff_singleton]; intro ⟨y, a⟩
      have hreal : (QStar.map fun p ↦ (p.1, p.2.1)).real {(y, a)} = mYA (y, a) := by
        rw [(measureReal_singleton_sum_YAB QStar).1 y a]
        have heq : ∀ b : B, QStar.real {(y, a, b)} = qStar (y, a, b) :=
          fun b ↦ measureOfWeights_real_singleton hqStar_mem.1 (y, a, b)
        simp_rw [heq]; exact hqStar_mem.2.2.1 y a
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal
    · rw [Measure.ext_iff_singleton]; intro ⟨y, b⟩
      have hreal : (QStar.map fun p ↦ (p.1, p.2.2)).real {(y, b)} = mYB (y, b) := by
        rw [(measureReal_singleton_sum_YAB QStar).2 y b]
        have heq : ∀ a : A, QStar.real {(y, a, b)} = qStar (y, a, b) :=
          fun a ↦ measureOfWeights_real_singleton hqStar_mem.1 (y, a, b)
        simp_rw [heq]; exact hqStar_mem.2.2.2 y b
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal
  -- Step 3: Transfer the real-valued minimality back to `ENNReal` conditional mutual information.
  refine ⟨QStar, inferInstance, hQStar_mem,
    le_antisymm ?_ (brojaUniqueInfo_le_of_mem_brojaCouplings hQStar_mem)⟩
  rw [brojaUniqueInfo_def]; refine le_iInf₂ fun Q hQ ↦ ?_
  rcases mem_brojaCouplings_iff.1 hQ with ⟨hQ_prob, hQ_YA, hQ_YB⟩
  have : IsProbabilityMeasure Q := hQ_prob
  have hq_mem : (fun s ↦ Q.real {s}) ∈ brojaSimplex mYA mYB :=
    ⟨fun _ ↦ measureReal_nonneg, hsum_one Q,
      fun y a ↦ by dsimp [mYA]; rw [← (measureReal_singleton_sum_YAB Q).1 y a, hQ_YA],
      fun y b ↦ by dsimp [mYB]; rw [← (measureReal_singleton_sum_YAB Q).2 y b, hQ_YB]⟩
  have hmin : cmiWeightFn qStar ≤ cmiWeightFn (fun s ↦ Q.real {s}) := hqStar_min hq_mem
  rw [← funext (measureOfWeights_real_singleton hqStar_mem.1)] at hmin
  have hmin' : (condMutualInfoMeasure QStar).toReal ≤ (condMutualInfoMeasure Q).toReal := by
    rwa [cmi_real_eq_weight_formula QStar, cmi_real_eq_weight_formula Q] at hmin
  exact (ENNReal.toReal_le_toReal (condMutualInfoMeasure_ne_top_of_fintype QStar)
    (condMutualInfoMeasure_ne_top_of_fintype Q)).1 hmin'

/-- Real-valued finite-alphabet attainment: `brojaUniqueInfoReal P` is attained by
`(condMutualInfoMeasure Q).toReal` for some probability coupling $Q \in \Delta_P$. -/
theorem exists_mem_brojaCouplings_toReal_condMutualInfoMeasure_eq_brojaUniqueInfoReal
    {Y A B : Type*}
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    ∃ (Q : Measure (Y × A × B)) (_ : IsProbabilityMeasure Q),
      Q ∈ brojaCouplings P ∧ (condMutualInfoMeasure Q).toReal = brojaUniqueInfoReal P := by
  obtain ⟨Q, hQprob, hQmem, hQeq⟩ :=
    exists_mem_brojaCouplings_condMutualInfoMeasure_eq_brojaUniqueInfo P
  exact ⟨Q, hQprob, hQmem, by rw [brojaUniqueInfoReal_def, hQeq]⟩

/-- **Finite-alphabet characterization of vanishing unique information**:
$\mathrm{UI}_P(Y : A \setminus B) = 0$ iff there is a Markov kernel $M : \mathrm{Kernel}\; B\; A$
degrading $P_{Y,B}$ into $P_{Y,A}$. -/
theorem brojaUniqueInfo_eq_zero_iff_exists_markovKernel {Y A B : Type*}
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    brojaUniqueInfo P = 0 ↔
      ∃ M : Kernel B A, IsMarkovKernel M ∧
        ∀ y a, (P.map fun p ↦ (p.1, p.2.1)) {(y, a)} =
          ∑ b : B, (P.map fun p ↦ (p.1, p.2.2)) {(y, b)} * M b {a} := by
  classical
  cases nonempty_fintype Y; cases nonempty_fintype A
  constructor
  · -- Step 1: Extract an attaining coupling `Q` with `I_Q(Y; A | B) = 0` and build `M`.
    intro h0
    obtain ⟨Q, hQprob, hQmem, hQcmi⟩ :=
      exists_mem_brojaCouplings_condMutualInfoMeasure_eq_brojaUniqueInfo P
    rw [h0] at hQcmi
    have hfac := (condMutualInfoRVReal_eq_zero_iff (P := Q)
      measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
      measurable_snd.snd.aemeasurable).1
      (by rw [← toReal_condMutualInfoMeasure_eq_condMutualInfoRVReal Q, hQcmi]; simp)
    obtain ⟨a₀⟩ := ‹Nonempty A›
    let QB : Measure B := Q.map fun p ↦ p.2.2
    let QBA : Measure (B × A) := Q.map fun p ↦ (p.2.2, p.2.1)
    let M : Kernel B A := discreteCondKernel Q a₀
    have hM_markov : IsMarkovKernel M := isMarkovKernel_discreteCondKernel Q a₀
    have hM_apply : ∀ b a, QB {b} ≠ 0 → M b {a} = (QB {b})⁻¹ * QBA {(b, a)} :=
      fun _ a hb ↦ discreteCondKernel_apply_singleton_of_ne_zero Q a₀ a hb
    -- Step 2: Match singleton marginals using the conditional-independence factorization `hfac`.
    refine ⟨M, hM_markov, fun y a ↦ ?_⟩
    rcases mem_brojaCouplings_iff.1 hQmem with ⟨_, hQ_YA, hQ_YB⟩
    rw [← hQ_YA, ← hQ_YB]
    have hreal_eq : (Q.map fun p : Y × A × B ↦ (p.1, p.2.1)).real {(y, a)} =
        ∑ b : B, (Q.map fun p : Y × A × B ↦ (p.1, p.2.2)).real {(y, b)} * (M b).real {a} := by
      rw [(measureReal_singleton_sum_YAB Q).1 y a]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb : QB {b} = 0
      · have hQyb0 : (Q.map fun p : Y × A × B ↦ (p.1, p.2.2)).real {(y, b)} = 0 := by
          have hsub : (fun p : Y × A × B ↦ (p.1, p.2.2)) ⁻¹' {(y, b)} ⊆
              (fun p : Y × A × B ↦ p.2.2) ⁻¹' {b} := fun p hp ↦ by
            simpa using congrArg Prod.snd hp
          have h0' : (Q.map fun p : Y × A × B ↦ (p.1, p.2.2)) {(y, b)} = 0 := by
            rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
            exact measure_mono_null hsub (by
              rwa [← Measure.map_apply (by fun_prop : Measurable fun p : Y × A × B ↦ p.2.2)
                (measurableSet_singleton b)])
          simp [Measure.real, h0']
        have hQyab0 : Q.real {(y, a, b)} = 0 := by
          have hle : Q.real {(y, a, b)} ≤
              (Q.map fun p : Y × A × B ↦ (p.1, p.2.2)).real {(y, b)} := by
            rw [(measureReal_singleton_sum_YAB Q).2 y b]
            exact Finset.single_le_sum (f := fun a' : A ↦ Q.real {(y, a', b)})
              (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ a)
          linarith [measureReal_nonneg (μ := Q) (s := {(y, a, b)})]
        rw [hQyab0, hQyb0, zero_mul]
      · have hfb := hfac y a b
        have h1 : Q.real ((fun p : Y × A × B ↦ p.1) ⁻¹' {y} ∩
            ((fun p ↦ p.2.1) ⁻¹' {a} ∩ (fun p ↦ p.2.2) ⁻¹' {b})) = Q.real {(y, a, b)} := by
          congr 1; ext ⟨y', a', b'⟩; simp [Prod.ext_iff]
        have h2 : Q.real ((fun p : Y × A × B ↦ p.2.2) ⁻¹' {b}) = QB.real {b} := by
          rw [Measure.real, Measure.real,
            Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
        have h3 : Q.real ((fun p : Y × A × B ↦ p.1) ⁻¹' {y} ∩
            (fun p ↦ p.2.2) ⁻¹' {b}) =
              (Q.map fun p : Y × A × B ↦ (p.1, p.2.2)).real {(y, b)} := by
          rw [Measure.real, Measure.real,
            Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
          congr 2; ext ⟨y', a', b'⟩; simp [Prod.ext_iff]
        have h4 : Q.real ((fun p : Y × A × B ↦ p.2.1) ⁻¹' {a} ∩
            (fun p ↦ p.2.2) ⁻¹' {b}) = QBA.real {(b, a)} := by
          rw [Measure.real, Measure.real,
            Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
          congr 2; ext ⟨y', a', b'⟩; simp [Prod.ext_iff, and_comm]
        rw [h1, h2, h3, h4] at hfb
        have hMb : (M b).real {a} = (QB.real {b})⁻¹ * QBA.real {(b, a)} := by
          rw [Measure.real, hM_apply b a hb, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
        have hQB_pos : QB.real {b} ≠ 0 := (ENNReal.toReal_pos hb (measure_ne_top _ _)).ne'
        rw [hMb]; exact mul_right_cancel₀ hQB_pos (by rw [hfb]; field_simp)
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.sum_ne_top.2 fun _ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simpa [Measure.real, ENNReal.toReal_mul] using hreal_eq
  · -- Converse: singleton degradation implies `P_{Y,A} = P_Y ⊗ (M ∘ P_{B | Y})`.
    rintro ⟨M, _, hdeg⟩
    refine brojaUniqueInfo_eq_zero_of_exists_markovKernel P M ?_
    rw [Measure.ext_iff_singleton]; intro ⟨y, a⟩
    have : IsProbabilityMeasure (P.map fun p : Y × A × B ↦ (p.1, p.2.2)) := isProb_map (by fun_prop)
    have hfstB : (P.map fun p : Y × A × B ↦ (p.1, p.2.2)).fst = P.fst :=
      map_fst_eq_fst P (by fun_prop) fun _ ↦ rfl
    rw [hdeg y a, Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype,
      Finset.sum_eq_single y]
    · rw [show Prod.mk y ⁻¹' ({(y, a)} : Set (Y × A)) = {a} by ext; simp,
        Kernel.comp_apply' _ _ _ (measurableSet_singleton a), lintegral_fintype, mul_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hy : P.fst {y} = 0
      · have h0 : (P.map fun p : Y × A × B ↦ (p.1, p.2.2)) {(y, b)} = 0 := by
          rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
          have hsub : (fun p : Y × A × B ↦ (p.1, p.2.2)) ⁻¹' {(y, b)} ⊆ Prod.fst ⁻¹' {y} :=
            fun p hp ↦ congrArg Prod.fst hp
          exact measure_mono_null hsub (by rwa [← Measure.fst_apply (measurableSet_singleton y)])
        simp [hy, h0]
      · have hy' : (P.map fun p : Y × A × B ↦ (p.1, p.2.2)).fst {y} ≠ 0 := by rwa [hfstB]
        rw [Measure.condKernel_apply_of_ne_zero hy', hfstB, Set.singleton_prod_singleton]
        calc (P.map fun p : Y × A × B ↦ (p.1, p.2.2)) {(y, b)} * M b {a}
            = M b {a} * (P.fst {y} * (P.fst {y})⁻¹ *
                (P.map fun p : Y × A × B ↦ (p.1, p.2.2)) {(y, b)}) := by
              rw [ENNReal.mul_inv_cancel hy (measure_ne_top _ _), one_mul, mul_comm]
          _ = P.fst {y} * (M b {a} *
                ((P.fst {y})⁻¹ * (P.map fun p : Y × A × B ↦ (p.1, p.2.2)) {(y, b)})) := by ring
    · intro y' _ hy'
      rw [show Prod.mk y' ⁻¹' ({(y, a)} : Set (Y × A)) = ∅ by ext a'; simp [hy'],
        measure_empty, zero_mul]
    · simp

/-- **Finite-alphabet Blackwell sufficiency equivalence**: when every target class has positive
marginal mass, $\mathrm{UI}_P(Y : A \setminus B) = 0$ iff $P_{B \mid Y}$ is Blackwell sufficient
for $P_{A \mid Y}$. -/
theorem brojaUniqueInfo_eq_zero_iff_isBlackwellSufficient {Y A B : Type*}
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] (hpos : ∀ y : Y, P.fst {y} ≠ 0) :
    brojaUniqueInfo P = 0 ↔
      ProbabilityTheory.IsBlackwellSufficient
        (P.map fun p ↦ (p.1, p.2.2)).condKernel (P.map fun p ↦ (p.1, p.2.1)).condKernel := by
  cases nonempty_fintype B
  refine ⟨fun h0 ↦ ?_, brojaUniqueInfo_eq_zero_of_isBlackwellSufficient P⟩
  obtain ⟨M, hM, hdeg⟩ := (brojaUniqueInfo_eq_zero_iff_exists_markovKernel P).1 h0
  rw [ProbabilityTheory.isBlackwellSufficient_iff]; refine ⟨M, hM, ?_⟩
  have : IsProbabilityMeasure (P.map fun p : Y × A × B ↦ (p.1, p.2.1)) := isProb_map (by fun_prop)
  have : IsProbabilityMeasure (P.map fun p : Y × A × B ↦ (p.1, p.2.2)) := isProb_map (by fun_prop)
  have hfstA : (P.map fun p : Y × A × B ↦ (p.1, p.2.1)).fst = P.fst :=
    map_fst_eq_fst P (by fun_prop) fun _ ↦ rfl
  have hfstB : (P.map fun p : Y × A × B ↦ (p.1, p.2.2)).fst = P.fst :=
    map_fst_eq_fst P (by fun_prop) fun _ ↦ rfl
  ext y : 1; rw [Measure.ext_iff_singleton]; intro a
  have hyA : (P.map fun p : Y × A × B ↦ (p.1, p.2.1)).fst {y} ≠ 0 := by rw [hfstA]; exact hpos y
  have hyB : (P.map fun p : Y × A × B ↦ (p.1, p.2.2)).fst {y} ≠ 0 := by rw [hfstB]; exact hpos y
  rw [Measure.condKernel_apply_of_ne_zero hyA, Set.singleton_prod_singleton, hfstA, hdeg y a,
    Kernel.comp_apply' _ _ _ (measurableSet_singleton a), lintegral_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Measure.condKernel_apply_of_ne_zero hyB, Set.singleton_prod_singleton, hfstB]; ring

/-- Random-variable form of the finite-alphabet Blackwell sufficiency equivalence. -/
theorem brojaUniqueInfoRV_eq_zero_iff_isBlackwellSufficient {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ] [Nonempty γ]
    {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hpos : ∀ y : α, (P.map Y) {y} ≠ 0) :
    brojaUniqueInfoRV Y A B P = 0 ↔
      ProbabilityTheory.IsBlackwellSufficient
        (P.map fun ω ↦ (Y ω, B ω)).condKernel (P.map fun ω ↦ (Y ω, A ω)).condKernel := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  have hYA := map_triple_proj hY hA hB (f := fun p : α × β × γ ↦ (p.1, p.2.1)) (by fun_prop)
  have hYB := map_triple_proj hY hA hB (f := fun p : α × β × γ ↦ (p.1, p.2.2)) (by fun_prop)
  have hfst : (P.map fun ω ↦ (Y ω, A ω, B ω)).fst = P.map Y := by
    rw [Measure.fst]; exact map_triple_proj hY hA hB measurable_fst
  rw [brojaUniqueInfoRV_def, brojaUniqueInfo_eq_zero_iff_isBlackwellSufficient _ (by rwa [hfst]),
    condKernel_congr hYA, condKernel_congr hYB]

/-- Non-degenerate `Bool` witnesses realizing both Blackwell-sufficient vanishing unique
information and failure of Blackwell sufficiency with positive unique information. -/
theorem exists_bool_blackwellSufficient_brojaUniqueInfo_zero_and_pos :
    (∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      (∀ y : Bool, P.fst {y} ≠ 0) ∧
      ProbabilityTheory.IsBlackwellSufficient
        (P.map fun p ↦ (p.1, p.2.2)).condKernel (P.map fun p ↦ (p.1, p.2.1)).condKernel ∧
      brojaUniqueInfo P = 0) ∧
    (∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      (∀ y : Bool, P.fst {y} ≠ 0) ∧
      ¬ ProbabilityTheory.IsBlackwellSufficient
        (P.map fun p ↦ (p.1, p.2.2)).condKernel (P.map fun p ↦ (p.1, p.2.1)).condKernel ∧
      0 < brojaUniqueInfoReal P) := by
  have hpos_unif : ∀ y : Bool, uniformBoolMeasure {y} ≠ 0 := fun y ↦ by
    rw [uniformBoolMeasure_singleton]; norm_num
  refine ⟨?_, ?_⟩
  · -- Step 1: `(y, y, y)` under `uniformBoolMeasure` has Blackwell sufficiency and `UI = 0`.
    let P : Measure (Bool × Bool × Bool) := uniformBoolMeasure.map fun y ↦ (y, y, y)
    have : IsProbabilityMeasure P := isProb_map (by fun_prop)
    have hfst : P.fst = uniformBoolMeasure := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
    have hU0 : brojaUniqueInfo P = 0 := by
      rw [← brojaUniqueInfoRV_def]
      exact brojaUniqueInfoRV_self_right measurable_id.aemeasurable measurable_id.aemeasurable
    refine ⟨P, inferInstance, fun y ↦ by rw [hfst]; exact hpos_unif y, ?_, hU0⟩
    exact (brojaUniqueInfo_eq_zero_iff_isBlackwellSufficient P
      (fun y ↦ by rw [hfst]; exact hpos_unif y)).1 hU0
  · -- Step 2: Witness `(y, y, false)` has `UI = log 2 > 0` and fails Blackwell sufficiency.
    let P : Measure (Bool × Bool × Bool) := uniformBoolMeasure.map fun y ↦ (y, y, false)
    have : IsProbabilityMeasure P := isProb_map (by fun_prop)
    have hfst : P.fst = uniformBoolMeasure := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
    have hQB : ∀ Q ∈ brojaCouplings P, Q.map (fun p : Bool × Bool × Bool ↦ (p.1, p.2.2)) =
        uniformBoolMeasure.prod (Measure.dirac false) := fun Q hQ ↦ by
      rcases mem_brojaCouplings_iff.1 hQ with ⟨_, _, hQ_YB⟩
      rw [hQ_YB, Measure.map_map (by fun_prop) (by fun_prop)]
      ext s hs
      have hm : Measurable fun y : Bool ↦ (y, false) := measurable_id.prodMk measurable_const
      change (uniformBoolMeasure.map fun y : Bool ↦ (y, false)) s = _
      rw [Measure.map_apply hm hs, Measure.prod_apply hs, ← lintegral_indicator_one (hm hs)]
      refine lintegral_congr fun y ↦ ?_
      rw [Measure.dirac_apply' false (measurable_prodMk_left hs)]; rfl
    have hQA_mi : mutualInfo (P.map fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)) =
        ENNReal.ofReal (Real.log 2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      change mutualInfo (uniformBoolMeasure.map fun y ↦ (y, y)) = _
      rw [← diagonalBoolMeasure_def]; exact mutualInfo_diagonalBoolMeasure
    have hU_eq : brojaUniqueInfo P = ENNReal.ofReal (Real.log 2) := le_antisymm
      ((brojaUniqueInfo_le_mutualInfo_fst P).trans_eq hQA_mi) <| by
        rw [brojaUniqueInfo_def]; refine le_iInf₂ fun Q hQ ↦ ?_
        rcases mem_brojaCouplings_iff.1 hQ with ⟨hQ_prob, hQ_YA, _⟩
        have : IsProbabilityMeasure Q := hQ_prob
        have hchain := mutualInfo_eq_add_condMutualInfoMeasure Q
        rw [hQB Q hQ, mutualInfo_prod, zero_add] at hchain
        rw [← hchain, ← hQA_mi, ← hQ_YA]
        exact mutualInfo_map_prodMap_le Q measurable_id measurable_fst
    have hpos_U : 0 < brojaUniqueInfoReal P := by
      rw [brojaUniqueInfoReal_def, hU_eq, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
      exact Real.log_pos one_lt_two
    refine ⟨P, inferInstance, fun y ↦ by rw [hfst]; exact hpos_unif y, ?_, hpos_U⟩
    intro hsuff
    have h0 := brojaUniqueInfo_eq_zero_of_isBlackwellSufficient P hsuff
    rw [brojaUniqueInfoReal_def, h0, ENNReal.toReal_zero] at hpos_U
    exact lt_irrefl 0 hpos_U

end FiniteAttainmentAndBlackwell

end InformationTheory
end
