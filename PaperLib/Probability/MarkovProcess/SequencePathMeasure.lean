module

public import PaperLib.Probability.MarkovProcess.DysonExpansion
public import PaperLib.Probability.MarkovProcess.JumpPathMeasure
public import PaperLib.Probability.MarkovProcess.SequenceEvolution
public import PaperLib.Probability.MonteCarlo.ImportanceSamplingExt
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sequence Jump-Path Space and Endpoint-Conditioned Path Measures

This module constructs the canonical single-site jump-path space `SeqJumpPath α n` and its
Lebesgue–counting reference measure `seqPathRefMeasure α n` for continuous-time Markov chains on
finite sequence spaces `Fin n → α`. For context-dependent sequence evolution models
(`ContextDependentRates α n`), we define the dependent-site and independent-site path densities
and endpoint-conditioned path measures, prove path-integral marginalization to the matrix
exponential transition probability, establish strict positivity of all transition probabilities
at positive horizon, and prove mutual absolute continuity between dependent-site and
independent-site endpoint-conditioned path measures. All theorems are proved under standard Lean
axioms.

## Main declarations

* `ProbabilityTheory.SeqJumpPath`, `ProbabilityTheory.seqPathRefMeasure`,
  `ProbabilityTheory.instSigmaFiniteSeqPathRefMeasure`,
  `ProbabilityTheory.lintegral_seqPathRefMeasure`,
  `ProbabilityTheory.integral_seqPathRefMeasure`: sequence jump-path space and reference measure.
* `ProbabilityTheory.seqState`, `ProbabilityTheory.SeqJumpPathAdmissible`,
  `ProbabilityTheory.hammingDist_le_length_of_seqJumpPathAdmissible`,
  `ProbabilityTheory.exists_site_eq_of_seqJumpPathAdmissible`,
  `ProbabilityTheory.toCTMCJumpPath`, `ProbabilityTheory.admissibleSeqPathEquivHammingOne`:
  sequence state trajectory, path admissibility, Hamming-distance lower bound, and canonical
  bijection with Hamming-1 CTMC jump paths.
* `ProbabilityTheory.dsmSeqPathDensity`, `ProbabilityTheory.dsmSeqPathDensity_eq_ctmcPathDensity`,
  `ProbabilityTheory.dsmSeqPathDensity_eq_summation_by_parts`,
  `ProbabilityTheory.integrable_dsmSeqPathDensity`,
  `ProbabilityTheory.integral_dsmSeqPathDensity_eq_exp_smul`,
  `ProbabilityTheory.exp_smul_dsmRateMatrix_pos`, `ProbabilityTheory.ismSeqPathDensity`,
  `ProbabilityTheory.dsmSeqPathMeasure`, `ProbabilityTheory.ismSeqPathMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_dsmSeqPathMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_ismSeqPathMeasure`,
  `ProbabilityTheory.dsmSeqPathDensity_eq_zero_iff`,
  `ProbabilityTheory.dsmSeqPathMeasure_ac_ismSeqPathMeasure`,
  `ProbabilityTheory.ismSeqPathMeasure_ac_dsmSeqPathMeasure`: path densities, marginalization,
  transition positivity, and mutually absolutely continuous endpoint-conditioned path measures.
* `ProbabilityTheory.exp_smul_dsmRateMatrix_twoSiteBoolModel_pos`,
  `ProbabilityTheory.isProbabilityMeasure_dsmSeqPathMeasure_twoSiteBoolModel`: concrete two-site
  binary witness.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

universe u

/-! ### 1. Sequence Jump-Path Space and Reference Measure -/

section SeqPathSpace

/-- The single-site jump-path space for sequences of length `n` over alphabet `α`: a path consists
of a jump count `m : ℕ`, jump times `t : Fin m → ℝ`, mutated sites `s : Fin m → Fin n`, and
post-jump site states `b : Fin m → α`. -/
abbrev SeqJumpPath (α : Type u) (n : ℕ) : Type u :=
  Σ m : ℕ, (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α)

private lemma measurable_sigmaMk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : Measurable (Sigma.mk i : β i → Sigma β) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs i

private lemma measurableEmbedding_sigmaMk {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : β i → Sigma β) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' := fun s hs ↦ by
    refine MeasurableSpace.measurableSet_iInf.mpr fun j ↦ ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases hji : j = i
    · subst hji
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · have hempty : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro y _ hy
        exact hji (congrArg Sigma.fst hy).symm
      rw [hempty]
      exact MeasurableSet.empty

private lemma measurable_from_sigma {ι γ : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [MeasurableSpace γ] {f : Sigma β → γ} (hf : ∀ i, Measurable fun x ↦ f ⟨i, x⟩) :
    Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun i ↦ hf i hs

/-- The canonical Lebesgue–counting reference measure on `SeqJumpPath α n`, summing
`volume × (Measure.count × Measure.count)` across all jump counts `m : ℕ`. -/
noncomputable def seqPathRefMeasure (α : Type u) (n : ℕ) [MeasurableSpace α] :
    Measure (SeqJumpPath α n) :=
  Measure.sum fun m : ℕ ↦
    ((volume : Measure (Fin m → ℝ)).prod
      ((Measure.count : Measure (Fin m → Fin n)).prod
        (Measure.count : Measure (Fin m → α)))).map (Sigma.mk m)

/-- Definitional unfolding of `seqPathRefMeasure`. -/
theorem seqPathRefMeasure_def (α : Type u) (n : ℕ) [MeasurableSpace α] :
    seqPathRefMeasure α n =
      Measure.sum fun m : ℕ ↦
        ((volume : Measure (Fin m → ℝ)).prod
          ((Measure.count : Measure (Fin m → Fin n)).prod
            (Measure.count : Measure (Fin m → α)))).map (Sigma.mk m) := by rfl

private lemma seqPathRefMeasure_apply_sigma_image {α : Type u} {n : ℕ} [MeasurableSpace α]
    (m : ℕ) {A : Set ((Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α))} (hA : MeasurableSet A) :
    seqPathRefMeasure α n ((Sigma.mk m : _ → SeqJumpPath α n) '' A) =
      ((volume : Measure (Fin m → ℝ)).prod
        ((Measure.count : Measure (Fin m → Fin n)).prod
          (Measure.count : Measure (Fin m → α)))) A := by
  have himg : MeasurableSet ((Sigma.mk m : _ → SeqJumpPath α n) '' A) :=
    (measurableEmbedding_sigmaMk m).measurableSet_image.mpr hA
  rw [seqPathRefMeasure_def, Measure.sum_apply _ himg, tsum_eq_single m]
  · rw [Measure.map_apply (measurable_sigmaMk m) himg,
      Set.preimage_image_eq _ sigma_mk_injective]
  · intro k hkm
    rw [Measure.map_apply (measurable_sigmaMk k) himg]
    have hempty : (Sigma.mk k : _ → SeqJumpPath α n) ⁻¹'
        ((Sigma.mk m : _ → SeqJumpPath α n) '' A) = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro q _ hq
      exact hkm (congrArg Sigma.fst hq).symm
    rw [hempty, measure_empty]

/-- On any countable discrete measurable alphabet `α`, `seqPathRefMeasure α n` is sigma-finite. -/
instance instSigmaFiniteSeqPathRefMeasure {α : Type u} {n : ℕ} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] : SigmaFinite (seqPathRefMeasure α n) := by
  let μ : (m : ℕ) → Measure ((Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α)) := fun m ↦
    (volume : Measure (Fin m → ℝ)).prod
      ((Measure.count : Measure (Fin m → Fin n)).prod
        (Measure.count : Measure (Fin m → α)))
  have _ : ∀ m : ℕ, SigmaFinite (μ m) := fun _ ↦ inferInstance
  let fss : (m : ℕ) → (μ m).FiniteSpanningSetsIn {s | MeasurableSet s} := fun m ↦
    (μ m).toFiniteSpanningSetsIn
  refine ⟨⟨{
    set := fun k ↦ (Sigma.mk k.unpair.1 : _ → SeqJumpPath α n) '' (fss k.unpair.1).set k.unpair.2
    set_mem := fun _ ↦ trivial
    finite := fun k ↦ by
      rw [seqPathRefMeasure_apply_sigma_image _ ((fss k.unpair.1).set_mem k.unpair.2)]
      exact (fss k.unpair.1).finite k.unpair.2
    spanning := by
      ext ⟨m, p⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hp : p ∈ ⋃ r, (fss m).set r := by rw [(fss m).spanning]; trivial
      rcases Set.mem_iUnion.mp hp with ⟨r, hr⟩
      refine ⟨Nat.pair m r, ?_⟩
      generalize hab : (Nat.pair m r).unpair = ab
      rw [Nat.unpair_pair] at hab
      subst hab
      exact ⟨p, hr, rfl⟩
  }⟩⟩

/-- Lebesgue integral decomposition with respect to `seqPathRefMeasure α n`. -/
theorem lintegral_seqPathRefMeasure {α : Type u} {n : ℕ} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : SeqJumpPath α n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f P ∂(seqPathRefMeasure α n) =
      ∑' m : ℕ, ∑ s : Fin m → Fin n, ∑ b : Fin m → α, ∫⁻ t, f ⟨m, t, s, b⟩ := by
  rw [seqPathRefMeasure_def, lintegral_sum_measure]
  congr 1
  ext m
  rw [(measurableEmbedding_sigmaMk m).lintegral_map]
  have hfm : Measurable (fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦ f ⟨m, p⟩) :=
    hf.comp (measurable_sigmaMk m)
  rw [lintegral_prod_symm _ hfm.aemeasurable]
  have hmeas_sb : Measurable (fun sb : (Fin m → Fin n) × (Fin m → α) ↦ ∫⁻ t, f ⟨m, t, sb⟩) :=
    Measurable.lintegral_prod_left' hfm
  rw [lintegral_prod _ hmeas_sb.aemeasurable]
  simp_rw [lintegral_count, tsum_fintype]

/-- Bochner integral decomposition with respect to `seqPathRefMeasure α n`. -/
theorem integral_seqPathRefMeasure {α : Type u} {n : ℕ} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {f : SeqJumpPath α n → ℝ}
    (hf : Integrable f (seqPathRefMeasure α n)) :
    ∫ P, f P ∂(seqPathRefMeasure α n) =
      ∑' m : ℕ, ∑ s : Fin m → Fin n, ∑ b : Fin m → α, ∫ t, f ⟨m, t, s, b⟩ := by
  rw [seqPathRefMeasure_def] at hf ⊢
  rw [integral_sum_measure hf]
  congr 1
  ext m
  let ν : Measure ((Fin m → Fin n) × (Fin m → α)) :=
    (Measure.count : Measure (Fin m → Fin n)).prod (Measure.count : Measure (Fin m → α))
  have hfm_map : Integrable f
      (((volume : Measure (Fin m → ℝ)).prod ν).map (Sigma.mk m)) :=
    hf.mono_measure (Measure.le_sum (fun k : ℕ ↦
      ((volume : Measure (Fin k → ℝ)).prod
        ((Measure.count : Measure (Fin k → Fin n)).prod
          (Measure.count : Measure (Fin k → α)))).map (Sigma.mk k)) m)
  have hfm : Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦ f ⟨m, p⟩)
      ((volume : Measure (Fin m → ℝ)).prod ν) :=
    (measurableEmbedding_sigmaMk m).integrable_map_iff.mp hfm_map
  rw [(measurableEmbedding_sigmaMk m).integral_map, integral_prod_symm _ hfm]
  have hsb : Integrable (fun sb : (Fin m → Fin n) × (Fin m → α) ↦ ∫ t, f ⟨m, t, sb⟩) ν :=
    hfm.integral_prod_right
  rw [integral_prod _ hsb]
  simp_rw [integral_count]

end SeqPathSpace

/-! ### 2. Sequence State Trajectory and Canonical Embedding -/

section SeqStateAndEmbedding

variable {α : Type u} {n : ℕ}

/-- The sequence of states along a single-site jump path starting from `x`, updating site `s j` to
`b j` at each jump `j : Fin m`. -/
def seqState (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) :
    Fin (m + 1) → (Fin n → α) :=
  Fin.induction x (fun j prev ↦ Function.update prev (s j) (b j))

/-- Definitional unfolding of `seqState`. -/
theorem seqState_def (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) :
    seqState x s b = Fin.induction x (fun j prev ↦ Function.update prev (s j) (b j)) := by rfl

/-- The initial state along `seqState x s b` is `x`. -/
@[simp]
theorem seqState_zero (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) :
    seqState x s b 0 = x := by
  simp [seqState_def]

/-- At jump `j`, `seqState x s b` updates site `s j` to `b j`. -/
@[simp]
theorem seqState_succ (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) (j : Fin m) :
    seqState x s b j.succ = Function.update (seqState x s b j.castSucc) (s j) (b j) := by
  simp [seqState_def]

/-- `seqState x s b` coincides with `Fin.cons x (fun j ↦ seqState x s b j.succ)`. -/
private lemma seqState_eq_finCons (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) :
    seqState x s b = Fin.cons (α := fun _ ↦ Fin n → α) x (fun j ↦ seqState x s b j.succ) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro j
    simp

/-- A sequence jump specification `(s, b)` is admissible from `x` to `y` if every jump strictly
changes the mutated site and the final state equals `y`. -/
def SeqJumpPathAdmissible (x y : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) : Prop :=
  (∀ j : Fin m, seqState x s b j.castSucc (s j) ≠ b j) ∧ seqState x s b (Fin.last m) = y

/-- Definitional unfolding of `SeqJumpPathAdmissible`. -/
theorem seqJumpPathAdmissible_def (x y : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α) :
    SeqJumpPathAdmissible x y s b ↔
      (∀ j : Fin m, seqState x s b j.castSucc (s j) ≠ b j) ∧
        seqState x s b (Fin.last m) = y := by rfl

/-- If site `i` is never mutated in `s`, then `seqState x s b k i = x i` for all `k`. -/
private lemma seqState_eq_of_forall_ne (x : Fin n → α) {m : ℕ} (s : Fin m → Fin n) (b : Fin m → α)
    {i : Fin n} (hi : ∀ j : Fin m, s j ≠ i) (k : Fin (m + 1)) :
    seqState x s b k i = x i := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    rw [seqState_succ, Function.update_of_ne (hi j).symm, ih]

/-- If `SeqJumpPathAdmissible x y s b` and `x i ≠ y i`, then site `i` must be mutated at some
step `j : Fin m`. -/
theorem exists_site_eq_of_seqJumpPathAdmissible {x y : Fin n → α} {m : ℕ}
    {s : Fin m → Fin n} {b : Fin m → α} (h : SeqJumpPathAdmissible x y s b)
    {i : Fin n} (hi : x i ≠ y i) : ∃ j : Fin m, s j = i := by
  by_contra hno
  push Not at hno
  have hlast := seqState_eq_of_forall_ne x s b hno (Fin.last m)
  rw [(seqJumpPathAdmissible_def x y s b).mp h |>.2] at hlast
  exact hi hlast.symm

/-- Every admissible single-site jump path from `x` to `y` has at least `hammingDist x y` jumps. -/
theorem hammingDist_le_length_of_seqJumpPathAdmissible [DecidableEq α] {x y : Fin n → α} {m : ℕ}
    {s : Fin m → Fin n} {b : Fin m → α} (h : SeqJumpPathAdmissible x y s b) :
    hammingDist x y ≤ m := by
  rw [hammingDist]
  have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i) ⊆ Finset.univ.image s := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases exists_site_eq_of_seqJumpPathAdmissible h hi.2 with ⟨j, rfl⟩
    exact Finset.mem_image_of_mem s (Finset.mem_univ j)
  calc (Finset.univ.filter (fun i : Fin n ↦ x i ≠ y i)).card
      ≤ (Finset.univ.image s).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

/-- Canonical embedding of a sequence jump path starting from `x` into `CTMCJumpPath (Fin n → α)`.
-/
def toCTMCJumpPath (x : Fin n → α) (P : SeqJumpPath α n) : CTMCJumpPath (Fin n → α) :=
  ⟨P.1, P.2.1, fun j ↦ seqState x P.2.2.1 P.2.2.2 j.succ⟩

/-- Definitional unfolding of `toCTMCJumpPath`. -/
theorem toCTMCJumpPath_def (x : Fin n → α) (P : SeqJumpPath α n) :
    toCTMCJumpPath x P = ⟨P.1, P.2.1, fun j ↦ seqState x P.2.2.1 P.2.2.2 j.succ⟩ := by rfl

private lemma hammingDist_update_self [DecidableEq α] {u : Fin n → α} {i : Fin n} {c : α}
    (h : u i ≠ c) : hammingDist u (Function.update u i c) = 1 := by
  rw [hammingDist]
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ u k ≠ Function.update u i c k) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hki : k = i
    · subst hki
      simp [h]
    · simp [hki]
  rw [hfilt, Finset.card_singleton]

private lemma existsUnique_site_of_hammingDist_eq_one [DecidableEq α] {u v : Fin n → α}
    (h : hammingDist u v = 1) : ∃! i : Fin n, u i ≠ v i := by
  rw [hammingDist, Finset.card_eq_one] at h
  rcases h with ⟨i, hi⟩
  refine ⟨i, ?_, ?_⟩
  · have : i ∈ Finset.univ.filter (fun k : Fin n ↦ u k ≠ v k) := by rw [hi]; simp
    exact (Finset.mem_filter.mp this).2
  · intro k hk
    have : k ∈ Finset.univ.filter (fun k : Fin n ↦ u k ≠ v k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hi, Finset.mem_singleton] at this
    exact this

private lemma eq_update_of_hammingDist_eq_one [DecidableEq α] {u v : Fin n → α} {i : Fin n}
    (h : hammingDist u v = 1) (hi : u i ≠ v i) : v = Function.update u i (v i) := by
  have huniq := existsUnique_site_of_hammingDist_eq_one h
  funext k
  by_cases hki : k = i
  · subst hki
    simp
  · rw [Function.update_of_ne hki]
    by_contra hne
    exact hki (huniq.unique (Ne.symm hne) hi)

/-- For fixed endpoints `x, y` and jump count `m`, the map
`(s, b) ↦ (fun j ↦ seqState x s b j.succ)` defines a bijection between admissible single-site jump
specifications and admissible CTMC state sequences whose consecutive jumps each have Hamming
distance `1`. -/
noncomputable def admissibleSeqPathEquivHammingOne [DecidableEq α] (x y : Fin n → α) (m : ℕ) :
    {sb : (Fin m → Fin n) × (Fin m → α) // SeqJumpPathAdmissible x y sb.1 sb.2} ≃
      {z : Fin m → (Fin n → α) //
        JumpStatesAdmissible x y z ∧
          ∀ j : Fin m, hammingDist (Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc)
            (Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ) = 1} where
  toFun := fun ⟨⟨s, b⟩, hsb⟩ ↦
    ⟨fun j ↦ seqState x s b j.succ, by
      have hsb' := (seqJumpPathAdmissible_def x y s b).mp hsb
      have hcons : Fin.cons (α := fun _ ↦ Fin n → α) x (fun j ↦ seqState x s b j.succ) =
          seqState x s b := (seqState_eq_finCons x s b).symm
      refine ⟨(jumpStatesAdmissible_def x y _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro j
        rw [hcons, seqState_succ]
        intro heq
        have hval := congrFun heq (s j)
        rw [Function.update_self] at hval
        exact hsb'.1 j hval.symm
      · rw [hcons]
        exact hsb'.2
      · intro j
        rw [hcons, seqState_succ]
        exact hammingDist_update_self (hsb'.1 j)⟩
  invFun := fun ⟨z, hz⟩ ↦
    let s : Fin m → Fin n := fun j ↦
      (existsUnique_site_of_hammingDist_eq_one (hz.2 j)).choose
    let b : Fin m → α := fun j ↦
      Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ (s j)
    ⟨(s, b), by
      have hs_ne : ∀ j : Fin m,
          Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc (s j) ≠ b j := fun j ↦
        (existsUnique_site_of_hammingDist_eq_one (hz.2 j)).choose_spec.1
      have hstate : ∀ k : Fin (m + 1),
          seqState x s b k = Fin.cons (α := fun _ ↦ Fin n → α) x z k := by
        intro k
        refine Fin.induction ?_ ?_ k
        · simp
        · intro j ih
          rw [seqState_succ, ih]
          exact (eq_update_of_hammingDist_eq_one (hz.2 j) (hs_ne j)).symm
      rw [seqJumpPathAdmissible_def]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hstate j.castSucc]
        exact hs_ne j
      · rw [hstate (Fin.last m)]
        exact ((jumpStatesAdmissible_def x y z).mp hz.1).2⟩
  left_inv := fun ⟨⟨s, b⟩, hsb⟩ ↦ by
    apply Subtype.ext
    have hsb' := (seqJumpPathAdmissible_def x y s b).mp hsb
    have hcons : Fin.cons (α := fun _ ↦ Fin n → α) x (fun j ↦ seqState x s b j.succ) =
        seqState x s b := (seqState_eq_finCons x s b).symm
    have hhd : ∀ j : Fin m,
        hammingDist (Fin.cons (α := fun _ ↦ Fin n → α) x (fun k ↦ seqState x s b k.succ) j.castSucc)
          (Fin.cons (α := fun _ ↦ Fin n → α) x (fun k ↦ seqState x s b k.succ) j.succ) = 1 := by
      intro j
      rw [hcons, seqState_succ]
      exact hammingDist_update_self (hsb'.1 j)
    have hseq : (fun j : Fin m ↦
        (existsUnique_site_of_hammingDist_eq_one (hhd j)).choose) = s := by
      funext j
      have huniq := existsUnique_site_of_hammingDist_eq_one (hhd j)
      apply huniq.unique huniq.choose_spec.1
      rw [hcons, seqState_succ, Function.update_self]
      exact hsb'.1 j
    apply Prod.ext hseq
    funext j
    change Fin.cons (α := fun _ ↦ Fin n → α) x (fun k ↦ seqState x s b k.succ) j.succ _ = b j
    dsimp only
    rw [congrFun hseq j, hcons, seqState_succ, Function.update_self]
  right_inv := fun ⟨z, hz⟩ ↦ by
    apply Subtype.ext
    funext j
    let s : Fin m → Fin n := fun k ↦
      (existsUnique_site_of_hammingDist_eq_one (hz.2 k)).choose
    let b : Fin m → α := fun k ↦
      Fin.cons (α := fun _ ↦ Fin n → α) x z k.succ (s k)
    have hs_ne : ∀ k : Fin m,
        Fin.cons (α := fun _ ↦ Fin n → α) x z k.castSucc (s k) ≠ b k := fun k ↦
      (existsUnique_site_of_hammingDist_eq_one (hz.2 k)).choose_spec.1
    have hstate : ∀ k : Fin (m + 1),
        seqState x s b k = Fin.cons (α := fun _ ↦ Fin n → α) x z k := by
      intro k
      refine Fin.induction ?_ ?_ k
      · simp
      · intro r ih
        rw [seqState_succ, ih]
        exact (eq_update_of_hammingDist_eq_one (hz.2 r) (hs_ne r)).symm
    exact hstate j.succ

/-- Action of `admissibleSeqPathEquivHammingOne` on an admissible pair `(s, b)`. -/
@[simp]
theorem admissibleSeqPathEquivHammingOne_apply [DecidableEq α] (x y : Fin n → α) (m : ℕ)
    (sb : {sb : (Fin m → Fin n) × (Fin m → α) // SeqJumpPathAdmissible x y sb.1 sb.2}) :
    (admissibleSeqPathEquivHammingOne x y m sb).1 = fun j ↦ seqState x sb.1.1 sb.1.2 j.succ := by
  rfl

end SeqStateAndEmbedding

/-! ### 3. DSM and ISM Sequence Path Densities, Marginalization, and Measures -/

section SequencePathDensities

variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}

/-- Unnormalized path density for the context-dependent sequence evolution model `M` from `x` to
`y` over horizon `T` on `SeqJumpPath α n`. -/
noncomputable def dsmSeqPathDensity (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n) : ℝ := by
  classical
  exact if P.2.1 ∈ orderedTimeSimplex T P.1 ∧ SeqJumpPathAdmissible x y P.2.2.1 P.2.2.2 then
    (∏ j : Fin P.1, tgamma M (P.2.2.1 j) (seqState x P.2.2.1 P.2.2.2 j.castSucc) (P.2.2.2 j)) *
      Real.exp (-∑ j : Fin (P.1 + 1),
        jumpInterArrival T P.2.1 j * seqExitRate M (seqState x P.2.2.1 P.2.2.2 j))
  else 0

/-- Definitional unfolding of `dsmSeqPathDensity`. -/
theorem dsmSeqPathDensity_def (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n) :
    dsmSeqPathDensity M T x y P = (by
      classical
      exact if P.2.1 ∈ orderedTimeSimplex T P.1 ∧ SeqJumpPathAdmissible x y P.2.2.1 P.2.2.2 then
        (∏ j : Fin P.1,
            tgamma M (P.2.2.1 j) (seqState x P.2.2.1 P.2.2.2 j.castSucc) (P.2.2.2 j)) *
          Real.exp (-∑ j : Fin (P.1 + 1),
            jumpInterArrival T P.2.1 j * seqExitRate M (seqState x P.2.2.1 P.2.2.2 j))
      else 0) := by rfl

/-- The DSM sequence path density is everywhere nonnegative. -/
theorem dsmSeqPathDensity_nonneg (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n) :
    0 ≤ dsmSeqPathDensity M T x y P := by
  rw [dsmSeqPathDensity_def]
  classical
  split_ifs with h
  · refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Real.exp_pos _).le
    exact (tgamma_pos M (((seqJumpPathAdmissible_def x y P.2.2.1 P.2.2.2).mp h.2).1 j)).le
  · exact le_rfl

/-- The DSM sequence path density is measurable on `SeqJumpPath α n`. -/
theorem measurable_dsmSeqPathDensity [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) (T : ℝ) (x y : Fin n → α) :
    Measurable (dsmSeqPathDensity M T x y) := by
  refine measurable_from_sigma fun m ↦ ?_
  let S : Set ((Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α)) :=
    {p | p.1 ∈ orderedTimeSimplex T m ∧ SeqJumpPathAdmissible x y p.2.1 p.2.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) |
        p.1 ∈ orderedTimeSimplex T m} :=
      (measurableSet_orderedTimeSimplex T m).preimage measurable_fst
    have h2 : MeasurableSet {p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) |
        SeqJumpPathAdmissible x y p.2.1 p.2.2} :=
      (MeasurableSet.of_discrete
        (s := {sb : (Fin m → Fin n) × (Fin m → α) | SeqJumpPathAdmissible x y sb.1 sb.2})).preimage
        measurable_snd
    exact h1.inter h2
  have heq : (fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
      dsmSeqPathDensity M T x y ⟨m, p⟩) =
      S.indicator (fun p ↦
        (∏ j : Fin m, tgamma M (p.2.1 j) (seqState x p.2.1 p.2.2 j.castSucc) (p.2.2 j)) *
          Real.exp (-∑ j : Fin (m + 1),
            jumpInterArrival T p.1 j * seqExitRate M (seqState x p.2.1 p.2.2 j))) := by
    funext p
    rw [dsmSeqPathDensity_def]
    classical
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hp).elim
    · rw [Set.indicator_of_notMem hp]
      exact ite_eq_right_iff.mpr fun hmem ↦ (hp hmem).elim
  rw [heq]
  refine Measurable.indicator ?_ hS
  have hprod : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
      ∏ j : Fin m, tgamma M (p.2.1 j) (seqState x p.2.1 p.2.2 j.castSucc) (p.2.2 j) :=
    (Measurable.of_discrete
      (f := fun sb : (Fin m → Fin n) × (Fin m → α) ↦
        ∏ j : Fin m, tgamma M (sb.1 j) (seqState x sb.1 sb.2 j.castSucc) (sb.2 j))).comp
      measurable_snd
  have hexp : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
      Real.exp (-∑ j : Fin (m + 1),
        jumpInterArrival T p.1 j * seqExitRate M (seqState x p.2.1 p.2.2 j)) := by
    refine Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun j _ ↦ ?_))
    have hja : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
        jumpInterArrival T p.1 j := by
      have hdt : Measurable fun t : Fin m → ℝ ↦ jumpInterArrival T t j := by
        simp_rw [jumpInterArrival_def, extendedJumpTime_def]
        have hcons : ∀ k : Fin (m + 2), Measurable fun t : Fin m → ℝ ↦
            Fin.cons (α := fun _ ↦ ℝ) 0 (Fin.snoc (α := fun _ ↦ ℝ) t T) k := by
          intro k
          refine Fin.cases ?_ (fun r ↦ ?_) k
          · simp
          · simp only [Fin.cons_succ]
            refine Fin.lastCases ?_ (fun q ↦ ?_) r
            · simp
            · simpa using measurable_pi_apply q
        exact (hcons j.succ).sub (hcons j.castSucc)
      exact hdt.comp measurable_fst
    have hrate : Measurable fun p : (Fin m → ℝ) × (Fin m → Fin n) × (Fin m → α) ↦
        seqExitRate M (seqState x p.2.1 p.2.2 j) :=
      (Measurable.of_discrete
        (f := fun sb : (Fin m → Fin n) × (Fin m → α) ↦
          seqExitRate M (seqState x sb.1 sb.2 j))).comp measurable_snd
    exact hja.mul hrate
  exact hprod.mul hexp

/-- Whenever a path's site-state sequence is admissible, `dsmSeqPathDensity` agrees pointwise with
`ctmcPathDensity (dsmRateMatrix M)` composed with `toCTMCJumpPath x`. -/
theorem dsmSeqPathDensity_eq_ctmcPathDensity (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n)
    (hadm : SeqJumpPathAdmissible x y P.2.2.1 P.2.2.2) :
    dsmSeqPathDensity M T x y P =
      ctmcPathDensity (dsmRateMatrix M) T x y (toCTMCJumpPath x P) := by
  rcases P with ⟨m, t, s, b⟩
  have hcons : Fin.cons (α := fun _ ↦ Fin n → α) x (fun j ↦ seqState x s b j.succ) =
      seqState x s b := (seqState_eq_finCons x s b).symm
  have hz : JumpStatesAdmissible x y (fun j ↦ seqState x s b j.succ) :=
    (admissibleSeqPathEquivHammingOne x y m ⟨(s, b), hadm⟩).2.1
  by_cases ht : t ∈ orderedTimeSimplex T m
  · rw [dsmSeqPathDensity_def, toCTMCJumpPath_def, ctmcPathDensity_def]
    classical
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht, hadm⟩).elim,
      ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht, hz⟩).elim]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hcons, seqState_succ]
      have hne := ((seqJumpPathAdmissible_def x y s b).mp hadm).1 j
      exact (dsmRateMatrix_update M (seqState x s b j.castSucc) (s j) hne).symm
    · rw [Real.exp_eq_exp, neg_inj]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcons, departureRate_dsmRateMatrix]
  · rw [dsmSeqPathDensity_def, toCTMCJumpPath_def,
      ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex _ _ _ _ ht]
    classical
    exact ite_eq_right_iff.mpr fun hmem ↦ (ht hmem.1).elim

/-- Summation-by-parts representation of `dsmSeqPathDensity` on an admissible path with jump times
in `orderedTimeSimplex T m`. -/
theorem dsmSeqPathDensity_eq_summation_by_parts (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) {m : ℕ} {t : Fin m → ℝ} {s : Fin m → Fin n} {b : Fin m → α}
    (ht : t ∈ orderedTimeSimplex T m) (hadm : SeqJumpPathAdmissible x y s b) :
    dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ =
      (∏ j : Fin m, tgamma M (s j) (seqState x s b j.castSucc) (b j)) *
        Real.exp ((∑ j : Fin m,
            t j * (seqExitRate M (seqState x s b j.succ) -
              seqExitRate M (seqState x s b j.castSucc))) -
          T * seqExitRate M y) := by
  rw [dsmSeqPathDensity_def]
  classical
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht, hadm⟩).elim]
  have hcons := seqState_eq_finCons x s b
  have hlast : seqState x s b (Fin.last m) = y := ((seqJumpPathAdmissible_def x y s b).mp hadm).2
  have hsbp := neg_sum_jumpInterArrival_mul_eq T (seqExitRate M) x t
    (fun j ↦ seqState x s b j.succ)
  rw [← hcons, hlast] at hsbp
  rw [hsbp]

/-- On a fixed length `m`, the sum of `dsmSeqPathDensity` over `(s, b)` equals the sum of
`ctmcPathDensity (dsmRateMatrix M)` over `z : Fin m → (Fin n → α)`. -/
private lemma sum_dsmSeqPathDensity_eq_sum_ctmcPathDensity (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (m : ℕ) (t : Fin m → ℝ) :
    ∑ s : Fin m → Fin n, ∑ b : Fin m → α, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ =
      ∑ z : Fin m → (Fin n → α), ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z⟩ := by
  classical
  rw [← Fintype.sum_prod_type']
  let P_sb : (Fin m → Fin n) × (Fin m → α) → Prop := fun sb ↦
    SeqJumpPathAdmissible x y sb.1 sb.2
  let P_z : (Fin m → (Fin n → α)) → Prop := fun z ↦
    JumpStatesAdmissible x y z ∧
      ∀ j : Fin m, hammingDist (Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc)
        (Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ) = 1
  have hLHS : ∑ sb : (Fin m → Fin n) × (Fin m → α), dsmSeqPathDensity M T x y ⟨m, t, sb.1, sb.2⟩ =
      ∑ sb : Subtype P_sb, dsmSeqPathDensity M T x y ⟨m, t, sb.1.1, sb.1.2⟩ := by
    rw [(Finset.sum_subtype (s := Finset.univ.filter P_sb)
      (h := fun sb ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)
      (f := fun sb ↦ dsmSeqPathDensity M T x y ⟨m, t, sb.1, sb.2⟩)).symm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun sb _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [dsmSeqPathDensity_def]
      exact ite_eq_right_iff.mpr fun hmem ↦ (h hmem.2).elim
  have hRHS : ∑ z : Fin m → (Fin n → α), ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z⟩ =
      ∑ z : Subtype P_z, ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z.1⟩ := by
    rw [(Finset.sum_subtype (s := Finset.univ.filter P_z)
      (h := fun z ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl)
      (f := fun z ↦ ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z⟩)).symm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with h
    · rfl
    · by_cases ht : t ∈ orderedTimeSimplex T m
      · by_cases hz : JumpStatesAdmissible x y z
        · rw [ctmcPathDensity_eq_prod_mul_exp_sum _ _ _ _ ht hz]
          have hex : ∃ j : Fin m, hammingDist (Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc)
              (Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ) ≠ 1 := by
            by_contra hall
            push Not at hall
            exact h ⟨hz, hall⟩
          rcases hex with ⟨j, hj⟩
          have hne : Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc ≠
              Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ :=
            (((jumpStatesAdmissible_def x y z).mp hz).1 j).symm
          have hpos : 0 < hammingDist (Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc)
              (Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ) :=
            hammingDist_pos.mpr hne
          have hgt : 1 < hammingDist (Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc)
              (Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ) := by omega
          have hzero : dsmRateMatrix M (Fin.cons (α := fun _ ↦ Fin n → α) x z j.castSucc)
              (Fin.cons (α := fun _ ↦ Fin n → α) x z j.succ) = 0 :=
            dsmRateMatrix_eq_zero_of_one_lt_hammingDist M hgt
          have hprod0 : ∏ k : Fin m, dsmRateMatrix M
              (Fin.cons (α := fun _ ↦ Fin n → α) x z k.castSucc)
              (Fin.cons (α := fun _ ↦ Fin n → α) x z k.succ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hzero
          rw [hprod0, zero_mul]
        · rw [ctmcPathDensity_def]
          exact ite_eq_right_iff.mpr fun hmem ↦ (hz hmem.2).elim
      · exact ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex _ _ _ _ ht z
  rw [hLHS, hRHS]
  refine Fintype.sum_equiv (admissibleSeqPathEquivHammingOne x y m) _ _ fun sb ↦ ?_
  exact dsmSeqPathDensity_eq_ctmcPathDensity M T x y ⟨m, t, sb.1.1, sb.1.2⟩ sb.2

/-- The DSM sequence path density is globally integrable with respect to `seqPathRefMeasure α n`
whenever `0 ≤ T`. -/
theorem integrable_dsmSeqPathDensity [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) {T : ℝ} (hT : 0 ≤ T) (x y : Fin n → α) :
    Integrable (dsmSeqPathDensity M T x y) (seqPathRefMeasure α n) := by
  have hmeas : Measurable (dsmSeqPathDensity M T x y) := measurable_dsmSeqPathDensity M T x y
  have hfin : ∫⁻ P, ENNReal.ofReal (dsmSeqPathDensity M T x y P) ∂(seqPathRefMeasure α n) < ∞ := by
    rw [lintegral_seqPathRefMeasure (f := fun P ↦ ENNReal.ofReal (dsmSeqPathDensity M T x y P))
      (ENNReal.measurable_ofReal.comp hmeas)]
    have hctmc_int : Integrable (ctmcPathDensity (dsmRateMatrix M) T x y)
        (ctmcPathRefMeasure (Fin n → α)) :=
      integrable_ctmcPathDensity (isMarkovGenerator_dsmRateMatrix M) hT x y
    have hctmc_fin : ∫⁻ P, ENNReal.ofReal (ctmcPathDensity (dsmRateMatrix M) T x y P)
        ∂(ctmcPathRefMeasure (Fin n → α)) < ∞ := by
      have hnn : ∀ P, 0 ≤ ctmcPathDensity (dsmRateMatrix M) T x y P :=
        ctmcPathDensity_nonneg (isMarkovGenerator_dsmRateMatrix M) T x y
      rw [← ofReal_integral_eq_lintegral_ofReal hctmc_int (Filter.Eventually.of_forall hnn)]
      exact ENNReal.ofReal_lt_top
    rw [lintegral_ctmcPathRefMeasure
      (f := fun P ↦ ENNReal.ofReal (ctmcPathDensity (dsmRateMatrix M) T x y P))
      (ENNReal.measurable_ofReal.comp (measurable_ctmcPathDensity _ _ _ _))] at hctmc_fin
    refine lt_of_eq_of_lt ?_ hctmc_fin
    congr 1
    ext m
    have hmeas_d : ∀ s b, Measurable fun t : Fin m → ℝ ↦
        ENNReal.ofReal (dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) := fun s b ↦
      ENNReal.measurable_ofReal.comp
        (hmeas.comp ((measurable_sigmaMk m).comp (measurable_id.prodMk measurable_const)))
    have hmeas_c : ∀ z : Fin m → (Fin n → α), Measurable fun t : Fin m → ℝ ↦
        ENNReal.ofReal (ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z⟩) := fun z ↦
      ENNReal.measurable_ofReal.comp
        ((measurable_ctmcPathDensity _ _ _ _).comp
          ((measurable_sigmaMk m).comp (measurable_id.prodMk measurable_const)))
    have hinner : ∀ s : Fin m → Fin n,
        ∑ b : Fin m → α, ∫⁻ t, ENNReal.ofReal (dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) =
          ∫⁻ t, ∑ b : Fin m → α, ENNReal.ofReal (dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) :=
      fun s ↦ (lintegral_finsetSum _ fun b _ ↦ hmeas_d s b).symm
    simp_rw [hinner]
    rw [← lintegral_finsetSum _ fun s _ ↦ Finset.measurable_sum _ fun b _ ↦ hmeas_d s b,
      ← lintegral_finsetSum _ fun z _ ↦ hmeas_c z]
    refine lintegral_congr fun t ↦ ?_
    simp_rw [← ENNReal.ofReal_sum_of_nonneg
      (fun b _ ↦ dsmSeqPathDensity_nonneg M T x y ⟨m, t, _, b⟩)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦
        Finset.sum_nonneg fun b _ ↦ dsmSeqPathDensity_nonneg M T x y ⟨m, t, s, b⟩),
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦
        ctmcPathDensity_nonneg (isMarkovGenerator_dsmRateMatrix M) T x y ⟨m, t, z⟩),
      sum_dsmSeqPathDensity_eq_sum_ctmcPathDensity]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt ?_ hfin
  refine lintegral_congr fun P ↦ ?_
  rw [Real.eNorm_eq_ofReal (dsmSeqPathDensity_nonneg M T x y P)]

private lemma integrable_dsmSeqPathDensity_slice (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (m : ℕ) (s : Fin m → Fin n) (b : Fin m → α) :
    Integrable (fun t : Fin m → ℝ ↦ dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) := by
  by_cases hadm : SeqJumpPathAdmissible x y s b
  · have heq : (fun t : Fin m → ℝ ↦ dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) =
        fun t ↦ ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, fun j ↦ seqState x s b j.succ⟩ := by
      funext t
      exact dsmSeqPathDensity_eq_ctmcPathDensity M T x y ⟨m, t, s, b⟩ hadm
    rw [heq]
    exact integrable_ctmcPathDensity_slice _ _ _ _ _ _
  · have hzero : (fun t : Fin m → ℝ ↦ dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) = 0 := by
      funext t
      rw [dsmSeqPathDensity_def]
      classical
      exact ite_eq_right_iff.mpr fun hmem ↦ (hadm hmem.2).elim
    rw [hzero]
    exact integrable_zero _ _ _

/-- Main marginalization theorem: for `0 ≤ T`, integrating `dsmSeqPathDensity M T x y` against
`seqPathRefMeasure α n` recovers the matrix exponential entry
`NormedSpace.exp (T • dsmRateMatrix M) x y`. -/
theorem integral_dsmSeqPathDensity_eq_exp_smul [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) {T : ℝ} (hT : 0 ≤ T) (x y : Fin n → α) :
    ∫ P, dsmSeqPathDensity M T x y P ∂(seqPathRefMeasure α n) =
      NormedSpace.exp (T • dsmRateMatrix M) x y := by
  have hint_d := integrable_dsmSeqPathDensity M hT x y
  have hint_c := integrable_ctmcPathDensity (isMarkovGenerator_dsmRateMatrix M) hT x y
  rw [← integral_ctmcPathDensity_eq_exp_smul (isMarkovGenerator_dsmRateMatrix M) hT x y,
    integral_seqPathRefMeasure hint_d, integral_ctmcPathRefMeasure hint_c]
  congr 1
  ext m
  have hinner : ∀ s : Fin m → Fin n,
      ∑ b : Fin m → α, ∫ t, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ =
        ∫ t, ∑ b : Fin m → α, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ := fun s ↦
    (integral_finsetSum _ fun b _ ↦ integrable_dsmSeqPathDensity_slice M T x y m s b).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun s _ ↦
        integrable_finsetSum _ fun b _ ↦ integrable_dsmSeqPathDensity_slice M T x y m s b,
    ← integral_finsetSum _ fun z _ ↦ integrable_ctmcPathDensity_slice _ _ _ _ _ z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  exact sum_dsmSeqPathDensity_eq_sum_ctmcPathDensity M T x y m t

/-- Strict positivity of DSM transition probabilities: for `0 ≤ T`, whenever `0 < T` or `x = y`,
`0 < NormedSpace.exp (T • dsmRateMatrix M) x y`. -/
theorem exp_smul_dsmRateMatrix_pos (M : ContextDependentRates α n)
    {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y) :
    0 < NormedSpace.exp (T • dsmRateMatrix M) x y := by
  rcases hxy with hTpos | rfl
  · let _ : MeasurableSpace α := ⊤
    have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
    rw [← integral_dsmSeqPathDensity_eq_exp_smul M hT x y]
    have hint := integrable_dsmSeqPathDensity M hT x y
    rw [integral_seqPathRefMeasure hint]
    let diffSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
    let r : ℕ := diffSet.card
    let s₀ : Fin r → Fin n := diffSet.orderEmbOfFin rfl
    let b₀ : Fin r → α := fun j ↦ y (s₀ j)
    have hs₀_mem : ∀ j : Fin r, x (s₀ j) ≠ y (s₀ j) := fun j ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem diffSet rfl j)).2
    have hstate_eq : ∀ (k : Fin (r + 1)) (i : Fin n),
        seqState x s₀ b₀ k i =
          if ∃ j : Fin r, j.castSucc < k ∧ s₀ j = i then y i else x i := by
      intro k
      refine Fin.induction ?_ ?_ k
      · intro i
        simp
      · intro j ih i
        rw [seqState_succ]
        by_cases hi : i = s₀ j
        · subst hi
          rw [Function.update_self]
          have hex : ∃ j' : Fin r, j'.castSucc < j.succ ∧ s₀ j' = s₀ j :=
            ⟨j, Fin.castSucc_lt_succ, rfl⟩
          exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hex).elim).symm
        · rw [Function.update_of_ne hi, ih i]
          congr 1
          refine propext ⟨?_, ?_⟩
          · rintro ⟨j', hj', hs'⟩
            exact ⟨j', lt_trans hj' Fin.castSucc_lt_succ, hs'⟩
          · rintro ⟨j', hj', hs'⟩
            have hne : j' ≠ j := fun h ↦ hi (h ▸ hs'.symm)
            have hlt : j'.castSucc < j.castSucc := by
              rw [Fin.lt_def] at hj' ⊢
              simp only [Fin.val_castSucc, Fin.val_succ] at hj' ⊢
              have hval_ne : j'.val ≠ j.val := fun hv ↦ hne (Fin.ext hv)
              omega
            exact ⟨j', hlt, hs'⟩
    have hadm : SeqJumpPathAdmissible x y s₀ b₀ := by
      rw [seqJumpPathAdmissible_def]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hstate_eq j.castSucc (s₀ j)]
        have hno : ¬∃ j' : Fin r, j'.castSucc < j.castSucc ∧ s₀ j' = s₀ j := by
          rintro ⟨j', hj', hs'⟩
          have heq : j' = j := (diffSet.orderEmbOfFin rfl).injective hs'
          exact (heq ▸ hj').false
        rw [ite_eq_right_iff.mpr fun hmem ↦ (hno hmem).elim]
        exact hs₀_mem j
      · funext i
        rw [hstate_eq (Fin.last r) i]
        by_cases hxi : x i ≠ y i
        · have hi_mem : i ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          have hi_rng : i ∈ Set.range (diffSet.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]
            exact hi_mem
          rcases hi_rng with ⟨j, hj⟩
          have hex : ∃ j' : Fin r, j'.castSucc < Fin.last r ∧ s₀ j' = i :=
            ⟨j, Fin.castSucc_lt_last j, hj⟩
          exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hex).elim
        · push Not at hxi
          have hno : ¬∃ j' : Fin r, j'.castSucc < Fin.last r ∧ s₀ j' = i := by
            rintro ⟨j', _, hs'⟩
            exact hs₀_mem j' (hs'.symm ▸ hxi)
          rw [ite_eq_right_iff.mpr fun hmem ↦ (hno hmem).elim, hxi]
    let c_prod : ℝ := ∏ j : Fin r, tgamma M (s₀ j) (seqState x s₀ b₀ j.castSucc) (b₀ j)
    have hc_pos : 0 < c_prod := Finset.prod_pos fun j _ ↦
      tgamma_pos M (((seqJumpPathAdmissible_def x y s₀ b₀).mp hadm).1 j)
    let R : ℝ := ∑ u : Fin n → α, seqExitRate M u
    let lb : ℝ := c_prod * Real.exp (-(T * R))
    have hlb_pos : 0 < lb := mul_pos hc_pos (Real.exp_pos _)
    have hslice_int : Integrable (fun t : Fin r → ℝ ↦ dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩) :=
      integrable_dsmSeqPathDensity_slice M T x y r s₀ b₀
    have hpt_le : ∀ t ∈ orderedTimeSimplex T r,
        lb ≤ dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ := by
      intro t ht
      rw [dsmSeqPathDensity_def]
      classical
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨ht, hadm⟩).elim]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_pos.le
      rw [neg_le_neg_iff]
      calc ∑ j : Fin (r + 1), jumpInterArrival T t j * seqExitRate M (seqState x s₀ b₀ j)
          ≤ ∑ j : Fin (r + 1), jumpInterArrival T t j * R := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (jumpInterArrival_nonneg hT ht j)
            exact Finset.single_le_sum (fun u _ ↦ seqExitRate_nonneg M u) (Finset.mem_univ _)
        _ = (∑ j : Fin (r + 1), jumpInterArrival T t j) * R := (Finset.sum_mul _ _ _).symm
        _ = T * R := by rw [sum_jumpInterArrival]
    have hterm_pos : 0 < ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ := by
      have hset_eq : ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ =
          ∫ t in orderedTimeSimplex T r, dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ := by
        rw [← integral_indicator (measurableSet_orderedTimeSimplex T r)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ orderedTimeSimplex T r
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]
          change dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ = 0
          rw [dsmSeqPathDensity_def]
          classical
          exact ite_eq_right_iff.mpr fun hmem ↦ (ht hmem.1).elim
      rw [hset_eq]
      have hfin_vol : volume (orderedTimeSimplex T r) ≠ ∞ := by
        rw [volume_orderedTimeSimplex hT r]
        exact ENNReal.ofReal_ne_top
      have hconst_int : IntegrableOn (fun _ : Fin r → ℝ ↦ lb) (orderedTimeSimplex T r) :=
        integrableOn_const hfin_vol
      have hle_int : ∫ t in orderedTimeSimplex T r, lb ≤
          ∫ t in orderedTimeSimplex T r, dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ :=
        setIntegral_mono_on hconst_int hslice_int.integrableOn
          (measurableSet_orderedTimeSimplex T r) hpt_le
      refine lt_of_lt_of_le ?_ hle_int
      rw [setIntegral_const, smul_eq_mul, volume_real_orderedTimeSimplex hT r]
      exact mul_pos (div_pos (pow_pos hTpos r) (Nat.cast_pos.mpr (Nat.factorial_pos r))) hlb_pos
    have hterm_le_sum : ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ ≤
        ∑ s : Fin r → Fin n, ∑ b : Fin r → α, ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s, b⟩ := by
      have h1 : ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b₀⟩ ≤
          ∑ b : Fin r → α, ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b⟩ :=
        Finset.single_le_sum
          (f := fun b : Fin r → α ↦ ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b⟩)
          (fun b _ ↦ integral_nonneg fun t ↦ dsmSeqPathDensity_nonneg M T x y ⟨r, t, s₀, b⟩)
          (Finset.mem_univ b₀)
      have h2 : ∑ b : Fin r → α, ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s₀, b⟩ ≤
          ∑ s : Fin r → Fin n, ∑ b : Fin r → α, ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s, b⟩ :=
        Finset.single_le_sum
          (f := fun s : Fin r → Fin n ↦
            ∑ b : Fin r → α, ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s, b⟩)
          (fun s _ ↦ Finset.sum_nonneg fun b _ ↦
            integral_nonneg fun t ↦ dsmSeqPathDensity_nonneg M T x y ⟨r, t, s, b⟩)
          (Finset.mem_univ s₀)
      exact le_trans h1 h2
    have hterm_le_tsum :
        (∑ s : Fin r → Fin n, ∑ b : Fin r → α, ∫ t, dsmSeqPathDensity M T x y ⟨r, t, s, b⟩) ≤
          ∑' m : ℕ, ∑ s : Fin m → Fin n, ∑ b : Fin m → α,
            ∫ t, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ := by
      have hsumm : Summable fun m : ℕ ↦
          ∑ s : Fin m → Fin n, ∑ b : Fin m → α, ∫ t, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ := by
        have hctmc_has := hasSum_ctmcLengthMass_exp_smul (isMarkovGenerator_dsmRateMatrix M) hT x y
        have hfn_eq : (fun m : ℕ ↦ ∑ s : Fin m → Fin n, ∑ b : Fin m → α,
            ∫ t, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩) =
            fun m ↦ ctmcLengthMass (dsmRateMatrix M) T x y m := by
          funext m
          rw [ctmcLengthMass_def]
          have h1 : ∀ s : Fin m → Fin n,
              ∑ b : Fin m → α, ∫ t, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ =
                ∫ t, ∑ b : Fin m → α, dsmSeqPathDensity M T x y ⟨m, t, s, b⟩ := fun s ↦
            (integral_finsetSum _ fun b _ ↦ integrable_dsmSeqPathDensity_slice M T x y m s b).symm
          simp_rw [h1]
          rw [← integral_finsetSum _ fun s _ ↦
            integrable_finsetSum _ fun b _ ↦ integrable_dsmSeqPathDensity_slice M T x y m s b]
          have h2 : ∀ z : Fin m → (Fin n → α),
              ∫ t in orderedTimeSimplex T m, ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z⟩ =
                ∫ t, ctmcPathDensity (dsmRateMatrix M) T x y ⟨m, t, z⟩ := by
            intro z
            rw [← integral_indicator (measurableSet_orderedTimeSimplex T m)]
            refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
            by_cases ht : t ∈ orderedTimeSimplex T m
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              dsimp only
              rw [ctmcPathDensity_eq_zero_of_notMem_orderedTimeSimplex _ _ _ _ ht]
          simp_rw [h2]
          rw [← integral_finsetSum _ fun z _ ↦ integrable_ctmcPathDensity_slice _ _ _ _ _ z]
          exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
            sum_dsmSeqPathDensity_eq_sum_ctmcPathDensity M T x y m t)
        rw [hfn_eq]
        exact hctmc_has.summable
      exact hsumm.le_tsum r fun m _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun b _ ↦
        integral_nonneg fun t ↦ dsmSeqPathDensity_nonneg M T x y ⟨m, t, s, b⟩
    exact lt_of_lt_of_le hterm_pos (le_trans hterm_le_sum hterm_le_tsum)
  · exact exp_smul_diag_pos (isMarkovGenerator_dsmRateMatrix M) hT x

/-- Unnormalized path density for the independent-site model `ismModel M`. -/
noncomputable def ismSeqPathDensity (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n) : ℝ :=
  dsmSeqPathDensity (ismModel M) T x y P

/-- Definitional unfolding of `ismSeqPathDensity`. -/
theorem ismSeqPathDensity_def (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n) :
    ismSeqPathDensity M T x y P = dsmSeqPathDensity (ismModel M) T x y P := by rfl

/-- Endpoint-conditioned path measure for the dependent-site sequence model `M`. -/
noncomputable def dsmSeqPathMeasure [MeasurableSpace α] (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) : Measure (SeqJumpPath α n) :=
  normalizedMeasure (seqPathRefMeasure α n) (dsmSeqPathDensity M T x y)

/-- Definitional unfolding of `dsmSeqPathMeasure`. -/
theorem dsmSeqPathMeasure_def [MeasurableSpace α] (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) :
    dsmSeqPathMeasure M T x y =
      normalizedMeasure (seqPathRefMeasure α n) (dsmSeqPathDensity M T x y) := by rfl

/-- Endpoint-conditioned path measure for the independent-site sequence model `ismModel M`. -/
noncomputable def ismSeqPathMeasure [MeasurableSpace α] (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) : Measure (SeqJumpPath α n) :=
  dsmSeqPathMeasure (ismModel M) T x y

/-- Definitional unfolding of `ismSeqPathMeasure`. -/
theorem ismSeqPathMeasure_def [MeasurableSpace α] (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) :
    ismSeqPathMeasure M T x y = dsmSeqPathMeasure (ismModel M) T x y := by rfl

/-- For `0 ≤ T` with `0 < T ∨ x = y`, `dsmSeqPathMeasure M T x y` is a probability measure. -/
theorem isProbabilityMeasure_dsmSeqPathMeasure [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y) :
    IsProbabilityMeasure (dsmSeqPathMeasure M T x y) := by
  rw [dsmSeqPathMeasure_def]
  refine isProbabilityMeasure_normalizedMeasure
    (integrable_dsmSeqPathDensity M hT x y)
    (Filter.Eventually.of_forall (dsmSeqPathDensity_nonneg M T x y)) ?_
  rw [integral_dsmSeqPathDensity_eq_exp_smul M hT x y]
  exact exp_smul_dsmRateMatrix_pos M hT hxy

/-- For `0 ≤ T` with `0 < T ∨ x = y`, `ismSeqPathMeasure M T x y` is a probability measure. -/
theorem isProbabilityMeasure_ismSeqPathMeasure [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y) :
    IsProbabilityMeasure (ismSeqPathMeasure M T x y) :=
  isProbabilityMeasure_dsmSeqPathMeasure (ismModel M) hT hxy

/-- Characterization of the zero locus of `dsmSeqPathDensity`: the density vanishes if and only if
either the jump times lie outside `orderedTimeSimplex T P.1` or the site-state path is not
admissible from `x` to `y`. -/
theorem dsmSeqPathDensity_eq_zero_iff (M : ContextDependentRates α n) (T : ℝ)
    (x y : Fin n → α) (P : SeqJumpPath α n) :
    dsmSeqPathDensity M T x y P = 0 ↔
      ¬(P.2.1 ∈ orderedTimeSimplex T P.1 ∧ SeqJumpPathAdmissible x y P.2.2.1 P.2.2.2) := by
  rw [dsmSeqPathDensity_def]
  classical
  split_ifs with h
  · refine ⟨fun h0 ↦ ?_, fun hnot ↦ (hnot h).elim⟩
    have hpos : 0 < (∏ j : Fin P.1,
        tgamma M (P.2.2.1 j) (seqState x P.2.2.1 P.2.2.2 j.castSucc) (P.2.2.2 j)) *
        Real.exp (-∑ j : Fin (P.1 + 1),
          jumpInterArrival T P.2.1 j * seqExitRate M (seqState x P.2.2.1 P.2.2.2 j)) :=
      mul_pos (Finset.prod_pos fun j _ ↦
        tgamma_pos M (((seqJumpPathAdmissible_def x y P.2.2.1 P.2.2.2).mp h.2).1 j))
        (Real.exp_pos _)
    exact absurd h0 hpos.ne'
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- The DSM endpoint-conditioned path measure is absolutely continuous with respect to the ISM
endpoint-conditioned path measure. -/
theorem dsmSeqPathMeasure_ac_ismSeqPathMeasure [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y) :
    dsmSeqPathMeasure M T x y ≪ ismSeqPathMeasure M T x y := by
  rw [dsmSeqPathMeasure_def, ismSeqPathMeasure_def, dsmSeqPathMeasure_def]
  refine normalizedMeasure_ac_normalizedMeasure
    (integrable_dsmSeqPathDensity (ismModel M) hT x y)
    (Filter.Eventually.of_forall (dsmSeqPathDensity_nonneg (ismModel M) T x y))
    (by
      rw [integral_dsmSeqPathDensity_eq_exp_smul (ismModel M) hT x y]
      exact exp_smul_dsmRateMatrix_pos (ismModel M) hT hxy)
    (Filter.Eventually.of_forall fun P h0 ↦ ?_)
  exact (dsmSeqPathDensity_eq_zero_iff M T x y P).mpr
    ((dsmSeqPathDensity_eq_zero_iff (ismModel M) T x y P).mp h0)

/-- The ISM endpoint-conditioned path measure is absolutely continuous with respect to the DSM
endpoint-conditioned path measure. -/
theorem ismSeqPathMeasure_ac_dsmSeqPathMeasure [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (M : ContextDependentRates α n) {T : ℝ} (hT : 0 ≤ T) {x y : Fin n → α} (hxy : 0 < T ∨ x = y) :
    ismSeqPathMeasure M T x y ≪ dsmSeqPathMeasure M T x y := by
  rw [ismSeqPathMeasure_def, dsmSeqPathMeasure_def, dsmSeqPathMeasure_def]
  refine normalizedMeasure_ac_normalizedMeasure
    (integrable_dsmSeqPathDensity M hT x y)
    (Filter.Eventually.of_forall (dsmSeqPathDensity_nonneg M T x y))
    (by
      rw [integral_dsmSeqPathDensity_eq_exp_smul M hT x y]
      exact exp_smul_dsmRateMatrix_pos M hT hxy)
    (Filter.Eventually.of_forall fun P h0 ↦ ?_)
  exact (dsmSeqPathDensity_eq_zero_iff (ismModel M) T x y P).mpr
    ((dsmSeqPathDensity_eq_zero_iff M T x y P).mp h0)

end SequencePathDensities

/-! ### 4. Concrete Two-Site Binary Witness -/

section Witness

/-- For the two-site binary context-dependent model `twoSiteBoolModel` at horizon `T = 1`, every
DSM transition probability is strictly positive. -/
theorem exp_smul_dsmRateMatrix_twoSiteBoolModel_pos (x y : Fin 2 → Bool) :
    0 < NormedSpace.exp ((1 : ℝ) • dsmRateMatrix twoSiteBoolModel) x y :=
  exp_smul_dsmRateMatrix_pos twoSiteBoolModel zero_le_one (Or.inl zero_lt_one)

/-- For the two-site binary context-dependent model `twoSiteBoolModel` at horizon `T = 1`,
`dsmSeqPathMeasure` is a probability measure for every pair of endpoints `x, y`. -/
theorem isProbabilityMeasure_dsmSeqPathMeasure_twoSiteBoolModel (x y : Fin 2 → Bool) :
    IsProbabilityMeasure (dsmSeqPathMeasure twoSiteBoolModel 1 x y) :=
  isProbabilityMeasure_dsmSeqPathMeasure twoSiteBoolModel zero_le_one (Or.inl zero_lt_one)

end Witness

end ProbabilityTheory
