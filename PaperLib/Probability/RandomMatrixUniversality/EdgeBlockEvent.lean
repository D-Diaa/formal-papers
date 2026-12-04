module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeMixture

/-!
# Stage 2 High-Probability Block-Sparse Event

This module proves that the Stage 2 block-sparse graph (`GoodGraph`) and block-norm
(`GoodBlockNorms`, `GoodStage2`) events hold with probability `1 - O(N^{-min ε 1 / 24})`
under `Measure.pi (coordLawStage1 ε P H)`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-! ### Section 1: Stage 2 tail probability, `largeSet`, and `GoodGraph` probability bound -/

/-- Helper: product of probability measures on a finite type is a probability measure. -/
private theorem isProbabilityMeasure_pi_prob {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (Measure.pi μ) := by
  have hsf : ∀ i, SigmaFinite (μ i) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(hprob i).measure_univ]; exact ENNReal.one_lt_top⟩
  constructor
  have huniv : (Set.univ : Set (ι → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
  rw [huniv, @Measure.pi_pi _ _ _ _ _ hsf]
  simp [fun i ↦ (hprob i).measure_univ]

/-- Helper: product of probability measures is finite. -/
private theorem isFiniteMeasure_pi_prob {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) :
    IsFiniteMeasure (Measure.pi μ) :=
  ⟨by rw [(isProbabilityMeasure_pi_prob μ hprob).measure_univ]; exact ENNReal.one_lt_top⟩

/-- Helper: every set has finite measure under a product of probability measures. -/
private theorem measure_ne_top_pi_prob {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) (s : Set (ι → ℝ)) :
    Measure.pi μ s ≠ ⊤ :=
  ne_top_of_le_ne_top (isFiniteMeasure_pi_prob μ hprob).measure_univ_lt_top.ne
    (measure_mono (Set.subset_univ s))

/-- Helper: monotonicity of `Measure.real` for a product of probability measures. -/
private theorem measureReal_mono_pi {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) {s t : Set (ι → ℝ)} (h : s ⊆ t) :
    (Measure.pi μ).real s ≤ (Measure.pi μ).real t :=
  measureReal_mono h (measure_ne_top_pi_prob hprob t)

/-- Helper: finite union bound of `Measure.real` for a product of probability measures. -/
private theorem measureReal_biUnion_finset_le_pi {ι α : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) (s : Finset α) (f : α → Set (ι → ℝ)) :
    (Measure.pi μ).real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, (Measure.pi μ).real (f a) := by
  have hlt : ∀ a ∈ s, Measure.pi μ (f a) ≠ ⊤ := fun a _ ↦ measure_ne_top_pi_prob hprob (f a)
  rw [measureReal_def]
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum hlt]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hlt) (measure_biUnion_finset_le s f)

/-- Helper: binary union bound of `Measure.real` for a product of probability measures. -/
private theorem measureReal_union_le_pi {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) (s t : Set (ι → ℝ)) :
    (Measure.pi μ).real (s ∪ t) ≤ (Measure.pi μ).real s + (Measure.pi μ).real t := by
  have hs := measure_ne_top_pi_prob hprob s
  have ht := measure_ne_top_pi_prob hprob t
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add hs ht]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs, ht⟩) (measure_union_le s t)

/-- Helper: a finite sum of integrable real functions is integrable. -/
private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Helper: linearity of the Bochner integral over finite sums of integrable real functions. -/
private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t)) (integrable_finset_sum_aux t hft),
      ih hft, Finset.sum_insert ha]

/-- Stage 2 tail probability bound for `coordLawStage1 ε P H p` at threshold
`stage2Cutoff N ε p`. -/
theorem tailProb_coordLawStage1_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (p : Fin N × Fin N) :
    tailProb (coordLawStage1 ε P H p) (stage2Cutoff N ε p) ≤
      if p.1 = p.2 then 32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 12)
      else 32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - min ε 1 / 4) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hτ_pos : 0 < stage2Cutoff N ε p := by
    rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  have ⟨hint, hmom_c⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
  have hfin : IsFiniteMeasure (coordLawStage1 ε P H p) :=
    ⟨by rw [(isProbabilityMeasure_coordLawStage1 ε hW p).measure_univ]; exact ENNReal.one_lt_top⟩
  have hmk := @prob_abs_gt_le_of_rpow _ _ (coordLawStage1 ε P H p) hfin
    (fun x : ℝ ↦ x) _ _ hτ_pos (by linarith : (0 : ℝ) < 4 + ε₀) hint
  have hstep : tailProb (coordLawStage1 ε P H p) (stage2Cutoff N ε p) ≤
      (32 * (M + 1) * (N : ℝ) ^ (-(4 + ε₀) / 2)) / (stage2Cutoff N ε p) ^ (4 + ε₀) := by
    rw [tailProb_def]
    exact hmk.trans (div_le_div_of_nonneg_right hmom_c (Real.rpow_pos_of_pos hτ_pos _).le)
  refine hstep.trans ?_
  rw [stage2Cutoff_def]
  split_ifs
  · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
      ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
    rw [stage2DiagExp_def, stage2Delta_def]
    nlinarith
  · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
      ← Real.rpow_add hNpos]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
    rw [stage2OffExp_def, stage2Delta_def]
    nlinarith

/-- The finite set of coordinates `p` whose magnitude exceeds the Stage 2 threshold
`stage2Cutoff N ε p`. -/
def largeSet (N : ℕ) (ε : ℝ) (g : Fin N × Fin N → ℝ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ stage2Cutoff N ε p < |g p|

/-- Definitional expansion of `largeSet`. -/
theorem largeSet_def (N : ℕ) (ε : ℝ) (g : Fin N × Fin N → ℝ) :
    largeSet N ε g = Finset.univ.filter fun p ↦ stage2Cutoff N ε p < |g p| := by rfl

/-- Membership characterization of `largeSet`. -/
@[simp] theorem mem_largeSet {N : ℕ} {ε : ℝ} {g : Fin N × Fin N → ℝ} {p : Fin N × Fin N} :
    p ∈ largeSet N ε g ↔ stage2Cutoff N ε p < |g p| := by
  simp [largeSet_def]

/-- Exact product-measure cylinder probability of `{g | S ⊆ largeSet N ε g}`. -/
theorem pi_measureReal_subset_largeSet {N : ℕ} {ε : ℝ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (S : Finset (Fin N × Fin N)) :
    (Measure.pi μ).real {g | S ⊆ largeSet N ε g} =
      ∏ p ∈ S, tailProb (μ p) (stage2Cutoff N ε p) := by
  have hsf : ∀ p, SigmaFinite (μ p) := fun p ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      ⟨by rw [(inferInstance : IsProbabilityMeasure (μ p)).measure_univ]; exact ENNReal.one_lt_top⟩
  have hset : {g : Fin N × Fin N → ℝ | S ⊆ largeSet N ε g} =
      Set.univ.pi fun p ↦ if p ∈ S then {x : ℝ | stage2Cutoff N ε p < |x|} else Set.univ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Finset.subset_iff, mem_largeSet]
    constructor
    · intro h p; split_ifs with hp
      · exact h hp
      · trivial
    · intro h p hp
      have := h p; simp only [hp, ↓reduceIte] at this; exact this
  rw [measureReal_def, hset, @Measure.pi_pi _ _ _ _ _ hsf, ENNReal.toReal_prod]
  rw [← Finset.prod_mul_prod_compl S]
  have h1 :
      ∏ p ∈ S, (μ p (if p ∈ S then {x : ℝ | stage2Cutoff N ε p < |x|} else Set.univ)).toReal =
      ∏ p ∈ S, tailProb (μ p) (stage2Cutoff N ε p) :=
    Finset.prod_congr rfl fun p hp ↦ by simp [hp, tailProb_def, measureReal_def]
  have h2 :
      ∏ p ∈ Sᶜ, (μ p (if p ∈ S then {x : ℝ | stage2Cutoff N ε p < |x|} else Set.univ)).toReal =
      1 :=
    Finset.prod_eq_one fun p hp ↦ by
      have hnot : p ∉ S := Finset.mem_compl.mp hp
      simp [hnot]
  rw [h1, h2, mul_one]

/-- Markov bound on the cardinality of a filtered subset of `largeSet N ε g`. -/
theorem prob_card_filter_largeSet_gt_le {N : ℕ} {ε : ℝ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (Q : Fin N × Fin N → Prop) [DecidablePred Q] {t : ℝ}
    (ht : 0 < t) :
    (Measure.pi μ).real {g | t < (((largeSet N ε g).filter Q).card : ℝ)} ≤
      (∑ p ∈ Finset.univ.filter Q, tailProb (μ p) (stage2Cutoff N ε p)) / t := by
  have hfin_pi : IsFiniteMeasure (Measure.pi μ) := isFiniteMeasure_pi_prob μ inferInstance
  let f : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ (((largeSet N ε g).filter Q).card : ℝ)
  have hf_eq (g : Fin N × Fin N → ℝ) :
      f g = ∑ p ∈ Finset.univ.filter Q,
        Set.indicator {g' : Fin N × Fin N → ℝ | stage2Cutoff N ε p < |g' p|}
          (fun _ ↦ (1 : ℝ)) g := by
    have hcomm : (largeSet N ε g).filter Q =
        (Finset.univ.filter Q).filter (fun p ↦ stage2Cutoff N ε p < |g p|) := by
      ext p; simp [largeSet_def, and_comm]
    dsimp only [f]
    rw [hcomm]
    simp only [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : stage2Cutoff N ε p < |g p| <;> simp [Set.indicator, h]
  have hmeas_ind (p : Fin N × Fin N) :
      MeasurableSet {g' : Fin N × Fin N → ℝ | stage2Cutoff N ε p < |g' p|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply p))
  have hint_ind (p : Fin N × Fin N) :
      Integrable (Set.indicator {g' : Fin N × Fin N → ℝ | stage2Cutoff N ε p < |g' p|}
        (fun _ ↦ (1 : ℝ))) (Measure.pi μ) :=
    (@integrable_const _ _ _ _ _ hfin_pi (1 : ℝ)).indicator (hmeas_ind p)
  have hint_f : Integrable f (Measure.pi μ) := by
    rw [show f = _ from funext hf_eq]
    exact integrable_finset_sum_aux _ fun p _ ↦ hint_ind p
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun g ↦ Nat.cast_nonneg ((largeSet N ε g).filter Q).card)
    hint_f t
  have hmono : (Measure.pi μ).real {g | t < f g} ≤ (Measure.pi μ).real {g | t ≤ f g} :=
    measureReal_mono_pi inferInstance fun g (hg : t < f g) ↦ le_of_lt hg
  have hint_val : ∫ g, f g ∂(Measure.pi μ) =
      ∑ p ∈ Finset.univ.filter Q, tailProb (μ p) (stage2Cutoff N ε p) := by
    rw [show f = _ from funext hf_eq, integral_finset_sum_aux _ fun p _ ↦ hint_ind p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ) (hmeas_ind p), smul_eq_mul, mul_one]
    have hset : {g' : Fin N × Fin N → ℝ | stage2Cutoff N ε p < |g' p|} =
        {g' | ({p} : Finset (Fin N × Fin N)) ⊆ largeSet N ε g'} := by
      ext g'; simp
    rw [hset, pi_measureReal_subset_largeSet, Finset.prod_singleton]
  rw [le_div_iff₀ ht, mul_comm]
  calc t * (Measure.pi μ).real {g | t < f g}
      ≤ t * (Measure.pi μ).real {g | t ≤ f g} := mul_le_mul_of_nonneg_left hmono ht.le
    _ ≤ ∫ g, f g ∂(Measure.pi μ) := hmk
    _ = ∑ p ∈ Finset.univ.filter Q, tailProb (μ p) (stage2Cutoff N ε p) := hint_val

/-- Oriented coordinate helper for an undirected edge `{i, j}`. -/
private def edgeCoord {N : ℕ} (i j : Fin N) (b : Bool) : Fin N × Fin N :=
  if b then (i, j) else (j, i)

/-- Off-diagonal witness for `offAdj T i j`: there exists a direction bit `b` with
`edgeCoord i j b ∈ T`. -/
private theorem exists_edgeCoord_mem_of_offAdj {N : ℕ} {T : Finset (Fin N × Fin N)} {i j : Fin N}
    (h : offAdj T i j) : ∃ b : Bool, edgeCoord i j b ∈ T := by
  rcases ((offAdj_def T i j).mp h).2 with h1 | h2
  · exact ⟨true, h1⟩
  · exact ⟨false, h2⟩

/-- Two oriented edge coordinates from distinct unordered pairs are distinct. -/
private theorem edgeCoord_ne_of_ne {N : ℕ} {i₁ j₁ i₂ j₂ : Fin N} (b₁ b₂ : Bool)
    (h : ¬ ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂))) :
    edgeCoord i₁ j₁ b₁ ≠ edgeCoord i₂ j₂ b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [edgeCoord, Bool.false_eq_true, ↓reduceIte, ne_eq,
    Prod.mk.injEq] <;> tauto

/-- Union bound for the `offDeg ≥ 3` bad event. -/
private theorem prob_exists_offDeg_ge_three_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    (Measure.pi (coordLawStage1 ε P H)).real
      {g | ¬ ∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2} ≤
      8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) * min ε 1 / 4) := by
  set μ := coordLawStage1 ε P H
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  set ε₀ := min ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let I := Fin N × Fin N × Fin N × Fin N × Bool × Bool × Bool
  let valid : I → Prop := fun t ↦
    let i := t.1; let j₁ := t.2.1; let j₂ := t.2.2.1; let j₃ := t.2.2.2.1
    i ≠ j₁ ∧ i ≠ j₂ ∧ i ≠ j₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃
  let S : I → Finset (Fin N × Fin N) := fun t ↦
    {edgeCoord t.1 t.2.1 t.2.2.2.2.1, edgeCoord t.1 t.2.2.1 t.2.2.2.2.2.1,
      edgeCoord t.1 t.2.2.2.1 t.2.2.2.2.2.2}
  have hsub : {g : Fin N × Fin N → ℝ | ¬ ∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2} ⊆
      ⋃ t ∈ (Finset.univ.filter valid), {g | S t ⊆ largeSet N ε g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨i, hi⟩ := hg
    rw [offDeg_def] at hi
    have hcard : 3 ≤ (Finset.univ.filter (offAdj (largeSet N ε g) i)).card := hi
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨j₁, j₂, j₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs_card
    have ha1 : offAdj (largeSet N ε g) i j₁ := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have ha2 : offAdj (largeSet N ε g) i j₂ := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have ha3 : offAdj (largeSet N ε g) i j₃ := (Finset.mem_filter.mp (hs_sub (by simp))).2
    obtain ⟨b₁, hb₁⟩ := exists_edgeCoord_mem_of_offAdj ha1
    obtain ⟨b₂, hb₂⟩ := exists_edgeCoord_mem_of_offAdj ha2
    obtain ⟨b₃, hb₃⟩ := exists_edgeCoord_mem_of_offAdj ha3
    let t : I := (i, j₁, j₂, j₃, b₁, b₂, b₃)
    refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨((offAdj_def _ _ _).mp ha1).1, ((offAdj_def _ _ _).mp ha2).1,
        ((offAdj_def _ _ _).mp ha3).1, h12, h13, h23⟩⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, S, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hb₁, hb₂, hb₃⟩
  have hterm (t : I) (ht : valid t) :
      (Measure.pi μ).real {g | S t ⊆ largeSet N ε g} ≤
        32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4) := by
    rw [@pi_measureReal_subset_largeSet N ε μ hprob (S t)]
    rcases ht with ⟨h1, h2, h3, h12, h13, h23⟩
    have hne12 : edgeCoord t.1 t.2.1 t.2.2.2.2.1 ≠ edgeCoord t.1 t.2.2.1 t.2.2.2.2.2.1 :=
      edgeCoord_ne_of_ne _ _ fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h12 h) (fun ⟨h, _⟩ ↦ h2 h)
    have hne13 : edgeCoord t.1 t.2.1 t.2.2.2.2.1 ≠ edgeCoord t.1 t.2.2.2.1 t.2.2.2.2.2.2 :=
      edgeCoord_ne_of_ne _ _ fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h13 h) (fun ⟨h, _⟩ ↦ h3 h)
    have hne23 : edgeCoord t.1 t.2.2.1 t.2.2.2.2.2.1 ≠ edgeCoord t.1 t.2.2.2.1 t.2.2.2.2.2.2 :=
      edgeCoord_ne_of_ne _ _ fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h23 h) (fun ⟨h, _⟩ ↦ h3 h)
    have hcard_S : (S t).card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hoff (p : Fin N × Fin N) (hp : p ∈ S t) :
        tailProb (μ p) (stage2Cutoff N ε p) ≤ 32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4) := by
      have hpne : p.1 ≠ p.2 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · cases t.2.2.2.2.1 <;> simp [edgeCoord, h1, h1.symm]
        · cases t.2.2.2.2.2.1 <;> simp [edgeCoord, h2, h2.symm]
        · cases t.2.2.2.2.2.2 <;> simp [edgeCoord, h3, h3.symm]
      have hbd := tailProb_coordLawStage1_le hN hε hM hW hmem hmom p
      simpa [μ, ite_eq_right hpne] using hbd
    calc ∏ p ∈ S t, tailProb (μ p) (stage2Cutoff N ε p)
        ≤ ∏ _p ∈ S t, (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) :=
          Finset.prod_le_prod₀ (fun p _ ↦ (@tailProb_mem_Icc (μ p) (hprob p) _).1) hoff
      _ = (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) ^ 3 := by
          rw [Finset.prod_const, hcard_S]
      _ = 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          congr 2; push_cast; ring
  have hcard_I : ((Finset.univ.filter valid).card : ℝ) ≤ 8 * (N : ℝ) ^ (4 : ℝ) := by
    have hle : (Finset.univ.filter valid).card ≤ Fintype.card I :=
      Finset.card_le_univ _
    have hcard_eq : Fintype.card I = 8 * N ^ 4 := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    calc ((Finset.univ.filter valid).card : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hle
      _ = 8 * (N : ℝ) ^ (4 : ℕ) := by rw [hcard_eq]; push_cast; rfl
      _ = 8 * (N : ℝ) ^ (4 : ℝ) := by rw [← Real.rpow_natCast (N : ℝ) 4]; norm_num
  calc (Measure.pi μ).real {g | ¬ ∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2}
      ≤ (Measure.pi μ).real (⋃ t ∈ Finset.univ.filter valid, {g | S t ⊆ largeSet N ε g}) :=
        measureReal_mono_pi hprob hsub
    _ ≤ ∑ t ∈ Finset.univ.filter valid, (Measure.pi μ).real {g | S t ⊆ largeSet N ε g} :=
        measureReal_biUnion_finset_le_pi hprob _ _
    _ ≤ ∑ _t ∈ Finset.univ.filter valid,
          (32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) :=
        Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_filter.mp ht).2
    _ = ((Finset.univ.filter valid).card : ℝ) *
          (32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) := by simp
    _ ≤ (8 * (N : ℝ) ^ (4 : ℝ)) *
          (32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) :=
        mul_le_mul_of_nonneg_right hcard_I (by positivity)
    _ = 8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) := by
        have hrw : (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4) =
            (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        calc _ = 8 * 32 ^ 3 * (M + 1) ^ 3 *
              ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) := by ring
          _ = 8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) := by rw [hrw]

/-- Union bound for the bad event that some edge has endpoint degree sum `≥ 4` while max degree
is `≤ 2`. -/
private theorem prob_exists_edge_deg_sum_ge_four_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    (Measure.pi (coordLawStage1 ε P H)).real
      {g | (∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2) ∧
        ¬ ∀ i j : Fin N, offAdj (largeSet N ε g) i j →
          offDeg (largeSet N ε g) i + offDeg (largeSet N ε g) j ≤ 3} ≤
      8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) * min ε 1 / 4) := by
  set μ := coordLawStage1 ε P H
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  set ε₀ := min ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let I := Fin N × Fin N × Fin N × Fin N × Bool × Bool × Bool
  let valid : I → Prop := fun t ↦
    let i := t.1; let j := t.2.1; let u := t.2.2.1; let v := t.2.2.2.1
    i ≠ j ∧ i ≠ u ∧ j ≠ v ∧ u ≠ j ∧ v ≠ i
  let S : I → Finset (Fin N × Fin N) := fun t ↦
    {edgeCoord t.1 t.2.1 t.2.2.2.2.1, edgeCoord t.1 t.2.2.1 t.2.2.2.2.2.1,
      edgeCoord t.2.1 t.2.2.2.1 t.2.2.2.2.2.2}
  have hsub : {g : Fin N × Fin N → ℝ |
      (∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2) ∧
      ¬ ∀ i j : Fin N, offAdj (largeSet N ε g) i j →
        offDeg (largeSet N ε g) i + offDeg (largeSet N ε g) j ≤ 3} ⊆
      ⋃ t ∈ (Finset.univ.filter valid), {g | S t ⊆ largeSet N ε g} := by
    intro g ⟨hdeg2, hnot⟩
    simp only [not_forall, not_le] at hnot
    obtain ⟨i, j, hij, hsum⟩ := hnot
    have hdi : offDeg (largeSet N ε g) i = 2 := by have := hdeg2 i; have := hdeg2 j; omega
    have hdj : offDeg (largeSet N ε g) j = 2 := by have := hdeg2 i; have := hdeg2 j; omega
    have hj_mem : j ∈ Finset.univ.filter (offAdj (largeSet N ε g) i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hi_mem : i ∈ Finset.univ.filter (offAdj (largeSet N ε g) j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, offAdj_symm hij⟩
    have hu_pos : 0 < ((Finset.univ.filter (offAdj (largeSet N ε g) i)).erase j).card := by
      rw [Finset.card_erase_of_mem hj_mem, ← offDeg_def]; omega
    have hv_pos : 0 < ((Finset.univ.filter (offAdj (largeSet N ε g) j)).erase i).card := by
      rw [Finset.card_erase_of_mem hi_mem, ← offDeg_def]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hu_pos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hv_pos
    rcases Finset.mem_erase.mp hu with ⟨huj, hu_adj⟩
    rcases Finset.mem_erase.mp hv with ⟨hvi, hv_adj⟩
    have hiu : offAdj (largeSet N ε g) i u := (Finset.mem_filter.mp hu_adj).2
    have hjv : offAdj (largeSet N ε g) j v := (Finset.mem_filter.mp hv_adj).2
    obtain ⟨b₁, hb₁⟩ := exists_edgeCoord_mem_of_offAdj hij
    obtain ⟨b₂, hb₂⟩ := exists_edgeCoord_mem_of_offAdj hiu
    obtain ⟨b₃, hb₃⟩ := exists_edgeCoord_mem_of_offAdj hjv
    let t : I := (i, j, u, v, b₁, b₂, b₃)
    refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨((offAdj_def _ _ _).mp hij).1, ((offAdj_def _ _ _).mp hiu).1,
        ((offAdj_def _ _ _).mp hjv).1, huj, hvi⟩⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, S, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hb₁, hb₂, hb₃⟩
  have hterm (t : I) (ht : valid t) :
      (Measure.pi μ).real {g | S t ⊆ largeSet N ε g} ≤
        32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4) := by
    rw [@pi_measureReal_subset_largeSet N ε μ hprob (S t)]
    rcases ht with ⟨hij, hiu, hjv, huj, hvi⟩
    have hne12 : edgeCoord t.1 t.2.1 t.2.2.2.2.1 ≠ edgeCoord t.1 t.2.2.1 t.2.2.2.2.2.1 :=
      edgeCoord_ne_of_ne _ _ fun h ↦ h.elim (fun ⟨_, h⟩ ↦ huj h.symm) (fun ⟨h, _⟩ ↦ hiu h)
    have hne13 : edgeCoord t.1 t.2.1 t.2.2.2.2.1 ≠ edgeCoord t.2.1 t.2.2.2.1 t.2.2.2.2.2.2 :=
      edgeCoord_ne_of_ne _ _ fun h ↦ h.elim (fun ⟨h, _⟩ ↦ hij h) (fun ⟨h, _⟩ ↦ hvi h.symm)
    have hne23 : edgeCoord t.1 t.2.2.1 t.2.2.2.2.2.1 ≠ edgeCoord t.2.1 t.2.2.2.1 t.2.2.2.2.2.2 :=
      edgeCoord_ne_of_ne _ _ fun h ↦ h.elim (fun ⟨h, _⟩ ↦ hij h) (fun ⟨_, h⟩ ↦ huj h)
    have hcard_S : (S t).card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hoff (p : Fin N × Fin N) (hp : p ∈ S t) :
        tailProb (μ p) (stage2Cutoff N ε p) ≤ 32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4) := by
      have hpne : p.1 ≠ p.2 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · cases t.2.2.2.2.1 <;> simp [edgeCoord, hij, hij.symm]
        · cases t.2.2.2.2.2.1 <;> simp [edgeCoord, hiu, hiu.symm]
        · cases t.2.2.2.2.2.2 <;> simp [edgeCoord, hjv, hjv.symm]
      have hbd := tailProb_coordLawStage1_le hN hε hM hW hmem hmom p
      simpa [μ, ite_eq_right hpne] using hbd
    calc ∏ p ∈ S t, tailProb (μ p) (stage2Cutoff N ε p)
        ≤ ∏ _p ∈ S t, (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) :=
          Finset.prod_le_prod₀ (fun p _ ↦ (@tailProb_mem_Icc (μ p) (hprob p) _).1) hoff
      _ = (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) ^ 3 := by
          rw [Finset.prod_const, hcard_S]
      _ = 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          congr 2; push_cast; ring
  have hcard_I : ((Finset.univ.filter valid).card : ℝ) ≤ 8 * (N : ℝ) ^ (4 : ℝ) := by
    have hle : (Finset.univ.filter valid).card ≤ Fintype.card I := Finset.card_le_univ _
    have hcard_eq : Fintype.card I = 8 * N ^ 4 := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    calc ((Finset.univ.filter valid).card : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hle
      _ = 8 * (N : ℝ) ^ (4 : ℕ) := by rw [hcard_eq]; push_cast; rfl
      _ = 8 * (N : ℝ) ^ (4 : ℝ) := by rw [← Real.rpow_natCast (N : ℝ) 4]; norm_num
  calc (Measure.pi μ).real _
      ≤ (Measure.pi μ).real (⋃ t ∈ Finset.univ.filter valid, {g | S t ⊆ largeSet N ε g}) :=
        measureReal_mono_pi hprob hsub
    _ ≤ ∑ t ∈ Finset.univ.filter valid, (Measure.pi μ).real {g | S t ⊆ largeSet N ε g} :=
        measureReal_biUnion_finset_le_pi hprob _ _
    _ ≤ ∑ _t ∈ Finset.univ.filter valid,
          (32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) :=
        Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_filter.mp ht).2
    _ = ((Finset.univ.filter valid).card : ℝ) *
          (32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) := by simp
    _ ≤ (8 * (N : ℝ) ^ (4 : ℝ)) *
          (32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) :=
        mul_le_mul_of_nonneg_right hcard_I (by positivity)
    _ = 8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) := by
        have hrw : (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4) =
            (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        calc _ = 8 * 32 ^ 3 * (M + 1) ^ 3 *
              ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) - 3 * ε₀ / 4)) := by ring
          _ = 8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) := by rw [hrw]

/-- Union bound for the bad event that some vertex has both a large diagonal and an incident
off-diagonal edge. -/
private theorem prob_exists_diagLarge_and_offDeg_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    (Measure.pi (coordLawStage1 ε P H)).real
      {g | ¬ ∀ i : Fin N, isDiagLarge (largeSet N ε g) i → offDeg (largeSet N ε g) i = 0} ≤
      2 * 32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-min ε 1 / 3) := by
  set μ := coordLawStage1 ε P H
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  set ε₀ := min ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let I := Fin N × Fin N × Bool
  let valid : I → Prop := fun t ↦ t.1 ≠ t.2.1
  let S : I → Finset (Fin N × Fin N) := fun t ↦ {(t.1, t.1), edgeCoord t.1 t.2.1 t.2.2}
  have hsub : {g : Fin N × Fin N → ℝ |
      ¬ ∀ i : Fin N, isDiagLarge (largeSet N ε g) i → offDeg (largeSet N ε g) i = 0} ⊆
      ⋃ t ∈ (Finset.univ.filter valid), {g | S t ⊆ largeSet N ε g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, not_forall] at hg
    obtain ⟨i, hd, hpos⟩ := hg
    rw [offDeg_def] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
    have hij : offAdj (largeSet N ε g) i j := (Finset.mem_filter.mp hj).2
    obtain ⟨b, hb⟩ := exists_edgeCoord_mem_of_offAdj hij
    refine Set.mem_iUnion₂.mpr ⟨(i, j, b),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((offAdj_def _ _ _).mp hij).1⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, S, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(isDiagLarge_def _ _).mp hd, hb⟩
  have hterm (t : I) (ht : valid t) :
      (Measure.pi μ).real {g | S t ⊆ largeSet N ε g} ≤
        32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3) := by
    rw [@pi_measureReal_subset_largeSet N ε μ hprob (S t)]
    have hne1 : t.1 ≠ t.2.1 := ht
    have hne : (t.1, t.1) ≠ edgeCoord t.1 t.2.1 t.2.2 := by
      cases t.2.2 <;> simp [edgeCoord, hne1]
    have hprod : ∏ p ∈ S t, tailProb (μ p) (stage2Cutoff N ε p) =
        tailProb (μ (t.1, t.1)) (stage2Cutoff N ε (t.1, t.1)) *
        tailProb (μ (edgeCoord t.1 t.2.1 t.2.2))
          (stage2Cutoff N ε (edgeCoord t.1 t.2.1 t.2.2)) := by
      simp [S, Finset.prod_pair hne]
    rw [hprod]
    have hd := tailProb_coordLawStage1_le hN hε hM hW hmem hmom (t.1, t.1)
    simp only [↓reduceIte] at hd
    have hpne : (edgeCoord t.1 t.2.1 t.2.2).1 ≠ (edgeCoord t.1 t.2.1 t.2.2).2 := by
      cases t.2.2
      · simp [edgeCoord, hne1.symm]
      · simp [edgeCoord, hne1]
    have ho := tailProb_coordLawStage1_le hN hε hM hW hmem hmom (edgeCoord t.1 t.2.1 t.2.2)
    rw [ite_eq_right hpne] at ho
    calc tailProb (μ (t.1, t.1)) (stage2Cutoff N ε (t.1, t.1)) *
            tailProb (μ (edgeCoord t.1 t.2.1 t.2.2)) (stage2Cutoff N ε (edgeCoord t.1 t.2.1 t.2.2))
        ≤ (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) *
          (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) :=
          mul_le_mul hd ho (@tailProb_mem_Icc (μ _) (hprob _) _).1 (by positivity)
      _ = 32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3) := by
          have hrw : (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4) =
              (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3) := by
            rw [← Real.rpow_add hNpos]; congr 1; ring
          calc _ = 32 ^ 2 * (M + 1) ^ 2 *
                ((N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) := by ring
            _ = 32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3) := by rw [hrw]
  have hcard_I : ((Finset.univ.filter valid).card : ℝ) ≤ 2 * (N : ℝ) ^ (2 : ℝ) := by
    have hle : (Finset.univ.filter valid).card ≤ Fintype.card I := Finset.card_le_univ _
    have hcard_eq : Fintype.card I = 2 * N ^ 2 := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
    calc ((Finset.univ.filter valid).card : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hle
      _ = 2 * (N : ℝ) ^ (2 : ℕ) := by rw [hcard_eq]; push_cast; rfl
      _ = 2 * (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast (N : ℝ) 2]; norm_num
  calc (Measure.pi μ).real _
      ≤ (Measure.pi μ).real (⋃ t ∈ Finset.univ.filter valid, {g | S t ⊆ largeSet N ε g}) :=
        measureReal_mono_pi hprob hsub
    _ ≤ ∑ t ∈ Finset.univ.filter valid, (Measure.pi μ).real {g | S t ⊆ largeSet N ε g} :=
        measureReal_biUnion_finset_le_pi hprob _ _
    _ ≤ ∑ _t ∈ Finset.univ.filter valid, (32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3)) :=
        Finset.sum_le_sum fun t ht ↦ hterm t (Finset.mem_filter.mp ht).2
    _ = ((Finset.univ.filter valid).card : ℝ) *
          (32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3)) := by simp
    _ ≤ (2 * (N : ℝ) ^ (2 : ℝ)) * (32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3)) :=
        mul_le_mul_of_nonneg_right hcard_I (by positivity)
    _ = 2 * 32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-ε₀ / 3) := by
        have hrw : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3) =
            (N : ℝ) ^ (-ε₀ / 3) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        calc _ = 2 * 32 ^ 2 * (M + 1) ^ 2 *
              ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) - ε₀ / 3)) := by ring
          _ = 2 * 32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-ε₀ / 3) := by rw [hrw]

/-- Combined high-probability bound for the Stage 2 `GoodGraph` event. -/
theorem prob_not_goodGraph_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    (Measure.pi (coordLawStage1 ε P H)).real {g | ¬ GoodGraph N ε (largeSet N ε g)} ≤
      600000 * (M + 1) ^ 3 * (N : ℝ) ^ (-min ε 1 / 24) := by
  set μ := coordLawStage1 ε P H
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  let E1 := {g : Fin N × Fin N → ℝ | ¬ ∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2}
  let E2 := {g : Fin N × Fin N → ℝ |
    (∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2) ∧
    ¬ ∀ i j : Fin N, offAdj (largeSet N ε g) i j →
      offDeg (largeSet N ε g) i + offDeg (largeSet N ε g) j ≤ 3}
  let E3 := {g : Fin N × Fin N → ℝ |
    ¬ ∀ i : Fin N, isDiagLarge (largeSet N ε g) i → offDeg (largeSet N ε g) i = 0}
  let E4 := {g : Fin N × Fin N → ℝ |
    (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) <
      (((largeSet N ε g).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ)}
  let E5 := {g : Fin N × Fin N → ℝ |
    (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24) <
      (((largeSet N ε g).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ)}
  have hsub : {g | ¬ GoodGraph N ε (largeSet N ε g)} ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro g hg
    by_cases h1 : ∀ i : Fin N, offDeg (largeSet N ε g) i ≤ 2
    · by_cases h2 : ∀ i j : Fin N, offAdj (largeSet N ε g) i j →
          offDeg (largeSet N ε g) i + offDeg (largeSet N ε g) j ≤ 3
      · by_cases h3 : ∀ i : Fin N, isDiagLarge (largeSet N ε g) i →
            offDeg (largeSet N ε g) i = 0
        · by_cases h4 : (((largeSet N ε g).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) ≤
              (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8)
          · by_cases h5 :
                (((largeSet N ε g).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) ≤
                  (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)
            · exact absurd ((goodGraph_def _ _ _).mpr ⟨h1, h2, h3, h4, h5⟩) hg
            · exact Or.inr (lt_of_not_ge h5)
          · exact Or.inl (Or.inr (lt_of_not_ge h4))
        · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
  have hE1 := prob_exists_offDeg_ge_three_le hN hε hM hW hmem hmom
  have hE2 := prob_exists_edge_deg_sum_ge_four_le hN hε hM hW hmem hmom
  have hE3 := prob_exists_diagLarge_and_offDeg_le hN hε hM hW hmem hmom
  have hE4 : (Measure.pi μ).real E4 ≤ 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 8) := by
    have hmk := @prob_card_filter_largeSet_gt_le N ε μ hprob (fun p ↦ p.1 ≠ p.2) _
      ((N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8)) (Real.rpow_pos_of_pos hNpos _)
    refine hmk.trans ?_
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
        tailProb (μ p) (stage2Cutoff N ε p) ≤
        (N : ℝ) ^ (2 : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
            (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hpne := (Finset.mem_filter.mp hp).2
            have hbd := tailProb_coordLawStage1_le hN hε hM hW hmem hmom p
            simpa [μ, ite_eq_right hpne] using hbd
        _ = ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).card : ℝ) *
              (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) := by simp
        _ ≤ (N : ℝ) ^ (2 : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4)) := by
            have hc : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).card : ℝ) ≤
                (N : ℝ) ^ (2 : ℝ) := by
              have hle : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)).card ≤ N * N := by
                simpa [Fintype.card_prod, Fintype.card_fin] using
                  Finset.card_le_univ (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2))
              calc _ ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hle
                _ = (N : ℝ) ^ (2 : ℕ) := by push_cast; ring
                _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast (N : ℝ) 2]; norm_num
            exact mul_le_mul_of_nonneg_right hc (by positivity)
    refine (div_le_div_of_nonneg_right hsum (Real.rpow_pos_of_pos hNpos _).le).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
    have hrw : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4) *
        (N : ℝ) ^ (-((2 : ℝ) / 3 - ε₀ / 8)) = (N : ℝ) ^ (-ε₀ / 8) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    exact le_of_eq (calc _ = 32 * (M + 1) * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 3 - ε₀ / 4) *
          (N : ℝ) ^ (-((2 : ℝ) / 3 - ε₀ / 8))) := by ring
      _ = 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 8) := by rw [hrw])
  have hE5 : (Measure.pi μ).real E5 ≤ 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := by
    have hmk := @prob_card_filter_largeSet_gt_le N ε μ hprob (fun p ↦ p.1 = p.2) _
      ((N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)) (Real.rpow_pos_of_pos hNpos _)
    refine hmk.trans ?_
    have hcard_diag : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
      have heq : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin N ↦ (i, i)) := by
        ext ⟨i, j⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using congrArg Prod.fst h),
        Finset.card_fin]
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
        tailProb (μ p) (stage2Cutoff N ε p) ≤
        (N : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
            (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) :=
          Finset.sum_le_sum fun p hp ↦ by
            have hpeq := (Finset.mem_filter.mp hp).2
            have hbd := tailProb_coordLawStage1_le hN hε hM hW hmem hmom p
            simpa [μ, ite_eq_left hpeq] using hbd
        _ = (N : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) := by
            simp [hcard_diag]
    refine (div_le_div_of_nonneg_right hsum (Real.rpow_pos_of_pos hNpos _).le).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
    have hrw : (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12) *
        (N : ℝ) ^ (-((1 : ℝ) / 3 - ε₀ / 24)) = (N : ℝ) ^ (-ε₀ / 24) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    rw [Real.rpow_one] at hrw
    exact le_of_eq (calc _ = 32 * (M + 1) * ((N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12) *
          (N : ℝ) ^ (-((1 : ℝ) / 3 - ε₀ / 24))) := by ring
      _ = 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := by rw [hrw])
  have hM1 : 1 ≤ M + 1 := by linarith
  have hM2 : M + 1 ≤ (M + 1) ^ 3 := by nlinarith
  have hM23 : (M + 1) ^ 2 ≤ (M + 1) ^ 3 := by nlinarith
  have hpow1 : (N : ℝ) ^ (-(3 : ℝ) * ε₀ / 4) ≤ (N : ℝ) ^ (-ε₀ / 24) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hpow2 : (N : ℝ) ^ (-ε₀ / 3) ≤ (N : ℝ) ^ (-ε₀ / 24) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hpow3 : (N : ℝ) ^ (-ε₀ / 8) ≤ (N : ℝ) ^ (-ε₀ / 24) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hunion : (Measure.pi μ).real {g | ¬ GoodGraph N ε (largeSet N ε g)} ≤
      (Measure.pi μ).real E1 + (Measure.pi μ).real E2 + (Measure.pi μ).real E3 +
      (Measure.pi μ).real E4 + (Measure.pi μ).real E5 := by
    calc (Measure.pi μ).real {g | ¬ GoodGraph N ε (largeSet N ε g)}
        ≤ (Measure.pi μ).real (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) := measureReal_mono_pi hprob hsub
      _ ≤ (Measure.pi μ).real (E1 ∪ E2 ∪ E3 ∪ E4) + (Measure.pi μ).real E5 :=
          measureReal_union_le_pi hprob _ _
      _ ≤ (Measure.pi μ).real (E1 ∪ E2 ∪ E3) + (Measure.pi μ).real E4 + (Measure.pi μ).real E5 := by
          linarith [measureReal_union_le_pi hprob (E1 ∪ E2 ∪ E3) E4]
      _ ≤ (Measure.pi μ).real (E1 ∪ E2) + (Measure.pi μ).real E3 + (Measure.pi μ).real E4 +
          (Measure.pi μ).real E5 := by
          linarith [measureReal_union_le_pi hprob (E1 ∪ E2) E3]
      _ ≤ (Measure.pi μ).real E1 + (Measure.pi μ).real E2 + (Measure.pi μ).real E3 +
          (Measure.pi μ).real E4 + (Measure.pi μ).real E5 := by
          linarith [measureReal_union_le_pi hprob E1 E2]
  have hnn : 0 ≤ (N : ℝ) ^ (-ε₀ / 24) := Real.rpow_nonneg hNpos.le _
  have hE1' : (Measure.pi μ).real E1 ≤ 8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) :=
    hE1.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
  have hE2' : (Measure.pi μ).real E2 ≤ 8 * 32 ^ 3 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) :=
    hE2.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
  have hE3' : (Measure.pi μ).real E3 ≤ 2 * 32 ^ 2 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by
    calc _ ≤ 2 * 32 ^ 2 * (M + 1) ^ 2 * (N : ℝ) ^ (-ε₀ / 3) := hE3
      _ ≤ 2 * 32 ^ 2 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by
          have : 2 * 32 ^ 2 * (M + 1) ^ 2 ≤ 2 * 32 ^ 2 * (M + 1) ^ 3 := by linarith
          exact mul_le_mul this hpow2 (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hE4' : (Measure.pi μ).real E4 ≤ 32 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by
    calc _ ≤ 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 8) := hE4
      _ ≤ 32 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by
          have : 32 * (M + 1) ≤ 32 * (M + 1) ^ 3 := by linarith
          exact mul_le_mul this hpow3 (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hE5' : (Measure.pi μ).real E5 ≤ 32 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by
    calc _ ≤ 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := hE5
      _ ≤ 32 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
  have hpos3 : 0 ≤ (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by positivity
  linarith

/-! ### Section 2: `GoodBlockNorms`, `GoodStage2`, and high-probability norm bounds -/

/-- Good block-norm event for a coordinate configuration `g` relative to large set `T`: Stage 1
pointwise coordinate bound on `blockCoords T`, normalized Frobenius norm squared
`≤ 20 * N^{-2/3 - min ε 1 / 24}`, and normalized diagonal `ℓ¹` norm
`≤ 3 * N^{-2/3 - min ε 1 / 24}`. -/
def GoodBlockNorms (N : ℕ) (ε : ℝ) (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) : Prop :=
  (∀ p : Fin N × Fin N, |blockRestrict T g p| ≤ 2 * stage1Cutoff N ε p) ∧
  (∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T g i j‖ ^ 2) / (N : ℝ) ≤
    20 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ∧
  (∑ i : Fin N, ‖blockMatrix T g i i‖) / (N : ℝ) ≤
    3 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24)

/-- Definitional expansion of `GoodBlockNorms`. -/
theorem goodBlockNorms_def (N : ℕ) (ε : ℝ) (T : Finset (Fin N × Fin N)) (g : Fin N × Fin N → ℝ) :
    GoodBlockNorms N ε T g ↔
      (∀ p : Fin N × Fin N, |blockRestrict T g p| ≤ 2 * stage1Cutoff N ε p) ∧
      (∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T g i j‖ ^ 2) / (N : ℝ) ≤
        20 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ∧
      (∑ i : Fin N, ‖blockMatrix T g i i‖) / (N : ℝ) ≤
        3 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by rfl

/-- `GoodBlockNorms` depends on `g` only through `blockRestrict T g`. -/
theorem goodBlockNorms_blockRestrict {N : ℕ} {ε : ℝ} {T : Finset (Fin N × Fin N)}
    (g : Fin N × Fin N → ℝ) :
    GoodBlockNorms N ε T (blockRestrict T g) ↔ GoodBlockNorms N ε T g := by
  have hbr : blockRestrict T (blockRestrict T g) = blockRestrict T g := by
    funext p; simp only [blockRestrict_def]; split_ifs <;> rfl
  have hbm : blockMatrix T (blockRestrict T g) = blockMatrix T g := by
    rw [blockMatrix_def, blockMatrix_def, hbr]
  simp only [goodBlockNorms_def, hbr, hbm]

/-- Combined Stage 2 good event on coordinate configurations `g : Fin N × Fin N → ℝ`. -/
def GoodStage2 (N : ℕ) (ε : ℝ) (g : Fin N × Fin N → ℝ) : Prop :=
  GoodGraph N ε (largeSet N ε g) ∧ GoodBlockNorms N ε (largeSet N ε g) g

/-- Definitional expansion of `GoodStage2`. -/
theorem goodStage2_def (N : ℕ) (ε : ℝ) (g : Fin N × Fin N → ℝ) :
    GoodStage2 N ε g ↔
      GoodGraph N ε (largeSet N ε g) ∧ GoodBlockNorms N ε (largeSet N ε g) g := by rfl

/-- Entrywise Frobenius bound for `hermOfCoord`:
`‖hermOfCoord x i j‖^2 ≤ (x (i, j))^2 + (x (j, i))^2`. -/
theorem norm_hermOfCoord_sq_le {N : ℕ} (x : Fin N × Fin N → ℝ) (i j : Fin N) :
    ‖hermOfCoord x i j‖ ^ 2 ≤ x (i, j) ^ 2 + x (j, i) ^ 2 := by
  rw [hermOfCoord_def]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [ite_eq_left hlt, Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  · simp only [lt_self_iff_false, ↓reduceIte, Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne', Complex.sq_norm, Complex.normSq_mk]
    nlinarith

/-- Frobenius norm squared of `hermOfCoord x` is at most `2 * ∑ p, (x p)^2`. -/
theorem sum_norm_hermOfCoord_sq_le {N : ℕ} (x : Fin N × Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖hermOfCoord x i j‖ ^ 2 ≤
      2 * ∑ p : Fin N × Fin N, x p ^ 2 := by
  calc ∑ i : Fin N, ∑ j : Fin N, ‖hermOfCoord x i j‖ ^ 2
      ≤ ∑ i : Fin N, ∑ j : Fin N, (x (i, j) ^ 2 + x (j, i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ norm_hermOfCoord_sq_le x i j
    _ = (∑ i : Fin N, ∑ j : Fin N, x (i, j) ^ 2) + (∑ i : Fin N, ∑ j : Fin N, x (j, i) ^ 2) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ p : Fin N × Fin N, x p ^ 2 := by
        have h1 : ∑ i : Fin N, ∑ j : Fin N, x (i, j) ^ 2 = ∑ p : Fin N × Fin N, x p ^ 2 :=
          (Fintype.sum_prod_type (fun p : Fin N × Fin N ↦ x p ^ 2)).symm
        have h2 : ∑ i : Fin N, ∑ j : Fin N, x (j, i) ^ 2 = ∑ p : Fin N × Fin N, x p ^ 2 := by
          rw [Finset.sum_comm]
          exact h1
        rw [h1, h2]; ring

/-- Diagonal norm of `hermOfCoord x`: `‖hermOfCoord x i i‖ = |x (i, i)|`. -/
theorem norm_hermOfCoord_diag {N : ℕ} (x : Fin N × Fin N → ℝ) (i : Fin N) :
    ‖hermOfCoord x i i‖ = |x (i, i)| := by
  rw [hermOfCoord_def]
  simp only [lt_self_iff_false, ↓reduceIte]
  rw [show ({ re := x (i, i), im := 0 } : ℂ) = ((x (i, i) : ℝ) : ℂ) from rfl, Complex.norm_real,
    Real.norm_eq_abs]

/-- Deterministic bound on the `blockCoords T \ T` contribution to `∑ p, (blockRestrict T g p)^2`
and `∑ i, |blockRestrict T g (i, i)|` on a `GoodGraph` when `T = largeSet N ε g`. -/
private theorem goodBlockNorms_sdiff_bounds {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {g : Fin N × Fin N → ℝ} (hG : GoodGraph N ε (largeSet N ε g)) :
    (∑ p ∈ blockCoords (largeSet N ε g) \ largeSet N ε g, g p ^ 2) / (N : ℝ) ≤
      8 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ∧
    (∑ p ∈ (blockCoords (largeSet N ε g) \ largeSet N ε g).filter
        (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) / (N : ℝ) ≤
      2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) := by
  set T := largeSet N ε g
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hG' := (goodGraph_def N ε T).mp hG
  have hToff_le : ((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) ≤
      (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) := hG'.2.2.2.1
  have hsmall (p : Fin N × Fin N) (hp : p ∉ T) : |g p| ≤ stage2Cutoff N ε p := by
    have hnot : ¬ stage2Cutoff N ε p < |g p| := by simpa [T, mem_largeSet] using hp
    exact not_lt.mp hnot
  have hcut_off (p : Fin N × Fin N) :
      stage2Cutoff N ε p ≤ (N : ℝ) ^ (-(1 : ℝ) / 6) := by
    rw [stage2Cutoff_def]; split_ifs
    · refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      rw [stage2DiagExp_def, stage2Delta_def]; linarith
    · refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      rw [stage2OffExp_def, stage2Delta_def]; linarith
  have hsq_bound :
      (∑ p ∈ blockCoords T \ T, g p ^ 2) / (N : ℝ) ≤
        8 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by
    have hcard_sdiff : ((blockCoords T \ T).card : ℝ) ≤ 6 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) := by
      have hc : ((blockCoords T \ T).card : ℝ) ≤
          6 * ((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) := by
        exact_mod_cast card_blockCoords_sdiff_le hG
      linarith
    have hterm (p : Fin N × Fin N) (hp : p ∈ blockCoords T \ T) :
        g p ^ 2 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have h1 : |g p| ≤ (N : ℝ) ^ (-(1 : ℝ) / 6) :=
        (hsmall p (Finset.mem_sdiff.mp hp).2).trans (hcut_off p)
      calc g p ^ 2 = |g p| ^ 2 := (sq_abs (g p)).symm
        _ ≤ ((N : ℝ) ^ (-(1 : ℝ) / 6)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
            congr 1; push_cast; ring
    have hsum : ∑ p ∈ blockCoords T \ T, g p ^ 2 ≤
        6 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      calc ∑ p ∈ blockCoords T \ T, g p ^ 2
          ≤ ∑ _p ∈ blockCoords T \ T, (N : ℝ) ^ (-(1 : ℝ) / 3) := Finset.sum_le_sum hterm
        _ = ((blockCoords T \ T).card : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 3) := by simp
        _ ≤ 6 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hcard_sdiff (Real.rpow_nonneg hNpos.le _)
    refine (div_le_div_of_nonneg_right hsum hNpos.le).trans ?_
    rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) from by rw [Real.rpow_neg_one]]
    have hrw : (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) *
        (N : ℝ) ^ (-(1 : ℝ)) = (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 8) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    have hpow : (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 8) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc 6 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ))
        = 6 * ((N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) *
            (N : ℝ) ^ (-(1 : ℝ))) := by ring
      _ = 6 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 8) := by rw [hrw]
      _ ≤ 6 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by linarith
      _ ≤ 8 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by
          linarith [Real.rpow_nonneg hNpos.le (-(2 : ℝ) / 3 - ε₀ / 24)]
  have hdiag_bound :
      (∑ p ∈ (blockCoords T \ T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) / (N : ℝ) ≤
        2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by
    have hcard_d : (((blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) ≤
        2 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) := by
      have hc : (((blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) ≤
          2 * ((T.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).card : ℝ) := by
        exact_mod_cast card_blockCoords_diag_sdiff_le (T := T)
      linarith
    have hterm (p : Fin N × Fin N)
        (hp : p ∈ (blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2) :
        |g p| ≤ (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rcases Finset.mem_filter.mp hp with ⟨hsd, heq⟩
      have h1 := hsmall p (Finset.mem_sdiff.mp hsd).2
      rw [stage2Cutoff_def, ite_eq_left heq, stage2DiagExp_def, stage2Delta_def] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have hsum : ∑ p ∈ (blockCoords T \ T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p| ≤
        2 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
      calc _ ≤ ∑ _p ∈ (blockCoords T \ T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
              (N : ℝ) ^ (-(1 : ℝ) / 3) := Finset.sum_le_sum hterm
        _ = (((blockCoords T \ T).filter fun p : Fin N × Fin N ↦ p.1 = p.2).card : ℝ) *
              (N : ℝ) ^ (-(1 : ℝ) / 3) := by simp
        _ ≤ 2 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hcard_d (Real.rpow_nonneg hNpos.le _)
    refine (div_le_div_of_nonneg_right hsum hNpos.le).trans ?_
    rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) from by rw [Real.rpow_neg_one]]
    have hrw : (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) *
        (N : ℝ) ^ (-(1 : ℝ)) = (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 8) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    have hpow : (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 8) ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc 2 * (N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ (-(1 : ℝ))
        = 2 * ((N : ℝ) ^ ((2 : ℝ) / 3 - ε₀ / 8) * (N : ℝ) ^ (-(1 : ℝ) / 3) *
            (N : ℝ) ^ (-(1 : ℝ))) := by ring
      _ = 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 8) := by rw [hrw]
      _ ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by linarith
  exact ⟨hsq_bound, hdiag_bound⟩

/-- Deterministic helper: `GoodGraph`, Stage 1 coordinate bound, and tail sum bounds imply
`GoodStage2 N ε g`. -/
private theorem goodStage2_of_bounds {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {g : Fin N × Fin N → ℝ}
    (hG : GoodGraph N ε (largeSet N ε g))
    (hsup : ∀ p : Fin N × Fin N, |g p| ≤ 2 * stage1Cutoff N ε p)
    (hfrob : ∑ p : Fin N × Fin N,
        (if stage2Cutoff N ε p < |g p| then |g p| ^ (2 : ℝ) else 0) ≤
        2 * (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24))
    (hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
        (if stage2Cutoff N ε p < |g p| then |g p| ^ (1 : ℝ) else 0) ≤
        (N : ℝ) ^ ((1 : ℝ) / 3 - min ε 1 / 24)) :
    GoodStage2 N ε g := by
  set ε₀ := min ε 1
  set T := largeSet N ε g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsd_both := goodBlockNorms_sdiff_bounds hN hε hG
  refine (goodStage2_def N ε g).mpr ⟨hG, (goodBlockNorms_def N ε T g).mpr ⟨?_, ?_, ?_⟩⟩
  · intro p; rw [blockRestrict_def]; split_ifs
    · exact hsup p
    · simp only [abs_zero]
      have : 0 ≤ stage1Cutoff N ε p := by
        rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
      linarith
  · have hT_eq : ∑ p ∈ T, g p ^ 2 =
        ∑ p : Fin N × Fin N, if stage2Cutoff N ε p < |g p| then |g p| ^ (2 : ℝ) else 0 := by
      rw [show T = Finset.univ.filter (fun p ↦ stage2Cutoff N ε p < |g p|) from rfl,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    have hsplit_sq : ∑ p : Fin N × Fin N, blockRestrict T g p ^ 2 =
        (∑ p ∈ T, g p ^ 2) + (∑ p ∈ blockCoords T \ T, g p ^ 2) := by
      have h1 : ∑ p : Fin N × Fin N, blockRestrict T g p ^ 2 = ∑ p ∈ blockCoords T, g p ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (blockCoords T))]
        · exact Finset.sum_congr rfl fun p hp ↦ by simp [blockRestrict_def, hp]
        · intro p _ hp; simp [blockRestrict_def, hp]
      rw [h1, ← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (subset_blockCoords T)]
    have hT_div : (∑ p ∈ T, g p ^ 2) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by
      rw [hT_eq]
      refine (div_le_div_of_nonneg_right hfrob hNpos.le).trans ?_
      rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) from by rw [Real.rpow_neg_one],
        mul_assoc, ← Real.rpow_add hNpos]
      exact le_of_eq (congrArg (2 * (N : ℝ) ^ ·) (by ring))
    have hsd : (∑ p ∈ blockCoords T \ T, g p ^ 2) / (N : ℝ) ≤
        8 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := hsd_both.1
    calc (∑ i : Fin N, ∑ j : Fin N, ‖blockMatrix T g i j‖ ^ 2) / (N : ℝ)
        = (∑ i : Fin N, ∑ j : Fin N, ‖hermOfCoord (blockRestrict T g) i j‖ ^ 2) / (N : ℝ) := by
          simp only [blockMatrix_def]
      _ ≤ (2 * ∑ p : Fin N × Fin N, blockRestrict T g p ^ 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right (sum_norm_hermOfCoord_sq_le _) hNpos.le
      _ = 2 * ((∑ p ∈ T, g p ^ 2) / (N : ℝ) + (∑ p ∈ blockCoords T \ T, g p ^ 2) / (N : ℝ)) := by
          rw [hsplit_sq]; ring
      _ ≤ 2 * (2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) +
            8 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24)) := by linarith
      _ = 20 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by ring
  · have hdiag_sum_eq : ∑ i : Fin N, ‖blockMatrix T g i i‖ =
        (∑ p ∈ T.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) +
        (∑ p ∈ (blockCoords T \ T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) := by
      have h1 : ∑ i : Fin N, ‖blockMatrix T g i i‖ =
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
            |blockRestrict T g p| := by
        have hfilt : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
            Finset.univ.image (fun i : Fin N ↦ (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
        rw [hfilt, Finset.sum_image (fun a _ b _ h ↦ by simpa using congrArg Prod.fst h)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [blockMatrix_def]; exact norm_hermOfCoord_diag _ i
      have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
            |blockRestrict T g p| =
          ∑ p ∈ (blockCoords T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p| := by
        rw [← Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp [blockRestrict_def, (Finset.mem_filter.mp hp).1]
        · intro p hp1 hp2
          have hnot : p ∉ blockCoords T := fun h ↦
            hp2 (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hp1).2⟩)
          simp [blockRestrict_def, hnot]
      rw [h1, h2, ← Finset.sum_union (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
        ← Finset.filter_union, Finset.union_sdiff_of_subset (subset_blockCoords T)]
    have hTd_eq : ∑ p ∈ T.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p| =
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
          if stage2Cutoff N ε p < |g p| then |g p| ^ (1 : ℝ) else 0 := by
      have hcomm : T.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
          (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).filter
            (fun p ↦ stage2Cutoff N ε p < |g p|) := by
        ext p; simp [T, largeSet_def, and_comm]
      rw [hcomm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    have hTd_div : (∑ p ∈ T.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) / (N : ℝ) ≤
        (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by
      rw [hTd_eq]
      refine (div_le_div_of_nonneg_right hdiag hNpos.le).trans ?_
      rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) from by rw [Real.rpow_neg_one],
        ← Real.rpow_add hNpos]
      exact le_of_eq (congrArg ((N : ℝ) ^ ·) (by ring))
    have hsd : (∑ p ∈ (blockCoords T \ T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
        |g p|) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := hsd_both.2
    calc (∑ i : Fin N, ‖blockMatrix T g i i‖) / (N : ℝ)
        = (∑ p ∈ T.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) / (N : ℝ) +
          (∑ p ∈ (blockCoords T \ T).filter (fun p : Fin N × Fin N ↦ p.1 = p.2), |g p|) /
            (N : ℝ) := by rw [hdiag_sum_eq, add_div]
      _ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) + 2 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) :=
          add_le_add hTd_div hsd
      _ = 3 * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 24) := by ring

/-- Helper: Markov inequality for a finite coordinate sum of truncated power indicators under
`Measure.pi μ`. -/
private theorem prob_sum_indicator_gt_rpow_le {N : ℕ} {ε : ℝ} (μ : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ p)] (S : Finset (Fin N × Fin N)) {q t : ℝ} (ht : 0 < t)
    (hint : ∀ p ∈ S, Integrable (fun x : ℝ ↦
      if stage2Cutoff N ε p < |x| then |x| ^ q else 0) (μ p)) :
    (Measure.pi μ).real {g | t < ∑ p ∈ S,
        if stage2Cutoff N ε p < |g p| then |g p| ^ q else 0} ≤
      (∑ p ∈ S, ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ q else 0) ∂(μ p)) / t := by
  let φ : Fin N × Fin N → ℝ → ℝ := fun p x ↦ if stage2Cutoff N ε p < |x| then |x| ^ q else 0
  have hmp (p : Fin N × Fin N) : MeasurePreserving (Function.eval p) (Measure.pi μ) (μ p) :=
    @measurePreserving_eval _ _ _ _ _ inferInstance p
  have hint_g (p : Fin N × Fin N) (hp : p ∈ S) :
      Integrable (fun g : Fin N × Fin N → ℝ ↦ φ p (g p)) (Measure.pi μ) :=
    (hmp p).integrable_comp_of_integrable (hint p hp)
  have hint_sum : Integrable (fun g : Fin N × Fin N → ℝ ↦ ∑ p ∈ S, φ p (g p)) (Measure.pi μ) :=
    integrable_finset_sum_aux S hint_g
  have hnn : ∀ g : Fin N × Fin N → ℝ, 0 ≤ ∑ p ∈ S, φ p (g p) := fun g ↦
    Finset.sum_nonneg fun p _ ↦ by
      dsimp only [φ]; split_ifs
      · exact Real.rpow_nonneg (abs_nonneg _) q
      · exact le_rfl
  have hmk := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hnn) hint_sum t
  have hmono : (Measure.pi μ).real {g | t < ∑ p ∈ S, φ p (g p)} ≤
      (Measure.pi μ).real {g | t ≤ ∑ p ∈ S, φ p (g p)} :=
    measureReal_mono_pi inferInstance fun _ (hg : t < _) ↦ le_of_lt hg
  have hint_eq : ∫ g, (∑ p ∈ S, φ p (g p)) ∂(Measure.pi μ) =
      ∑ p ∈ S, ∫ x, φ p x ∂(μ p) := by
    rw [integral_finset_sum_aux S hint_g]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hφ_m : Measurable (φ p) :=
      Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        (continuous_abs.measurable.pow_const q) measurable_const
    rw [← (hmp p).map_eq,
      integral_map (measurable_pi_apply p).aemeasurable hφ_m.aestronglyMeasurable]
  rw [le_div_iff₀ ht, mul_comm]
  calc t * (Measure.pi μ).real {g | t < ∑ p ∈ S, φ p (g p)}
      ≤ t * (Measure.pi μ).real {g | t ≤ ∑ p ∈ S, φ p (g p)} :=
        mul_le_mul_of_nonneg_left hmono ht.le
    _ ≤ ∫ g, (∑ p ∈ S, φ p (g p)) ∂(Measure.pi μ) := hmk
    _ = ∑ p ∈ S, ∫ x, φ p x ∂(μ p) := hint_eq

/-- High-probability bound for the combined Stage 2 event `GoodStage2 N ε g`. -/
theorem prob_not_goodStage2_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hmem : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    (Measure.pi (coordLawStage1 ε P H)).real {g | ¬ GoodStage2 N ε g} ≤
      600100 * (M + 1) ^ 3 * (N : ℝ) ^ (-min ε 1 / 24) := by
  set μ := coordLawStage1 ε P H
  have hprob : ∀ p, IsProbabilityMeasure (μ p) := isProbabilityMeasure_coordLawStage1 ε hW
  set ε₀ := min ε 1
  set r := 4 + ε₀
  have hε₀ : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := min_le_right ε 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hτ_pos (p : Fin N × Fin N) : 0 < stage2Cutoff N ε p := by
    rw [stage2Cutoff_def]; split_ifs <;> exact Real.rpow_pos_of_pos hNpos _
  let E_graph := {g : Fin N × Fin N → ℝ | ¬ GoodGraph N ε (largeSet N ε g)}
  let E_sup := {g : Fin N × Fin N → ℝ | ¬ ∀ p : Fin N × Fin N, |g p| ≤ 2 * stage1Cutoff N ε p}
  let E_frob := {g : Fin N × Fin N → ℝ |
    2 * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24) <
      ∑ p : Fin N × Fin N, if stage2Cutoff N ε p < |g p| then |g p| ^ (2 : ℝ) else 0}
  let E_diag := {g : Fin N × Fin N → ℝ |
    (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24) <
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
        if stage2Cutoff N ε p < |g p| then |g p| ^ (1 : ℝ) else 0}
  have hsub : {g | ¬ GoodStage2 N ε g} ⊆ E_graph ∪ E_sup ∪ E_frob ∪ E_diag := by
    intro g hg
    by_cases hG : GoodGraph N ε (largeSet N ε g)
    · by_cases hsup : ∀ p : Fin N × Fin N, |g p| ≤ 2 * stage1Cutoff N ε p
      · by_cases hfrob :
            ∑ p : Fin N × Fin N, (if stage2Cutoff N ε p < |g p| then |g p| ^ (2 : ℝ) else 0) ≤
              2 * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)
        · by_cases hdiag :
              ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
                (if stage2Cutoff N ε p < |g p| then |g p| ^ (1 : ℝ) else 0) ≤
                (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)
          · exact absurd (goodStage2_of_bounds hN hε hG hsup hfrob hdiag) hg
          · exact Or.inr (lt_of_not_ge hdiag)
        · exact Or.inl (Or.inr (lt_of_not_ge hfrob))
      · exact Or.inl (Or.inl (Or.inr hsup))
    · exact Or.inl (Or.inl (Or.inl hG))
  have hE_sup : (Measure.pi μ).real E_sup = 0 := by
    have hae : ∀ᵐ g ∂(Measure.pi μ), ∀ p : Fin N × Fin N, |g p| ≤ 2 * stage1Cutoff N ε p := by
      refine ae_all_iff.mpr fun p ↦ ?_
      exact (@measurePreserving_eval _ _ _ _ _ hprob p).quasiMeasurePreserving.ae
        (ae_abs_le_coordLawStage1 hN ε hW p)
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  have hE_graph := prob_not_goodGraph_le hN hε hM hW hmem hmom
  have hE_frob : (Measure.pi μ).real E_frob ≤ 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := by
    have hint2 (p : Fin N × Fin N) (_ : p ∈ Finset.univ) :
        Integrable (fun x : ℝ ↦ if stage2Cutoff N ε p < |x| then |x| ^ (2 : ℝ) else 0) (μ p) := by
      have hfin : IsFiniteMeasure (μ p) :=
        ⟨by rw [(hprob p).measure_univ]; exact ENNReal.one_lt_top⟩
      refine @Integrable.of_bound _ _ _ _ _ hfin _
        ((Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          (continuous_abs.measurable.pow_const (2 : ℝ)) measurable_const).aestronglyMeasurable)
        ((2 * stage1Cutoff N ε p) ^ (2 : ℝ)) ?_
      filter_upwards [ae_abs_le_coordLawStage1 hN ε hW p] with x hx
      split_ifs
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)
      · rw [norm_zero]; exact Real.rpow_nonneg (by
          have : 0 ≤ stage1Cutoff N ε p := by
            rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
          linarith) _
    have hmk := @prob_sum_indicator_gt_rpow_le N ε μ hprob Finset.univ 2
      (2 * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)) (by positivity) hint2
    refine hmk.trans ?_
    have hterm (p : Fin N × Fin N) :
        ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (2 : ℝ) else 0) ∂(μ p) ≤
          if p.1 = p.2 then 32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)
          else 32 * (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 12) := by
      have ⟨hint_r, hmom_r⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
      have h1 := integral_indicator_gt_rpow_le (X := fun x : ℝ ↦ x)
        (hτ_pos p) (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ r) measurable_id hint_r
      have h2 : ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (2 : ℝ) else 0) ∂(μ p) ≤
          (32 * (M + 1) * (N : ℝ) ^ (-r / 2)) / (stage2Cutoff N ε p) ^ (r - 2) :=
        h1.trans (div_le_div_of_nonneg_right hmom_r (Real.rpow_pos_of_pos (hτ_pos p) _).le)
      refine h2.trans ?_
      rw [stage2Cutoff_def]
      split_ifs
      · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
          ← Real.rpow_add hNpos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
        rw [stage2DiagExp_def, stage2Delta_def]; nlinarith
      · rw [← Real.rpow_mul hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc,
          ← Real.rpow_add hNpos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
        rw [stage2OffExp_def, stage2Delta_def]; nlinarith
    have hsum : ∑ p : Fin N × Fin N,
        ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (2 : ℝ) else 0) ∂(μ p) ≤
        64 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin N × Fin N ↦ p.1 = p.2)]
      have hcard_d : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
        have heq : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
            Finset.univ.image (fun i : Fin N ↦ (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
        rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using congrArg Prod.fst h),
          Finset.card_fin]
      have hsd : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
            ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (2 : ℝ) else 0) ∂(μ p) ≤
          32 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
        calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
              (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) :=
            Finset.sum_le_sum fun p hp ↦ by
              simpa [(Finset.mem_filter.mp hp).2] using hterm p
          _ = (N : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) := by simp [hcard_d]
          _ = 32 * (M + 1) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) := by
              rw [Real.rpow_one]; ring
          _ = 32 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      have hso : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2),
            ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (2 : ℝ) else 0) ∂(μ p) ≤
          32 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
        have hco : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2)).card : ℝ) ≤
            (N : ℝ) ^ (2 : ℝ) := by
          have hle : (Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2)).card ≤ N * N := by
            simpa [Fintype.card_prod, Fintype.card_fin] using
              Finset.card_le_univ (Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2))
          calc _ ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hle
            _ = (N : ℝ) ^ (2 : ℕ) := by push_cast; ring
            _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_natCast (N : ℝ) 2]; norm_num
        calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2),
              (32 * (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 12)) :=
            Finset.sum_le_sum fun p hp ↦ by
              simpa [(Finset.mem_filter.mp hp).2] using hterm p
          _ = ((Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2)).card : ℝ) *
                (32 * (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 12)) := by simp
          _ ≤ (N : ℝ) ^ (2 : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 12)) :=
              mul_le_mul_of_nonneg_right hco (by positivity)
          _ = 32 * (M + 1) * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(5 : ℝ) / 3 - ε₀ / 12)) := by ring
          _ = 32 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      linarith
    refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
    have hrw : (64 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12)) /
        (2 * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)) =
        32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hNpos.le]
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) * (N : ℝ) ^ (-((1 : ℝ) / 3 - ε₀ / 24)) =
          (N : ℝ) ^ (-ε₀ / 24) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc _ = 32 * (M + 1) *
            ((N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) * (N : ℝ) ^ (-((1 : ℝ) / 3 - ε₀ / 24))) := by ring
        _ = 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := by rw [hpow]
    exact le_of_eq hrw
  have hE_diag : (Measure.pi μ).real E_diag ≤ 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) := by
    have hint1 (p : Fin N × Fin N)
        (_ : p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)) :
        Integrable (fun x : ℝ ↦ if stage2Cutoff N ε p < |x| then |x| ^ (1 : ℝ) else 0) (μ p) := by
      have hfin : IsFiniteMeasure (μ p) :=
        ⟨by rw [(hprob p).measure_univ]; exact ENNReal.one_lt_top⟩
      refine @Integrable.of_bound _ _ _ _ _ hfin _
        ((Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          (continuous_abs.measurable.pow_const (1 : ℝ)) measurable_const).aestronglyMeasurable)
        (2 * stage1Cutoff N ε p) ?_
      filter_upwards [ae_abs_le_coordLawStage1 hN ε hW p] with x hx
      split_ifs
      · rw [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg _)]; exact hx
      · rw [norm_zero]
        have : 0 ≤ stage1Cutoff N ε p := by
          rw [stage1Cutoff_def]; split_ifs <;> exact Real.rpow_nonneg hNpos.le _
        linarith
    have hmk := @prob_sum_indicator_gt_rpow_le N ε μ hprob
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2) 1
      ((N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 24)) (by positivity) hint1
    refine hmk.trans ?_
    have hcard_d : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
      have heq : Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
          Finset.univ.image (fun i : Fin N ↦ (i, i)) := by ext ⟨i, j⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by simpa using congrArg Prod.fst h),
        Finset.card_fin]
    have hterm (p : Fin N × Fin N) (hp : p.1 = p.2) :
        ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (1 : ℝ) else 0) ∂(μ p) ≤
          32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12) := by
      have ⟨hint_r, hmom_r⟩ := integral_abs_rpow_coordLawStage1_le hN hε hW hmem hmom p
      have h1 := integral_indicator_gt_rpow_le (X := fun x : ℝ ↦ x)
        (hτ_pos p) (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ r) measurable_id hint_r
      have h2 := h1.trans (div_le_div_of_nonneg_right hmom_r (Real.rpow_pos_of_pos (hτ_pos p) _).le)
      refine h2.trans ?_
      rw [stage2Cutoff_def, ite_eq_left hp, ← Real.rpow_mul hNpos.le, div_eq_mul_inv,
        ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
      rw [stage2DiagExp_def, stage2Delta_def]; nlinarith
    have hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
        ∫ x, (if stage2Cutoff N ε p < |x| then |x| ^ (1 : ℝ) else 0) ∂(μ p) ≤
        32 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
      calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2),
            (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) :=
          Finset.sum_le_sum fun p hp ↦ hterm p (Finset.mem_filter.mp hp).2
        _ = (N : ℝ) * (32 * (M + 1) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) := by simp [hcard_d]
        _ = 32 * (M + 1) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 - ε₀ / 12)) := by
            rw [Real.rpow_one]; ring
        _ = 32 * (M + 1) * (N : ℝ) ^ ((1 : ℝ) / 3 - ε₀ / 12) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
    refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_assoc, ← Real.rpow_add hNpos]
    refine le_of_eq (congrArg (32 * (M + 1) * (N : ℝ) ^ ·) (by ring))
  have hunion : (Measure.pi μ).real {g | ¬ GoodStage2 N ε g} ≤
      (Measure.pi μ).real E_graph + (Measure.pi μ).real E_sup +
      (Measure.pi μ).real E_frob + (Measure.pi μ).real E_diag := by
    calc (Measure.pi μ).real {g | ¬ GoodStage2 N ε g}
        ≤ (Measure.pi μ).real (E_graph ∪ E_sup ∪ E_frob ∪ E_diag) :=
          measureReal_mono_pi hprob hsub
      _ ≤ (Measure.pi μ).real (E_graph ∪ E_sup ∪ E_frob) + (Measure.pi μ).real E_diag :=
          measureReal_union_le_pi hprob _ _
      _ ≤ (Measure.pi μ).real (E_graph ∪ E_sup) + (Measure.pi μ).real E_frob +
            (Measure.pi μ).real E_diag := by
          linarith [measureReal_union_le_pi hprob (E_graph ∪ E_sup) E_frob]
      _ ≤ (Measure.pi μ).real E_graph + (Measure.pi μ).real E_sup +
            (Measure.pi μ).real E_frob + (Measure.pi μ).real E_diag := by
          linarith [measureReal_union_le_pi hprob E_graph E_sup]
  have hM1 : 1 ≤ M + 1 := by linarith
  have hM2 : 1 ≤ (M + 1) ^ 2 := by nlinarith
  have hM3 : M + 1 ≤ (M + 1) ^ 3 := by nlinarith
  have hnn : 0 ≤ (N : ℝ) ^ (-ε₀ / 24) := Real.rpow_nonneg hNpos.le _
  have h1 : 32 * (M + 1) * (N : ℝ) ^ (-ε₀ / 24) ≤ 32 * (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn
  have hpos3 : 0 ≤ (M + 1) ^ 3 * (N : ℝ) ^ (-ε₀ / 24) := by positivity
  linarith

end

end ProbabilityTheory
