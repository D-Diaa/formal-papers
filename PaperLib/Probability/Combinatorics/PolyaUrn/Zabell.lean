module

public import PaperLib.Probability.Exchangeability.BinaryPolya

import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Exchangeability.PathSpace.Law.Bridge

/-!
# Zabell's Characterization of Johnson's Sufficientness Postulate

Positive finite-prefix laws (`PaperLib.ProbabilityTheory.HasPositivePrefixLaws`), empirical state
occupation counts (`PaperLib.ProbabilityTheory.stateCount`), the conditional-expectation /
prefix-ratio bridge for finite-state predictive probabilities, Zabell's characterization of
Johnson's sufficientness postulate for exchangeable sequences on finite state spaces of cardinality
at least `3` (`PaperLib.ProbabilityTheory.zabell_johnson_characterization`), and the converse and
sharpness boundaries at `|ι| = 1`, count-independent predictive laws, and `|ι| = 2`.

## Main declarations

* `PaperLib.ProbabilityTheory.HasPositivePrefixLaws`,
  `PaperLib.ProbabilityTheory.hasPositivePrefixLaws_def`,
  `PaperLib.ProbabilityTheory.hasPositivePrefixLaws_iff`,
  `PaperLib.ProbabilityTheory.hasPositivePrefixLaws_iff_real`,
  `PaperLib.ProbabilityTheory.HasPositivePrefixLaws.prefixLaw_real_singleton_pos`,
  `PaperLib.ProbabilityTheory.hasPositivePrefixLaws_comp_equiv`: Assumption (A) for positive
  finite-prefix laws and its elementary API.
* `PaperLib.ProbabilityTheory.stateCount`, `PaperLib.ProbabilityTheory.stateCount_def`,
  `PaperLib.ProbabilityTheory.stateCount_zero`, `PaperLib.ProbabilityTheory.stateCount_snoc`,
  `PaperLib.ProbabilityTheory.stateCount_le`, `PaperLib.ProbabilityTheory.sum_stateCount`,
  `PaperLib.ProbabilityTheory.stateCount_comp_equiv`,
  `PaperLib.ProbabilityTheory.stateCount_bool_true_eq_trueCount`: empirical state occupation counts
  of finite words.
* `PaperLib.ProbabilityTheory.prefixLaw_singleton_eq_of_exchangeableAt_of_forall_stateCount_eq`:
  exchangeability invariance of finite-prefix singleton probabilities under identical occupation
  counts.
* `PaperLib.ProbabilityTheory.prefixLaw_succ_snoc_toReal_eq_mul_of_condExp`,
  `PaperLib.ProbabilityTheory.condExp_ae_eq_of_forall_prefixLaw_snoc`,
  `PaperLib.ProbabilityTheory.condExp_ae_eq_iff_forall_prefixLaw_snoc`: equivalence between
  count-dependent one-step predictive conditional expectations and prefix-ratio identities.
* `PaperLib.ProbabilityTheory.zabell_johnson_characterization`,
  `PaperLib.ProbabilityTheory.zabell_johnson_characterization_of_not_iIndepFun`: Zabell--Johnson
  characterization classifying exchangeable positive-prefix processes satisfying Johnson's
  sufficientness postulate on `|ι| ≥ 3` states as either i.i.d. or Pólya urn predictive laws.
* `PaperLib.ProbabilityTheory.iIndepFun_of_subsingleton`,
  `PaperLib.ProbabilityTheory.iIndepFun_of_condExp_const`,
  `PaperLib.ProbabilityTheory.iIndepFun_of_exists_condExp_const`,
  `PaperLib.ProbabilityTheory.twoPointBernoulliMixture`,
  `PaperLib.ProbabilityTheory.exists_exchangeable_sufficientness_not_polya_bool`: converse results
  for one-state and state-count-independent predictive laws, and the `|ι| = 2` counterexample
  showing sharpness of `|ι| ≥ 3`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Positive finite-prefix laws -/

section PositivePrefixLaws

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]

/-- A process `Y : ℕ → Ω → ι` has positive finite-prefix laws under `P` (Assumption (A)) if
every finite prefix tuple `w : Fin n → ι` receives strictly positive `prefixLaw P Y n` mass. -/
def HasPositivePrefixLaws (P : Measure Ω) (Y : ℕ → Ω → ι) : Prop :=
  ∀ (n : ℕ) (w : Fin n → ι), 0 < TauCeti.Probability.prefixLaw P Y n {w}

/-- Definitional expansion of `HasPositivePrefixLaws P Y`. -/
theorem hasPositivePrefixLaws_def (P : Measure Ω) (Y : ℕ → Ω → ι) :
    HasPositivePrefixLaws P Y =
      ∀ (n : ℕ) (w : Fin n → ι), 0 < TauCeti.Probability.prefixLaw P Y n {w} := by
  rfl

/-- Characterization of `HasPositivePrefixLaws P Y` by strict positivity of all finite-prefix
singleton masses. -/
theorem hasPositivePrefixLaws_iff (P : Measure Ω) (Y : ℕ → Ω → ι) :
    HasPositivePrefixLaws P Y ↔
      ∀ (n : ℕ) (w : Fin n → ι), 0 < TauCeti.Probability.prefixLaw P Y n {w} := by
  exact Iff.rfl

/-- Characterization of `HasPositivePrefixLaws P Y` for finite measures via real singleton
masses. -/
theorem hasPositivePrefixLaws_iff_real {P : Measure Ω} [IsFiniteMeasure P] (Y : ℕ → Ω → ι) :
    HasPositivePrefixLaws P Y ↔
      ∀ (n : ℕ) (w : Fin n → ι), 0 < (TauCeti.Probability.prefixLaw P Y n).real {w} :=
  ⟨fun h n w ↦ ENNReal.toReal_pos (h n w).ne' (measure_ne_top _ _), fun h n w ↦
    pos_iff_ne_zero.mpr fun hz ↦ by
      have hp := h n w
      rw [measureReal_def, hz, ENNReal.toReal_zero] at hp
      exact lt_irrefl 0 hp⟩

/-- Under `HasPositivePrefixLaws P Y`, every finite prefix tuple `w` has strictly positive
`prefixLaw P Y n` mass. -/
theorem HasPositivePrefixLaws.prefixLaw_pos {P : Measure Ω} {Y : ℕ → Ω → ι}
    (h : HasPositivePrefixLaws P Y) {n : ℕ} (w : Fin n → ι) :
    0 < TauCeti.Probability.prefixLaw P Y n {w} :=
  h n w

/-- Under `HasPositivePrefixLaws P Y`, every finite prefix tuple `w` has nonzero
`prefixLaw P Y n` mass. -/
theorem HasPositivePrefixLaws.prefixLaw_singleton_ne_zero {P : Measure Ω} {Y : ℕ → Ω → ι}
    (h : HasPositivePrefixLaws P Y) {n : ℕ} (w : Fin n → ι) :
    TauCeti.Probability.prefixLaw P Y n {w} ≠ 0 :=
  (h n w).ne'

/-- Under `HasPositivePrefixLaws P Y` and `[IsFiniteMeasure P]`, every finite prefix tuple `w` has
strictly positive real `prefixLaw` mass. -/
theorem HasPositivePrefixLaws.prefixLaw_real_singleton_pos {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ι} (h : HasPositivePrefixLaws P Y) {n : ℕ} (w : Fin n → ι) :
    0 < (TauCeti.Probability.prefixLaw P Y n).real {w} :=
  ENNReal.toReal_pos (h n w).ne' (measure_ne_top _ _)

/-- Under `HasPositivePrefixLaws P Y` and `[IsFiniteMeasure P]`, every finite prefix tuple `w` has
nonzero real `prefixLaw` mass. -/
theorem HasPositivePrefixLaws.prefixLaw_real_singleton_ne_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ι} (h : HasPositivePrefixLaws P Y) {n : ℕ} (w : Fin n → ι) :
    (TauCeti.Probability.prefixLaw P Y n).real {w} ≠ 0 :=
  (h.prefixLaw_real_singleton_pos w).ne'

/-- Coordinatewise `P`-a.e. agreement preserves `HasPositivePrefixLaws`. -/
theorem HasPositivePrefixLaws.congr {P : Measure Ω} {Y Y' : ℕ → Ω → ι}
    (h : HasPositivePrefixLaws P Y) (hYY' : ∀ n, Y n =ᵐ[P] Y' n) :
    HasPositivePrefixLaws P Y' := fun n w ↦ by
  rw [← TauCeti.Probability.prefixLaw_congr hYY' n]; exact h n w

/-- Positive finite-prefix laws are preserved under post-composition by a measurable equivalence
of state spaces when coordinates are a.e. measurable. -/
theorem HasPositivePrefixLaws.comp_equiv {ι' : Type*} [MeasurableSpace ι']
    {P : Measure Ω} {Y : ℕ → Ω → ι} (h : HasPositivePrefixLaws P Y)
    (hY : ∀ n, AEMeasurable (Y n) P) (e : ι ≃ᵐ ι') :
    HasPositivePrefixLaws P (fun n ω ↦ e (Y n ω)) := by
  intro n w
  let E : (Fin n → ι) ≃ᵐ (Fin n → ι') := MeasurableEquiv.arrowCongr' (.refl _) e
  have hE : ⇑E = fun x : Fin n → ι ↦ fun i : Fin n ↦ e (x i) := rfl
  have hmap : TauCeti.Probability.prefixLaw P (fun n ω ↦ e (Y n ω)) n =
      (TauCeti.Probability.prefixLaw P Y n).map E := by
    rw [hE]; exact (TauCeti.Probability.map_prefixLaw P e.measurable n fun i ↦ hY i.val).symm
  have hpre : E ⁻¹' {w} = {fun i ↦ e.symm (w i)} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, hE]
    exact ⟨fun hx i ↦ by rw [← hx i, e.symm_apply_apply],
      fun hx i ↦ by rw [hx i, e.apply_symm_apply]⟩
  rw [hmap, E.map_apply, hpre]; exact h n (fun i ↦ e.symm (w i))

/-- Post-composing a.e.-measurable coordinates by a measurable equivalence preserves
`HasPositivePrefixLaws` in both directions. -/
theorem hasPositivePrefixLaws_comp_equiv {ι' : Type*} [MeasurableSpace ι']
    {P : Measure Ω} {Y : ℕ → Ω → ι} (hY : ∀ n, AEMeasurable (Y n) P) (e : ι ≃ᵐ ι') :
    HasPositivePrefixLaws P (fun n ω ↦ e (Y n ω)) ↔ HasPositivePrefixLaws P Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv hY e⟩
  simpa only [MeasurableEquiv.symm_apply_apply] using
    h.comp_equiv (fun n ↦ e.measurable.comp_aemeasurable (hY n)) e.symm

end PositivePrefixLaws

/-! ### 2. Empirical state occupation counts -/

section StateCount

/-- Empirical occupation count `|{i : Fin n | w i = l}|` of state `l` in a finite prefix word
`w : Fin n → ι`. -/
noncomputable def stateCount {ι : Type*} {n : ℕ} (w : Fin n → ι) (l : ι) : ℕ :=
  (@Finset.filter (Fin n) (fun i ↦ w i = l) (fun i ↦ Classical.propDecidable (w i = l))
    Finset.univ).card

/-- Definitional expansion of `stateCount w l` when `ι` has decidable equality. -/
theorem stateCount_def {ι : Type*} [DecidableEq ι] {n : ℕ} (w : Fin n → ι) (l : ι) :
    stateCount w l = (Finset.univ.filter fun i : Fin n ↦ w i = l).card := by
  dsimp only [stateCount]; congr 1; ext i; simp

/-- The empty prefix word has zero occupation count for every state. -/
@[simp, grind =]
theorem stateCount_zero {ι : Type*} (w : Fin 0 → ι) (l : ι) : stateCount w l = 0 := by
  classical
  rw [stateCount_def]
  simp

/-- The constant word `fun _ ↦ l` of length `n` has occupation count `n` at state `l`. -/
@[simp, grind =]
theorem stateCount_const_self {ι : Type*} (n : ℕ) (l : ι) :
    stateCount (fun _ : Fin n ↦ l) l = n := by
  classical
  rw [stateCount_def]
  simp

/-- The constant word `fun _ ↦ a` has occupation count `0` at any distinct state `l ≠ a`. -/
@[simp]
theorem stateCount_const_of_ne {ι : Type*} (n : ℕ) {a l : ι} (h : a ≠ l) :
    stateCount (fun _ : Fin n ↦ a) l = 0 := by
  classical
  rw [stateCount_def]
  simp [h]

/-- Appending `l` to `w` increments `stateCount w l` by `1`. -/
@[simp, grind =]
theorem stateCount_snoc_self {ι : Type*} {n : ℕ} (w : Fin n → ι) (l : ι) :
    stateCount (Fin.snoc w l) l = stateCount w l + 1 := by
  classical
  rw [stateCount_def, stateCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  simp

/-- Appending `a ≠ l` to `w` leaves `stateCount w l` unchanged. -/
@[simp, grind =]
theorem stateCount_snoc_of_ne {ι : Type*} {n : ℕ} (w : Fin n → ι) {a l : ι} (h : a ≠ l) :
    stateCount (Fin.snoc w a) l = stateCount w l := by
  classical
  rw [stateCount_def, stateCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_castSucc]
  simp [h]

/-- Appending symbol `a` to `w` increments `stateCount w l` by `1` when `a = l` and `0`
otherwise. -/
theorem stateCount_snoc {ι : Type*} [DecidableEq ι] {n : ℕ} (w : Fin n → ι) (a l : ι) :
    stateCount (Fin.snoc w a) l = stateCount w l + if a = l then 1 else 0 := by
  by_cases h : a = l <;> simp [h]

/-- The occupation count of any state in a length-`n` word never exceeds `n`. -/
theorem stateCount_le {ι : Type*} {n : ℕ} (w : Fin n → ι) (l : ι) : stateCount w l ≤ n := by
  classical
  rw [stateCount_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i ↦ w i = l

/-- The occupation counts of all states in a finite state space sum to the word length `n`. -/
@[simp, grind =]
theorem sum_stateCount {ι : Type*} [Fintype ι] {n : ℕ} (w : Fin n → ι) :
    ∑ l : ι, stateCount w l = n := by
  classical
  simp_rw [stateCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Reindexing a finite word along an equivalence of `Fin` indices preserves all occupation
counts. -/
theorem stateCount_comp_equiv {ι : Type*} {m n : ℕ} (e : Fin m ≃ Fin n)
    (w : Fin n → ι) (l : ι) :
    stateCount (w ∘ e) l = stateCount w l := by
  classical
  rw [stateCount_def, stateCount_def]
  refine Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ hij ↦ e.injective hij) fun j hj ↦
      ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩

/-- Post-composing a finite word with an injective state map preserves occupation counts. -/
theorem stateCount_comp_injective {ι ι' : Type*} {n : ℕ} (w : Fin n → ι)
    {f : ι → ι'} (hf : Function.Injective f) (l : ι) :
    stateCount (f ∘ w) (f l) = stateCount w l := by
  classical
  rw [stateCount_def, stateCount_def]; congr 1; ext i; simp [hf.eq_iff]

/-- For Boolean words, `stateCount w true` coincides with
`PaperLib.ProbabilityTheory.trueCount w`. -/
@[simp, grind =]
theorem stateCount_bool_true_eq_trueCount {n : ℕ} (w : Fin n → Bool) :
    stateCount w true = trueCount w := by rw [stateCount_def, trueCount_def]

/-- For Boolean words, `stateCount w false` equals `n - trueCount w`. -/
theorem stateCount_bool_false_eq_sub_trueCount {n : ℕ} (w : Fin n → Bool) :
    stateCount w false = n - trueCount w := by
  rw [stateCount_def, card_filter_false_eq_sub_trueCount]

/-- Any finite-state count vector summing to `n` is realized as the occupation counts of a word
of length `n`. -/
theorem exists_word_of_sum_eq {ι : Type*} [Fintype ι] {n : ℕ} {c : ι → ℕ}
    (hc : ∑ l : ι, c l = n) :
    ∃ w : Fin n → ι, ∀ l : ι, stateCount w l = c l := by
  classical
  have hcard : Fintype.card (Fin n) = Fintype.card ((l : ι) × Fin (c l)) := by
    simp [Fintype.card_sigma, hc]
  let φ : Fin n ≃ (l : ι) × Fin (c l) := Fintype.equivOfCardEq hcard
  refine ⟨fun i ↦ (φ i).1, fun l ↦ ?_⟩
  rw [stateCount_def]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (φ i).1 = l).card =
      (Finset.univ : Finset (Fin (c l))).card := by
    refine Finset.card_bij
      (fun i hi ↦ Fin.cast (congrArg c (Finset.mem_filter.mp hi).2) (φ i).2)
      (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) fun j _ ↦ ?_
    · have h1 : (φ i₁).1 = l := (Finset.mem_filter.mp hi₁).2
      have h2 : (φ i₂).1 = l := (Finset.mem_filter.mp hi₂).2
      have hval : (φ i₁).2.val = (φ i₂).2.val := by simpa using congrArg Fin.val heq
      apply φ.injective
      rcases hφ1 : φ i₁ with ⟨l₁, j₁⟩; rcases hφ2 : φ i₂ with ⟨l₂, j₂⟩
      rw [hφ1] at h1 hval; rw [hφ2] at h2 hval; dsimp only at h1 h2 hval
      subst h1; subst h2; congr 1; exact Fin.ext hval
    · refine ⟨φ.symm ⟨l, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      exact Fin.ext (congrArg (fun p : (r : ι) × Fin (c r) ↦ p.2.val) (φ.apply_symm_apply ⟨l, j⟩))
  simpa using hbij

/-- On a nontrivial state space, every count `k ≤ n` is realized at state `l` by some word of
length `n`. -/
theorem exists_word_stateCount_eq {ι : Type*} [Nontrivial ι] {n : ℕ} (l : ι)
    {k : ℕ} (hk : k ≤ n) :
    ∃ w : Fin n → ι, stateCount w l = k := by
  classical
  obtain ⟨a, hal⟩ := exists_ne l
  refine ⟨fun i : Fin n ↦ if i.val < k then l else a, ?_⟩
  rw [stateCount_def]
  have hbij : (Finset.univ.filter fun i : Fin n ↦
        (if i.val < k then l else a) = l).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ?_
    · have hlt : i.val < k := by
        by_contra hnot; have heq := (Finset.mem_filter.mp hi).2; simp [hnot, hal] at heq
      exact Finset.mem_range.mpr hlt
    · have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hmk hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hmk]⟩, rfl⟩
  simpa using hbij

/-- Two finite words with identical state occupation counts differ by a permutation of `Fin n`. -/
theorem exists_perm_comp_eq_of_forall_stateCount_eq {ι : Type*} {n : ℕ} {w w' : Fin n → ι}
    (hw : ∀ l : ι, stateCount w l = stateCount w' l) :
    ∃ σ : Equiv.Perm (Fin n), w ∘ σ = w' := by
  classical
  have hcard : ∀ l : ι, (Finset.univ.filter fun i : Fin n ↦ w' i = l).card =
      (Finset.univ.filter fun i : Fin n ↦ w i = l).card := fun l ↦ by
    simpa [stateCount_def] using (hw l).symm
  let hfib (l : ι) : {i : Fin n // w' i = l} ≃ {i : Fin n // w i = l} :=
    (Equiv.subtypeEquivRight fun _ ↦ by simp).trans <|
      (Finset.equivOfCardEq (hcard l)).trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv w').symm.trans ((Equiv.sigmaCongrRight hfib).trans
      (Equiv.sigmaFiberEquiv w))
  refine ⟨σ, funext fun i ↦ ?_⟩
  change w (σ i) = w' i
  have hσ : σ i = (hfib (w' i) ⟨i, rfl⟩).1 := rfl
  rw [hσ]; exact (hfib (w' i) ⟨i, rfl⟩).2

end StateCount

/-- Under `n`-exchangeability, finite-prefix singleton probabilities depend only on the vector of
empirical state occupation counts. -/
theorem prefixLaw_singleton_eq_of_exchangeableAt_of_forall_stateCount_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    {P : Measure Ω} {Y : ℕ → Ω → ι} {n : ℕ}
    (h : TauCeti.Probability.ExchangeableAt P Y n) (hY : ∀ i : Fin n, AEMeasurable (Y i.val) P)
    {w w' : Fin n → ι} (hw : ∀ l : ι, stateCount w l = stateCount w' l) :
    TauCeti.Probability.prefixLaw P Y n {w} = TauCeti.Probability.prefixLaw P Y n {w'} := by
  obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_forall_stateCount_eq hw
  exact (h.prefixLaw_singleton_comp hY w σ).symm

/-! ### 3. Predictive conditional expectations and prefix ratios -/

section PredictiveBridge

private lemma measurableSet_singleton_finPi {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n : ℕ} (w : Fin n → ι) :
    MeasurableSet ({w} : Set (Fin n → ι)) := by
  have heq : ({w} : Set (Fin n → ι)) = Set.univ.pi fun i : Fin n ↦ {w i} := by
    ext x; simp [funext_iff]
  rw [heq]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (w i)

private lemma preimage_snoc_eq_inter {Ω ι : Type*} (Y : ℕ → Ω → ι) {n : ℕ}
    (w : Fin n → ι) (l : ι) :
    {ω : Ω | ∀ i : Fin (n + 1), Y i.val ω = (Fin.snoc w l : Fin (n + 1) → ι) i} =
      {ω : Ω | ∀ i : Fin n, Y i.val ω = w i} ∩ Y n ⁻¹' {l} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Fin.forall_fin_succ']
  simp [Fin.val_castSucc]

/-- A count-dependent predictive conditional expectation formula for `Y n` given the first `n`
coordinates implies the pointwise prefix-ratio identity at every prefix `w : Fin n → ι` and
next state `l : ι`. -/
theorem prefixLaw_succ_snoc_toReal_eq_mul_of_condExp
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ι} (hY : ∀ k, Measurable (Y k))
    {g : ℕ → ι → ℕ → ℝ} {n : ℕ} {l : ι}
    (hce : P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
      fun ω ↦ g n l (stateCount (fun i : Fin n ↦ Y i.val ω) l))
    (w : Fin n → ι) :
    (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
      g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal := by
  let pref : Ω → Fin n → ι := fun ω i ↦ Y i.val ω
  have hpref : Measurable pref := Measurable.of_eval fun i ↦ hY i.val
  have hm_le : MeasurableSpace.pi.comap pref ≤ ‹MeasurableSpace Ω› := hpref.comap_le
  have : SigmaFinite (P.trim hm_le) := (isFiniteMeasure_trim hm_le).toSigmaFinite
  let A : Set Ω := pref ⁻¹' {w}
  have hAm : MeasurableSet[MeasurableSpace.pi.comap pref] A :=
    ⟨{w}, measurableSet_singleton_finPi w, rfl⟩
  have hA : MeasurableSet A := hm_le A hAm
  have hA_eq : A = {ω : Ω | ∀ i : Fin n, Y i.val ω = w i} := by ext ω; simp [A, pref, funext_iff]
  have hf_meas : MeasurableSet (Y n ⁻¹' {l}) := hY n (measurableSet_singleton l)
  have hf_int : Integrable ((Y n ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hf_meas
  have hset := setIntegral_condExp hm_le hf_int hAm
  have hrhs : ∫ ω in A, (Y n ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal := by
    rw [setIntegral_indicator hf_meas, integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      TauCeti.Probability.prefixLaw_singleton_eq_measure (fun k ↦ (hY k).aemeasurable)
        (Fin.snoc w l), preimage_snoc_eq_inter, hA_eq]
  have hlhs : ∫ ω in A, (P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap pref⟧) ω ∂P =
      g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal := by
    have hae : ∀ᵐ ω ∂P.restrict A,
        (P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap pref⟧) ω = g n l (stateCount w l) := by
      filter_upwards [ae_restrict_of_ae hce, ae_restrict_mem hA] with ω hω1 hω2
      have hpw : pref ω = w := by simpa [A] using hω2
      change (P⟦Y n ⁻¹' {l} |
        MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧) ω = g n l (stateCount w l)
      rw [hω1]; congr 1; change stateCount (pref ω) l = stateCount w l; rw [hpw]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, measureReal_def, hA_eq,
      ← TauCeti.Probability.prefixLaw_singleton_eq_measure (fun k ↦ (hY k).aemeasurable) w,
      mul_comm]
  exact hrhs.symm.trans (hset.symm.trans hlhs)

/-- Conversely, on a countable state space, the pointwise prefix-ratio identity at all
`w : Fin n → ι` determines the conditional expectation `P⟦Y n ⁻¹' {l} | σ(Y 0, …, Y (n - 1))⟧`
almost everywhere. -/
theorem condExp_ae_eq_of_forall_prefixLaw_snoc
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ι}
    (hY : ∀ k, Measurable (Y k)) {g : ℕ → ι → ℕ → ℝ} {n : ℕ} {l : ι}
    (hsnoc : ∀ w : Fin n → ι,
      (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
        g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal) :
    P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
      fun ω ↦ g n l (stateCount (fun i : Fin n ↦ Y i.val ω) l) := by
  let pref : Ω → Fin n → ι := fun ω i ↦ Y i.val ω
  have hpref : Measurable pref := Measurable.of_eval fun i ↦ hY i.val
  have : MeasurableSingletonClass (Fin n → ι) := ⟨fun w ↦ measurableSet_singleton_finPi w⟩
  have : SigmaFinite (P.trim hpref.comap_le) := (isFiniteMeasure_trim hpref.comap_le).toSigmaFinite
  let φ : (Fin n → ι) → ℝ := fun w ↦ g n l (stateCount w l)
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hgm : AEStronglyMeasurable[MeasurableSpace.pi.comap pref] (fun ω ↦ φ (pref ω)) P :=
    (hφ_meas.stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  let C : ℝ := ∑ k ∈ Finset.range (n + 1), |g n l k|
  have hg_int : Integrable (fun ω ↦ φ (pref ω)) P :=
    Integrable.of_bound (hgm.mono hpref.comap_le) C (.of_forall fun ω ↦
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (g n l k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (stateCount_le (pref ω) l))))
  have hf_meas : MeasurableSet (Y n ⁻¹' {l}) := hY n (measurableSet_singleton l)
  have hf_int : Integrable ((Y n ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hf_meas
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hpref hf_int hg_int
    hgm fun w ↦ ?_).symm
  have hAw : MeasurableSet (pref ⁻¹' {w}) := hpref (measurableSet_singleton_finPi w)
  have hAw_eq : pref ⁻¹' {w} = {ω : Ω | ∀ i : Fin n, Y i.val ω = w i} := by
    ext ω; simp [pref, funext_iff]
  have hLHS : ∫ ω in pref ⁻¹' {w}, φ (pref ω) ∂P =
      g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal := by
    have hfun : Set.EqOn (fun ω ↦ φ (pref ω)) (fun _ ↦ g n l (stateCount w l)) (pref ⁻¹' {w}) :=
      fun ω hω ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [φ, hω]
    rw [setIntegral_congr_fun hAw hfun, setIntegral_const, smul_eq_mul, measureReal_def, hAw_eq,
      ← TauCeti.Probability.prefixLaw_singleton_eq_measure (fun k ↦ (hY k).aemeasurable) w,
      mul_comm]
  have hRHS : ∫ ω in pref ⁻¹' {w}, (Y n ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal := by
    rw [setIntegral_indicator hf_meas, integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      TauCeti.Probability.prefixLaw_singleton_eq_measure (fun k ↦ (hY k).aemeasurable)
        (Fin.snoc w l), preimage_snoc_eq_inter, hAw_eq]
  exact hLHS.trans (hsnoc w).symm |>.trans hRHS.symm

/-- Equivalence between the count-dependent predictive conditional expectation formula and the
pointwise prefix-ratio identity. -/
theorem condExp_ae_eq_iff_forall_prefixLaw_snoc
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ι}
    (hY : ∀ k, Measurable (Y k)) {g : ℕ → ι → ℕ → ℝ} {n : ℕ} {l : ι} :
    (P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
        fun ω ↦ g n l (stateCount (fun i : Fin n ↦ Y i.val ω) l)) ↔
      ∀ w : Fin n → ι,
        (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
          g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal :=
  ⟨fun hce w ↦ prefixLaw_succ_snoc_toReal_eq_mul_of_condExp hY hce w,
    condExp_ae_eq_of_forall_prefixLaw_snoc hY⟩

/-- Summing the `(n + 1)`-prefix singleton probabilities of `Fin.snoc w l` over all next states
`l : ι` recovers the `n`-prefix singleton probability of `w`. -/
theorem sum_prefixLaw_succ_snoc_toReal
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ι} (hY : ∀ k, AEMeasurable (Y k) P)
    {n : ℕ} (w : Fin n → ι) :
    ∑ l : ι, (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
      (TauCeti.Probability.prefixLaw P Y n {w}).toReal := by
  have hmeas : ∀ l ∈ (Finset.univ : Finset ι),
      MeasurableSet ({Fin.snoc w l} : Set (Fin (n + 1) → ι)) := fun l _ ↦
    measurableSet_singleton_finPi (Fin.snoc w l)
  have hdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun l ↦ ({Fin.snoc w l} : Set (Fin (n + 1) → ι)) := fun l₁ _ l₂ _ hne ↦
    Set.disjoint_singleton.mpr fun heq ↦ hne (by simpa using congrFun heq (Fin.last n))
  have hinit : TauCeti.Probability.prefixLaw P Y n =
      (TauCeti.Probability.prefixLaw P Y (n + 1)).map
        (fun x : Fin (n + 1) → ι ↦ fun i : Fin n ↦ x i.castSucc) :=
    (TauCeti.Probability.map_prefixLaw_castLE P (Nat.le_succ n) fun i ↦ hY i.val).symm
  have hpre : (fun x : Fin (n + 1) → ι ↦ fun i : Fin n ↦ x i.castSucc) ⁻¹' {w} =
      ⋃ l ∈ (Finset.univ : Finset ι), ({Fin.snoc w l} : Set (Fin (n + 1) → ι)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left]
    refine ⟨fun hx ↦ ⟨x (Fin.last n), ?_⟩, fun ⟨l, hl⟩ ↦ by rw [hl]; ext i; simp⟩
    have hsnoc : x = Fin.snoc (fun i : Fin n ↦ x i.castSucc) (x (Fin.last n)) :=
      (Fin.snoc_init_self x).symm
    simpa [hx] using hsnoc
  have hproj : Measurable (fun x : Fin (n + 1) → ι ↦ fun i : Fin n ↦ x i.castSucc) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
  calc ∑ l : ι, (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal
      = (TauCeti.Probability.prefixLaw P Y (n + 1)).real
          (⋃ l ∈ (Finset.univ : Finset ι), ({Fin.snoc w l} : Set (Fin (n + 1) → ι))) :=
        (measureReal_biUnion_finset hdisj hmeas).symm
    _ = ((TauCeti.Probability.prefixLaw P Y (n + 1)).map
          (fun x : Fin (n + 1) → ι ↦ fun i : Fin n ↦ x i.castSucc)).real {w} := by
        rw [map_measureReal_apply hproj (measurableSet_singleton_finPi w), hpre]
    _ = (TauCeti.Probability.prefixLaw P Y n {w}).toReal := by rw [← hinit, measureReal_def]

end PredictiveBridge

/-! ### 4. Zabell--Johnson characterization theorem -/

section ZabellTheorem

private lemma map_eq_map_zero_of_exchangeable
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    {P : Measure Ω} {Y : ℕ → Ω → ι} (hexch : TauCeti.Probability.Exchangeable P Y)
    (hY : ∀ n, AEMeasurable (Y n) P) (n : ℕ) :
    P.map (Y n) = P.map (Y 0) := by
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap ⟨n, Nat.lt_succ_self n⟩ 0
  have hperm := (hexch.exchangeableAt (n + 1)).permute e
  have hcomp_n : Y n = (fun w : Fin (n + 1) → ι ↦ w 0) ∘
      (fun ω (i : Fin (n + 1)) ↦ Y (e i).val ω) := by ext ω; simp [e]
  have hm0 : Measurable (fun w : Fin (n + 1) → ι ↦ w 0) := measurable_pi_apply 0
  calc P.map (Y n)
      = (TauCeti.Probability.blockLaw P Y fun i : Fin (n + 1) ↦ (e i).val).map
          (fun w : Fin (n + 1) → ι ↦ w 0) := by
        rw [TauCeti.Probability.blockLaw_def, AEMeasurable.map_map_of_aemeasurable
          hm0.aemeasurable (AEMeasurable.of_eval fun i ↦ hY (e i).val), ← hcomp_n]
    _ = (TauCeti.Probability.prefixLaw P Y (n + 1)).map (fun w : Fin (n + 1) → ι ↦ w 0) := by
        rw [hperm]
    _ = P.map (Y 0) := by
        rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
          AEMeasurable.map_map_of_aemeasurable hm0.aemeasurable
            (AEMeasurable.of_eval fun i ↦ hY i.val)]
        rfl

private lemma iIndepFun_of_forall_prefixLaw_eq_pi
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ι} (hY : ∀ n, Measurable (Y n))
    (hpi : ∀ n, TauCeti.Probability.prefixLaw P Y n =
      Measure.pi fun i : Fin n ↦ P.map (Y i.val)) :
    iIndepFun Y P := by
  have hfin : ∀ N : ℕ, iIndepFun (fun i : Fin N ↦ Y i.val) P := fun N ↦ by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i : Fin N ↦ (hY i.val).aemeasurable]
    simpa [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using hpi N
  rw [iIndepFun_iff_finset]
  intro s
  let N : ℕ := s.sup id + 1
  let k : s → Fin N := fun i ↦ ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have hk : Function.Injective k := fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)
  simpa only [Finset.restrict_def, k] using (hfin N).precomp hk

private lemma prefixLaw_zero_toReal_eq_one
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → ι) (w : Fin 0 → ι) :
    (TauCeti.Probability.prefixLaw P Y 0 {w}).toReal = 1 := by
  have hpre : (fun ω (i : Fin 0) ↦ Y i.val ω) ⁻¹' {w} = Set.univ := by
    ext ω; simp [Subsingleton.elim (fun i : Fin 0 ↦ Y i.val ω) w]
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.map_apply (Measurable.of_eval fun i ↦ i.elim0) (measurableSet_singleton_finPi w),
    hpre, measure_univ, ENNReal.toReal_one]

private lemma prefixLaw_eq_pi_of_snoc_mul
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ι}
    (hmul : ∀ (n : ℕ) (w : Fin n → ι) (l : ι),
      (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
        (P.map (Y n)).real {l} * (TauCeti.Probability.prefixLaw P Y n {w}).toReal)
    (n : ℕ) :
    TauCeti.Probability.prefixLaw P Y n = Measure.pi fun i : Fin n ↦ P.map (Y i.val) := by
  have : MeasurableSingletonClass (Fin n → ι) := ⟨fun w ↦ measurableSet_singleton_finPi w⟩
  refine Measure.ext_of_singleton fun w ↦ ?_
  have htoReal : ∀ (m : ℕ) (u : Fin m → ι),
      (TauCeti.Probability.prefixLaw P Y m {u}).toReal =
        ∏ i : Fin m, (P.map (Y i.val)).real {u i} := by
    intro m; induction m with
    | zero => intro u; rw [prefixLaw_zero_toReal_eq_one]; simp
    | succ m ih =>
      intro u
      have hu : u = Fin.snoc (Fin.init u) (u (Fin.last m)) := (Fin.snoc_init_self u).symm
      rw [hu, hmul m (Fin.init u) (u (Fin.last m)), ih (Fin.init u), Fin.prod_univ_castSucc]
      simp [Fin.init_def, mul_comm]
  have hpi_sing : (Measure.pi fun i : Fin n ↦ P.map (Y i.val)) {w} =
      ∏ i : Fin n, P.map (Y i.val) {w i} := by
    have heq : ({w} : Set (Fin n → ι)) = Set.univ.pi fun i : Fin n ↦ {w i} := by
      ext x; simp [funext_iff]
    rw [heq, Measure.pi_pi]
  rw [hpi_sing, ← ENNReal.ofReal_toReal (measure_ne_top _ _), htoReal n w,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma exists_third_ne {ι : Type*} [Fintype ι] (hm : 3 ≤ Fintype.card ι) (a b : ι) :
    ∃ z : ι, z ≠ a ∧ z ≠ b := by
  classical
  have hlt : ({a, b} : Finset ι).card < Fintype.card ι := by
    have hle : ({a, b} : Finset ι).card ≤ 2 := Finset.card_le_two.trans le_rfl; omega
  obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z, by simp_all [ne_comm]⟩

private lemma zabell_two_step_exchange
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : ℕ → Ω → ι}
    (hY_ae : ∀ n, AEMeasurable (Y n) P) (hexch : TauCeti.Probability.Exchangeable P Y)
    (hpos : HasPositivePrefixLaws P Y) {g : ℕ → ι → ℕ → ℝ}
    (hratio : ∀ (n : ℕ) (w : Fin n → ι) (l : ι),
      (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
        g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal)
    {m : ℕ} {a b : ι} (hab : a ≠ b) (c : ι → ℕ) (hc : ∑ r : ι, c r = m) :
    g m a (c a) * g (m + 1) b (c b) = g m b (c b) * g (m + 1) a (c a) := by
  classical
  obtain ⟨w, hw⟩ := exists_word_of_sum_eq hc
  let w₁ : Fin (m + 2) → ι := Fin.snoc (Fin.snoc w a) b
  let w₂ : Fin (m + 2) → ι := Fin.snoc (Fin.snoc w b) a
  have hcnt : ∀ r : ι, stateCount w₁ r = stateCount w₂ r := fun r ↦ by
    simp [w₁, w₂, stateCount_snoc]; ring
  have hexR : (TauCeti.Probability.prefixLaw P Y (m + 2) {w₁}).toReal =
      (TauCeti.Probability.prefixLaw P Y (m + 2) {w₂}).toReal := congrArg ENNReal.toReal <|
    prefixLaw_singleton_eq_of_exchangeableAt_of_forall_stateCount_eq
      (hexch.exchangeableAt (m + 2)) (fun i ↦ hY_ae i.val) hcnt
  have hL : (TauCeti.Probability.prefixLaw P Y (m + 2) {w₁}).toReal =
      g (m + 1) b (c b) * (g m a (c a) * (TauCeti.Probability.prefixLaw P Y m {w}).toReal) := by
    rw [show w₁ = Fin.snoc (Fin.snoc w a) b from rfl, hratio (m + 1) (Fin.snoc w a) b,
      stateCount_snoc_of_ne w hab, hw b, hratio m w a, hw a]
  have hR : (TauCeti.Probability.prefixLaw P Y (m + 2) {w₂}).toReal =
      g (m + 1) a (c a) * (g m b (c b) * (TauCeti.Probability.prefixLaw P Y m {w}).toReal) := by
    rw [show w₂ = Fin.snoc (Fin.snoc w b) a from rfl, hratio (m + 1) (Fin.snoc w b) a,
      stateCount_snoc_of_ne w hab.symm, hw a, hratio m w b, hw b]
  rw [hL, hR] at hexR
  exact mul_right_cancel₀ (hpos.prefixLaw_real_singleton_pos w).ne'
    (by rw [measureReal_def]; linarith [hexR])

private lemma zabell_scale_of_swap_zero
    {ι : Type*} [Fintype ι] [Nonempty ι] [Nontrivial ι]
    {g : ℕ → ι → ℕ → ℝ} (hg_pos : ∀ n l c, c ≤ n → 0 < g n l c)
    (hα_zero : ∑ r : ι, g 0 r 0 = 1)
    (hswap_zero : ∀ (m : ℕ) {a b : ι}, a ≠ b → ∀ k ≤ m,
      g m a k * g (m + 1) b 0 = g m b 0 * g (m + 1) a k) :
    (∀ (n : ℕ) (a : ι), g n a 0 = (∑ r : ι, g n r 0) * g 0 a 0) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (a : ι),
        g n a 1 = ((∑ r : ι, g n r 0) / (∑ r : ι, g 1 r 0)) * g 1 a 1) := by
  classical
  let a₀ : ι := Classical.arbitrary ι
  let α : ℕ → ℝ := fun n ↦ ∑ r : ι, g n r 0
  have hα_pos : ∀ n, 0 < α n := fun n ↦
    Finset.sum_pos (fun r _ ↦ hg_pos n r 0 (Nat.zero_le n)) Finset.univ_nonempty
  have hlam : ∀ (m : ℕ) (b : ι),
      g (m + 1) b 0 = (g (m + 1) a₀ 0 / g m a₀ 0) * g m b 0 := fun m b ↦ by
    have ha0 : 0 < g m a₀ 0 := hg_pos m a₀ 0 (Nat.zero_le m)
    have h : g m a₀ 0 * g (m + 1) b 0 = g m b 0 * g (m + 1) a₀ 0 := by
      by_cases hab : a₀ = b
      · subst hab; ring
      · exact hswap_zero m hab 0 (Nat.zero_le m)
    field_simp [ha0.ne']; linarith
  have hα_succ : ∀ m, α (m + 1) = (g (m + 1) a₀ 0 / g m a₀ 0) * α m := fun m ↦ by
    calc α (m + 1) = ∑ r : ι, (g (m + 1) a₀ 0 / g m a₀ 0) * g m r 0 :=
          Finset.sum_congr rfl fun r _ ↦ hlam m r
      _ = (g (m + 1) a₀ 0 / g m a₀ 0) * α m := (Finset.mul_sum _ _ _).symm
  have hscale : ∀ (m : ℕ) (a : ι) (k : ℕ), k ≤ m →
      g (m + 1) a k = (α (m + 1) / α m) * g m a k := fun m a k hk ↦ by
    obtain ⟨b, hba⟩ := exists_ne a
    have hsw := hswap_zero m hba.symm k hk
    have hb0 : 0 < g m b 0 := hg_pos m b 0 (Nat.zero_le m)
    have hb_succ : g (m + 1) b 0 = (α (m + 1) / α m) * g m b 0 := by
      rw [hlam m b, hα_succ m]; field_simp [(hα_pos m).ne']
    rw [hb_succ] at hsw; exact mul_right_cancel₀ hb0.ne' (by linarith)
  refine ⟨fun n a ↦ ?_, fun n hn a ↦ ?_⟩
  · induction n with
    | zero => change g 0 a 0 = α 0 * g 0 a 0; rw [show α 0 = 1 from hα_zero, one_mul]
    | succ n ih =>
      change g (n + 1) a 0 = α (n + 1) * g 0 a 0
      rw [hscale n a 0 (Nat.zero_le n), show g n a 0 = α n * g 0 a 0 from ih]
      field_simp [(hα_pos n).ne']
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      change g (0 + 1) a 1 = (α (0 + 1) / α 1) * g 1 a 1
      simp only [Nat.zero_add]; field_simp [(hα_pos 1).ne']
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      change g (m + 1 + 1) a 1 = (α (m + 1 + 1) / α 1) * g 1 a 1
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hscale (m + 1) a 1 hm1,
        show g (m + 1) a 1 = (α (m + 1) / α 1) * g 1 a 1 from ih hm1]
      field_simp [(hα_pos (m + 1)).ne', (hα_pos 1).ne']

private lemma zabell_diff_eq_of_sum_one
    {ι : Type*} [Fintype ι] (hm : 3 ≤ Fintype.card ι) {g : ℕ → ι → ℕ → ℝ}
    (hsum_one : ∀ (n : ℕ) (c : ι → ℕ), ∑ l : ι, c l = n → ∑ l : ι, g n l (c l) = 1)
    {n : ℕ} (k : ℕ) (hkn : k + 1 ≤ n) {a b : ι} (hab : a ≠ b) :
    g n a (k + 1) - g n a k = g n b 1 - g n b 0 := by
  classical
  obtain ⟨z, hza, hzb⟩ := exists_third_ne hm a b
  let c₁ : ι → ℕ := fun r ↦ if r = a then k + 1 else if r = z then n - (k + 1) else 0
  let c₂ : ι → ℕ := fun r ↦
    if r = a then k else if r = b then 1 else if r = z then n - (k + 1) else 0
  have hc₁_sum : ∑ r : ι, c₁ r = n := by
    have hfun : c₁ = (fun r ↦ if r = a then k + 1 else 0) +
        (fun r ↦ if r = z then n - (k + 1) else 0) := by
      funext r; by_cases ha : r = a <;> by_cases hz : r = z <;> simp [c₁, ha, hz, hza, hza.symm]
    rw [hfun]; simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; omega
  have hc₂_sum : ∑ r : ι, c₂ r = n := by
    have hfun : c₂ = (fun r ↦ if r = a then k else 0) +
        ((fun r ↦ if r = b then 1 else 0) + (fun r ↦ if r = z then n - (k + 1) else 0)) := by
      funext r
      by_cases ha : r = a <;> by_cases hb : r = b <;> by_cases hz : r = z <;>
        simp [c₂, ha, hb, hz, hab, hab.symm, hza, hza.symm, hzb, hzb.symm]
    rw [hfun]; simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; omega
  have hdiff : ∑ r : ι, (g n r (c₁ r) - g n r (c₂ r)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_one n c₁ hc₁_sum, hsum_one n c₂ hc₂_sum, sub_self]
  have hsupp : ∀ r : ι, r ∉ ({a, b} : Finset ι) → g n r (c₁ r) - g n r (c₂ r) = 0 := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [c₁, c₂, hr.1, hr.2]
  have hpair : ∑ r ∈ ({a, b} : Finset ι), (g n r (c₁ r) - g n r (c₂ r)) = 0 :=
    (Finset.sum_subset (Finset.subset_univ ({a, b} : Finset ι)) fun r _ hr ↦ hsupp r hr).trans
      hdiff
  rw [Finset.sum_pair hab] at hpair
  have hca1 : c₁ a = k + 1 := by simp [c₁]
  have hca2 : c₂ a = k := by simp [c₂]
  have hcb1 : c₁ b = 0 := by simp [c₁, hab.symm, hzb.symm]
  have hcb2 : c₂ b = 1 := by simp [c₂, hab.symm]
  rw [hca1, hca2, hcb1, hcb2] at hpair; linarith

private lemma zabell_linear_and_alpha_rel
    {ι : Type*} [Fintype ι] [Nonempty ι] [Nontrivial ι] (hm : 3 ≤ Fintype.card ι)
    {g : ℕ → ι → ℕ → ℝ} (hg_pos : ∀ n l c, c ≤ n → 0 < g n l c)
    (hsum_one : ∀ (n : ℕ) (c : ι → ℕ), ∑ l : ι, c l = n → ∑ l : ι, g n l (c l) = 1)
    (hswap_zero : ∀ (m : ℕ) {a b : ι}, a ≠ b → ∀ k ≤ m,
      g m a k * g (m + 1) b 0 = g m b 0 * g (m + 1) a k) :
    ∃ d : ℕ → ℝ,
      (∀ (n : ℕ) (a : ι), g n a 0 = (∑ r : ι, g n r 0) * g 0 a 0) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (a : ι) (k : ℕ), k ≤ n → g n a k = g n a 0 + k * d n) ∧
      (∀ (n : ℕ), 1 ≤ n → (∑ r : ι, g n r 0) + n * d n = 1) ∧
      (∀ (n : ℕ), 1 ≤ n → (∑ r : ι, g 1 r 0) =
        (∑ r : ι, g n r 0) * ((∑ r : ι, g 1 r 0) + n * (1 - ∑ r : ι, g 1 r 0))) ∧
      (∑ r : ι, g 1 r 0) ≤ 1 := by
  classical
  let a₀ : ι := Classical.arbitrary ι
  let α : ℕ → ℝ := fun n ↦ ∑ r : ι, g n r 0
  have hα_pos : ∀ n, 0 < α n := fun n ↦
    Finset.sum_pos (fun r _ ↦ hg_pos n r 0 (Nat.zero_le n)) Finset.univ_nonempty
  have hα_zero : α 0 = 1 := hsum_one 0 (fun _ ↦ 0) (by simp)
  obtain ⟨hg_zero_eq', hg_one_eq'⟩ := zabell_scale_of_swap_zero hg_pos hα_zero hswap_zero
  have hg_zero_eq : ∀ (n : ℕ) (a : ι), g n a 0 = α n * g 0 a 0 := hg_zero_eq'
  have hg_one_eq : ∀ (n : ℕ), 1 ≤ n → ∀ (a : ι), g n a 1 = (α n / α 1) * g 1 a 1 := hg_one_eq'
  let d : ℕ → ℝ := fun n ↦ g n a₀ 1 - g n a₀ 0
  have hdiff_const : ∀ (n : ℕ), 1 ≤ n → ∀ (a : ι), g n a 1 - g n a 0 = d n := fun n hn a ↦ by
    by_cases ha : a = a₀
    · subst ha; rfl
    · exact zabell_diff_eq_of_sum_one hm hsum_one 0 hn ha
  have hlinear : ∀ (n : ℕ), 1 ≤ n → ∀ (a : ι) (k : ℕ), k ≤ n →
      g n a k = g n a 0 + k * d n := fun n hn a k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; obtain ⟨b, hba⟩ := exists_ne a
      have hstep := zabell_diff_eq_of_sum_one hm hsum_one k hk hba.symm
      rw [hdiff_const n hn b] at hstep
      have ihk := ih (Nat.le_of_succ_le hk); push_cast; linarith
  have hα_d : ∀ (n : ℕ), 1 ≤ n → α n + n * d n = 1 := fun n hn ↦ by
    let c : ι → ℕ := fun r ↦ if r = a₀ then n else 0
    have hs := hsum_one n c (by simp [c])
    have hsplit : ∑ r : ι, g n r (c r) = g n a₀ n + ∑ r ∈ Finset.univ.erase a₀, g n r 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun r ↦ g n r (c r)) (Finset.mem_univ a₀)]
      congr 1
      · simp [c]
      · exact Finset.sum_congr rfl fun r hr ↦ by simp [c, (Finset.mem_erase.mp hr).1]
    have hsplit0 : α n = g n a₀ 0 + ∑ r ∈ Finset.univ.erase a₀, g n r 0 :=
      (Finset.add_sum_erase Finset.univ (fun r ↦ g n r 0) (Finset.mem_univ a₀)).symm
    rw [hsplit, hlinear n hn a₀ n le_rfl] at hs; linarith
  have hα_rel : ∀ (n : ℕ), 1 ≤ n → α 1 = α n * (α 1 + n * (1 - α 1)) := fun n hn ↦ by
    have h1 := hα_d n hn; have h2 := hα_d 1 le_rfl; simp only [Nat.cast_one, one_mul] at h2
    have hd_ratio : d n = (α n / α 1) * d 1 := by
      dsimp only [d]; rw [hg_one_eq n hn a₀, hg_zero_eq n a₀, hg_zero_eq 1 a₀]
      field_simp [(hα_pos 1).ne']
    have hd1 : d 1 = 1 - α 1 := by linarith
    have hdn : (n : ℝ) * d n = 1 - α n := by linarith
    have h4 : (1 - α n) * α 1 = n * α n * (1 - α 1) := by
      calc (1 - α n) * α 1 = ((n : ℝ) * d n) * α 1 := by rw [hdn]
        _ = n * ((α n / α 1) * (1 - α 1)) * α 1 := by rw [hd_ratio, hd1]
        _ = n * α n * (1 - α 1) := by field_simp [(hα_pos 1).ne']
    linarith
  have hα1_le : α 1 ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨N, hN⟩ := exists_nat_gt (α 1 / (α 1 - 1))
    have hrel := hα_rel (max N 1) (le_max_right N 1)
    have hmaxN : (N : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left N 1
    have hsub_pos : 0 < α 1 - 1 := sub_pos.mpr hgt
    have hneg : α 1 + ((max N 1 : ℕ) : ℝ) * (1 - α 1) < 0 := by
      have h1 : α 1 < (N : ℝ) * (α 1 - 1) := (div_lt_iff₀ hsub_pos).mp hN
      have h2 : (N : ℝ) * (α 1 - 1) ≤ ((max N 1 : ℕ) : ℝ) * (α 1 - 1) :=
        mul_le_mul_of_nonneg_right hmaxN hsub_pos.le
      linarith
    have hpos_prod : α 1 ≤ 0 := hrel ▸ mul_nonpos_of_nonneg_of_nonpos (hα_pos _).le hneg.le
    linarith [hα_pos 1]
  exact ⟨d, hg_zero_eq, hlinear, hα_d, hα_rel, hα1_le⟩

/-- **Zabell's Characterization of Johnson's Sufficientness Postulate**:
for an exchangeable positive-prefix sequence `(Y_n)` taking values in a finite state space `ι`
with `|ι| ≥ 3`, if the one-step predictive probability `P(Y_n = l | Y_0, …, Y_{n-1})` depends
almost surely only on `n`, `l`, and the occupation count `stateCount (Y_0, …, Y_{n-1}) l`, then
either `(Y_n)` is i.i.d. with constant predictive law `P(Y_0 = l)` or there exist strictly positive
weights `w : ι → ℝ` realizing the Pólya urn predictive formula
`(w l + c) / ((∑ r, w r) + n)` for all `n`, `l`, and `c ≤ n`. -/
theorem zabell_johnson_characterization
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hm : 3 ≤ Fintype.card ι)
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ι}
    (hY : ∀ n, Measurable (Y n)) (hexch : TauCeti.Probability.Exchangeable P Y)
    (hpos : HasPositivePrefixLaws P Y) {g : ℕ → ι → ℕ → ℝ}
    (hpred : ∀ n l,
      P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
        fun ω ↦ g n l (stateCount (fun i : Fin n ↦ Y i.val ω) l)) :
    (iIndepFun Y P ∧ ∀ n l c, c ≤ n → g n l c = (P.map (Y 0)).real {l}) ∨
      ∃ w : ι → ℝ, (∀ l, 0 < w l) ∧
        ∀ n l c, c ≤ n → g n l c = (w l + c) / ((∑ r : ι, w r) + n) := by
  classical
  have hY_ae : ∀ n, AEMeasurable (Y n) P := fun n ↦ (hY n).aemeasurable
  have hnonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hnontriv : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hratio : ∀ (n : ℕ) (w : Fin n → ι) (l : ι),
      (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal =
        g n l (stateCount w l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal :=
    fun n w l ↦ prefixLaw_succ_snoc_toReal_eq_mul_of_condExp hY (hpred n l) w
  have hg_pos : ∀ n l c, c ≤ n → 0 < g n l c := fun n l c hc ↦ by
    obtain ⟨w, hw⟩ := exists_word_stateCount_eq l hc
    have h1 := hratio n w l; rw [hw] at h1
    have hp1 := hpos.prefixLaw_real_singleton_pos (Fin.snoc w l)
    rw [measureReal_def, h1] at hp1
    exact (mul_pos_iff_of_pos_right (hpos.prefixLaw_real_singleton_pos w)).mp hp1
  have hsum_one : ∀ (n : ℕ) (c : ι → ℕ), ∑ l : ι, c l = n → ∑ l : ι, g n l (c l) = 1 :=
    fun n c hc ↦ by
      obtain ⟨w, hw⟩ := exists_word_of_sum_eq hc
      have htot := sum_prefixLaw_succ_snoc_toReal (P := P) (Y := Y) hY_ae w
      have hcalc : (∑ l : ι, g n l (c l)) *
          (TauCeti.Probability.prefixLaw P Y n {w}).toReal =
          (TauCeti.Probability.prefixLaw P Y n {w}).toReal := by
        rw [Finset.sum_mul]
        calc ∑ l : ι, g n l (c l) * (TauCeti.Probability.prefixLaw P Y n {w}).toReal
            = ∑ l : ι, (TauCeti.Probability.prefixLaw P Y (n + 1) {Fin.snoc w l}).toReal :=
              Finset.sum_congr rfl fun l _ ↦ by rw [← hw l, ← hratio n w l]
          _ = (TauCeti.Probability.prefixLaw P Y n {w}).toReal := htot
      exact mul_right_cancel₀ (hpos.prefixLaw_real_singleton_pos w).ne'
        (by simpa [measureReal_def] using hcalc)
  have hswap_zero : ∀ (m : ℕ) {a b : ι}, a ≠ b → ∀ k ≤ m,
      g m a k * g (m + 1) b 0 = g m b 0 * g (m + 1) a k := fun m a b hab k hk ↦ by
    obtain ⟨z, hza, hzb⟩ := exists_third_ne hm a b
    let c : ι → ℕ := fun r ↦ if r = a then k else if r = z then m - k else 0
    have hc_sum : ∑ r : ι, c r = m := by
      have hfun : c = (fun r ↦ if r = a then k else 0) +
          (fun r ↦ if r = z then m - k else 0) := by
        funext r; by_cases ha : r = a <;> by_cases hz : r = z <;> simp [c, ha, hz, hza, hza.symm]
      rw [hfun]; simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; omega
    have hca : c a = k := by simp [c]
    have hcb : c b = 0 := by simp [c, hab.symm, hzb.symm]
    simpa [hca, hcb] using zabell_two_step_exchange hY_ae hexch hpos hratio hab c hc_sum
  let α : ℕ → ℝ := fun n ↦ ∑ r : ι, g n r 0
  have hα_pos : ∀ n, 0 < α n := fun n ↦
    Finset.sum_pos (fun r _ ↦ hg_pos n r 0 (Nat.zero_le n)) Finset.univ_nonempty
  have hα_zero : α 0 = 1 := hsum_one 0 (fun _ ↦ 0) (by simp)
  obtain ⟨d, hg_zero_eq', hlinear, hα_d', hα_rel', hα1_le'⟩ :=
    zabell_linear_and_alpha_rel hm hg_pos hsum_one hswap_zero
  have hg_zero_eq : ∀ (n : ℕ) (a : ι), g n a 0 = α n * g 0 a 0 := hg_zero_eq'
  have hα_d : ∀ (n : ℕ), 1 ≤ n → α n + n * d n = 1 := hα_d'
  have hα_rel : ∀ (n : ℕ), 1 ≤ n → α 1 = α n * (α 1 + n * (1 - α 1)) := hα_rel'
  have hα1_le : α 1 ≤ 1 := hα1_le'
  have hg0_eq_marg : ∀ l : ι, g 0 l 0 = (P.map (Y 0)).real {l} := fun l ↦ by
    let w₀ : Fin 0 → ι := fun i ↦ i.elim0
    have hrat := hratio 0 w₀ l
    have hp1 : (TauCeti.Probability.prefixLaw P Y 1 {Fin.snoc w₀ l}).toReal =
        (P.map (Y 0)).real {l} := by
      have hset : {ω : Ω | ∀ i : Fin 1, Y i.val ω = (Fin.snoc w₀ l : Fin 1 → ι) i} =
          Y 0 ⁻¹' {l} := by
        ext ω; simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Set.mem_preimage,
          Set.mem_singleton_iff]
        rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]; simp
      rw [TauCeti.Probability.prefixLaw_singleton_eq_measure hY_ae (Fin.snoc w₀ l), hset,
        ← Measure.map_apply (hY 0) (measurableSet_singleton l), measureReal_def]
    rw [stateCount_zero, prefixLaw_zero_toReal_eq_one, hp1, mul_one] at hrat; exact hrat.symm
  rcases eq_or_lt_of_le hα1_le with hα1_eq | hα1_lt
  · left
    have hα_one : ∀ n, α n = 1 := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hα_zero
      · have hrel := hα_rel n hn; rw [hα1_eq] at hrel; linarith
    have hd_zero : ∀ n, 1 ≤ n → d n = 0 := fun n hn ↦ by
      have h := hα_d n hn; rw [hα_one n] at h
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      exact (mul_eq_zero.mp (by linarith)).resolve_left hn0
    have hg_const : ∀ n l c, c ≤ n → g n l c = (P.map (Y 0)).real {l} := fun n l c hcn ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hc0 : c = 0 := Nat.le_zero.mp hcn; subst hc0; exact hg0_eq_marg l
      · rw [hlinear n hn l c hcn, hd_zero n hn, mul_zero, add_zero, hg_zero_eq n l,
          hα_one n, one_mul, hg0_eq_marg l]
    refine ⟨iIndepFun_of_forall_prefixLaw_eq_pi hY fun n ↦ ?_, hg_const⟩
    refine prefixLaw_eq_pi_of_snoc_mul (fun m w l ↦ ?_) n
    rw [hratio m w l, hg_const m l (stateCount w l) (stateCount_le w l),
      map_eq_map_zero_of_exchangeable hexch hY_ae m]
  · right
    let w_tot : ℝ := α 1 / (1 - α 1)
    have h1_sub_pos : 0 < 1 - α 1 := sub_pos.mpr hα1_lt
    have hw_tot_pos : 0 < w_tot := div_pos (hα_pos 1) h1_sub_pos
    let w : ι → ℝ := fun l ↦ w_tot * g 0 l 0
    have hw_sum : ∑ r : ι, w r = w_tot := by
      simp only [w, ← Finset.mul_sum]; change w_tot * α 0 = w_tot; rw [hα_zero, mul_one]
    have hα_polya : ∀ n : ℕ, α n = w_tot / (w_tot + n) := fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [hw_tot_pos.ne'] using hα_zero
      · have hrel := hα_rel n hn
        have hdenom : 0 < w_tot + n := by positivity
        rw [eq_div_iff hdenom.ne']
        have h1 : α 1 + (n : ℝ) * (1 - α 1) = (1 - α 1) * (α 1 * (1 - α 1)⁻¹ + n) := by
          field_simp [h1_sub_pos.ne']
        rw [h1] at hrel
        have h2 : α 1 = (1 - α 1) * (α n * (α 1 * (1 - α 1)⁻¹ + n)) := by linarith
        have hrel' : α 1 * (1 - α 1)⁻¹ = α n * (α 1 * (1 - α 1)⁻¹ + n) := by
          calc α 1 * (1 - α 1)⁻¹
              = (1 - α 1) * (α n * (α 1 * (1 - α 1)⁻¹ + n)) * (1 - α 1)⁻¹ := by rw [← h2]
            _ = α n * (α 1 * (1 - α 1)⁻¹ + n) := by field_simp [h1_sub_pos.ne']
        simpa [w_tot, div_eq_mul_inv] using hrel'.symm
    have hd_polya : ∀ n : ℕ, 1 ≤ n → d n = 1 / (w_tot + n) := fun n hn ↦ by
      have h := hα_d n hn; rw [hα_polya n] at h
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      have hdenom : (w_tot + n) ≠ 0 := by positivity
      have h2 : 1 - w_tot / (w_tot + n) = (n : ℝ) / (w_tot + n) := by
        field_simp [hdenom]; ring
      have h1 : (n : ℝ) * d n = (n : ℝ) / (w_tot + n) := by linarith
      exact mul_left_cancel₀ hn0 (by rw [h1]; field_simp [hdenom])
    refine ⟨w, fun l ↦ mul_pos hw_tot_pos (hg_pos 0 l 0 (Nat.zero_le 0)), fun n l c hcn ↦ ?_⟩
    rw [hw_sum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc0 : c = 0 := Nat.le_zero.mp hcn; subst hc0; dsimp [w]; simp [hw_tot_pos.ne']
    · rw [hlinear n hn l c hcn, hg_zero_eq n l, hα_polya n, hd_polya n hn]
      have hdenom : (w_tot + n) ≠ 0 := by positivity
      dsimp [w]; field_simp [hdenom]

/-- Non-i.i.d. specialization of `zabell_johnson_characterization`: eliminating the i.i.d. branch
yields strictly positive Pólya urn weights directly. -/
theorem zabell_johnson_characterization_of_not_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hm : 3 ≤ Fintype.card ι)
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ι}
    (hY : ∀ n, Measurable (Y n)) (hexch : TauCeti.Probability.Exchangeable P Y)
    (hpos : HasPositivePrefixLaws P Y) (hnind : ¬ iIndepFun Y P)
    {g : ℕ → ι → ℕ → ℝ}
    (hpred : ∀ n l,
      P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
        fun ω ↦ g n l (stateCount (fun i : Fin n ↦ Y i.val ω) l)) :
    ∃ w : ι → ℝ, (∀ l, 0 < w l) ∧
      ∀ n l c, c ≤ n → g n l c = (w l + c) / ((∑ r : ι, w r) + n) := by
  rcases zabell_johnson_characterization hm hY hexch hpos hpred with h | h
  · exact False.elim (hnind h.1)
  · exact h

end ZabellTheorem

/-! ### 5. Converse and sharpness results -/

section ConverseAndSharpness

/-- Any process taking values in a `Subsingleton` state space (`|ι| ≤ 1`) is automatically
mutually independent under any probability measure. -/
theorem iIndepFun_of_subsingleton
    {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [Subsingleton ι]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → ι) :
    iIndepFun Y P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hne : ∃ i ∈ S, sets i = ∅
  · obtain ⟨i, hi, hempty⟩ := hne
    have hInter : (⋂ j ∈ S, Y j ⁻¹' sets j) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hmem := Set.mem_iInter₂.mp hω i hi; simp [hempty] at hmem
    rw [hInter, measure_empty, Finset.prod_eq_zero hi]; simp [hempty]
  · push Not at hne
    have huniv : ∀ i ∈ S, sets i = Set.univ := fun i hi ↦
      (Subsingleton.set_cases (p := fun s ↦ s = ∅ ∨ s = Set.univ) (Or.inl rfl) (Or.inr rfl)
        (sets i)).resolve_left (hne i hi).ne_empty
    have hInter : (⋂ i ∈ S, Y i ⁻¹' sets i) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iInter₂.mpr fun i hi ↦ by
        rw [huniv i hi]; exact Set.mem_univ ω
    rw [hInter, measure_univ]
    exact (Finset.prod_eq_one fun i hi ↦ by rw [huniv i hi, Set.preimage_univ, measure_univ]).symm

/-- If an exchangeable process with measurable coordinates on a countable state space under a
probability measure has conditional predictive probabilities depending only on time `n` and state
`l` (independent of past observations), then it is i.i.d. and each predictive probability equals
the common marginal probability `(P.map (Y 0)).real {l}`. -/
theorem iIndepFun_of_condExp_const
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ι} (hY : ∀ n, Measurable (Y n))
    (hexch : TauCeti.Probability.Exchangeable P Y) (f : ℕ → ι → ℝ)
    (hf : ∀ n l,
      P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
        fun _ ↦ f n l) :
    iIndepFun Y P ∧ ∀ n l, f n l = (P.map (Y 0)).real {l} := by
  have hY_ae : ∀ n, AEMeasurable (Y n) P := fun n ↦ (hY n).aemeasurable
  have hf_eq : ∀ n l, f n l = (P.map (Y 0)).real {l} := fun n l ↦ by
    let pref : Ω → Fin n → ι := fun ω i ↦ Y i.val ω
    have hm_le : MeasurableSpace.pi.comap pref ≤ ‹MeasurableSpace Ω› :=
      (Measurable.of_eval fun i : Fin n ↦ hY i.val).comap_le
    have : SigmaFinite (P.trim hm_le) := (isFiniteMeasure_trim hm_le).toSigmaFinite
    have hmeas_l : MeasurableSet (Y n ⁻¹' {l}) := hY n (measurableSet_singleton l)
    have hL : ∫ ω, (P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap pref⟧) ω ∂P = f n l := by
      rw [integral_congr_ae (hf n l), integral_const, probReal_univ, one_smul]
    have hR : ∫ ω, (Y n ⁻¹' {l}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = (P.map (Y n)).real {l} := by
      rw [integral_indicator hmeas_l, setIntegral_const, smul_eq_mul, mul_one,
        ← map_measureReal_apply (hY n) (measurableSet_singleton l)]
    rw [← hL, integral_condExp hm_le, hR, map_eq_map_zero_of_exchangeable hexch hY_ae n]
  refine ⟨iIndepFun_of_forall_prefixLaw_eq_pi hY fun n ↦ ?_, hf_eq⟩
  refine prefixLaw_eq_pi_of_snoc_mul (fun m w l ↦ ?_) n
  have hbridge := prefixLaw_succ_snoc_toReal_eq_mul_of_condExp hY (g := fun m l _ ↦ f m l)
    (hf m l) w
  simpa only [hf_eq m l, map_eq_map_zero_of_exchangeable hexch hY_ae m] using hbridge

/-- Existential form of `iIndepFun_of_condExp_const`. -/
theorem iIndepFun_of_exists_condExp_const
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ι} (hY : ∀ n, Measurable (Y n))
    (hexch : TauCeti.Probability.Exchangeable P Y)
    (hf : ∃ f : ℕ → ι → ℝ, ∀ n l,
      P⟦Y n ⁻¹' {l} | MeasurableSpace.pi.comap (fun ω (i : Fin n) ↦ Y i.val ω)⟧ =ᵐ[P]
        fun _ ↦ f n l) :
    iIndepFun Y P := by
  obtain ⟨f, h⟩ := hf; exact (iIndepFun_of_condExp_const hY hexch f h).1

/-- Symmetric two-point Bernoulli mixture `(1/2) Ber(p)^{⊗ℕ} + (1/2) Ber(q)^{⊗ℕ}` on
`ℕ → Bool`. -/
noncomputable def twoPointBernoulliMixture (p q : unitInterval) : Measure (ℕ → Bool) :=
  (1 / 2 : ℝ≥0∞) •
      Measure.infinitePi (fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool)) +
    (1 / 2 : ℝ≥0∞) •
      Measure.infinitePi (fun _ : ℕ ↦ (TauCeti.Probability.coinKernel q : Measure Bool))

/-- Definitional expansion of `twoPointBernoulliMixture p q`. -/
theorem twoPointBernoulliMixture_def (p q : unitInterval) :
    twoPointBernoulliMixture p q =
      (1 / 2 : ℝ≥0∞) •
          Measure.infinitePi (fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool)) +
        (1 / 2 : ℝ≥0∞) •
          Measure.infinitePi (fun _ : ℕ ↦ (TauCeti.Probability.coinKernel q : Measure Bool)) := by
  rfl

/-- `twoPointBernoulliMixture p q` is a probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_twoPointBernoulliMixture (p q : unitInterval) :
    IsProbabilityMeasure (twoPointBernoulliMixture p q) := ⟨by
  rw [twoPointBernoulliMixture_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

/-- `twoPointBernoulliMixture p q` is an exchangeable path law on `ℕ → Bool`. -/
theorem exchangeableLaw_twoPointBernoulliMixture (p q : unitInterval) :
    TauCeti.Probability.ExchangeableLaw (twoPointBernoulliMixture p q) :=
  TauCeti.Probability.ExchangeableLaw.intro fun π ↦ by
    rw [twoPointBernoulliMixture_def]
    have hmeas := TauCeti.Probability.measurable_reindex (α := Bool) π
    have hperm : TauCeti.Probability.permReindex (α := Bool) π = fun x k ↦ x (π k) := rfl
    rw [hperm, Measure.map_add _ _ hmeas, Measure.map_smul _ hmeas.aemeasurable,
      Measure.map_smul _ hmeas.aemeasurable, ← hperm,
      (TauCeti.Probability.exchangeableLaw_infinitePi_const
        (TauCeti.Probability.coinKernel p)).map_permReindex π,
      (TauCeti.Probability.exchangeableLaw_infinitePi_const
        (TauCeti.Probability.coinKernel q)).map_permReindex π]

/-- The coordinate process `fun n x ↦ x n` is exchangeable under
`twoPointBernoulliMixture p q`. -/
theorem exchangeable_twoPointBernoulliMixture (p q : unitInterval) :
    TauCeti.Probability.Exchangeable (twoPointBernoulliMixture p q) (fun n x ↦ x n) := by
  refine TauCeti.Probability.exchangeable_of_exchangeableLaw_pathLaw
    (fun n ↦ (measurable_pi_apply n).aemeasurable) ?_
  rw [TauCeti.Probability.pathLaw_coord]; exact exchangeableLaw_twoPointBernoulliMixture p q

private lemma prefixLaw_infinitePi_coinKernel_real_singleton (p : unitInterval)
    {n : ℕ} (w : Fin n → Bool) :
    (TauCeti.Probability.prefixLaw
        (Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool))
        (fun m x ↦ x m) n).real {w} =
      (p : ℝ) ^ stateCount w true * (1 - (p : ℝ)) ^ (n - stateCount w true) := by
  have hsing : ({w} : Set (Fin n → Bool)) = Set.univ.pi fun i : Fin n ↦ {w i} := by
    ext x; simp [funext_iff]
  rw [measureReal_def, TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (TauCeti.Probability.coinKernel p) n,
    hsing, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ∀ i : Fin n, ((TauCeti.Probability.coinKernel p : Measure Bool) {w i}).toReal =
      if w i = true then (p : ℝ) else 1 - (p : ℝ) := fun i ↦ by
    cases hw : w i
    · rw [← one_sub_coe_evalTrueUnit, evalTrueUnit_coinKernel]; simp
    · rw [TauCeti.Probability.coinKernel_apply_true, ENNReal.coe_toReal,
        unitInterval.coe_toNNReal]; simp
  simp_rw [hfac]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun i ↦ w i = true)]
  have htrue : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ w i = true),
      if w i = true then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ stateCount w true := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, stateCount_bool_true_eq_trueCount, trueCount_def]
  have hfalse : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ w i = true),
      if w i = true then (p : ℝ) else 1 - (p : ℝ)) =
      (1 - (p : ℝ)) ^ (n - stateCount w true) := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.prod_const, stateCount_bool_true_eq_trueCount]
    have hf : (Finset.univ.filter fun i : Fin n ↦ ¬ w i = true) =
        Finset.univ.filter fun i : Fin n ↦ w i = false := by ext i; simp [Bool.not_eq_true]
    rw [hf, card_filter_false_eq_sub_trueCount]
  rw [htrue, hfalse]

/-- Exact finite-prefix singleton probability formula for `twoPointBernoulliMixture p q`. -/
theorem prefixLaw_twoPointBernoulliMixture_real_singleton (p q : unitInterval)
    {n : ℕ} (w : Fin n → Bool) :
    (TauCeti.Probability.prefixLaw (twoPointBernoulliMixture p q) (fun m x ↦ x m) n).real {w} =
      (1 / 2 : ℝ) *
        ((p : ℝ) ^ stateCount w true * (1 - (p : ℝ)) ^ (n - stateCount w true) +
          (q : ℝ) ^ stateCount w true * (1 - (q : ℝ)) ^ (n - stateCount w true)) := by
  let μp := Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel p : Measure Bool)
  let μq := Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.coinKernel q : Measure Bool)
  have hproj : Measurable fun x : ℕ → Bool ↦ fun i : Fin n ↦ x i.val :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hmap : TauCeti.Probability.prefixLaw (twoPointBernoulliMixture p q) (fun m x ↦ x m) n =
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.prefixLaw μp (fun m x ↦ x m) n +
        (1 / 2 : ℝ≥0∞) • TauCeti.Probability.prefixLaw μq (fun m x ↦ x m) n := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      twoPointBernoulliMixture_def, Measure.map_add _ _ hproj,
      Measure.map_smul _ hproj.aemeasurable, Measure.map_smul _ hproj.aemeasurable]
    simp [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def, μp, μq]
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)
  rw [measureReal_def, hmap, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top hhalf_ne (measure_ne_top _ _))
      (ENNReal.mul_ne_top hhalf_ne (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← measureReal_def, ← measureReal_def, prefixLaw_infinitePi_coinKernel_real_singleton p w,
    prefixLaw_infinitePi_coinKernel_real_singleton q w]
  ring

/-- When `p, q ∈ (0, 1)`, `twoPointBernoulliMixture p q` satisfies `HasPositivePrefixLaws`. -/
theorem hasPositivePrefixLaws_twoPointBernoulliMixture {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    HasPositivePrefixLaws (twoPointBernoulliMixture p q) (fun n x ↦ x n) := fun n w ↦ by
  have : IsProbabilityMeasure (twoPointBernoulliMixture p q) :=
    isProbabilityMeasure_twoPointBernoulliMixture p q
  have hpos : 0 < (TauCeti.Probability.prefixLaw (twoPointBernoulliMixture p q)
      (fun m x ↦ x m) n).real {w} := by
    rw [prefixLaw_twoPointBernoulliMixture_real_singleton]
    have : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    have : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
    positivity
  exact pos_iff_ne_zero.mpr fun hz ↦ by
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

/-- For distinct biases `p ≠ q`, the coordinate projections under `twoPointBernoulliMixture p q`
are not mutually independent. -/
theorem not_iIndepFun_twoPointBernoulliMixture {p q : unitInterval} (hpq : p ≠ q) :
    ¬ iIndepFun (fun (n : ℕ) (x : ℕ → Bool) ↦ x n) (twoPointBernoulliMixture p q) := by
  have : IsProbabilityMeasure (twoPointBernoulliMixture p q) :=
    isProbabilityMeasure_twoPointBernoulliMixture p q
  intro hind
  have hreal := congrArg ENNReal.toReal <|
    (hind.indepFun (by decide : (0 : ℕ) ≠ 1)).measure_inter_preimage_eq_mul
      {true} {true} (measurableSet_singleton true) (measurableSet_singleton true)
  rw [ENNReal.toReal_mul] at hreal
  have h0 : ((twoPointBernoulliMixture p q) ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {true})).toReal =
      (1 / 2 : ℝ) * ((p : ℝ) + (q : ℝ)) := by
    have hs : ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {true}) =
        {x : ℕ → Bool | ∀ i : Fin 1, x i.val = true} := by ext x; simp
    rw [hs, ← TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun n ↦ (measurable_pi_apply n).aemeasurable),
      ← measureReal_def, prefixLaw_twoPointBernoulliMixture_real_singleton]; simp
  have h1 : ((twoPointBernoulliMixture p q) ((fun x : ℕ → Bool ↦ x 1) ⁻¹' {true})).toReal =
      (1 / 2 : ℝ) * ((p : ℝ) + (q : ℝ)) := by
    have hmap := map_eq_map_zero_of_exchangeable (exchangeable_twoPointBernoulliMixture p q)
      (fun n ↦ (measurable_pi_apply n).aemeasurable) 1
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton true), hmap,
      Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true), h0]
  have h01' : ((twoPointBernoulliMixture p q)
      ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {true} ∩ (fun x : ℕ → Bool ↦ x 1) ⁻¹' {true})).toReal =
      (1 / 2 : ℝ) * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    have hs : ((fun x : ℕ → Bool ↦ x 0) ⁻¹' {true} ∩
        (fun x : ℕ → Bool ↦ x 1) ⁻¹' {true}) =
        {x : ℕ → Bool | ∀ i : Fin 2, x i.val = true} := by
      ext x; simp [Fin.forall_fin_two]
    rw [hs, ← TauCeti.Probability.prefixLaw_singleton_eq_measure
        (fun n ↦ (measurable_pi_apply n).aemeasurable),
      ← measureReal_def, prefixLaw_twoPointBernoulliMixture_real_singleton]; simp
  rw [h01', h0, h1] at hreal
  exact hpq (Subtype.ext (by nlinarith : (p : ℝ) = (q : ℝ)))

private lemma twoPointQuarterMixture_prefix_ratio (n : ℕ) (b : Bool) (w : Fin n → Bool) :
    let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let g : ℕ → Bool → ℕ → ℝ := fun n _ c ↦
      ((1 / 4 : ℝ) ^ (c + 1) * (3 / 4 : ℝ) ^ (n - c) +
          (3 / 4 : ℝ) ^ (c + 1) * (1 / 4 : ℝ) ^ (n - c)) /
        ((1 / 4 : ℝ) ^ c * (3 / 4 : ℝ) ^ (n - c) +
          (3 / 4 : ℝ) ^ c * (1 / 4 : ℝ) ^ (n - c))
    (TauCeti.Probability.prefixLaw (twoPointBernoulliMixture p q) (fun m x ↦ x m) (n + 1)
        {Fin.snoc w b}).toReal =
      g n b (stateCount w b) *
        (TauCeti.Probability.prefixLaw (twoPointBernoulliMixture p q) (fun m x ↦ x m) n
          {w}).toReal := by
  intro p q g
  rw [← measureReal_def, ← measureReal_def, prefixLaw_twoPointBernoulliMixture_real_singleton,
    prefixLaw_twoPointBernoulliMixture_real_singleton]
  have hp1 : 1 - (p : ℝ) = (3 / 4 : ℝ) := by norm_num [p]
  have hq1 : 1 - (q : ℝ) = (1 / 4 : ℝ) := by norm_num [q]
  have hp0 : (p : ℝ) = (1 / 4 : ℝ) := by norm_num [p]
  have hq0 : (q : ℝ) = (3 / 4 : ℝ) := by norm_num [q]
  rw [hp0, hp1, hq0, hq1]
  have hle : stateCount w true ≤ n := stateCount_le w true
  cases b
  · have hfalse : stateCount w false = n - stateCount w true := by
      rw [stateCount_bool_false_eq_sub_trueCount, stateCount_bool_true_eq_trueCount]
    have hkt : stateCount (Fin.snoc w false) true = stateCount w true :=
      stateCount_snoc_of_ne w (by decide)
    have hsub1 : n + 1 - stateCount w true = (n - stateCount w true) + 1 := by omega
    have hsub2 : n - (n - stateCount w true) = stateCount w true := by omega
    have hden : 0 < (1 / 4 : ℝ) ^ (n - stateCount w true) * (3 / 4 : ℝ) ^ stateCount w true +
        (3 / 4 : ℝ) ^ (n - stateCount w true) * (1 / 4 : ℝ) ^ stateCount w true := by positivity
    rw [hkt, hsub1, hfalse]; dsimp only [g]; rw [hsub2]; field_simp [hden.ne']; ring
  · have hkt : stateCount (Fin.snoc w true) true = stateCount w true + 1 :=
      stateCount_snoc_self w true
    have hsub : n + 1 - (stateCount w true + 1) = n - stateCount w true := by omega
    have hden : 0 < (1 / 4 : ℝ) ^ stateCount w true * (3 / 4 : ℝ) ^ (n - stateCount w true) +
        (3 / 4 : ℝ) ^ stateCount w true * (1 / 4 : ℝ) ^ (n - stateCount w true) := by positivity
    rw [hkt, hsub]; dsimp only [g]; field_simp [hden.ne']

/-- Sharpness of `|ι| ≥ 3` in `zabell_johnson_characterization`: on `Bool` (`|ι| = 2`), the
symmetric two-point Bernoulli mixture `(1/2) Ber(1/4)^{⊗ℕ} + (1/2) Ber(3/4)^{⊗ℕ}` is
exchangeable, satisfies `HasPositivePrefixLaws`, is not i.i.d., and satisfies Johnson's
count-dependent predictive postulate, yet admits no positive-weight Pólya urn representation. -/
theorem exists_exchangeable_sufficientness_not_polya_bool :
    ∃ P : Measure (ℕ → Bool),
      IsProbabilityMeasure P ∧
      TauCeti.Probability.Exchangeable P (fun n x ↦ x n) ∧
      HasPositivePrefixLaws P (fun n x ↦ x n) ∧
      ¬ iIndepFun (fun n x ↦ x n) P ∧
      (∃ g : ℕ → Bool → ℕ → ℝ,
        ∀ n b,
          P⟦(fun x ↦ x n) ⁻¹' {b} |
            MeasurableSpace.pi.comap (fun x (i : Fin n) ↦ x i.val)⟧ =ᵐ[P]
            fun x ↦ g n b (stateCount (fun i : Fin n ↦ x i.val) b)) ∧
      (∀ g : ℕ → Bool → ℕ → ℝ,
        (∀ n b,
          P⟦(fun x ↦ x n) ⁻¹' {b} |
            MeasurableSpace.pi.comap (fun x (i : Fin n) ↦ x i.val)⟧ =ᵐ[P]
            fun x ↦ g n b (stateCount (fun i : Fin n ↦ x i.val) b)) →
        ¬ ∃ w : Bool → ℝ, (∀ b, 0 < w b) ∧
          ∀ n b c, c ≤ n → g n b c = (w b + c) / ((∑ r : Bool, w r) + n)) := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let P : Measure (ℕ → Bool) := twoPointBernoulliMixture p q
  have : IsProbabilityMeasure P := isProbabilityMeasure_twoPointBernoulliMixture p q
  have hpq : p ≠ q := fun h ↦ by have hval := congrArg Subtype.val h; norm_num [p, q] at hval
  have hpos : HasPositivePrefixLaws P (fun n x ↦ x n) :=
    hasPositivePrefixLaws_twoPointBernoulliMixture (by norm_num [p]) (by norm_num [p])
      (by norm_num [q]) (by norm_num [q])
  let g : ℕ → Bool → ℕ → ℝ := fun n _ c ↦
    ((1 / 4 : ℝ) ^ (c + 1) * (3 / 4 : ℝ) ^ (n - c) +
        (3 / 4 : ℝ) ^ (c + 1) * (1 / 4 : ℝ) ^ (n - c)) /
      ((1 / 4 : ℝ) ^ c * (3 / 4 : ℝ) ^ (n - c) +
        (3 / 4 : ℝ) ^ c * (1 / 4 : ℝ) ^ (n - c))
  refine ⟨P, this, exchangeable_twoPointBernoulliMixture p q, hpos,
    not_iIndepFun_twoPointBernoulliMixture hpq,
    ⟨g, fun n b ↦ condExp_ae_eq_of_forall_prefixLaw_snoc measurable_pi_apply
      (twoPointQuarterMixture_prefix_ratio n b)⟩, ?_⟩
  rintro g' hg' ⟨w, hw_pos, hw_eq⟩
  have hg'_eq : ∀ n b c, c ≤ n → g' n b c = g n b c := fun n b c hc ↦ by
    obtain ⟨u, hu⟩ := exists_word_stateCount_eq b hc
    have h1 := prefixLaw_succ_snoc_toReal_eq_mul_of_condExp measurable_pi_apply (hg' n b) u
    have h2 := twoPointQuarterMixture_prefix_ratio n b u
    rw [hu] at h1 h2
    exact mul_right_cancel₀ (hpos.prefixLaw_real_singleton_pos u).ne' (h1.symm.trans h2)
  have hsum_bool : (∑ r : Bool, w r) = w false + w true := by rw [Fintype.sum_bool, add_comm]
  have h0f : w false / (w false + w true) = 1 / 2 := by
    have h := (hw_eq 0 false 0 (le_refl 0)).symm.trans (hg'_eq 0 false 0 (le_refl 0))
    rw [hsum_bool] at h; norm_num [g] at h; exact h
  have hwt_eq : w false = w true := by
    have hsum_pos : 0 < w false + w true := add_pos (hw_pos false) (hw_pos true)
    have h1 : w false = (1 / 2) * (w false + w true) := (div_eq_iff hsum_pos.ne').mp h0f
    linarith
  have h1t : w true / (w false + w true + 1) = 3 / 8 := by
    have h := (hw_eq 1 true 0 (Nat.zero_le 1)).symm.trans (hg'_eq 1 true 0 (Nat.zero_le 1))
    rw [hsum_bool] at h; norm_num [g] at h; exact h
  have h3t : w true / (w false + w true + 3) = 15 / 56 := by
    have h := (hw_eq 3 true 0 (Nat.zero_le 3)).symm.trans (hg'_eq 3 true 0 (Nat.zero_le 3))
    rw [hsum_bool] at h; norm_num [g] at h; exact h
  have heq1 : w true = (3 / 8) * (w false + w true + 1) :=
    (div_eq_iff (by linarith [hw_pos false, hw_pos true] : w false + w true + 1 ≠ 0)).mp h1t
  have heq3 : w true = (15 / 56) * (w false + w true + 3) :=
    (div_eq_iff (by linarith [hw_pos false, hw_pos true] : w false + w true + 3 ≠ 0)).mp h3t
  linarith

end ConverseAndSharpness

end PaperLib.ProbabilityTheory
