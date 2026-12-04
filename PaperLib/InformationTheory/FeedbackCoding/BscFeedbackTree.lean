module

public import PaperLib.InformationTheory.FeedbackCoding.BscProtocol

/-!
# Deterministic BSC(p) Continuation Trees, Shift Calculus, and Bayesian Decomposition

This module provides the measure-theoretic shift calculus, one-step deterministic continuation-tree
semantics, and Bayesian simplex decomposition for variable-length $\mathrm{BSC}(p)$ feedback coding:

1. **Shift calculus on `bscNoiseMeasure`**: `bscNoiseMeasure_lintegral_step`,
   `bscNoiseMeasure_real_step`, and `bscNoiseMeasure_cylinder_ge`.
2. **Deterministic continuation trees (`DetBscFeedbackCode.stepChild`)**: conditioning on the first
   channel output `b : Bool` via `firstInput`, `firstStep`, and `stepChild`, with one-step
   recursions `stepChild_stoppingTime` and `stepChild_estimate`.
3. **Bayesian simplex calculus and randomized joint decomposition**: `bscLh`, `IsBscSimplex`,
   `uniformBscPrior`, `bscBayesWeight`, `bscBayesPost`, `bscDetExpectedLength`, `bscDetErrorProb`,
   `bscDetTailProb`, `IsBscFiniteOnSupport`, `det_initDecide_some`, `det_initDecide_none_step`,
   `detTailProb_le_div`, `le_of_forall_sub_tail_le`, and `BscFeedbackCode.joint_decomposition`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace InformationTheory

/-! ### One-Step Shift Decomposition on `bscNoiseMeasure` -/

section ShiftCalculus

/-- One-step `lintegral` disintegration of `bscNoiseMeasure p` along `(z 0, fun k ↦ z (k + 1))`. -/
theorem bscNoiseMeasure_lintegral_step (p : unitInterval)
    {g : Bool → (ℕ → Bool) → ℝ≥0∞} (hg : ∀ b, Measurable (g b)) :
    ∫⁻ z, g (z 0) (fun k ↦ z (k + 1)) ∂(bscNoiseMeasure p) =
      ENNReal.ofReal (1 - (p : ℝ)) * ∫⁻ z, g false z ∂(bscNoiseMeasure p) +
        ENNReal.ofReal (p : ℝ) * ∫⁻ z, g true z ∂(bscNoiseMeasure p) := by
  let ℱ := ProbabilityTheory.strictPrefixFiltration
    (fun k (z : ℕ → Bool) ↦ z k) measurable_pi_apply
  let τ : (ℕ → Bool) → ℕ∞ := fun _ ↦ 1
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_const ℱ 1
  have hτ_lt : ∀ᵐ z ∂(bscNoiseMeasure p), τ z < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENat.one_lt_top
  have hind_set (b : Bool) : MeasurableSet[hτ.measurableSpace] {z : ℕ → Bool | z 0 = b} := by
    have heq : {z : ℕ → Bool | z 0 = b} ∩ {ω | τ ω = ((1 : ℕ) : WithTop ℕ)} =
        (fun z : ℕ → Bool ↦ z 0) ⁻¹' {b} := by ext z; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
    have h1 : MeasurableSet[ℱ 1]
        ({z : ℕ → Bool | z 0 = b} ∩ {ω | τ ω = ((1 : ℕ) : WithTop ℕ)}) :=
      heq ▸ measurable_strictPrefixFiltration_of_lt _ measurable_pi_apply Nat.zero_lt_one
        (measurableSet_singleton b)
    have heq2 : {z : ℕ → Bool | z 0 = b} ∩ {ω | τ ω = ((1 : ℕ) : WithTop ℕ)} =
        {z : ℕ → Bool | z 0 = b} := by ext z; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
    exact heq2 ▸ (hτ.measurableSet_inter_eq_iff {z : ℕ → Bool | z 0 = b} 1).mpr h1
  have hind_meas (b : Bool) : Measurable[hτ.measurableSpace]
      (Set.indicator {z : ℕ → Bool | z 0 = b} (1 : (ℕ → Bool) → ℝ≥0∞)) :=
    measurable_const.indicator (hind_set b)
  have hsplit : ∀ z : ℕ → Bool, g (z 0) (fun k ↦ z (k + 1)) =
      Set.indicator {w | w 0 = false} (1 : (ℕ → Bool) → ℝ≥0∞) z *
          g false (fun k ↦ z ((τ z).toNat + k)) +
        Set.indicator {w | w 0 = true} (1 : (ℕ → Bool) → ℝ≥0∞) z *
          g true (fun k ↦ z ((τ z).toNat + k)) := fun z ↦ by
    have hshift : (fun k ↦ z ((τ z).toNat + k)) = (fun k ↦ z (k + 1)) := by
      funext k; simp [τ, Nat.add_comm]
    rw [hshift]; cases hz : z 0 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hm_shift : Measurable (fun (z : ℕ → Bool) (k : ℕ) ↦ z ((τ z).toNat + k)) :=
    Measurable.of_eval fun k ↦ by simpa [τ, Nat.add_comm] using measurable_pi_apply (k + 1)
  have hm_lhs : Measurable (fun z : ℕ → Bool ↦
      Set.indicator {w | w 0 = false} (1 : (ℕ → Bool) → ℝ≥0∞) z *
        g false (fun k ↦ z ((τ z).toNat + k))) :=
    ((hind_meas false).mono hτ.measurableSpace_le le_rfl).mul ((hg false).comp hm_shift)
  rw [lintegral_congr hsplit, lintegral_add_left hm_lhs, bscNoiseMeasure_def,
    infinitePi_lintegral_mul_postShift le_rfl hτ hτ_lt (hind_meas false) (hg false),
    infinitePi_lintegral_mul_postShift le_rfl hτ hτ_lt (hind_meas true) (hg true),
    ← bscNoiseMeasure_def]
  have hm0 (b : Bool) : MeasurableSet {z : ℕ → Bool | z 0 = b} :=
    measurable_pi_apply (X := fun _ : ℕ ↦ Bool) 0 (measurableSet_singleton b)
  rw [lintegral_indicator_one (hm0 false), lintegral_indicator_one (hm0 true)]
  have hf_eq : bscNoiseMeasure p {z : ℕ → Bool | z 0 = false} = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      bscNoiseMeasure_eval_real_singleton_false]
  have ht_eq : bscNoiseMeasure p {z : ℕ → Bool | z 0 = true} = ENNReal.ofReal (p : ℝ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      bscNoiseMeasure_eval_real_singleton_true]
  rw [hf_eq, ht_eq]

/-- One-step `Measure.real` disintegration of `bscNoiseMeasure p`. -/
theorem bscNoiseMeasure_real_step (p : unitInterval)
    {S : Bool → Set (ℕ → Bool)} (hS : ∀ b, MeasurableSet (S b)) :
    (bscNoiseMeasure p).real {z : ℕ → Bool | (fun k ↦ z (k + 1)) ∈ S (z 0)} =
      (1 - (p : ℝ)) * (bscNoiseMeasure p).real (S false) +
        (p : ℝ) * (bscNoiseMeasure p).real (S true) := by
  let g : Bool → (ℕ → Bool) → ℝ≥0∞ := fun b z ↦ (S b).indicator 1 z
  have hg : ∀ b, Measurable (g b) := fun b ↦ measurable_const.indicator (hS b)
  have hm : MeasurableSet {z : ℕ → Bool | (fun k ↦ z (k + 1)) ∈ S (z 0)} := by
    have heq : {z : ℕ → Bool | (fun k ↦ z (k + 1)) ∈ S (z 0)} =
        ({z | z 0 = false} ∩ (fun z k ↦ z (k + 1)) ⁻¹' S false) ∪
          ({z | z 0 = true} ∩ (fun z k ↦ z (k + 1)) ⁻¹' S true) := by
      ext z; cases hz : z 0 <;> simp [hz]
    have hsh : Measurable (fun (z : ℕ → Bool) (k : ℕ) ↦ z (k + 1)) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)
    have hm0 (b : Bool) : MeasurableSet {z : ℕ → Bool | z 0 = b} :=
      measurable_pi_apply (X := fun _ : ℕ ↦ Bool) 0 (measurableSet_singleton b)
    rw [heq]; exact ((hm0 false).inter (hsh (hS false))).union ((hm0 true).inter (hsh (hS true)))
  have h1 : bscNoiseMeasure p {z : ℕ → Bool | (fun k ↦ z (k + 1)) ∈ S (z 0)} =
      ∫⁻ z, g (z 0) (fun k ↦ z (k + 1)) ∂(bscNoiseMeasure p) := by
    rw [← lintegral_indicator_one hm]
    exact lintegral_congr fun z ↦ by by_cases hz : (fun k ↦ z (k + 1)) ∈ S (z 0) <;> simp [g, hz]
  rw [measureReal_def, h1, bscNoiseMeasure_lintegral_step p hg,
    lintegral_indicator_one (hS false), lintegral_indicator_one (hS true),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
    ENNReal.toReal_ofReal p.2.1, ← measureReal_def, ← measureReal_def]

/-- Finite-prefix cylinder sets are measurable with measure at least `min p (1 - p) ^ k`. -/
theorem bscNoiseMeasure_cylinder_ge (p : unitInterval) :
    ∀ (k : ℕ) (z₀ : Fin k → Bool),
      MeasurableSet {z : ℕ → Bool | ∀ i : Fin k, z i.1 = z₀ i} ∧
        (min (p : ℝ) (1 - (p : ℝ))) ^ k ≤
          (bscNoiseMeasure p).real {z : ℕ → Bool | ∀ i : Fin k, z i.1 = z₀ i}
  | 0, z₀ => by
    rw [show {z : ℕ → Bool | ∀ i : Fin 0, z i.1 = z₀ i} = Set.univ by ext z; simp]
    exact ⟨MeasurableSet.univ, by rw [pow_zero, probReal_univ]⟩
  | k + 1, z₀ => by
    obtain ⟨hm_tail, hge_tail⟩ := bscNoiseMeasure_cylinder_ge p k (fun j : Fin k ↦ z₀ j.succ)
    let S : Bool → Set (ℕ → Bool) := fun b ↦
      if b = z₀ 0 then {z' | ∀ j : Fin k, z' j.1 = z₀ j.succ} else ∅
    have hS : ∀ b, MeasurableSet (S b) := fun b ↦ by
      dsimp only [S]; split_ifs <;> [exact hm_tail; exact MeasurableSet.empty]
    have hset : {z : ℕ → Bool | ∀ i : Fin (k + 1), z i.1 = z₀ i} =
        {z : ℕ → Bool | (fun j ↦ z (j + 1)) ∈ S (z 0)} := by
      ext z; change (∀ i : Fin (k + 1), z i.1 = z₀ i) ↔ (fun j ↦ z (j + 1)) ∈ S (z 0)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · dsimp only [S]; split_ifs with h0 <;> [exact fun j ↦ h j.succ; exact absurd (h 0) h0]
      · dsimp only [S] at h; split_ifs at h with h0 <;> [exact Fin.cases h0 h; exact h.elim]
    have hm_cur : MeasurableSet {z : ℕ → Bool | ∀ i : Fin (k + 1), z i.1 = z₀ i} := by
      rw [show {z : ℕ → Bool | ∀ i : Fin (k + 1), z i.1 = z₀ i} =
          ⋂ i : Fin (k + 1), (fun z : ℕ → Bool ↦ z i.1) ⁻¹' {z₀ i} by ext z; simp]
      exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 (measurableSet_singleton _)
    refine ⟨hm_cur, ?_⟩
    rw [hset, bscNoiseMeasure_real_step p hS]
    have hpow_nn : 0 ≤ (min (p : ℝ) (1 - (p : ℝ))) ^ k :=
      pow_nonneg (le_min p.2.1 (sub_nonneg.mpr p.2.2)) k
    cases hz0 : z₀ 0
    · simp only [S, hz0, Bool.true_eq_false, ↓reduceIte, measureReal_empty, mul_zero, add_zero,
        pow_succ']
      exact mul_le_mul (min_le_right _ _) hge_tail hpow_nn (sub_nonneg.mpr p.2.2)
    · simp only [S, hz0, Bool.false_eq_true, ↓reduceIte, measureReal_empty, mul_zero, zero_add,
        pow_succ']
      exact mul_le_mul (min_le_left _ _) hge_tail hpow_nn p.2.1

end ShiftCalculus

/-! ### Recursive Continuation Tree -/

section ContinuationTree

private def finCons {α : Type*} {k : ℕ} (a : α) (x : Fin k → α) : Fin (k + 1) → α :=
  Fin.cons (α := fun _ ↦ α) a x

private lemma finCons_snoc {α : Type*} {k : ℕ} (a : α) (x : Fin k → α) (b : α) :
    finCons a (Fin.snoc x b) = Fin.snoc (finCons a x) b := by
  ext i; refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i
  · change a = Fin.snoc (α := fun _ ↦ α) (finCons a x) b (Fin.castSucc 0)
    rw [Fin.snoc_castSucc]; rfl
  · change Fin.snoc (α := fun _ ↦ α) x b (Fin.last k) =
      Fin.snoc (α := fun _ ↦ α) (finCons a x) b (Fin.last (k + 1)); simp [Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ α) x b l.castSucc =
      Fin.snoc (α := fun _ ↦ α) (finCons a x) b l.succ.castSucc
    simp only [Fin.snoc_castSucc]; rfl

private lemma fin_init_finCons {α : Type*} {k : ℕ} (a : α) (y : Fin (k + 1) → α) :
    Fin.init (finCons a y) = finCons a (Fin.init y) := by
  ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl

private lemma fin_snoc_zero_eq_finCons {α : Type*} (x : Fin 0 → α) (a : α) :
    Fin.snoc x a = finCons a ![] := by ext i; fin_cases i; simp [Fin.snoc, finCons]

private lemma fin_snoc_const_one_eq_finCons {α : Type*} (a b : α) :
    Fin.snoc (fun _ : Fin 1 ↦ a) b = finCons a (fun _ : Fin 1 ↦ b) := by
  ext i; fin_cases i <;> simp [Fin.snoc, finCons]

namespace DetBscFeedbackCode

variable {n : ℕ} {W : Type*}

/-- Initial channel input bit transmitted by `C` on message `m` before any noise occurs. -/
def firstInput (C : DetBscFeedbackCode n W) (m : Fin n) : Bool :=
  C.encode 0 m ![] (fun _ ↦ C.initFeedback)

/-- Definitional unfolding of `DetBscFeedbackCode.firstInput`. -/
theorem firstInput_def (C : DetBscFeedbackCode n W) (m : Fin n) :
    C.firstInput m = C.encode 0 m ![] (fun _ ↦ C.initFeedback) := by rfl

/-- Receiver decision or feedback symbol produced after observing the first channel output `b`. -/
def firstStep (C : DetBscFeedbackCode n W) (b : Bool) : Fin n ⊕ W :=
  C.decideOrFeedback 0 (finCons b ![]) (fun _ ↦ C.initFeedback)

/-- Definitional unfolding of `DetBscFeedbackCode.firstStep`. -/
theorem firstStep_def (C : DetBscFeedbackCode n W) (b : Bool) :
    C.firstStep b =
      C.decideOrFeedback 0 (Fin.cons (α := fun _ ↦ Bool) b ![]) (fun _ ↦ C.initFeedback) := by
  rfl

/-- One-step continuation code obtained by conditioning `C` on first channel output `b : Bool`. -/
def stepChild (C : DetBscFeedbackCode n W) (b : Bool) : DetBscFeedbackCode n W where
  initFeedback := (C.firstStep b).elim (fun _ ↦ C.initFeedback) id
  initDecide := C.initDecide.elim ((C.firstStep b).elim some (fun _ ↦ none)) some
  encode k m x w := C.encode (k + 1) m (finCons (C.firstInput m) x) (finCons C.initFeedback w)
  decideOrFeedback k y w := C.decideOrFeedback (k + 1) (finCons b y) (finCons C.initFeedback w)

/-- Initial feedback of `C.stepChild b`. -/
@[simp] theorem stepChild_initFeedback (C : DetBscFeedbackCode n W) (b : Bool) :
    (C.stepChild b).initFeedback = (C.firstStep b).elim (fun _ ↦ C.initFeedback) id := by rfl

/-- Initial decision of `C.stepChild b`. -/
@[simp] theorem stepChild_initDecide (C : DetBscFeedbackCode n W) (b : Bool) :
    (C.stepChild b).initDecide =
      C.initDecide.elim ((C.firstStep b).elim some (fun _ ↦ none)) some := by rfl

private lemma stepChild_decisionAt_and_feedback (C : DetBscFeedbackCode n W) (b : Bool) :
    ∀ (k : ℕ) (y : Fin k → Bool),
      (C.stepChild b).decisionAt k y = C.decisionAt (k + 1) (finCons b y) ∧
        ((C.stepChild b).decisionAt k y = none →
          C.feedbackFromOutputs (k + 1) (finCons b y) =
            finCons C.initFeedback ((C.stepChild b).feedbackFromOutputs k y))
  | 0, y => by
    have hy : finCons b y = finCons b ![] := by congr 1; exact Subsingleton.elim _ _
    have hinit : Fin.init (finCons b ![]) = ![] := Subsingleton.elim _ _
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [hy, decisionAt_zero, decisionAt_succ, hinit, decisionAt_zero, feedbackFromOutputs_zero]
      cases h0 : C.initDecide <;> simp [stepChild_initDecide, firstStep_def, finCons, h0]
    · rw [hy, feedbackFromOutputs_succ, hinit, feedbackFromOutputs_zero, feedbackFromOutputs_zero]
      cases hfs : C.decideOrFeedback 0 (finCons b ![]) (fun _ ↦ C.initFeedback) with
      | inl d =>
        have hfs' : C.firstStep b = Sum.inl d := by simpa [firstStep_def, finCons] using hfs
        simp only [Sum.elim_inl, stepChild_initFeedback, hfs']
        exact fin_snoc_const_one_eq_finCons _ _
      | inr w =>
        have hfs' : C.firstStep b = Sum.inr w := by simpa [firstStep_def, finCons] using hfs
        simp only [Sum.elim_inr, id_eq, stepChild_initFeedback, hfs']
        exact fin_snoc_const_one_eq_finCons _ _
  | k + 1, y => by
    obtain ⟨ih_dec, ih_fb⟩ := stepChild_decisionAt_and_feedback C b k (Fin.init y)
    have hinit : Fin.init (finCons b y) = finCons b (Fin.init y) := fin_init_finCons b y
    have hdec : (C.stepChild b).decisionAt (k + 1) y = C.decisionAt (k + 2) (finCons b y) := by
      rw [decisionAt_succ, decisionAt_succ, hinit]
      cases hprev : (C.stepChild b).decisionAt k (Fin.init y) with
      | some d =>
        rw [show C.decisionAt (k + 1) (finCons b (Fin.init y)) = some d by rw [← ih_dec, hprev]]
        rfl
      | none =>
        rw [show C.decisionAt (k + 1) (finCons b (Fin.init y)) = none by rw [← ih_dec, hprev],
          ih_fb hprev]; rfl
    refine ⟨hdec, fun hnone ↦ ?_⟩
    have hprev_none : (C.stepChild b).decisionAt k (Fin.init y) = none := by
      cases hprev : (C.stepChild b).decisionAt k (Fin.init y) with
      | none => rfl | some d => simp [decisionAt_succ, hprev] at hnone
    have hfb := ih_fb hprev_none
    have hstep_none : ((C.stepChild b).decideOrFeedback k y
        ((C.stepChild b).feedbackFromOutputs k (Fin.init y))).elim some (fun _ ↦ none) = none := by
      simpa [decisionAt_succ, hprev_none] using hnone
    cases hact : (C.stepChild b).decideOrFeedback k y
        ((C.stepChild b).feedbackFromOutputs k (Fin.init y)) with
    | inl d => rw [hact] at hstep_none; simp at hstep_none
    | inr w =>
      have hact' : C.decideOrFeedback (k + 1) (finCons b y)
          (finCons C.initFeedback ((C.stepChild b).feedbackFromOutputs k (Fin.init y))) =
          Sum.inr w := hact
      conv_lhs => rw [feedbackFromOutputs_succ]
      conv_rhs => rw [feedbackFromOutputs_succ]
      rw [hinit, hfb, hact', hact]; simp only [Sum.elim_inr, id_eq]
      exact (finCons_snoc _ _ _).symm

private lemma stepChild_trace_and_run (C : DetBscFeedbackCode n W) (m : Fin n) (z : ℕ → Bool) :
    let y₀ := xor (C.firstInput m) (z 0)
    let z' : ℕ → Bool := fun i ↦ z (i + 1)
    ∀ k : ℕ,
      ((∀ j < k, (C.stepChild y₀).decisionAt j ((C.stepChild y₀).run m z' j).1 = none) →
        (C.trace m z (k + 1)).1 = finCons (C.firstInput m) ((C.stepChild y₀).trace m z' k).1 ∧
          (C.run m z (k + 1)).1 = finCons y₀ ((C.stepChild y₀).run m z' k).1) ∧
      ((∀ j ≤ k, (C.stepChild y₀).decisionAt j ((C.stepChild y₀).run m z' j).1 = none) →
        (C.run m z (k + 1)).2 = finCons C.initFeedback ((C.stepChild y₀).run m z' k).2) := by
  intro y₀ z' k; induction k with
  | zero =>
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ?_⟩
    · simp only [trace_succ, trace_zero, channelInput_def, run_zero, firstInput_def]
      exact fin_snoc_zero_eq_finCons _ _
    · simp only [run_succ, run_zero, channelInput_def, trace_zero, firstInput_def, y₀]
      exact fin_snoc_zero_eq_finCons _ _
    · simp only [run_succ, run_zero, channelInput_def, trace_zero, firstInput_def,
        stepChild_initFeedback, firstStep_def, y₀, finCons]
      rw [fin_snoc_zero_eq_finCons]; exact fin_snoc_const_one_eq_finCons _ _
  | succ k ih =>
    obtain ⟨ih_tr, ih_fb⟩ := ih
    have hstep1 (hlt : ∀ j < k + 1,
        (C.stepChild y₀).decisionAt j ((C.stepChild y₀).run m z' j).1 = none) :
        (C.trace m z (k + 2)).1 =
            finCons (C.firstInput m) ((C.stepChild y₀).trace m z' (k + 1)).1 ∧
          (C.run m z (k + 2)).1 = finCons y₀ ((C.stepChild y₀).run m z' (k + 1)).1 := by
      obtain ⟨htr_prev, hrun_prev⟩ := ih_tr fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)
      have hfb_prev := ih_fb fun j hj ↦ hlt j (Nat.lt_succ_iff.mpr hj)
      have hinp : C.channelInput m z (k + 1) = (C.stepChild y₀).channelInput m z' k := by
        rw [channelInput_def, channelInput_def, htr_prev, hfb_prev]; rfl
      exact ⟨by rw [trace_succ, htr_prev, hinp]; exact (finCons_snoc _ _ _).symm,
        by rw [run_succ, hrun_prev, hinp]; exact (finCons_snoc _ _ _).symm⟩
    refine ⟨hstep1, fun hle ↦ ?_⟩
    obtain ⟨_, hrun_cur⟩ := hstep1 fun j hj ↦ hle j (Nat.le_of_lt hj)
    have hfb_prev := ih_fb fun j hj ↦ hle j (Nat.le_succ_of_le hj)
    have hinit_run : Fin.init ((C.stepChild y₀).run m z' (k + 1)).1 =
        ((C.stepChild y₀).run m z' k).1 := by simp [run_succ, Fin.init_snoc]
    have hact_none : ((C.stepChild y₀).decideOrFeedback k ((C.stepChild y₀).run m z' (k + 1)).1
        ((C.stepChild y₀).run m z' k).2).elim some (fun _ ↦ none) = none := by
      have hdec := (C.stepChild y₀).decisionAt_succ k ((C.stepChild y₀).run m z' (k + 1)).1
      rw [hle (k + 1) le_rfl, hinit_run, hle k (Nat.le_succ k),
        ← (C.stepChild y₀).run_snd_eq_feedbackFromOutputs m z' k] at hdec; exact hdec.symm
    cases hact : (C.stepChild y₀).decideOrFeedback k ((C.stepChild y₀).run m z' (k + 1)).1
        ((C.stepChild y₀).run m z' k).2 with
    | inl d => rw [hact] at hact_none; simp at hact_none
    | inr w =>
      have hinp : C.channelInput m z (k + 1) = (C.stepChild y₀).channelInput m z' k := by
        obtain ⟨htr_prev, _⟩ := ih_tr fun j hj ↦ hle j (Nat.le_succ_of_le (Nat.le_of_lt hj))
        rw [channelInput_def, channelInput_def, htr_prev, hfb_prev]; rfl
      have hactC : C.decideOrFeedback (k + 1)
          (Fin.snoc (C.run m z (k + 1)).1 (xor (C.channelInput m z (k + 1)) (z (k + 1))))
          (C.run m z (k + 1)).2 = Sum.inr w := by
        have hy_eq : Fin.snoc (C.run m z (k + 1)).1 (xor (C.channelInput m z (k + 1)) (z (k + 1))) =
            finCons y₀ ((C.stepChild y₀).run m z' (k + 1)).1 := hrun_cur
        rw [hy_eq, hfb_prev]; exact hact
      have hactS : (C.stepChild y₀).decideOrFeedback k
          (Fin.snoc ((C.stepChild y₀).run m z' k).1
            (xor ((C.stepChild y₀).channelInput m z' k) (z' k)))
          ((C.stepChild y₀).run m z' k).2 = Sum.inr w := hact
      conv_lhs => rw [run_succ]
      conv_rhs => rw [run_succ]
      rw [hactC, hactS, Sum.elim_inr, id_eq, hfb_prev]; exact (finCons_snoc _ _ _).symm

/-- One-step stopping-time recursion when `C.initDecide = none`. -/
theorem stepChild_stoppingTime (C : DetBscFeedbackCode n W) (h0 : C.initDecide = none)
    (m : Fin n) (z : ℕ → Bool) :
    C.stoppingTime m z =
      1 + (C.stepChild (xor (C.firstInput m) (z 0))).stoppingTime m (fun i ↦ z (i + 1)) := by
  let y₀ := xor (C.firstInput m) (z 0); let z' : ℕ → Bool := fun i ↦ z (i + 1)
  cases hst : (C.stepChild y₀).stoppingTime m z' with
  | coe k =>
    obtain ⟨hk_some, hk_lt⟩ := ((C.stepChild y₀).stoppingTime_eq_iff m z' k).mp hst
    have hk_none : ∀ j < k, (C.stepChild y₀).decisionAt j ((C.stepChild y₀).run m z' j).1 = none :=
      fun j hj ↦ Option.not_isSome_iff_eq_none.mp (by simp [hk_lt j hj])
    have hrun_k := ((C.stepChild_trace_and_run m z k).1 hk_none).2
    have hdec_k := (C.stepChild_decisionAt_and_feedback y₀ k ((C.stepChild y₀).run m z' k).1).1
    rw [show (1 : ℕ∞) + (k : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) by norm_cast; omega, C.stoppingTime_eq_iff]
    refine ⟨by rw [hrun_k, ← hdec_k]; exact hk_some, fun j hj ↦ ?_⟩
    rcases j with _ | j
    · simp [decisionAt_zero, h0]
    · have hjk : j < k := Nat.lt_of_succ_lt_succ hj
      rw [((C.stepChild_trace_and_run m z j).1 fun i hi ↦ hk_none i (hi.trans hjk)).2,
        ← (C.stepChild_decisionAt_and_feedback y₀ j ((C.stepChild y₀).run m z' j).1).1]
      exact hk_lt j hjk
  | top =>
    have hall_none (k : ℕ) : (C.stepChild y₀).decisionAt k ((C.stepChild y₀).run m z' k).1 = none :=
      by_contra fun hne ↦ not_le_of_gt (ENat.natCast_lt_top k) <| by
        simpa [hst] using ((C.stepChild y₀).stoppingTime_le_iff_decisionAt m z' k).mpr
          (Option.isSome_iff_ne_none.mpr hne)
    change C.stoppingTime m z = 1 + ⊤; rw [add_top]; by_contra hne_top
    lift C.stoppingTime m z to ℕ using hne_top with k hk
    have hsome := (C.stoppingTime_le_iff_decisionAt m z k).mp hk.symm.le
    rcases k with _ | k
    · simp [decisionAt_zero, h0] at hsome
    · rw [((C.stepChild_trace_and_run m z k).1 fun j _ ↦ hall_none j).2,
        ← (C.stepChild_decisionAt_and_feedback y₀ k ((C.stepChild y₀).run m z' k).1).1,
        hall_none k] at hsome; simp at hsome

/-- One-step estimate invariance when `C.initDecide = none`. -/
theorem stepChild_estimate [NeZero n] (C : DetBscFeedbackCode n W)
    (h0 : C.initDecide = none) (m : Fin n) (z : ℕ → Bool) :
    C.estimate m z =
      (C.stepChild (xor (C.firstInput m) (z 0))).estimate m (fun i ↦ z (i + 1)) := by
  let y₀ := xor (C.firstInput m) (z 0); let z' : ℕ → Bool := fun i ↦ z (i + 1)
  have hstC := C.stepChild_stoppingTime h0 m z
  cases hstS : (C.stepChild y₀).stoppingTime m z' with
  | coe k =>
    obtain ⟨_, hk_lt⟩ := ((C.stepChild y₀).stoppingTime_eq_iff m z' k).mp hstS
    have hk_none : ∀ j < k,
        (C.stepChild y₀).decisionAt j ((C.stepChild y₀).run m z' j).1 = none := fun j hj ↦
      Option.not_isSome_iff_eq_none.mp (by simp [hk_lt j hj])
    have hrun_k := ((C.stepChild_trace_and_run m z k).1 hk_none).2
    have hdec_k := (C.stepChild_decisionAt_and_feedback y₀ k ((C.stepChild y₀).run m z' k).1).1
    have hleC : C.stoppingTime m z ≤ ((k + 1 : ℕ) : ℕ∞) := by rw [hstC, hstS]; norm_cast; omega
    have hestS := (C.stepChild y₀).estimate_eq_of_stoppingTime_le m z' hstS.le
    have hestC := C.estimate_eq_of_stoppingTime_le m z hleC
    rw [hrun_k, ← hdec_k, hestS] at hestC; exact (Option.some.inj hestC).symm
  | top =>
    have htopC : C.stoppingTime m z = ⊤ := by rw [hstC, hstS, add_top]
    have hinitS : (C.stepChild y₀).initDecide = none := by
      by_contra hne
      have h0S := ((C.stepChild y₀).stoppingTime_zero_iff m z').mpr
        (Option.isSome_iff_ne_none.mpr hne)
      rw [hstS] at h0S; exact ENat.top_ne_zero h0S
    rw [estimate_def, C.decisionAt_run_getD_congr m z (by rw [htopC, ENat.toNat_top]),
      estimate_def, (C.stepChild y₀).decisionAt_run_getD_congr m z' (by rw [hstS, ENat.toNat_top]),
      decisionAt_zero, decisionAt_zero, h0, hinitS]

end DetBscFeedbackCode

end ContinuationTree

/-! ### Simplex Priors, Bayesian Updates, and Joint Decomposition -/

section SimplexAndBayes

/-- Binary symmetric channel transition likelihood `W_p(b | x)`. -/
def bscLh (p : unitInterval) (x b : Bool) : ℝ :=
  if x = b then 1 - (p : ℝ) else (p : ℝ)

/-- Definitional unfolding of `InformationTheory.bscLh`. -/
theorem bscLh_def (p : unitInterval) (x b : Bool) :
    bscLh p x b = if x = b then 1 - (p : ℝ) else (p : ℝ) := by rfl

/-- Same-bit transition likelihood `bscLh p x x = 1 - p`. -/
@[simp] theorem bscLh_apply_self (p : unitInterval) (x : Bool) :
    bscLh p x x = 1 - (p : ℝ) := by simp [bscLh]

/-- Flipped-bit transition likelihood `bscLh p x (!x) = p`. -/
@[simp] theorem bscLh_apply_not (p : unitInterval) (x : Bool) :
    bscLh p x (!x) = (p : ℝ) := by cases x <;> simp [bscLh]

/-- Nonnegativity `0 ≤ bscLh p x b`. -/
theorem bscLh_nonneg (p : unitInterval) (x b : Bool) : 0 ≤ bscLh p x b := by
  by_cases h : x = b <;> simp [bscLh, h, p.2.1, sub_nonneg.mpr p.2.2]

/-- Upper bound `bscLh p x b ≤ 1`. -/
theorem bscLh_le_one (p : unitInterval) (x b : Bool) : bscLh p x b ≤ 1 := by
  by_cases h : x = b <;> simp [bscLh, h, p.2.1, p.2.2]

/-- Total probability `bscLh p x true + bscLh p x false = 1`. -/
theorem bscLh_add (p : unitInterval) (x : Bool) :
    bscLh p x true + bscLh p x false = 1 := by cases x <;> simp [bscLh]

/-- Lower bound `min p (1 - p) ≤ bscLh p x b`. -/
theorem min_le_bscLh (p : unitInterval) (x b : Bool) :
    min (p : ℝ) (1 - (p : ℝ)) ≤ bscLh p x b := by
  by_cases h : x = b <;> simp [bscLh, h]

/-- Change-of-variables identity converting noise averaging to output-branch averaging. -/
theorem bscLh_xor_combine (p : unitInterval) (x : Bool) (F : Bool → ℝ) :
    (1 - (p : ℝ)) * F (xor x false) + (p : ℝ) * F (xor x true) =
      bscLh p x true * F true + bscLh p x false * F false := by
  cases x <;> simp [bscLh]; ring

private lemma bscLh_xor_combine_ennreal (p : unitInterval) (x : Bool) (F : Bool → ℝ≥0∞) :
    ENNReal.ofReal (1 - (p : ℝ)) * F (xor x false) + ENNReal.ofReal (p : ℝ) * F (xor x true) =
      ENNReal.ofReal (bscLh p x true) * F true + ENNReal.ofReal (bscLh p x false) * F false := by
  cases x <;> simp [bscLh, add_comm]

private lemma msg_lintegral_step {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m : Fin n) :
    ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) =
      1 + ENNReal.ofReal (bscLh p (C₀.firstInput m) true) *
          (∫⁻ z, ((C₀.stepChild true).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)) +
        ENNReal.ofReal (bscLh p (C₀.firstInput m) false) *
          (∫⁻ z, ((C₀.stepChild false).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)) := by
  let g : Bool → (ℕ → Bool) → ℝ≥0∞ := fun z₀ z' ↦
    (1 : ℝ≥0∞) + ((C₀.stepChild (xor (C₀.firstInput m) z₀)).stoppingTime m z' : ℝ≥0∞)
  have hg : ∀ z₀, Measurable (g z₀) := fun z₀ ↦
    measurable_const.add <| (measurable_of_countable (fun t : ℕ∞ ↦ (t : ℝ≥0∞))).comp
      ((C₀.stepChild (xor (C₀.firstInput m) z₀)).measurable_stoppingTime m)
  have hcongr : ∀ z : ℕ → Bool, (C₀.stoppingTime m z : ℝ≥0∞) = g (z 0) (fun k ↦ z (k + 1)) :=
    fun z ↦ by rw [C₀.stepChild_stoppingTime h0 m z, ENat.toENNReal_add, ENat.toENNReal_one]
  rw [lintegral_congr hcongr, bscNoiseMeasure_lintegral_step p hg]
  have hlin (z₀ : Bool) : ∫⁻ z', g z₀ z' ∂(bscNoiseMeasure p) =
      1 + ∫⁻ z', ((C₀.stepChild (xor (C₀.firstInput m) z₀)).stoppingTime m z' : ℝ≥0∞)
        ∂(bscNoiseMeasure p) := by
    dsimp only [g]; rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
  rw [hlin false, hlin true, mul_add, mul_add, mul_one, mul_one]
  have hp_sum : ENNReal.ofReal (1 - (p : ℝ)) + ENNReal.ofReal (p : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2) p.2.1, sub_add_cancel, ENNReal.ofReal_one]
  have hrearr : ∀ a b c d : ℝ≥0∞, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by ac_rfl
  rw [hrearr, hp_sum, bscLh_xor_combine_ennreal _ _
    (fun b ↦ ∫⁻ z', ((C₀.stepChild b).stoppingTime m z' : ℝ≥0∞) ∂(bscNoiseMeasure p)),
    ← add_assoc]

private lemma msg_toReal_stoppingTime_step {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m : Fin n)
    (hfin : ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) :
    (∀ b : Bool, 0 < bscLh p (C₀.firstInput m) b →
      ∫⁻ z, ((C₀.stepChild b).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) ∧
    (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal =
      1 + bscLh p (C₀.firstInput m) true *
          (∫⁻ z, ((C₀.stepChild true).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal +
        bscLh p (C₀.firstInput m) false *
          (∫⁻ z, ((C₀.stepChild false).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal := by
  have hstep := msg_lintegral_step p C₀ h0 m; rw [hstep] at hfin
  have hne_term (b : Bool) : ENNReal.ofReal (bscLh p (C₀.firstInput m) b) *
      (∫⁻ z, ((C₀.stepChild b).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)) ≠ ⊤ := by
    cases b
    · exact (ENNReal.add_ne_top.mp hfin).2
    · exact (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hfin).1).2
  refine ⟨fun b hb htop ↦ ?_, ?_⟩
  · have hmul := hne_term b
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne'] at hmul; exact hmul rfl
  · rw [hstep, ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1 (hne_term false),
      ENNReal.toReal_add ENNReal.one_ne_top (hne_term true), ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (bscLh_nonneg p _ true),
      ENNReal.toReal_ofReal (bscLh_nonneg p _ false)]

private lemma measurableSet_stoppingTime_ge {n : ℕ} {W : Type*}
    (C₀ : DetBscFeedbackCode n W) (m : Fin n) (K : ℕ) :
    MeasurableSet {z : ℕ → Bool | (K : ℕ∞) ≤ C₀.stoppingTime m z} := by
  rcases K with _ | K
  · have huniv : {z : ℕ → Bool | ((0 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m z} = Set.univ := by ext z; simp
    rw [huniv]; exact MeasurableSet.univ
  · have hcompl : {z : ℕ → Bool | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m z} =
        {z | C₀.stoppingTime m z ≤ (K : ℕ∞)}ᶜ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      cases C₀.stoppingTime m z with
      | top => simp
      | coe a => norm_cast
    rw [hcompl]
    exact ((ProbabilityTheory.strictPrefixFiltration (fun j (z : ℕ → Bool) ↦ z j)
      measurable_pi_apply).le K _ ((C₀.isStoppingTime_stoppingTime m) K)).compl

private lemma msg_tail_step {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m : Fin n) (K : ℕ) :
    (bscNoiseMeasure p).real {z | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m z} =
      bscLh p (C₀.firstInput m) true *
          (bscNoiseMeasure p).real {z | (K : ℕ∞) ≤ (C₀.stepChild true).stoppingTime m z} +
        bscLh p (C₀.firstInput m) false *
          (bscNoiseMeasure p).real {z | (K : ℕ∞) ≤ (C₀.stepChild false).stoppingTime m z} := by
  let S : Bool → Set (ℕ → Bool) := fun z₀ ↦
    {z' | (K : ℕ∞) ≤ (C₀.stepChild (xor (C₀.firstInput m) z₀)).stoppingTime m z'}
  have heq : {z | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m z} =
      {z | (fun j ↦ z (j + 1)) ∈ S (z 0)} := by
    ext z; simp only [Set.mem_ofPred_eq, S, C₀.stepChild_stoppingTime h0 m z]
    cases (C₀.stepChild (xor (C₀.firstInput m) (z 0))).stoppingTime m (fun i ↦ z (i + 1)) with
    | top => simp | coe a => norm_cast; omega
  rw [heq, bscNoiseMeasure_real_step p (S := S) fun z₀ ↦ measurableSet_stoppingTime_ge _ m K]
  exact bscLh_xor_combine p (C₀.firstInput m)
    fun b ↦ (bscNoiseMeasure p).real {z | (K : ℕ∞) ≤ (C₀.stepChild b).stoppingTime m z}

private lemma msg_event_estimate_step {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none) (m : Fin n) (P : Fin n → Prop) :
    (bscNoiseMeasure p).real {z | P (C₀.estimate m z)} =
      bscLh p (C₀.firstInput m) true *
          (bscNoiseMeasure p).real {z | P ((C₀.stepChild true).estimate m z)} +
        bscLh p (C₀.firstInput m) false *
          (bscNoiseMeasure p).real {z | P ((C₀.stepChild false).estimate m z)} := by
  let S : Bool → Set (ℕ → Bool) := fun z₀ ↦
    {z' | P ((C₀.stepChild (xor (C₀.firstInput m) z₀)).estimate m z')}
  have hS : ∀ z₀, MeasurableSet (S z₀) := fun z₀ ↦
    ((C₀.stepChild (xor (C₀.firstInput m) z₀)).measurable_estimate m) MeasurableSet.of_discrete
  have heq : {z | P (C₀.estimate m z)} = {z | (fun j ↦ z (j + 1)) ∈ S (z 0)} := by
    ext z; simp [S, C₀.stepChild_estimate h0 m z]
  rw [heq, bscNoiseMeasure_real_step p hS]
  exact bscLh_xor_combine p (C₀.firstInput m)
    fun b ↦ (bscNoiseMeasure p).real {z | P ((C₀.stepChild b).estimate m z)}

private lemma msg_tail_le_div {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (m : Fin n)
    (hfin : ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) (K : ℕ) :
    (bscNoiseMeasure p).real {z | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m z} ≤
      (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal / ((K + 1 : ℕ) : ℝ) := by
  let E : Set (ℕ → Bool) := {z | ((K + 1 : ℕ) : ℕ∞) ≤ C₀.stoppingTime m z}
  have hineq : ((K + 1 : ℕ) : ℝ≥0∞) * bscNoiseMeasure p E ≤
      ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) := by
    rw [← lintegral_indicator_const (measurableSet_stoppingTime_ge C₀ m (K + 1))
      ((K + 1 : ℕ) : ℝ≥0∞)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]; exact ENat.toENNReal_mono hz
    · rw [Set.indicator_of_notMem hz]; simp
  have hreal := ENNReal.toReal_mono hfin hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hreal
  rwa [le_div_iff₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ)), mul_comm]

/-- Probability-simplex predicate on `Fin n → ℝ`: nonnegative entries summing to `1`. -/
def IsBscSimplex {n : ℕ} (q : Fin n → ℝ) : Prop := (∀ m, 0 ≤ q m) ∧ ∑ m : Fin n, q m = 1

/-- Definitional unfolding of `InformationTheory.IsBscSimplex`. -/
theorem isBscSimplex_iff {n : ℕ} (q : Fin n → ℝ) :
    IsBscSimplex q ↔ (∀ m, 0 ≤ q m) ∧ ∑ m : Fin n, q m = 1 := Iff.rfl

/-- Entrywise nonnegativity of a simplex distribution. -/
theorem IsBscSimplex.nonneg {n : ℕ} {q : Fin n → ℝ} (hq : IsBscSimplex q) (m : Fin n) :
    0 ≤ q m := hq.1 m

/-- Total-mass normalization `∑ m, q m = 1` of a simplex distribution. -/
theorem IsBscSimplex.sum_eq_one {n : ℕ} {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    ∑ m : Fin n, q m = 1 := hq.2

/-- Entrywise upper bound `q m ≤ 1` of a simplex distribution. -/
theorem IsBscSimplex.le_one {n : ℕ} {q : Fin n → ℝ} (hq : IsBscSimplex q) (m : Fin n) :
    q m ≤ 1 :=
  (Finset.single_le_sum (fun i _ ↦ hq.nonneg i) (Finset.mem_univ m)).trans_eq hq.sum_eq_one

/-- Uniform probability distribution `fun _ ↦ (n : ℝ)⁻¹` on `Fin n`. -/
noncomputable def uniformBscPrior (n : ℕ) : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹

/-- Definitional unfolding of `InformationTheory.uniformBscPrior`. -/
theorem uniformBscPrior_def (n : ℕ) : uniformBscPrior n = fun _ ↦ (n : ℝ)⁻¹ := by rfl

/-- Pointwise evaluation `uniformBscPrior n m = (n : ℝ)⁻¹`. -/
@[simp] theorem uniformBscPrior_apply (n : ℕ) (m : Fin n) :
    uniformBscPrior n m = (n : ℝ)⁻¹ := by rfl

/-- `uniformBscPrior n` belongs to the probability simplex whenever `NeZero n`. -/
theorem isBscSimplex_uniformBscPrior (n : ℕ) [NeZero n] :
    IsBscSimplex (uniformBscPrior n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n), by
    simp [uniformBscPrior, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0]⟩

/-- Marginal likelihood weight `∑ m, q m * bscLh p (x m) b`. -/
def bscBayesWeight {n : ℕ} (p : unitInterval) (q : Fin n → ℝ) (x : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ m : Fin n, q m * bscLh p (x m) b

/-- Definitional unfolding of `InformationTheory.bscBayesWeight`. -/
theorem bscBayesWeight_def {n : ℕ} (p : unitInterval) (q : Fin n → ℝ) (x : Fin n → Bool)
    (b : Bool) : bscBayesWeight p q x b = ∑ m : Fin n, q m * bscLh p (x m) b := by rfl

/-- Nonnegativity `0 ≤ bscBayesWeight p q x b` on the simplex. -/
theorem bscBayesWeight_nonneg {n : ℕ} (p : unitInterval) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (x : Fin n → Bool) (b : Bool) : 0 ≤ bscBayesWeight p q x b :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq.nonneg m) (bscLh_nonneg p (x m) b)

/-- Normalization `bscBayesWeight p q x true + bscBayesWeight p q x false = 1` on the simplex. -/
theorem bscBayesWeight_add {n : ℕ} (p : unitInterval) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (x : Fin n → Bool) : bscBayesWeight p q x true + bscBayesWeight p q x false = 1 := by
  simp only [bscBayesWeight, ← Finset.sum_add_distrib, ← mul_add, bscLh_add, mul_one,
    hq.sum_eq_one]

/-- Upper bound `bscBayesWeight p q x b ≤ 1` on the simplex. -/
theorem bscBayesWeight_le_one {n : ℕ} (p : unitInterval) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (x : Fin n → Bool) (b : Bool) : bscBayesWeight p q x b ≤ 1 := by
  have hsum := bscBayesWeight_add p hq x
  cases b <;> linarith [bscBayesWeight_nonneg p hq x true, bscBayesWeight_nonneg p hq x false]

/-- Bayesian posterior after observing output `b` (defaulting to `q` when `bscBayesWeight = 0`). -/
noncomputable def bscBayesPost {n : ℕ} (p : unitInterval) (q : Fin n → ℝ) (x : Fin n → Bool)
    (b : Bool) : Fin n → ℝ :=
  if bscBayesWeight p q x b = 0 then q
  else fun m ↦ q m * bscLh p (x m) b / bscBayesWeight p q x b

/-- Definitional unfolding of `InformationTheory.bscBayesPost`. -/
theorem bscBayesPost_def {n : ℕ} (p : unitInterval) (q : Fin n → ℝ) (x : Fin n → Bool)
    (b : Bool) : bscBayesPost p q x b = if bscBayesWeight p q x b = 0 then q
      else fun m ↦ q m * bscLh p (x m) b / bscBayesWeight p q x b := by rfl

/-- Coordinatewise evaluation of `InformationTheory.bscBayesPost`. -/
theorem bscBayesPost_apply {n : ℕ} (p : unitInterval) (q : Fin n → ℝ) (x : Fin n → Bool)
    (b : Bool) (m : Fin n) : bscBayesPost p q x b m = if bscBayesWeight p q x b = 0 then q m
      else q m * bscLh p (x m) b / bscBayesWeight p q x b := by
  dsimp only [bscBayesPost]; split_ifs <;> rfl

/-- Joint identity `bscBayesWeight p q x b * bscBayesPost p q x b m = q m * bscLh p (x m) b`. -/
theorem bscBayesWeight_mul_bscBayesPost {n : ℕ} (p : unitInterval) {q : Fin n → ℝ}
    (hq : IsBscSimplex q) (x : Fin n → Bool) (b : Bool) (m : Fin n) :
    bscBayesWeight p q x b * bscBayesPost p q x b m = q m * bscLh p (x m) b := by
  dsimp only [bscBayesPost]; split_ifs with hw
  · rw [hw, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hq.nonneg i) (bscLh_nonneg p (x i) b)).mp hw m (Finset.mem_univ m)).symm
  · exact mul_div_cancel₀ _ hw

/-- Every Bayesian posterior `bscBayesPost p q x b` belongs to the probability simplex. -/
theorem isBscSimplex_bscBayesPost {n : ℕ} (p : unitInterval) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (x : Fin n → Bool) (b : Bool) : IsBscSimplex (bscBayesPost p q x b) := by
  dsimp only [bscBayesPost]; split_ifs with hw
  · exact hq
  · have hw_pos : 0 < bscBayesWeight p q x b :=
      lt_of_le_of_ne (bscBayesWeight_nonneg p hq x b) (Ne.symm hw)
    refine ⟨fun m ↦ div_nonneg (mul_nonneg (hq.nonneg m) (bscLh_nonneg p (x m) b)) hw_pos.le, ?_⟩
    rw [← Finset.sum_div]; exact div_self hw

/-- Expected stopping time of deterministic code `C₀` averaged over message prior `q`. -/
noncomputable def bscDetExpectedLength {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : ℝ :=
  ∑ m : Fin n, q m * (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal

/-- Definitional unfolding of `InformationTheory.bscDetExpectedLength`. -/
theorem bscDetExpectedLength_def {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : bscDetExpectedLength p C₀ q =
      ∑ m : Fin n, q m * (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal := by rfl

/-- Nonnegativity of `bscDetExpectedLength` on the probability simplex. -/
theorem bscDetExpectedLength_nonneg {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    0 ≤ bscDetExpectedLength p C₀ q :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq.nonneg m) ENNReal.toReal_nonneg

/-- Average decoding error probability of deterministic code `C₀` under message prior `q`. -/
noncomputable def bscDetErrorProb {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : ℝ :=
  ∑ m : Fin n, q m * (bscNoiseMeasure p).real {z | C₀.estimate m z ≠ m}

/-- Definitional unfolding of `InformationTheory.bscDetErrorProb`. -/
theorem bscDetErrorProb_def {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : bscDetErrorProb p C₀ q =
      ∑ m : Fin n, q m * (bscNoiseMeasure p).real {z | C₀.estimate m z ≠ m} := by rfl

/-- Nonnegativity of `bscDetErrorProb` on the probability simplex. -/
theorem bscDetErrorProb_nonneg {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    0 ≤ bscDetErrorProb p C₀ q :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq.nonneg m) measureReal_nonneg

/-- Upper bound `bscDetErrorProb p C₀ q ≤ 1` on the probability simplex. -/
theorem bscDetErrorProb_le_one {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    bscDetErrorProb p C₀ q ≤ 1 :=
  (Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left measureReal_le_one (hq.nonneg m)).trans_eq (by simp [hq.sum_eq_one])

/-- Tail probability `∑ m, q m * P(C₀.stoppingTime m Z ≥ K)` of `C₀` under prior `q`. -/
noncomputable def bscDetTailProb {n : ℕ} {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : ℝ :=
  ∑ m : Fin n, q m * (bscNoiseMeasure p).real {z | (K : ℕ∞) ≤ C₀.stoppingTime m z}

/-- Definitional unfolding of `InformationTheory.bscDetTailProb`. -/
theorem bscDetTailProb_def {n : ℕ} {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : bscDetTailProb p K C₀ q =
      ∑ m : Fin n, q m * (bscNoiseMeasure p).real {z | (K : ℕ∞) ≤ C₀.stoppingTime m z} := by rfl

/-- Nonnegativity of `bscDetTailProb` on the probability simplex. -/
theorem bscDetTailProb_nonneg {n : ℕ} {W : Type*} (p : unitInterval) (K : ℕ)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    0 ≤ bscDetTailProb p K C₀ q :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq.nonneg m) measureReal_nonneg

/-- At horizon `0`, `bscDetTailProb p 0 C₀ q = 1` on the probability simplex. -/
theorem bscDetTailProb_zero {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q) :
    bscDetTailProb p 0 C₀ q = 1 := by rw [bscDetTailProb]; simp [hq.sum_eq_one]

/-- Predicate asserting finite expected stopping time on every message in the support of `q`. -/
def IsBscFiniteOnSupport {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) : Prop :=
  ∀ m : Fin n, q m ≠ 0 → ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤

/-- Characterization of `InformationTheory.IsBscFiniteOnSupport`. -/
theorem isBscFiniteOnSupport_iff {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (q : Fin n → ℝ) :
    IsBscFiniteOnSupport p C₀ q ↔
      ∀ m : Fin n, q m ≠ 0 → ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤ :=
  Iff.rfl

/-- Applying `IsBscFiniteOnSupport` to a message `m` with `q m ≠ 0`. -/
theorem IsBscFiniteOnSupport.apply {n : ℕ} {W : Type*} {p : unitInterval}
    {C₀ : DetBscFeedbackCode n W} {q : Fin n → ℝ} (h : IsBscFiniteOnSupport p C₀ q)
    {m : Fin n} (hm : q m ≠ 0) :
    ∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤ := h m hm

/-- Zero-transmission decision evaluation (`C₀.initDecide = some d`). -/
theorem det_initDecide_some {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {d : Fin n} (hd : C₀.initDecide = some d)
    {q : Fin n → ℝ} (hq : IsBscSimplex q) (K : ℕ) :
    bscDetExpectedLength p C₀ q = 0 ∧ bscDetErrorProb p C₀ q = 1 - q d ∧
      bscDetTailProb p (K + 1) C₀ q = 0 := by
  have hst0 : ∀ (m : Fin n) (z : ℕ → Bool), C₀.stoppingTime m z = 0 := fun m z ↦
    (C₀.stoppingTime_zero_iff m z).mpr (by rw [hd]; rfl)
  have hest : ∀ (m : Fin n) (z : ℕ → Bool), C₀.estimate m z = d := fun m z ↦ by
    have hsome := C₀.estimate_eq_of_stoppingTime_le m z (hst0 m z).le
    rw [DetBscFeedbackCode.decisionAt_zero, hd] at hsome; exact (Option.some.inj hsome).symm
  refine ⟨by simp [bscDetExpectedLength, hst0], ?_, ?_⟩
  · have herr_m (m : Fin n) :
        (bscNoiseMeasure p).real {z | C₀.estimate m z ≠ m} = if d = m then 0 else 1 := by
      by_cases hdm : d = m
      · simp [show {z : ℕ → Bool | C₀.estimate m z ≠ m} = ∅ by ext z; simp [hest, hdm], hdm]
      · simp [show {z : ℕ → Bool | C₀.estimate m z ≠ m} = Set.univ by ext z; simp [hest, hdm],
          hdm]
    calc bscDetErrorProb p C₀ q
        = ∑ m : Fin n, (q m - if m = d then q m else 0) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [herr_m m]; by_cases hmd : m = d
            · simp [hmd]
            · simp [hmd, Ne.symm hmd]
      _ = 1 - q d := by simp [Finset.sum_sub_distrib, hq.sum_eq_one]
  · rw [bscDetTailProb]; exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show {z : ℕ → Bool | ((K : ℕ∞) + 1) ≤ C₀.stoppingTime m z} = ∅ by ext z; simp [hst0]]

/-- One-step Bayesian recursion when `C₀.initDecide = none` across `C₀.stepChild b`. -/
theorem det_initDecide_none_step {n : ℕ} [NeZero n] {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) (h0 : C₀.initDecide = none)
    {q : Fin n → ℝ} (hq : IsBscSimplex q) (hfin : IsBscFiniteOnSupport p C₀ q) (K : ℕ) :
    let x := C₀.firstInput
    let wt := bscBayesWeight p q x true; let wf := bscBayesWeight p q x false
    let qt := bscBayesPost p q x true; let qf := bscBayesPost p q x false
    (∀ b : Bool, bscBayesWeight p q x b ≠ 0 →
      IsBscFiniteOnSupport p (C₀.stepChild b) (bscBayesPost p q x b)) ∧
    bscDetExpectedLength p C₀ q =
      1 + wt * bscDetExpectedLength p (C₀.stepChild true) qt +
        wf * bscDetExpectedLength p (C₀.stepChild false) qf ∧
    bscDetErrorProb p C₀ q =
      wt * bscDetErrorProb p (C₀.stepChild true) qt +
        wf * bscDetErrorProb p (C₀.stepChild false) qf ∧
    bscDetTailProb p (K + 1) C₀ q =
      wt * bscDetTailProb p K (C₀.stepChild true) qt +
        wf * bscDetTailProb p K (C₀.stepChild false) qf := by
  intro x wt wf qt qf
  refine ⟨fun b hwb m hqm ↦ ?_, ?_, ?_, ?_⟩
  · have hmul : q m * bscLh p (x m) b ≠ 0 := by
      rw [← bscBayesWeight_mul_bscBayesPost p hq x b m]; exact mul_ne_zero hwb hqm
    exact (msg_toReal_stoppingTime_step p C₀ h0 m (hfin m (left_ne_zero_of_mul hmul))).1 b
      (lt_of_le_of_ne (bscLh_nonneg p (x m) b) (Ne.symm (right_ne_zero_of_mul hmul)))
  · let Et (b : Bool) (m : Fin n) : ℝ :=
      (∫⁻ z, ((C₀.stepChild b).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal
    have hterm (m : Fin n) :
        q m * (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal =
          q m + (wt * qt m) * Et true m + (wf * qf m) * Et false m := by
      by_cases hqm : q m = 0
      · have hwt : wt * qt m = 0 := by
          rw [bscBayesWeight_mul_bscBayesPost p hq x true m, hqm, zero_mul]
        have hwf : wf * qf m = 0 := by
          rw [bscBayesWeight_mul_bscBayesPost p hq x false m, hqm, zero_mul]
        simp [hqm, hwt, hwf]
      · rw [(msg_toReal_stoppingTime_step p C₀ h0 m (hfin m hqm)).2,
          bscBayesWeight_mul_bscBayesPost p hq x true m,
          bscBayesWeight_mul_bscBayesPost p hq x false m]; dsimp only [Et]; ring
    simp only [bscDetExpectedLength]
    calc ∑ m : Fin n, q m * (∫⁻ z, (C₀.stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)).toReal
        = ∑ m : Fin n, (q m + wt * (qt m * Et true m) + wf * (qf m * Et false m)) :=
          Finset.sum_congr rfl fun m _ ↦ by linear_combination hterm m
      _ = 1 + wt * ∑ m : Fin n, qt m * Et true m + wf * ∑ m : Fin n, qf m * Et false m := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq.sum_eq_one]
  · simp only [bscDetErrorProb, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [msg_event_estimate_step p C₀ h0 m (· ≠ m), mul_add, ← mul_assoc, ← mul_assoc,
      ← bscBayesWeight_mul_bscBayesPost p hq x true m,
      ← bscBayesWeight_mul_bscBayesPost p hq x false m, mul_assoc, mul_assoc]
  · simp only [bscDetTailProb, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [msg_tail_step p C₀ h0 m K, mul_add, ← mul_assoc, ← mul_assoc,
      ← bscBayesWeight_mul_bscBayesPost p hq x true m,
      ← bscBayesWeight_mul_bscBayesPost p hq x false m, mul_assoc, mul_assoc]

/-- Markov tail bound `bscDetTailProb p (K + 1) C₀ q ≤ bscDetExpectedLength p C₀ q / (K + 1)`. -/
theorem detTailProb_le_div {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (hfin : IsBscFiniteOnSupport p C₀ q) (K : ℕ) :
    bscDetTailProb p (K + 1) C₀ q ≤ bscDetExpectedLength p C₀ q / ((K + 1 : ℕ) : ℝ) := by
  rw [bscDetTailProb, bscDetExpectedLength, Finset.sum_div]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  by_cases hqm : q m = 0
  · simp [hqm]
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (msg_tail_le_div p C₀ m (hfin m hqm) K) (hq.nonneg m)

/-- Tail-vanishing limit principle: if `A - B * bscDetTailProb p K C₀ q ≤ R` for all `K`
with `B ≥ 0` and finite support expectation, then `A ≤ R`. -/
theorem le_of_forall_sub_tail_le {n : ℕ} {W : Type*} (p : unitInterval)
    (C₀ : DetBscFeedbackCode n W) {q : Fin n → ℝ} (hq : IsBscSimplex q)
    (hfin : IsBscFiniteOnSupport p C₀ q) {A B R : ℝ} (hB : 0 ≤ B)
    (hK : ∀ K : ℕ, A - B * bscDetTailProb p K C₀ q ≤ R) : A ≤ R := by
  by_contra hlt; push Not at hlt
  let M := B * bscDetExpectedLength p C₀ q / (A - R)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt M
  have hpos_AR : 0 < A - R := sub_pos.mpr hlt
  have hK1_gt : M < ((K + 1 : ℕ) : ℝ) := lt_trans hK_gt (by norm_cast; omega)
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg hB (bscDetExpectedLength_nonneg p C₀ hq)) hpos_AR.le) hK1_gt
  have hdiv_lt : B * (bscDetExpectedLength p C₀ q / ((K + 1 : ℕ) : ℝ)) < A - R := by
    rw [← mul_div_assoc, div_lt_iff₀ hK1_pos]; linarith [(div_lt_iff₀ hpos_AR).mp hK1_gt]
  have htail := mul_le_mul_of_nonneg_left (detTailProb_le_div p C₀ hq hfin K) hB
  linarith [hK (K + 1)]

namespace BscFeedbackCode

/-- Fubini disintegration of a finite-expected-length randomized code `C` over `C.μ₀`. -/
theorem joint_decomposition {n : ℕ} [NeZero n] (C : BscFeedbackCode n)
    (p : unitInterval) (hfin : C.IsFiniteExpectedLength p) :
    (∀ᵐ ω₀ ∂C.μ₀, ∀ m : Fin n,
      ∫⁻ z, ((C.scheme ω₀).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p) ≠ ⊤) ∧
    Integrable (fun ω₀ ↦ bscDetExpectedLength p (C.scheme ω₀) (uniformBscPrior n)) C.μ₀ ∧
    Integrable (fun ω₀ ↦ bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n)) C.μ₀ ∧
    (∫ ω₀, bscDetExpectedLength p (C.scheme ω₀) (uniformBscPrior n) ∂C.μ₀ =
      C.expectedLength p) ∧
    (∫ ω₀, bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n) ∂C.μ₀ = C.errorProb p) := by
  let Eω (m : Fin n) (ω₀ : C.Ω₀) : ℝ≥0∞ :=
    ∫⁻ z, ((C.scheme ω₀).stoppingTime m z : ℝ≥0∞) ∂(bscNoiseMeasure p)
  let Pω (m : Fin n) (ω₀ : C.Ω₀) : ℝ≥0∞ :=
    bscNoiseMeasure p {z | (C.scheme ω₀).estimate m z ≠ m}
  have hm_st (m : Fin n) :
      Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦ ((C.scheme q.1).stoppingTime m q.2 : ℝ≥0∞)) :=
    (measurable_of_countable _).comp (C.measurable_stoppingTime_pair m)
  have hm_st_ω (m : Fin n) : Measurable (Eω m) := (hm_st m).lintegral_prod_right'
  have hunif (g : Fin n → ℝ≥0∞) :
      ∫⁻ m, g m ∂(PMF.uniformFintype (Fin n)).toMeasure = (n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, g m := by
    rw [MeasureTheory.lintegral_fintype]
    simp [PMF.uniformFintype_apply, Fintype.card_fin, ← Finset.sum_mul, mul_comm]
  have hinv_ne0 : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  have hinv_ne_top : (n : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hlint_joint : ∫⁻ x, (C.stoppingTime x : ℝ≥0∞) ∂(C.jointMeasure p) =
      ∫⁻ ω₀, ((n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Eω m ω₀) ∂C.μ₀ := by
    rw [C.jointMeasure_def, lintegral_prod (f := fun x ↦ (C.stoppingTime x : ℝ≥0∞))
      ((measurable_of_countable _).comp C.measurable_stoppingTime).aemeasurable, hunif]
    have hprod_m (m : Fin n) :
        ∫⁻ q, ((C.scheme q.1).stoppingTime m q.2 : ℝ≥0∞) ∂(C.μ₀.prod (bscNoiseMeasure p)) =
          ∫⁻ ω₀, Eω m ω₀ ∂C.μ₀ :=
      lintegral_prod (f := fun q ↦ ((C.scheme q.1).stoppingTime m q.2 : ℝ≥0∞))
        (hm_st m).aemeasurable
    simp_rw [C.stoppingTime_def, hprod_m,
      ← MeasureTheory.lintegral_finsetSum Finset.univ fun m _ ↦ hm_st_ω m,
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun m _ ↦ hm_st_ω m)]
  have hm_sum_ω : Measurable (fun ω₀ : C.Ω₀ ↦ (n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Eω m ω₀) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ hm_st_ω m)
  have hfin_sum : ∫⁻ ω₀, ((n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Eω m ω₀) ∂C.μ₀ ≠ ⊤ := by
    rw [C.isFiniteExpectedLength_def] at hfin; rwa [← hlint_joint]
  have hae_sum_lt := ae_lt_top hm_sum_ω hfin_sum
  have hae_all : ∀ᵐ ω₀ ∂C.μ₀, ∀ m : Fin n, Eω m ω₀ ≠ ⊤ := by
    filter_upwards [hae_sum_lt] with ω₀ hlt m htop
    have hsum_top : (∑ i : Fin n, Eω i ω₀) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), htop, top_add]
    rw [hsum_top, ENNReal.mul_top hinv_ne0] at hlt; exact lt_irrefl ⊤ hlt
  have hae_len_eq : (fun ω₀ : C.Ω₀ ↦
        bscDetExpectedLength p (C.scheme ω₀) (uniformBscPrior n)) =ᵐ[C.μ₀]
      fun ω₀ ↦ ((n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Eω m ω₀).toReal := by
    filter_upwards [hae_all] with ω₀ hall
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun m _ ↦ hall m, bscDetExpectedLength, Finset.mul_sum]; rfl
  have hm_err (m : Fin n) : Measurable (fun q : C.Ω₀ × (ℕ → Bool) ↦ Set.indicator
      {q' : C.Ω₀ × (ℕ → Bool) | (C.scheme q'.1).estimate m q'.2 ≠ m}
      (1 : (C.Ω₀ × (ℕ → Bool)) → ℝ≥0∞) q) :=
    measurable_const.indicator ((C.measurable_estimate_pair m) (measurableSet_singleton m).compl)
  have hfiber (m : Fin n) (ω₀ : C.Ω₀) : Pω m ω₀ = ∫⁻ z, Set.indicator
      {q' : C.Ω₀ × (ℕ → Bool) | (C.scheme q'.1).estimate m q'.2 ≠ m}
      1 (ω₀, z) ∂(bscNoiseMeasure p) := by
    have hms : MeasurableSet {z : ℕ → Bool | (C.scheme ω₀).estimate m z ≠ m} :=
      ((C.scheme ω₀).measurable_estimate m) (measurableSet_singleton m).compl
    dsimp only [Pω]; rw [← lintegral_indicator_one hms]
    exact lintegral_congr fun z ↦ by by_cases h : (C.scheme ω₀).estimate m z ≠ m <;> simp [h]
  have hm_meas_m (m : Fin n) : Measurable (Pω m) := by
    rw [show Pω m = fun ω₀ ↦ ∫⁻ z, Set.indicator
        {q' : C.Ω₀ × (ℕ → Bool) | (C.scheme q'.1).estimate m q'.2 ≠ m}
        1 (ω₀, z) ∂(bscNoiseMeasure p) from funext (hfiber m)]
    exact (hm_err m).lintegral_prod_right'
  have hm_det_err : Measurable (fun ω₀ ↦ bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n)) :=
    Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (hm_meas_m m).ennreal_toReal
  have herr_joint : C.jointMeasure p {x | C.estimate x ≠ x.1} =
      ∫⁻ ω₀, ((n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Pω m ω₀) ∂C.μ₀ := by
    let indErr : (Fin n × C.Ω₀ × (ℕ → Bool)) → ℝ≥0∞ := Set.indicator {x | C.estimate x ≠ x.1} 1
    rw [← lintegral_indicator_one C.measurableSet_error, C.jointMeasure_def]
    change ∫⁻ x, indErr x ∂((PMF.uniformFintype (Fin n)).toMeasure.prod _) = _
    rw [lintegral_prod (f := indErr)
      (measurable_const.indicator C.measurableSet_error).aemeasurable, hunif]
    have hprod_m (m : Fin n) :
        ∫⁻ q, indErr (m, q) ∂(C.μ₀.prod (bscNoiseMeasure p)) = ∫⁻ ω₀, Pω m ω₀ ∂C.μ₀ := by
      have hcongr_m (q : C.Ω₀ × (ℕ → Bool)) : indErr (m, q) = Set.indicator
          {q' : C.Ω₀ × (ℕ → Bool) | (C.scheme q'.1).estimate m q'.2 ≠ m} 1 q := by
        by_cases h : (C.scheme q.1).estimate m q.2 ≠ m <;> simp [indErr, C.estimate_def, h]
      rw [lintegral_congr hcongr_m, lintegral_prod _ (hm_err m).aemeasurable]
      exact lintegral_congr fun ω₀ ↦ (hfiber m ω₀).symm
    simp_rw [hprod_m, ← MeasureTheory.lintegral_finsetSum Finset.univ fun m _ ↦ hm_meas_m m,
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun m _ ↦ hm_meas_m m)]
  have hm_err_enn : Measurable (fun ω₀ : C.Ω₀ ↦ (n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Pω m ω₀) :=
    measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ hm_meas_m m)
  refine ⟨hae_all,
    (integrable_toReal_of_lintegral_ne_top hm_sum_ω.aemeasurable hfin_sum).congr hae_len_eq.symm,
    Integrable.of_bound hm_det_err.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω₀ ↦ ?_),
    by rw [integral_congr_ae hae_len_eq, integral_toReal hm_sum_ω.aemeasurable hae_sum_lt,
      ← hlint_joint, C.expectedLength_def], ?_⟩
  · have hnn := bscDetErrorProb_nonneg p (C.scheme ω₀) (isBscSimplex_uniformBscPrior n)
    have hle1 := bscDetErrorProb_le_one p (C.scheme ω₀) (isBscSimplex_uniformBscPrior n)
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn]
  · have heq_toReal (ω₀ : C.Ω₀) : bscDetErrorProb p (C.scheme ω₀) (uniformBscPrior n) =
        ((n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Pω m ω₀).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum fun m _ ↦ measure_ne_top _ _, bscDetErrorProb, Finset.mul_sum]; rfl
    have hlt_err : ∀ᵐ ω₀ ∂C.μ₀, ((n : ℝ≥0∞)⁻¹ * ∑ m : Fin n, Pω m ω₀) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.mul_lt_top hinv_ne_top.lt_top
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _)
    rw [C.errorProb_def, measureReal_def, herr_joint,
      ← integral_toReal hm_err_enn.aemeasurable hlt_err]
    exact integral_congr_ae (Filter.Eventually.of_forall heq_toReal)

end BscFeedbackCode

end SimplexAndBayes

end InformationTheory
