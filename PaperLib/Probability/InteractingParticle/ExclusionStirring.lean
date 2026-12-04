module

public import PaperLib.Probability.InteractingParticle.ExclusionRingChains

/-!
# Graphical Stirring Bijections and Finite-Volume Stabilization

Constructs the deterministic graphical stirring bijections (`stirBwd`, `stirBwdStrict`, `stirFwd`,
`stirFwdStrict`) on `ExclusionClockSample S` from the local good-clock event `GoodClocksOn`, and
establishes their two-sided inverse and cocycle identities, shift-truncation compatibility,
measurability, uniform finite-volume stabilization along monotone exhaustions `F n ↑ S`, and
right/left constancy with single-bond jump decomposition, under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.GoodClocksOn`: local good-clock event on `(0, T]`.
* `PaperLib.ProbabilityTheory.stirBwdStrictFuel`, `PaperLib.ProbabilityTheory.stirFwdStrictFuel`:
  bounded-fuel open-interval backward and forward stirring maps.
* `PaperLib.ProbabilityTheory.stirBwdStrict`, `PaperLib.ProbabilityTheory.stirBwd`,
  `PaperLib.ProbabilityTheory.stirFwdStrict`, `PaperLib.ProbabilityTheory.stirFwd`: full graphical
  stirring bijections on `S`.

## Main results

* `PaperLib.ProbabilityTheory.bijective_stirBwd`, `PaperLib.ProbabilityTheory.stirBwd_cocycle`:
  bijectivity and cocycle identities for backward stirring.
* `PaperLib.ProbabilityTheory.ae_stirBwd_add`: almost-sure past-future clock factorization.
* `PaperLib.ProbabilityTheory.measurable_stirBwd`: measurability of backward stirring on countable
  site spaces.
* `PaperLib.ProbabilityTheory.exists_stabilize_stirBwd_truncRate`: uniform finite-volume
  stabilization on `[0, T]` along any monotone exhaustion `F n ↑ S`.
* `PaperLib.ProbabilityTheory.stirBwd_eventually_nhdsGT`,
  `PaperLib.ProbabilityTheory.stirBwd_eventually_nhdsLT`,
  `PaperLib.ProbabilityTheory.stirBwd_jump_eq_or_swap`: right-constancy, left-constancy, and
  single-bond jump decomposition.

## References

* T. E. Harris, *Additive set-valued Markov processes and graphical methods*, Ann. Probab. 6
  (1978), no. 3, 355–378. DOI: `10.1214/aop/1176995523`.
* T. M. Liggett, *Interacting Particle Systems*, Grundlehren der mathematischen Wissenschaften 276,
  Springer-Verlag, New York, 1985, Chapters I and VIII. ISBN: `978-0-387-96069-2`.
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace PaperLib.ProbabilityTheory
variable {S : Type*}

private lemma dite_pos' {α : Sort*} {P : Prop} {d : Decidable P} (h : P) (f : P → α)
    (g : ¬ P → α) : @dite α P d f g = f h := by
  cases d with | isTrue _ => rfl | isFalse h' => exact absurd h h'

private lemma dite_neg' {α : Sort*} {P : Prop} {d : Decidable P} (h : ¬ P) (f : P → α)
    (g : ¬ P → α) : @dite α P d f g = g h := by
  cases d with | isTrue h' => exact absurd h' h | isFalse _ => rfl

/-! ### Part 1: Local Good-Clock Event on `(0, T]` -/
section LocalGoodClocks

/-- Local good-clock predicate on `(0, T]`: distinct bonds never ring simultaneously in `(0, T]`,
each site sees finitely many incident rings in `(0, T]`, and forward/backward chains terminate. -/
def GoodClocksOn (c : S → S → ℝ) (T : ℝ) (ω : ExclusionClockSample S) : Prop :=
  (∀ p₁ p₂ τ, 0 < τ → τ ≤ T → HasExclusionRing c p₁ τ ω → HasExclusionRing c p₂ τ ω → p₁ = p₂) ∧
  (∀ x : S, {q : (S × S) × ℝ |
    IsIncidentTo q.1 x ∧ 0 < q.2 ∧ q.2 ≤ T ∧ HasExclusionRing c q.1 q.2 ω}.Finite) ∧
  (∀ x : S, (∃ K : ℕ, ¬ HasFwdRingChain c 0 T K x ω) ∧
    (∃ K : ℕ, ¬ HasBwdRingChain c 0 T K x ω))

/-- Definitional expansion of `GoodClocksOn`. -/
theorem goodClocksOn_def (c : S → S → ℝ) (T : ℝ) (ω : ExclusionClockSample S) :
    GoodClocksOn c T ω =
      ((∀ p₁ p₂ τ, 0 < τ → τ ≤ T → HasExclusionRing c p₁ τ ω →
          HasExclusionRing c p₂ τ ω → p₁ = p₂) ∧
       (∀ x : S, {q : (S × S) × ℝ |
          IsIncidentTo q.1 x ∧ 0 < q.2 ∧ q.2 ≤ T ∧ HasExclusionRing c q.1 q.2 ω}.Finite) ∧
       (∀ x : S, (∃ K : ℕ, ¬ HasFwdRingChain c 0 T K x ω) ∧
          (∃ K : ℕ, ¬ HasBwdRingChain c 0 T K x ω))) := by rfl

private lemma goodClocksOn_of_shift_imp {c₁ c₂ : S → S → ℝ} {δ T₁ T₂ : ℝ}
    {ω₁ ω₂ : ExclusionClockSample S} (hδ : 0 ≤ δ) (hT : δ + T₁ ≤ T₂)
    (himp : ∀ p τ, 0 < τ → τ ≤ T₁ → HasExclusionRing c₁ p τ ω₁ →
      HasExclusionRing c₂ p (δ + τ) ω₂) (hω₂ : GoodClocksOn c₂ T₂ ω₂) :
    GoodClocksOn c₁ T₁ ω₁ := by
  refine ⟨fun p₁ p₂ τ h0 hτ h1 h2 ↦
      hω₂.1 p₁ p₂ (δ + τ) (by linarith) (by linarith) (himp _ _ h0 hτ h1) (himp _ _ h0 hτ h2),
    fun x ↦ ((hω₂.2.1 x).image fun q : (S × S) × ℝ ↦ (q.1, q.2 - δ)).subset
      fun ⟨p, τ⟩ ⟨hi, h0, hτ, hr⟩ ↦ ⟨(p, δ + τ),
        ⟨hi, by dsimp; linarith, by dsimp; linarith, himp p τ h0 hτ hr⟩,
        Prod.ext rfl (add_sub_cancel_left _ _)⟩, fun x ↦ ?_⟩
  obtain ⟨⟨Kf, hKf⟩, ⟨Kb, hKb⟩⟩ := hω₂.2.2 x
  refine ⟨⟨Kf, fun h ↦ hKf ?_⟩, ⟨Kb, fun h ↦ hKb ?_⟩⟩
  · rw [hasFwdRingChain_def] at h ⊢; obtain ⟨v, p, τ, hv, hst, hbd, hr⟩ := h
    exact ⟨v, p, fun j ↦ δ + τ j, hv, fun i j hij ↦ by linarith [hst hij],
      fun j ↦ ⟨by dsimp; linarith [(hbd j).1], by dsimp; linarith [(hbd j).2]⟩,
      fun j ↦ ⟨himp _ _ (hbd j).1 (hbd j).2 (hr j).1, (hr j).2⟩⟩
  · rw [hasBwdRingChain_def] at h ⊢; obtain ⟨v, p, τ, hv, hst, hbd, hr⟩ := h
    exact ⟨v, p, fun j ↦ δ + τ j, hv, fun i j hij ↦ by linarith [hst hij],
      fun j ↦ ⟨by dsimp; linarith [(hbd j).1], by dsimp; linarith [(hbd j).2]⟩,
      fun j ↦ ⟨himp _ _ (hbd j).1 (hbd j).2 (hr j).1, (hr j).2⟩⟩

/-- `GoodClocksOn` is antitone in the horizon `T`. -/
theorem GoodClocksOn.mono {c : S → S → ℝ} {T₁ T₂ : ℝ} {ω : ExclusionClockSample S}
    (hle : T₁ ≤ T₂) (hω : GoodClocksOn c T₂ ω) : GoodClocksOn c T₁ ω :=
  goodClocksOn_of_shift_imp le_rfl (by linarith) (fun _ _ _ _ h ↦ by simpa using h) hω

/-- Every global good clock realization belongs to `GoodClocksOn c T` for every `T : ℝ`. -/
theorem goodClocksOn_of_mem_exclusionGoodClocks {c : S → S → ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) (T : ℝ) : GoodClocksOn c T ω := by
  rw [exclusionGoodClocks_def] at hω
  set m : ℕ := Nat.ceil (max T 0)
  have hTm : T ≤ (m : ℝ) := (le_max_left T 0).trans (Nat.le_ceil _)
  refine ⟨fun p₁ p₂ τ _ _ h1 h2 ↦ ?_, fun x ↦ ((hω.2.2.1 x m).image fun a : (S × S) × ℕ ↦
      (a.1, exclusionArrival c a.1 a.2 ω)).subset fun ⟨p, τ⟩ ⟨hi, _, hτ, hr⟩ ↦ ?_, fun x ↦ ?_⟩
  · rcases (hasExclusionRing_iff _ _ _ _).mp h1 with ⟨hc1, n₁, hn₁⟩
    rcases (hasExclusionRing_iff _ _ _ _).mp h2 with ⟨hc2, n₂, hn₂⟩
    exact (hω.2.1 p₁ p₂ n₁ n₂ hc1 hc2 (hn₁.trans hn₂.symm)).1
  · rcases (hasExclusionRing_iff _ _ _ _).mp hr with ⟨hc, n, hn⟩
    exact ⟨(p, n), ⟨(isIncidentTo_iff p x).mp hi, hc, hn.le.trans (hτ.trans hTm)⟩, Prod.ext rfl hn⟩
  · obtain ⟨⟨Kf, hKf⟩, ⟨Kb, hKb⟩⟩ := hω.2.2.2 x m
    refine ⟨⟨Kf, fun h ↦ hKf ?_⟩, ⟨Kb, fun h ↦ hKb ?_⟩⟩
    · rw [hasFwdRingChain_def] at h ⊢; obtain ⟨v, p, τ, hv, hst, hbd, hr⟩ := h
      exact ⟨v, p, τ, hv, hst, fun j ↦ ⟨(hbd j).1, (hbd j).2.trans hTm⟩, hr⟩
    · rw [hasBwdRingChain_def] at h ⊢; obtain ⟨v, p, τ, hv, hst, hbd, hr⟩ := h
      exact ⟨v, p, τ, hv, hst, fun j ↦ ⟨(hbd j).1, (hbd j).2.trans hTm⟩, hr⟩

private lemma hasExclusionRing_of_truncRate {c : S → S → ℝ} {F : Finset S} {p : S × S} {τ : ℝ}
    {ω : ExclusionClockSample S} (h : HasExclusionRing (truncRate c F) p τ ω) :
    HasExclusionRing c p τ ω ∧ p.1 ∈ F ∧ p.2 ∈ F := by
  classical
  rcases (hasExclusionRing_iff _ _ _ _).mp h with ⟨hpos, n, hn⟩
  have hm : p.1 ∈ F ∧ p.2 ∈ F := by by_contra hnm; simp [truncRate_def, hnm] at hpos
  have heq : truncRate c F p.1 p.2 = c p.1 p.2 := by simp [truncRate_def, hm]
  exact ⟨(hasExclusionRing_iff _ _ _ _).mpr
    ⟨heq ▸ hpos, n, by simpa [exclusionArrival_def, heq] using hn⟩, hm.1, hm.2⟩

private lemma hasExclusionRing_truncRate_of_mem {c : S → S → ℝ} {F : Finset S} {p : S × S} {τ : ℝ}
    {ω : ExclusionClockSample S} (h1 : p.1 ∈ F) (h2 : p.2 ∈ F) (h : HasExclusionRing c p τ ω) :
    HasExclusionRing (truncRate c F) p τ ω := by
  classical
  rcases (hasExclusionRing_iff _ _ _ _).mp h with ⟨hpos, n, hn⟩
  have heq : truncRate c F p.1 p.2 = c p.1 p.2 := by simp [truncRate_def, h1, h2]
  exact (hasExclusionRing_iff _ _ _ _).mpr
    ⟨heq.symm ▸ hpos, n, by simpa [exclusionArrival_def, heq] using hn⟩

/-- Finite-volume rate truncation preserves `GoodClocksOn`. -/
theorem goodClocksOn_truncRate {c : S → S → ℝ} {T : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (F : Finset S) : GoodClocksOn (truncRate c F) T ω :=
  goodClocksOn_of_shift_imp le_rfl (by linarith)
    (fun _ _ _ _ h ↦ by simpa using (hasExclusionRing_of_truncRate h).1) hω

/-- `GoodClocksOn c T` depends only on the ring events in `(0, T]`. -/
theorem goodClocksOn_congr {c₁ c₂ : S → S → ℝ} {T : ℝ} {ω₁ ω₂ : ExclusionClockSample S}
    (heq : ∀ p τ, 0 < τ → τ ≤ T → (HasExclusionRing c₁ p τ ω₁ ↔ HasExclusionRing c₂ p τ ω₂))
    (hω : GoodClocksOn c₁ T ω₁) : GoodClocksOn c₂ T ω₂ :=
  goodClocksOn_of_shift_imp le_rfl (by linarith)
    (fun p τ h0 hτ h ↦ by simpa using (heq p τ h0 hτ).mpr h) hω

/-- Past truncation of a global good clock configuration is locally good on `(0, s]`. -/
theorem goodClocksOn_exclusionTruncClock {c : S → S → ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) (s : ℝ≥0) :
    GoodClocksOn c (s : ℝ) (exclusionTruncClock c s ω) := by
  have hω' := hω; rw [exclusionGoodClocks_def] at hω'
  exact goodClocksOn_congr (fun p _ _ hτ ↦
    (hasExclusionRing_exclusionTruncClock_iff (hω'.1 p).2 hτ).symm)
    (goodClocksOn_of_mem_exclusionGoodClocks hω (s : ℝ))

private lemma hasExclusionRing_shift_iff_of_noRingAt {c : S → S → ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) {s : ℝ≥0} (hno : ∀ p : S × S, ¬ HasExclusionRing c p (s : ℝ) ω)
    (p : S × S) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasExclusionRing c p τ (exclusionShiftClock c s ω) ↔ HasExclusionRing c p ((s : ℝ) + τ) ω := by
  rw [exclusionGoodClocks_def] at hω
  by_cases hcp : 0 < c p.1 p.2
  · exact hasExclusionRing_exclusionShiftClock_iff (hω.1 p).2
      (fun n hn ↦ hno p ((hasExclusionRing_iff _ _ _ _).mpr ⟨hcp, n, hn⟩)) hτ
  · simp [hasExclusionRing_iff, hcp]

/-- Time shift of a global good clock configuration (with no ring at `s`) is locally good on
`(0, h]`. -/
theorem goodClocksOn_exclusionShiftClock {c : S → S → ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) {s : ℝ≥0} (hno : ∀ p : S × S, ¬ HasExclusionRing c p (s : ℝ) ω)
    (h : ℝ) : GoodClocksOn c h (exclusionShiftClock c s ω) :=
  goodClocksOn_of_shift_imp (NNReal.coe_nonneg s) le_rfl
    (fun p _ h0 _ hr ↦ (hasExclusionRing_shift_iff_of_noRingAt hω hno p h0.le).mp hr)
    (goodClocksOn_of_mem_exclusionGoodClocks hω ((s : ℝ) + h))

/-- Measurability of `{ω | GoodClocksOn c T ω}` on countable site spaces. -/
theorem measurableSet_goodClocksOn [Countable S] (c : S → S → ℝ) (T : ℝ) :
    MeasurableSet {ω : ExclusionClockSample S | GoodClocksOn c T ω} := by
  have h1 : MeasurableSet {ω : ExclusionClockSample S |
      ∀ p₁ p₂ τ, 0 < τ → τ ≤ T → HasExclusionRing c p₁ τ ω →
        HasExclusionRing c p₂ τ ω → p₁ = p₂} := by
    rw [show {ω : ExclusionClockSample S | _} = ⋂ p₁, ⋂ p₂, ⋂ n₁, ⋂ n₂,
        ⋂ _ : p₁ ≠ p₂ ∧ 0 < c p₁.1 p₁.2 ∧ 0 < c p₂.1 p₂.2,
          (({ω | 0 < exclusionArrival c p₁ n₁ ω} ∩ {ω | exclusionArrival c p₁ n₁ ω ≤ T})ᶜ ∪
            {ω | exclusionArrival c p₁ n₁ ω ≠ exclusionArrival c p₂ n₂ ω}) by
      ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
        Set.mem_inter_iff, not_and, hasExclusionRing_iff]
      refine ⟨fun h p₁ p₂ n₁ n₂ ⟨hne, hc1, hc2⟩ ↦ by
        by_cases hbd : 0 < exclusionArrival c p₁ n₁ ω ∧ exclusionArrival c p₁ n₁ ω ≤ T
        · exact Or.inr fun heq ↦ hne (h p₁ p₂ _ hbd.1 hbd.2 ⟨hc1, n₁, rfl⟩ ⟨hc2, n₂, heq.symm⟩)
        · exact Or.inl fun h0 hle ↦ hbd ⟨h0, hle⟩,
        fun h p₁ p₂ τ h0 hτ ⟨hc1, n₁, hn₁⟩ ⟨hc2, n₂, hn₂⟩ ↦ by
          by_contra hne; rcases h p₁ p₂ n₁ n₂ ⟨hne, hc1, hc2⟩ with hbad | hne_arr
          · exact hbad (hn₁.symm ▸ h0) (hn₁.symm ▸ hτ)
          · exact hne_arr (hn₁.trans hn₂.symm)⟩]
    exact MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun p₂ ↦
      MeasurableSet.iInter fun n₁ ↦ MeasurableSet.iInter fun n₂ ↦ MeasurableSet.iInter fun _ ↦
        (((measurableSet_lt measurable_const (measurable_exclusionArrival c p₁ n₁)).inter
          (measurableSet_le (measurable_exclusionArrival c p₁ n₁) measurable_const)).compl).union
          (measurableSet_eq_fun (measurable_exclusionArrival c p₁ n₁)
            (measurable_exclusionArrival c p₂ n₂)).compl
  have h2 : MeasurableSet {ω : ExclusionClockSample S | ∀ x : S, {q : (S × S) × ℝ |
      IsIncidentTo q.1 x ∧ 0 < q.2 ∧ q.2 ≤ T ∧ HasExclusionRing c q.1 q.2 ω}.Finite} := by
    rw [show {ω : ExclusionClockSample S | _} = ⋂ x : S, ⋃ F : Finset ((S × S) × ℕ),
        ⋂ p : S × S, ⋂ n : ℕ, ⋂ _ : IsIncidentTo p x ∧ 0 < c p.1 p.2,
          (({ω | 0 < exclusionArrival c p n ω} ∩ {ω | exclusionArrival c p n ω ≤ T})ᶜ ∪
            ⋃ a ∈ F, ({ω | a.1 = p} ∩
              {ω | exclusionArrival c a.1 a.2 ω = exclusionArrival c p n ω})) by
      ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_iUnion, Set.mem_union,
        Set.mem_compl_iff, Set.mem_inter_iff, not_and]
      refine forall_congr' fun x ↦ ⟨fun hfin ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
      · classical
        let g (q : (S × S) × ℝ) : (S × S) × ℕ :=
          (q.1, if h : ∃ n, exclusionArrival c q.1 n ω = q.2 then Classical.choose h else 0)
        refine ⟨hfin.toFinset.image g, fun p n ⟨hi, hc⟩ ↦ ?_⟩
        by_cases hbd : 0 < exclusionArrival c p n ω ∧ exclusionArrival c p n ω ≤ T
        · refine Or.inr ⟨g (p, exclusionArrival c p n ω), Finset.mem_image_of_mem g
            (hfin.mem_toFinset.mpr ⟨hi, hbd.1, hbd.2, (hasExclusionRing_iff _ _ _ _).mpr
              ⟨hc, n, rfl⟩⟩), rfl, ?_⟩
          have hex : ∃ m, exclusionArrival c p m ω = exclusionArrival c p n ω := ⟨n, rfl⟩
          simpa [g, hex] using Classical.choose_spec hex
        · exact Or.inl fun h0 hle ↦ hbd ⟨h0, hle⟩
      · refine (F.finite_toSet.image fun a : (S × S) × ℕ ↦
          (a.1, exclusionArrival c a.1 a.2 ω)).subset fun ⟨p, τ⟩ ⟨hi, h0, hτ, hr⟩ ↦ ?_
        rcases (hasExclusionRing_iff _ _ _ _).mp hr with ⟨hc, n, hn⟩
        rcases hF p n ⟨hi, hc⟩ with hbad | ⟨a, haF, hap, harr⟩
        · exact False.elim (hbad (hn.symm ▸ h0) (hn.symm ▸ hτ))
        · exact ⟨a, haF, Prod.ext hap (harr.trans hn)⟩]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iUnion fun F ↦
      MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        (((measurableSet_lt measurable_const (measurable_exclusionArrival c p n)).inter
          (measurableSet_le (measurable_exclusionArrival c p n) measurable_const)).compl).union
          (Finset.measurableSet_biUnion F fun a _ ↦ (MeasurableSet.const _).inter
            (measurableSet_eq_fun (measurable_exclusionArrival c a.1 a.2)
              (measurable_exclusionArrival c p n)))
  have h3 : MeasurableSet {ω : ExclusionClockSample S | ∀ x : S,
      (∃ K : ℕ, ¬ HasFwdRingChain c 0 T K x ω) ∧ (∃ K : ℕ, ¬ HasBwdRingChain c 0 T K x ω)} := by
    rw [show {ω : ExclusionClockSample S | _} = ⋂ x : S,
        ((⋃ K, {ω | HasFwdRingChain c 0 T K x ω}ᶜ) ∩
         (⋃ K, {ω | HasBwdRingChain c 0 T K x ω}ᶜ)) by ext; simp]
    exact MeasurableSet.iInter fun x ↦
      (MeasurableSet.iUnion fun K ↦ (measurableSet_hasFwdRingChain c 0 T K x).compl).inter
        (MeasurableSet.iUnion fun K ↦ (measurableSet_hasBwdRingChain c 0 T K x).compl)
  simpa only [goodClocksOn_def, Set.ofPred_and] using h1.inter (h2.inter h3)
end LocalGoodClocks

/-! ### Part 2: Bounded-Fuel and Full Graphical Stirring Bijections -/
section StirringBijection

private def otherSite (p : S × S) (x : S) : S := @bondOtherSite S (Classical.decEq S) p x

private lemma otherSite_eq_swap (p : S × S) {x : S} (hx : IsIncidentTo p x) :
    otherSite p x = @Equiv.swap S (Classical.decEq S) p.1 p.2 x := by
  classical simp only [otherSite, bondOtherSite_def, isIncidentTo_iff] at hx ⊢
  rcases hx with rfl | rfl <;> [simp; (by_cases h : p.1 = p.2 <;> simp [h])]

private lemma isIncidentTo_otherSite {p : S × S} {x : S} (hx : IsIncidentTo p x) :
    IsIncidentTo p (otherSite p x) := by
  classical simp only [otherSite, bondOtherSite_def, isIncidentTo_iff] at hx ⊢
  rcases hx with rfl | rfl <;> [simp; (by_cases h : p.1 = p.2 <;> simp [h])]

private lemma otherSite_invol {p : S × S} {x : S} (hx : IsIncidentTo p x) :
    otherSite p (otherSite p x) = x := by
  classical rw [otherSite_eq_swap p (isIncidentTo_otherSite hx), otherSite_eq_swap p hx,
    Equiv.swap_apply_self]

private lemma incident_pair_otherSite {p : S × S} {x : S} (hx : IsIncidentTo p x) :
    (p.1 = x ∧ p.2 = otherSite p x) ∨ (p.1 = otherSite p x ∧ p.2 = x) := by
  classical simp only [otherSite, bondOtherSite_def, isIncidentTo_iff] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl, by simp⟩
  · by_cases h : p.1 = p.2
    · exact Or.inl ⟨h, by simp [h]⟩
    · exact Or.inr ⟨by simp [h], rfl⟩

private def incidentRingTimesOpen (c : S → S → ℝ) (a b : ℝ) (x : S)
    (ω : ExclusionClockSample S) : Set ℝ :=
  {τ : ℝ | a < τ ∧ τ < b ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p τ ω}

private lemma finite_incidentRingTimesOpen {c : S → S → ℝ} {T a b : ℝ} (x : S)
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (ha : 0 ≤ a) (hb : b ≤ T) :
    (incidentRingTimesOpen c a b x ω).Finite :=
  ((hω.2.1 x).image Prod.snd).subset fun τ ⟨h1, h2, p, hi, hr⟩ ↦
    ⟨(p, τ), ⟨hi, ha.trans_lt h1, h2.le.trans hb, hr⟩, rfl⟩

private lemma exists_max_open {c : S → S → ℝ} {T a b : ℝ} {x : S} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (ha : 0 ≤ a) (hb : b ≤ T)
    (hne : (incidentRingTimesOpen c a b x ω).Nonempty) :
    ∃ (τ : ℝ) (p : S × S), a < τ ∧ τ < b ∧ IsIncidentTo p x ∧ HasExclusionRing c p τ ω ∧
      ∀ σ ∈ incidentRingTimesOpen c a b x ω, σ ≤ τ := by
  have hfin := finite_incidentRingTimesOpen x hω ha hb
  set τ := hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)
  have hτ : τ ∈ incidentRingTimesOpen c a b x ω := hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  obtain ⟨p, hi, hr⟩ := hτ.2.2
  exact ⟨τ, p, hτ.1, hτ.2.1, hi, hr, fun σ hσ ↦ Finset.le_max' _ σ (hfin.mem_toFinset.mpr hσ)⟩

private lemma exists_min_open {c : S → S → ℝ} {T a b : ℝ} {x : S} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (ha : 0 ≤ a) (hb : b ≤ T)
    (hne : (incidentRingTimesOpen c a b x ω).Nonempty) :
    ∃ (τ : ℝ) (p : S × S), a < τ ∧ τ < b ∧ IsIncidentTo p x ∧ HasExclusionRing c p τ ω ∧
      ∀ σ ∈ incidentRingTimesOpen c a b x ω, τ ≤ σ := by
  have hfin := finite_incidentRingTimesOpen x hω ha hb
  set τ := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
  have hτ : τ ∈ incidentRingTimesOpen c a b x ω := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨p, hi, hr⟩ := hτ.2.2
  exact ⟨τ, p, hτ.1, hτ.2.1, hi, hr, fun σ hσ ↦ Finset.min'_le _ σ (hfin.mem_toFinset.mpr hσ)⟩

private def swapAt (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) : S :=
  @dite S (s < t ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p t ω)
    (Classical.propDecidable _) (fun h ↦ otherSite (Classical.choose h.2) x) (fun _ ↦ x)

private lemma swapAt_eq_of_ring {c : S → S → ℝ} {T s t : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {x : S} {p : S × S}
    (hi : IsIncidentTo p x) (hr : HasExclusionRing c p t ω) :
    swapAt c s t ω x = otherSite p x := by
  have hex : s < t ∧ ∃ q : S × S, IsIncidentTo q x ∧ HasExclusionRing c q t ω := ⟨hst, p, hi, hr⟩
  rw [swapAt, dite_pos' hex, hω.1 _ p t (hs.trans_lt hst) ht (Classical.choose_spec hex.2).2 hr]

private lemma swapAt_eq_self_of_no_ring {c : S → S → ℝ} {s t : ℝ} {ω : ExclusionClockSample S}
    {x : S} (h : ¬ (s < t ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p t ω)) :
    swapAt c s t ω x = x := by rw [swapAt, dite_neg' h]

private lemma swapAt_invol {c : S → S → ℝ} {T s t : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (hs : 0 ≤ s) (ht : t ≤ T) (x : S) :
    swapAt c s t ω (swapAt c s t ω x) = x := by
  by_cases h : s < t ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p t ω
  · rcases h with ⟨hst, p, hi, hr⟩
    rw [swapAt_eq_of_ring hω hs hst ht hi hr,
      swapAt_eq_of_ring hω hs hst ht (isIncidentTo_otherSite hi) hr, otherSite_invol hi]
  · rw [swapAt_eq_self_of_no_ring h, swapAt_eq_self_of_no_ring h]

private def HasBwdRingChainOpen (c : S → S → ℝ) (s u : ℝ) (k : ℕ) (x : S)
    (ω : ExclusionClockSample S) : Prop :=
  ∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
    v 0 = x ∧ StrictAnti τ ∧ (∀ j, s < τ j ∧ τ j < u) ∧ ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
      (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
       ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))

private def HasFwdRingChainOpen (c : S → S → ℝ) (u t : ℝ) (k : ℕ) (x : S)
    (ω : ExclusionClockSample S) : Prop :=
  ∃ (v : Fin (k + 1) → S) (p : Fin k → S × S) (τ : Fin k → ℝ),
    v 0 = x ∧ StrictMono τ ∧ (∀ j, u < τ j ∧ τ j < t) ∧ ∀ j, HasExclusionRing c (p j) (τ j) ω ∧
      (((p j).1 = v j.castSucc ∧ (p j).2 = v j.succ) ∨
       ((p j).1 = v j.succ ∧ (p j).2 = v j.castSucc))

private lemma not_hasBwdRingChainOpen_of_not {c : S → S → ℝ} {s u T : ℝ} {k : ℕ}
    {x : S} {ω : ExclusionClockSample S} (hs : 0 ≤ s) (hu : u ≤ T)
    (h : ¬ HasBwdRingChain c 0 T k x ω) : ¬ HasBwdRingChainOpen c s u k x ω :=
  fun ⟨v, p, τ, hv, hst, hbd, hr⟩ ↦ h ((hasBwdRingChain_def c 0 T k x ω).mpr
    ⟨v, p, τ, hv, hst, fun j ↦ ⟨hs.trans_lt (hbd j).1, (hbd j).2.le.trans hu⟩, hr⟩)

private lemma not_hasFwdRingChainOpen_of_not {c : S → S → ℝ} {u t T : ℝ} {k : ℕ}
    {x : S} {ω : ExclusionClockSample S} (hu : 0 ≤ u) (ht : t ≤ T)
    (h : ¬ HasFwdRingChain c 0 T k x ω) : ¬ HasFwdRingChainOpen c u t k x ω :=
  fun ⟨v, p, τ, hv, hst, hbd, hr⟩ ↦ h ((hasFwdRingChain_def c 0 T k x ω).mpr
    ⟨v, p, τ, hv, hst, fun j ↦ ⟨hu.trans_lt (hbd j).1, (hbd j).2.le.trans ht⟩, hr⟩)

private lemma hasBwdRingChainOpen_zero (c : S → S → ℝ) (s u : ℝ) (x : S)
    (ω : ExclusionClockSample S) : HasBwdRingChainOpen c s u 0 x ω :=
  ⟨fun _ ↦ x, Fin.elim0, Fin.elim0, rfl, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
    fun j ↦ Fin.elim0 j⟩

private lemma hasFwdRingChainOpen_zero (c : S → S → ℝ) (u t : ℝ) (x : S)
    (ω : ExclusionClockSample S) : HasFwdRingChainOpen c u t 0 x ω :=
  ⟨fun _ ↦ x, Fin.elim0, Fin.elim0, rfl, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
    fun j ↦ Fin.elim0 j⟩

private lemma hasBwdRingChainOpen_succ {c : S → S → ℝ} {s τ u : ℝ} {k : ℕ} {x : S} {p : S × S}
    {ω : ExclusionClockSample S} (hsτ : s < τ) (hτu : τ < u) (hi : IsIncidentTo p x)
    (hr : HasExclusionRing c p τ ω) (h : HasBwdRingChainOpen c s τ k (otherSite p x) ω) :
    HasBwdRingChainOpen c s u (k + 1) x ω := by
  rcases h with ⟨v, q, σ, hv, hanti, hbd, hring⟩
  refine ⟨Fin.cons x v, Fin.cons p q, Fin.cons τ σ, rfl, fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (lt_irrefl _ hij)
    · exact (hbd _).2
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact hanti (Fin.succ_lt_succ_iff.mp hij)
  · cases j using Fin.cases with
    | zero => exact ⟨hsτ, hτu⟩ | succ j => exact ⟨(hbd j).1, (hbd j).2.trans hτu⟩
  · cases j using Fin.cases with
    | zero => exact ⟨hr, by simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, hv] using
        incident_pair_otherSite hi⟩
    | succ j => simpa [Fin.castSucc_succ] using hring j

private lemma hasFwdRingChainOpen_succ {c : S → S → ℝ} {u τ t : ℝ} {k : ℕ} {x : S} {p : S × S}
    {ω : ExclusionClockSample S} (huτ : u < τ) (hτt : τ < t) (hi : IsIncidentTo p x)
    (hr : HasExclusionRing c p τ ω) (h : HasFwdRingChainOpen c τ t k (otherSite p x) ω) :
    HasFwdRingChainOpen c u t (k + 1) x ω := by
  rcases h with ⟨v, q, σ, hv, hmono, hbd, hring⟩
  refine ⟨Fin.cons x v, Fin.cons p q, Fin.cons τ σ, rfl, fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (lt_irrefl _ hij)
    · exact (hbd _).1
    · exact False.elim (Nat.not_lt_zero _ hij)
    · exact hmono (Fin.succ_lt_succ_iff.mp hij)
  · cases j using Fin.cases with
    | zero => exact ⟨huτ, hτt⟩ | succ j => exact ⟨huτ.trans (hbd j).1, (hbd j).2⟩
  · cases j using Fin.cases with
    | zero => exact ⟨hr, by simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, hv] using
        incident_pair_otherSite hi⟩
    | succ j => simpa [Fin.castSucc_succ] using hring j

/-- Bounded-fuel backward stirring tracing `x` from `u` down to `s` along rings in `(s, u)`. -/
def stirBwdStrictFuel (c : S → S → ℝ) (s : ℝ) (ω : ExclusionClockSample S) : ℕ → S → ℝ → S
  | 0, x, _ => x
  | k + 1, x, u =>
    @dite S (∃ _ : (incidentRingTimesOpen c s u x ω).Finite,
        (incidentRingTimesOpen c s u x ω).Nonempty) (Classical.propDecidable _)
      (fun h ↦
        let τ := h.1.toFinset.max' (h.1.toFinset_nonempty.mpr h.2)
        have hτ : τ ∈ incidentRingTimesOpen c s u x ω := h.1.mem_toFinset.mp (Finset.max'_mem _ _)
        stirBwdStrictFuel c s ω k (otherSite (Classical.choose hτ.2.2) x) τ) (fun _ ↦ x)

/-- Bounded-fuel forward stirring tracing `x` from `u` up to `t` along rings in `(u, t)`. -/
def stirFwdStrictFuel (c : S → S → ℝ) (t : ℝ) (ω : ExclusionClockSample S) : ℕ → S → ℝ → S
  | 0, x, _ => x
  | k + 1, x, u =>
    @dite S (∃ _ : (incidentRingTimesOpen c u t x ω).Finite,
        (incidentRingTimesOpen c u t x ω).Nonempty) (Classical.propDecidable _)
      (fun h ↦
        let τ := h.1.toFinset.min' (h.1.toFinset_nonempty.mpr h.2)
        have hτ : τ ∈ incidentRingTimesOpen c u t x ω := h.1.mem_toFinset.mp (Finset.min'_mem _ _)
        stirFwdStrictFuel c t ω k (otherSite (Classical.choose hτ.2.2) x) τ) (fun _ ↦ x)

private lemma stirBwdStrictFuel_succ_of_empty {c : S → S → ℝ} {s u : ℝ} {ω : ExclusionClockSample S}
    (k : ℕ) (x : S) (hempty : incidentRingTimesOpen c s u x ω = ∅) :
    stirBwdStrictFuel c s ω (k + 1) x u = x := by
  rw [stirBwdStrictFuel, dite_neg' fun ⟨_, hne⟩ ↦ (hempty ▸ hne).ne_empty rfl]

private lemma stirFwdStrictFuel_succ_of_empty {c : S → S → ℝ} {u t : ℝ} {ω : ExclusionClockSample S}
    (k : ℕ) (x : S) (hempty : incidentRingTimesOpen c u t x ω = ∅) :
    stirFwdStrictFuel c t ω (k + 1) x u = x := by
  rw [stirFwdStrictFuel, dite_neg' fun ⟨_, hne⟩ ↦ (hempty ▸ hne).ne_empty rfl]

private lemma stirBwdStrictFuel_succ_of_max {c : S → S → ℝ} {T s u τ : ℝ}
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (hs : 0 ≤ s) (hu : u ≤ T)
    (k : ℕ) {x : S} {p : S × S} (hτs : s < τ) (hτu : τ < u) (hi : IsIncidentTo p x)
    (hr : HasExclusionRing c p τ ω) (hmax : ∀ σ ∈ incidentRingTimesOpen c s u x ω, σ ≤ τ) :
    stirBwdStrictFuel c s ω (k + 1) x u = stirBwdStrictFuel c s ω k (otherSite p x) τ := by
  have hmem : τ ∈ incidentRingTimesOpen c s u x ω := ⟨hτs, hτu, p, hi, hr⟩
  have hex : ∃ _ : (incidentRingTimesOpen c s u x ω).Finite,
      (incidentRingTimesOpen c s u x ω).Nonempty :=
        ⟨finite_incidentRingTimesOpen x hω hs hu, τ, hmem⟩
  rw [stirBwdStrictFuel, dite_pos' hex]; dsimp only
  have hτ'_mem : hex.1.toFinset.max' (hex.1.toFinset_nonempty.mpr hex.2) ∈
      incidentRingTimesOpen c s u x ω := hex.1.mem_toFinset.mp (Finset.max'_mem _ _)
  have hτ'_eq : hex.1.toFinset.max' (hex.1.toFinset_nonempty.mpr hex.2) = τ :=
    le_antisymm (hmax _ hτ'_mem) (Finset.le_max' _ τ (hex.1.mem_toFinset.mpr hmem))
  have hp_eq : Classical.choose hτ'_mem.2.2 = p :=
    hω.1 _ p τ (hs.trans_lt hτs) (hτu.le.trans hu)
      (hτ'_eq ▸ (Classical.choose_spec hτ'_mem.2.2).2) hr
  rw [hp_eq, hτ'_eq]

private lemma stirFwdStrictFuel_succ_of_min {c : S → S → ℝ} {T u t τ : ℝ}
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (hu : 0 ≤ u) (ht : t ≤ T)
    (k : ℕ) {x : S} {p : S × S} (hτu : u < τ) (hτt : τ < t) (hi : IsIncidentTo p x)
    (hr : HasExclusionRing c p τ ω) (hmin : ∀ σ ∈ incidentRingTimesOpen c u t x ω, τ ≤ σ) :
    stirFwdStrictFuel c t ω (k + 1) x u = stirFwdStrictFuel c t ω k (otherSite p x) τ := by
  have hmem : τ ∈ incidentRingTimesOpen c u t x ω := ⟨hτu, hτt, p, hi, hr⟩
  have hex : ∃ _ : (incidentRingTimesOpen c u t x ω).Finite,
      (incidentRingTimesOpen c u t x ω).Nonempty :=
        ⟨finite_incidentRingTimesOpen x hω hu ht, τ, hmem⟩
  rw [stirFwdStrictFuel, dite_pos' hex]; dsimp only
  have hτ'_mem : hex.1.toFinset.min' (hex.1.toFinset_nonempty.mpr hex.2) ∈
      incidentRingTimesOpen c u t x ω := hex.1.mem_toFinset.mp (Finset.min'_mem _ _)
  have hτ'_eq : hex.1.toFinset.min' (hex.1.toFinset_nonempty.mpr hex.2) = τ :=
    le_antisymm (Finset.min'_le _ τ (hex.1.mem_toFinset.mpr hmem)) (hmin _ hτ'_mem)
  have hp_eq : Classical.choose hτ'_mem.2.2 = p :=
    hω.1 _ p τ (hu.trans_lt hτu) (hτt.le.trans ht)
      (hτ'_eq ▸ (Classical.choose_spec hτ'_mem.2.2).2) hr
  rw [hp_eq, hτ'_eq]

private lemma stirBwdStrictFuel_eq_of_ge {c : S → S → ℝ} {T s : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (hs : 0 ≤ s) :
    ∀ {K k : ℕ} {x : S} {u : ℝ}, u ≤ T → K ≤ k → ¬ HasBwdRingChainOpen c s u K x ω →
      stirBwdStrictFuel c s ω k x u = stirBwdStrictFuel c s ω K x u
  | 0, _, x, u, _, _, hno => False.elim (hno (hasBwdRingChainOpen_zero c s u x ω))
  | K + 1, k, x, u, hu, hle, hno => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hne : (incidentRingTimesOpen c s u x ω).Nonempty
    · obtain ⟨τ, p, h1, h2, hi, hr, hmax⟩ := exists_max_open hω hs hu hne
      rw [stirBwdStrictFuel_succ_of_max hω hs hu k' h1 h2 hi hr hmax,
        stirBwdStrictFuel_succ_of_max hω hs hu K h1 h2 hi hr hmax]
      exact stirBwdStrictFuel_eq_of_ge hω hs (h2.le.trans hu) (by omega) fun hsub ↦
        hno (hasBwdRingChainOpen_succ h1 h2 hi hr hsub)
    · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirBwdStrictFuel_succ_of_empty k' x hemp, stirBwdStrictFuel_succ_of_empty K x hemp]

private lemma stirFwdStrictFuel_eq_of_ge {c : S → S → ℝ} {T t : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (ht : t ≤ T) :
    ∀ {K k : ℕ} {x : S} {u : ℝ}, 0 ≤ u → K ≤ k → ¬ HasFwdRingChainOpen c u t K x ω →
      stirFwdStrictFuel c t ω k x u = stirFwdStrictFuel c t ω K x u
  | 0, _, x, u, _, _, hno => False.elim (hno (hasFwdRingChainOpen_zero c u t x ω))
  | K + 1, k, x, u, hu, hle, hno => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hne : (incidentRingTimesOpen c u t x ω).Nonempty
    · obtain ⟨τ, p, h1, h2, hi, hr, hmin⟩ := exists_min_open hω hu ht hne
      rw [stirFwdStrictFuel_succ_of_min hω hu ht k' h1 h2 hi hr hmin,
        stirFwdStrictFuel_succ_of_min hω hu ht K h1 h2 hi hr hmin]
      exact stirFwdStrictFuel_eq_of_ge hω ht (hu.trans h1.le) (by omega) fun hsub ↦
        hno (hasFwdRingChainOpen_succ h1 h2 hi hr hsub)
    · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirFwdStrictFuel_succ_of_empty k' x hemp, stirFwdStrictFuel_succ_of_empty K x hemp]

/-- Backward stirring tracing `x` from `t` down to `s` along rings strictly in `(s, t)`. -/
def stirBwdStrict (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) : S :=
  @dite S (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) (Classical.propDecidable _)
    (fun h ↦ stirBwdStrictFuel c s ω (Classical.choose (h.2.2.2.2 x).2) x t) (fun _ ↦ x)

/-- Backward stirring tracing `x` from `t` down to `s` along rings in `(s, t]`. -/
def stirBwd (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) : S :=
  @dite S (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) (Classical.propDecidable _)
    (fun _ ↦ stirBwdStrict c s t ω (swapAt c s t ω x)) (fun _ ↦ x)

/-- Forward stirring tracing `x` from `s` up to `t` along rings strictly in `(s, t)`. -/
def stirFwdStrict (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) : S :=
  @dite S (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) (Classical.propDecidable _)
    (fun h ↦ stirFwdStrictFuel c t ω (Classical.choose (h.2.2.2.2 x).1) x s) (fun _ ↦ x)

/-- Forward stirring tracing `x` from `s` up to `t` along rings in `(s, t]`. -/
def stirFwd (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) : S :=
  @dite S (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) (Classical.propDecidable _)
    (fun _ ↦ swapAt c s t ω (stirFwdStrict c s t ω x)) (fun _ ↦ x)

private lemma stirBwdStrict_eq_fuel {c : S → S → ℝ} {s t : ℝ} {ω : ExclusionClockSample S}
    (hs : 0 ≤ s) (hst : s ≤ t) (hω : GoodClocksOn c t ω) {x : S} {K : ℕ}
    (hK : ¬ HasBwdRingChainOpen c s t K x ω) :
    stirBwdStrict c s t ω x = stirBwdStrictFuel c s ω K x t := by
  have hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω := ⟨hs, hst, hω⟩
  rw [stirBwdStrict, dite_pos' hcond]
  set K₀ := Classical.choose (hcond.2.2.2.2 x).2
  have hK₀ := not_hasBwdRingChainOpen_of_not hs le_rfl (Classical.choose_spec (hcond.2.2.2.2 x).2)
  exact (stirBwdStrictFuel_eq_of_ge hω hs le_rfl (le_max_left K₀ K) hK₀).symm.trans
    (stirBwdStrictFuel_eq_of_ge hω hs le_rfl (le_max_right K₀ K) hK)

private lemma stirFwdStrict_eq_fuel {c : S → S → ℝ} {s t : ℝ} {ω : ExclusionClockSample S}
    (hs : 0 ≤ s) (hst : s ≤ t) (hω : GoodClocksOn c t ω) {x : S} {K : ℕ}
    (hK : ¬ HasFwdRingChainOpen c s t K x ω) :
    stirFwdStrict c s t ω x = stirFwdStrictFuel c t ω K x s := by
  have hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω := ⟨hs, hst, hω⟩
  rw [stirFwdStrict, dite_pos' hcond]
  set K₀ := Classical.choose (hcond.2.2.2.2 x).1
  have hK₀ := not_hasFwdRingChainOpen_of_not hs le_rfl (Classical.choose_spec (hcond.2.2.2.2 x).1)
  exact (stirFwdStrictFuel_eq_of_ge hω le_rfl hs (le_max_left K₀ K) hK₀).symm.trans
    (stirFwdStrictFuel_eq_of_ge hω le_rfl hs (le_max_right K₀ K) hK)

private lemma stirBwdStrict_eq_self_of_empty {c : S → S → ℝ} {s t : ℝ} {ω : ExclusionClockSample S}
    {x : S} (hemp : incidentRingTimesOpen c s t x ω = ∅) : stirBwdStrict c s t ω x = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · have hno1 : ¬ HasBwdRingChainOpen c s t 1 x ω := fun ⟨v, p, τ, hv0, _, hbd, hr⟩ ↦
      Set.eq_empty_iff_forall_notMem.mp hemp (τ 0) ⟨(hbd 0).1, (hbd 0).2, p 0,
        (isIncidentTo_iff _ _).mpr <| (hr 0).2.imp (fun h ↦ by simpa [hv0] using h.1)
          (fun h ↦ by simpa [hv0] using h.2), (hr 0).1⟩
    rw [stirBwdStrict_eq_fuel hcond.1 hcond.2.1 hcond.2.2 hno1,
      stirBwdStrictFuel_succ_of_empty 0 x hemp]
  · rw [stirBwdStrict, dite_neg' hcond]

private lemma stirFwdStrict_eq_self_of_empty {c : S → S → ℝ} {s t : ℝ} {ω : ExclusionClockSample S}
    {x : S} (hemp : incidentRingTimesOpen c s t x ω = ∅) : stirFwdStrict c s t ω x = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · have hno1 : ¬ HasFwdRingChainOpen c s t 1 x ω := fun ⟨v, p, τ, hv0, _, hbd, hr⟩ ↦
      Set.eq_empty_iff_forall_notMem.mp hemp (τ 0) ⟨(hbd 0).1, (hbd 0).2, p 0,
        (isIncidentTo_iff _ _).mpr <| (hr 0).2.imp (fun h ↦ by simpa [hv0] using h.1)
          (fun h ↦ by simpa [hv0] using h.2), (hr 0).1⟩
    rw [stirFwdStrict_eq_fuel hcond.1 hcond.2.1 hcond.2.2 hno1,
      stirFwdStrictFuel_succ_of_empty 0 x hemp]
  · rw [stirFwdStrict, dite_neg' hcond]

/-- On a zero-length interval `[t, t]`, strict backward stirring is the identity. -/
@[simp] theorem stirBwdStrict_self (c : S → S → ℝ) (t : ℝ) (ω : ExclusionClockSample S) (x : S) :
    stirBwdStrict c t t ω x = x :=
  stirBwdStrict_eq_self_of_empty (Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ lt_asymm h.1 h.2.1)

/-- On a zero-length interval `[t, t]`, backward stirring is the identity. -/
@[simp] theorem stirBwd_self (c : S → S → ℝ) (t : ℝ) (ω : ExclusionClockSample S) (x : S) :
    stirBwd c t t ω x = x := by
  by_cases hcond : 0 ≤ t ∧ t ≤ t ∧ GoodClocksOn c t ω
  · rw [stirBwd, dite_pos' hcond, swapAt_eq_self_of_no_ring (fun h ↦ lt_irrefl t h.1),
      stirBwdStrict_self]
  · rw [stirBwd, dite_neg' hcond]

/-- On a zero-length interval `[t, t]`, forward stirring is the identity. -/
@[simp] theorem stirFwd_self (c : S → S → ℝ) (t : ℝ) (ω : ExclusionClockSample S) (x : S) :
    stirFwd c t t ω x = x := by
  by_cases hcond : 0 ≤ t ∧ t ≤ t ∧ GoodClocksOn c t ω
  · rw [stirFwd, dite_pos' hcond, stirFwdStrict_eq_self_of_empty
        (Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ lt_asymm h.1 h.2.1),
      swapAt_eq_self_of_no_ring (fun h ↦ lt_irrefl t h.1)]
  · rw [stirFwd, dite_neg' hcond]

private lemma stirFwdStrictFuel_of_bwd_step {c : S → S → ℝ} {T τ u : ℝ}
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (hτu : τ < u) (hu : u ≤ T)
    {x : S} {p : S × S} (hi : IsIncidentTo p x) (hr : HasExclusionRing c p τ ω)
    (hempty : incidentRingTimesOpen c τ u x ω = ∅) :
    ∀ {k m : ℕ} {a : ℝ} {z : S}, 0 ≤ a → a < τ → k + 1 ≤ m →
      ¬ HasFwdRingChainOpen c a τ k z ω → stirFwdStrictFuel c τ ω k z a = otherSite p x →
      stirFwdStrictFuel c u ω m z a = x
  | 0, _, a, z, _, _, _, hno, _ => False.elim (hno (hasFwdRingChainOpen_zero c a τ z ω))
  | k + 1, m, a, z, ha, haτ, hkm, hno, heq => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hne : (incidentRingTimesOpen c a τ z ω).Nonempty
    · obtain ⟨σ, q, h1, h2, hiq, hrq, hmin_τ⟩ := exists_min_open hω ha (hτu.le.trans hu) hne
      have hmin_u : ∀ r ∈ incidentRingTimesOpen c a u z ω, σ ≤ r := fun r hr' ↦
        if hlt : r < τ then hmin_τ r ⟨hr'.1, hlt, hr'.2.2⟩ else h2.le.trans (not_lt.mp hlt)
      rw [stirFwdStrictFuel_succ_of_min hω ha (hτu.le.trans hu) k h1 h2 hiq hrq hmin_τ] at heq
      rw [stirFwdStrictFuel_succ_of_min hω ha hu m' h1 (h2.trans hτu) hiq hrq hmin_u]
      exact stirFwdStrictFuel_of_bwd_step hω hτu hu hi hr hempty (ha.trans h1.le) h2 (by omega)
        (fun hsub ↦ hno (hasFwdRingChainOpen_succ h1 h2 hiq hrq hsub)) heq
    · have hemp_a := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirFwdStrictFuel_succ_of_empty k z hemp_a] at heq; subst heq
      have hmin_u : ∀ r ∈ incidentRingTimesOpen c a u (otherSite p x) ω, τ ≤ r := fun r hr' ↦ by
        by_contra hlt; push Not at hlt
        exact Set.eq_empty_iff_forall_notMem.mp hemp_a r ⟨hr'.1, hlt, hr'.2.2⟩
      rw [stirFwdStrictFuel_succ_of_min hω ha hu m' haτ hτu (isIncidentTo_otherSite hi) hr hmin_u,
        otherSite_invol hi]
      obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
      exact stirFwdStrictFuel_succ_of_empty m'' x hempty

private lemma stirBwdStrictFuel_of_fwd_step {c : S → S → ℝ} {T s τ : ℝ}
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (hs : 0 ≤ s) (hsτ : s < τ)
    {x : S} {p : S × S} (hi : IsIncidentTo p x) (hr : HasExclusionRing c p τ ω)
    (hempty : incidentRingTimesOpen c s τ x ω = ∅) :
    ∀ {k m : ℕ} {b : ℝ} {z : S}, τ < b → b ≤ T → k + 1 ≤ m →
      ¬ HasBwdRingChainOpen c τ b k z ω → stirBwdStrictFuel c τ ω k z b = otherSite p x →
      stirBwdStrictFuel c s ω m z b = x
  | 0, _, b, z, _, _, _, hno, _ => False.elim (hno (hasBwdRingChainOpen_zero c τ b z ω))
  | k + 1, m, b, z, hτb, hb, hkm, hno, heq => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hne : (incidentRingTimesOpen c τ b z ω).Nonempty
    · obtain ⟨σ, q, h1, h2, hiq, hrq, hmax_τ⟩ := exists_max_open hω (hs.trans hsτ.le) hb hne
      have hmax_s : ∀ r ∈ incidentRingTimesOpen c s b z ω, r ≤ σ := fun r hr' ↦
        if hgt : τ < r then hmax_τ r ⟨hgt, hr'.2.1, hr'.2.2⟩ else (not_lt.mp hgt).trans h1.le
      rw [stirBwdStrictFuel_succ_of_max hω (hs.trans hsτ.le) hb k h1 h2 hiq hrq hmax_τ] at heq
      rw [stirBwdStrictFuel_succ_of_max hω hs hb m' (hsτ.trans h1) h2 hiq hrq hmax_s]
      exact stirBwdStrictFuel_of_fwd_step hω hs hsτ hi hr hempty h1 (h2.le.trans hb) (by omega)
        (fun hsub ↦ hno (hasBwdRingChainOpen_succ h1 h2 hiq hrq hsub)) heq
    · have hemp_b := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirBwdStrictFuel_succ_of_empty k z hemp_b] at heq; subst heq
      have hmax_s : ∀ r ∈ incidentRingTimesOpen c s b (otherSite p x) ω, r ≤ τ := fun r hr' ↦ by
        by_contra hgt; push Not at hgt
        exact Set.eq_empty_iff_forall_notMem.mp hemp_b r ⟨hgt, hr'.2.1, hr'.2.2⟩
      rw [stirBwdStrictFuel_succ_of_max hω hs hb m' hsτ hτb (isIncidentTo_otherSite hi) hr hmax_s,
        otherSite_invol hi]
      obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
      exact stirBwdStrictFuel_succ_of_empty m'' x hempty

private lemma stirFwdStrict_stirBwdStrict_aux {c : S → S → ℝ} {T s : ℝ}
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (hs : 0 ≤ s) :
    ∀ {k : ℕ} {x : S} {u : ℝ}, s ≤ u → u ≤ T → ¬ HasBwdRingChainOpen c s u k x ω →
      stirFwdStrict c s u ω (stirBwdStrictFuel c s ω k x u) = x
  | 0, x, u, _, _, hno => False.elim (hno (hasBwdRingChainOpen_zero c s u x ω))
  | k + 1, x, u, hsu, hu, hno => by
    by_cases hne : (incidentRingTimesOpen c s u x ω).Nonempty
    · obtain ⟨τ, p, h1, h2, hi, hr, hmax⟩ := exists_max_open hω hs hu hne
      rw [stirBwdStrictFuel_succ_of_max hω hs hu k h1 h2 hi hr hmax]
      set z := stirBwdStrictFuel c s ω k (otherSite p x) τ
      have hih := stirFwdStrict_stirBwdStrict_aux hω hs h1.le (h2.le.trans hu)
        fun hsub ↦ hno (hasBwdRingChainOpen_succ h1 h2 hi hr hsub)
      obtain ⟨K₁, hK₁⟩ := (hω.2.2 z).1
      have hK₁_τ := not_hasFwdRingChainOpen_of_not hs (h2.le.trans hu) hK₁
      have hK₁_u := not_hasFwdRingChainOpen_of_not hs hu hK₁
      have hfwd_τ : stirFwdStrictFuel c τ ω K₁ z s = otherSite p x := by
        rwa [← stirFwdStrict_eq_fuel hs h1.le (hω.mono (h2.le.trans hu)) hK₁_τ]
      have hemp_τu : incidentRingTimesOpen c τ u x ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun σ hσ ↦ not_le.mpr hσ.1 (hmax σ ⟨h1.trans hσ.1, hσ.2.1, hσ.2.2⟩)
      rw [stirFwdStrict_eq_fuel hs hsu (hω.mono hu) hK₁_u,
        ← stirFwdStrictFuel_eq_of_ge hω hu hs (Nat.le_succ K₁) hK₁_u]
      exact stirFwdStrictFuel_of_bwd_step hω h2 hu hi hr hemp_τu hs h1 le_rfl hK₁_τ hfwd_τ
    · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirBwdStrictFuel_succ_of_empty k x hemp, stirFwdStrict_eq_self_of_empty hemp]

private lemma stirBwdStrict_stirFwdStrict_aux {c : S → S → ℝ} {T t : ℝ}
    {ω : ExclusionClockSample S} (hω : GoodClocksOn c T ω) (ht : t ≤ T) :
    ∀ {k : ℕ} {x : S} {u : ℝ}, 0 ≤ u → u ≤ t → ¬ HasFwdRingChainOpen c u t k x ω →
      stirBwdStrict c u t ω (stirFwdStrictFuel c t ω k x u) = x
  | 0, x, u, _, _, hno => False.elim (hno (hasFwdRingChainOpen_zero c u t x ω))
  | k + 1, x, u, hu, hut, hno => by
    by_cases hne : (incidentRingTimesOpen c u t x ω).Nonempty
    · obtain ⟨τ, p, h1, h2, hi, hr, hmin⟩ := exists_min_open hω hu ht hne
      rw [stirFwdStrictFuel_succ_of_min hω hu ht k h1 h2 hi hr hmin]
      set z := stirFwdStrictFuel c t ω k (otherSite p x) τ
      have hih := stirBwdStrict_stirFwdStrict_aux hω ht (hu.trans h1.le) h2.le
        fun hsub ↦ hno (hasFwdRingChainOpen_succ h1 h2 hi hr hsub)
      obtain ⟨K₁, hK₁⟩ := (hω.2.2 z).2
      have hK₁_τ := not_hasBwdRingChainOpen_of_not (hu.trans h1.le) ht hK₁
      have hK₁_u := not_hasBwdRingChainOpen_of_not hu ht hK₁
      have hbwd_τ : stirBwdStrictFuel c τ ω K₁ z t = otherSite p x := by
        rwa [← stirBwdStrict_eq_fuel (hu.trans h1.le) h2.le (hω.mono ht) hK₁_τ]
      have hemp_uτ : incidentRingTimesOpen c u τ x ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun σ hσ ↦ not_le.mpr hσ.2.1 (hmin σ ⟨hσ.1, hσ.2.1.trans h2, hσ.2.2⟩)
      rw [stirBwdStrict_eq_fuel hu hut (hω.mono ht) hK₁_u,
        ← stirBwdStrictFuel_eq_of_ge hω hu ht (Nat.le_succ K₁) hK₁_u]
      exact stirBwdStrictFuel_of_fwd_step hω hu h1 hi hr hemp_uτ h2 ht le_rfl hK₁_τ hbwd_τ
    · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirFwdStrictFuel_succ_of_empty k x hemp, stirBwdStrict_eq_self_of_empty hemp]

/-- Strict forward stirring is a left inverse of strict backward stirring. -/
theorem stirFwdStrict_stirBwdStrict (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S)
    (x : S) : stirFwdStrict c s t ω (stirBwdStrict c s t ω x) = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · obtain ⟨K, hK⟩ := (hcond.2.2.2.2 x).2
    have hKo := not_hasBwdRingChainOpen_of_not hcond.1 le_rfl hK
    rw [stirBwdStrict_eq_fuel hcond.1 hcond.2.1 hcond.2.2 hKo]
    exact stirFwdStrict_stirBwdStrict_aux hcond.2.2 hcond.1 hcond.2.1 le_rfl hKo
  · rw [stirBwdStrict, dite_neg' hcond, stirFwdStrict, dite_neg' hcond]

/-- Strict backward stirring is a left inverse of strict forward stirring. -/
theorem stirBwdStrict_stirFwdStrict (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S)
    (x : S) : stirBwdStrict c s t ω (stirFwdStrict c s t ω x) = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · obtain ⟨K, hK⟩ := (hcond.2.2.2.2 x).1
    have hKo := not_hasFwdRingChainOpen_of_not hcond.1 le_rfl hK
    rw [stirFwdStrict_eq_fuel hcond.1 hcond.2.1 hcond.2.2 hKo]
    exact stirBwdStrict_stirFwdStrict_aux hcond.2.2 le_rfl hcond.1 hcond.2.1 hKo
  · rw [stirFwdStrict, dite_neg' hcond, stirBwdStrict, dite_neg' hcond]

/-- Forward stirring is a left inverse of backward stirring for all clock realizations. -/
theorem stirFwd_stirBwd (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) :
    stirFwd c s t ω (stirBwd c s t ω x) = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · rw [stirBwd, dite_pos' hcond, stirFwd, dite_pos' hcond,
      stirFwdStrict_stirBwdStrict, swapAt_invol hcond.2.2 hcond.1 le_rfl]
  · rw [stirBwd, dite_neg' hcond, stirFwd, dite_neg' hcond]

/-- Backward stirring is a left inverse of forward stirring for all clock realizations. -/
theorem stirBwd_stirFwd (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) (x : S) :
    stirBwd c s t ω (stirFwd c s t ω x) = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · rw [stirFwd, dite_pos' hcond, stirBwd, dite_pos' hcond,
      swapAt_invol hcond.2.2 hcond.1 le_rfl, stirBwdStrict_stirFwdStrict]
  · rw [stirFwd, dite_neg' hcond, stirBwd, dite_neg' hcond]

/-- Backward stirring `stirBwd c s t ω : S → S` is bijective for every clock realization `ω`. -/
theorem bijective_stirBwd (c : S → S → ℝ) (s t : ℝ) (ω : ExclusionClockSample S) :
    Function.Bijective (stirBwd c s t ω) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨stirFwd c s t ω, stirFwd_stirBwd c s t ω, stirBwd_stirFwd c s t ω⟩

private lemma stirBwdStrict_eq_step {c : S → S → ℝ} {T r τ u : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (hr : 0 ≤ r) (hrτ : r < τ) (hτu : τ < u) (hu : u ≤ T)
    {x : S} {p : S × S} (hi : IsIncidentTo p x) (hring : HasExclusionRing c p τ ω)
    (hmax : ∀ σ ∈ incidentRingTimesOpen c r u x ω, σ ≤ τ) :
    stirBwdStrict c r u ω x = stirBwdStrict c r τ ω (otherSite p x) := by
  obtain ⟨K, hK⟩ := (hω.2.2 x).2; obtain ⟨K', hK'⟩ := (hω.2.2 (otherSite p x)).2
  have hKu := not_hasBwdRingChainOpen_of_not hr hu hK
  have hKτ := not_hasBwdRingChainOpen_of_not hr (hτu.le.trans hu) hK'
  rw [stirBwdStrict_eq_fuel hr (hrτ.le.trans hτu.le) (hω.mono hu) hKu,
    ← stirBwdStrictFuel_eq_of_ge hω hr hu (Nat.le_succ_of_le (le_max_left K K')) hKu,
    stirBwdStrictFuel_succ_of_max hω hr hu (max K K') hrτ hτu hi hring hmax,
    stirBwdStrict_eq_fuel hr hrτ.le (hω.mono (hτu.le.trans hu)) hKτ,
    stirBwdStrictFuel_eq_of_ge hω hr (hτu.le.trans hu) (le_max_right K K') hKτ]

private lemma stirBwdStrict_cocycle_aux {c : S → S → ℝ} {T r s : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∀ {k : ℕ} {x : S} {u : ℝ}, s < u → u ≤ T → ¬ HasBwdRingChainOpen c s u k x ω →
      stirBwdStrict c r u ω x = stirBwd c r s ω (stirBwdStrictFuel c s ω k x u)
  | 0, x, u, _, _, hno => False.elim (hno (hasBwdRingChainOpen_zero c s u x ω))
  | k + 1, x, u, hsu, hu, hno => by
    by_cases hne : (incidentRingTimesOpen c s u x ω).Nonempty
    · obtain ⟨τ, p, h1, h2, hi, hring, hmax_s⟩ := exists_max_open hω (hr.trans hrs) hu hne
      have hmax_r : ∀ σ ∈ incidentRingTimesOpen c r u x ω, σ ≤ τ := fun σ hσ ↦
        if hgt : s < σ then hmax_s σ ⟨hgt, hσ.2.1, hσ.2.2⟩ else (not_lt.mp hgt).trans h1.le
      rw [stirBwdStrictFuel_succ_of_max hω (hr.trans hrs) hu k h1 h2 hi hring hmax_s,
        stirBwdStrict_eq_step hω hr (hrs.trans_lt h1) h2 hu hi hring hmax_r]
      exact stirBwdStrict_cocycle_aux hω hr hrs h1 (h2.le.trans hu) fun hsub ↦
        hno (hasBwdRingChainOpen_succ h1 h2 hi hring hsub)
    · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
      rw [stirBwdStrictFuel_succ_of_empty k x hemp,
        stirBwd, dite_pos' (⟨hr, hrs, hω.mono (hsu.le.trans hu)⟩ : 0 ≤ r ∧ r ≤ s ∧ _)]
      by_cases hring_s : r < s ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p s ω
      · rcases hring_s with ⟨hrs_lt, p, hi, hring⟩
        rw [swapAt_eq_of_ring hω hr hrs_lt (hsu.le.trans hu) hi hring]
        exact stirBwdStrict_eq_step hω hr hrs_lt hsu hu hi hring fun σ hσ ↦ by
          by_contra hgt; push Not at hgt
          exact Set.eq_empty_iff_forall_notMem.mp hemp σ ⟨hgt, hσ.2.1, hσ.2.2⟩
      · rw [swapAt_eq_self_of_no_ring hring_s]
        have hset : incidentRingTimesOpen c r u x ω = incidentRingTimesOpen c r s x ω := by
          ext σ; refine ⟨fun ⟨h1, h2, p, hi, hring⟩ ↦ ⟨h1, ?_, p, hi, hring⟩,
            fun ⟨h1, h2, p, hi, hring⟩ ↦ ⟨h1, h2.trans hsu, p, hi, hring⟩⟩
          by_contra hge; push Not at hge
          rcases hge.eq_or_lt with rfl | hlt
          · exact hring_s ⟨h1, p, hi, hring⟩
          · exact Set.eq_empty_iff_forall_notMem.mp hemp σ ⟨hlt, h2, p, hi, hring⟩
        by_cases hne_r : (incidentRingTimesOpen c r s x ω).Nonempty
        · obtain ⟨τ, p, h1, h2, hi, hring, hmax_s⟩ := exists_max_open hω hr (hsu.le.trans hu) hne_r
          rw [stirBwdStrict_eq_step hω hr h1 (h2.trans hsu) hu hi hring
              (fun σ hσ ↦ hmax_s σ (hset ▸ hσ)),
            stirBwdStrict_eq_step hω hr h1 h2 (hsu.le.trans hu) hi hring hmax_s]
        · have hemp_r := Set.not_nonempty_iff_eq_empty.mp hne_r
          rw [stirBwdStrict_eq_self_of_empty (hset ▸ hemp_r), stirBwdStrict_eq_self_of_empty hemp_r]

/-- Cocycle identity for backward stirring on locally good clocks. -/
theorem stirBwd_cocycle_of_goodClocksOn {c : S → S → ℝ} {r s t : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c t ω) (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (x : S) :
    stirBwd c r t ω x = stirBwd c r s ω (stirBwd c s t ω x) := by
  rcases hst.eq_or_lt with rfl | hst_lt
  · rw [stirBwd_self]
  · have hs : 0 ≤ s := hr.trans hrs
    have hsw : swapAt c r t ω x = swapAt c s t ω x := by
      by_cases h : ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p t ω
      · rcases h with ⟨p, hi, hr'⟩
        rw [swapAt_eq_of_ring hω hr (hrs.trans_lt hst_lt) le_rfl hi hr',
          swapAt_eq_of_ring hω hs hst_lt le_rfl hi hr']
      · rw [swapAt_eq_self_of_no_ring (fun h' ↦ h h'.2),
          swapAt_eq_self_of_no_ring (fun h' ↦ h h'.2)]
    rw [stirBwd, dite_pos' (⟨hr, hrs.trans hst_lt.le, hω⟩ : 0 ≤ r ∧ r ≤ t ∧ _), hsw,
      show stirBwd c s t ω x = stirBwdStrict c s t ω (swapAt c s t ω x) from by
        rw [stirBwd, dite_pos' (⟨hs, hst_lt.le, hω⟩ : 0 ≤ s ∧ s ≤ t ∧ _)]]
    set y := swapAt c s t ω x
    obtain ⟨K, hK⟩ := (hω.2.2 y).2
    have hKo := not_hasBwdRingChainOpen_of_not hs le_rfl hK
    rw [stirBwdStrict_eq_fuel hs hst_lt.le hω hKo]
    exact stirBwdStrict_cocycle_aux hω hr hrs hst_lt le_rfl hKo

/-- Cocycle identity for backward stirring on `exclusionGoodClocks c`. -/
theorem stirBwd_cocycle {c : S → S → ℝ} {r s t : ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (x : S) :
    stirBwd c r t ω x = stirBwd c r s ω (stirBwd c s t ω x) :=
  stirBwd_cocycle_of_goodClocksOn (goodClocksOn_of_mem_exclusionGoodClocks hω t) hr hrs hst x

/-- If no ring incident to `x` occurs in `(s, t]`, backward stirring fixes `x`. -/
theorem stirBwd_eq_of_no_ring {c : S → S → ℝ} {s t : ℝ} {ω : ExclusionClockSample S} {x : S}
    (hno : ∀ p : S × S, ∀ τ : ℝ, s < τ → τ ≤ t → IsIncidentTo p x → ¬ HasExclusionRing c p τ ω) :
    stirBwd c s t ω x = x := by
  by_cases hcond : 0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω
  · rw [stirBwd, dite_pos' hcond,
      swapAt_eq_self_of_no_ring fun ⟨hst, p, hi, hr⟩ ↦ hno p t hst le_rfl hi hr,
      stirBwdStrict_eq_self_of_empty (Set.eq_empty_iff_forall_notMem.mpr fun τ ⟨h1, h2, p, hi, hr⟩ ↦
        hno p τ h1 h2.le hi hr)]
  · rw [stirBwd, dite_neg' hcond]

/-- On `silentRingsEvent c F s h`, finite-volume backward stirring over `(s, s + h]` is `id`. -/
theorem stirBwd_eq_of_silentRingsEvent {c : S → S → ℝ} {F : Finset S} {s h : ℝ}
    {ω : ExclusionClockSample S} (hsil : ω ∈ silentRingsEvent c F s h) (x : S) :
    stirBwd (truncRate c F) s (s + h) ω x = x := by
  rw [silentRingsEvent_def] at hsil
  refine stirBwd_eq_of_no_ring fun p τ h1 h2 _ hr ↦ ?_
  obtain ⟨hrc, hp1, hp2⟩ := hasExclusionRing_of_truncRate hr
  rcases (hasExclusionRing_iff _ _ _ _).mp hrc with ⟨hpos, n, hn⟩
  exact hsil p (Finset.mem_product.mpr ⟨hp1, hp2⟩) n ⟨hpos, hn.symm ▸ h1, hn.symm ▸ h2⟩

/-- On `singleRingEvent c F s h p`, finite-volume backward stirring over `(s, s + h]` swaps the
endpoints of bond `p`. -/
theorem stirBwd_eq_of_single_ring {c : S → S → ℝ} {F : Finset S} {s h : ℝ} {p : S × S}
    {ω : ExclusionClockSample S} (hω : ω ∈ exclusionGoodClocks c) (hs : 0 ≤ s)
    (hsing : ω ∈ singleRingEvent c F s h p) (x : S) :
    stirBwd (truncRate c F) s (s + h) ω x = @Equiv.swap S (Classical.decEq S) p.1 p.2 x := by
  classical
  rw [singleRingEvent_def] at hsing
  rcases hsing with ⟨hpF, hcp, ⟨n₀, ⟨h1, h2⟩, huniq⟩, hother⟩
  have hF12 := Finset.mem_product.mp hpF
  set τ := exclusionArrival c p n₀ ω
  have hring_p : HasExclusionRing (truncRate c F) p τ ω :=
    hasExclusionRing_truncRate_of_mem hF12.1 hF12.2 ((hasExclusionRing_iff _ _ _ _).mpr ⟨hcp, n₀,
      rfl⟩)
  have honly : ∀ q σ, s < σ → σ ≤ s + h → HasExclusionRing (truncRate c F) q σ ω →
      q = p ∧ σ = τ := fun q σ hσ1 hσ2 hrq ↦ by
    obtain ⟨hrc, hq1, hq2⟩ := hasExclusionRing_of_truncRate hrq
    rcases (hasExclusionRing_iff _ _ _ _).mp hrc with ⟨hcq, m, hm⟩
    have hqp : q = p := by
      by_contra hne
      exact hother q (Finset.mem_product.mpr ⟨hq1, hq2⟩) hne m ⟨hcq, hm.symm ▸ hσ1, hm.symm ▸ hσ2⟩
    subst hqp; exact ⟨rfl, by rw [← hm, huniq m ⟨hm.symm ▸ hσ1, hm.symm ▸ hσ2⟩]⟩
  by_cases hi : IsIncidentTo p x
  · rw [← otherSite_eq_swap p hi]
    have hgood := goodClocksOn_truncRate (goodClocksOn_of_mem_exclusionGoodClocks hω (s + h)) F
    rw [stirBwd, dite_pos' (⟨hs, by linarith, hgood⟩ : 0 ≤ s ∧ s ≤ s + h ∧ _)]
    rcases h2.eq_or_lt with hτeq | hτlt
    · rw [swapAt_eq_of_ring hgood hs (hτeq ▸ h1) le_rfl hi (hτeq ▸ hring_p),
        stirBwdStrict_eq_self_of_empty (Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨hσ1, hσ2, q, _,
          hrq⟩ ↦
          hσ2.ne ((honly q σ hσ1 hσ2.le hrq).2.trans hτeq))]
    · rw [swapAt_eq_self_of_no_ring fun ⟨_, q, _, hrq⟩ ↦
          hτlt.ne' (honly q (s + h) (h1.trans hτlt) le_rfl hrq).2,
        stirBwdStrict_eq_step hgood hs h1 hτlt le_rfl hi hring_p fun σ ⟨hσ1, hσ2, q, _, hrq⟩ ↦
          (honly q σ hσ1 hσ2.le hrq).2.le,
        stirBwdStrict_eq_self_of_empty (Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨hσ1, hσ2, q, _,
          hrq⟩ ↦
          hσ2.ne (honly q σ hσ1 (hσ2.le.trans hτlt.le) hrq).2)]
  · rw [stirBwd_eq_of_no_ring fun q σ hσ1 hσ2 hiq hrq ↦ hi ((honly q σ hσ1 hσ2 hrq).1 ▸ hiq)]
    exact (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi ((isIncidentTo_iff p x).mpr (Or.inl h.symm)))
      (fun h ↦ hi ((isIncidentTo_iff p x).mpr (Or.inr h.symm)))).symm

/-- Outside the finite volume `F`, truncated backward stirring acts as the identity. -/
theorem stirBwd_truncRate_of_notMem {c : S → S → ℝ} {F : Finset S} (s t : ℝ)
    (ω : ExclusionClockSample S) {x : S} (hx : x ∉ F) : stirBwd (truncRate c F) s t ω x = x :=
  stirBwd_eq_of_no_ring fun p _ _ _ hi hr ↦ by
    obtain ⟨_, hp1, hp2⟩ := hasExclusionRing_of_truncRate hr
    rcases (isIncidentTo_iff p x).mp hi with rfl | rfl <;> exact hx (by assumption)

/-- Finite-volume truncated backward stirring preserves membership in `F`. -/
theorem stirBwd_truncRate_mem {c : S → S → ℝ} {F : Finset S} (s t : ℝ)
    (ω : ExclusionClockSample S) {x : S} (hx : x ∈ F) : stirBwd (truncRate c F) s t ω x ∈ F := by
  by_contra hnot
  have heq := (bijective_stirBwd (truncRate c F) s t ω).1
    (stirBwd_truncRate_of_notMem (c := c) s t ω hnot)
  exact hnot (heq.symm ▸ hx)

end StirringBijection

/-! ### Part 3: Shift-Truncation Compatibility and Measurability -/
section ShiftTruncMeasurable

private lemma stirBwdStrictFuel_shift_congr {c₁ c₂ : S → S → ℝ} {T δ s : ℝ}
    {ω₁ ω₂ : ExclusionClockSample S} (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hω₁ : GoodClocksOn c₁ T ω₁) (hω₂ : GoodClocksOn c₂ (δ + T) ω₂)
    (heq : ∀ p τ, 0 < τ → τ ≤ T →
      (HasExclusionRing c₁ p τ ω₁ ↔ HasExclusionRing c₂ p (δ + τ) ω₂)) :
    ∀ (k : ℕ) (x : S) (u : ℝ), s ≤ u → u ≤ T →
      stirBwdStrictFuel c₁ s ω₁ k x u = stirBwdStrictFuel c₂ (δ + s) ω₂ k x (δ + u)
  | 0, _, _, _, _ => rfl
  | k + 1, x, u, _, hu => by
    by_cases hne : (incidentRingTimesOpen c₁ s u x ω₁).Nonempty
    · obtain ⟨τ, p, h1, h2, hi, hr, hmax₁⟩ := exists_max_open hω₁ hs hu hne
      have hmax₂ : ∀ σ ∈ incidentRingTimesOpen c₂ (δ + s) (δ + u) x ω₂, σ ≤ δ + τ := by
        rintro σ ⟨ha, hb, q, hiq, hrq⟩
        have hmem : σ - δ ∈ incidentRingTimesOpen c₁ s u x ω₁ :=
          ⟨by linarith, by linarith, q, hiq, (heq q (σ - δ) (by linarith) (by linarith)).mpr
            (by simpa [add_sub_cancel] using hrq)⟩
        linarith [hmax₁ _ hmem]
      rw [stirBwdStrictFuel_succ_of_max hω₁ hs hu k h1 h2 hi hr hmax₁,
        stirBwdStrictFuel_succ_of_max hω₂ (add_nonneg hδ hs) (by linarith) k (by linarith)
          (by linarith) hi ((heq p τ (hs.trans_lt h1) (h2.le.trans hu)).mp hr) hmax₂]
      exact stirBwdStrictFuel_shift_congr hδ hs hω₁ hω₂ heq k _ τ h1.le (h2.le.trans hu)
    · have hemp₁ := Set.not_nonempty_iff_eq_empty.mp hne
      have hemp₂ : incidentRingTimesOpen c₂ (δ + s) (δ + u) x ω₂ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun σ ⟨ha, hb, q, hiq, hrq⟩ ↦
          Set.eq_empty_iff_forall_notMem.mp hemp₁ (σ - δ)
            ⟨by linarith, by linarith, q, hiq, (heq q (σ - δ) (by linarith) (by linarith)).mpr
              (by simpa [add_sub_cancel] using hrq)⟩
      rw [stirBwdStrictFuel_succ_of_empty k x hemp₁, stirBwdStrictFuel_succ_of_empty k x hemp₂]

private lemma stirBwd_shift_congr {c₁ c₂ : S → S → ℝ} {δ s t : ℝ}
    {ω₁ ω₂ : ExclusionClockSample S} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hω₁ : GoodClocksOn c₁ t ω₁) (hω₂ : GoodClocksOn c₂ (δ + t) ω₂)
    (heq : ∀ p τ, 0 < τ → τ ≤ t →
      (HasExclusionRing c₁ p τ ω₁ ↔ HasExclusionRing c₂ p (δ + τ) ω₂)) (x : S) :
    stirBwd c₁ s t ω₁ x = stirBwd c₂ (δ + s) (δ + t) ω₂ x := by
  rw [stirBwd, dite_pos' (⟨hs, hst, hω₁⟩ : 0 ≤ s ∧ s ≤ t ∧ _),
    stirBwd, dite_pos' (⟨add_nonneg hδ hs, by linarith, hω₂⟩ : 0 ≤ δ + s ∧ δ + s ≤ δ + t ∧ _)]
  have hsw : swapAt c₁ s t ω₁ x = swapAt c₂ (δ + s) (δ + t) ω₂ x := by
    by_cases h : s < t ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c₁ p t ω₁
    · rcases h with ⟨hlt, p, hi, hr⟩
      rw [swapAt_eq_of_ring hω₁ hs hlt le_rfl hi hr,
        swapAt_eq_of_ring hω₂ (add_nonneg hδ hs) (by linarith) le_rfl hi
          ((heq p t (hs.trans_lt hlt) le_rfl).mp hr)]
    · rw [swapAt_eq_self_of_no_ring h, swapAt_eq_self_of_no_ring fun ⟨hlt, p, hi, hr⟩ ↦
        h ⟨by linarith, p, hi, (heq p t (by linarith) le_rfl).mpr hr⟩]
  rw [hsw]; set y := swapAt c₂ (δ + s) (δ + t) ω₂ x
  obtain ⟨K₁, hK₁⟩ := (hω₁.2.2 y).2; obtain ⟨K₂, hK₂⟩ := (hω₂.2.2 y).2
  have hKo₁ := not_hasBwdRingChainOpen_of_not hs le_rfl hK₁
  have hKo₂ := not_hasBwdRingChainOpen_of_not (add_nonneg hδ hs) le_rfl hK₂
  rw [stirBwdStrict_eq_fuel hs hst hω₁ hKo₁,
    stirBwdStrict_eq_fuel (add_nonneg hδ hs) (by linarith) hω₂ hKo₂,
    ← stirBwdStrictFuel_eq_of_ge hω₁ hs le_rfl (le_max_left K₁ K₂) hKo₁,
    ← stirBwdStrictFuel_eq_of_ge hω₂ (add_nonneg hδ hs) le_rfl (le_max_right K₁ K₂) hKo₂]
  exact stirBwdStrictFuel_shift_congr hδ hs hω₁ hω₂ heq (max K₁ K₂) y t hst le_rfl

/-- Past truncation at `s` preserves backward stirring on `(0, u]` for every `0 ≤ u ≤ s`. -/
theorem stirBwd_truncClock {c : S → S → ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) (s : ℝ≥0) {u : ℝ} (hu0 : 0 ≤ u) (hus : u ≤ (s : ℝ)) (x : S) :
    stirBwd c 0 u (exclusionTruncClock c s ω) x = stirBwd c 0 u ω x := by
  have hω' := hω; rw [exclusionGoodClocks_def] at hω'
  have h := stirBwd_shift_congr (δ := 0) le_rfl le_rfl hu0
    ((goodClocksOn_exclusionTruncClock hω s).mono hus)
    (by simpa using goodClocksOn_of_mem_exclusionGoodClocks hω u)
    (fun p τ _ hτ ↦ by
      simpa using hasExclusionRing_exclusionTruncClock_iff (hω'.1 p).2 (hτ.trans hus)) x
  simpa using h

/-- Time shift by `s` intertwines backward stirring on `(0, h]` with `(s, s + h]`. -/
theorem stirBwd_shiftClock {c : S → S → ℝ} {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) (s : ℝ≥0) (hno : ∀ p : S × S, ¬ HasExclusionRing c p (s : ℝ) ω)
    {h : ℝ} (hh : 0 ≤ h) (x : S) :
    stirBwd c 0 h (exclusionShiftClock c s ω) x = stirBwd c (s : ℝ) ((s : ℝ) + h) ω x := by
  simpa using stirBwd_shift_congr (NNReal.coe_nonneg s) le_rfl hh
    (goodClocksOn_exclusionShiftClock hω hno h)
    (goodClocksOn_of_mem_exclusionGoodClocks hω ((s : ℝ) + h))
    (fun p τ h0 _ ↦ hasExclusionRing_shift_iff_of_noRingAt hω hno p h0.le) x

/-- Almost-sure past-future cocycle decomposition of `stirBwd c 0 (s + h)`. -/
theorem ae_stirBwd_add [Countable S] {c : S → S → ℝ} (hc : IsSymmetricExclusionRate c)
    (s h : ℝ≥0) :
    ∀ᵐ ω ∂exclusionClockMeasure S, ∀ x : S,
      stirBwd c 0 ((s : ℝ) + (h : ℝ)) ω x =
        stirBwd c 0 (s : ℝ) (exclusionTruncClock c s ω)
          (stirBwd c 0 (h : ℝ) (exclusionShiftClock c s ω) x) := by
  filter_upwards [ae_mem_exclusionGoodClocks hc, ae_noRingAt c (s : ℝ)] with ω hω hno x
  rw [stirBwd_cocycle hω le_rfl (NNReal.coe_nonneg s) (by linarith [NNReal.coe_nonneg h]),
    stirBwd_truncClock hω s (NNReal.coe_nonneg s) le_rfl,
    stirBwd_shiftClock hω s hno (NNReal.coe_nonneg h)]

private lemma measurableSet_stirBwdStrictFuel_eq [Countable S] (c : S → S → ℝ) {s T : ℝ}
    (hs : 0 ≤ s) : ∀ (k : ℕ) (x y : S),
      MeasurableSet {q : ExclusionClockSample S × ℝ |
        GoodClocksOn c T q.1 ∧ q.2 ≤ T ∧ stirBwdStrictFuel c s q.1 k x q.2 = y}
  | 0, x, y => by
    have hle : MeasurableSet {q : ExclusionClockSample S × ℝ | q.2 ≤ T} :=
      measurableSet_le measurable_snd measurable_const
    simpa [stirBwdStrictFuel, Set.ofPred_and] using
      (measurable_fst (measurableSet_goodClocksOn c T)).inter (hle.inter (MeasurableSet.const _))
  | k + 1, x, y => by
    let base : Set (ExclusionClockSample S × ℝ) := {q | GoodClocksOn c T q.1 ∧ q.2 ≤ T}
    have hbase : MeasurableSet base := (measurable_fst (measurableSet_goodClocksOn c T)).inter
      (measurableSet_le (f := Prod.snd) measurable_snd measurable_const)
    let inWin (p : S × S) (n : ℕ) : Set (ExclusionClockSample S × ℝ) :=
      {q | s < exclusionArrival c p n q.1} ∩ {q | exclusionArrival c p n q.1 < q.2}
    have hinWin : ∀ p n, MeasurableSet (inWin p n) := fun p n ↦
      (measurableSet_lt measurable_const
        ((measurable_exclusionArrival c p n).comp measurable_fst)).inter
      (measurableSet_lt ((measurable_exclusionArrival c p n).comp measurable_fst) measurable_snd)
    let noRing : Set (ExclusionClockSample S × ℝ) :=
      ⋂ p : S × S, ⋂ n : ℕ, ⋂ _ : IsIncidentTo p x ∧ 0 < c p.1 p.2, (inWin p n)ᶜ
    have hnoRing : MeasurableSet noRing := MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (hinWin p n).compl
    let isMax (p : S × S) (n : ℕ) : Set (ExclusionClockSample S × ℝ) :=
      {q | IsIncidentTo p x ∧ 0 < c p.1 p.2} ∩ inWin p n ∩
      ⋂ r : S × S, ⋂ m : ℕ, ⋂ _ : IsIncidentTo r x ∧ 0 < c r.1 r.2,
        ((inWin r m)ᶜ ∪ {q | exclusionArrival c r m q.1 ≤ exclusionArrival c p n q.1})
    have hisMax : ∀ p n, MeasurableSet (isMax p n) := fun p n ↦
      ((MeasurableSet.const _).inter (hinWin p n)).inter
        (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
          (hinWin r m).compl.union (measurableSet_le
            ((measurable_exclusionArrival c r m).comp measurable_fst)
            ((measurable_exclusionArrival c p n).comp measurable_fst)))
    have heq : {q : ExclusionClockSample S × ℝ |
        GoodClocksOn c T q.1 ∧ q.2 ≤ T ∧ stirBwdStrictFuel c s q.1 (k + 1) x q.2 = y} =
        (base ∩ noRing ∩ {q | x = y}) ∪
        ⋃ p : S × S, ⋃ n : ℕ, (base ∩ isMax p n ∩
          (fun q : ExclusionClockSample S × ℝ ↦ (q.1, exclusionArrival c p n q.1)) ⁻¹'
            {q' | GoodClocksOn c T q'.1 ∧ q'.2 ≤ T ∧
              stirBwdStrictFuel c s q'.1 k (otherSite p x) q'.2 = y}) := by
      ext ⟨ω, u⟩
      simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_preimage, base, noRing, isMax, inWin, Set.mem_iInter, Set.mem_compl_iff, not_and]
      constructor
      · rintro ⟨hω, hu, hfuel⟩
        by_cases hne : (incidentRingTimesOpen c s u x ω).Nonempty
        · refine Or.inr ?_
          obtain ⟨τ, p, h1, h2, hi, hr, hmax⟩ := exists_max_open hω hs hu hne
          rw [stirBwdStrictFuel_succ_of_max hω hs hu k h1 h2 hi hr hmax] at hfuel
          rcases (hasExclusionRing_iff _ _ _ _).mp hr with ⟨hcp, n, hn⟩
          refine ⟨p, n, ⟨⟨⟨hω, hu⟩, ⟨⟨hi, hcp⟩, hn.symm ▸ h1, hn.symm ▸ h2⟩,
            fun r m ⟨hir, hcr⟩ ↦ ?_⟩, hω, hn.le.trans (h2.le.trans hu), hn.symm ▸ hfuel⟩⟩
          by_cases hbd : s < exclusionArrival c r m ω ∧ exclusionArrival c r m ω < u
          · exact Or.inr (hn.symm ▸ hmax _ ⟨hbd.1, hbd.2, r, hir,
              (hasExclusionRing_iff _ _ _ _).mpr ⟨hcr, m, rfl⟩⟩)
          · exact Or.inl fun ha hb ↦ hbd ⟨ha, hb⟩
        · refine Or.inl ⟨⟨⟨hω, hu⟩, fun p n ⟨hi, hcp⟩ ha hb ↦
            hne ⟨_, ha, hb, p, hi, (hasExclusionRing_iff _ _ _ _).mpr ⟨hcp, n, rfl⟩⟩⟩, ?_⟩
          rwa [stirBwdStrictFuel_succ_of_empty k x (Set.not_nonempty_iff_eq_empty.mp hne)] at hfuel
      · rintro (⟨⟨⟨hω, hu⟩, hno⟩, rfl⟩ | ⟨p, n, ⟨⟨⟨hω, hu⟩, ⟨⟨hi, hcp⟩, h1, h2⟩, hmax⟩, _, _,
        hrec⟩⟩)
        · have hemp : incidentRingTimesOpen c s u x ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            fun τ ⟨h1, h2, p, hi, hr⟩ ↦ by
              rcases (hasExclusionRing_iff _ _ _ _).mp hr with ⟨hcp, n, hn⟩
              exact hno p n ⟨hi, hcp⟩ (hn.symm ▸ h1) (hn.symm ▸ h2)
          exact ⟨hω, hu, stirBwdStrictFuel_succ_of_empty k x hemp⟩
        · refine ⟨hω, hu, ?_⟩
          rw [stirBwdStrictFuel_succ_of_max hω hs hu k h1 h2 hi
              ((hasExclusionRing_iff _ _ _ _).mpr ⟨hcp, n, rfl⟩) fun σ ⟨hσ1, hσ2, r, hir, hrr⟩ ↦ ?_]
          · exact hrec
          · rcases (hasExclusionRing_iff _ _ _ _).mp hrr with ⟨hcr, m, hm⟩
            rcases hmax r m ⟨hir, hcr⟩ with hbad | hle
            · exact False.elim (hbad (hm.symm ▸ hσ1) (hm.symm ▸ hσ2))
            · exact hm ▸ hle
    rw [heq]
    exact ((hbase.inter hnoRing).inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun n ↦
        (hbase.inter (hisMax p n)).inter
          ((measurable_fst.prodMk ((measurable_exclusionArrival c p n).comp measurable_fst))
            (measurableSet_stirBwdStrictFuel_eq c hs k (otherSite p x) y)))

/-- Fiber measurability of `stirBwdStrict c s t · x` on countable site spaces. -/
theorem measurableSet_stirBwdStrict_eq [Countable S] (c : S → S → ℝ) (s t : ℝ) (x y : S) :
    MeasurableSet {ω : ExclusionClockSample S | stirBwdStrict c s t ω x = y} := by
  by_cases hst : 0 ≤ s ∧ s ≤ t
  · have heq : {ω : ExclusionClockSample S | stirBwdStrict c s t ω x = y} =
        ({ω | GoodClocksOn c t ω}ᶜ ∩ {ω | x = y}) ∪
        ⋃ K : ℕ, ({ω | HasBwdRingChain c 0 t K x ω}ᶜ ∩
          (fun ω ↦ (ω, t)) ⁻¹' {q : ExclusionClockSample S × ℝ |
            GoodClocksOn c t q.1 ∧ q.2 ≤ t ∧ stirBwdStrictFuel c s q.1 K x q.2 = y}) := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_preimage]
      by_cases hω : GoodClocksOn c t ω
      · simp only [hω, not_true_eq_false, false_and, false_or, true_and, le_rfl]
        refine ⟨fun h ↦ ?_, fun ⟨K, hK, hfuel⟩ ↦
          (stirBwdStrict_eq_fuel hst.1 hst.2 hω
            (not_hasBwdRingChainOpen_of_not hst.1 le_rfl hK)).trans hfuel⟩
        obtain ⟨K, hK⟩ := (hω.2.2 x).2
        exact ⟨K, hK, (stirBwdStrict_eq_fuel hst.1 hst.2 hω
          (not_hasBwdRingChainOpen_of_not hst.1 le_rfl hK)).symm.trans h⟩
      · have hcond : ¬ (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) := fun h ↦ hω h.2.2
        rw [stirBwdStrict, dite_neg' hcond]; simp [hω]
    rw [heq]
    exact ((measurableSet_goodClocksOn c t).compl.inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun K ↦ (measurableSet_hasBwdRingChain c 0 t K x).compl.inter
        ((measurable_id.prodMk measurable_const)
          (measurableSet_stirBwdStrictFuel_eq c hst.1 K x y)))
  · have hcond : ∀ ω, ¬ (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) := fun _ h ↦ hst ⟨h.1, h.2.1⟩
    simp_rw [stirBwdStrict, dite_neg' (hcond _)]; exact MeasurableSet.const _

/-- Fiber measurability of `stirBwd c s t · x` on countable site spaces. -/
theorem measurableSet_stirBwd_eq [Countable S] (c : S → S → ℝ) (s t : ℝ) (x y : S) :
    MeasurableSet {ω : ExclusionClockSample S | stirBwd c s t ω x = y} := by
  by_cases hst : 0 ≤ s ∧ s ≤ t
  · let ringAt (p : S × S) (n : ℕ) : Set (ExclusionClockSample S) :=
      {ω | s < t ∧ IsIncidentTo p x ∧ 0 < c p.1 p.2} ∩ {ω | exclusionArrival c p n ω = t}
    have hringAt : ∀ p n, MeasurableSet (ringAt p n) := fun p n ↦
      (MeasurableSet.const _).inter (measurableSet_eq_fun (measurable_exclusionArrival c p n)
        measurable_const)
    let noAt : Set (ExclusionClockSample S) := (⋃ p : S × S, ⋃ n : ℕ, ringAt p n)ᶜ
    have hnoAt : MeasurableSet noAt :=
      (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun n ↦ hringAt p n).compl
    have heq : {ω : ExclusionClockSample S | stirBwd c s t ω x = y} =
        ({ω | GoodClocksOn c t ω}ᶜ ∩ {ω | x = y}) ∪
        ({ω | GoodClocksOn c t ω} ∩ noAt ∩ {ω | stirBwdStrict c s t ω x = y}) ∪
        ⋃ p : S × S, ⋃ n : ℕ, ({ω | GoodClocksOn c t ω} ∩ ringAt p n ∩
          {ω | stirBwdStrict c s t ω (otherSite p x) = y}) := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_iUnion, noAt, ringAt, not_exists, not_and]
      by_cases hω : GoodClocksOn c t ω
      · rw [stirBwd, dite_pos' (⟨hst.1, hst.2, hω⟩ : 0 ≤ s ∧ s ≤ t ∧ _)]
        simp only [hω, not_true_eq_false, false_and, false_or, true_and]
        by_cases hr : s < t ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p t ω
        · rcases hr with ⟨hlt, p, hi, hring⟩
          rw [swapAt_eq_of_ring hω hst.1 hlt le_rfl hi hring]
          rcases (hasExclusionRing_iff _ _ _ _).mp hring with ⟨hcp, n, hn⟩
          refine ⟨fun h ↦ Or.inr ⟨p, n, ⟨⟨hlt, hi, hcp⟩, hn⟩, h⟩, ?_⟩
          rintro (⟨hno, _⟩ | ⟨q, m, ⟨⟨_, hiq, hcq⟩, hm⟩, h⟩)
          · exact False.elim (hno p n ⟨hlt, hi, hcp⟩ hn)
          · rwa [hω.1 q p t (hst.1.trans_lt hlt) le_rfl
              ((hasExclusionRing_iff _ _ _ _).mpr ⟨hcq, m, hm⟩) hring] at h
        · rw [swapAt_eq_self_of_no_ring hr]
          refine ⟨fun h ↦ Or.inl ⟨fun p n ⟨hlt, hi, hcp⟩ hn ↦
              hr ⟨hlt, p, hi, (hasExclusionRing_iff _ _ _ _).mpr ⟨hcp, n, hn⟩⟩, h⟩, ?_⟩
          rintro (⟨_, h⟩ | ⟨p, n, ⟨⟨hlt, hi, hcp⟩, hn⟩, _⟩)
          · exact h
          · exact False.elim (hr ⟨hlt, p, hi, (hasExclusionRing_iff _ _ _ _).mpr ⟨hcp, n, hn⟩⟩)
      · have hcond : ¬ (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) := fun h ↦ hω h.2.2
        rw [stirBwd, dite_neg' hcond]; simp [hω]
    rw [heq]
    exact (((measurableSet_goodClocksOn c t).compl.inter (MeasurableSet.const _)).union
      (((measurableSet_goodClocksOn c t).inter hnoAt).inter
        (measurableSet_stirBwdStrict_eq c s t x y))).union
      (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun n ↦
        ((measurableSet_goodClocksOn c t).inter (hringAt p n)).inter
          (measurableSet_stirBwdStrict_eq c s t (otherSite p x) y))
  · have hcond : ∀ ω, ¬ (0 ≤ s ∧ s ≤ t ∧ GoodClocksOn c t ω) := fun _ h ↦ hst ⟨h.1, h.2.1⟩
    simp_rw [stirBwd, dite_neg' (hcond _)]; exact MeasurableSet.const _

/-- Measurability of `ω ↦ stirBwd c s t ω x` on countable site spaces. -/
theorem measurable_stirBwd [Countable S] [MeasurableSpace S] (c : S → S → ℝ) (s t : ℝ) (x : S) :
    Measurable (fun ω ↦ stirBwd c s t ω x) :=
  measurable_to_countable' fun y ↦ measurableSet_stirBwd_eq c s t x y

end ShiftTruncMeasurable

/-! ### Part 4: Finite-Volume Stabilization -/
section Stabilization

private lemma exists_finset_stabilize_fuel {c : S → S → ℝ} {T : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) : ∀ (k : ℕ) (x : S), ∃ G : Finset S,
      (∀ p τ, IsIncidentTo p x → 0 < τ → τ ≤ T → HasExclusionRing c p τ ω → p.1 ∈ G ∧ p.2 ∈ G) ∧
      ∀ H : Finset S, G ⊆ H → ∀ u ∈ Set.Icc (0 : ℝ) T,
        stirBwdStrictFuel (truncRate c H) 0 ω k x u = stirBwdStrictFuel c 0 ω k x u
  | 0, x => by
    classical
    let R := (hω.2.1 x).toFinset
    refine ⟨R.biUnion fun q ↦ {q.1.1, q.1.2}, fun p τ hi h0 hτ hr ↦ ?_, fun _ _ _ _ ↦ rfl⟩
    have hq : (p, τ) ∈ R := (hω.2.1 x).mem_toFinset.mpr ⟨hi, h0, hτ, hr⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨(p, τ), hq, by simp⟩,
      Finset.mem_biUnion.mpr ⟨(p, τ), hq, by simp⟩⟩
  | k + 1, x => by
    classical
    let R := (hω.2.1 x).toFinset
    choose Gf hGf using fun q : (S × S) × ℝ ↦ exists_finset_stabilize_fuel hω k (otherSite q.1 x)
    let G : Finset S := (R.biUnion fun q ↦ {q.1.1, q.1.2}) ∪ R.biUnion Gf
    refine ⟨G, fun p τ hi h0 hτ hr ↦ ?_, fun H hGH u hu ↦ ?_⟩
    · have hq : (p, τ) ∈ R := (hω.2.1 x).mem_toFinset.mpr ⟨hi, h0, hτ, hr⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p, τ), hq, by simp⟩),
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p, τ), hq, by simp⟩)⟩
    · have hring_iff : ∀ p τ, IsIncidentTo p x → 0 < τ → τ ≤ T →
          (HasExclusionRing (truncRate c H) p τ ω ↔ HasExclusionRing c p τ ω) :=
        fun p τ hi h0 hτ ↦ ⟨fun h ↦ (hasExclusionRing_of_truncRate h).1, fun hr ↦ by
          have hq : (p, τ) ∈ R := (hω.2.1 x).mem_toFinset.mpr ⟨hi, h0, hτ, hr⟩
          exact hasExclusionRing_truncRate_of_mem
            (hGH (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p, τ), hq, by simp⟩)))
            (hGH (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(p, τ), hq, by simp⟩))) hr⟩
      have hset : incidentRingTimesOpen (truncRate c H) 0 u x ω =
          incidentRingTimesOpen c 0 u x ω := by
        ext τ; simp only [incidentRingTimesOpen, Set.mem_ofPred]
        exact and_congr_right fun h1 ↦ and_congr_right fun h2 ↦
          exists_congr fun p ↦ and_congr_right fun hi ↦ hring_iff p τ hi h1 (h2.le.trans hu.2)
      by_cases hne : (incidentRingTimesOpen c 0 u x ω).Nonempty
      · obtain ⟨τ, p, h1, h2, hi, hr, hmax⟩ := exists_max_open hω le_rfl hu.2 hne
        rw [stirBwdStrictFuel_succ_of_max (goodClocksOn_truncRate hω H) le_rfl hu.2 k h1 h2 hi
            ((hring_iff p τ hi h1 (h2.le.trans hu.2)).mpr hr) (fun σ hσ ↦ hmax σ (hset ▸ hσ)),
          stirBwdStrictFuel_succ_of_max hω le_rfl hu.2 k h1 h2 hi hr hmax]
        have hq : (p, τ) ∈ R := (hω.2.1 x).mem_toFinset.mpr ⟨hi, h1, h2.le.trans hu.2, hr⟩
        exact (hGf (p, τ)).2 H
          ((Finset.subset_biUnion_of_mem Gf hq).trans (Finset.subset_union_right.trans hGH))
          τ ⟨h1.le, h2.le.trans hu.2⟩
      · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
        rw [stirBwdStrictFuel_succ_of_empty k x (hset ▸ hemp),
          stirBwdStrictFuel_succ_of_empty k x hemp]

/-- Uniform finite-volume stabilization of backward stirring on `[0, T]` along any monotone
exhaustion `F n ↑ S`. -/
theorem exists_stabilize_stirBwd_truncRate {c : S → S → ℝ} {F : ℕ → Finset S}
    (hmono : Monotone F) (hexh : ∀ x : S, ∃ n, x ∈ F n) {ω : ExclusionClockSample S}
    (hω : ω ∈ exclusionGoodClocks c) (x : S) {T : ℝ} :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      stirBwd (truncRate c (F n)) 0 t ω x = stirBwd c 0 t ω x := by
  classical
  have hgood := goodClocksOn_of_mem_exclusionGoodClocks hω T
  let R := (hgood.2.1 x).toFinset
  choose Kx hKx using (hgood.2.2 x).2
  choose Gx hGx using exists_finset_stabilize_fuel hgood Kx x
  choose Kq hKq using fun q : (S × S) × ℝ ↦ (hgood.2.2 (otherSite q.1 x)).2
  choose Gq hGq using fun q : (S × S) × ℝ ↦
    exists_finset_stabilize_fuel hgood (Kq q) (otherSite q.1 x)
  let G : Finset S := Gx ∪ R.biUnion Gq
  choose idx hidx using hexh
  refine ⟨G.sup idx, fun n hn t ht ↦ ?_⟩
  have hGN : G ⊆ F (G.sup idx) := fun z hz ↦ hmono (Finset.le_sup hz) (hidx z)
  have hGF : G ⊆ F n := hGN.trans (hmono hn)
  have hGxF : Gx ⊆ F n := Finset.subset_union_left.trans hGF
  have hgood_t := hgood.mono ht.2; have hgood_tn := goodClocksOn_truncRate hgood_t (F n)
  rw [stirBwd, dite_pos' (⟨le_rfl, ht.1, hgood_tn⟩ : 0 ≤ (0 : ℝ) ∧ 0 ≤ t ∧ _),
    stirBwd, dite_pos' (⟨le_rfl, ht.1, hgood_t⟩ : 0 ≤ (0 : ℝ) ∧ 0 ≤ t ∧ _)]
  by_cases hring_t : 0 < t ∧ ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p t ω
  · rcases hring_t with ⟨ht0, p, hi, hr⟩
    have hpG := hGx.1 p t hi ht0 ht.2 hr
    rw [swapAt_eq_of_ring hgood_tn le_rfl ht0 le_rfl hi
          (hasExclusionRing_truncRate_of_mem (hGxF hpG.1) (hGxF hpG.2) hr),
      swapAt_eq_of_ring hgood_t le_rfl ht0 le_rfl hi hr]
    have hq : (p, t) ∈ R := (hgood.2.1 x).mem_toFinset.mpr ⟨hi, ht0, ht.2, hr⟩
    have hK_c := not_hasBwdRingChainOpen_of_not le_rfl ht.2 (hKq (p, t))
    have hK_n : ¬ HasBwdRingChainOpen (truncRate c (F n)) 0 t (Kq (p, t)) (otherSite p x) ω :=
      fun ⟨v, q, τ, hv, hst, hbd, hrr⟩ ↦ hK_c ⟨v, q, τ, hv, hst, hbd,
        fun j ↦ ⟨(hasExclusionRing_of_truncRate (hrr j).1).1, (hrr j).2⟩⟩
    rw [stirBwdStrict_eq_fuel le_rfl ht.1 hgood_tn hK_n,
      stirBwdStrict_eq_fuel le_rfl ht.1 hgood_t hK_c]
    exact (hGq (p, t)).2 (F n)
      ((Finset.subset_biUnion_of_mem Gq hq).trans (Finset.subset_union_right.trans hGF)) t ht
  · rw [swapAt_eq_self_of_no_ring fun ⟨ht0, p, hi, hr⟩ ↦
        hring_t ⟨ht0, p, hi, (hasExclusionRing_of_truncRate hr).1⟩,
      swapAt_eq_self_of_no_ring hring_t]
    have hK_c := not_hasBwdRingChainOpen_of_not le_rfl ht.2 hKx
    have hK_n : ¬ HasBwdRingChainOpen (truncRate c (F n)) 0 t Kx x ω :=
      fun ⟨v, q, τ, hv, hst, hbd, hrr⟩ ↦ hK_c ⟨v, q, τ, hv, hst, hbd,
        fun j ↦ ⟨(hasExclusionRing_of_truncRate (hrr j).1).1, (hrr j).2⟩⟩
    rw [stirBwdStrict_eq_fuel le_rfl ht.1 hgood_tn hK_n,
      stirBwdStrict_eq_fuel le_rfl ht.1 hgood_t hK_c]
    exact hGx.2 (F n) hGxF t ht

end Stabilization

/-! ### Part 5: Local Right/Left Constancy and Single-Bond Jump Decomposition -/
section StirringContinuity

/-- On locally good clocks, `u ↦ stirBwd c 0 u ω x` is locally constant on the right at `t`. -/
theorem stirBwd_eventually_nhdsGT {c : S → S → ℝ} {T : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (x : S) (t : Set.Icc (0 : ℝ) T) :
    ∀ᶠ u : Set.Icc (0 : ℝ) T in 𝓝[>] t, stirBwd c 0 (u : ℝ) ω x = stirBwd c 0 (t : ℝ) ω x := by
  let A : Set ℝ := {τ | (t : ℝ) < τ ∧ τ ≤ T ∧
    ∃ p : S × S, IsIncidentTo p x ∧ HasExclusionRing c p τ ω}
  have hfin : A.Finite := ((hω.2.1 x).image Prod.snd).subset fun τ ⟨h1, h2, p, hi, hr⟩ ↦
    ⟨(p, τ), ⟨hi, t.2.1.trans_lt h1, h2, hr⟩, rfl⟩
  by_cases hne : A.Nonempty
  · set τ₀ := hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)
    have hτ₀ : τ₀ ∈ A := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have hopen : IsOpen {u : Set.Icc (0 : ℝ) T | (u : ℝ) < τ₀} :=
      isOpen_lt continuous_subtype_val continuous_const
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hopen.mem_nhds hτ₀.1)] with u hu_gt hu_lt
    have hlt : (t : ℝ) < (u : ℝ) := hu_gt
    rw [stirBwd_cocycle_of_goodClocksOn (hω.mono u.2.2) le_rfl t.2.1 hlt.le x,
      stirBwd_eq_of_no_ring fun p τ h1 h2 hi hr ↦
        not_lt.mpr (Finset.min'_le _ τ (hfin.mem_toFinset.mpr ⟨h1, h2.trans u.2.2, p, hi, hr⟩))
          (h2.trans_lt hu_lt)]
  · filter_upwards [self_mem_nhdsWithin] with u hu_gt
    have hlt : (t : ℝ) < (u : ℝ) := hu_gt
    rw [stirBwd_cocycle_of_goodClocksOn (hω.mono u.2.2) le_rfl t.2.1 hlt.le x,
      stirBwd_eq_of_no_ring fun p τ h1 h2 hi hr ↦ hne ⟨τ, h1, h2.trans u.2.2, p, hi, hr⟩]

/-- On locally good clocks, `u ↦ stirBwd c 0 u ω x` is locally constant on the left at `t`,
with left limit `stirBwdStrict c 0 t ω x`. -/
theorem stirBwd_eventually_nhdsLT {c : S → S → ℝ} {T : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) (x : S) (t : Set.Icc (0 : ℝ) T) :
    ∀ᶠ u : Set.Icc (0 : ℝ) T in 𝓝[<] t,
      stirBwd c 0 (u : ℝ) ω x = stirBwdStrict c 0 (t : ℝ) ω x := by
  by_cases hne : (incidentRingTimesOpen c 0 (t : ℝ) x ω).Nonempty
  · obtain ⟨τ₀, p, h1, h2, hi, hr, hmax⟩ := exists_max_open hω le_rfl t.2.2 hne
    have hst : stirBwdStrict c 0 (t : ℝ) ω x = stirBwd c 0 τ₀ ω x := by
      rw [stirBwdStrict_eq_step hω le_rfl h1 h2 t.2.2 hi hr hmax,
        stirBwd, dite_pos' (⟨le_rfl, h1.le, hω.mono (h2.le.trans t.2.2)⟩ : 0 ≤ (0 : ℝ) ∧ _),
        swapAt_eq_of_ring hω le_rfl h1 (h2.le.trans t.2.2) hi hr]
    have hopen : IsOpen {u : Set.Icc (0 : ℝ) T | τ₀ < (u : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds h2)] with u hu_lt hu_gt
    have hlt : (u : ℝ) < (t : ℝ) := hu_lt
    rw [hst, stirBwd_cocycle_of_goodClocksOn (hω.mono u.2.2) le_rfl h1.le hu_gt.le x,
      stirBwd_eq_of_no_ring fun q σ hσ1 hσ2 hiq hrq ↦
        not_le.mpr hσ1 (hmax σ ⟨h1.trans hσ1, hσ2.trans_lt hlt, q, hiq, hrq⟩)]
  · have hemp := Set.not_nonempty_iff_eq_empty.mp hne
    filter_upwards [self_mem_nhdsWithin] with u hu_lt
    have hlt : (u : ℝ) < (t : ℝ) := hu_lt
    rw [stirBwdStrict_eq_self_of_empty hemp,
      stirBwd_eq_of_no_ring fun p τ h1 h2 hi hr ↦
        Set.eq_empty_iff_forall_notMem.mp hemp τ ⟨h1, h2.trans_lt hlt, p, hi, hr⟩]

/-- On locally good clocks at any time `t ∈ (0, T]`, either `stirBwd c 0 t ω` coincides with its
left limit `stirBwdStrict c 0 t ω`, or it differs by precomposition with a single-bond swap. -/
theorem stirBwd_jump_eq_or_swap {c : S → S → ℝ} {T : ℝ} {ω : ExclusionClockSample S}
    (hω : GoodClocksOn c T ω) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    (∀ x : S, stirBwd c 0 t ω x = stirBwdStrict c 0 t ω x) ∨
      ∃ u v : S, ∀ x : S,
        stirBwd c 0 t ω x = stirBwdStrict c 0 t ω (@Equiv.swap S (Classical.decEq S) u v x) := by
  classical
  by_cases hring : ∃ p : S × S, HasExclusionRing c p t ω
  · rcases hring with ⟨⟨u, v⟩, hruv⟩
    refine Or.inr ⟨u, v, fun x ↦ ?_⟩
    rw [stirBwd, dite_pos' (⟨le_rfl, ht0.le, hω.mono htT⟩ : 0 ≤ (0 : ℝ) ∧ _)]
    by_cases hi : IsIncidentTo (u, v) x
    · rw [swapAt_eq_of_ring hω le_rfl ht0 htT hi hruv, otherSite_eq_swap (u, v) hi]
    · rw [swapAt_eq_self_of_no_ring fun ⟨_, q, hiq, hrq⟩ ↦
            hi ((hω.1 q (u, v) t ht0 htT hrq hruv) ▸ hiq),
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi ((isIncidentTo_iff _ _).mpr (Or.inl h.symm)))
          (fun h ↦ hi ((isIncidentTo_iff _ _).mpr (Or.inr h.symm)))]
  · refine Or.inl fun x ↦ ?_
    rw [stirBwd, dite_pos' (⟨le_rfl, ht0.le, hω.mono htT⟩ : 0 ≤ (0 : ℝ) ∧ _),
      swapAt_eq_self_of_no_ring fun ⟨_, p, _, hr⟩ ↦ hring ⟨p, hr⟩]

end StirringContinuity
end PaperLib.ProbabilityTheory
end
