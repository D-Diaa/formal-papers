module

public import PaperLib.Probability.EastModel.GraphicalReplay

/-!
# Harris–Swart Graphical Construction of the Infinite-Volume East Model

Constructs the continuous-time infinite-volume East model on $\mathbb{Z}^d$ (`Fin d → ℤ`) via
locally determined chronological replay of `EastSample` clock-ring events inside minimal Swart-good
past balls `eastPastBall x K`, proves exterior splicing and order-convex boundary locality,
establishes exact past-cone-and-time determinism and joint measurability, and defines the
semigroup, evolved measure, zero-occupation time, first update time, persistence probability, and
Condition $(\mathcal{C})$.

## Main declarations

* `eastStabilizeRadius`, `eastGraphicalSpin`, `eastWasUpdatedBy`, `eastGraphicalConfig`:
  locally determined infinite-volume graphical process.
* `eastGraphicalSpin_eq_eastReplay`, `eastWasUpdatedBy_iff_eastReplayUpdated`,
  `eastGraphicalSpin_eq_eastReplayWithExt`, `eastWasUpdatedBy_iff_eastReplayUpdatedWithExt`,
  `eastGraphicalSpin_ext_congr_of_ordConnected`: stabilization, splicing, and boundary locality.
* `eastGraphicalSpin_congr_pastCone_le`, `eastWasUpdatedBy_congr_pastCone_le`,
  `eastGraphicalSpin_of_nonpos`, `eastGraphicalSpin_eq_init_of_not_eastWasUpdatedBy`,
  `eastWasUpdatedBy_mono`, `eastGraphicalSpin_eq_true_of_forall_pastCone`,
  `eastGraphicalSpin_const_true`, `not_eastWasUpdatedBy_const_true`,
  `eastWasUpdatedBy_iff_exists_ring_pred_false`,
  `exists_ring_pred_false_interval_of_eastWasUpdatedBy`: determinism, blocking, and jumps.
* `measurable_eastGraphicalSpin_joint`, `measurable_eastGraphicalSpin_uncurry`,
  `measurable_eastGraphicalSpin_time_sample`, `measurable_eastGraphicalConfig_uncurry`,
  `measurable_eastGraphicalConfig`, `measurableSet_eastWasUpdatedBy_uncurry`,
  `measurableSet_eastWasUpdatedBy`: joint and marginal measurability.
* `eastSemigroup`, `eastEvolvedMeasure`, `eastZeroOccupation`, `eastFirstUpdateTime`,
  `aemeasurable_eastFirstUpdateTime`, `eastPersistence`,
  `eastPersistence_eq_prob_lt_eastFirstUpdateTime`, `SatisfiesEastConditionC`,
  `SatisfiesEastConditionC.measureReal_le`: semigroup, evolved law, occupation time, first update
  time, persistence probability, Condition $(\mathcal{C})$, and non-vacuity witnesses.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory
open scoped ENNReal

/-! ### Infinite-volume graphical process and master properties -/

section GraphicalProcess
variable {d : ℕ}

/-- Minimum cutoff radius `K` at which `¬ HasEastClockChain ω x t K` holds (`0` if none exists). -/
def eastStabilizeRadius (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) : ℕ :=
  @dite ℕ (∃ K : ℕ, ¬ HasEastClockChain ω x t K) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun K ↦ ¬ HasEastClockChain ω x t K) (Classical.decPred _) h) (fun _ ↦ 0)

theorem eastStabilizeRadius_def (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) :
    eastStabilizeRadius ω x t =
      @dite ℕ (∃ K : ℕ, ¬ HasEastClockChain ω x t K) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun K ↦ ¬ HasEastClockChain ω x t K) (Classical.decPred _) h)
        (fun _ ↦ 0) := rfl

/-- When some finite cutoff `K` breaks all causal clock chains from `(x, t)`, `eastStabilizeRadius`
breaks all causal clock chains from `(x, t)`. -/
theorem not_hasEastClockChain_eastStabilizeRadius {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ}
    {t : ℝ} (h : ∃ K : ℕ, ¬ HasEastClockChain ω x t K) :
    ¬ HasEastClockChain ω x t (eastStabilizeRadius ω x t) := by
  classical rw [eastStabilizeRadius_def, dite_eq_left h]
  exact @Nat.find_spec _ (Classical.decPred _) h

/-- Locally determined infinite-volume East-model spin at `(t, x)`: replays inside
`eastPastBall x K` for the least `K` with `IsLocalSwartGood ω x t K` when `0 < t`, else `η x`. -/
def eastGraphicalSpin (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) : Bool :=
  @ite Bool (0 < t) (Classical.propDecidable _)
    (@dite Bool (∃ K : ℕ, IsLocalSwartGood ω x t K) (Classical.propDecidable _)
      (fun h ↦ eastReplay (eastPastBall x (@Nat.find _ (Classical.decPred _) h)) η ω t x)
      (fun _ ↦ η x)) (η x)

theorem eastGraphicalSpin_def (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) :
    eastGraphicalSpin η ω t x =
      @ite Bool (0 < t) (Classical.propDecidable _)
        (@dite Bool (∃ K : ℕ, IsLocalSwartGood ω x t K) (Classical.propDecidable _)
          (fun h ↦ eastReplay (eastPastBall x (@Nat.find _ (Classical.decPred _) h)) η ω t x)
          (fun _ ↦ η x)) (η x) := rfl

/-- Locally determined update event: site `x` received a facilitated update in `(0, t]`. -/
def eastWasUpdatedBy (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) : Prop :=
  0 < t ∧ ∃ (h : ∃ K : ℕ, IsLocalSwartGood ω x t K),
    eastReplayUpdated (eastPastBall x (@Nat.find _ (Classical.decPred _) h)) η ω t x = true

@[grind =] theorem eastWasUpdatedBy_iff (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) :
    eastWasUpdatedBy η ω t x ↔
      0 < t ∧ ∃ (h : ∃ K : ℕ, IsLocalSwartGood ω x t K),
        eastReplayUpdated (eastPastBall x (@Nat.find _ (Classical.decPred _) h)) η ω t x = true :=
  Iff.rfl

theorem eastWasUpdatedBy_def (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) :
    eastWasUpdatedBy η ω t x =
      (0 < t ∧ ∃ (h : ∃ K : ℕ, IsLocalSwartGood ω x t K),
        eastReplayUpdated (eastPastBall x (@Nat.find _ (Classical.decPred _) h)) η ω t x = true) :=
  rfl

/-- Infinite-volume East-model configuration `x ↦ eastGraphicalSpin η ω t x` at time `t`. -/
def eastGraphicalConfig (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    (Fin d → ℤ) → Bool := fun x ↦ eastGraphicalSpin η ω t x

theorem eastGraphicalConfig_def (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    eastGraphicalConfig η ω t = fun x ↦ eastGraphicalSpin η ω t x := rfl

@[simp, grind =] theorem eastGraphicalConfig_apply (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (t : ℝ) (x : Fin d → ℤ) :
    eastGraphicalConfig η ω t x = eastGraphicalSpin η ω t x := rfl

/-- For `t ≤ 0`, `eastGraphicalSpin η ω t x = η x`. -/
theorem eastGraphicalSpin_of_nonpos (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : t ≤ 0) (x : Fin d → ℤ) : eastGraphicalSpin η ω t x = η x := by
  classical rw [eastGraphicalSpin_def, ite_eq_right (not_lt.mpr ht)]

/-- For `t ≤ 0`, no site has been updated (`¬ eastWasUpdatedBy η ω t x`). -/
theorem not_eastWasUpdatedBy_of_nonpos (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : t ≤ 0) (x : Fin d → ℤ) : ¬ eastWasUpdatedBy η ω t x :=
  fun h ↦ not_lt.mpr ht h.1

/-- Under `IsLocalSwartGood ω x t K` and `HasGoodClocksOn R ω t` for `R ⊇ eastPastBall x K`,
`eastGraphicalSpin η ω t x` agrees with `eastReplay R η ω t x`. -/
theorem eastGraphicalSpin_eq_eastReplay_of_isLocalSwartGood {R : Finset (Fin d → ℤ)}
    {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hloc : IsLocalSwartGood ω x t K) (hR : HasGoodClocksOn R ω t) (hsub : eastPastBall x K ⊆ R) :
    eastGraphicalSpin η ω t x = eastReplay R η ω t x := by
  by_cases ht : 0 < t
  · classical have hex : ∃ K' : ℕ, IsLocalSwartGood ω x t K' := ⟨K, hloc⟩
    rw [eastGraphicalSpin_def, ite_eq_left ht, dite_eq_left hex, eastReplay_def, eastReplay_def]
    exact (eastReplayWithExt_congr_causal (ext₁ := fun _ y ↦ η y) (ext₂ := fun _ y ↦ η y) (η := η)
      le_rfl (@Nat.find_spec _ (Classical.decPred _) hex).2 hR (Finset.Subset.refl _)
      ((eastPastBall_mono x (@Nat.find_min' _ (Classical.decPred _) hex K hloc)).trans hsub)
      (@Nat.find_spec _ (Classical.decPred _) hex).1).1
  · rw [eastGraphicalSpin_of_nonpos η ω (not_lt.mp ht), eastReplay_of_nonpos R η ω (not_lt.mp ht)]

/-- Under `IsLocalSwartGood ω x t K` and `HasGoodClocksOn R ω t` for `R ⊇ eastPastBall x K`,
`eastWasUpdatedBy η ω t x` is equivalent to `eastReplayUpdated R η ω t x = true`. -/
theorem eastWasUpdatedBy_iff_eastReplayUpdated_of_isLocalSwartGood {R : Finset (Fin d → ℤ)}
    {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hloc : IsLocalSwartGood ω x t K) (hR : HasGoodClocksOn R ω t) (hsub : eastPastBall x K ⊆ R) :
    eastWasUpdatedBy η ω t x ↔ eastReplayUpdated R η ω t x = true := by
  by_cases ht : 0 < t
  · classical have hex : ∃ K' : ℕ, IsLocalSwartGood ω x t K' := ⟨K, hloc⟩
    have heq := (eastReplayWithExt_congr_causal (ext₁ := fun _ y ↦ η y) (ext₂ := fun _ y ↦ η y)
      (η := η) le_rfl (@Nat.find_spec _ (Classical.decPred _) hex).2 hR (Finset.Subset.refl _)
      ((eastPastBall_mono x (@Nat.find_min' _ (Classical.decPred _) hex K hloc)).trans hsub)
      (@Nat.find_spec _ (Classical.decPred _) hex).1).2
    rw [← eastReplayUpdated_def, ← eastReplayUpdated_def] at heq
    exact ⟨fun ⟨_, _, hu⟩ ↦ heq ▸ hu, fun hu ↦ ⟨ht, hex, heq.symm ▸ hu⟩⟩
  · rw [eastReplayUpdated_of_nonpos R η ω (not_lt.mp ht)]
    exact ⟨fun h ↦ (ht h.1).elim, fun h ↦ by simp at h⟩

/-- Agreement of `eastGraphicalSpin` with `eastReplay R` under `IsGoodClockConfig ω`. -/
theorem eastGraphicalSpin_eq_eastReplay {R : Finset (Fin d → ℤ)} {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hgood : IsGoodClockConfig ω) (hnc : ¬ HasEastClockChain ω x t K)
    (hsub : eastPastBall x K ⊆ R) : eastGraphicalSpin η ω t x = eastReplay R η ω t x :=
  eastGraphicalSpin_eq_eastReplay_of_isLocalSwartGood
    ⟨hnc, hgood.hasGoodClocksOn _ t⟩ (hgood.hasGoodClocksOn R t) hsub

/-- Agreement of `eastWasUpdatedBy` with `eastReplayUpdated R` under `IsGoodClockConfig ω`. -/
theorem eastWasUpdatedBy_iff_eastReplayUpdated {R : Finset (Fin d → ℤ)} {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hgood : IsGoodClockConfig ω) (hnc : ¬ HasEastClockChain ω x t K)
    (hsub : eastPastBall x K ⊆ R) :
    eastWasUpdatedBy η ω t x ↔ eastReplayUpdated R η ω t x = true :=
  eastWasUpdatedBy_iff_eastReplayUpdated_of_isLocalSwartGood
    ⟨hnc, hgood.hasGoodClocksOn _ t⟩ (hgood.hasGoodClocksOn R t) hsub

private def eastCoverRegion (Λ : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    Finset (Fin d → ℤ) :=
  (Λ ∪ Λ.biUnion eastPredecessors).biUnion fun u ↦ eastPastBall u (eastStabilizeRadius ω u t)

private theorem eastCoverRegion_spec {Λ : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) (t : ℝ) :
    Λ ⊆ eastCoverRegion Λ ω t ∧
    (∀ u ∈ Λ, ∀ z ∈ eastPredecessors u, z ∈ eastCoverRegion Λ ω t) ∧
    (∀ u ∈ Λ ∪ Λ.biUnion eastPredecessors, ∀ s ≤ t, ∀ η : (Fin d → ℤ) → Bool,
      eastGraphicalSpin η ω s u = eastReplay (eastCoverRegion Λ ω t) η ω s u ∧
      (eastWasUpdatedBy η ω s u ↔ eastReplayUpdated (eastCoverRegion Λ ω t) η ω s u = true)) := by
  have hsub : ∀ u ∈ Λ ∪ Λ.biUnion eastPredecessors,
      eastPastBall u (eastStabilizeRadius ω u t) ⊆ eastCoverRegion Λ ω t := fun u hu ↦
    Finset.subset_biUnion_of_mem (fun v ↦ eastPastBall v (eastStabilizeRadius ω v t)) hu
  refine ⟨fun u hu ↦ hsub u (Finset.mem_union_left _ hu) (self_mem_eastPastBall u _),
    fun u hu z hz ↦ hsub z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hz⟩))
      (self_mem_eastPastBall z _), fun u hu s hs η ↦ ?_⟩
  have hnc : ¬ HasEastClockChain ω u s (eastStabilizeRadius ω u t) := fun h ↦
    not_hasEastClockChain_eastStabilizeRadius (hswart.2 u t) (hasEastClockChain_mono_time hs h)
  exact ⟨eastGraphicalSpin_eq_eastReplay hswart.1 hnc (hsub u hu),
    eastWasUpdatedBy_iff_eastReplayUpdated hswart.1 hnc (hsub u hu)⟩

private theorem replay_filter_splicing {Λ R : Finset (Fin d → ℤ)} {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {t : ℝ} (hgood : IsGoodClockConfig ω) (hsub : Λ ⊆ R)
    (hpred : ∀ u ∈ Λ, ∀ z ∈ eastPredecessors u, z ∈ R)
    (hstab : ∀ u ∈ Λ, ∀ z ∈ eastPredecessors u, ∀ s ≤ t,
      eastGraphicalSpin η ω s z = eastReplay R η ω s z) :
    ∀ u ∈ Λ,
      eastReplayWithExt Λ (fun s y ↦ eastGraphicalSpin η ω s y) η ω t u = eastReplay R η ω t u ∧
      eastReplayUpdatedWithExt Λ (fun s y ↦ eastGraphicalSpin η ω s y) η ω t u =
        eastReplayUpdated R η ω t u := by
  have hGR := hgood.hasGoodClocksOn R t
  have hfilter := eastRingList_filter_region hsub hGR
  let ext : ℝ → (Fin d → ℤ) → Bool := fun s y ↦ eastGraphicalSpin η ω s y
  have hpref : ∀ L suff : List (ℝ × (Fin d → ℤ) × ℕ), L ++ suff = eastRingList R ω t →
      ∀ u ∈ Λ,
        (replayRingListWithExt Λ ext η ω (L.filter (fun e ↦ decide (e.2.1 ∈ Λ)))).1 u =
          (replayRingListWithExt R (fun _ y ↦ η y) η ω L).1 u ∧
        (replayRingListWithExt Λ ext η ω (L.filter (fun e ↦ decide (e.2.1 ∈ Λ)))).2 u =
          (replayRingListWithExt R (fun _ y ↦ η y) η ω L).2 u := by
    intro L; refine List.reverseRecOn L (fun _ _ _ _ ↦ ⟨rfl, rfl⟩) fun L e ih suff hcat ↦ ?_
    have hIH := ih (e :: suff) (by simpa [List.append_assoc] using hcat)
    set stΛ := replayRingListWithExt Λ ext η ω (L.filter (fun a ↦ decide (a.2.1 ∈ Λ)))
    set stR := replayRingListWithExt R (fun _ y ↦ η y) η ω L
    have hstepR : replayRingListWithExt R (fun _ y ↦ η y) η ω (L ++ [e]) =
        replayRingStepWithExt R (fun _ y ↦ η y) ω stR e := by simp [replayRingListWithExt_def, stR]
    by_cases hy : e.2.1 ∈ Λ
    · have he_mem : e ∈ eastRingList R ω t := by rw [← hcat]; simp
      have he_le : e.1 ≤ t := (mem_eastRingList_iff.mp he_mem).2.2.2.2
      have hfac :
          (∃ z ∈ eastPredecessors e.2.1, (if z ∈ Λ then stΛ.1 z else ext e.1 z) = false) ↔
          (∃ z ∈ eastPredecessors e.2.1, (if z ∈ R then stR.1 z else η z) = false) :=
        exists_congr fun z ↦ and_congr_right fun hz ↦ by
          have hzR := hpred e.2.1 hy z hz
          by_cases hzΛ : z ∈ Λ
          · simp [hzΛ, hzR, (hIH z hzΛ).1]
          · have hze : z ≠ e.2.1 := fun h ↦ self_notMem_eastPredecessors e.2.1 (h ▸ hz)
            have hext : ext e.1 z = stR.1 z := by
              rw [show ext e.1 z = eastGraphicalSpin η ω e.1 z from rfl,
                hstab e.2.1 hy z hz e.1 he_le, eastReplay_def, eastReplayWithExt_def,
                eastRingList_split_prefix hGR hcat, replayRingListWithExt_def, List.foldl_append]
              exact (replayStep_of_ne R (fun _ y ↦ η y) ω stR e hze).1
            simp [hzΛ, hzR, hext]
      intro u hu
      rw [show replayRingListWithExt Λ ext η ω ((L ++ [e]).filter (fun a ↦ decide (a.2.1 ∈ Λ))) =
          replayRingStepWithExt Λ ext ω stΛ e from by
            simp [replayRingListWithExt_def, List.filter_append, hy, stΛ],
        hstepR, replayRingStepWithExt_def, replayRingStepWithExt_def]
      by_cases hf : ∃ z ∈ eastPredecessors e.2.1, (if z ∈ Λ then stΛ.1 z else ext e.1 z) = false
      · rw [ite_eq_left hf, ite_eq_left (hfac.mp hf)]
        by_cases hue : u = e.2.1
        · subst hue; simp
        · dsimp only
          rw [setCoord_of_ne _ _ hue, setCoord_of_ne _ _ hue, setCoord_of_ne _ _ hue,
            setCoord_of_ne _ _ hue]
          exact hIH u hu
      · rw [ite_eq_right hf, ite_eq_right (fun h ↦ hf (hfac.mpr h))]; exact hIH u hu
    · intro u hu; have hne : u ≠ e.2.1 := fun h ↦ hy (h ▸ hu)
      rw [show (L ++ [e]).filter (fun a ↦ decide (a.2.1 ∈ Λ)) =
          L.filter (fun a ↦ decide (a.2.1 ∈ Λ)) from by simp [List.filter_append, hy], hstepR,
        (replayStep_of_ne R _ ω stR e hne).1, (replayStep_of_ne R _ ω stR e hne).2]
      exact hIH u hu
  intro u hu
  simpa only [eastReplayWithExt_def, eastReplayUpdatedWithExt_def, eastReplay_def,
    eastReplayUpdated_def, hfilter] using hpref (eastRingList R ω t) [] (List.append_nil _) u hu

/-- **Exterior splicing theorem for spins**: on any Swart-good sample `ω` and any finite `Λ`,
`eastGraphicalSpin` inside `Λ` equals `eastReplayWithExt Λ` driven by the external trajectory. -/
theorem eastGraphicalSpin_eq_eastReplayWithExt {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) (Λ : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (t : ℝ) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    eastGraphicalSpin η ω t x =
      eastReplayWithExt Λ (fun s y ↦ eastGraphicalSpin η ω s y) η ω t x := by
  obtain ⟨hsub, hpred, hstab⟩ := eastCoverRegion_spec hswart t
  exact (hstab x (Finset.mem_union_left _ hx) t le_rfl η).1.trans
    (replay_filter_splicing hswart.1 hsub hpred (fun u hu z hz s hs ↦
      (hstab z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hz⟩)) s hs η).1)
      x hx).1.symm

/-- **Exterior splicing theorem for update flags**: on any Swart-good sample `ω` and finite `Λ`,
`eastWasUpdatedBy` inside `Λ` is equivalent to `eastReplayUpdatedWithExt Λ`. -/
theorem eastWasUpdatedBy_iff_eastReplayUpdatedWithExt {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) (Λ : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (t : ℝ) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    eastWasUpdatedBy η ω t x ↔
      eastReplayUpdatedWithExt Λ (fun s y ↦ eastGraphicalSpin η ω s y) η ω t x = true := by
  obtain ⟨hsub, hpred, hstab⟩ := eastCoverRegion_spec hswart t
  rw [(hstab x (Finset.mem_union_left _ hx) t le_rfl η).2,
    (replay_filter_splicing hswart.1 hsub hpred (fun u hu z hz s hs ↦
      (hstab z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hz⟩)) s hs η).1)
      x hx).2]

/-- **Exact past-cone-and-time determinism for `eastGraphicalSpin`** (unconditional for all `ω`). -/
theorem eastGraphicalSpin_congr_pastCone_le {η₁ η₂ : (Fin d → ℤ) → Bool}
    {ω₁ ω₂ : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ}
    (hη : ∀ y ∈ eastPastCone x, η₁ y = η₂ y)
    (hclock_le : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t ↔ eastClockTime ω₂ y n ≤ t)
    (hclock_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastClockTime ω₁ y n = eastClockTime ω₂ y n)
    (hmark_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastProposedSpin ω₁ y n = eastProposedSpin ω₂ y n) :
    eastGraphicalSpin η₁ ω₁ t x = eastGraphicalSpin η₂ ω₂ t x := by
  classical
  have hloc (K : ℕ) : IsLocalSwartGood ω₁ x t K ↔ IsLocalSwartGood ω₂ x t K :=
    isLocalSwartGood_iff_of_pastCone_le hclock_le hclock_eq
  rw [eastGraphicalSpin_def, eastGraphicalSpin_def]; by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]; by_cases h1 : ∃ K : ℕ, IsLocalSwartGood ω₁ x t K
    · have h2 : ∃ K : ℕ, IsLocalSwartGood ω₂ x t K := let ⟨K, hK⟩ := h1; ⟨K, (hloc K).mp hK⟩
      have hfind : @Nat.find _ (Classical.decPred _) h1 = @Nat.find _ (Classical.decPred _) h2 := by
        refine le_antisymm ?_ ?_
        · exact @Nat.find_min' _ (Classical.decPred _) h1 _
            ((hloc _).mpr (@Nat.find_spec _ (Classical.decPred _) h2))
        · exact @Nat.find_min' _ (Classical.decPred _) h2 _
            ((hloc _).mp (@Nat.find_spec _ (Classical.decPred _) h1))
      rw [dite_eq_left h1, dite_eq_left h2, ← hfind]
      exact (eastReplay_congr_pastBall_le hη hclock_le hclock_eq hmark_eq x
        (self_mem_eastPastBall x _)).1
    · rw [dite_eq_right h1, dite_eq_right fun ⟨K, hK⟩ ↦ h1 ⟨K, (hloc K).mpr hK⟩]
      exact hη x fun _ ↦ le_rfl
  · simp only [ht, ↓reduceIte]; exact hη x fun _ ↦ le_rfl

/-- **Exact past-cone-and-time determinism for `eastWasUpdatedBy`** (unconditional for all `ω`). -/
theorem eastWasUpdatedBy_congr_pastCone_le {η₁ η₂ : (Fin d → ℤ) → Bool}
    {ω₁ ω₂ : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ}
    (hη : ∀ y ∈ eastPastCone x, η₁ y = η₂ y)
    (hclock_le : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t ↔ eastClockTime ω₂ y n ≤ t)
    (hclock_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastClockTime ω₁ y n = eastClockTime ω₂ y n)
    (hmark_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastProposedSpin ω₁ y n = eastProposedSpin ω₂ y n) :
    eastWasUpdatedBy η₁ ω₁ t x ↔ eastWasUpdatedBy η₂ ω₂ t x := by
  classical
  have hloc (K : ℕ) : IsLocalSwartGood ω₁ x t K ↔ IsLocalSwartGood ω₂ x t K :=
    isLocalSwartGood_iff_of_pastCone_le hclock_le hclock_eq
  rw [eastWasUpdatedBy_def, eastWasUpdatedBy_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, hu⟩ ↦ ?_, fun ⟨h2, hu⟩ ↦ ?_⟩
  · have h2 : ∃ K : ℕ, IsLocalSwartGood ω₂ x t K := let ⟨K, hK⟩ := h1; ⟨K, (hloc K).mp hK⟩
    have hfind : @Nat.find _ (Classical.decPred _) h1 = @Nat.find _ (Classical.decPred _) h2 :=
      le_antisymm
        (@Nat.find_min' _ (Classical.decPred _) h1 _
          ((hloc _).mpr (@Nat.find_spec _ (Classical.decPred _) h2)))
        (@Nat.find_min' _ (Classical.decPred _) h2 _
          ((hloc _).mp (@Nat.find_spec _ (Classical.decPred _) h1)))
    refine ⟨h2, ?_⟩
    rw [← hfind]; exact (eastReplay_congr_pastBall_le hη hclock_le hclock_eq hmark_eq x
      (self_mem_eastPastBall x _)).2 ▸ hu
  · have h1 : ∃ K : ℕ, IsLocalSwartGood ω₁ x t K := let ⟨K, hK⟩ := h2; ⟨K, (hloc K).mpr hK⟩
    have hfind : @Nat.find _ (Classical.decPred _) h1 = @Nat.find _ (Classical.decPred _) h2 :=
      le_antisymm
        (@Nat.find_min' _ (Classical.decPred _) h1 _
          ((hloc _).mpr (@Nat.find_spec _ (Classical.decPred _) h2)))
        (@Nat.find_min' _ (Classical.decPred _) h2 _
          ((hloc _).mp (@Nat.find_spec _ (Classical.decPred _) h1)))
    refine ⟨h1, ?_⟩
    rw [hfind]; exact (eastReplay_congr_pastBall_le hη hclock_le hclock_eq hmark_eq x
      (self_mem_eastPastBall x _)).2.symm ▸ hu

/-- **Order-convex boundary locality**: for order-connected `Λ`, if `x ∈ Λ` and
`y ∈ eastPredecessors x` lies outside `Λ`, `eastGraphicalSpin η ω t y` depends only on `Λᶜ`. -/
theorem eastGraphicalSpin_ext_congr_of_ordConnected {Λ : Finset (Fin d → ℤ)}
    (hΛ : Set.OrdConnected (Λ : Set (Fin d → ℤ))) {x y : Fin d → ℤ} (hx : x ∈ Λ)
    (hy : y ∈ eastPredecessors x) (hy_out : y ∉ Λ) {η₁ η₂ : (Fin d → ℤ) → Bool}
    {ω₁ ω₂ : EastSample (Fin d → ℤ)} {t : ℝ}
    (hη : ∀ z ∉ Λ, η₁ z = η₂ z) (hclock : ∀ z ∉ Λ, ω₁.1 z = ω₂.1 z)
    (hmark : ∀ z ∉ Λ, ω₁.2 z = ω₂.2 z) :
    eastGraphicalSpin η₁ ω₁ t y = eastGraphicalSpin η₂ ω₂ t y := by
  have hout : ∀ z ∈ eastPastCone y, z ∉ Λ := fun z hz hmem ↦
    Set.disjoint_left.mp (disjoint_eastPastCone_of_ordConnected hΛ hx hy hy_out) hz
      (Finset.mem_coe.mpr hmem)
  exact eastGraphicalSpin_congr_pastCone_le (fun z hz ↦ hη z (hout z hz))
    (fun z hz n ↦ by simp [eastClockTime_def, hclock z (hout z hz)])
    (fun z hz n _ ↦ by simp [eastClockTime_def, hclock z (hout z hz)])
    (fun z hz n _ ↦ by simp [eastProposedSpin_def, hmark z (hout z hz)])

/-- If site `x` was not updated by time `t`, its spin equals its initial spin `η x`. -/
theorem eastGraphicalSpin_eq_init_of_not_eastWasUpdatedBy {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {t : ℝ} {x : Fin d → ℤ} (hnot : ¬ eastWasUpdatedBy η ω t x) :
    eastGraphicalSpin η ω t x = η x := by
  classical rw [eastGraphicalSpin_def]; by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]; by_cases hex : ∃ K : ℕ, IsLocalSwartGood ω x t K
    · rw [dite_eq_left hex, eastReplay_def, eastReplayWithExt_def]
      refine replayRingListWithExt_eq_init_of_not_updated (Bool.eq_false_iff.mpr fun hv ↦ ?_)
      rw [← eastReplayUpdatedWithExt_def, ← eastReplayUpdated_def] at hv
      exact hnot ⟨ht, hex, hv⟩
    · rw [dite_eq_right hex]
  · simp [ht]

/-- Monotonicity in time of `eastWasUpdatedBy` on Swart-good samples. -/
theorem eastWasUpdatedBy_mono {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) {s t : ℝ} (hst : s ≤ t) {x : Fin d → ℤ}
    (hu : eastWasUpdatedBy η ω s x) : eastWasUpdatedBy η ω t x := by
  obtain ⟨K, hK⟩ := hswart.2 x t
  have hnc_s : ¬ HasEastClockChain ω x s K := fun h ↦ hK (hasEastClockChain_mono_time hst h)
  rw [eastWasUpdatedBy_iff_eastReplayUpdated hswart.1 hnc_s (Finset.Subset.refl _)] at hu
  rw [eastWasUpdatedBy_iff_eastReplayUpdated hswart.1 hK (Finset.Subset.refl _)]
  obtain ⟨suff, hcat, _⟩ := eastRingList_eq_append_of_le (hswart.1.hasGoodClocksOn _ t) hst
  rw [eastReplayUpdated_def, eastReplayUpdatedWithExt_def, hcat, replayRingListWithExt_def,
    List.foldl_append]
  rw [eastReplayUpdated_def, eastReplayUpdatedWithExt_def, replayRingListWithExt_def] at hu
  exact foldl_replayStep_updated_mono _ (fun _ y ↦ η y) ω _ suff hu

/-- All-ones blocking on the past cone (unconditionally for every `ω`). -/
theorem eastGraphicalSpin_eq_true_of_forall_pastCone {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} (hη : ∀ y ∈ eastPastCone x, η y = true)
    (t : ℝ) : eastGraphicalSpin η ω t x = true := by
  classical rw [eastGraphicalSpin_def]; by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]; by_cases hex : ∃ K : ℕ, IsLocalSwartGood ω x t K
    · rw [dite_eq_left hex, eastReplay_def, eastReplayWithExt_def]
      exact (replay_all_true_on_pastCone (ω := ω) hη (eastRingList _ ω t)
        (fun _ he ↦ (mem_eastRingList_iff.mp he).1) x (self_mem_eastPastBall x _)).1
    · rw [dite_eq_right hex]; exact hη x fun _ ↦ le_rfl
  · simp only [ht, ↓reduceIte]; exact hη x fun _ ↦ le_rfl

/-- If `η` is identically `true` on `eastPastCone x`, then `x` is never updated. -/
theorem not_eastWasUpdatedBy_of_forall_pastCone {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} (hη : ∀ y ∈ eastPastCone x, η y = true)
    (t : ℝ) : ¬ eastWasUpdatedBy η ω t x := by
  rintro ⟨_, hex, hu⟩
  have hf := (replay_all_true_on_pastCone (ω := ω) (K := @Nat.find _ (Classical.decPred _) hex) hη
    (eastRingList _ ω t) (fun _ he ↦ (mem_eastRingList_iff.mp he).1) x
    (self_mem_eastPastBall x _)).2
  rw [eastReplayUpdated_def, eastReplayUpdatedWithExt_def] at hu; simp [hf] at hu

@[simp] theorem eastGraphicalSpin_const_true (ω : EastSample (Fin d → ℤ)) (t : ℝ) (x : Fin d → ℤ) :
    eastGraphicalSpin (fun _ ↦ true) ω t x = true :=
  eastGraphicalSpin_eq_true_of_forall_pastCone (fun _ _ ↦ rfl) t

@[simp] theorem not_eastWasUpdatedBy_const_true (ω : EastSample (Fin d → ℤ)) (t : ℝ)
    (x : Fin d → ℤ) : ¬ eastWasUpdatedBy (fun _ ↦ true) ω t x :=
  not_eastWasUpdatedBy_of_forall_pastCone (fun _ _ ↦ rfl) t

/-- **Exact jump/update characterization at ring times**: on a Swart-good sample `ω`, site `x` is
updated by time `t` iff some ring `n` of `x` in `(0, t]` sees a predecessor `y` with spin `false`.
-/
theorem eastWasUpdatedBy_iff_exists_ring_pred_false {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} (hswart : IsSwartGoodSample ω) {t : ℝ} {x : Fin d → ℤ} :
    eastWasUpdatedBy η ω t x ↔
      ∃ n : ℕ, 0 < eastClockTime ω x n ∧ eastClockTime ω x n ≤ t ∧
        ∃ y ∈ eastPredecessors x, eastGraphicalSpin η ω (eastClockTime ω x n) y = false := by
  set R := eastCoverRegion ({x} : Finset (Fin d → ℤ)) ω t
  obtain ⟨hsub, hpred, hstab⟩ := eastCoverRegion_spec hswart t
  have hxR : x ∈ R := hsub (Finset.mem_singleton_self x)
  have hGR := hswart.1.hasGoodClocksOn R t
  have hspin_y : ∀ y ∈ eastPredecessors x, ∀ n : ℕ, eastClockTime ω x n ≤ t →
      ∀ pref suff : List (ℝ × (Fin d → ℤ) × ℕ),
        pref ++ [(eastClockTime ω x n, x, n)] ++ suff = eastRingList R ω t →
        eastGraphicalSpin η ω (eastClockTime ω x n) y =
          (replayRingListWithExt R (fun _ u ↦ η u) η ω pref).1 y := by
    intro y hy n hle pref suff hcat
    have hyx : y ≠ x := fun h ↦ self_notMem_eastPredecessors x (h ▸ hy)
    rw [(hstab y (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self x, hy⟩)) _ hle η).1,
      eastReplay_def, eastReplayWithExt_def, eastRingList_split_prefix hGR hcat,
      replayRingListWithExt_def, List.foldl_append]
    exact (replayStep_of_ne R (fun _ u ↦ η u) ω _ (eastClockTime ω x n, x, n) hyx).1
  rw [(hstab x (Finset.mem_union_left _ (Finset.mem_singleton_self x)) t le_rfl η).2]
  constructor
  · intro hu
    rw [eastReplayUpdated_def, eastReplayUpdatedWithExt_def] at hu
    have hex : ∀ L suff : List (ℝ × (Fin d → ℤ) × ℕ), L ++ suff = eastRingList R ω t →
        (replayRingListWithExt R (fun _ u ↦ η u) η ω L).2 x = true →
        ∃ (e : ℝ × (Fin d → ℤ) × ℕ) (pref suff' : List (ℝ × (Fin d → ℤ) × ℕ)),
          e.2.1 = x ∧ pref ++ [e] ++ suff' = eastRingList R ω t ∧
          ∃ y ∈ eastPredecessors x,
            (replayRingListWithExt R (fun _ u ↦ η u) η ω pref).1 y = false := by
      intro L; refine List.reverseRecOn L (fun _ _ h ↦ by simp at h) fun L e ih suff hcat htrue ↦ ?_
      by_cases hprev : (replayRingListWithExt R (fun _ u ↦ η u) η ω L).2 x = true
      · exact ih (e :: suff) (by simpa [List.append_assoc] using hcat) hprev
      · rw [show replayRingListWithExt R (fun _ u ↦ η u) η ω (L ++ [e]) =
            replayRingStepWithExt R (fun _ u ↦ η u) ω
              (replayRingListWithExt R (fun _ u ↦ η u) η ω L) e from by
            simp [replayRingListWithExt_def]] at htrue
        by_cases hex' : x = e.2.1
        · rw [replayRingStepWithExt_def] at htrue; split_ifs at htrue with hf
          · rcases hf with ⟨y, hy, hyf⟩; have hy' : y ∈ eastPredecessors x := hex' ▸ hy
            have hyR := hpred x (Finset.mem_singleton_self x) y hy'
            rw [ite_eq_left hyR] at hyf; exact ⟨e, L, suff, hex'.symm, hcat, y, hy', hyf⟩
          · exact (hprev htrue).elim
        · exact (hprev ((replayStep_of_ne R _ ω _ e hex').2 ▸ htrue)).elim
    obtain ⟨⟨s', x', n⟩, pref, suff, hx', hcat, y, hy, hyf⟩ :=
      hex (eastRingList R ω t) [] (List.append_nil _) hu
    dsimp only at hx'; subst x'
    have he_mem : (s', x, n) ∈ eastRingList R ω t := by rw [← hcat]; simp
    rcases mem_eastRingList_iff.mp he_mem with ⟨_, _, hs_eq, hpos, hle⟩
    dsimp only at hs_eq hpos hle; subst s'
    exact ⟨n, hpos, hle, y, hy, (hspin_y y hy n hle pref suff hcat) ▸ hyf⟩
  · rintro ⟨n, hpos, hle, y, hy, hyf⟩
    let e : ℝ × (Fin d → ℤ) × ℕ := (eastClockTime ω x n, x, n)
    have hsplit := list_split_of_pairwise_lt hGR.pairwise_lt
      ((mem_eastRingList_of_good hGR (e := e)).mpr ⟨hxR, rfl, hpos, hle⟩)
    set pref := (eastRingList R ω t).filter
      (fun a ↦ @decide (a.1 < e.1) (Classical.propDecidable _))
    set suff := (eastRingList R ω t).filter
      (fun a ↦ @decide (e.1 < a.1) (Classical.propDecidable _))
    have hsp := hspin_y y hy n hle pref suff hsplit.symm
    have hfac : ∃ z ∈ eastPredecessors e.2.1,
        (if z ∈ R then (replayRingListWithExt R (fun _ u ↦ η u) η ω pref).1 z else η z) = false :=
      ⟨y, hy, by rw [ite_eq_left (hpred x (Finset.mem_singleton_self x) y hy), ← hsp, hyf]⟩
    rw [eastReplayUpdated_def, eastReplayUpdatedWithExt_def, hsplit, replayRingListWithExt_def,
      List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine foldl_replayStep_updated_mono R (fun _ u ↦ η u) ω _ suff ?_
    rw [← replayRingListWithExt_def, replayRingStepWithExt_def, ite_eq_left hfac]
    exact setCoord_same _ _ _

/-- Strong jump witness corollary: when `eastWasUpdatedBy η ω t x` holds on a Swart-good sample `ω`,
there is a ring `n` of `x` in `(0, t]` (`s' := eastClockTime ω x n`) and predecessor `y` with
`eastGraphicalSpin η ω s' y = false`, an earlier `s ∈ Set.Ico 0 s'` with spin `false`, and either
`η y = false` or `eastWasUpdatedBy η ω s' y`. -/
theorem exists_ring_pred_false_interval_of_eastWasUpdatedBy {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} (hswart : IsSwartGoodSample ω) {t : ℝ} {x : Fin d → ℤ}
    (hu : eastWasUpdatedBy η ω t x) :
    ∃ n : ℕ, 0 < eastClockTime ω x n ∧ eastClockTime ω x n ≤ t ∧
      ∃ y ∈ eastPredecessors x, eastGraphicalSpin η ω (eastClockTime ω x n) y = false ∧
        (∃ s ∈ Set.Ico 0 (eastClockTime ω x n), eastGraphicalSpin η ω s y = false) ∧
        (η y = false ∨ eastWasUpdatedBy η ω (eastClockTime ω x n) y) := by
  classical
  obtain ⟨n, hpos, hle, y, hy, hyf⟩ := (eastWasUpdatedBy_iff_exists_ring_pred_false hswart).mp hu
  set s' := eastClockTime ω x n; obtain ⟨K, hK⟩ := hswart.2 y s'; set R := eastPastBall y K
  let S : Finset ℝ := insert 0 (((eastRingList R ω s').map Prod.fst).toFinset.filter (· < s'))
  let m : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hm_ge : 0 ≤ m := Finset.le_max' S 0 (Finset.mem_insert_self _ _)
  have hm_lt : m < s' := (Finset.max'_lt_iff S _).mpr fun r hr ↦
    (Finset.mem_insert.mp hr).elim (· ▸ hpos) fun hr' ↦ (Finset.mem_filter.mp hr').2
  let s := (m + s') / 2
  have hs_lt : s < s' := by dsimp only [s]; linarith
  have hs_nonneg : 0 ≤ s := by dsimp only [s]; linarith
  have hlist_eq : eastRingList R ω s = eastRingList R ω s' :=
    eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup R ω s) (eastRingList_nodup R ω s')
      (eastRingList_pairwise R ω s) (eastRingList_pairwise R ω s') fun e ↦ by
      rw [mem_eastRingList_of_good (hswart.1.hasGoodClocksOn R s),
        mem_eastRingList_of_good (hswart.1.hasGoodClocksOn R s')]
      refine ⟨fun ⟨hx, hs, hp, hl⟩ ↦ ⟨hx, hs, hp, hl.trans hs_lt.le⟩,
        fun ⟨hx, hs, hp, hl⟩ ↦ ⟨hx, hs, hp, by_contra fun hgt ↦ ?_⟩⟩
      have hxe : e.2.1 ≠ x := fun hx' ↦ by
        have hsum_le : ∑ i : Fin d, x i ≤ ∑ i : Fin d, y i :=
          Finset.sum_le_sum fun i _ ↦ (mem_eastPastBall_iff.mp (hx' ▸ hx)).1 i
        linarith [sum_eq_sub_one_of_mem_eastPredecessors hy]
      have hlt_s' : e.1 < s' := lt_of_le_of_ne hl fun heq ↦
        hswart.1.distinct (Or.inl hxe) (by rw [← hs, heq])
      have heS : e.1 ∈ S := Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst)
          ((mem_eastRingList_of_good (hswart.1.hasGoodClocksOn R s')).mpr ⟨hx, hs, hp, hl⟩)),
          hlt_s'⟩
      have hle_m : e.1 ≤ m := Finset.le_max' S e.1 heS
      have hlt_e : s < e.1 := lt_of_not_ge hgt
      have hs_ge_m : m ≤ s := by dsimp only [s]; linarith
      linarith
  have hs_spin : eastGraphicalSpin η ω s y = false := by
    have hnc_s : ¬ HasEastClockChain ω y s K := fun h ↦ hK (hasEastClockChain_mono_time hs_lt.le h)
    rw [eastGraphicalSpin_eq_eastReplay hswart.1 hnc_s (Finset.Subset.refl _),
      eastReplay_def, eastReplayWithExt_def, hlist_eq, ← eastReplayWithExt_def,
      ← eastReplay_def, ← eastGraphicalSpin_eq_eastReplay hswart.1 hK (Finset.Subset.refl _)]
    exact hyf
  refine ⟨n, hpos, hle, y, hy, hyf, ⟨s, ⟨hs_nonneg, hs_lt⟩, hs_spin⟩, ?_⟩
  by_cases hu' : eastWasUpdatedBy η ω s' y
  · exact Or.inr hu'
  · exact Or.inl (by rw [← eastGraphicalSpin_eq_init_of_not_eastWasUpdatedBy hu']; exact hyf)

end GraphicalProcess

/-! ### Joint and marginal measurability -/

section Measurability
variable {d : ℕ}

/-- Joint measurability of `(t, η, ω) ↦ eastGraphicalSpin η ω t x`. -/
theorem measurable_eastGraphicalSpin_joint (x : Fin d → ℤ) :
    Measurable (fun p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastGraphicalSpin p.2.1 p.2.2 p.1 x) := by
  let S (K : ℕ) : Set (ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ)) :=
    {p | 0 < p.1 ∧ IsLocalSwartGood p.2.2 x p.1 K ∧ ∀ j < K, ¬ IsLocalSwartGood p.2.2 x p.1 j}
  refine measurable_to_countable' fun b ↦ ?_
  have hpre : (fun p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastGraphicalSpin p.2.1 p.2.2 p.1 x) ⁻¹' {b} =
      (⋃ K : ℕ, S K ∩ {p | eastReplay (eastPastBall x K) p.2.1 p.2.2 p.1 x = b}) ∪
      ((⋃ K : ℕ, S K)ᶜ ∩ {p | p.2.1 x = b}) := by
    classical ext ⟨t, η, ω⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, S]
    by_cases ht : 0 < t
    · by_cases hex : ∃ K : ℕ, IsLocalSwartGood ω x t K
      · let K₀ := @Nat.find _ (Classical.decPred _) hex
        have hK₀ : IsLocalSwartGood ω x t K₀ := @Nat.find_spec _ (Classical.decPred _) hex
        have hmin (j : ℕ) (hj : j < K₀) : ¬ IsLocalSwartGood ω x t j :=
          @Nat.find_min _ (Classical.decPred _) hex j hj
        rw [eastGraphicalSpin_def, ite_eq_left ht, dite_eq_left hex]
        refine ⟨fun hb ↦ Or.inl ⟨K₀, ⟨ht, hK₀, hmin⟩, hb⟩, fun h ↦ h.elim
          (fun ⟨K, ⟨_, hK, hKm⟩, hb⟩ ↦ ?_)
          (fun ⟨hnot, _⟩ ↦ (hnot ⟨K₀, ht, hK₀, hmin⟩).elim)⟩
        have hEq : K = K₀ := le_antisymm (not_lt.mp fun hlt ↦ hKm K₀ hlt hK₀)
          (not_lt.mp fun hlt ↦ hmin K hlt hK)
        change eastReplay (eastPastBall x K₀) η ω t x = b; rwa [← hEq]
      · rw [eastGraphicalSpin_def, ite_eq_left ht, dite_eq_right hex]
        have hno : ¬ ∃ K, 0 < t ∧ IsLocalSwartGood ω x t K ∧
            ∀ j < K, ¬ IsLocalSwartGood ω x t j := fun ⟨K, _, hK, _⟩ ↦ hex ⟨K, hK⟩
        exact ⟨fun hb ↦ Or.inr ⟨hno, hb⟩,
          fun h ↦ h.elim (fun ⟨K, ⟨_, hK, _⟩, _⟩ ↦ (hex ⟨K, hK⟩).elim) (fun ⟨_, hb⟩ ↦ hb)⟩
    · rw [eastGraphicalSpin_of_nonpos η ω (not_lt.mp ht)]; simp [ht]
  rw [hpre]
  exact (MeasurableSet.iUnion fun K ↦ (measurableSet_firstLocalSwartGood x K).inter
    ((measurable_fst.comp (measurable_eastReplay_joint (eastPastBall x K) x))
      (measurableSet_singleton b))).union
    ((MeasurableSet.iUnion (measurableSet_firstLocalSwartGood x)).compl.inter
      (measurableSet_eq_fun ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
        measurable_const))

/-- Joint measurability of `{(t, η, ω) | eastWasUpdatedBy η ω t x}`. -/
theorem measurableSet_eastWasUpdatedBy_joint (x : Fin d → ℤ) :
    MeasurableSet {p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      eastWasUpdatedBy p.2.1 p.2.2 p.1 x} := by
  let S (K : ℕ) : Set (ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ)) :=
    {p | 0 < p.1 ∧ IsLocalSwartGood p.2.2 x p.1 K ∧ ∀ j < K, ¬ IsLocalSwartGood p.2.2 x p.1 j}
  have hpre : {p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      eastWasUpdatedBy p.2.1 p.2.2 p.1 x} =
      ⋃ K : ℕ, S K ∩ {p | eastReplayUpdated (eastPastBall x K) p.2.1 p.2.2 p.1 x = true} := by
    classical ext ⟨t, η, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, eastWasUpdatedBy_def, S]
    refine ⟨fun ⟨ht, hex, hu⟩ ↦ ⟨@Nat.find _ (Classical.decPred _) hex,
      ⟨ht, @Nat.find_spec _ (Classical.decPred _) hex,
        fun j hj ↦ @Nat.find_min _ (Classical.decPred _) hex j hj⟩, hu⟩,
      fun ⟨K, ⟨ht, hK, hmin⟩, hu⟩ ↦ ?_⟩
    have hex : ∃ K' : ℕ, IsLocalSwartGood ω x t K' := ⟨K, hK⟩
    have hf : @Nat.find _ (Classical.decPred _) hex = K :=
      le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex K hK)
        (not_lt.mp fun hlt ↦ hmin _ hlt (@Nat.find_spec _ (Classical.decPred _) hex))
    exact ⟨ht, hex, hf ▸ hu⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun K ↦ (measurableSet_firstLocalSwartGood x K).inter
    ((measurable_snd.comp (measurable_eastReplay_joint (eastPastBall x K) x))
      (measurableSet_singleton true))

/-- Measurability of `(η, ω) ↦ eastGraphicalSpin η ω t x`. -/
theorem measurable_eastGraphicalSpin_uncurry (t : ℝ) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastGraphicalSpin q.1 q.2 t x) :=
  (measurable_eastGraphicalSpin_joint x).comp (measurable_const.prodMk measurable_id)

/-- Measurability of `(t, ω) ↦ eastGraphicalSpin η ω t x`. -/
theorem measurable_eastGraphicalSpin_time_sample (η : (Fin d → ℤ) → Bool) (x : Fin d → ℤ) :
    Measurable (fun p : ℝ × EastSample (Fin d → ℤ) ↦ eastGraphicalSpin η p.2 p.1 x) :=
  (measurable_eastGraphicalSpin_joint x).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- Measurability of `ω ↦ eastGraphicalSpin η ω t x`. -/
theorem measurable_eastGraphicalSpin (η : (Fin d → ℤ) → Bool) (t : ℝ) (x : Fin d → ℤ) :
    Measurable (fun ω : EastSample (Fin d → ℤ) ↦ eastGraphicalSpin η ω t x) :=
  (measurable_eastGraphicalSpin_uncurry t x).comp (measurable_const.prodMk measurable_id)

/-- Measurability of `s ↦ eastGraphicalSpin η ω s x`. -/
theorem measurable_eastGraphicalSpin_time (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) :
    Measurable (fun s : ℝ ↦ eastGraphicalSpin η ω s x) :=
  (measurable_eastGraphicalSpin_time_sample η x).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `(η, ω) ↦ eastGraphicalConfig η ω t`. -/
theorem measurable_eastGraphicalConfig_uncurry (t : ℝ) :
    Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastGraphicalConfig q.1 q.2 t) :=
  Measurable.of_eval fun x ↦ measurable_eastGraphicalSpin_uncurry t x

/-- Measurability of `ω ↦ eastGraphicalConfig η ω t`. -/
theorem measurable_eastGraphicalConfig (η : (Fin d → ℤ) → Bool) (t : ℝ) :
    Measurable (fun ω : EastSample (Fin d → ℤ) ↦ eastGraphicalConfig η ω t) :=
  Measurable.of_eval fun x ↦ measurable_eastGraphicalSpin η t x

/-- Measurability of `{(η, ω) | eastWasUpdatedBy η ω t x}`. -/
theorem measurableSet_eastWasUpdatedBy_uncurry (t : ℝ) (x : Fin d → ℤ) :
    MeasurableSet {q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      eastWasUpdatedBy q.1 q.2 t x} :=
  (measurable_const.prodMk measurable_id) (measurableSet_eastWasUpdatedBy_joint x)

/-- Measurability of `{ω | eastWasUpdatedBy η ω t x}`. -/
theorem measurableSet_eastWasUpdatedBy (η : (Fin d → ℤ) → Bool) (t : ℝ) (x : Fin d → ℤ) :
    MeasurableSet {ω : EastSample (Fin d → ℤ) | eastWasUpdatedBy η ω t x} :=
  (measurable_const.prodMk measurable_id) (measurableSet_eastWasUpdatedBy_uncurry t x)

end Measurability

/-! ### Semigroup, evolved measure, occupation time, first update time, persistence, Condition C -/

section SemigroupAndObservables
variable {d : ℕ}

/-- Markov semigroup `(P_t f)(η) = E[f(η_t)]` of the graphical East model at density `p`. -/
def eastSemigroup (p : unitInterval) (t : ℝ)
    (f : ((Fin d → ℤ) → Bool) → ℝ) (η : (Fin d → ℤ) → Bool) : ℝ :=
  ∫ ω, f (eastGraphicalConfig η ω t) ∂eastGraphicalMeasure (Fin d → ℤ) p

theorem eastSemigroup_def (p : unitInterval) (t : ℝ)
    (f : ((Fin d → ℤ) → Bool) → ℝ) (η : (Fin d → ℤ) → Bool) :
    eastSemigroup p t f η =
      ∫ ω, f (eastGraphicalConfig η ω t) ∂eastGraphicalMeasure (Fin d → ℤ) p := rfl

@[simp] theorem eastSemigroup_const (p : unitInterval) (t : ℝ) (c : ℝ) (η : (Fin d → ℤ) → Bool) :
    eastSemigroup p t (fun _ ↦ c) η = c := by rw [eastSemigroup_def, integral_const]; simp

/-- For `t ≤ 0`, `eastSemigroup p t f η = f η`. -/
theorem eastSemigroup_of_nonpos (p : unitInterval) {t : ℝ} (ht : t ≤ 0)
    (f : ((Fin d → ℤ) → Bool) → ℝ) (η : (Fin d → ℤ) → Bool) :
    eastSemigroup p t f η = f η := by
  rw [eastSemigroup_def, show (fun ω ↦ f (eastGraphicalConfig η ω t)) = fun _ ↦ f η from
    funext fun ω ↦ congrArg f (funext fun x ↦ eastGraphicalSpin_of_nonpos η ω ht x),
    integral_const]; simp

/-- Evolved law `ν P_t` obtained by pushing forward `ν ⊗ eastGraphicalMeasure` under
`eastGraphicalConfig`. -/
def eastEvolvedMeasure (p : unitInterval) (t : ℝ) (ν : Measure ((Fin d → ℤ) → Bool)) :
    Measure ((Fin d → ℤ) → Bool) :=
  (ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)).map (fun q ↦ eastGraphicalConfig q.1 q.2 t)

theorem eastEvolvedMeasure_def (p : unitInterval) (t : ℝ) (ν : Measure ((Fin d → ℤ) → Bool)) :
    eastEvolvedMeasure p t ν =
      (ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)).map
        (fun q ↦ eastGraphicalConfig q.1 q.2 t) := rfl

/-- If `ν` is a probability measure, then `eastEvolvedMeasure p t ν` is a probability measure. -/
instance instIsProbabilityMeasureEastEvolvedMeasure (p : unitInterval) (t : ℝ)
    (ν : Measure ((Fin d → ℤ) → Bool)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (eastEvolvedMeasure p t ν) := by
  rw [eastEvolvedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_eastGraphicalConfig_uncurry t).aemeasurable).mpr inferInstance

/-- For `t ≤ 0`, `eastEvolvedMeasure p t ν = ν`. -/
theorem eastEvolvedMeasure_of_nonpos (p : unitInterval) {t : ℝ} (ht : t ≤ 0)
    (ν : Measure ((Fin d → ℤ) → Bool)) : eastEvolvedMeasure p t ν = ν := by
  rw [eastEvolvedMeasure_def, show (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastGraphicalConfig q.1 q.2 t) = Prod.fst from
    funext fun q ↦ funext fun x ↦ eastGraphicalSpin_of_nonpos q.1 q.2 ht x, Measure.map_fst_prod]
  simp

/-- Zero-spin occupation time `∫ s in Set.Ioc 0 t, vacInd (eastGraphicalSpin η ω s x)` at `x`. -/
def eastZeroOccupation (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) : ℝ := ∫ s in Set.Ioc 0 t, vacInd (eastGraphicalSpin η ω s x)

theorem eastZeroOccupation_def (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) :
    eastZeroOccupation η ω t x = ∫ s in Set.Ioc 0 t, vacInd (eastGraphicalSpin η ω s x) := rfl

/-- `eastZeroOccupation` is always nonnegative. -/
theorem eastZeroOccupation_nonneg (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (t : ℝ) (x : Fin d → ℤ) : 0 ≤ eastZeroOccupation η ω t x :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ vacInd_nonneg _

/-- For `t ≤ 0`, `eastZeroOccupation η ω t x = 0`. -/
theorem eastZeroOccupation_of_nonpos (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : t ≤ 0) (x : Fin d → ℤ) : eastZeroOccupation η ω t x = 0 := by
  rw [eastZeroOccupation_def, Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

/-- For `0 ≤ t`, `eastZeroOccupation η ω t x ≤ t`. -/
theorem eastZeroOccupation_le (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) : eastZeroOccupation η ω t x ≤ t := by
  rw [eastZeroOccupation_def]
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ vacInd (eastGraphicalSpin η ω s x))
      (volume.restrict (Set.Ioc 0 t)) :=
    ((measurable_of_countable vacInd).comp
      (measurable_eastGraphicalSpin_time η ω x)).aestronglyMeasurable
  have hint : IntegrableOn (fun s : ℝ ↦ vacInd (eastGraphicalSpin η ω s x)) (Set.Ioc 0 t) :=
    Integrable.of_bound (μ := volume.restrict (Set.Ioc 0 t)) hm 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (vacInd_nonneg _)]; exact vacInd_le_one _)
  calc ∫ s in Set.Ioc 0 t, vacInd (eastGraphicalSpin η ω s x)
      ≤ ∫ _ in Set.Ioc (0 : ℝ) t, (1 : ℝ) :=
        setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc
          fun _ _ ↦ vacInd_le_one _
    _ = t := by simp [Real.volume_real_Ioc_of_le ht]

/-- Exact past-cone-and-time determinism for `eastZeroOccupation`. -/
theorem eastZeroOccupation_congr_pastCone_le {η₁ η₂ : (Fin d → ℤ) → Bool}
    {ω₁ ω₂ : EastSample (Fin d → ℤ)} {t : ℝ} {x : Fin d → ℤ}
    (hη : ∀ y ∈ eastPastCone x, η₁ y = η₂ y)
    (hclock_le : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t ↔ eastClockTime ω₂ y n ≤ t)
    (hclock_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastClockTime ω₁ y n = eastClockTime ω₂ y n)
    (hmark_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastProposedSpin ω₁ y n = eastProposedSpin ω₂ y n) :
    eastZeroOccupation η₁ ω₁ t x = eastZeroOccupation η₂ ω₂ t x :=
  setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ congrArg vacInd <|
    eastGraphicalSpin_congr_pastCone_le hη
      (fun y hy n ↦ ⟨fun h1 ↦ by rwa [← hclock_eq y hy n (h1.trans hs.2)],
        fun h2 ↦ by rwa [hclock_eq y hy n ((hclock_le y hy n).mpr (h2.trans hs.2))]⟩)
      (fun y hy n h1 ↦ hclock_eq y hy n (h1.trans hs.2))
      (fun y hy n h1 ↦ hmark_eq y hy n (h1.trans hs.2))

/-- Measurability of `(η, ω) ↦ eastZeroOccupation η ω t x`. -/
theorem measurable_eastZeroOccupation_uncurry (t : ℝ) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastZeroOccupation q.1 q.2 t x) :=
  (((measurable_of_countable vacInd).comp
    (measurable_eastGraphicalSpin_joint x)).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Ioc 0 t))).measurable

/-- Measurability of `ω ↦ eastZeroOccupation η ω t x`. -/
theorem measurable_eastZeroOccupation (η : (Fin d → ℤ) → Bool) (t : ℝ) (x : Fin d → ℤ) :
    Measurable (fun ω : EastSample (Fin d → ℤ) ↦ eastZeroOccupation η ω t x) :=
  (measurable_eastZeroOccupation_uncurry t x).comp (measurable_const.prodMk measurable_id)

/-- First facilitated update time of site `x` in `ℝ≥0∞` (`⊤` if site `x` is never updated). -/
def eastFirstUpdateTime (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (x : Fin d → ℤ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ eastWasUpdatedBy η ω s x}

theorem eastFirstUpdateTime_def (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (x : Fin d → ℤ) :
    eastFirstUpdateTime η ω x =
      sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ r = ENNReal.ofReal s ∧ eastWasUpdatedBy η ω s x} := rfl

private theorem exists_gap_not_updated_of_not {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} (hswart : IsSwartGoodSample ω) {t : ℝ} {x : Fin d → ℤ}
    (hnot : ¬ eastWasUpdatedBy η ω t x) : ∃ ε > 0, ¬ eastWasUpdatedBy η ω (t + ε) x := by
  classical obtain ⟨K, hK⟩ := hswart.2 x (t + 1); set R := eastPastBall x K
  let S : Finset ℝ := insert (t + 1)
    (((eastRingList R ω (t + 1)).map Prod.fst).toFinset.filter (t < ·))
  let t₁ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have ht₁_le : t₁ ≤ t + 1 := Finset.min'_le S (t + 1) (Finset.mem_insert_self _ _)
  have ht₁_gt : t < t₁ := (Finset.lt_min'_iff S _).mpr fun r hr ↦
    (Finset.mem_insert.mp hr).elim (fun h ↦ by linarith) fun hr' ↦ (Finset.mem_filter.mp hr').2
  refine ⟨(t₁ - t) / 2, by linarith, fun hu ↦ hnot ?_⟩
  have hle_t1 : t + (t₁ - t) / 2 ≤ t + 1 := by linarith
  have hnc_s : ¬ HasEastClockChain ω x (t + (t₁ - t) / 2) K :=
    fun h ↦ hK (hasEastClockChain_mono_time hle_t1 h)
  have hnc_t : ¬ HasEastClockChain ω x t K :=
    fun h ↦ hK (hasEastClockChain_mono_time (by linarith) h)
  have hlist_eq : eastRingList R ω (t + (t₁ - t) / 2) = eastRingList R ω t :=
    eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup R ω _) (eastRingList_nodup R ω t)
      (eastRingList_pairwise R ω _) (eastRingList_pairwise R ω t) fun e ↦ by
      rw [mem_eastRingList_of_good (hswart.1.hasGoodClocksOn R _),
        mem_eastRingList_of_good (hswart.1.hasGoodClocksOn R t)]
      refine ⟨fun ⟨hx, hs, hp, hl⟩ ↦ ⟨hx, hs, hp, by_contra fun hgt ↦ ?_⟩,
        fun ⟨hx, hs, hp, hl⟩ ↦ ⟨hx, hs, hp, by linarith⟩⟩
      have heS : e.1 ∈ S := Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst)
          ((mem_eastRingList_of_good (hswart.1.hasGoodClocksOn R (t + 1))).mpr
            ⟨hx, hs, hp, hl.trans hle_t1⟩)), lt_of_not_ge hgt⟩
      have ht₁_e : t₁ ≤ e.1 := Finset.min'_le S e.1 heS
      linarith
  rw [eastWasUpdatedBy_iff_eastReplayUpdated hswart.1 hnc_s (Finset.Subset.refl _),
    eastReplayUpdated_def, eastReplayUpdatedWithExt_def, hlist_eq,
    ← eastReplayUpdatedWithExt_def, ← eastReplayUpdated_def,
    ← eastWasUpdatedBy_iff_eastReplayUpdated hswart.1 hnc_t (Finset.Subset.refl _)] at hu
  exact hu

/-- On any Swart-good sample `ω`, `eastFirstUpdateTime η ω x` is strictly positive. -/
theorem eastFirstUpdateTime_pos {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) (x : Fin d → ℤ) : 0 < eastFirstUpdateTime η ω x := by
  obtain ⟨ε, hε, hnot⟩ := exists_gap_not_updated_of_not hswart
    (not_eastWasUpdatedBy_of_nonpos η ω le_rfl x)
  rw [zero_add] at hnot
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε) (le_sInf fun r ⟨s, _, hr, hu⟩ ↦ ?_)
  exact hr ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦
    hnot (eastWasUpdatedBy_mono hswart hlt.le hu))

/-- On any Swart-good sample `ω`, `eastFirstUpdateTime η ω x ≤ ENNReal.ofReal t` iff
`eastWasUpdatedBy η ω t x` (valid for all `t : ℝ`). -/
theorem eastFirstUpdateTime_le_ofReal_iff {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) (t : ℝ) (x : Fin d → ℤ) :
    eastFirstUpdateTime η ω x ≤ ENNReal.ofReal t ↔ eastWasUpdatedBy η ω t x := by
  by_cases ht : 0 ≤ t
  · refine ⟨fun hle ↦ by_contra fun hnot ↦ ?_, fun hu ↦ sInf_le ⟨t, ht, rfl, hu⟩⟩
    obtain ⟨ε, hε, hnot'⟩ := exists_gap_not_updated_of_not hswart hnot
    have hlb : ENNReal.ofReal (t + ε) ≤ eastFirstUpdateTime η ω x :=
      le_sInf fun _ ⟨s, _, hr, hu⟩ ↦ hr ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦
        hnot' (eastWasUpdatedBy_mono hswart hlt.le hu))
    exact not_lt_of_ge (hlb.trans hle)
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  · have hpos := eastFirstUpdateTime_pos (η := η) hswart x
    have h0 : ENNReal.ofReal t = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht)
    exact ⟨fun h ↦ (not_le_of_gt (h0 ▸ hpos) h).elim,
      fun hu ↦ (not_eastWasUpdatedBy_of_nonpos η ω (le_of_not_ge ht) x hu).elim⟩

/-- On any Swart-good sample `ω`, `ENNReal.ofReal t < eastFirstUpdateTime η ω x` iff
`¬ eastWasUpdatedBy η ω t x` (valid for all `t : ℝ`). -/
theorem ofReal_lt_eastFirstUpdateTime_iff {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    (hswart : IsSwartGoodSample ω) (t : ℝ) (x : Fin d → ℤ) :
    ENNReal.ofReal t < eastFirstUpdateTime η ω x ↔ ¬ eastWasUpdatedBy η ω t x := by
  rw [← not_le, eastFirstUpdateTime_le_ofReal_iff hswart t x]

private def eastFirstUpdateTimeProxy (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (x : Fin d → ℤ) : ℝ≥0∞ :=
  ⨅ n : ℕ, @ite ℝ≥0∞ (eastWasUpdatedBy η ω (eastClockTime ω x n) x)
    (Classical.propDecidable _) (ENNReal.ofReal (eastClockTime ω x n)) ⊤

/-- On any Swart-good sample `ω`, `eastFirstUpdateTime η ω x` coincides with the countable infimum
over ring arrival times `n : ℕ` at which `eastWasUpdatedBy η ω (eastClockTime ω x n) x` holds. -/
theorem eastFirstUpdateTime_eq_iInf_of_isSwartGoodSample {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} (hswart : IsSwartGoodSample ω) (x : Fin d → ℤ) :
    eastFirstUpdateTime η ω x = ⨅ n : ℕ,
      @ite ℝ≥0∞ (eastWasUpdatedBy η ω (eastClockTime ω x n) x) (Classical.propDecidable _)
        (ENNReal.ofReal (eastClockTime ω x n)) ⊤ := by
  classical
  refine le_antisymm (le_iInf fun n ↦ ?_) (le_sInf fun r ⟨s, _, hr, hu⟩ ↦ ?_)
  · split_ifs with h
    · exact (eastFirstUpdateTime_le_ofReal_iff hswart _ x).mpr h
    · exact le_top
  · obtain ⟨n, hpos, hle, y, hy, hyf⟩ := (eastWasUpdatedBy_iff_exists_ring_pred_false hswart).mp hu
    have hu_n : eastWasUpdatedBy η ω (eastClockTime ω x n) x :=
      (eastWasUpdatedBy_iff_exists_ring_pred_false hswart).mpr ⟨n, hpos, le_rfl, y, hy, hyf⟩
    exact (iInf_le _ n).trans (by rw [ite_eq_left hu_n, hr]; exact ENNReal.ofReal_le_ofReal hle)

private theorem measurable_eastFirstUpdateTimeProxy (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastFirstUpdateTimeProxy q.1 q.2 x) := by
  refine .iInf fun n ↦ ?_
  have hct : Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastClockTime q.2 x n) := (measurable_eastClockTime x n).comp measurable_snd
  have hm_set : MeasurableSet {q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      eastWasUpdatedBy q.1 q.2 (eastClockTime q.2 x n) x} :=
    (hct.prodMk measurable_id) (measurableSet_eastWasUpdatedBy_joint x)
  exact Measurable.ite hm_set hct.ennreal_ofReal measurable_const

/-- Almost-everywhere joint measurability of `(η, ω) ↦ eastFirstUpdateTime η ω x` under
`ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)` for any initial measure `ν`. -/
theorem aemeasurable_eastFirstUpdateTime_uncurry (p : unitInterval)
    (ν : Measure ((Fin d → ℤ) → Bool)) (x : Fin d → ℤ) :
    AEMeasurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      eastFirstUpdateTime q.1 q.2 x) (ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)) := by
  have hae : ∀ᵐ q ∂ν.prod (eastGraphicalMeasure (Fin d → ℤ) p), IsSwartGoodSample q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_isSwartGoodSample p)
  exact (measurable_eastFirstUpdateTimeProxy x).aemeasurable.congr
    (hae.mono fun q hq ↦ (eastFirstUpdateTime_eq_iInf_of_isSwartGoodSample hq x).symm)

/-- Almost-everywhere measurability of `ω ↦ eastFirstUpdateTime η ω x` under
`eastGraphicalMeasure (Fin d → ℤ) p`. -/
theorem aemeasurable_eastFirstUpdateTime (p : unitInterval) (η : (Fin d → ℤ) → Bool)
    (x : Fin d → ℤ) :
    AEMeasurable (fun ω : EastSample (Fin d → ℤ) ↦ eastFirstUpdateTime η ω x)
      (eastGraphicalMeasure (Fin d → ℤ) p) :=
  ((measurable_eastFirstUpdateTimeProxy x).comp (measurable_const.prodMk measurable_id))
    |>.aemeasurable.congr ((ae_isSwartGoodSample p).mono fun _ hω ↦
      (eastFirstUpdateTime_eq_iInf_of_isSwartGoodSample hω x).symm)

/-- Persistence probability that `x` remains un-updated up to time `t` under initial law `ν`. -/
def eastPersistence (p : unitInterval) (ν : Measure ((Fin d → ℤ) → Bool))
    (x : Fin d → ℤ) (t : ℝ) : ℝ :=
  (ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)).real {q | ¬ eastWasUpdatedBy q.1 q.2 t x}

theorem eastPersistence_def (p : unitInterval) (ν : Measure ((Fin d → ℤ) → Bool))
    (x : Fin d → ℤ) (t : ℝ) :
    eastPersistence p ν x t =
      (ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)).real
        {q | ¬ eastWasUpdatedBy q.1 q.2 t x} := rfl

/-- `eastPersistence` is always nonnegative. -/
theorem eastPersistence_nonneg (p : unitInterval) (ν : Measure ((Fin d → ℤ) → Bool))
    (x : Fin d → ℤ) (t : ℝ) : 0 ≤ eastPersistence p ν x t := measureReal_nonneg

/-- For `t ≤ 0`, `eastPersistence p ν x t = ν.real Set.univ`. -/
theorem eastPersistence_of_nonpos (p : unitInterval) (ν : Measure ((Fin d → ℤ) → Bool))
    (x : Fin d → ℤ) {t : ℝ} (ht : t ≤ 0) :
    eastPersistence p ν x t = ν.real Set.univ := by
  have huniv : {q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      ¬ eastWasUpdatedBy q.1 q.2 t x} = Set.univ ×ˢ Set.univ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_self, iff_true]
    exact not_eastWasUpdatedBy_of_nonpos q.1 q.2 ht x
  rw [eastPersistence_def, huniv, Measure.real, Measure.prod_prod]; simp [Measure.real]

/-- Tonelli representation of `eastPersistence` as an integral over the initial law `ν`. -/
theorem eastPersistence_eq_integral (p : unitInterval) (ν : Measure ((Fin d → ℤ) → Bool))
    (x : Fin d → ℤ) (t : ℝ) :
    eastPersistence p ν x t =
      ∫ η, (eastGraphicalMeasure (Fin d → ℤ) p).real {ω | ¬ eastWasUpdatedBy η ω t x} ∂ν := by
  set S : Set (((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ)) :=
    {q | ¬ eastWasUpdatedBy q.1 q.2 t x}
  have hS : MeasurableSet S := (measurableSet_eastWasUpdatedBy_uncurry t x).compl
  rw [eastPersistence_def, Measure.real, Measure.prod_apply hS,
    ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]; rfl

/-- Equivalence between `eastPersistence p ν x t` and the tail probability
`(ν.prod (eastGraphicalMeasure _ p)).real {q | ENNReal.ofReal t < eastFirstUpdateTime q.1 q.2 x}`
for any initial measure `ν` and any `t : ℝ`. -/
theorem eastPersistence_eq_prob_lt_eastFirstUpdateTime (p : unitInterval)
    (ν : Measure ((Fin d → ℤ) → Bool)) (x : Fin d → ℤ) (t : ℝ) :
    eastPersistence p ν x t =
      (ν.prod (eastGraphicalMeasure (Fin d → ℤ) p)).real
        {q | ENNReal.ofReal t < eastFirstUpdateTime q.1 q.2 x} := by
  rw [eastPersistence_def]
  have hae : ∀ᵐ q ∂ν.prod (eastGraphicalMeasure (Fin d → ℤ) p), IsSwartGoodSample q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_isSwartGoodSample p)
  exact measureReal_congr (hae.mono fun _ hq ↦
    (ofReal_lt_eastFirstUpdateTime_iff hq t x).symm)

/-- Condition $(\mathcal{C})$ on an initial measure `ν` on `Bool^{ℤ^d}`: exponential decay in `ℝ≥0∞`
(guarded against `Measure.real ⊤ = 0`) of the probability that `eastNonposCube d ⌊ℓ⌋.toNat` is
completely occupied (`true`). -/
def SatisfiesEastConditionC (ν : Measure ((Fin d → ℤ) → Bool)) : Prop :=
  ∃ a > 0, ∃ A > 0, ∀ ℓ : ℝ, 0 ≤ ℓ →
    ν {η | ∀ x ∈ eastNonposCube d ⌊ℓ⌋.toNat, η x = true} ≤
      ENNReal.ofReal (A * Real.exp (-a * ℓ))

@[simp, grind =] theorem satisfiesEastConditionC_iff (ν : Measure ((Fin d → ℤ) → Bool)) :
    SatisfiesEastConditionC ν ↔
      ∃ a > 0, ∃ A > 0, ∀ ℓ : ℝ, 0 ≤ ℓ →
        ν {η | ∀ x ∈ eastNonposCube d ⌊ℓ⌋.toNat, η x = true} ≤
          ENNReal.ofReal (A * Real.exp (-a * ℓ)) := Iff.rfl

theorem satisfiesEastConditionC_def (ν : Measure ((Fin d → ℤ) → Bool)) :
    SatisfiesEastConditionC ν =
      ∃ a > 0, ∃ A > 0, ∀ ℓ : ℝ, 0 ≤ ℓ →
        ν {η | ∀ x ∈ eastNonposCube d ⌊ℓ⌋.toNat, η x = true} ≤
          ENNReal.ofReal (A * Real.exp (-a * ℓ)) := rfl

/-- Real-valued probability bound from `SatisfiesEastConditionC ν` (requiring no finiteness
assumption on `ν`, since `ENNReal.ofReal (A * Real.exp (-a * ℓ)) < ⊤`). -/
theorem SatisfiesEastConditionC.measureReal_le {ν : Measure ((Fin d → ℤ) → Bool)}
    (h : SatisfiesEastConditionC ν) :
    ∃ a > 0, ∃ A > 0, ∀ ℓ : ℝ, 0 ≤ ℓ →
      ν.real {η | ∀ x ∈ eastNonposCube d ⌊ℓ⌋.toNat, η x = true} ≤ A * Real.exp (-a * ℓ) := by
  rcases h with ⟨a, ha, A, hA, hbound⟩
  exact ⟨a, ha, A, hA, fun ℓ hℓ ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound ℓ hℓ)⟩

end SemigroupAndObservables

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and negative probability-measure witnesses for `SatisfiesEastConditionC`: `dirac false`
satisfies Condition $(\mathcal{C})$, whereas `dirac true` does not. -/
theorem exists_nontrivial_satisfiesEastConditionC (d : ℕ) :
    ∃ ν₁ ν₂ : Measure ((Fin d → ℤ) → Bool),
      IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      SatisfiesEastConditionC ν₁ ∧ ¬ SatisfiesEastConditionC ν₂ := by
  have hm (m : ℕ) :
      MeasurableSet {η : (Fin d → ℤ) → Bool | ∀ x ∈ eastNonposCube d m, η x = true} := by
    rw [show {η : (Fin d → ℤ) → Bool | ∀ x ∈ eastNonposCube d m, η x = true} =
        ⋂ x ∈ eastNonposCube d m, (fun η ↦ η x) ⁻¹' {true} from by ext; simp]
    exact Finset.measurableSet_biInter _ fun x _ ↦
      (measurable_pi_apply x) (measurableSet_singleton true)
  refine ⟨Measure.dirac (fun _ ↦ false), Measure.dirac (fun _ ↦ true), inferInstance,
    inferInstance, ⟨1, one_pos, 1, one_pos, fun ℓ _ ↦ ?_⟩, ?_⟩
  · rw [Measure.dirac_apply' _ (hm _)]
    have hnot : (fun _ : Fin d → ℤ ↦ false) ∉
        {η : (Fin d → ℤ) → Bool | ∀ x ∈ eastNonposCube d ⌊ℓ⌋.toNat, η x = true} :=
      fun h ↦ by simpa using h 0 (zero_mem_eastNonposCube d ⌊ℓ⌋.toNat)
    rw [Set.indicator_of_notMem hnot]; exact bot_le
  · rintro ⟨a, ha, A, hA, hle⟩
    let ℓ : ℝ := max 0 (Real.log (2 * A) / a)
    have hbound := hle ℓ (le_max_left _ _)
    have hdir : Measure.dirac (fun _ : Fin d → ℤ ↦ true)
        {η | ∀ x ∈ eastNonposCube d ⌊ℓ⌋.toNat, η x = true} = 1 := by
      rw [Measure.dirac_apply' _ (hm _)]; exact Set.indicator_of_mem (fun _ _ ↦ rfl) _
    rw [hdir] at hbound
    have hle_neg : -a * ℓ ≤ -Real.log (2 * A) := by
      have := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (Real.log (2 * A) / a)) ha.le
      rw [mul_div_cancel₀ _ ha.ne'] at this; linarith
    have hexp : Real.exp (-a * ℓ) ≤ Real.exp (-Real.log (2 * A)) := Real.exp_le_exp.mpr hle_neg
    rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 * A)] at hexp
    have hsmall : A * Real.exp (-a * ℓ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hexp hA.le).trans_eq (by field_simp)
    have hlt1 : ENNReal.ofReal (A * Real.exp (-a * ℓ)) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    exact not_lt_of_ge hbound hlt1

/-- Positive and negative witnesses for `eastWasUpdatedBy` on `Fin 2 → ℤ`. -/
theorem exists_nontrivial_eastWasUpdatedBy :
    ∃ (ω : EastSample (Fin 2 → ℤ)) (η₁ η₂ : (Fin 2 → ℤ) → Bool),
      eastWasUpdatedBy η₁ ω 1 0 ∧ ¬ eastWasUpdatedBy η₂ ω 1 0 := by
  let c : (Fin 2 → ℤ) → ℕ → ℝ := fun x n ↦ if x = 0 then if n = 0 then 1 / 2 else 2 else 2
  let ω : EastSample (Fin 2 → ℤ) := (c, fun _ _ ↦ false)
  let η₁ : (Fin 2 → ℤ) → Bool := fun x ↦ decide (x ≠ -eastBasisVec (0 : Fin 2))
  have ht0 : eastClockTime ω 0 0 = 1 / 2 := by
    rw [eastClockTime_zero]; change max (c 0 0) 0 = 1 / 2; simp [c]
  have ht_other : ∀ y : Fin 2 → ℤ, y ≠ 0 → ∀ n : ℕ, 2 ≤ eastClockTime ω y n := fun y hy n ↦ by
    have h0 : eastClockTime ω y 0 = 2 := by
      rw [eastClockTime_zero]; change max (c y 0) 0 = 2; simp [c, hy]
    exact h0 ▸ monotone_eastClockTime ω y (Nat.zero_le n)
  have ht0_succ : ∀ n : ℕ, 1 ≤ n → 2 ≤ eastClockTime ω 0 n := fun n hn ↦ by
    have h1 : eastClockTime ω 0 1 = 5 / 2 := by
      rw [eastClockTime_succ, ht0]; change (1 / 2 : ℝ) + max (c 0 1) 0 = 5 / 2
      simp only [c, ↓reduceIte, one_ne_zero]; norm_num
    linarith [h1 ▸ monotone_eastClockTime ω 0 hn]
  have hnc : ¬ HasEastClockChain ω 0 1 2 := fun ⟨_, _, _, y, hy, ⟨m, _, hlem, _⟩⟩ ↦ by
    linarith [ht_other y (fun h ↦ self_notMem_eastPredecessors 0 (h ▸ hy)) m]
  have hgood : HasGoodClocksOn (eastPastBall (0 : Fin 2 → ℤ) 2) ω 1 := by
    refine ⟨fun y _ ↦ ?_, fun y _ z _ m n _ hl1 _ hl2 hne ↦ ?_⟩
    · by_cases hy : y = 0
      · subst hy; exact ⟨1, by linarith [ht0_succ 1 le_rfl]⟩
      · exact ⟨0, by linarith [ht_other y hy 0]⟩
    · have hy0 : y = 0 := by_contra fun h ↦ by linarith [ht_other y h m]
      have hz0 : z = 0 := by_contra fun h ↦ by linarith [ht_other z h n]
      subst hy0 hz0
      have hm0 : m = 0 := by_contra fun h ↦ by linarith [ht0_succ m (Nat.one_le_iff_ne_zero.mpr h)]
      have hn0 : n = 0 := by_contra fun h ↦ by linarith [ht0_succ n (Nat.one_le_iff_ne_zero.mpr h)]
      subst hm0 hn0; simp at hne
  have hlist : eastRingList (eastPastBall (0 : Fin 2 → ℤ) 2) ω 1 = [(1 / 2, 0, 0)] :=
    eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup _ ω 1) (List.nodup_singleton _)
      (eastRingList_pairwise _ ω 1) (List.pairwise_singleton _ _) fun ⟨s, y, n⟩ ↦ by
      rw [mem_eastRingList_of_good hgood, List.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, hs, _, hl⟩ ↦ ?_, fun ⟨hs, hyn⟩ ↦ ?_⟩
      · have hy0 : y = 0 := by_contra fun h ↦ by linarith [ht_other y h n]
        subst hy0
        have hn0 : n = 0 := by_contra fun h ↦ by
          linarith [ht0_succ n (Nat.one_le_iff_ne_zero.mpr h)]
        subst hn0; exact ⟨hs.trans ht0, rfl⟩
      · rcases Prod.mk.inj hyn with ⟨rfl, rfl⟩
        exact ⟨self_mem_eastPastBall 0 2, hs.trans ht0.symm, by norm_num [hs], by norm_num [hs]⟩
  refine ⟨ω, η₁, fun _ ↦ true, ?_, not_eastWasUpdatedBy_const_true ω 1 0⟩
  rw [eastWasUpdatedBy_iff_eastReplayUpdated_of_isLocalSwartGood ⟨hnc, hgood⟩ hgood
    (Finset.Subset.refl _), eastReplayUpdated_def, eastReplayUpdatedWithExt_def, hlist]
  have hpred : -eastBasisVec (0 : Fin 2) ∈ eastPredecessors (0 : Fin 2 → ℤ) := by
    simpa only [zero_sub] using sub_eastBasisVec_mem_eastPredecessors (0 : Fin 2 → ℤ) (0 : Fin 2)
  have hfac : ∃ y ∈ eastPredecessors (0 : Fin 2 → ℤ),
      (if y ∈ eastPastBall (0 : Fin 2 → ℤ) 2 then η₁ y else η₁ y) = false :=
    ⟨-eastBasisVec (0 : Fin 2), hpred, by simp [η₁]⟩
  rw [replayRingListWithExt_def, List.foldl_cons, List.foldl_nil, replayRingStepWithExt_def,
    ite_eq_left hfac]; exact setCoord_same _ _ _

end Witnesses

end ProbabilityTheory
