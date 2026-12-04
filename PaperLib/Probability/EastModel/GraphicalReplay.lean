module

public import PaperLib.Probability.EastModel.GraphicalSpace

/-!
# Chronological Ring Extraction, Finite-Region Replay, and Causal-Chain Stabilization

Constructs the single-ring facilitated update step, finite-region clock-ring extraction and
canonical chronological sorting, finite-region replay with external trajectories, and the local
causal-chain invariance theorem for the continuous-time East model on $\mathbb{Z}^d$ (`Fin d → ℤ`).

## Main declarations

* `eastRingStep`, `eastRingStep_of_exists_false`, `eastRingStep_of_forall_true`: single-ring
  facilitated update step.
* `eastSiteRingCount`, `eastRingKey`, `eastRingLE`, `eastRingSiteLE`, `eastRingSites`,
  `eastRingList`: finite-region ring extraction and canonical chronological sorting.
* `replayRingStepWithExt`, `replayRingListWithExt`, `eastReplayWithExt`, `eastReplay`,
  `eastReplayUpdatedWithExt`, `eastReplayUpdated`: finite-region replay with exterior trajectory.
* `HasGoodClocksOn`, `IsLocalSwartGood`, `eastReplayWithExt_congr_causal`,
  `eastReplay_congr_of_not_hasEastClockChain`,
  `eastReplayUpdated_congr_of_not_hasEastClockChain`,
  `isLocalSwartGood_iff_of_pastCone_le`, `eastReplay_congr_pastBall_le`,
  `replay_all_true_on_pastCone`: local clock non-degeneracy, causal-chain invariance, past-cone
  locality, and all-ones blocking.
* `measurableSet_isLocalSwartGood_joint`, `measurableSet_eastRingSites_eq_joint`,
  `measurable_eastReplay_joint`, `measurableSet_firstLocalSwartGood`: joint measurability of local
  Swart goodness, ring-site extraction, and finite-region replay.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory

/-! ### Single-ring facilitated update step -/

section RingStep
variable {d : ℕ}

/-- Single-ring facilitated update step at site `x`: replace `cur x` with `b` iff some East
predecessor of `x` has spin `false`. -/
def eastRingStep (x : Fin d → ℤ) (cur : (Fin d → ℤ) → Bool) (b : Bool) : Bool :=
  if ∃ y ∈ eastPredecessors x, cur y = false then b else cur x

theorem eastRingStep_def (x : Fin d → ℤ) (cur : (Fin d → ℤ) → Bool) (b : Bool) :
    eastRingStep x cur b = if ∃ y ∈ eastPredecessors x, cur y = false then b else cur x := rfl

/-- When some East predecessor of `x` has spin `false`, `eastRingStep x cur b` updates to `b`. -/
theorem eastRingStep_of_exists_false {x : Fin d → ℤ} {cur : (Fin d → ℤ) → Bool} {b : Bool}
    (h : ∃ y ∈ eastPredecessors x, cur y = false) : eastRingStep x cur b = b :=
  ite_eq_left h

/-- When all East predecessors of `x` have spin `true`, `eastRingStep x cur b` leaves `cur x`
unchanged. -/
theorem eastRingStep_of_forall_true {x : Fin d → ℤ} {cur : (Fin d → ℤ) → Bool} {b : Bool}
    (h : ∀ y ∈ eastPredecessors x, cur y = true) : eastRingStep x cur b = cur x :=
  ite_eq_right fun ⟨y, hy, hf⟩ ↦ by simp [h y hy] at hf

end RingStep

/-! ### Ring counts, canonical ordering, and finite-region ring extraction -/

section RingExtraction
variable {d : ℕ}

/-- Number of clock rings at `x` at or before `t` when arrival times exceed `t` (`0` otherwise). -/
def eastSiteRingCount (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) : ℕ :=
  @dite ℕ (∃ n : ℕ, t < eastClockTime ω x n) (Classical.propDecidable _)
    (fun h ↦ @Nat.find (fun n ↦ t < eastClockTime ω x n) (Classical.decPred _) h) (fun _ ↦ 0)

theorem eastSiteRingCount_def (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) :
    eastSiteRingCount ω x t =
      @dite ℕ (∃ n : ℕ, t < eastClockTime ω x n) (Classical.propDecidable _)
        (fun h ↦ @Nat.find (fun n ↦ t < eastClockTime ω x n) (Classical.decPred _) h)
        (fun _ ↦ 0) := rfl

@[simp, grind =] theorem lt_eastSiteRingCount_iff {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ}
    {t : ℝ} {n : ℕ} :
    n < eastSiteRingCount ω x t ↔
      (∃ N : ℕ, t < eastClockTime ω x N) ∧ eastClockTime ω x n ≤ t := by
  classical rw [eastSiteRingCount_def]; split_ifs with h
  · refine ⟨fun hn ↦ ⟨h, le_of_not_gt (Nat.find_min h hn)⟩, fun ⟨_, hle⟩ ↦ by_contra fun hge ↦ ?_⟩
    linarith [monotone_eastClockTime ω x (le_of_not_gt hge), Nat.find_spec h]
  · simp [h]

/-- Under unboundedness past `t`, `n < eastSiteRingCount ω x t` iff `eastClockTime ω x n ≤ t`. -/
theorem lt_eastSiteRingCount_iff_of_exists {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ}
    (h : ∃ N : ℕ, t < eastClockTime ω x N) {n : ℕ} :
    n < eastSiteRingCount ω x t ↔ eastClockTime ω x n ≤ t := by simp [h]

/-- `eastSiteRingCount ω x t` depends only on which arrival times at `x` satisfy `≤ t`. -/
theorem eastSiteRingCount_congr {ω₁ ω₂ : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ}
    (h : ∀ n : ℕ, eastClockTime ω₁ x n ≤ t ↔ eastClockTime ω₂ x n ≤ t) :
    eastSiteRingCount ω₁ x t = eastSiteRingCount ω₂ x t := by
  have hiff (n : ℕ) : n < eastSiteRingCount ω₁ x t ↔ n < eastSiteRingCount ω₂ x t := by
    simp only [lt_eastSiteRingCount_iff, h n]
    exact and_congr_left fun _ ↦ exists_congr fun N ↦ by rw [← not_le, ← not_le, h N]
  rcases lt_trichotomy (eastSiteRingCount ω₁ x t) (eastSiteRingCount ω₂ x t) with h1 | h2 | h3
  · exact ((hiff _).mpr h1).false.elim
  · exact h2
  · exact ((hiff _).mp h3).false.elim

/-- Injective lexicographic sorting key for ring events `(time, site, mark_index)`. -/
def eastRingKey (e : ℝ × (Fin d → ℤ) × ℕ) : ℝ ×ₗ (List ℤ ×ₗ ℕ) :=
  toLex (e.1, toLex (List.ofFn e.2.1, e.2.2))

theorem eastRingKey_def (e : ℝ × (Fin d → ℤ) × ℕ) :
    eastRingKey e = toLex (e.1, toLex (List.ofFn e.2.1, e.2.2)) := rfl

/-- `eastRingKey` is injective on `ℝ × (Fin d → ℤ) × ℕ`. -/
theorem eastRingKey_injective : Function.Injective (eastRingKey (d := d)) := by
  rintro ⟨t₁, x₁, n₁⟩ ⟨t₂, x₂, n₂⟩ h
  simp only [eastRingKey_def, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (List.ofFn_injective h.2.1) h.2.2)

/-- Canonical total order on ring events sorting primarily by nondecreasing time. -/
def eastRingLE (a b : ℝ × (Fin d → ℤ) × ℕ) : Prop := eastRingKey a ≤ eastRingKey b

theorem eastRingLE_def (a b : ℝ × (Fin d → ℤ) × ℕ) :
    eastRingLE a b = (eastRingKey a ≤ eastRingKey b) := rfl

/-- `eastRingLE a b` implies `a.1 ≤ b.1` on timestamps. -/
theorem eastRingLE_fst_le {a b : ℝ × (Fin d → ℤ) × ℕ} (h : eastRingLE a b) : a.1 ≤ b.1 :=
  (Prod.Lex.le_iff.mp h).elim le_of_lt fun h' ↦ h'.1.le

/-- Transitivity of `eastRingLE`. -/
instance instIsTransEastRingLE : IsTrans (ℝ × (Fin d → ℤ) × ℕ) eastRingLE := ⟨fun _ _ _ ↦ le_trans⟩

/-- Antisymmetry of `eastRingLE`. -/
instance instAntisymmEastRingLE : Std.Antisymm (eastRingLE (d := d)) :=
  ⟨fun _ _ h1 h2 ↦ eastRingKey_injective (le_antisymm h1 h2)⟩

/-- Totality of `eastRingLE`. -/
instance instTotalEastRingLE : Std.Total (eastRingLE (d := d)) :=
  ⟨fun a b ↦ le_total (eastRingKey a) (eastRingKey b)⟩

/-- Pullback of `eastRingLE` to `(site, mark_index)` pairs via `eastClockTime ω`. -/
def eastRingSiteLE (ω : EastSample (Fin d → ℤ)) (a b : (Fin d → ℤ) × ℕ) : Prop :=
  eastRingLE (eastClockTime ω a.1 a.2, a) (eastClockTime ω b.1 b.2, b)

theorem eastRingSiteLE_def (ω : EastSample (Fin d → ℤ)) (a b : (Fin d → ℤ) × ℕ) :
    eastRingSiteLE ω a b =
      eastRingLE (eastClockTime ω a.1 a.2, a) (eastClockTime ω b.1 b.2, b) := rfl

/-- Transitivity of `eastRingSiteLE ω`. -/
instance instIsTransEastRingSiteLE (ω : EastSample (Fin d → ℤ)) :
    IsTrans ((Fin d → ℤ) × ℕ) (eastRingSiteLE ω) := ⟨fun _ _ _ ↦ le_trans⟩

/-- Antisymmetry of `eastRingSiteLE ω`. -/
instance instAntisymmEastRingSiteLE (ω : EastSample (Fin d → ℤ)) :
    Std.Antisymm (eastRingSiteLE ω) :=
  ⟨fun _ _ h1 h2 ↦ congrArg Prod.snd (eastRingKey_injective (le_antisymm h1 h2))⟩

/-- Totality of `eastRingSiteLE ω`. -/
instance instTotalEastRingSiteLE (ω : EastSample (Fin d → ℤ)) :
    Std.Total (eastRingSiteLE ω) :=
  ⟨fun a b ↦ le_total (eastRingKey (eastClockTime ω a.1 a.2, a))
    (eastRingKey (eastClockTime ω b.1 b.2, b))⟩

/-- Finite set of `(site, mark_index)` pairs of rings in `R` occurring in `(0, t]`. -/
def eastRingSiteSet (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    Finset ((Fin d → ℤ) × ℕ) :=
  @Finset.filter ((Fin d → ℤ) × ℕ)
    (fun p ↦ 0 < eastClockTime ω p.1 p.2 ∧ eastClockTime ω p.1 p.2 ≤ t) (Classical.decPred _)
    (R.biUnion fun x ↦ (Finset.range (eastSiteRingCount ω x t)).image fun n ↦ (x, n))

theorem eastRingSiteSet_def (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    eastRingSiteSet R ω t =
      @Finset.filter ((Fin d → ℤ) × ℕ)
        (fun p ↦ 0 < eastClockTime ω p.1 p.2 ∧ eastClockTime ω p.1 p.2 ≤ t) (Classical.decPred _)
        (R.biUnion fun x ↦ (Finset.range (eastSiteRingCount ω x t)).image fun n ↦ (x, n)) := rfl

@[simp, grind =] theorem mem_eastRingSiteSet_iff {R : Finset (Fin d → ℤ)}
    {ω : EastSample (Fin d → ℤ)} {t : ℝ} {p : (Fin d → ℤ) × ℕ} :
    p ∈ eastRingSiteSet R ω t ↔ p.1 ∈ R ∧ p.2 < eastSiteRingCount ω p.1 t ∧
      0 < eastClockTime ω p.1 p.2 ∧ eastClockTime ω p.1 p.2 ≤ t := by
  classical rcases p with ⟨x, n⟩
  simp only [eastRingSiteSet_def, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, hx', _, hn', rfl, rfl⟩, hp, hl⟩ ↦ ⟨hx', hn', hp, hl⟩,
    fun ⟨hx, hn, hp, hl⟩ ↦ ⟨⟨x, hx, n, hn, rfl, rfl⟩, hp, hl⟩⟩

/-- Chronologically ordered list of `(site, mark_index)` pairs of rings in `R` over `(0, t]`. -/
def eastRingSites (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    List ((Fin d → ℤ) × ℕ) :=
  @Finset.sort ((Fin d → ℤ) × ℕ) (eastRingSiteSet R ω t) (eastRingSiteLE ω)
    (Classical.decRel _) _ _ _

theorem eastRingSites_def (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    eastRingSites R ω t =
      @Finset.sort ((Fin d → ℤ) × ℕ) (eastRingSiteSet R ω t) (eastRingSiteLE ω)
        (Classical.decRel _) _ _ _ := rfl

@[simp, grind =] theorem mem_eastRingSites_iff {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} {p : (Fin d → ℤ) × ℕ} :
    p ∈ eastRingSites R ω t ↔ p.1 ∈ R ∧ p.2 < eastSiteRingCount ω p.1 t ∧
      0 < eastClockTime ω p.1 p.2 ∧ eastClockTime ω p.1 p.2 ≤ t := by
  rw [eastRingSites_def,
    @Finset.mem_sort _ (eastRingSiteSet R ω t) (eastRingSiteLE ω) (Classical.decRel _) _ _ _ p,
    mem_eastRingSiteSet_iff]

/-- `eastRingSites R ω t` has no duplicate entries. -/
theorem eastRingSites_nodup (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    (eastRingSites R ω t).Nodup :=
  @Finset.sort_nodup _ (eastRingSiteSet R ω t) (eastRingSiteLE ω) (Classical.decRel _) _ _ _

/-- `eastRingSites R ω t` is pairwise sorted with respect to `eastRingSiteLE ω`. -/
theorem eastRingSites_pairwise (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    (eastRingSites R ω t).Pairwise (eastRingSiteLE ω) :=
  @Finset.pairwise_sort _ (eastRingSiteSet R ω t) (eastRingSiteLE ω) (Classical.decRel _) _ _ _

/-- For `t ≤ 0`, no ring occurs in `(0, t]`, so `eastRingSites R ω t = []`. -/
theorem eastRingSites_of_nonpos (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : t ≤ 0) : eastRingSites R ω t = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun p hp ↦ by
    rcases mem_eastRingSites_iff.mp hp with ⟨_, _, hpos, hle⟩; linarith

/-- Characterization of `eastRingSites R ω t = L` by nodupness, exact membership, and sorting. -/
theorem eastRingSites_eq_iff {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)} {t : ℝ}
    {L : List ((Fin d → ℤ) × ℕ)} :
    eastRingSites R ω t = L ↔
      L.Nodup ∧ (∀ p ∈ L, p.1 ∈ R ∧ p.2 < eastSiteRingCount ω p.1 t ∧
        0 < eastClockTime ω p.1 p.2 ∧ eastClockTime ω p.1 p.2 ≤ t) ∧
      (∀ x ∈ R, ∀ n : ℕ, n < eastSiteRingCount ω x t → 0 < eastClockTime ω x n →
        eastClockTime ω x n ≤ t → (x, n) ∈ L) ∧ L.Pairwise (eastRingSiteLE ω) := by
  refine ⟨fun h ↦ h ▸ ⟨eastRingSites_nodup R ω t, fun _ hp ↦ mem_eastRingSites_iff.mp hp,
    fun x hx n hn hp hl ↦ mem_eastRingSites_iff.mpr ⟨hx, hn, hp, hl⟩,
    eastRingSites_pairwise R ω t⟩, fun ⟨hnd, hsub, hsup, hpair⟩ ↦ ?_⟩
  exact ((List.perm_ext_iff_of_nodup (eastRingSites_nodup R ω t) hnd).mpr fun ⟨x, n⟩ ↦ by
    rw [mem_eastRingSites_iff]
    exact ⟨fun ⟨hx, hn, hp, hl⟩ ↦ hsup x hx n hn hp hl, fun h ↦ hsub _ h⟩).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ Std.Antisymm.antisymm _ _ h1 h2) (eastRingSites_pairwise R ω t) hpair

/-- Canonically sorted list of clock-ring events `(time, site, mark_index)` in `R` over `(0, t]`. -/
def eastRingList (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    List (ℝ × (Fin d → ℤ) × ℕ) :=
  (eastRingSites R ω t).map fun p ↦ (eastClockTime ω p.1 p.2, p)

theorem eastRingList_def (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    eastRingList R ω t = (eastRingSites R ω t).map fun p ↦ (eastClockTime ω p.1 p.2, p) := rfl

@[simp, grind =] theorem mem_eastRingList_iff {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} {e : ℝ × (Fin d → ℤ) × ℕ} :
    e ∈ eastRingList R ω t ↔ e.2.1 ∈ R ∧ e.2.2 < eastSiteRingCount ω e.2.1 t ∧
      e.1 = eastClockTime ω e.2.1 e.2.2 ∧ 0 < e.1 ∧ e.1 ≤ t := by
  rcases e with ⟨s, x, n⟩
  simp only [eastRingList_def, List.mem_map, mem_eastRingSites_iff, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x', n'⟩, ⟨hx, hn, hp, hl⟩, hs, hx_eq⟩
    rcases Prod.mk.inj hx_eq with ⟨rfl, rfl⟩; exact ⟨hx, hn, hs.symm, hs ▸ hp, hs ▸ hl⟩
  · rintro ⟨hx, hn, rfl, hp, hl⟩; exact ⟨(x, n), ⟨hx, hn, hp, hl⟩, rfl, rfl⟩

/-- `eastRingList R ω t` has no duplicate entries. -/
theorem eastRingList_nodup (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    (eastRingList R ω t).Nodup := (eastRingSites_nodup R ω t).map fun _ _ h ↦ congrArg Prod.snd h

/-- `eastRingList R ω t` is pairwise sorted with respect to `eastRingLE`. -/
theorem eastRingList_pairwise (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    (eastRingList R ω t).Pairwise eastRingLE := List.pairwise_map.mpr (eastRingSites_pairwise R ω t)

/-- For `t ≤ 0`, `eastRingList R ω t = []`. -/
theorem eastRingList_of_nonpos (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : t ≤ 0) : eastRingList R ω t = [] := by
  rw [eastRingList_def, eastRingSites_of_nonpos R ω ht]; rfl

/-- Two nodup lists sorted by `eastRingLE` with the same elements are equal. -/
theorem eq_of_nodup_pairwise_eastRingLE {L₁ L₂ : List (ℝ × (Fin d → ℤ) × ℕ)}
    (h1 : L₁.Nodup) (h2 : L₂.Nodup) (hp1 : L₁.Pairwise eastRingLE) (hp2 : L₂.Pairwise eastRingLE)
    (hmem : ∀ e, e ∈ L₁ ↔ e ∈ L₂) : L₁ = L₂ :=
  ((List.perm_ext_iff_of_nodup h1 h2).mpr hmem).eq_of_pairwise
    (fun _ _ _ _ h12 h21 ↦ Std.Antisymm.antisymm _ _ h12 h21) hp1 hp2

/-- Any list `L` with strictly increasing timestamps splits uniquely around any member `e ∈ L` into
strictly earlier and strictly later sublists. -/
theorem list_split_of_pairwise_lt {L : List (ℝ × (Fin d → ℤ) × ℕ)}
    (hp : L.Pairwise (fun a b ↦ a.1 < b.1)) {e : ℝ × (Fin d → ℤ) × ℕ} (he : e ∈ L) :
    L = L.filter (fun a ↦ @decide (a.1 < e.1) (Classical.propDecidable _)) ++ [e] ++
      L.filter (fun a ↦ @decide (e.1 < a.1) (Classical.propDecidable _)) := by
  induction L with
  | nil => simp at he
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hp with ⟨ha_lt, hp_rest⟩
    rcases List.mem_cons.mp he with heq | he_rest
    · subst heq
      have h1 : (e :: rest).filter (fun b ↦ @decide (b.1 < e.1) (Classical.propDecidable _)) =
          [] := List.filter_eq_nil_iff.mpr fun b hb ↦ by
        classical simp only [decide_eq_true_eq]
        exact (List.mem_cons.mp hb).elim (fun h ↦ h ▸ lt_irrefl _) fun hb' ↦
          not_lt_of_gt (ha_lt b hb')
      have h2 : (e :: rest).filter (fun b ↦ @decide (e.1 < b.1) (Classical.propDecidable _)) =
          rest := by
        classical rw [List.filter_cons, ite_eq_right (by simp)]
        exact List.filter_eq_self.mpr fun b hb ↦ by simp [ha_lt b hb]
      rw [h1, h2]; rfl
    · have hae : a.1 < e.1 := ha_lt e he_rest
      classical rw [List.filter_cons, List.filter_cons,
        ite_eq_left (decide_eq_true_eq.mpr hae), ite_eq_right (by simp [not_lt_of_gt hae])]
      simp only [List.cons_append]; exact congrArg (a :: ·) (ih hp_rest he_rest)

end RingExtraction

/-! ### Finite-region chronological replay -/

section FiniteReplay
variable {d : ℕ}

/-- Single fold step for finite-region replay with external boundary `ext`. -/
def replayRingStepWithExt (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (st : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool))
    (e : ℝ × (Fin d → ℤ) × ℕ) : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool) :=
  if ∃ y ∈ eastPredecessors e.2.1, (if y ∈ R then st.1 y else ext e.1 y) = false then
    (setCoord st.1 e.2.1 (eastProposedSpin ω e.2.1 e.2.2), setCoord st.2 e.2.1 true)
  else st

theorem replayRingStepWithExt_def (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (st : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool))
    (e : ℝ × (Fin d → ℤ) × ℕ) :
    replayRingStepWithExt R ext ω st e =
      if ∃ y ∈ eastPredecessors e.2.1, (if y ∈ R then st.1 y else ext e.1 y) = false then
        (setCoord st.1 e.2.1 (eastProposedSpin ω e.2.1 e.2.2), setCoord st.2 e.2.1 true)
      else st := rfl

/-- A ring event `e` leaves both spin and update-indicator unchanged at every site `z ≠ e.2.1`. -/
theorem replayStep_of_ne (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (st : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool))
    (e : ℝ × (Fin d → ℤ) × ℕ) {z : Fin d → ℤ} (hz : z ≠ e.2.1) :
    (replayRingStepWithExt R ext ω st e).1 z = st.1 z ∧
      (replayRingStepWithExt R ext ω st e).2 z = st.2 z := by
  rw [replayRingStepWithExt_def]; split_ifs
  · exact ⟨setCoord_of_ne _ _ hz, setCoord_of_ne _ _ hz⟩
  · exact ⟨rfl, rfl⟩

/-- Once the update-indicator at `z` is `true`, folding further ring events preserves `true`. -/
theorem foldl_replayStep_updated_mono (R : Finset (Fin d → ℤ))
    (ext : ℝ → (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (st : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool))
    (rings : List (ℝ × (Fin d → ℤ) × ℕ)) {z : Fin d → ℤ} (hz : st.2 z = true) :
    (rings.foldl (replayRingStepWithExt R ext ω) st).2 z = true := by
  induction rings generalizing st with
  | nil => exact hz
  | cons e rest ih =>
    refine ih (replayRingStepWithExt R ext ω st e) ?_
    by_cases hze : z = e.2.1
    · subst hze; rw [replayRingStepWithExt_def]; split_ifs <;> simp [hz]
    · rw [(replayStep_of_ne R ext ω st e hze).2, hz]

/-- If the update-indicator at `z` remains `false` after folding `rings`, then `st.2 z = false` and
the spin at `z` equals `st.1 z`. -/
theorem foldl_replayStep_eq_init_of_not_updated (R : Finset (Fin d → ℤ))
    (ext : ℝ → (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    (st : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool))
    (rings : List (ℝ × (Fin d → ℤ) × ℕ)) {z : Fin d → ℤ}
    (hz : (rings.foldl (replayRingStepWithExt R ext ω) st).2 z = false) :
    st.2 z = false ∧ (rings.foldl (replayRingStepWithExt R ext ω) st).1 z = st.1 z := by
  induction rings generalizing st with
  | nil => exact ⟨hz, rfl⟩
  | cons e rest ih =>
    obtain ⟨h1, h2⟩ := ih (replayRingStepWithExt R ext ω st e) hz
    by_cases hze : z = e.2.1
    · subst hze; rw [replayRingStepWithExt_def] at h1
      split_ifs at h1 with hf
      · simp at h1
      · refine ⟨h1, h2.trans ?_⟩; rw [replayRingStepWithExt_def, ite_eq_right hf]
    · have hs := replayStep_of_ne R ext ω st e hze; exact ⟨hs.2 ▸ h1, h2.trans hs.1⟩

/-- Chronological replay over `rings` inside `R` with exterior `ext`, returning `(spin, updated)`.
-/
def replayRingListWithExt (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (rings : List (ℝ × (Fin d → ℤ) × ℕ)) :
    ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool) :=
  rings.foldl (replayRingStepWithExt R ext ω) (η, fun _ ↦ false)

theorem replayRingListWithExt_def (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (rings : List (ℝ × (Fin d → ℤ) × ℕ)) :
    replayRingListWithExt R ext η ω rings =
      rings.foldl (replayRingStepWithExt R ext ω) (η, fun _ ↦ false) := rfl

@[simp, grind =] theorem replayRingListWithExt_nil (R : Finset (Fin d → ℤ))
    (ext : ℝ → (Fin d → ℤ) → Bool) (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) :
    replayRingListWithExt R ext η ω [] = (η, fun _ ↦ false) := rfl

/-- If `z` is not updated during `replayRingListWithExt`, its final spin equals `η z`. -/
theorem replayRingListWithExt_eq_init_of_not_updated {R : Finset (Fin d → ℤ)}
    {ext : ℝ → (Fin d → ℤ) → Bool} {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    {rings : List (ℝ × (Fin d → ℤ) × ℕ)} {z : Fin d → ℤ}
    (hz : (replayRingListWithExt R ext η ω rings).2 z = false) :
    (replayRingListWithExt R ext η ω rings).1 z = η z :=
  (foldl_replayStep_eq_init_of_not_updated R ext ω (η, fun _ ↦ false) rings hz).2

/-- Finite-region spin configuration at time `t` replayed with external trajectory `ext`. -/
def eastReplayWithExt (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (t : ℝ) : (Fin d → ℤ) → Bool :=
  (replayRingListWithExt R ext η ω (eastRingList R ω t)).1

theorem eastReplayWithExt_def (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    eastReplayWithExt R ext η ω t = (replayRingListWithExt R ext η ω (eastRingList R ω t)).1 := rfl

/-- Finite-region spin configuration at time `t` replayed with frozen exterior `η`. -/
def eastReplay (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (t : ℝ) : (Fin d → ℤ) → Bool :=
  eastReplayWithExt R (fun _ y ↦ η y) η ω t

theorem eastReplay_def (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    eastReplay R η ω t = eastReplayWithExt R (fun _ y ↦ η y) η ω t := rfl

/-- Update-indicator flag at `x` by time `t` during finite-region replay with exterior `ext`. -/
def eastReplayUpdatedWithExt (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (t : ℝ) (x : Fin d → ℤ) : Bool :=
  (replayRingListWithExt R ext η ω (eastRingList R ω t)).2 x

theorem eastReplayUpdatedWithExt_def (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) (t : ℝ) (x : Fin d → ℤ) :
    eastReplayUpdatedWithExt R ext η ω t x =
      (replayRingListWithExt R ext η ω (eastRingList R ω t)).2 x := rfl

/-- Update-indicator flag at `x` by time `t` during finite-region replay with frozen exterior `η`.
-/
def eastReplayUpdated (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (t : ℝ) (x : Fin d → ℤ) : Bool :=
  eastReplayUpdatedWithExt R (fun _ y ↦ η y) η ω t x

theorem eastReplayUpdated_def (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (t : ℝ) (x : Fin d → ℤ) :
    eastReplayUpdated R η ω t x = eastReplayUpdatedWithExt R (fun _ y ↦ η y) η ω t x := rfl

/-- For `t ≤ 0`, `eastReplayWithExt R ext η ω t = η`. -/
theorem eastReplayWithExt_of_nonpos (R : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ)) {t : ℝ} (ht : t ≤ 0) :
    eastReplayWithExt R ext η ω t = η := by
  rw [eastReplayWithExt_def, eastRingList_of_nonpos R ω ht]; rfl

/-- For `t ≤ 0`, `eastReplay R η ω t = η`. -/
theorem eastReplay_of_nonpos (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) {t : ℝ} (ht : t ≤ 0) : eastReplay R η ω t = η :=
  eastReplayWithExt_of_nonpos R (fun _ y ↦ η y) η ω ht

/-- For `t ≤ 0`, `eastReplayUpdatedWithExt R ext η ω t x = false`. -/
theorem eastReplayUpdatedWithExt_of_nonpos (R : Finset (Fin d → ℤ))
    (ext : ℝ → (Fin d → ℤ) → Bool) (η : (Fin d → ℤ) → Bool) (ω : EastSample (Fin d → ℤ))
    {t : ℝ} (ht : t ≤ 0) (x : Fin d → ℤ) : eastReplayUpdatedWithExt R ext η ω t x = false := by
  rw [eastReplayUpdatedWithExt_def, eastRingList_of_nonpos R ω ht]; rfl

/-- For `t ≤ 0`, `eastReplayUpdated R η ω t x = false`. -/
theorem eastReplayUpdated_of_nonpos (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) {t : ℝ} (ht : t ≤ 0) (x : Fin d → ℤ) :
    eastReplayUpdated R η ω t x = false :=
  eastReplayUpdatedWithExt_of_nonpos R (fun _ y ↦ η y) η ω ht x

end FiniteReplay

/-! ### Local clock non-degeneracy and causal-chain stabilization -/

section CausalStabilization
variable {d : ℕ}

private theorem eastPastBall_subset_of_pred {x y : Fin d → ℤ} {k : ℕ}
    (hy : y ∈ eastPredecessors x) : eastPastBall y k ⊆ eastPastBall x (k + 1) := by
  intro z hz; rw [mem_eastPastBall_iff] at hz ⊢
  refine ⟨fun i ↦ (hz.1 i).trans (le_of_mem_eastPredecessors hy i), ?_⟩
  have := sum_eq_sub_one_of_mem_eastPredecessors hy
  have : ∑ i : Fin d, (x i - z i) = (∑ i : Fin d, (y i - z i)) + 1 := by
    simp only [Finset.sum_sub_distrib]; linarith
  push_cast; linarith [hz.2]

/-- Local non-degeneracy of clock rings on `R` up to time `t`. -/
def HasGoodClocksOn (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) : Prop :=
  (∀ y ∈ R, ∃ N : ℕ, t < eastClockTime ω y N) ∧
  (∀ y ∈ R, ∀ z ∈ R, ∀ m n : ℕ,
    0 < eastClockTime ω y m → eastClockTime ω y m ≤ t →
    0 < eastClockTime ω z n → eastClockTime ω z n ≤ t →
    (y ≠ z ∨ m ≠ n) → eastClockTime ω y m ≠ eastClockTime ω z n)

@[simp, grind =] theorem hasGoodClocksOn_iff (R : Finset (Fin d → ℤ))
    (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    HasGoodClocksOn R ω t ↔
      (∀ y ∈ R, ∃ N : ℕ, t < eastClockTime ω y N) ∧
        (∀ y ∈ R, ∀ z ∈ R, ∀ m n : ℕ,
          0 < eastClockTime ω y m → eastClockTime ω y m ≤ t →
          0 < eastClockTime ω z n → eastClockTime ω z n ≤ t →
          (y ≠ z ∨ m ≠ n) → eastClockTime ω y m ≠ eastClockTime ω z n) := Iff.rfl

theorem hasGoodClocksOn_def (R : Finset (Fin d → ℤ)) (ω : EastSample (Fin d → ℤ)) (t : ℝ) :
    HasGoodClocksOn R ω t =
      ((∀ y ∈ R, ∃ N : ℕ, t < eastClockTime ω y N) ∧
        (∀ y ∈ R, ∀ z ∈ R, ∀ m n : ℕ,
          0 < eastClockTime ω y m → eastClockTime ω y m ≤ t →
          0 < eastClockTime ω z n → eastClockTime ω z n ≤ t →
          (y ≠ z ∨ m ≠ n) → eastClockTime ω y m ≠ eastClockTime ω z n)) := rfl

/-- `HasGoodClocksOn` is antitone in the time horizon `t`. -/
theorem HasGoodClocksOn.mono_time {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {s t : ℝ} (hst : s ≤ t) (h : HasGoodClocksOn R ω t) : HasGoodClocksOn R ω s :=
  ⟨fun y hy ↦ let ⟨N, hN⟩ := h.1 y hy; ⟨N, lt_of_le_of_lt hst hN⟩,
   fun y hy z hz m n hp1 hl1 hp2 hl2 hne ↦
     h.2 y hy z hz m n hp1 (hl1.trans hst) hp2 (hl2.trans hst) hne⟩

/-- `HasGoodClocksOn` is antitone in the finite region `R`. -/
theorem HasGoodClocksOn.mono_region {R₁ R₂ : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} (hsub : R₁ ⊆ R₂) (h : HasGoodClocksOn R₂ ω t) : HasGoodClocksOn R₁ ω t :=
  ⟨fun y hy ↦ h.1 y (hsub hy), fun y hy z hz ↦ h.2 y (hsub hy) z (hsub hz)⟩

/-- Any globally non-degenerate clock configuration `IsGoodClockConfig ω` satisfies
`HasGoodClocksOn R ω t` on every finite region `R` and horizon `t`. -/
theorem IsGoodClockConfig.hasGoodClocksOn {ω : EastSample (Fin d → ℤ)} (h : IsGoodClockConfig ω)
    (R : Finset (Fin d → ℤ)) (t : ℝ) : HasGoodClocksOn R ω t :=
  ⟨fun y _ ↦ h.unbounded y t, fun _ _ _ _ _ _ _ _ _ _ hne ↦ h.distinct hne⟩

/-- Local Swart goodness on `eastPastBall x K` up to time `t`. -/
def IsLocalSwartGood (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) (K : ℕ) : Prop :=
  ¬ HasEastClockChain ω x t K ∧ HasGoodClocksOn (eastPastBall x K) ω t

@[simp, grind =] theorem isLocalSwartGood_iff (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ)
    (t : ℝ) (K : ℕ) :
    IsLocalSwartGood ω x t K ↔
      ¬ HasEastClockChain ω x t K ∧ HasGoodClocksOn (eastPastBall x K) ω t := Iff.rfl

theorem isLocalSwartGood_def (ω : EastSample (Fin d → ℤ)) (x : Fin d → ℤ) (t : ℝ) (K : ℕ) :
    IsLocalSwartGood ω x t K =
      (¬ HasEastClockChain ω x t K ∧ HasGoodClocksOn (eastPastBall x K) ω t) := rfl

/-- Every Swart-good sample `ω` admits a local Swart-good cutoff `K` at every `(x, t)`. -/
theorem IsSwartGoodSample.exists_isLocalSwartGood {ω : EastSample (Fin d → ℤ)}
    (h : IsSwartGoodSample ω) (x : Fin d → ℤ) (t : ℝ) : ∃ K : ℕ, IsLocalSwartGood ω x t K :=
  let ⟨K, hK⟩ := h.2 x t; ⟨K, hK, h.1.hasGoodClocksOn (eastPastBall x K) t⟩

/-- Under `HasGoodClocksOn R ω t`, membership in `eastRingList R ω t` is characterized without an
explicit `eastSiteRingCount` bound. -/
theorem mem_eastRingList_of_good {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} (h : HasGoodClocksOn R ω t) {e : ℝ × (Fin d → ℤ) × ℕ} :
    e ∈ eastRingList R ω t ↔
      e.2.1 ∈ R ∧ e.1 = eastClockTime ω e.2.1 e.2.2 ∧ 0 < e.1 ∧ e.1 ≤ t := by
  rw [mem_eastRingList_iff]
  exact ⟨fun ⟨hx, _, hs, hp, hl⟩ ↦ ⟨hx, hs, hp, hl⟩, fun ⟨hx, hs, hp, hl⟩ ↦
    ⟨hx, (lt_eastSiteRingCount_iff_of_exists (h.1 e.2.1 hx)).mpr (hs ▸ hl), hs, hp, hl⟩⟩

/-- Under `HasGoodClocksOn R ω t`, timestamps in `eastRingList R ω t` are strictly increasing. -/
theorem HasGoodClocksOn.pairwise_lt {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} (h : HasGoodClocksOn R ω t) :
    (eastRingList R ω t).Pairwise (fun a b ↦ a.1 < b.1) := by
  refine ((eastRingList_pairwise R ω t).and (eastRingList_nodup R ω t)).imp_of_mem
    fun {a b} ha hb ⟨hle, hne⟩ ↦ ?_
  have ha' := mem_eastRingList_iff.mp ha; have hb' := mem_eastRingList_iff.mp hb
  refine lt_of_le_of_ne (eastRingLE_fst_le hle) fun heq ↦ ?_
  have hneq : a.2.1 ≠ b.2.1 ∨ a.2.2 ≠ b.2.2 := by
    by_contra hc; push Not at hc; exact hne (Prod.ext heq (Prod.ext hc.1 hc.2))
  exact h.2 a.2.1 ha'.1 b.2.1 hb'.1 a.2.2 b.2.2 (ha'.2.2.1 ▸ ha'.2.2.2.1)
    (ha'.2.2.1 ▸ ha'.2.2.2.2) (hb'.2.2.1 ▸ hb'.2.2.2.1) (hb'.2.2.1 ▸ hb'.2.2.2.2)
    hneq (by rw [← ha'.2.2.1, ← hb'.2.2.1, heq])

/-- Filtering `eastRingList R ω t` to a subregion `B ⊆ R` under `HasGoodClocksOn R ω t` yields
`eastRingList B ω t`. -/
theorem eastRingList_filter_region {B R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} (hsub : B ⊆ R) (hR : HasGoodClocksOn R ω t) :
    eastRingList B ω t = (eastRingList R ω t).filter (fun e ↦ decide (e.2.1 ∈ B)) :=
  eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup B ω t)
    ((eastRingList_nodup R ω t).filter _) (eastRingList_pairwise B ω t)
    ((eastRingList_pairwise R ω t).filter _) fun e ↦ by
    rw [List.mem_filter, decide_eq_true_eq, mem_eastRingList_of_good (hR.mono_region hsub),
      mem_eastRingList_of_good hR]
    exact ⟨fun ⟨hx, hs, hp, hl⟩ ↦ ⟨⟨hsub hx, hs, hp, hl⟩, hx⟩,
      fun ⟨⟨_, hs, hp, hl⟩, hx⟩ ↦ ⟨hx, hs, hp, hl⟩⟩

/-- Filtering `eastRingList R ω t` to timestamps `≤ s` (for `s ≤ t`) yields `eastRingList R ω s`. -/
theorem eastRingList_filter_le_eq {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {s t : ℝ} (h : HasGoodClocksOn R ω t) (hst : s ≤ t) :
    (eastRingList R ω t).filter (fun a ↦ @decide (a.1 ≤ s) (Classical.propDecidable _)) =
      eastRingList R ω s :=
  eq_of_nodup_pairwise_eastRingLE ((eastRingList_nodup R ω t).filter _) (eastRingList_nodup R ω s)
    ((eastRingList_pairwise R ω t).filter _) (eastRingList_pairwise R ω s) fun e ↦ by
    classical rw [List.mem_filter, decide_eq_true_eq, mem_eastRingList_of_good h,
      mem_eastRingList_of_good (h.mono_time hst)]
    exact ⟨fun ⟨⟨hx, hs, hp, _⟩, hl⟩ ↦ ⟨hx, hs, hp, hl⟩,
      fun ⟨hx, hs, hp, hl⟩ ↦ ⟨⟨hx, hs, hp, hl.trans hst⟩, hl⟩⟩

/-- If `pref ++ [e] ++ suff = eastRingList R ω t` under `HasGoodClocksOn R ω t`, then
`eastRingList R ω e.1 = pref ++ [e]`. -/
theorem eastRingList_split_prefix {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {t : ℝ} (h : HasGoodClocksOn R ω t) {e : ℝ × (Fin d → ℤ) × ℕ}
    {pref suff : List (ℝ × (Fin d → ℤ) × ℕ)} (hcat : pref ++ [e] ++ suff = eastRingList R ω t) :
    eastRingList R ω e.1 = pref ++ [e] := by
  have he_le : e.1 ≤ t := (mem_eastRingList_iff.mp (by rw [← hcat]; simp)).2.2.2.2
  have hlt := h.pairwise_lt
  have hp_lt : ∀ a ∈ pref, a.1 < e.1 := fun a ha ↦ by
    have h' := hlt; rw [← hcat, List.append_assoc, List.pairwise_append] at h'
    exact h'.2.2 a ha e List.mem_cons_self
  have hs_gt : ∀ a ∈ suff, e.1 < a.1 := fun a ha ↦ by
    have h' := hlt; rw [← hcat, List.pairwise_append] at h'
    exact h'.2.2 e (by simp) a ha
  rw [← eastRingList_filter_le_eq h he_le, ← hcat, List.filter_append, List.filter_append,
    List.filter_eq_self.mpr fun a ha ↦ by classical simp [(hp_lt a ha).le],
    show [e].filter (fun a ↦ @decide (a.1 ≤ e.1) (Classical.propDecidable _)) = [e] from by
      classical simp,
    List.filter_eq_nil_iff.mpr fun a ha ↦ by classical simp [not_le.mpr (hs_gt a ha)],
    List.append_nil]

/-- Under `HasGoodClocksOn R ω t` and `s ≤ t`, `eastRingList R ω t` extends `eastRingList R ω s`
by a suffix of rings strictly after `s`. -/
theorem eastRingList_eq_append_of_le {R : Finset (Fin d → ℤ)} {ω : EastSample (Fin d → ℤ)}
    {s t : ℝ} (h : HasGoodClocksOn R ω t) (hst : s ≤ t) :
    ∃ suff : List (ℝ × (Fin d → ℤ) × ℕ),
      eastRingList R ω t = eastRingList R ω s ++ suff ∧ ∀ e ∈ suff, s < e.1 := by
  have hsplit : ∀ L : List (ℝ × (Fin d → ℤ) × ℕ), L.Pairwise eastRingLE →
      L = L.filter (fun a ↦ @decide (a.1 ≤ s) (Classical.propDecidable _)) ++
        L.filter (fun a ↦ @decide (s < a.1) (Classical.propDecidable _)) := by
    intro L hp; induction L with
    | nil => rfl
    | cons a rest ih =>
      rcases List.pairwise_cons.mp hp with ⟨ha, hpr⟩
      by_cases has : a.1 ≤ s
      · classical rw [List.filter_cons, List.filter_cons,
          ite_eq_left (decide_eq_true_eq.mpr has), ite_eq_right (by simp [not_lt.mpr has])]
        exact congrArg (a :: ·) (ih hpr)
      · have hgt : s < a.1 := lt_of_not_ge has
        have hall : ∀ b ∈ rest, s < b.1 := fun b hb ↦
          lt_of_lt_of_le hgt (eastRingLE_fst_le (ha b hb))
        classical rw [List.filter_cons, List.filter_cons,
          ite_eq_right (by simp [not_le.mpr hgt]), ite_eq_left (decide_eq_true_eq.mpr hgt),
          List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [not_le.mpr (hall b hb)],
          List.filter_eq_self.mpr fun b hb ↦ by simp [hall b hb]]; rfl
  refine ⟨(eastRingList R ω t).filter (fun a ↦ @decide (s < a.1) (Classical.propDecidable _)), ?_,
    fun _ he ↦ by classical exact decide_eq_true_eq.mp (List.mem_filter.mp he).2⟩
  rw [← eastRingList_filter_le_eq h hst]; exact hsplit _ (eastRingList_pairwise R ω t)

private theorem replay_congr_subset {B R : Finset (Fin d → ℤ)}
    {extB extR : ℝ → (Fin d → ℤ) → Bool} {η : (Fin d → ℤ) → Bool}
    {ω : EastSample (Fin d → ℤ)} {s : ℝ} (hsub : B ⊆ R) (hR : HasGoodClocksOn R ω s) :
    ∀ L suff : List (ℝ × (Fin d → ℤ) × ℕ), L ++ suff = eastRingList R ω s →
      ∀ (y : Fin d → ℤ) (k : ℕ), eastPastBall y k ⊆ B →
        (∀ a ∈ L, a.2.1 = y → ¬ HasEastClockChain ω y a.1 k) →
        (replayRingListWithExt B extB η ω (L.filter (fun e ↦ decide (e.2.1 ∈ B)))).1 y =
          (replayRingListWithExt R extR η ω L).1 y ∧
        (replayRingListWithExt B extB η ω (L.filter (fun e ↦ decide (e.2.1 ∈ B)))).2 y =
          (replayRingListWithExt R extR η ω L).2 y := by
  intro L; refine List.reverseRecOn L (fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩) fun L e ih suff hcat y k ↦
    fun hB hnc ↦ ?_
  have hIH := ih (e :: suff) (by simpa [List.append_assoc] using hcat)
  have hnc_L : ∀ a ∈ L, a.2.1 = y → ¬ HasEastClockChain ω y a.1 k := fun a ha ↦ hnc a (by simp [ha])
  set stB := replayRingListWithExt B extB η ω (L.filter (fun a ↦ decide (a.2.1 ∈ B)))
  set stR := replayRingListWithExt R extR η ω L
  have hstepR : replayRingListWithExt R extR η ω (L ++ [e]) =
      replayRingStepWithExt R extR ω stR e := by simp [replayRingListWithExt_def, stR]
  by_cases hy : y = e.2.1
  · subst hy; have heB : e.2.1 ∈ B := hB (self_mem_eastPastBall e.2.1 k)
    have hstepB : replayRingListWithExt B extB η ω
        ((L ++ [e]).filter (fun a ↦ decide (a.2.1 ∈ B))) =
        replayRingStepWithExt B extB ω stB e := by
      simp [replayRingListWithExt_def, List.filter_append, heB, stB]
    have hnc_e : ¬ HasEastClockChain ω e.2.1 e.1 k := hnc e (by simp) rfl
    cases k with
    | zero => exact (hnc_e trivial).elim
    | succ k' =>
      have he_mem : e ∈ eastRingList R ω s := by rw [← hcat]; simp
      have he_info := (mem_eastRingList_of_good hR).mp he_mem
      have ha_lt : ∀ a ∈ L, a.1 < e.1 := fun a ha ↦ by
        have h' := hR.pairwise_lt; rw [← hcat, List.append_assoc, List.pairwise_append] at h'
        exact h'.2.2 a ha e List.mem_cons_self
      have hfac :
          (∃ z ∈ eastPredecessors e.2.1, (if z ∈ B then stB.1 z else extB e.1 z) = false) ↔
          (∃ z ∈ eastPredecessors e.2.1, (if z ∈ R then stR.1 z else extR e.1 z) = false) := by
        refine exists_congr fun z ↦ and_congr_right fun hz ↦ ?_
        have hsub_z : eastPastBall z k' ⊆ B := (eastPastBall_subset_of_pred hz).trans hB
        have hzB : z ∈ B := hsub_z (self_mem_eastPastBall z k')
        have hnc_z : ∀ a ∈ L, a.2.1 = z → ¬ HasEastClockChain ω z a.1 k' := fun a ha _ hcz ↦
          hnc_e ⟨e.2.2, he_info.2.1 ▸ he_info.2.2.1, by rw [← he_info.2.1], z, hz,
            by rw [← he_info.2.1]; exact hasEastClockChain_mono_time (ha_lt a ha).le hcz⟩
        simp [hzB, hsub hzB, (hIH z k' hsub_z hnc_z).1]
      rw [hstepB, hstepR, replayRingStepWithExt_def, replayRingStepWithExt_def]
      by_cases hf : ∃ z ∈ eastPredecessors e.2.1, (if z ∈ B then stB.1 z else extB e.1 z) = false
      · rw [ite_eq_left hf, ite_eq_left (hfac.mp hf)]; simp
      · rw [ite_eq_right hf, ite_eq_right fun h ↦ hf (hfac.mpr h)]
        exact hIH e.2.1 (k' + 1) hB hnc_L
  · rw [hstepR, (replayStep_of_ne R extR ω stR e hy).1, (replayStep_of_ne R extR ω stR e hy).2]
    by_cases heB : e.2.1 ∈ B
    · rw [show replayRingListWithExt B extB η ω ((L ++ [e]).filter (fun a ↦ decide (a.2.1 ∈ B))) =
          replayRingStepWithExt B extB ω stB e from by
            simp [replayRingListWithExt_def, List.filter_append, heB, stB],
        (replayStep_of_ne B extB ω stB e hy).1, (replayStep_of_ne B extB ω stB e hy).2]
      exact hIH y k hB hnc_L
    · rw [show (L ++ [e]).filter (fun a ↦ decide (a.2.1 ∈ B)) =
          L.filter (fun a ↦ decide (a.2.1 ∈ B)) from by simp [List.filter_append, heB]]
      exact hIH y k hB hnc_L

/-- **Master causal-chain invariance theorem**: whenever `R₁, R₂` contain `eastPastBall x K`, have
non-degenerate clocks up to `t`, and `ω` has no causal chain of length `K` from `(x, t)`, finite
replays with arbitrary external trajectories `ext₁, ext₂` agree identically at `(s, x)` for every
`s ≤ t` in both final spin and update flag. -/
theorem eastReplayWithExt_congr_causal {R₁ R₂ : Finset (Fin d → ℤ)}
    {ext₁ ext₂ : ℝ → (Fin d → ℤ) → Bool} {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    {x : Fin d → ℤ} {s t : ℝ} {K : ℕ} (hst : s ≤ t)
    (h1 : HasGoodClocksOn R₁ ω t) (h2 : HasGoodClocksOn R₂ ω t)
    (hR1 : eastPastBall x K ⊆ R₁) (hR2 : eastPastBall x K ⊆ R₂)
    (hnc : ¬ HasEastClockChain ω x t K) :
    eastReplayWithExt R₁ ext₁ η ω s x = eastReplayWithExt R₂ ext₂ η ω s x ∧
      eastReplayUpdatedWithExt R₁ ext₁ η ω s x = eastReplayUpdatedWithExt R₂ ext₂ η ω s x := by
  have hnc_a (R : Finset (Fin d → ℤ)) :
      ∀ a ∈ eastRingList R ω s, a.2.1 = x → ¬ HasEastClockChain ω x a.1 K := fun a ha _ hc ↦
    hnc (hasEastClockChain_mono_time ((mem_eastRingList_iff.mp ha).2.2.2.2.trans hst) hc)
  have c1 := replay_congr_subset (extB := fun _ y ↦ η y) (extR := ext₁) (η := η) hR1
    (h1.mono_time hst) (eastRingList R₁ ω s) [] (List.append_nil _) x K (Finset.Subset.refl _)
    (hnc_a R₁)
  have c2 := replay_congr_subset (extB := fun _ y ↦ η y) (extR := ext₂) (η := η) hR2
    (h2.mono_time hst) (eastRingList R₂ ω s) [] (List.append_nil _) x K (Finset.Subset.refl _)
    (hnc_a R₂)
  rw [← eastRingList_filter_region hR1 (h1.mono_time hst)] at c1
  rw [← eastRingList_filter_region hR2 (h2.mono_time hst)] at c2
  exact ⟨c1.1.symm.trans c2.1, c1.2.symm.trans c2.2⟩

/-- Under `IsGoodClockConfig ω` and `¬ HasEastClockChain ω x t K`, finite-region spin replay on any
`R ⊇ eastPastBall x K` agrees with replay on `eastPastBall x K`. -/
theorem eastReplay_congr_of_not_hasEastClockChain {R : Finset (Fin d → ℤ)}
    {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hgood : IsGoodClockConfig ω) (hnc : ¬ HasEastClockChain ω x t K)
    (hsub : eastPastBall x K ⊆ R) :
    eastReplay R η ω t x = eastReplay (eastPastBall x K) η ω t x :=
  (eastReplayWithExt_congr_causal le_rfl (hgood.hasGoodClocksOn R t) (hgood.hasGoodClocksOn _ t)
    hsub (Finset.Subset.refl _) hnc).1

/-- Under `IsGoodClockConfig ω` and `¬ HasEastClockChain ω x t K`, finite-region update-flag replay
on any `R ⊇ eastPastBall x K` agrees with replay on `eastPastBall x K`. -/
theorem eastReplayUpdated_congr_of_not_hasEastClockChain {R : Finset (Fin d → ℤ)}
    {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hgood : IsGoodClockConfig ω) (hnc : ¬ HasEastClockChain ω x t K)
    (hsub : eastPastBall x K ⊆ R) :
    eastReplayUpdated R η ω t x = eastReplayUpdated (eastPastBall x K) η ω t x :=
  (eastReplayWithExt_congr_causal le_rfl (hgood.hasGoodClocksOn R t) (hgood.hasGoodClocksOn _ t)
    hsub (Finset.Subset.refl _) hnc).2

/-- Past-cone-and-time invariance of `IsLocalSwartGood ω x t K`. -/
theorem isLocalSwartGood_iff_of_pastCone_le {ω₁ ω₂ : EastSample (Fin d → ℤ)}
    {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hclock_le : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t ↔ eastClockTime ω₂ y n ≤ t)
    (hclock_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastClockTime ω₁ y n = eastClockTime ω₂ y n) :
    IsLocalSwartGood ω₁ x t K ↔ IsLocalSwartGood ω₂ x t K := by
  have hsub := eastPastBall_subset_eastPastCone x K
  have hball : ∀ y ∈ eastPastBall x K, ∀ n : ℕ,
      (eastClockTime ω₁ y n ≤ t ∨ eastClockTime ω₂ y n ≤ t) →
      eastClockTime ω₁ y n = eastClockTime ω₂ y n := fun y hy n hor ↦
    hclock_eq y (hsub (Finset.mem_coe.mpr hy)) n
      (hor.elim id (hclock_le y (hsub (Finset.mem_coe.mpr hy)) n).mpr)
  rw [isLocalSwartGood_iff, isLocalSwartGood_iff, hasGoodClocksOn_iff, hasGoodClocksOn_iff]
  refine and_congr (not_congr (hasEastClockChain_congr_pastBall hball)) (and_congr
    (forall₂_congr fun y hy ↦ exists_congr fun N ↦ by
      rw [← not_le, ← not_le, hclock_le y (hsub (Finset.mem_coe.mpr hy)) N])
    (forall₂_congr fun y hy ↦ forall₂_congr fun z hz ↦ forall₂_congr fun m n ↦
      ⟨fun h hp1 hl1 hp2 hl2 hne ↦ by
        have e1 := hball y hy m (Or.inr hl1); have e2 := hball z hz n (Or.inr hl2)
        rw [← e1, ← e2]
        exact h (e1.symm ▸ hp1) (e1.symm ▸ hl1) (e2.symm ▸ hp2) (e2.symm ▸ hl2) hne,
      fun h hp1 hl1 hp2 hl2 hne ↦ by
        have e1 := hball y hy m (Or.inl hl1); have e2 := hball z hz n (Or.inl hl2)
        rw [e1, e2]; exact h (e1 ▸ hp1) (e1 ▸ hl1) (e2 ▸ hp2) (e2 ▸ hl2) hne⟩))

/-- Past-cone-and-time invariance of finite-region replay on `eastPastBall x K`. -/
theorem eastReplay_congr_pastBall_le {η₁ η₂ : (Fin d → ℤ) → Bool}
    {ω₁ ω₂ : EastSample (Fin d → ℤ)} {x : Fin d → ℤ} {t : ℝ} {K : ℕ}
    (hη : ∀ y ∈ eastPastCone x, η₁ y = η₂ y)
    (hclock_le : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t ↔ eastClockTime ω₂ y n ≤ t)
    (hclock_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastClockTime ω₁ y n = eastClockTime ω₂ y n)
    (hmark_eq : ∀ y ∈ eastPastCone x, ∀ n : ℕ,
      eastClockTime ω₁ y n ≤ t → eastProposedSpin ω₁ y n = eastProposedSpin ω₂ y n) :
    ∀ u ∈ eastPastBall x K,
      eastReplay (eastPastBall x K) η₁ ω₁ t u = eastReplay (eastPastBall x K) η₂ ω₂ t u ∧
      eastReplayUpdated (eastPastBall x K) η₁ ω₁ t u =
        eastReplayUpdated (eastPastBall x K) η₂ ω₂ t u := by
  set R := eastPastBall x K; have hsub := eastPastBall_subset_eastPastCone x K
  have hcnt : ∀ y ∈ R, eastSiteRingCount ω₁ y t = eastSiteRingCount ω₂ y t := fun y hy ↦
    eastSiteRingCount_congr (hclock_le y (hsub (Finset.mem_coe.mpr hy)))
  have hlist : eastRingList R ω₁ t = eastRingList R ω₂ t :=
    eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup R ω₁ t) (eastRingList_nodup R ω₂ t)
      (eastRingList_pairwise R ω₁ t) (eastRingList_pairwise R ω₂ t) fun ⟨s, y, n⟩ ↦ by
      simp only [mem_eastRingList_iff]
      refine ⟨fun ⟨hy, hn, hs, hp, hl⟩ ↦ ⟨hy, hcnt y hy ▸ hn, ?_, hp, hl⟩,
        fun ⟨hy, hn, hs, hp, hl⟩ ↦ ⟨hy, (hcnt y hy).symm ▸ hn, ?_, hp, hl⟩⟩
      · exact hs.trans (hclock_eq y (hsub (Finset.mem_coe.mpr hy)) n (hs ▸ hl))
      · exact hs.trans (hclock_eq y (hsub (Finset.mem_coe.mpr hy)) n
          ((hclock_le y (hsub (Finset.mem_coe.mpr hy)) n).mpr (hs ▸ hl))).symm
  have hfold : ∀ L : List (ℝ × (Fin d → ℤ) × ℕ),
      (∀ e ∈ L, e.2.1 ∈ R ∧ eastClockTime ω₁ e.2.1 e.2.2 ≤ t) →
      ∀ u ∈ R,
        (replayRingListWithExt R (fun _ y ↦ η₁ y) η₁ ω₁ L).1 u =
          (replayRingListWithExt R (fun _ y ↦ η₂ y) η₂ ω₂ L).1 u ∧
        (replayRingListWithExt R (fun _ y ↦ η₁ y) η₁ ω₁ L).2 u =
          (replayRingListWithExt R (fun _ y ↦ η₂ y) η₂ ω₂ L).2 u := by
    intro L; refine List.reverseRecOn L (fun _ u hu ↦ ⟨hη u (hsub (Finset.mem_coe.mpr hu)), rfl⟩)
      fun L e ih hall ↦ ?_
    have hIH := ih fun a ha ↦ hall a (by simp [ha])
    obtain ⟨heR, he_le⟩ := hall e (by simp)
    set s₁ := replayRingListWithExt R (fun _ y ↦ η₁ y) η₁ ω₁ L
    set s₂ := replayRingListWithExt R (fun _ y ↦ η₂ y) η₂ ω₂ L
    have hfac :
        (∃ z ∈ eastPredecessors e.2.1, (if z ∈ R then s₁.1 z else η₁ z) = false) ↔
        (∃ z ∈ eastPredecessors e.2.1, (if z ∈ R then s₂.1 z else η₂ z) = false) :=
      exists_congr fun z ↦ and_congr_right fun hz ↦ by
        by_cases hzR : z ∈ R
        · simp [hzR, (hIH z hzR).1]
        · simp [hzR, hη z (eastPastCone_subset_of_mem (hsub (Finset.mem_coe.mpr heR))
            (eastPredecessors_subset_eastPastCone e.2.1 (Finset.mem_coe.mpr hz)))]
    have hmark := hmark_eq e.2.1 (hsub (Finset.mem_coe.mpr heR)) e.2.2 he_le
    intro u hu
    rw [show replayRingListWithExt R (fun _ y ↦ η₁ y) η₁ ω₁ (L ++ [e]) =
        replayRingStepWithExt R (fun _ y ↦ η₁ y) ω₁ s₁ e from by
          simp [replayRingListWithExt_def, s₁],
      show replayRingListWithExt R (fun _ y ↦ η₂ y) η₂ ω₂ (L ++ [e]) =
        replayRingStepWithExt R (fun _ y ↦ η₂ y) ω₂ s₂ e from by
          simp [replayRingListWithExt_def, s₂],
      replayRingStepWithExt_def, replayRingStepWithExt_def]
    by_cases hf : ∃ z ∈ eastPredecessors e.2.1, (if z ∈ R then s₁.1 z else η₁ z) = false
    · rw [ite_eq_left hf, ite_eq_left (hfac.mp hf)]
      by_cases hue : u = e.2.1
      · subst hue; simp [hmark]
      · dsimp only
        rw [setCoord_of_ne _ _ hue, setCoord_of_ne _ _ hue, setCoord_of_ne _ _ hue,
          setCoord_of_ne _ _ hue]
        exact hIH u hu
    · rw [ite_eq_right hf, ite_eq_right (fun h ↦ hf (hfac.mpr h))]; exact hIH u hu
  intro u hu
  simp only [eastReplay_def, eastReplayWithExt_def, eastReplayUpdated_def,
    eastReplayUpdatedWithExt_def, ← hlist]
  exact hfold (eastRingList R ω₁ t) (fun e he ↦
    let hm := mem_eastRingList_iff.mp he; ⟨hm.1, hm.2.2.1 ▸ hm.2.2.2.2⟩) u hu

/-- All-ones blocking on `eastPastBall x K` when `η` is identically `true` on `eastPastCone x`. -/
theorem replay_all_true_on_pastCone {η : (Fin d → ℤ) → Bool} {ω : EastSample (Fin d → ℤ)}
    {x : Fin d → ℤ} {K : ℕ} (hη : ∀ y ∈ eastPastCone x, η y = true) :
    ∀ rings : List (ℝ × (Fin d → ℤ) × ℕ), (∀ e ∈ rings, e.2.1 ∈ eastPastBall x K) →
      ∀ u ∈ eastPastBall x K,
        (replayRingListWithExt (eastPastBall x K) (fun _ y ↦ η y) η ω rings).1 u = true ∧
        (replayRingListWithExt (eastPastBall x K) (fun _ y ↦ η y) η ω rings).2 u = false := by
  have hsub := eastPastBall_subset_eastPastCone x K
  intro rings; refine List.reverseRecOn rings
    (fun _ u hu ↦ ⟨hη u (hsub (Finset.mem_coe.mpr hu)), rfl⟩) fun L e ih hmem u hu ↦ ?_
  have hIH := ih fun a ha ↦ hmem a (by simp [ha])
  have heR : e.2.1 ∈ eastPastBall x K := hmem e (by simp)
  set st := replayRingListWithExt (eastPastBall x K) (fun _ y ↦ η y) η ω L
  have hnofac : ¬ ∃ z ∈ eastPredecessors e.2.1,
      (if z ∈ eastPastBall x K then st.1 z else η z) = false := by
    rintro ⟨z, hz, hf⟩; by_cases hzR : z ∈ eastPastBall x K
    · simp [hzR, (hIH z hzR).1] at hf
    · simp [hzR, hη z (eastPastCone_subset_of_mem (hsub (Finset.mem_coe.mpr heR))
        (eastPredecessors_subset_eastPastCone e.2.1 (Finset.mem_coe.mpr hz)))] at hf
  rw [show replayRingListWithExt (eastPastBall x K) (fun _ y ↦ η y) η ω (L ++ [e]) =
      replayRingStepWithExt (eastPastBall x K) (fun _ y ↦ η y) ω st e from by
    simp [replayRingListWithExt_def, st], replayRingStepWithExt_def, ite_eq_right hnofac]
  exact hIH u hu

end CausalStabilization

/-! ### Joint measurability of finite-region replay -/

section ReplayMeasurability
variable {d : ℕ}

private theorem measurableSet_hasEastWalkChain_joint :
    ∀ (w : List (Fin d → ℤ)) {ft : ℝ × EastSample (Fin d → ℤ) → ℝ}, Measurable ft →
      MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | HasEastWalkChain p.2 w (ft p)}
  | [], _, _ => by simp
  | x :: rest, ft, hft => by
    rw [show {p : ℝ × EastSample (Fin d → ℤ) | HasEastWalkChain p.2 (x :: rest) (ft p)} =
        ⋃ n : ℕ, {p | 0 < eastClockTime p.2 x n} ∩ {p | eastClockTime p.2 x n ≤ ft p} ∩
          {p | HasEastWalkChain p.2 rest (eastClockTime p.2 x n)} from by ext; simp [and_assoc]]
    exact MeasurableSet.iUnion fun n ↦
      ((measurableSet_lt measurable_const ((measurable_eastClockTime x n).comp measurable_snd))
        |>.inter (measurableSet_le ((measurable_eastClockTime x n).comp measurable_snd) hft)).inter
      (measurableSet_hasEastWalkChain_joint rest ((measurable_eastClockTime x n).comp
        measurable_snd))

private theorem measurableSet_hasEastClockChain_joint (x : Fin d → ℤ) (k : ℕ) :
    MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | HasEastClockChain p.2 x p.1 k} := by
  rw [show {p : ℝ × EastSample (Fin d → ℤ) | HasEastClockChain p.2 x p.1 k} =
      ⋃ dir : Fin k → Fin d, {p | HasEastWalkChain p.2 (eastWalkOfDirs x dir) p.1} from by
      ext; simp [hasEastClockChain_iff_exists_walk]]
  exact MeasurableSet.iUnion fun dir ↦
    measurableSet_hasEastWalkChain_joint (eastWalkOfDirs x dir) measurable_fst

private theorem measurableSet_lt_eastSiteRingCount_joint (x : Fin d → ℤ) (n : ℕ) :
    MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | n < eastSiteRingCount p.2 x p.1} := by
  rw [show {p : ℝ × EastSample (Fin d → ℤ) | n < eastSiteRingCount p.2 x p.1} =
      (⋃ N : ℕ, {p | p.1 < eastClockTime p.2 x N}) ∩ {p | eastClockTime p.2 x n ≤ p.1} from by
      ext; simp]
  exact (MeasurableSet.iUnion fun N ↦ measurableSet_lt measurable_fst
    ((measurable_eastClockTime x N).comp measurable_snd)).inter
    (measurableSet_le ((measurable_eastClockTime x n).comp measurable_snd) measurable_fst)

/-- Joint measurability of `{(t, ω) | IsLocalSwartGood ω x t K}`. -/
theorem measurableSet_isLocalSwartGood_joint (x : Fin d → ℤ) (K : ℕ) :
    MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | IsLocalSwartGood p.2 x p.1 K} := by
  let ct (y : Fin d → ℤ) (n : ℕ) (p : ℝ × EastSample (Fin d → ℤ)) : ℝ := eastClockTime p.2 y n
  have hct (y : Fin d → ℤ) (n : ℕ) : Measurable (ct y n) :=
    (measurable_eastClockTime y n).comp measurable_snd
  have h1 : MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | ¬ HasEastClockChain p.2 x p.1 K} :=
    (measurableSet_hasEastClockChain_joint x K).compl
  have h2 : MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) |
      ∀ y ∈ eastPastBall x K, ∃ N : ℕ, p.1 < ct y N p} := by
    rw [show {p : ℝ × EastSample (Fin d → ℤ) | ∀ y ∈ eastPastBall x K, ∃ N : ℕ, p.1 < ct y N p} =
        ⋂ y ∈ eastPastBall x K, ⋃ N : ℕ, {p | p.1 < ct y N p} from by ext; simp]
    exact Finset.measurableSet_biInter _ fun y _ ↦ MeasurableSet.iUnion fun N ↦
      measurableSet_lt measurable_fst (hct y N)
  have h3 : MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) |
      ∀ y ∈ eastPastBall x K, ∀ z ∈ eastPastBall x K, ∀ m n : ℕ,
        0 < ct y m p → ct y m p ≤ p.1 → 0 < ct z n p → ct z n p ≤ p.1 →
        (y ≠ z ∨ m ≠ n) → ct y m p ≠ ct z n p} := by
    rw [show {p : ℝ × EastSample (Fin d → ℤ) |
        ∀ y ∈ eastPastBall x K, ∀ z ∈ eastPastBall x K, ∀ m n : ℕ,
          0 < ct y m p → ct y m p ≤ p.1 → 0 < ct z n p → ct z n p ≤ p.1 →
          (y ≠ z ∨ m ≠ n) → ct y m p ≠ ct z n p} =
        ⋂ y ∈ eastPastBall x K, ⋂ z ∈ eastPastBall x K, ⋂ m : ℕ, ⋂ n : ℕ,
          {p | ¬ (0 < ct y m p ∧ ct y m p ≤ p.1 ∧ 0 < ct z n p ∧ ct z n p ≤ p.1 ∧
            (y ≠ z ∨ m ≠ n) ∧ ct y m p = ct z n p)} from by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by tauto]
    refine Finset.measurableSet_biInter _ fun y _ ↦ Finset.measurableSet_biInter _ fun z _ ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦ ?_
    by_cases hne : y ≠ z ∨ m ≠ n
    · rw [show {p : ℝ × EastSample (Fin d → ℤ) |
          ¬ (0 < ct y m p ∧ ct y m p ≤ p.1 ∧ 0 < ct z n p ∧ ct z n p ≤ p.1 ∧
            (y ≠ z ∨ m ≠ n) ∧ ct y m p = ct z n p)} =
          ({p | 0 < ct y m p} ∩ {p | ct y m p ≤ p.1} ∩ {p | 0 < ct z n p} ∩
            {p | ct z n p ≤ p.1} ∩ {p | ct y m p = ct z n p})ᶜ from by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff, hne, true_and]
          tauto]
      exact ((((measurableSet_lt measurable_const (hct y m)).inter
        (measurableSet_le (hct y m) measurable_fst)).inter
        (measurableSet_lt measurable_const (hct z n))).inter
        (measurableSet_le (hct z n) measurable_fst)).inter
        (measurableSet_eq_fun (hct y m) (hct z n)) |>.compl
    · rw [show {p : ℝ × EastSample (Fin d → ℤ) |
          ¬ (0 < ct y m p ∧ ct y m p ≤ p.1 ∧ 0 < ct z n p ∧ ct z n p ≤ p.1 ∧
            (y ≠ z ∨ m ≠ n) ∧ ct y m p = ct z n p)} = Set.univ from by ext; simp [hne]]
      exact MeasurableSet.univ
  rw [show {p : ℝ × EastSample (Fin d → ℤ) | IsLocalSwartGood p.2 x p.1 K} =
      {p | ¬ HasEastClockChain p.2 x p.1 K} ∩
        ({p | ∀ y ∈ eastPastBall x K, ∃ N : ℕ, p.1 < ct y N p} ∩
          {p | ∀ y ∈ eastPastBall x K, ∀ z ∈ eastPastBall x K, ∀ m n : ℕ,
            0 < ct y m p → ct y m p ≤ p.1 → 0 < ct z n p → ct z n p ≤ p.1 →
            (y ≠ z ∨ m ≠ n) → ct y m p ≠ ct z n p}) from by ext; simp [ct]]
  exact h1.inter (h2.inter h3)

private theorem measurableSet_eastRingSiteLE_joint (a b : (Fin d → ℤ) × ℕ) :
    MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | eastRingSiteLE p.2 a b} := by
  have hma : Measurable fun p : ℝ × EastSample (Fin d → ℤ) ↦ eastClockTime p.2 a.1 a.2 :=
    (measurable_eastClockTime a.1 a.2).comp measurable_snd
  have hmb : Measurable fun p : ℝ × EastSample (Fin d → ℤ) ↦ eastClockTime p.2 b.1 b.2 :=
    (measurable_eastClockTime b.1 b.2).comp measurable_snd
  by_cases htie : toLex (List.ofFn a.1, a.2) ≤ toLex (List.ofFn b.1, b.2)
  · convert (measurableSet_lt hma hmb).union (measurableSet_eq_fun hma hmb) using 1
    ext p; rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      eastRingSiteLE_def, eastRingLE_def, eastRingKey_def, eastRingKey_def, Prod.Lex.le_iff]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨h1, _⟩ ↦ Or.inr h1,
      fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr ⟨h1, htie⟩⟩
  · convert measurableSet_lt hma hmb using 1
    ext p; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, eastRingSiteLE_def, eastRingLE_def,
      eastRingKey_def, eastRingKey_def, Prod.Lex.le_iff]
    exact ⟨fun h ↦ h.elim id fun ⟨_, h⟩ ↦ (htie h).elim, fun h ↦ Or.inl h⟩

private theorem measurableSet_pairwise_eastRingSiteLE_joint :
    ∀ M : List ((Fin d → ℤ) × ℕ),
      MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | M.Pairwise (eastRingSiteLE p.2)}
  | [] => by simp
  | a :: rest => by
    rw [show {p : ℝ × EastSample (Fin d → ℤ) | (a :: rest).Pairwise (eastRingSiteLE p.2)} =
        (⋂ b ∈ rest.toFinset, {p | eastRingSiteLE p.2 a b}) ∩
          {p | rest.Pairwise (eastRingSiteLE p.2)} from by ext; simp]
    exact (Finset.measurableSet_biInter _ fun b _ ↦
      measurableSet_eastRingSiteLE_joint a b).inter
      (measurableSet_pairwise_eastRingSiteLE_joint rest)

/-- Joint measurability of `{(t, ω) | eastRingSites R ω t = L}`. -/
theorem measurableSet_eastRingSites_eq_joint (R : Finset (Fin d → ℤ))
    (L : List ((Fin d → ℤ) × ℕ)) :
    MeasurableSet {p : ℝ × EastSample (Fin d → ℤ) | eastRingSites R p.2 p.1 = L} := by
  let ct (y : Fin d → ℤ) (n : ℕ) (p : ℝ × EastSample (Fin d → ℤ)) : ℝ := eastClockTime p.2 y n
  have hct (y : Fin d → ℤ) (n : ℕ) : Measurable (ct y n) :=
    (measurable_eastClockTime y n).comp measurable_snd
  have hchar : {p : ℝ × EastSample (Fin d → ℤ) | eastRingSites R p.2 p.1 = L} =
      {p | L.Nodup} ∩ (⋂ q ∈ L.toFinset, {p | q.1 ∈ R} ∩
        {p | q.2 < eastSiteRingCount p.2 q.1 p.1} ∩ {p | 0 < ct q.1 q.2 p} ∩
        {p | ct q.1 q.2 p ≤ p.1}) ∩
      (⋂ x ∈ R, ⋂ n : ℕ, {p | (x, n) ∈ L ∨
        ¬ (n < eastSiteRingCount p.2 x p.1 ∧ 0 < ct x n p ∧ ct x n p ≤ p.1)}) ∩
      {p | L.Pairwise (eastRingSiteLE p.2)} := by
    ext p; simp only [Set.mem_ofPred_eq, eastRingSites_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
      List.mem_toFinset]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, fun q hq ↦
        let ⟨a, b, c, e⟩ := h2 q hq; ⟨⟨⟨a, b⟩, c⟩, e⟩⟩,
      fun x hx n ↦ by by_cases hm : (x, n) ∈ L
                      · exact Or.inl hm
                      · exact Or.inr fun ⟨hn, hp, hl⟩ ↦ hm (h3 x hx n hn hp hl)⟩, h4⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, fun q hq ↦
        let ⟨⟨⟨a, b⟩, c⟩, e⟩ := h2 q hq; ⟨a, b, c, e⟩,
        fun x hx n hn hp hl ↦ (h3 x hx n).resolve_right (not_not.mpr ⟨hn, hp, hl⟩), h4⟩⟩
  rw [hchar]
  refine (((MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun q _ ↦
    (((MeasurableSet.const _).inter (measurableSet_lt_eastSiteRingCount_joint q.1 q.2)).inter
      (measurableSet_lt measurable_const (hct q.1 q.2))).inter
      (measurableSet_le (hct q.1 q.2) measurable_fst))).inter ?_).inter
    (measurableSet_pairwise_eastRingSiteLE_joint L)
  refine Finset.measurableSet_biInter _ fun x _ ↦ MeasurableSet.iInter fun n ↦ ?_
  by_cases hm : (x, n) ∈ L
  · rw [show {p : ℝ × EastSample (Fin d → ℤ) | (x, n) ∈ L ∨
        ¬ (n < eastSiteRingCount p.2 x p.1 ∧ 0 < ct x n p ∧ ct x n p ≤ p.1)} = Set.univ from by
        ext; simp [hm]]; exact MeasurableSet.univ
  · rw [show {p : ℝ × EastSample (Fin d → ℤ) | (x, n) ∈ L ∨
        ¬ (n < eastSiteRingCount p.2 x p.1 ∧ 0 < ct x n p ∧ ct x n p ≤ p.1)} =
        ({p | n < eastSiteRingCount p.2 x p.1} ∩ {p | 0 < ct x n p} ∩
          {p | ct x n p ≤ p.1})ᶜ from by
        ext p; simp only [Set.mem_ofPred_eq, hm, false_or, Set.mem_compl_iff, Set.mem_inter_iff]
        tauto]
    exact (((measurableSet_lt_eastSiteRingCount_joint x n).inter
      (measurableSet_lt measurable_const (hct x n))).inter
      (measurableSet_le (hct x n) measurable_fst)).compl

private def replaySitesFrozen (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (L : List ((Fin d → ℤ) × ℕ)) :
    ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool) :=
  replayRingListWithExt R (fun _ y ↦ η y) η ω (L.map fun p ↦ (0, p))

private theorem replaySitesFrozen_eq (R : Finset (Fin d → ℤ)) (η : (Fin d → ℤ) → Bool)
    (ω : EastSample (Fin d → ℤ)) (L : List ((Fin d → ℤ) × ℕ)) :
    replayRingListWithExt R (fun _ y ↦ η y) η ω
      (L.map fun p ↦ (eastClockTime ω p.1 p.2, p)) = replaySitesFrozen R η ω L := by
  rw [replaySitesFrozen, replayRingListWithExt_def, replayRingListWithExt_def]
  have hgen : ∀ (st : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool)),
      (L.map fun p ↦ (eastClockTime ω p.1 p.2, p)).foldl
        (replayRingStepWithExt R (fun _ y ↦ η y) ω) st =
      (L.map fun p ↦ (0, p)).foldl (replayRingStepWithExt R (fun _ y ↦ η y) ω) st := by
    induction L with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro st; simp only [List.map_cons, List.foldl_cons]
      have hstep : replayRingStepWithExt R (fun _ y ↦ η y) ω st (eastClockTime ω p.1 p.2, p) =
          replayRingStepWithExt R (fun _ y ↦ η y) ω st (0, p) := by
        rw [replayRingStepWithExt_def, replayRingStepWithExt_def]
      rw [hstep]; exact ih _
  exact hgen (η, fun _ ↦ false)

private theorem measurable_replaySitesFrozen (R : Finset (Fin d → ℤ))
    (L : List ((Fin d → ℤ) × ℕ)) :
    Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      replaySitesFrozen R q.1 q.2 L) := by
  classical refine List.reverseRecOn L (measurable_fst.prodMk measurable_const) fun L p ih ↦ ?_
  have hstep : (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      replaySitesFrozen R q.1 q.2 (L ++ [p])) =
      fun q ↦ replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L)
        (0, p) :=
    funext fun q ↦ by simp [replaySitesFrozen, replayRingListWithExt_def, List.map_append]
  rw [hstep]
  let fac (q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ)) : Prop :=
    ∃ y ∈ eastPredecessors p.1,
      (if y ∈ R then (replaySitesFrozen R q.1 q.2 L).1 y else q.1 y) = false
  have hm_fac : MeasurableSet {q | fac q} := by
    rw [show {q | fac q} = ⋃ y ∈ eastPredecessors p.1,
        {q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
          (if y ∈ R then (replaySitesFrozen R q.1 q.2 L).1 y else q.1 y) = false} from by
        ext; simp [fac]]
    refine Finset.measurableSet_biUnion _ fun y _ ↦ ?_
    by_cases hy : y ∈ R
    · simpa [hy] using measurableSet_eq_fun ((measurable_pi_apply y).comp (measurable_fst.comp ih))
        measurable_const
    · simpa [hy] using measurableSet_eq_fun ((measurable_pi_apply y).comp measurable_fst)
        measurable_const
  have hm1 : Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      (replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L) (0, p)).1) :=
    Measurable.of_eval fun z ↦ by
      classical by_cases hzp : z = p.1
      · subst hzp
        have heq : (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
            (replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L)
              (0, p)).1 p.1) = fun q ↦ if fac q then eastProposedSpin q.2 p.1 p.2
            else (replaySitesFrozen R q.1 q.2 L).1 p.1 := funext fun q ↦ by
          rw [replayRingStepWithExt_def]
          by_cases h : fac q
          · rw [ite_eq_left h, ite_eq_left h]; exact setCoord_same _ _ _
          · rw [ite_eq_right h, ite_eq_right h]
        rw [heq]; exact Measurable.ite hm_fac
          ((measurable_eastProposedSpin p.1 p.2).comp measurable_snd)
          ((measurable_pi_apply p.1).comp (measurable_fst.comp ih))
      · have heq : (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
            (replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L)
              (0, p)).1 z) = fun q ↦ (replaySitesFrozen R q.1 q.2 L).1 z :=
          funext fun q ↦ (replayStep_of_ne R _ _ _ (0, p) hzp).1
        rw [heq]; exact (measurable_pi_apply z).comp (measurable_fst.comp ih)
  have hm2 : Measurable (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      (replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L) (0, p)).2) :=
    Measurable.of_eval fun z ↦ by
      classical by_cases hzp : z = p.1
      · subst hzp
        have heq : (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
            (replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L)
              (0, p)).2 p.1) = fun q ↦ if fac q then true
            else (replaySitesFrozen R q.1 q.2 L).2 p.1 := funext fun q ↦ by
          rw [replayRingStepWithExt_def]
          by_cases h : fac q
          · rw [ite_eq_left h, ite_eq_left h]; exact setCoord_same _ _ _
          · rw [ite_eq_right h, ite_eq_right h]
        rw [heq]; exact Measurable.ite hm_fac measurable_const
          ((measurable_pi_apply p.1).comp (measurable_snd.comp ih))
      · have heq : (fun q : ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
            (replayRingStepWithExt R (fun _ y ↦ q.1 y) q.2 (replaySitesFrozen R q.1 q.2 L)
              (0, p)).2 z) = fun q ↦ (replaySitesFrozen R q.1 q.2 L).2 z :=
          funext fun q ↦ (replayStep_of_ne R _ _ _ (0, p) hzp).2
        rw [heq]; exact (measurable_pi_apply z).comp (measurable_snd.comp ih)
  exact hm1.prodMk hm2

/-- Joint measurability of `(t, η, ω) ↦ (eastReplay R η ω t x, eastReplayUpdated R η ω t x)`. -/
theorem measurable_eastReplay_joint (R : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Measurable (fun p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      (eastReplay R p.2.1 p.2.2 p.1 x, eastReplayUpdated R p.2.1 p.2.2 p.1 x)) := by
  refine measurable_to_countable' fun b ↦ ?_
  rw [show (fun p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) ↦
      (eastReplay R p.2.1 p.2.2 p.1 x, eastReplayUpdated R p.2.1 p.2.2 p.1 x)) ⁻¹' {b} =
      ⋃ L : List ((Fin d → ℤ) × ℕ), {p | eastRingSites R p.2.2 p.1 = L} ∩
        {p | ((replaySitesFrozen R p.2.1 p.2.2 L).1 x,
          (replaySitesFrozen R p.2.1 p.2.2 L).2 x) = b} from by
      ext ⟨t, η, ω⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      refine ⟨fun h ↦ ⟨eastRingSites R ω t, rfl, ?_⟩, fun ⟨L, hL, h⟩ ↦ ?_⟩
      · rwa [← replaySitesFrozen_eq R η ω (eastRingSites R ω t), ← eastRingList_def,
          ← eastReplayWithExt_def, ← eastReplay_def, ← eastReplayUpdatedWithExt_def,
          ← eastReplayUpdated_def]
      · subst hL; rwa [eastReplay_def, eastReplayWithExt_def, eastReplayUpdated_def,
          eastReplayUpdatedWithExt_def, eastRingList_def, replaySitesFrozen_eq]]
  exact MeasurableSet.iUnion fun L ↦
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (measurableSet_eastRingSites_eq_joint R L)).inter
    (((((measurable_pi_apply x).comp (measurable_fst.comp (measurable_replaySitesFrozen R L)))
      |>.prodMk ((measurable_pi_apply x).comp
        (measurable_snd.comp (measurable_replaySitesFrozen R L)))).comp measurable_snd)
      (measurableSet_singleton b))

/-- Joint measurability of the event that `K` is the minimal local Swart-good radius at `(t, x)`. -/
theorem measurableSet_firstLocalSwartGood (x : Fin d → ℤ) (K : ℕ) :
    MeasurableSet {p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      0 < p.1 ∧ IsLocalSwartGood p.2.2 x p.1 K ∧ ∀ j < K, ¬ IsLocalSwartGood p.2.2 x p.1 j} := by
  have hloc (j : ℕ) : MeasurableSet {p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      IsLocalSwartGood p.2.2 x p.1 j} :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      (measurableSet_isLocalSwartGood_joint x j)
  rw [show {p : ℝ × ((Fin d → ℤ) → Bool) × EastSample (Fin d → ℤ) |
      0 < p.1 ∧ IsLocalSwartGood p.2.2 x p.1 K ∧ ∀ j < K, ¬ IsLocalSwartGood p.2.2 x p.1 j} =
      {p | 0 < p.1} ∩ ({p | IsLocalSwartGood p.2.2 x p.1 K} ∩
        ⋂ j ∈ Finset.range K, {p | ¬ IsLocalSwartGood p.2.2 x p.1 j}) from by ext; simp]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((hloc K).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hloc j).compl))

end ReplayMeasurability

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Positive and negative witnesses for `IsLocalSwartGood` on `Fin 2 → ℤ`. -/
theorem exists_nontrivial_isLocalSwartGood :
    ∃ ω₁ ω₂ : EastSample (Fin 2 → ℤ),
      IsLocalSwartGood ω₁ 0 1 1 ∧ ¬ IsLocalSwartGood ω₂ 0 1 1 := by
  obtain ⟨ω₁, hω₁⟩ := (ae_isSwartGoodSample (d := 2) ⟨1 / 2, by norm_num, by norm_num⟩).exists
  have hnc₁ : ¬ HasEastClockChain (fun x n ↦ ω₁.1 x n + 2, ω₁.2) 0 1 1 := by
    rintro ⟨n, _, hle, _⟩
    have h0 : 2 < eastClockTime (fun x k ↦ ω₁.1 x k + 2, ω₁.2) 0 0 := by
      rw [eastClockTime_zero]; linarith [hω₁.1.pos 0 0, le_max_left (ω₁.1 0 0 + 2) 0]
    linarith [monotone_eastClockTime (fun x k ↦ ω₁.1 x k + 2, ω₁.2) 0 (Nat.zero_le n)]
  have hgood₁ : HasGoodClocksOn (eastPastBall (0 : Fin 2 → ℤ) 1)
      (fun x n ↦ ω₁.1 x n + 2, ω₁.2) 1 := by
    refine ⟨fun y _ ↦ ⟨0, ?_⟩, fun y _ _ _ m _ _ hl1 _ _ _ ↦ ?_⟩
    · rw [eastClockTime_zero]; linarith [hω₁.1.pos y 0, le_max_left (ω₁.1 y 0 + 2) 0]
    · have h0 : 2 < eastClockTime (fun x k ↦ ω₁.1 x k + 2, ω₁.2) y 0 := by
        rw [eastClockTime_zero]; linarith [hω₁.1.pos y 0, le_max_left (ω₁.1 y 0 + 2) 0]
      linarith [monotone_eastClockTime (fun x k ↦ ω₁.1 x k + 2, ω₁.2) y (Nat.zero_le m)]
  let ω₂ : EastSample (Fin 2 → ℤ) := (fun _ _ ↦ 0, fun _ _ ↦ false)
  refine ⟨(fun x n ↦ ω₁.1 x n + 2, ω₁.2), ω₂, ⟨hnc₁, hgood₁⟩, fun ⟨_, hg⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := hg.1 0 (self_mem_eastPastBall 0 1)
  have hz : eastClockTime ω₂ 0 N = 0 := by simp [eastClockTime_def, ω₂]
  linarith

end Witnesses

end ProbabilityTheory
