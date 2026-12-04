module

public import PaperLib.Probability.EastModel.BoundaryRestart

import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Finite-Volume Interior Replay and Restart Identities for the East Model

Constructs the finite-volume interior graphical replay `eastInteriorReplay` and Feynman–Kac
expectation functional `eastInteriorFK` on `↥Λ → Bool` driven by an interior graphical sample
`ω_in : EastSample ↥Λ` and an external boundary trajectory `ext : ℝ → (Fin d → ℤ) → Bool`, and
establishes pathwise truncation and time-splitting (`a + b`) identities under `eastRegionTrunc` and
`eastRegionFuture`.

## Main declarations

* `ProbabilityTheory.eastExtendSample`: canonical extension of `ω_in : EastSample ↥Λ` to `ℤ^d`.
* `ProbabilityTheory.eastInteriorReplay`: finite-volume interior replay on `↥Λ → Bool`.
* `ProbabilityTheory.eastInteriorReplay_eq_eastReplayWithExt`: exact agreement with
  `eastReplayWithExt`.
* `ProbabilityTheory.measurable_eastInteriorReplay_const_joint`: joint measurability in `(t, ω_in)`
  for constant external boundary `ext₀`.
* `ProbabilityTheory.IsGoodInteriorSample`, `ProbabilityTheory.ae_isGoodInteriorSample`: almost-sure
  regularity of interior Poisson clock streams.
* `ProbabilityTheory.ae_eastClockTime_notMem_finset`: almost surely no interior ring hits any
  prescribed finite set of times.
* `ProbabilityTheory.eastInteriorReplay_trunc_eq`, `ProbabilityTheory.eastInteriorReplay_add_eq`:
  pathwise truncation and Markov time-splitting identities.
* `ProbabilityTheory.eastInteriorFK`: finite-volume Feynman–Kac expectation functional on
  `↥Λ → Bool`.
-/

@[expose] public section
noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

section InteriorReplay

variable {d : ℕ}

/-- Canonical extension of an interior sample `ω_in : EastSample ↥Λ` to `Fin d → ℤ` by filling
external clocks with unit gaps and external marks with `false`. -/
def eastExtendSample (Λ : Finset (Fin d → ℤ)) (ω_in : EastSample ↥Λ) : EastSample (Fin d → ℤ) :=
  (fun x ↦ if hx : x ∈ Λ then ω_in.1 ⟨x, hx⟩ else fun _ ↦ 1,
   fun x ↦ if hx : x ∈ Λ then ω_in.2 ⟨x, hx⟩ else fun _ ↦ false)

theorem eastExtendSample_def (Λ : Finset (Fin d → ℤ)) (ω_in : EastSample ↥Λ) :
    eastExtendSample Λ ω_in =
      (fun x ↦ if hx : x ∈ Λ then ω_in.1 ⟨x, hx⟩ else fun _ ↦ 1,
       fun x ↦ if hx : x ∈ Λ then ω_in.2 ⟨x, hx⟩ else fun _ ↦ false) := rfl

@[simp, grind =] theorem eastExtendSample_fst_of_mem (Λ : Finset (Fin d → ℤ))
    (ω_in : EastSample ↥Λ) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    (eastExtendSample Λ ω_in).1 x = ω_in.1 ⟨x, hx⟩ := dite_eq_left hx

@[simp, grind =] theorem eastExtendSample_snd_of_mem (Λ : Finset (Fin d → ℤ))
    (ω_in : EastSample ↥Λ) {x : Fin d → ℤ} (hx : x ∈ Λ) :
    (eastExtendSample Λ ω_in).2 x = ω_in.2 ⟨x, hx⟩ := dite_eq_left hx

/-- Measurability of `eastExtendSample Λ`. -/
theorem measurable_eastExtendSample (Λ : Finset (Fin d → ℤ)) :
    Measurable (eastExtendSample Λ) :=
  (Measurable.of_eval fun x ↦ by
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]
      exact (measurable_pi_apply (⟨x, hx⟩ : ↥Λ)).comp measurable_fst
    · simp [hx]).prodMk
  (Measurable.of_eval fun x ↦ by
    by_cases hx : x ∈ Λ
    · simp only [hx, ↓reduceDIte]
      exact (measurable_pi_apply (⟨x, hx⟩ : ↥Λ)).comp measurable_snd
    · simp [hx])

/-- Finite-volume interior graphical replay on `↥Λ → Bool` driven by `ω_in : EastSample ↥Λ` and
external boundary trajectory `ext`. -/
def eastInteriorReplay (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (σ : ↥Λ → Bool) (ω_in : EastSample ↥Λ) (t : ℝ) : ↥Λ → Bool :=
  fun x ↦ eastReplayWithExt Λ ext (eastPatchConfig Λ σ (fun _ ↦ false))
    (eastExtendSample Λ ω_in) t x.1

theorem eastInteriorReplay_def (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (σ : ↥Λ → Bool) (ω_in : EastSample ↥Λ) (t : ℝ) :
    eastInteriorReplay Λ ext σ ω_in t =
      fun x ↦ eastReplayWithExt Λ ext (eastPatchConfig Λ σ (fun _ ↦ false))
        (eastExtendSample Λ ω_in) t x.1 := rfl

/-- For `t ≤ 0`, `eastInteriorReplay` returns the initial interior configuration `σ`. -/
theorem eastInteriorReplay_of_nonpos (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (σ : ↥Λ → Bool) (ω_in : EastSample ↥Λ) {t : ℝ} (ht : t ≤ 0) :
    eastInteriorReplay Λ ext σ ω_in t = σ := by
  funext x
  rw [eastInteriorReplay_def, eastReplayWithExt_of_nonpos _ _ _ _ ht]
  exact eastPatchConfig_of_mem Λ σ (fun _ ↦ false) x.2

private theorem replayRingListWithExt_congr_interior {Λ : Finset (Fin d → ℤ)}
    {ext₁ ext₂ : ℝ → (Fin d → ℤ) → Bool} {η₁ η₂ : (Fin d → ℤ) → Bool}
    {ω₁ ω₂ : EastSample (Fin d → ℤ)} {rings : List (ℝ × (Fin d → ℤ) × ℕ)}
    (hη : ∀ x ∈ Λ, η₁ x = η₂ x)
    (hmark : ∀ e ∈ rings, e.2.1 ∈ Λ ∧
      eastProposedSpin ω₁ e.2.1 e.2.2 = eastProposedSpin ω₂ e.2.1 e.2.2)
    (hext : ∀ e ∈ rings, ∀ y ∈ eastPredecessors e.2.1, y ∉ Λ → ext₁ e.1 y = ext₂ e.1 y) :
    ∀ x ∈ Λ,
      (replayRingListWithExt Λ ext₁ η₁ ω₁ rings).1 x =
        (replayRingListWithExt Λ ext₂ η₂ ω₂ rings).1 x := by
  have hfold : ∀ (st₁ st₂ : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool)),
      (∀ x ∈ Λ, st₁.1 x = st₂.1 x) →
      ∀ x ∈ Λ,
        (rings.foldl (replayRingStepWithExt Λ ext₁ ω₁) st₁).1 x =
          (rings.foldl (replayRingStepWithExt Λ ext₂ ω₂) st₂).1 x := by
    induction rings with
    | nil => intro _ _ hst x hx; exact hst x hx
    | cons e rest ih =>
      intro st₁ st₂ hst x hx
      refine ih (fun e' he' ↦ hmark e' (List.mem_cons_of_mem e he'))
        (fun e' he' ↦ hext e' (List.mem_cons_of_mem e he')) _ _ (fun z hz ↦ ?_) x hx
      have he_mem : e ∈ e :: rest := List.mem_cons_self
      have hfac :
          (∃ y ∈ eastPredecessors e.2.1, (if y ∈ Λ then st₁.1 y else ext₁ e.1 y) = false) ↔
          (∃ y ∈ eastPredecessors e.2.1, (if y ∈ Λ then st₂.1 y else ext₂ e.1 y) = false) := by
        refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
        by_cases hyΛ : y ∈ Λ
        · simp [hyΛ, hst y hyΛ]
        · simp [hyΛ, hext e he_mem y hy hyΛ]
      rw [replayRingStepWithExt_def, replayRingStepWithExt_def]
      split_ifs with h1 h2 h2
      · by_cases hze : z = e.2.1
        · subst hze; simp [(hmark e he_mem).2]
        · simp [setCoord_of_ne _ _ hze, hst z hz]
      · exact (h2 (hfac.mp h1)).elim
      · exact (h1 (hfac.mpr h2)).elim
      · exact hst z hz
  exact hfold (η₁, fun _ ↦ false) (η₂, fun _ ↦ false) hη

/-- Congruence of `eastInteriorReplay` when two external trajectories agree on all ring times of
`ω_in` in `(0, t]` at exterior boundary predecessors of `Λ`. -/
theorem eastInteriorReplay_congr_ext {Λ : Finset (Fin d → ℤ)}
    {ext₁ ext₂ : ℝ → (Fin d → ℤ) → Bool} {σ : ↥Λ → Bool} {ω_in : EastSample ↥Λ} {t : ℝ}
    (hext : ∀ e ∈ eastRingList Λ (eastExtendSample Λ ω_in) t,
      ∀ y ∈ eastPredecessors e.2.1, y ∉ Λ → ext₁ e.1 y = ext₂ e.1 y) :
    eastInteriorReplay Λ ext₁ σ ω_in t = eastInteriorReplay Λ ext₂ σ ω_in t := by
  funext x
  rw [eastInteriorReplay_def, eastInteriorReplay_def, eastReplayWithExt_def, eastReplayWithExt_def]
  exact replayRingListWithExt_congr_interior (fun _ _ ↦ rfl)
    (fun e he ↦ ⟨(mem_eastRingList_iff.mp he).1, rfl⟩) hext x.1 x.2

/-- Exact agreement of `eastInteriorReplay` with `eastReplayWithExt` for any global configuration
`η`, global sample `ω`, and external trajectory `ext₂` agreeing on `Λ` and `(0, t] × Λᶜ`. -/
theorem eastInteriorReplay_eq_eastReplayWithExt {Λ : Finset (Fin d → ℤ)}
    {ext₁ ext₂ : ℝ → (Fin d → ℤ) → Bool} {σ : ↥Λ → Bool} {η : (Fin d → ℤ) → Bool}
    {ω_in : EastSample ↥Λ} {ω : EastSample (Fin d → ℤ)} {t : ℝ}
    (hη : ∀ x : ↥Λ, η x.1 = σ x)
    (hclock : ∀ x : ↥Λ, ω.1 x.1 = ω_in.1 x)
    (hmark : ∀ x : ↥Λ, ω.2 x.1 = ω_in.2 x)
    (hext : ∀ s, 0 < s → s ≤ t → ∀ y ∉ Λ, ext₁ s y = ext₂ s y) :
    ∀ x : ↥Λ, eastInteriorReplay Λ ext₁ σ ω_in t x = eastReplayWithExt Λ ext₂ η ω t x.1 := by
  have htime (x : ↥Λ) (n : ℕ) :
      eastClockTime (eastExtendSample Λ ω_in) x.1 n = eastClockTime ω x.1 n := by
    simp only [eastClockTime_def, eastExtendSample_fst_of_mem Λ ω_in x.2, hclock x]
  have hcnt (x : ↥Λ) :
      eastSiteRingCount (eastExtendSample Λ ω_in) x.1 t = eastSiteRingCount ω x.1 t :=
    eastSiteRingCount_congr fun n ↦ by rw [htime x n]
  have hrings : eastRingList Λ (eastExtendSample Λ ω_in) t = eastRingList Λ ω t := by
    refine eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup _ _ _) (eastRingList_nodup _ _ _)
      (eastRingList_pairwise _ _ _) (eastRingList_pairwise _ _ _) fun e ↦ ?_
    simp only [mem_eastRingList_iff]
    refine ⟨fun ⟨hx, hn, hs, hp, hl⟩ ↦ ⟨hx, hcnt ⟨e.2.1, hx⟩ ▸ hn,
        (htime ⟨e.2.1, hx⟩ e.2.2) ▸ hs, hp, hl⟩,
      fun ⟨hx, hn, hs, hp, hl⟩ ↦ ⟨hx, (hcnt ⟨e.2.1, hx⟩).symm ▸ hn,
        (htime ⟨e.2.1, hx⟩ e.2.2).symm ▸ hs, hp, hl⟩⟩
  intro x
  rw [eastInteriorReplay_def, eastReplayWithExt_def, eastReplayWithExt_def, hrings]
  refine replayRingListWithExt_congr_interior
    (fun y hy ↦ by rw [eastPatchConfig_of_mem Λ σ _ hy, hη ⟨y, hy⟩])
    (fun e he ↦ by
      have hm := mem_eastRingList_iff.mp he
      refine ⟨hm.1, ?_⟩
      simp only [eastProposedSpin_def, eastExtendSample_snd_of_mem Λ ω_in hm.1,
        hmark ⟨e.2.1, hm.1⟩])
    (fun e he y _ hyΛ ↦ by
      have hm := mem_eastRingList_iff.mp he
      exact hext e.1 hm.2.2.2.1 hm.2.2.2.2 y hyΛ) x.1 x.2

/-- Constant-boundary `eastInteriorReplay` agrees with `eastReplay` and is jointly measurable in
`(t, ω_in)`. -/
theorem measurable_eastInteriorReplay_const_joint (Λ : Finset (Fin d → ℤ))
    (ext₀ : (Fin d → ℤ) → Bool) (σ : ↥Λ → Bool) :
    Measurable (fun q : ℝ × EastSample ↥Λ ↦ eastInteriorReplay Λ (fun _ ↦ ext₀) σ q.2 q.1) := by
  refine Measurable.of_eval fun x ↦ ?_
  have heq : (fun q : ℝ × EastSample ↥Λ ↦ eastInteriorReplay Λ (fun _ ↦ ext₀) σ q.2 q.1 x) =
      fun q ↦ eastReplay Λ (eastPatchConfig Λ σ ext₀) (eastExtendSample Λ q.2) q.1 x.1 := by
    funext ⟨t, ω_in⟩
    rw [eastReplay_def]
    exact eastInteriorReplay_eq_eastReplayWithExt (fun y ↦ eastPatchConfig_of_mem Λ σ ext₀ y.2)
      (fun y ↦ eastExtendSample_fst_of_mem Λ ω_in y.2)
      (fun y ↦ eastExtendSample_snd_of_mem Λ ω_in y.2)
      (fun _ _ _ y hy ↦ (eastPatchConfig_of_notMem Λ σ ext₀ hy).symm) x
  rw [heq]
  exact (measurable_fst.comp (measurable_eastReplay_joint Λ x.1)).comp
    (measurable_fst.prodMk (measurable_const.prodMk
      ((measurable_eastExtendSample Λ).comp measurable_snd)))

/-- Regularity predicate on an interior sample `ω_in : EastSample ↥Λ`: all inter-arrival gaps are
strictly positive and all arrival sequences diverge to `+∞`. -/
def IsGoodInteriorSample (Λ : Finset (Fin d → ℤ)) (ω_in : EastSample ↥Λ) : Prop :=
  (∀ x : ↥Λ, ∀ k : ℕ, 0 < ω_in.1 x k) ∧
  (∀ x : ↥Λ, Tendsto (fun n ↦ arrival eastStreamGap n (ω_in.1 x)) atTop atTop)

theorem isGoodInteriorSample_def (Λ : Finset (Fin d → ℤ)) (ω_in : EastSample ↥Λ) :
    IsGoodInteriorSample Λ ω_in ↔
      (∀ x : ↥Λ, ∀ k : ℕ, 0 < ω_in.1 x k) ∧
      (∀ x : ↥Λ, Tendsto (fun n ↦ arrival eastStreamGap n (ω_in.1 x)) atTop atTop) := Iff.rfl

/-- Almost every interior sample under `eastGraphicalMeasure ↥Λ p` satisfies
`IsGoodInteriorSample Λ`. -/
theorem ae_isGoodInteriorSample (Λ : Finset (Fin d → ℤ)) (p : unitInterval) :
    ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p, IsGoodInteriorSample Λ ω_in := by
  have hmp (x : ↥Λ) : MeasurePreserving (fun ω_in : EastSample ↥Λ ↦ ω_in.1 x)
      (eastGraphicalMeasure ↥Λ p) eastClockStreamMeasure :=
    ⟨(measurable_pi_apply x).comp measurable_fst, by
      change (eastGraphicalMeasure ↥Λ p).map ((fun c : ↥Λ → ℕ → ℝ ↦ c x) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply x) measurable_fst, eastGraphicalMeasure_fst,
        eastClockMeasure_map_eval]⟩
  have h1 : ∀ x : ↥Λ, ∀ k : ℕ, ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p, 0 < ω_in.1 x k :=
    fun x k ↦ (hmp x).quasiMeasurePreserving.ae
      (ae_pos_of_hasLaw_expMeasure (hasLaw_eval_eastClockStream k))
  have h2 : ∀ x : ↥Λ, ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
      Tendsto (fun n ↦ arrival eastStreamGap n (ω_in.1 x)) atTop atTop :=
    fun x ↦ (hmp x).quasiMeasurePreserving.ae
      (ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_eastStreamGap hasLaw_eastStreamGap)
  exact (ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun k ↦ h1 x k).and (ae_all_iff.mpr h2)

/-- Clock times of `eastExtendSample Λ ω_in` at `x ∈ Λ` equal `arrival eastStreamGap (n + 1)`. -/
theorem eastClockTime_eq_arrival_of_good {Λ : Finset (Fin d → ℤ)}
    {ω_in : EastSample ↥Λ} (x : ↥Λ) (n : ℕ) :
    eastClockTime (eastExtendSample Λ ω_in) x.1 n =
      (arrival eastStreamGap (n + 1) (ω_in.1 x) : ℝ) := by
  simp only [eastClockTime_def, eastExtendSample_fst_of_mem Λ ω_in x.2, arrival_def,
    NNReal.coe_sum, eastStreamGap_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (Real.coe_toNNReal' _).symm

/-- Almost surely under `eastGraphicalMeasure ↥Λ p`, no interior clock time of `ω_in` belongs to a
prescribed finite set `T : Finset ℝ`. -/
theorem ae_eastClockTime_notMem_finset (Λ : Finset (Fin d → ℤ)) (p : unitInterval)
    (T : Finset ℝ) :
    ∀ᵐ ω_in ∂eastGraphicalMeasure ↥Λ p,
      ∀ x : ↥Λ, ∀ n : ℕ, eastClockTime (eastExtendSample Λ ω_in) x.1 n ∉ T := by
  have hmp (x : ↥Λ) : MeasurePreserving (fun ω_in : EastSample ↥Λ ↦ ω_in.1 x)
      (eastGraphicalMeasure ↥Λ p) eastClockStreamMeasure :=
    ⟨(measurable_pi_apply x).comp measurable_fst, by
      change (eastGraphicalMeasure ↥Λ p).map ((fun c : ↥Λ → ℕ → ℝ ↦ c x) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_pi_apply x) measurable_fst, eastGraphicalMeasure_fst,
        eastClockMeasure_map_eval]⟩
  refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun n ↦ ?_
  have hlaw : HasLaw (fun w : ℕ → ℝ ↦ (arrival eastStreamGap (n + 1) w : ℝ))
      (gammaMeasure ((n + 1 : ℕ) : ℝ) (1 : ℝ≥0)) eastClockStreamMeasure :=
    hasLaw_arrival_gammaMeasure iIndepFun_eastStreamGap hasLaw_eastStreamGap (Nat.succ_ne_zero n)
  have hT_zero : eastClockStreamMeasure
      {w | (arrival eastStreamGap (n + 1) w : ℝ) ∈ (T : Set ℝ)} = 0 := by
    have hmeas : Measurable (fun w : ℕ → ℝ ↦ (arrival eastStreamGap (n + 1) w : ℝ)) :=
      (measurable_arrival measurable_eastStreamGap (n + 1)).coe_nnreal_real
    have hm : eastClockStreamMeasure
        ((fun w : ℕ → ℝ ↦ (arrival eastStreamGap (n + 1) w : ℝ)) ⁻¹' (T : Set ℝ)) =
        gammaMeasure ((n + 1 : ℕ) : ℝ) (1 : ℝ≥0) (T : Set ℝ) := by
      rw [← Measure.map_apply hmeas T.measurableSet, hlaw.map_eq]
    rw [show {w | (arrival eastStreamGap (n + 1) w : ℝ) ∈ (T : Set ℝ)} =
        (fun w : ℕ → ℝ ↦ (arrival eastStreamGap (n + 1) w : ℝ)) ⁻¹' (T : Set ℝ) from rfl, hm]
    have hgamma : gammaMeasure ((n + 1 : ℕ) : ℝ) (1 : ℝ≥0) ≪ volume :=
      withDensity_absolutelyContinuous volume _
    exact hgamma (T.countable_toSet.measure_zero volume)
  have hae : ∀ᵐ w ∂eastClockStreamMeasure, (arrival eastStreamGap (n + 1) w : ℝ) ∉ T := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, not_not, Finset.mem_coe] using hT_zero
  exact ((hmp x).quasiMeasurePreserving.ae hae).mono fun ω_in h ↦ by
    rwa [eastClockTime_eq_arrival_of_good x n]

/-- For a good interior sample, the East site ring count at `a : ℝ≥0` equals `renewalCountNat`. -/
theorem eastSiteRingCount_eq_renewalCountNat {Λ : Finset (Fin d → ℤ)}
    {ω_in : EastSample ↥Λ} (hg : IsGoodInteriorSample Λ ω_in) (x : ↥Λ) (a : ℝ≥0) :
    eastSiteRingCount (eastExtendSample Λ ω_in) x.1 a =
      renewalCountNat eastStreamGap a (ω_in.1 x) := by
  have hex : ∃ N : ℕ, (a : ℝ) < eastClockTime (eastExtendSample Λ ω_in) x.1 N := by
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp (hg.2 x) (a + 1)).exists
    refine ⟨M, ?_⟩
    rw [eastClockTime_eq_arrival_of_good]
    have hle : (a : ℝ) + 1 ≤ (arrival eastStreamGap M (ω_in.1 x) : ℝ) := by exact_mod_cast hM
    have hmono : arrival eastStreamGap M (ω_in.1 x) ≤ arrival eastStreamGap (M + 1) (ω_in.1 x) :=
      monotone_arrival eastStreamGap (ω_in.1 x) (Nat.le_succ M)
    have hle' : (arrival eastStreamGap M (ω_in.1 x) : ℝ) ≤
        (arrival eastStreamGap (M + 1) (ω_in.1 x) : ℝ) := by
      exact_mod_cast hmono
    linarith
  have hiff (n : ℕ) :
      n < eastSiteRingCount (eastExtendSample Λ ω_in) x.1 a ↔
        n < renewalCountNat eastStreamGap a (ω_in.1 x) := by
    rw [lt_eastSiteRingCount_iff_of_exists hex, eastClockTime_eq_arrival_of_good,
      Nat.lt_iff_add_one_le, le_renewalCountNat_iff (hg.2 x), NNReal.coe_le_coe]
  rcases lt_trichotomy (eastSiteRingCount (eastExtendSample Λ ω_in) x.1 a)
      (renewalCountNat eastStreamGap a (ω_in.1 x)) with h1 | h2 | h3
  · exact ((hiff _).mpr h1).false.elim
  · exact h2
  · exact ((hiff _).mp h3).false.elim

/-- Up to time `a`, `eastInteriorReplay` depends only on the truncated sample `eastRegionTrunc a`.
-/
theorem eastInteriorReplay_trunc_eq {Λ : Finset (Fin d → ℤ)}
    (ext : ℝ → (Fin d → ℤ) → Bool) (σ : ↥Λ → Bool) {ω_in : EastSample ↥Λ}
    (hg : IsGoodInteriorSample Λ ω_in) (a : ℝ≥0) {u : ℝ} (hu : u ≤ a) :
    eastInteriorReplay Λ ext σ (eastRegionTrunc a ω_in) u =
      eastInteriorReplay Λ ext σ ω_in u := by
  let ω₁ := eastExtendSample Λ (eastRegionTrunc a ω_in)
  let ω₂ := eastExtendSample Λ ω_in
  have htime_lt (x : ↥Λ) (n : ℕ) (hn : n < renewalCountNat eastStreamGap a (ω_in.1 x)) :
      eastClockTime ω₁ x.1 n = eastClockTime ω₂ x.1 n := by
    simp only [ω₁, ω₂, eastClockTime_def, eastExtendSample_fst_of_mem Λ _ x.2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < renewalCountNat eastStreamGap a (ω_in.1 x) :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn
    simp only [eastRegionTrunc_def, hk', ↓reduceIte, eastStreamGap_def, Real.coe_toNNReal',
      max_eq_left (le_max_right _ _)]
  have htime_ge (x : ↥Λ) (n : ℕ) (hn : renewalCountNat eastStreamGap a (ω_in.1 x) ≤ n) :
      (a : ℝ) < eastClockTime ω₁ x.1 n ∧ (a : ℝ) < eastClockTime ω₂ x.1 n := by
    have hN_lt : (a : ℝ) < eastClockTime ω₂ x.1 n := by
      rw [show eastClockTime ω₂ x.1 n = (arrival eastStreamGap (n + 1) (ω_in.1 x) : ℝ) from
        eastClockTime_eq_arrival_of_good x n]
      by_contra hle
      have hle' : arrival eastStreamGap (n + 1) (ω_in.1 x) ≤ a := by
        exact_mod_cast le_of_not_gt hle
      have := (le_renewalCountNat_iff (hg.2 x)).mpr hle'
      omega
    have h1 : (a : ℝ) < eastClockTime ω₁ x.1 n := by
      have hmem : renewalCountNat eastStreamGap a (ω_in.1 x) ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have hterm : (a : ℝ) + 1 ≤
          max (ω₁.1 x.1 (renewalCountNat eastStreamGap a (ω_in.1 x))) 0 := by
        simp only [ω₁, eastExtendSample_fst_of_mem Λ _ x.2, eastRegionTrunc_def,
          lt_irrefl, ↓reduceIte]
        exact le_max_left _ _
      have hsum : max (ω₁.1 x.1 (renewalCountNat eastStreamGap a (ω_in.1 x))) 0 ≤
          eastClockTime ω₁ x.1 n :=
        Finset.single_le_sum (f := fun k ↦ max (ω₁.1 x.1 k) 0)
          (fun _ _ ↦ le_max_right _ 0) hmem
      linarith
    exact ⟨h1, hN_lt⟩
  have hrings : eastRingList Λ ω₁ u = eastRingList Λ ω₂ u := by
    have hcnt (x : ↥Λ) : eastSiteRingCount ω₁ x.1 u = eastSiteRingCount ω₂ x.1 u := by
      refine eastSiteRingCount_congr fun n ↦ ?_
      by_cases hn : n < renewalCountNat eastStreamGap a (ω_in.1 x)
      · rw [htime_lt x n hn]
      · obtain ⟨h1, h2⟩ := htime_ge x n (Nat.le_of_not_lt hn)
        exact iff_of_false (not_le.mpr (lt_of_le_of_lt hu h1))
          (not_le.mpr (lt_of_le_of_lt hu h2))
    refine eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup _ _ _) (eastRingList_nodup _ _ _)
      (eastRingList_pairwise _ _ _) (eastRingList_pairwise _ _ _) fun e ↦ ?_
    simp only [mem_eastRingList_iff]
    refine ⟨fun ⟨hx, hn, hs, hp, hl⟩ ↦ ?_, fun ⟨hx, hn, hs, hp, hl⟩ ↦ ?_⟩
    · have hltN : e.2.2 < renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩) := by
        by_contra hge
        have h1 := (htime_ge ⟨e.2.1, hx⟩ e.2.2 (Nat.le_of_not_lt hge)).1
        linarith
      exact ⟨hx, hcnt ⟨e.2.1, hx⟩ ▸ hn, (htime_lt ⟨e.2.1, hx⟩ e.2.2 hltN) ▸ hs, hp, hl⟩
    · have hltN : e.2.2 < renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩) := by
        by_contra hge
        have h2 := (htime_ge ⟨e.2.1, hx⟩ e.2.2 (Nat.le_of_not_lt hge)).2
        linarith
      exact ⟨hx, (hcnt ⟨e.2.1, hx⟩).symm ▸ hn,
        (htime_lt ⟨e.2.1, hx⟩ e.2.2 hltN).symm ▸ hs, hp, hl⟩
  funext x
  rw [eastInteriorReplay_def, eastInteriorReplay_def, eastReplayWithExt_def, eastReplayWithExt_def,
    hrings]
  refine replayRingListWithExt_congr_interior (fun _ _ ↦ rfl) (fun e he ↦ ?_)
    (fun _ _ _ _ _ ↦ rfl) x.1 x.2
  have hm := mem_eastRingList_iff.mp he
  have hltN : e.2.2 < renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hm.1⟩) := by
    by_contra hge
    have h2 := (htime_ge ⟨e.2.1, hm.1⟩ e.2.2 (Nat.le_of_not_lt hge)).2
    linarith
  refine ⟨hm.1, ?_⟩
  simp only [eastProposedSpin_def, eastExtendSample_snd_of_mem Λ _ hm.1,
    eastRegionTrunc_def, hltN, ↓reduceIte]

/-- Pathwise time-splitting identity for `eastInteriorReplay` at `a + b` (`a : ℝ≥0`, `0 ≤ b`). -/
theorem eastInteriorReplay_add_eq {Λ : Finset (Fin d → ℤ)}
    (ext : ℝ → (Fin d → ℤ) → Bool) (σ : ↥Λ → Bool) {ω_in : EastSample ↥Λ}
    (hg : IsGoodInteriorSample Λ ω_in) (a : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) :
    eastInteriorReplay Λ ext σ ω_in ((a : ℝ) + b) =
      eastInteriorReplay Λ (fun r ↦ ext ((a : ℝ) + r))
        (eastInteriorReplay Λ ext σ ω_in a) (eastRegionFuture a ω_in) b := by
  let bNN : ℝ≥0 := Real.toNNReal b
  have hbNN : (bNN : ℝ) = b := Real.coe_toNNReal b hb
  let ω := eastExtendSample Λ ω_in
  let ωf := eastExtendSample Λ (eastRegionFuture a ω_in)
  have hgood_f : IsGoodInteriorSample Λ (eastRegionFuture a ω_in) := by
    refine ⟨fun x k ↦ ?_, fun x ↦ ?_⟩
    · cases k with
      | zero =>
        simp only [eastRegionFuture_def, renewalRestart_zero]
        exact_mod_cast renewalExcess_pos (hg.2 x) a
      | succ m =>
        simp only [eastRegionFuture_def, renewalRestart_succ, eastStreamGap_def]
        rw [Real.coe_toNNReal _ (hg.1 x _).le]
        exact hg.1 x _
    · have hfn : (fun n ↦ arrival eastStreamGap n ((eastRegionFuture a ω_in).1 x)) =
          fun n ↦ arrival (renewalRestart eastStreamGap a) n (ω_in.1 x) := by
        funext n; simp only [arrival_def, eastRegionFuture_def, eastStreamGap_def]
        exact Finset.sum_congr rfl fun k _ ↦ Real.toNNReal_coe
      rw [hfn]
      exact tendsto_arrival_renewalRestart (hg.2 x) a
  have hfut_time (x : ↥Λ) (n : ℕ) :
      (a : ℝ) + eastClockTime ωf x.1 n =
        eastClockTime ω x.1 (renewalCountNat eastStreamGap a (ω_in.1 x) + n) := by
    rw [show eastClockTime ωf x.1 n =
          (arrival eastStreamGap (n + 1) ((eastRegionFuture a ω_in).1 x) : ℝ)
        from eastClockTime_eq_arrival_of_good x n,
      show eastClockTime ω x.1 (renewalCountNat eastStreamGap a (ω_in.1 x) + n) =
        (arrival eastStreamGap (renewalCountNat eastStreamGap a (ω_in.1 x) + n + 1)
          (ω_in.1 x) : ℝ) from eastClockTime_eq_arrival_of_good x _]
    have hfn : arrival eastStreamGap (n + 1) ((eastRegionFuture a ω_in).1 x) =
        arrival (renewalRestart eastStreamGap a) (n + 1) (ω_in.1 x) := by
      simp only [arrival_def, eastRegionFuture_def, eastStreamGap_def]
      exact Finset.sum_congr rfl fun k _ ↦ Real.toNNReal_coe
    rw [hfn]
    exact_mod_cast add_arrival_renewalRestart (hg.2 x) a n
  let shift (e : ℝ × (Fin d → ℤ) × ℕ) : ℝ × (Fin d → ℤ) × ℕ :=
    if hx : e.2.1 ∈ Λ then
      ((a : ℝ) + e.1, e.2.1, renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩) + e.2.2)
    else e
  let L₁ := eastRingList Λ ω a
  let L₂ := (eastRingList Λ ωf b).map shift
  have hsplit : eastRingList Λ ω ((a : ℝ) + b) = L₁ ++ L₂ := by
    have hnd2 : L₂.Nodup := by
      refine (eastRingList_nodup Λ ωf b).map_on fun e₁ he₁ e₂ he₂ hEq ↦ ?_
      have hx1 := (mem_eastRingList_iff.mp he₁).1
      have hx2 := (mem_eastRingList_iff.mp he₂).1
      simp only [shift, hx1, hx2, ↓reduceDIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨ht, hx, hn⟩
      refine Prod.ext (add_left_cancel ht) (Prod.ext hx ?_)
      have hsub : (⟨e₁.2.1, hx1⟩ : ↥Λ) = ⟨e₂.2.1, hx2⟩ := Subtype.ext hx
      rw [hsub] at hn
      exact Nat.add_left_cancel hn
    have hdisj : List.Disjoint L₁ L₂ := by
      intro e he1 he2
      have h1 := (mem_eastRingList_iff.mp he1).2.2.2.2
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he2
      have hm' := mem_eastRingList_iff.mp he'
      simp only [shift, hm'.1, ↓reduceDIte] at h1
      linarith [hm'.2.2.2.1]
    have hnd : (L₁ ++ L₂).Nodup :=
      List.nodup_append.mpr ⟨eastRingList_nodup _ _ _, hnd2,
        fun e₁ he₁ e₂ he₂ hEq ↦ hdisj he₁ (hEq ▸ he₂)⟩
    have hp2 : L₂.Pairwise eastRingLE := by
      refine List.pairwise_map.mpr ?_
      refine (eastRingList_pairwise Λ ωf b).imp_of_mem fun {e₁ e₂} he₁ he₂ hle ↦ ?_
      have hx1 := (mem_eastRingList_iff.mp he₁).1
      have hx2 := (mem_eastRingList_iff.mp he₂).1
      simp only [eastRingLE_def, eastRingKey_def, shift, hx1, hx2, ↓reduceDIte, Prod.Lex.le_iff,
        ofLex_toLex] at hle ⊢
      rcases hle with hlt | ⟨heq_t, hrest⟩
      · exact Or.inl (by linarith)
      · refine Or.inr ⟨congrArg ((a : ℝ) + ·) heq_t, ?_⟩
        rcases hrest with hlt_x | ⟨heq_x, hle_n⟩
        · exact Or.inl hlt_x
        · have hx_eq : e₁.2.1 = e₂.2.1 := List.ofFn_injective heq_x
          have hsub : (⟨e₁.2.1, hx1⟩ : ↥Λ) = ⟨e₂.2.1, hx2⟩ := Subtype.ext hx_eq
          exact Or.inr ⟨heq_x, hsub ▸ Nat.add_le_add_left hle_n _⟩
    have hpair : (L₁ ++ L₂).Pairwise eastRingLE := by
      refine List.pairwise_append.mpr ⟨eastRingList_pairwise _ _ _, hp2, fun e₁ he₁ e₂ he₂ ↦ ?_⟩
      have h1 := (mem_eastRingList_iff.mp he₁).2.2.2.2
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he₂
      have hm' := mem_eastRingList_iff.mp he'
      simp only [eastRingLE_def, eastRingKey_def, shift, hm'.1, ↓reduceDIte, Prod.Lex.le_iff,
        ofLex_toLex]
      exact Or.inl (by linarith [hm'.2.2.2.1])
    refine eq_of_nodup_pairwise_eastRingLE (eastRingList_nodup _ _ _) hnd
      (eastRingList_pairwise _ _ _) hpair fun e ↦ ?_
    rw [List.mem_append, mem_eastRingList_iff, mem_eastRingList_iff, List.mem_map]
    refine ⟨fun ⟨hx, hn, hs, hp, hl⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hae : e.1 ≤ a
      · left
        have hcnt_a : eastSiteRingCount ω e.2.1 a =
            renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩) :=
          eastSiteRingCount_eq_renewalCountNat hg ⟨e.2.1, hx⟩ a
        have hn_a : e.2.2 < eastSiteRingCount ω e.2.1 a := by
          rw [hcnt_a, Nat.lt_iff_add_one_le, le_renewalCountNat_iff (hg.2 ⟨e.2.1, hx⟩),
            ← NNReal.coe_le_coe, ← eastClockTime_eq_arrival_of_good ⟨e.2.1, hx⟩ e.2.2]
          exact hs ▸ hae
        exact ⟨hx, hn_a, hs, hp, hae⟩
      · right
        have hgt : (a : ℝ) < e.1 := lt_of_not_ge hae
        have hgeN : renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩) ≤ e.2.2 := by
          by_contra hlt
          have hleN := (le_renewalCountNat_iff (hg.2 ⟨e.2.1, hx⟩)).mp
            (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
          have hleR : eastClockTime ω e.2.1 e.2.2 ≤ a := by
            rw [show eastClockTime ω e.2.1 e.2.2 =
              (arrival eastStreamGap (e.2.2 + 1) (ω_in.1 ⟨e.2.1, hx⟩) : ℝ)
              from eastClockTime_eq_arrival_of_good ⟨e.2.1, hx⟩ e.2.2]
            exact_mod_cast hleN
          linarith
        let m := e.2.2 - renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩)
        have hm_add : renewalCountNat eastStreamGap a (ω_in.1 ⟨e.2.1, hx⟩) + m = e.2.2 :=
          Nat.add_sub_of_le hgeN
        have htf : (a : ℝ) + eastClockTime ωf e.2.1 m = e.1 := by
          rw [hfut_time ⟨e.2.1, hx⟩ m, hm_add, ← hs]
        have hpos_m : 0 < eastClockTime ωf e.2.1 m := by linarith
        have hle_m : eastClockTime ωf e.2.1 m ≤ b := by linarith
        have hcnt_f : eastSiteRingCount ωf e.2.1 b =
            renewalCountNat eastStreamGap bNN ((eastRegionFuture a ω_in).1 ⟨e.2.1, hx⟩) := by
          rw [← hbNN]; exact eastSiteRingCount_eq_renewalCountNat hgood_f ⟨e.2.1, hx⟩ bNN
        have hm_lt : m < eastSiteRingCount ωf e.2.1 b := by
          rw [hcnt_f, Nat.lt_iff_add_one_le, le_renewalCountNat_iff (hgood_f.2 ⟨e.2.1, hx⟩),
            ← NNReal.coe_le_coe, hbNN, ← eastClockTime_eq_arrival_of_good ⟨e.2.1, hx⟩ m]
          exact hle_m
        refine ⟨(eastClockTime ωf e.2.1 m, e.2.1, m),
          mem_eastRingList_iff.mpr ⟨hx, hm_lt, rfl, hpos_m, hle_m⟩, ?_⟩
        simp only [shift, hx, ↓reduceDIte, htf, hm_add]
    · rcases h with ⟨hx, hn, hs, hp, hl⟩ | ⟨e', he', rfl⟩
      · have hcnt_ab : eastSiteRingCount ω e.2.1 ((a : ℝ) + b) =
            renewalCountNat eastStreamGap (a + bNN) (ω_in.1 ⟨e.2.1, hx⟩) := by
          have : (a : ℝ) + b = ((a + bNN : ℝ≥0) : ℝ) := by simp [hbNN]
          rw [this]; exact eastSiteRingCount_eq_renewalCountNat hg ⟨e.2.1, hx⟩ (a + bNN)
        have hn_ab : e.2.2 < eastSiteRingCount ω e.2.1 ((a : ℝ) + b) := by
          rw [hcnt_ab, Nat.lt_iff_add_one_le, le_renewalCountNat_iff (hg.2 ⟨e.2.1, hx⟩),
            ← NNReal.coe_le_coe, NNReal.coe_add, hbNN,
            ← eastClockTime_eq_arrival_of_good ⟨e.2.1, hx⟩ e.2.2]
          linarith
        exact ⟨hx, hn_ab, hs, hp, by linarith⟩
      · have hm' := mem_eastRingList_iff.mp he'
        have hx := hm'.1
        simp only [shift, hx, ↓reduceDIte]
        have ht_eq : (a : ℝ) + e'.1 = eastClockTime ω e'.2.1
            (renewalCountNat eastStreamGap a (ω_in.1 ⟨e'.2.1, hx⟩) + e'.2.2) := by
          rw [hm'.2.2.1, hfut_time ⟨e'.2.1, hx⟩ e'.2.2]
        have hcnt_ab : eastSiteRingCount ω e'.2.1 ((a : ℝ) + b) =
            renewalCountNat eastStreamGap (a + bNN) (ω_in.1 ⟨e'.2.1, hx⟩) := by
          have : (a : ℝ) + b = ((a + bNN : ℝ≥0) : ℝ) := by simp [hbNN]
          rw [this]; exact eastSiteRingCount_eq_renewalCountNat hg ⟨e'.2.1, hx⟩ (a + bNN)
        have hn_ab : renewalCountNat eastStreamGap a (ω_in.1 ⟨e'.2.1, hx⟩) + e'.2.2 <
            eastSiteRingCount ω e'.2.1 ((a : ℝ) + b) := by
          rw [hcnt_ab, Nat.lt_iff_add_one_le, le_renewalCountNat_iff (hg.2 ⟨e'.2.1, hx⟩),
            ← NNReal.coe_le_coe, NNReal.coe_add, hbNN,
            ← eastClockTime_eq_arrival_of_good ⟨e'.2.1, hx⟩ _, ← ht_eq]
          linarith [hm'.2.2.2.2]
        exact ⟨trivial, hn_ab, ht_eq, by linarith [a.coe_nonneg, hm'.2.2.2.1],
          by linarith [hm'.2.2.2.2]⟩
  have hfold_shift : ∀ (L : List (ℝ × (Fin d → ℤ) × ℕ))
      (st₁ st₂ : ((Fin d → ℤ) → Bool) × ((Fin d → ℤ) → Bool)),
      (∀ e ∈ L, e.2.1 ∈ Λ) →
      (∀ x ∈ Λ, st₁.1 x = st₂.1 x) →
      ∀ x ∈ Λ,
        ((L.map shift).foldl (replayRingStepWithExt Λ ext ω) st₁).1 x =
          (L.foldl (replayRingStepWithExt Λ (fun r ↦ ext ((a : ℝ) + r)) ωf) st₂).1 x := by
    intro L
    induction L with
    | nil => intro _ _ _ hst x hx; exact hst x hx
    | cons e rest ih =>
      intro st₁ st₂ hL hst x hx
      have heΛ : e.2.1 ∈ Λ := hL e List.mem_cons_self
      refine ih _ _ (fun e' he' ↦ hL e' (List.mem_cons_of_mem e he')) (fun z hz ↦ ?_) x hx
      simp only [shift, heΛ, ↓reduceDIte, replayRingStepWithExt_def]
      have hfac :
          (∃ y ∈ eastPredecessors e.2.1,
            (if y ∈ Λ then st₁.1 y else ext ((a : ℝ) + e.1) y) = false) ↔
          (∃ y ∈ eastPredecessors e.2.1,
            (if y ∈ Λ then st₂.1 y else ext ((a : ℝ) + e.1) y) = false) :=
        exists_congr fun y ↦ and_congr_right fun _ ↦ by
          by_cases hyΛ : y ∈ Λ <;> simp [hyΛ, hst]
      split_ifs with h1 h2 h2
      · by_cases hze : z = e.2.1
        · subst hze
          simp only [setCoord_same, eastProposedSpin_def, ω, ωf,
            eastExtendSample_snd_of_mem Λ _ heΛ, eastRegionFuture_def]
        · simp [setCoord_of_ne _ _ hze, hst z hz]
      · exact (h2 (hfac.mp h1)).elim
      · exact (h1 (hfac.mpr h2)).elim
      · exact hst z hz
  funext x
  rw [eastInteriorReplay_def, eastInteriorReplay_def, eastReplayWithExt_def, eastReplayWithExt_def,
    replayRingListWithExt_def, replayRingListWithExt_def, hsplit, List.foldl_append]
  exact hfold_shift (eastRingList Λ ωf b)
    (L₁.foldl (replayRingStepWithExt Λ ext ω) (eastPatchConfig Λ σ (fun _ ↦ false), fun _ ↦ false))
    (eastPatchConfig Λ (eastInteriorReplay Λ ext σ ω_in a) (fun _ ↦ false), fun _ ↦ false)
    (fun e he ↦ (mem_eastRingList_iff.mp he).1)
    (fun y hy ↦ by
      dsimp only
      rw [eastPatchConfig_of_mem Λ _ _ hy, eastInteriorReplay_def, eastReplayWithExt_def,
        replayRingListWithExt_def])
    x.1 x.2

/-- Finite-volume Feynman–Kac expectation functional on `↥Λ → Bool` with external boundary `ext`
and potential `V : (↥Λ → Bool) → ℝ`. -/
def eastInteriorFK (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool) (p : unitInterval)
    (V : (↥Λ → Bool) → ℝ) (t : ℝ) (h : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool) : ℝ :=
  ∫ ω_in, Real.exp (- ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ ext σ ω_in s)) *
    h (eastInteriorReplay Λ ext σ ω_in t) ∂eastGraphicalMeasure ↥Λ p

theorem eastInteriorFK_def (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) (t : ℝ) (h : (↥Λ → Bool) → ℝ) (σ : ↥Λ → Bool) :
    eastInteriorFK Λ ext p V t h σ =
      ∫ ω_in, Real.exp (- ∫ s in Set.Ioc 0 t, V (eastInteriorReplay Λ ext σ ω_in s)) *
        h (eastInteriorReplay Λ ext σ ω_in t) ∂eastGraphicalMeasure ↥Λ p := rfl

@[simp] theorem eastInteriorFK_zero_time (Λ : Finset (Fin d → ℤ)) (ext : ℝ → (Fin d → ℤ) → Bool)
    (p : unitInterval) (V : (↥Λ → Bool) → ℝ) (h : (↥Λ → Bool) → ℝ) :
    eastInteriorFK Λ ext p V 0 h = h := by
  funext σ
  simp [eastInteriorFK_def, eastInteriorReplay_of_nonpos Λ ext σ _ le_rfl]

end InteriorReplay

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete `[Nontrivial]` witness confirming that finite-volume interior replay and Feynman–Kac
expectation are non-vacuous on a singleton box in `ℤ^1`. -/
theorem exists_nontrivial_eastInteriorReplay :
    ∃ (Λ : Finset (Fin 1 → ℤ)) (p : unitInterval) (ext : ℝ → (Fin 1 → ℤ) → Bool),
      Nontrivial (↥Λ → Bool) ∧
      eastInteriorFK Λ ext p 0 0 (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  refine ⟨{0}, ⟨1 / 2, by norm_num, by norm_num⟩, fun _ _ ↦ false, ?_,
    eastInteriorFK_zero_time _ _ _ _ _⟩
  exact ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by
    have := congrFun h ⟨0, Finset.mem_singleton_self 0⟩
    exact Bool.false_ne_true this⟩⟩

end NonVacuity

end ProbabilityTheory
