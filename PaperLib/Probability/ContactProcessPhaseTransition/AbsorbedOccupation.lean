module

public import PaperLib.Probability.ContactProcessPhaseTransition.HostileTree
public import PaperLib.Probability.InteractingParticleSystem.GreenOccupation

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Absorbed Target Occupations, Green-Occupation Exhaustion, and Cut Factorization

Bounded-step open paths, expected site occupation times, absorbed sink arrivals, finite-subgraph
Green-occupation exhaustion, Markov hitting-probability domination, and cut-vertex factorization on
countable graphs over `ProbabilityTheory.contactGraphicalMeasure`.

## Main declarations

* `HasOpenPathLe`, `hasOpenPathLe_zero`, `hasOpenPathLe_mono_step`, `hasOpenPath_iff_exists_le`,
  `sinkAvoidingGraph_sinkAvoidingGraph`, `measurableSet_hasOpenPathLe_comp`: bounded-step open
  paths and sink-avoiding graph composition.
* `contactSetTotalOccupation`, `contactTotalOccupation`, `contactSetExpectedAbsorbed`,
  `contactExpectedAbsorbed`: expected site occupation times and absorbed sink arrivals.
* `contactSetTotalOccupation_eq_greenPotential_of_fintype`,
  `contactSetTotalOccupation_eq_iSup_finset`, `contactTotalOccupation_eq_iSup_finset`,
  `contactSetTotalOccupation_le_of_finset_greenOccupation`,
  `contactTotalOccupation_le_of_finset_greenOccupation`: finite-subgraph Green-occupation bridge.
* `lintegral_exists_hasOpenPathLe_first_entry`, `setHittingEvent`,
  `contactGraphicalMeasure_setHittingEvent_le`, `contactGraphicalMeasure_hittingEvent_le`,
  `contactSetExpectedAbsorbed_le_mul_of_cut`: first-entry renewal bound, Markov hitting domination,
  and cut-vertex factorization.
-/

noncomputable section

open Filter MeasureTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private bounded-step path, measurability, and Poisson renewal-splitting helpers -/

/-- Bounded-step open path predicate: `HasOpenPathLe ω G rate k s u t v` holds when there is an
open path in `ω` along `G` from `(u, s)` to `(v, t)` using at most `k` active transmission
arrows. -/
@[expose] public def HasOpenPathLe {V : Type*} (ω : HarrisEnv V) (G : SimpleGraph V) (rate : ℝ) :
    ℕ → ℝ → V → ℝ → V → Prop
  | 0, s, u, t, v => u = v ∧ s ≤ t ∧ ω.IsRecoveryFree u s t
  | k + 1, s, u, t, v => (u = v ∧ s ≤ t ∧ ω.IsRecoveryFree u s t) ∨
      ∃ (w : V) (m : ℝ), s ≤ m ∧ m ≤ t ∧ ω.IsRecoveryFree u s m ∧
        ω.HasActiveArrow G rate u w m ∧ HasOpenPathLe ω G rate k m w t v

@[simp, grind =] public theorem hasOpenPathLe_zero {V : Type*} (ω : HarrisEnv V)
    (G : SimpleGraph V) (rate s t : ℝ) (u v : V) :
    HasOpenPathLe ω G rate 0 s u t v ↔ u = v ∧ s ≤ t ∧ ω.IsRecoveryFree u s t :=
  Iff.rfl

private theorem hasOpenPathLe_succ {V : Type*} {ω : HarrisEnv V} {G : SimpleGraph V} {rate : ℝ} :
    ∀ {k : ℕ} {s t : ℝ} {u v : V},
      HasOpenPathLe ω G rate k s u t v → HasOpenPathLe ω G rate (k + 1) s u t v
  | 0, _, _, _, _, h => Or.inl h
  | _ + 1, _, _, _, _, h =>
    h.elim Or.inl fun ⟨w, m, h1, h2, h3, h4, h5⟩ ↦
      Or.inr ⟨w, m, h1, h2, h3, h4, hasOpenPathLe_succ h5⟩

/-- Monotonicity of `HasOpenPathLe` in the step bound `k`. -/
public theorem hasOpenPathLe_mono_step {V : Type*} {ω : HarrisEnv V} {G : SimpleGraph V}
    {rate : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s t : ℝ} {u v : V}
    (h : HasOpenPathLe ω G rate k₁ s u t v) : HasOpenPathLe ω G rate k₂ s u t v := by
  induction hk with | refl => exact h | step _ ih => exact hasOpenPathLe_succ ih

/-- An open path exists iff a bounded-step open path exists for some step bound `k`. -/
public theorem hasOpenPath_iff_exists_le {V : Type*} (ω : HarrisEnv V) (G : SimpleGraph V)
    (rate s t : ℝ) (u v : V) :
    ω.HasOpenPath G rate s u t v ↔ ∃ k : ℕ, HasOpenPathLe ω G rate k s u t v := by
  constructor
  · intro h; induction h with
    | residence hst hf => exact ⟨0, rfl, hst, hf⟩
    | arrowStep hsm hmt hf ha _ ih =>
      obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, Or.inr ⟨_, _, hsm, hmt, hf, ha, hk⟩⟩
  · rintro ⟨k, hk⟩; induction k generalizing s u with
    | zero => rcases hk with ⟨rfl, hst, hf⟩; exact .residence hst hf
    | succ k ih =>
      rcases hk with ⟨rfl, hst, hf⟩ | ⟨w, m, hsm, hmt, hf, ha, hr⟩
      · exact .residence hst hf
      · exact .arrowStep hsm hmt hf ha (ih m w hr)

private theorem hasOpenPathLe_first_entry {V : Type*} {ω : HarrisEnv V} {G : SimpleGraph V}
    {rate : ℝ} {B : Set V} :
    ∀ {k : ℕ} {s t : ℝ} {a b : V}, a ∉ B → HasOpenPathLe ω G rate k s a t b →
      ω.HasOpenPath (sinkAvoidingGraph G B) rate s a t b ∨
      ∃ (k' : ℕ) (u₁ z₁ : V) (m : ℝ), k' < k ∧ u₁ ∉ B ∧ z₁ ∈ B ∧ s ≤ m ∧ m ≤ t ∧
        ω.HasOpenPath (sinkAvoidingGraph G B) rate s a m u₁ ∧
        ω.HasActiveArrow G rate u₁ z₁ m ∧ HasOpenPathLe ω G rate k' m z₁ t b
  | 0, _, _, _, _, _, ⟨rfl, hst, hf⟩ => Or.inl (.residence hst hf)
  | k + 1, s, t, a, b, ha, h => by
    rcases h with ⟨rfl, hst, hf⟩ | ⟨w, m₁, hsm₁, hm₁t, hf, harrow, hrest⟩
    · exact Or.inl (.residence hst hf)
    · by_cases hw : w ∈ B
      · exact Or.inr ⟨k, a, w, m₁, Nat.lt_succ_self k, ha, hw, hsm₁, hm₁t,
          .residence hsm₁ hf, harrow, hrest⟩
      · have haB : ω.HasActiveArrow (sinkAvoidingGraph G B) rate a w m₁ :=
          ⟨⟨harrow.1, ha, hw⟩, harrow.2⟩
        rcases hasOpenPathLe_first_entry (B := B) hw hrest with hstay |
            ⟨k', u₁, z₁, m, hk', hu₁, hz₁, hm₁m, hmt, hp₁, ha₁, hp₂⟩
        · exact Or.inl (.arrowStep hsm₁ hm₁t hf haB hstay)
        · exact Or.inr ⟨k', u₁, z₁, m, hk'.trans (Nat.lt_succ_self k), hu₁, hz₁,
            hsm₁.trans hm₁m, hmt, .arrowStep hsm₁ hm₁m hf haB hp₁, ha₁, hp₂⟩

private theorem hasOpenPath_reachable {V : Type*} {ω : HarrisEnv V} {G : SimpleGraph V}
    {rate s t : ℝ} {u v : V} (h : ω.HasOpenPath G rate s u t v) : G.Reachable u v := by
  induction h with
  | residence _ _ => exact SimpleGraph.Reachable.refl _
  | arrowStep _ _ _ ha _ ih => exact ha.adj.reachable.trans ih

/-- Removing two sink sets successively from `G` agrees with removing their union. -/
public theorem sinkAvoidingGraph_sinkAvoidingGraph {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    sinkAvoidingGraph (sinkAvoidingGraph G A) B = sinkAvoidingGraph G (A ∪ B) := by
  ext x y; simp only [sinkAvoidingGraph_adj, Set.mem_union, not_or]; tauto

private theorem measurableSet_isRecoveryFree_comp {α V : Type*} [MeasurableSpace α] (rate : ℝ)
    (u : V) {φ : α → ContactGraphicalSample V} {fs ft : α → ℝ} (hφ : Measurable φ)
    (hfs : Measurable fs) (hft : Measurable ft) :
    MeasurableSet {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)} := by
  rw [show {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)} =
      ⋂ n : ℕ, {a | fs a ≤ recoveryArrival u n (φ a) ∧ recoveryArrival u n (φ a) ≤ ft a}ᶜ from by
        ext a; simp only [Set.mem_ofPred_eq, HarrisEnv.isRecoveryFree_iff, Set.mem_Icc,
          mem_recoveries_canonicalHarrisEnv_iff, Set.mem_iInter, Set.mem_compl_iff]
        exact ⟨fun h n hle ↦ h _ hle ⟨n, rfl⟩, fun h _ hτ ⟨n, hn⟩ ↦ h n (hn ▸ hτ)⟩]
  exact MeasurableSet.iInter fun n ↦ ((measurableSet_le hfs ((measurable_recoveryArrival u n).comp
    hφ)).inter (measurableSet_le ((measurable_recoveryArrival u n).comp hφ) hft)).compl

/-- Measurability of the bounded-step open-path event under measurable sample and time maps. -/
public theorem measurableSet_hasOpenPathLe_comp {α V : Type*} [MeasurableSpace α] [Countable V]
    (G : SimpleGraph V) (rate : ℝ) :
    ∀ (k : ℕ) (u v : V) {φ : α → ContactGraphicalSample V} {fs ft : α → ℝ},
      Measurable φ → Measurable fs → Measurable ft →
      MeasurableSet {a | HasOpenPathLe (canonicalHarrisEnv rate (φ a)) G rate k
        (fs a) u (ft a) v}
  | 0, u, v, φ, fs, ft, hφ, hfs, hft => by
    rw [show {a | HasOpenPathLe (canonicalHarrisEnv rate (φ a)) G rate 0 (fs a) u (ft a) v} =
        {a | u = v} ∩ ({a | fs a ≤ ft a} ∩
          {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)}) from by
        ext; simp [HasOpenPathLe]]
    exact (MeasurableSet.const _).inter
      ((measurableSet_le hfs hft).inter (measurableSet_isRecoveryFree_comp rate u hφ hfs hft))
  | k + 1, u, v, φ, fs, ft, hφ, hfs, hft => by
    let m (w : V) (n : ℕ) (a : α) : ℝ := streamArrival rate n (φ a (.inr (u, w)))
    rw [show {a | HasOpenPathLe (canonicalHarrisEnv rate (φ a)) G rate (k + 1) (fs a) u (ft a) v} =
        ({a | u = v} ∩ ({a | fs a ≤ ft a} ∩
          {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (ft a)})) ∪
        ⋃ (w : V) (n : ℕ), {a | G.Adj u w ∧ 0 < rate} ∩ {a | fs a ≤ m w n a} ∩
          {a | m w n a ≤ ft a} ∩
          {a | (canonicalHarrisEnv rate (φ a)).IsRecoveryFree u (fs a) (m w n a)} ∩
          {a | HasOpenPathLe (canonicalHarrisEnv rate (φ a)) G rate k (m w n a) w (ft a) v}
        from by
        ext a; simp only [Set.mem_ofPred_eq, HasOpenPathLe, hasActiveArrow_canonicalHarrisEnv_iff,
          Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, m]
        exact or_congr Iff.rfl ⟨fun ⟨w, _, hsm, hmt, hf, ⟨ha, hr, n, hm⟩, hrst⟩ ↦ by
            subst hm; exact ⟨w, n, ⟨⟨⟨⟨ha, hr⟩, hsm⟩, hmt⟩, hf⟩, hrst⟩,
          fun ⟨w, n, ⟨⟨⟨⟨ha, hr⟩, hsm⟩, hmt⟩, hf⟩, hrst⟩ ↦
            ⟨w, m w n a, hsm, hmt, hf, ⟨ha, hr, n, rfl⟩, hrst⟩⟩]
    refine ((MeasurableSet.const _).inter ((measurableSet_le hfs hft).inter
      (measurableSet_isRecoveryFree_comp rate u hφ hfs hft))).union
      (MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun n ↦ ?_)
    have hm := (measurable_streamArrival rate n).comp (measurable_pi_iff.mp hφ (Sum.inr (u, w)))
    exact ((((MeasurableSet.const _).inter (measurableSet_le hfs hm)).inter
      (measurableSet_le hm hft)).inter (measurableSet_isRecoveryFree_comp rate u hφ hfs hm)).inter
      (measurableSet_hasOpenPathLe_comp G rate k w v hφ hm hft)

private theorem measurableSet_hasOpenPath_comp {α V : Type*} [MeasurableSpace α] [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (u v : V) {φ : α → ContactGraphicalSample V}
    {fs ft : α → ℝ} (hφ : Measurable φ) (hfs : Measurable fs) (hft : Measurable ft) :
    MeasurableSet {a | (canonicalHarrisEnv rate (φ a)).HasOpenPath G rate (fs a) u (ft a) v} := by
  rw [show {a | (canonicalHarrisEnv rate (φ a)).HasOpenPath G rate (fs a) u (ft a) v} =
      ⋃ k : ℕ, {a | HasOpenPathLe (canonicalHarrisEnv rate (φ a)) G rate k (fs a) u (ft a) v}
      from by ext; simp [hasOpenPath_iff_exists_le]]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_hasOpenPathLe_comp G rate k u v hφ hfs hft

private theorem measurable_measure_mem_infectedSet {V : Type*} [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (A : Set V) (u : V) :
    Measurable fun t : ℝ ↦
      contactGraphicalMeasure V {ω | u ∈ (canonicalHarrisEnv rate ω).infectedSet G rate A t} := by
  have hms : MeasurableSet {p : ℝ × ContactGraphicalSample V |
      u ∈ (canonicalHarrisEnv rate p.2).infectedSet G rate A p.1} := by
    rw [show {p : ℝ × ContactGraphicalSample V |
          u ∈ (canonicalHarrisEnv rate p.2).infectedSet G rate A p.1} =
        ⋃ (a : V) (_ : a ∈ A), {p : ℝ × ContactGraphicalSample V |
          (canonicalHarrisEnv rate p.2).HasOpenPath G rate 0 a p.1 u} from by
          ext; simp [HarrisEnv.mem_infectedSet]]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_hasOpenPath_comp G rate a u measurable_snd measurable_const measurable_fst
  exact measurable_measure_prodMk_left hms

private def concatStream {n : ℕ} (p : Fin n → ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then p ⟨k, hk⟩ else w (k - n)

private theorem measurable_concatStream (n : ℕ) :
    Measurable fun q : (Fin n → ℝ) × (ℕ → ℝ) ↦ concatStream q.1 q.2 :=
  measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k < n <;> simp only [concatStream, hk, ↓reduceDIte]
    · exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst
    · exact (measurable_pi_apply (k - n)).comp measurable_snd

private theorem mp_concatStream (n : ℕ) :
    MeasurePreserving (fun q : (Fin n → ℝ) × (ℕ → ℝ) ↦ concatStream q.1 q.2)
      ((Measure.pi fun _ : Fin n ↦ expMeasure 1).prod poissonStreamMeasure)
      poissonStreamMeasure where
  measurable := measurable_concatStream n
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [poissonStreamMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ expMeasure 1) fun s A hA ↦ ?_
    classical
    let s₂ : Finset ℕ := s.preimage (fun k ↦ n + k) fun _ _ _ _ h ↦ add_left_cancel h
    have hpre : (fun q : (Fin n → ℝ) × (ℕ → ℝ) ↦ concatStream q.1 q.2) ⁻¹' (s : Set ℕ).pi A =
        (Set.univ.pi fun j : Fin n ↦ if j.1 ∈ s then A j.1 else Set.univ) ×ˢ
          (s₂ : Set ℕ).pi (fun k ↦ A (n + k)) := by
      ext ⟨p, w⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Set.mem_univ, forall_const]
      refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ k hk ↦ ?_⟩
      · split_ifs with hj
        · simpa [concatStream, j.2] using h j.1 hj
        · trivial
      · simpa [concatStream, show ¬ n + k < n by omega] using h (n + k) (Finset.mem_preimage.mp hk)
      · by_cases hkn : k < n
        · simpa [concatStream, hkn, hk] using h1 ⟨k, hkn⟩
        · have hsub : n + (k - n) = k := by omega
          simpa [concatStream, hkn, hsub] using h2 (k - n)
            (Finset.mem_preimage.mpr (by simpa [hsub] using hk))
    rw [Measure.map_apply (measurable_concatStream n) (MeasurableSet.pi s.countable_toSet fun i _ ↦
        hA i), hpre, Measure.prod_prod, Measure.pi_pi,
      Measure.infinitePi_pi (fun _ ↦ expMeasure 1) fun k _ ↦ hA (n + k)]
    have hrest : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ∉ s),
        expMeasure 1 (if j.1 ∈ s then A j.1 else Set.univ)) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by rw [ite_eq_right (Finset.mem_filter.mp hj).2, measure_univ]
    have h1 : (∏ j : Fin n, expMeasure 1 (if j.1 ∈ s then A j.1 else Set.univ)) =
        ∏ k ∈ s.filter (· < n), expMeasure 1 (A k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.1 ∈ s),
        hrest, mul_one]
      exact Finset.prod_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).1⟩, rfl⟩)
        fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    have h2 : (∏ k ∈ s₂, expMeasure 1 (A (n + k))) =
        ∏ k ∈ s.filter (fun k ↦ ¬ k < n), expMeasure 1 (A k) :=
      Finset.prod_bij (fun k _ ↦ n + k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hk, by omega⟩)
        (fun _ _ _ _ h ↦ add_left_cancel h)
        (fun k hk ↦ ⟨k - n, Finset.mem_preimage.mpr (by
          rw [show n + (k - n) = k by have := (Finset.mem_filter.mp hk).2; omega]
          exact (Finset.mem_filter.mp hk).1), by have := (Finset.mem_filter.mp hk).2; omega⟩)
        fun _ _ ↦ rfl
    rw [h1, h2, Finset.prod_filter_mul_prod_filter_not]

private theorem streamPartialSum_concatStream_eq {n : ℕ} (p : Fin n → ℝ) (w : ℕ → ℝ) :
    streamPartialSum n (concatStream p w) = ∑ j : Fin n, max (p j) 0 := by
  rw [streamPartialSum_eq_sum]
  exact Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩) fun k hk ↦ by
      simp [concatStream, Finset.mem_range.mp hk]

private theorem streamPartialSum_concatStream_add {n : ℕ} (p : Fin n → ℝ) (w : ℕ → ℝ) (m : ℕ) :
    streamPartialSum (n + m) (concatStream p w) =
      (∑ j : Fin n, max (p j) 0) + streamPartialSum m w := by
  induction m with
  | zero => simp [streamPartialSum_concatStream_eq]
  | succ m ih =>
    rw [← add_assoc, streamPartialSum_succ, ih, streamPartialSum_succ, add_assoc]
    simp [concatStream, show ¬ n + m < n by omega]

private theorem hasLaw_streamPartialSum_gamma (n : ℕ) :
    HasLaw (streamPartialSum (n + 1)) (gammaMeasure (n + 1 : ℕ) 1) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hindep : iIndepFun (fun k (w : ℕ → ℝ) ↦ Real.toNNReal (w k)) poissonStreamMeasure := by
    rw [poissonStreamMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) fun _ ↦ measurable_real_toNNReal
  have hlaw (k : ℕ) : HasLaw (fun w ↦ (Real.toNNReal (w k) : ℝ))
      (expMeasure (1 : ℝ≥0)) poissonStreamMeasure := by
    have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure :=
      ⟨(measurable_pi_apply k).aemeasurable, by
        rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
    exact hev.congr ((ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦ Real.coe_toNNReal _ hw.le)
  exact (hasLaw_arrival_gammaMeasure hindep hlaw (Nat.succ_ne_zero n)).congr (ae_of_all _ fun w ↦ by
    rw [streamPartialSum_eq_sum]; simp only [arrival_def, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal' (w k))

private theorem tsum_lintegral_streamArrival {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∑' n : ℕ, ∫⁻ w, g (streamArrival lam n w) ∂poissonStreamMeasure =
      ENNReal.ofReal lam * ∫⁻ t in Set.Ioi (0 : ℝ), g t := by
  have hgamma (x : ℝ) (hx : 0 ≤ x) : ∑' n : ℕ, gammaPDF ((n + 1 : ℕ) : ℝ) 1 x = 1 := by
    have hterm (n : ℕ) : gammaPDF ((n + 1 : ℕ) : ℝ) 1 x =
        ENNReal.ofReal (Real.exp (-x) * (x ^ n / (n.factorial : ℝ))) := by
      rw [gammaPDF_of_nonneg hx]; congr 1
      rw [Real.one_rpow, show Real.Gamma ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ) by
          push_cast; exact Real.Gamma_nat_eq_factorial n,
        show x ^ (((n + 1 : ℕ) : ℝ) - 1) = x ^ n by
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast], one_mul]; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((Real.summable_pow_div_factorial x).mul_left _), tsum_mul_left,
      show ∑' n : ℕ, x ^ n / (n.factorial : ℝ) = Real.exp x by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hterm (n : ℕ) : ∫⁻ w, g (streamArrival lam n w) ∂poissonStreamMeasure =
      ∫⁻ x, gammaPDF ((n + 1 : ℕ) : ℝ) 1 x * g (x / lam) ∂volume := by
    simp_rw [show ∀ w, g (streamArrival lam n w) =
      (fun x ↦ g (x / lam)) (streamPartialSum (n + 1) w) from fun w ↦ by
        simp [streamArrival_def, hlam]]
    rw [(hasLaw_streamPartialSum_gamma n).lintegral_comp (f := fun x ↦ g (x / lam))
        (hg.comp (measurable_id.div_const _)).aemeasurable, gammaMeasure,
      lintegral_withDensity_eq_lintegral_mul volume (f := gammaPDF ((n + 1 : ℕ) : ℝ) 1)
        (g := fun x ↦ g (x / lam)) (measurable_gammaPDFReal _ _).ennreal_ofReal
        (hg.comp (measurable_id.div_const _))]; rfl
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun (n : ℕ) (x : ℝ) ↦ gammaPDF ((n + 1 : ℕ) : ℝ) 1 x * g (x / lam))
    fun n ↦ ((measurable_gammaPDFReal _ _).ennreal_ofReal.mul
      (hg.comp (measurable_id.div_const _))).aemeasurable]
  simp_rw [ENNReal.tsum_mul_right]
  rw [show ∫⁻ x, (∑' n : ℕ, gammaPDF ((n + 1 : ℕ) : ℝ) 1 x) * g (x / lam) ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ), g (x / lam) ∂volume from by
    rw [← lintegral_add_compl _ (measurableSet_Ici (a := (0 : ℝ))),
      setLIntegral_congr_fun measurableSet_Ici (g := fun x ↦ g (x / lam)) (fun x hx ↦ by
        rw [hgamma x (Set.mem_Ici.mp hx), one_mul]),
      setLIntegral_congr_fun measurableSet_Ici.compl (g := fun _ ↦ 0) (fun x hx ↦ by
        simp [gammaPDF_of_neg (not_le.mp hx)]), lintegral_zero, add_zero,
      setLIntegral_congr Ioi_ae_eq_Ici.symm]]
  have hind : ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume =
      ENNReal.ofReal lam⁻¹ * ∫⁻ x in Set.Ioi (0 : ℝ), g (x / lam) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    simp_rw [show ∀ t : ℝ, Set.indicator (Set.Ioi (0 : ℝ)) g t =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun x ↦ g (x / lam)) (lam * t) from fun t ↦ by
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (mul_pos hlam ht),
            mul_div_cancel_left₀ _ hlam.ne']
        · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (fun h ↦ ht (pos_of_mul_pos_right h hlam.le))]]
    rw [← lintegral_map (f := Set.indicator (Set.Ioi (0 : ℝ)) fun x ↦ g (x / lam))
        (g := fun t : ℝ ↦ lam * t) ((hg.comp (measurable_id.div_const _)).indicator
          measurableSet_Ioi) (measurable_const.mul measurable_id),
      Real.map_volume_mul_left hlam.ne', abs_of_pos (inv_pos.mpr hlam), lintegral_smul_measure,
      smul_eq_mul, lintegral_indicator measurableSet_Ioi]
  rw [hind, ← mul_assoc, ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne',
    ENNReal.ofReal_one, one_mul]

private theorem hasOpenPathLe_update_concat_to_future {V : Type*}
    [DecidableEq (ContactStreamIndex V)] {G : SimpleGraph V} {lam : ℝ} (hlam : 0 < lam)
    {u₁ z₁ : V} (huz : u₁ ≠ z₁) {n : ℕ} {p : Fin (n + 1) → ℝ} {w' : ℕ → ℝ}
    {ω : ContactGraphicalSample V} (hω : ω ∈ goodSampleSet V)
    (hno : (∀ v : V, ((∑ j : Fin (n + 1), max (p j) 0) / lam) ∉
        (canonicalHarrisEnv lam ω).recoveries v) ∧
      (∀ a b : V, (((∑ j : Fin (n + 1), max (p j) 0) / lam), 0) ∉
        (canonicalHarrisEnv lam ω).arrows a b)) :
    let s : ℝ := (∑ j : Fin (n + 1), max (p j) 0) / lam
    let ts : ℝ≥0 := ⟨s, div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hlam.le⟩
    let i₀ : ContactStreamIndex V := .inr (u₁, z₁)
    ∀ {k : ℕ} {a b : V} {r t : ℝ}, s ≤ r → (r = s → a = z₁) →
      HasOpenPathLe (canonicalHarrisEnv lam (Function.update ω i₀ (concatStream p w')))
        G lam k r a t b →
      HasOpenPathLe (canonicalHarrisEnv lam (Function.update (sampShift lam ts ω) i₀ w'))
        G lam k (r - s) a (t - s) b := by
  intro s ts i₀ k
  let ω₁ := Function.update ω i₀ (concatStream p w')
  let ω₂ := Function.update (sampShift lam ts ω) i₀ w'
  have hrf (v : V) (a₁ b₁ : ℝ) (ha₁ : s ≤ a₁)
      (hf : (canonicalHarrisEnv lam ω₁).IsRecoveryFree v a₁ b₁) :
      (canonicalHarrisEnv lam ω₂).IsRecoveryFree v (a₁ - s) (b₁ - s) :=
    (HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hm ↦ by
      have hrec : τ ∈ (canonicalHarrisEnv lam (sampShift lam ts ω)).recoveries v := by
        simpa [ω₂, i₀, mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] using hm
      rw [mem_recoveries_canonicalHarrisEnv_sampShift_iff hω (hno.1 v) (by linarith [hτ.1])] at hrec
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf ((ts : ℝ) + τ)
        ⟨by change s + τ ≥ a₁; linarith [hτ.1], by change s + τ ≤ b₁; linarith [hτ.2]⟩
        (by simpa [ω₁, i₀, mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] using hrec)
  have harr_gt (x y : V) (τ : ℝ) (hτ : s < τ)
      (ha : (canonicalHarrisEnv lam ω₁).HasActiveArrow G lam x y τ) :
      (canonicalHarrisEnv lam ω₂).HasActiveArrow G lam x y (τ - s) := by
    rw [hasActiveArrow_canonicalHarrisEnv_iff] at ha ⊢
    obtain ⟨hadj, _, j, hj⟩ := ha; refine ⟨hadj, hlam, ?_⟩
    by_cases hij : (Sum.inr (x, y) : ContactStreamIndex V) = i₀
    · rw [hij, show ω₁ i₀ = concatStream p w' from Function.update_self _ _ _,
        streamArrival_def, ite_eq_left hlam] at hj
      have hjgt : n < j := by
        by_contra hle; push Not at hle
        have h1 : streamPartialSum (j + 1) (concatStream p w') ≤
            streamPartialSum (n + 1) (concatStream p w') :=
          monotone_streamPartialSum _ (Nat.succ_le_succ hle)
        rw [streamPartialSum_concatStream_eq] at h1
        linarith [div_le_div_of_nonneg_right h1 hlam.le]
      refine ⟨j - (n + 1), ?_⟩
      rw [hij, show ω₂ i₀ = w' from Function.update_self _ _ _, streamArrival_def, ite_eq_left hlam]
      rw [show j + 1 = (n + 1) + (j - (n + 1) + 1) by omega, streamPartialSum_concatStream_add,
        add_div] at hj; dsimp only [s] at hj ⊢; linarith
    · dsimp only [ω₁, ω₂] at hj ⊢; rw [Function.update_of_ne hij] at hj ⊢
      exact (exists_streamArrival_sampShift_inr_iff hlam hω (hno.2 x y)
        (sub_nonneg.mpr hτ.le)).mpr
        ⟨j, by rw [show (ts : ℝ) + (τ - s) = τ by change s + _ = _; ring]; exact hj⟩
  induction k with
  | zero => intro a b r t hsr _ ⟨rfl, hrt, hf⟩; exact ⟨rfl, by linarith, hrf a r t hsr hf⟩
  | succ k ih =>
    intro a b r t hsr hstart h
    rcases h with ⟨rfl, hrt, hf⟩ | ⟨w, m, hrm, hmt, hf, ha, hrest⟩
    · exact Or.inl ⟨rfl, by linarith, hrf a r t hsr hf⟩
    · have hm_gt : s < m := (hsr.trans hrm).lt_of_ne fun hsm ↦ by
        have hij : (Sum.inr (a, w) : ContactStreamIndex V) ≠ i₀ := fun h ↦
          huz ((Prod.mk.inj (Sum.inr.inj h)).1.symm.trans (hstart (le_antisymm (hrm.trans
            hsm.symm.le) hsr)))
        obtain ⟨_, _, j, hj⟩ := (hasActiveArrow_canonicalHarrisEnv_iff G lam ω₁ a w m).mp ha
        dsimp only [ω₁] at hj; rw [Function.update_of_ne hij] at hj
        exact hno.2 a w ⟨j, Prod.ext (hj.trans hsm.symm) rfl⟩
      exact Or.inr ⟨w, m - s, by linarith, by linarith, hrf a r m hsr hf, harr_gt a w m hm_gt ha,
        ih hm_gt.le (fun hm_eq ↦ absurd hm_eq hm_gt.ne') hrest⟩

private def firstEntryEvent {V : Type*} (G H : SimpleGraph V) (lam : ℝ) (A₀ B : Set V)
    (u₁ z₁ u : V) (k n : ℕ) (t : ℝ) : Set (ContactGraphicalSample V) :=
  {ω | let s := streamArrival lam n (ω (.inr (u₁, z₁)))
    0 ≤ s ∧ s ≤ t ∧
    u₁ ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G B) lam A₀ s ∧
    HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k s z₁ t u}

private theorem measurableSet_firstEntryEvent_prod {V : Type*} [Countable V]
    (G H : SimpleGraph V) (lam : ℝ) (A₀ B : Set V) (u₁ z₁ u : V) (k n : ℕ) :
    MeasurableSet {q : ℝ × ContactGraphicalSample V |
      q.2 ∈ firstEntryEvent G H lam A₀ B u₁ z₁ u k n q.1} := by
  let fs (q : ℝ × ContactGraphicalSample V) := streamArrival lam n (q.2 (.inr (u₁, z₁)))
  have hs : Measurable fs :=
    (measurable_streamArrival lam n).comp ((measurable_pi_apply _).comp measurable_snd)
  have hinf : MeasurableSet {q : ℝ × ContactGraphicalSample V |
      u₁ ∈ (canonicalHarrisEnv lam q.2).infectedSet (sinkAvoidingGraph G B) lam A₀ (fs q)} := by
    rw [show {q : ℝ × ContactGraphicalSample V |
          u₁ ∈ (canonicalHarrisEnv lam q.2).infectedSet (sinkAvoidingGraph G B) lam A₀ (fs q)} =
        ⋃ (a : V) (_ : a ∈ A₀), {q : ℝ × ContactGraphicalSample V |
          (canonicalHarrisEnv lam q.2).HasOpenPath (sinkAvoidingGraph G B) lam 0 a (fs q) u₁} from
      by ext; simp [HarrisEnv.mem_infectedSet]]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_hasOpenPath_comp (sinkAvoidingGraph G B) lam a u₁
        measurable_snd measurable_const hs
  rw [show {q : ℝ × ContactGraphicalSample V |
        q.2 ∈ firstEntryEvent G H lam A₀ B u₁ z₁ u k n q.1} =
      ({q | (0 : ℝ) ≤ fs q} ∩ {q | fs q ≤ q.1}) ∩
      ({q | u₁ ∈ (canonicalHarrisEnv lam q.2).infectedSet (sinkAvoidingGraph G B) lam A₀ (fs q)} ∩
        {q | HasOpenPathLe (canonicalHarrisEnv lam q.2) H lam k (fs q) z₁ q.1 u}) from by
    ext q; simp only [firstEntryEvent, fs, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]
  exact ((measurableSet_le measurable_const hs).inter (measurableSet_le hs measurable_fst)).inter
    (hinf.inter (measurableSet_hasOpenPathLe_comp H lam k z₁ u measurable_snd hs measurable_fst))

private theorem tsum_lintegral_first_entry_le {V : Type*} [Countable V] (G H : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) {A₀ B : Set V} (hdisj : Disjoint A₀ B) {u₁ z₁ u : V}
    (huz : u₁ ≠ z₁) (hzB : z₁ ∈ B) (k : ℕ) :
    ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ),
        contactGraphicalMeasure V (firstEntryEvent G H lam A₀ B u₁ z₁ u k n t) ≤
      ENNReal.ofReal lam *
        (∫⁻ s in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
          {ω | u₁ ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G B) lam A₀ s}) *
        (∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
          {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 z₁ t u}) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ_Ω := contactGraphicalMeasure V; let i₀ : ContactStreamIndex V := .inr (u₁, z₁)
  let E₁ (s : ℝ) :=
    {ω | u₁ ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G B) lam A₀ s}
  let E₂ (r : ℝ) := {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) H lam k 0 z₁ r u}
  let I₂ : ℝ≥0∞ := ∫⁻ r in Set.Ioi (0 : ℝ), μ_Ω (E₂ r)
  have hE₁_m (s : ℝ) : MeasurableSet (E₁ s) :=
    measurableSet_mem_infectedSet (sinkAvoidingGraph G B) lam A₀ u₁
      (ft := fun _ ↦ s) measurable_const
  have hE₂_m (r : ℝ) : MeasurableSet (E₂ r) :=
    measurableSet_hasOpenPathLe_comp H lam k z₁ u measurable_id measurable_const measurable_const
  have hm1 := measurable_measure_mem_infectedSet (sinkAvoidingGraph G B) lam A₀ u₁
  have hterm (n : ℕ) :
      ∫⁻ t in Set.Ioi (0 : ℝ), μ_Ω (firstEntryEvent G H lam A₀ B u₁ z₁ u k n t) ≤
        (∫⁻ w, μ_Ω (E₁ (streamArrival lam n w)) ∂poissonStreamMeasure) * I₂ := by
    let μ_pre : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ ↦ expMeasure 1
    let μ_tail : Measure (ℕ → ℝ) := poissonStreamMeasure
    let Φ (q : (Fin (n + 1) → ℝ) × ((ℕ → ℝ) × ContactGraphicalSample V)) :=
      Function.update q.2.2 i₀ (concatStream q.1 q.2.1)
    have hmpΦ : MeasurePreserving Φ (μ_pre.prod (μ_tail.prod μ_Ω)) μ_Ω :=
      ((mp_updateCoord i₀).comp ((mp_concatStream (n + 1)).prod (MeasurePreserving.id _))).comp
        (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm
    let S_ev : Set (ℝ × ContactGraphicalSample V) :=
      {q | q.2 ∈ firstEntryEvent G H lam A₀ B u₁ z₁ u k n q.1}
    have hS_m : MeasurableSet S_ev := measurableSet_firstEntryEvent_prod G H lam A₀ B u₁ z₁ u k n
    have hlhs : ∫⁻ t in Set.Ioi (0 : ℝ), μ_Ω {ω | (t, ω) ∈ S_ev} = ∫⁻ p : Fin (n + 1) → ℝ,
        (∫⁻ t in Set.Ioi (0 : ℝ), (μ_tail.prod μ_Ω) {q | (t, Φ (p, q)) ∈ S_ev}) ∂μ_pre := by
      simp_rw [show ∀ t : ℝ, μ_Ω {ω | (t, ω) ∈ S_ev} =
          ∫⁻ p, (μ_tail.prod μ_Ω) {q | (t, Φ (p, q)) ∈ S_ev} ∂μ_pre from fun t ↦ by
        have hsec : MeasurableSet {ω | (t, ω) ∈ S_ev} :=
          hS_m.preimage (measurable_const.prodMk measurable_id)
        rw [← hmpΦ.measure_preimage hsec.nullMeasurableSet,
          Measure.prod_apply (hmpΦ.measurable hsec)]; rfl]
      exact lintegral_lintegral_swap (measurable_measure_prodMk_left (hS_m.preimage
        ((measurable_fst.comp measurable_fst).prodMk (hmpΦ.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))).aemeasurable
    have hpt (p : Fin (n + 1) → ℝ) :
        (∫⁻ t in Set.Ioi (0 : ℝ), (μ_tail.prod μ_Ω) {q | (t, Φ (p, q)) ∈ S_ev}) ≤
          μ_Ω (E₁ ((∑ j : Fin (n + 1), max (p j) 0) / lam)) * I₂ := by
      let s : ℝ := (∑ j : Fin (n + 1), max (p j) 0) / lam
      have hs : 0 ≤ s := div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hlam.le
      let ts : ℝ≥0 := ⟨s, hs⟩
      have hs_eq (q : (ℕ → ℝ) × ContactGraphicalSample V) :
          streamArrival lam n (Φ (p, q) i₀) = s := by
        simp only [Φ, Function.update_self, streamArrival_def, hlam, ↓reduceIte,
          streamPartialSum_concatStream_eq, s]
      have hinner (t : ℝ) (ht : s < t) :
          (μ_tail.prod μ_Ω) {q | (t, Φ (p, q)) ∈ S_ev} ≤ μ_Ω (E₁ s) * μ_Ω (E₂ (t - s)) := by
        let G_ev : Set ((ℕ → ℝ) × ContactGraphicalSample V) :=
          {q | sampTrunc lam ts q.2 ∈ E₁ s ∧
            Function.update (sampShift lam ts q.2) i₀ q.1 ∈ E₂ (t - s)}
        have hsub : {q | (t, Φ (p, q)) ∈ S_ev} ≤ᵐ[μ_tail.prod μ_Ω] G_ev := by
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_goodSampleSet (V := V)),
            Measure.quasiMeasurePreserving_snd.ae (ae_noMarkAt_sample (V := V) lam hs)]
            with ⟨w', ω⟩ hgood hno ⟨_, _, hinf, hpath⟩
          rw [hs_eq] at hinf hpath; refine ⟨?_, ?_⟩
          · obtain ⟨a, haA, hpa⟩ := HarrisEnv.mem_infectedSet.mp hinf
            exact ⟨a, haA, (hasOpenPath_sampTrunc_iff hlam hgood (t := ts) le_rfl).mpr
              (hasOpenPath_sinkAvoidingGraph_of_agree (S := B) (ω₂ := ω) (fun _ _ ↦ by simp [Φ, i₀])
                (fun x y _ hy ↦ by
                  have hne : (Sum.inr (x, y) : ContactStreamIndex V) ≠ i₀ := fun h ↦
                    hy ((Prod.mk.inj (Sum.inr.inj h)).2 ▸ hzB)
                  simp [Φ, hne]) (Set.disjoint_left.mp hdisj haA) hpa)⟩
          · simpa only [sub_self, E₂, Set.mem_ofPred_eq, ts, i₀, s] using
              hasOpenPathLe_update_concat_to_future (G := H) hlam huz hgood hno le_rfl
                (fun _ ↦ rfl) hpath
        let U_ev : Set ((ℕ → ℝ) × ContactGraphicalSample V) :=
          (fun q : (ℕ → ℝ) × ContactGraphicalSample V ↦ Function.update q.2 i₀ q.1) ⁻¹' E₂ (t - s)
        have hG_m : MeasurableSet G_ev :=
          ((hE₁_m s).preimage ((meas_sampTrunc lam ts).comp measurable_snd)).inter
            ((hE₂_m (t - s)).preimage ((mp_updateCoord i₀).measurable.comp
              (measurable_fst.prodMk ((meas_sampShift lam ts).comp measurable_snd))))
        refine (measure_mono_ae hsub).trans_eq ?_; rw [Measure.prod_apply hG_m]
        have hsec (w' : ℕ → ℝ) :
            μ_Ω (Prod.mk w' ⁻¹' G_ev) = μ_Ω (E₁ s) * μ_Ω (Prod.mk w' ⁻¹' U_ev) := by
          have hmU : MeasurableSet (Prod.mk w' ⁻¹' U_ev) :=
            ((mp_updateCoord i₀).measurable.comp (measurable_const.prodMk measurable_id))
              (hE₂_m (t - s))
          have hae_tr : sampTrunc lam ts ⁻¹' E₁ s =ᵐ[μ_Ω] E₁ s :=
            (ae_mem_goodSampleSet (V := V)).mono fun ω hgood ↦ by
              simp only [Set.mem_preimage, E₁, Set.mem_ofPred_eq, HarrisEnv.mem_infectedSet]
              exact exists_congr fun a ↦ and_congr_right fun _ ↦
                hasOpenPath_sampTrunc_iff hlam hgood (t := ts) le_rfl
          rw [show Prod.mk w' ⁻¹' G_ev = sampTrunc lam ts ⁻¹' E₁ s ∩
              sampShift lam ts ⁻¹' (Prod.mk w' ⁻¹' U_ev) from rfl,
            (indep_sampTrunc_sampShift lam ts).measure_inter_preimage_eq_mul (E₁ s) _ (hE₁_m s) hmU,
            (mp_sampShift lam ts).measure_preimage (s := Prod.mk w' ⁻¹' U_ev) hmU.nullMeasurableSet,
            measure_congr hae_tr]
        simp_rw [hsec]
        rw [lintegral_const_mul _ (measurable_measure_prodMk_left (s := U_ev)
            ((mp_updateCoord i₀).measurable (hE₂_m (t - s)))),
          ← Measure.prod_apply ((mp_updateCoord i₀).measurable (hE₂_m (t - s))),
          (mp_updateCoord i₀).measure_preimage (hE₂_m (t - s)).nullMeasurableSet]
      rw [show Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) s ∪ Set.Ioi s from by
          ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun h ↦ (le_or_gt t s).imp (fun hle ↦ ⟨h, hle⟩) id,
            fun h ↦ h.elim (·.1) (hs.trans_lt ·)⟩,
        lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc 0 s)
          (h2 : _ ∈ Set.Ioi s) ↦ not_lt_of_ge h1.2 h2),
        ← setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr_fun measurableSet_Ioo
          (g := fun _ ↦ 0) fun t ht ↦ by
            rw [show {q | (t, Φ (p, q)) ∈ S_ev} = ∅ from by
              ext q; dsimp only [S_ev, firstEntryEvent, Set.mem_ofPred_eq]; rw [hs_eq]
              exact ⟨fun ⟨_, hst, _⟩ ↦ not_le_of_gt ht.2 hst, False.elim⟩, measure_empty],
        lintegral_zero, zero_add]
      calc ∫⁻ t in Set.Ioi s, (μ_tail.prod μ_Ω) {q | (t, Φ (p, q)) ∈ S_ev}
          ≤ ∫⁻ t in Set.Ioi s, μ_Ω (E₁ s) * μ_Ω (E₂ (t - s)) :=
            setLIntegral_mono' measurableSet_Ioi hinner
        _ = μ_Ω (E₁ s) * ∫⁻ t in Set.Ioi s, μ_Ω (E₂ (t - s)) :=
            lintegral_const_mul _ ((measurable_measure_prodMk_left (measurableSet_hasOpenPathLe_comp
              H lam k z₁ u measurable_snd measurable_const measurable_fst)).comp
              (measurable_id.sub measurable_const))
        _ = μ_Ω (E₁ s) * I₂ := by
            congr 1
            have hadd := MeasureTheory.lintegral_add_left_eq_self (μ := volume)
              (f := Set.indicator (Set.Ioi s) fun t ↦ μ_Ω (E₂ (t - s))) s
            simp_rw [show ∀ r : ℝ, Set.indicator (Set.Ioi s) (fun t ↦ μ_Ω (E₂ (t - s))) (s + r) =
                Set.indicator (Set.Ioi (0 : ℝ)) (fun r ↦ μ_Ω (E₂ r)) r from fun r ↦ by
                  by_cases hr : 0 < r
                  · rw [Set.indicator_of_mem (by linarith : s < s + r), Set.indicator_of_mem hr,
                      add_sub_cancel_left]
                  · rw [Set.indicator_of_notMem (by linarith : ¬ s < s + r),
                      Set.indicator_of_notMem hr], lintegral_indicator measurableSet_Ioi] at hadd
            exact hadd.symm
    have hpre_eq :
        ∫⁻ p : Fin (n + 1) → ℝ, μ_Ω (E₁ ((∑ j : Fin (n + 1), max (p j) 0) / lam)) ∂μ_pre =
          ∫⁻ w, μ_Ω (E₁ (streamArrival lam n w)) ∂poissonStreamMeasure := by
      rw [← (mp_concatStream (n + 1)).lintegral_comp (f := fun w ↦ μ_Ω (E₁ (streamArrival lam n w)))
          (hm1.comp (measurable_streamArrival lam n)),
        lintegral_prod (f := fun a : (Fin (n + 1) → ℝ) × (ℕ → ℝ) ↦
            μ_Ω (E₁ (streamArrival lam n (concatStream a.1 a.2))))
          ((hm1.comp (measurable_streamArrival lam n)).comp
            (measurable_concatStream (n + 1))).aemeasurable]
      exact lintegral_congr fun p ↦ by
        simp only [streamArrival_def, hlam, ↓reduceIte, streamPartialSum_concatStream_eq,
          lintegral_const, measure_univ, mul_one]
    calc ∫⁻ t in Set.Ioi (0 : ℝ), μ_Ω {ω | (t, ω) ∈ S_ev}
        = ∫⁻ p : Fin (n + 1) → ℝ,
            (∫⁻ t in Set.Ioi (0 : ℝ), (μ_tail.prod μ_Ω) {q | (t, Φ (p, q)) ∈ S_ev}) ∂μ_pre := hlhs
      _ ≤ ∫⁻ p : Fin (n + 1) → ℝ,
            μ_Ω (E₁ ((∑ j : Fin (n + 1), max (p j) 0) / lam)) * I₂ ∂μ_pre := lintegral_mono hpt
      _ = (∫⁻ w, μ_Ω (E₁ (streamArrival lam n w)) ∂poissonStreamMeasure) * I₂ := by
          rw [lintegral_mul_const I₂
            (f := fun p : Fin (n + 1) → ℝ ↦ μ_Ω (E₁ ((∑ j : Fin (n + 1), max (p j) 0) / lam)))
            (hm1.comp ((Finset.measurable_sum _ fun j _ ↦
              (measurable_pi_apply j).max measurable_const).div_const lam)), hpre_eq]
  exact (tsum_le_tsum hterm).trans_eq (by
    rw [ENNReal.tsum_mul_right, tsum_lintegral_streamArrival hlam hm1])

private theorem measurable_measure_exists_hasOpenPathLe {V : Type*} [Countable V]
    (G : SimpleGraph V) (rate : ℝ) (A : Set V) (u : V) (k : ℕ) :
    Measurable fun t : ℝ ↦ contactGraphicalMeasure V
      {ω | ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv rate ω) G rate k 0 a t u} := by
  have hms : MeasurableSet {p : ℝ × ContactGraphicalSample V |
      ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv rate p.2) G rate k 0 a p.1 u} := by
    rw [show {p : ℝ × ContactGraphicalSample V |
          ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv rate p.2) G rate k 0 a p.1 u} =
        ⋃ (a : V) (_ : a ∈ A), {p : ℝ × ContactGraphicalSample V |
          HasOpenPathLe (canonicalHarrisEnv rate p.2) G rate k 0 a p.1 u} from by ext; simp]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_hasOpenPathLe_comp G rate k a u measurable_snd measurable_const measurable_fst
  exact measurable_measure_prodMk_left hms

/-! ### Expected site occupation times and expected absorbed sink arrivals -/

@[expose] public section

section TotalOccupation

variable {V : Type*}

/-- Expected total occupation time of `u` starting from initial infected set `A`. -/
def contactSetTotalOccupation (G : SimpleGraph V) (lam : ℝ) (A : Set V) (u : V) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ),
    contactGraphicalMeasure V {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t}

/-- Definitional expansion of `contactSetTotalOccupation`. -/
theorem contactSetTotalOccupation_def (G : SimpleGraph V) (lam : ℝ) (A : Set V) (u : V) :
    contactSetTotalOccupation G lam A u = ∫⁻ t in Set.Ioi (0 : ℝ),
      contactGraphicalMeasure V {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t} := rfl

/-- Expected total occupation time of `u` starting from singleton `{x}`. -/
def contactTotalOccupation (G : SimpleGraph V) (lam : ℝ) (x u : V) : ℝ≥0∞ :=
  contactSetTotalOccupation G lam {x} u

/-- Definitional expansion of `contactTotalOccupation`. -/
theorem contactTotalOccupation_def (G : SimpleGraph V) (lam : ℝ) (x u : V) :
    contactTotalOccupation G lam x u = contactSetTotalOccupation G lam {x} u := rfl

@[simp, grind =] theorem contactSetTotalOccupation_empty (G : SimpleGraph V) (lam : ℝ) (u : V) :
    contactSetTotalOccupation G lam ∅ u = 0 := by
  simp [contactSetTotalOccupation_def]

/-- If no vertex of `A` reaches `u` in `G`, then `contactSetTotalOccupation G lam A u = 0`. -/
theorem contactSetTotalOccupation_eq_zero_of_not_reachable (G : SimpleGraph V) (lam : ℝ)
    {A : Set V} {u : V} (h : ∀ a ∈ A, ¬ G.Reachable a u) :
    contactSetTotalOccupation G lam A u = 0 := by
  rw [contactSetTotalOccupation_def, setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
    fun _ _ ↦ by
      rw [show {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A _} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          HarrisEnv.mem_infectedSet, not_exists, not_and]
        exact fun a ha hp ↦ h a ha (hasOpenPath_reachable hp), measure_empty], lintegral_zero]

/-- If `u` is not reachable from `x` in `G`, then `contactTotalOccupation G lam x u = 0`. -/
theorem contactTotalOccupation_eq_zero_of_not_reachable (G : SimpleGraph V) (lam : ℝ) {x u : V}
    (h : ¬ G.Reachable x u) : contactTotalOccupation G lam x u = 0 :=
  contactSetTotalOccupation_eq_zero_of_not_reachable G lam fun _ ha ↦
    (Set.mem_singleton_iff.mp ha) ▸ h

/-- Countable subadditivity of `contactSetTotalOccupation` over the initial set `A`. -/
theorem contactSetTotalOccupation_le_tsum [Countable V] (G : SimpleGraph V) (lam : ℝ) (A : Set V)
    (u : V) :
    contactSetTotalOccupation G lam A u ≤
      ∑' a : V, by classical exact if a ∈ A then contactTotalOccupation G lam a u else 0 := by
  classical
  calc contactSetTotalOccupation G lam A u
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ∑' a : V, if a ∈ A then
          contactGraphicalMeasure V {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {a} t}
          else 0 := setLIntegral_mono' measurableSet_Ioi fun t _ ↦
        (measure_mono (show {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t} ⊆
            ⋃ a : V, if a ∈ A then
              {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {a} t} else ∅ from
            fun ω ⟨a, ha, hp⟩ ↦ Set.mem_iUnion.mpr ⟨a, by
              simp only [ha, ↓reduceIte, Set.mem_ofPred_eq, HarrisEnv.mem_infectedSet]
              exact ⟨a, rfl, hp⟩⟩)).trans
          ((measure_iUnion_le _).trans (tsum_le_tsum fun a ↦ by split_ifs <;> simp))
    _ = ∑' a : V, ∫⁻ t in Set.Ioi (0 : ℝ), (if a ∈ A then
          contactGraphicalMeasure V {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam {a} t}
          else 0) := lintegral_tsum fun a ↦ by
        by_cases ha : a ∈ A
        · simpa [ha] using (measurable_measure_mem_infectedSet G lam {a} u).aemeasurable
        · simp [ha]
    _ = _ := tsum_congr fun a ↦ by
        by_cases ha : a ∈ A <;> simp [ha, contactTotalOccupation_def, contactSetTotalOccupation_def]

/-- Expected total infection attempts received at `v` when infection is absorbed on sink set `S`,
starting from initial infected set `A`. -/
def contactSetExpectedAbsorbed (G : SimpleGraph V) (lam : ℝ) (A S : Set V) (v : V) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (max lam 0) *
    ∑' u : V, if G.Adj u v then contactSetTotalOccupation (sinkAvoidingGraph G S) lam A u else 0

/-- Definitional expansion of `contactSetExpectedAbsorbed`. -/
theorem contactSetExpectedAbsorbed_def (G : SimpleGraph V) (lam : ℝ) (A S : Set V) (v : V)
    [DecidablePred fun u ↦ G.Adj u v] :
    contactSetExpectedAbsorbed G lam A S v = ENNReal.ofReal (max lam 0) *
      ∑' u : V, if G.Adj u v then contactSetTotalOccupation (sinkAvoidingGraph G S) lam A u
        else 0 := by
  classical
  simp only [contactSetExpectedAbsorbed]; congr 1; exact tsum_congr fun _ ↦ by split_ifs <;> rfl

/-- Expected total infection attempts received at `v` when infection is absorbed on `S`, starting
from singleton `{x}`. -/
def contactExpectedAbsorbed (G : SimpleGraph V) (lam : ℝ) (x : V) (S : Set V) (v : V) : ℝ≥0∞ :=
  contactSetExpectedAbsorbed G lam {x} S v

/-- Definitional expansion of `contactExpectedAbsorbed`. -/
theorem contactExpectedAbsorbed_def (G : SimpleGraph V) (lam : ℝ) (x : V) (S : Set V) (v : V) :
    contactExpectedAbsorbed G lam x S v = contactSetExpectedAbsorbed G lam {x} S v := rfl

@[simp, grind =] theorem contactSetExpectedAbsorbed_empty (G : SimpleGraph V) (lam : ℝ)
    (S : Set V) (v : V) : contactSetExpectedAbsorbed G lam ∅ S v = 0 := by
  classical simp [contactSetExpectedAbsorbed_def]

/-- Expected absorbed arrivals vanish for nonpositive transmission rates `lam ≤ 0`. -/
theorem contactSetExpectedAbsorbed_of_nonpos (G : SimpleGraph V) {lam : ℝ} (hlam : lam ≤ 0)
    (A S : Set V) (v : V) : contactSetExpectedAbsorbed G lam A S v = 0 := by
  classical simp [contactSetExpectedAbsorbed_def, max_eq_right hlam]

/-- Singleton expected absorbed arrivals vanish for nonpositive transmission rates `lam ≤ 0`. -/
theorem contactExpectedAbsorbed_of_nonpos (G : SimpleGraph V) {lam : ℝ} (hlam : lam ≤ 0)
    (x : V) (S : Set V) (v : V) : contactExpectedAbsorbed G lam x S v = 0 :=
  contactSetExpectedAbsorbed_of_nonpos G hlam {x} S v

/-- Expected absorbed arrivals vanish when no neighbor of `v` is reachable from `A` in `G ⊖ S`. -/
theorem contactSetExpectedAbsorbed_eq_zero_of_not_reachable (G : SimpleGraph V) (lam : ℝ)
    {A S : Set V} {v : V}
    (h : ∀ a ∈ A, ∀ u, G.Adj u v → ¬ (sinkAvoidingGraph G S).Reachable a u) :
    contactSetExpectedAbsorbed G lam A S v = 0 := by
  classical
  rw [contactSetExpectedAbsorbed_def, tsum_eq_zero_iff.mpr fun u ↦ by
    split_ifs with huv
    · exact contactSetTotalOccupation_eq_zero_of_not_reachable _ _ fun a ha ↦ h a ha u huv
    · rfl, mul_zero]

end TotalOccupation

/-! ### Finite-subgraph exhaustion, Green-occupation bridge, and rate monotonicity -/

section FiniteSubgraphBridge

private theorem contactGraphicalMeasure_mem_infectedSet_eq_contactSemigroup {W : Type*} [Fintype W]
    (H : SimpleGraph W) (lam : ℝ) (A : Finset W) (u : W) {t : ℝ} (ht : 0 ≤ t) :
    contactGraphicalMeasure W {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (A : Set W) t} =
      ENNReal.ofReal (contactSemigroup H lam t ({η : Finset W | u ∈ η}.indicator 1) A) := by
  classical
  let E := {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (A : Set W) t}
  have hE := measurableSet_mem_infectedSet H lam (A : Set W) u (ft := fun _ ↦ t) measurable_const
  have hint := integral_canonicalHarrisEnv_eq_contactSemigroup H lam
    ({η : Finset W | u ∈ η}.indicator 1) A ht
  rw [show (∫ ω, ({η : Finset W | u ∈ η}.indicator (1 : Finset W → ℝ))
      (Finset.univ.filter fun v ↦ @decide (v ∈ (canonicalHarrisEnv lam ω).infectedSet H lam
        (A : Set W) t) (Classical.propDecidable _)) ∂(contactGraphicalMeasure W)) =
      (contactGraphicalMeasure W).real E from by
    rw [show (fun ω ↦ ({η : Finset W | u ∈ η}.indicator (1 : Finset W → ℝ))
          (Finset.univ.filter fun v ↦ @decide (v ∈ (canonicalHarrisEnv lam ω).infectedSet H lam
            (A : Set W) t) (Classical.propDecidable _))) =
        Set.indicator E (fun _ ↦ (1 : ℝ)) from funext fun ω ↦ by
          by_cases h : ω ∈ E
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by simpa [E] using h : _),
              Pi.one_apply]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by simpa [E] using h : _)],
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]] at hint
  rw [← hint, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- On a finite graph `H`, `contactSetTotalOccupation` equals `greenPotential` of the site indicator
under `contactJumpRate H lam`. -/
theorem contactSetTotalOccupation_eq_greenPotential_of_fintype {W : Type*} [Fintype W]
    (H : SimpleGraph W) (lam : ℝ) (A : Finset W) (u : W) :
    contactSetTotalOccupation H lam (A : Set W) u =
      greenPotential (contactJumpRate H lam) ({η : Finset W | u ∈ η}.indicator 1) A := by
  let q := contactJumpRate H lam; let f : Finset W → ℝ := {η : Finset W | u ∈ η}.indicator 1
  let g (t : ℝ) :=
    contactGraphicalMeasure W {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet H lam (A : Set W) t}
  have hsup (t : ℝ) : Set.indicator (Set.Ioi (0 : ℝ)) g t =
      ⨆ T : ℕ, Set.indicator (Set.Ioc (0 : ℝ) (T : ℝ)) g t := by
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht]
      obtain ⟨T, hT⟩ := exists_nat_ge t
      exact le_antisymm (le_iSup_of_le T (by rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, hT⟩)]))
        (iSup_le fun _ ↦ Set.indicator_le_self _ _ t)
    · rw [Set.indicator_of_notMem ht]
      exact (le_antisymm (iSup_le fun T ↦ by
        rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc 0 (T : ℝ) ↦ ht h.1)]) zero_le).symm
  rw [contactSetTotalOccupation_def, ← lintegral_indicator measurableSet_Ioi]
  change ∫⁻ t, Set.indicator (Set.Ioi (0 : ℝ)) g t = _; simp_rw [hsup]
  rw [lintegral_iSup (fun T ↦ (measurable_measure_mem_infectedSet H lam (A : Set W) u).indicator
        measurableSet_Ioc)
      (fun _ _ h t ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr h)) (fun _ ↦ zero_le) t), greenPotential_def]
  refine iSup_congr fun T ↦ ?_
  rw [lintegral_indicator measurableSet_Ioc,
    setLIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ ENNReal.ofReal (jumpSemigroup q t f A))
      fun t ht ↦ contactGraphicalMeasure_mem_infectedSet_eq_contactSemigroup H lam A u ht.1.le,
    ← ofReal_integral_eq_lintegral_ofReal (continuous_jumpSemigroup_eval q f A).integrableOn_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦
        jumpSemigroup_nonneg (hasNonnegOffDiag_contactJumpRate H lam) ht.1.le
          (fun η ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) η) A)),
    ← intervalIntegral.integral_of_le (Nat.cast_nonneg T), greenOccupation_def]

/-- Finite-subgraph exhaustion for `contactSetTotalOccupation` on any countable graph `G`. -/
theorem contactSetTotalOccupation_eq_iSup_finset {V : Type*} [Countable V] (G : SimpleGraph V)
    (lam : ℝ) (A : Set V) (u : V) :
    contactSetTotalOccupation G lam A u =
      ⨆ (F : Finset V) (hu : u ∈ F),
        contactSetTotalOccupation (G.induce (F : Set V)) lam
          ((Subtype.val : ↥(F : Set V) → V) ⁻¹' A) ⟨u, hu⟩ := by
  classical
  let E_fin (F : Finset V) (hu : u ∈ F) (t : ℝ) : Set (ContactGraphicalSample V) :=
    comapGraphicalSample (Subtype.val : ↥(F : Set V) → V) ⁻¹'
      {ω' | (⟨u, hu⟩ : ↥(F : Set V)) ∈ (canonicalHarrisEnv lam ω').infectedSet
        (G.induce (F : Set V)) lam ((Subtype.val : ↥(F : Set V) → V) ⁻¹' A) t}
  have hE_prob (F : Finset V) (hu : u ∈ F) (t : ℝ) :
      contactGraphicalMeasure V (E_fin F hu t) =
        contactGraphicalMeasure ↥(F : Set V)
          {ω' | (⟨u, hu⟩ : ↥(F : Set V)) ∈ (canonicalHarrisEnv lam ω').infectedSet
            (G.induce (F : Set V)) lam ((Subtype.val : ↥(F : Set V) → V) ⁻¹' A) t} :=
    (measurePreserving_comapGraphicalSample (Subtype.val_injective (p := (· ∈ (F : Set V)))))
      |>.measure_preimage (measurableSet_mem_infectedSet (G.induce (F : Set V)) lam _ ⟨u, hu⟩
        (ft := fun _ ↦ t) measurable_const).nullMeasurableSet
  have hE_sub (F : Finset V) (hu : u ∈ F) (t : ℝ) :
      E_fin F hu t ⊆ {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t} := by
    rintro ω ⟨⟨a, _⟩, haA, hp⟩; rw [canonicalHarrisEnv_comapGraphicalSample] at hp
    exact ⟨a, haA, hp.map_hom (SimpleGraph.Hom.comap Subtype.val G)⟩
  have hE_mono {F₁ F₂ : Finset V} (hF : F₁ ⊆ F₂) (hu₁ : u ∈ F₁) (t : ℝ) :
      E_fin F₁ hu₁ t ⊆ E_fin F₂ (hF hu₁) t := by
    rintro ω ⟨⟨a, ha₁⟩, haA, hp⟩
    simp only [E_fin, Set.mem_preimage, Set.mem_ofPred_eq, HarrisEnv.mem_infectedSet] at hp ⊢
    rw [canonicalHarrisEnv_comapGraphicalSample] at hp ⊢
    let ι := (G.induceHomOfLE (Finset.coe_subset.mpr hF)).toHom
    exact ⟨⟨a, hF ha₁⟩, haA, (show (((canonicalHarrisEnv lam ω).comap Subtype.val).comap ι)
      |>.HasOpenPath (G.induce (F₁ : Set V)) lam 0 ⟨a, ha₁⟩ t ⟨u, hu₁⟩ from hp).map_hom ι⟩
  refine le_antisymm ?_ (iSup₂_le fun F hu ↦ setLIntegral_mono' measurableSet_Ioi fun t _ ↦ by
    rw [← hE_prob F hu t]; exact measure_mono (hE_sub F hu t))
  have : Nonempty V := ⟨u⟩; obtain ⟨enum, henum⟩ := exists_surjective_nat V
  let F (n : ℕ) : Finset V := {u} ∪ (Finset.range n).image enum
  have hF_mono : Monotone F := fun _ _ hmn ↦
    Finset.union_subset_union_right (Finset.image_subset_image (Finset.range_mono hmn))
  have huF (n : ℕ) : u ∈ F n := Finset.mem_union_left _ (Finset.mem_singleton_self u)
  have hEq (t : ℝ) : {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t} =
      ⋃ n : ℕ, E_fin (F n) (huF n) t := by
    refine Set.Subset.antisymm (fun ω ⟨a, haA, hp⟩ ↦ ?_)
      (Set.iUnion_subset fun n ↦ hE_sub (F n) (huF n) t)
    obtain ⟨F₀, ha₀, hu₀, hp₀⟩ := HarrisEnv.hasOpenPath_iff_exists_finset_induce.mp hp
    have hex : ∀ x ∈ F₀, ∃ k : ℕ, x ∈ F k := fun x _ ↦ let ⟨k, hk⟩ := henum x
      ⟨k + 1, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk⟩)⟩
    choose idx hidx using hex
    exact Set.mem_iUnion.mpr ⟨F₀.attach.sup fun x ↦ idx x.1 x.2, hE_mono (fun x hx ↦ hF_mono
      (Finset.le_sup (f := fun z : ↥F₀ ↦ idx z.1 z.2) (Finset.mem_attach F₀ ⟨x, hx⟩))
      (hidx x hx)) hu₀ t ⟨⟨a, ha₀⟩, haA, by rwa [canonicalHarrisEnv_comapGraphicalSample]⟩⟩
  rw [contactSetTotalOccupation_def]
  simp_rw [show ∀ t : ℝ,
      contactGraphicalMeasure V {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t} =
        ⨆ n : ℕ, contactGraphicalMeasure V (E_fin (F n) (huF n) t) from fun t ↦ by
      rw [hEq t, Monotone.measure_iUnion fun _ _ hmn ↦ hE_mono (hF_mono hmn) _ t]]
  rw [lintegral_iSup (fun n ↦ by
        simp_rw [hE_prob]
        exact measurable_measure_mem_infectedSet (G.induce (F n : Set V)) lam _ ⟨u, huF n⟩)
      (fun _ _ hmn t ↦ measure_mono (hE_mono (hF_mono hmn) _ t))]
  exact iSup_le fun n ↦ le_iSup₂_of_le (F n) (huF n) (by simp_rw [hE_prob]; exact le_rfl)

/-- Finite-subgraph exhaustion for singleton `contactTotalOccupation` on any countable graph `G`. -/
theorem contactTotalOccupation_eq_iSup_finset {V : Type*} [Countable V] (G : SimpleGraph V)
    (lam : ℝ) (x u : V) :
    contactTotalOccupation G lam x u =
      ⨆ (F : Finset V) (hx : x ∈ F) (hu : u ∈ F),
        contactTotalOccupation (G.induce (F : Set V)) lam ⟨x, hx⟩ ⟨u, hu⟩ := by
  classical
  rw [contactTotalOccupation_def, contactSetTotalOccupation_eq_iSup_finset]
  refine le_antisymm (iSup₂_le fun F hu ↦ ?_) (iSup_le fun F ↦ iSup_le fun hx ↦ iSup_le fun hu ↦
    le_iSup₂_of_le F hu (by rw [contactTotalOccupation_def,
      show (Subtype.val : ↥(F : Set V) → V) ⁻¹' {x} = {⟨x, hx⟩} from by ext ⟨_, _⟩; simp]))
  by_cases hx : x ∈ F
  · exact le_iSup_of_le F (le_iSup_of_le hx (le_iSup_of_le hu (by rw [contactTotalOccupation_def,
      show (Subtype.val : ↥(F : Set V) → V) ⁻¹' {x} = {⟨x, hx⟩} from by ext ⟨_, _⟩; simp])))
  · rw [show (Subtype.val : ↥(F : Set V) → V) ⁻¹' {x} = ∅ from by
      ext ⟨z, hz⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun h ↦ hx (h ▸ hz), contactSetTotalOccupation_empty]; exact zero_le

/-- Finite-subgraph Green-occupation upper-bound bridge for a finite initial set `A : Finset V`. -/
theorem contactSetTotalOccupation_le_of_finset_greenOccupation {V : Type*} [Countable V]
    (G : SimpleGraph V) (lam : ℝ) (A : Finset V) (u : V) (C : ℝ)
    (hbound : ∀ (F : Finset V) [Fintype ↥(F : Set V)], A ⊆ F → ∀ (hu : u ∈ F) (T : ℝ), 0 ≤ T →
      greenOccupation (contactJumpRate (G.induce (F : Set V)) lam) T
        ({η : Finset ↥(F : Set V) | ⟨u, hu⟩ ∈ η}.indicator 1)
        (restrictFinset (S := (F : Set V)) A) ≤ C) :
    contactSetTotalOccupation G lam (A : Set V) u ≤ ENNReal.ofReal C := by
  classical
  rw [contactSetTotalOccupation_eq_iSup_finset]; refine iSup₂_le fun F₀ hu₀ ↦ ?_
  let F := F₀ ∪ A; let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
  let ι := (G.induceHomOfLE (Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := F₀) (s₂ := A))))
    |>.toHom
  have hstep : contactSetTotalOccupation (G.induce (F₀ : Set V)) lam
      ((Subtype.val : ↥(F₀ : Set V) → V) ⁻¹' (A : Set V)) ⟨u, hu₀⟩ ≤
      contactSetTotalOccupation (G.induce (F : Set V)) lam
        ((restrictFinset (S := (F : Set V)) A : Finset ↥(F : Set V)) : Set ↥(F : Set V))
        ⟨u, Finset.subset_union_left hu₀⟩ := setLIntegral_mono' measurableSet_Ioi fun t _ ↦ by
    have hinj : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ↥(F : Set V) → V) h)
    rw [← (measurePreserving_comapGraphicalSample hinj).measure_preimage
      (measurableSet_mem_infectedSet (G.induce (F₀ : Set V)) lam _ ⟨u, hu₀⟩
        (ft := fun _ ↦ t) measurable_const).nullMeasurableSet]
    refine measure_mono fun ω ⟨a, haA, hp⟩ ↦ ?_
    rw [canonicalHarrisEnv_comapGraphicalSample] at hp
    exact ⟨ι a, (mem_restrictFinset (S := (F : Set V))).mpr haA, hp.map_hom ι⟩
  refine hstep.trans ?_
  rw [contactSetTotalOccupation_eq_greenPotential_of_fintype, greenPotential_def]
  exact iSup_le fun T ↦ ENNReal.ofReal_le_ofReal
    (hbound F Finset.subset_union_right (Finset.subset_union_left hu₀) (T : ℝ) (Nat.cast_nonneg T))

/-- Finite-subgraph Green-occupation upper-bound bridge for a singleton initial vertex `x`. -/
theorem contactTotalOccupation_le_of_finset_greenOccupation {V : Type*} [Countable V]
    (G : SimpleGraph V) (lam : ℝ) (x u : V) (C : ℝ)
    (hbound : ∀ (F : Finset V) [Fintype ↥(F : Set V)] (hx : x ∈ F) (hu : u ∈ F) (T : ℝ), 0 ≤ T →
      greenOccupation (contactJumpRate (G.induce (F : Set V)) lam) T
        ({η : Finset ↥(F : Set V) | ⟨u, hu⟩ ∈ η}.indicator 1) {⟨x, hx⟩} ≤ C) :
    contactTotalOccupation G lam x u ≤ ENNReal.ofReal C := by
  classical
  rw [contactTotalOccupation_def, ← Finset.coe_singleton x]
  refine contactSetTotalOccupation_le_of_finset_greenOccupation G lam {x} u C
    fun F _ hsub hu T hT ↦ ?_
  have hx : x ∈ F := hsub (Finset.mem_singleton_self x)
  rw [show restrictFinset (S := (F : Set V)) ({x} : Finset V) = {⟨x, hx⟩} from by
    ext ⟨_, _⟩; rw [mem_restrictFinset]; simp]
  exact hbound F hx hu T hT

/-- Joint monotonicity of `contactSetTotalOccupation` in `G`, `lam`, and `A`. -/
theorem contactSetTotalOccupation_mono {V : Type*} [Countable V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {A₁ A₂ : Set V} (hA : A₁ ⊆ A₂) (u : V) :
    contactSetTotalOccupation G₁ lam₁ A₁ u ≤ contactSetTotalOccupation G₂ lam₂ A₂ u := by
  classical
  have h1 : contactSetTotalOccupation G₁ lam₁ A₁ u ≤ contactSetTotalOccupation G₂ lam₁ A₂ u :=
    setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
      measure_mono fun _ hω ↦ HarrisEnv.infectedSet_mono hG le_rfl hA hω
  refine h1.trans ?_
  rw [contactSetTotalOccupation_eq_iSup_finset G₂ lam₁ A₂ u,
    contactSetTotalOccupation_eq_iSup_finset G₂ lam₂ A₂ u]
  refine iSup₂_le fun F hu ↦ le_iSup₂_of_le F hu ?_
  let _ : Fintype ↥(F : Set V) := F.fintypeCoeSort
  let AF : Finset ↥(F : Set V) := Finset.univ.filter fun z : ↥(F : Set V) ↦ z.1 ∈ A₂
  rw [show (Subtype.val : ↥(F : Set V) → V) ⁻¹' A₂ = (AF : Set ↥(F : Set V)) from by ext; simp [AF],
    contactSetTotalOccupation_eq_greenPotential_of_fintype,
    contactSetTotalOccupation_eq_greenPotential_of_fintype, greenPotential_def, greenPotential_def]
  refine iSup_mono fun T ↦ ENNReal.ofReal_le_ofReal (by
    rw [greenOccupation_def, greenOccupation_def]
    refine intervalIntegral.integral_mono_on (Nat.cast_nonneg T)
      ((continuous_jumpSemigroup_eval _ _ _).intervalIntegrable 0 _)
      ((continuous_jumpSemigroup_eval _ _ _).intervalIntegrable 0 _) fun s hs ↦ ?_
    have hf : Monotone ({η : Finset ↥(F : Set V) | ⟨u, hu⟩ ∈ η}.indicator (1 : Finset _ → ℝ)) :=
      fun η₁ η₂ hη ↦ by
        by_cases hm : ⟨u, hu⟩ ∈ η₁
        · rw [Set.indicator_of_mem (s := {η : Finset ↥(F : Set V) | ⟨u, hu⟩ ∈ η}) hm,
            Set.indicator_of_mem (s := {η : Finset ↥(F : Set V) | ⟨u, hu⟩ ∈ η}) (hη hm)]
          exact le_rfl
        · rw [Set.indicator_of_notMem (s := {η : Finset ↥(F : Set V) | ⟨u, hu⟩ ∈ η}) hm]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) η₂
    exact contactSemigroup_le_of_le hf le_rfl hlam hs.1 AF)

/-- Joint monotonicity of `contactTotalOccupation` in graph `G` and rate `lam`. -/
theorem contactTotalOccupation_mono {V : Type*} [Countable V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (x u : V) :
    contactTotalOccupation G₁ lam₁ x u ≤ contactTotalOccupation G₂ lam₂ x u :=
  contactSetTotalOccupation_mono hG hlam Set.Subset.rfl u

/-- Joint monotonicity of `contactSetExpectedAbsorbed` in `G`, `lam`, `A`, and antitonicity in
`S`. -/
theorem contactSetExpectedAbsorbed_mono {V : Type*} [Countable V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {A₁ A₂ S₁ S₂ : Set V}
    (hA : A₁ ⊆ A₂) (hS : S₂ ⊆ S₁) (v : V) :
    contactSetExpectedAbsorbed G₁ lam₁ A₁ S₁ v ≤ contactSetExpectedAbsorbed G₂ lam₂ A₂ S₂ v := by
  classical
  simp only [contactSetExpectedAbsorbed_def]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (max_le_max_right 0 hlam)) (tsum_le_tsum fun u ↦ ?_)
  by_cases h1 : G₁.Adj u v
  · rw [ite_eq_left h1, ite_eq_left (hG h1)]
    exact contactSetTotalOccupation_mono
      ((sinkAvoidingGraph_anti G₁ hS).trans (show sinkAvoidingGraph G₁ S₂ ≤ sinkAvoidingGraph G₂ S₂
        from fun _ _ h ↦ ⟨hG h.1, h.2⟩)) hlam hA u
  · rw [ite_eq_right h1]; exact zero_le

/-- Joint monotonicity of `contactExpectedAbsorbed` in `G`, `lam`, and antitonicity in `S`. -/
theorem contactExpectedAbsorbed_mono {V : Type*} [Countable V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {S₁ S₂ : Set V} (hS : S₂ ⊆ S₁)
    (x v : V) :
    contactExpectedAbsorbed G₁ lam₁ x S₁ v ≤ contactExpectedAbsorbed G₂ lam₂ x S₂ v :=
  contactSetExpectedAbsorbed_mono hG hlam Set.Subset.rfl hS v

end FiniteSubgraphBridge

/-! ### Markov hitting-probability bound and cut-vertex factorization -/

section MarkovHittingAndCut

variable {V : Type*}

/-- First-entry renewal bound for the time-integrated bounded-step occupation probability
when decomposing paths at their first entry into `B`. -/
theorem lintegral_exists_hasOpenPathLe_first_entry [Countable V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) {A₀ S B : Set V} (hdisj : Disjoint A₀ (S ∪ B)) (u : V) (k : ℕ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
        {ω | ∃ a ∈ A₀, HasOpenPathLe (canonicalHarrisEnv lam ω) (sinkAvoidingGraph G S)
          lam (k + 1) 0 a t u} ≤
      contactSetTotalOccupation (sinkAvoidingGraph G (S ∪ B)) lam A₀ u +
      ∑' z₁ : V, by
        classical
        exact if z₁ ∈ B ∧ z₁ ∉ S then contactSetExpectedAbsorbed G lam A₀ (S ∪ B) z₁ *
          ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
            {ω | HasOpenPathLe (canonicalHarrisEnv lam ω) (sinkAvoidingGraph G S) lam k 0 z₁ t u}
        else 0 := by
  classical
  let H := sinkAvoidingGraph G S; let μ := contactGraphicalMeasure V
  let F (q : V × V × ℕ) (t : ℝ) := firstEntryEvent G H lam A₀ (S ∪ B) q.2.1 q.1 u k q.2.2 t
  let P (q : V × V × ℕ) : Prop := q.1 ∈ B ∧ q.1 ∉ S ∧ G.Adj q.2.1 q.1
  have hcov (t : ℝ) :
      {ω | ∃ a ∈ A₀, HasOpenPathLe (canonicalHarrisEnv lam ω) H lam (k + 1) 0 a t u} ⊆
        {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G (S ∪ B)) lam A₀ t} ∪
        ⋃ q : V × V × ℕ, if P q then F q t else ∅ := by
    rintro ω ⟨a, haA, hp⟩
    have haB : a ∉ B := fun h ↦ Set.disjoint_left.mp hdisj haA (Or.inr h)
    rcases hasOpenPathLe_first_entry (B := B) haB hp with hstay |
        ⟨k', u₁, z₁, m, hk', _, hz₁, h0m, hmt, hp₁, ha₁, hp₂⟩
    · rw [sinkAvoidingGraph_sinkAvoidingGraph] at hstay; exact Or.inl ⟨a, haA, hstay⟩
    · rw [sinkAvoidingGraph_sinkAvoidingGraph] at hp₁
      obtain ⟨hadj, _, n, hn⟩ := (hasActiveArrow_canonicalHarrisEnv_iff H lam ω u₁ z₁ m).mp ha₁
      refine Or.inr (Set.mem_iUnion.mpr ⟨(z₁, u₁, n), ?_⟩)
      rw [ite_eq_left ⟨hz₁, hadj.2.2, hadj.1⟩]
      change 0 ≤ streamArrival lam n (ω (.inr (u₁, z₁))) ∧ _
      rw [hn]; exact ⟨h0m, hmt, ⟨a, haA, hp₁⟩, hasOpenPathLe_mono_step (Nat.le_of_lt_succ hk') hp₂⟩
  calc ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {ω | ∃ a ∈ A₀, HasOpenPathLe (canonicalHarrisEnv lam ω) H lam (k + 1) 0 a t u}
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          (μ {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G (S ∪ B)) lam A₀ t}
          + ∑' q : V × V × ℕ, if P q then μ (F q t) else 0) :=
        setLIntegral_mono' measurableSet_Ioi fun t _ ↦ (measure_mono (hcov t)).trans
          ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_iUnion_le _).trans
            (tsum_le_tsum fun q ↦ by by_cases h : P q <;> simp [h]))))
    _ = contactSetTotalOccupation (sinkAvoidingGraph G (S ∪ B)) lam A₀ u +
        ∑' q : V × V × ℕ, if P q then ∫⁻ t in Set.Ioi (0 : ℝ), μ (F q t) else 0 := by
        rw [lintegral_add_left (measurable_measure_mem_infectedSet _ _ _ _),
          lintegral_tsum fun q ↦ by
            by_cases h : P q
            · simp only [ite_eq_left h]
              exact (measurable_measure_prodMk_left (measurableSet_firstEntryEvent_prod G H lam A₀
                (S ∪ B) q.2.1 q.1 u k q.2.2)).aemeasurable
            · simp [h]]
        congr 1; exact tsum_congr fun q ↦ by by_cases h : P q <;> simp [h]
    _ = contactSetTotalOccupation (sinkAvoidingGraph G (S ∪ B)) lam A₀ u +
        ∑' z₁ : V, if z₁ ∈ B ∧ z₁ ∉ S then ∑' u₁ : V, if G.Adj u₁ z₁ then
          ∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), μ (F (z₁, u₁, n) t) else 0 else 0 := by
        congr 1; rw [tsum_prod']
        refine tsum_congr fun z₁ ↦ ?_
        rw [tsum_prod']
        by_cases hz : z₁ ∈ B ∧ z₁ ∉ S
        · rw [ite_eq_left hz]; refine tsum_congr fun u₁ ↦ ?_
          by_cases h1 : G.Adj u₁ z₁
          · rw [ite_eq_left h1]; exact tsum_congr fun n ↦ by rw [ite_eq_left ⟨hz.1, hz.2, h1⟩]
          · rw [ite_eq_right h1]
            exact tsum_eq_zero_iff.mpr fun n ↦ by rw [ite_eq_right fun h ↦ h1 h.2.2]
        · rw [ite_eq_right hz]
          exact tsum_eq_zero_iff.mpr fun u₁ ↦ tsum_eq_zero_iff.mpr fun n ↦
            by rw [ite_eq_right fun h ↦ hz ⟨h.1, h.2.1⟩]
    _ ≤ _ := add_le_add le_rfl (tsum_le_tsum fun z₁ ↦ by
        by_cases hz : z₁ ∈ B ∧ z₁ ∉ S
        · rw [ite_eq_left hz, ite_eq_left hz, contactSetExpectedAbsorbed_def, max_eq_left hlam.le,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          refine tsum_le_tsum fun u₁ ↦ ?_
          by_cases h1 : G.Adj u₁ z₁
          · rw [ite_eq_left h1, ite_eq_left h1]
            exact tsum_lintegral_first_entry_le G H hlam hdisj h1.ne (Or.inr hz.1) k
          · rw [ite_eq_right h1, ite_eq_right h1, mul_zero, zero_mul]
        · rw [ite_eq_right hz, ite_eq_right hz])

/-- Graphical hitting event from initial infected set `A`: `v` is infected at some `t ≥ 0`. -/
def setHittingEvent (G : SimpleGraph V) (lam : ℝ) (A : Set V) (v : V) :
    Set (ContactGraphicalSample V) :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ v ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t}

/-- Definitional expansion of `setHittingEvent`. -/
theorem setHittingEvent_def (G : SimpleGraph V) (lam : ℝ) (A : Set V) (v : V) :
    setHittingEvent G lam A v =
      {ω | ∃ t : ℝ, 0 ≤ t ∧ v ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t} := rfl

@[simp, grind =] theorem mem_setHittingEvent_iff {G : SimpleGraph V} {lam : ℝ} {A : Set V} {v : V}
    {ω : ContactGraphicalSample V} :
    ω ∈ setHittingEvent G lam A v ↔
      ∃ t : ℝ, 0 ≤ t ∧ v ∈ (canonicalHarrisEnv lam ω).infectedSet G lam A t := Iff.rfl

@[simp, grind =] theorem setHittingEvent_singleton (G : SimpleGraph V) (lam : ℝ) (u v : V) :
    setHittingEvent G lam {u} v = hittingEvent G lam u v := rfl

/-- Measurability of `setHittingEvent` on any countable vertex type `V`. -/
theorem measurableSet_setHittingEvent [Countable V] (G : SimpleGraph V) (lam : ℝ) (A : Set V)
    (v : V) : MeasurableSet (setHittingEvent G lam A v) := by
  rw [show setHittingEvent G lam A v = ⋃ (u : V) (_ : u ∈ A), hittingEvent G lam u v from by
    ext ω; simp only [mem_setHittingEvent_iff, Set.mem_iUnion, mem_hittingEvent_iff,
      HarrisEnv.mem_infectedSet]
    exact ⟨fun ⟨t, ht, u, hu, hp⟩ ↦ ⟨u, hu, t, ht, u, rfl, hp⟩,
      fun ⟨u, hu, t, ht, _, h, hp⟩ ↦ ⟨t, ht, u, hu, (Set.mem_singleton_iff.mp h) ▸ hp⟩⟩]
  exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_hittingEvent G lam u v

/-- **Markov hitting-probability domination** (set initial condition): if `v ∉ A`, the hitting
probability from `A` to `v` is at most `contactSetExpectedAbsorbed G lam A {v} v`. -/
theorem contactGraphicalMeasure_setHittingEvent_le [Countable V] (G : SimpleGraph V) (lam : ℝ)
    {A : Set V} {v : V} (hv : v ∉ A) :
    contactGraphicalMeasure V (setHittingEvent G lam A v) ≤
      contactSetExpectedAbsorbed G lam A {v} v := by
  classical
  by_cases hlam : 0 < lam
  · have hsub : setHittingEvent G lam A v ⊆ ⋃ u : V, if G.Adj u v then
        ⋃ n : ℕ, {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G {v}) lam A
          (streamArrival lam n (ω (.inr (u, v))))} else ∅ := by
      rintro ω ⟨t, _, a, haA, hp⟩
      have hav : a ∉ ({v} : Set V) := fun h ↦ hv ((Set.mem_singleton_iff.mp h) ▸ haA)
      obtain ⟨k, hk⟩ := (hasOpenPath_iff_exists_le _ _ _ _ _ _ _).mp hp
      rcases hasOpenPathLe_first_entry (B := {v}) hav hk with hstay |
          ⟨_, u₁, z₁, m, _, _, hz₁, _, _, hp₁, ha₁, _⟩
      · obtain ⟨wlk⟩ := hasOpenPath_reachable hstay
        cases hrev : wlk.reverse with
        | nil => exact (hav rfl).elim
        | cons hadj _ => exact (hadj.2.1 (Set.mem_singleton v)).elim
      · have hz₁v : z₁ = v := Set.mem_singleton_iff.mp hz₁; rw [hz₁v] at ha₁
        obtain ⟨hadj, _, n, hn⟩ := (hasActiveArrow_canonicalHarrisEnv_iff G lam ω u₁ v m).mp ha₁
        exact Set.mem_iUnion.mpr ⟨u₁, by
          rw [ite_eq_left hadj]; exact Set.mem_iUnion.mpr ⟨n, ⟨a, haA, hn.symm ▸ hp₁⟩⟩⟩
    have hterm (u : V) :
        ∑' n : ℕ, contactGraphicalMeasure V
            {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G {v}) lam A
              (streamArrival lam n (ω (.inr (u, v))))} =
          ENNReal.ofReal lam * contactSetTotalOccupation (sinkAvoidingGraph G {v}) lam A u := by
      let i₀ : ContactStreamIndex V := .inr (u, v)
      have heq (n : ℕ) :
          contactGraphicalMeasure V
              {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G {v}) lam A
                (streamArrival lam n (ω (.inr (u, v))))} =
            ∫⁻ w, contactGraphicalMeasure V
              {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G {v}) lam A
                (streamArrival lam n w)} ∂poissonStreamMeasure := by
        have hE : MeasurableSet {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet
            (sinkAvoidingGraph G {v}) lam A (streamArrival lam n (ω i₀))} :=
          measurableSet_mem_infectedSet (sinkAvoidingGraph G {v}) lam A u
            ((measurable_streamArrival lam n).comp (measurable_pi_apply i₀))
        rw [← (mp_updateCoord i₀).measure_preimage hE.nullMeasurableSet,
          Measure.prod_apply ((mp_updateCoord i₀).measurable hE)]
        refine lintegral_congr fun w ↦ congrArg (contactGraphicalMeasure V) (Set.ext fun ω ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.update_self,
          HarrisEnv.mem_infectedSet]
        refine exists_congr fun a ↦ and_congr_right fun haA ↦ ?_
        have ha_ne : a ∉ ({v} : Set V) := fun h ↦ hv ((Set.mem_singleton_iff.mp h) ▸ haA)
        have hagree : ∀ (x y : V), x ∉ ({v} : Set V) → y ∉ ({v} : Set V) →
            Function.update ω i₀ w (.inr (x, y)) = ω (.inr (x, y)) := fun x y _ hy ↦
          Function.update_of_ne
            (fun (h : (Sum.inr (x, y) : ContactStreamIndex V) = i₀) ↦
              hy ((Prod.mk.inj (Sum.inr.inj h)).2 ▸ Set.mem_singleton v)) _ _
        exact ⟨hasOpenPath_sinkAvoidingGraph_of_agree (fun _ _ ↦ by simp [i₀]) hagree ha_ne,
          hasOpenPath_sinkAvoidingGraph_of_agree (fun _ _ ↦ by simp [i₀])
            (fun x y hx hy ↦ (hagree x y hx hy).symm) ha_ne⟩
      simp_rw [heq]
      exact tsum_lintegral_streamArrival hlam
        (measurable_measure_mem_infectedSet (sinkAvoidingGraph G {v}) lam A u)
    calc contactGraphicalMeasure V (setHittingEvent G lam A v)
        ≤ ∑' u : V, if G.Adj u v then
            ENNReal.ofReal lam * contactSetTotalOccupation (sinkAvoidingGraph G {v}) lam A u
          else 0 := (measure_mono hsub).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun u ↦ by
            by_cases huv : G.Adj u v
            · rw [ite_eq_left huv, ite_eq_left huv, ← hterm u]; exact measure_iUnion_le _
            · rw [ite_eq_right huv, ite_eq_right huv, measure_empty]))
      _ = contactSetExpectedAbsorbed G lam A {v} v := by
            rw [contactSetExpectedAbsorbed_def, max_eq_left hlam.le, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun u ↦ by by_cases h : G.Adj u v <;> simp [h]
  · push Not at hlam
    rw [show setHittingEvent G lam A v = ∅ from by
      ext ω; simp only [mem_setHittingEvent_iff, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and, HarrisEnv.mem_infectedSet]
      rintro t _ a haA hp; obtain ⟨rfl, _, _⟩ := (HarrisEnv.hasOpenPath_iff_of_nonpos hlam).mp hp
      exact hv haA, measure_empty]; exact zero_le

/-- **Markov hitting-probability domination** (singleton initial condition): for `u ≠ v`,
`contactGraphicalMeasure V (hittingEvent G lam u v) ≤ contactExpectedAbsorbed G lam u {v} v`. -/
theorem contactGraphicalMeasure_hittingEvent_le [Countable V] (G : SimpleGraph V) (lam : ℝ)
    {u v : V} (huv : u ≠ v) :
    contactGraphicalMeasure V (hittingEvent G lam u v) ≤ contactExpectedAbsorbed G lam u {v} v :=
  contactGraphicalMeasure_setHittingEvent_le G lam (Set.mem_singleton_iff.not.mpr huv.symm)

/-- **Cut-vertex factorization for set initial conditions**: if `w ∉ A` (`w ≠ v`) separates `A`
from `v` in `G`, then expected absorbed arrivals at `v` factor through `w`. -/
theorem contactSetExpectedAbsorbed_le_mul_of_cut [Countable V] (G : SimpleGraph V) (lam : ℝ)
    {A : Set V} {w v : V} (hwA : w ∉ A) (hwv : w ≠ v)
    (hcut : ∀ a ∈ A, ¬ (sinkAvoidingGraph G {w}).Reachable a v) :
    contactSetExpectedAbsorbed G lam A {v} v ≤
      contactSetExpectedAbsorbed G lam A {w} w * contactExpectedAbsorbed G lam w {v} v := by
  classical
  by_cases hlam : 0 < lam
  · have hvA : v ∉ A := fun hv ↦ hcut v hv (SimpleGraph.Reachable.refl v)
    have hdisj : Disjoint A ({v} ∪ {w} : Set V) := Set.disjoint_left.mpr fun a ha hmem ↦
      hmem.elim (fun h ↦ hvA (Set.mem_singleton_iff.mp h ▸ ha))
        (fun h ↦ hwA (Set.mem_singleton_iff.mp h ▸ ha))
    have hocc (u : V) (huv : G.Adj u v) :
        contactSetTotalOccupation (sinkAvoidingGraph G {v}) lam A u ≤
          contactSetExpectedAbsorbed G lam A {w} w *
            contactTotalOccupation (sinkAvoidingGraph G {v}) lam w u := by
      have hzero : contactSetTotalOccupation (sinkAvoidingGraph G ({v} ∪ {w})) lam A u = 0 :=
        contactSetTotalOccupation_eq_zero_of_not_reachable _ _ fun a haA hreach ↦ by
          by_cases huw : u = w
          · obtain ⟨wlk⟩ := huw ▸ hreach
            cases hrev : wlk.reverse with
            | nil => exact hwA haA
            | cons hadj _ => exact hadj.2.1 (Or.inr rfl)
          · exact hcut a haA ((hreach.mono (sinkAvoidingGraph_anti G Set.subset_union_right)).trans
              (show (sinkAvoidingGraph G {w}).Adj u v from ⟨huv, huw, hwv.symm⟩).reachable)
      rw [contactSetTotalOccupation_def]
      simp_rw [show ∀ t : ℝ, contactGraphicalMeasure V
          {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G {v}) lam A t} =
          ⨆ k : ℕ, contactGraphicalMeasure V
            {ω | ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv lam ω) (sinkAvoidingGraph G {v})
              lam k 0 a t u} from fun t ↦ by
        rw [show {ω | u ∈ (canonicalHarrisEnv lam ω).infectedSet (sinkAvoidingGraph G {v})
              lam A t} = ⋃ k : ℕ, {ω | ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv lam ω)
                (sinkAvoidingGraph G {v}) lam k 0 a t u} from by
              ext ω; simp only [Set.mem_ofPred_eq, HarrisEnv.mem_infectedSet,
                hasOpenPath_iff_exists_le, Set.mem_iUnion]
              exact ⟨fun ⟨a, ha, k, hp⟩ ↦ ⟨k, a, ha, hp⟩, fun ⟨k, a, ha, hp⟩ ↦ ⟨a, ha, k, hp⟩⟩,
          Monotone.measure_iUnion (s := fun k : ℕ ↦ {ω | ∃ a ∈ A, HasOpenPathLe
            (canonicalHarrisEnv lam ω) (sinkAvoidingGraph G {v}) lam k 0 a t u})
            fun _ _ hk _ ⟨a, ha, hp⟩ ↦ ⟨a, ha, hasOpenPathLe_mono_step hk hp⟩]]
      rw [lintegral_iSup (measurable_measure_exists_hasOpenPathLe _ _ _ _)
        (fun _ _ hk _ ↦ measure_mono fun _ ⟨a, ha, hp⟩ ↦ ⟨a, ha, hasOpenPathLe_mono_step hk hp⟩)]
      refine iSup_le fun k ↦ ?_
      have hsucc : ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
            {ω | ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv lam ω) (sinkAvoidingGraph G {v})
              lam k 0 a t u} ≤
          ∫⁻ t in Set.Ioi (0 : ℝ), contactGraphicalMeasure V
            {ω | ∃ a ∈ A, HasOpenPathLe (canonicalHarrisEnv lam ω) (sinkAvoidingGraph G {v})
              lam (k + 1) 0 a t u} := setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
        measure_mono fun _ ⟨a, ha, hp⟩ ↦ ⟨a, ha, hasOpenPathLe_succ hp⟩
      refine hsucc.trans ((lintegral_exists_hasOpenPathLe_first_entry G hlam hdisj u k).trans ?_)
      rw [hzero, zero_add, tsum_eq_single w fun z hz ↦ by simp [hz],
        ite_eq_left ⟨Set.mem_singleton w, hwv⟩]
      exact mul_le_mul' (contactSetExpectedAbsorbed_mono le_rfl le_rfl Set.Subset.rfl
          Set.subset_union_right w) (setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
        measure_mono fun _ hp ↦ ⟨w, rfl, (hasOpenPath_iff_exists_le _ _ _ _ _ _ _).mpr ⟨k, hp⟩⟩)
    calc contactSetExpectedAbsorbed G lam A {v} v
        ≤ ENNReal.ofReal (max lam 0) * ∑' u : V, if G.Adj u v then
            contactSetExpectedAbsorbed G lam A {w} w *
              contactTotalOccupation (sinkAvoidingGraph G {v}) lam w u else 0 := by
          rw [contactSetExpectedAbsorbed_def]
          exact mul_le_mul' le_rfl (tsum_le_tsum fun u ↦ by
            split_ifs with huv
            · exact hocc u huv
            · exact le_rfl)
      _ = contactSetExpectedAbsorbed G lam A {w} w * contactExpectedAbsorbed G lam w {v} v := by
          rw [contactExpectedAbsorbed_def, contactSetExpectedAbsorbed_def G lam {w} {v} v,
            ← mul_assoc, mul_comm (contactSetExpectedAbsorbed G lam A {w} w), mul_assoc]
          congr 1; rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun u ↦ by split_ifs <;> simp [contactTotalOccupation_def]
  · rw [contactSetExpectedAbsorbed_of_nonpos G (not_lt.mp hlam)]; exact zero_le

end MarkovHittingAndCut

end

end ProbabilityTheory
