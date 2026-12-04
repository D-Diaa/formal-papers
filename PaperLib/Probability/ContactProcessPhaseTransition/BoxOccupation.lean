module

public import PaperLib.Probability.ContactProcessPhaseTransition.BoxGeometry

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Finite-Box Subgraph, Piecewise Constancy, and Dyadic Occupation Time

This module provides the finite-box subgraph `boxSubgraph d L`, its equivalence with the induced
finite graph on `intLInfBall 0 L`, almost-sure piecewise constancy of `t ↦ u ∈ ξ_t` on `[a, b]`,
and the measurable dyadic occupation time `boxOccInterval` together with its exact representation
as a sum of sorted disjoint interval lengths and its additivity across time slices.
-/

open Combinatorics.Grid Finset Filter MeasureTheory Measure SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

@[expose] public section

noncomputable section

section BoxOccupation

/-- The subgraph of `intLatticeGraph d` retaining only edges with both endpoints in
`intLInfBall 0 L`. Living on the full vertex type `Fin d → ℤ` allows direct use of
`measurableSet_mem_infectedSet` with stopping times depending on exterior streams. -/
def boxSubgraph (d L : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj u v := u ∈ intLInfBall (0 : Fin d → ℤ) L ∧ v ∈ intLInfBall (0 : Fin d → ℤ) L ∧
    (intLatticeGraph d).Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (intLatticeGraph d).loopless.irrefl _ h.2.2⟩

/-- Adjacency characterization for `boxSubgraph`. -/
@[simp] theorem boxSubgraph_adj {d L : ℕ} {u v : Fin d → ℤ} :
    (boxSubgraph d L).Adj u v ↔
      u ∈ intLInfBall (0 : Fin d → ℤ) L ∧ v ∈ intLInfBall (0 : Fin d → ℤ) L ∧
        (intLatticeGraph d).Adj u v := Iff.rfl

/-- `boxSubgraph d L` is a subgraph of `intLatticeGraph d`. -/
theorem boxSubgraph_le_intLatticeGraph (d L : ℕ) : boxSubgraph d L ≤ intLatticeGraph d :=
  fun _ _ h ↦ h.2.2

/-- Monotonicity of `boxSubgraph` in the radius `L`. -/
theorem boxSubgraph_mono {d L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : boxSubgraph d L₁ ≤ boxSubgraph d L₂ :=
  fun _ _ ⟨hu, hv, hadj⟩ ↦
    ⟨mem_intLInfBall.mpr ((mem_intLInfBall.mp hu).trans h),
      mem_intLInfBall.mpr ((mem_intLInfBall.mp hv).trans h), hadj⟩

/-- Any open path in `boxSubgraph d L` starting inside `intLInfBall 0 L` ends inside
`intLInfBall 0 L`. -/
theorem hasOpenPath_boxSubgraph_mem_ball {d L : ℕ} {rate s₁ s₂ : ℝ}
    {u v : Fin d → ℤ} {ω : ContactGraphicalSample (Fin d → ℤ)}
    (hu : u ∈ intLInfBall (0 : Fin d → ℤ) L)
    (hp : (canonicalHarrisEnv rate ω).HasOpenPath (boxSubgraph d L) rate s₁ u s₂ v) :
    v ∈ intLInfBall (0 : Fin d → ℤ) L := by
  induction hp with
  | residence => exact hu
  | arrowStep _ _ _ ha _ ih => exact ih ha.1.2.1

/-- Open paths in `boxSubgraph d L` between vertices in `intLInfBall 0 L` depend only on the
streams in `ballStreams 0 L`. -/
theorem hasOpenPath_boxSubgraph_congr_ballStreams {d L : ℕ} {rate s₁ s₂ : ℝ}
    {u v : Fin d → ℤ} {ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ)}
    (hagree : ∀ idx ∈ ballStreams (0 : Fin d → ℤ) L, ω₁ idx = ω₂ idx)
    (hu : u ∈ intLInfBall (0 : Fin d → ℤ) L) :
    (canonicalHarrisEnv rate ω₁).HasOpenPath (boxSubgraph d L) rate s₁ u s₂ v ↔
      (canonicalHarrisEnv rate ω₂).HasOpenPath (boxSubgraph d L) rate s₁ u s₂ v := by
  have hfwd : ∀ (ωa ωb : ContactGraphicalSample (Fin d → ℤ)),
      (∀ idx ∈ ballStreams (0 : Fin d → ℤ) L, ωa idx = ωb idx) →
      ∀ ⦃t₁ t₂ : ℝ⦄ ⦃x y : Fin d → ℤ⦄, x ∈ intLInfBall (0 : Fin d → ℤ) L →
        (canonicalHarrisEnv rate ωa).HasOpenPath (boxSubgraph d L) rate t₁ x t₂ y →
        (canonicalHarrisEnv rate ωb).HasOpenPath (boxSubgraph d L) rate t₁ x t₂ y := by
    intro ωa ωb hab t₁ t₂ x y hx hp
    induction hp with
    | @residence t₁ t₂ x hle hf =>
      exact .residence hle ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
        (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ (by
          simpa only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def,
            hab (.inl x) (mem_ballStreams.mpr hx)] using hmem))
    | @arrowStep t₁ m t₂ x w y hsm hmt hf ha _ ih =>
      have hw : w ∈ intLInfBall (0 : Fin d → ℤ) L := ha.1.2.1
      refine .arrowStep hsm hmt
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦
          (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hf τ hτ (by
            simpa only [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def,
              hab (.inl x) (mem_ballStreams.mpr hx)] using hmem))
        ?_ (ih hw)
      simpa only [hasActiveArrow_canonicalHarrisEnv_iff,
        hab (.inr (x, w)) (mem_ballStreams.mpr ⟨hx, hw⟩)] using ha
  exact ⟨hfwd ω₁ ω₂ hagree hu, hfwd ω₂ ω₁ (fun i hi ↦ (hagree i hi).symm) hu⟩

/-- Open paths in `boxSubgraph d L` between vertices in `intLInfBall 0 L` coincide with open paths
in the induced finite graph `(intLatticeGraph d).induce (intLInfBall 0 L)`. -/
theorem hasOpenPath_boxSubgraph_iff_induce {d L : ℕ} {rate s₁ s₂ : ℝ}
    {u v : Fin d → ℤ} {ω : ContactGraphicalSample (Fin d → ℤ)}
    (hu : u ∈ intLInfBall (0 : Fin d → ℤ) L) (hv : v ∈ intLInfBall (0 : Fin d → ℤ) L) :
    (canonicalHarrisEnv rate ω).HasOpenPath (boxSubgraph d L) rate s₁ u s₂ v ↔
      (canonicalHarrisEnv rate (comapGraphicalSample
          (Subtype.val : ↥(intLInfBall (0 : Fin d → ℤ) L : Set _) → _) ω)).HasOpenPath
        ((intLatticeGraph d).induce (intLInfBall (0 : Fin d → ℤ) L : Set _)) rate
        s₁ ⟨u, hu⟩ s₂ ⟨v, hv⟩ := by
  let B := intLInfBall (0 : Fin d → ℤ) L
  let envB := canonicalHarrisEnv rate (comapGraphicalSample (Subtype.val : ↥(B : Set _) → _) ω)
  let env := canonicalHarrisEnv rate ω
  let GB := (intLatticeGraph d).induce (B : Set _)
  have hrec (x : ↥(B : Set _)) (τ : ℝ) : τ ∈ envB.recoveries x ↔ τ ∈ env.recoveries x.1 := by
    simp [envB, env, mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def,
      comapGraphicalSample_inl]
  have hrf (x : ↥(B : Set _)) (a b : ℝ) : envB.IsRecoveryFree x a b ↔ env.IsRecoveryFree x.1 a b :=
    by simp only [HarrisEnv.isRecoveryFree_iff, hrec]
  have harr (x y : ↥(B : Set _)) (τ : ℝ) :
      envB.HasActiveArrow GB rate x y τ ↔ env.HasActiveArrow (boxSubgraph d L) rate x.1 y.1 τ := by
    have hx : x.1 ∈ intLInfBall (0 : Fin d → ℤ) L := x.2
    have hy : y.1 ∈ intLInfBall (0 : Fin d → ℤ) L := y.2
    simp only [envB, env, GB, hasActiveArrow_canonicalHarrisEnv_iff, SimpleGraph.induce_adj,
      boxSubgraph_adj, hx, hy, true_and, comapGraphicalSample_inr]
  constructor
  · intro hp
    suffices h : ∀ ⦃t₁ t₂ : ℝ⦄ ⦃x y : Fin d → ℤ⦄,
        env.HasOpenPath (boxSubgraph d L) rate t₁ x t₂ y →
        ∀ (hx : x ∈ B) (hy : y ∈ B), envB.HasOpenPath GB rate t₁ ⟨x, hx⟩ t₂ ⟨y, hy⟩ from
      h hp hu hv
    intro t₁ t₂ x y hp
    induction hp with
    | residence hle hf =>
      intro hx _; exact .residence hle ((hrf ⟨_, hx⟩ _ _).mpr hf)
    | @arrowStep t₁ m t₂ x w y hsm hmt hf ha _ ih =>
      intro hx hy
      have hw : w ∈ B := ha.1.2.1
      exact .arrowStep hsm hmt ((hrf ⟨x, hx⟩ _ _).mpr hf)
        ((harr ⟨x, hx⟩ ⟨w, hw⟩ m).mpr ha) (ih hw hy)
  · intro hp
    suffices h : ∀ ⦃t₁ t₂ : ℝ⦄ ⦃x y : ↥(B : Set _)⦄,
        envB.HasOpenPath GB rate t₁ x t₂ y →
        env.HasOpenPath (boxSubgraph d L) rate t₁ x.1 t₂ y.1 from h hp
    intro t₁ t₂ x y hp
    induction hp with
    | residence hle hf => exact .residence hle ((hrf _ _ _).mp hf)
    | arrowStep hsm hmt hf ha _ ih =>
      exact .arrowStep hsm hmt ((hrf _ _ _).mp hf) ((harr _ _ _).mp ha) ih

/-- Finite set of vertices infected at time `t` inside `boxSubgraph d L` starting from
`intLInfBall 0 n`. -/
noncomputable def boxInfected {d : ℕ} (n L : ℕ) (rate t : ℝ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  (intLInfBall (0 : Fin d → ℤ) L).filter fun v ↦
    @decide (v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
      (intLInfBall (0 : Fin d → ℤ) n : Set _) t) (Classical.propDecidable _)

/-- Membership characterization for `boxInfected` when `n ≤ L`. -/
theorem mem_boxInfected {d : ℕ} {n L : ℕ} (hnL : n ≤ L) (rate t : ℝ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) (v : Fin d → ℤ) :
    v ∈ boxInfected n L rate t ω ↔
      v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
        (intLInfBall (0 : Fin d → ℤ) n : Set _) t := by
  simp only [boxInfected, Finset.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hv
  obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
  exact hasOpenPath_boxSubgraph_mem_ball
    (mem_intLInfBall.mpr ((mem_intLInfBall.mp (Finset.mem_coe.mp hu)).trans hnL)) hp

/-- `boxInfected` is a subset of `intLInfBall 0 L`. -/
theorem boxInfected_subset_ball {d : ℕ} (n L : ℕ) (rate t : ℝ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) :
    boxInfected n L rate t ω ⊆ intLInfBall (0 : Fin d → ℤ) L :=
  Finset.filter_subset _ _

/-- `boxInfected` depends only on the streams in `ballStreams 0 L`. -/
theorem boxInfected_congr_ballStreams {d : ℕ} {n L : ℕ} (hnL : n ≤ L) (rate t : ℝ)
    {ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ)}
    (hagree : ∀ idx ∈ ballStreams (0 : Fin d → ℤ) L, ω₁ idx = ω₂ idx) :
    boxInfected n L rate t ω₁ = boxInfected n L rate t ω₂ := by
  ext v
  rw [mem_boxInfected hnL, mem_boxInfected hnL, HarrisEnv.mem_infectedSet,
    HarrisEnv.mem_infectedSet]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  have huL : u ∈ intLInfBall (0 : Fin d → ℤ) L :=
    mem_intLInfBall.mpr ((mem_intLInfBall.mp (Finset.mem_coe.mp hu)).trans hnL)
  exact hasOpenPath_boxSubgraph_congr_ballStreams hagree huL

/-- Measurability of `{ω | (boxInfected n L rate t ω).card < K}`. -/
theorem measurableSet_card_boxInfected_lt {d : ℕ} {n L : ℕ} (hnL : n ≤ L) (rate t : ℝ) (K : ℕ) :
    MeasurableSet {ω : ContactGraphicalSample (Fin d → ℤ) |
      (boxInfected n L rate t ω).card < K} := by
  classical
  let B := intLInfBall (0 : Fin d → ℤ) L
  have heq : {ω : ContactGraphicalSample (Fin d → ℤ) | (boxInfected n L rate t ω).card < K} =
      ⋃ S ∈ B.powerset.filter (fun S ↦ S.card < K),
        (⋂ v ∈ S, {ω | v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) t}) ∩
        (⋂ v ∈ B \ S, {ω | v ∉ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) t}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff, exists_prop]
    constructor
    · intro hlt
      refine ⟨boxInfected n L rate t ω, ⟨boxInfected_subset_ball n L rate t ω, hlt⟩,
        fun v hv ↦ (mem_boxInfected hnL rate t ω v).mp hv,
        fun v ⟨_, hnv⟩ hmem ↦ hnv ((mem_boxInfected hnL rate t ω v).mpr hmem)⟩
    · rintro ⟨S, ⟨hSB, hSK⟩, h1, h2⟩
      have hS_eq : boxInfected n L rate t ω = S := by
        ext v
        rw [mem_boxInfected hnL]
        exact ⟨fun hv ↦ by_contra fun hnv ↦
            h2 v ⟨boxInfected_subset_ball n L rate t ω ((mem_boxInfected hnL rate t ω v).mpr hv),
              hnv⟩ hv,
          h1 v⟩
      rwa [hS_eq]
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun S _ ↦ ?_
  exact (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      measurableSet_mem_infectedSet (boxSubgraph d L) rate _ v measurable_const).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun v _ ↦
      (measurableSet_mem_infectedSet (boxSubgraph d L) rate _ v measurable_const).compl)

/-- A realization has finite box arrivals on `[0, T]` if every recovery and arrow stream in
`ballStreams 0 L` eventually exceeds `T`. -/
def HasFiniteBoxArrivals (d L : ℕ) (rate T : ℝ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) : Prop :=
  (∀ v ∈ intLInfBall (0 : Fin d → ℤ) L, ∃ N : ℕ, ∀ k ≥ N, T < recoveryArrival v k ω) ∧
  (∀ u ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v ∈ intLInfBall (0 : Fin d → ℤ) L,
    ∃ N : ℕ, ∀ k ≥ N, T < streamArrival rate k (ω (.inr (u, v))))

/-- Almost surely under `poissonStreamMeasure`, `streamPartialSum (k + 1)` diverges to `+∞`. -/
theorem ae_streamPartialSum_unbounded :
    ∀ᵐ w ∂poissonStreamMeasure, ∀ M : ℝ, ∃ N : ℕ, ∀ k ≥ N, M < streamPartialSum (k + 1) w := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hind : iIndepFun streamGapNNReal poissonStreamMeasure := by
    rw [poissonStreamMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)
  have hlaw (k : ℕ) : HasLaw (fun w ↦ (streamGapNNReal k w : ℝ)) (expMeasure (1 : ℝ≥0))
      poissonStreamMeasure :=
    (hasLaw_poissonStreamMeasure_eval k).congr <|
      (ae_pos_of_hasLaw_expMeasure (hasLaw_poissonStreamMeasure_eval k)).mono fun w hw ↦
        Real.coe_toNNReal (w k) hw.le
  have hnonexp := ae_tendsto_arrival_atTop_of_expMeasure hind hlaw
  have hsum_eq (n : ℕ) (w : ℕ → ℝ) :
      (arrival streamGapNNReal n w : ℝ) = streamPartialSum n w := by
    induction n with
    | zero => simp [arrival_def, streamPartialSum_zero]
    | succ k ih =>
      rw [arrival_def, NNReal.coe_sum, Finset.sum_range_succ, ← NNReal.coe_sum, ← arrival_def,
        ih, streamPartialSum_succ]
      exact congrArg (streamPartialSum k w + ·) (Real.coe_toNNReal' (w k))
  filter_upwards [hnonexp] with w hw M
  have hlim : Tendsto (fun n ↦ streamPartialSum n w) atTop atTop := by
    have hcoe : Tendsto (fun n ↦ (arrival streamGapNNReal n w : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr hw
    simpa only [hsum_eq] using hcoe
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop M)
  exact ⟨N, fun k hk ↦ hN (k + 1) (by omega)⟩

/-- Almost surely under `contactGraphicalMeasure (Fin d → ℤ)`, every box has finitely many
arrivals in `[0, T]`. -/
theorem ae_hasFiniteBoxArrivals {d : ℕ} (L : ℕ) {rate : ℝ} (hr : 0 < rate) (T : ℝ) :
    ∀ᵐ ω ∂(contactGraphicalMeasure (Fin d → ℤ)), HasFiniteBoxArrivals d L rate T ω := by
  have hcoord (idx : ContactStreamIndex (Fin d → ℤ)) :
      ∀ᵐ ω ∂(contactGraphicalMeasure (Fin d → ℤ)),
        ∀ M : ℝ, ∃ N : ℕ, ∀ k ≥ N, M < streamPartialSum (k + 1) (ω idx) := by
    have hmp : MeasurePreserving (fun ω : ContactGraphicalSample (Fin d → ℤ) ↦ ω idx)
        (contactGraphicalMeasure (Fin d → ℤ)) poissonStreamMeasure := by
      rw [contactGraphicalMeasure_def]
      exact measurePreserving_eval_infinitePi (fun _ ↦ poissonStreamMeasure) idx
    exact hmp.quasiMeasurePreserving.ae ae_streamPartialSum_unbounded
  have hall : ∀ᵐ ω ∂(contactGraphicalMeasure (Fin d → ℤ)),
      ∀ idx ∈ ballStreams (0 : Fin d → ℤ) L,
        ∀ M : ℝ, ∃ N : ℕ, ∀ k ≥ N, M < streamPartialSum (k + 1) (ω idx) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun idx _ ↦ hcoord idx
  filter_upwards [hall] with ω hω
  refine ⟨fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hω (.inl v) (mem_ballStreams.mpr hv) T
    exact ⟨N, fun k hk ↦ by
      simpa only [recoveryArrival_def, streamArrival_def, one_pos, ↓reduceIte, div_one] using
        hN k hk⟩
  · obtain ⟨N, hN⟩ := hω (.inr (u, v)) (mem_ballStreams.mpr ⟨hu, hv⟩) (rate * T)
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [streamArrival_def, hr, ↓reduceIte, lt_div_iff₀ hr]
    rw [mul_comm]
    exact hN k hk

/-- If an open interval `(c, e)` in `[0, ∞)` contains no recovery or active arrow of
`boxSubgraph d L`, then the infected set of `boxSubgraph d L` is constant on `(c, e)`. -/
theorem mem_infectedSet_boxSubgraph_const_on_Ioo {d L : ℕ} {rate c e : ℝ} (hc : 0 ≤ c)
    {A : Set (Fin d → ℤ)} {ω : ContactGraphicalSample (Fin d → ℤ)}
    (hA : A ⊆ intLInfBall (0 : Fin d → ℤ) L)
    (hno_rec : ∀ v ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ τ ∈ Set.Ioo c e,
      τ ∉ (canonicalHarrisEnv rate ω).recoveries v)
    (hno_arr : ∀ u ∈ intLInfBall (0 : Fin d → ℤ) L, ∀ v ∈ intLInfBall (0 : Fin d → ℤ) L,
      ∀ τ ∈ Set.Ioo c e, ¬ (canonicalHarrisEnv rate ω).HasActiveArrow (boxSubgraph d L) rate u v τ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ioo c e) (ht₂ : t₂ ∈ Set.Ioo c e) (v : Fin d → ℤ) :
    v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate A t₁ ↔
      v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate A t₂ := by
  have hle_imp : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Ioo c e → s₂ ∈ Set.Ioo c e → s₁ ≤ s₂ →
      (v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate A s₁ ↔
        v ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate A s₂) := by
    intro s₁ s₂ hs₁ hs₂ hle
    constructor
    · intro hv
      obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
      have hvB := hasOpenPath_boxSubgraph_mem_ball (hA hu) hp
      refine (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, hp.trans (.residence hle ?_)⟩
      exact (HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦
        hno_rec v hvB τ ⟨hs₁.1.trans_le hτ.1, hτ.2.trans_lt hs₂.2⟩
    · intro hv
      obtain ⟨u, hu, hp⟩ := (HarrisEnv.mem_infectedSet ..).mp hv
      suffices hcut : ∀ ⦃r₁ r₂ : ℝ⦄ ⦃x y : Fin d → ℤ⦄,
          (canonicalHarrisEnv rate ω).HasOpenPath (boxSubgraph d L) rate r₁ x r₂ y →
          x ∈ intLInfBall (0 : Fin d → ℤ) L → r₁ ≤ s₁ → s₁ ≤ r₂ → r₂ < e →
          (canonicalHarrisEnv rate ω).HasOpenPath (boxSubgraph d L) rate r₁ x s₁ y from
        (HarrisEnv.mem_infectedSet ..).mpr ⟨u, hu, hcut hp (hA hu) (hc.trans hs₁.1.le) hle hs₂.2⟩
      intro r₁ r₂ x y hp
      induction hp with
      | @residence r₁ r₂ x h12 hf =>
        intro _ hr1 hs1r2 _
        exact .residence hr1 ((HarrisEnv.isRecoveryFree_iff ..).mpr fun τ hτ ↦
          (HarrisEnv.isRecoveryFree_iff ..).mp hf τ ⟨hτ.1, hτ.2.trans hs1r2⟩)
      | @arrowStep r₁ m r₂ x w y hsm hmt hf ha hrest ih =>
        intro hx hr1 hs1r2 hr2e
        have hw : w ∈ intLInfBall (0 : Fin d → ℤ) L := ha.1.2.1
        by_cases hms : m ≤ s₁
        · exact .arrowStep hsm hms hf ha (ih hw hms hs1r2 hr2e)
        · push Not at hms
          exfalso
          exact hno_arr x hx w hw m ⟨hs₁.1.trans hms, hmt.trans_lt hr2e⟩ ha
  rcases le_total t₁ t₂ with h12 | h21
  · exact hle_imp ht₁ ht₂ h12
  · exact (hle_imp ht₂ ht₁ h21).symm

/-- Dyadic Riemann sum approximation to the occupation time of `u` inside `boxSubgraph d L` on
`[a, b]`. -/
def riemannBoxOcc {d : ℕ} (n L : ℕ) (rate a b : ℝ) (u : Fin d → ℤ) (k : ℕ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) : ℝ :=
  ((b - a) / ((2 ^ k : ℕ) : ℝ)) *
    ∑ r ∈ Finset.range (2 ^ k),
      @ite ℝ (u ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
          (intLInfBall (0 : Fin d → ℤ) n : Set _)
          (a + ((r : ℝ) + 1 / 2) * ((b - a) / ((2 ^ k : ℕ) : ℝ))))
        (Classical.propDecidable _) (1 : ℝ) 0

/-- Measurable occupation time of `u` inside `boxSubgraph d L` over `[a, b]`, defined via the
`limsup` of dyadic Riemann sums in `ℝ≥0∞`. -/
def boxOccInterval {d : ℕ} (n L : ℕ) (rate a b : ℝ) (u : Fin d → ℤ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) : ℝ :=
  (Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (riemannBoxOcc n L rate a b u k ω)) atTop).toReal

/-- Total boundary occupation time on `boxBoundary d L` over `[0, T]`. -/
def boxSideOcc {d : ℕ} (n L : ℕ) (rate T : ℝ)
    (ω : ContactGraphicalSample (Fin d → ℤ)) : ℝ :=
  ∑ u ∈ boxBoundary d L, boxOccInterval n L rate 0 T u ω

/-- Measurability of `riemannBoxOcc`. -/
theorem measurable_riemannBoxOcc {d : ℕ} (n L : ℕ) (rate a b : ℝ) (u : Fin d → ℤ) (k : ℕ) :
    Measurable (riemannBoxOcc n L rate a b u k) := by
  classical
  unfold riemannBoxOcc
  refine measurable_const.mul (Finset.measurable_sum _ fun r _ ↦ ?_)
  exact Measurable.ite
    (measurableSet_mem_infectedSet (boxSubgraph d L) rate _ u measurable_const)
    measurable_const measurable_const

/-- Measurability of `boxOccInterval`. -/
theorem measurable_boxOccInterval {d : ℕ} (n L : ℕ) (rate a b : ℝ) (u : Fin d → ℤ) :
    Measurable (boxOccInterval n L rate a b u) :=
  ENNReal.measurable_toReal.comp <|
    Measurable.limsup fun k ↦
      ENNReal.measurable_ofReal.comp (measurable_riemannBoxOcc n L rate a b u k)

/-- Measurability of `boxSideOcc`. -/
theorem measurable_boxSideOcc {d : ℕ} (n L : ℕ) (rate T : ℝ) :
    Measurable (boxSideOcc (d := d) n L rate T) :=
  Finset.measurable_sum _ fun u _ ↦ measurable_boxOccInterval n L rate 0 T u

/-- `boxOccInterval` depends only on the streams in `ballStreams 0 L` when `n ≤ L`. -/
theorem boxOccInterval_congr_ballStreams {d : ℕ} {n L : ℕ} (hnL : n ≤ L) (rate a b : ℝ)
    (u : Fin d → ℤ) {ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ)}
    (hagree : ∀ idx ∈ ballStreams (0 : Fin d → ℤ) L, ω₁ idx = ω₂ idx) :
    boxOccInterval n L rate a b u ω₁ = boxOccInterval n L rate a b u ω₂ := by
  classical
  have hrie (k : ℕ) : riemannBoxOcc n L rate a b u k ω₁ = riemannBoxOcc n L rate a b u k ω₂ := by
    unfold riemannBoxOcc
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiff :
        u ∈ (canonicalHarrisEnv rate ω₁).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _)
            (a + ((r : ℝ) + 1 / 2) * ((b - a) / ((2 ^ k : ℕ) : ℝ))) ↔
          u ∈ (canonicalHarrisEnv rate ω₂).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _)
            (a + ((r : ℝ) + 1 / 2) * ((b - a) / ((2 ^ k : ℕ) : ℝ))) := by
      rw [← mem_boxInfected hnL, ← mem_boxInfected hnL,
        boxInfected_congr_ballStreams hnL _ _ hagree]
    simp only [hiff]
  simp only [boxOccInterval, hrie]

/-- Definitional expansion of `boxSideOcc`. -/
theorem boxSideOcc_def {d : ℕ} (n L : ℕ) (rate T : ℝ) (ω : ContactGraphicalSample (Fin d → ℤ)) :
    boxSideOcc n L rate T ω =
      ∑ u ∈ boxBoundary d L, boxOccInterval n L rate 0 T u ω := rfl

/-- `boxSideOcc` depends only on the streams in `ballStreams 0 L` when `n ≤ L`. -/
theorem boxSideOcc_congr_ballStreams {d : ℕ} {n L : ℕ} (hnL : n ≤ L) (rate T : ℝ)
    {ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ)}
    (hagree : ∀ idx ∈ ballStreams (0 : Fin d → ℤ) L, ω₁ idx = ω₂ idx) :
    boxSideOcc n L rate T ω₁ = boxSideOcc n L rate T ω₂ :=
  Finset.sum_congr rfl fun u _ ↦ boxOccInterval_congr_ballStreams hnL rate 0 T u hagree

/-- `boxSideOcc` agrees on two samples whenever `boxInfected` agrees on `[0, T]`. -/
theorem boxSideOcc_congr_boxInfected {d : ℕ} {n L : ℕ} (hnL : n ≤ L) {rate T : ℝ} (hT : 0 ≤ T)
    {ω₁ ω₂ : ContactGraphicalSample (Fin d → ℤ)}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T, boxInfected n L rate t ω₁ = boxInfected n L rate t ω₂) :
    boxSideOcc n L rate T ω₁ = boxSideOcc n L rate T ω₂ := by
  classical
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hrie (k : ℕ) : riemannBoxOcc n L rate 0 T u k ω₁ = riemannBoxOcc n L rate 0 T u k ω₂ := by
    unfold riemannBoxOcc
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmid : (0 : ℝ) + ((r : ℝ) + 1 / 2) * ((T - 0) / ((2 ^ k : ℕ) : ℝ)) ∈ Set.Icc 0 T := by
      have hr1 : (r : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.mp hr
      have hpos2 : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have h0 : 0 ≤ ((r : ℝ) + 1 / 2) * (T / ((2 ^ k : ℕ) : ℝ)) := by positivity
      have h1 : ((r : ℝ) + 1 / 2) * (T / ((2 ^ k : ℕ) : ℝ)) ≤ T := by
        calc ((r : ℝ) + 1 / 2) * (T / ((2 ^ k : ℕ) : ℝ))
            ≤ ((2 ^ k : ℕ) : ℝ) * (T / ((2 ^ k : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hT hpos2.le)
          _ = T := mul_div_cancel₀ T hpos2.ne'
      simpa only [zero_add, sub_zero, Set.mem_Icc] using And.intro h0 h1
    have hiff :
        u ∈ (canonicalHarrisEnv rate ω₁).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _)
            ((0 : ℝ) + ((r : ℝ) + 1 / 2) * ((T - 0) / ((2 ^ k : ℕ) : ℝ))) ↔
          u ∈ (canonicalHarrisEnv rate ω₂).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _)
            ((0 : ℝ) + ((r : ℝ) + 1 / 2) * ((T - 0) / ((2 ^ k : ℕ) : ℝ))) := by
      rw [← mem_boxInfected hnL, ← mem_boxInfected hnL, h _ hmid]
    simp only [hiff]
  simp only [boxOccInterval, hrie]

/-- `riemannBoxOcc` lies in `[0, b - a]` whenever `a ≤ b`. -/
theorem riemannBoxOcc_bounds {d : ℕ} (n L : ℕ) (rate : ℝ) {a b : ℝ} (hab : a ≤ b)
    (u : Fin d → ℤ) (k : ℕ) (ω : ContactGraphicalSample (Fin d → ℤ)) :
    0 ≤ riemannBoxOcc n L rate a b u k ω ∧ riemannBoxOcc n L rate a b u k ω ≤ b - a := by
  classical
  unfold riemannBoxOcc
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (2 ^ k),
      if u ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
          (intLInfBall (0 : Fin d → ℤ) n : Set _)
          (a + ((r : ℝ) + 1 / 2) * ((b - a) / ((2 ^ k : ℕ) : ℝ)))
      then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsum_le : ∑ r ∈ Finset.range (2 ^ k),
      (if u ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
          (intLInfBall (0 : Fin d → ℤ) n : Set _)
          (a + ((r : ℝ) + 1 / 2) * ((b - a) / ((2 ^ k : ℕ) : ℝ)))
      then (1 : ℝ) else 0) ≤ ((2 ^ k : ℕ) : ℝ) := by
    calc _ ≤ ∑ _r ∈ Finset.range (2 ^ k), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = ((2 ^ k : ℕ) : ℝ) := by simp
  refine ⟨mul_nonneg (div_nonneg hba h2k.le) hsum_nn, ?_⟩
  calc ((b - a) / ((2 ^ k : ℕ) : ℝ)) * _
      ≤ ((b - a) / ((2 ^ k : ℕ) : ℝ)) * ((2 ^ k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg hba h2k.le)
    _ = b - a := div_mul_cancel₀ _ h2k.ne'

/-- `boxOccInterval` lies in `[0, b - a]` whenever `a ≤ b`. -/
theorem boxOccInterval_bounds {d : ℕ} (n L : ℕ) (rate : ℝ) {a b : ℝ} (hab : a ≤ b)
    (u : Fin d → ℤ) (ω : ContactGraphicalSample (Fin d → ℤ)) :
    0 ≤ boxOccInterval n L rate a b u ω ∧ boxOccInterval n L rate a b u ω ≤ b - a := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold boxOccInterval
  have hle : Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (riemannBoxOcc n L rate a b u k ω)) atTop ≤
      ENNReal.ofReal (b - a) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun k ↦
        ENNReal.ofReal_le_ofReal (riemannBoxOcc_bounds n L rate hab u k ω).2)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hto

/-- Consecutive pairs of a list: `[t₀, t₁, ..., tₘ] ↦ [(t₀, t₁), (t₁, t₂), ..., (tₘ₋₁, tₘ)]`. -/
def consecutivePairs : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecutivePairs (b :: rest)

private lemma isSortedDisjointIntervals_consecutivePairs :
    ∀ (l : List ℝ) (lo : ℝ), l.Pairwise (· ≤ ·) → (∀ x ∈ l, lo ≤ x) →
      IsSortedDisjointIntervals lo (consecutivePairs l)
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | a :: b :: rest, lo, hpw, hlo => by
    have hpw1 := List.pairwise_cons.mp hpw
    refine ⟨hlo a (List.mem_cons_self ..), hpw1.1 b (List.mem_cons_self ..), ?_⟩
    exact isSortedDisjointIntervals_consecutivePairs (b :: rest) b hpw1.2 fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw1.2).1 x hx'

private lemma isSortedDisjointIntervals_filter {lo : ℝ} (p : ℝ × ℝ → Bool) :
    ∀ {L : List (ℝ × ℝ)}, IsSortedDisjointIntervals lo L →
      IsSortedDisjointIntervals lo (L.filter p)
  | [], _ => trivial
  | (a, b) :: rest, ⟨hloa, hab, hrest⟩ => by
    have hmono : ∀ {lo₁ lo₂ : ℝ} {M : List (ℝ × ℝ)}, lo₁ ≤ lo₂ →
        IsSortedDisjointIntervals lo₂ M → IsSortedDisjointIntervals lo₁ M := by
      intro lo₁ lo₂ M h12 hM
      cases M with
      | nil => trivial
      | cons q rs => exact ⟨h12.trans hM.1, hM.2.1, hM.2.2⟩
    simp only [List.filter_cons]
    split_ifs
    · exact ⟨hloa, hab, isSortedDisjointIntervals_filter p hrest⟩
    · exact hmono (hloa.trans hab) (isSortedDisjointIntervals_filter p hrest)

private lemma card_midpoints_in_Ioo_bounds {a b c e : ℝ} (hab : a < b) (hac : a ≤ c)
    (hce : c ≤ e) (heb : e ≤ b) (k : ℕ) :
    let h : ℝ := (b - a) / ((2 ^ k : ℕ) : ℝ)
    let cnt : ℕ := ((Finset.range (2 ^ k)).filter fun r : ℕ ↦
      a + ((r : ℝ) + 1 / 2) * h ∈ Set.Ioo c e).card
    |(cnt : ℝ) * h - (e - c)| ≤ 2 * h := by
  intro h cnt
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hh : 0 < h := div_pos (sub_pos.mpr hab) h2k
  let α : ℝ := (c - a) / h - 1 / 2
  let β : ℝ := (e - a) / h - 1 / 2
  have hβα : β - α = (e - c) / h := by
    dsimp only [α, β]
    rw [sub_sub_sub_cancel_right, ← sub_div]
    ring
  have hS_eq : ∀ r : ℕ, (a + ((r : ℝ) + 1 / 2) * h ∈ Set.Ioo c e) ↔ (α < (r : ℝ) ∧ (r : ℝ) < β) :=
    fun r ↦ by
      simp only [Set.mem_Ioo, α, β]
      constructor
      · intro ⟨h1, h2⟩
        constructor
        · rw [sub_lt_iff_lt_add, div_lt_iff₀ hh]; linarith
        · rw [lt_sub_iff_add_lt, lt_div_iff₀ hh]; linarith
      · intro ⟨h1, h2⟩
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hh] at h1
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hh] at h2
        constructor <;> linarith
  let S : Finset ℕ :=
    (Finset.range (2 ^ k)).filter fun r : ℕ ↦ a + ((r : ℝ) + 1 / 2) * h ∈ Set.Ioo c e
  have hcnt : cnt = S.card := rfl
  have hupper : (S.card : ℝ) ≤ β - α + 2 := by
    by_cases hne : S.Nonempty
    · let r₀ := S.min' hne
      let r₁ := S.max' hne
      have hr₀ : α < (r₀ : ℝ) := ((hS_eq r₀).mp (Finset.mem_filter.mp (S.min'_mem hne)).2).1
      have hr₁ : (r₁ : ℝ) < β := ((hS_eq r₁).mp (Finset.mem_filter.mp (S.max'_mem hne)).2).2
      have hsub : S ⊆ Finset.Icc r₀ r₁ := fun r hr ↦
        Finset.mem_Icc.mpr ⟨S.min'_le r hr, S.le_max' r hr⟩
      have hle_card : S.card ≤ r₁ + 1 - r₀ := by
        calc S.card ≤ (Finset.Icc r₀ r₁).card := Finset.card_le_card hsub
          _ = r₁ + 1 - r₀ := Nat.card_Icc r₀ r₁
      have hr01 : r₀ ≤ r₁ := S.min'_le r₁ (S.max'_mem hne)
      have hcast : ((r₁ + 1 - r₀ : ℕ) : ℝ) = (r₁ : ℝ) + 1 - (r₀ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hcard_r : (S.card : ℝ) ≤ (r₁ : ℝ) + 1 - (r₀ : ℝ) := by
        rw [← hcast]; exact_mod_cast hle_card
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ (e - c) / h := div_nonneg (sub_nonneg.mpr hce) hh.le
      linarith
  have hlower : β - α - 2 ≤ (S.card : ℝ) := by
    by_cases hgap : β - α ≤ 2
    · have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at hgap
      have hα_ge : -1 / 2 ≤ α := by
        dsimp only [α]; have := div_nonneg (sub_nonneg.mpr hac) hh.le; linarith
      have hβ_le : β ≤ ((2 ^ k : ℕ) : ℝ) - 1 / 2 := by
        dsimp only [β]
        have h1 : (e - a) / h ≤ (b - a) / h := div_le_div_of_nonneg_right (by linarith) hh.le
        have h2 : (b - a) / h = ((2 ^ k : ℕ) : ℝ) := by
          dsimp only [h]; field_simp [hh.ne', h2k.ne', (sub_pos.mpr hab).ne']
        linarith
      let m₀ : ℕ := Nat.floor (α + 1)
      let m₁ : ℕ := Nat.ceil β - 1
      have hm₀_gt : α < (m₀ : ℝ) := by
        have h1 : α + 1 - 1 < (m₀ : ℝ) := by
          have := Nat.lt_floor_add_one (α + 1); linarith
        linarith
      have hm₀_le : (m₀ : ℝ) ≤ α + 1 := Nat.floor_le (by linarith)
      have hβ_gt1 : 1 < β := by linarith
      have hm₁_lt : (m₁ : ℝ) < β := by
        have hceil_pos : 1 ≤ Nat.ceil β := Nat.one_le_iff_ne_zero.mpr (by
          intro hz; have := Nat.le_ceil β; rw [hz, Nat.cast_zero] at this; linarith)
        have hcast : (m₁ : ℝ) = (Nat.ceil β : ℝ) - 1 := by
          dsimp only [m₁]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ β)
        linarith
      have hm₁_ge : β - 1 ≤ (m₁ : ℝ) := by
        have hceil_pos : 1 ≤ Nat.ceil β := Nat.one_le_iff_ne_zero.mpr (by
          intro hz; have := Nat.le_ceil β; rw [hz, Nat.cast_zero] at this; linarith)
        have hcast : (m₁ : ℝ) = (Nat.ceil β : ℝ) - 1 := by
          dsimp only [m₁]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have hle := Nat.le_ceil β
        linarith
      have hsub : Finset.Icc m₀ m₁ ⊆ S := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hS_eq r).mpr ⟨?_, ?_⟩⟩
        · have hr_lt : (r : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
            have : (r : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hr.2
            linarith
          exact_mod_cast hr_lt
        · have : (m₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
          linarith
        · have : (r : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hr.2
          linarith
      have hm01 : m₀ ≤ m₁ := by
        have : (m₀ : ℝ) ≤ (m₁ : ℝ) := by linarith
        exact_mod_cast this
      have hcard_ge : (m₁ : ℝ) + 1 - (m₀ : ℝ) ≤ (S.card : ℝ) := by
        have h1 : m₁ + 1 - m₀ ≤ S.card := by
          rw [← Nat.card_Icc m₀ m₁]; exact Finset.card_le_card hsub
        have hcast : ((m₁ + 1 - m₀ : ℕ) : ℝ) = (m₁ : ℝ) + 1 - (m₀ : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [← hcast]; exact_mod_cast h1
      linarith
  rw [hcnt, abs_le]
  have hmul : (β - α) * h = e - c := by rw [hβα]; exact div_mul_cancel₀ _ hh.ne'
  constructor
  · nlinarith
  · nlinarith

private lemma mem_consecutivePairs_mem {l : List ℝ} {p : ℝ × ℝ}
    (hp : p ∈ consecutivePairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  match l with
  | [] | [_] => simp [consecutivePairs] at hp
  | a :: b :: rest =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..)⟩
    · have h := mem_consecutivePairs_mem hp'
      exact ⟨List.mem_cons_of_mem a h.1, List.mem_cons_of_mem a h.2⟩

private lemma consecutivePairs_lt_of_pairwise {l : List ℝ} (hl : l.Pairwise (· < ·))
    {p : ℝ × ℝ} (hp : p ∈ consecutivePairs l) : p.1 < p.2 := by
  match l with
  | [] | [_] => simp [consecutivePairs] at hp
  | a :: b :: rest =>
    have hpw := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpw.1 b (List.mem_cons_self ..)
    · exact consecutivePairs_lt_of_pairwise hpw.2 hp'

private lemma not_mem_of_mem_consecutivePairs_Ioo {l : List ℝ} (hl : l.Pairwise (· < ·))
    {p : ℝ × ℝ} (hp : p ∈ consecutivePairs l) {τ : ℝ} (hτ : τ ∈ Set.Ioo p.1 p.2) : τ ∉ l := by
  match l with
  | [] | [_] => simp [consecutivePairs] at hp
  | x :: y :: tl =>
    have hpw := List.pairwise_cons.mp hl
    have hpw2 := List.pairwise_cons.mp hpw.2
    intro hmem
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact lt_irrefl _ hτ.1
      · rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact lt_irrefl _ hτ.2
        · exact not_lt_of_gt (hpw2.1 τ hmem'') hτ.2
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hy_le : y ≤ p.1 := by
          have hp1 := (mem_consecutivePairs_mem hp').1
          rcases List.mem_cons.mp hp1 with rfl | hp1'
          · exact le_rfl
          · exact (hpw2.1 p.1 hp1').le
        linarith [hpw.1 y (List.mem_cons_self ..), hτ.1]
      · exact not_mem_of_mem_consecutivePairs_Ioo hpw.2 hp' hτ hmem'

private lemma pairwise_mem_consecutivePairs_Ioo {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hne : l ≠ []) {x : ℝ} (hlo : l.head hne < x) (hhi : x < l.getLast hne) (hx : x ∉ l) :
    ∃ p ∈ consecutivePairs l, x ∈ Set.Ioo p.1 p.2 := by
  match l with
  | [] => exact absurd rfl hne
  | [a] => simp at hlo hhi; linarith
  | a :: b :: rest =>
    simp only [List.head_cons] at hlo
    have hxb : x ≠ b := fun h ↦ hx (h ▸ List.mem_cons_of_mem a (List.mem_cons_self ..))
    rcases lt_or_gt_of_ne hxb with hlt | hgt
    · exact ⟨(a, b), List.mem_cons_self .., ⟨hlo, hlt⟩⟩
    · have hpw := (List.pairwise_cons.mp hl).2
      have hx' : x ∉ b :: rest := fun h ↦ hx (List.mem_cons_of_mem a h)
      have hlast : (b :: rest).getLast (List.cons_ne_nil b rest) =
          (a :: b :: rest).getLast hne := by simp
      obtain ⟨p, hp, hxp⟩ := pairwise_mem_consecutivePairs_Ioo hpw (List.cons_ne_nil b rest) hgt
        (hlast ▸ hhi) hx'
      exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩

private lemma consecutivePairs_disjoint_Ioo :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) →
      (consecutivePairs l).Pairwise (fun p q ↦ Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2))
  | [], _ => .nil
  | [_], _ => .nil
  | a :: b :: rest, hl => by
    have hpw := List.pairwise_cons.mp hl
    have hpw2 := List.pairwise_cons.mp hpw.2
    refine List.pairwise_cons.mpr ⟨?_, consecutivePairs_disjoint_Ioo hpw.2⟩
    intro q hq
    have hq_ge : b ≤ q.1 := by
      have hq1 := (mem_consecutivePairs_mem hq).1
      rcases List.mem_cons.mp hq1 with rfl | hq1'
      · exact le_rfl
      · exact (hpw2.1 q.1 hq1').le
    exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

/-- Exact piecewise-constant representation of `boxOccInterval`: on any realization with
`HasFiniteBoxArrivals d L rate b ω` (for `0 ≤ a ≤ b` and `n ≤ L`), there exist a finite set `E`
of exceptional time points and a sorted disjoint interval list `I` in `[a, b]` such that
* `boxOccInterval n L rate a b u ω` equals the sum of lengths of `I`, and
* for every `τ ∈ Set.Ioc a b \ E`, `u ∈ boxInfected n L rate τ ω ↔ ∃ p ∈ I, τ ∈ Set.Ioc p.1 p.2`. -/
theorem exists_sortedIntervals_boxOccInterval {d : ℕ} {n L : ℕ} (hnL : n ≤ L)
    {rate a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Fin d → ℤ)
    {ω : ContactGraphicalSample (Fin d → ℤ)} (hfin : HasFiniteBoxArrivals d L rate b ω) :
    ∃ (E : Finset ℝ) (I : List (ℝ × ℝ)),
      IsSortedDisjointIntervals a I ∧
      (∀ p ∈ I, a ≤ p.1 ∧ p.2 ≤ b) ∧
      boxOccInterval n L rate a b u ω = (I.map fun p ↦ p.2 - p.1).sum ∧
      (∀ τ ∈ Set.Ioc a b, τ ∉ E →
        (u ∈ boxInfected n L rate τ ω ↔ ∃ p ∈ I, τ ∈ Set.Ioc p.1 p.2)) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨{a}, [], trivial, fun _ h ↦ by simp at h, ?_, fun τ hτ _ ↦ by
      exfalso; exact not_lt_of_ge hτ.2 hτ.1⟩
    have h0 : boxOccInterval n L rate a a u ω = 0 := by
      have hb := boxOccInterval_bounds n L rate (le_refl a) u ω
      linarith
    simp [h0]
  -- Collect all box arrival times in [a, b], together with endpoints a and b.
  let B := intLInfBall (0 : Fin d → ℤ) L
  choose Nrec hNrec using hfin.1
  choose Narr hNarr using hfin.2
  let Srec : Finset ℝ := B.attach.biUnion fun v ↦
    (Finset.range (Nrec v.1 v.2)).image fun k ↦ recoveryArrival v.1 k ω
  let Sarr : Finset ℝ := (B.attach ×ˢ B.attach).biUnion fun p ↦
    (Finset.range (Narr p.1.1 p.1.2 p.2.1 p.2.2)).image fun k ↦
      streamArrival rate k (ω (.inr (p.1.1, p.2.1)))
  let E : Finset ℝ := (insert a (insert b (Srec ∪ Sarr))).filter fun τ ↦ a ≤ τ ∧ τ ≤ b
  have haE : a ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., le_rfl, hlt.le⟩
  have hbE : b ∈ E := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hlt.le, le_rfl⟩
  let pts : List ℝ := E.sort (· ≤ ·)
  have hpts_nodup : pts.Nodup := E.sort_nodup (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· ≤ ·) := E.pairwise_sort (· ≤ ·)
  have hpts_strict : pts.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hpts_sorted i j hi hj hij)
        (fun heq ↦ hij.ne <|
          Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hpts_nodup)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))
  have hpts_mem (x : ℝ) : x ∈ pts ↔ x ∈ E := Finset.mem_sort (· ≤ ·)
  have hpts_ne : pts ≠ [] := fun h ↦ by
    have := (hpts_mem a).mpr haE; rw [h] at this; simp at this
  have hpts_head : pts.head hpts_ne = a := by
    have h1 : a ≤ pts.head hpts_ne :=
      (Finset.mem_filter.mp ((hpts_mem _).mp (List.head_mem hpts_ne))).2.1
    have h2 : pts.head hpts_ne ≤ a := by
      obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ((hpts_mem a).mpr haE)
      rw [← hai, List.head_eq_getElem_zero]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpts_sorted 0 i
          (List.length_pos_of_ne_nil hpts_ne) hi hpos
    exact le_antisymm h2 h1
  have hpts_last : pts.getLast hpts_ne = b := by
    have h1 : pts.getLast hpts_ne ≤ b :=
      (Finset.mem_filter.mp ((hpts_mem _).mp (List.getLast_mem hpts_ne))).2.2
    have h2 : b ≤ pts.getLast hpts_ne := by
      obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem ((hpts_mem b).mpr hbE)
      rw [← hbi, List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlti
      · simp [heq]
      · exact List.pairwise_iff_getElem.mp hpts_sorted i (pts.length - 1) hi
          (Nat.sub_lt (List.length_pos_of_ne_nil hpts_ne) one_pos) hlti
    exact le_antisymm h1 h2
  -- No arrival of boxSubgraph d L falls in any open interval (p.1, p.2) of consecutivePairs pts.
  let allPairs := consecutivePairs pts
  have hall_bounds : ∀ p ∈ allPairs, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
    intro p hp
    have hm := mem_consecutivePairs_mem hp
    exact ⟨(Finset.mem_filter.mp ((hpts_mem p.1).mp hm.1)).2.1,
      consecutivePairs_lt_of_pairwise hpts_strict hp,
      (Finset.mem_filter.mp ((hpts_mem p.2).mp hm.2)).2.2⟩
  have hno_E_in_Ioo : ∀ p ∈ allPairs, ∀ τ ∈ Set.Ioo p.1 p.2, τ ∉ E := by
    intro p hp τ hτ hτE
    exact not_mem_of_mem_consecutivePairs_Ioo hpts_strict hp hτ ((hpts_mem τ).mpr hτE)
  have hconst_on : ∀ p ∈ allPairs, ∀ t₁ ∈ Set.Ioo p.1 p.2, ∀ t₂ ∈ Set.Ioo p.1 p.2,
      u ∈ boxInfected n L rate t₁ ω ↔ u ∈ boxInfected n L rate t₂ ω := by
    intro p hp t₁ ht₁ t₂ ht₂
    have hpb := hall_bounds p hp
    rw [mem_boxInfected hnL, mem_boxInfected hnL]
    refine mem_infectedSet_boxSubgraph_const_on_Ioo (ha.trans hpb.1)
      (fun x hx ↦ mem_intLInfBall.mpr ((mem_intLInfBall.mp (Finset.mem_coe.mp hx)).trans hnL))
      ?_ ?_ ht₁ ht₂ u
    · intro v hv τ hτ hrec
      obtain ⟨k, hk⟩ := (mem_recoveries_canonicalHarrisEnv_iff rate ω v τ).mp hrec
      have hk_lt : k < Nrec v hv := by
        by_contra hge; push Not at hge
        have hgt := hNrec v hv k hge
        rw [hk] at hgt; linarith [hτ.2, hpb.2.2]
      have hτE : τ ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨⟨v, hv⟩, Finset.mem_attach _ _, Finset.mem_image.mpr
            ⟨k, Finset.mem_range.mpr hk_lt, hk⟩⟩))),
        hpb.1.trans hτ.1.le, hτ.2.le.trans hpb.2.2⟩
      exact hno_E_in_Ioo p hp τ hτ hτE
    · intro x hx y hy τ hτ harr
      obtain ⟨_, _, k, hk⟩ := (hasActiveArrow_canonicalHarrisEnv_iff ..).mp harr
      have hk_lt : k < Narr x hx y hy := by
        by_contra hge; push Not at hge
        have hgt := hNarr x hx y hy k hge
        rw [hk] at hgt; linarith [hτ.2, hpb.2.2]
      have hτE : τ ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(⟨x, hx⟩, ⟨y, hy⟩),
            Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
            Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk⟩⟩))),
        hpb.1.trans hτ.1.le, hτ.2.le.trans hpb.2.2⟩
      exact hno_E_in_Ioo p hp τ hτ hτE
  let isActive (p : ℝ × ℝ) : Bool :=
    decide (u ∈ boxInfected n L rate ((p.1 + p.2) / 2) ω)
  let I : List (ℝ × ℝ) := allPairs.filter isActive
  have hI_sorted : IsSortedDisjointIntervals a I :=
    isSortedDisjointIntervals_filter isActive
      (isSortedDisjointIntervals_consecutivePairs pts a hpts_sorted fun x hx ↦
        (Finset.mem_filter.mp ((hpts_mem x).mp hx)).2.1)
  have hI_bounds : ∀ p ∈ I, a ≤ p.1 ∧ p.2 ≤ b := fun p hp ↦ by
    have hpa := (List.mem_filter.mp hp).1
    exact ⟨(hall_bounds p hpa).1, (hall_bounds p hpa).2.2⟩
  have hI_iff : ∀ τ ∈ Set.Ioc a b, τ ∉ E →
      (u ∈ boxInfected n L rate τ ω ↔ ∃ p ∈ I, τ ∈ Set.Ioc p.1 p.2) := by
    intro τ hτ hτE
    have hτ_lt : τ < b := lt_of_le_of_ne hτ.2 fun h ↦ hτE (h ▸ hbE)
    obtain ⟨p, hp_all, hτp⟩ := pairwise_mem_consecutivePairs_Ioo hpts_strict hpts_ne
      (hpts_head.symm ▸ hτ.1) (hpts_last.symm ▸ hτ_lt) fun h ↦ hτE ((hpts_mem τ).mp h)
    have hmid_in : (p.1 + p.2) / 2 ∈ Set.Ioo p.1 p.2 := by
      have := (hall_bounds p hp_all).2.1; constructor <;> linarith
    have hconst_p := hconst_on p hp_all τ hτp ((p.1 + p.2) / 2) hmid_in
    constructor
    · intro huτ
      refine ⟨p, List.mem_filter.mpr ⟨hp_all, decide_eq_true (hconst_p.mp huτ)⟩,
        ⟨hτp.1, hτp.2.le⟩⟩
    · rintro ⟨q, hqI, hτq⟩
      have hq_all := (List.mem_filter.mp hqI).1
      have hq_act : u ∈ boxInfected n L rate ((q.1 + q.2) / 2) ω :=
        of_decide_eq_true (List.mem_filter.mp hqI).2
      have hτq_oo : τ ∈ Set.Ioo q.1 q.2 :=
        ⟨hτq.1, lt_of_le_of_ne hτq.2 fun heq ↦
          hτE ((hpts_mem τ).mp (heq ▸ (mem_consecutivePairs_mem hq_all).2))⟩
      have hmid_q : (q.1 + q.2) / 2 ∈ Set.Ioo q.1 q.2 := by
        have := (hall_bounds q hq_all).2.1; constructor <;> linarith
      exact (hconst_on q hq_all τ hτq_oo ((q.1 + q.2) / 2) hmid_q).mpr hq_act
  -- Prove Tendsto (riemannBoxOcc k) atTop (𝓝 (I.map (p.2 - p.1)).sum).
  have hlim : Tendsto (fun k : ℕ ↦ riemannBoxOcc n L rate a b u k ω) atTop
      (𝓝 (I.map fun p ↦ p.2 - p.1).sum) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hC : Tendsto (fun k : ℕ ↦
        ((2 * I.length + E.card : ℕ) : ℝ) * ((b - a) / ((2 ^ k : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hrew : (fun k : ℕ ↦ ((2 * I.length + E.card : ℕ) : ℝ) * ((b - a) / ((2 ^ k : ℕ) : ℝ))) =
          fun k ↦ (((2 * I.length + E.card : ℕ) : ℝ) * (b - a)) * (1 / 2 : ℝ) ^ k := by
        funext k; push_cast; rw [one_div_pow]; ring
      rw [hrew]
      simpa using hpow.const_mul (((2 * I.length + E.card : ℕ) : ℝ) * (b - a))
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hC ε hε
    refine ⟨K₀, fun k hk ↦ ?_⟩
    let h : ℝ := (b - a) / ((2 ^ k : ℕ) : ℝ)
    have hh : 0 < h := div_pos (sub_pos.mpr hlt) (by positivity)
    let mid (r : ℕ) : ℝ := a + ((r : ℝ) + 1 / 2) * h
    have hmid_inj : Function.Injective mid := fun r₁ r₂ heq ↦ by
      dsimp only [mid] at heq
      have hsub : (((r₁ : ℝ) - (r₂ : ℝ)) * h) = 0 := by linarith
      have : (r₁ : ℝ) = (r₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hh.ne')
      exact_mod_cast this
    have hmid_mem (r : ℕ) (hr : r ∈ Finset.range (2 ^ k)) : mid r ∈ Set.Ioc a b := by
      have hrle : (r : ℝ) + 1 / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
        have : r + 1 ≤ 2 ^ k := Finset.mem_range.mp hr
        have : (r : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hmul : ((2 ^ k : ℕ) : ℝ) * h = b - a := mul_div_cancel₀ _ (by positivity)
      have hpos1 : 0 < ((r : ℝ) + 1 / 2) * h :=
        mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) hh
      have hle2 : ((r : ℝ) + 1 / 2) * h ≤ b - a :=
        (mul_le_mul_of_nonneg_right hrle hh.le).trans_eq hmul
      dsimp only [mid]
      exact ⟨by linarith, by linarith⟩
    let goodR := (Finset.range (2 ^ k)).filter fun r ↦ u ∈ boxInfected n L rate (mid r) ω
    let hitE := (Finset.range (2 ^ k)).filter fun r ↦ mid r ∈ E
    let inPair (p : ℝ × ℝ) := (Finset.range (2 ^ k)).filter fun r ↦ mid r ∈ Set.Ioo p.1 p.2
    have hrie_eq : riemannBoxOcc n L rate a b u k ω = (goodR.card : ℝ) * h := by
      unfold riemannBoxOcc
      have hsum : (∑ r ∈ Finset.range (2 ^ k),
          if u ∈ (canonicalHarrisEnv rate ω).infectedSet (boxSubgraph d L) rate
            (intLInfBall (0 : Fin d → ℤ) n : Set _) (mid r) then (1 : ℝ) else 0) =
          (goodR.card : ℝ) := by
        simp_rw [← mem_boxInfected hnL]
        rw [Finset.sum_boole]
      rw [hsum, mul_comm]
    -- Compare goodR with disjoint union of inPair p over p ∈ I plus hitE.
    have hdisj_I : I.Pairwise (fun p q ↦ Disjoint (inPair p) (inPair q)) := by
      have hdisj_all := consecutivePairs_disjoint_Ioo hpts_strict
      have hfilt := hdisj_all.filter isActive
      exact hfilt.imp fun h ↦ Finset.disjoint_left.mpr fun r hr1 hr2 ↦
        Set.disjoint_left.mp h (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2
    have hsum_inPair_le : (I.map fun p ↦ (inPair p).card).sum ≤ goodR.card := by
      have haux : ∀ {M : List (ℝ × ℝ)}, M.Pairwise (fun p q ↦ Disjoint (inPair p) (inPair q)) →
          (∀ p ∈ M, inPair p ⊆ goodR) →
          (M.map fun p ↦ (inPair p).card).sum ≤ goodR.card := by
        intro M hpw hsub
        have hbi : (M.foldr (fun p s ↦ inPair p ∪ s) ∅).card =
            (M.map fun p ↦ (inPair p).card).sum ∧
            M.foldr (fun p s ↦ inPair p ∪ s) ∅ ⊆ goodR := by
          induction M with
          | nil => simp
          | cons p tl ih =>
            have hpw' := List.pairwise_cons.mp hpw
            have ⟨hcard, htl_sub⟩ := ih hpw'.2 fun q hq ↦ hsub q (List.mem_cons_of_mem p hq)
            have hdisj_tl : Disjoint (inPair p) (tl.foldr (fun q s ↦ inPair q ∪ s) ∅) := by
              have hdisj_all := hpw'.1
              clear hcard htl_sub ih hsub hpw hpw'
              induction tl with
              | nil => simp
              | cons q rs ihrs =>
                simp only [List.foldr_cons, Finset.disjoint_union_right]
                exact ⟨hdisj_all q (List.mem_cons_self ..),
                  ihrs fun w hw ↦ hdisj_all w (List.mem_cons_of_mem q hw)⟩
            refine ⟨?_, Finset.union_subset (hsub p (List.mem_cons_self ..)) htl_sub⟩
            simp only [List.foldr_cons, List.map_cons, List.sum_cons,
              Finset.card_union_of_disjoint hdisj_tl, hcard]
        exact hbi.1 ▸ Finset.card_le_card hbi.2
      refine haux hdisj_I fun p hp r hr ↦ ?_
      have hr' := Finset.mem_filter.mp hr
      have hp_all := (List.mem_filter.mp hp).1
      have hp_act : u ∈ boxInfected n L rate ((p.1 + p.2) / 2) ω :=
        of_decide_eq_true (List.mem_filter.mp hp).2
      have hmid_p : (p.1 + p.2) / 2 ∈ Set.Ioo p.1 p.2 := by
        have := (hall_bounds p hp_all).2.1; constructor <;> linarith
      exact Finset.mem_filter.mpr ⟨hr'.1,
        (hconst_on p hp_all (mid r) hr'.2 ((p.1 + p.2) / 2) hmid_p).mpr hp_act⟩
    have hgoodR_le : goodR.card ≤ (I.map fun p ↦ (inPair p).card).sum + hitE.card := by
      have hsub : goodR ⊆ I.foldr (fun p s ↦ inPair p ∪ s) hitE := by
        intro r hr
        have hr' := Finset.mem_filter.mp hr
        by_cases hE : mid r ∈ E
        · have hmem_fold : ∀ (M : List (ℝ × ℝ)) (s : Finset ℕ),
              r ∈ s → r ∈ M.foldr (fun p t ↦ inPair p ∪ t) s := by
            intro M s hrs
            induction M with
            | nil => exact hrs
            | cons _ _ ih => exact Finset.mem_union_right _ ih
          exact hmem_fold I hitE (Finset.mem_filter.mpr ⟨hr'.1, hE⟩)
        · obtain ⟨p, hpI, hrp⟩ := (hI_iff (mid r) (hmid_mem r hr'.1) hE).mp hr'.2
          have hrp_oo : mid r ∈ Set.Ioo p.1 p.2 :=
            ⟨hrp.1, lt_of_le_of_ne hrp.2 fun heq ↦
              hE ((hpts_mem (mid r)).mp (heq ▸ (mem_consecutivePairs_mem
                (List.mem_filter.mp hpI).1).2))⟩
          have hmem_in : ∀ (M : List (ℝ × ℝ)) (s : Finset ℕ),
              p ∈ M → r ∈ inPair p → r ∈ M.foldr (fun q t ↦ inPair q ∪ t) s := by
            intro M s hpM hrp'
            induction M with
            | nil => simp at hpM
            | cons q tl ih =>
              rcases List.mem_cons.mp hpM with rfl | htl
              · exact Finset.mem_union_left _ hrp'
              · exact Finset.mem_union_right _ (ih htl)
          exact hmem_in I hitE hpI (Finset.mem_filter.mpr ⟨hr'.1, hrp_oo⟩)
      have hfold_le : ∀ (M : List (ℝ × ℝ)) (s : Finset ℕ),
          (M.foldr (fun p t ↦ inPair p ∪ t) s).card ≤
            (M.map fun p ↦ (inPair p).card).sum + s.card := by
        intro M s
        induction M with
        | nil => simp
        | cons p tl ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          exact (Finset.card_union_le _ _).trans (by omega)
      exact (Finset.card_le_card hsub).trans (hfold_le I hitE)
    have hhitE_le : hitE.card ≤ E.card := by
      have himg : hitE.image mid ⊆ E := fun x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hr).2
      rw [← Finset.card_image_of_injective hitE hmid_inj]
      exact Finset.card_le_card himg
    -- Bound |∑ (inPair p).card * h - ∑ (p.2 - p.1)| ≤ 2 * I.length * h.
    have hlist_err : ∀ (M : List (ℝ × ℝ)),
        (∀ p ∈ M, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) →
        |((M.map fun p ↦ (inPair p).card).sum : ℝ) * h - (M.map fun p ↦ p.2 - p.1).sum| ≤
          2 * (M.length : ℝ) * h := by
      intro M hM
      induction M with
      | nil => simp
      | cons p tl ih =>
        have hp := hM p (List.mem_cons_self ..)
        have htl := ih fun q hq ↦ hM q (List.mem_cons_of_mem p hq)
        have hp_err : |((inPair p).card : ℝ) * h - (p.2 - p.1)| ≤ 2 * h :=
          card_midpoints_in_Ioo_bounds hlt hp.1 hp.2.1 hp.2.2 k
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
        have htri : |((inPair p).card : ℝ) * h +
              ((tl.map fun q ↦ (inPair q).card).sum : ℝ) * h -
              ((p.2 - p.1) + (tl.map fun q ↦ q.2 - q.1).sum)| ≤
            |((inPair p).card : ℝ) * h - (p.2 - p.1)| +
              |((tl.map fun q ↦ (inPair q).card).sum : ℝ) * h -
                (tl.map fun q ↦ q.2 - q.1).sum| := by
          have : ((inPair p).card : ℝ) * h +
                ((tl.map fun q ↦ (inPair q).card).sum : ℝ) * h -
                ((p.2 - p.1) + (tl.map fun q ↦ q.2 - q.1).sum) =
              (((inPair p).card : ℝ) * h - (p.2 - p.1)) +
                (((tl.map fun q ↦ (inPair q).card).sum : ℝ) * h -
                  (tl.map fun q ↦ q.2 - q.1).sum) := by ring
          rw [this]; exact abs_add_le _ _
        rw [add_mul]
        linarith
    have herr_I := hlist_err I fun p hp ↦ by
      have hb := hall_bounds p (List.mem_filter.mp hp).1
      exact ⟨hb.1, hb.2.1.le, hb.2.2⟩
    have hdist_le : dist (riemannBoxOcc n L rate a b u k ω) (I.map fun p ↦ p.2 - p.1).sum ≤
        ((2 * I.length + E.card : ℕ) : ℝ) * h := by
      rw [Real.dist_eq, hrie_eq]
      have h1 : ((I.map fun p ↦ (inPair p).card).sum : ℝ) * h ≤ (goodR.card : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_inPair_le) hh.le
      have h2 : (goodR.card : ℝ) * h ≤
          ((I.map fun p ↦ (inPair p).card).sum : ℝ) * h + (E.card : ℝ) * h := by
        have hnat : goodR.card ≤ (I.map fun p ↦ (inPair p).card).sum + E.card :=
          hgoodR_le.trans (Nat.add_le_add_left hhitE_le _)
        have hcast : (goodR.card : ℝ) ≤
            ((I.map fun p ↦ (inPair p).card).sum : ℝ) + (E.card : ℝ) := by exact_mod_cast hnat
        calc (goodR.card : ℝ) * h
            ≤ (((I.map fun p ↦ (inPair p).card).sum : ℝ) + (E.card : ℝ)) * h :=
              mul_le_mul_of_nonneg_right hcast hh.le
          _ = ((I.map fun p ↦ (inPair p).card).sum : ℝ) * h + (E.card : ℝ) * h := add_mul _ _ _
      have hE_nn : 0 ≤ (E.card : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
      have hcast_rhs : ((2 * I.length + E.card : ℕ) : ℝ) * h =
          2 * (I.length : ℝ) * h + (E.card : ℝ) * h := by push_cast; ring
      rw [hcast_rhs, abs_le]
      rw [abs_le] at herr_I
      exact ⟨by linarith, by linarith⟩
    have hK := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le)] at hK
    exact hdist_le.trans_lt hK
  -- Convert Tendsto to limsup in ℝ≥0∞.
  have hsum_nn : 0 ≤ (I.map fun p ↦ p.2 - p.1).sum := by
    have hgen : ∀ (M : List (ℝ × ℝ)), (∀ p ∈ M, p.1 ≤ p.2) →
        0 ≤ (M.map fun p ↦ p.2 - p.1).sum := by
      intro M hM
      induction M with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (sub_nonneg.mpr (hM p (List.mem_cons_self ..)))
          (ih fun q hq ↦ hM q (List.mem_cons_of_mem p hq))
    exact hgen I fun p hp ↦ (hall_bounds p (List.mem_filter.mp hp).1).2.1.le
  have hocc_eq : boxOccInterval n L rate a b u ω = (I.map fun p ↦ p.2 - p.1).sum := by
    unfold boxOccInterval
    have hlim_enn : Tendsto (fun k ↦ ENNReal.ofReal (riemannBoxOcc n L rate a b u k ω)) atTop
        (𝓝 (ENNReal.ofReal (I.map fun p ↦ p.2 - p.1).sum)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim
    rw [hlim_enn.limsup_eq, ENNReal.toReal_ofReal hsum_nn]
  exact ⟨E, I, hI_sorted, hI_bounds, hocc_eq, hI_iff⟩

/-- Additivity of `boxOccInterval` across `[a, c]` and `[c, b]` on finite-arrival realizations. -/
theorem boxOccInterval_add {d : ℕ} {n L : ℕ} (hnL : n ≤ L)
    {rate a c b : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b) (u : Fin d → ℤ)
    {ω : ContactGraphicalSample (Fin d → ℤ)} (hfin : HasFiniteBoxArrivals d L rate b ω) :
    boxOccInterval n L rate a c u ω + boxOccInterval n L rate c b u ω =
      boxOccInterval n L rate a b u ω := by
  have hfin_c : HasFiniteBoxArrivals d L rate c ω :=
    ⟨fun v hv ↦ let ⟨N, hN⟩ := hfin.1 v hv; ⟨N, fun k hk ↦ hcb.trans_lt (hN k hk)⟩,
     fun x hx y hy ↦ let ⟨N, hN⟩ := hfin.2 x hx y hy; ⟨N, fun k hk ↦ hcb.trans_lt (hN k hk)⟩⟩
  obtain ⟨E₁, I₁, hI₁s, hI₁b, hI₁eq, hI₁iff⟩ :=
    exists_sortedIntervals_boxOccInterval hnL ha hac u hfin_c
  obtain ⟨E₂, I₂, hI₂s, hI₂b, hI₂eq, hI₂iff⟩ :=
    exists_sortedIntervals_boxOccInterval hnL (ha.trans hac) hcb u hfin
  obtain ⟨E₃, I₃, hI₃s, hI₃b, hI₃eq, hI₃iff⟩ :=
    exists_sortedIntervals_boxOccInterval hnL ha (hac.trans hcb) u hfin
  -- Compare both sides via their Poisson no-arrival probabilities at rate = 1!
  let Eall : Finset ℝ := insert c (E₁ ∪ E₂ ∪ E₃)
  have hI₁₂_sorted : IsSortedDisjointIntervals 0 (I₁ ++ I₂) := by
    have hmono : ∀ {lo₁ lo₂ : ℝ} {M : List (ℝ × ℝ)}, lo₁ ≤ lo₂ →
        IsSortedDisjointIntervals lo₂ M → IsSortedDisjointIntervals lo₁ M := by
      intro lo₁ lo₂ M h12 hM; cases M with
      | nil => trivial
      | cons _ _ => exact ⟨h12.trans hM.1, hM.2.1, hM.2.2⟩
    have happ' : ∀ {lo : ℝ} {M₁ M₂ : List (ℝ × ℝ)}, lo ≤ c →
        IsSortedDisjointIntervals lo M₁ → (∀ p ∈ M₁, p.2 ≤ c) →
        IsSortedDisjointIntervals c M₂ → IsSortedDisjointIntervals lo (M₁ ++ M₂) := by
      intro lo M₁ M₂ hloc h1 h1c h2
      induction M₁ generalizing lo with
      | nil => exact hmono hloc h2
      | cons p tl ih =>
        exact ⟨h1.1, h1.2.1, ih (h1c p (List.mem_cons_self ..)) h1.2.2
          (fun q hq ↦ h1c q (List.mem_cons_of_mem p hq))⟩
    exact hmono ha (happ' hac hI₁s (fun p hp ↦ (hI₁b p hp).2) hI₂s)
  have hI₃_sorted0 : IsSortedDisjointIntervals 0 I₃ := by
    cases I₃ with
    | nil => trivial
    | cons _ _ => exact ⟨ha.trans hI₃s.1, hI₃s.2.1, hI₃s.2.2⟩
  have hno_E : ∀ᵐ w ∂poissonStreamMeasure, ∀ τ ∈ Eall, ∀ k : ℕ, streamArrival 1 k w ≠ τ :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun τ _ ↦ ae_all_iff.mpr fun k ↦ by
      rw [ae_iff]
      simpa using poissonStreamMeasure_streamArrival_eq_zero one_pos k τ
  have hae_eq :
      {w | ∀ p ∈ I₁ ++ I₂, ∀ k : ℕ, streamArrival 1 k w ∉ Set.Ioc p.1 p.2} =ᵐ[poissonStreamMeasure]
        {w | ∀ p ∈ I₃, ∀ k : ℕ, streamArrival 1 k w ∉ Set.Ioc p.1 p.2} := by
    filter_upwards [hno_E] with w hw
    constructor
    · intro h p hp k hk
      have hτ_in : streamArrival 1 k w ∈ Set.Ioc a b :=
        ⟨(hI₃b p hp).1.trans_lt hk.1, hk.2.trans (hI₃b p hp).2⟩
      have hτ_notE : streamArrival 1 k w ∉ Eall := fun hmem ↦ hw _ hmem k rfl
      have hnotE3 : streamArrival 1 k w ∉ E₃ := fun hm ↦
        hτ_notE (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
      have hinf := (hI₃iff _ hτ_in hnotE3).mpr ⟨p, hp, hk⟩
      have hne_c : streamArrival 1 k w ≠ c := fun heq ↦
        hτ_notE (heq ▸ Finset.mem_insert_self ..)
      rcases lt_or_gt_of_ne hne_c with hltc | hgtc
      · have hnotE1 : streamArrival 1 k w ∉ E₁ := fun hm ↦
          hτ_notE (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        obtain ⟨q, hq, hkq⟩ := (hI₁iff _ ⟨hτ_in.1, hltc.le⟩ hnotE1).mp hinf
        exact h q (List.mem_append_left I₂ hq) k hkq
      · have hnotE2 : streamArrival 1 k w ∉ E₂ := fun hm ↦
          hτ_notE (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
        obtain ⟨q, hq, hkq⟩ := (hI₂iff _ ⟨hgtc, hτ_in.2⟩ hnotE2).mp hinf
        exact h q (List.mem_append_right I₁ hq) k hkq
    · intro h p hp k hk
      have hτ_notE : streamArrival 1 k w ∉ Eall := fun hmem ↦ hw _ hmem k rfl
      have hnotE3 : streamArrival 1 k w ∉ E₃ := fun hm ↦
        hτ_notE (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm))
      rcases List.mem_append.mp hp with hp1 | hp2
      · have hτ_in : streamArrival 1 k w ∈ Set.Ioc a c :=
          ⟨(hI₁b p hp1).1.trans_lt hk.1, hk.2.trans (hI₁b p hp1).2⟩
        have hnotE1 : streamArrival 1 k w ∉ E₁ := fun hm ↦
          hτ_notE (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
        have hinf := (hI₁iff _ hτ_in hnotE1).mpr ⟨p, hp1, hk⟩
        obtain ⟨q, hq, hkq⟩ := (hI₃iff _ ⟨hτ_in.1, hτ_in.2.trans hcb⟩ hnotE3).mp hinf
        exact h q hq k hkq
      · have hτ_in : streamArrival 1 k w ∈ Set.Ioc c b :=
          ⟨(hI₂b p hp2).1.trans_lt hk.1, hk.2.trans (hI₂b p hp2).2⟩
        have hnotE2 : streamArrival 1 k w ∉ E₂ := fun hm ↦
          hτ_notE (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
        have hinf := (hI₂iff _ hτ_in hnotE2).mpr ⟨p, hp2, hk⟩
        obtain ⟨q, hq, hkq⟩ := (hI₃iff _ ⟨hac.trans_lt hτ_in.1, hτ_in.2⟩ hnotE3).mp hinf
        exact h q hq k hkq
  have hprob_eq :
      poissonStreamMeasure.real
          {w | ∀ p ∈ I₁ ++ I₂, ∀ k : ℕ, streamArrival 1 k w ∉ Set.Ioc p.1 p.2} =
        poissonStreamMeasure.real
          {w | ∀ p ∈ I₃, ∀ k : ℕ, streamArrival 1 k w ∉ Set.Ioc p.1 p.2} := by
    simp only [measureReal_def, measure_congr hae_eq]
  rw [poissonStreamMeasure_real_noArrival_sortedIoc one_pos _ hI₁₂_sorted,
    poissonStreamMeasure_real_noArrival_sortedIoc one_pos _ hI₃_sorted0] at hprob_eq
  have hexp_inj := Real.exp_injective hprob_eq
  rw [hI₁eq, hI₂eq, hI₃eq]
  simp only [List.map_append, List.sum_append] at hexp_inj
  linarith

/-- Sum of unit-slice occupation times equals the total occupation time on `[0, T]`. -/
theorem sum_boxOccInterval_unitSlices {d : ℕ} {n L : ℕ} (hnL : n ≤ L)
    {rate T : ℝ} (hT : 0 ≤ T) (u : Fin d → ℤ)
    {ω : ContactGraphicalSample (Fin d → ℤ)} (hfin : HasFiniteBoxArrivals d L rate T ω) :
    ∑ k ∈ Finset.range ⌈T⌉₊,
        boxOccInterval n L rate (k : ℝ) (min ((k : ℝ) + 1) T) u ω =
      boxOccInterval n L rate 0 T u ω := by
  have hgen : ∀ m : ℕ,
      ∑ k ∈ Finset.range m,
          boxOccInterval n L rate (min (k : ℝ) T) (min ((k : ℝ) + 1) T) u ω =
        boxOccInterval n L rate 0 (min (m : ℝ) T) u ω := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, min_eq_left hT]
      have hb := boxOccInterval_bounds n L rate (le_refl (0 : ℝ)) u ω
      linarith
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hfin_m : HasFiniteBoxArrivals d L rate (min ((m : ℝ) + 1) T) ω :=
        ⟨fun v hv ↦ let ⟨N, hN⟩ := hfin.1 v hv;
          ⟨N, fun k hk ↦ (min_le_right _ _).trans_lt (hN k hk)⟩,
         fun x hx y hy ↦ let ⟨N, hN⟩ := hfin.2 x hx y hy;
          ⟨N, fun k hk ↦ (min_le_right _ _).trans_lt (hN k hk)⟩⟩
      simpa only [Nat.cast_add, Nat.cast_one] using
        boxOccInterval_add hnL le_rfl (le_min (Nat.cast_nonneg m) hT)
          (min_le_min_right T (by linarith)) u hfin_m
  have hceil : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hmain := hgen ⌈T⌉₊
  rw [min_eq_right hceil] at hmain
  rw [← hmain]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : (k : ℝ) < T := by
    have hk' : k < ⌈T⌉₊ := Finset.mem_range.mp hk
    by_contra hge; push Not at hge
    have : ⌈T⌉₊ ≤ k := Nat.ceil_le.mpr hge
    omega
  rw [min_eq_left hk_lt.le]

end BoxOccupation

end

end

end ProbabilityTheory
