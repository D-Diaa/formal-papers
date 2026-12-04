module

public import PaperLib.Probability.Control.SemiMarkov.Decision

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Shifted SMDP Policies, Trajectory Shift Disintegration, and Discounted Bellman Evaluation

This module develops the dynamic-programming path-space calculus of countable-state semi-Markov
decision processes (SMDPs) built on `PaperLib.Probability.Control.SemiMarkov.Decision`. We define
the one-step shifted policy `smdpShiftedPolicy`, establish the Ionescu--Tulcea trajectory shift
disintegration for `(T_1, θ)` under `smdpTrajLaw`, define infinite-horizon and truncated expected
discounted costs together with the optimal value function, prove uniform-regularity non-explosion
and epoch-by-epoch discounted cost decompositions, and derive one-step Markov shift disintegrations
and stationary Bellman policy evaluation equations.

## Main declarations

* `PaperLib.ProbabilityTheory.smdpConsPrefix`, `PaperLib.ProbabilityTheory.smdpShiftedPolicy`,
  `PaperLib.ProbabilityTheory.IsSMDPPolicy.smdpShiftedPolicy`,
  `PaperLib.ProbabilityTheory.smdpShiftedPolicy_stationaryPolicy`: one-step shifted SMDP policies
  and stationarity invariance.
* `PaperLib.ProbabilityTheory.measurable_lintegral_smdpTrajLaw_shifted`,
  `PaperLib.ProbabilityTheory.lintegral_smdpTrajLaw_shift`: Borel measurability in the first
  sojourn time and one-step trajectory shift disintegration of `smdpTrajLaw`.
* `PaperLib.ProbabilityTheory.smdpCost`, `PaperLib.ProbabilityTheory.smdpTruncCost`,
  `PaperLib.ProbabilityTheory.smdpValue`, `PaperLib.ProbabilityTheory.IsOptimalSMDPPolicy`:
  infinite-horizon and truncated expected discounted costs, optimal value function, and policy
  optimality predicate.
* `PaperLib.ProbabilityTheory.integral_smdpTrajLaw_exp_neg_jumpEpoch_le_pow`,
  `PaperLib.ProbabilityTheory.smdp_laplace_contraction`,
  `PaperLib.ProbabilityTheory.ae_smdpTrajLaw_tendsto_jumpEpoch_atTop`,
  `PaperLib.ProbabilityTheory.smdpTrajLaw_tendsto_jumpEpoch_atTop`: geometric Laplace moment decay
  and almost-sure non-explosion under arbitrary history-dependent policies.
* `PaperLib.ProbabilityTheory.smdpCost_eq_tsum`,
  `PaperLib.ProbabilityTheory.smdpCost_eq_iSup_smdpTruncCost`,
  `PaperLib.ProbabilityTheory.tendsto_smdpTruncCost_smdpCost`: epoch-by-epoch decomposition and
  monotone truncation convergence of `smdpCost`.
* `PaperLib.ProbabilityTheory.smdpTruncCost_zero`, `PaperLib.ProbabilityTheory.smdpTruncCost_succ`,
  `PaperLib.ProbabilityTheory.smdpCost_eq_one_step`,
  `PaperLib.ProbabilityTheory.smdpTruncCost_stationary_zero`,
  `PaperLib.ProbabilityTheory.smdpTruncCost_stationary_succ`,
  `PaperLib.ProbabilityTheory.smdpCost_stationary_eq`: one-step shift disintegrations and
  stationary Bellman evaluation equations.

## References

* M. L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI `10.1002/9780470316887`.
* N. Limnios and G. Oprişan, *Semi-Markov Processes and Reliability*, Birkhäuser Boston (2001),
  DOI `10.1007/978-1-4612-0161-8`.
* Y. Huang and X. Guo, *Finite horizon semi-Markov decision processes with application to
  maintenance systems*, European Journal of Operational Research (2011), zbMATH `1237.90249`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Preorder Set _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

universe u

private lemma partialTraj_succ_self_apply {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : ∀ n : ℕ, Kernel (∀ k : Finset.Iic n, X k) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (b : ℕ) (p : ∀ k : Finset.Iic b, X k) :
    Kernel.partialTraj κ b (b + 1) p =
      (κ b p).map (fun c ↦ IicProdIoc b (b + 1) (p, MeasurableEquiv.piSingleton b c)) := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ measurable_IicProdIoc, Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply _ (MeasurableEquiv.piSingleton b).measurable]
  have hm_sec : Measurable (fun c : X (b + 1) ↦
      IicProdIoc b (b + 1) (p, MeasurableEquiv.piSingleton b c)) :=
    measurable_IicProdIoc.comp
      (measurable_const.prodMk (MeasurableEquiv.piSingleton b).measurable)
  ext s hs
  rw [Measure.map_apply measurable_IicProdIoc hs, Measure.map_apply hm_sec hs,
    Measure.prod_apply (measurable_IicProdIoc hs),
    lintegral_dirac' _ (measurable_measure_prodMk_left (measurable_IicProdIoc hs)),
    Measure.map_apply (MeasurableEquiv.piSingleton b).measurable
      (measurable_prodMk_left (measurable_IicProdIoc hs))]
  rfl

/-! ### 1. One-step shifted policy and trajectory shift disintegration -/

section ShiftDisintegration

section ShiftedPolicyDef

/-- Prepend an initial state-action pair `ia₀` and first sojourn duration `t₁` to a controlled
prefix through step `n`, producing a controlled prefix through step `n + 1`. -/
@[expose] def smdpConsPrefix {S α : Type u} {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ}
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) :
    ∀ k : Finset.Iic (n + 1), SMDPCoord adm k
  | ⟨0, _⟩ => ia₀
  | ⟨1, _⟩ => (t₁, p' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)
  | ⟨r + 2, hr⟩ =>
    p' ⟨r + 1, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ (Finset.mem_Iic.mp hr))⟩

theorem smdpConsPrefix_def {S α : Type u} {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ}
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) :
    smdpConsPrefix ia₀ t₁ p' = fun k ↦
      match k with
      | ⟨0, _⟩ => ia₀
      | ⟨1, _⟩ => (t₁, p' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩)
      | ⟨r + 2, hr⟩ =>
        p' ⟨r + 1, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ (Finset.mem_Iic.mp hr))⟩ := by
  ext ⟨(_ | _ | _), _⟩ <;> rfl

@[simp, grind =] theorem smdpConsPrefix_zero {S α : Type u} {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ}
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) (h0 : 0 ∈ Finset.Iic (n + 1)) :
    smdpConsPrefix ia₀ t₁ p' ⟨0, h0⟩ = ia₀ := by rfl

@[simp, grind =] theorem smdpConsPrefix_one {S α : Type u} {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ}
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) (h1 : 1 ∈ Finset.Iic (n + 1)) :
    smdpConsPrefix ia₀ t₁ p' ⟨1, h1⟩ = (t₁, p' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩) := by rfl

@[simp, grind =] theorem smdpConsPrefix_add_two {S α : Type u} {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ}
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) (r : ℕ) (hr : r + 2 ∈ Finset.Iic (n + 1)) :
    smdpConsPrefix ia₀ t₁ p' ⟨r + 2, hr⟩ =
      p' ⟨r + 1, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ (Finset.mem_Iic.mp hr))⟩ := by rfl

private def shiftPrefix {S α : Type u} {adm : S → Set α} (n : ℕ)
    (p : ∀ k : Finset.Iic (n + 1), SMDPCoord adm k) :
    ∀ k : Finset.Iic n, SMDPCoord adm k
  | ⟨0, _⟩ => (p ⟨1, Finset.mem_Iic.mpr (Nat.le_add_left 1 n)⟩).2
  | ⟨r + 1, hr⟩ =>
    p ⟨r + 2, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp hr) 1)⟩

private lemma shiftPrefix_smdpConsPrefix {S α : Type u} {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ}
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) :
    shiftPrefix n (smdpConsPrefix ia₀ t₁ p') = p' := by ext ⟨(_ | r), _⟩ <;> rfl

private lemma shiftPrefix_frestrictLe {S α : Type u} {adm : S → Set α}
    (n : ℕ) (ω : SMDPPath adm) :
    shiftPrefix n (Preorder.frestrictLe (n + 1) ω) = Preorder.frestrictLe n (smdpShift ω) := by
  ext ⟨(_ | r), _⟩ <;> rfl

private lemma smdpConsPrefix_IicProdIoc {S α : Type u} [MeasurableSpace S] [MeasurableSpace α]
    {adm : S → Set α} (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) (n : ℕ)
    (p' : ∀ k : Finset.Iic n, SMDPCoord adm k) (c : SMDPCoord adm (n + 2)) :
    IicProdIoc (n + 1) (n + 2)
        (smdpConsPrefix ia₀ t₁ p', MeasurableEquiv.piSingleton (n + 1) c) =
      smdpConsPrefix ia₀ t₁ (IicProdIoc n (n + 1) (p', MeasurableEquiv.piSingleton n c)) := by
  ext ⟨k, hk⟩
  rcases k with _ | _ | r
  · rfl
  · simp [IicProdIoc_def]
  · simp only [IicProdIoc_def, smdpConsPrefix_add_two]
    by_cases hr : r + 1 ≤ n
    · have hr2 : r + 2 ≤ n + 1 := Nat.add_le_add_right hr 1
      simp [hr, hr2]
    · have hr_eq : r = n := by have := Finset.mem_Iic.mp hk; omega
      subst hr_eq; simp [MeasurableEquiv.piSingleton]

@[fun_prop] theorem measurable_smdpConsPrefix {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α}
    (ia₀ : SMDPPair adm) (t₁ : ℝ≥0) {n : ℕ} :
    Measurable (smdpConsPrefix ia₀ t₁ (n := n)) := by
  rw [measurable_pi_iff]
  rintro ⟨(_ | _ | r), hk⟩
  · exact measurable_const
  · exact measurable_const.prodMk (measurable_pi_apply _)
  · exact measurable_pi_apply _

@[fun_prop] private lemma measurable_shiftPrefix {S α : Type u}
    [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α} (n : ℕ) :
    Measurable (shiftPrefix (adm := adm) n) := by
  rw [measurable_pi_iff]
  rintro ⟨(_ | r), hk⟩
  · exact measurable_snd.comp (measurable_pi_apply _)
  · exact measurable_pi_apply _

/-- One-step shifted policy `π^{(i, t_1, j)}` conditioned on starting at `(i, π 0 i)` and
transitioning to state `j` at sojourn time `t_1`. -/
def smdpShiftedPolicy {S α : Type u} {adm : S → Set α}
    (π : ∀ n : ℕ, SMDPHist adm n → α) (i : S) (t₁ : ℝ≥0) (j : S) :
    ∀ n : ℕ, SMDPHist adm n → α
  | 0, j₀ =>
    have := Classical.propDecidable (π 0 i ∈ adm i)
    have := Classical.propDecidable (j₀ = j)
    if h0 : π 0 i ∈ adm i then
      if j₀ = j then
        π 1 ((Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm
          ⟨i, π 0 i, h0⟩, (t₁, j))
      else π 0 j₀
    else π 0 j₀
  | m + 1, h' =>
    have := Classical.propDecidable (π 0 i ∈ adm i)
    have := Classical.propDecidable ((h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j)
    if h0 : π 0 i ∈ adm i then
      if (h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j then
        π (m + 2) (smdpConsPrefix ⟨i, π 0 i, h0⟩ t₁ h'.1, h'.2)
      else π (m + 1) h'
    else π (m + 1) h'

theorem smdpShiftedPolicy_def {S α : Type u} {adm : S → Set α}
    (π : ∀ n : ℕ, SMDPHist adm n → α) (i : S) (t₁ : ℝ≥0) (j : S) :
    smdpShiftedPolicy π i t₁ j = fun n ↦
      match n with
      | 0 => fun j₀ ↦
        have := Classical.propDecidable (π 0 i ∈ adm i)
        have := Classical.propDecidable (j₀ = j)
        if h0 : π 0 i ∈ adm i then
          if j₀ = j then
            π 1 ((Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm
              ⟨i, π 0 i, h0⟩, (t₁, j))
          else π 0 j₀
        else π 0 j₀
      | m + 1 => fun h' ↦
        have := Classical.propDecidable (π 0 i ∈ adm i)
        have := Classical.propDecidable ((h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j)
        if h0 : π 0 i ∈ adm i then
          if (h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j then
            π (m + 2) (smdpConsPrefix ⟨i, π 0 i, h0⟩ t₁ h'.1, h'.2)
          else π (m + 1) h'
        else π (m + 1) h' := by ext (_ | _) _ <;> rfl

/-- Evaluation of `smdpShiftedPolicy π i t₁ j 0 j` when `π 0 i ∈ adm i`. -/
theorem smdpShiftedPolicy_zero_eq_of_mem {S α : Type u} {adm : S → Set α}
    {π : ∀ n : ℕ, SMDPHist adm n → α} {i : S} (h0 : π 0 i ∈ adm i)
    (t₁ : ℝ≥0) (j : S) :
    smdpShiftedPolicy π i t₁ j 0 j =
      π 1 ((Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm
        ⟨i, π 0 i, h0⟩, (t₁, j)) := by
  dsimp only [smdpShiftedPolicy]
  rw [dite_eq_left h0, ite_eq_left rfl]

/-- Evaluation of `smdpShiftedPolicy π i t₁ j (m + 1) h'` when `π 0 i ∈ adm i` and the initial
state of `h'` equals `j`. -/
theorem smdpShiftedPolicy_succ_eq_of_mem {S α : Type u} {adm : S → Set α}
    {π : ∀ n : ℕ, SMDPHist adm n → α} {i : S} (h0 : π 0 i ∈ adm i)
    (t₁ : ℝ≥0) {j : S} {m : ℕ} {h' : SMDPHist adm (m + 1)}
    (hj : (h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j) :
    smdpShiftedPolicy π i t₁ j (m + 1) h' =
      π (m + 2) (smdpConsPrefix ⟨i, π 0 i, h0⟩ t₁ h'.1, h'.2) := by
  dsimp only [smdpShiftedPolicy]
  rw [dite_eq_left h0, ite_eq_left hj]

/-- Shifting a stationary policy `smdpStationaryPolicy adm f` by any `(i, t_1, j)` leaves it
unchanged. -/
@[simp, grind =] theorem smdpShiftedPolicy_stationaryPolicy {S α : Type u} (adm : S → Set α)
    (f : S → α) (i : S) (t₁ : ℝ≥0) (j : S) :
    smdpShiftedPolicy (smdpStationaryPolicy adm f) i t₁ j = smdpStationaryPolicy adm f := by
  classical
  ext n h'
  cases n with
  | zero =>
    by_cases h0 : f i ∈ adm i <;> by_cases hj : h' = j <;>
      simp [smdpShiftedPolicy, smdpStationaryPolicy_apply, h0, hj]
  | succ m =>
    by_cases h0 : f i ∈ adm i <;>
      by_cases hj : (h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j <;>
      simp [smdpShiftedPolicy, smdpStationaryPolicy_apply, h0, hj]

/-- If `π` is a valid SMDP policy, then its one-step shift `smdpShiftedPolicy π i t₁ j` is also a
valid SMDP policy. -/
theorem IsSMDPPolicy.smdpShiftedPolicy {S α : Type u}
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]
    {adm : S → Set α} {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π)
    (i : S) (t₁ : ℝ≥0) (j : S) :
    IsSMDPPolicy adm (PaperLib.ProbabilityTheory.smdpShiftedPolicy π i t₁ j) := by
  classical
  have h0 : π 0 i ∈ adm i := hπ.mem_adm 0 i
  refine (isSMDPPolicy_iff _ _).mpr ⟨fun n ↦ ?_, fun n h' ↦ ?_⟩
  · cases n with
    | zero =>
      have heq : PaperLib.ProbabilityTheory.smdpShiftedPolicy π i t₁ j 0 =
          Set.piecewise ({j} : Set S)
            (fun _ ↦ π 1 ((Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm
              ⟨i, π 0 i, h0⟩, (t₁, j)))
            (π 0) := by
        ext j₀
        dsimp only [PaperLib.ProbabilityTheory.smdpShiftedPolicy, Set.piecewise]
        rw [dite_eq_left h0]
        by_cases hj : j₀ = j <;> simp [hj]
      rw [heq]
      have hj_meas : MeasurableSet ({j} : Set S) := measurableSet_singleton j
      exact Measurable.piecewise hj_meas measurable_const (hπ.measurable 0)
    | succ m =>
      let firstSt : SMDPHist adm (m + 1) → S :=
        fun h' ↦ (h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state
      have hm_first : Measurable firstSt :=
        measurable_smdpPair_state.comp
          ((measurable_pi_apply (a := (⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩ :
            Finset.Iic m))).comp measurable_fst)
      have hE : MeasurableSet {h' : SMDPHist adm (m + 1) | firstSt h' = j} :=
        hm_first (measurableSet_singleton j)
      have heq : PaperLib.ProbabilityTheory.smdpShiftedPolicy π i t₁ j (m + 1) =
          Set.piecewise {h' | firstSt h' = j}
            (fun h' ↦ π (m + 2) (smdpConsPrefix ⟨i, π 0 i, h0⟩ t₁ h'.1, h'.2))
            (π (m + 1)) := by
        ext h'
        dsimp only [PaperLib.ProbabilityTheory.smdpShiftedPolicy, Set.piecewise, firstSt]
        rw [dite_eq_left h0]
        by_cases hj : (h'.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le m)⟩).state = j <;> simp [hj]
      rw [heq]
      exact Measurable.piecewise hE
        ((hπ.measurable (m + 2)).comp
          (((measurable_smdpConsPrefix _ _).comp measurable_fst).prodMk measurable_snd))
        (hπ.measurable (m + 1))
  · cases n with
    | zero =>
      dsimp only [PaperLib.ProbabilityTheory.smdpShiftedPolicy]
      rw [dite_eq_left h0]
      split_ifs with hj
      · subst hj
        exact hπ.mem_adm 1
          ((Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm ⟨i, π 0 i, h0⟩,
            (t₁, h'))
      · exact hπ.mem_adm 0 h'
    | succ m =>
      dsimp only [PaperLib.ProbabilityTheory.smdpShiftedPolicy]
      rw [dite_eq_left h0]
      split_ifs
      · exact hπ.mem_adm (m + 2) (smdpConsPrefix ⟨i, π 0 i, h0⟩ t₁ h'.1, h'.2)
      · exact hπ.mem_adm (m + 1) h'

end ShiftedPolicyDef

section PartialTrajZeroState

variable {S α : Type u} [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace α]

private lemma ae_partialTraj_zero_state_eq {adm : S → Set α}
    (κ' : ∀ m : ℕ, Kernel (∀ k : Finset.Iic m, SMDPCoord adm k) (SMDPCoord adm (m + 1)))
    [∀ m, IsMarkovKernel (κ' m)] (j : S) {a₁ : α} (ha₁ : a₁ ∈ adm j) (n : ℕ) :
    let u'₀ := (MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm
      ⟨j, a₁, ha₁⟩
    ∀ᵐ p' ∂(Kernel.partialTraj κ' 0 n u'₀),
      (p' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).state = j := by
  let e₀ := MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)
  let u'₀ := e₀.symm ⟨j, a₁, ha₁⟩
  change ∀ᵐ p' ∂(Kernel.partialTraj κ' 0 n u'₀),
      (p' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).state = j
  let proj : (∀ k : Finset.Iic n, SMDPCoord adm k) → S :=
    fun p' ↦ (p' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).state
  let proj₀ : (∀ k : Finset.Iic 0, SMDPCoord adm k) → S :=
    fun u ↦ (smdpPrefixLastPair u).state
  have hm_proj : Measurable proj :=
    measurable_smdpPair_state.comp
      (measurable_pi_apply (a := (⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ : Finset.Iic n)))
  have hm_proj₀ : Measurable proj₀ :=
    measurable_smdpPair_state.comp measurable_smdpPrefixLastPair
  have hcomp : proj = proj₀ ∘ Preorder.frestrictLe₂ (Nat.zero_le n) := rfl
  have hmap : (Kernel.partialTraj κ' 0 n u'₀).map proj = Measure.dirac j := by
    rw [hcomp, ← Measure.map_map hm_proj₀ (measurable_frestrictLe₂ (Nat.zero_le n)),
      Kernel.partialTraj_map_frestrictLe₂_apply, Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' hm_proj₀]
    rfl
  rw [ae_iff]
  change (Kernel.partialTraj κ' 0 n u'₀) (proj ⁻¹' {j})ᶜ = 0
  rw [prob_compl_eq_zero_iff (hm_proj (measurableSet_singleton j)),
    ← Measure.map_apply hm_proj (measurableSet_singleton j), hmap,
    Measure.dirac_apply' j (measurableSet_singleton j),
    Set.indicator_of_mem (Set.mem_singleton j), Pi.one_apply]

end PartialTrajZeroState

section StepOnePrefix

variable {S α : Type u} [MeasurableSpace S] [MeasurableSpace α]

private def stepOnePrefix {adm : S → Set α} {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) (t₁ : ℝ≥0) (j : S) :
    ∀ k : Finset.Iic 1, SMDPCoord adm k :=
  let ia₀ : SMDPPair adm := ⟨i, π 0 i, hπ.mem_adm 0 i⟩
  let u₀ := (Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm ia₀
  let ia₁ : SMDPPair adm := ⟨j, π 1 (u₀, (t₁, j)), hπ.mem_adm 1 (u₀, (t₁, j))⟩
  smdpConsPrefix ia₀ t₁
    ((MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm ia₁)

private lemma measurable_stepOnePrefix {adm : S → Set α} {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i j : S) :
    Measurable (fun t₁ : ℝ≥0 ↦ stepOnePrefix hπ i t₁ j) := by
  let ia₀ : SMDPPair adm := ⟨i, π 0 i, hπ.mem_adm 0 i⟩
  let u₀ := (Equiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)).symm ia₀
  rw [measurable_pi_iff]
  rintro ⟨(_ | _ | r), hk⟩
  · exact measurable_const
  · refine measurable_id.prodMk ?_
    exact measurable_smdpPair_mk measurable_const
      ((hπ.measurable 1).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
      (fun t₁ ↦ hπ.mem_adm 1 (u₀, (t₁, j)))
  · exfalso; have := Finset.mem_Iic.mp hk; omega

end StepOnePrefix

section ShiftLawProof

variable {S α : Type u} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

private lemma map_smdpShift_traj_one_eq_smdpTrajLaw {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π)
    (i : S) (t₁ : ℝ≥0) (j : S) :
    (Kernel.traj (hQ.smdpTrajKernelFamily hπ) 1 (stepOnePrefix hπ i t₁ j)).map smdpShift =
      hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t₁ j) j := by
  classical
  let κ := hQ.smdpTrajKernelFamily hπ
  let hπ' := hπ.smdpShiftedPolicy i t₁ j
  let κ' := hQ.smdpTrajKernelFamily hπ'
  let e₀ := MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)
  let ia₀ : SMDPPair adm := ⟨i, π 0 i, hπ.mem_adm 0 i⟩
  let u'₀ : ∀ k : Finset.Iic 0, SMDPCoord adm k :=
    e₀.symm ⟨j, smdpShiftedPolicy π i t₁ j 0 j, hπ'.mem_adm 0 j⟩
  have hx₁_eq : stepOnePrefix hπ i t₁ j = smdpConsPrefix ia₀ t₁ u'₀ := by
    dsimp only [stepOnePrefix, u'₀, e₀]
    congr 2
    exact SMDPPair.ext rfl (smdpShiftedPolicy_zero_eq_of_mem (hπ.mem_adm 0 i) t₁ j).symm
  have hcons_partial : ∀ n : ℕ,
      Kernel.partialTraj κ 1 (n + 1) (stepOnePrefix hπ i t₁ j) =
        (Kernel.partialTraj κ' 0 n u'₀).map (smdpConsPrefix ia₀ t₁) := by
    intro n
    induction n with
    | zero =>
      rw [Kernel.partialTraj_self, Kernel.partialTraj_self, Kernel.id_apply, Kernel.id_apply,
        Measure.map_dirac' (measurable_smdpConsPrefix ia₀ t₁), hx₁_eq]
    | succ n ih =>
      rw [Kernel.partialTraj_succ_eq_comp (Nat.le_add_left 1 n), Kernel.comp_apply, ih,
        Kernel.partialTraj_succ_eq_comp (Nat.zero_le n), Kernel.comp_apply]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
        lintegral_map (f := fun p ↦ Kernel.partialTraj κ (n + 1) (n + 2) p s)
          (Kernel.measurable_coe _ hs) (measurable_smdpConsPrefix ia₀ t₁),
        Measure.map_apply (measurable_smdpConsPrefix ia₀ t₁) hs,
        Measure.bind_apply ((measurable_smdpConsPrefix ia₀ t₁) hs)
          (Kernel.measurable _).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_partialTraj_zero_state_eq κ' j (hπ'.mem_adm 0 j) n] with p' hp'
      have hκ_eq : κ (n + 1) (smdpConsPrefix ia₀ t₁ p') = κ' n p' := by
        have hpair : smdpPrefixLastPair (smdpConsPrefix ia₀ t₁ p') = smdpPrefixLastPair p' := by
          cases n <;> rfl
        rw [hQ.smdpTrajKernelFamily_apply, hQ.smdpTrajKernelFamily_apply, hpair]
        congr 1
        funext tj
        ext : 1
        · rfl
        · exact SMDPPair.ext rfl
            (smdpShiftedPolicy_succ_eq_of_mem (hπ.mem_adm 0 i) t₁ (h' := (p', tj)) hp').symm
      have hpt_eq : Kernel.partialTraj κ (n + 1) (n + 2) (smdpConsPrefix ia₀ t₁ p') =
          (Kernel.partialTraj κ' n (n + 1) p').map (smdpConsPrefix ia₀ t₁) := by
        have hm_glue : Measurable
            (fun c : SMDPCoord adm (n + 1) ↦
              IicProdIoc n (n + 1) (p', MeasurableEquiv.piSingleton n c)) :=
          measurable_IicProdIoc.comp
            (measurable_const.prodMk (MeasurableEquiv.piSingleton n).measurable)
        rw [partialTraj_succ_self_apply, partialTraj_succ_self_apply, hκ_eq,
          Measure.map_map (measurable_smdpConsPrefix ia₀ t₁) hm_glue]
        congr 1
        funext c
        exact smdpConsPrefix_IicProdIoc ia₀ t₁ n p' c
      rw [hpt_eq, Measure.map_apply (measurable_smdpConsPrefix ia₀ t₁) hs]
  have htraj_eq : hQ.smdpTrajLaw hπ' j = Kernel.trajFun κ' 0 u'₀ := by
    rw [hQ.smdpTrajLaw_eq_traj_zero hπ' j]; rfl
  rw [htraj_eq]
  refine (MeasureTheory.isProjectiveLimit_nat_iff
      (Kernel.isProjectiveMeasureFamily_partialTraj κ' u'₀) _ |>.mpr
      fun n ↦ ?_).unique
    (Kernel.isProjectiveLimit_trajFun κ' 0 u'₀)
  have hcomp_shift : (Preorder.frestrictLe (π := SMDPCoord adm) n) ∘ smdpShift =
      shiftPrefix n ∘ Preorder.frestrictLe (n + 1) :=
    funext fun ω ↦ (shiftPrefix_frestrictLe n ω).symm
  rw [Measure.map_map (measurable_frestrictLe n) measurable_smdpShift, hcomp_shift,
    ← Measure.map_map (measurable_shiftPrefix n) (measurable_frestrictLe (n + 1)),
    Kernel.traj_map_frestrictLe_apply, hcons_partial n,
    Measure.map_map (measurable_shiftPrefix n) (measurable_smdpConsPrefix ia₀ t₁)]
  have hid : shiftPrefix n ∘ smdpConsPrefix ia₀ t₁ =
      (id : (∀ k : Finset.Iic n, SMDPCoord adm k) → _) :=
    funext fun p' ↦ shiftPrefix_smdpConsPrefix ia₀ t₁ p'
  rw [hid, Measure.map_id, MeasureTheory.inducedFamily_Iic]

/-- Measurability in the first sojourn time `t_1` of the shifted trajectory expectation
`t_1 ↦ ∫⁻ ω', Ψ(t_1, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t_1 j) j)`. -/
theorem measurable_lintegral_smdpTrajLaw_shifted {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π)
    (i j : S) {Ψ : ℝ≥0 × SMDPPath adm → ℝ≥0∞} (hΨ : Measurable Ψ) :
    Measurable (fun t₁ : ℝ≥0 ↦
      ∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t₁ j) j)) := by
  let η : Kernel ℝ≥0 (SMDPPath adm) :=
    (Kernel.traj (hQ.smdpTrajKernelFamily hπ) 1).comap (fun t₁ ↦ stepOnePrefix hπ i t₁ j)
      (measurable_stepOnePrefix hπ i j)
  have heq : (fun t₁ : ℝ≥0 ↦
        ∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t₁ j) j)) =
      (fun t₁ : ℝ≥0 ↦ ∫⁻ ω, Ψ (t₁, smdpShift ω) ∂(η t₁)) := by
    ext t₁
    rw [← map_smdpShift_traj_one_eq_smdpTrajLaw hQ hπ i t₁ j,
      lintegral_map (f := fun ω' ↦ Ψ (t₁, ω'))
        (hΨ.comp (measurable_const.prodMk measurable_id)) measurable_smdpShift]
    rfl
  rw [heq]
  have hm_prod : Measurable (fun p : ℝ≥0 × SMDPPath adm ↦ Ψ (p.1, smdpShift p.2)) :=
    hΨ.comp (measurable_fst.prodMk (measurable_smdpShift.comp measurable_snd))
  exact hm_prod.lintegral_kernel_prod_right

/-- **One-step trajectory shift disintegration** (`ℙ_i^π` law of `(T_1, θ)`): for any jointly
measurable `Ψ : ℝ≥0 × SMDPPath adm → ℝ≥0∞`, `t_1 ↦ 𝔼_j^{π^{(i, t_1, j)}}[Ψ(t_1, ·)]` is Borel
measurable and its integral against `Q(dt_1, j | i, π 0 i)` summed over `j : S` equals
`𝔼_i^π[Ψ(T_1, θ)]`. -/
theorem lintegral_smdpTrajLaw_shift {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π)
    (i : S) {Ψ : ℝ≥0 × SMDPPath adm → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (smdpSojourn 1 ω, smdpShift ω) ∂(hQ.smdpTrajLaw hπ i) =
      ∑' j : S, ∫⁻ t₁ : ℝ≥0,
        (∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t₁ j) j))
        ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).sojournMeasure j i) := by
  let κ := hQ.smdpTrajKernelFamily hπ
  let e₀ := MeasurableEquiv.piUnique (fun k : Finset.Iic 0 ↦ SMDPCoord adm k.1)
  let ia₀ : SMDPPair adm := ⟨i, π 0 i, hπ.mem_adm 0 i⟩
  let u₀ := e₀.symm ia₀
  let G : (∀ k : Finset.Iic 1, SMDPCoord adm k) × SMDPPath adm → ℝ≥0∞ :=
    fun p ↦ Ψ ((p.1 ⟨1, Finset.mem_Iic.mpr le_rfl⟩).1, smdpShift p.2)
  have hG : Measurable G :=
    hΨ.comp ((measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
      (measurable_smdpShift.comp measurable_snd))
  have hm_pair_id : Measurable (fun ω : SMDPPath adm ↦ (Preorder.frestrictLe 1 ω, ω)) :=
    (measurable_frestrictLe 1).prodMk measurable_id
  have hlhs : ∫⁻ ω, Ψ (smdpSojourn 1 ω, smdpShift ω) ∂(hQ.smdpTrajLaw hπ i) =
      ∫⁻ y, (∫⁻ ω, G (y, ω) ∂(Kernel.traj κ 1 y)) ∂(Kernel.partialTraj κ 0 1 u₀) := by
    rw [hQ.smdpTrajLaw_eq_traj_zero hπ i]
    change ∫⁻ ω, G (Preorder.frestrictLe 1 ω, ω) ∂(Kernel.traj κ 0 u₀) = _
    rw [← lintegral_map (f := G) hG hm_pair_id,
      ← Kernel.partialTraj_compProd_traj (Nat.zero_le 1) u₀,
      Measure.lintegral_compProd hG]
  have hpt : Kernel.partialTraj κ 0 1 u₀ =
      ((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).stepKernel i).map
        (fun tj : ℝ≥0 × S ↦ stepOnePrefix hπ i tj.1 tj.2) := by
    rw [partialTraj_succ_self_apply κ 0 u₀, hQ.smdpTrajKernelFamily_apply hπ 0 u₀]
    have hu₀ : smdpPrefixLastPair u₀ = ia₀ := rfl
    rw [hu₀]
    have hm1 : Measurable (fun c : SMDPCoord adm 1 ↦
        IicProdIoc 0 1 (u₀, MeasurableEquiv.piSingleton 0 c)) :=
      measurable_IicProdIoc.comp
        (measurable_const.prodMk (MeasurableEquiv.piSingleton 0).measurable)
    have hm2 : Measurable (fun tj : ℝ≥0 × S ↦
        (tj.1, (⟨tj.2, π 1 (u₀, tj), hπ.mem_adm 1 (u₀, tj)⟩ : SMDPPair adm))) :=
      measurable_fst.prodMk
        (measurable_smdpPair_mk measurable_snd
          ((hπ.measurable 1).comp (measurable_const.prodMk measurable_id))
          (fun tj ↦ hπ.mem_adm 1 (u₀, tj)))
    rw [Measure.map_map hm1 hm2]
    congr 1
    funext ⟨t₁, j⟩ ⟨k, hk⟩
    rcases k with _ | _ | r
    · rfl
    · dsimp only [IicProdIoc_def, MeasurableEquiv.piSingleton, stepOnePrefix, smdpConsPrefix_one]
      congr 1
    · exfalso; have := Finset.mem_Iic.mp hk; omega
  have hm_step : Measurable (fun tj : ℝ≥0 × S ↦ stepOnePrefix hπ i tj.1 tj.2) := by
    rw [measurable_pi_iff]
    rintro ⟨(_ | _ | r), hk⟩
    · exact measurable_const
    · exact measurable_fst.prodMk
        (measurable_smdpPair_mk measurable_snd
          ((hπ.measurable 1).comp (measurable_const.prodMk measurable_id))
          (fun tj ↦ hπ.mem_adm 1 (u₀, tj)))
    · exfalso; have := Finset.mem_Iic.mp hk; omega
  have hm_inner : Measurable
      (fun y : (∀ k : Finset.Iic 1, SMDPCoord adm k) ↦ ∫⁻ ω, G (y, ω) ∂(Kernel.traj κ 1 y)) :=
    hG.lintegral_kernel_prod_right
  rw [hlhs, hpt, lintegral_map hm_inner hm_step]
  have hcongr_tj : ∀ tj : ℝ≥0 × S,
      ∫⁻ ω, G (stepOnePrefix hπ i tj.1 tj.2, ω)
          ∂(Kernel.traj κ 1 (stepOnePrefix hπ i tj.1 tj.2)) =
        ∫⁻ ω', Ψ (tj.1, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i tj.1 tj.2) tj.2) := by
    rintro ⟨t₁, j⟩
    change ∫⁻ ω, Ψ (t₁, smdpShift ω) ∂(Kernel.traj κ 1 (stepOnePrefix hπ i t₁ j)) =
      ∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t₁ j) j)
    rw [← map_smdpShift_traj_one_eq_smdpTrajLaw hQ hπ i t₁ j,
      lintegral_map (f := fun ω' ↦ Ψ (t₁, ω'))
        (hΨ.comp (measurable_const.prodMk measurable_id)) measurable_smdpShift]
  simp_rw [hcongr_tj]
  have hm_F : Measurable (fun tj : ℝ≥0 × S ↦
      ∫⁻ ω', Ψ (tj.1, ω') ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i tj.1 tj.2) tj.2)) :=
    measurable_from_prod_countable_left fun j ↦
      measurable_lintegral_smdpTrajLaw_shifted hQ hπ i j hΨ
  rw [(IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).stepKernel_def, lintegral_sum_measure]
  congr 1 with j
  rw [lintegral_prod _ hm_F.aemeasurable]
  simp only [lintegral_dirac]

end ShiftLawProof

end ShiftDisintegration

/-! ### 2. Discounted costs, policy non-explosion, and Bellman evaluation -/

section DiscountedCostsAndBellmanEvaluation

private lemma integral_Ico_exp_neg_mul {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ t in Set.Ico a b, Real.exp (-β * t) =
      (Real.exp (-β * a) - Real.exp (-β * b)) / β := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun s ↦ -Real.exp (-β * s) / β) (Real.exp (-β * x)) x := by
    intro x
    have h1 : HasDerivAt (fun s ↦ -β * s) (-β) x := by simpa using (hasDerivAt_id x).const_mul (-β)
    convert h1.exp.neg.div_const β using 1; field_simp [hβ.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc] at hftc
  rw [hftc]; ring

section PathIntegrabilityAux

variable {S α : Type u} [MeasurableSpace S] [MeasurableSpace α] {adm : S → Set α}

private lemma integrable_smdp_exp_neg_jumpEpoch {μ : Measure (SMDPPath adm)} [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Integrable (fun ω : SMDPPath adm ↦ Real.exp (-β * (smdpJumpEpoch n ω : ℝ))) μ := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul
        (measurable_coe_nnreal_real.comp (measurable_smdpJumpEpoch n)))).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (smdpJumpEpoch n ω).coe_nonneg

private lemma measurableSet_tendsto_smdpJumpEpoch_atTop :
    MeasurableSet
      {ω : SMDPPath adm | Tendsto (fun n : ℕ ↦ (smdpJumpEpoch n ω : ℝ)) atTop atTop} := by
  have heq : {ω : SMDPPath adm |
        Tendsto (fun n : ℕ ↦ (smdpJumpEpoch n ω : ℝ)) atTop atTop} =
      ⋂ M : ℕ, ⋃ n : ℕ, {ω | (M : ℝ) ≤ (smdpJumpEpoch n ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun ht M ↦ ((tendsto_atTop.mp ht) (M : ℝ)).exists, fun hall ↦ tendsto_atTop.mpr ?_⟩
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    obtain ⟨n, hn⟩ := hall M
    exact eventually_atTop.mpr ⟨n, fun m hm ↦
      (hM.trans hn).trans (NNReal.coe_le_coe.mpr (monotone_smdpJumpEpoch ω hm))⟩
  rw [heq]
  exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_le measurable_const
      (measurable_coe_nnreal_real.comp (measurable_smdpJumpEpoch n))

end PathIntegrabilityAux

section CostAndEvaluation

variable {S α : Type u} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Infinite-horizon expected discounted cost
`U^π(i) = 𝔼_i^π[∫_{[0, ∞)} e^{-β t} c(X(t), A(t)) dt] ∈ ℝ≥0∞`. -/
def smdpCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ),
    ENNReal.ofReal (Real.exp (-β * t) *
      c (smdpContinuousState ω t.toNNReal) (smdpContinuousAction ω t.toNNReal)))
    ∂(hQ.smdpTrajLaw hπ i)

theorem smdpCost_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    smdpCost hQ c β hπ i =
      ∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ),
        ENNReal.ofReal (Real.exp (-β * t) *
          c (smdpContinuousState ω t.toNNReal) (smdpContinuousAction ω t.toNNReal)))
        ∂(hQ.smdpTrajLaw hπ i) := by rfl

/-- Truncated `(N + 1)`-epoch expected discounted cost `U_N^π(i) ∈ ℝ≥0∞` summing over jump epochs
`m = 0, ..., N`. -/
def smdpTruncCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (N : ℕ) (i : S) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (N + 1),
    ∫⁻ ω, ENNReal.ofReal
      (((Real.exp (-β * (smdpJumpEpoch m ω : ℝ)) -
          Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) / β) *
        c (smdpState m ω) (smdpAction m ω)) ∂(hQ.smdpTrajLaw hπ i)

theorem smdpTruncCost_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (N : ℕ) (i : S) :
    smdpTruncCost hQ c β hπ N i =
      ∑ m ∈ Finset.range (N + 1),
        ∫⁻ ω, ENNReal.ofReal
          (((Real.exp (-β * (smdpJumpEpoch m ω : ℝ)) -
              Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) / β) *
            c (smdpState m ω) (smdpAction m ω)) ∂(hQ.smdpTrajLaw hπ i) := by rfl

/-- Policy congruence for `smdpCost`. -/
theorem smdpCost_congr_policy {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {π₁ π₂ : ∀ n : ℕ, SMDPHist adm n → α} (h : π₁ = π₂)
    (hπ₁ : IsSMDPPolicy adm π₁) (hπ₂ : IsSMDPPolicy adm π₂) (i : S) :
    smdpCost hQ c β hπ₁ i = smdpCost hQ c β hπ₂ i := by subst h; rfl

/-- Policy congruence for `smdpTruncCost`. -/
theorem smdpTruncCost_congr_policy {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {π₁ π₂ : ∀ n : ℕ, SMDPHist adm n → α} (h : π₁ = π₂)
    (hπ₁ : IsSMDPPolicy adm π₁) (hπ₂ : IsSMDPPolicy adm π₂) (N : ℕ) (i : S) :
    smdpTruncCost hQ c β hπ₁ N i = smdpTruncCost hQ c β hπ₂ N i := by subst h; rfl

/-- Monotonicity of `N ↦ smdpTruncCost hQ c β hπ N i`. -/
theorem monotone_smdpTruncCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    Monotone (fun N : ℕ ↦ smdpTruncCost hQ c β hπ N i) :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [smdpTruncCost_def hQ c β hπ (N + 1) i, Finset.sum_range_succ, ← smdpTruncCost_def]
    exact le_self_add

/-- Optimal infinite-horizon discounted value function
`U^*(i) = ⨅ (π) (hπ : IsSMDPPolicy adm π), smdpCost hQ c β hπ i ∈ ℝ≥0∞`. -/
def smdpValue {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) (i : S) : ℝ≥0∞ :=
  ⨅ (π : ∀ n : ℕ, SMDPHist adm n → α) (hπ : IsSMDPPolicy adm π), smdpCost hQ c β hπ i

theorem smdpValue_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    (c : S → α → ℝ) (β : ℝ) (i : S) :
    smdpValue hQ c β i =
      ⨅ (π : ∀ n : ℕ, SMDPHist adm n → α) (hπ : IsSMDPPolicy adm π), smdpCost hQ c β hπ i := by
  rfl

/-- Every admissible policy `π` has expected discounted cost at least `smdpValue`. -/
theorem smdpValue_le_smdpCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ) {π : ∀ n : ℕ, SMDPHist adm n → α}
    (hπ : IsSMDPPolicy adm π) (i : S) :
    smdpValue hQ c β i ≤ smdpCost hQ c β hπ i := by
  exact iInf₂_le π hπ

/-- Optimality predicate for an SMDP policy `π`: `π` attains `smdpValue` at every starting state
`i : S`. -/
def IsOptimalSMDPPolicy {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) : Prop :=
  ∀ i : S, smdpCost hQ c β hπ i = smdpValue hQ c β i

theorem isOptimalSMDPPolicy_def {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) :
    IsOptimalSMDPPolicy hQ c β hπ = ∀ i : S, smdpCost hQ c β hπ i = smdpValue hQ c β i := by rfl

@[grind =] theorem isOptimalSMDPPolicy_iff {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) (β : ℝ)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) :
    IsOptimalSMDPPolicy hQ c β hπ ↔ ∀ i : S, smdpCost hQ c β hπ i = smdpValue hQ c β i := by
  exact Iff.rfl

/-- **Policy geometric moment decay**: under uniform positive-sojourn regularity
`∀ k, ∀ a ∈ adm k, ∑' j, Q δ j k a ≤ 1 - ε`, every policy `π` satisfies
`𝔼_i^π[e^{-β S_n}] ≤ (1 - ε + ε * e^{-β δ})^n`. -/
theorem integral_smdpTrajLaw_exp_neg_jumpEpoch_le_pow {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    {δ : ℝ≥0} {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ k, ∀ a ∈ adm k, ∑' j : S, Q δ j k a ≤ 1 - ε)
    {β : ℝ} (hβ : 0 < β) {π : ∀ m : ℕ, SMDPHist adm m → α}
    (hπ : IsSMDPPolicy adm π) (i : S) (n : ℕ) :
    ∫ ω, Real.exp (-β * (smdpJumpEpoch n ω : ℝ)) ∂(hQ.smdpTrajLaw hπ i) ≤
      (1 - ε + ε * Real.exp (-β * (δ : ℝ))) ^ n := by
  let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
  have hε₁ : ε ≤ 1 := by
    have h0 : 0 ≤ ∑' j : S, Q δ j i (π 0 i) :=
      tsum_nonneg fun j ↦
        smdpRow_apply Q i (π 0 i) δ j i ▸ (hQ.row i (hπ.mem_adm 0 i)).nonneg δ j i
    linarith [hreg i (π 0 i) (hπ.mem_adm 0 i)]
  have hγ0 : 0 ≤ γ := (semiMarkovContraction_pos_of_le_one δ hε hε₁ β).le
  suffices hlint : ∀ (m : ℕ) {π' : ∀ k : ℕ, SMDPHist adm k → α} (hπ' : IsSMDPPolicy adm π')
      (k : S),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-β * (smdpJumpEpoch m ω : ℝ)))
          ∂(hQ.smdpTrajLaw hπ' k) ≤ ENNReal.ofReal (γ ^ m) by
    have hl := hlint n hπ i
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_smdp_exp_neg_jumpEpoch hβ.le n)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hl
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hγ0 n)).mp hl
  intro m
  induction m with
  | zero => intro π' hπ' k; simp
  | succ m ih =>
    intro π' hπ' k
    have hm_epoch : Measurable (fun ω' : SMDPPath adm ↦
        ENNReal.ofReal (Real.exp (-β * (smdpJumpEpoch m ω' : ℝ)))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (measurable_coe_nnreal_real.comp (measurable_smdpJumpEpoch m)))).ennreal_ofReal
    let Ψ : ℝ≥0 × SMDPPath adm → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (-β * (p.1 : ℝ))) *
        ENNReal.ofReal (Real.exp (-β * (smdpJumpEpoch m p.2 : ℝ)))
    have hΨ : Measurable Ψ :=
      (by fun_prop : Measurable fun p : ℝ≥0 × SMDPPath adm ↦
        ENNReal.ofReal (Real.exp (-β * (p.1 : ℝ)))).mul (hm_epoch.comp measurable_snd)
    have hrew : ∀ ω : SMDPPath adm,
        ENNReal.ofReal (Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) =
          Ψ (smdpSojourn 1 ω, smdpShift ω) := fun ω ↦ by
      rw [smdpJumpEpoch_succ_eq_sojourn_one_add_shift, NNReal.coe_add, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [hrew]
    rw [lintegral_smdpTrajLaw_shift hQ hπ' k hΨ]
    have hstep_j : ∀ j : S,
        ∫⁻ t₁ : ℝ≥0, (∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ'.smdpShiftedPolicy k t₁ j) j))
            ∂((IsSMDPKernel.row hQ k (hπ'.mem_adm 0 k)).sojournMeasure j k) ≤
          ENNReal.ofReal (smdpLaplace hQ β j k (hπ'.mem_adm 0 k)) *
            ENNReal.ofReal (γ ^ m) := fun j ↦ by
      have hinner : ∀ t₁ : ℝ≥0,
          ∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ'.smdpShiftedPolicy k t₁ j) j) ≤
            ENNReal.ofReal (Real.exp (-β * (t₁ : ℝ))) * ENNReal.ofReal (γ ^ m) := fun t₁ ↦ by
        dsimp only [Ψ]
        rw [lintegral_const_mul _ hm_epoch]
        exact mul_le_mul_right (ih (hπ'.smdpShiftedPolicy k t₁ j) j) _
      refine (lintegral_mono hinner).trans_eq ?_
      rw [lintegral_mul_const _ (by fun_prop),
        lintegral_sojournMeasure_exp_eq_ofReal_smdpLaplace hQ hβ.le j k (hπ'.mem_adm 0 k)]
    calc
      ∑' j : S, ∫⁻ t₁ : ℝ≥0,
            (∫⁻ ω', Ψ (t₁, ω') ∂(hQ.smdpTrajLaw (hπ'.smdpShiftedPolicy k t₁ j) j))
            ∂((IsSMDPKernel.row hQ k (hπ'.mem_adm 0 k)).sojournMeasure j k)
          ≤ ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j k (hπ'.mem_adm 0 k)) *
              ENNReal.ofReal (γ ^ m) := tsum_le_tsum hstep_j
      _ = (∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j k (hπ'.mem_adm 0 k))) *
            ENNReal.ofReal (γ ^ m) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' j : S, smdpLaplace hQ β j k (hπ'.mem_adm 0 k)) *
            ENNReal.ofReal (γ ^ m) := by
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun j ↦ smdpLaplace_nonneg hQ β j k (hπ'.mem_adm 0 k))
              (summable_smdpLaplace hQ hβ.le k (hπ'.mem_adm 0 k))]
      _ ≤ ENNReal.ofReal γ * ENNReal.ofReal (γ ^ m) :=
            mul_le_mul_left
              (ENNReal.ofReal_le_ofReal
                (tsum_smdpLaplace_le_contraction hQ hreg hβ k (hπ'.mem_adm 0 k))) _
      _ = ENNReal.ofReal (γ ^ (m + 1)) := by
            rw [← ENNReal.ofReal_mul hγ0, pow_succ, mul_comm]

/-- Combined SMDP Laplace contraction package on a nonempty state space with nonempty admissible
action sets. -/
theorem smdp_laplace_contraction [Nonempty S] {adm : S → Set α}
    (hadm : ∀ i, (adm i).Nonempty) {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q)
    {δ : ℝ≥0} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ i, ∀ a ∈ adm i, ∑' j : S, Q δ j i a ≤ 1 - ε) {β : ℝ} (hβ : 0 < β) :
    let γ := 1 - ε + ε * Real.exp (-β * (δ : ℝ))
    0 < γ ∧ γ < 1 ∧
      (∀ (i : S) {a : α} (ha : a ∈ adm i), ∑' j, smdpLaplace hQ β j i ha ≤ γ) ∧
      ∀ {π : ∀ m : ℕ, SMDPHist adm m → α} (hπ : IsSMDPPolicy adm π) (i : S) (n : ℕ),
        ∫ ω, Real.exp (-β * (smdpJumpEpoch n ω : ℝ)) ∂(hQ.smdpTrajLaw hπ i) ≤ γ ^ n := by
  obtain ⟨i₀⟩ := ‹Nonempty S›
  obtain ⟨a₀, ha₀⟩ := hadm i₀
  have h0 : 0 ≤ ∑' j : S, Q δ j i₀ a₀ :=
    tsum_nonneg fun j ↦ smdpRow_apply Q i₀ a₀ δ j i₀ ▸ (hQ.row i₀ ha₀).nonneg δ j i₀
  exact ⟨semiMarkovContraction_pos_of_le_one δ hε (by linarith [hreg i₀ a₀ ha₀]) β,
    semiMarkovContraction_lt_one hδ hε hβ,
    fun i _ ha ↦ tsum_smdpLaplace_le_contraction hQ hreg hβ i ha,
    fun hπ i n ↦ integral_smdpTrajLaw_exp_neg_jumpEpoch_le_pow hQ hε hreg hβ hπ i n⟩

/-- **Policy almost-sure non-explosion** (filter form): under `IsRegularSMDPKernel adm Q`, for
every policy `π` and starting state `i`, `S_n(ω) → +∞` `hQ.smdpTrajLaw hπ i`-almost everywhere. -/
theorem ae_smdpTrajLaw_tendsto_jumpEpoch_atTop {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    ∀ᵐ ω ∂(hQ.smdpTrajLaw hπ i),
      Tendsto (fun n : ℕ ↦ (smdpJumpEpoch n ω : ℝ)) atTop atTop := by
  obtain ⟨δ, hδ, ε, hε, hle⟩ := (isRegularSMDPKernel_iff _ _).mp hreg
  let γ := 1 - ε + ε * Real.exp (-1 * (δ : ℝ))
  have hε₁ : ε ≤ 1 := by
    have h0 : 0 ≤ ∑' j : S, Q δ j i (π 0 i) :=
      tsum_nonneg fun j ↦
        smdpRow_apply Q i (π 0 i) δ j i ▸ (hQ.row i (hπ.mem_adm 0 i)).nonneg δ j i
    linarith [hle i (π 0 i) (hπ.mem_adm 0 i)]
  have hγ0 : 0 ≤ γ := (semiMarkovContraction_pos_of_le_one δ hε hε₁ 1).le
  have hγ1 : γ < 1 := semiMarkovContraction_lt_one hδ hε zero_lt_one
  let A : ℕ → Set (SMDPPath adm) := fun M ↦
    ⋂ n : ℕ, {ω | (smdpJumpEpoch n ω : ℝ) ≤ (M : ℝ)}
  have hA_meas : ∀ M : ℕ, MeasurableSet (A M) := fun M ↦
    MeasurableSet.iInter fun n ↦
      measurableSet_le (measurable_coe_nnreal_real.comp (measurable_smdpJumpEpoch n))
        measurable_const
  have hA_null : ∀ M : ℕ, hQ.smdpTrajLaw hπ i (A M) = 0 := fun M ↦ by
    have hreal_le : ∀ n : ℕ,
        Real.exp (-(M : ℝ)) * (hQ.smdpTrajLaw hπ i).real (A M) ≤ γ ^ n := fun n ↦ by
      have hint_n := integrable_smdp_exp_neg_jumpEpoch (μ := hQ.smdpTrajLaw hπ i) zero_le_one n
      have hset_le : ∫ _ in A M, Real.exp (-(M : ℝ)) ∂(hQ.smdpTrajLaw hπ i) ≤
          ∫ ω in A M, Real.exp (-1 * (smdpJumpEpoch n ω : ℝ)) ∂(hQ.smdpTrajLaw hπ i) := by
        refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top _ _).ne))
          hint_n.integrableOn (hA_meas M) fun ω hω ↦ ?_
        have hωn : (smdpJumpEpoch n ω : ℝ) ≤ (M : ℝ) := (Set.mem_iInter.mp hω) n
        exact Real.exp_le_exp.mpr (by linarith)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hset_le
      exact (hset_le.trans (setIntegral_le_integral hint_n
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))).trans
        (integral_smdpTrajLaw_exp_neg_jumpEpoch_le_pow hQ hε hle zero_lt_one hπ i n)
    have hlim : Real.exp (-(M : ℝ)) * (hQ.smdpTrajLaw hπ i).real (A M) ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1)
        (Eventually.of_forall hreal_le)
    have hreal_zero : (hQ.smdpTrajLaw hπ i).real (A M) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlim (Real.exp_pos _)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (h := (measure_lt_top _ _).ne)).mp hreal_zero
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hA_null)
  have hbdd : ¬ ∀ b : ℝ, ∃ n : ℕ, b ≤ (smdpJumpEpoch n ω : ℝ) := fun hall ↦
    hω <| tendsto_atTop.mpr fun b ↦
      let ⟨n, hn⟩ := hall b
      eventually_atTop.mpr ⟨n, fun m hm ↦
        hn.trans (NNReal.coe_le_coe.mpr (monotone_smdpJumpEpoch ω hm))⟩
  push Not at hbdd
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨M, hM⟩ := exists_nat_ge b
  exact Set.mem_iUnion.mpr ⟨M, Set.mem_iInter.mpr fun n ↦ (hb n).le.trans hM⟩

/-- **Policy almost-sure non-explosion** (probability-one form): under `IsRegularSMDPKernel adm Q`,
`ℙ_i^π(lim_{n → ∞} S_n = +∞) = 1`. -/
theorem smdpTrajLaw_tendsto_jumpEpoch_atTop {adm : S → Set α}
    {Q : ℝ≥0 → S → S → α → ℝ} (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    hQ.smdpTrajLaw hπ i
      {ω | Tendsto (fun n : ℕ ↦ (smdpJumpEpoch n ω : ℝ)) atTop atTop} = 1 := by
  rw [← prob_compl_eq_zero_iff (measurableSet_tendsto_smdpJumpEpoch_atTop (adm := adm))]
  exact ae_iff.mp (ae_smdpTrajLaw_tendsto_jumpEpoch_atTop hQ hreg hπ i)

private lemma measurable_epochCostTerm {adm : S → Set α} (c : S → α → ℝ) (β : ℝ) (m : ℕ) :
    Measurable (fun ω : SMDPPath adm ↦
      ENNReal.ofReal
        (((Real.exp (-β * (smdpJumpEpoch m ω : ℝ)) -
            Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) / β) *
          c (smdpState m ω) (smdpAction m ω))) := by
  have hm_c : Measurable (fun ia : SMDPPair adm ↦ c ia.state ia.action) := Measurable.of_discrete
  have hm_cm : Measurable (fun ω : SMDPPath adm ↦ c (smdpState m ω) (smdpAction m ω)) :=
    hm_c.comp (measurable_smdpPair_mk (measurable_smdpState m) (measurable_smdpAction m)
      (fun ω ↦ smdpAction_mem_adm m ω))
  exact (((((Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_smdpJumpEpoch m)))).sub
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul
        (measurable_coe_nnreal_real.comp (measurable_smdpJumpEpoch (m + 1)))))).div_const β).mul
    hm_cm).ennreal_ofReal)

/-- **Epoch-by-epoch discounted cost decomposition**: under uniform regularity, positive discount
`0 < β`, and nonnegative admissible cost rates `0 ≤ c i a`, `smdpCost` decomposes into the series
of single-epoch discounted expected costs. -/
theorem smdpCost_eq_tsum {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    smdpCost hQ c β hπ i =
      ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal
        (((Real.exp (-β * (smdpJumpEpoch m ω : ℝ)) -
            Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) / β) *
          c (smdpState m ω) (smdpAction m ω)) ∂(hQ.smdpTrajLaw hπ i) := by
  classical
  rw [smdpCost_def]
  have hae : ∀ᵐ ω ∂(hQ.smdpTrajLaw hπ i),
      ∫⁻ t in Set.Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-β * t) *
            c (smdpContinuousState ω t.toNNReal) (smdpContinuousAction ω t.toNNReal)) =
        ∑' m : ℕ, ENNReal.ofReal
          (((Real.exp (-β * (smdpJumpEpoch m ω : ℝ)) -
              Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) / β) *
            c (smdpState m ω) (smdpAction m ω)) := by
    filter_upwards [ae_smdpTrajLaw_tendsto_jumpEpoch_atTop hQ hreg hπ i] with ω hω
    let I : ℕ → Set ℝ := fun m ↦
      Set.Ico (smdpJumpEpoch m ω : ℝ) (smdpJumpEpoch (m + 1) ω : ℝ)
    have hI_meas : ∀ m : ℕ, MeasurableSet (I m) := fun _ ↦ measurableSet_Ico
    have hI_disj : Pairwise (Disjoint on I) := by
      intro m n hmn
      wlog hlt : m < n generalizing m n
      · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
      refine Set.disjoint_left.mpr fun t htm htn ↦ ?_
      have hle : (smdpJumpEpoch (m + 1) ω : ℝ) ≤ (smdpJumpEpoch n ω : ℝ) :=
        NNReal.coe_le_coe.mpr (monotone_smdpJumpEpoch ω (Nat.succ_le_of_lt hlt))
      linarith [htm.2, htn.1]
    have hI_union : (⋃ m : ℕ, I m) = Set.Ici (0 : ℝ) := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, I]
      refine ⟨fun ⟨m, hm, _⟩ ↦ (smdpJumpEpoch m ω).coe_nonneg.trans hm, fun ht0 ↦ ?_⟩
      have hex : ∃ k : ℕ, t < (smdpJumpEpoch k ω : ℝ) := by
        obtain ⟨k, hk⟩ := ((tendsto_atTop.mp hω) (t + 1)).exists
        exact ⟨k, by linarith⟩
      have hk₀_spec : t < (smdpJumpEpoch (Nat.find hex) ω : ℝ) := Nat.find_spec hex
      have hk₀_ne : Nat.find hex ≠ 0 := by
        intro h0
        rw [h0, smdpJumpEpoch_zero, NNReal.coe_zero] at hk₀_spec; linarith
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
      rw [Nat.succ_eq_add_one] at hm_eq
      refine ⟨m, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        exact Nat.find_min hex (by omega) hlt
      · rwa [← hm_eq]
    rw [← hI_union, lintegral_iUnion hI_meas hI_disj]
    congr 1 with m
    have hcongr_m : ∀ t ∈ I m,
        ENNReal.ofReal (Real.exp (-β * t) *
          c (smdpContinuousState ω t.toNNReal) (smdpContinuousAction ω t.toNNReal)) =
        ENNReal.ofReal (Real.exp (-β * t) * c (smdpState m ω) (smdpAction m ω)) := fun t ht ↦ by
      have ht0 : 0 ≤ t := (smdpJumpEpoch m ω).coe_nonneg.trans ht.1
      have hmem : t.toNNReal ∈ Set.Ico (smdpJumpEpoch m ω) (smdpJumpEpoch (m + 1) ω) :=
        ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]; exact ht.1,
          by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht0]; exact ht.2⟩
      rw [smdpContinuousState_eq_of_mem_Ico ω hmem, smdpContinuousAction_eq_of_mem_Ico ω hmem]
    rw [setLIntegral_congr_fun (hI_meas m) hcongr_m]
    have hc_nonneg : 0 ≤ c (smdpState m ω) (smdpAction m ω) :=
      hc (smdpState m ω) (smdpAction m ω) (smdpAction_mem_adm m ω)
    have hint_m : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-β * t) * c (smdpState m ω) (smdpAction m ω)) (I m) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ico_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_m
        (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le hc_nonneg),
      integral_mul_const,
      integral_Ico_exp_neg_mul hβ (NNReal.coe_le_coe.mpr (monotone_smdpJumpEpoch ω m.le_succ))]
  rw [lintegral_congr_ae hae,
    lintegral_tsum fun m ↦ (measurable_epochCostTerm c β m).aemeasurable]

/-- Under uniform regularity, `0 < β`, and `0 ≤ c`, `smdpCost` is the supremum of `smdpTruncCost`
over `N : ℕ`. -/
theorem smdpCost_eq_iSup_smdpTruncCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    smdpCost hQ c β hπ i = ⨆ N : ℕ, smdpTruncCost hQ c β hπ N i := by
  let term : ℕ → ℝ≥0∞ := fun m ↦
    ∫⁻ ω, ENNReal.ofReal
      (((Real.exp (-β * (smdpJumpEpoch m ω : ℝ)) -
          Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ))) / β) *
        c (smdpState m ω) (smdpAction m ω)) ∂(hQ.smdpTrajLaw hπ i)
  rw [smdpCost_eq_tsum hQ hreg hβ hc hπ i]
  change (∑' m : ℕ, term m) = _
  rw [ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => simp
    | succ N => exact le_iSup (fun k ↦ smdpTruncCost hQ c β hπ k i) N
  · exact iSup_le fun N ↦ le_iSup (fun n ↦ ∑ m ∈ Finset.range n, term m) (N + 1)

/-- Monotone convergence `smdpTruncCost hQ c β hπ N i → smdpCost hQ c β hπ i` as `N → ∞`. -/
theorem tendsto_smdpTruncCost_smdpCost {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    Tendsto (fun N : ℕ ↦ smdpTruncCost hQ c β hπ N i) atTop (𝓝 (smdpCost hQ c β hπ i)) := by
  rw [smdpCost_eq_iSup_smdpTruncCost hQ hreg hβ hc hπ i]
  exact tendsto_atTop_iSup (monotone_smdpTruncCost hQ c β hπ i)

/-- Initial-epoch truncated cost `U_0^π(i) = ofReal (c(i, π 0 i) * τ_β(i, π 0 i))` for `0 < β`. -/
theorem smdpTruncCost_zero {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {β : ℝ} (hβ : 0 < β)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    smdpTruncCost hQ c β hπ 0 i =
      ENNReal.ofReal (c i (π 0 i) * smdpSurvivalIntegral Q β i (π 0 i)) := by
  rw [smdpTruncCost_def, Finset.sum_range_one]
  have hae : ∀ᵐ ω ∂(hQ.smdpTrajLaw hπ i),
      ENNReal.ofReal (((Real.exp (-β * (smdpJumpEpoch 0 ω : ℝ)) -
          Real.exp (-β * (smdpJumpEpoch 1 ω : ℝ))) / β) *
        c (smdpState 0 ω) (smdpAction 0 ω)) =
      ENNReal.ofReal (c i (π 0 i)) *
        ENNReal.ofReal ((1 - Real.exp (-β * (smdpSojourn 1 ω : ℝ))) / β) := by
    filter_upwards [hQ.ae_smdpTrajLaw_initial hπ i] with ω ⟨hst, hac⟩
    have hdiv_nonneg : 0 ≤ (1 - Real.exp (-β * (smdpSojourn 1 ω : ℝ))) / β :=
      div_nonneg (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (smdpSojourn 1 ω).coe_nonneg) hβ.le
    rw [smdpJumpEpoch_zero, smdpJumpEpoch_one, NNReal.coe_zero, mul_zero, Real.exp_zero, hst, hac,
      mul_comm, ENNReal.ofReal_mul' hdiv_nonneg]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop)]
  let Ψ : ℝ≥0 × SMDPPath adm → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((1 - Real.exp (-β * (p.1 : ℝ))) / β)
  have hΨ : Measurable Ψ := by fun_prop
  have hshift := lintegral_smdpTrajLaw_shift hQ hπ i hΨ
  dsimp only [Ψ] at hshift
  simp_rw [lintegral_const, measure_univ, mul_one] at hshift
  have hstep : ∑' j : S, ∫⁻ t₁ : ℝ≥0,
        ENNReal.ofReal ((1 - Real.exp (-β * (t₁ : ℝ))) / β)
        ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).sojournMeasure j i) =
      ENNReal.ofReal (smdpSurvivalIntegral Q β i (π 0 i)) := by
    have hm_t : Measurable (fun tj : ℝ≥0 × S ↦
        ENNReal.ofReal ((1 - Real.exp (-β * (tj.1 : ℝ))) / β)) := by fun_prop
    have hsum : ∑' j : S, ∫⁻ t₁ : ℝ≥0,
          ENNReal.ofReal ((1 - Real.exp (-β * (t₁ : ℝ))) / β)
          ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).sojournMeasure j i) =
        ∫⁻ tj : ℝ≥0 × S, ENNReal.ofReal ((1 - Real.exp (-β * (tj.1 : ℝ))) / β)
          ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).stepKernel i) := by
      rw [(IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).stepKernel_def, lintegral_sum_measure]
      congr 1 with j
      rw [lintegral_prod _ hm_t.aemeasurable]; simp only [lintegral_dirac]
    have hint : Integrable (fun tj : ℝ≥0 × S ↦ (1 - Real.exp (-β * (tj.1 : ℝ))) / β)
        ((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).stepKernel i) := by
      refine Integrable.of_bound (by fun_prop) (1 / β) (Eventually.of_forall fun tj ↦ ?_)
      have h0 : 0 ≤ (1 - Real.exp (-β * (tj.1 : ℝ))) / β :=
        div_nonneg (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) tj.1.coe_nonneg) hβ.le
      rw [Real.norm_of_nonneg h0]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hβ.le
    rw [hsum, ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun tj ↦
        div_nonneg (sub_nonneg.mpr <| Real.exp_le_one_iff.mpr <|
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) tj.1.coe_nonneg) hβ.le),
      integral_stepKernel_one_sub_exp_div_eq_semiMarkovSurvivalIntegral
        (IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)) hβ i,
      ← smdpSurvivalIntegral_def]
  rw [hshift, hstep, ← ENNReal.ofReal_mul' (smdpSurvivalIntegral_nonneg hQ β i (hπ.mem_adm 0 i))]

/-- **Truncated one-step Markov shift disintegration**: for every `N : ℕ` and `0 < β`,
`U_{N+1}^π(i)` decomposes into the first-sojourn cost plus the discounted expectation of
`U_N^{π^{(i, t, j)}}(j)`. -/
theorem smdpTruncCost_succ {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {β : ℝ} (hβ : 0 < β)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (N : ℕ) (i : S) :
    smdpTruncCost hQ c β hπ (N + 1) i =
      ENNReal.ofReal (c i (π 0 i) * smdpSurvivalIntegral Q β i (π 0 i)) +
        ∑' j : S, ∫⁻ t : ℝ≥0,
          ENNReal.ofReal (Real.exp (-β * (t : ℝ))) *
            smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) N j
          ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).sojournMeasure j i) := by
  have hsplit : smdpTruncCost hQ c β hπ (N + 1) i =
      smdpTruncCost hQ c β hπ 0 i +
        ∑ m ∈ Finset.range (N + 1),
          ∫⁻ ω, ENNReal.ofReal
            (((Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ)) -
                Real.exp (-β * (smdpJumpEpoch (m + 2) ω : ℝ))) / β) *
              c (smdpState (m + 1) ω) (smdpAction (m + 1) ω)) ∂(hQ.smdpTrajLaw hπ i) := by
    rw [smdpTruncCost_def hQ c β hπ (N + 1) i, Finset.sum_range_succ' _ (N + 1), add_comm,
      smdpTruncCost_def hQ c β hπ 0 i, Finset.sum_range_one]
  rw [hsplit, smdpTruncCost_zero hQ c hβ hπ i]
  congr 1
  let φ : ℕ → SMDPPath adm → ℝ≥0∞ := fun m ω' ↦
    ENNReal.ofReal
      (((Real.exp (-β * (smdpJumpEpoch m ω' : ℝ)) -
          Real.exp (-β * (smdpJumpEpoch (m + 1) ω' : ℝ))) / β) *
        c (smdpState m ω') (smdpAction m ω'))
  have hm_sum : Measurable (fun ω' : SMDPPath adm ↦ ∑ m ∈ Finset.range (N + 1), φ m ω') :=
    Finset.measurable_sum (Finset.range (N + 1)) fun m _ ↦ measurable_epochCostTerm c β m
  let Ψ : ℝ≥0 × SMDPPath adm → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-β * (p.1 : ℝ))) * ∑ m ∈ Finset.range (N + 1), φ m p.2
  have hΨ : Measurable Ψ :=
    (by fun_prop : Measurable fun p : ℝ≥0 × SMDPPath adm ↦
      ENNReal.ofReal (Real.exp (-β * (p.1 : ℝ)))).mul (hm_sum.comp measurable_snd)
  have hsum_lhs : (∑ m ∈ Finset.range (N + 1),
        ∫⁻ ω, ENNReal.ofReal
          (((Real.exp (-β * (smdpJumpEpoch (m + 1) ω : ℝ)) -
              Real.exp (-β * (smdpJumpEpoch (m + 2) ω : ℝ))) / β) *
            c (smdpState (m + 1) ω) (smdpAction (m + 1) ω)) ∂(hQ.smdpTrajLaw hπ i)) =
      ∫⁻ ω, Ψ (smdpSojourn 1 ω, smdpShift ω) ∂(hQ.smdpTrajLaw hπ i) := by
    rw [← lintegral_finsetSum (Finset.range (N + 1))
      (fun m _ ↦ measurable_epochCostTerm c β (m + 1))]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [Ψ, φ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smdpJumpEpoch_succ_eq_sojourn_one_add_shift m ω,
      smdpJumpEpoch_succ_eq_sojourn_one_add_shift (m + 1) ω,
      ← smdpState_shift m ω, ← smdpAction_shift m ω]
    let e1 : ℝ := (smdpSojourn 1 ω : ℝ)
    let em : ℝ := (smdpJumpEpoch m (smdpShift ω) : ℝ)
    let em1 : ℝ := (smdpJumpEpoch (m + 1) (smdpShift ω) : ℝ)
    have hexp_eq :
        ((Real.exp (-β * ((smdpSojourn 1 ω + smdpJumpEpoch m (smdpShift ω) : ℝ≥0) : ℝ)) -
            Real.exp
              (-β * ((smdpSojourn 1 ω + smdpJumpEpoch (m + 1) (smdpShift ω) : ℝ≥0) : ℝ))) /
          β) * c (smdpState m (smdpShift ω)) (smdpAction m (smdpShift ω)) =
        Real.exp (-β * e1) *
          (((Real.exp (-β * em) - Real.exp (-β * em1)) / β) *
            c (smdpState m (smdpShift ω)) (smdpAction m (smdpShift ω))) := by
      dsimp only [e1, em, em1]
      push_cast; simp only [mul_add, Real.exp_add]; ring
    rw [hexp_eq, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hsum_lhs, lintegral_smdpTrajLaw_shift hQ hπ i hΨ]
  congr 1 with j
  refine lintegral_congr fun t ↦ ?_
  dsimp only [Ψ]
  rw [lintegral_const_mul _ hm_sum,
    lintegral_finsetSum (Finset.range (N + 1)) (fun m _ ↦ measurable_epochCostTerm c β m),
    ← smdpTruncCost_def]

/-- **Infinite-horizon one-step Markov shift disintegration**: under uniform regularity, positive
discount `0 < β`, and nonnegative admissible cost rates `0 ≤ c`, `U^π(i)` equals the first-sojourn
discounted cost plus the expected discounted continuation cost `U^{π^{(i, t, j)}}(j)`. -/
theorem smdpCost_eq_one_step {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {π : ∀ n : ℕ, SMDPHist adm n → α} (hπ : IsSMDPPolicy adm π) (i : S) :
    smdpCost hQ c β hπ i =
      ENNReal.ofReal (c i (π 0 i) * smdpSurvivalIntegral Q β i (π 0 i)) +
        ∑' j : S, ∫⁻ t : ℝ≥0,
          ENNReal.ofReal (Real.exp (-β * (t : ℝ))) *
            smdpCost hQ c β (hπ.smdpShiftedPolicy i t j) j
          ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).sojournMeasure j i) := by
  have hiSup_succ : smdpCost hQ c β hπ i = ⨆ N : ℕ, smdpTruncCost hQ c β hπ (N + 1) i := by
    rw [smdpCost_eq_iSup_smdpTruncCost hQ hreg hβ hc hπ i]
    apply le_antisymm
    · exact iSup_le fun N ↦ (monotone_smdpTruncCost hQ c β hπ i N.le_succ).trans
        (le_iSup (fun k ↦ smdpTruncCost hQ c β hπ (k + 1) i) N)
    · exact iSup_le fun N ↦ le_iSup (fun k ↦ smdpTruncCost hQ c β hπ k i) (N + 1)
  rw [hiSup_succ]
  simp_rw [smdpTruncCost_succ hQ c hβ hπ _ i]
  rw [← ENNReal.add_iSup]
  congr 1
  let g : S → ℕ → ℝ≥0∞ := fun j N ↦
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-β * (t : ℝ))) *
      smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) N j
      ∂((IsSMDPKernel.row hQ i (hπ.mem_adm 0 i)).sojournMeasure j i)
  have hg_mono : ∀ j : S, Monotone (g j) := fun j N₁ N₂ hN ↦
    lintegral_mono fun t ↦ mul_le_mul_right
      (monotone_smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) j hN) _
  have htsum_iSup : (⨆ N : ℕ, ∑' j : S, g j N) = ∑' j : S, ⨆ N : ℕ, g j N := by
    simp_rw [tsum_eq_iSup_sum]
    rw [iSup_comm]
    congr 1 with F
    exact (ENNReal.finsetSum_iSup_of_monotone hg_mono).symm
  change (⨆ N : ℕ, ∑' j : S, g j N) = _
  rw [htsum_iSup]
  congr 1 with j
  have hm_trunc : ∀ N : ℕ, Measurable (fun t : ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-β * (t : ℝ))) *
        smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) N j) := fun N ↦ by
    refine (by fun_prop : Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-β * (t : ℝ)))).mul ?_
    have heq_t : (fun t : ℝ≥0 ↦ smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) N j) =
        fun t : ℝ≥0 ↦ ∑ m ∈ Finset.range (N + 1),
          ∫⁻ ω', ENNReal.ofReal
            (((Real.exp (-β * (smdpJumpEpoch m ω' : ℝ)) -
                Real.exp (-β * (smdpJumpEpoch (m + 1) ω' : ℝ))) / β) *
              c (smdpState m ω') (smdpAction m ω'))
            ∂(hQ.smdpTrajLaw (hπ.smdpShiftedPolicy i t j) j) := by ext t; rfl
    rw [heq_t]
    exact Finset.measurable_sum (Finset.range (N + 1)) fun m _ ↦
      measurable_lintegral_smdpTrajLaw_shifted hQ hπ i j
        ((measurable_epochCostTerm c β m).comp measurable_snd)
  have hf_mono : Monotone (fun (N : ℕ) (t : ℝ≥0) ↦
      ENNReal.ofReal (Real.exp (-β * (t : ℝ))) *
        smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) N j) :=
    fun N₁ N₂ hN t ↦ mul_le_mul_right
      (monotone_smdpTruncCost hQ c β (hπ.smdpShiftedPolicy i t j) j hN) _
  dsimp only [g]
  rw [← lintegral_iSup hm_trunc hf_mono]
  refine lintegral_congr fun t ↦ ?_
  rw [← ENNReal.mul_iSup, ← smdpCost_eq_iSup_smdpTruncCost hQ hreg hβ hc
    (hπ.smdpShiftedPolicy i t j) j]

/-- Stationary initial-epoch truncated cost `U_0^f(i)` for `hf : IsSMDPStationary adm f`. -/
theorem smdpTruncCost_stationary_zero {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {β : ℝ} (hβ : 0 < β)
    {f : S → α} (hf : IsSMDPStationary adm f) (i : S) :
    smdpTruncCost hQ c β hf.isSMDPPolicy 0 i =
      ENNReal.ofReal (c i (f i) * smdpSurvivalIntegral Q β i (f i)) := by
  simpa [smdpStationaryPolicy_apply] using smdpTruncCost_zero hQ c hβ hf.isSMDPPolicy i

/-- **Stationary truncated Bellman evaluation equation**: for any stationary policy `f` and
`0 < β`,
`U_{N+1}^f(i) = ofReal (c(i, f i) * τ_β(i, f i)) + ∑' j, ofReal (q_β(j | i, f i)) * U_N^f(j)`. -/
theorem smdpTruncCost_stationary_succ {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (c : S → α → ℝ) {β : ℝ} (hβ : 0 < β)
    {f : S → α} (hf : IsSMDPStationary adm f) (N : ℕ) (i : S) :
    smdpTruncCost hQ c β hf.isSMDPPolicy (N + 1) i =
      ENNReal.ofReal (c i (f i) * smdpSurvivalIntegral Q β i (f i)) +
        ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i (hf.mem_adm i)) *
          smdpTruncCost hQ c β hf.isSMDPPolicy N j := by
  rw [smdpTruncCost_succ hQ c hβ hf.isSMDPPolicy N i]
  congr 1
  · simp [smdpStationaryPolicy_apply]
  · congr 1 with j
    have hcongr : ∀ t : ℝ≥0,
        smdpTruncCost hQ c β (hf.isSMDPPolicy.smdpShiftedPolicy i t j) N j =
          smdpTruncCost hQ c β hf.isSMDPPolicy N j := fun t ↦
      smdpTruncCost_congr_policy hQ c β (smdpShiftedPolicy_stationaryPolicy adm f i t j)
        (hf.isSMDPPolicy.smdpShiftedPolicy i t j) hf.isSMDPPolicy N j
    simp_rw [hcongr]
    have hmeas_aux : ∀ {a : α} (ha : a ∈ adm i), a = f i →
        (IsSMDPKernel.row hQ i ha).sojournMeasure j i =
          (IsSMDPKernel.row hQ i (hf.mem_adm i)).sojournMeasure j i := by
      rintro a ha rfl; rfl
    have hmeas_eq : (IsSMDPKernel.row hQ i (hf.isSMDPPolicy.mem_adm 0 i)).sojournMeasure j i =
        (IsSMDPKernel.row hQ i (hf.mem_adm i)).sojournMeasure j i :=
      hmeas_aux (hf.isSMDPPolicy.mem_adm 0 i)
        (by rw [smdpStationaryPolicy_apply, smdpHistLastState_zero])
    rw [hmeas_eq, lintegral_mul_const _ (by fun_prop),
      lintegral_sojournMeasure_exp_eq_ofReal_smdpLaplace hQ hβ.le j i (hf.mem_adm i)]

/-- **Stationary infinite-horizon Bellman evaluation equation**: under uniform regularity, `0 < β`,
and `0 ≤ c`, every stationary policy `f` satisfies
`U^f(i) = ofReal (c(i, f i) * τ_β(i, f i)) + ∑' j, ofReal (q_β(j | i, f i)) * U^f(j)`. -/
theorem smdpCost_stationary_eq {adm : S → Set α} {Q : ℝ≥0 → S → S → α → ℝ}
    (hQ : IsSMDPKernel adm Q) (hreg : IsRegularSMDPKernel adm Q)
    {c : S → α → ℝ} {β : ℝ} (hβ : 0 < β) (hc : ∀ i, ∀ a ∈ adm i, 0 ≤ c i a)
    {f : S → α} (hf : IsSMDPStationary adm f) (i : S) :
    smdpCost hQ c β hf.isSMDPPolicy i =
      ENNReal.ofReal (c i (f i) * smdpSurvivalIntegral Q β i (f i)) +
        ∑' j : S, ENNReal.ofReal (smdpLaplace hQ β j i (hf.mem_adm i)) *
          smdpCost hQ c β hf.isSMDPPolicy j := by
  rw [smdpCost_eq_one_step hQ hreg hβ hc hf.isSMDPPolicy i]
  congr 1
  · simp [smdpStationaryPolicy_apply]
  · congr 1 with j
    have hcongr : ∀ t : ℝ≥0,
        smdpCost hQ c β (hf.isSMDPPolicy.smdpShiftedPolicy i t j) j =
          smdpCost hQ c β hf.isSMDPPolicy j := fun t ↦
      smdpCost_congr_policy hQ c β (smdpShiftedPolicy_stationaryPolicy adm f i t j)
        (hf.isSMDPPolicy.smdpShiftedPolicy i t j) hf.isSMDPPolicy j
    simp_rw [hcongr]
    have hmeas_aux : ∀ {a : α} (ha : a ∈ adm i), a = f i →
        (IsSMDPKernel.row hQ i ha).sojournMeasure j i =
          (IsSMDPKernel.row hQ i (hf.mem_adm i)).sojournMeasure j i := by
      rintro a ha rfl; rfl
    have hmeas_eq : (IsSMDPKernel.row hQ i (hf.isSMDPPolicy.mem_adm 0 i)).sojournMeasure j i =
        (IsSMDPKernel.row hQ i (hf.mem_adm i)).sojournMeasure j i :=
      hmeas_aux (hf.isSMDPPolicy.mem_adm 0 i)
        (by rw [smdpStationaryPolicy_apply, smdpHistLastState_zero])
    rw [hmeas_eq, lintegral_mul_const _ (by fun_prop),
      lintegral_sojournMeasure_exp_eq_ofReal_smdpLaplace hQ hβ.le j i (hf.mem_adm i)]

end CostAndEvaluation

end DiscountedCostsAndBellmanEvaluation

end PaperLib.ProbabilityTheory
