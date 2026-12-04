module

public import PaperLib.Probability.MarkovChain.MartinBoundary.Compactification

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Dynkin–Hunt Convergence and Harmonic Measure on the Martin Boundary

Almost-sure convergence of transient countable Markov chains to the Martin boundary and the
harmonic measure $\nu_u$ on $\partial_M V$, together with its Markov harmonicity and
Radon–Nikodym representation $d\nu_u / d\nu_o = K(u, \cdot)$:
1. **Transience & last-exit**: `infinite_of_isTransientChain`,
   `nonempty_martinBoundary_of_isTransientChain`, `ae_tendsto_cofinite`, `escapeEvent`,
   `escapeProbENNReal`, `escapeProb`, `lastExitAtEvent`, `lastExitStateEvent`, `lastExitTime`,
   `pathLaw_lastExitAtEvent`, `pathLaw_lastExitStateEvent`, `sum_greenFun_mul_escapeProb_eq_one`,
   `integral_lastExitTime`, `integral_martinKernel_mul_lastExitTime`.
2. **Time reversal & Dynkin–Hunt convergence**: `revMatrix` on `Option V` (`none` = cemetery),
   `isStochasticMatrix_revMatrix`, `revMartinKernel`, `tsum_revMatrix_mul_revMartinKernel_le`,
   `martinConvEvent`, `measurableSet_martinConvEvent`, `ae_tendsto_martinBoundary_root`, and
   `ae_tendsto_martinBoundary` via an `ℝ≥0∞` Doob upcrossing bound + `List Bool` cylinder reversal.
3. **Boundary limit maps & harmonic measure**: `martinCompactLimit`, `martinBoundaryLimit`
   (Borel measurable and `shift`-invariant), `martinHarmonicMeasure` (totalized to `0` on empty
   boundaries), `isProbabilityMeasure_martinHarmonicMeasure`.
4. **Harmonicity & Radon–Nikodym theorem**: `martinHarmonicMeasure_eq_sum`,
   `martinHarmonicMeasure_eq_sum_matrixPow`, `martinHarmonicMeasure_apply_eq_tsum`,
   `martinHarmonicMeasure_real_apply_eq_tsum`, `isMatrixHarmonic_martinHarmonicMeasure_real`,
   `martinHarmonicMeasure_eq_withDensity`, `integral_martinHarmonicMeasure_eq`,
   `absolutelyContinuous_martinHarmonicMeasure`, `rnDeriv_martinHarmonicMeasure`,
   `integral_martinKernelBoundary_eq_one`.
5. **Witnesses**: `martinHarmonicMeasure_rightShiftMatrix`, `martinHarmonicMeasure_boolFlipMatrix`,
   `not_isProbabilityMeasure_martinHarmonicMeasure_boolFlipMatrix`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory.Kernel

/-! ### 1. Transience, infinitude, and last-exit decomposition -/

section LastExitEvents
variable {V : Type*}
/-- Escaping finite sets (`Tendsto ω atTop cofinite`) iff every state is visited finitely often. -/
theorem tendsto_cofinite_iff_forall_finite_setOf_eq {ω : ℕ → V} :
    Tendsto ω atTop cofinite ↔ ∀ v : V, {n : ℕ | ω n = v}.Finite := by
  refine ⟨fun h v ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h.eventually (mem_cofinite.mpr (by rw [compl_compl]; exact finite_singleton v)))
    exact (finite_lt_nat N).subset fun n hn ↦ by by_contra hge; exact hN n (not_lt.mp hge) hn
  · have hfin : {n : ℕ | ω n ∉ s}.Finite := by
      rw [show {n : ℕ | ω n ∉ s} = ⋃ v ∈ sᶜ, {n : ℕ | ω n = v} by ext; simp]
      exact hs.biUnion fun v _ ↦ h v
    change {n : ℕ | ω n ∈ s} ∈ atTop
    rw [show {n : ℕ | ω n ∈ s} = {n : ℕ | ω n ∉ s}ᶜ by ext; simp, ← Nat.cofinite_eq_atTop]
    exact hfin.compl_mem_cofinite
private lemma finite_mem_finset_of_cofinite {ω : ℕ → V} (h : Tendsto ω atTop cofinite)
    (E : Finset V) : {n : ℕ | ω n ∈ E}.Finite := by
  rw [show {n : ℕ | ω n ∈ E} = ⋃ v ∈ (E : Set V), {n : ℕ | ω n = v} by ext; simp]
  exact E.finite_toSet.biUnion fun v _ ↦ tendsto_cofinite_iff_forall_finite_setOf_eq.mp h v
/-- Event that a trajectory stays outside `E` at all strictly positive times. -/
def escapeEvent (E : Finset V) : Set (ℕ → V) := {ω | ∀ k ≥ 1, ω k ∉ E}
theorem escapeEvent_def (E : Finset V) : escapeEvent E = {ω | ∀ k ≥ 1, ω k ∉ E} := rfl
@[grind =] theorem mem_escapeEvent {E : Finset V} {ω : ℕ → V} :
    ω ∈ escapeEvent E ↔ ∀ k ≥ 1, ω k ∉ E := Iff.rfl
/-- Event that time `n` is a last-exit time from `E` at state `z`. -/
def lastExitAtEvent (E : Finset V) (z : V) (n : ℕ) : Set (ℕ → V) :=
  {ω | ω n = z ∧ ∀ k ≥ 1, ω (n + k) ∉ E}
theorem lastExitAtEvent_def (E : Finset V) (z : V) (n : ℕ) :
    lastExitAtEvent E z n = {ω | ω n = z ∧ ∀ k ≥ 1, ω (n + k) ∉ E} := rfl
@[grind =] theorem mem_lastExitAtEvent {E : Finset V} {z : V} {n : ℕ} {ω : ℕ → V} :
    ω ∈ lastExitAtEvent E z n ↔ ω n = z ∧ ∀ k ≥ 1, ω (n + k) ∉ E := Iff.rfl
theorem lastExitAtEvent_eq_inter_shift (E : Finset V) (z : V) (n : ℕ) :
    lastExitAtEvent E z n = {ω | ω n = z} ∩ ((shift V)^[n] ⁻¹' escapeEvent E) := by
  ext ω; simp [mem_lastExitAtEvent, mem_escapeEvent, Nat.add_comm]
theorem disjoint_lastExitAtEvent {E : Finset V} {z₁ z₂ : V} (hz₁ : z₁ ∈ E) (hz₂ : z₂ ∈ E)
    {n₁ n₂ : ℕ} (hne : (z₁, n₁) ≠ (z₂, n₂)) :
    Disjoint (lastExitAtEvent E z₁ n₁) (lastExitAtEvent E z₂ n₂) := by
  rw [Set.disjoint_left]; rintro ω ⟨h1, h1'⟩ ⟨h2, h2'⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have := h1' (n₂ - n₁) (by omega); rw [Nat.add_sub_cancel' hlt.le, h2] at this; exact this hz₂
  · exact hne (Prod.ext (h1.symm.trans h2) rfl)
  · have := h2' (n₁ - n₂) (by omega); rw [Nat.add_sub_cancel' hgt.le, h1] at this; exact this hz₁
/-- Event that a trajectory's last visit to `E` occurs at state `z`. -/
def lastExitStateEvent (E : Finset V) (z : V) : Set (ℕ → V) := ⋃ n : ℕ, lastExitAtEvent E z n
theorem lastExitStateEvent_def (E : Finset V) (z : V) :
    lastExitStateEvent E z = ⋃ n : ℕ, lastExitAtEvent E z n := rfl
theorem pairwise_disjoint_lastExitAtEvent {E : Finset V} {z : V} (hz : z ∈ E) :
    Pairwise (Disjoint on lastExitAtEvent E z) := fun _ _ hne ↦
  disjoint_lastExitAtEvent hz hz fun h ↦ hne (congrArg Prod.snd h)
theorem pairwiseDisjoint_lastExitStateEvent (E : Finset V) :
    (E : Set V).PairwiseDisjoint (lastExitStateEvent E) := fun _ hz₁ _ hz₂ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
  obtain ⟨_, hn₁⟩ := mem_iUnion.mp h1; obtain ⟨_, hn₂⟩ := mem_iUnion.mp h2
  exact Set.disjoint_left.mp
    (disjoint_lastExitAtEvent hz₁ hz₂ fun h ↦ hne (congrArg Prod.fst h)) hn₁ hn₂
/-- Last-exit time from `E`: `sSup {n : ℕ | ω n ∈ E}` (`0` if empty or infinite). -/
noncomputable def lastExitTime (E : Finset V) (ω : ℕ → V) : ℕ := sSup {n : ℕ | ω n ∈ E}
theorem lastExitTime_def (E : Finset V) (ω : ℕ → V) :
    lastExitTime E ω = sSup {n : ℕ | ω n ∈ E} := rfl
theorem lastExitTime_eq_of_mem_lastExitAtEvent {E : Finset V} {z : V} (hz : z ∈ E) {n : ℕ}
    {ω : ℕ → V} (hω : ω ∈ lastExitAtEvent E z n) : lastExitTime E ω = n := by
  have hmem : ω n ∈ E := hω.1.symm ▸ hz; have hle : ∀ k ∈ {k : ℕ | ω k ∈ E}, k ≤ n := fun k hk ↦ by
    by_contra hgt; have := hω.2 (k - n) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this; exact this hk
  exact le_antisymm (csSup_le ⟨n, hmem⟩ hle) (le_csSup ⟨n, hle⟩ hmem)
theorem lastExitTime_eq_succ_iff (E : Finset V) (ω : ℕ → V) (m : ℕ) :
    lastExitTime E ω = m + 1 ↔ ω (m + 1) ∈ E ∧ ∀ k ≥ 1, ω (m + 1 + k) ∉ E := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hout⟩ ↦ lastExitTime_eq_of_mem_lastExitAtEvent hm ⟨rfl, hout⟩⟩
  have hne : {n : ℕ | ω n ∈ E}.Nonempty := by
    by_contra h0; rw [Set.not_nonempty_iff_eq_empty] at h0; simp [lastExitTime_def, h0] at h
  have hbdd : BddAbove {n : ℕ | ω n ∈ E} := by
    by_contra hnb; rw [lastExitTime_def, csSup_of_not_bddAbove hnb] at h; simp at h
  refine ⟨h ▸ Nat.sSup_mem hne hbdd, fun k hk hmem ↦ ?_⟩
  have hle : m + 1 + k ≤ sSup {n : ℕ | ω n ∈ E} := le_csSup hbdd hmem
  rw [← lastExitTime_def, h] at hle; omega
theorem eval_lastExitTime_eq_of_mem_lastExitStateEvent {E : Finset V} {z : V} (hz : z ∈ E)
    {ω : ℕ → V} (hω : ω ∈ lastExitStateEvent E z) : ω (lastExitTime E ω) = z := by
  obtain ⟨_, hn⟩ := mem_iUnion.mp hω; rw [lastExitTime_eq_of_mem_lastExitAtEvent hz hn, hn.1]
end LastExitEvents
section LastExitMeas
variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
theorem measurableSet_escapeEvent (E : Finset V) : MeasurableSet (escapeEvent E) := by
  rw [show escapeEvent E = ⋂ k : ℕ, (fun ω : ℕ → V ↦ ω (k + 1)) ⁻¹' (E : Set V)ᶜ by
    ext ω; simp only [mem_escapeEvent, mem_iInter, mem_preimage, mem_compl_iff, Finset.mem_coe]
    exact ⟨fun h k ↦ h (k + 1) (by omega), fun h k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact h m⟩]
  exact MeasurableSet.iInter fun k ↦ E.measurableSet.compl.preimage (measurable_pi_apply (k + 1))
theorem measurableSet_lastExitAtEvent (E : Finset V) (z : V) (n : ℕ) :
    MeasurableSet (lastExitAtEvent E z n) := by
  rw [lastExitAtEvent_eq_inter_shift]; exact ((measurableSet_singleton z).preimage
    (measurable_pi_apply n)).inter ((measurableSet_escapeEvent E).preimage
      (measurable_shift_iterate n))
theorem measurableSet_lastExitStateEvent (E : Finset V) (z : V) :
    MeasurableSet (lastExitStateEvent E z) :=
  MeasurableSet.iUnion fun n ↦ measurableSet_lastExitAtEvent E z n
theorem measurable_lastExitTime (E : Finset V) : Measurable (lastExitTime E) := by
  have hsucc : ∀ m : ℕ, MeasurableSet (lastExitTime E ⁻¹' {m + 1}) := fun m ↦ by
    rw [show lastExitTime E ⁻¹' {m + 1} = ⋃ z ∈ E, lastExitAtEvent E z (m + 1) by
      ext ω; simp [lastExitTime_eq_succ_iff, mem_lastExitAtEvent]]
    exact MeasurableSet.biUnion E.countable_toSet fun z _ ↦ measurableSet_lastExitAtEvent E z _
  have hsingle : ∀ n : ℕ, MeasurableSet (lastExitTime E ⁻¹' {n})
    | m + 1 => hsucc m
    | 0 => by
      rw [show lastExitTime E ⁻¹' {0} = (⋃ m : ℕ, lastExitTime E ⁻¹' {m + 1})ᶜ by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        exact ⟨fun h0 ⟨_, hm⟩ ↦ by omega, fun hn ↦ by
          cases hv : lastExitTime E ω with | zero => rfl | succ m => exact absurd ⟨m, hv⟩ hn⟩]
      exact (MeasurableSet.iUnion hsucc).compl
  intro s _; rw [show lastExitTime E ⁻¹' s = ⋃ n ∈ s, lastExitTime E ⁻¹' {n} by ext; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ hsingle n
theorem measurable_eval_lastExitTime (E : Finset V) :
    Measurable (fun ω : ℕ → V ↦ ω (lastExitTime E ω)) := fun s hs ↦ by
  rw [show (fun ω : ℕ → V ↦ ω (lastExitTime E ω)) ⁻¹' s =
      ⋃ n : ℕ, (lastExitTime E ⁻¹' {n}) ∩ ((fun ω : ℕ → V ↦ ω n) ⁻¹' s) by ext; simp]
  exact MeasurableSet.iUnion fun n ↦ ((measurableSet_singleton n).preimage (measurable_lastExitTime
    E)).inter (hs.preimage (measurable_pi_apply n))
end LastExitMeas
section LastExit
variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
private lemma measurableSet_tendsto_cofinite :
    MeasurableSet {ω : ℕ → V | Tendsto ω atTop cofinite} := by
  rw [show {ω : ℕ → V | Tendsto ω atTop cofinite} =
      ⋂ v : V, ⋃ N : ℕ, ⋂ n ≥ N, {ω : ℕ → V | ω n ≠ v} by
    ext ω; rw [mem_ofPred_eq, tendsto_cofinite_iff_forall_finite_setOf_eq]
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    refine forall_congr' fun v ↦ ⟨fun hf ↦ ?_, fun ⟨N, hN⟩ ↦ (finite_lt_nat N).subset fun n hn ↦ by
      by_contra hge; exact hN n (not_lt.mp hge) hn⟩
    obtain ⟨N, hN⟩ := hf.bddAbove; exact ⟨N + 1, fun n hn heq ↦ by have := hN heq; omega⟩]
  exact MeasurableSet.iInter fun v ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      ((measurableSet_singleton v).preimage (measurable_pi_apply n)).compl
/-- A transient row-stochastic Markov chain on a nonempty countable space requires `Infinite V`. -/
theorem infinite_of_isTransientChain [Nonempty V] {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) : Infinite V := by
  by_contra hnot; have _ : Finite V := not_infinite_iff_finite.mp hnot
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  obtain ⟨y, hy⟩ := (transitionKernelOfMatrix P).exists_isRecurrent
  exact (isTransient_iff.mp (isTransientChain_iff_forall_isTransient.mp ht y)) hy
/-- Every transient row-stochastic chain on a state space with `o : V` has nonempty boundary. -/
theorem nonempty_martinBoundary_of_isTransientChain {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (o : V) : Nonempty (MartinBoundary P o) :=
  let _ : Nonempty V := ⟨o⟩; let _ := infinite_of_isTransientChain hP ht
  nonempty_martinBoundary_of_infinite P o
theorem ae_finite_setOf_eq_of_isTransientChain {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u v : V) : ∀ᵐ ω ∂(pathLaw P u), {n : ℕ | ω n = v}.Finite := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP
  have hret := isTransient_iff_return_probability_lt_one.mp
    (isTransientChain_iff_forall_isTransient.mp ht v)
  rw [pathLaw_eq_markovChainLaw hP u]
  simpa only [ae_iff, Set.Infinite] using Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero
    (Measure.dirac u) (transitionKernelOfMatrix P) hret
/-- Almost-sure escape to `cofinite` under a transient row-stochastic Markov chain. -/
theorem ae_tendsto_cofinite {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (u : V) : ∀ᵐ ω ∂(pathLaw P u), Tendsto ω atTop cofinite :=
  (ae_all_iff.mpr fun v ↦ ae_finite_setOf_eq_of_isTransientChain hP ht u v).mono
    fun _ h ↦ tendsto_cofinite_iff_forall_finite_setOf_eq.mpr h
theorem ae_finite_setOf_mem_finset {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht :
    IsTransientChain P) (E : Finset V) (u : V) : ∀ᵐ ω ∂(pathLaw P u), {n : ℕ | ω n ∈ E}.Finite :=
  (ae_tendsto_cofinite hP ht u).mono fun _ h ↦ finite_mem_finset_of_cofinite h E
/-- Extended escape probability `ℙ_z(∀ k ≥ 1, X_k ∉ E)` in `ℝ≥0∞`. -/
noncomputable def escapeProbENNReal (P : V → V → ℝ) (E : Finset V) (z : V) : ℝ≥0∞ :=
  pathLaw P z (escapeEvent E)
theorem escapeProbENNReal_def (P : V → V → ℝ) (E : Finset V) (z : V) :
    escapeProbENNReal P E z = pathLaw P z (escapeEvent E) := rfl
theorem escapeProbENNReal_le_one {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (E : Finset V) (z : V) : escapeProbENNReal P E z ≤ 1 := by
  have _ := isProbabilityMeasure_pathLaw hP z; exact prob_le_one
/-- Real-valued escape probability `ℙ_z(∀ k ≥ 1, X_k ∉ E)`. -/
noncomputable def escapeProb (P : V → V → ℝ) (E : Finset V) (z : V) : ℝ :=
  (pathLaw P z).real (escapeEvent E)
theorem escapeProb_def (P : V → V → ℝ) (E : Finset V) (z : V) :
    escapeProb P E z = (pathLaw P z).real (escapeEvent E) := rfl
theorem escapeProb_nonneg (P : V → V → ℝ) (E : Finset V) (z : V) : 0 ≤ escapeProb P E z :=
  measureReal_nonneg
theorem escapeProb_le_one {P : V → V → ℝ} (hP : IsStochasticMatrix P) (E : Finset V) (z : V) :
    escapeProb P E z ≤ 1 := by have _ := isProbabilityMeasure_pathLaw hP z; exact measureReal_le_one
theorem ofReal_escapeProb {P : V → V → ℝ} (hP : IsStochasticMatrix P) (E : Finset V) (z : V) :
    ENNReal.ofReal (escapeProb P E z) = escapeProbENNReal P E z := by
  have _ := isProbabilityMeasure_pathLaw hP z; exact ENNReal.ofReal_toReal (measure_ne_top _ _)
private lemma pathLaw_inter_shift_of_prefix_const {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (u z : V) (n : ℕ) {A : Set (Fin (n + 1) → V)} (hA : MeasurableSet A)
    (hconst : ∀ w ∈ A, w (Fin.last n) = z) {B : Set (ℕ → V)} (hB : MeasurableSet B) :
    pathLaw P u (((fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A) ∩ ((shift V)^[n] ⁻¹' B)) =
      pathLaw P u ((fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A) * pathLaw P z B := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP; set κ := transitionKernelOfMatrix P
  set H : Set (ℕ → V) := (fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' A
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac u) κ n hA
  have hmap : ((markovChainLaw (Measure.dirac u) κ).restrict H).map (fun ω ↦ ω n) =
      (pathLaw P u H) • Measure.dirac z := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (measurable_pi_apply n) hs,
      Measure.restrict_apply (hs.preimage (measurable_pi_apply n)), smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs, pathLaw_eq_markovChainLaw hP u]
    by_cases hz : z ∈ s
    · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      rw [Set.inter_eq_right.mpr fun ω hω ↦ by
        simp only [mem_preimage]; rwa [show ω n = z from hconst _ hω]]
    · simp only [Set.indicator_of_notMem hz, mul_zero]
      rw [show (fun ω : ℕ → V ↦ ω n) ⁻¹' s ∩ H = ∅ by
        ext ω; exact ⟨fun ⟨h1, h2⟩ ↦ hz (hconst _ h2 ▸ h1), False.elim⟩, measure_empty]
  rw [hmap, show markovChainLaw ((pathLaw P u H) • Measure.dirac z) κ =
      (pathLaw P u H) • pathLaw P z by
    rw [Measure.markovChainLaw_eq_comp, pathLaw_eq_markovChainLaw hP z,
      Measure.markovChainLaw_eq_comp, Measure.comp_smul]] at hshift
  have heval := congrArg (fun m : Measure (ℕ → V) ↦ m B) hshift
  rw [Measure.map_apply (measurable_shift_iterate n) hB,
    Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)),
    smul_apply, smul_eq_mul, ← pathLaw_eq_markovChainLaw hP u] at heval
  rw [Set.inter_comm, heval]
/-- **Exact fixed-time last-exit probability** via the Markov property at time `n`. -/
theorem pathLaw_lastExitAtEvent {P : V → V → ℝ} (hP : IsStochasticMatrix P) (E : Finset V) (u z : V)
    (n : ℕ) : pathLaw P u (lastExitAtEvent E z n) = ((transitionKernelOfMatrix P) ^ n) u {z} *
    escapeProbENNReal P E z := by
  have hA : MeasurableSet ((fun w : Fin (n + 1) → V ↦ w (Fin.last n)) ⁻¹' {z}) :=
    (measurableSet_singleton z).preimage (measurable_pi_apply _)
  have hpre : (fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹'
      ((fun w : Fin (n + 1) → V ↦ w (Fin.last n)) ⁻¹' {z}) = {ω : ℕ → V | ω n = z} := by ext; simp
  rw [lastExitAtEvent_eq_inter_shift, ← hpre, pathLaw_inter_shift_of_prefix_const hP u z n hA
    (fun _ hw ↦ hw) (measurableSet_escapeEvent E), hpre, pathLaw_apply_coord hP n u z,
    escapeProbENNReal_def]
/-- **Last-exit decomposition in `ℝ≥0∞`**:
`ℙ_u(last visit to E is at z) = G(u, z) * ℙ_z(escape E)`. -/
theorem pathLaw_lastExitStateEvent {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (E : Finset V) {z : V} (hz : z ∈ E) (u : V) :
    pathLaw P u (lastExitStateEvent E z) = greenFunENNReal P u z * escapeProbENNReal P E z := by
  rw [lastExitStateEvent_def,
    measure_iUnion (pairwise_disjoint_lastExitAtEvent hz) (measurableSet_lastExitAtEvent E z)]
  simp_rw [pathLaw_lastExitAtEvent hP E u z]; rw [ENNReal.tsum_mul_right, greenFunENNReal_def]
theorem ae_coord_zero_eq {P : V → V → ℝ} (hP : IsStochasticMatrix P) (u : V) :
    ∀ᵐ ω ∂(pathLaw P u), ω 0 = u := by
  classical
  have _ := isProbabilityMeasure_pathLaw hP u
  have hm : MeasurableSet {ω : ℕ → V | ω 0 = u} :=
    (measurableSet_singleton u).preimage (measurable_pi_apply 0)
  rw [ae_iff]; change pathLaw P u ({ω : ℕ → V | ω 0 = u}ᶜ) = 0
  rw [prob_compl_eq_zero_iff hm]; simpa using pathLaw_apply_coord_zero hP u u
theorem ae_mem_biUnion_lastExitStateEvent {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {E : Finset V} {u : V} (hu : u ∈ E) :
    ∀ᵐ ω ∂(pathLaw P u), ω ∈ ⋃ z ∈ E, lastExitStateEvent E z := by
  filter_upwards [ae_coord_zero_eq hP u, ae_finite_setOf_mem_finset hP ht E u] with ω h0 hfin
  have hne : {n : ℕ | ω n ∈ E}.Nonempty := ⟨0, by simp only [mem_ofPred_eq]; rw [h0]; exact hu⟩
  set m := lastExitTime E ω
  refine mem_iUnion₂.mpr ⟨ω m, Nat.sSup_mem hne hfin.bddAbove,
    mem_iUnion.mpr ⟨m, rfl, fun k hk hmem ↦ ?_⟩⟩
  have hle : m + k ≤ m := le_csSup hfin.bddAbove hmem; omega
theorem pathLaw_biUnion_lastExitStateEvent_eq_one {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {E : Finset V} {u : V} (hu : u ∈ E) :
    pathLaw P u (⋃ z ∈ E, lastExitStateEvent E z) = 1 := by
  have _ := isProbabilityMeasure_pathLaw hP u
  have hm : MeasurableSet (⋃ z ∈ E, lastExitStateEvent E z) :=
    MeasurableSet.biUnion E.countable_toSet fun z _ ↦ measurableSet_lastExitStateEvent E z
  rw [← prob_compl_eq_zero_iff hm]; exact ae_iff.mp (ae_mem_biUnion_lastExitStateEvent hP ht hu)
theorem sum_greenFunENNReal_mul_escapeProbENNReal_eq_one {P : V → V → ℝ}
    (hP : IsStochasticMatrix P) (ht : IsTransientChain P) {E : Finset V} {u : V} (hu : u ∈ E) :
    ∑ z ∈ E, greenFunENNReal P u z * escapeProbENNReal P E z = 1 := by
  rw [← pathLaw_biUnion_lastExitStateEvent_eq_one hP ht hu, measure_biUnion_finset
    (pairwiseDisjoint_lastExitStateEvent E) fun z _ ↦ measurableSet_lastExitStateEvent E z]
  exact Finset.sum_congr rfl fun z hz ↦ (pathLaw_lastExitStateEvent hP E hz u).symm
/-- **Last-exit identity** in `ℝ`: for `u ∈ E`, `∑ z ∈ E, G(u, z) * escapeProb P E z = 1`. -/
theorem sum_greenFun_mul_escapeProb_eq_one {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {E : Finset V} {u : V} (hu : u ∈ E) :
    ∑ z ∈ E, greenFun P u z * escapeProb P E z = 1 := by
  refine ENNReal.ofReal_eq_one.mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ mul_nonneg (greenFun_nonneg P u z)
    (escapeProb_nonneg P E z)), ← sum_greenFunENNReal_mul_escapeProbENNReal_eq_one hP ht hu]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [ENNReal.ofReal_mul (greenFun_nonneg P u z),
      ofReal_greenFun (ht.greenFunENNReal_ne_top hP u z), ofReal_escapeProb hP E z]
/-- **Expectation at last-exit time**: for any `g : V → ℝ` and `u ∈ E`,
`∫ ω, g (ω (lastExitTime E ω)) ∂(pathLaw P u) = ∑ z ∈ E, G(u, z) * escapeProb P E z * g z`. -/
theorem integral_lastExitTime {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht : IsTransientChain P)
    {E : Finset V} {u : V} (hu : u ∈ E) (g : V → ℝ) : ∫ ω, g (ω (lastExitTime E ω)) ∂(pathLaw P u) =
    ∑ z ∈ E, greenFun P u z * escapeProb P E z * g z := by
  have _ := isProbabilityMeasure_pathLaw hP u
  have hae : (fun ω : ℕ → V ↦ g (ω (lastExitTime E ω))) =ᵐ[pathLaw P u]
      fun ω ↦ ∑ z ∈ E, (lastExitStateEvent E z).indicator (fun _ ↦ g z) ω := by
    filter_upwards [ae_mem_biUnion_lastExitStateEvent hP ht hu] with ω hω
    obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.mp hω
    rw [eval_lastExitTime_eq_of_mem_lastExitStateEvent hz hmem, Finset.sum_eq_single z (fun w hw hne
      ↦ Set.indicator_of_notMem (fun hmw ↦ Set.disjoint_left.mp (pairwiseDisjoint_lastExitStateEvent
      E hz hw hne.symm) hmem hmw) _) (fun h ↦ absurd hz h)]
    simp [hmem]
  rw [integral_congr_ae hae, integral_finsetSum E
    fun z _ ↦ (integrable_const (g z)).indicator (measurableSet_lastExitStateEvent E z)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [integral_indicator_const _ (measurableSet_lastExitStateEvent E z), smul_eq_mul]
  congr 1; rw [Measure.real, pathLaw_lastExitStateEvent hP E hz u, ENNReal.toReal_mul]; rfl
/-- **Finite-exhaustion Radon–Nikodym identity on `lastExitTime E`**. -/
theorem integral_martinKernel_mul_lastExitTime {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht :
    IsTransientChain P) {o : V} (hr : IsReachableFrom P o) {E : Finset V} (ho : o ∈ E) {u : V} (hu :
    u ∈ E) (g : V → ℝ) : ∫ ω, martinKernel P o u (ω (lastExitTime E ω)) * g (ω (lastExitTime E ω))
    ∂(pathLaw P o) = ∫ ω, g (ω (lastExitTime E ω)) ∂(pathLaw P u) := by
  rw [integral_lastExitTime hP ht ho (fun z ↦ martinKernel P o u z * g z),
    integral_lastExitTime hP ht hu g]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [martinKernel_def]
  field_simp [((isReachableFrom_iff_forall_greenFun_pos hP ht o).mp hr z).ne']
end LastExit

/-! ### 2. Time-reversed kernel `revMatrix` and Dynkin–Hunt convergence -/

section TimeReversal
variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma hasSum_option_of_some {f : Option V → ℝ} {L : ℝ}
    (hs : HasSum (fun v : V ↦ f (some v)) L) : HasSum f (f none + L) := by
  classical
  have h0 : HasSum (Option.elim' (0 : ℝ) (fun v ↦ f (some v))) L :=
    (Function.Injective.hasSum_iff (Option.some_injective V) fun x hx ↦ by
      cases x with | none => rfl | some v => exact absurd ⟨v, rfl⟩ hx).mp hs
  exact ((hasSum_ite_eq none (f none)).add h0).congr_fun fun x ↦ by cases x <;> simp
/-- **Time-reversed stochastic matrix** `P^*` rooted at `o : V` on `Option V`
(`none` = cemetery). -/
noncomputable def revMatrix (P : V → V → ℝ) (o : V) : Option V → Option V → ℝ
  | none, none => 1
  | none, some _ => 0
  | some x, none => @ite ℝ (x = o) (Classical.propDecidable _) 1 0 / greenFun P o x
  | some x, some y => (greenFun P o y / greenFun P o x) * P y x
@[simp, grind =] theorem revMatrix_none_none (P : V → V → ℝ) (o : V) :
    revMatrix P o none none = 1 := rfl
@[simp, grind =] theorem revMatrix_none_some (P : V → V → ℝ) (o : V) (y : V) :
    revMatrix P o none (some y) = 0 := rfl
theorem revMatrix_some_none (P : V → V → ℝ) (o x : V) [Decidable (x = o)] :
    revMatrix P o (some x) none = (if x = o then 1 else 0) / greenFun P o x := by
  by_cases h : x = o <;> simp [revMatrix, h]
@[simp, grind =] theorem revMatrix_some_some (P : V → V → ℝ) (o x y : V) :
    revMatrix P o (some x) (some y) = (greenFun P o y / greenFun P o x) * P y x := rfl
/-- For a transient reachable row-stochastic matrix `P`, `revMatrix P o` is row-stochastic. -/
theorem isStochasticMatrix_revMatrix {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) :
    IsStochasticMatrix (revMatrix P o) := by
  classical
  refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
  · cases s <;> cases t
    · simp
    · simp
    · rw [revMatrix_some_none]; exact div_nonneg (by split_ifs <;> norm_num) (greenFun_nonneg P o _)
    · exact mul_nonneg (div_nonneg (greenFun_nonneg P o _) (greenFun_nonneg P o _)) (hP.nonneg _ _)
  · cases s with
    | none =>
      have h := hasSum_option_of_some (f := revMatrix P o none) hasSum_zero
      rw [revMatrix_none_none, add_zero] at h; exact ⟨h.summable, h.tsum_eq⟩
    | some x =>
      have hgx : 0 < greenFun P o x := (isReachableFrom_iff_forall_greenFun_pos hP ht o).mp hr x
      have hterm : (fun y : V ↦ revMatrix P o (some x) (some y)) =
          fun y ↦ (greenFun P o y * P y x) / greenFun P o x := by ext; simp; ring
      have h := hasSum_option_of_some (f := revMatrix P o (some x))
        (by rw [hterm]; exact ((summable_greenFun_mul_right hP ht o x).div_const _).hasSum)
      refine ⟨h.summable, h.tsum_eq.trans ?_⟩
      rw [revMatrix_some_none, tsum_div_const, ← add_div,
        show (if x = o then (1 : ℝ) else 0) = if o = x then 1 else 0 by simp_rw [eq_comm],
        ← greenFun_eq_delta_add_right hP ht o x, div_self hgx.ne']
/-- Extended Martin kernel `revMartinKernel P o u` on `Option V` (`0` at cemetery `none`). -/
noncomputable def revMartinKernel (P : V → V → ℝ) (o u : V) : Option V → ℝ
  | none => 0
  | some x => martinKernel P o u x
@[simp, grind =] theorem revMartinKernel_none (P : V → V → ℝ) (o u : V) :
    revMartinKernel P o u none = 0 := rfl
@[simp, grind =] theorem revMartinKernel_some (P : V → V → ℝ) (o u x : V) :
    revMartinKernel P o u (some x) = martinKernel P o u x := rfl
theorem revMartinKernel_nonneg (P : V → V → ℝ) (o u : V) (s : Option V) :
    0 ≤ revMartinKernel P o u s := by
  cases s with | none => exact le_refl 0 | some _ => exact martinKernel_nonneg _ _ _ _
theorem revMartinKernel_le_martinBound {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) (s : Option V) :
    revMartinKernel P o u s ≤ martinBound P o u := by
  cases s with
  | none => exact martinBound_nonneg P o u
  | some x =>
    exact martinKernel_le_martinBound hP ht
      ((isReachableFrom_iff_forall_visitProb_pos hP ht o).mp hr u) x
/-- **Superharmonicity of the Martin kernel under `revMatrix P o`**. -/
theorem tsum_revMatrix_mul_revMartinKernel_le {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) (s : Option V) :
    Summable (fun t ↦ revMatrix P o s t * revMartinKernel P o u t) ∧
      ∑' t : Option V, revMatrix P o s t * revMartinKernel P o u t ≤ revMartinKernel P o u s := by
  classical
  cases s with
  | none =>
    rw [show (fun t : Option V ↦ revMatrix P o none t * revMartinKernel P o u t) = fun _ ↦ 0 by
      ext t; cases t <;> simp]
    exact ⟨summable_zero, by simp⟩
  | some x =>
    have hgx : 0 < greenFun P o x := (isReachableFrom_iff_forall_greenFun_pos hP ht o).mp hr x
    have hterm : (fun y : V ↦ revMatrix P o (some x) (some y) * revMartinKernel P o u (some y)) =
        fun y ↦ (greenFun P u y * P y x) / greenFun P o x := by
      ext y; have hgy := (isReachableFrom_iff_forall_greenFun_pos hP ht o).mp hr y
      rw [revMatrix_some_some, revMartinKernel_some, martinKernel_def]
      field_simp [hgy.ne', hgx.ne']
    have h := hasSum_option_of_some
      (f := fun t : Option V ↦ revMatrix P o (some x) t * revMartinKernel P o u t)
      (by rw [hterm]; exact ((summable_greenFun_mul_right hP ht u x).div_const _).hasSum)
    refine ⟨h.summable, ?_⟩
    rw [h.tsum_eq, revMartinKernel_none, mul_zero, zero_add, tsum_div_const,
      revMartinKernel_some, martinKernel_def]
    refine div_le_div_of_nonneg_right ?_ hgx.le
    have hgr := greenFun_eq_delta_add_right hP ht u x; split_ifs at hgr <;> linarith

/-! #### Elementary discrete upcrossing inequality and `List Bool` reversal -/

private noncomputable def upcrossBet (x : ℕ → ℝ) (a b : ℝ) : ℕ → Bool
  | 0 => @decide (x 0 ≤ a) (Classical.propDecidable _)
  | k + 1 => if upcrossBet x a b k then @decide (x (k + 1) < b) (Classical.propDecidable _)
    else @decide (x (k + 1) ≤ a) (Classical.propDecidable _)
private noncomputable def upcrossCount (x : ℕ → ℝ) (a b : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => upcrossCount x a b k +
    if upcrossBet x a b k && @decide (b ≤ x (k + 1)) (Classical.propDecidable _) then 1 else 0
private lemma upcrossBet_congr {x y : ℕ → ℝ} {a b : ℝ} {k : ℕ} (h : ∀ i ≤ k, x i = y i) :
    upcrossBet x a b k = upcrossBet y a b k := by
  induction k with
  | zero => simp [upcrossBet, h 0 (le_refl 0)]
  | succ k ih =>
    simp only [upcrossBet]; rw [ih fun i hi ↦ h i (hi.trans (Nat.le_succ k)), h _ (le_refl _)]
private lemma upcrossCount_congr {x y : ℕ → ℝ} {a b : ℝ} {k : ℕ} (h : ∀ i ≤ k, x i = y i) :
    upcrossCount x a b k = upcrossCount y a b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [upcrossCount]; rw [ih fun i hi ↦ h i (hi.trans (Nat.le_succ k)),
      upcrossBet_congr fun i hi ↦ h i (hi.trans (Nat.le_succ k)), h _ (le_refl _)]
private lemma upcrossCount_mono (x : ℕ → ℝ) (a b : ℝ) : Monotone (upcrossCount x a b) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _
private lemma upcrossBet_eq_true_of_le {x : ℕ → ℝ} {a b : ℝ} (hab : a < b) {u : ℕ}
    (hu : x u ≤ a) : upcrossBet x a b u = true := by
  cases u with
  | zero => simp [upcrossBet, hu]
  | succ r => simp only [upcrossBet]; cases upcrossBet x a b r <;> simp [hu, hu.trans_lt hab]
private lemma upcrossCount_add_one_le_of_le_of_ge {x : ℕ → ℝ} {a b : ℝ} (hab : a < b) {u v : ℕ} (huv
    : u < v) (hu : x u ≤ a) (hv : b ≤ x v) : upcrossCount x a b u + 1 ≤ upcrossCount x a b v := by
  classical
  have hex : ∃ d : ℕ, b ≤ x (u + d + 1) :=
    ⟨v - u - 1, by rwa [show u + (v - u - 1) + 1 = v by omega]⟩
  set d₀ := Nat.find hex
  have hd_le : d₀ ≤ v - u - 1 := Nat.find_min' hex (by rwa [show u + (v - u - 1) + 1 = v by omega])
  have hbet : ∀ r ≤ d₀, upcrossBet x a b (u + r) = true := fun r hr ↦ by
    induction r with
    | zero => simpa using upcrossBet_eq_true_of_le hab hu
    | succ r ih =>
      have hlt : ¬ b ≤ x (u + r + 1) := Nat.find_min hex (by omega)
      rw [show u + (r + 1) = (u + r) + 1 by omega]; simp [upcrossBet, ih (by omega), not_le.mp hlt]
  have hspec : b ≤ x (u + d₀ + 1) := Nat.find_spec hex
  have hstep : upcrossCount x a b (u + d₀ + 1) = upcrossCount x a b (u + d₀) + 1 := by
    simp [upcrossCount, hbet d₀ le_rfl, hspec]
  exact ((Nat.add_le_add_right (upcrossCount_mono x a b (Nat.le_add_right u d₀)) 1).trans_eq
    hstep.symm).trans (upcrossCount_mono x a b (by omega))
private def upPairs : List Bool → ℕ
  | false :: true :: t => 1 + upPairs (true :: t)
  | _ :: y :: t => upPairs (y :: t)
  | _ => 0
private def downPairs : List Bool → ℕ
  | true :: false :: t => 1 + downPairs (false :: t)
  | _ :: y :: t => downPairs (y :: t)
  | _ => 0
private lemma upPairs_append_singleton (l : List Bool) (c : Bool) :
    upPairs (l ++ [c]) = upPairs l + if l.getLast? = some false ∧ c = true then 1 else 0 := by
  induction l with
  | nil => simp [upPairs]
  | cons a t ih => cases t with
    | nil => cases a <;> cases c <;> simp [upPairs]
    | cons b r =>
      change upPairs (a :: (b :: r ++ [c])) = _
      cases a <;> cases b <;> simp [upPairs, ← ih, Nat.add_assoc]
private lemma upPairs_reverse (l : List Bool) : upPairs l.reverse = downPairs l := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => simp [upPairs, downPairs]
    | cons b r =>
      rw [List.reverse_cons, upPairs_append_singleton, ih, List.getLast?_reverse]
      cases a <;> cases b <;> simp [downPairs, Nat.add_comm]
private lemma downPairs_le_upPairs_add_head (l : List Bool) :
    downPairs l ≤ upPairs l + if l.head? = some true then 1 else 0 := by
  induction l with
  | nil => simp [upPairs, downPairs]
  | cons a t ih => cases t with
    | nil => simp [upPairs, downPairs]
    | cons b r => cases a <;> cases b <;> simp [upPairs, downPairs] at ih ⊢ <;> omega
private noncomputable def extremalElem (a b v : ℝ) : List Bool :=
  if @decide (v ≤ a) (Classical.propDecidable _) then [false]
  else if @decide (b ≤ v) (Classical.propDecidable _) then [true] else []
private noncomputable def extremalList (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) : List Bool :=
  (List.range (n + 1)).flatMap fun i ↦ extremalElem a b (x i)
private lemma extremalList_eq_upcross {x : ℕ → ℝ} {a b : ℝ} (hab : a < b) (n : ℕ) :
    (upcrossBet x a b n = true ↔ (extremalList x a b n).getLast? = some false) ∧
      upcrossCount x a b n = upPairs (extremalList x a b n) := by
  induction n with
  | zero =>
    unfold extremalList extremalElem; by_cases h1 : x 0 ≤ a
    · simp [upcrossBet, upcrossCount, upPairs, h1]
    · by_cases h2 : b ≤ x 0 <;> simp [upcrossBet, upcrossCount, upPairs, h1, h2]
  | succ k ih =>
    rw [show extremalList x a b (k + 1) = extremalList x a b k ++ extremalElem a b (x (k + 1)) by
      simp only [extremalList, List.range_succ, List.flatMap_append, List.flatMap_singleton]]
    unfold extremalElem; by_cases h1 : x (k + 1) ≤ a
    · rw [ite_eq_left (by simp [h1])]
      exact ⟨by simp [upcrossBet, h1, show x (k + 1) < b by linarith],
        by simp [upcrossCount, show ¬ b ≤ x (k + 1) by linarith, upPairs_append_singleton, ih.2]⟩
    · rw [ite_eq_right (by simp [h1])]; by_cases h2 : b ≤ x (k + 1)
      · rw [ite_eq_left (by simp [h2])]; refine ⟨by simp [upcrossBet, h1, not_lt.mpr h2], ?_⟩
        simp only [upcrossCount, h2, decide_true, Bool.and_true, upPairs_append_singleton,
          and_true, ih.2]
        by_cases hb : upcrossBet x a b k = true
        · simp [hb, ih.1.mp hb]
        · simp [hb, show (extremalList x a b k).getLast? ≠ some false from fun h ↦ hb (ih.1.mpr h)]
      · rw [ite_eq_right (by simp [h2]), List.append_nil]
        refine ⟨by rw [← ih.1]; simp only [upcrossBet]; cases upcrossBet x a b k <;>
            simp [h1, not_le.mp h2], by simp [upcrossCount, h2, ih.2]⟩
private lemma extremalList_reverse (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    (extremalList x a b n).reverse = extremalList (fun i ↦ x (n - i)) a b n := by
  have hrev_elem : ∀ v : ℝ, (extremalElem a b v).reverse = extremalElem a b v := fun v ↦ by
    unfold extremalElem; split_ifs <;> rfl
  have hrev_range : (List.range (n + 1)).reverse = (List.range (n + 1)).map (fun i ↦ n - i) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [extremalList, List.reverse_flatMap, hrev_range, List.flatMap_map, extremalList]
  exact congrArg (List.flatMap · (List.range (n + 1))) (funext fun i ↦ hrev_elem (x (n - i)))
private lemma upcrossCount_le_rev_add_one {x : ℕ → ℝ} {a b : ℝ} (hab : a < b) (n : ℕ) :
    upcrossCount x a b n ≤ upcrossCount (fun i ↦ x (n - i)) a b n + 1 := by
  rw [(extremalList_eq_upcross hab n).2, (extremalList_eq_upcross hab n).2,
    ← extremalList_reverse x a b n, ← List.reverse_reverse (extremalList x a b n), upPairs_reverse]
  have h := downPairs_le_upPairs_add_head (extremalList x a b n).reverse
  rw [List.reverse_reverse]; split_ifs at h <;> omega
private lemma upcrossCount_gain_le {x : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hx : ∀ k, 0 ≤ x k) (N : ℕ) :
    (b - a) * (upcrossCount x a b N : ℝ) + ∑ k ∈ Finset.range N, (if upcrossBet x a b k then x k
    else 0) ≤ a + ∑ k ∈ Finset.range N, (if upcrossBet x a b k then x (k + 1) else 0) := by
  let Φ : ℕ → ℝ := fun k ↦
    (b - a) * (upcrossCount x a b k : ℝ) + if upcrossBet x a b k then x k - a else 0
  have hΦ : ∀ n : ℕ, Φ n + ∑ k ∈ Finset.range n, (if upcrossBet x a b k then x k else 0) ≤
      ∑ k ∈ Finset.range n, (if upcrossBet x a b k then x (k + 1) else 0) := fun n ↦ by
    induction n with
    | zero =>
      simp only [Φ, upcrossCount, Nat.cast_zero, mul_zero, zero_add, Finset.range_zero,
        Finset.sum_empty, add_zero]
      by_cases h0 : x 0 ≤ a <;> simp [upcrossBet, h0]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep : Φ (k + 1) - Φ k ≤ (if upcrossBet x a b k then x (k + 1) else 0) -
          (if upcrossBet x a b k then x k else 0) := by
        dsimp only [Φ]; by_cases hbk : upcrossBet x a b k = true
        · by_cases hbx : b ≤ x (k + 1)
          · simp [upcrossCount, upcrossBet, hbk, hbx, not_lt.mpr hbx]; linarith
          · simp [upcrossCount, upcrossBet, hbk, hbx, not_le.mp hbx]
        · have hbf := Bool.eq_false_iff.mpr hbk
          by_cases hxa : x (k + 1) ≤ a <;> simp [upcrossCount, upcrossBet, hbf, hxa]
      linarith
  have htail : -(if upcrossBet x a b N then x N - a else 0) ≤ a := by split_ifs <;> linarith [hx N]
  have hN := hΦ N; dsimp only [Φ] at hN; linarith
private lemma measurableSet_upcrossBet {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] (f : S → ℝ) (a b : ℝ) (k : ℕ) :
    MeasurableSet[Filtration.piLE k] {η : ℕ → S | upcrossBet (f ∘ η) a b k = true} := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{w : Fin (k + 1) → S | upcrossBet (fun i ↦ if h : i < k + 1 then f (w ⟨i, h⟩) else 0)
      a b k = true}, (Set.to_countable _).measurableSet, ?_⟩
  ext η; simp only [mem_preimage, mem_ofPred_eq]
  rw [upcrossBet_congr (y := f ∘ η) fun i hi ↦ by simp [show i < k + 1 by omega]]
private lemma measurable_upcrossCount {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] (f : S → ℝ) (a b : ℝ) (N : ℕ) :
    Measurable (fun η : ℕ → S ↦ upcrossCount (f ∘ η) a b N) := by
  let g : (Fin (N + 1) → S) → ℕ :=
    fun w ↦ upcrossCount (fun i ↦ if h : i < N + 1 then f (w ⟨i, h⟩) else 0) a b N
  rw [show (fun η : ℕ → S ↦ upcrossCount (f ∘ η) a b N) =
      g ∘ fun (η : ℕ → S) (i : Fin (N + 1)) ↦ η i.1 by
    ext η; exact (upcrossCount_congr fun i hi ↦ by simp [show i < N + 1 by omega]).symm]
  exact (measurable_of_countable g).comp (by fun_prop)
private lemma lintegral_upcrossCount_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {R : S → S → ℝ} (hR : IsStochasticMatrix R) {f : S → ℝ} {M : ℝ}
    (hf0 : ∀ s, 0 ≤ f s) (hfM : ∀ s, f s ≤ M) (hsup : ∀ s, Summable (fun t ↦ R s t * f t) ∧ ∑' t :
    S, R s t * f t ≤ f s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (x : S) (N : ℕ) : ∫⁻ η, (upcrossCount
    (f ∘ η) a b N : ℝ≥0∞) ∂(pathLaw R x) ≤ ENNReal.ofReal (a / (b - a)) := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hR; have _ := isProbabilityMeasure_pathLaw hR x
  set μ := pathLaw R x; let B : ℕ → Set (ℕ → S) := fun k ↦ {η | upcrossBet (f ∘ η) a b k = true}
  have hBm : ∀ k, MeasurableSet (B k) := fun k ↦
    Filtration.piLE.le k _ (measurableSet_upcrossBet f a b k)
  have hmeas_eval : ∀ n, Measurable (fun η : ℕ → S ↦ ENNReal.ofReal (f (η n))) := fun n ↦
    ((measurable_of_countable f).comp (measurable_pi_apply n)).ennreal_ofReal
  have hlin : ∀ k, ∫⁻ η in B k, ENNReal.ofReal (f (η (k + 1))) ∂μ ≤
      ∫⁻ η in B k, ENNReal.ofReal (f (η k)) ∂μ := fun k ↦ by
    set Br : S → Set (ℕ → S) := fun r ↦ B k ∩ (fun η ↦ η k) ⁻¹' {r}
    have hBr_pi : ∀ r, MeasurableSet[Filtration.piLE k] (Br r) := fun r ↦
      (measurableSet_upcrossBet f a b k).inter (by
        rw [Filtration.piLE_eq_comap_prefix]
        exact ⟨(fun w : Fin (k + 1) → S ↦ w (Fin.last k)) ⁻¹' {r},
          (measurableSet_singleton r).preimage (measurable_pi_apply _), by ext; simp⟩)
    have hBr_m : ∀ r, MeasurableSet (Br r) := fun r ↦ Filtration.piLE.le k _ (hBr_pi r)
    have hdisj : ∀ {A : Set (ℕ → S)} (m : ℕ),
        Pairwise (Disjoint on fun r : S ↦ A ∩ (fun η ↦ η m) ⁻¹' {r}) := fun _ _ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
    rw [show B k = ⋃ r : S, Br r by ext; simp [Br], lintegral_iUnion hBr_m (hdisj k),
      lintegral_iUnion hBr_m (hdisj k)]
    refine tsum_le_tsum fun r ↦ ?_
    have hBm_t : ∀ t, MeasurableSet (Br r ∩ (fun η ↦ η (k + 1)) ⁻¹' {t}) := fun t ↦
      (hBr_m r).inter ((measurableSet_singleton t).preimage (measurable_pi_apply (k + 1)))
    have hprob : ∀ t,
        μ (Br r ∩ (fun η ↦ η (k + 1)) ⁻¹' {t}) = ENNReal.ofReal (R r t) * μ (Br r) := fun t ↦ by
      rw [show μ = markovChainLaw (Measure.dirac x) (transitionKernelOfMatrix R) from
          pathLaw_eq_markovChainLaw hR x,
        Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x)
          (transitionKernelOfMatrix R) k (hBr_pi r) (measurableSet_singleton t),
        setLIntegral_congr_fun (hBr_m r) (g := fun _ ↦ ENNReal.ofReal (R r t)) fun η hη ↦ by
          dsimp only; rw [show η k = r from hη.2, transitionKernelOfMatrix_apply_singleton],
        MeasureTheory.setLIntegral_const]
    have hlhs : ∫⁻ η in Br r, ENNReal.ofReal (f (η (k + 1))) ∂μ =
        μ (Br r) * ∑' t : S, ENNReal.ofReal (R r t) * ENNReal.ofReal (f t) := by
      conv_lhs => rw [show Br r = ⋃ t : S, Br r ∩ (fun η ↦ η (k + 1)) ⁻¹' {t} by ext; simp]
      rw [lintegral_iUnion hBm_t (hdisj (k + 1)), ← ENNReal.tsum_mul_left]
      exact tsum_congr fun t ↦ by
        rw [setLIntegral_congr_fun (hBm_t t) (g := fun _ ↦ ENNReal.ofReal (f t))
          (fun η hη ↦ by dsimp only; rw [show η (k + 1) = t from hη.2]),
          MeasureTheory.setLIntegral_const, hprob t]; ac_rfl
    have hrhs : ∫⁻ η in Br r, ENNReal.ofReal (f (η k)) ∂μ = μ (Br r) * ENNReal.ofReal (f r) := by
      rw [setLIntegral_congr_fun (hBr_m r) (g := fun _ ↦ ENNReal.ofReal (f r))
        (fun η hη ↦ by dsimp only; rw [show η k = r from hη.2]),
        MeasureTheory.setLIntegral_const, mul_comm]
    rw [hlhs, hrhs]; gcongr
    rw [show ∑' t : S, ENNReal.ofReal (R r t) * ENNReal.ofReal (f t) =
        ENNReal.ofReal (∑' t : S, R r t * f t) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (hR.nonneg r t) (hf0 t)) (hsup r).1]
      exact tsum_congr fun t ↦ (ENNReal.ofReal_mul (hR.nonneg r t)).symm]
    exact ENNReal.ofReal_le_ofReal (hsup r).2
  have hpt : ∀ η : ℕ → S, ENNReal.ofReal (b - a) * (upcrossCount (f ∘ η) a b N : ℝ≥0∞) +
        ∑ k ∈ Finset.range N, (B k).indicator (fun η ↦ ENNReal.ofReal (f (η k))) η ≤
      ENNReal.ofReal a + ∑ k ∈ Finset.range N,
        (B k).indicator (fun η ↦ ENNReal.ofReal (f (η (k + 1)))) η := fun η ↦ by
    have hnn : ∀ g : ℕ → S, ∀ k ∈ Finset.range N,
        0 ≤ if upcrossBet (f ∘ η) a b k then f (g k) else 0 := fun _ _ _ ↦ by
      split_ifs <;> [exact hf0 _; exact le_rfl]
    have h0 := ENNReal.ofReal_le_ofReal
      (upcrossCount_gain_le (x := f ∘ η) (b := b) ha (fun _ ↦ hf0 _) N)
    dsimp only [Function.comp_apply] at h0
    rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k hk ↦ hnn η k hk), ENNReal.ofReal_add ha (Finset.sum_nonneg fun k hk ↦
      hnn (fun j ↦ η (j + 1)) k hk), ENNReal.ofReal_mul (sub_nonneg.mpr hab.le),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ hnn η k hk),
      ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ hnn (fun j ↦ η (j + 1)) k hk)] at h0
    refine le_trans (le_of_eq ?_) (h0.trans_eq ?_) <;> congr 1 <;>
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : upcrossBet (f ∘ η) a b k = true <;> simp [B, h]
  have hmeas_u : Measurable (fun η : ℕ → S ↦ (upcrossCount (f ∘ η) a b N : ℝ≥0∞)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_upcrossCount f a b N)
  have hint := lintegral_mono (μ := μ) hpt
  rw [lintegral_add_left (hmeas_u.const_mul _), lintegral_const_mul _ hmeas_u,
    lintegral_finsetSum _ (fun k _ ↦ (hmeas_eval k).indicator (hBm k)),
    lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ (fun k _ ↦ (hmeas_eval (k + 1)).indicator (hBm k))] at hint
  simp_rw [lintegral_indicator (hBm _)] at hint
  have hS_ne_top : ∑ k ∈ Finset.range N, ∫⁻ η in B k, ENNReal.ofReal (f (η k)) ∂μ ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun k _ ↦ (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal
      (hfM _)).trans_lt (MeasureTheory.setLIntegral_const (B k) _ ▸
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hab), ENNReal.le_div_iff_mul_le (Or.inl
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (ENNReal.add_le_add_iff_right hS_ne_top).mp
    (hint.trans (add_le_add_right (Finset.sum_le_sum fun k _ ↦ hlin k) _))

/-! #### Exact cylinder time-reversal and Dynkin–Hunt convergence -/

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma exists_finset_exhaustion (o : V) :
    ∃ E : ℕ → Finset V, o ∈ E 0 ∧ Monotone E ∧ ⋃ m : ℕ, (E m : Set V) = Set.univ := by
  classical
  have _ : Nonempty V := ⟨o⟩; obtain ⟨e, he⟩ := exists_surjective_nat V
  refine ⟨fun m ↦ insert o ((Finset.range (m + 1)).image e), Finset.mem_insert_self o _,
    fun m n hmn ↦ Finset.insert_subset_insert o (Finset.image_subset_image
      (Finset.range_mono (Nat.add_le_add_right hmn 1))), ?_⟩
  ext v; obtain ⟨m, rfl⟩ := he v; simp only [mem_iUnion, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_image, Finset.mem_range, mem_univ, iff_true]
  exact ⟨m, Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩⟩
private lemma prod_div_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) (hg : ∀ i, g i ≠ 0) :
    ∏ j : Fin n, (g j.castSucc / g j.succ) = g 0 / g (Fin.last n) := by
  induction n with
  | zero => simp [div_self (hg 0)]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
    rw [ih (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc),
      show (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) from rfl, Fin.castSucc_zero]
    field_simp [hg (Fin.last m).castSucc]
omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma cylinder_inter_escape_eq (E : Finset V) (n : ℕ) (w : Fin (n + 1) → V) :
    {ω : ℕ → V | (∀ i : Fin (n + 1), ω i.1 = w i) ∧ ∀ k ≥ 1, ω (n + k) ∉ E} =
      ((fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w}) ∩
        ((shift V)^[n] ⁻¹' escapeEvent E) := by
  ext ω; simp [funext_iff, mem_escapeEvent, Nat.add_comm]
private lemma rev_cylinder_eq {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht : IsTransientChain P)
    {o : V} (hr : IsReachableFrom P o) [MeasurableSpace (Option V)] [MeasurableSingletonClass
    (Option V)] (E : Finset V) (n : ℕ) (w : Fin (n + 1) → V) {z : V} (hwz : w (Fin.last n) = z) :
    pathLaw P o {ω | (∀ i : Fin (n + 1), ω i.1 = w i) ∧ ∀ k ≥ 1, ω (n + k) ∉ E} = ENNReal.ofReal
    (greenFun P o z) * escapeProbENNReal P E z * pathLaw (revMatrix P o) (some z) {η | (∀ i : Fin (n
    + 1), η i.1 = some (w (Fin.rev i))) ∧ η (n + 1) = none} := by
  classical
  have hR := isStochasticMatrix_revMatrix hP ht hr
  have hpos : ∀ v, 0 < greenFun P o v := (isReachableFrom_iff_forall_greenFun_pos hP ht o).mp hr
  have hcyl_esc : pathLaw P o {ω | (∀ i : Fin (n + 1), ω i.1 = w i) ∧ ∀ k ≥ 1, ω (n + k) ∉ E} =
      pathLaw P o {ω | ∀ i : Fin (n + 1), ω i.1 = w i} * escapeProbENNReal P E z := by
    rw [cylinder_inter_escape_eq, pathLaw_inter_shift_of_prefix_const hP o z n
        (measurableSet_singleton w) (fun _ hw' ↦ by rw [mem_singleton_iff.mp hw', hwz])
        (measurableSet_escapeEvent E),
      show ((fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w}) =
        {ω | ∀ i : Fin (n + 1), ω i.1 = w i} by ext; simp [funext_iff], escapeProbENNReal_def]
  let w' : Fin (n + 2) → Option V := fun i ↦
    if h : i.1 < n + 1 then some (w (Fin.rev ⟨i.1, h⟩)) else none
  have hcylR : {η : ℕ → Option V | (∀ i : Fin (n + 1), η i.1 = some (w (Fin.rev i))) ∧
      η (n + 1) = none} = {η | ∀ i : Fin (n + 2), η i.1 = w' i} := by
    ext η; simp only [mem_ofPred_eq, w']
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ by simpa [i.2] using h ⟨i.1, by omega⟩,
      by simpa using h (Fin.last (n + 1))⟩⟩
    by_cases hi : i.1 < n + 1
    · rw [dite_eq_left hi]; exact h1 ⟨i.1, hi⟩
    · rw [dite_eq_right hi, show i.1 = n + 1 by omega]; exact h2
  rw [hcyl_esc, pathLaw_cylinder_eq_prod hP n o w, hcylR,
    pathLaw_cylinder_eq_prod hR (n + 1) (some z) w',
    show w' 0 = some z by simp [w', ← hwz], ite_eq_left rfl, one_mul, Fin.prod_univ_castSucc]
  have hlast : revMatrix P o (w' (Fin.last n).castSucc) (w' (Fin.last n).succ) =
      (if w 0 = o then 1 else 0) / greenFun P o (w 0) := by
    rw [show w' (Fin.last n).castSucc = some (w 0) by
          simp only [w', Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, ↓reduceDIte]
          congr 2; ext; simp,
      show w' (Fin.last n).succ = none by simp [w'], revMatrix_some_none]
  set p := ∏ j : Fin n, P (w j.castSucc) (w j.succ)
  have hprod : ∏ i : Fin n, ENNReal.ofReal (revMatrix P o (w' i.castSucc.castSucc)
      (w' i.castSucc.succ)) = ENNReal.ofReal (greenFun P o (w 0) / greenFun P o z * p) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hR.nonneg _ _]; congr 1
    have hterm : ∀ i : Fin n, revMatrix P o (w' i.castSucc.castSucc) (w' i.castSucc.succ) =
        greenFun P o (w (Fin.rev i).castSucc) / greenFun P o (w (Fin.rev i).succ) *
          P (w (Fin.rev i).castSucc) (w (Fin.rev i).succ) := fun i ↦ by
      rw [show w' i.castSucc.castSucc = some (w (Fin.rev i).succ) by
            simp only [w', Fin.val_castSucc, show i.1 < n + 1 by omega, ↓reduceDIte]
            congr 2; ext; simp [Fin.rev]; omega,
        show w' i.castSucc.succ = some (w (Fin.rev i).castSucc) by
            simp only [w', Fin.val_succ, Fin.val_castSucc, show i.1 + 1 < n + 1 by omega,
              ↓reduceDIte]; congr 2; ext; simp [Fin.rev], revMatrix_some_some]
    simp_rw [hterm]; exact (Fintype.prod_equiv Fin.revPerm _ (fun j : Fin n ↦
        greenFun P o (w j.castSucc) / greenFun P o (w j.succ) * P (w j.castSucc) (w j.succ))
        fun _ ↦ rfl).trans (by
      rw [Finset.prod_mul_distrib, prod_div_telescope (fun i ↦ greenFun P o (w i))
        (fun i ↦ (hpos (w i)).ne'), hwz])
  rw [hprod, hlast, ← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hP.nonneg _ _]; by_cases hwo : o = w 0
  · have hnn : 0 ≤ p := Finset.prod_nonneg fun j _ ↦ hP.nonneg _ _
    rw [ite_eq_left hwo, ite_eq_left hwo.symm, one_mul,
      show ENNReal.ofReal (greenFun P o z) * escapeProbENNReal P E z *
          (ENNReal.ofReal (greenFun P o (w 0) / greenFun P o z * p) *
            ENNReal.ofReal (1 / greenFun P o (w 0))) =
        (ENNReal.ofReal (greenFun P o z) * (ENNReal.ofReal (greenFun P o (w 0) /
          greenFun P o z * p) * ENNReal.ofReal (1 / greenFun P o (w 0)))) *
        escapeProbENNReal P E z by ac_rfl]
    congr 1; rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (hpos _).le (hpos _).le) hnn),
      ← ENNReal.ofReal_mul (hpos z).le]
    congr 1; dsimp only [p]; field_simp [(hpos z).ne', (hpos (w 0)).ne']
  · simp [hwo, Ne.symm hwo]
private lemma lintegral_upcrossCount_lastExitTime_le {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht
    : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) {a b : ℝ} (ha : 0 ≤ a) (hab : a
    < b) {E : Finset V} (ho : o ∈ E) : ∫⁻ ω, (upcrossCount (martinKernel P o u ∘ ω) a b
    (lastExitTime E ω) : ℝ≥0∞) ∂(pathLaw P o) ≤ ENNReal.ofReal (a / (b - a)) + 1 := by
  classical
  let _ : MeasurableSpace (Option V) := ⊤
  have _ : MeasurableSingletonClass (Option V) := ⟨fun _ ↦ trivial⟩
  have hR := isStochasticMatrix_revMatrix hP ht hr; set R := revMatrix P o
  set U : ℕ → (ℕ → V) → ℝ≥0∞ := fun N ω ↦ (upcrossCount (martinKernel P o u ∘ ω) a b N : ℝ≥0∞)
  set UR : ℕ → (ℕ → Option V) → ℝ≥0∞ := fun N η ↦
    (upcrossCount (revMartinKernel P o u ∘ η) a b N : ℝ≥0∞)
  let G : (ℕ → Option V) → ℝ≥0∞ := fun η ↦ (⨆ N : ℕ, UR N η) + 1
  have hUR_sup : ∀ z : V, ∫⁻ η, (⨆ N : ℕ, UR N η) ∂(pathLaw R (some z)) ≤
      ENNReal.ofReal (a / (b - a)) := fun z ↦ by
    rw [lintegral_iSup (f := UR) (fun N ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
        (measurable_upcrossCount (revMartinKernel P o u) a b N))
      (fun _ _ hmn _ ↦ Nat.cast_le.mpr (upcrossCount_mono _ _ _ hmn))]
    exact iSup_le fun N ↦ lintegral_upcrossCount_le hR (revMartinKernel_nonneg P o u)
      (revMartinKernel_le_martinBound hP ht hr u)
      (tsum_revMatrix_mul_revMartinKernel_le hP ht hr u) ha hab (some z) N
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_biUnion_lastExitStateEvent hP ht ho),
    lintegral_biUnion_finset (pairwiseDisjoint_lastExitStateEvent E)
      (fun z _ ↦ measurableSet_lastExitStateEvent E z)]
  have hterm : ∀ z ∈ E, ∫⁻ ω in lastExitStateEvent E z, U (lastExitTime E ω) ω ∂(pathLaw P o) ≤
      greenFunENNReal P o z * escapeProbENNReal P E z * (ENNReal.ofReal (a / (b - a)) + 1) := by
    intro z hz
    set c := ENNReal.ofReal (greenFun P o z) * escapeProbENNReal P E z; set ν := pathLaw R (some z)
    rw [lastExitStateEvent_def,
      lintegral_iUnion (measurableSet_lastExitAtEvent E z) (pairwise_disjoint_lastExitAtEvent hz)]
    let A : ℕ → Set (ℕ → Option V) := fun n ↦
      {η | (∀ i : Fin (n + 1), (η i.1).isSome) ∧ η (n + 1) = none}
    have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦ by
      rw [show A n = (⋂ i : Fin (n + 1), (fun η : ℕ → Option V ↦ η i.1) ⁻¹' {s | s.isSome}) ∩
          (fun η : ℕ → Option V ↦ η (n + 1)) ⁻¹' {none} by ext; simp [A]]
      exact (MeasurableSet.iInter fun _ ↦ MeasurableSet.preimage (by trivial) (measurable_pi_apply
        _)).inter ((measurableSet_singleton _).preimage (measurable_pi_apply _))
    have hA_d : Pairwise (Disjoint on A) := fun m n hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro η hm hn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hn.1 ⟨m + 1, by omega⟩; rw [hm.2] at this; simp at this
      · have := hm.1 ⟨n + 1, by omega⟩; rw [hn.2] at this; simp at this
    have hstep : ∀ n : ℕ, ∫⁻ ω in lastExitAtEvent E z n, U (lastExitTime E ω) ω ∂(pathLaw P o) ≤
        c * ∫⁻ η in A n, G η ∂ν := fun n ↦ by
      rw [setLIntegral_congr_fun (measurableSet_lastExitAtEvent E z n) (g := U n)
        fun ω hω ↦ by rw [lastExitTime_eq_of_mem_lastExitAtEvent hz hω]]
      let cyl : (Fin (n + 1) → V) → Set (ℕ → V) := fun w ↦
        {ω | (∀ i : Fin (n + 1), ω i.1 = w i) ∧ ∀ k ≥ 1, ω (n + k) ∉ E}
      let cylR : (Fin (n + 1) → V) → Set (ℕ → Option V) := fun w ↦
        {η | (∀ i : Fin (n + 1), η i.1 = some (w (Fin.rev i))) ∧ η (n + 1) = none}
      have hcyl_m : ∀ w, MeasurableSet (cyl w) := fun w ↦ by
        rw [show cyl w = ((fun (ω : ℕ → V) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w}) ∩
            ((shift V)^[n] ⁻¹' escapeEvent E) from cylinder_inter_escape_eq E n w]
        exact ((measurableSet_singleton w).preimage (by fun_prop)).inter
          ((measurableSet_escapeEvent E).preimage (measurable_shift_iterate n))
      have hcylR_m : ∀ w, MeasurableSet (cylR w) := fun w ↦ by
        rw [show cylR w = ((fun (η : ℕ → Option V) (i : Fin (n + 1)) ↦ η i.1) ⁻¹'
            {fun i ↦ some (w (Fin.rev i))}) ∩ (fun η : ℕ → Option V ↦ η (n + 1)) ⁻¹' {none} by
          ext; simp [cylR, funext_iff]]
        exact ((measurableSet_singleton _).preimage (by fun_prop)).inter
          ((measurableSet_singleton none).preimage (measurable_pi_apply _))
      let I := {w : Fin (n + 1) → V // w (Fin.last n) = z}
      have hcyl_d : Pairwise (Disjoint on fun w : I ↦ cyl w.1) := fun _ _ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
        exact hne (Subtype.ext (funext fun i ↦ (h1 i).symm.trans (h2 i)))
      have hcylR_d : Pairwise (Disjoint on fun w : I ↦ cylR w.1) := fun _ _ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; rintro η ⟨h1, _⟩ ⟨h2, _⟩
        exact hne (Subtype.ext (funext fun i ↦ by
          simpa [Fin.rev_rev] using Option.some_injective _ ((h1 (Fin.rev i)).symm.trans (h2 _))))
      have hlast_eq : lastExitAtEvent E z n = ⋃ w : I, cyl w.1 := by
        ext ω; simp only [mem_lastExitAtEvent, mem_iUnion, cyl, mem_ofPred_eq, I, Subtype.exists]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ω i.1, h1, fun _ ↦ rfl, h2⟩,
          fun ⟨_, hw, h1, h2⟩ ↦ ⟨(h1 (Fin.last n)).trans hw, h2⟩⟩
      rw [hlast_eq, lintegral_iUnion (fun w : I ↦ hcyl_m w.1) hcyl_d]
      calc ∑' w : I, ∫⁻ ω in cyl w.1, U n ω ∂(pathLaw P o)
          ≤ ∑' w : I, c * ∫⁻ η in cylR w.1, G η ∂ν := tsum_le_tsum fun w ↦ by
            set xw : ℕ → ℝ := fun i ↦ if h : i < n + 1 then martinKernel P o u (w.1 ⟨i, h⟩) else 0
            rw [setLIntegral_congr_fun (hcyl_m w.1) (g := fun _ ↦ (upcrossCount xw a b n : ℝ≥0∞))
                fun ω hω ↦ congrArg (Nat.cast : ℕ → ℝ≥0∞) (upcrossCount_congr fun i hi ↦ by
                  simp only [xw, Function.comp_apply, show i < n + 1 by omega, ↓reduceDIte]
                  rw [hω.1 ⟨i, by omega⟩]),
              MeasureTheory.setLIntegral_const, rev_cylinder_eq hP ht hr E n w.1 w.2,
              show (upcrossCount xw a b n : ℝ≥0∞) * (c * ν (cylR w.1)) =
                c * ((upcrossCount xw a b n : ℝ≥0∞) * ν (cylR w.1)) by ac_rfl]
            have hrev : (upcrossCount xw a b n : ℝ≥0∞) ≤
                (upcrossCount (fun i ↦ xw (n - i)) a b n : ℝ≥0∞) + 1 := by
              exact_mod_cast upcrossCount_le_rev_add_one hab n
            refine mul_le_mul_right ((mul_le_mul_left hrev _).trans ?_) _
            rw [← MeasureTheory.setLIntegral_const]
            refine setLIntegral_mono' (hcylR_m w.1) fun η hη ↦ add_le_add_left ?_ 1
            rw [show (upcrossCount (fun i ↦ xw (n - i)) a b n : ℝ≥0∞) = UR n η from
              congrArg (Nat.cast : ℕ → ℝ≥0∞) (upcrossCount_congr fun i hi ↦ by
                simp only [xw, Function.comp_apply, show n - i < n + 1 by omega, ↓reduceDIte]
                rw [hη.1 ⟨i, by omega⟩, revMartinKernel_some]
                exact congrArg (martinKernel P o u) (congrArg w.1 (by ext; simp [Fin.rev])))]
            exact le_iSup (fun N ↦ UR N η) n
        _ = c * ∫⁻ η in ⋃ w : I, cylR w.1, G η ∂ν := by
            rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun w : I ↦ hcylR_m w.1) hcylR_d]
        _ ≤ c * ∫⁻ η in A n, G η ∂ν := mul_le_mul_right (lintegral_mono_set fun η hη ↦ by
            obtain ⟨_, h1, h2⟩ := mem_iUnion.mp hη; exact ⟨fun i ↦ by rw [h1 i]; rfl, h2⟩) _
    calc ∑' n : ℕ, ∫⁻ ω in lastExitAtEvent E z n, U (lastExitTime E ω) ω ∂(pathLaw P o)
        ≤ ∑' n : ℕ, c * ∫⁻ η in A n, G η ∂ν := tsum_le_tsum hstep
      _ = c * ∫⁻ η in ⋃ n : ℕ, A n, G η ∂ν := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion hA_m hA_d]
      _ ≤ c * ∫⁻ η, G η ∂ν := by gcongr; exact Measure.restrict_le_self
      _ ≤ greenFunENNReal P o z * escapeProbENNReal P E z * (ENNReal.ofReal (a / (b - a)) + 1) := by
          have _ := isProbabilityMeasure_pathLaw hR (some z)
          dsimp only [c, G]; rw [ofReal_greenFun (ht.greenFunENNReal_ne_top hP o z)]; gcongr
          rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
          gcongr; exact hUR_sup z
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [← Finset.sum_mul, sum_greenFunENNReal_mul_escapeProbENNReal_eq_one hP ht ho, one_mul])
private lemma ae_tendsto_martinKernel_root {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    ∀ᵐ ω ∂(pathLaw P o), ∃ L : ℝ, Tendsto (fun n ↦ martinKernel P o u (ω n)) atTop (𝓝 L) := by
  classical
  have hbound_rat : ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᵐ ω ∂(pathLaw P o),
      ⨆ N : ℕ, (upcrossCount (martinKernel P o u ∘ ω) a b N : ℝ≥0∞) ≠ ⊤ := fun a b ha hab ↦ by
    set U : ℕ → (ℕ → V) → ℝ≥0∞ := fun N ω ↦ (upcrossCount (martinKernel P o u ∘ ω) a b N : ℝ≥0∞)
    obtain ⟨E, hEo, hEmono, hEuniv⟩ := exists_finset_exhaustion o
    set T : Set (ℕ → V) := {ω | ω 0 = o ∧ Tendsto ω atTop cofinite}; have hT_m : MeasurableSet T :=
      ((measurableSet_singleton o).preimage (measurable_pi_apply 0)).inter
        measurableSet_tendsto_cofinite
    have hUm : ∀ n, Measurable (U n) := fun n ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_upcrossCount (martinKernel P o u) a b n)
    have hmeas_U : ∀ m : ℕ, Measurable (fun ω : ℕ → V ↦ U (lastExitTime (E m) ω) ω) :=
      fun m s hs ↦ by
        rw [show (fun ω : ℕ → V ↦ U (lastExitTime (E m) ω) ω) ⁻¹' s =
            ⋃ n : ℕ, (lastExitTime (E m) ⁻¹' {n}) ∩ (U n ⁻¹' s) by ext; simp]
        exact MeasurableSet.iUnion fun n ↦ ((measurableSet_singleton n).preimage
          (measurable_lastExitTime (E m))).inter (hs.preimage (hUm n))
    let F : ℕ → (ℕ → V) → ℝ≥0∞ := fun m ↦ T.indicator (fun ω ↦ U (lastExitTime (E m) ω) ω)
    have hF_mono : Monotone F := fun m n hmn ω ↦ by
      by_cases hω : ω ∈ T
      · simp only [F, Set.indicator_of_mem hω]; have hne : {k : ℕ | ω k ∈ E m}.Nonempty :=
          ⟨0, by simp only [mem_ofPred_eq]; rw [hω.1]; exact hEmono (Nat.zero_le m) hEo⟩
        exact Nat.cast_le.mpr (upcrossCount_mono _ _ _ (csSup_le_csSup
          (finite_mem_finset_of_cofinite hω.2 (E n)).bddAbove hne fun k hk ↦ hEmono hmn hk))
      · simp [F, hω]
    have hae_sup : (fun ω : ℕ → V ↦ ⨆ N : ℕ, U N ω) =ᵐ[pathLaw P o] fun ω ↦ ⨆ m : ℕ, F m ω := by
      filter_upwards [(ae_coord_zero_eq hP o).and (ae_tendsto_cofinite hP ht o)] with ω hω
      have hωT : ω ∈ T := hω; simp only [F, Set.indicator_of_mem hωT]
      refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun m ↦ le_iSup (fun N ↦ U N ω) _)
      obtain ⟨m, hm⟩ := mem_iUnion.mp (show ω N ∈ ⋃ m : ℕ, (E m : Set V) by rw [hEuniv]; trivial)
      exact (Nat.cast_le.mpr (upcrossCount_mono _ _ _ (le_csSup (finite_mem_finset_of_cofinite hω.2
        (E m)).bddAbove hm))).trans (le_iSup (fun m ↦ U (lastExitTime (E m) ω) ω) m)
    have hlt : ∫⁻ ω, (⨆ N : ℕ, U N ω) ∂(pathLaw P o) < ⊤ := by
      rw [lintegral_congr_ae hae_sup, lintegral_iSup (fun m ↦ (hmeas_U m).indicator hT_m) hF_mono]
      exact (iSup_le fun m ↦ (lintegral_mono fun ω ↦ Set.indicator_le_self _ _ ω).trans
        (lintegral_upcrossCount_lastExitTime_le hP ht hr u ha hab (hEmono (Nat.zero_le m)
        hEo))).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
    exact (ae_lt_top (Measurable.iSup hUm) hlt.ne).mono fun _ h ↦ h.ne
  have hall : ∀ᵐ ω ∂(pathLaw P o), ∀ p q : ℚ, (0 : ℚ) ≤ p → p < q → ⨆ N : ℕ, (upcrossCount
    (martinKernel P o u ∘ ω) (p : ℝ) (q : ℝ) N : ℝ≥0∞) ≠ ⊤ := ae_all_iff.mpr fun p ↦ ae_all_iff.mpr
    fun q ↦ if hp : (0 : ℚ) ≤ p then if hpq : p < q then (hbound_rat p q (Rat.cast_nonneg.mpr hp)
    (Rat.cast_lt.mpr hpq)).mono fun _ h _ _ ↦ h else Eventually.of_forall fun _ _ h ↦ absurd h hpq
    else Eventually.of_forall fun _ h _ ↦ absurd h hp
  filter_upwards [hall] with ω hω
  let x : ℕ → ℝ := martinKernel P o u ∘ ω
  have hx_mem : ∀ n : ℕ, x n ∈ Set.Icc (0 : ℝ) (martinBound P o u) := fun n ↦ ⟨martinKernel_nonneg P
    o u (ω n), martinKernel_le_martinBound hP ht ((isReachableFrom_iff_forall_visitProb_pos hP ht
    o).mp hr u) (ω n)⟩
  obtain ⟨L, hL_mem, φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hx_mem
  refine ⟨L, ?_⟩; by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfar⟩ := hnot
  obtain ⟨idx, hidx_mono, hidx_far⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfar)
  obtain ⟨M, hM, θ, hθ, hθ_lim⟩ := isCompact_Icc.tendsto_subseq fun k ↦ hx_mem (idx k)
  have hML : M ≠ L := fun heq ↦ by
    subst heq; have h0 : ε ≤ 0 := ge_of_tendsto (by simpa using (hθ_lim.sub_const M).abs)
      (Eventually.of_forall fun k ↦ by simpa [x, Real.dist_eq] using hidx_far (θ k))
    linarith
  have hcontra : ∀ {c₁ c₂ : ℝ} {α β : ℕ → ℕ}, 0 ≤ c₁ → c₁ < c₂ → StrictMono α →
      Tendsto (x ∘ α) atTop (𝓝 c₁) → StrictMono β → Tendsto (x ∘ β) atTop (𝓝 c₂) → False := by
    intro c₁ c₂ α β hc₁ hlt hα hα_lim hβ hβ_lim
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt; obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
    have hp0 : (0 : ℚ) ≤ p := by exact_mod_cast (hc₁.trans hp1.le)
    obtain ⟨K1, hK1⟩ := eventually_atTop.mp (hα_lim.eventually (ge_mem_nhds hp1))
    obtain ⟨K2, hK2⟩ := eventually_atTop.mp (hβ_lim.eventually (le_mem_nhds hq2))
    refine hω p q hp0 (Rat.cast_lt.mp hq1)
      (eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_))
    have hgrow : ∀ k : ℕ, ∃ N : ℕ, k ≤ upcrossCount x (p : ℝ) (q : ℝ) N := fun k ↦ by
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨N, hN⟩ := ih; have hs : N ≤ α (N + K1) := (Nat.le_add_right N K1).trans (hα.id_le _)
        have ht_lt : α (N + K1) < β (α (N + K1) + 1 + K2) :=
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ K2)).trans_le (hβ.id_le _)
        exact ⟨_, (Nat.add_le_add_right (hN.trans (upcrossCount_mono x p q hs)) 1).trans
          (upcrossCount_add_one_le_of_le_of_ge hq1 ht_lt
            (hK1 _ (Nat.le_add_left K1 N)) (hK2 _ (Nat.le_add_left K2 _)))⟩
    obtain ⟨k, hk⟩ := exists_nat_gt r.toReal; obtain ⟨N, hN⟩ := hgrow k
    exact ((ENNReal.ofReal_toReal hr.ne).symm.trans_le ((ENNReal.ofReal_le_ofReal hk.le).trans_eq
      (ENNReal.ofReal_natCast k))).trans ((Nat.cast_le.mpr hN).trans
      (le_iSup (fun N ↦ (upcrossCount x (p : ℝ) (q : ℝ) N : ℝ≥0∞)) N))
  rcases lt_or_gt_of_ne hML with hlt | hgt
  · exact hcontra hM.1 hlt (hidx_mono.comp hθ) hθ_lim hφ hφ_lim
  · exact hcontra hL_mem.1 hgt hφ hφ_lim (hidx_mono.comp hθ) hθ_lim
/-- Trajectories converging to some point in the Martin boundary `∂_M V`. -/
def martinConvEvent (P : V → V → ℝ) (o : V) : Set (ℕ → V) := {ω | ∃ ξ : MartinBoundary P o,
    Tendsto (fun n ↦ toMartinCompactification P o (ω n)) atTop (𝓝 ξ.toCompactification)}
theorem martinConvEvent_def (P : V → V → ℝ) (o : V) :
    martinConvEvent P o = {ω | ∃ ξ : MartinBoundary P o,
      Tendsto (fun n ↦ toMartinCompactification P o (ω n)) atTop (𝓝 ξ.toCompactification)} := rfl
@[simp, grind =] theorem mem_martinConvEvent {P : V → V → ℝ} {o : V} {ω : ℕ → V} :
    ω ∈ martinConvEvent P o ↔ ∃ ξ : MartinBoundary P o,
      Tendsto (fun n ↦ toMartinCompactification P o (ω n)) atTop (𝓝 ξ.toCompactification) := Iff.rfl
theorem mem_martinConvEvent_iff_clamped {P : V → V → ℝ} {o : V} {ω : ℕ → V} :
    ω ∈ martinConvEvent P o ↔ Tendsto ω atTop cofinite ∧ ∀ u : V, ∃ L : ℝ,
      Tendsto (fun n ↦ min (martinKernel P o u (ω n)) (martinBound P o u)) atTop (𝓝 L) := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun ⟨hcof, hK⟩ ↦ ?_⟩
  · have hm := tendsto_toMartinCompactification_toCompactification_iff_min.mp hξ
    exact ⟨hm.1, fun u ↦ ⟨martinKernelBoundary P o u ξ, hm.2 u⟩⟩
  · obtain ⟨ξ, φ, hφ, hφ_lim⟩ := exists_subseq_tendsto_martinBoundary (P := P) (o := o) hcof
    refine ⟨ξ, tendsto_toMartinCompactification_toCompactification_iff_min.mpr ⟨hcof, fun u ↦ ?_⟩⟩
    obtain ⟨L, hL⟩ := hK u
    rwa [tendsto_nhds_unique (hL.comp hφ.tendsto_atTop)
      ((tendsto_toMartinCompactification_toCompactification_iff_min.mp hφ_lim).2 u)] at hL
/-- `martinConvEvent P o` is Borel measurable unconditionally. -/
theorem measurableSet_martinConvEvent (P : V → V → ℝ) (o : V) :
    MeasurableSet (martinConvEvent P o) := by
  let g : V → V → ℝ := fun u v ↦ min (martinKernel P o u v) (martinBound P o u)
  rw [show martinConvEvent P o = {ω : ℕ → V | Tendsto ω atTop cofinite} ∩
      (⋂ u : V, ⋂ m : ℕ, ⋃ N : ℕ, ⋂ i ≥ N, ⋂ j ≥ N,
        {ω : ℕ → V | |g u (ω i) - g u (ω j)| ≤ 1 / ((m : ℝ) + 1)}) by
    ext ω; rw [mem_martinConvEvent_iff_clamped]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine and_congr Iff.rfl (forall_congr' fun u ↦ ⟨fun ⟨L, hL⟩ m ↦ ?_, fun hcauchy ↦
      cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)⟩)
    · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL) (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      have h1 := (hN i hi).le; have h2 := (hN j hj).le; rw [Real.dist_eq] at h1 h2
      have htri := abs_sub_le (g u (ω i)) L (g u (ω j)); rw [abs_sub_comm L _] at htri
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsum : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      change |g u (ω i) - g u (ω j)| ≤ 1 / ((m : ℝ) + 1); linarith
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := hcauchy m
      exact ⟨N, fun i hi j hj ↦ lt_of_le_of_lt (by simpa [Real.dist_eq] using hN i hi j hj)
        (by simpa [one_div] using hm)⟩]
  exact measurableSet_tendsto_cofinite.inter (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun
    _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.biInter (Set.to_countable _) fun i _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ measurableSet_Iic.preimage
    (continuous_abs.measurable.comp (((measurable_of_countable (g u)).comp (measurable_pi_apply
    i)).sub ((measurable_of_countable (g u)).comp (measurable_pi_apply j)))))
theorem preimage_shift_martinConvEvent (P : V → V → ℝ) (o : V) :
    shift V ⁻¹' martinConvEvent P o = martinConvEvent P o := by
  ext ω; exact exists_congr fun _ ↦
    tendsto_add_atTop_iff_nat (f := fun n ↦ toMartinCompactification P o (ω n)) 1
theorem preimage_shift_iterate_martinConvEvent (P : V → V → ℝ) (o : V) (k : ℕ) :
    (shift V)^[k] ⁻¹' martinConvEvent P o = martinConvEvent P o := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ', preimage_comp, preimage_shift_martinConvEvent, ih]
/-- **Dynkin–Hunt boundary convergence at the root `o`**. -/
theorem ae_tendsto_martinBoundary_root {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) :
    ∀ᵐ ω ∂(pathLaw P o), ω ∈ martinConvEvent P o := by
  filter_upwards [ae_tendsto_cofinite hP ht o,
    ae_all_iff.mpr fun u ↦ ae_tendsto_martinKernel_root hP ht hr u] with ω hcof hK
  refine mem_martinConvEvent_iff_clamped.mpr ⟨hcof, fun u ↦ ?_⟩
  obtain ⟨L, hL⟩ := hK u; have hu := (isReachableFrom_iff_forall_visitProb_pos hP ht o).mp hr u
  exact ⟨L, hL.congr fun n ↦ (min_eq_left (martinKernel_le_martinBound hP ht hu (ω n))).symm⟩
private lemma pathLaw_map_shift_iterate_eq_sum {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (u : V) (k : ℕ) : (pathLaw P u).map (shift V)^[k] =
      Measure.sum fun w : V ↦ ((transitionKernelOfMatrix P) ^ k) u {w} • pathLaw P w := by
  let _ := isMarkovKernel_transitionKernelOfMatrix hP; set κ := transitionKernelOfMatrix P
  rw [pathLaw_eq_markovChainLaw hP u, Measure.markovChainLaw_map_shift_iterate]
  have hcomp : (κ ^ k) ∘ₘ Measure.dirac u =
      Measure.sum fun w : V ↦ ((κ ^ k) u {w}) • Measure.dirac w := by
    rw [Measure.dirac_bind (κ ^ k).measurable]; refine Measure.ext fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs, ← lintegral_indicator_one hs, lintegral_countable']
    refine tsum_congr fun w ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hw : w ∈ s <;> simp [hw]
  rw [hcomp, Measure.markovChainLaw_eq_comp]; refine Measure.ext fun B hB ↦ ?_
  rw [Measure.bind_apply hB κ.markovChainKernel.aemeasurable, lintegral_sum_measure,
    Measure.sum_apply _ hB]
  exact tsum_congr fun w ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hB), smul_apply,
      smul_eq_mul, smul_eq_mul, pathLaw_eq_markovChainLaw hP w, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB κ.markovChainKernel.aemeasurable,
      lintegral_dirac' _ (Kernel.measurable_coe _ hB)]
/-- **Dynkin–Hunt boundary convergence from every starting state `u : V`**. -/
theorem ae_tendsto_martinBoundary {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    ∀ᵐ ω ∂(pathLaw P u), ω ∈ martinConvEvent P o := by
  obtain ⟨k, hk⟩ := hr u; have hpos : ((transitionKernelOfMatrix P) ^ k) o {u} ≠ 0 := by
    rw [← ofReal_matrixPow hP k o u]; exact (ENNReal.ofReal_pos.mpr hk).ne'
  have hmeas_c := (measurableSet_martinConvEvent P o).compl
  have hnull_o : pathLaw P o (martinConvEvent P o)ᶜ = 0 :=
    ae_iff.mp (ae_tendsto_martinBoundary_root hP ht hr)
  have hmap := congrArg (fun m : Measure (ℕ → V) ↦ m (martinConvEvent P o)ᶜ)
    (pathLaw_map_shift_iterate_eq_sum hP o k)
  rw [Measure.map_apply (measurable_shift_iterate k) hmeas_c, preimage_compl,
    preimage_shift_iterate_martinConvEvent, hnull_o, Measure.sum_apply _ hmeas_c] at hmap
  have hzero : ((transitionKernelOfMatrix P) ^ k) o {u} * pathLaw P u (martinConvEvent P o)ᶜ = 0 :=
    le_antisymm (le_trans (le_tsum (fun w ↦ (((transitionKernelOfMatrix P) ^ k) o {w} • pathLaw P w)
    (martinConvEvent P o)ᶜ) u) hmap.symm.le) bot_le
  exact ae_iff.mpr ((mul_eq_zero.mp hzero).resolve_left hpos)
end TimeReversal

/-! ### 3. Boundary limit maps and harmonic measure -/

section HarmonicMeasureDef
variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
/-- Limit map into `MartinCompactification P o` (falls back to `toMartinCompactification P o o`). -/
noncomputable def martinCompactLimit (P : V → V → ℝ) (o : V) (ω : ℕ → V) :
    MartinCompactification P o := by
  classical
  exact if h : ω ∈ martinConvEvent P o then (Classical.choose h).toCompactification
    else toMartinCompactification P o o
theorem martinCompactLimit_eq_of_tendsto {P : V → V → ℝ} {o : V} {ω : ℕ → V} {ξ : MartinBoundary P
    o} (hξ : Tendsto (fun n ↦ toMartinCompactification P o (ω n)) atTop (𝓝 ξ.toCompactification)) :
    martinCompactLimit P o ω = ξ.toCompactification := by
  classical
  have hmem : ω ∈ martinConvEvent P o := ⟨ξ, hξ⟩
  change (if h : ω ∈ martinConvEvent P o then _ else _) = _; rw [dite_eq_left hmem]
  exact tendsto_nhds_unique (Classical.choose_spec hmem) hξ
/-- `martinCompactLimit P o` is everywhere Borel measurable. -/
theorem measurable_martinCompactLimit (P : V → V → ℝ) (o : V) :
    Measurable (martinCompactLimit P o) := by
  classical
  let f : ℕ → (ℕ → V) → MartinCompactification P o := fun n ω ↦ if ω ∈ martinConvEvent P o then
    toMartinCompactification P o (ω n) else toMartinCompactification P o o
  refine measurable_of_tendsto_metrizable (f := f) (fun n ↦
    Measurable.ite (measurableSet_martinConvEvent P o)
      ((measurable_toMartinCompactification P o).comp (measurable_pi_apply n)) measurable_const) ?_
  rw [tendsto_pi_nhds]; intro ω; by_cases h : ω ∈ martinConvEvent P o
  · simp only [f, ite_eq_left h]; obtain ⟨ξ, hξ⟩ := h; rwa [martinCompactLimit_eq_of_tendsto hξ]
  · simp only [f, ite_eq_right h, martinCompactLimit, dite_eq_right h]; exact tendsto_const_nhds
/-- `martinCompactLimit P o` is everywhere `shift`-invariant. -/
theorem martinCompactLimit_shift (P : V → V → ℝ) (o : V) (ω : ℕ → V) :
    martinCompactLimit P o (shift V ω) = martinCompactLimit P o ω := by
  classical
  by_cases h : ω ∈ martinConvEvent P o
  · obtain ⟨ξ, hξ⟩ := h
    have hs : Tendsto (fun n ↦ toMartinCompactification P o (shift V ω n)) atTop
        (𝓝 ξ.toCompactification) := (tendsto_add_atTop_iff_nat 1).mpr hξ
    rw [martinCompactLimit_eq_of_tendsto hs, martinCompactLimit_eq_of_tendsto hξ]
  · have hs : shift V ω ∉ martinConvEvent P o := fun h' ↦ h <|
      by rwa [← preimage_shift_martinConvEvent P o]
    simp [martinCompactLimit, h, hs]
/-- Limit map into `MartinBoundary P o` (fallback via `[Nonempty (MartinBoundary P o)]`). -/
noncomputable def martinBoundaryLimit (P : V → V → ℝ) (o : V) [Nonempty (MartinBoundary P o)]
    (ω : ℕ → V) : MartinBoundary P o := by
  classical
  exact if h : ω ∈ martinConvEvent P o then Classical.choose h
    else Classical.arbitrary (MartinBoundary P o)
theorem martinBoundaryLimit_eq_of_tendsto {P : V → V → ℝ} {o : V} [Nonempty (MartinBoundary P o)] {ω
    : ℕ → V} {ξ : MartinBoundary P o} (hξ : Tendsto (fun n ↦ toMartinCompactification P o (ω n))
    atTop (𝓝 ξ.toCompactification)) : martinBoundaryLimit P o ω = ξ := by
  classical
  have hmem : ω ∈ martinConvEvent P o := ⟨ξ, hξ⟩
  change (if h : ω ∈ martinConvEvent P o then _ else _) = _; rw [dite_eq_left hmem]
  exact MartinBoundary.toCompactification_injective
    (tendsto_nhds_unique (Classical.choose_spec hmem) hξ)
theorem toCompactification_martinBoundaryLimit_of_mem {P : V → V → ℝ} {o : V}
    [Nonempty (MartinBoundary P o)] {ω : ℕ → V} (hω : ω ∈ martinConvEvent P o) :
    (martinBoundaryLimit P o ω).toCompactification = martinCompactLimit P o ω := by
  obtain ⟨ξ, hξ⟩ := hω
  rw [martinBoundaryLimit_eq_of_tendsto hξ, martinCompactLimit_eq_of_tendsto hξ]
/-- `martinBoundaryLimit P o` is everywhere Borel measurable. -/
theorem measurable_martinBoundaryLimit (P : V → V → ℝ) (o : V) [Nonempty (MartinBoundary P o)] :
    Measurable (martinBoundaryLimit P o) := by
  classical
  rw [← (isClosedEmbedding_toCompactification P o).measurableEmbedding.measurable_comp_iff,
    show MartinBoundary.toCompactification ∘ martinBoundaryLimit P o = fun ω ↦
        if ω ∈ martinConvEvent P o then martinCompactLimit P o ω
        else (Classical.arbitrary (MartinBoundary P o)).toCompactification by
      ext ω; by_cases h : ω ∈ martinConvEvent P o
      · rw [Function.comp_apply, ite_eq_left h, toCompactification_martinBoundaryLimit_of_mem h]
      · simp [martinBoundaryLimit, h]]
  exact Measurable.ite (measurableSet_martinConvEvent P o)
    (measurable_martinCompactLimit P o) measurable_const
/-- `martinBoundaryLimit P o` is everywhere `shift`-invariant. -/
theorem martinBoundaryLimit_shift (P : V → V → ℝ) (o : V) [Nonempty (MartinBoundary P o)]
    (ω : ℕ → V) : martinBoundaryLimit P o (shift V ω) = martinBoundaryLimit P o ω := by
  classical
  by_cases h : ω ∈ martinConvEvent P o
  · obtain ⟨ξ, hξ⟩ := h
    have hs : Tendsto (fun n ↦ toMartinCompactification P o (shift V ω n)) atTop
        (𝓝 ξ.toCompactification) := (tendsto_add_atTop_iff_nat 1).mpr hξ
    rw [martinBoundaryLimit_eq_of_tendsto hs, martinBoundaryLimit_eq_of_tendsto hξ]
  · have hs : shift V ω ∉ martinConvEvent P o := fun h' ↦ h <|
      by rwa [← preimage_shift_martinConvEvent P o]
    simp [martinBoundaryLimit, h, hs]
theorem martinBoundaryLimit_shift_iterate (P : V → V → ℝ) (o : V) [Nonempty (MartinBoundary P o)] (k
    : ℕ) (ω : ℕ → V) : martinBoundaryLimit P o ((shift V)^[k] ω) = martinBoundaryLimit P o ω := by
  induction k generalizing ω with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, martinBoundaryLimit_shift]
theorem ae_tendsto_toCompactification_martinBoundaryLimit {P : V → V → ℝ} (hP : IsStochasticMatrix
    P) (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) [Nonempty (MartinBoundary P o)]
    (u : V) : ∀ᵐ ω ∂(pathLaw P u), Tendsto (fun n ↦ toMartinCompactification P o (ω n)) atTop (𝓝
    (martinBoundaryLimit P o ω).toCompactification) :=
  (ae_tendsto_martinBoundary hP ht hr u).mono fun _ ⟨_, hξ⟩ ↦ by
    rwa [martinBoundaryLimit_eq_of_tendsto hξ]
/-- The **harmonic measure** `ν_u` on the Martin boundary `∂_M V` (totalized to `0` if empty;
under `hP, ht, hr` non-convergent paths form a null set). -/
noncomputable def martinHarmonicMeasure (P : V → V → ℝ) (o u : V) :
    Measure (MartinBoundary P o) := by
  classical
  exact if h : Nonempty (MartinBoundary P o) then
    let _ := h; (pathLaw P u).map (martinBoundaryLimit P o)
  else 0
theorem martinHarmonicMeasure_eq_map (P : V → V → ℝ) (o u : V) [h : Nonempty (MartinBoundary P o)] :
    martinHarmonicMeasure P o u = (pathLaw P u).map (martinBoundaryLimit P o) := by
  classical
  change (if h' : Nonempty (MartinBoundary P o) then _ else 0) = _; rw [dite_eq_left h]
theorem martinHarmonicMeasure_eq_zero_of_isEmpty (P : V → V → ℝ) (o u : V)
    [h : IsEmpty (MartinBoundary P o)] : martinHarmonicMeasure P o u = 0 := by
  classical
  change (if h' : Nonempty (MartinBoundary P o) then _ else 0) = 0
  rw [dite_eq_right (not_nonempty_iff.mpr h)]
theorem isProbabilityMeasure_martinHarmonicMeasure_of_nonempty {P : V → V → ℝ}
    (hP : IsStochasticMatrix P) (o u : V) [Nonempty (MartinBoundary P o)] :
    IsProbabilityMeasure (martinHarmonicMeasure P o u) := by
  have _ := isProbabilityMeasure_pathLaw hP u; rw [martinHarmonicMeasure_eq_map]
  exact ⟨by rw [Measure.map_apply (measurable_martinBoundaryLimit P o) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩
/-- For every transient row-stochastic matrix `P`, `martinHarmonicMeasure P o u` is a probability
measure on `MartinBoundary P o`. -/
theorem isProbabilityMeasure_martinHarmonicMeasure {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) (o u : V) : IsProbabilityMeasure (martinHarmonicMeasure P o u) :=
  let _ := nonempty_martinBoundary_of_isTransientChain hP ht o
  isProbabilityMeasure_martinHarmonicMeasure_of_nonempty hP o u
end HarmonicMeasureDef

/-! ### 4. Harmonicity and Radon–Nikodym representation theorem -/

section HarmonicityAndRN
variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
/-- **`n`-step Markov decomposition** of `martinHarmonicMeasure`. -/
theorem martinHarmonicMeasure_eq_sum_matrixPow {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (o u : V) (n : ℕ) : martinHarmonicMeasure P o u =
      Measure.sum fun w : V ↦ ENNReal.ofReal (matrixPow P n u w) • martinHarmonicMeasure P o w := by
  by_cases hne : Nonempty (MartinBoundary P o)
  · let _ := hne; have hshift : (pathLaw P u).map (martinBoundaryLimit P o) =
        ((pathLaw P u).map (shift V)^[n]).map (martinBoundaryLimit P o) := by
      rw [Measure.map_map (measurable_martinBoundaryLimit P o) (measurable_shift_iterate n)]
      exact congrArg (pathLaw P u).map (funext fun ω ↦
        (martinBoundaryLimit_shift_iterate P o n ω).symm)
    rw [martinHarmonicMeasure_eq_map, hshift, pathLaw_map_shift_iterate_eq_sum hP u n,
      Measure.map_sum (measurable_martinBoundaryLimit P o).aemeasurable]
    refine congrArg Measure.sum (funext fun w ↦ ?_)
    rw [Measure.map_smul, ofReal_matrixPow hP n u w, martinHarmonicMeasure_eq_map]
    exact (measurable_martinBoundaryLimit P o).aemeasurable
  · have _ : IsEmpty (MartinBoundary P o) := not_nonempty_iff.mp hne
    simp [martinHarmonicMeasure_eq_zero_of_isEmpty]
/-- **One-step Markov harmonic decomposition** of `martinHarmonicMeasure`. -/
theorem martinHarmonicMeasure_eq_sum {P : V → V → ℝ} (hP : IsStochasticMatrix P) (o u : V) :
    martinHarmonicMeasure P o u =
      Measure.sum fun w : V ↦ ENNReal.ofReal (P u w) • martinHarmonicMeasure P o w := by
  simpa [matrixPow_one hP] using martinHarmonicMeasure_eq_sum_matrixPow hP o u 1
theorem martinHarmonicMeasure_apply_eq_tsum_matrixPow {P : V → V → ℝ} (hP : IsStochasticMatrix P) (o
    u : V) (n : ℕ) {B : Set (MartinBoundary P o)} (hB : MeasurableSet B) : martinHarmonicMeasure P o
    u B = ∑' w : V, ENNReal.ofReal (matrixPow P n u w) * martinHarmonicMeasure P o w B := by
  conv_lhs => rw [martinHarmonicMeasure_eq_sum_matrixPow hP o u n]
  rw [Measure.sum_apply _ hB]; exact tsum_congr fun _ ↦ by rw [smul_apply, smul_eq_mul]
/-- One-step harmonic identity for measurable subsets `B ⊆ ∂_M V` in `ℝ≥0∞`. -/
theorem martinHarmonicMeasure_apply_eq_tsum {P : V → V → ℝ} (hP : IsStochasticMatrix P) (o u : V) {B
    : Set (MartinBoundary P o)} (hB : MeasurableSet B) : martinHarmonicMeasure P o u B = ∑' w : V,
    ENNReal.ofReal (P u w) * martinHarmonicMeasure P o w B := by
  simpa [matrixPow_one hP] using martinHarmonicMeasure_apply_eq_tsum_matrixPow hP o u 1 hB
/-- Real-valued one-step harmonic identity for measurable subsets `B ⊆ ∂_M V`. -/
theorem martinHarmonicMeasure_real_apply_eq_tsum {P : V → V → ℝ} (hP : IsStochasticMatrix P) (o u :
    V) {B : Set (MartinBoundary P o)} (hB : MeasurableSet B) : Summable (fun w : V ↦ P u w *
    (martinHarmonicMeasure P o w).real B) ∧ (martinHarmonicMeasure P o u).real B = ∑' w : V, P u w *
    (martinHarmonicMeasure P o w).real B := by
  by_cases hne : Nonempty (MartinBoundary P o)
  · let _ := hne; have _ : ∀ w, IsProbabilityMeasure (martinHarmonicMeasure P o w) := fun w ↦
      isProbabilityMeasure_martinHarmonicMeasure_of_nonempty hP o w
    have hnn : ∀ w, 0 ≤ P u w * (martinHarmonicMeasure P o w).real B := fun w ↦
      mul_nonneg (hP.nonneg u w) measureReal_nonneg
    have hsum : Summable (fun w : V ↦ P u w * (martinHarmonicMeasure P o w).real B) :=
      Summable.of_nonneg_of_le hnn
        (fun w ↦ mul_le_of_le_one_right (hP.nonneg u w) measureReal_le_one) (hP.summable u)
    refine ⟨hsum, (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg (tsum_nonneg hnn)).mp ?_⟩
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
      martinHarmonicMeasure_apply_eq_tsum hP o u hB, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact tsum_congr fun w ↦ by
      rw [ENNReal.ofReal_mul (hP.nonneg u w), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have _ : IsEmpty (MartinBoundary P o) := not_nonempty_iff.mp hne
    simp [martinHarmonicMeasure_eq_zero_of_isEmpty, Measure.real]
/-- For every measurable `B ⊆ ∂_M V`, `u ↦ (martinHarmonicMeasure P o u).real B` is `P`-harmonic. -/
theorem isMatrixHarmonic_martinHarmonicMeasure_real {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (o : V) {B : Set (MartinBoundary P o)} (hB : MeasurableSet B) :
    IsMatrixHarmonic P (fun u ↦ (martinHarmonicMeasure P o u).real B) := fun u ↦
  let ⟨hs, heq⟩ := martinHarmonicMeasure_real_apply_eq_tsum hP o u hB; ⟨hs, heq.symm⟩
/-- **Radon–Nikodym basepoint-change / Martin representation theorem**:
for a transient reachable row-stochastic chain, `dν_u / dν_o = K(u, ·)`. -/
theorem martinHarmonicMeasure_eq_withDensity {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    martinHarmonicMeasure P o u = (martinHarmonicMeasure P o o).withDensity
        (fun ξ ↦ ENNReal.ofReal (martinKernelBoundary P o u ξ)) := by
  let _ := nonempty_martinBoundary_of_isTransientChain hP ht o; set ν := martinHarmonicMeasure P o
  have _ := isProbabilityMeasure_pathLaw hP u; have _ := isProbabilityMeasure_pathLaw hP o
  have _ := isProbabilityMeasure_martinHarmonicMeasure hP ht o u
  have _ := isProbabilityMeasure_martinHarmonicMeasure hP ht o o
  set φ : MartinBoundary P o → MartinCompactification P o := MartinBoundary.toCompactification
  set d : MartinBoundary P o → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (martinKernelBoundary P o u ξ)
  have hd_m : Measurable d := (measurable_martinKernelBoundary P o u).ennreal_ofReal
  have _ : IsFiniteMeasure ((ν o).withDensity d) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (lintegral_mono fun ξ ↦
      ENNReal.ofReal_le_ofReal (martinKernelBoundary_le_martinBound P o u ξ)).trans_lt
      (by rw [MeasureTheory.lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)⟩
  have hφ_m : Measurable φ := measurable_toCompactification P o
  have _ : IsFiniteMeasure ((ν u).map φ) := Measure.isFiniteMeasure_map _ _
  have _ : IsFiniteMeasure (((ν o).withDensity d).map φ) := Measure.isFiniteMeasure_map _ _
  have hmap_eq : (ν u).map φ = ((ν o).withDensity d).map φ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
    obtain ⟨E, hEo, hEmono, hEuniv⟩ := exists_finset_exhaustion o
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (show u ∈ ⋃ m : ℕ, (E m : Set V) by rw [hEuniv]; trivial)
    let E' : ℕ → Finset V := fun m ↦ E (m + m₀)
    let last : ℕ → (ℕ → V) → V := fun m ω ↦ ω (lastExitTime (E' m) ω)
    have hlim : ∀ v, ∀ᵐ ω ∂(pathLaw P v), Tendsto (fun m ↦ lastExitTime (E' m) ω) atTop atTop :=
      fun v ↦ (ae_tendsto_cofinite hP ht v).mono fun ω hcof ↦ tendsto_atTop_atTop.mpr fun N ↦ by
        obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp (show ω N ∈ ⋃ m : ℕ, (E m : Set V) by
          rw [hEuniv]; trivial)
        exact ⟨m₁, fun m hm ↦ le_csSup (finite_mem_finset_of_cofinite hcof (E' m)).bddAbove
          (hEmono (by omega : m₁ ≤ m + m₀) hm₁)⟩
    have hF_m : ∀ m, Measurable (fun ω ↦ F (toMartinCompactification P o (last m ω))) := fun m ↦
      F.continuous.measurable.comp ((measurable_toMartinCompactification P o).comp
        (measurable_eval_lastExitTime (E' m)))
    have hlhs : Tendsto (fun m ↦ ∫ ω, F (toMartinCompactification P o (last m ω)) ∂(pathLaw P u))
        atTop (𝓝 (∫ ω, F (φ (martinBoundaryLimit P o ω)) ∂(pathLaw P u))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
        (fun m ↦ (hF_m m).aestronglyMeasurable) (integrable_const _)
        (fun _ ↦ Eventually.of_forall fun _ ↦ F.norm_coe_le_norm _) ?_
      filter_upwards [ae_tendsto_toCompactification_martinBoundaryLimit hP ht hr u, hlim u]
        with ω h1 h2; exact (F.continuous.tendsto _).comp (h1.comp h2)
    have hrhs : Tendsto (fun m ↦ ∫ ω, martinKernel P o u (last m ω) *
        F (toMartinCompactification P o (last m ω)) ∂(pathLaw P o)) atTop
        (𝓝 (∫ ω, martinKernelBoundary P o u (martinBoundaryLimit P o ω) *
          F (φ (martinBoundaryLimit P o ω)) ∂(pathLaw P o))) := by
      have hKu := (isReachableFrom_iff_forall_visitProb_pos hP ht o).mp hr u
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ martinBound P o u * ‖F‖)
        (fun m ↦ (((measurable_of_countable (martinKernel P o u)).comp
          (measurable_eval_lastExitTime (E' m))).mul (hF_m m)).aestronglyMeasurable)
        (integrable_const _) (fun _ ↦ Eventually.of_forall fun _ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (martinKernel_nonneg _ _ _ _)]
          exact mul_le_mul (martinKernel_le_martinBound hP ht hKu _) (F.norm_coe_le_norm _)
            (norm_nonneg _) (martinBound_nonneg P o u)) ?_
      filter_upwards [ae_tendsto_toCompactification_martinBoundaryLimit hP ht hr o, hlim o]
        with ω h1 h2
      refine (show Tendsto (fun m ↦ martinKernel P o u (last m ω)) atTop
          (𝓝 (martinKernelBoundary P o u (martinBoundaryLimit P o ω))) by
        simp_rw [← martinKernelCompact_toMartinCompactification hP ht hr u]
        exact ((continuous_martinKernelCompact P o u).tendsto _).comp (h1.comp h2)).mul
        ((F.continuous.tendsto _).comp (h1.comp h2))
    have heq := tendsto_nhds_unique (hlhs.congr fun m ↦
      (integral_martinKernel_mul_lastExitTime hP ht hr (hEmono (Nat.zero_le _) hEo)
        (hEmono (Nat.le_add_left m₀ m) hm₀) (fun z ↦ F (toMartinCompactification P o z))).symm) hrhs
    have hmap_int : ∀ (v : V) (g : MartinBoundary P o → ℝ), Continuous g →
        ∫ ξ, g ξ ∂(ν v) = ∫ ω, g (martinBoundaryLimit P o ω) ∂(pathLaw P v) := fun v g hg ↦ by
      rw [show ν v = _ from martinHarmonicMeasure_eq_map P o v]
      exact integral_map (measurable_martinBoundaryLimit P o).aemeasurable hg.aestronglyMeasurable
    rw [integral_map hφ_m.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hφ_m.aemeasurable F.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd_m
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [d, smul_eq_mul, ENNReal.toReal_ofReal (martinKernelBoundary_nonneg P o u _)]
    rwa [hmap_int u (fun ξ ↦ F (φ ξ)) (F.continuous.comp (continuous_toCompactification P o)),
      hmap_int o (fun ξ ↦ martinKernelBoundary P o u ξ * F (φ ξ)) ((continuous_martinKernelBoundary
      P o u).mul (F.continuous.comp (continuous_toCompactification P o)))]
  have hemb := (isClosedEmbedding_toCompactification P o).measurableEmbedding
  refine Measure.ext fun B hB ↦ ?_
  have h := congrArg (fun m : Measure (MartinCompactification P o) ↦ m (φ '' B)) hmap_eq
  rwa [Measure.map_apply hφ_m (hemb.measurableSet_image.mpr hB),
    Measure.map_apply hφ_m (hemb.measurableSet_image.mpr hB), hemb.injective.preimage_image] at h
theorem martinHarmonicMeasure_apply_eq_setLIntegral {P : V → V → ℝ} (hP : IsStochasticMatrix P) (ht
    : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) {B : Set (MartinBoundary P o)}
    (hB : MeasurableSet B) : martinHarmonicMeasure P o u B = ∫⁻ ξ in B, ENNReal.ofReal
    (martinKernelBoundary P o u ξ) ∂(martinHarmonicMeasure P o o) := by
  rw [martinHarmonicMeasure_eq_withDensity hP ht hr u, withDensity_apply _ hB]
/-- Integral change-of-basepoint formula on `MartinBoundary P o`. -/
theorem integral_martinHarmonicMeasure_eq {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V)
    (g : MartinBoundary P o → ℝ) : ∫ ξ, g ξ ∂(martinHarmonicMeasure P o u) =
      ∫ ξ, martinKernelBoundary P o u ξ * g ξ ∂(martinHarmonicMeasure P o o) := by
  rw [martinHarmonicMeasure_eq_withDensity hP ht hr u, integral_withDensity_eq_integral_toReal_smul
    (measurable_martinKernelBoundary P o u).ennreal_ofReal (Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (martinKernelBoundary_nonneg P o u _)]
/-- Absolute continuity `ν_u ≪ ν_o`. -/
theorem absolutelyContinuous_martinHarmonicMeasure {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    martinHarmonicMeasure P o u ≪ martinHarmonicMeasure P o o := by
  rw [martinHarmonicMeasure_eq_withDensity hP ht hr u]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _
/-- Exact Radon–Nikodym derivative `dν_u / dν_o = K(u, ·)` almost everywhere under `ν_o`. -/
theorem rnDeriv_martinHarmonicMeasure {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    (martinHarmonicMeasure P o u).rnDeriv (martinHarmonicMeasure P o o) =ᵐ[
        martinHarmonicMeasure P o o] fun ξ ↦ ENNReal.ofReal (martinKernelBoundary P o u ξ) := by
  have _ := isProbabilityMeasure_martinHarmonicMeasure hP ht o o
  rw [martinHarmonicMeasure_eq_withDensity hP ht hr u]
  exact Measure.rnDeriv_withDensity _ (measurable_martinKernelBoundary P o u).ennreal_ofReal
theorem lintegral_martinKernelBoundary_eq_one {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    ∫⁻ ξ, ENNReal.ofReal (martinKernelBoundary P o u ξ) ∂(martinHarmonicMeasure P o o) = 1 := by
  have _ := isProbabilityMeasure_martinHarmonicMeasure hP ht o u
  rw [← setLIntegral_univ, ← martinHarmonicMeasure_apply_eq_setLIntegral hP ht hr u
    MeasurableSet.univ, measure_univ]
/-- Normalization `∫ K(u, ξ) dν_o(ξ) = 1` for every `u : V`. -/
theorem integral_martinKernelBoundary_eq_one {P : V → V → ℝ} (hP : IsStochasticMatrix P)
    (ht : IsTransientChain P) {o : V} (hr : IsReachableFrom P o) (u : V) :
    ∫ ξ, martinKernelBoundary P o u ξ ∂(martinHarmonicMeasure P o o) = 1 := by
  have _ := isProbabilityMeasure_martinHarmonicMeasure hP ht o u
  simpa [probReal_univ] using (integral_martinHarmonicMeasure_eq hP ht hr u (fun _ ↦ (1 : ℝ))).symm
end HarmonicityAndRN

/-! ### 5. Nontrivial and sharpness witnesses -/

section Witnesses
/-- On `rightShiftMatrix` rooted at `0`, every harmonic measure is the Dirac mass at the unique
boundary point `ξ : MartinBoundary rightShiftMatrix 0`. -/
theorem martinHarmonicMeasure_rightShiftMatrix (ξ : MartinBoundary rightShiftMatrix 0) (u : ℕ) :
    martinHarmonicMeasure rightShiftMatrix 0 u = Measure.dirac ξ := by
  have _ := isProbabilityMeasure_martinHarmonicMeasure isStochasticMatrix_rightShiftMatrix
    isTransientChain_rightShiftMatrix 0 u
  have _ := subsingleton_martinBoundary_rightShiftMatrix
  refine Measure.ext fun s _ ↦ ?_; by_cases hξ : ξ ∈ s
  · rw [show s = Set.univ from Set.eq_univ_of_forall fun η ↦ by rwa [Subsingleton.elim η ξ],
      measure_univ, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (mem_univ ξ),
      Pi.one_apply]
  · rw [show s = ∅ from Set.eq_empty_of_forall_notMem fun η hη ↦ hξ (Subsingleton.elim η ξ ▸ hη),
      measure_empty, Measure.dirac_apply' _ MeasurableSet.empty,
      Set.indicator_of_notMem (notMem_empty ξ)]
/-- Empty-boundary fallback witness: on `boolFlipMatrix`, `martinHarmonicMeasure` equals `0`. -/
theorem martinHarmonicMeasure_boolFlipMatrix (u : Bool) :
    martinHarmonicMeasure boolFlipMatrix false u = 0 :=
  let _ := isEmpty_martinBoundary_boolFlipMatrix
  martinHarmonicMeasure_eq_zero_of_isEmpty boolFlipMatrix false u
/-- Sharpness witness for `IsTransientChain` in `isProbabilityMeasure_martinHarmonicMeasure`. -/
theorem not_isProbabilityMeasure_martinHarmonicMeasure_boolFlipMatrix (u : Bool) :
    ¬ IsProbabilityMeasure (martinHarmonicMeasure boolFlipMatrix false u) := fun hp ↦ by
  have h1 := hp.measure_univ; rw [martinHarmonicMeasure_boolFlipMatrix] at h1; simp at h1
end Witnesses
end ProbabilityTheory.Kernel
