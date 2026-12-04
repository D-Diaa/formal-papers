module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import PaperLib.Probability.Combinatorics.MoserTardos.WitnessTree
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Markov Chain and Resampling-Table Coupling for the Moser–Tardos Algorithm

This module defines the randomized Moser–Tardos resampling Markov chain, its halting output
distribution under almost-sure termination, and its exact coupling to a pre-sampled finite
resampling table together with independent uniform permutation schedules, under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.MoserTardos.patch`, `ProbabilityTheory.MoserTardos.violatedEvents`,
  `ProbabilityTheory.MoserTardos.mtStep`, `ProbabilityTheory.MoserTardos.mtDist`:
  coordinate patching, violated-event sets, single resampling step, and $t$-step Markov chain
  distribution.
- `ProbabilityTheory.MoserTardos.mtNotHaltedProb`,
  `ProbabilityTheory.MoserTardos.mtExpectedSteps`,
  `ProbabilityTheory.MoserTardos.mtDist_halted_monotone`,
  `ProbabilityTheory.MoserTardos.mtNotHaltedProb_antitone`:
  non-halting probability, expected resampling count, and monotonicity properties.
- `ProbabilityTheory.MoserTardos.mtOutputPMF`,
  `ProbabilityTheory.MoserTardos.mtOutputPMF_apply_of_halted`,
  `ProbabilityTheory.MoserTardos.mtOutputPMF_apply_of_not_halted`,
  `ProbabilityTheory.MoserTardos.mtOutputPMF_support_subset_halted`:
  limiting output distribution on halting assignments under almost-sure termination.
- `ProbabilityTheory.MoserTardos.runMTTable`, `ProbabilityTheory.MoserTardos.schedPMF`,
  `ProbabilityTheory.MoserTardos.priorCount`,
  `ProbabilityTheory.MoserTardos.runMTTable_length_le`,
  `ProbabilityTheory.MoserTardos.runMTTable_log_bad`,
  `ProbabilityTheory.MoserTardos.runMTTable_finalState`:
  deterministic table-coupled execution and cell-index invariants.
- `ProbabilityTheory.MoserTardos.sum_mtNotHaltedProb_eq_avg_log_length`,
  `ProbabilityTheory.MoserTardos.sum_mtDist_filter_eq_avg_table`:
  exact coupling identities linking the Markov chain to the resampling-table law.
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory.MoserTardos

universe u v w

/-! ### Section 1: Patching, Violated Events, and the Randomized Moser–Tardos Markov Chain -/

section MarkovChain

variable {V : Type u} {α : V → Type v} {I : Type w}

/-- Finite-sum convergence helper on `ℕ` for any topological commutative additive monoid. -/
theorem tendsto_finset_sum_aux {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter ℕ} (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On a finite type, the probabilities of a `PMF` sum to `1`. -/
theorem pmf_sum_eq_one {β : Type*} [Fintype β] (p : PMF β) :
    (∑ b : β, p b) = 1 := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact p.tsum_coe

/-- Replace the coordinates of `x` in `S` by those of `x'`, leaving other coordinates unchanged. -/
def patch [DecidableEq V] (S : Finset V) (x x' : ∀ v : V, α v) : ∀ v : V, α v :=
  fun v ↦ if v ∈ S then x' v else x v

/-- Unfolding formula for `patch`. -/
theorem patch_def [DecidableEq V] (S : Finset V) (x x' : ∀ v : V, α v) :
    patch S x x' = fun v ↦ if v ∈ S then x' v else x v := by rfl

/-- Evaluation of `patch` on a coordinate in `S`. -/
@[simp, grind =]
theorem patch_apply_of_mem [DecidableEq V] {S : Finset V} {x x' : ∀ v : V, α v} {v : V}
    (hv : v ∈ S) : patch S x x' v = x' v := by
  simp [patch_def, hv]

/-- Evaluation of `patch` on a coordinate outside `S`. -/
@[simp, grind =]
theorem patch_apply_of_notMem [DecidableEq V] {S : Finset V} {x x' : ∀ v : V, α v} {v : V}
    (hv : v ∉ S) : patch S x x' v = x v := by
  simp [patch_def, hv]

/-- The finite set of bad events violated by an assignment `x`. -/
def violatedEvents [Fintype I] (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (x : ∀ v : V, α v) : Finset I :=
  Finset.univ.filter fun i ↦ bad i x

/-- Unfolding formula for `violatedEvents`. -/
theorem violatedEvents_def [Fintype I] (bad : I → (∀ v : V, α v) → Prop)
    [∀ i, DecidablePred (bad i)] (x : ∀ v : V, α v) :
    violatedEvents bad x = Finset.univ.filter (fun i ↦ bad i x) := by rfl

/-- Membership characterization for `violatedEvents`. -/
@[simp, grind =]
theorem mem_violatedEvents_iff [Fintype I] (bad : I → (∀ v : V, α v) → Prop)
    [∀ i, DecidablePred (bad i)] (x : ∀ v : V, α v) (i : I) :
    i ∈ violatedEvents bad x ↔ bad i x := by
  simp [violatedEvents_def]

/-- One step of the randomized Moser–Tardos Markov chain: if at least one bad event holds at `x`,
choose a violated event uniformly at random and resample its variable scope independently from `ν`;
otherwise stay at `x`. -/
noncomputable def mtStep [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (x : ∀ v : V, α v) : PMF (∀ v : V, α v) :=
  if h : (violatedEvents bad x).Nonempty then
    (PaperLib.PMF.uniformOfFinset (violatedEvents bad x) h).bind fun i ↦
      (prodPMF ν).map (patch (scope i) x)
  else PMF.pure x

/-- Unfolding formula for `mtStep`. -/
theorem mtStep_def [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (x : ∀ v : V, α v) :
    mtStep ν scope bad x =
      if h : (violatedEvents bad x).Nonempty then
        (PaperLib.PMF.uniformOfFinset (violatedEvents bad x) h).bind fun i ↦
          (prodPMF ν).map (patch (scope i) x)
      else PMF.pure x := by rfl

/-- A halting assignment (no violated bad events) is absorbing for `mtStep`. -/
theorem mtStep_of_empty [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {x : ∀ v : V, α v} (hx : violatedEvents bad x = ∅) :
    mtStep ν scope bad x = PMF.pure x := by
  rw [mtStep_def, dite_eq_right_iff.mpr fun h ↦ by simp [hx] at h]

/-- At a non-halting assignment, `mtStep` resamples a uniformly random violated event. -/
theorem mtStep_of_nonempty [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {x : ∀ v : V, α v} (h : (violatedEvents bad x).Nonempty) :
    mtStep ν scope bad x =
      (PaperLib.PMF.uniformOfFinset (violatedEvents bad x) h).bind fun i ↦
        (prodPMF ν).map (patch (scope i) x) := by
  rw [mtStep_def]
  simp only [h, ↓reduceDIte]

/-- The `t`-step state distribution of the randomized Moser–Tardos algorithm starting from
`prodPMF ν`. -/
noncomputable def mtDist [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ℕ → PMF (∀ v : V, α v)
  | 0 => prodPMF ν
  | t + 1 => (mtDist ν scope bad t).bind (mtStep ν scope bad)

/-- Initial distribution of the Moser–Tardos chain at `t = 0`. -/
@[simp]
theorem mtDist_zero [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    mtDist ν scope bad 0 = prodPMF ν := by rfl

/-- One-step Markov recursion for `mtDist`. -/
@[simp]
theorem mtDist_succ [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] (t : ℕ) :
    mtDist ν scope bad (t + 1) = (mtDist ν scope bad t).bind (mtStep ν scope bad) := by rfl

/-- Probability that the Moser–Tardos chain has not halted by step `t`. -/
noncomputable def mtNotHaltedProb [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] (t : ℕ) : ℝ≥0∞ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ (violatedEvents bad x).Nonempty), mtDist ν scope bad t x

/-- Unfolding formula for `mtNotHaltedProb`. -/
theorem mtNotHaltedProb_def [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] (t : ℕ) :
    mtNotHaltedProb ν scope bad t =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (violatedEvents bad x).Nonempty),
        mtDist ν scope bad t x := by rfl

/-- Expected total number of resampling steps of the Moser–Tardos algorithm, expressed as the
tail sum $\sum_{t=0}^{\infty} \mathbb{P}(\tau > t)$. -/
noncomputable def mtExpectedSteps [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] : ℝ≥0∞ :=
  ∑' t : ℕ, mtNotHaltedProb ν scope bad t

/-- Unfolding formula for `mtExpectedSteps`. -/
theorem mtExpectedSteps_def [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    mtExpectedSteps ν scope bad = ∑' t : ℕ, mtNotHaltedProb ν scope bad t := by rfl

/-- Because halting states are absorbing, the probability mass at any halting state `x` is
nondecreasing in `t`. -/
theorem mtDist_halted_monotone [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {x : ∀ v : V, α v} (hx : violatedEvents bad x = ∅) :
    Monotone (fun t ↦ mtDist ν scope bad t x) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [mtDist_succ, PMF.bind_apply, tsum_fintype]
  calc mtDist ν scope bad t x
      = mtDist ν scope bad t x * mtStep ν scope bad x x := by
        rw [mtStep_of_empty ν scope bad hx, PMF.pure_apply_self, mul_one]
    _ ≤ ∑ y : ∀ v : V, α v, mtDist ν scope bad t y * mtStep ν scope bad y x :=
        Finset.single_le_sum (f := fun y ↦ mtDist ν scope bad t y * mtStep ν scope bad y x)
          (fun _ _ ↦ bot_le) (Finset.mem_univ x)

/-- The non-halting probability `mtNotHaltedProb` is antitone in `t`. -/
theorem mtNotHaltedProb_antitone [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    Antitone (mtNotHaltedProb ν scope bad) := by
  classical
  refine antitone_nat_of_succ_le fun t ↦ ?_
  let NH : Finset (∀ v : V, α v) := Finset.univ.filter fun x ↦ (violatedEvents bad x).Nonempty
  rw [mtNotHaltedProb_def, mtNotHaltedProb_def]
  calc ∑ x ∈ NH, mtDist ν scope bad (t + 1) x
      = ∑ y : ∀ v : V, α v, mtDist ν scope bad t y * ∑ x ∈ NH, mtStep ν scope bad y x := by
        simp_rw [mtDist_succ, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ y ∈ NH, mtDist ν scope bad t y * ∑ x ∈ NH, mtStep ν scope bad y x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ NH) fun y _ hy ↦ ?_
        have hemp : violatedEvents bad y = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
            hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
        have hzero : ∑ x ∈ NH, mtStep ν scope bad y x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [mtStep_of_empty ν scope bad hemp, PMF.pure_apply]
            split_ifs with h
            · subst h; exact (hy hx).elim
            · rfl
        rw [hzero, mul_zero]
    _ ≤ ∑ y ∈ NH, mtDist ν scope bad t y * 1 := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_right ?_ _
        calc ∑ x ∈ NH, mtStep ν scope bad y x
            ≤ ∑ x : ∀ v : V, α v, mtStep ν scope bad y x :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
          _ = 1 := pmf_sum_eq_one _
    _ = ∑ y ∈ NH, mtDist ν scope bad t y := by simp

private theorem mtOutputPMF_sum_eq_one [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlim : Filter.Tendsto (mtNotHaltedProb ν scope bad) Filter.atTop (nhds 0)) :
    (∑ x : ∀ v : V, α v,
      if (violatedEvents bad x).Nonempty then (0 : ℝ≥0∞)
      else ⨆ t : ℕ, mtDist ν scope bad t x) = 1 := by
  let H : Finset (∀ v : V, α v) := Finset.univ.filter fun x ↦ ¬ (violatedEvents bad x).Nonempty
  have hrew : (∑ x : ∀ v : V, α v,
      if (violatedEvents bad x).Nonempty then (0 : ℝ≥0∞) else ⨆ t : ℕ, mtDist ν scope bad t x) =
      ∑ x ∈ H, ⨆ t : ℕ, mtDist ν scope bad t x := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  rw [hrew]
  have htendH : Filter.Tendsto (fun t ↦ ∑ x ∈ H, mtDist ν scope bad t x) Filter.atTop
      (nhds (∑ x ∈ H, ⨆ t : ℕ, mtDist ν scope bad t x)) :=
    tendsto_finset_sum_aux H fun x hx ↦ tendsto_atTop_iSup <|
      mtDist_halted_monotone ν scope bad <|
        Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hx).2
  have hsum_one : ∀ t : ℕ,
      (∑ x ∈ H, mtDist ν scope bad t x) + mtNotHaltedProb ν scope bad t = 1 := fun t ↦ by
    rw [mtNotHaltedProb_def, add_comm,
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : ∀ v : V, α v ↦ (violatedEvents bad x).Nonempty)
        (fun x ↦ mtDist ν scope bad t x),
      pmf_sum_eq_one]
  have htend_add := htendH.add hlim
  rw [add_zero] at htend_add
  exact tendsto_nhds_unique htend_add (by simpa only [hsum_one] using tendsto_const_nhds)

/-- Limiting output distribution of the randomized Moser–Tardos algorithm under almost-sure
termination, placing mass `⨆ t, mtDist ν scope bad t x` on halting states `x` and `0` elsewhere. -/
noncomputable def mtOutputPMF [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlim : Filter.Tendsto (mtNotHaltedProb ν scope bad) Filter.atTop (nhds 0)) :
    PMF (∀ v : V, α v) :=
  PMF.ofFintype
    (fun x ↦ if (violatedEvents bad x).Nonempty then 0 else ⨆ t : ℕ, mtDist ν scope bad t x)
    (mtOutputPMF_sum_eq_one ν scope bad hlim)

/-- Evaluation of `mtOutputPMF` on a halting assignment `x`. -/
theorem mtOutputPMF_apply_of_halted [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlim : Filter.Tendsto (mtNotHaltedProb ν scope bad) Filter.atTop (nhds 0))
    {x : ∀ v : V, α v} (hx : violatedEvents bad x = ∅) :
    mtOutputPMF ν scope bad hlim x = ⨆ t : ℕ, mtDist ν scope bad t x := by
  simp [mtOutputPMF, hx]

/-- Evaluation of `mtOutputPMF` on a non-halting assignment `x`. -/
theorem mtOutputPMF_apply_of_not_halted [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlim : Filter.Tendsto (mtNotHaltedProb ν scope bad) Filter.atTop (nhds 0))
    {x : ∀ v : V, α v} (hx : (violatedEvents bad x).Nonempty) :
    mtOutputPMF ν scope bad hlim x = 0 := by
  simp [mtOutputPMF, hx]

/-- Every assignment in the support of `mtOutputPMF` is halting (avoids all bad events). -/
theorem mtOutputPMF_support_subset_halted [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hlim : Filter.Tendsto (mtNotHaltedProb ν scope bad) Filter.atTop (nhds 0)) :
    ∀ x ∈ (mtOutputPMF ν scope bad hlim).support, violatedEvents bad x = ∅ := by
  intro x hx
  rw [PMF.mem_support_iff] at hx
  exact Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
    hx (mtOutputPMF_apply_of_not_halted ν scope bad hlim hne)

end MarkovChain

/-! ### Section 2: Coupling to Finite Resampling Tables and Permuted Selectors -/

section TableCoupling

variable {V : Type u} {α : V → Type v} {I : Type w}

private theorem tsum_map_mul {β γ : Type*} (p : PMF β) (g : β → γ) (f : γ → ℝ≥0∞) :
    (∑' c : γ, p.map g c * f c) = ∑' b : β, p b * f (g b) := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun b ↦ ?_
  calc ∑' c : γ, (if c = g b then p b else 0) * f c
      = ∑' c : γ, if c = g b then p b * f c else 0 := tsum_congr fun c ↦ by split_ifs <;> simp
    _ = p b * f (g b) := tsum_ite_eq (g b) (fun c ↦ p b * f c)

private theorem tsum_bind_mul {β γ : Type*} (p : PMF β) (k : β → PMF γ) (f : γ → ℝ≥0∞) :
    (∑' c : γ, p.bind k c * f c) = ∑' b : β, p b * ∑' c : γ, k b c * f c := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  exact tsum_congr fun b ↦ by simp_rw [mul_assoc, ENNReal.tsum_mul_left]

private theorem tsum_pure_mul {β : Type*} (b₀ : β) (f : β → ℝ≥0∞) :
    (∑' b : β, PMF.pure b₀ b * f b) = f b₀ := by
  classical
  calc ∑' b : β, PMF.pure b₀ b * f b
      = ∑' b : β, if b = b₀ then f b else 0 :=
        tsum_congr fun b ↦ by rw [PMF.pure_apply]; split_ifs <;> simp
    _ = f b₀ := tsum_ite_eq b₀ f

private def shiftTable [DecidableEq V] {T : ℕ} (S : Finset V)
    (R : ResamplingTable V α (T + 1)) : ResamplingTable V α T :=
  fun v k ↦ if v ∈ S then R v k.succ else R v k.castSucc

private noncomputable def tailPMF [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (T : ℕ) :
    PMF (∀ v : V, Fin T → α v) :=
  prodPMF fun v ↦ prodPMF fun _ : Fin T ↦ ν v

private def consTable {T : ℕ} (x : ∀ v : V, α v) (tail : ∀ v : V, Fin T → α v) :
    ResamplingTable V α T :=
  fun v k ↦ Fin.cases (x v) (fun k' ↦ tail v k') k

private def consTableEquiv (T : ℕ) :
    ((∀ v : V, α v) × (∀ v : V, Fin T → α v)) ≃ ResamplingTable V α T where
  toFun p := consTable p.1 p.2
  invFun R := (fun v ↦ R v 0, fun v k ↦ R v k.succ)
  left_inv _ := Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ funext fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k

private noncomputable def liftTable [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (μ : PMF (∀ v : V, α v)) (T : ℕ) :
    PMF (ResamplingTable V α T) :=
  μ.bind fun x ↦ (tailPMF ν T).map (consTable x)

private theorem liftTable_apply [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (μ : PMF (∀ v : V, α v)) (T : ℕ)
    (R : ResamplingTable V α T) :
    liftTable ν μ T R = μ (fun v ↦ R v 0) * ∏ v : V, ∏ k : Fin T, ν v (R v k.succ) := by
  classical
  let e := consTableEquiv (V := V) (α := α) T
  have heq : liftTable ν μ T R =
      ∑' p : (∀ v : V, α v) × (∀ v : V, Fin T → α v),
        if e p = R then μ p.1 * tailPMF ν T p.2 else 0 := by
    rw [liftTable, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail _ ↦ by
      simp only [e, consTableEquiv, Equiv.coe_fn_mk, eq_comm]; split_ifs <;> simp
  rw [heq]
  have hcond : ∀ p, (e p = R) ↔ p = e.symm R := fun p ↦ (e.eq_symm_apply).symm
  simp_rw [hcond]
  rw [tsum_ite_eq (e.symm R) (fun p ↦ μ p.1 * tailPMF ν T p.2)]
  simp [e, consTableEquiv, tailPMF, prodPMF_apply]

private theorem liftTable_prodPMF [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (T : ℕ) :
    liftTable ν (prodPMF ν) T = tablePMF ν T := by
  ext R
  rw [liftTable_apply, prodPMF_apply, tablePMF_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦
    (Fin.prod_univ_succ (fun k : Fin (T + 1) ↦ ν v (R v k))).symm

private theorem liftTable_pure [Fintype V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (x : ∀ v : V, α v) (T : ℕ) :
    liftTable ν (PMF.pure x) T = (tailPMF ν T).map (consTable x) := by
  rw [liftTable, PMF.pure_bind]

private def splitTailEquiv [DecidableEq V] (S : Finset V) (T : ℕ) :
    (∀ v : V, Fin (T + 1) → α v) ≃ (∀ v : V, α v) × (∀ v : V, Fin T → α v) where
  toFun tail :=
    (fun v ↦ if v ∈ S then tail v 0 else tail v (Fin.last T),
     fun v k ↦ if v ∈ S then tail v k.succ else tail v k.castSucc)
  invFun p v :=
    if v ∈ S then Fin.cases (p.1 v) (fun k ↦ p.2 v k)
    else Fin.lastCases (p.1 v) (fun k ↦ p.2 v k)
  left_inv tail := by
    funext v k
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]; exact Fin.cases (by simp) (fun _ ↦ by simp) k
    · simp only [hv, ↓reduceIte]; exact Fin.lastCases (by simp) (fun _ ↦ by simp) k
  right_inv p := Prod.ext
    (funext fun v ↦ by by_cases hv : v ∈ S <;> simp [hv])
    (funext fun v ↦ funext fun k ↦ by by_cases hv : v ∈ S <;> simp [hv])

private theorem shiftTable_consTable [DecidableEq V] (S : Finset V) {T : ℕ}
    (x : ∀ v : V, α v) (tail : ∀ v : V, Fin (T + 1) → α v) :
    shiftTable S (consTable x tail) =
      consTable (patch S x (splitTailEquiv S T tail).1) (splitTailEquiv S T tail).2 := by
  funext v k
  by_cases hv : v ∈ S
  · refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp only [shiftTable, hv, ↓reduceIte, consTable, patch_apply_of_mem hv,
        splitTailEquiv, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
    · simp only [shiftTable, hv, ↓reduceIte, consTable, splitTailEquiv, Equiv.coe_fn_mk,
        Fin.cases_succ]
  · refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp only [shiftTable, hv, ↓reduceIte, consTable, patch_apply_of_notMem hv,
        Fin.castSucc_zero, Fin.cases_zero]
    · simp only [shiftTable, hv, ↓reduceIte, consTable, splitTailEquiv, Equiv.coe_fn_mk,
        Fin.cases_succ]
      have hsc : k'.succ.castSucc = k'.castSucc.succ := rfl
      rw [hsc, Fin.cases_succ]

private theorem tailPMF_map_splitTailEquiv [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (S : Finset V) (T : ℕ) :
    (tailPMF ν (T + 1)).map (splitTailEquiv S T) =
      (prodPMF ν).bind fun y ↦ (tailPMF ν T).map fun tail' ↦ (y, tail') := by
  classical
  set e := splitTailEquiv (V := V) (α := α) S T
  ext p
  rw [PMF.map_apply]
  have hcond : ∀ tail, (p = e tail) ↔ tail = e.symm p := fun tail ↦ by
    rw [eq_comm]; exact (e.eq_symm_apply).symm
  simp_rw [hcond]
  rw [tsum_ite_eq (e.symm p) (tailPMF ν (T + 1)), PMF.bind_apply]
  have hstep : ∀ y : ∀ v : V, α v,
      ((tailPMF ν T).map fun tail' ↦ (y, tail')) p =
        if y = p.1 then tailPMF ν T p.2 else 0 := by
    intro y
    rw [PMF.map_apply]
    by_cases hy : y = p.1
    · subst hy
      simp only [↓reduceIte, Prod.ext_iff, true_and]
      have hc : ∀ tail', (p.2 = tail') ↔ tail' = p.2 := fun _ ↦ eq_comm
      simp_rw [hc]
      exact tsum_ite_eq p.2 (tailPMF ν T)
    · simp only [hy, ↓reduceIte, Prod.ext_iff]
      refine (tsum_congr fun tail' ↦ ?_).trans tsum_zero
      exact ite_eq_right_iff.mpr fun h ↦ (hy h.1.symm).elim
  simp_rw [hstep]
  have hR : (∑' y : ∀ v : V, α v, prodPMF ν y * if y = p.1 then tailPMF ν T p.2 else 0) =
      prodPMF ν p.1 * tailPMF ν T p.2 := by
    calc _ = ∑' y : ∀ v : V, α v, if y = p.1 then prodPMF ν y * tailPMF ν T p.2 else 0 :=
          tsum_congr fun y ↦ by split_ifs <;> simp
      _ = prodPMF ν p.1 * tailPMF ν T p.2 :=
          tsum_ite_eq p.1 (fun y ↦ prodPMF ν y * tailPMF ν T p.2)
  rw [hR]
  simp only [tailPMF, prodPMF_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ S
  · rw [Fin.prod_univ_succ]; simp [e, splitTailEquiv, hv]
  · rw [Fin.prod_univ_castSucc, mul_comm]; simp [e, splitTailEquiv, hv]

private theorem map_shiftTable_liftTable_pure [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    (ν : ∀ v : V, PMF (α v)) (S : Finset V) (x : ∀ v : V, α v) (T : ℕ) :
    (liftTable ν (PMF.pure x) (T + 1)).map (shiftTable S) =
      liftTable ν ((prodPMF ν).map (patch S x)) T := by
  rw [liftTable_pure, PMF.map_comp]
  have hcomp : (shiftTable S ∘ consTable x) =
      (fun p : (∀ v : V, α v) × (∀ v : V, Fin T → α v) ↦ consTable (patch S x p.1) p.2) ∘
        splitTailEquiv S T := funext fun tail ↦ shiftTable_consTable S x tail
  rw [hcomp, ← PMF.map_comp, tailPMF_map_splitTailEquiv, PMF.map_bind, liftTable, PMF.bind_map]
  congr 1; funext y; rw [PMF.map_comp]; rfl

private noncomputable def firstUnder [Fintype I] (π : Equiv.Perm I) (S : Finset I)
    (hS : S.Nonempty) : I :=
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  π.symm (e.symm ((S.image fun i ↦ e (π i)).min' (hS.image _)))

private theorem firstUnder_mem [Fintype I] (π : Equiv.Perm I) (S : Finset I) (hS : S.Nonempty) :
    firstUnder π S hS ∈ S := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  rcases Finset.mem_image.mp (Finset.min'_mem _ (hS.image fun i ↦ e (π i))) with ⟨i, hi, hei⟩
  dsimp only [firstUnder]
  rw [← hei, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hi

private theorem firstUnder_eq_iff [Fintype I] (π : Equiv.Perm I) (S : Finset I) (hS : S.Nonempty)
    {i : I} (hi : i ∈ S) :
    firstUnder π S hS = i ↔ ∀ j ∈ S, Fintype.equivFin I (π i) ≤ Fintype.equivFin I (π j) := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  set m := (S.image fun j ↦ e (π j)).min' (hS.image _)
  constructor
  · intro heq j hj
    have hval : e (π i) = m := by
      have : e (π (firstUnder π S hS)) = m := by simp [firstUnder, e, m]
      rw [← heq]; exact this
    rw [hval]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
  · intro hmin
    have hle1 : m ≤ e (π i) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
    have hle2 : e (π i) ≤ m := by
      rcases Finset.mem_image.mp (Finset.min'_mem _ (hS.image fun j ↦ e (π j))) with ⟨j, hj, hjm⟩
      rw [show m = e (π j) from hjm.symm]; exact hmin j hj
    dsimp only [firstUnder]
    rw [show (S.image fun j ↦ e (π j)).min' (hS.image _) = e (π i) from le_antisymm hle1 hle2,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem map_firstUnder_uniformFintype [Fintype I] [DecidableEq I]
    (S : Finset I) (hS : S.Nonempty) :
    (PMF.uniformFintype (Equiv.Perm I)).map (fun π ↦ firstUnder π S hS) =
      PaperLib.PMF.uniformOfFinset S hS := by
  have hswap_mem : ∀ {i j k : I}, i ∈ S → j ∈ S → k ∈ S → Equiv.swap i j k ∈ S := by
    intro i j k hi hj hk
    by_cases hki : k = i
    · subst hki; simpa using hj
    · by_cases hkj : k = j
      · subst hkj; simpa using hi
      · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
  have hcard_eq : ∀ i ∈ S, ∀ j ∈ S,
      (Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card =
      (Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = j).card := by
    intro i hi j hj
    let σ : Equiv.Perm I := Equiv.swap i j
    refine Finset.card_bij (fun π _ ↦ π * σ) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, (firstUnder_eq_iff _ S hS hj).mpr fun k hk ↦ ?_⟩
      simpa [σ, Equiv.Perm.mul_apply] using
        (firstUnder_eq_iff π S hS hi).mp hπ.2 (σ k) (hswap_mem hi hj hk)
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨π * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (firstUnder_eq_iff _ S hS hi).mpr fun k hk ↦ ?_⟩, by simp [σ]⟩
      simpa [σ, Equiv.Perm.mul_apply] using
        (firstUnder_eq_iff π S hS hj).mp hπ.2 (σ k) (hswap_mem hi hj hk)
  have hsum_card : ∑ i ∈ S,
      (Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card =
      Fintype.card (Equiv.Perm I) := by
    rw [← Finset.card_biUnion]
    · have huniv : S.biUnion
          (fun i ↦ Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i) =
          Finset.univ := by
        ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact ⟨firstUnder π S hS, firstUnder_mem π S hS, rfl⟩
      rw [huniv, Finset.card_univ]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  ext i
  rw [PMF.map_apply, tsum_fintype, PaperLib.PMF.apply_uniformOfFinset]
  trans (((Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card : ℝ≥0∞) *
      (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹)
  · calc _ = ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm I ↦ firstUnder π S hS = i),
            (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          simp only [PMF.uniformFintype_apply]
          by_cases h1 : i = firstUnder π S hS <;> simp [h1, eq_comm]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi)]
    have hmul : S.card *
        (Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card =
        Fintype.card (Equiv.Perm I) := by
      calc _ = ∑ j ∈ S, (Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card :=
            by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ j ∈ S, (Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = j).card :=
            Finset.sum_congr rfl fun j hj ↦ hcard_eq i hi j hj
        _ = Fintype.card (Equiv.Perm I) := hsum_card
    have hcast : (S.card : ℝ≥0∞) *
        ((Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card : ℝ≥0∞) =
        (Fintype.card (Equiv.Perm I) : ℝ≥0∞) := by exact_mod_cast hmul
    calc _ = (S.card : ℝ≥0∞)⁻¹ * ((S.card : ℝ≥0∞) *
            ((Finset.univ.filter fun π : Equiv.Perm I ↦ firstUnder π S hS = i).card : ℝ≥0∞)) *
            (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]
      _ = (S.card : ℝ≥0∞)⁻¹ * ((Fintype.card (Equiv.Perm I) : ℝ≥0∞) *
            (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹) := by rw [hcast, mul_assoc]
      _ = (S.card : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hi)]
    have hemp : Finset.univ.filter (fun π : Equiv.Perm I ↦ firstUnder π S hS = i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun π _ heq ↦ hi (heq ▸ firstUnder_mem π S hS)
    simp [hemp]

/-- Deterministic execution of the Moser–Tardos algorithm for up to `T` steps using a schedule
`sel : Fin T → Equiv.Perm I` of tie-breaking permutations and a finite resampling table `R`,
returning the final assignment and the log of resampled events. -/
noncomputable def runMTTable [DecidableEq V] [Fintype I] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    (T : ℕ) → (Fin T → Equiv.Perm I) → ResamplingTable V α T → (∀ v : V, α v) × List I
  | 0, _, R => (fun v ↦ R v 0, [])
  | T + 1, sel, R =>
      let x := fun v ↦ R v 0
      if h : (violatedEvents bad x).Nonempty then
        let i := firstUnder (sel 0) (violatedEvents bad x) h
        let res := runMTTable scope bad T (fun t ↦ sel t.succ) (shiftTable (scope i) R)
        (res.1, i :: res.2)
      else (x, [])

/-- At horizon `0`, `runMTTable` returns the initial row of `R` and the empty log. -/
@[simp]
theorem runMTTable_zero [DecidableEq V] [Fintype I] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (sel : Fin 0 → Equiv.Perm I) (R : ResamplingTable V α 0) :
    runMTTable scope bad 0 sel R = (fun v ↦ R v 0, []) := by rfl

/-- The resampling log produced by `runMTTable` at horizon `T` has length at most `T`. -/
theorem runMTTable_length_le [DecidableEq V] [Fintype I] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ (T : ℕ) (sel : Fin T → Equiv.Perm I) (R : ResamplingTable V α T),
      (runMTTable scope bad T sel R).2.length ≤ T
  | 0, _, _ => le_rfl
  | T + 1, sel, R => by
      dsimp only [runMTTable]
      split_ifs with h
      · exact Nat.succ_le_succ (runMTTable_length_le scope bad T _ _)
      · exact Nat.zero_le _

/-- Number of events among the first `k` entries of `log` whose scope contains variable `v`. -/
def priorCount [DecidableEq V] (scope : I → Finset V) (log : List I) (k : ℕ) (v : V) : ℕ :=
  (log.take k).countP fun i ↦ decide (v ∈ scope i)

/-- Unfolding formula for `priorCount`. -/
theorem priorCount_def [DecidableEq V] (scope : I → Finset V) (log : List I) (k : ℕ) (v : V) :
    priorCount scope log k v = (log.take k).countP fun i ↦ decide (v ∈ scope i) := by rfl

/-- `priorCount scope log k v` is bounded above by `min k log.length`. -/
theorem priorCount_le_min [DecidableEq V] (scope : I → Finset V) (log : List I) (k : ℕ) (v : V) :
    priorCount scope log k v ≤ min k log.length :=
  le_trans List.countP_le_length (by rw [List.length_take])

private theorem priorCount_cons_succ [DecidableEq V] (scope : I → Finset V) (i : I) (rest : List I)
    (k : ℕ) (v : V) :
    priorCount scope (i :: rest) (k + 1) v =
      (if v ∈ scope i then 1 else 0) + priorCount scope rest k v := by
  simp only [priorCount_def, List.take_succ_cons, List.countP_cons]
  by_cases hv : v ∈ scope i <;> simp [hv]; omega

/-- Every event `log[k]` recorded by `runMTTable` is violated by the table assignment whose
variable `v` is read at index `priorCount scope log k v`. -/
theorem runMTTable_log_bad [DecidableEq V] [Fintype I] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ (T : ℕ) (sel : Fin T → Equiv.Perm I) (R : ResamplingTable V α T)
      (k : ℕ) (hk : k < (runMTTable scope bad T sel R).2.length),
      bad ((runMTTable scope bad T sel R).2[k]'hk) fun v ↦
        R v ⟨priorCount scope (runMTTable scope bad T sel R).2 k v, by
          have h1 := priorCount_le_min scope (runMTTable scope bad T sel R).2 k v
          have h2 := runMTTable_length_le scope bad T sel R; omega⟩
  | 0, _, _, _, hk => (Nat.not_lt_zero _ hk).elim
  | T + 1, sel, R, k, hk => by
      by_cases h : (violatedEvents bad fun v ↦ R v 0).Nonempty
      · let i := firstUnder (sel 0) (violatedEvents bad fun v ↦ R v 0) h
        let res := runMTTable scope bad T (fun t ↦ sel t.succ) (shiftTable (scope i) R)
        have hrun : runMTTable scope bad (T + 1) sel R = (res.1, i :: res.2) := by
          simp [runMTTable, h, i, res]
        cases k with
        | zero =>
            have hbad : bad i (fun v ↦ R v 0) :=
              (mem_violatedEvents_iff bad _ i).mp (firstUnder_mem (sel 0) _ h)
            have hlog : (runMTTable scope bad (T + 1) sel R).2[0]'hk = i := by
              simp [hrun]
            rw [hlog]
            convert hbad using 1
            funext v; simp [priorCount_def]
        | succ k' =>
            have hk' : k' < res.2.length := by
              have : k' + 1 < (i :: res.2).length := by simpa [hrun] using hk
              exact Nat.lt_of_succ_lt_succ this
            have hih := runMTTable_log_bad scope bad T (fun t ↦ sel t.succ)
              (shiftTable (scope i) R) k' hk'
            have hlog : (runMTTable scope bad (T + 1) sel R).2[k' + 1]'hk = res.2[k']'hk' := by
              simp [hrun]
            rw [hlog]
            convert hih using 1
            funext v
            have hcnt : priorCount scope (runMTTable scope bad (T + 1) sel R).2 (k' + 1) v =
                (if v ∈ scope i then 1 else 0) + priorCount scope res.2 k' v := by
              rw [hrun]; exact priorCount_cons_succ scope i res.2 k' v
            dsimp only [res] at hcnt
            dsimp only [shiftTable]
            by_cases hv : v ∈ scope i
            · simp only [hv, ↓reduceIte] at hcnt ⊢
              congr 1; ext; simp only [Fin.val_succ]; omega
            · simp only [hv, ↓reduceIte] at hcnt ⊢
              congr 1; ext; simp only [Fin.val_castSucc]; omega
      · have hrun : runMTTable scope bad (T + 1) sel R = (fun v ↦ R v 0, []) := by
          simp [runMTTable, h]
        rw [hrun] at hk; exact (Nat.not_lt_zero _ hk).elim

/-- The final assignment returned by `runMTTable` reads each variable `v` at index
`priorCount scope log log.length v` in `R`. -/
theorem runMTTable_finalState [DecidableEq V] [Fintype I] (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ (T : ℕ) (sel : Fin T → Equiv.Perm I) (R : ResamplingTable V α T),
      (runMTTable scope bad T sel R).1 = fun v ↦
        R v ⟨priorCount scope (runMTTable scope bad T sel R).2
              (runMTTable scope bad T sel R).2.length v, by
          have h1 := priorCount_le_min scope (runMTTable scope bad T sel R).2
            (runMTTable scope bad T sel R).2.length v
          have h2 := runMTTable_length_le scope bad T sel R; omega⟩
  | 0, _, _ => funext fun _ ↦ by simp [runMTTable, priorCount_def]
  | T + 1, sel, R => by
      by_cases h : (violatedEvents bad fun v ↦ R v 0).Nonempty
      · let i := firstUnder (sel 0) (violatedEvents bad fun v ↦ R v 0) h
        let res := runMTTable scope bad T (fun t ↦ sel t.succ) (shiftTable (scope i) R)
        have hrun : runMTTable scope bad (T + 1) sel R = (res.1, i :: res.2) := by
          simp [runMTTable, h, i, res]
        have hih := runMTTable_finalState scope bad T (fun t ↦ sel t.succ) (shiftTable (scope i) R)
        funext v
        have hfst : (runMTTable scope bad (T + 1) sel R).1 v = res.1 v := by rw [hrun]
        rw [hfst, hih]
        have hcnt : priorCount scope (runMTTable scope bad (T + 1) sel R).2
            (runMTTable scope bad (T + 1) sel R).2.length v =
            (if v ∈ scope i then 1 else 0) + priorCount scope res.2 res.2.length v := by
          rw [hrun]; exact priorCount_cons_succ scope i res.2 res.2.length v
        dsimp only [res] at hcnt
        dsimp only [shiftTable]
        by_cases hv : v ∈ scope i
        · simp only [hv, ↓reduceIte] at hcnt ⊢
          congr 1; ext; simp only [Fin.val_succ]; omega
        · simp only [hv, ↓reduceIte] at hcnt ⊢
          congr 1; ext; simp only [Fin.val_castSucc]; omega
      · have hrun : runMTTable scope bad (T + 1) sel R = (fun v ↦ R v 0, []) := by
          simp [runMTTable, h]
        funext v
        have hfst : (runMTTable scope bad (T + 1) sel R).1 v = R v 0 := by rw [hrun]
        have hcnt : priorCount scope (runMTTable scope bad (T + 1) sel R).2
            (runMTTable scope bad (T + 1) sel R).2.length v = 0 := by
          rw [hrun]; rfl
        rw [hfst]; congr 1; ext; exact hcnt.symm

/-- Independent uniform distribution over `T`-step tie-breaking permutation schedules on `I`. -/
noncomputable def schedPMF [Fintype I] [DecidableEq I] (T : ℕ) : PMF (Fin T → Equiv.Perm I) :=
  prodPMF fun _ : Fin T ↦ PMF.uniformFintype (Equiv.Perm I)

/-- Unfolding formula for `schedPMF`. -/
theorem schedPMF_def [Fintype I] [DecidableEq I] (T : ℕ) :
    schedPMF (I := I) T = prodPMF fun _ : Fin T ↦ PMF.uniformFintype (Equiv.Perm I) := by rfl

private def consSched {T : ℕ} (π : Equiv.Perm I) (sel : Fin T → Equiv.Perm I) :
    Fin (T + 1) → Equiv.Perm I :=
  Fin.cases π sel

private theorem schedPMF_succ [Fintype I] [DecidableEq I] (T : ℕ) :
    schedPMF (I := I) (T + 1) =
      (PMF.uniformFintype (Equiv.Perm I)).bind fun π ↦
        (schedPMF T).map (consSched π) := by
  ext s
  rw [PMF.bind_apply]
  have hstep : ∀ π : Equiv.Perm I,
      ((schedPMF T).map (consSched π)) s =
        if π = s 0 then schedPMF T (fun t ↦ s t.succ) else 0 := by
    intro π
    rw [PMF.map_apply]
    by_cases hπ : π = s 0
    · subst hπ
      simp only [↓reduceIte]
      have hcond : ∀ sel, (s = consSched (s 0) sel) ↔ sel = fun t ↦ s t.succ := fun sel ↦
        ⟨fun h ↦ funext fun t ↦
            (by simpa [consSched] using congrFun h t.succ : s t.succ = sel t).symm,
         fun h ↦ by subst h; exact funext fun t ↦ Fin.cases rfl (fun _ ↦ rfl) t⟩
      simp_rw [hcond]
      exact tsum_ite_eq (fun t ↦ s t.succ) (schedPMF T)
    · simp only [hπ, ↓reduceIte]
      refine (tsum_congr fun sel ↦ ?_).trans tsum_zero
      split_ifs with h
      · exact (hπ (by simpa [consSched] using (congrFun h 0).symm)).elim
      · rfl
  simp_rw [hstep]
  calc schedPMF (I := I) (T + 1) s
      = PMF.uniformFintype (Equiv.Perm I) (s 0) * schedPMF T (fun t ↦ s t.succ) := by
        simp only [schedPMF_def, prodPMF_apply, Fin.prod_univ_succ]
    _ = ∑' π : Equiv.Perm I,
          if π = s 0 then PMF.uniformFintype (Equiv.Perm I) π * schedPMF T (fun t ↦ s t.succ)
          else 0 :=
        (tsum_ite_eq (s 0) (fun π ↦ PMF.uniformFintype (Equiv.Perm I) π *
          schedPMF T (fun t ↦ s t.succ))).symm
    _ = ∑' π : Equiv.Perm I,
          PMF.uniformFintype (Equiv.Perm I) π *
            if π = s 0 then schedPMF T (fun t ↦ s t.succ) else 0 :=
        tsum_congr fun π ↦ by split_ifs <;> simp

private noncomputable def runLaw [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (μ : PMF (∀ v : V, α v)) (T : ℕ) : PMF ((∀ v : V, α v) × List I) :=
  (schedPMF T).bind fun sel ↦ (liftTable ν μ T).map (runMTTable scope bad T sel)

private theorem runLaw_zero [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (μ : PMF (∀ v : V, α v)) :
    runLaw ν scope bad μ 0 = μ.map fun x ↦ (x, []) := by
  rw [runLaw, liftTable]
  have hinner : ∀ sel : Fin 0 → Equiv.Perm I,
      (μ.bind fun x ↦ (tailPMF ν 0).map (consTable x)).map (runMTTable scope bad 0 sel) =
        μ.map fun x ↦ (x, []) := by
    intro sel
    rw [PMF.map_bind]
    have hpt : (fun x ↦ ((tailPMF ν 0).map (consTable x)).map (runMTTable scope bad 0 sel)) =
        fun x ↦ PMF.pure (x, []) := by
      funext x
      rw [PMF.map_comp]
      have hc : (runMTTable scope bad 0 sel ∘ consTable x) =
          Function.const _ (x, []) := funext fun _ ↦ rfl
      rw [hc, PMF.map_const]
    rw [hpt]; rfl
  simp_rw [hinner, PMF.bind_const]

private theorem runLaw_succ [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (μ : PMF (∀ v : V, α v)) (T : ℕ) :
    runLaw ν scope bad μ (T + 1) =
      μ.bind fun x ↦
        if h : (violatedEvents bad x).Nonempty then
          (PaperLib.PMF.uniformOfFinset (violatedEvents bad x) h).bind fun i ↦
            (runLaw ν scope bad ((prodPMF ν).map (patch (scope i) x)) T).map
              fun p ↦ (p.1, i :: p.2)
        else PMF.pure (x, []) := by
  have hlift : liftTable ν μ (T + 1) = μ.bind fun x ↦ liftTable ν (PMF.pure x) (T + 1) := by
    rw [liftTable]; congr 1; funext x; exact (liftTable_pure ν x (T + 1)).symm
  rw [runLaw, hlift]
  calc (schedPMF (I := I) (T + 1)).bind (fun sel ↦
          (μ.bind fun x ↦ liftTable ν (PMF.pure x) (T + 1)).map
            (runMTTable scope bad (T + 1) sel))
      = μ.bind fun x ↦ (schedPMF (I := I) (T + 1)).bind fun sel ↦
          (liftTable ν (PMF.pure x) (T + 1)).map (runMTTable scope bad (T + 1) sel) := by
        simp_rw [PMF.map_bind]; exact PMF.bind_comm _ _ _
    _ = _ := by
        congr 1; funext x
        rw [schedPMF_succ, PMF.bind_bind]
        by_cases h : (violatedEvents bad x).Nonempty
        · simp only [h, ↓reduceDIte]
          have hstep : ∀ π : Equiv.Perm I,
              ((schedPMF T).map (consSched π)).bind (fun sel ↦
                (liftTable ν (PMF.pure x) (T + 1)).map (runMTTable scope bad (T + 1) sel)) =
              (runLaw ν scope bad
                ((prodPMF ν).map (patch (scope (firstUnder π (violatedEvents bad x) h)) x)) T).map
                fun p ↦ (p.1, firstUnder π (violatedEvents bad x) h :: p.2) := by
            intro π
            let i := firstUnder π (violatedEvents bad x) h
            rw [PMF.bind_map, runLaw, PMF.map_bind]
            congr 1; funext sel
            rw [← map_shiftTable_liftTable_pure ν (scope i) x T, PMF.map_comp, PMF.map_comp]
            simp only [Function.comp_apply]
            rw [liftTable_pure, PMF.map_comp, PMF.map_comp]
            congr 1; funext tail
            simp only [Function.comp_apply, runMTTable, consTable, Fin.cases_zero, h, ↓reduceDIte,
              consSched, Fin.cases_succ, i]
          simp_rw [hstep]
          rw [← map_firstUnder_uniformFintype (violatedEvents bad x) h, PMF.bind_map]
          rfl
        · simp only [h, ↓reduceDIte]
          have hconst : ∀ π : Equiv.Perm I,
              ((schedPMF T).map (consSched π)).bind (fun sel ↦
                (liftTable ν (PMF.pure x) (T + 1)).map (runMTTable scope bad (T + 1) sel)) =
              PMF.pure (x, []) := by
            intro π
            rw [PMF.bind_map]
            have hinner : ∀ sel : Fin T → Equiv.Perm I,
                (liftTable ν (PMF.pure x) (T + 1)).map
                  (runMTTable scope bad (T + 1) (consSched π sel)) = PMF.pure (x, []) := by
              intro sel
              rw [liftTable_pure, PMF.map_comp]
              have hc : (runMTTable scope bad (T + 1) (consSched π sel) ∘ consTable x) =
                  Function.const _ (x, []) := funext fun _ ↦ by simp [runMTTable, consTable, h]
              rw [hc, PMF.map_const]
            have hfn : ((fun sel ↦ (liftTable ν (PMF.pure x) (T + 1)).map
                  (runMTTable scope bad (T + 1) sel)) ∘ consSched π) =
                fun _ ↦ PMF.pure (x, []) := funext hinner
            rw [hfn, PMF.bind_const]
          simp_rw [hconst, PMF.bind_const]

private noncomputable def mtFrom [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    PMF (∀ v : V, α v) → ℕ → PMF (∀ v : V, α v)
  | μ, 0 => μ
  | μ, t + 1 => mtFrom ν scope bad (μ.bind (mtStep ν scope bad)) t

private theorem mtFrom_bind_step [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ (t : ℕ) (μ : PMF (∀ v : V, α v)),
      mtFrom ν scope bad (μ.bind (mtStep ν scope bad)) t =
        (mtFrom ν scope bad μ t).bind (mtStep ν scope bad)
  | 0, _ => rfl
  | t + 1, μ => mtFrom_bind_step ν scope bad t (μ.bind (mtStep ν scope bad))

private theorem mtFrom_prodPMF [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ t : ℕ, mtFrom ν scope bad (prodPMF ν) t = mtDist ν scope bad t
  | 0 => rfl
  | t + 1 => by rw [mtFrom, mtFrom_bind_step, mtFrom_prodPMF ν scope bad t, mtDist_succ]

private theorem mtFrom_bind [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] {β : Type*} :
    ∀ (t : ℕ) (p : PMF β) (k : β → PMF (∀ v : V, α v)),
      mtFrom ν scope bad (p.bind k) t = p.bind fun b ↦ mtFrom ν scope bad (k b) t
  | 0, _, _ => rfl
  | t + 1, p, k => by
      rw [mtFrom, PMF.bind_bind]
      exact mtFrom_bind ν scope bad t p (fun b ↦ (k b).bind (mtStep ν scope bad))

private theorem mtFrom_pure_of_empty [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {x : ∀ v : V, α v} (hx : violatedEvents bad x = ∅) :
    ∀ t : ℕ, mtFrom ν scope bad (PMF.pure x) t = PMF.pure x
  | 0 => rfl
  | t + 1 => by
      rw [mtFrom, PMF.pure_bind, mtStep_of_empty ν scope bad hx]
      exact mtFrom_pure_of_empty ν scope bad hx t

private theorem runLaw_map_fst [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ (T : ℕ) (μ : PMF (∀ v : V, α v)),
      (runLaw ν scope bad μ T).map Prod.fst = mtFrom ν scope bad μ T
  | 0, μ => by rw [runLaw_zero, PMF.map_comp, mtFrom]; exact PMF.map_id μ
  | T + 1, μ => by
      rw [runLaw_succ, PMF.map_bind, mtFrom, mtFrom_bind]
      congr 1; funext x
      by_cases h : (violatedEvents bad x).Nonempty
      · simp only [h, ↓reduceDIte]
        rw [PMF.map_bind, mtStep_of_nonempty ν scope bad h, mtFrom_bind]
        congr 1; funext i; rw [PMF.map_comp]; exact runLaw_map_fst ν scope bad T _
      · simp only [h, ↓reduceDIte, PMF.pure_map]
        have hemp : violatedEvents bad x = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        rw [mtStep_of_empty ν scope bad hemp, mtFrom_pure_of_empty ν scope bad hemp T]

private noncomputable def notHaltedFrom [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (μ : PMF (∀ v : V, α v)) (t : ℕ) : ℝ≥0∞ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ (violatedEvents bad x).Nonempty),
    mtFrom ν scope bad μ t x

private theorem notHaltedFrom_bind [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [Fintype I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    {β : Type*} (p : PMF β) (k : β → PMF (∀ v : V, α v)) (t : ℕ) :
    notHaltedFrom ν scope bad (p.bind k) t =
      ∑' b : β, p b * notHaltedFrom ν scope bad (k b) t := by
  simp only [notHaltedFrom, mtFrom_bind, PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  exact tsum_congr fun b ↦ (Finset.mul_sum _ _ _).symm

private theorem tsum_runLaw_length [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] :
    ∀ (T : ℕ) (μ : PMF (∀ v : V, α v)),
      (∑' q : (∀ v : V, α v) × List I, runLaw ν scope bad μ T q * (q.2.length : ℝ≥0∞)) =
        ∑ t : Fin T, notHaltedFrom ν scope bad μ t.1
  | 0, μ => by rw [runLaw_zero, tsum_map_mul]; simp
  | T + 1, μ => by
      classical
      rw [runLaw_succ, tsum_bind_mul]
      have hterm : ∀ x : ∀ v : V, α v,
          (∑' q : (∀ v : V, α v) × List I,
            (if h : (violatedEvents bad x).Nonempty then
              (PaperLib.PMF.uniformOfFinset (violatedEvents bad x) h).bind fun i ↦
                (runLaw ν scope bad ((prodPMF ν).map (patch (scope i) x)) T).map
                  fun p ↦ (p.1, i :: p.2)
            else PMF.pure (x, [])) q * (q.2.length : ℝ≥0∞)) =
          (if (violatedEvents bad x).Nonempty then (1 : ℝ≥0∞) else 0) +
            ∑ t : Fin T, notHaltedFrom ν scope bad (mtStep ν scope bad x) t.1 := by
        intro x
        by_cases h : (violatedEvents bad x).Nonempty
        · simp only [h, ↓reduceDIte, ↓reduceIte]
          rw [tsum_bind_mul]
          have hinner : ∀ i : I,
              (∑' q : (∀ v : V, α v) × List I,
                ((runLaw ν scope bad ((prodPMF ν).map (patch (scope i) x)) T).map
                  fun p ↦ (p.1, i :: p.2)) q * (q.2.length : ℝ≥0∞)) =
              1 + ∑ t : Fin T,
                notHaltedFrom ν scope bad ((prodPMF ν).map (patch (scope i) x)) t.1 := by
            intro i
            rw [tsum_map_mul]
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
            rw [tsum_add, PMF.tsum_coe, tsum_runLaw_length ν scope bad T, add_comm]
          simp_rw [hinner, mul_add, mul_one]
          rw [tsum_add, PMF.tsum_coe]
          congr 1
          rw [mtStep_of_nonempty ν scope bad h]
          simp_rw [notHaltedFrom_bind]
          rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
          exact tsum_congr fun i ↦ Finset.mul_sum _ _ _
        · simp only [h, ↓reduceDIte, ↓reduceIte]
          rw [tsum_pure_mul]
          simp only [List.length_nil, Nat.cast_zero, zero_add]
          have hemp : violatedEvents bad x = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          symm
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [mtStep_of_empty ν scope bad hemp, notHaltedFrom]
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          rw [mtFrom_pure_of_empty ν scope bad hemp t.1, PMF.pure_apply]
          split_ifs with heq
          · subst heq; exact (h (Finset.mem_filter.mp hy).2).elim
          · rfl
      simp_rw [hterm, mul_add]
      rw [tsum_add, Fin.sum_univ_succ]
      congr 1
      · rw [notHaltedFrom, Finset.sum_filter, tsum_fintype]
        refine Finset.sum_congr rfl fun x _ ↦ by
          change μ x * (if (violatedEvents bad x).Nonempty then 1 else 0) =
            if (violatedEvents bad x).Nonempty then μ x else 0
          split_ifs <;> simp
      · calc ∑' x : ∀ v : V, α v,
              μ x * ∑ t : Fin T, notHaltedFrom ν scope bad (mtStep ν scope bad x) t.1
            = ∑' x : ∀ v : V, α v,
              ∑ t : Fin T, μ x * notHaltedFrom ν scope bad (mtStep ν scope bad x) t.1 :=
              tsum_congr fun x ↦ Finset.mul_sum _ _ _
          _ = ∑ t : Fin T,
              ∑' x : ∀ v : V, α v, μ x * notHaltedFrom ν scope bad (mtStep ν scope bad x) t.1 :=
              Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
          _ = ∑ t : Fin T, notHaltedFrom ν scope bad (μ.bind (mtStep ν scope bad)) t.1 :=
              Finset.sum_congr rfl fun t _ ↦ (notHaltedFrom_bind ν scope bad μ _ t.1).symm
          _ = ∑ t : Fin T, notHaltedFrom ν scope bad μ t.succ.1 := rfl

/-- Exact coupling identity for expected steps up to horizon `T`: the sum of non-halting
probabilities equals the expected log length of `runMTTable` averaged over uniform schedules
`schedPMF T` and resampling tables `tablePMF ν T`. -/
theorem sum_mtNotHaltedProb_eq_avg_log_length [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)] (T : ℕ) :
    (∑ t : Fin T, mtNotHaltedProb ν scope bad t.1) =
      ∑ sel : Fin T → Equiv.Perm I, schedPMF T sel *
        ∑ R : ResamplingTable V α T,
          tablePMF ν T R * ((runMTTable scope bad T sel R).2.length : ℝ≥0∞) := by
  have h1 := tsum_runLaw_length ν scope bad T (prodPMF ν)
  have hnh : ∀ t : ℕ, notHaltedFrom ν scope bad (prodPMF ν) t = mtNotHaltedProb ν scope bad t :=
    fun t ↦ by simp [notHaltedFrom, mtFrom_prodPMF, mtNotHaltedProb_def]
  simp_rw [hnh] at h1
  rw [← h1, runLaw, liftTable_prodPMF, tsum_bind_mul, tsum_fintype]
  exact Finset.sum_congr rfl fun sel _ ↦ by rw [tsum_map_mul, tsum_fintype]

/-- Exact coupling identity for the `T`-step state distribution: the probability of any event `E`
under `mtDist ν scope bad T` equals the average over schedules `schedPMF T` and tables
`tablePMF ν T` that the terminal state `(runMTTable scope bad T sel R).1` satisfies `E`. -/
theorem sum_mtDist_filter_eq_avg_table [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (E : (∀ v : V, α v) → Prop) [DecidablePred E] (T : ℕ) :
    (∑ x ∈ Finset.univ.filter E, (mtDist ν scope bad T x).toReal) =
      ∑ sel : Fin T → Equiv.Perm I, (schedPMF T).toProbDist sel *
        ∑ R : ResamplingTable V α T,
          if E (runMTTable scope bad T sel R).1 then (tablePMF ν T).toProbDist R else 0 := by
  have henn : (∑ x ∈ Finset.univ.filter E, mtDist ν scope bad T x) =
      ∑ sel : Fin T → Equiv.Perm I, schedPMF T sel *
        ∑ R : ResamplingTable V α T,
          if E (runMTTable scope bad T sel R).1 then tablePMF ν T R else 0 := by
    have hlaw : mtDist ν scope bad T = (runLaw ν scope bad (prodPMF ν) T).map Prod.fst := by
      rw [runLaw_map_fst, mtFrom_prodPMF]
    calc ∑ x ∈ Finset.univ.filter E, mtDist ν scope bad T x
        = ∑' x : ∀ v : V, α v,
            ((runLaw ν scope bad (prodPMF ν) T).map Prod.fst) x *
              (if E x then (1 : ℝ≥0∞) else 0) := by
          rw [hlaw, Finset.sum_filter, tsum_fintype]
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = ∑' q : (∀ v : V, α v) × List I,
            runLaw ν scope bad (prodPMF ν) T q * (if E q.1 then (1 : ℝ≥0∞) else 0) :=
          tsum_map_mul _ _ _
      _ = _ := by
          rw [runLaw, liftTable_prodPMF, tsum_bind_mul, tsum_fintype]
          refine Finset.sum_congr rfl fun sel _ ↦ ?_
          rw [tsum_map_mul, tsum_fintype]
          congr 1; exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_sum (fun x _ ↦ (mtDist ν scope bad T).apply_ne_top x),
    ENNReal.toReal_sum fun sel _ ↦ ENNReal.mul_ne_top ((schedPMF T).apply_ne_top sel)
      (ENNReal.sum_ne_top.mpr fun R _ ↦ by
        split_ifs
        · exact (tablePMF ν T).apply_ne_top R
        · exact ENNReal.zero_ne_top)] at hreal
  rw [hreal]
  refine Finset.sum_congr rfl fun sel _ ↦ ?_
  rw [ENNReal.toReal_mul, (schedPMF T).toProbDist_apply sel]
  congr 1
  rw [ENNReal.toReal_sum fun R _ ↦ by
    split_ifs
    · exact (tablePMF ν T).apply_ne_top R
    · exact ENNReal.zero_ne_top]
  exact Finset.sum_congr rfl fun R _ ↦ by
    split_ifs
    · exact ((tablePMF ν T).toProbDist_apply R).symm
    · simp

end TableCoupling

end ProbabilityTheory.MoserTardos
