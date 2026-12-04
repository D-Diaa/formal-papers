module

public import PaperLib.Statistics.MultipleTesting.EValue
public import PaperLib.Statistics.Resampling.AsymptoticRankTest

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FinCases

/-!
# Westfall--Young Step-Down Max-T Multiple Testing and Asymptotic FWER Control

Reusable multiple testing theory for single-step and Westfall--Young step-down max-T procedures
on test-statistic matrices $M \in \mathbb{R}^{w \times \iota}$ (row $0$ observed, rows
$1, \dots, w - 1$ reference replicates): row-wise subset maxima & cutoffs
(`PaperLib.Statistics.rowAbsMax`, `PaperLib.Statistics.subsetMaxCutoff`), single-step & step-down
rejection sets (`PaperLib.Statistics.maxTSingleStepSet`, `PaperLib.Statistics.maxTStepDownSet`)
with stabilization and measurability, Westfall--Young closure and finite-sample exchangeable FWER
bounds, and asymptotic `limsup` FWER bounds (general and Gaussian product limits). All proofs
use standard Lean axioms.

## Main definitions

- `PaperLib.Statistics.rowAbsMax`, `PaperLib.Statistics.subsetMaxCutoff`: row-wise subset
  maxima $\max_{l \in S} |M_{j, l}|$ and order-statistic cutoffs via `TauCeti.orderStatistic`.
- `PaperLib.Statistics.maxTSingleStepSet`: single-step max-T rejection set.
- `PaperLib.Statistics.maxTStepRemain`, `PaperLib.Statistics.maxTRemainAt`,
  `PaperLib.Statistics.maxTStepDownRemain`, `PaperLib.Statistics.maxTStepDownSet`: Westfall--Young
  step-down survival operator, iterative chain, stabilized survivors, and rejection set.

## Main results

- `PaperLib.Statistics.maxTStepRemain_maxTStepDownRemain`,
  `PaperLib.Statistics.maxTSingleStepSet_subset_maxTStepDownSet`: step-down stabilization by step
  `Fintype.card ι` and domination over single-step max-T.
- `PaperLib.Statistics.measurable_maxTSingleStepSet`,
  `PaperLib.Statistics.measurable_maxTStepRemain`, `PaperLib.Statistics.measurable_maxTRemainAt`,
  `PaperLib.Statistics.measurable_maxTStepDownSet`: Borel measurability of max-T sets.
- `PaperLib.Statistics.subsetMaxCutoff_lt_rowAbsMax_of_maxTStepDownSet_inter_nonempty`:
  Westfall--Young closure inequality on any subset $N \subseteq \iota$.
- `PaperLib.Statistics.fwer_maxTStepDownSet_le_of_exchangeable`,
  `PaperLib.Statistics.fwer_maxTSingleStepSet_le_of_exchangeable`: finite-sample FWER bounds
  under row exchangeability on the true nulls.
- `PaperLib.Statistics.limsup_fwer_maxTStepDownSet_le`,
  `PaperLib.Statistics.limsup_fwer_maxTStepDownSet_le_gaussian_pi`: asymptotic `limsup` FWER
  control under tie-free exchangeable limits and centered Gaussian product limits.

## References

- P. H. Westfall and S. S. Young (1993), *Resampling-Based Multiple Testing: Examples and Methods
  for p-Value Adjustment*, Wiley, ISBN `0-471-55761-7`.
- J. P. Romano and M. Wolf (2005), *Exact and Approximate Stepdown Methods for Multiple Hypothesis
  Testing*, J. Amer. Statist. Assoc. 100(469), 94--108, doi:`10.1198/016214504000000539`.
- E. L. Lehmann and J. P. Romano (2005), *Testing Statistical Hypotheses*, 3rd ed., Springer,
  doi:`10.1007/0-387-27605-x`.
- A. W. van der Vaart (1998), *Asymptotic Statistics*, Cambridge University Press,
  doi:`10.1017/cbo9780511802256`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Statistics
open scoped ENNReal Finset Topology

namespace PaperLib.Statistics

/-! ### Row-wise subset maxima and order-statistic cutoffs -/

section RowAbsMaxAndCutoff
variable {w : ℕ} {ι : Type*}

/-- Row-wise subset maximum $\max_{l \in S} |M_{j, l}|$, defaulting to $0$ on $S = \varnothing$. -/
noncomputable def rowAbsMax (M : Fin w → ι → ℝ) (S : Finset ι) (j : Fin w) : ℝ :=
  @dite ℝ S.Nonempty (Classical.propDecidable _) (fun h ↦ S.sup' h fun l ↦ |M j l|) (fun _ ↦ 0)

/-- Definitional equation for `PaperLib.Statistics.rowAbsMax`. -/
theorem rowAbsMax_def (M : Fin w → ι → ℝ) (S : Finset ι) (j : Fin w) :
    rowAbsMax M S j = @dite ℝ S.Nonempty (Classical.propDecidable _)
      (fun h ↦ S.sup' h fun l ↦ |M j l|) (fun _ ↦ 0) := by dsimp [rowAbsMax]

/-- On `∅`, `PaperLib.Statistics.rowAbsMax` vanishes identically. -/
@[simp] theorem rowAbsMax_empty (M : Fin w → ι → ℝ) (j : Fin w) :
    rowAbsMax M ∅ j = 0 := by rw [rowAbsMax_def]; simp

/-- On nonempty `S`, `PaperLib.Statistics.rowAbsMax M S j` equals `S.sup' hS fun l ↦ |M j l|`. -/
theorem rowAbsMax_eq_sup' (M : Fin w → ι → ℝ) {S : Finset ι} (hS : S.Nonempty) (j : Fin w) :
    rowAbsMax M S j = S.sup' hS fun l ↦ |M j l| := by classical simp [rowAbsMax_def, hS]

/-- `PaperLib.Statistics.rowAbsMax` is always nonnegative. -/
theorem rowAbsMax_nonneg (M : Fin w → ι → ℝ) (S : Finset ι) (j : Fin w) :
    0 ≤ rowAbsMax M S j := by
  by_cases hS : S.Nonempty
  · obtain ⟨l, hl⟩ := hS; rw [rowAbsMax_eq_sup' M ⟨l, hl⟩ j]
    exact (abs_nonneg (M j l)).trans (Finset.le_sup' (fun l ↦ |M j l|) hl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, rowAbsMax_empty]

/-- For every `l ∈ S`, `|M j l| ≤ rowAbsMax M S j`. -/
theorem le_rowAbsMax_of_mem (M : Fin w → ι → ℝ) {S : Finset ι} {l : ι} (hl : l ∈ S) (j : Fin w) :
    |M j l| ≤ rowAbsMax M S j := by
  rw [rowAbsMax_eq_sup' M ⟨l, hl⟩ j]; exact Finset.le_sup' (fun i ↦ |M j i|) hl

/-- `PaperLib.Statistics.rowAbsMax` is monotone under `S₁ ⊆ S₂` (including `S₁ = ∅`). -/
@[gcongr] theorem rowAbsMax_mono (M : Fin w → ι → ℝ) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂)
    (j : Fin w) : rowAbsMax M S₁ j ≤ rowAbsMax M S₂ j := by
  by_cases h₁ : S₁.Nonempty
  · rw [rowAbsMax_eq_sup' M h₁ j, rowAbsMax_eq_sup' M (h₁.mono hS) j]
    exact Finset.sup'_mono (fun l ↦ |M j l|) hS h₁
  · rw [Finset.not_nonempty_iff_eq_empty.mp h₁, rowAbsMax_empty]; exact rowAbsMax_nonneg M S₂ j

/-- For fixed `S : Finset ι`, `fun M ↦ rowAbsMax M S` is continuous on `Fin w → ι → ℝ`. -/
@[fun_prop] theorem continuous_rowAbsMax (S : Finset ι) :
    Continuous (fun M : Fin w → ι → ℝ ↦ rowAbsMax M S) := by
  refine continuous_pi fun j ↦ ?_; by_cases hS : S.Nonempty
  · simp_rw [rowAbsMax_eq_sup' _ hS j]; exact Continuous.finset_sup'_apply hS fun l _ ↦
      continuous_abs.comp ((continuous_apply l).comp (continuous_apply j))
  · simp_rw [Finset.not_nonempty_iff_eq_empty.mp hS, rowAbsMax_empty]; exact continuous_const

/-- `PaperLib.Statistics.rowAbsMax` commutes with reindexing the rows of `M`. -/
theorem rowAbsMax_perm_rows (M : Fin w → ι → ℝ) (S : Finset ι) (σ : Fin w → Fin w) :
    rowAbsMax (fun j ↦ M (σ j)) S = rowAbsMax M S ∘ σ := by
  ext j; by_cases hS : S.Nonempty
  · simp [rowAbsMax_eq_sup' _ hS]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private lemma rowAbsMax_restrict_univ (M : Fin w → ι → ℝ) (N : Finset ι) :
    rowAbsMax (fun j (a : N) ↦ M j a.1) Finset.univ = rowAbsMax M N := by
  ext j; by_cases hN : N.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hN
    rw [rowAbsMax_eq_sup' _ ⟨⟨a₀, ha₀⟩, Finset.mem_univ _⟩ j, rowAbsMax_eq_sup' _ ⟨a₀, ha₀⟩ j]
    exact le_antisymm (Finset.sup'_le _ _ fun a _ ↦ Finset.le_sup' (fun l ↦ |M j l|) a.2)
      (Finset.sup'_le _ _ fun l hl ↦
        Finset.le_sup' (fun a : N ↦ |M j a.1|) (Finset.mem_univ ⟨l, hl⟩))
  · have : IsEmpty N := ⟨fun a ↦ hN ⟨a.1, a.2⟩⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hN]

/-- The subset max-T cutoff `TauCeti.orderStatistic k (rowAbsMax M S)`. -/
noncomputable def subsetMaxCutoff (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι) : ℝ :=
  TauCeti.orderStatistic k (rowAbsMax M S)

/-- Definitional equation for `PaperLib.Statistics.subsetMaxCutoff`. -/
theorem subsetMaxCutoff_def (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι) :
    subsetMaxCutoff M k S = TauCeti.orderStatistic k (rowAbsMax M S) := by dsimp [subsetMaxCutoff]

/-- On `∅`, `PaperLib.Statistics.subsetMaxCutoff` vanishes. -/
@[simp] theorem subsetMaxCutoff_empty (M : Fin w → ι → ℝ) (k : Fin w) :
    subsetMaxCutoff M k ∅ = 0 := by rw [subsetMaxCutoff_def, TauCeti.orderStatistic_def]; simp

/-- `PaperLib.Statistics.subsetMaxCutoff` is always nonnegative. -/
theorem subsetMaxCutoff_nonneg (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι) :
    0 ≤ subsetMaxCutoff M k S := by
  rw [subsetMaxCutoff_def, TauCeti.orderStatistic_def]; exact rowAbsMax_nonneg M S _

/-- `PaperLib.Statistics.subsetMaxCutoff` is monotone in `S : Finset ι`. -/
@[gcongr] theorem subsetMaxCutoff_mono (M : Fin w → ι → ℝ) (k : Fin w) {S₁ S₂ : Finset ι}
    (hS : S₁ ⊆ S₂) : subsetMaxCutoff M k S₁ ≤ subsetMaxCutoff M k S₂ := by
  rw [subsetMaxCutoff_def, subsetMaxCutoff_def, TauCeti.orderStatistic_le_iff]
  refine lt_of_lt_of_le ((TauCeti.orderStatistic_le_iff k (rowAbsMax M S₂) _).mp le_rfl)
    (Finset.card_le_card fun j hj ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (rowAbsMax_mono M hS j).trans hj

/-- For fixed `k` and `S`, `fun M ↦ subsetMaxCutoff M k S` is continuous on `Fin w → ι → ℝ`. -/
@[fun_prop] theorem continuous_subsetMaxCutoff (k : Fin w) (S : Finset ι) :
    Continuous (fun M : Fin w → ι → ℝ ↦ subsetMaxCutoff M k S) := by
  simp_rw [subsetMaxCutoff_def]
  exact (ProbabilityTheory.continuous_orderStatistic k).comp (continuous_rowAbsMax S)

/-- `PaperLib.Statistics.subsetMaxCutoff` is invariant under row permutations
`σ : Equiv.Perm (Fin w)`. -/
theorem subsetMaxCutoff_perm_rows (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι)
    (σ : Equiv.Perm (Fin w)) : subsetMaxCutoff (fun j ↦ M (σ j)) k S = subsetMaxCutoff M k S := by
  rw [subsetMaxCutoff_def, subsetMaxCutoff_def, rowAbsMax_perm_rows,
    TauCeti.orderStatistic_comp_perm]

end RowAbsMaxAndCutoff

/-! ### Single-step and Westfall--Young step-down max-T procedures -/

section MaxTStepDownProcedures
variable {w : ℕ} [NeZero w] {ι : Type*}

/-- Single-step max-T rejection set `{l : ι | subsetMaxCutoff M k Finset.univ < |M 0 l|}`. -/
noncomputable def maxTSingleStepSet [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) : Finset ι :=
  @Finset.filter ι (fun l ↦ subsetMaxCutoff M k Finset.univ < |M 0 l|)
    (Classical.decPred _) Finset.univ

/-- Definitional equation for `PaperLib.Statistics.maxTSingleStepSet`. -/
theorem maxTSingleStepSet_def [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTSingleStepSet M k = @Finset.filter ι (fun l ↦ subsetMaxCutoff M k Finset.univ < |M 0 l|)
      (Classical.decPred _) Finset.univ := by dsimp [maxTSingleStepSet]

/-- Membership characterization for `PaperLib.Statistics.maxTSingleStepSet`. -/
@[simp, grind =] theorem mem_maxTSingleStepSet_iff [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w)
    (l : ι) : l ∈ maxTSingleStepSet M k ↔ subsetMaxCutoff M k Finset.univ < |M 0 l| := by
  rw [maxTSingleStepSet_def, Finset.mem_filter]; simp

/-- One step-down survival operator retaining `{l ∈ S | |M 0 l| ≤ subsetMaxCutoff M k S}`. -/
noncomputable def maxTStepRemain (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι) : Finset ι :=
  @Finset.filter ι (fun l ↦ |M 0 l| ≤ subsetMaxCutoff M k S) (Classical.decPred _) S

/-- Definitional equation for `PaperLib.Statistics.maxTStepRemain`. -/
theorem maxTStepRemain_def (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι) :
    maxTStepRemain M k S = @Finset.filter ι (fun l ↦ |M 0 l| ≤ subsetMaxCutoff M k S)
      (Classical.decPred _) S := by dsimp [maxTStepRemain]

/-- Membership characterization for `PaperLib.Statistics.maxTStepRemain`. -/
@[simp, grind =] theorem mem_maxTStepRemain_iff (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι)
    (l : ι) : l ∈ maxTStepRemain M k S ↔ l ∈ S ∧ |M 0 l| ≤ subsetMaxCutoff M k S := by
  rw [maxTStepRemain_def, Finset.mem_filter]

/-- `PaperLib.Statistics.maxTStepRemain M k S` is a subset of `S`. -/
theorem maxTStepRemain_subset (M : Fin w → ι → ℝ) (k : Fin w) (S : Finset ι) :
    maxTStepRemain M k S ⊆ S := fun _ hl ↦ (mem_maxTStepRemain_iff M k S _).mp hl |>.1

/-- On `∅`, `PaperLib.Statistics.maxTStepRemain` returns `∅`. -/
@[simp] theorem maxTStepRemain_empty (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTStepRemain M k ∅ = ∅ := Finset.subset_empty.mp (maxTStepRemain_subset M k ∅)

/-- Remaining unrejected hypotheses after `t` Westfall--Young max-T elimination rounds. -/
noncomputable def maxTRemainAt [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) : ℕ → Finset ι
  | 0 => Finset.univ
  | t + 1 => maxTStepRemain M k (maxTRemainAt M k t)

/-- Definitional recursion for `PaperLib.Statistics.maxTRemainAt`. -/
theorem maxTRemainAt_def [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) (t : ℕ) :
    maxTRemainAt M k t = Nat.rec Finset.univ (fun _ S ↦ maxTStepRemain M k S) t := by
  induction t with | zero => dsimp [maxTRemainAt] | succ t ih => exact congrArg _ ih

/-- Initial stage `t = 0` of `PaperLib.Statistics.maxTRemainAt` equals `Finset.univ`. -/
@[simp] theorem maxTRemainAt_zero [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTRemainAt M k 0 = Finset.univ := by dsimp [maxTRemainAt]

/-- Step recurrence for `PaperLib.Statistics.maxTRemainAt`. -/
@[simp] theorem maxTRemainAt_succ [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) (t : ℕ) :
    maxTRemainAt M k (t + 1) = maxTStepRemain M k (maxTRemainAt M k t) := by
  rw [maxTRemainAt_def, maxTRemainAt_def]

/-- First step of `PaperLib.Statistics.maxTRemainAt` equals `maxTStepRemain M k Finset.univ`. -/
theorem maxTRemainAt_one [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTRemainAt M k 1 = maxTStepRemain M k Finset.univ := by
  rw [maxTRemainAt_succ, maxTRemainAt_zero]

/-- `PaperLib.Statistics.maxTRemainAt M k` is antitone in `t : ℕ`. -/
theorem maxTRemainAt_antitone [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    Antitone (maxTRemainAt M k) := antitone_nat_of_succ_le fun t ↦ by
  rw [maxTRemainAt_succ]; exact maxTStepRemain_subset M k (maxTRemainAt M k t)

/-- Final unrejected hypotheses in Westfall--Young step-down max-T at step `Fintype.card ι`. -/
noncomputable def maxTStepDownRemain [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) : Finset ι :=
  maxTRemainAt M k (Fintype.card ι)

/-- Definitional equation for `PaperLib.Statistics.maxTStepDownRemain`. -/
theorem maxTStepDownRemain_def [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTStepDownRemain M k = maxTRemainAt M k (Fintype.card ι) := by dsimp [maxTStepDownRemain]

private lemma maxTRemainAt_add_eq_of_succ_eq [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) {t : ℕ}
    (ht : maxTRemainAt M k (t + 1) = maxTRemainAt M k t) (s : ℕ) :
    maxTRemainAt M k (t + s) = maxTRemainAt M k t := by
  induction s with
  | zero => rfl | succ s ih => rw [← Nat.add_assoc, maxTRemainAt_succ, ih, ← maxTRemainAt_succ, ht]

/-- The Westfall--Young step-down elimination loop stabilizes by step `Fintype.card ι`. -/
theorem maxTStepRemain_maxTStepDownRemain [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTStepRemain M k (maxTStepDownRemain M k) = maxTStepDownRemain M k := by
  by_contra hne; rw [maxTStepDownRemain_def, ← maxTRemainAt_succ] at hne
  have hstep : ∀ t ≤ Fintype.card ι, maxTRemainAt M k (t + 1) ≠ maxTRemainAt M k t := fun t ht heq ↦
    hne (by
      have h1 := maxTRemainAt_add_eq_of_succ_eq M k heq (Fintype.card ι - t)
      have h2 := maxTRemainAt_add_eq_of_succ_eq M k heq (Fintype.card ι + 1 - t)
      rw [Nat.add_sub_of_le ht] at h1; rw [Nat.add_sub_of_le (Nat.le_succ_of_le ht)] at h2
      exact h2.trans h1.symm)
  have hcard : ∀ t ≤ Fintype.card ι + 1, #(maxTRemainAt M k t) + t ≤ Fintype.card ι := by
    intro t ht; induction t with
    | zero => simp
    | succ t ih =>
      have ht_le : t ≤ Fintype.card ι := Nat.le_of_succ_le_succ ht
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨maxTRemainAt_antitone M k (by omega), hstep t ht_le⟩)
      have ih' := ih (Nat.le_succ_of_le ht_le); omega
  have hcontra := hcard (Fintype.card ι + 1) le_rfl; omega

/-- The Westfall--Young step-down max-T rejection set `Finset.univ \ maxTStepDownRemain M k`. -/
noncomputable def maxTStepDownSet [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) : Finset ι := by
  classical exact Finset.univ \ maxTStepDownRemain M k

/-- Definitional equation for `PaperLib.Statistics.maxTStepDownSet`. -/
theorem maxTStepDownSet_def [Fintype ι] [DecidableEq ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTStepDownSet M k = Finset.univ \ maxTStepDownRemain M k := by unfold maxTStepDownSet; congr!

/-- Membership characterization for `PaperLib.Statistics.maxTStepDownSet`. -/
@[simp, grind =] theorem mem_maxTStepDownSet_iff [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w)
    (l : ι) : l ∈ maxTStepDownSet M k ↔ l ∉ maxTStepDownRemain M k := by
  classical rw [maxTStepDownSet_def]; simp

/-- Single-step max-T rejections are always contained in step-down max-T rejections. -/
theorem maxTSingleStepSet_subset_maxTStepDownSet [Fintype ι] (M : Fin w → ι → ℝ) (k : Fin w) :
    maxTSingleStepSet M k ⊆ maxTStepDownSet M k := by
  intro l hl; rw [mem_maxTSingleStepSet_iff] at hl
  rw [mem_maxTStepDownSet_iff, maxTStepDownRemain_def]; intro hmem
  have hmem1 := maxTRemainAt_antitone M k (Fintype.card_pos_iff.mpr ⟨l⟩) hmem
  rw [maxTRemainAt_one, mem_maxTStepRemain_iff] at hmem1; exact (not_le_of_gt hl) hmem1.2

private lemma continuous_entry (l : ι) : Continuous (fun M : Fin w → ι → ℝ ↦ |M 0 l|) :=
  continuous_abs.comp ((continuous_apply (ι := ι) l).comp (continuous_apply (ι := Fin w) 0))

/-- Measurability of `fun M ↦ maxTSingleStepSet M k` into `Finset ι`. -/
@[fun_prop]
theorem measurable_maxTSingleStepSet [Fintype ι] (k : Fin w) :
    Measurable (fun M : Fin w → ι → ℝ ↦ maxTSingleStepSet M k) := by
  rw [measurable_finset_iff]; intro l; refine measurableSet_setOfPred.mp ?_
  rw [show {M : Fin w → ι → ℝ | l ∈ maxTSingleStepSet M k} =
      {M | subsetMaxCutoff M k Finset.univ < |M 0 l|} by ext M; simp]
  exact measurableSet_lt (continuous_subsetMaxCutoff k Finset.univ).measurable
    (continuous_entry (w := w) l).measurable

/-- Measurability of `fun M ↦ maxTStepRemain M k S` for fixed `S : Finset ι`. -/
@[fun_prop]
theorem measurable_maxTStepRemain [Countable ι] (k : Fin w) (S : Finset ι) :
    Measurable (fun M : Fin w → ι → ℝ ↦ maxTStepRemain M k S) := by
  rw [measurable_finset_iff]; intro l; refine measurableSet_setOfPred.mp ?_
  rw [show {M : Fin w → ι → ℝ | l ∈ maxTStepRemain M k S} =
      {M | l ∈ S ∧ |M 0 l| ≤ subsetMaxCutoff M k S} by ext M; simp]
  by_cases hl : l ∈ S
  · simp only [hl, true_and]; exact measurableSet_le
      (continuous_entry (w := w) l).measurable (continuous_subsetMaxCutoff k S).measurable
  · simp [hl]

/-- Measurability of `fun M ↦ maxTRemainAt M k t` into `Finset ι` for every step `t : ℕ`. -/
@[fun_prop]
theorem measurable_maxTRemainAt [Fintype ι] (k : Fin w) (t : ℕ) :
    Measurable (fun M : Fin w → ι → ℝ ↦ maxTRemainAt M k t) := by
  induction t with
  | zero => simp only [maxTRemainAt_zero]; exact measurable_const
  | succ t ih =>
    rw [measurable_finset_iff]; intro l; refine measurableSet_setOfPred.mp ?_
    rw [show {M : Fin w → ι → ℝ | l ∈ maxTRemainAt M k (t + 1)} = ⋃ S : Finset ι,
        ({M : Fin w → ι → ℝ | maxTRemainAt M k t = S} ∩ {M | l ∈ maxTStepRemain M k S}) by
      ext M; simp only [maxTRemainAt_succ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨maxTRemainAt M k t, rfl, h⟩, fun ⟨_, hS, h⟩ ↦ hS ▸ h⟩]
    exact MeasurableSet.iUnion fun S ↦ MeasurableSet.inter (ih (measurableSet_singleton S))
      (measurableSet_setOfPred.mpr ((measurable_finset_iff.mp (measurable_maxTStepRemain k S)) l))

/-- Measurability of `fun M ↦ maxTStepDownSet M k` into `Finset ι`. -/
@[fun_prop]
theorem measurable_maxTStepDownSet [Fintype ι] (k : Fin w) :
    Measurable (fun M : Fin w → ι → ℝ ↦ maxTStepDownSet M k) := by
  classical
  rw [show (fun M : Fin w → ι → ℝ ↦ maxTStepDownSet M k) = (fun S : Finset ι ↦ Finset.univ \ S) ∘
      fun M ↦ maxTRemainAt M k (Fintype.card ι) by ext M l; simp [maxTStepDownRemain_def]]
  exact Measurable.of_discrete.comp (measurable_maxTRemainAt k (Fintype.card ι))

end MaxTStepDownProcedures

/-! ### Westfall--Young closure and finite-sample exchangeable FWER control -/

section WestfallYoungClosureAndExchangeableFWER

private lemma rowAbsMax_aemeasurable_of_restrict {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ} {M : Ω → Fin w → ι → ℝ} {N : Finset ι}
    (hM : AEMeasurable (fun ω j (a : N) ↦ M ω j a.1) P) :
    AEMeasurable (fun ω ↦ rowAbsMax (M ω) N) P := by
  rw [show (fun ω ↦ rowAbsMax (M ω) N) =
      (fun z : Fin w → N → ℝ ↦ rowAbsMax z Finset.univ) ∘ (fun ω j (a : N) ↦ M ω j a.1) by
    ext ω j; exact (congrFun (rowAbsMax_restrict_univ (M ω) N) j).symm]
  exact (continuous_rowAbsMax (w := w) (Finset.univ : Finset N)).measurable.comp_aemeasurable hM

private lemma rowAbsMax_univ_exchangeable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {w : ℕ} {Z : Ω → Fin w → ι → ℝ} (hZ : AEMeasurable Z P)
    (hexch : ∀ σ : Equiv.Perm (Fin w), P.map (fun ω j a ↦ Z ω (σ j) a) = P.map Z)
    (σ : Equiv.Perm (Fin w)) :
    P.map (fun ω ↦ rowAbsMax (Z ω) Finset.univ ∘ σ) =
      P.map (fun ω ↦ rowAbsMax (Z ω) Finset.univ) := by
  let g : (Fin w → ι → ℝ) → (Fin w → ℝ) := fun z ↦ rowAbsMax z Finset.univ
  have hg_meas : Measurable g := (continuous_rowAbsMax (w := w) (Finset.univ : Finset ι)).measurable
  have hperm_ae : AEMeasurable (fun ω j a ↦ Z ω (σ j) a) P :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)).comp_aemeasurable hZ
  rw [show (fun ω ↦ rowAbsMax (Z ω) Finset.univ ∘ σ) = g ∘ (fun ω j a ↦ Z ω (σ j) a) by
      ext ω j; change rowAbsMax (Z ω) Finset.univ (σ j) =
        rowAbsMax (fun j' a ↦ Z ω (σ j') a) Finset.univ j
      rw [← Function.comp_apply (f := rowAbsMax _ Finset.univ) (g := σ), ← rowAbsMax_perm_rows],
    show (fun ω ↦ rowAbsMax (Z ω) Finset.univ) = g ∘ Z from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hperm_ae,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hZ, hexch σ]

private lemma rowAbsMax_exchangeable_of_restrict {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ} {M : Ω → Fin w → ι → ℝ} {N : Finset ι}
    (hM : AEMeasurable (fun ω j (a : N) ↦ M ω j a.1) P) (hexch : ∀ σ : Equiv.Perm (Fin w),
      P.map (fun ω j (a : N) ↦ M ω (σ j) a.1) = P.map (fun ω j (a : N) ↦ M ω j a.1))
    (σ : Equiv.Perm (Fin w)) :
    P.map (fun ω ↦ rowAbsMax (M ω) N ∘ σ) = P.map (fun ω ↦ rowAbsMax (M ω) N) := by
  rw [show (fun ω ↦ rowAbsMax (M ω) N ∘ σ) =
        (fun ω ↦ rowAbsMax (fun j (a : N) ↦ M ω j a.1) Finset.univ ∘ σ) by
      ext ω j; exact congrFun (rowAbsMax_restrict_univ (M ω) N).symm (σ j),
    show (fun ω ↦ rowAbsMax (M ω) N) =
        (fun ω ↦ rowAbsMax (fun j (a : N) ↦ M ω j a.1) Finset.univ) by
      ext ω j; exact (congrFun (rowAbsMax_restrict_univ (M ω) N) j).symm]
  exact rowAbsMax_univ_exchangeable hM hexch σ

variable {w : ℕ} [NeZero w] {ι : Type*} [Fintype ι]

/-- Key Westfall--Young closure lemma: `(maxTStepDownSet M k ∩ N).Nonempty` implies
`subsetMaxCutoff M k N < rowAbsMax M N 0`. -/
theorem subsetMaxCutoff_lt_rowAbsMax_of_maxTStepDownSet_inter_nonempty [DecidableEq ι]
    (M : Fin w → ι → ℝ) (k : Fin w) {N : Finset ι} (hne : (maxTStepDownSet M k ∩ N).Nonempty) :
    subsetMaxCutoff M k N < rowAbsMax M N 0 := by
  obtain ⟨l₁, hl₁⟩ := hne
  rw [Finset.mem_inter, mem_maxTStepDownSet_iff, maxTStepDownRemain_def] at hl₁
  have hex : ∃ m : ℕ, ¬ N ⊆ maxTRemainAt M k m := ⟨Fintype.card ι, fun hsub ↦ hl₁.1 (hsub hl₁.2)⟩
  let m := Nat.find hex
  have hm_not : ¬ N ⊆ maxTRemainAt M k m := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦
    hm_not (by rw [hm0, maxTRemainAt_zero]; exact Finset.subset_univ N)
  obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, (Nat.sub_add_cancel hm_pos).symm⟩
  have ht_sub : N ⊆ maxTRemainAt M k t := by by_contra hnot; exact Nat.find_min hex (by omega) hnot
  obtain ⟨l₀, hl₀N, hl₀not⟩ := Finset.not_subset.mp (ht ▸ hm_not)
  rw [maxTRemainAt_succ, mem_maxTStepRemain_iff, not_and_or, not_le] at hl₀not
  have hcut_lt := hl₀not.resolve_left fun hnot ↦ hnot (ht_sub hl₀N)
  exact (subsetMaxCutoff_mono M k ht_sub).trans_lt (hcut_lt.trans_le (le_rowAbsMax_of_mem M hl₀N 0))

/-- Single-step Westfall--Young closure: `(maxTSingleStepSet M k ∩ N).Nonempty` forces
`subsetMaxCutoff M k N < rowAbsMax M N 0`. -/
theorem subsetMaxCutoff_lt_rowAbsMax_of_maxTSingleStepSet_inter_nonempty [DecidableEq ι]
    (M : Fin w → ι → ℝ) (k : Fin w) {N : Finset ι} (hne : (maxTSingleStepSet M k ∩ N).Nonempty) :
    subsetMaxCutoff M k N < rowAbsMax M N 0 :=
  subsetMaxCutoff_lt_rowAbsMax_of_maxTStepDownSet_inter_nonempty M k
    (hne.mono (by gcongr; exact maxTSingleStepSet_subset_maxTStepDownSet M k))

/-- Finite-sample false-discovery bound on `N` for step-down max-T under row exchangeability. -/
theorem measureReal_maxTStepDownSet_inter_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] (M : Ω → Fin w → ι → ℝ)
    (N : Finset ι) (hM : AEMeasurable M P) (hexch : ∀ σ : Equiv.Perm (Fin w),
      P.map (fun ω j (a : N) ↦ M ω (σ j) a.1) = P.map (fun ω j (a : N) ↦ M ω j a.1))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    P.real {ω | (maxTStepDownSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧
      P.real {ω | (maxTStepDownSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} ≤ α := by
  have hM_N : AEMeasurable (fun ω j (a : N) ↦ M ω j a.1) P :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun a : N ↦
      (measurable_pi_apply a.1).comp (measurable_pi_apply j)).comp_aemeasurable hM
  have hrank := ProbabilityTheory.measureReal_rankTestCutoff_lt_le_of_exchangeable
    (rowAbsMax_aemeasurable_of_restrict hM_N) (rowAbsMax_exchangeable_of_restrict hM_N hexch)
    hα0 hα1
  have hmono : P.real {ω | (maxTStepDownSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} ≤
      P.real {ω | TauCeti.orderStatistic (rankTestCutoff w α) (rowAbsMax (M ω) N) <
        rowAbsMax (M ω) N 0} := measureReal_mono fun ω hω ↦ by
    simpa [subsetMaxCutoff_def] using
      subsetMaxCutoff_lt_rowAbsMax_of_maxTStepDownSet_inter_nonempty (M ω) _ hω
  exact ⟨hmono.trans hrank.1, hmono.trans hrank.2⟩

/-- Finite-sample false-discovery bound on `N` for single-step max-T under row exchangeability. -/
theorem measureReal_maxTSingleStepSet_inter_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] (M : Ω → Fin w → ι → ℝ)
    (N : Finset ι) (hM : AEMeasurable M P) (hexch : ∀ σ : Equiv.Perm (Fin w),
      P.map (fun ω j (a : N) ↦ M ω (σ j) a.1) = P.map (fun ω j (a : N) ↦ M ω j a.1))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    P.real {ω | (maxTSingleStepSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧
      P.real {ω | (maxTSingleStepSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} ≤ α := by
  have hstep := measureReal_maxTStepDownSet_inter_le_of_exchangeable M N hM hexch hα0 hα1
  have hmono : P.real {ω | (maxTSingleStepSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} ≤
      P.real {ω | (maxTStepDownSet (M ω) (rankTestCutoff w α) ∩ N).Nonempty} := measureReal_mono
    fun ω hω ↦ hω.mono (by gcongr; exact maxTSingleStepSet_subset_maxTStepDownSet _ _)
  exact ⟨hmono.trans hstep.1, hmono.trans hstep.2⟩

/-- Finite-sample `Statistics.fwer` bound for step-down max-T under row exchangeability. -/
theorem fwer_maxTStepDownSet_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) {P : Measure Ω} [IsProbabilityMeasure P] (M : Ω → Fin w → ι → ℝ)
    (hM : AEMeasurable M P) (hexch : ∀ σ : Equiv.Perm (Fin w),
      P.map (fun ω j (a : trueNulls H P) ↦ M ω (σ j) a.1) =
        P.map (fun ω j (a : trueNulls H P) ↦ M ω j a.1)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    fwer H P (fun ω ↦ maxTStepDownSet (M ω) (rankTestCutoff w α)) ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧
      fwer H P (fun ω ↦ maxTStepDownSet (M ω) (rankTestCutoff w α)) ≤ α := by
  classical
  simpa [fwer_def] using
    measureReal_maxTStepDownSet_inter_le_of_exchangeable M (trueNulls H P) hM hexch hα0 hα1

/-- Finite-sample `Statistics.fwer` bound for single-step max-T under row exchangeability. -/
theorem fwer_maxTSingleStepSet_le_of_exchangeable {Ω : Type*} [MeasurableSpace Ω]
    (H : ι → Set (Measure Ω)) {P : Measure Ω} [IsProbabilityMeasure P] (M : Ω → Fin w → ι → ℝ)
    (hM : AEMeasurable M P) (hexch : ∀ σ : Equiv.Perm (Fin w),
      P.map (fun ω j (a : trueNulls H P) ↦ M ω (σ j) a.1) =
        P.map (fun ω j (a : trueNulls H P) ↦ M ω j a.1)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    fwer H P (fun ω ↦ maxTSingleStepSet (M ω) (rankTestCutoff w α)) ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧
      fwer H P (fun ω ↦ maxTSingleStepSet (M ω) (rankTestCutoff w α)) ≤ α := by
  classical
  simpa [fwer_def] using
    measureReal_maxTSingleStepSet_inter_le_of_exchangeable M (trueNulls H P) hM hexch hα0 hα1

end WestfallYoungClosureAndExchangeableFWER

/-! ### Asymptotic FWER control under weak convergence -/

section AsymptoticFWER

private lemma gaussian_pi_row_exchangeable_and_tie_free
    {N : Type*} [Fintype N] [DecidableEq N] {w : ℕ} [NeZero w] (S : Matrix N N ℝ)
    (hS : S.PosSemidef) (hpos : ∃ a : N, 0 < S a a) :
    let P' : Measure (Fin w → EuclideanSpace ℝ N) :=
      Measure.pi fun _ : Fin w ↦ multivariateGaussian 0 S
    let Z_N : (Fin w → EuclideanSpace ℝ N) → Fin w → N → ℝ := fun z j a ↦ z j a
    (∀ σ : Equiv.Perm (Fin w), P'.map (fun z j a ↦ Z_N z (σ j) a) = P'.map Z_N) ∧
      (∀ j : Fin w, j ≠ 0 →
        P' {z | rowAbsMax (Z_N z) Finset.univ 0 = rowAbsMax (Z_N z) Finset.univ j} = 0) := by
  intro P' Z_N; have : Nonempty N := ⟨hpos.choose⟩
  have hZ_meas : Measurable Z_N :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_ofLp 2 (N → ℝ)).comp (measurable_pi_apply j)
  refine ⟨fun σ ↦ ?_, fun j hj ↦ ?_⟩
  · rw [show (fun z j a ↦ Z_N z (σ j) a) =
        Z_N ∘ (fun z : Fin w → EuclideanSpace ℝ N ↦ DomMulAct.mk σ • z) from rfl,
      ← Measure.map_map hZ_meas (measurable_const_smul (DomMulAct.mk σ)),
      ProbabilityTheory.isGroupInvariantLaw_domMulAct_pi
        (n := w) (multivariateGaussian (0 : EuclideanSpace ℝ N) S) (DomMulAct.mk σ)]
  · let f : EuclideanSpace ℝ N → ℝ := fun v ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦ |v a|
    have hf_cont : Continuous f := Continuous.finset_sup'_apply Finset.univ_nonempty fun a _ ↦
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : N ↦ ℝ) a)
    let ν : Measure ℝ := (multivariateGaussian 0 S).map f
    have : NullSingletonClass ν :=
      ProbabilityTheory.nullSingletonClass_sup'_abs_multivariateGaussian hS hpos
    have hpi_inj := ProbabilityTheory.ae_injective_of_pi_nullSingletonClass (w := w) ν
    rw [← Measure.pi_map_pi (μ := fun _ : Fin w ↦ multivariateGaussian 0 S)
      (f := fun _ : Fin w ↦ f) fun _ ↦ hf_cont.measurable.aemeasurable] at hpi_inj
    have hF_meas : Measurable (fun (z : Fin w → EuclideanSpace ℝ N) i ↦ f (z i)) :=
      measurable_pi_iff.mpr fun i ↦ hf_cont.measurable.comp (measurable_pi_apply i)
    have hinj_meas : MeasurableSet {y : Fin w → ℝ | Function.Injective y} := by
      rw [show {y : Fin w → ℝ | Function.Injective y} =
          ⋂ (i : Fin w) (j' : Fin w) (_ : i ≠ j'), {y | y i ≠ y j'} by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun hy _ _ hij heq ↦ hij (hy heq),
          fun h _ _ heq ↦ by_contra fun hij ↦ h _ _ hij heq⟩]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j' ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j')).measurableSet
    refine measure_mono_null (fun z hz ↦ ?_)
      (ae_iff.mp ((ae_map_iff hF_meas.aemeasurable hinj_meas).mp hpi_inj))
    intro hinj; rw [Set.mem_ofPred_eq, rowAbsMax_eq_sup' (Z_N z) Finset.univ_nonempty 0,
      rowAbsMax_eq_sup' (Z_N z) Finset.univ_nonempty j] at hz
    exact hj (hinj hz).symm

variable {J ι : Type*} {Ω : J → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : J) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {l : Filter J} [l.NeBot] {w : ℕ} [NeZero w] [Fintype ι]

private lemma limsup_measureReal_le_of_subset {A B : (n : J) → Set (Ω n)}
    (hsub : ∀ᶠ n in l, A n ⊆ B n) :
    Filter.limsup (fun n ↦ (P n).real (A n)) l ≤ Filter.limsup (fun n ↦ (P n).real (B n)) l :=
  Filter.limsup_le_limsup (hsub.mono fun n hn ↦ measureReal_mono hn)
    (Filter.isCoboundedUnder_le_of_eventually_le _ (Filter.Eventually.of_forall fun _ ↦
      measureReal_nonneg))
    (Filter.isBoundedUnder_of ⟨1, fun n ↦
      (measureReal_mono (Set.subset_univ (B n))).trans_eq probReal_univ⟩)

private lemma limsup_fwer_le_of_inter [DecidableEq ι]
    (H : (n : J) → ι → Set (Measure (Ω n))) (Shat : (n : J) → Ω n → Finset ι) {N : Finset ι}
    (hnull : ∀ᶠ n in l, trueNulls (H n) (P n) ⊆ N) {b₁ b₂ : ℝ}
    (h : Filter.limsup (fun n ↦ (P n).real {ω | (Shat n ω ∩ N).Nonempty}) l ≤ b₁ ∧
      Filter.limsup (fun n ↦ (P n).real {ω | (Shat n ω ∩ N).Nonempty}) l ≤ b₂) :
    Filter.limsup (fun n ↦ fwer (H n) (P n) (Shat n)) l ≤ b₁ ∧
      Filter.limsup (fun n ↦ fwer (H n) (P n) (Shat n)) l ≤ b₂ := by
  have hfwer_le : Filter.limsup (fun n ↦ fwer (H n) (P n) (Shat n)) l ≤
      Filter.limsup (fun n ↦ (P n).real {ω | (Shat n ω ∩ N).Nonempty}) l := by
    simp_rw [fwer_def]
    exact limsup_measureReal_le_of_subset (hnull.mono fun n hn ω hω ↦ hω.mono (by gcongr))
  exact ⟨hfwer_le.trans h.1, hfwer_le.trans h.2⟩

private lemma limsup_measureReal_singleStep_le_of_stepDown [DecidableEq ι]
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι) (k : Fin w) {b₁ b₂ : ℝ}
    (h : Filter.limsup (fun n ↦ (P n).real {ω | (maxTStepDownSet (M n ω) k ∩ N).Nonempty}) l ≤
        b₁ ∧ Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) k ∩ N).Nonempty}) l ≤ b₂) :
    Filter.limsup (fun n ↦ (P n).real {ω | (maxTSingleStepSet (M n ω) k ∩ N).Nonempty}) l ≤ b₁ ∧
      Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTSingleStepSet (M n ω) k ∩ N).Nonempty}) l ≤ b₂ := by
  have hmono := limsup_measureReal_le_of_subset (P := P) (l := l)
    (A := fun n ↦ {ω | (maxTSingleStepSet (M n ω) k ∩ N).Nonempty})
    (B := fun n ↦ {ω | (maxTStepDownSet (M n ω) k ∩ N).Nonempty})
    (Filter.Eventually.of_forall fun n ω hω ↦
      hω.mono (by gcongr; exact maxTSingleStepSet_subset_maxTStepDownSet _ _))
  exact ⟨hmono.trans h.1, hmono.trans h.2⟩

/-- Asymptotic FWER control on `N : Finset ι` for step-down max-T under weak convergence of the
true-null submatrix to a row-exchangeable tie-free limit. -/
theorem limsup_measureReal_maxTStepDownSet_inter_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [DecidableEq ι]
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι) (Z_N : Ω' → Fin w → N → ℝ)
    (hN : N = ∅ ∨ (TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l Z_N P P' ∧
      (∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' j a ↦ Z_N ω' (σ j) a) = P'.map Z_N) ∧
      (∀ j : Fin w, j ≠ 0 →
        P' {ω' | rowAbsMax (Z_N ω') Finset.univ 0 = rowAbsMax (Z_N ω') Finset.univ j} = 0)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤ α := by
  have hwpos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hα_grid : (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ≤ α :=
    (div_le_iff₀ hwpos).mpr (Nat.floor_le (mul_nonneg hα0 hwpos.le))
  rcases hN with rfl | ⟨hT, hexch, hnotie⟩
  · rw [show (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ ∅).Nonempty}) = fun _ ↦ 0 by
      ext n; simp, Filter.limsup_const]
    exact ⟨by positivity, le_trans (by positivity) hα_grid⟩
  · -- Step 1: transfer weak convergence and row exchangeability to `rowAbsMax`.
    let g : (Fin w → N → ℝ) → (Fin w → ℝ) := fun z ↦ rowAbsMax z Finset.univ
    have hg_cont : Continuous g := continuous_rowAbsMax (w := w) (Finset.univ : Finset N)
    have hT_row : TendstoInDistribution (fun n ω ↦ rowAbsMax (M n ω) N) l (g ∘ Z_N) P P' := by
      have hcomp := hT.continuous_comp hg_cont
      rwa [show (fun n ↦ g ∘ fun ω j (a : N) ↦ M n ω j a.1) = fun n ω ↦ rowAbsMax (M n ω) N by
        ext n ω j; exact congrFun (rowAbsMax_restrict_univ (M n ω) N) j] at hcomp
    have hexch_row : ∀ σ : Equiv.Perm (Fin w),
        P'.map (fun ω' ↦ (g ∘ Z_N) ω' ∘ σ) = P'.map (g ∘ Z_N) :=
      fun σ ↦ rowAbsMax_univ_exchangeable hT.aemeasurable_limit hexch σ
    -- Step 2: apply asymptotic rank-test control and transfer via Westfall--Young closure.
    have hrank := ProbabilityTheory.limsup_measureReal_rankTestCutoff_lt_le_of_tendstoInDistribution
      hT_row hnotie hexch_row hα0 hα1
    have hmono := limsup_measureReal_le_of_subset (P := P) (l := l)
      (A := fun n ↦ {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty})
      (B := fun n ↦ {ω | TauCeti.orderStatistic (rankTestCutoff w α) (rowAbsMax (M n ω) N) <
        rowAbsMax (M n ω) N 0})
      (Filter.Eventually.of_forall fun n ω hω ↦ by
        simpa [subsetMaxCutoff_def] using
          subsetMaxCutoff_lt_rowAbsMax_of_maxTStepDownSet_inter_nonempty (M n ω) _ hω)
    exact ⟨hmono.trans hrank.1, hmono.trans hrank.2⟩

/-- Nonempty-subset specialization of
`PaperLib.Statistics.limsup_measureReal_maxTStepDownSet_inter_le`. -/
theorem limsup_measureReal_maxTStepDownSet_inter_le_of_nonempty {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [DecidableEq ι]
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι) [Nonempty N] (Z_N : Ω' → Fin w → N → ℝ)
    (hT : TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l Z_N P P')
    (hexch : ∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' j a ↦ Z_N ω' (σ j) a) = P'.map Z_N)
    (hnotie : ∀ j : Fin w, j ≠ 0 →
      P' {ω' | Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |Z_N ω' 0 a|) =
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |Z_N ω' j a|)} = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤ α :=
  limsup_measureReal_maxTStepDownSet_inter_le M N Z_N (Or.inr ⟨hT, hexch, fun j hj ↦ by
    simp_rw [rowAbsMax_eq_sup' _ Finset.univ_nonempty]; exact hnotie j hj⟩) hα0 hα1

/-- Asymptotic FWER control on `N : Finset ι` for the single-step max-T procedure. -/
theorem limsup_measureReal_maxTSingleStepSet_inter_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [DecidableEq ι]
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι) (Z_N : Ω' → Fin w → N → ℝ)
    (hN : N = ∅ ∨ (TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l Z_N P P' ∧
      (∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' j a ↦ Z_N ω' (σ j) a) = P'.map Z_N) ∧
      (∀ j : Fin w, j ≠ 0 →
        P' {ω' | rowAbsMax (Z_N ω') Finset.univ 0 = rowAbsMax (Z_N ω') Finset.univ j} = 0)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTSingleStepSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTSingleStepSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤ α :=
  limsup_measureReal_singleStep_le_of_stepDown M N (rankTestCutoff w α)
    (limsup_measureReal_maxTStepDownSet_inter_le M N Z_N hN hα0 hα1)

/-- Asymptotic `Statistics.fwer` control for step-down max-T. -/
theorem limsup_fwer_maxTStepDownSet_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (H : (n : J) → ι → Set (Measure (Ω n)))
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι) (Z_N : Ω' → Fin w → N → ℝ)
    (hnull : ∀ᶠ n in l, trueNulls (H n) (P n) ⊆ N)
    (hN : N = ∅ ∨ (TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l Z_N P P' ∧
      (∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' j a ↦ Z_N ω' (σ j) a) = P'.map Z_N) ∧
      (∀ j : Fin w, j ≠ 0 →
        P' {ω' | rowAbsMax (Z_N ω') Finset.univ 0 = rowAbsMax (Z_N ω') Finset.univ j} = 0)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTStepDownSet (M n ω) (rankTestCutoff w α))) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTStepDownSet (M n ω) (rankTestCutoff w α))) l ≤ α := by
  classical
  exact limsup_fwer_le_of_inter H _ hnull
    (limsup_measureReal_maxTStepDownSet_inter_le M N Z_N hN hα0 hα1)

/-- Asymptotic `Statistics.fwer` control for single-step max-T. -/
theorem limsup_fwer_maxTSingleStepSet_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (H : (n : J) → ι → Set (Measure (Ω n)))
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι) (Z_N : Ω' → Fin w → N → ℝ)
    (hnull : ∀ᶠ n in l, trueNulls (H n) (P n) ⊆ N)
    (hN : N = ∅ ∨ (TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l Z_N P P' ∧
      (∀ σ : Equiv.Perm (Fin w), P'.map (fun ω' j a ↦ Z_N ω' (σ j) a) = P'.map Z_N) ∧
      (∀ j : Fin w, j ≠ 0 →
        P' {ω' | rowAbsMax (Z_N ω') Finset.univ 0 = rowAbsMax (Z_N ω') Finset.univ j} = 0)))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTSingleStepSet (M n ω) (rankTestCutoff w α))) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTSingleStepSet (M n ω) (rankTestCutoff w α))) l ≤ α := by
  classical
  exact limsup_fwer_le_of_inter H _ hnull
    (limsup_measureReal_maxTSingleStepSet_inter_le M N Z_N hN hα0 hα1)

/-- Asymptotic FWER control on `N` for step-down max-T under Gaussian product limits. -/
theorem limsup_measureReal_maxTStepDownSet_inter_le_gaussian_pi [DecidableEq ι]
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι)
    (hN : N = ∅ ∨ ∃ S : Matrix N N ℝ, S.PosSemidef ∧ (∃ a : N, 0 < S a a) ∧
      TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l
        (fun (z : Fin w → EuclideanSpace ℝ N) j a ↦ z j a)
        P (Measure.pi fun _ : Fin w ↦ multivariateGaussian 0 S))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTStepDownSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤ α := by
  rcases hN with rfl | ⟨S, hS, hpos, hT⟩
  · exact limsup_measureReal_maxTStepDownSet_inter_le (P' := Measure.dirac ()) M ∅
      (fun _ _ a ↦ (Finset.notMem_empty a.1 a.2).elim) (Or.inl rfl) hα0 hα1
  · have haux := gaussian_pi_row_exchangeable_and_tie_free (w := w) S hS hpos
    exact limsup_measureReal_maxTStepDownSet_inter_le M N
      (fun (z : Fin w → EuclideanSpace ℝ N) j a ↦ z j a) (Or.inr ⟨hT, haux.1, haux.2⟩) hα0 hα1

/-- Asymptotic FWER control on `N` for single-step max-T under Gaussian product limits. -/
theorem limsup_measureReal_maxTSingleStepSet_inter_le_gaussian_pi [DecidableEq ι]
    (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι)
    (hN : N = ∅ ∨ ∃ S : Matrix N N ℝ, S.PosSemidef ∧ (∃ a : N, 0 < S a a) ∧
      TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l
        (fun (z : Fin w → EuclideanSpace ℝ N) j a ↦ z j a)
        P (Measure.pi fun _ : Fin w ↦ multivariateGaussian 0 S))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTSingleStepSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ (P n).real
        {ω | (maxTSingleStepSet (M n ω) (rankTestCutoff w α) ∩ N).Nonempty}) l ≤ α :=
  limsup_measureReal_singleStep_le_of_stepDown M N (rankTestCutoff w α)
    (limsup_measureReal_maxTStepDownSet_inter_le_gaussian_pi M N hN hα0 hα1)

/-- Asymptotic `Statistics.fwer` control for step-down max-T under Gaussian product limits. -/
theorem limsup_fwer_maxTStepDownSet_le_gaussian_pi [DecidableEq ι]
    (H : (n : J) → ι → Set (Measure (Ω n))) (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι)
    (hnull : ∀ᶠ n in l, trueNulls (H n) (P n) ⊆ N)
    (hN : N = ∅ ∨ ∃ S : Matrix N N ℝ, S.PosSemidef ∧ (∃ a : N, 0 < S a a) ∧
      TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l
        (fun (z : Fin w → EuclideanSpace ℝ N) j a ↦ z j a)
        P (Measure.pi fun _ : Fin w ↦ multivariateGaussian 0 S))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTStepDownSet (M n ω) (rankTestCutoff w α))) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTStepDownSet (M n ω) (rankTestCutoff w α))) l ≤ α :=
  limsup_fwer_le_of_inter H _ hnull
    (limsup_measureReal_maxTStepDownSet_inter_le_gaussian_pi M N hN hα0 hα1)

/-- Asymptotic `Statistics.fwer` control for single-step max-T under Gaussian product limits. -/
theorem limsup_fwer_maxTSingleStepSet_le_gaussian_pi [DecidableEq ι]
    (H : (n : J) → ι → Set (Measure (Ω n))) (M : (n : J) → Ω n → Fin w → ι → ℝ) (N : Finset ι)
    (hnull : ∀ᶠ n in l, trueNulls (H n) (P n) ⊆ N)
    (hN : N = ∅ ∨ ∃ S : Matrix N N ℝ, S.PosSemidef ∧ (∃ a : N, 0 < S a a) ∧
      TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) l
        (fun (z : Fin w → EuclideanSpace ℝ N) j a ↦ z j a)
        P (Measure.pi fun _ : Fin w ↦ multivariateGaussian 0 S))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTSingleStepSet (M n ω) (rankTestCutoff w α))) l ≤
        (⌊α * (w : ℝ)⌋₊ : ℝ) / (w : ℝ) ∧ Filter.limsup (fun n ↦ fwer (H n) (P n)
        (fun ω ↦ maxTSingleStepSet (M n ω) (rankTestCutoff w α))) l ≤ α :=
  limsup_fwer_le_of_inter H _ hnull
    (limsup_measureReal_maxTSingleStepSet_inter_le_gaussian_pi M N hN hα0 hα1)

end AsymptoticFWER

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

private lemma orderStatistic_fin3_one_eq {f : Fin 3 → ℝ} {c : ℝ}
    (hle : 1 < (if f 0 ≤ c then 1 else 0) + (if f 1 ≤ c then 1 else 0) +
      (if f 2 ≤ c then 1 else 0))
    (hlt : (if f 0 < c then 1 else 0) + (if f 1 < c then 1 else 0) +
      (if f 2 < c then 1 else 0) ≤ 1) :
    TauCeti.orderStatistic (1 : Fin 3) f = c := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff, Finset.card_filter, Fin.sum_univ_three]; exact hle
  · by_contra hnot
    rw [not_le, TauCeti.orderStatistic_lt_iff, Finset.card_filter, Fin.sum_univ_three] at hnot
    omega

private theorem maxTStepDown_inclusion_witness :
    let M : Fin 3 → Fin 2 → ℝ := fun j l ↦ match j, l with
      | 0, 0 => 10 | 0, 1 => 4 | 1, 0 => 5 | 1, 1 => 1 | 2, 0 => 2 | 2, 1 => 2
    maxTSingleStepSet M 1 = {0} ∧ maxTStepDownSet M 1 = {0, 1} ∧
      maxTSingleStepSet M 1 ⊂ maxTStepDownSet M 1 := by
  intro M
  have hrow_univ : rowAbsMax M Finset.univ =
      fun j : Fin 3 ↦ match j with | 0 => 10 | 1 => 5 | 2 => 2 := by
    ext j; rw [rowAbsMax_eq_sup' M Finset.univ_nonempty j]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases j <;> fin_cases i <;> norm_num [M]
    · fin_cases j <;> exact le_trans (by norm_num [M])
        (Finset.le_sup' (fun i ↦ |M _ i|) (Finset.mem_univ (0 : Fin 2)))
  have hcut_univ : subsetMaxCutoff M 1 Finset.univ = 5 := by
    rw [subsetMaxCutoff_def, hrow_univ]
    exact orderStatistic_fin3_one_eq (by norm_num) (by norm_num)
  have hsingle : maxTSingleStepSet M 1 = {0} := by
    ext l; rw [mem_maxTSingleStepSet_iff, hcut_univ]; fin_cases l <;> simp <;> norm_num [M]
  have hrem1 : maxTRemainAt M 1 1 = {1} := by
    ext l; rw [maxTRemainAt_one, mem_maxTStepRemain_iff, hcut_univ]
    fin_cases l <;> simp <;> norm_num [M]
  have hrow_one : rowAbsMax M {1} = fun j : Fin 3 ↦ match j with | 0 => 4 | 1 => 1 | 2 => 2 := by
    ext j; rw [rowAbsMax_eq_sup' M (Finset.singleton_nonempty 1) j]; fin_cases j <;> norm_num [M]
  have hcut_one : subsetMaxCutoff M 1 {1} = 2 := by
    rw [subsetMaxCutoff_def, hrow_one]
    exact orderStatistic_fin3_one_eq (by norm_num) (by norm_num)
  have hrem2 : maxTRemainAt M 1 2 = ∅ := by
    ext l; rw [maxTRemainAt_succ (t := 1), hrem1, mem_maxTStepRemain_iff, hcut_one]
    fin_cases l <;> simp; norm_num [M]
  have hstep : maxTStepDownSet M 1 = {0, 1} := by
    ext l; rw [mem_maxTStepDownSet_iff, maxTStepDownRemain_def, Fintype.card_fin, hrem2]
    fin_cases l <;> simp
  exact ⟨hsingle, hstep, by
    rw [hsingle, hstep, Finset.ssubset_iff_subset_ne]; exact ⟨by decide, by decide⟩⟩

private theorem maxTStepDown_gaussian_fin3_witness :
    let ν : Measure ℝ := gaussianReal 0 1
    let P : Measure (Fin 3 → Fin 2 → ℝ) := Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ ν
    let H : Fin 2 → Set (Measure (Fin 3 → Fin 2 → ℝ)) := fun _ ↦ {P}
    let M : ℕ → (Fin 3 → Fin 2 → ℝ) → Fin 3 → Fin 2 → ℝ := fun _ x ↦ x
    (rankTestCutoff 3 (1 / 3 : ℝ) : ℕ) = 1 ∧
      fwer H P (fun x ↦ maxTStepDownSet x (rankTestCutoff 3 (1 / 3 : ℝ))) ≤ 1 / 3 ∧
      Filter.limsup (fun n ↦ fwer H P
        (fun x ↦ maxTStepDownSet (M n x) (rankTestCutoff 3 (1 / 3 : ℝ)))) atTop ≤ 1 / 3 := by
  intro ν P H M
  have hα0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hα1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hcut : (rankTestCutoff 3 (1 / 3 : ℝ) : ℕ) = 1 := by
    rw [ProbabilityTheory.rankTestCutoff_val_eq_sub hα0 hα1]; norm_num
  let N : Finset (Fin 2) := Finset.univ
  let P' : Measure (Fin 3 → EuclideanSpace ℝ N) :=
    Measure.pi fun _ : Fin 3 ↦ multivariateGaussian 0 1
  have hres_meas : Measurable (fun (x : Fin 2 → ℝ) (a : N) ↦ x a.1) :=
    measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1
  have hmap_comp : Measurable (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (fun a : N ↦ x a.1)) :=
    (WithLp.measurable_toLp 2 (N → ℝ)).comp hres_meas
  have hmap_row : (Measure.pi fun _ : Fin 2 ↦ ν).map
      (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (fun a : N ↦ x a.1)) = multivariateGaussian 0 1 := by
    have h1 : (Measure.pi fun _ : Fin 2 ↦ ν).map (fun x (a : N) ↦ x a.1) = Measure.pi fun _ ↦ ν :=
      Measure.pi_map_piCongrLeft (Equiv.subtypeUnivEquiv Finset.mem_univ).symm (fun _ ↦ ν)
    rw [show (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 (fun a : N ↦ x a.1)) =
          WithLp.toLp 2 ∘ (fun x (a : N) ↦ x a.1) from rfl,
      ← Measure.map_map (WithLp.measurable_toLp 2 (N → ℝ)) hres_meas, h1,
      ProbabilityTheory.map_pi_eq_stdGaussian, ProbabilityTheory.multivariateGaussian_zero_one]
  have hm_x : Measurable (fun (x : Fin 3 → Fin 2 → ℝ) j (a : N) ↦ x j a.1) :=
    measurable_pi_iff.mpr fun j ↦ hres_meas.comp (measurable_pi_apply j)
  have hm_z : Measurable (fun (z : Fin 3 → EuclideanSpace ℝ N) j (a : N) ↦ z j a) :=
    measurable_pi_iff.mpr fun j ↦ (WithLp.measurable_ofLp 2 (N → ℝ)).comp (measurable_pi_apply j)
  have hident : IdentDistrib (fun (x : Fin 3 → Fin 2 → ℝ) j (a : N) ↦ x j a.1)
      (fun (z : Fin 3 → EuclideanSpace ℝ N) j a ↦ z j a) P P' := by
    refine ⟨hm_x.aemeasurable, hm_z.aemeasurable, ?_⟩
    rw [Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ ν)
        (f := fun _ : Fin 3 ↦ fun (x : Fin 2 → ℝ) (a : N) ↦ x a.1)
        (fun _ ↦ hres_meas.aemeasurable),
      Measure.pi_map_pi (μ := fun _ : Fin 3 ↦ multivariateGaussian 0 (1 : Matrix N N ℝ))
        (f := fun _ : Fin 3 ↦ (WithLp.ofLp : EuclideanSpace ℝ N → N → ℝ))
        (fun _ ↦ (WithLp.measurable_ofLp 2 (N → ℝ)).aemeasurable)]
    congr 1; ext1 j; rw [← hmap_row, Measure.map_map (WithLp.measurable_ofLp 2 _) hmap_comp]; rfl
  have hT : TendstoInDistribution (fun n ω j (a : N) ↦ M n ω j a.1) atTop
      (fun (z : Fin 3 → EuclideanSpace ℝ N) j a ↦ z j a) (fun _ ↦ P) P' :=
    tendstoInDistribution_of_identDistrib (0 : ℕ) (fun _ ↦ IdentDistrib.refl hm_x.aemeasurable)
      hident
  have hlim := limsup_fwer_maxTStepDownSet_le_gaussian_pi (fun _ ↦ H) (P := fun _ ↦ P)
    (l := atTop) M N (Filter.Eventually.of_forall fun _ ↦ Finset.subset_univ _)
    (Or.inr ⟨1, Matrix.PosSemidef.one, ⟨⟨0, Finset.mem_univ 0⟩, by simp⟩, hT⟩) hα0 hα1
  rw [show fwer H P (fun x ↦ maxTStepDownSet x (rankTestCutoff 3 (1 / 3 : ℝ))) =
      Filter.limsup (fun n ↦ fwer H P
        (fun x ↦ maxTStepDownSet (M n x) (rankTestCutoff 3 (1 / 3 : ℝ)))) atTop from
    (Filter.limsup_const _).symm]
  exact ⟨hcut, hlim.2, hlim.2⟩

end Witnesses

end PaperLib.Statistics
