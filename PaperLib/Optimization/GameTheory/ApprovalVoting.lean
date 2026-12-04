module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approval-Based Multiwinner Voting and Quota Proportionality

This module formalizes the approval-based multiwinner voting framework, parameterized quota
cohesiveness, the proportionality axioms $\alpha$-JR, $\alpha$-EJR, and $\alpha$-EJR+, their
associated optimal committee quota values $\alpha_\Phi^W(I)$ and $\alpha_\Phi^*(I)$, the
Droop-quota existence theorem via the Greedy Justified Candidate Rule (GJCR), and the classical
restricted preference domains (party-list, voter-interval, and candidate-interval).

## Main definitions

- `PaperLib.ApprovalVoting.ApprovalElection`: an approval-based multiwinner election instance
  with finite nonempty voter set `V`, finite candidate set `C`, approval profile `approvals`,
  and committee size `0 < size ≤ |C|`.
- `PaperLib.ApprovalVoting.ApprovalElection.IsAlphaCohesive`,
  `PaperLib.ApprovalVoting.ApprovalElection.IsCohesive`: $(\alpha, \ell)$-cohesive and
  $\ell$-cohesive voter groups.
- `PaperLib.ApprovalVoting.ApprovalElection.SatisfiesAlphaJR`,
  `PaperLib.ApprovalVoting.ApprovalElection.SatisfiesAlphaEJR`,
  `PaperLib.ApprovalVoting.ApprovalElection.SatisfiesAlphaEJRPlus`: quota-parameterized
  justified representation axioms.
- `PaperLib.ApprovalVoting.ApprovalElection.alphaValueJR`,
  `PaperLib.ApprovalVoting.ApprovalElection.alphaValueEJR`,
  `PaperLib.ApprovalVoting.ApprovalElection.alphaValueEJRPlus`: committee $\alpha$-values
  $\alpha_\Phi^W(I)$.
- `PaperLib.ApprovalVoting.ApprovalElection.optAlphaJR`,
  `PaperLib.ApprovalVoting.ApprovalElection.optAlphaEJR`,
  `PaperLib.ApprovalVoting.ApprovalElection.optAlphaEJRPlus`: instance-optimal $\alpha$-values
  $\alpha_\Phi^*(I)$.
- `PaperLib.ApprovalVoting.ApprovalElection.IsPartyListProfile`,
  `PaperLib.ApprovalVoting.ApprovalElection.IsPartyListInstance`,
  `PaperLib.ApprovalVoting.ApprovalElection.IsVoterInterval`,
  `PaperLib.ApprovalVoting.ApprovalElection.IsCandidateInterval`: restricted preference domains.

## Main results

- `PaperLib.ApprovalVoting.ApprovalElection.alphaValueJR_eq_alphaValueJRRat`,
  `PaperLib.ApprovalVoting.ApprovalElection.alphaValueEJR_eq_alphaValueEJRRat`,
  `PaperLib.ApprovalVoting.ApprovalElection.alphaValueEJRPlus_eq_alphaValueEJRPlusRat`: exact
  finite rational characterizations of committee $\alpha$-values.
- `PaperLib.ApprovalVoting.ApprovalElection.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus`,
  `PaperLib.ApprovalVoting.ApprovalElection.satisfiesAlphaJR_of_satisfiesAlphaEJR`: implication
  hierarchy between $\alpha$-EJR+, $\alpha$-EJR, and $\alpha$-JR.
- `PaperLib.ApprovalVoting.ApprovalElection.exists_committee_satisfiesAlphaEJRPlus_of_droop`:
  for every election instance and every $\alpha > k / (k + 1)$, there exists a committee of size
  `k` satisfying $\alpha$-EJR+ (proved under standard Lean axioms via GJCR pricing).

## References

- H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman, T. Walsh, *Justified Representation in
  Approval-Based Committee Voting*, Social Choice and Welfare 48 (2017), 461–485.
  doi:10.1007/s00355-016-1019-3
- M. Brill, J. Peters, *Robust and Verifiable Proportionality Axioms for Multiwinner Voting*,
  Proceedings of the 24th ACM Conference on Economics and Computation (EC 2023), 301.
  doi:10.1145/3580507.3597785
- M. Lackner, P. Skowron, *Multi-Winner Voting with Approval Preferences*, SpringerBriefs in
  Intelligent Systems (2023). doi:10.1007/978-3-031-09016-5
- E. Elkind, M. Lackner, *Structure in Dichotomous Preferences*, Proceedings of the 24th
  International Joint Conference on Artificial Intelligence (IJCAI 2015), 2019–2025.
- C. Casey, E. Elkind, M. Lackner, *Justified Representation with the Droop Quota*,
  arXiv:2505.17822 (2025).
-/

public section

namespace PaperLib.ApprovalVoting

open scoped BigOperators

/-- An approval-based multiwinner election instance on finite voter set `V` and finite candidate
set `C`, with nonempty electorate and committee size `0 < size ≤ Fintype.card C`. -/
@[ext]
structure ApprovalElection (V C : Type*) [Fintype V] [Fintype C] where
  /-- Approval ballot `A_v ⊆ C` for each voter `v ∈ V`. -/
  approvals : V → Finset C
  /-- Target committee size `k`. -/
  size : ℕ
  /-- The electorate is nonempty (`n ≥ 1`). -/
  voters_nonempty : Nonempty V
  /-- The committee size is positive (`k ≥ 1`). -/
  size_pos : 0 < size
  /-- The committee size does not exceed the number of candidates (`k ≤ m`). -/
  size_le : size ≤ Fintype.card C

namespace ApprovalElection

section Core

variable {V C : Type*} [Fintype V] [Fintype C]

theorem numVoters_pos (E : ApprovalElection V C) : 0 < Fintype.card V := by
  have := E.voters_nonempty
  exact Fintype.card_pos

theorem numVoters_pos_real (E : ApprovalElection V C) : (0 : ℝ) < (Fintype.card V : ℝ) :=
  Nat.cast_pos.mpr E.numVoters_pos

theorem size_pos_real (E : ApprovalElection V C) : (0 : ℝ) < (E.size : ℝ) :=
  Nat.cast_pos.mpr E.size_pos

theorem hareQuota_pos (E : ApprovalElection V C) :
    (0 : ℝ) < (Fintype.card V : ℝ) / (E.size : ℝ) :=
  div_pos E.numVoters_pos_real E.size_pos_real

variable (E : ApprovalElection V C)

/-- The finite set of all valid committees (subsets of `C` of cardinality `E.size`). -/
def committees : Finset (Finset C) :=
  Finset.univ.powersetCard E.size

theorem mem_committees_iff {W : Finset C} : W ∈ E.committees ↔ W.card = E.size := by
  simp [committees]

theorem committees_nonempty : E.committees.Nonempty := by
  obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C))
    (by simpa [Finset.card_univ] using E.size_le)
  exact ⟨W, E.mem_committees_iff.mpr hW⟩

/-- Set of supporters `N_c = {v ∈ V | c ∈ A_v}` of a candidate `c`. -/
def supporters [DecidableEq C] (c : C) : Finset V :=
  Finset.univ.filter (fun v ↦ c ∈ E.approvals v)

@[simp]
theorem mem_supporters_iff [DecidableEq C] {c : C} {v : V} :
    v ∈ E.supporters c ↔ c ∈ E.approvals v := by
  simp [supporters]

/-- Common approvals `⋂_{v ∈ S} A_v` of a voter group `S`, equal to `Finset.univ` when `S = ∅`. -/
def commonApprovals [DecidableEq C] (S : Finset V) : Finset C :=
  Finset.univ.filter (fun c ↦ ∀ v ∈ S, c ∈ E.approvals v)

theorem mem_commonApprovals_iff [DecidableEq C] {S : Finset V} {c : C} :
    c ∈ E.commonApprovals S ↔ ∀ v ∈ S, c ∈ E.approvals v := by
  simp [commonApprovals]

@[simp]
theorem commonApprovals_empty [DecidableEq C] :
    E.commonApprovals ∅ = Finset.univ := by
  ext c
  simp [mem_commonApprovals_iff]

theorem commonApprovals_anti [DecidableEq C] {S T : Finset V} (h : S ⊆ T) :
    E.commonApprovals T ⊆ E.commonApprovals S := by
  intro c hc
  rw [mem_commonApprovals_iff] at hc ⊢
  exact fun v hv ↦ hc v (h hv)

theorem commonApprovals_subset_approvals [DecidableEq C] {S : Finset V} {v : V} (hv : v ∈ S) :
    E.commonApprovals S ⊆ E.approvals v := by
  intro c hc
  exact (E.mem_commonApprovals_iff.mp hc) v hv

/-- A voter group `S ⊆ V` is `(α, ℓ)`-cohesive if `1 ≤ ℓ ≤ k`, `|S| ≥ α · ℓ · (n / k)`, and
`|⋂_{v ∈ S} A_v| ≥ ℓ`. -/
def IsAlphaCohesive [DecidableEq C] (α : ℝ) (ℓ : ℕ) (S : Finset V) : Prop :=
  1 ≤ ℓ ∧ ℓ ≤ E.size ∧
    α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤ (S.card : ℝ) ∧
    ℓ ≤ (E.commonApprovals S).card

/-- Semantic characterization of `(α, ℓ)`-cohesiveness. -/
theorem isAlphaCohesive_iff [DecidableEq C] {α : ℝ} {ℓ : ℕ} {S : Finset V} :
    E.IsAlphaCohesive α ℓ S ↔
      1 ≤ ℓ ∧ ℓ ≤ E.size ∧
      α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤ (S.card : ℝ) ∧
      ℓ ≤ (E.commonApprovals S).card :=
  Iff.rfl

/-- Standard `ℓ`-cohesiveness (`α = 1`). -/
def IsCohesive [DecidableEq C] (ℓ : ℕ) (S : Finset V) : Prop :=
  E.IsAlphaCohesive 1 ℓ S

theorem isAlphaCohesive_empty_zero [DecidableEq C] {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ E.size) :
    E.IsAlphaCohesive 0 ℓ ∅ := by
  refine ⟨h1, h2, by simp, ?_⟩
  rw [commonApprovals_empty, Finset.card_univ]
  exact le_trans h2 E.size_le

/-- A committee `W` satisfies `α`-JR if every `(α, 1)`-cohesive group `S` contains a voter `v`
with `|A_v ∩ W| ≥ 1`. -/
def SatisfiesAlphaJR [DecidableEq C] (α : ℝ) (W : Finset C) : Prop :=
  ∀ S : Finset V, E.IsAlphaCohesive α 1 S → ∃ v ∈ S, 1 ≤ (E.approvals v ∩ W).card

/-- Semantic characterization of `α`-JR satisfaction. -/
theorem satisfiesAlphaJR_iff [DecidableEq C] {α : ℝ} {W : Finset C} :
    E.SatisfiesAlphaJR α W ↔
      ∀ S : Finset V, E.IsAlphaCohesive α 1 S → ∃ v ∈ S, 1 ≤ (E.approvals v ∩ W).card :=
  Iff.rfl

/-- A committee `W` satisfies `α`-EJR if for every `ℓ` and every `(α, ℓ)`-cohesive group `S`,
there exists a voter `v ∈ S` with `|A_v ∩ W| ≥ ℓ`. -/
def SatisfiesAlphaEJR [DecidableEq C] (α : ℝ) (W : Finset C) : Prop :=
  ∀ ℓ : ℕ, ∀ S : Finset V, E.IsAlphaCohesive α ℓ S → ∃ v ∈ S, ℓ ≤ (E.approvals v ∩ W).card

/-- Semantic characterization of `α`-EJR satisfaction. -/
theorem satisfiesAlphaEJR_iff [DecidableEq C] {α : ℝ} {W : Finset C} :
    E.SatisfiesAlphaEJR α W ↔
      ∀ ℓ : ℕ, ∀ S : Finset V, E.IsAlphaCohesive α ℓ S →
        ∃ v ∈ S, ℓ ≤ (E.approvals v ∩ W).card :=
  Iff.rfl

/-- A committee `W` satisfies `α`-EJR+ if there is no `c ∈ C \ W`, group `S ⊆ V`, and `ℓ ∈ [k]`
with `|S| ≥ α · ℓ · (n / k)` such that `c ∈ ⋂_{v ∈ S} A_v` and `|A_v ∩ W| < ℓ` for all `v ∈ S`. -/
def SatisfiesAlphaEJRPlus [DecidableEq C] (α : ℝ) (W : Finset C) : Prop :=
  ¬ ∃ (c : C) (S : Finset V) (ℓ : ℕ),
      c ∉ W ∧ 1 ≤ ℓ ∧ ℓ ≤ E.size ∧
      α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤ (S.card : ℝ) ∧
      c ∈ E.commonApprovals S ∧ ∀ v ∈ S, (E.approvals v ∩ W).card < ℓ

/-- Semantic characterization of `α`-EJR+ satisfaction. -/
theorem satisfiesAlphaEJRPlus_iff [DecidableEq C] {α : ℝ} {W : Finset C} :
    E.SatisfiesAlphaEJRPlus α W ↔
      ¬ ∃ (c : C) (S : Finset V) (ℓ : ℕ),
        c ∉ W ∧ 1 ≤ ℓ ∧ ℓ ≤ E.size ∧
        α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤ (S.card : ℝ) ∧
        c ∈ E.commonApprovals S ∧ ∀ v ∈ S, (E.approvals v ∩ W).card < ℓ :=
  Iff.rfl

/-- Standard JR (`α = 1`). -/
def SatisfiesJR [DecidableEq C] (W : Finset C) : Prop := E.SatisfiesAlphaJR 1 W

/-- Standard EJR (`α = 1`). -/
def SatisfiesEJR [DecidableEq C] (W : Finset C) : Prop := E.SatisfiesAlphaEJR 1 W

/-- Standard EJR+ (`α = 1`). -/
def SatisfiesEJRPlus [DecidableEq C] (W : Finset C) : Prop := E.SatisfiesAlphaEJRPlus 1 W

end Core

section CoreProps

variable {V C : Type*} [Fintype V] [Fintype C] {E : ApprovalElection V C}

theorem IsAlphaCohesive.mono [DecidableEq C] {α₁ α₂ : ℝ} {ℓ : ℕ} {S : Finset V}
    (hα : α₁ ≤ α₂) (hS : E.IsAlphaCohesive α₂ ℓ S) :
    E.IsAlphaCohesive α₁ ℓ S := by
  rcases hS with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, le_trans ?_ h3, h4⟩
  have hfac : 0 ≤ (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg ℓ) (le_of_lt E.hareQuota_pos)
  have hmul : α₁ * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ≤
      α₂ * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
    mul_le_mul_of_nonneg_right hα hfac
  simpa [mul_assoc] using hmul

theorem IsAlphaCohesive.nonempty [DecidableEq C] {α : ℝ} {ℓ : ℕ} {S : Finset V}
    (hα : 0 < α) (hS : E.IsAlphaCohesive α ℓ S) : S.Nonempty := by
  rcases hS with ⟨h1, _, h3, _⟩
  have hpos : (0 : ℝ) < (S.card : ℝ) := by
    have hℓ : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (mul_pos (mul_pos hα hℓ) E.hareQuota_pos) h3
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

theorem SatisfiesAlphaJR.mono [DecidableEq C] {α₁ α₂ : ℝ} {W : Finset C}
    (h : α₁ ≤ α₂) (hW : E.SatisfiesAlphaJR α₁ W) : E.SatisfiesAlphaJR α₂ W :=
  fun S hS ↦ hW S (hS.mono h)

theorem SatisfiesAlphaEJR.mono [DecidableEq C] {α₁ α₂ : ℝ} {W : Finset C}
    (h : α₁ ≤ α₂) (hW : E.SatisfiesAlphaEJR α₁ W) : E.SatisfiesAlphaEJR α₂ W :=
  fun ℓ S hS ↦ hW ℓ S (hS.mono h)

theorem SatisfiesAlphaEJRPlus.mono [DecidableEq C] {α₁ α₂ : ℝ} {W : Finset C}
    (h : α₁ ≤ α₂) (hW : E.SatisfiesAlphaEJRPlus α₁ W) : E.SatisfiesAlphaEJRPlus α₂ W := by
  intro ⟨c, S, ℓ, hcW, h1, h2, h3, hcS, hlt⟩
  apply hW
  refine ⟨c, S, ℓ, hcW, h1, h2, le_trans ?_ h3, hcS, hlt⟩
  have hfac : 0 ≤ (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg ℓ) (le_of_lt E.hareQuota_pos)
  have hmul : α₁ * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ≤
      α₂ * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
    mul_le_mul_of_nonneg_right h hfac
  simpa [mul_assoc] using hmul

theorem SatisfiesAlphaJR.subset [DecidableEq C] {α : ℝ} {W₁ W₂ : Finset C}
    (hsub : W₁ ⊆ W₂) (hW : E.SatisfiesAlphaJR α W₁) : E.SatisfiesAlphaJR α W₂ := by
  intro S hS
  obtain ⟨v, hv, hcard⟩ := hW S hS
  exact ⟨v, hv, le_trans hcard (Finset.card_le_card (Finset.inter_subset_inter_left hsub))⟩

theorem SatisfiesAlphaEJR.subset [DecidableEq C] {α : ℝ} {W₁ W₂ : Finset C}
    (hsub : W₁ ⊆ W₂) (hW : E.SatisfiesAlphaEJR α W₁) : E.SatisfiesAlphaEJR α W₂ := by
  intro ℓ S hS
  obtain ⟨v, hv, hcard⟩ := hW ℓ S hS
  exact ⟨v, hv, le_trans hcard (Finset.card_le_card (Finset.inter_subset_inter_left hsub))⟩

theorem SatisfiesAlphaEJRPlus.subset [DecidableEq C] {α : ℝ} {W₁ W₂ : Finset C}
    (hsub : W₁ ⊆ W₂) (hW : E.SatisfiesAlphaEJRPlus α W₁) : E.SatisfiesAlphaEJRPlus α W₂ := by
  intro ⟨c, S, ℓ, hcW₂, h1, h2, h3, hcS, hlt⟩
  apply hW
  refine ⟨c, S, ℓ, fun hcW₁ ↦ hcW₂ (hsub hcW₁), h1, h2, h3, hcS, fun v hv ↦ ?_⟩
  exact lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hsub)) (hlt v hv)

end CoreProps

section CoreLemmas

variable {V C : Type*} [Fintype V] [Fintype C] (E : ApprovalElection V C)

theorem not_satisfiesAlphaJR_zero [DecidableEq C] (W : Finset C) :
    ¬ E.SatisfiesAlphaJR 0 W := by
  intro h
  obtain ⟨v, hv, _⟩ := h ∅ (E.isAlphaCohesive_empty_zero le_rfl E.size_pos)
  exact Finset.notMem_empty v hv

theorem not_satisfiesAlphaEJR_zero [DecidableEq C] (W : Finset C) :
    ¬ E.SatisfiesAlphaEJR 0 W := by
  intro h
  obtain ⟨v, hv, _⟩ := h 1 ∅ (E.isAlphaCohesive_empty_zero le_rfl E.size_pos)
  exact Finset.notMem_empty v hv

theorem not_satisfiesAlphaEJRPlus_zero_of_lt [DecidableEq C] {W : Finset C}
    (hW : W.card < Fintype.card C) : ¬ E.SatisfiesAlphaEJRPlus 0 W := by
  intro h
  have hne : (Finset.univ \ W).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset C) ⊆ W := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Fintype.card C ≤ W.card := by
      simpa [Finset.card_univ] using Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff] at hc
  apply h
  exact ⟨c, ∅, 1, hc.2, le_rfl, E.size_pos, by simp, by simp,
    fun v hv ↦ (Finset.notMem_empty v hv).elim⟩

/-- `α`-EJR implies `α`-JR unconditionally. -/
theorem satisfiesAlphaJR_of_satisfiesAlphaEJR [DecidableEq C] {α : ℝ} {W : Finset C}
    (h : E.SatisfiesAlphaEJR α W) : E.SatisfiesAlphaJR α W :=
  fun S hS ↦ h 1 S hS

/-- `α`-EJR+ implies `α`-EJR whenever `α > 0`. -/
theorem satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus_of_pos [DecidableEq C] {α : ℝ} {W : Finset C}
    (hα : 0 < α) (h : E.SatisfiesAlphaEJRPlus α W) : E.SatisfiesAlphaEJR α W := by
  intro ℓ S hS
  by_contra hnone
  push Not at hnone
  obtain ⟨v₀, hv₀⟩ := hS.nonempty hα
  have hlt_v₀ : (E.approvals v₀ ∩ W).card < ℓ := hnone v₀ hv₀
  have hsub : E.commonApprovals S ⊆ E.approvals v₀ := E.commonApprovals_subset_approvals hv₀
  have hnot_sub : ¬ (E.commonApprovals S ⊆ W) := by
    intro hWsub
    have hle : (E.commonApprovals S).card ≤ (E.approvals v₀ ∩ W).card :=
      Finset.card_le_card (Finset.subset_inter hsub hWsub)
    have hℓ : ℓ ≤ (E.commonApprovals S).card := hS.2.2.2
    omega
  obtain ⟨c, hcS, hcW⟩ := Finset.not_subset.mp hnot_sub
  exact h ⟨c, S, ℓ, hcW, hS.1, hS.2.1, hS.2.2.1, hcS, hnone⟩

/-- `α`-EJR+ implies `α`-EJR whenever `α > 0` or `W.card < |C|`. -/
theorem satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus [DecidableEq C] {α : ℝ} {W : Finset C}
    (hguard : 0 < α ∨ W.card < Fintype.card C) (h : E.SatisfiesAlphaEJRPlus α W) :
    E.SatisfiesAlphaEJR α W := by
  by_cases hpos : 0 < α
  · exact E.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus_of_pos hpos h
  · have hlt : W.card < Fintype.card C := hguard.resolve_left hpos
    by_cases hzero : α = 0
    · subst hzero
      exact (E.not_satisfiesAlphaEJRPlus_zero_of_lt hlt h).elim
    · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzero
      have h0 : E.SatisfiesAlphaEJRPlus 0 W := h.mono (le_of_lt hneg)
      exact (E.not_satisfiesAlphaEJRPlus_zero_of_lt hlt h0).elim

theorem satisfiesAlphaJR_univ_of_pos [DecidableEq C] {α : ℝ} (hα : 0 < α) :
    E.SatisfiesAlphaJR α Finset.univ := by
  intro S hS
  obtain ⟨v, hv⟩ := hS.nonempty hα
  have hne : (E.commonApprovals S).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hS.2.2.2)
  obtain ⟨c, hc⟩ := hne
  refine ⟨v, hv, Finset.card_pos.mpr ⟨c, ?_⟩⟩
  exact Finset.mem_inter.mpr ⟨E.commonApprovals_subset_approvals hv hc, Finset.mem_univ c⟩

theorem satisfiesAlphaEJR_univ_of_pos [DecidableEq C] {α : ℝ} (hα : 0 < α) :
    E.SatisfiesAlphaEJR α Finset.univ := by
  intro ℓ S hS
  obtain ⟨v, hv⟩ := hS.nonempty hα
  refine ⟨v, hv, ?_⟩
  rw [Finset.inter_univ]
  exact le_trans hS.2.2.2 (Finset.card_le_card (E.commonApprovals_subset_approvals hv))

theorem satisfiesAlphaEJRPlus_univ [DecidableEq C] (α : ℝ) :
    E.SatisfiesAlphaEJRPlus α Finset.univ := by
  rintro ⟨c, _, _, hc, _⟩
  exact hc (Finset.mem_univ c)

end CoreLemmas

section AlphaValues

variable {V C : Type*} [Fintype V] [Fintype C] (E : ApprovalElection V C)

/-- The committee `α`-value `α_JR^W(I) := inf { α ≥ 0 | W satisfies α-JR }`. -/
noncomputable def alphaValueJR [DecidableEq C] (W : Finset C) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ E.SatisfiesAlphaJR α W}

/-- The committee `α`-value `α_EJR^W(I) := inf { α ≥ 0 | W satisfies α-EJR }`. -/
noncomputable def alphaValueEJR [DecidableEq C] (W : Finset C) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ E.SatisfiesAlphaEJR α W}

/-- The committee `α`-value `α_EJR+^W(I) := inf { α ≥ 0 | W satisfies α-EJR+ }`. -/
noncomputable def alphaValueEJRPlus [DecidableEq C] (W : Finset C) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ E.SatisfiesAlphaEJRPlus α W}

/-- Maximum number of uncovered voters approving a common candidate outside `W`. -/
def maxUncoveredJR [DecidableEq C] (W : Finset C) : ℕ :=
  (Finset.univ.filter (· ∉ W)).sup
    (fun c ↦ (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card)

/-- Upper-bound characterization of `maxUncoveredJR`. -/
theorem maxUncoveredJR_le_iff [DecidableEq C] {W : Finset C} {m : ℕ} :
    E.maxUncoveredJR W ≤ m ↔
      ∀ c : C, c ∉ W →
        (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card ≤ m := by
  unfold maxUncoveredJR
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Lower-bound witness for `maxUncoveredJR` from any candidate outside `W`. -/
theorem le_maxUncoveredJR_of_notMem [DecidableEq C] {W : Finset C} {c : C} (hc : c ∉ W) :
    (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card ≤
      E.maxUncoveredJR W := by
  unfold maxUncoveredJR
  exact Finset.le_sup
    (f := fun c ↦ (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)

/-- Exact rational expression for `α_JR^W(I)`. -/
def alphaValueJRRat [DecidableEq C] (W : Finset C) : ℚ :=
  (E.maxUncoveredJR W : ℚ) * ((E.size : ℚ) / (Fintype.card V : ℚ))

/-- Closed-form formula for `alphaValueJRRat`. -/
theorem alphaValueJRRat_eq [DecidableEq C] (W : Finset C) :
    E.alphaValueJRRat W = (E.maxUncoveredJR W : ℚ) * ((E.size : ℚ) / (Fintype.card V : ℚ)) := by
  rfl

/-- Exact rational expression for `α_EJR+^W(I)`. -/
def alphaValueEJRPlusRat [DecidableEq C] (W : Finset C) : ℚ :=
  (insert (0 : ℚ) (((Finset.univ.filter (· ∉ W)) ×ˢ Finset.Icc 1 E.size).image
    (fun p ↦ ((Finset.univ.filter
        (fun v ↦ p.1 ∈ E.approvals v ∧ (E.approvals v ∩ W).card < p.2)).card : ℚ) *
      ((E.size : ℚ) / ((p.2 : ℚ) * (Fintype.card V : ℚ)))))).max'
    (Finset.insert_nonempty _ _)

/-- Exact rational expression for `α_EJR^W(I)`. -/
def alphaValueEJRRat [DecidableEq C] (W : Finset C) : ℚ :=
  (insert (0 : ℚ) ((Finset.Icc 1 E.size).biUnion (fun ℓ ↦
    (Finset.univ.powersetCard ℓ).image (fun T ↦
      ((Finset.univ.filter
          (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
        ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))))))).max'
    (Finset.insert_nonempty _ _)

/-- Every positive `alphaValueEJRPlusRat` is attained by a pair `(c, ℓ)` with
`c ∉ W` and `1 ≤ ℓ ≤ k`. -/
theorem exists_pair_alphaValueEJRPlusRat_eq [DecidableEq C] (W : Finset C) :
    E.alphaValueEJRPlusRat W = 0 ∨
      ∃ (c : C) (ℓ : ℕ), c ∉ W ∧ 1 ≤ ℓ ∧ ℓ ≤ E.size ∧
        E.alphaValueEJRPlusRat W =
          ((Finset.univ.filter
              (fun v ↦ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
            ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))) := by
  let S : Finset ℚ := insert (0 : ℚ) (((Finset.univ.filter (· ∉ W)) ×ˢ Finset.Icc 1 E.size).image
    (fun p ↦ ((Finset.univ.filter
        (fun v ↦ p.1 ∈ E.approvals v ∧ (E.approvals v ∩ W).card < p.2)).card : ℚ) *
      ((E.size : ℚ) / ((p.2 : ℚ) * (Fintype.card V : ℚ)))))
  have hmem : E.alphaValueEJRPlusRat W ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | him
  · exact Or.inl h0
  · rcases Finset.mem_image.mp him with ⟨⟨c, ℓ⟩, hp, hpeq⟩
    rcases Finset.mem_product.mp hp with ⟨hc, hℓ⟩
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
    exact Or.inr ⟨c, ℓ, (Finset.mem_filter.mp hc).2, hℓ1, hℓ2, hpeq.symm⟩

/-- Every positive `alphaValueEJRRat` is attained by a level `ℓ ∈ [k]` and `ℓ`-subset `T ⊆ C`. -/
theorem exists_pair_alphaValueEJRRat_eq [DecidableEq C] (W : Finset C) :
    E.alphaValueEJRRat W = 0 ∨
      ∃ (ℓ : ℕ) (T : Finset C), 1 ≤ ℓ ∧ ℓ ≤ E.size ∧ T.card = ℓ ∧
        E.alphaValueEJRRat W =
          ((Finset.univ.filter
              (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
            ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))) := by
  let S : Finset ℚ := insert (0 : ℚ) ((Finset.Icc 1 E.size).biUnion (fun ℓ ↦
    (Finset.univ.powersetCard ℓ).image (fun T ↦
      ((Finset.univ.filter
          (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
        ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))))))
  have hmem : E.alphaValueEJRRat W ∈ S := Finset.max'_mem S (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h0 | hbi
  · exact Or.inl h0
  · rcases Finset.mem_biUnion.mp hbi with ⟨ℓ, hℓ, him⟩
    rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
    rcases Finset.mem_image.mp him with ⟨T, hT, hTeq⟩
    exact Or.inr ⟨ℓ, T, hℓ1, hℓ2, (Finset.mem_powersetCard.mp hT).2, hTeq.symm⟩

/-- Upper-bound characterization of `alphaValueEJRPlusRat`. -/
theorem alphaValueEJRPlusRat_le_iff [DecidableEq C] {W : Finset C} {q : ℚ} (hq : 0 ≤ q) :
    E.alphaValueEJRPlusRat W ≤ q ↔
      ∀ (c : C) (ℓ : ℕ), c ∉ W → 1 ≤ ℓ → ℓ ≤ E.size →
        ((Finset.univ.filter
            (fun v ↦ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
          ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))) ≤ q := by
  unfold alphaValueEJRPlusRat
  rw [Finset.max'_le_iff]
  constructor
  · intro h c ℓ hc hℓ1 hℓ2
    apply h
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(c, ℓ), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, Finset.mem_Icc.mpr ⟨hℓ1, hℓ2⟩⟩, rfl⟩
  · intro h r hr
    rcases Finset.mem_insert.mp hr with rfl | him
    · exact hq
    · rcases Finset.mem_image.mp him with ⟨⟨c, ℓ⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hc, hℓ⟩
      rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
      exact h c ℓ (Finset.mem_filter.mp hc).2 hℓ1 hℓ2

/-- Upper-bound characterization of `alphaValueEJRRat`. -/
theorem alphaValueEJRRat_le_iff [DecidableEq C] {W : Finset C} {q : ℚ} (hq : 0 ≤ q) :
    E.alphaValueEJRRat W ≤ q ↔
      ∀ (ℓ : ℕ) (T : Finset C), 1 ≤ ℓ → ℓ ≤ E.size → T.card = ℓ →
        ((Finset.univ.filter
            (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
          ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ))) ≤ q := by
  unfold alphaValueEJRRat
  rw [Finset.max'_le_iff]
  constructor
  · intro h ℓ T hℓ1 hℓ2 hT
    apply h
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ1, hℓ2⟩,
      Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, rfl⟩⟩
  · intro h r hr
    rcases Finset.mem_insert.mp hr with rfl | hbi
    · exact hq
    · rcases Finset.mem_biUnion.mp hbi with ⟨ℓ, hℓ, him⟩
      rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
      rcases Finset.mem_image.mp him with ⟨T, hT, rfl⟩
      exact h ℓ T hℓ1 hℓ2 (Finset.mem_powersetCard.mp hT).2

private theorem sInf_eq_of_threshold_mono {P : ℝ → Prop} {t : ℝ} (ht : 0 ≤ t)
    (hmono : ∀ ⦃α₁ α₂⦄, α₁ ≤ α₂ → P α₁ → P α₂)
    (hgt : ∀ α, t < α → P α) (hle : ∀ α, 0 < α → α ≤ t → ¬ P α) :
    sInf {α : ℝ | 0 ≤ α ∧ P α} = t := by
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    have hmem : t + ε / 2 ∈ {α : ℝ | 0 ≤ α ∧ P α} :=
      ⟨by linarith, hgt (t + ε / 2) (by linarith)⟩
    have hinf : sInf {α : ℝ | 0 ≤ α ∧ P α} ≤ t + ε / 2 :=
      csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hmem
    linarith
  · apply le_csInf
    · exact ⟨t + 1, by linarith, hgt (t + 1) (by linarith)⟩
    · intro α hα
      by_contra hlt
      push Not at hlt
      by_cases h0 : α = 0
      · subst h0
        exact hle (t / 2) (by linarith) (by linarith) (hmono (by linarith) hα.2)
      · exact hle α (lt_of_le_of_ne hα.1 (Ne.symm h0)) (le_of_lt hlt) hα.2

theorem satisfiesAlphaJR_iff_gt_alphaValueJRRat [DecidableEq C] {W : Finset C} {α : ℝ}
    (hα : 0 < α) :
    E.SatisfiesAlphaJR α W ↔ (E.alphaValueJRRat W : ℝ) < α := by
  have hn : (0 : ℝ) < Fintype.card V := E.numVoters_pos_real
  have hk : (0 : ℝ) < E.size := E.size_pos_real
  have hcast : (E.alphaValueJRRat W : ℝ) =
      (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) := by
    simp [alphaValueJRRat]
  rw [hcast]
  constructor
  · intro hsat
    by_contra hle
    push Not at hle
    have hpos_max : 0 < E.maxUncoveredJR W := by
      by_contra h0
      have hz : E.maxUncoveredJR W = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, Nat.cast_zero, zero_mul] at hle
      linarith
    have hne : (Finset.univ.filter (· ∉ W)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [maxUncoveredJR, hemp] at hpos_max
    obtain ⟨c, _, hceq⟩ := Finset.exists_mem_eq_sup _ hne
      (fun c ↦ (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card)
    let S := Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)
    have hScard : S.card = E.maxUncoveredJR W := by
      simpa [maxUncoveredJR, S] using hceq.symm
    have hcoh : E.IsAlphaCohesive α 1 S := by
      refine ⟨le_rfl, E.size_pos, ?_, ?_⟩
      · rw [Nat.cast_one, mul_one, hScard]
        have hmul : α * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
            ((E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ))) *
              ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt E.hareQuota_pos)
        have hcancel : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) *
            ((Fintype.card V : ℝ) / (E.size : ℝ)) = (E.maxUncoveredJR W : ℝ) := by
          field_simp [ne_of_gt hn, ne_of_gt hk]
        linarith
      · refine Finset.card_pos.mpr ⟨c, ?_⟩
        rw [mem_commonApprovals_iff]
        intro v hv
        exact (Finset.mem_filter.mp hv).2.2
    obtain ⟨v, hv, hcard⟩ := hsat S hcoh
    have hemp : E.approvals v ∩ W = ∅ := (Finset.mem_filter.mp hv).2.1
    rw [hemp, Finset.card_empty] at hcard
    omega
  · intro hgt S hS
    by_contra hnone
    push Not at hnone
    obtain ⟨v₀, hv₀⟩ := hS.nonempty hα
    obtain ⟨c, hcS⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hS.2.2.2)
    have hcW : c ∉ W := by
      intro hcW
      have hmem : c ∈ E.approvals v₀ ∩ W :=
        Finset.mem_inter.mpr ⟨E.commonApprovals_subset_approvals hv₀ hcS, hcW⟩
      have hcard : 1 ≤ (E.approvals v₀ ∩ W).card := Finset.card_pos.mpr ⟨c, hmem⟩
      exact absurd hcard (not_le.mpr (hnone v₀ hv₀))
    have hsub : S ⊆ Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v) := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, (E.mem_commonApprovals_iff.mp hcS) v hv⟩
      exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (hnone v hv))
    have hle_max : S.card ≤ E.maxUncoveredJR W := by
      calc S.card ≤ (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card :=
            Finset.card_le_card hsub
        _ ≤ E.maxUncoveredJR W :=
            Finset.le_sup (f := fun c ↦
              (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcW⟩)
    have hScast : (S.card : ℝ) ≤ (E.maxUncoveredJR W : ℝ) := by exact_mod_cast hle_max
    have h1 : (E.maxUncoveredJR W : ℝ) < α * ((Fintype.card V : ℝ) / (E.size : ℝ)) := by
      have hmul : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) *
          ((Fintype.card V : ℝ) / (E.size : ℝ)) < α * ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
        mul_lt_mul_of_pos_right hgt E.hareQuota_pos
      have hcancel : (E.maxUncoveredJR W : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) *
          ((Fintype.card V : ℝ) / (E.size : ℝ)) = (E.maxUncoveredJR W : ℝ) := by
        field_simp [ne_of_gt hn, ne_of_gt hk]
      linarith
    have hSge : α * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤ (S.card : ℝ) := by
      simpa using hS.2.2.1
    linarith

/-- Exact characterization of `α_JR^W(I)`. -/
theorem alphaValueJR_eq_alphaValueJRRat [DecidableEq C] (W : Finset C) :
    E.alphaValueJR W = (E.alphaValueJRRat W : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (E.alphaValueJRRat W : ℝ) := by
    have hq : (0 : ℚ) ≤ E.alphaValueJRRat W := by
      unfold alphaValueJRRat
      positivity
    exact_mod_cast hq
  exact sInf_eq_of_threshold_mono hnonneg
    (fun _ _ h hW ↦ hW.mono h)
    (fun α hα ↦ (E.satisfiesAlphaJR_iff_gt_alphaValueJRRat (lt_of_le_of_lt hnonneg hα)).mpr hα)
    (fun α hα hle hsat ↦
      not_lt.mpr hle ((E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hα).mp hsat))

theorem satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat [DecidableEq C] {W : Finset C} {α : ℝ}
    (hα : 0 < α) :
    E.SatisfiesAlphaEJRPlus α W ↔ (E.alphaValueEJRPlusRat W : ℝ) < α := by
  have hn : (0 : ℝ) < Fintype.card V := E.numVoters_pos_real
  have hk : (0 : ℝ) < E.size := E.size_pos_real
  constructor
  · intro hsat
    have hmem : ∀ q ∈ insert (0 : ℚ) (((Finset.univ.filter (· ∉ W)) ×ˢ Finset.Icc 1 E.size).image
        (fun p ↦ ((Finset.univ.filter
            (fun v ↦ p.1 ∈ E.approvals v ∧ (E.approvals v ∩ W).card < p.2)).card : ℚ) *
          ((E.size : ℚ) / ((p.2 : ℚ) * (Fintype.card V : ℚ))))), (q : ℝ) < α := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using hα
      · rcases Finset.mem_image.mp hq with ⟨⟨c, ℓ⟩, hmem_p, rfl⟩
        rcases Finset.mem_product.mp hmem_p with ⟨hc, hℓ⟩
        have hcW : c ∉ W := (Finset.mem_filter.mp hc).2
        rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        by_contra hle
        push Not at hle
        let S := Finset.univ.filter (fun v ↦ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)
        apply hsat
        refine ⟨c, S, ℓ, hcW, hℓ1, hℓ2, ?_, ?_, fun v hv ↦ (Finset.mem_filter.mp hv).2.2⟩
        · have hcast : ((((S.card : ℚ) * ((E.size : ℚ) /
              ((ℓ : ℚ) * (Fintype.card V : ℚ))) : ℚ)) : ℝ) =
              (S.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) := by
            push_cast; rfl
          rw [hcast] at hle
          have hmul : α * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ≤
              (S.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
                ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg (le_of_lt hℓpos) (le_of_lt E.hareQuota_pos))
          have hcancel : (S.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
              ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) = (S.card : ℝ) := by
            field_simp [ne_of_gt hn, ne_of_gt hk, ne_of_gt hℓpos]
          linarith
        · rw [mem_commonApprovals_iff]
          intro v hv
          exact (Finset.mem_filter.mp hv).2.1
    exact hmem _ (Finset.max'_mem _ (Finset.insert_nonempty (0 : ℚ) _))
  · intro hgt ⟨c, S, ℓ, hcW, hℓ1, hℓ2, hcard, hcS, hlt⟩
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    let S' := Finset.univ.filter (fun v ↦ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)
    have hsub : S ⊆ S' := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (E.mem_commonApprovals_iff.mp hcS) v hv, hlt v hv⟩
    have hle_S' : (S.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hmem_q : ((S'.card : ℚ) * ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))) ∈
        insert (0 : ℚ) (((Finset.univ.filter (· ∉ W)) ×ˢ Finset.Icc 1 E.size).image
          (fun p ↦ ((Finset.univ.filter
              (fun v ↦ p.1 ∈ E.approvals v ∧ (E.approvals v ∩ W).card < p.2)).card : ℚ) *
            ((E.size : ℚ) / ((p.2 : ℚ) * (Fintype.card V : ℚ))))) := by
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨(c, ℓ), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcW⟩, Finset.mem_Icc.mpr ⟨hℓ1, hℓ2⟩⟩, rfl⟩
    have hle_max : (((S'.card : ℚ) * ((E.size : ℚ) /
          ((ℓ : ℚ) * (Fintype.card V : ℚ))) : ℚ) : ℝ) ≤
        (E.alphaValueEJRPlusRat W : ℝ) := by
      unfold alphaValueEJRPlusRat
      exact_mod_cast Finset.le_max' _ _ hmem_q
    have hlt_α : (S'.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) < α := by
      have h := lt_of_le_of_lt hle_max hgt
      simpa using h
    have hmul : (S'.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
        ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) <
        α * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
      mul_lt_mul_of_pos_right hlt_α (mul_pos hℓpos E.hareQuota_pos)
    have hcancel : (S'.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
        ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) = (S'.card : ℝ) := by
      field_simp [ne_of_gt hn, ne_of_gt hk, ne_of_gt hℓpos]
    linarith

/-- Exact characterization of `α_EJR+^W(I)`. -/
theorem alphaValueEJRPlus_eq_alphaValueEJRPlusRat [DecidableEq C] (W : Finset C) :
    E.alphaValueEJRPlus W = (E.alphaValueEJRPlusRat W : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (E.alphaValueEJRPlusRat W : ℝ) := by
    have h0 : (0 : ℚ) ≤ E.alphaValueEJRPlusRat W :=
      Finset.le_max' _ (0 : ℚ) (Finset.mem_insert_self _ _)
    exact_mod_cast h0
  exact sInf_eq_of_threshold_mono hnonneg
    (fun _ _ h hW ↦ hW.mono h)
    (fun α hα ↦ (E.satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat
      (lt_of_le_of_lt hnonneg hα)).mpr hα)
    (fun α hα hle hsat ↦
      not_lt.mpr hle ((E.satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat hα).mp hsat))

theorem satisfiesAlphaEJR_iff_gt_alphaValueEJRRat [DecidableEq C] {W : Finset C} {α : ℝ}
    (hα : 0 < α) :
    E.SatisfiesAlphaEJR α W ↔ (E.alphaValueEJRRat W : ℝ) < α := by
  have hn : (0 : ℝ) < Fintype.card V := E.numVoters_pos_real
  have hk : (0 : ℝ) < E.size := E.size_pos_real
  constructor
  · intro hsat
    have hmem : ∀ q ∈ insert (0 : ℚ) ((Finset.Icc 1 E.size).biUnion (fun ℓ ↦
        (Finset.univ.powersetCard ℓ).image (fun T ↦
          ((Finset.univ.filter
              (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
            ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))))), (q : ℝ) < α := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using hα
      · rcases Finset.mem_biUnion.mp hq with ⟨ℓ, hℓ, hq'⟩
        rcases Finset.mem_Icc.mp hℓ with ⟨hℓ1, hℓ2⟩
        rcases Finset.mem_image.mp hq' with ⟨T, hT, rfl⟩
        have hTcard : T.card = ℓ := (Finset.mem_powersetCard.mp hT).2
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
        by_contra hle
        push Not at hle
        let S := Finset.univ.filter (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)
        have hcoh : E.IsAlphaCohesive α ℓ S := by
          refine ⟨hℓ1, hℓ2, ?_, ?_⟩
          · have hcast : ((((S.card : ℚ) * ((E.size : ℚ) /
                ((ℓ : ℚ) * (Fintype.card V : ℚ))) : ℚ)) : ℝ) =
                (S.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) := by
              push_cast; rfl
            rw [hcast] at hle
            have hmul : α * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ≤
                (S.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
                  ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
              mul_le_mul_of_nonneg_right hle
                (mul_nonneg (le_of_lt hℓpos) (le_of_lt E.hareQuota_pos))
            have hcancel : (S.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
                ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) = (S.card : ℝ) := by
              field_simp [ne_of_gt hn, ne_of_gt hk, ne_of_gt hℓpos]
            linarith
          · have hTsub : T ⊆ E.commonApprovals S := by
              intro c hc
              rw [mem_commonApprovals_iff]
              intro v hv
              exact (Finset.mem_filter.mp hv).2.1 hc
            exact hTcard ▸ Finset.card_le_card hTsub
        obtain ⟨v, hv, hvcard⟩ := hsat ℓ S hcoh
        have hlt_v : (E.approvals v ∩ W).card < ℓ := (Finset.mem_filter.mp hv).2.2
        omega
    exact hmem _ (Finset.max'_mem _ (Finset.insert_nonempty (0 : ℚ) _))
  · intro hgt ℓ S hS
    by_contra hnone
    push Not at hnone
    have hℓ1 : 1 ≤ ℓ := hS.1
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hS.2.2.2
    let S' := Finset.univ.filter (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)
    have hSsub : S ⊆ S' := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        hTsub.trans (E.commonApprovals_subset_approvals hv), hnone v hv⟩
    have hle_S' : (S.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast Finset.card_le_card hSsub
    have hmem_q : ((S'.card : ℚ) * ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))) ∈
        insert (0 : ℚ) ((Finset.Icc 1 E.size).biUnion (fun ℓ ↦
          (Finset.univ.powersetCard ℓ).image (fun T ↦
            ((Finset.univ.filter
                (fun v ↦ T ⊆ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℚ) *
              ((E.size : ℚ) / ((ℓ : ℚ) * (Fintype.card V : ℚ)))))) := by
      apply Finset.mem_insert_of_mem
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hS.1, hS.2.1⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
        rfl⟩
    have hle_max : (((S'.card : ℚ) * ((E.size : ℚ) /
          ((ℓ : ℚ) * (Fintype.card V : ℚ))) : ℚ) : ℝ) ≤
        (E.alphaValueEJRRat W : ℝ) := by
      unfold alphaValueEJRRat
      exact_mod_cast Finset.le_max' _ _ hmem_q
    have hlt_α : (S'.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) < α := by
      simpa using lt_of_le_of_lt hle_max hgt
    have hmul : (S'.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
        ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) <
        α * ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
      mul_lt_mul_of_pos_right hlt_α (mul_pos hℓpos E.hareQuota_pos)
    have hcancel : (S'.card : ℝ) * ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) *
        ((ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) = (S'.card : ℝ) := by
      field_simp [ne_of_gt hn, ne_of_gt hk, ne_of_gt hℓpos]
    linarith [hS.2.2.1]

/-- Exact characterization of `α_EJR^W(I)`. -/
theorem alphaValueEJR_eq_alphaValueEJRRat [DecidableEq C] (W : Finset C) :
    E.alphaValueEJR W = (E.alphaValueEJRRat W : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (E.alphaValueEJRRat W : ℝ) := by
    have h0 : (0 : ℚ) ≤ E.alphaValueEJRRat W :=
      Finset.le_max' _ (0 : ℚ) (Finset.mem_insert_self _ _)
    exact_mod_cast h0
  exact sInf_eq_of_threshold_mono hnonneg
    (fun _ _ h hW ↦ hW.mono h)
    (fun α hα ↦ (E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat
      (lt_of_le_of_lt hnonneg hα)).mpr hα)
    (fun α hα hle hsat ↦
      not_lt.mpr hle ((E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hα).mp hsat))

theorem alphaValueJR_nonneg [DecidableEq C] (W : Finset C) : 0 ≤ E.alphaValueJR W := by
  rw [E.alphaValueJR_eq_alphaValueJRRat]
  have h0 : (0 : ℚ) ≤ E.alphaValueJRRat W := by unfold alphaValueJRRat; positivity
  exact_mod_cast h0

theorem alphaValueEJR_nonneg [DecidableEq C] (W : Finset C) : 0 ≤ E.alphaValueEJR W := by
  rw [E.alphaValueEJR_eq_alphaValueEJRRat]
  exact_mod_cast (Finset.le_max' _ (0 : ℚ) (Finset.mem_insert_self _ _))

theorem alphaValueEJRPlus_nonneg [DecidableEq C] (W : Finset C) : 0 ≤ E.alphaValueEJRPlus W := by
  rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat]
  exact_mod_cast (Finset.le_max' _ (0 : ℚ) (Finset.mem_insert_self _ _))

theorem alphaValueJR_le_alphaValueEJR [DecidableEq C] (W : Finset C) :
    E.alphaValueJR W ≤ E.alphaValueEJR W := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hpos : 0 < E.alphaValueEJR W + ε / 2 := by linarith [E.alphaValueEJR_nonneg W]
  have hsat : E.SatisfiesAlphaEJR (E.alphaValueEJR W + ε / 2) W := by
    rw [E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hpos, ← E.alphaValueEJR_eq_alphaValueEJRRat]
    linarith
  have hjr := E.satisfiesAlphaJR_of_satisfiesAlphaEJR hsat
  rw [E.satisfiesAlphaJR_iff_gt_alphaValueJRRat hpos, ← E.alphaValueJR_eq_alphaValueJRRat] at hjr
  linarith

theorem alphaValueEJR_le_alphaValueEJRPlus [DecidableEq C] (W : Finset C) :
    E.alphaValueEJR W ≤ E.alphaValueEJRPlus W := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hpos : 0 < E.alphaValueEJRPlus W + ε / 2 := by linarith [E.alphaValueEJRPlus_nonneg W]
  have hsat : E.SatisfiesAlphaEJRPlus (E.alphaValueEJRPlus W + ε / 2) W := by
    rw [E.satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat hpos,
      ← E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat]
    linarith
  have hejr := E.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus_of_pos hpos hsat
  rw [E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hpos,
    ← E.alphaValueEJR_eq_alphaValueEJRRat] at hejr
  linarith

/-- Minimum achievable `α`-value for JR over all size-`k` committees. -/
def optAlphaJRRat [DecidableEq C] : ℚ :=
  (E.committees.image E.alphaValueJRRat).min' (E.committees_nonempty.image _)

/-- Minimum achievable `α`-value for EJR over all size-`k` committees. -/
def optAlphaEJRRat [DecidableEq C] : ℚ :=
  (E.committees.image E.alphaValueEJRRat).min' (E.committees_nonempty.image _)

/-- Minimum achievable `α`-value for EJR+ over all size-`k` committees. -/
def optAlphaEJRPlusRat [DecidableEq C] : ℚ :=
  (E.committees.image E.alphaValueEJRPlusRat).min' (E.committees_nonempty.image _)

/-- Minimum achievable real `α`-value `α_JR^*(I)`. -/
noncomputable def optAlphaJR [DecidableEq C] : ℝ := (E.optAlphaJRRat : ℝ)

theorem optAlphaJR_eq_ratCast [DecidableEq C] : E.optAlphaJR = (E.optAlphaJRRat : ℝ) := by rfl

/-- Minimum achievable real `α`-value `α_EJR^*(I)`. -/
noncomputable def optAlphaEJR [DecidableEq C] : ℝ := (E.optAlphaEJRRat : ℝ)

theorem optAlphaEJR_eq_ratCast [DecidableEq C] : E.optAlphaEJR = (E.optAlphaEJRRat : ℝ) := by rfl

/-- Minimum achievable real `α`-value `α_EJR+^*(I)`. -/
noncomputable def optAlphaEJRPlus [DecidableEq C] : ℝ := (E.optAlphaEJRPlusRat : ℝ)

theorem optAlphaEJRPlus_eq_ratCast [DecidableEq C] :
    E.optAlphaEJRPlus = (E.optAlphaEJRPlusRat : ℝ) := by rfl

theorem optAlphaJR_le [DecidableEq C] {W : Finset C} (hW : W.card = E.size) :
    E.optAlphaJR ≤ E.alphaValueJR W := by
  rw [optAlphaJR, E.alphaValueJR_eq_alphaValueJRRat]
  exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ (E.mem_committees_iff.mpr hW))

theorem exists_committee_alphaValueJR_eq_optAlphaJR [DecidableEq C] :
    ∃ W : Finset C, W.card = E.size ∧ E.alphaValueJR W = E.optAlphaJR := by
  have hmem := Finset.min'_mem (E.committees.image E.alphaValueJRRat)
    (E.committees_nonempty.image _)
  obtain ⟨W, hW, hWeq⟩ := Finset.mem_image.mp hmem
  refine ⟨W, E.mem_committees_iff.mp hW, ?_⟩
  rw [E.alphaValueJR_eq_alphaValueJRRat, optAlphaJR, optAlphaJRRat, hWeq]

theorem optAlphaEJR_le [DecidableEq C] {W : Finset C} (hW : W.card = E.size) :
    E.optAlphaEJR ≤ E.alphaValueEJR W := by
  rw [optAlphaEJR, E.alphaValueEJR_eq_alphaValueEJRRat]
  exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ (E.mem_committees_iff.mpr hW))

theorem exists_committee_alphaValueEJR_eq_optAlphaEJR [DecidableEq C] :
    ∃ W : Finset C, W.card = E.size ∧ E.alphaValueEJR W = E.optAlphaEJR := by
  have hmem := Finset.min'_mem (E.committees.image E.alphaValueEJRRat)
    (E.committees_nonempty.image _)
  obtain ⟨W, hW, hWeq⟩ := Finset.mem_image.mp hmem
  refine ⟨W, E.mem_committees_iff.mp hW, ?_⟩
  rw [E.alphaValueEJR_eq_alphaValueEJRRat, optAlphaEJR, optAlphaEJRRat, hWeq]

theorem optAlphaEJRPlus_le [DecidableEq C] {W : Finset C} (hW : W.card = E.size) :
    E.optAlphaEJRPlus ≤ E.alphaValueEJRPlus W := by
  rw [optAlphaEJRPlus, E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat]
  exact_mod_cast Finset.min'_le _ _ (Finset.mem_image_of_mem _ (E.mem_committees_iff.mpr hW))

theorem exists_committee_alphaValueEJRPlus_eq_optAlphaEJRPlus [DecidableEq C] :
    ∃ W : Finset C, W.card = E.size ∧ E.alphaValueEJRPlus W = E.optAlphaEJRPlus := by
  have hmem := Finset.min'_mem (E.committees.image E.alphaValueEJRPlusRat)
    (E.committees_nonempty.image _)
  obtain ⟨W, hW, hWeq⟩ := Finset.mem_image.mp hmem
  refine ⟨W, E.mem_committees_iff.mp hW, ?_⟩
  rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat, optAlphaEJRPlus, optAlphaEJRPlusRat, hWeq]

theorem optAlphaJR_nonneg [DecidableEq C] : 0 ≤ E.optAlphaJR := by
  obtain ⟨W, _, hW⟩ := E.exists_committee_alphaValueJR_eq_optAlphaJR
  exact hW ▸ E.alphaValueJR_nonneg W

theorem optAlphaEJR_nonneg [DecidableEq C] : 0 ≤ E.optAlphaEJR := by
  obtain ⟨W, _, hW⟩ := E.exists_committee_alphaValueEJR_eq_optAlphaEJR
  exact hW ▸ E.alphaValueEJR_nonneg W

theorem optAlphaEJRPlus_nonneg [DecidableEq C] : 0 ≤ E.optAlphaEJRPlus := by
  obtain ⟨W, _, hW⟩ := E.exists_committee_alphaValueEJRPlus_eq_optAlphaEJRPlus
  exact hW ▸ E.alphaValueEJRPlus_nonneg W

theorem optAlphaJR_le_optAlphaEJR [DecidableEq C] : E.optAlphaJR ≤ E.optAlphaEJR := by
  obtain ⟨W, hW, hEq⟩ := E.exists_committee_alphaValueEJR_eq_optAlphaEJR
  exact le_trans (E.optAlphaJR_le hW) (hEq ▸ E.alphaValueJR_le_alphaValueEJR W)

theorem optAlphaEJR_le_optAlphaEJRPlus [DecidableEq C] : E.optAlphaEJR ≤ E.optAlphaEJRPlus := by
  obtain ⟨W, hW, hEq⟩ := E.exists_committee_alphaValueEJRPlus_eq_optAlphaEJRPlus
  exact le_trans (E.optAlphaEJR_le hW) (hEq ▸ E.alphaValueEJR_le_alphaValueEJRPlus W)

end AlphaValues

section DroopExistence

variable {V C : Type*} [Fintype V] [Fintype C] (E : ApprovalElection V C)

/-- Active supporters `N(c) = {v ∈ N_c | |A_v ∩ W| < ℓ}` for a candidate `c` at level `ℓ`. -/
def activeSupporters [DecidableEq C] (W : Finset C) (ℓ : ℕ) (c : C) : Finset V :=
  Finset.univ.filter (fun v ↦ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)

theorem mem_activeSupporters_iff [DecidableEq C] {W : Finset C} {ℓ : ℕ} {c : C} {v : V} :
    v ∈ E.activeSupporters W ℓ c ↔ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ := by
  simp [activeSupporters]

theorem activeSupporters_subset_supporters [DecidableEq C] (W : Finset C) (ℓ : ℕ) (c : C) :
    E.activeSupporters W ℓ c ⊆ E.supporters c := by
  intro v hv
  exact E.mem_supporters_iff.mpr (E.mem_activeSupporters_iff.mp hv).1

theorem card_activeSupporters_le_supporters [DecidableEq C] (W : Finset C) (ℓ : ℕ) (c : C) :
    (E.activeSupporters W ℓ c).card ≤ (E.supporters c).card :=
  Finset.card_le_card (E.activeSupporters_subset_supporters W ℓ c)

/-- Price-charged state during GJCR execution: current committee `W` and voter price `price`. -/
private structure GJCRState (V C : Type*) where
  committee : Finset C
  price : V → ℝ

/-- Single level-`ℓ` greedy loop of GJCR with quota factor `α`. -/
private noncomputable def gjcrLevelLoop [DecidableEq V] [DecidableEq C] (α : ℝ) (ℓ : ℕ) :
    ℕ → GJCRState V C → GJCRState V C
  | 0, st => st
  | fuel + 1, st =>
      let eligible := Finset.univ.filter (fun c ↦
        c ∉ st.committee ∧
          α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
            ((E.activeSupporters st.committee ℓ c).card : ℝ))
      if hne : eligible.Nonempty then
        let c := Classical.choose hne
        let Nc := E.activeSupporters st.committee ℓ c
        gjcrLevelLoop α ℓ fuel
          ⟨insert c st.committee,
            fun v ↦ if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v⟩
      else st

/-- Run GJCR down from level `ℓ` to `1`. -/
private noncomputable def gjcrLevels [DecidableEq V] [DecidableEq C] (α : ℝ) :
    ℕ → GJCRState V C → GJCRState V C
  | 0, st => st
  | ℓ + 1, st =>
      gjcrLevels α ℓ (E.gjcrLevelLoop α (ℓ + 1) (Fintype.card C + 1) st)

/-- Pricing invariant for GJCR. -/
private def GJCRInv [DecidableEq C] (α : ℝ) (curLevel : ℕ) (st : GJCRState V C) : Prop :=
  (∑ v : V, st.price v = (st.committee.card : ℝ)) ∧
  (∀ v : V, 0 ≤ st.price v) ∧
  (∀ v : V, ∃ r : ℕ, r ≤ (E.approvals v ∩ st.committee).card ∧
    (r = 0 → st.price v = 0) ∧
    (∀ m : ℕ, 0 < r → r ≤ m → m ≤ curLevel →
      st.price v ≤ (r : ℝ) / (α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))))) ∧
  (∀ v : V, curLevel < (E.approvals v ∩ st.committee).card →
    st.price v ≤ (E.size : ℝ) / (α * (Fintype.card V : ℝ))) ∧
  (∀ ℓ : ℕ, curLevel < ℓ → ℓ ≤ E.size →
    ∀ c : C, c ∉ st.committee →
      ((E.activeSupporters st.committee ℓ c).card : ℝ) <
        α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)))

private theorem gjcrLevelLoop_step_inv [DecidableEq V] [DecidableEq C] {α : ℝ} (hα : 0 < α) {ℓ : ℕ}
    (hℓpos : 0 < ℓ) {st : GJCRState V C} (hinv : E.GJCRInv α ℓ st)
    {c : C} (hcW : c ∉ st.committee)
    (hcard : α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
      ((E.activeSupporters st.committee ℓ c).card : ℝ)) :
    let Nc := E.activeSupporters st.committee ℓ c
    let st' : GJCRState V C :=
      ⟨insert c st.committee,
        fun v ↦ if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v⟩
    E.GJCRInv α ℓ st' := by
  intro Nc st'
  rcases hinv with ⟨hsum, hnonneg, hlow, hhigh, hdone⟩
  have hqpos : 0 < α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
    mul_pos (mul_pos hα (Nat.cast_pos.mpr hℓpos)) E.hareQuota_pos
  have hNc_pos : (0 : ℝ) < (Nc.card : ℝ) := lt_of_lt_of_le hqpos hcard
  have hNc_ne : (Nc.card : ℝ) ≠ 0 := ne_of_gt hNc_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum_ite : ∑ v : V, (if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v) =
        (∑ v : V, st.price v) + ∑ v : V, (if v ∈ Nc then 1 / (Nc.card : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [show ∑ v : V, st'.price v =
      ∑ v : V, (if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v) from rfl,
      hsum_ite, hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel hNc_ne, Finset.card_insert_of_notMem hcW, Nat.cast_add, Nat.cast_one]
  · intro v
    change 0 ≤ if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v
    split_ifs
    · exact add_nonneg (hnonneg v) (div_nonneg zero_le_one (le_of_lt hNc_pos))
    · exact hnonneg v
  · intro v
    by_cases hv : v ∈ Nc
    · have hmem : c ∈ E.approvals v := (Finset.mem_filter.mp hv).2.1
      have hlt : (E.approvals v ∩ st.committee).card < ℓ := (Finset.mem_filter.mp hv).2.2
      obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
      have hcard_ins : (E.approvals v ∩ insert c st.committee).card =
          (E.approvals v ∩ st.committee).card + 1 := by
        rw [Finset.inter_insert_of_mem hmem, Finset.card_insert_of_notMem]
        intro hmem'
        exact hcW (Finset.mem_inter.mp hmem').2
      refine ⟨r + 1, by dsimp only [st']; omega, fun h ↦ by omega, fun m _ hrm hmℓ ↦ ?_⟩
      have hstep : 1 / (Nc.card : ℝ) ≤
          1 / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
        one_div_le_one_div_of_le hqpos hcard
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hqm_pos : 0 < α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
        mul_pos (mul_pos hα hmpos) E.hareQuota_pos
      have hqm_le : α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
          α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) := by
        have hmℓ' : (m : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hmℓ
        have h1 : α * (m : ℝ) ≤ α * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hmℓ' (le_of_lt hα)
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt E.hareQuota_pos)
      have hstep' : 1 / (Nc.card : ℝ) ≤
          1 / (α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
        le_trans hstep (one_div_le_one_div_of_le hqm_pos hqm_le)
      change (if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v) ≤ _
      simp only [hv, ↓reduceIte]
      by_cases hr_zero : r = 0
      · rw [hr0 hr_zero, hr_zero, zero_add]
        simpa using hstep'
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr_zero
        have hprev := hrbd m hrpos (by omega) hmℓ
        have hadd := add_le_add hprev hstep'
        have hEq : (r : ℝ) / (α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) +
            1 / (α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) =
            ((r + 1 : ℕ) : ℝ) / (α * (m : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) := by
          push_cast; ring
        linarith
    · obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
      refine ⟨r, le_trans hrle (Finset.card_le_card
        (Finset.inter_subset_inter_left (Finset.subset_insert c st.committee))), ?_, ?_⟩
      · intro h
        change (if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v) = 0
        simp only [hv, ↓reduceIte]
        exact hr0 h
      · intro m hrpos hrm hmℓ
        change (if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v) ≤ _
        simp only [hv, ↓reduceIte]
        exact hrbd m hrpos hrm hmℓ
  · intro v hgt
    change (if v ∈ Nc then st.price v + 1 / (Nc.card : ℝ) else st.price v) ≤ _
    by_cases hv : v ∈ Nc
    · have hlt : (E.approvals v ∩ st.committee).card < ℓ := (Finset.mem_filter.mp hv).2.2
      have hmem : c ∈ E.approvals v := (Finset.mem_filter.mp hv).2.1
      have hcard_ins : (E.approvals v ∩ insert c st.committee).card =
          (E.approvals v ∩ st.committee).card + 1 := by
        rw [Finset.inter_insert_of_mem hmem, Finset.card_insert_of_notMem]
        intro hmem'
        exact hcW (Finset.mem_inter.mp hmem').2
      dsimp only [st'] at hgt
      omega
    · simp only [hv, ↓reduceIte]
      by_cases hgt_old : ℓ < (E.approvals v ∩ st.committee).card
      · exact hhigh v hgt_old
      · obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
        have hr_le_ℓ : r ≤ ℓ := by omega
        by_cases hr_zero : r = 0
        · rw [hr0 hr_zero]
          exact div_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (le_of_lt hα) (Nat.cast_nonneg _))
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr_zero
          have h := hrbd ℓ hrpos hr_le_ℓ le_rfl
          have hle1 : (r : ℝ) / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ≤
              (ℓ : ℝ) / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hr_le_ℓ) (le_of_lt hqpos)
          have hEq : (ℓ : ℝ) / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) =
              (E.size : ℝ) / (α * (Fintype.card V : ℝ)) := by
            have hℓr : (ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hℓpos)
            have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
            have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
            field_simp [hℓr, hnr, hkr, ne_of_gt hα]
          linarith
  · intro ℓ' hℓ' hℓ'k c' hc'
    have hc'W : c' ∉ st.committee := fun h ↦ hc' (Finset.mem_insert_of_mem h)
    have hsub : E.activeSupporters (insert c st.committee) ℓ' c' ⊆
        E.activeSupporters st.committee ℓ' c' := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hmem, hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem,
        lt_of_le_of_lt (Finset.card_le_card
          (Finset.inter_subset_inter_left (Finset.subset_insert c st.committee))) hlt⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hdone ℓ' hℓ' hℓ'k c' hc'W)

private theorem gjcrLevelLoop_inv [DecidableEq V] [DecidableEq C] {α : ℝ} (hα : 0 < α) {ℓ : ℕ}
    (hℓpos : 0 < ℓ) (hℓle : ℓ ≤ E.size) :
    ∀ (fuel : ℕ) (st : GJCRState V C),
      E.GJCRInv α ℓ st →
      Fintype.card C - st.committee.card < fuel →
      E.GJCRInv α (ℓ - 1) (E.gjcrLevelLoop α ℓ fuel st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st _ hfuel
    omega
  | succ fuel ih =>
    intro st hinv hfuel
    unfold gjcrLevelLoop
    dsimp only
    split_ifs with hne
    · let c := Classical.choose hne
      have hc_spec := Classical.choose_spec hne
      have hcW : c ∉ st.committee := (Finset.mem_filter.mp hc_spec).2.1
      have hcard : α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
          ((E.activeSupporters st.committee ℓ c).card : ℝ) := (Finset.mem_filter.mp hc_spec).2.2
      have hinv' := E.gjcrLevelLoop_step_inv hα hℓpos hinv hcW hcard
      have hcard_lt : (insert c st.committee).card = st.committee.card + 1 :=
        Finset.card_insert_of_notMem hcW
      have hle_univ : (insert c st.committee).card ≤ Fintype.card C := by
        simpa [Finset.card_univ] using Finset.card_le_univ (insert c st.committee)
      exact ih _ hinv' (by dsimp only [c] at hcard_lt hle_univ ⊢; omega)
    · rcases hinv with ⟨hsum, hnonneg, hlow, hhigh, hdone⟩
      refine ⟨hsum, hnonneg, ?_, ?_, ?_⟩
      · intro v
        obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
        exact ⟨r, hrle, hr0, fun m hrpos hrm hm ↦ hrbd m hrpos hrm (by omega)⟩
      · intro v hgt
        by_cases hgt' : ℓ < (E.approvals v ∩ st.committee).card
        · exact hhigh v hgt'
        · obtain ⟨r, hrle, hr0, hrbd⟩ := hlow v
          by_cases hr_zero : r = 0
          · rw [hr0 hr_zero]
            exact div_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (le_of_lt hα) (Nat.cast_nonneg _))
          · have hrpos : 0 < r := Nat.pos_of_ne_zero hr_zero
            have hr_le_ℓ : r ≤ ℓ := by omega
            have hqpos : 0 < α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) :=
              mul_pos (mul_pos hα (Nat.cast_pos.mpr hℓpos)) E.hareQuota_pos
            have h := hrbd ℓ hrpos hr_le_ℓ le_rfl
            have hle1 : (r : ℝ) / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ≤
                (ℓ : ℝ) / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hr_le_ℓ) (le_of_lt hqpos)
            have hEq : (ℓ : ℝ) / (α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) =
                (E.size : ℝ) / (α * (Fintype.card V : ℝ)) := by
              have hℓr : (ℓ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hℓpos)
              have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
              have hkr : (E.size : ℝ) ≠ 0 := ne_of_gt E.size_pos_real
              field_simp [hℓr, hnr, hkr, ne_of_gt hα]
            linarith
      · intro ℓ' hℓ' hℓ'k c hcW
        by_cases hℓ'gt : ℓ < ℓ'
        · exact hdone ℓ' hℓ'gt hℓ'k c hcW
        · have hℓ'eq : ℓ' = ℓ := by omega
          subst hℓ'eq
          by_contra hge
          push Not at hge
          exact hne ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcW, hge⟩⟩

private theorem gjcrLevels_inv [DecidableEq V] [DecidableEq C] {α : ℝ} (hα : 0 < α) :
    ∀ (ℓ : ℕ) (st : GJCRState V C),
      ℓ ≤ E.size → E.GJCRInv α ℓ st → E.GJCRInv α 0 (E.gjcrLevels α ℓ st) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro st _ hinv
    exact hinv
  | succ ℓ ih =>
    intro st hℓ hinv
    unfold gjcrLevels
    have hstep := E.gjcrLevelLoop_inv hα (Nat.succ_pos ℓ) hℓ (Fintype.card C + 1) st hinv
      (by omega)
    simpa only [Nat.add_sub_cancel] using ih _ (by omega) hstep

/-- **Droop-quota existence theorem** (Casey, Elkind, Lackner 2025; Brill and Peters 2023):
for every approval election instance and every `α > k / (k + 1)`, there exists a committee `W`
of size `k` satisfying `α`-EJR+. -/
theorem exists_committee_satisfiesAlphaEJRPlus_of_droop [DecidableEq C] {α : ℝ}
    (hα : (E.size : ℝ) / ((E.size : ℝ) + 1) < α) :
    ∃ W : Finset C, W.card = E.size ∧ E.SatisfiesAlphaEJRPlus α W := by
  classical
  have hkpos : (0 : ℝ) < (E.size : ℝ) := E.size_pos_real
  have hαpos : 0 < α := lt_trans (div_pos hkpos (by linarith)) hα
  let st₀ : GJCRState V C := ⟨∅, fun _ ↦ 0⟩
  have hinv₀ : E.GJCRInv α E.size st₀ := by
    refine ⟨by simp [st₀], fun _ ↦ le_rfl, fun _ ↦ ⟨0, Nat.zero_le _, fun _ ↦ rfl,
      fun _ h ↦ (Nat.lt_irrefl 0 h).elim⟩,
      fun v h ↦ by simp [st₀] at h,
      fun ℓ h1 h2 ↦ by omega⟩
  have hinv_final := E.gjcrLevels_inv hαpos E.size st₀ le_rfl hinv₀
  let W₀ := (E.gjcrLevels α E.size st₀).committee
  have hW₀_ejr : E.SatisfiesAlphaEJRPlus α W₀ := by
    rintro ⟨c, S, ℓ, hcW, hℓ1, hℓ2, hcard, hcS, hlt⟩
    have hsub : S ⊆ E.activeSupporters W₀ ℓ c := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (E.mem_commonApprovals_iff.mp hcS) v hv, hlt v hv⟩
    have hle : (S.card : ℝ) ≤ ((E.activeSupporters W₀ ℓ c).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hlt_done := hinv_final.2.2.2.2 ℓ (by omega) hℓ2 c hcW
    linarith
  have hW₀_card : W₀.card ≤ E.size := by
    have hsum := hinv_final.1
    have hprice : ∀ v : V, (E.gjcrLevels α E.size st₀).price v ≤
        (E.size : ℝ) / (α * (Fintype.card V : ℝ)) := by
      intro v
      by_cases hv : 0 < (E.approvals v ∩ W₀).card
      · exact hinv_final.2.2.2.1 v hv
      · obtain ⟨r, hrle, hr0, _⟩ := hinv_final.2.2.1 v
        have hr_zero : r = 0 := by
          dsimp only [W₀] at hv
          omega
        rw [hr0 hr_zero]
        exact div_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (le_of_lt hαpos) (Nat.cast_nonneg _))
    have hsum_le : (W₀.card : ℝ) ≤
        (Fintype.card V : ℝ) * ((E.size : ℝ) / (α * (Fintype.card V : ℝ))) := by
      rw [← hsum]
      calc ∑ v : V, (E.gjcrLevels α E.size st₀).price v
          ≤ ∑ _v : V, ((E.size : ℝ) / (α * (Fintype.card V : ℝ))) :=
            Finset.sum_le_sum fun v _ ↦ hprice v
        _ = (Fintype.card V : ℝ) * ((E.size : ℝ) / (α * (Fintype.card V : ℝ))) := by
            simp
    have hlt_k1 : (Fintype.card V : ℝ) * ((E.size : ℝ) / (α * (Fintype.card V : ℝ))) <
        (E.size : ℝ) + 1 := by
      have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
      have hcancel : (Fintype.card V : ℝ) * ((E.size : ℝ) / (α * (Fintype.card V : ℝ))) =
          (E.size : ℝ) / α := by
        field_simp [hnr, ne_of_gt hαpos]
      rw [hcancel, div_lt_iff₀ hαpos]
      have hmul := (div_lt_iff₀ (show (0 : ℝ) < (E.size : ℝ) + 1 by linarith)).mp hα
      linarith
    have hcard_lt : (W₀.card : ℝ) < (E.size : ℝ) + 1 := lt_of_le_of_lt hsum_le hlt_k1
    have hcard_nat : W₀.card < E.size + 1 := by exact_mod_cast hcard_lt
    omega
  obtain ⟨W, hW₀sub, _, hWcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ W₀) hW₀_card (by simpa [Finset.card_univ] using E.size_le)
  exact ⟨W, hWcard, hW₀_ejr.subset hW₀sub⟩

/-- Corollary: `α_EJR+^*(I) ≤ k / (k + 1)` for every approval election instance. -/
theorem optAlphaEJRPlus_le_droop [DecidableEq C] :
    E.optAlphaEJRPlus ≤ (E.size : ℝ) / ((E.size : ℝ) + 1) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨W, hWcard, hWejr⟩ := E.exists_committee_satisfiesAlphaEJRPlus_of_droop
    (α := (E.size : ℝ) / ((E.size : ℝ) + 1) + ε / 2) (by linarith)
  have hαpos : 0 < (E.size : ℝ) / ((E.size : ℝ) + 1) + ε / 2 := by
    have hk : (0 : ℝ) < E.size := E.size_pos_real
    linarith [div_pos hk (show (0 : ℝ) < (E.size : ℝ) + 1 by linarith)]
  have hlt : E.alphaValueEJRPlus W < (E.size : ℝ) / ((E.size : ℝ) + 1) + ε / 2 := by
    rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat,
      ← E.satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat hαpos]
    exact hWejr
  linarith [E.optAlphaEJRPlus_le hWcard]

theorem optAlphaEJR_le_droop [DecidableEq C] :
    E.optAlphaEJR ≤ (E.size : ℝ) / ((E.size : ℝ) + 1) :=
  le_trans E.optAlphaEJR_le_optAlphaEJRPlus E.optAlphaEJRPlus_le_droop

theorem optAlphaJR_le_droop [DecidableEq C] :
    E.optAlphaJR ≤ (E.size : ℝ) / ((E.size : ℝ) + 1) :=
  le_trans E.optAlphaJR_le_optAlphaEJR E.optAlphaEJR_le_droop

end DroopExistence

section RestrictedDomains

variable {V C : Type*} [Fintype V] [Fintype C] (E : ApprovalElection V C)

/-- An approval profile is a *party-list profile* if every pair of voters have either identical
or disjoint approval sets. -/
def IsPartyListProfile : Prop :=
  ∀ u v : V, E.approvals u = E.approvals v ∨ Disjoint (E.approvals u) (E.approvals v)

theorem isPartyListProfile_iff :
    E.IsPartyListProfile ↔
      ∀ u v : V, E.approvals u = E.approvals v ∨ Disjoint (E.approvals u) (E.approvals v) :=
  Iff.rfl

/-- An election instance is a *party-list instance* if it has a party-list profile and every voter
approves at least `k` candidates. -/
def IsPartyListInstance : Prop :=
  E.IsPartyListProfile ∧ ∀ v : V, E.size ≤ (E.approvals v).card

theorem isPartyListInstance_iff :
    E.IsPartyListInstance ↔ E.IsPartyListProfile ∧ ∀ v : V, E.size ≤ (E.approvals v).card :=
  Iff.rfl

/-- Voter-interval (VI) preferences with respect to a fixed linear order on `V`. -/
def IsVoterIntervalWith [LinearOrder V] : Prop :=
  ∀ (v₁ v₂ v₃ : V) (c : C),
    v₁ < v₂ → v₂ < v₃ → c ∈ E.approvals v₁ → c ∈ E.approvals v₃ → c ∈ E.approvals v₂

theorem isVoterIntervalWith_iff [LinearOrder V] :
    E.IsVoterIntervalWith ↔
      ∀ (v₁ v₂ v₃ : V) (c : C),
        v₁ < v₂ → v₂ < v₃ → c ∈ E.approvals v₁ → c ∈ E.approvals v₃ → c ∈ E.approvals v₂ :=
  Iff.rfl

/-- An election instance lies in the *voter-interval (VI) domain* if there exists a linear order
on `V` under which every candidate's supporters form an interval. -/
def IsVoterInterval : Prop :=
  ∃ (_ : LinearOrder V), E.IsVoterIntervalWith

theorem isVoterInterval_iff :
    E.IsVoterInterval ↔ ∃ (_ : LinearOrder V), E.IsVoterIntervalWith :=
  Iff.rfl

/-- Candidate-interval (CI) preferences with respect to a fixed linear order on `C`. -/
def IsCandidateIntervalWith [LinearOrder C] : Prop :=
  ∀ (v : V) (a b c : C),
    a < b → b < c → a ∈ E.approvals v → c ∈ E.approvals v → b ∈ E.approvals v

theorem isCandidateIntervalWith_iff [LinearOrder C] :
    E.IsCandidateIntervalWith ↔
      ∀ (v : V) (a b c : C),
        a < b → b < c → a ∈ E.approvals v → c ∈ E.approvals v → b ∈ E.approvals v :=
  Iff.rfl

/-- An election instance lies in the *candidate-interval (CI) domain* if there exists a linear
order on `C` under which every voter's ballot forms an interval. -/
def IsCandidateInterval : Prop :=
  ∃ (_ : LinearOrder C), E.IsCandidateIntervalWith

theorem isCandidateInterval_iff :
    E.IsCandidateInterval ↔ ∃ (_ : LinearOrder C), E.IsCandidateIntervalWith :=
  Iff.rfl

end RestrictedDomains

-- Private non-degenerate sanity witness verifying joint satisfiability of `ApprovalElection`,
-- party-list, VI, and CI domains on a nontrivial 3-voter, 3-candidate, `k = 2` instance.
private def sanityElection : ApprovalElection (Fin 3) (Fin 3) where
  approvals := fun v ↦ if v.val < 2 then {0, 1} else {2}
  size := 2
  voters_nonempty := ⟨0⟩
  size_pos := by omega
  size_le := by simp

private example : sanityElection.IsPartyListProfile ∧ sanityElection.IsVoterInterval ∧
    sanityElection.IsCandidateInterval := by
  refine ⟨?_, ⟨inferInstance, ?_⟩, ⟨inferInstance, ?_⟩⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> decide
  · intro v₁ v₂ v₃ c h12 h23 hc1 hc3
    fin_cases v₁ <;> fin_cases v₂ <;> fin_cases v₃ <;> fin_cases c <;> simp_all [sanityElection]
  · intro v a b c hab hbc ha hc
    fin_cases v <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [sanityElection]

end ApprovalElection

end PaperLib.ApprovalVoting
