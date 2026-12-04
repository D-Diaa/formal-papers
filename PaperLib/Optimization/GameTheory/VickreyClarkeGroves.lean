/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vickrey–Clarke–Groves Mechanisms and Clarke Pivot Auctions

Foundational mechanism-design infrastructure for quasi-linear Vickrey–Clarke–Groves (VCG)
mechanisms with Clarke pivot transfers and reverse procurement auction specializations. All results
are proved under standard Lean axioms:

1. **General VCG mechanisms (`Optimization.VCGMechanism`)**: finite agent set `I`, finite
   feasible outcome set `feasible : Finset α`, principal valuation `principalVal : α → ℝ`, private
   agent type spaces `TypeSpace : I → Type*`, valuations `agentVal`, and nonempty agent-independent
   outside-option sets `outsideFeasible i ⊆ feasible` on which agent `i` has zero valuation.
2. **Social welfare and efficient allocations**: real-valued `Optimization.socialWelfare`,
   `WithBot ℝ`-valued `Optimization.extendedSocialWelfare`, efficiency predicate
   `Optimization.IsWelfareMaximizing`, and canonical welfare-maximizing allocation rule
   `Optimization.canonicalAlloc`.
3. **Clarke pivot transfers and fundamental VCG theorems**: counterfactual welfare
   `Optimization.counterfactualWelfare`, Clarke pivot transfer `Optimization.clarkeTransfer`,
   quasi-linear agent utility `Optimization.agentUtility`, dominant-strategy incentive compatibility
   (`Optimization.IsWelfareMaximizing.dsic`), allocative efficiency
   (`Optimization.IsWelfareMaximizing.allocativeEfficiency` and
   `Optimization.IsWelfareMaximizing.extendedSocialWelfare_le`), and individual rationality
   (`Optimization.IsWelfareMaximizing.individualRationality`).
4. **Reverse procurement auction specialization (`Optimization.ReverseProcurementVCG`)**: item
   partition `Optimization.sellerItems` across sellers `I`, normalized bundle costs, embedding
   `Optimization.ReverseProcurementVCG.toVCGMechanism`, procurement payment rule
   `Optimization.ReverseProcurementVCG.procurementPayment`, exact identification with the Clarke
   pivot transfer (`Optimization.ReverseProcurementVCG.procurementPayment_eq_clarkeTransfer`), DSIC,
   efficiency, individual rationality, non-negative information rent, and a concrete two-seller
   witness (`Optimization.twoSellerProcurementWitness`).

## Main definitions

- `Optimization.VCGMechanism`, `Optimization.TypeProfile`, `Optimization.socialWelfare`,
  `Optimization.extendedSocialWelfare`, `Optimization.IsWelfareMaximizing`,
  `Optimization.canonicalAlloc`.
- `Optimization.counterfactualWelfare`, `Optimization.clarkeTransfer`,
  `Optimization.agentUtility`.
- `Optimization.sellerItems`, `Optimization.ReverseProcurementVCG`,
  `Optimization.ReverseProcurementVCG.sellerItems`,
  `Optimization.ReverseProcurementVCG.toVCGMechanism`,
  `Optimization.ReverseProcurementVCG.procurementPayment`.
- `Optimization.twoSellerProcurementWitness`, `Optimization.twoSellerCostProfile`.

## Main results

- `Optimization.feasible_nonempty`, `Optimization.isWelfareMaximizing_canonicalAlloc`,
  `Optimization.counterfactualWelfare_spec`, `Optimization.counterfactualWelfare_update`,
  `Optimization.clarkeTransfer_eq_welfare_sub`, `Optimization.agentUtility_eq_mixedWelfare_sub`.
- `Optimization.IsWelfareMaximizing.dsic`,
  `Optimization.IsWelfareMaximizing.allocativeEfficiency`,
  `Optimization.IsWelfareMaximizing.extendedSocialWelfare_le`,
  `Optimization.IsWelfareMaximizing.individualRationality`,
  `Optimization.IsWelfareMaximizing.individualRationality_self`,
  `Optimization.canonicalAlloc_dsic`, `Optimization.canonicalAlloc_allocativeEfficiency`,
  `Optimization.canonicalAlloc_extendedSocialWelfare_le`,
  `Optimization.canonicalAlloc_individualRationality`,
  `Optimization.canonicalAlloc_individualRationality_self`.
- `Optimization.ReverseProcurementVCG.procurementPayment_eq_clarkeTransfer`,
  `Optimization.ReverseProcurementVCG.procurement_dsic`,
  `Optimization.ReverseProcurementVCG.procurement_allocativeEfficiency`,
  `Optimization.ReverseProcurementVCG.procurement_individualRationality`,
  `Optimization.ReverseProcurementVCG.procurement_individualRationality_self`,
  `Optimization.ReverseProcurementVCG.procurement_informationRent_nonneg`,
  `Optimization.ReverseProcurementVCG.procurement_reportedCost_le_payment`,
  `Optimization.ReverseProcurementVCG.procurementPayment_nonneg`.
- `Optimization.twoSellerProcurementWitness_alloc_eq`,
  `Optimization.twoSellerProcurementWitness_positive_informationRent`,
  `Optimization.twoSellerProcurementWitness_payment_eq`,
  `Optimization.twoSellerProcurementWitness_cost_lt_payment`.

## References

- W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*, J. Finance 16(1),
  8–37, 1961.
- E. H. Clarke, *Multipart pricing of public goods*, Public Choice 11, 17–33, 1971.
- T. Groves, *Incentives in teams*, Econometrica 41(4), 617–631, 1973,
  `doi:10.2307/1914085`.
- J. Green and J.-J. Laffont, *Characterization of satisfactory mechanisms for the revelation of
  preferences for public goods*, Econometrica 45(2), 427–438, 1977, `doi:10.2307/1911219`.
- N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Chapter 9, Cambridge University Press, 2007.
-/

public section

namespace Optimization

/-! ### 1. General VCG mechanisms and social welfare -/

/-- A quasi-linear Vickrey–Clarke–Groves (VCG) mechanism with finite agent index set `I`, outcome
space `α`, finite feasible outcome set `feasible`, principal valuation `principalVal`, private
agent type spaces `TypeSpace`, agent valuations `agentVal`, and nonempty outside-option sets
`outsideFeasible i ⊆ feasible` on which agent `i` receives zero value. -/
@[ext]
structure VCGMechanism (I α : Type*) [Fintype I] [DecidableEq I] where
  /-- Finite set of feasible outcomes. -/
  feasible : Finset α
  /-- Principal's (social planner's or auctioneer's) baseline valuation for each outcome. -/
  principalVal : α → ℝ
  /-- Private type space for each agent `i : I`. -/
  TypeSpace : I → Type*
  /-- Agent `i`'s valuation for outcome `a` when holding private type `θi`. -/
  agentVal : ∀ i, TypeSpace i → α → ℝ
  /-- Nonempty subset of feasible outcomes in which agent `i` does not participate. -/
  outsideFeasible : I → Finset α
  /-- Every outside-option outcome for agent `i` is feasible. -/
  outsideFeasible_subset : ∀ i, outsideFeasible i ⊆ feasible
  /-- Each agent `i` has at least one feasible outside-option outcome. -/
  outsideFeasible_nonempty : ∀ i, (outsideFeasible i).Nonempty
  /-- Agent `i` derives zero valuation from any outcome in `outsideFeasible i`. -/
  agentVal_outside_zero : ∀ i θ a, a ∈ outsideFeasible i → agentVal i θ a = 0

namespace VCGMechanism

section GeneralVCG

variable {I α : Type*} [Fintype I] [DecidableEq I]

/-- A profile of private types assigning one element of `M.TypeSpace i` to each agent `i : I`. -/
abbrev TypeProfile (M : VCGMechanism I α) := ∀ i, M.TypeSpace i

/-- Definitional unfolding of `Optimization.TypeProfile`. -/
theorem typeProfile_def (M : VCGMechanism I α) :
    M.TypeProfile = (∀ i, M.TypeSpace i) :=
  rfl

/-- Total social welfare of outcome `a : α` under type profile `θ`, defined as the principal's
valuation plus the sum of all agents' valuations. -/
@[expose]
def socialWelfare (M : VCGMechanism I α) (θ : M.TypeProfile) (a : α) : ℝ :=
  M.principalVal a + ∑ i, M.agentVal i (θ i) a

/-- Definitional unfolding of `Optimization.socialWelfare`. -/
theorem socialWelfare_def (M : VCGMechanism I α) (θ : M.TypeProfile) :
    M.socialWelfare θ = fun a ↦ M.principalVal a + ∑ i, M.agentVal i (θ i) a :=
  rfl

/-- Evaluation of `Optimization.socialWelfare`. -/
@[simp, grind =]
theorem socialWelfare_apply (M : VCGMechanism I α) (θ : M.TypeProfile) (a : α) :
    M.socialWelfare θ a = M.principalVal a + ∑ i, M.agentVal i (θ i) a :=
  rfl

/-- Extended-real social welfare of outcome `a : α` under type profile `θ`, equal to
`↑(M.socialWelfare θ a)` on `M.feasible` and `⊥` outside `M.feasible`. -/
@[expose]
noncomputable def extendedSocialWelfare (M : VCGMechanism I α) (θ : M.TypeProfile) (a : α) :
    WithBot ℝ := by
  classical
  exact if a ∈ M.feasible then ↑(M.socialWelfare θ a) else ⊥

/-- Definitional unfolding of `Optimization.extendedSocialWelfare`. -/
theorem extendedSocialWelfare_def (M : VCGMechanism I α) (θ : M.TypeProfile) :
    M.extendedSocialWelfare θ =
      fun a ↦ by classical exact if a ∈ M.feasible then ↑(M.socialWelfare θ a) else ⊥ :=
  rfl

/-- On feasible outcomes, `Optimization.extendedSocialWelfare` coerces `M.socialWelfare`. -/
@[simp, grind =]
theorem extendedSocialWelfare_of_mem {M : VCGMechanism I α} {θ : M.TypeProfile} {a : α}
    (ha : a ∈ M.feasible) :
    M.extendedSocialWelfare θ a = ↑(M.socialWelfare θ a) := by
  rw [extendedSocialWelfare_def]
  dsimp only
  split_ifs
  rfl

/-- Outside `M.feasible`, `Optimization.extendedSocialWelfare` equals `⊥`. -/
@[simp, grind =]
theorem extendedSocialWelfare_of_notMem {M : VCGMechanism I α} {θ : M.TypeProfile} {a : α}
    (ha : a ∉ M.feasible) :
    M.extendedSocialWelfare θ a = ⊥ := by
  rw [extendedSocialWelfare_def]
  dsimp only
  split_ifs
  rfl

/-- Conditional evaluation of `Optimization.extendedSocialWelfare` when `α` has decidable
equality. -/
theorem extendedSocialWelfare_apply [DecidableEq α] (M : VCGMechanism I α)
    (θ : M.TypeProfile) (a : α) :
    M.extendedSocialWelfare θ a =
      if a ∈ M.feasible then ↑(M.socialWelfare θ a) else ⊥ := by
  split_ifs with ha
  · exact extendedSocialWelfare_of_mem ha
  · exact extendedSocialWelfare_of_notMem ha

/-- Order comparison in `WithBot ℝ` against a feasible outcome reduces to conditional real
comparison on `M.feasible`. -/
theorem extendedSocialWelfare_le_of_mem {M : VCGMechanism I α} {θ : M.TypeProfile} {a b : α}
    (hb : b ∈ M.feasible) :
    M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ b ↔
      (a ∈ M.feasible → M.socialWelfare θ a ≤ M.socialWelfare θ b) := by
  rw [extendedSocialWelfare_of_mem hb]
  by_cases ha : a ∈ M.feasible
  · rw [extendedSocialWelfare_of_mem ha, WithBot.coe_le_coe]
    exact ⟨fun h _ ↦ h, fun h ↦ h ha⟩
  · rw [extendedSocialWelfare_of_notMem ha]
    simp [ha]

/-- Whenever at least one agent exists, `M.feasible` is nonempty because `M.outsideFeasible i`
is a nonempty subset of `M.feasible`. -/
theorem feasible_nonempty [Nonempty I] (M : VCGMechanism I α) : M.feasible.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a, ha⟩ := M.outsideFeasible_nonempty i
  exact ⟨a, M.outsideFeasible_subset i ha⟩

/-- An allocation rule `alloc : M.TypeProfile → α` is welfare-maximizing if for every reported
profile `θ`, `alloc θ ∈ M.feasible` and `alloc θ` maximizes `M.socialWelfare θ` over
`M.feasible`. -/
@[expose]
def IsWelfareMaximizing (M : VCGMechanism I α) (alloc : M.TypeProfile → α) : Prop :=
  ∀ θ, alloc θ ∈ M.feasible ∧ ∀ a ∈ M.feasible, M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ)

/-- Definitional unfolding of `Optimization.IsWelfareMaximizing`. -/
theorem isWelfareMaximizing_def (M : VCGMechanism I α) (alloc : M.TypeProfile → α) :
    M.IsWelfareMaximizing alloc =
      (∀ θ, alloc θ ∈ M.feasible ∧
        ∀ a ∈ M.feasible, M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ)) :=
  rfl

/-- Logical characterization of `Optimization.IsWelfareMaximizing`. -/
@[simp, grind =]
theorem isWelfareMaximizing_iff (M : VCGMechanism I α) (alloc : M.TypeProfile → α) :
    M.IsWelfareMaximizing alloc ↔
      ∀ θ, alloc θ ∈ M.feasible ∧
        ∀ a ∈ M.feasible, M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ) :=
  Iff.rfl

/-- Every outcome chosen by a welfare-maximizing allocation rule is feasible. -/
theorem IsWelfareMaximizing.feasible {M : VCGMechanism I α} {alloc : M.TypeProfile → α}
    (h : M.IsWelfareMaximizing alloc) (θ : M.TypeProfile) : alloc θ ∈ M.feasible :=
  (h θ).1

/-- Extended-real characterization of `Optimization.IsWelfareMaximizing` via
`Optimization.extendedSocialWelfare`. -/
theorem isWelfareMaximizing_iff_extendedSocialWelfare (M : VCGMechanism I α)
    (alloc : M.TypeProfile → α) :
    M.IsWelfareMaximizing alloc ↔
      ∀ θ, alloc θ ∈ M.feasible ∧
        ∀ a, M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ (alloc θ) := by
  refine forall_congr' fun θ ↦ and_congr_right fun hmem ↦ ?_
  simp only [extendedSocialWelfare_le_of_mem hmem]

/-- Canonical welfare-maximizing allocation rule selected from the finite nonempty feasible set
`M.feasible` via `Finset.exists_max_image`. -/
@[expose]
noncomputable def canonicalAlloc [Nonempty I] (M : VCGMechanism I α) : M.TypeProfile → α :=
  fun θ ↦ (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose

/-- Definitional unfolding of `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_def [Nonempty I] (M : VCGMechanism I α) :
    M.canonicalAlloc =
      fun θ ↦ (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose :=
  rfl

/-- Outcomes selected by `Optimization.canonicalAlloc` belong to `M.feasible`. -/
@[simp]
theorem canonicalAlloc_mem_feasible [Nonempty I] (M : VCGMechanism I α) (θ : M.TypeProfile) :
    M.canonicalAlloc θ ∈ M.feasible :=
  (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose_spec.1

/-- `Optimization.canonicalAlloc` satisfies `Optimization.IsWelfareMaximizing`. -/
theorem isWelfareMaximizing_canonicalAlloc [Nonempty I] (M : VCGMechanism I α) :
    M.IsWelfareMaximizing M.canonicalAlloc := fun θ ↦
  (M.feasible.exists_max_image (M.socialWelfare θ) M.feasible_nonempty).choose_spec

/-! ### 2. Counterfactual welfare, Clarke pivot transfers, and agent utilities -/

/-- Counterfactual maximum social welfare achievable without agent `i` under profile `θ`,
defined as the maximum of `M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a`
over `a ∈ M.outsideFeasible i`. -/
@[expose]
noncomputable def counterfactualWelfare (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile) : ℝ :=
  let f : α → ℝ := fun a ↦ M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a
  f ((M.outsideFeasible i).exists_max_image f (M.outsideFeasible_nonempty i)).choose

/-- Definitional unfolding of `Optimization.counterfactualWelfare`. -/
theorem counterfactualWelfare_def (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile) :
    M.counterfactualWelfare i θ =
      let f : α → ℝ := fun a ↦ M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a
      f ((M.outsideFeasible i).exists_max_image f (M.outsideFeasible_nonempty i)).choose :=
  rfl

/-- Characterization of `Optimization.counterfactualWelfare`: the maximum over
`M.outsideFeasible i` is attained at some `a ∈ M.outsideFeasible i` and dominates every outcome
in `M.outsideFeasible i`. -/
theorem counterfactualWelfare_spec (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile) :
    (∃ a ∈ M.outsideFeasible i,
      M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a =
        M.counterfactualWelfare i θ) ∧
    (∀ a ∈ M.outsideFeasible i,
      M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a ≤
        M.counterfactualWelfare i θ) := by
  have h := ((M.outsideFeasible i).exists_max_image
    (fun a ↦ M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a)
    (M.outsideFeasible_nonempty i)).choose_spec
  exact ⟨⟨_, h.1, rfl⟩, h.2⟩

/-- On any outcome `a ∈ M.outsideFeasible i`, agent `i`'s valuation vanishes, so total social
welfare reduces to the sum excluding agent `i`. -/
theorem socialWelfare_eq_of_mem_outsideFeasible {M : VCGMechanism I α} {i : I}
    (θ : M.TypeProfile) {a : α} (ha : a ∈ M.outsideFeasible i) :
    M.socialWelfare θ a =
      M.principalVal a + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a := by
  rw [socialWelfare_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ M.agentVal j (θ j) a) (Finset.mem_univ i),
    M.agentVal_outside_zero i (θ i) a ha, zero_add]

/-- Every outcome in `M.outsideFeasible i` has social welfare at most
`M.counterfactualWelfare i θ`. -/
theorem socialWelfare_le_counterfactualWelfare_of_mem {M : VCGMechanism I α} {i : I}
    (θ : M.TypeProfile) {a : α} (ha : a ∈ M.outsideFeasible i) :
    M.socialWelfare θ a ≤ M.counterfactualWelfare i θ := by
  rw [M.socialWelfare_eq_of_mem_outsideFeasible θ ha]
  exact (M.counterfactualWelfare_spec i θ).2 a ha

/-- There exists an outside-option outcome `a ∈ M.outsideFeasible i` whose social welfare equals
`M.counterfactualWelfare i θ`. -/
theorem exists_mem_outsideFeasible_socialWelfare_eq (M : VCGMechanism I α) (i : I)
    (θ : M.TypeProfile) :
    ∃ a ∈ M.outsideFeasible i, M.socialWelfare θ a = M.counterfactualWelfare i θ := by
  obtain ⟨a, ha, heq⟩ := (M.counterfactualWelfare_spec i θ).1
  exact ⟨a, ha, by rw [M.socialWelfare_eq_of_mem_outsideFeasible θ ha, heq]⟩

private lemma sum_erase_agentVal_update (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile)
    (θi : M.TypeSpace i) (a : α) :
    ∑ j ∈ Finset.univ.erase i, M.agentVal j (Function.update θ i θi j) a =
      ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) a :=
  Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `Optimization.counterfactualWelfare i` is independent of agent `i`'s reported type. -/
@[simp, grind =]
theorem counterfactualWelfare_update (M : VCGMechanism I α) (i : I) (θ : M.TypeProfile)
    (θi : M.TypeSpace i) :
    M.counterfactualWelfare i (Function.update θ i θi) = M.counterfactualWelfare i θ := by
  obtain ⟨a₁, ha₁, heq₁⟩ := (M.counterfactualWelfare_spec i (Function.update θ i θi)).1
  obtain ⟨a₂, ha₂, heq₂⟩ := (M.counterfactualWelfare_spec i θ).1
  apply le_antisymm
  · rw [← heq₁, sum_erase_agentVal_update]
    exact (M.counterfactualWelfare_spec i θ).2 a₁ ha₁
  · rw [← heq₂, ← sum_erase_agentVal_update M i θ θi a₂]
    exact (M.counterfactualWelfare_spec i (Function.update θ i θi)).2 a₂ ha₂

/-- Clarke pivot monetary transfer to agent `i` under allocation rule `alloc` and reported type
profile `θ`: the aggregate valuation of the principal and all other agents at `alloc θ` minus the
counterfactual welfare without agent `i`. -/
@[expose]
noncomputable def clarkeTransfer (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) : ℝ :=
  (M.principalVal (alloc θ) + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) (alloc θ)) -
    M.counterfactualWelfare i θ

/-- Definitional unfolding of `Optimization.clarkeTransfer`. -/
theorem clarkeTransfer_def (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) :
    M.clarkeTransfer alloc i θ =
      (M.principalVal (alloc θ) + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) (alloc θ)) -
        M.counterfactualWelfare i θ :=
  rfl

/-- Evaluation of `Optimization.clarkeTransfer`. -/
@[simp, grind =]
theorem clarkeTransfer_apply (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) :
    M.clarkeTransfer alloc i θ =
      (M.principalVal (alloc θ) + ∑ j ∈ Finset.univ.erase i, M.agentVal j (θ j) (alloc θ)) -
        M.counterfactualWelfare i θ :=
  rfl

/-- Marginal-contribution decomposition of the Clarke pivot transfer:
`clarkeTransfer alloc i θ = (socialWelfare θ (alloc θ) - counterfactualWelfare i θ) -
agentVal i (θ i) (alloc θ)`. -/
theorem clarkeTransfer_eq_welfare_sub (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θ : M.TypeProfile) :
    M.clarkeTransfer alloc i θ =
      (M.socialWelfare θ (alloc θ) - M.counterfactualWelfare i θ) -
        M.agentVal i (θ i) (alloc θ) := by
  rw [clarkeTransfer_apply, socialWelfare_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ M.agentVal j (θ j) (alloc θ))
      (Finset.mem_univ i)]
  ring

/-- Quasi-linear utility of agent `i` with true type `trueType` when reported profile `reported`
is submitted to `(M, alloc)`. -/
@[expose]
noncomputable def agentUtility (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (trueType : M.TypeSpace i) (reported : M.TypeProfile) : ℝ :=
  M.clarkeTransfer alloc i reported + M.agentVal i trueType (alloc reported)

/-- Definitional unfolding of `Optimization.agentUtility`. -/
theorem agentUtility_def (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (trueType : M.TypeSpace i) (reported : M.TypeProfile) :
    M.agentUtility alloc i trueType reported =
      M.clarkeTransfer alloc i reported + M.agentVal i trueType (alloc reported) :=
  rfl

/-- Evaluation of `Optimization.agentUtility`. -/
@[simp, grind =]
theorem agentUtility_apply (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (trueType : M.TypeSpace i) (reported : M.TypeProfile) :
    M.agentUtility alloc i trueType reported =
      M.clarkeTransfer alloc i reported + M.agentVal i trueType (alloc reported) :=
  rfl

/-- Fundamental VCG utility identity: agent `i`'s utility under true type `θi` and reported
profile `θhat` equals total social welfare evaluated at `(θhat_{-i}, θi)` on outcome `alloc θhat`
minus the pivot term `counterfactualWelfare i θhat`. -/
theorem agentUtility_eq_mixedWelfare_sub (M : VCGMechanism I α) (alloc : M.TypeProfile → α)
    (i : I) (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.agentUtility alloc i θi θhat =
      M.socialWelfare (Function.update θhat i θi) (alloc θhat) -
        M.counterfactualWelfare i θhat := by
  rw [agentUtility_apply, clarkeTransfer_apply, socialWelfare_apply,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ M.agentVal j (Function.update θhat i θi j) (alloc θhat)) (Finset.mem_univ i),
    Function.update_self, sum_erase_agentVal_update]
  ring

/-! ### 3. Fundamental VCG theorems: DSIC, allocative efficiency, and individual rationality -/

/-- **Dominant-Strategy Incentive Compatibility (DSIC)** of VCG mechanisms with Clarke pivot
transfers: for any welfare-maximizing allocation rule `alloc`, truthful reporting `θi` maximizes
agent `i`'s utility regardless of other agents' reports `θhat_{-i}`. -/
theorem IsWelfareMaximizing.dsic {M : VCGMechanism I α} {alloc : M.TypeProfile → α}
    (h : M.IsWelfareMaximizing alloc) (i : I) (θi θi' : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.agentUtility alloc i θi (Function.update θhat i θi') ≤
      M.agentUtility alloc i θi (Function.update θhat i θi) := by
  rw [agentUtility_eq_mixedWelfare_sub, agentUtility_eq_mixedWelfare_sub,
    Function.update_idem, Function.update_idem,
    counterfactualWelfare_update, counterfactualWelfare_update]
  exact sub_le_sub_right
    ((h (Function.update θhat i θi)).2 (alloc (Function.update θhat i θi'))
      (h (Function.update θhat i θi')).1)
    (M.counterfactualWelfare i θhat)

/-- **Allocative Efficiency** of welfare-maximizing VCG mechanisms: for every profile `θ` and
feasible outcome `a ∈ M.feasible`, `M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ)`. -/
theorem IsWelfareMaximizing.allocativeEfficiency {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (θ : M.TypeProfile)
    (a : α) (ha : a ∈ M.feasible) :
    M.socialWelfare θ a ≤ M.socialWelfare θ (alloc θ) :=
  (h θ).2 a ha

/-- Extended-real **Allocative Efficiency** of welfare-maximizing VCG mechanisms over all outcomes
`a : α` in `WithBot ℝ`. -/
theorem IsWelfareMaximizing.extendedSocialWelfare_le {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (θ : M.TypeProfile) (a : α) :
    M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ (alloc θ) :=
  ((isWelfareMaximizing_iff_extendedSocialWelfare M alloc).mp h θ).2 a

/-- **Individual Rationality (ex-post participation)** of VCG mechanisms with Clarke pivot
transfers: truthful reporting yields nonnegative utility `0 ≤ agentUtility` for every agent `i`
and every opponent report profile `θhat_{-i}`. -/
theorem IsWelfareMaximizing.individualRationality {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    0 ≤ M.agentUtility alloc i θi (Function.update θhat i θi) := by
  rw [agentUtility_eq_mixedWelfare_sub, Function.update_idem, counterfactualWelfare_update]
  obtain ⟨a₀, ha₀, heq⟩ :=
    M.exists_mem_outsideFeasible_socialWelfare_eq i (Function.update θhat i θi)
  rw [counterfactualWelfare_update] at heq
  rw [← heq]
  exact sub_nonneg.mpr
    (h.allocativeEfficiency (Function.update θhat i θi) a₀ (M.outsideFeasible_subset i ha₀))

/-- Truthful-profile specialization of `Optimization.IsWelfareMaximizing.individualRationality`:
under any truthful profile `θ`, every agent enjoys nonnegative utility. -/
theorem IsWelfareMaximizing.individualRationality_self {M : VCGMechanism I α}
    {alloc : M.TypeProfile → α} (h : M.IsWelfareMaximizing alloc) (i : I) (θ : M.TypeProfile) :
    0 ≤ M.agentUtility alloc i (θ i) θ := by
  simpa [Function.update_eq_self] using h.individualRationality i (θ i) θ

/-- Dominant-strategy incentive compatibility specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_dsic [Nonempty I] (M : VCGMechanism I α) (i : I)
    (θi θi' : M.TypeSpace i) (θhat : M.TypeProfile) :
    M.agentUtility M.canonicalAlloc i θi (Function.update θhat i θi') ≤
      M.agentUtility M.canonicalAlloc i θi (Function.update θhat i θi) :=
  (isWelfareMaximizing_canonicalAlloc M).dsic i θi θi' θhat

/-- Allocative efficiency specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_allocativeEfficiency [Nonempty I] (M : VCGMechanism I α)
    (θ : M.TypeProfile) (a : α) (ha : a ∈ M.feasible) :
    M.socialWelfare θ a ≤ M.socialWelfare θ (M.canonicalAlloc θ) :=
  (isWelfareMaximizing_canonicalAlloc M).allocativeEfficiency θ a ha

/-- Extended-real allocative efficiency specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_extendedSocialWelfare_le [Nonempty I] (M : VCGMechanism I α)
    (θ : M.TypeProfile) (a : α) :
    M.extendedSocialWelfare θ a ≤ M.extendedSocialWelfare θ (M.canonicalAlloc θ) :=
  (isWelfareMaximizing_canonicalAlloc M).extendedSocialWelfare_le θ a

/-- Individual rationality specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_individualRationality [Nonempty I] (M : VCGMechanism I α) (i : I)
    (θi : M.TypeSpace i) (θhat : M.TypeProfile) :
    0 ≤ M.agentUtility M.canonicalAlloc i θi (Function.update θhat i θi) :=
  (isWelfareMaximizing_canonicalAlloc M).individualRationality i θi θhat

/-- Truthful-profile individual rationality specialized to `Optimization.canonicalAlloc`. -/
theorem canonicalAlloc_individualRationality_self [Nonempty I] (M : VCGMechanism I α)
    (i : I) (θ : M.TypeProfile) :
    0 ≤ M.agentUtility M.canonicalAlloc i (θ i) θ :=
  (isWelfareMaximizing_canonicalAlloc M).individualRationality_self i θ

end GeneralVCG

end VCGMechanism

export VCGMechanism (TypeProfile typeProfile_def socialWelfare socialWelfare_def
  socialWelfare_apply extendedSocialWelfare extendedSocialWelfare_def
  extendedSocialWelfare_of_mem extendedSocialWelfare_of_notMem extendedSocialWelfare_apply
  extendedSocialWelfare_le_of_mem feasible_nonempty IsWelfareMaximizing
  isWelfareMaximizing_def isWelfareMaximizing_iff IsWelfareMaximizing.feasible
  isWelfareMaximizing_iff_extendedSocialWelfare canonicalAlloc canonicalAlloc_def
  canonicalAlloc_mem_feasible isWelfareMaximizing_canonicalAlloc counterfactualWelfare
  counterfactualWelfare_def counterfactualWelfare_spec socialWelfare_eq_of_mem_outsideFeasible
  socialWelfare_le_counterfactualWelfare_of_mem exists_mem_outsideFeasible_socialWelfare_eq
  counterfactualWelfare_update clarkeTransfer clarkeTransfer_def clarkeTransfer_apply
  clarkeTransfer_eq_welfare_sub agentUtility agentUtility_def agentUtility_apply
  agentUtility_eq_mixedWelfare_sub IsWelfareMaximizing.dsic
  IsWelfareMaximizing.allocativeEfficiency IsWelfareMaximizing.extendedSocialWelfare_le
  IsWelfareMaximizing.individualRationality IsWelfareMaximizing.individualRationality_self
  canonicalAlloc_dsic canonicalAlloc_allocativeEfficiency
  canonicalAlloc_extendedSocialWelfare_le canonicalAlloc_individualRationality
  canonicalAlloc_individualRationality_self)

/-! ### 4. Reverse procurement auction specialization -/

/-- The finite set of items owned by seller `i : I` under ownership partition `owner : Ω → I`. -/
@[expose]
def sellerItems {I Ω : Type*} [DecidableEq I] [Fintype Ω] (owner : Ω → I) (i : I) : Finset Ω :=
  Finset.univ.filter (fun x ↦ owner x = i)

/-- Definitional unfolding of `Optimization.sellerItems`. -/
theorem sellerItems_def {I Ω : Type*} [DecidableEq I] [Fintype Ω] (owner : Ω → I) (i : I) :
    sellerItems owner i = Finset.univ.filter (fun x ↦ owner x = i) :=
  rfl

/-- Membership characterization for `Optimization.sellerItems`. -/
@[simp, grind =]
theorem mem_sellerItems_iff {I Ω : Type*} [DecidableEq I] [Fintype Ω]
    {owner : Ω → I} {i : I} {x : Ω} :
    x ∈ sellerItems owner i ↔ owner x = i := by
  simp [sellerItems_def]

/-- A reverse procurement auction over finite item set `Ω` partitioned across sellers `I` via
`owner : Ω → I`, with feasible procurement bundles `feasible : Finset (Finset Ω)`, buyer
valuation `buyerVal : Finset Ω → ℝ`, normalized seller cost functions `cost`, and non-pivotal
feasibility ensuring each seller `i` can be excluded by at least one feasible bundle. -/
@[ext]
structure ReverseProcurementVCG (I Ω : Type*) [Fintype I] [DecidableEq I]
    [Fintype Ω] [DecidableEq Ω] where
  /-- Ownership partition assigning each item in `Ω` to a seller in `I`. -/
  owner : Ω → I
  /-- Finite collection of feasible item bundles available for procurement. -/
  feasible : Finset (Finset Ω)
  /-- Buyer's valuation `buyerVal S` for procuring bundle `S`. -/
  buyerVal : Finset Ω → ℝ
  /-- Private cost-type space for each seller `i : I`. -/
  TypeSpace : I → Type*
  /-- Seller `i`'s cost `cost i θi S` for supplying item subset `S`. -/
  cost : ∀ i, TypeSpace i → Finset Ω → ℝ
  /-- Normalization: supplying the empty bundle incurs zero cost. -/
  cost_empty : ∀ i θ, cost i θ ∅ = 0
  /-- Non-pivotal feasibility: for each seller `i`, there exists a feasible bundle disjoint from
  `sellerItems owner i`. -/
  outsideFeasible_nonempty :
    ∀ i, (feasible.filter (fun S ↦ Disjoint S (sellerItems owner i))).Nonempty

namespace ReverseProcurementVCG

section ReverseProcurement

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Items owned by seller `i` in reverse procurement auction `P`. -/
abbrev sellerItems (P : ReverseProcurementVCG I Ω) (i : I) : Finset Ω :=
  Optimization.sellerItems P.owner i

/-- Embedding of a reverse procurement auction `P` into `Optimization.VCGMechanism I (Finset Ω)`,
taking `principalVal := P.buyerVal`, `agentVal i θ S := - P.cost i θ (S ∩ P.sellerItems i)`, and
`outsideFeasible i := P.feasible.filter (fun S ↦ Disjoint S (P.sellerItems i))`. -/
abbrev toVCGMechanism (P : ReverseProcurementVCG I Ω) : VCGMechanism I (Finset Ω) where
  feasible := P.feasible
  principalVal := P.buyerVal
  TypeSpace := P.TypeSpace
  agentVal := fun i θ S ↦ - P.cost i θ (S ∩ P.sellerItems i)
  outsideFeasible := fun i ↦ P.feasible.filter (fun S ↦ Disjoint S (P.sellerItems i))
  outsideFeasible_subset := fun _ ↦ Finset.filter_subset _ _
  outsideFeasible_nonempty := P.outsideFeasible_nonempty
  agentVal_outside_zero := fun i θ S hS ↦ by
    have hdisj : Disjoint S (P.sellerItems i) := (Finset.mem_filter.mp hS).2
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, P.cost_empty]
    ring

/-- Feasible outcomes of `P.toVCGMechanism` coincide with `P.feasible`. -/
theorem toVCGMechanism_feasible (P : ReverseProcurementVCG I Ω) :
    P.toVCGMechanism.feasible = P.feasible :=
  rfl

/-- Principal valuation of `P.toVCGMechanism` coincides with `P.buyerVal`. -/
theorem toVCGMechanism_principalVal (P : ReverseProcurementVCG I Ω) :
    P.toVCGMechanism.principalVal = P.buyerVal :=
  rfl

/-- Seller `i`'s valuation in `P.toVCGMechanism` is the negated supply cost
`- P.cost i θ (S ∩ P.sellerItems i)`. -/
theorem toVCGMechanism_agentVal (P : ReverseProcurementVCG I Ω)
    (i : I) (θ : P.TypeSpace i) (S : Finset Ω) :
    P.toVCGMechanism.agentVal i θ S = - P.cost i θ (S ∩ P.sellerItems i) :=
  rfl

/-- Outside-option bundles for seller `i` in `P.toVCGMechanism` are feasible bundles disjoint
from `P.sellerItems i`. -/
theorem toVCGMechanism_outsideFeasible (P : ReverseProcurementVCG I Ω) (i : I) :
    P.toVCGMechanism.outsideFeasible i =
      P.feasible.filter (fun S ↦ Disjoint S (P.sellerItems i)) :=
  rfl

/-- Profile of private cost types in reverse procurement auction `P`. -/
abbrev TypeProfile (P : ReverseProcurementVCG I Ω) := ∀ i, P.TypeSpace i

/-- Monetary payment from the buyer to seller `i` in reverse procurement auction `P` under
allocation rule `alloc` and reported profile `θhat`, equal to seller `i`'s reported cost for
supplied items `alloc θhat ∩ P.sellerItems i` plus seller `i`'s VCG pivot information rent. -/
@[expose]
noncomputable def procurementPayment (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I) (θhat : P.TypeProfile) : ℝ :=
  P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i) +
    (P.toVCGMechanism.socialWelfare θhat (alloc θhat) -
      P.toVCGMechanism.counterfactualWelfare i θhat)

/-- Definitional unfolding of `Optimization.ReverseProcurementVCG.procurementPayment`. -/
theorem procurementPayment_def (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I) (θhat : P.TypeProfile) :
    P.procurementPayment alloc i θhat =
      P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i) +
        (P.toVCGMechanism.socialWelfare θhat (alloc θhat) -
          P.toVCGMechanism.counterfactualWelfare i θhat) :=
  rfl

/-- Exact identification of `Optimization.ReverseProcurementVCG.procurementPayment` with the
Clarke pivot transfer of `P.toVCGMechanism`. -/
theorem procurementPayment_eq_clarkeTransfer (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I) (θhat : P.TypeProfile) :
    P.procurementPayment alloc i θhat = P.toVCGMechanism.clarkeTransfer alloc i θhat := by
  rw [procurementPayment_def, P.toVCGMechanism.clarkeTransfer_eq_welfare_sub,
    toVCGMechanism_agentVal]
  ring

/-- Seller `i`'s quasi-linear net utility in reverse procurement auction `P` equals payment
received minus true supply cost. -/
theorem procurement_agentUtility_eq (P : ReverseProcurementVCG I Ω)
    (alloc : P.TypeProfile → Finset Ω) (i : I)
    (θi : P.TypeSpace i) (θhat : P.TypeProfile) :
    P.toVCGMechanism.agentUtility alloc i θi θhat =
      P.procurementPayment alloc i θhat - P.cost i θi (alloc θhat ∩ P.sellerItems i) := by
  rw [agentUtility_apply, ← P.procurementPayment_eq_clarkeTransfer, toVCGMechanism_agentVal]
  ring

/-- Dominant-strategy incentive compatibility for reverse procurement VCG auctions: truthful
cost reporting maximizes every seller's net utility `procurementPayment - cost`. -/
theorem procurement_dsic (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θi θi' : P.TypeSpace i) (θhat : P.TypeProfile) :
    P.procurementPayment alloc i (Function.update θhat i θi') -
        P.cost i θi (alloc (Function.update θhat i θi') ∩ P.sellerItems i) ≤
      P.procurementPayment alloc i (Function.update θhat i θi) -
        P.cost i θi (alloc (Function.update θhat i θi) ∩ P.sellerItems i) := by
  rw [← P.procurement_agentUtility_eq, ← P.procurement_agentUtility_eq]
  exact h.dsic i θi θi' θhat

/-- Allocative efficiency for reverse procurement VCG auctions: `alloc θ` maximizes net gains
from trade `buyerVal S - ∑ i, cost i (θ i) (S ∩ P.sellerItems i)` over `S ∈ P.feasible`. -/
theorem procurement_allocativeEfficiency (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc)
    (θ : P.TypeProfile) (S : Finset Ω) (hS : S ∈ P.feasible) :
    P.buyerVal S - ∑ i, P.cost i (θ i) (S ∩ P.sellerItems i) ≤
      P.buyerVal (alloc θ) - ∑ i, P.cost i (θ i) (alloc θ ∩ P.sellerItems i) := by
  have hle := h.allocativeEfficiency θ S hS
  rw [VCGMechanism.socialWelfare_apply, VCGMechanism.socialWelfare_apply] at hle
  simp only [Finset.sum_neg_distrib, ← sub_eq_add_neg] at hle
  exact hle

/-- Individual rationality for reverse procurement VCG auctions: when seller `i` reports
truthfully, the procurement payment covers seller `i`'s true supply cost. -/
theorem procurement_individualRationality (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θi : P.TypeSpace i) (θhat : P.TypeProfile) :
    P.cost i θi (alloc (Function.update θhat i θi) ∩ P.sellerItems i) ≤
      P.procurementPayment alloc i (Function.update θhat i θi) := by
  have hir := h.individualRationality i θi θhat
  rw [P.procurement_agentUtility_eq] at hir
  exact sub_nonneg.mp hir

/-- Truthful-profile individual rationality for reverse procurement VCG auctions: under any
truthful profile `θ`, seller `i`'s procurement payment covers seller `i`'s true supply cost. -/
theorem procurement_individualRationality_self (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I) (θ : P.TypeProfile) :
    P.cost i (θ i) (alloc θ ∩ P.sellerItems i) ≤ P.procurementPayment alloc i θ := by
  simpa [Function.update_eq_self] using P.procurement_individualRationality h i (θ i) θ

/-- Non-negativity of VCG information rent in reverse procurement auctions: for every reported
profile `θhat` and seller `i`, the marginal welfare contribution
`socialWelfare θhat (alloc θhat) - counterfactualWelfare i θhat` is non-negative. -/
theorem procurement_informationRent_nonneg (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θhat : P.TypeProfile) :
    0 ≤ P.toVCGMechanism.socialWelfare θhat (alloc θhat) -
      P.toVCGMechanism.counterfactualWelfare i θhat := by
  have hir := h.individualRationality_self i θhat
  rw [P.procurement_agentUtility_eq, procurementPayment_def] at hir
  linarith

/-- In any welfare-maximizing reverse procurement VCG auction, the payment to seller `i` is at
least seller `i`'s reported supply cost. -/
theorem procurement_reportedCost_le_payment (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θhat : P.TypeProfile) :
    P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i) ≤ P.procurementPayment alloc i θhat := by
  rw [procurementPayment_def]
  linarith [P.procurement_informationRent_nonneg h i θhat]

/-- Whenever seller `i`'s reported supply cost is non-negative, the reverse procurement VCG
payment is non-negative. -/
theorem procurementPayment_nonneg (P : ReverseProcurementVCG I Ω)
    {alloc : P.TypeProfile → Finset Ω}
    (h : P.toVCGMechanism.IsWelfareMaximizing alloc) (i : I)
    (θhat : P.TypeProfile)
    (hcost : 0 ≤ P.cost i (θhat i) (alloc θhat ∩ P.sellerItems i)) :
    0 ≤ P.procurementPayment alloc i θhat :=
  hcost.trans (P.procurement_reportedCost_le_payment h i θhat)

end ReverseProcurement

end ReverseProcurementVCG

export ReverseProcurementVCG (toVCGMechanism toVCGMechanism_feasible
  toVCGMechanism_principalVal toVCGMechanism_agentVal toVCGMechanism_outsideFeasible
  procurementPayment procurementPayment_def procurementPayment_eq_clarkeTransfer
  procurement_agentUtility_eq procurement_dsic procurement_allocativeEfficiency
  procurement_individualRationality procurement_individualRationality_self
  procurement_informationRent_nonneg procurement_reportedCost_le_payment
  procurementPayment_nonneg)

/-! ### 5. Concrete two-seller reverse procurement witness -/

private lemma fin2_sum (f : Fin 2 → ℝ) : ∑ i : Fin 2, f i = f 0 + f 1 := by
  simp [Fin.sum_univ_succ]

/-- Non-degenerate two-seller reverse procurement auction witness on `I = Fin 2` and `Ω = Fin 2`:
seller `i` owns item `i`, all bundles are feasible, the complementary buyer valuation is `12` for
both items and `5 * S.card` for proper subsets, and seller `i` has marginal supply cost `θi`. -/
@[expose]
def twoSellerProcurementWitness : ReverseProcurementVCG (Fin 2) (Fin 2) where
  owner := id
  feasible := Finset.univ
  buyerVal := fun S ↦ if S.card = 2 then 12 else 5 * (S.card : ℝ)
  TypeSpace := fun _ ↦ ℝ
  cost := fun i c S ↦ if i ∈ S then c else 0
  cost_empty := fun i _ ↦ by simp
  outsideFeasible_nonempty := fun i ↦
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _⟩⟩

/-- Benchmark non-negative marginal cost profile `(2, 3)` for `twoSellerProcurementWitness`. -/
@[expose]
def twoSellerCostProfile : twoSellerProcurementWitness.TypeProfile :=
  fun i ↦ (if i = 0 then 2 else 3 : ℝ)

/-- All bundle costs under `twoSellerCostProfile` are non-negative. -/
theorem twoSellerProcurementWitness_cost_nonneg (i : Fin 2) (S : Finset (Fin 2)) :
    0 ≤ twoSellerProcurementWitness.cost i (twoSellerCostProfile i) S := by
  fin_cases i <;> dsimp [twoSellerProcurementWitness, twoSellerCostProfile] <;>
    split_ifs <;> norm_num

private lemma fin2_subset_cases (S : Finset (Fin 2)) :
    S = Finset.univ ∨ S = {0} ∨ S = {1} ∨ S = ∅ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]

private lemma twoSellerProcurementWitness_socialWelfare_univ :
    twoSellerProcurementWitness.toVCGMechanism.socialWelfare twoSellerCostProfile
      Finset.univ = 7 := by
  rw [VCGMechanism.socialWelfare_apply, fin2_sum]
  simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
  norm_num

private lemma twoSellerProcurementWitness_socialWelfare_lt_of_ne_univ {S : Finset (Fin 2)}
    (hS : S ≠ Finset.univ) :
    twoSellerProcurementWitness.toVCGMechanism.socialWelfare twoSellerCostProfile S < 7 := by
  rcases fin2_subset_cases S with rfl | rfl | rfl | rfl
  · exact absurd rfl hS
  · rw [VCGMechanism.socialWelfare_apply, fin2_sum]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
    norm_num
  · rw [VCGMechanism.socialWelfare_apply, fin2_sum]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
    norm_num
  · rw [VCGMechanism.socialWelfare_apply, fin2_sum]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]

/-- Any welfare-maximizing allocation on `twoSellerProcurementWitness` at `twoSellerCostProfile`
procures the grand bundle `Finset.univ = {0, 1}`. -/
theorem twoSellerProcurementWitness_alloc_eq
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc) :
    alloc twoSellerCostProfile = Finset.univ := by
  by_contra hne
  have hlt := twoSellerProcurementWitness_socialWelfare_lt_of_ne_univ hne
  have hle := h.allocativeEfficiency twoSellerCostProfile Finset.univ (Finset.mem_univ _)
  rw [twoSellerProcurementWitness_socialWelfare_univ] at hle
  linarith

private lemma twoSellerProcurementWitness_counterfactualWelfare_eq (i : Fin 2) :
    twoSellerProcurementWitness.toVCGMechanism.counterfactualWelfare i twoSellerCostProfile =
      if i = 0 then 2 else 3 := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have herase : Finset.univ.erase i = ({j} : Finset (Fin 2)) := by fin_cases i <;> decide
  apply le_antisymm
  · obtain ⟨S, hS, heq⟩ :=
      (VCGMechanism.counterfactualWelfare_spec twoSellerProcurementWitness.toVCGMechanism i
        twoSellerCostProfile).1
    have hi : i ∉ S := fun hmem ↦
      Finset.disjoint_left.mp (Finset.mem_filter.mp hS).2 hmem (mem_sellerItems_iff.mpr rfl)
    rw [← heq, herase, Finset.sum_singleton]
    rcases fin2_subset_cases S with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems, j] at hi ⊢ <;>
      norm_num
  · have hmem : ({j} : Finset (Fin 2)) ∈
        twoSellerProcurementWitness.toVCGMechanism.outsideFeasible i := by
      rw [ReverseProcurementVCG.toVCGMechanism_outsideFeasible, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.disjoint_left.mpr fun x hx hown ↦ ?_⟩
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact hij (mem_sellerItems_iff.mp hown).symm
    have hle :=
      (VCGMechanism.counterfactualWelfare_spec twoSellerProcurementWitness.toVCGMechanism i
        twoSellerCostProfile).2 {j} hmem
    have hval : twoSellerProcurementWitness.toVCGMechanism.principalVal {j} +
        ∑ k ∈ Finset.univ.erase i,
          twoSellerProcurementWitness.toVCGMechanism.agentVal k
            (twoSellerCostProfile k) {j} = if i = 0 then 2 else 3 := by
      rw [herase, Finset.sum_singleton]
      fin_cases i <;>
        simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems, j] <;>
        norm_num
    linarith

/-- Both sellers earn strictly positive VCG information rent (`5` for seller `0` and `4` for
seller `1`) in `twoSellerProcurementWitness` at `twoSellerCostProfile`. -/
theorem twoSellerProcurementWitness_positive_informationRent
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc)
    (i : Fin 2) :
    0 < twoSellerProcurementWitness.toVCGMechanism.socialWelfare twoSellerCostProfile
        (alloc twoSellerCostProfile) -
      twoSellerProcurementWitness.toVCGMechanism.counterfactualWelfare i twoSellerCostProfile := by
  rw [twoSellerProcurementWitness_alloc_eq h, twoSellerProcurementWitness_socialWelfare_univ,
    twoSellerProcurementWitness_counterfactualWelfare_eq]
  fin_cases i <;> norm_num

/-- Exact VCG procurement payments `(7, 7)` for both sellers in `twoSellerProcurementWitness` at
`twoSellerCostProfile`. -/
theorem twoSellerProcurementWitness_payment_eq
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc) :
    twoSellerProcurementWitness.procurementPayment alloc 0 twoSellerCostProfile = 7 ∧
      twoSellerProcurementWitness.procurementPayment alloc 1 twoSellerCostProfile = 7 := by
  have halloc := twoSellerProcurementWitness_alloc_eq h
  refine ⟨?_, ?_⟩
  · rw [ReverseProcurementVCG.procurementPayment_def, halloc,
      twoSellerProcurementWitness_socialWelfare_univ,
      twoSellerProcurementWitness_counterfactualWelfare_eq]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]
  · rw [ReverseProcurementVCG.procurementPayment_def, halloc,
      twoSellerProcurementWitness_socialWelfare_univ,
      twoSellerProcurementWitness_counterfactualWelfare_eq]
    simp [twoSellerProcurementWitness, twoSellerCostProfile, sellerItems]

/-- Every seller's VCG procurement payment strictly exceeds their incurred supply cost in
`twoSellerProcurementWitness` at `twoSellerCostProfile`. -/
theorem twoSellerProcurementWitness_cost_lt_payment
    {alloc : twoSellerProcurementWitness.TypeProfile → Finset (Fin 2)}
    (h : twoSellerProcurementWitness.toVCGMechanism.IsWelfareMaximizing alloc)
    (i : Fin 2) :
    twoSellerProcurementWitness.cost i (twoSellerCostProfile i)
        (alloc twoSellerCostProfile ∩ twoSellerProcurementWitness.sellerItems i) <
      twoSellerProcurementWitness.procurementPayment alloc i twoSellerCostProfile := by
  rw [ReverseProcurementVCG.procurementPayment_def]
  linarith [twoSellerProcurementWitness_positive_informationRent h i]

end Optimization
