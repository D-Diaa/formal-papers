/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PolarCode.Kernel
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Normalized Log-Likelihood Ratios and Min-Sum Successive Cancellation Decoding

This module develops the reliability-domain foundations and Min-Sum successive cancellation (SC-MS)
decoder for non-binary polar codes over a finite field $F$:

1. **Normalized log-likelihood ratios and channel intrinsic LLRs**:
   `PaperLib.InformationTheory.IsNormalizedLLR` characterizes reliability vectors
   $L : F \to \mathbb{R}$ satisfying $L(\alpha) \ge 0$ for all $\alpha \in F$ and
   $L(\alpha_0) = 0$ for some $\alpha_0 \in F$, together with
   `PaperLib.InformationTheory.intrinsicLLR`
   $L^{(0)}(\alpha) = \log P(\hat{\alpha}) - \log P(\alpha)$ for positive channel likelihoods.
2. **Min-Sum check-node and variable-node updates**:
   `PaperLib.InformationTheory.minSumCN` ($\mathrm{CN}_{\mathrm{MS}}(\gamma, L_1, L_2)(\beta) =
   \min_{\eta \in F} (L_1(\beta + \eta) + L_2(\gamma \eta))$),
   `PaperLib.InformationTheory.unnormMinSumVN`, and the normalized variable-node update
   `PaperLib.InformationTheory.minSumVN` ($\mathrm{VN}_{\mathrm{MS}}(\gamma, \hat{u}, L_1, L_2)$),
   together with normalization preservation
   (`PaperLib.InformationTheory.isNormalizedLLR_minSumCN`,
   `PaperLib.InformationTheory.isNormalizedLLR_minSumVN`) and sharp-zero characterization
   (`PaperLib.InformationTheory.minSumCN_eq_zero_iff`,
   `PaperLib.InformationTheory.minSumVN_eq_zero_iff`).
3. **Successive cancellation Min-Sum decoder and exact noiseless recovery**:
   `PaperLib.InformationTheory.polarSCDecode` implements recursive tree-based SC-MS decoding along
   the butterfly schedule with hard decisions on `infoSet` via
   `PaperLib.InformationTheory.argMinLLR` and zero assignment on frozen coordinates,
   `PaperLib.InformationTheory.polarSCDecode_snd_eq_encode` proves that the back-propagated
   estimate equals `PaperLib.InformationTheory.polarButterflyEncode` of the decoded message, and
   `PaperLib.InformationTheory.polarSCDecode_noiseless_recovery` proves exact recovery
   $\hat{u} = u$ and $\hat{x} = x$ whenever all layer kernel coefficients are nonzero and channel
   LLRs vanish uniquely at the transmitted codeword coordinates.

## Main declarations

* `PaperLib.InformationTheory.IsNormalizedLLR`, `PaperLib.InformationTheory.isNormalizedLLR_def`,
  `PaperLib.InformationTheory.isNormalizedLLR_iff`,
  `PaperLib.InformationTheory.IsNormalizedLLR.nonneg`,
  `PaperLib.InformationTheory.IsNormalizedLLR.exists_zero`,
  `PaperLib.InformationTheory.IsNormalizedLLR.inf'_eq_zero`,
  `PaperLib.InformationTheory.isNormalizedLLR_iff_inf'_eq_zero`.
* `PaperLib.InformationTheory.intrinsicLLR`, `PaperLib.InformationTheory.intrinsicLLR_def`,
  `PaperLib.InformationTheory.intrinsicLLR_self`, `PaperLib.InformationTheory.intrinsicLLR_nonneg`,
  `PaperLib.InformationTheory.isNormalizedLLR_intrinsicLLR`.
* `PaperLib.InformationTheory.minSumCN`, `PaperLib.InformationTheory.minSumCN_def`,
  `PaperLib.InformationTheory.minSumCN_le`, `PaperLib.InformationTheory.exists_eq_minSumCN`,
  `PaperLib.InformationTheory.unnormMinSumVN`, `PaperLib.InformationTheory.unnormMinSumVN_def`,
  `PaperLib.InformationTheory.minSumVN`, `PaperLib.InformationTheory.minSumVN_def`,
  `PaperLib.InformationTheory.minSumVN_nonneg`,
  `PaperLib.InformationTheory.isNormalizedLLR_minSumVN`,
  `PaperLib.InformationTheory.isNormalizedLLR_minSumCN`,
  `PaperLib.InformationTheory.minSumCN_eq_zero_iff`,
  `PaperLib.InformationTheory.minSumVN_eq_zero_iff`.
* `PaperLib.InformationTheory.argMinLLR`, `PaperLib.InformationTheory.argMinLLR_le`,
  `PaperLib.InformationTheory.argMinLLR_eq_of_unique_zero`,
  `PaperLib.InformationTheory.polarSCDecode`,
  `PaperLib.InformationTheory.polarSCDecode_snd_eq_encode`,
  `PaperLib.InformationTheory.polarSCDecode_noiseless_recovery`.
-/

public section

namespace PaperLib.InformationTheory

/-! ### 1. Normalized Log-Likelihood Ratios and Channel Intrinsic LLRs -/

section NormalizedLLR

/-- A reliability vector $L : F \to \mathbb{R}$ is *normalized* if $L(\alpha) \ge 0$ for all
$\alpha \in F$ and $L(\alpha_0) = 0$ for at least one $\alpha_0 \in F$. -/
def IsNormalizedLLR {F : Type*} (L : F → ℝ) : Prop :=
  (∀ α : F, 0 ≤ L α) ∧ ∃ α₀ : F, L α₀ = 0

/-- Definitional unfolding of `PaperLib.InformationTheory.IsNormalizedLLR`. -/
theorem isNormalizedLLR_def {F : Type*} (L : F → ℝ) :
    IsNormalizedLLR L ↔ (∀ α : F, 0 ≤ L α) ∧ ∃ α₀ : F, L α₀ = 0 :=
  Iff.rfl

/-- Equivalent characterization of `PaperLib.InformationTheory.IsNormalizedLLR`. -/
theorem isNormalizedLLR_iff {F : Type*} (L : F → ℝ) :
    IsNormalizedLLR L ↔ (∀ α : F, 0 ≤ L α) ∧ ∃ α₀ : F, L α₀ = 0 :=
  Iff.rfl

theorem IsNormalizedLLR.nonneg {F : Type*} {L : F → ℝ} (hL : IsNormalizedLLR L) (α : F) :
    0 ≤ L α :=
  hL.1 α

theorem IsNormalizedLLR.exists_zero {F : Type*} {L : F → ℝ} (hL : IsNormalizedLLR L) :
    ∃ α₀ : F, L α₀ = 0 :=
  hL.2

/-- For a finite nonempty alphabet $F$, a normalized reliability vector $L : F \to \mathbb{R}$ has
minimum $\min_{\alpha \in F} L(\alpha) = 0$. -/
theorem IsNormalizedLLR.inf'_eq_zero {F : Type*} [Fintype F] [Nonempty F] {L : F → ℝ}
    (hL : IsNormalizedLLR L) :
    Finset.univ.inf' Finset.univ_nonempty L = 0 := by
  obtain ⟨α₀, hα₀⟩ := hL.exists_zero
  apply le_antisymm
  · exact (Finset.inf'_le L (Finset.mem_univ α₀)).trans_eq hα₀
  · rw [Finset.le_inf'_iff]
    intro α _
    exact hL.nonneg α

/-- Over a finite nonempty alphabet $F$, $L : F \to \mathbb{R}$ is normalized if and only if
$\min_{\alpha \in F} L(\alpha) = 0$. -/
theorem isNormalizedLLR_iff_inf'_eq_zero {F : Type*} [Fintype F] [Nonempty F] (L : F → ℝ) :
    IsNormalizedLLR L ↔ Finset.univ.inf' Finset.univ_nonempty L = 0 := by
  constructor
  · exact IsNormalizedLLR.inf'_eq_zero
  · intro hmin
    refine ⟨fun α ↦ hmin ▸ Finset.inf'_le L (Finset.mem_univ α), ?_⟩
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
    exact ⟨α₀, hα₀.symm.trans hmin⟩

/-- The intrinsic channel log-likelihood ratio
$L^{(0)}(\alpha) = \log P(\hat{\alpha}) - \log P(\alpha)$ relative to a maximum-likelihood symbol
$\hat{\alpha}$. -/
noncomputable def intrinsicLLR {F : Type*} (P : F → ℝ) (αHat α : F) : ℝ :=
  Real.log (P αHat) - Real.log (P α)

/-- Explicit formula for `PaperLib.InformationTheory.intrinsicLLR`. -/
theorem intrinsicLLR_def {F : Type*} (P : F → ℝ) (αHat α : F) :
    intrinsicLLR P αHat α = Real.log (P αHat) - Real.log (P α) :=
  (rfl)

/-- The intrinsic LLR vanishes at the reference symbol $\hat{\alpha}$. -/
@[simp]
theorem intrinsicLLR_self {F : Type*} (P : F → ℝ) (αHat : F) :
    intrinsicLLR P αHat αHat = 0 :=
  sub_self (Real.log (P αHat))

/-- When $0 < P(\alpha) \le P(\hat{\alpha})$, the intrinsic LLR is nonnegative. -/
theorem intrinsicLLR_nonneg {F : Type*} {P : F → ℝ} {αHat α : F}
    (hpos : 0 < P α) (hle : P α ≤ P αHat) :
    0 ≤ intrinsicLLR P αHat α :=
  sub_nonneg.mpr (Real.log_le_log hpos hle)

/-- When $P(\alpha) > 0$ for all $\alpha$ and $\hat{\alpha}$ maximizes $P$, `intrinsicLLR P αHat`
is a normalized reliability vector. -/
theorem isNormalizedLLR_intrinsicLLR {F : Type*} {P : F → ℝ} (hpos : ∀ α, 0 < P α)
    {αHat : F} (hmax : ∀ α, P α ≤ P αHat) :
    IsNormalizedLLR (intrinsicLLR P αHat) :=
  ⟨fun α ↦ intrinsicLLR_nonneg (hpos α) (hmax α), ⟨αHat, intrinsicLLR_self P αHat⟩⟩

end NormalizedLLR

/-! ### 2. Min-Sum Check-Node and Variable-Node Updates -/

section MinSumUpdates

/-- The Min-Sum check-node (CN) update
$\mathrm{CN}_{\mathrm{MS}}(\gamma, L_1, L_2)(\beta) =
\min_{\eta \in F} \bigl( L_1(\beta + \eta) + L_2(\gamma \eta) \bigr)$. -/
def minSumCN {F : Type*} [Field F] [Fintype F] (γ : F) (L₁ L₂ : F → ℝ) (β : F) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun η : F ↦ L₁ (β + η) + L₂ (γ * η)

/-- Explicit `Finset.inf'` formula for `PaperLib.InformationTheory.minSumCN`. -/
theorem minSumCN_def {F : Type*} [Field F] [Fintype F] (γ : F) (L₁ L₂ : F → ℝ) (β : F) :
    minSumCN γ L₁ L₂ β =
      Finset.univ.inf' Finset.univ_nonempty fun η : F ↦ L₁ (β + η) + L₂ (γ * η) :=
  (rfl)

theorem minSumCN_le {F : Type*} [Field F] [Fintype F] (γ : F) (L₁ L₂ : F → ℝ) (β η : F) :
    minSumCN γ L₁ L₂ β ≤ L₁ (β + η) + L₂ (γ * η) :=
  Finset.inf'_le (fun η : F ↦ L₁ (β + η) + L₂ (γ * η)) (Finset.mem_univ η)

theorem exists_eq_minSumCN {F : Type*} [Field F] [Fintype F] (γ : F) (L₁ L₂ : F → ℝ) (β : F) :
    ∃ η : F, L₁ (β + η) + L₂ (γ * η) = minSumCN γ L₁ L₂ β := by
  obtain ⟨η, _, hη⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun η : F ↦ L₁ (β + η) + L₂ (γ * η))
  exact ⟨η, hη.symm⟩

/-- The unnormalized Min-Sum variable-node (VN) update
$\widetilde{\mathrm{VN}}_{\mathrm{MS}}(\gamma, \hat{u}, L_1, L_2)(\eta) =
L_1(\hat{u} + \eta) + L_2(\gamma \eta)$. -/
def unnormMinSumVN {F : Type*} [Field F] (γ uHat : F) (L₁ L₂ : F → ℝ) (η : F) : ℝ :=
  L₁ (uHat + η) + L₂ (γ * η)

/-- Explicit formula for `PaperLib.InformationTheory.unnormMinSumVN`. -/
theorem unnormMinSumVN_def {F : Type*} [Field F] (γ uHat : F) (L₁ L₂ : F → ℝ) (η : F) :
    unnormMinSumVN γ uHat L₁ L₂ η = L₁ (uHat + η) + L₂ (γ * η) :=
  (rfl)

/-- The normalized Min-Sum variable-node (VN) update
$\mathrm{VN}_{\mathrm{MS}}(\gamma, \hat{u}, L_1, L_2)(\eta) =
\widetilde{\mathrm{VN}}_{\mathrm{MS}}(\gamma, \hat{u}, L_1, L_2)(\eta) -
\min_{\eta' \in F} \widetilde{\mathrm{VN}}_{\mathrm{MS}}(\gamma, \hat{u}, L_1, L_2)(\eta')$. -/
def minSumVN {F : Type*} [Field F] [Fintype F] (γ uHat : F) (L₁ L₂ : F → ℝ) (η : F) : ℝ :=
  unnormMinSumVN γ uHat L₁ L₂ η -
    Finset.univ.inf' Finset.univ_nonempty (unnormMinSumVN γ uHat L₁ L₂)

/-- Explicit formula for `PaperLib.InformationTheory.minSumVN`. -/
theorem minSumVN_def {F : Type*} [Field F] [Fintype F] (γ uHat : F) (L₁ L₂ : F → ℝ)
    (η : F) :
    minSumVN γ uHat L₁ L₂ η =
      unnormMinSumVN γ uHat L₁ L₂ η -
        Finset.univ.inf' Finset.univ_nonempty (unnormMinSumVN γ uHat L₁ L₂) :=
  (rfl)

/-- Every entry of `minSumVN` is nonnegative. -/
theorem minSumVN_nonneg {F : Type*} [Field F] [Fintype F] (γ uHat : F) (L₁ L₂ : F → ℝ)
    (η : F) :
    0 ≤ minSumVN γ uHat L₁ L₂ η :=
  sub_nonneg.mpr (Finset.inf'_le (unnormMinSumVN γ uHat L₁ L₂) (Finset.mem_univ η))

/-- For any $L_1, L_2 : F \to \mathbb{R}$ and $\hat{u} \in F$, `minSumVN γ uHat L₁ L₂` is
normalized. -/
theorem isNormalizedLLR_minSumVN {F : Type*} [Field F] [Fintype F] (γ uHat : F)
    (L₁ L₂ : F → ℝ) :
    IsNormalizedLLR (minSumVN γ uHat L₁ L₂) := by
  refine ⟨minSumVN_nonneg γ uHat L₁ L₂, ?_⟩
  obtain ⟨η₀, _, hη₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (unnormMinSumVN γ uHat L₁ L₂)
  exact ⟨η₀, sub_eq_zero.mpr hη₀.symm⟩

/-- When $\gamma \neq 0$ and $L_1, L_2$ are normalized, `minSumCN γ L₁ L₂` is normalized. -/
theorem isNormalizedLLR_minSumCN {F : Type*} [Field F] [Fintype F] {γ : F} (hγ : γ ≠ 0)
    {L₁ L₂ : F → ℝ} (hL₁ : IsNormalizedLLR L₁) (hL₂ : IsNormalizedLLR L₂) :
    IsNormalizedLLR (minSumCN γ L₁ L₂) := by
  refine ⟨fun β ↦ ?_, ?_⟩
  · rw [minSumCN_def, Finset.le_inf'_iff]
    intro η _
    exact add_nonneg (hL₁.nonneg (β + η)) (hL₂.nonneg (γ * η))
  · obtain ⟨α₁, hα₁⟩ := hL₁.exists_zero
    obtain ⟨α₂, hα₂⟩ := hL₂.exists_zero
    refine ⟨α₁ - γ⁻¹ * α₂, le_antisymm ?_ ?_⟩
    · calc
        minSumCN γ L₁ L₂ (α₁ - γ⁻¹ * α₂)
          ≤ L₁ ((α₁ - γ⁻¹ * α₂) + γ⁻¹ * α₂) + L₂ (γ * (γ⁻¹ * α₂)) :=
            minSumCN_le γ L₁ L₂ _ (γ⁻¹ * α₂)
        _ = L₁ α₁ + L₂ α₂ := by
            rw [sub_add_cancel, mul_inv_cancel_left₀ hγ]
        _ = 0 := by rw [hα₁, hα₂, add_zero]
    · rw [minSumCN_def, Finset.le_inf'_iff]
      intro η _
      exact add_nonneg (hL₁.nonneg _) (hL₂.nonneg _)

/-- Sharp-zero characterization of `minSumCN`: if $\gamma \neq 0$, $L_1 \ge 0$ vanishes uniquely at
$u_0 + u_1$, and $L_2 \ge 0$ vanishes uniquely at $\gamma u_1$, then
$\mathrm{CN}_{\mathrm{MS}}(\gamma, L_1, L_2)(\beta) = 0 \iff \beta = u_0$. -/
theorem minSumCN_eq_zero_iff {F : Type*} [Field F] [Fintype F] {γ : F} (hγ : γ ≠ 0)
    {L₁ L₂ : F → ℝ} (hL₁_nonneg : ∀ α, 0 ≤ L₁ α) (hL₂_nonneg : ∀ α, 0 ≤ L₂ α)
    {u₀ u₁ : F} (hL₁_zero : ∀ α, L₁ α = 0 ↔ α = u₀ + u₁)
    (hL₂_zero : ∀ α, L₂ α = 0 ↔ α = γ * u₁) (β : F) :
    minSumCN γ L₁ L₂ β = 0 ↔ β = u₀ := by
  constructor
  · intro hmin
    obtain ⟨η, hη⟩ := exists_eq_minSumCN γ L₁ L₂ β
    have hsum : L₁ (β + η) + L₂ (γ * η) = 0 := hη.trans hmin
    have h1 : L₁ (β + η) = 0 :=
      le_antisymm (by linarith [hL₂_nonneg (γ * η)]) (hL₁_nonneg (β + η))
    have h2 : L₂ (γ * η) = 0 :=
      le_antisymm (by linarith [hL₁_nonneg (β + η)]) (hL₂_nonneg (γ * η))
    have hη_eq : η = u₁ := mul_left_cancel₀ hγ ((hL₂_zero (γ * η)).mp h2)
    have hsum_eq : β + η = u₀ + u₁ := (hL₁_zero (β + η)).mp h1
    rw [hη_eq] at hsum_eq
    exact add_right_cancel hsum_eq
  · intro hβ
    rw [hβ]
    apply le_antisymm
    · calc
        minSumCN γ L₁ L₂ u₀
          ≤ L₁ (u₀ + u₁) + L₂ (γ * u₁) := minSumCN_le γ L₁ L₂ u₀ u₁
        _ = 0 := by
            rw [(hL₁_zero (u₀ + u₁)).mpr rfl, (hL₂_zero (γ * u₁)).mpr rfl, add_zero]
    · rw [minSumCN_def, Finset.le_inf'_iff]
      intro η _
      exact add_nonneg (hL₁_nonneg _) (hL₂_nonneg _)

/-- Sharp-zero characterization of `minSumVN`: if $\gamma \neq 0$, $L_1 \ge 0$ vanishes uniquely at
$u_0 + u_1$, and $L_2 \ge 0$ vanishes uniquely at $\gamma u_1$, then
$\mathrm{VN}_{\mathrm{MS}}(\gamma, u_0, L_1, L_2)(\eta) = 0 \iff \eta = u_1$. -/
theorem minSumVN_eq_zero_iff {F : Type*} [Field F] [Fintype F] {γ : F} (hγ : γ ≠ 0)
    {L₁ L₂ : F → ℝ} (hL₁_nonneg : ∀ α, 0 ≤ L₁ α) (hL₂_nonneg : ∀ α, 0 ≤ L₂ α)
    {u₀ u₁ : F} (hL₁_zero : ∀ α, L₁ α = 0 ↔ α = u₀ + u₁)
    (hL₂_zero : ∀ α, L₂ α = 0 ↔ α = γ * u₁) (η : F) :
    minSumVN γ u₀ L₁ L₂ η = 0 ↔ η = u₁ := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty (unnormMinSumVN γ u₀ L₁ L₂) = 0 := by
    apply le_antisymm
    · calc
        Finset.univ.inf' Finset.univ_nonempty (unnormMinSumVN γ u₀ L₁ L₂)
          ≤ unnormMinSumVN γ u₀ L₁ L₂ u₁ :=
            Finset.inf'_le (unnormMinSumVN γ u₀ L₁ L₂) (Finset.mem_univ u₁)
        _ = 0 := by
            rw [unnormMinSumVN_def, (hL₁_zero (u₀ + u₁)).mpr rfl,
              (hL₂_zero (γ * u₁)).mpr rfl, add_zero]
    · rw [Finset.le_inf'_iff]
      intro η' _
      exact add_nonneg (hL₁_nonneg _) (hL₂_nonneg _)
  rw [minSumVN_def, hinf, sub_zero, unnormMinSumVN_def]
  constructor
  · intro hsum
    have h2 : L₂ (γ * η) = 0 :=
      le_antisymm (by linarith [hL₁_nonneg (u₀ + η)]) (hL₂_nonneg (γ * η))
    exact mul_left_cancel₀ hγ ((hL₂_zero (γ * η)).mp h2)
  · intro hη
    rw [hη, (hL₁_zero (u₀ + u₁)).mpr rfl, (hL₂_zero (γ * u₁)).mpr rfl, add_zero]

end MinSumUpdates

/-! ### 3. Successive Cancellation Min-Sum Decoder and Exact Noiseless Recovery -/

section SCDecoder

private lemma add_two_pow_lt {t n : ℕ} (ht : t < 2 ^ n) : t + 2 ^ n < 2 ^ (n + 1) := by
  rw [pow_succ']
  omega

private lemma sub_two_pow_lt {i n : ℕ} (hi : i < 2 ^ (n + 1)) : i - 2 ^ n < 2 ^ n := by
  rw [pow_succ'] at hi
  omega

/-- Deterministic symbol decision minimizing a reliability vector $L : F \to \mathbb{R}$ over a
finite nonempty alphabet $F$. -/
noncomputable def argMinLLR {F : Type*} [Fintype F] [Nonempty F] (L : F → ℝ) : F :=
  (Finset.exists_min_image Finset.univ L Finset.univ_nonempty).choose

theorem argMinLLR_le {F : Type*} [Fintype F] [Nonempty F] (L : F → ℝ) (α : F) :
    L (argMinLLR L) ≤ L α :=
  (Finset.exists_min_image Finset.univ L Finset.univ_nonempty).choose_spec.2 α
    (Finset.mem_univ α)

/-- When $L \ge 0$ vanishes uniquely at $x_0 \in F$, `argMinLLR L = x₀`. -/
theorem argMinLLR_eq_of_unique_zero {F : Type*} [Fintype F] [Nonempty F] {L : F → ℝ} {x₀ : F}
    (hnonneg : ∀ α, 0 ≤ L α) (hzero : ∀ α, L α = 0 ↔ α = x₀) :
    argMinLLR L = x₀ := by
  have hle : L (argMinLLR L) ≤ 0 := (argMinLLR_le L x₀).trans_eq ((hzero x₀).mpr rfl)
  exact (hzero (argMinLLR L)).mp (le_antisymm hle (hnonneg (argMinLLR L)))

private def upperLayerCoeffs {F : Type*} (n : ℕ)
    (γ : (l : Fin (n + 1)) → Fin (2 ^ n) → F) :
    (l : Fin n) → Fin (2 ^ (n - 1)) → F :=
  fun l t ↦ γ l.succ ⟨t.val, Nat.lt_of_lt_of_le t.isLt
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

private def lowerLayerCoeffs {F : Type*} (n : ℕ)
    (γ : (l : Fin (n + 1)) → Fin (2 ^ n) → F) :
    (l : Fin n) → Fin (2 ^ (n - 1)) → F :=
  fun l t ↦
    match n, l, t with
    | 0, l, _ => l.elim0
    | m + 1, l, t =>
      γ l.succ ⟨t.val + 2 ^ m, by
        have ht := t.isLt
        simp only [Nat.add_sub_cancel] at ht
        exact add_two_pow_lt ht⟩

/-- Recursive tree-based Successive Cancellation Min-Sum (SC-MS) decoder of block exponent
$n \in \mathbb{N}$ with information set `infoSet`, stage kernel coefficients $\gamma$, and
channel LLRs `L0`, returning `(uHat, xHat)` where `uHat` is the decoded source vector and `xHat`
is the back-propagated codeword estimate. -/
noncomputable def polarSCDecode {F : Type*} [Field F] [Fintype F] [Nonempty F] :
    (n : ℕ) → Finset (Fin (2 ^ n)) → ((l : Fin n) → Fin (2 ^ (n - 1)) → F) →
      (Fin (2 ^ n) → F → ℝ) → (Fin (2 ^ n) → F) × (Fin (2 ^ n) → F)
  | 0, infoSet, _, L0 =>
    let u0 : F := if (0 : Fin 1) ∈ infoSet then argMinLLR (L0 0) else 0
    (fun _ ↦ u0, fun _ ↦ u0)
  | n + 1, infoSet, γ, L0 =>
    let LUpper : Fin (2 ^ n) → F → ℝ :=
      fun t ↦ minSumCN (γ 0 t) (L0 ⟨t.val, by omega⟩) (L0 ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩)
    let infoUpper : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (⟨t.val, by omega⟩ : Fin (2 ^ (n + 1))) ∈ infoSet
    let resUpper := polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper
    let LLower : Fin (2 ^ n) → F → ℝ :=
      fun t ↦ minSumVN (γ 0 t) (resUpper.2 t)
        (L0 ⟨t.val, by omega⟩) (L0 ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩)
    let infoLower : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩ : Fin (2 ^ (n + 1))) ∈ infoSet
    let resLower := polarSCDecode n infoLower (lowerLayerCoeffs n γ) LLower
    let uHat : Fin (2 ^ (n + 1)) → F := fun i ↦
      if hi : i.val < 2 ^ n then resUpper.1 ⟨i.val, hi⟩
      else resLower.1 ⟨i.val - 2 ^ n, sub_two_pow_lt i.isLt⟩
    let xHat : Fin (2 ^ (n + 1)) → F := fun i ↦
      if hi : i.val < 2 ^ n then
        resUpper.2 ⟨i.val, hi⟩ + resLower.2 ⟨i.val, hi⟩
      else
        γ 0 ⟨i.val - 2 ^ n, sub_two_pow_lt i.isLt⟩ *
          resLower.2 ⟨i.val - 2 ^ n, sub_two_pow_lt i.isLt⟩
    (uHat, xHat)

private lemma butterflyUpperIndex_stage1 (n t : ℕ) (ht : t < 2 ^ n) :
    butterflyUpperIndex (n + 1) 1 t = t := by
  rw [butterflyUpperIndex_def, Nat.add_sub_cancel, Nat.mod_eq_of_lt ht]
  omega

private lemma butterflyLowerIndex_stage1 (n t : ℕ) (ht : t < 2 ^ n) :
    butterflyLowerIndex (n + 1) 1 t = t + 2 ^ n := by
  rw [butterflyLowerIndex_def, Nat.add_sub_cancel, Nat.mod_eq_of_lt ht]
  omega

private lemma butterflyUpperIndex_shift_lt (n l t : ℕ) :
    butterflyUpperIndex (n + 1) (l + 1) t = butterflyUpperIndex n l t := by
  rw [butterflyUpperIndex_def, butterflyUpperIndex_def,
    show n + 1 - (l + 1) = n - l by omega]

private lemma butterflyLowerIndex_shift_lt (n l t : ℕ) :
    butterflyLowerIndex (n + 1) (l + 1) t = butterflyLowerIndex n l t := by
  rw [butterflyLowerIndex_def, butterflyLowerIndex_def,
    show n + 1 - (l + 1) = n - l by omega]

private lemma butterflyUpperIndex_shift_add {m l t : ℕ} (hl : 1 ≤ l ∧ l ≤ m + 1) :
    butterflyUpperIndex (m + 2) (l + 1) (t + 2 ^ m) =
      butterflyUpperIndex (m + 1) l t + 2 ^ (m + 1) := by
  have hd1 : m + 2 - (l + 1) = m + 1 - l := by omega
  have hd2 : m + 1 - l ≤ m := by omega
  have hpow : 2 ^ m = 2 ^ (m - (m + 1 - l)) * 2 ^ (m + 1 - l) := by
    rw [← pow_add]
    congr 1
    omega
  have hmod : (t + 2 ^ m) % 2 ^ (m + 1 - l) = t % 2 ^ (m + 1 - l) := by
    rw [hpow, add_comm, mul_comm (2 ^ (m - (m + 1 - l))), Nat.mul_add_mod_self_left]
  have hmod_le : t % 2 ^ (m + 1 - l) ≤ t := Nat.mod_le t _
  rw [butterflyUpperIndex_def, butterflyUpperIndex_def, hd1, hmod]
  have h1 : t % 2 ^ (m + 1 - l) ≤ 2 * t := by omega
  have h2 : t % 2 ^ (m + 1 - l) ≤ 2 * (t + 2 ^ m) := by omega
  zify [h1, h2]
  rw [pow_succ' (2 : ℤ) m]
  ring

private lemma butterflyLowerIndex_shift_add {m l t : ℕ} (hl : 1 ≤ l ∧ l ≤ m + 1) :
    butterflyLowerIndex (m + 2) (l + 1) (t + 2 ^ m) =
      butterflyLowerIndex (m + 1) l t + 2 ^ (m + 1) := by
  have hd1 : m + 2 - (l + 1) = m + 1 - l := by omega
  have hd2 : m + 1 - l ≤ m := by omega
  have hpow : 2 ^ m = 2 ^ (m - (m + 1 - l)) * 2 ^ (m + 1 - l) := by
    rw [← pow_add]
    congr 1
    omega
  have hmod : (t + 2 ^ m) % 2 ^ (m + 1 - l) = t % 2 ^ (m + 1 - l) := by
    rw [hpow, add_comm, mul_comm (2 ^ (m - (m + 1 - l))), Nat.mul_add_mod_self_left]
  have hmod_le : t % 2 ^ (m + 1 - l) ≤ t := Nat.mod_le t _
  rw [butterflyLowerIndex_def, butterflyLowerIndex_def, hd1, hmod]
  have h1 : t % 2 ^ (m + 1 - l) ≤ 2 ^ (m + 1 - l) + 2 * t := by omega
  have h2 : t % 2 ^ (m + 1 - l) ≤ 2 ^ (m + 1 - l) + 2 * (t + 2 ^ m) := by omega
  zify [h1, h2]
  rw [pow_succ' (2 : ℤ) m]
  ring

private lemma butterflyStageVec_shift_upper {F : Type*} [Field F] (n l : ℕ)
    (hl : 1 ≤ l ∧ l ≤ n) (γ : Fin (2 ^ n) → F) (u : Fin (2 ^ (n + 1)) → F)
    (t : Fin (2 ^ n)) :
    butterflyStageVec (n + 1) (l + 1) ⟨Nat.succ_pos l, Nat.succ_le_succ hl.2⟩ γ u
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩ =
      butterflyStageVec n l hl
        (fun s : Fin (2 ^ (n - 1)) ↦ γ ⟨s.val, Nat.lt_of_lt_of_le s.isLt
          (Nat.pow_le_pow_right (by decide) (by omega))⟩)
        (fun s : Fin (2 ^ n) ↦ u ⟨s.val, Nat.lt_of_lt_of_le s.isLt
          (Nat.pow_le_pow_right (by decide) (by omega))⟩) t := by
  have hl' : 1 ≤ l + 1 ∧ l + 1 ≤ n + 1 := ⟨Nat.succ_pos l, Nat.succ_le_succ hl.2⟩
  rcases hsb : (butterflyIndexEquiv n l hl).symm t with ⟨s, b⟩
  have hs_lt : s.val < 2 ^ n :=
    Nat.lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have ht_eq : t = (butterflyIndexEquiv n l hl) (s, b) :=
    (Equiv.symm_apply_eq _).mp hsb
  let s' : Fin (2 ^ ((n + 1) - 1)) := ⟨s.val, hs_lt⟩
  cases b using Fin.cases with
  | zero =>
    have ht_val :
        (⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩ :
          Fin (2 ^ (n + 1))) =
        ⟨butterflyUpperIndex (n + 1) (l + 1) s'.val,
          butterflyUpperIndex_lt (n + 1) (l + 1) s'.val hl' s'.isLt⟩ := by
      ext
      dsimp only [s']
      have h1 := congrArg Fin.val ht_eq
      rw [butterflyIndexEquiv_apply] at h1
      dsimp only at h1
      rw [h1, butterflyUpperIndex_shift_lt]
      rfl
    have ht_n :
        t = ⟨butterflyUpperIndex n l s.val, butterflyUpperIndex_lt n l s.val hl s.isLt⟩ := by
      ext
      have h1 := congrArg Fin.val ht_eq
      rw [butterflyIndexEquiv_apply] at h1
      exact h1
    rw [ht_val, butterflyStageVec_theta (n + 1) (l + 1) hl' γ u s']
    conv_rhs => rw [ht_n, butterflyStageVec_theta]
    simp [butterflyUpperIndex_shift_lt, butterflyLowerIndex_shift_lt, s']
  | succ b' =>
    cases b' using Fin.cases with
    | zero =>
      have ht_val :
          (⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩ :
            Fin (2 ^ (n + 1))) =
          ⟨butterflyLowerIndex (n + 1) (l + 1) s'.val,
            butterflyLowerIndex_lt (n + 1) (l + 1) s'.val hl' s'.isLt⟩ := by
        ext
        dsimp only [s']
        have h1 := congrArg Fin.val ht_eq
        rw [butterflyIndexEquiv_apply] at h1
        dsimp only at h1
        rw [h1, butterflyLowerIndex_shift_lt]
        rfl
      have ht_n :
          t = ⟨butterflyLowerIndex n l s.val, butterflyLowerIndex_lt n l s.val hl s.isLt⟩ := by
        ext
        have h1 := congrArg Fin.val ht_eq
        rw [butterflyIndexEquiv_apply] at h1
        exact h1
      rw [ht_val, butterflyStageVec_phi (n + 1) (l + 1) hl' γ u s']
      conv_rhs => rw [ht_n, butterflyStageVec_phi]
      simp [butterflyLowerIndex_shift_lt, s']
    | succ b'' => exact b''.elim0

private lemma butterflyStageVec_shift_lower {F : Type*} [Field F] (m l : ℕ)
    (hl : 1 ≤ l ∧ l ≤ m + 1) (γ : Fin (2 ^ (m + 1)) → F) (u : Fin (2 ^ (m + 2)) → F)
    (t : Fin (2 ^ (m + 1))) :
    butterflyStageVec (m + 2) (l + 1) ⟨Nat.succ_pos l, Nat.succ_le_succ hl.2⟩ γ u
        ⟨t.val + 2 ^ (m + 1), add_two_pow_lt t.isLt⟩ =
      butterflyStageVec (m + 1) l hl
        (fun s : Fin (2 ^ m) ↦ γ ⟨s.val + 2 ^ m, add_two_pow_lt s.isLt⟩)
        (fun s : Fin (2 ^ (m + 1)) ↦ u ⟨s.val + 2 ^ (m + 1), add_two_pow_lt s.isLt⟩) t := by
  have hl' : 1 ≤ l + 1 ∧ l + 1 ≤ m + 2 := ⟨Nat.succ_pos l, Nat.succ_le_succ hl.2⟩
  rcases hsb : (butterflyIndexEquiv (m + 1) l hl).symm t with ⟨s, b⟩
  have hs_lt' : s.val < 2 ^ m := by simp
  have hs_lt : s.val + 2 ^ m < 2 ^ (m + 1) := add_two_pow_lt hs_lt'
  have ht_eq : t = (butterflyIndexEquiv (m + 1) l hl) (s, b) :=
    (Equiv.symm_apply_eq _).mp hsb
  let s' : Fin (2 ^ ((m + 2) - 1)) := ⟨s.val + 2 ^ m, hs_lt⟩
  cases b using Fin.cases with
  | zero =>
    have ht_val :
        (⟨t.val + 2 ^ (m + 1), add_two_pow_lt t.isLt⟩ : Fin (2 ^ (m + 2))) =
        ⟨butterflyUpperIndex (m + 2) (l + 1) s'.val,
          butterflyUpperIndex_lt (m + 2) (l + 1) s'.val hl' s'.isLt⟩ := by
      ext
      dsimp only [s']
      have h1 := congrArg Fin.val ht_eq
      rw [butterflyIndexEquiv_apply] at h1
      dsimp only at h1
      rw [h1, butterflyUpperIndex_shift_add hl]
      rfl
    have ht_n :
        t = ⟨butterflyUpperIndex (m + 1) l s.val,
          butterflyUpperIndex_lt (m + 1) l s.val hl s.isLt⟩ := by
      ext
      have h1 := congrArg Fin.val ht_eq
      rw [butterflyIndexEquiv_apply] at h1
      exact h1
    rw [ht_val, butterflyStageVec_theta (m + 2) (l + 1) hl' γ u s']
    conv_rhs => rw [ht_n, butterflyStageVec_theta]
    simp [butterflyUpperIndex_shift_add hl, butterflyLowerIndex_shift_add hl, s']
  | succ b' =>
    cases b' using Fin.cases with
    | zero =>
      have ht_val :
          (⟨t.val + 2 ^ (m + 1), add_two_pow_lt t.isLt⟩ : Fin (2 ^ (m + 2))) =
          ⟨butterflyLowerIndex (m + 2) (l + 1) s'.val,
            butterflyLowerIndex_lt (m + 2) (l + 1) s'.val hl' s'.isLt⟩ := by
        ext
        dsimp only [s']
        have h1 := congrArg Fin.val ht_eq
        rw [butterflyIndexEquiv_apply] at h1
        dsimp only at h1
        rw [h1, butterflyLowerIndex_shift_add hl]
        rfl
      have ht_n :
          t = ⟨butterflyLowerIndex (m + 1) l s.val,
            butterflyLowerIndex_lt (m + 1) l s.val hl s.isLt⟩ := by
        ext
        have h1 := congrArg Fin.val ht_eq
        rw [butterflyIndexEquiv_apply] at h1
        exact h1
      rw [ht_val, butterflyStageVec_phi (m + 2) (l + 1) hl' γ u s']
      conv_rhs => rw [ht_n, butterflyStageVec_phi]
      simp [butterflyLowerIndex_shift_add hl, s']
    | succ b'' => exact b''.elim0

private lemma polarButterflyEncode_succ_split {F : Type*} [Field F] (n : ℕ)
    (γ : (l : Fin (n + 1)) → Fin (2 ^ n) → F) (u : Fin (2 ^ (n + 1)) → F) :
    let uUpper : Fin (2 ^ n) → F :=
      fun t ↦ u ⟨t.val, Nat.lt_of_lt_of_le t.isLt
        (Nat.pow_le_pow_right (by decide) (by omega))⟩
    let uLower : Fin (2 ^ n) → F :=
      fun t ↦ u ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩
    let xUpper := polarButterflyEncode n (upperLayerCoeffs n γ) uUpper
    let xLower := polarButterflyEncode n (lowerLayerCoeffs n γ) uLower
    (∀ t : Fin (2 ^ n),
      polarButterflyEncode (n + 1) γ u
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩ =
        xUpper t + xLower t) ∧
    (∀ t : Fin (2 ^ n),
      polarButterflyEncode (n + 1) γ u
        ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩ =
        γ 0 t * xLower t) := by
  intro uUpper uLower xUpper xLower
  have hfold_succ :
      polarButterflyEncode (n + 1) γ u =
        butterflyStageVec (n + 1) 1 ⟨Nat.succ_pos 0, Nat.succ_pos n⟩ (γ 0)
          (Fin.foldr n (fun (k : Fin n) w ↦
            butterflyStageVec (n + 1) (k.val + 2) ⟨Nat.succ_pos (k.val + 1), k.succ.isLt⟩
              (γ k.succ) w) u) := by
    rw [polarButterflyEncode_def, Fin.foldr_succ]
    rfl
  set w := Fin.foldr n (fun (k : Fin n) acc ↦
    butterflyStageVec (n + 1) (k.val + 2) ⟨Nat.succ_pos (k.val + 1), k.succ.isLt⟩
      (γ k.succ) acc) u
  have hw_upper :
      (fun t : Fin (2 ^ n) ↦
        w ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩) =
        xUpper := by
    have hgen : ∀ (m : ℕ) (hm : m ≤ n) (acc : Fin (2 ^ (n + 1)) → F),
        (fun t : Fin (2 ^ n) ↦
          (Fin.foldr m (fun (k : Fin m) v ↦
            butterflyStageVec (n + 1) (k.val + 2) ⟨Nat.succ_pos (k.val + 1), by omega⟩
              (γ ⟨k.val + 1, by omega⟩) v) acc)
            ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩) =
        Fin.foldr m (fun (k : Fin m) v ↦
          butterflyStageVec n (k.val + 1) ⟨Nat.succ_pos k.val, by omega⟩
            (upperLayerCoeffs n γ ⟨k.val, by omega⟩) v)
          (fun t : Fin (2 ^ n) ↦
            acc ⟨t.val, Nat.lt_of_lt_of_le t.isLt
              (Nat.pow_le_pow_right (by decide) (by omega))⟩) := by
      intro m hm
      induction m with
      | zero =>
        intro acc
        rfl
      | succ m ih =>
        intro acc
        ext t
        rw [Fin.foldr_succ_last, Fin.foldr_succ_last]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hih := ih (Nat.le_of_succ_le hm)
          (butterflyStageVec (n + 1) (m + 2) ⟨Nat.succ_pos (m + 1), by omega⟩
            (γ ⟨m + 1, by omega⟩) acc)
        have h1 := congrFun hih t
        rw [h1]
        have hstep :
            (fun s : Fin (2 ^ n) ↦
              butterflyStageVec (n + 1) (m + 2) ⟨Nat.succ_pos (m + 1), by omega⟩
                (γ ⟨m + 1, by omega⟩) acc
                ⟨s.val, Nat.lt_of_lt_of_le s.isLt
                  (Nat.pow_le_pow_right (by decide) (by omega))⟩) =
            butterflyStageVec n (m + 1) ⟨Nat.succ_pos m, hm⟩
              (upperLayerCoeffs n γ ⟨m, by omega⟩)
              (fun s : Fin (2 ^ n) ↦
                acc ⟨s.val, Nat.lt_of_lt_of_le s.isLt
                  (Nat.pow_le_pow_right (by decide) (by omega))⟩) := by
          ext s
          exact butterflyStageVec_shift_upper n (m + 1) ⟨Nat.succ_pos m, hm⟩
            (γ ⟨m + 1, by omega⟩) acc s
        rw [hstep]
    have hres := hgen n le_rfl u
    dsimp only [xUpper]
    rw [polarButterflyEncode_def]
    exact hres
  have hw_lower :
      (fun t : Fin (2 ^ n) ↦
        w ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩) =
        xLower := by
    cases n with
    | zero =>
      ext t
      fin_cases t
      dsimp only [w, xLower]
      rw [Fin.foldr_zero, polarButterflyEncode_def, Fin.foldr_zero]
    | succ m =>
      have hgen : ∀ (s : ℕ) (hs : s ≤ m + 1) (acc : Fin (2 ^ (m + 2)) → F),
          (fun t : Fin (2 ^ (m + 1)) ↦
            (Fin.foldr s (fun (k : Fin s) v ↦
              butterflyStageVec (m + 2) (k.val + 2) ⟨Nat.succ_pos (k.val + 1), by omega⟩
                (γ ⟨k.val + 1, by omega⟩) v) acc)
              ⟨t.val + 2 ^ (m + 1), add_two_pow_lt t.isLt⟩) =
          Fin.foldr s (fun (k : Fin s) v ↦
            butterflyStageVec (m + 1) (k.val + 1) ⟨Nat.succ_pos k.val, by omega⟩
              (lowerLayerCoeffs (m + 1) γ ⟨k.val, by omega⟩) v)
            (fun t : Fin (2 ^ (m + 1)) ↦
              acc ⟨t.val + 2 ^ (m + 1), add_two_pow_lt t.isLt⟩) := by
        intro s hs
        induction s with
        | zero =>
          intro acc
          rfl
        | succ s ih =>
          intro acc
          ext t
          rw [Fin.foldr_succ_last, Fin.foldr_succ_last]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hih := ih (Nat.le_of_succ_le hs)
            (butterflyStageVec (m + 2) (s + 2) ⟨Nat.succ_pos (s + 1), by omega⟩
              (γ ⟨s + 1, by omega⟩) acc)
          have h1 := congrFun hih t
          rw [h1]
          have hstep :
              (fun r : Fin (2 ^ (m + 1)) ↦
                butterflyStageVec (m + 2) (s + 2) ⟨Nat.succ_pos (s + 1), by omega⟩
                  (γ ⟨s + 1, by omega⟩) acc
                  ⟨r.val + 2 ^ (m + 1), add_two_pow_lt r.isLt⟩) =
              butterflyStageVec (m + 1) (s + 1) ⟨Nat.succ_pos s, hs⟩
                (lowerLayerCoeffs (m + 1) γ ⟨s, by omega⟩)
                (fun r : Fin (2 ^ (m + 1)) ↦
                  acc ⟨r.val + 2 ^ (m + 1), add_two_pow_lt r.isLt⟩) := by
            ext r
            exact butterflyStageVec_shift_lower m (s + 1) ⟨Nat.succ_pos s, hs⟩
              (γ ⟨s + 1, by omega⟩) acc r
          rw [hstep]
      have hres := hgen (m + 1) le_rfl u
      dsimp only [xLower]
      rw [polarButterflyEncode_def]
      exact hres
  constructor
  · intro t
    have hl1 : 1 ≤ 1 ∧ 1 ≤ n + 1 := ⟨le_rfl, Nat.succ_pos n⟩
    have ht_up :
        (⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩ :
          Fin (2 ^ (n + 1))) =
        ⟨butterflyUpperIndex (n + 1) 1 t.val,
          butterflyUpperIndex_lt (n + 1) 1 t.val hl1 t.isLt⟩ := by
      ext
      exact (butterflyUpperIndex_stage1 n t.val t.isLt).symm
    have ht_lo :
        (⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩ : Fin (2 ^ (n + 1))) =
        ⟨butterflyLowerIndex (n + 1) 1 t.val,
          butterflyLowerIndex_lt (n + 1) 1 t.val hl1 t.isLt⟩ := by
      ext
      exact (butterflyLowerIndex_stage1 n t.val t.isLt).symm
    rw [hfold_succ, ht_up, butterflyStageVec_theta, ← ht_up, ← ht_lo]
    have h1 := congrFun hw_upper t
    have h2 := congrFun hw_lower t
    rw [h1, h2]
  · intro t
    have hl1 : 1 ≤ 1 ∧ 1 ≤ n + 1 := ⟨le_rfl, Nat.succ_pos n⟩
    have ht_lo :
        (⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩ : Fin (2 ^ (n + 1))) =
        ⟨butterflyLowerIndex (n + 1) 1 t.val,
          butterflyLowerIndex_lt (n + 1) 1 t.val hl1 t.isLt⟩ := by
      ext
      exact (butterflyLowerIndex_stage1 n t.val t.isLt).symm
    rw [hfold_succ, ht_lo, butterflyStageVec_phi, ← ht_lo, congrFun hw_lower t]

/-- The second component of `polarSCDecode` equals `polarButterflyEncode` applied to its first
component. -/
theorem polarSCDecode_snd_eq_encode {F : Type*} [Field F] [Fintype F] [Nonempty F]
    (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) (γ : (l : Fin n) → Fin (2 ^ (n - 1)) → F)
    (L0 : Fin (2 ^ n) → F → ℝ) :
    (polarSCDecode n infoSet γ L0).2 =
      polarButterflyEncode n γ (polarSCDecode n infoSet γ L0).1 := by
  induction n with
  | zero =>
    ext i
    fin_cases i
    rw [polarButterflyEncode_def, Fin.foldr_zero]
    rfl
  | succ n ih =>
    set LUpper : Fin (2 ^ n) → F → ℝ :=
      fun t ↦ minSumCN (γ 0 t) (L0 ⟨t.val, by omega⟩) (L0 ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩)
    set infoUpper : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (⟨t.val, by omega⟩ : Fin (2 ^ (n + 1))) ∈ infoSet
    set resUpper := polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper
    set LLower : Fin (2 ^ n) → F → ℝ :=
      fun t ↦ minSumVN (γ 0 t) (resUpper.2 t)
        (L0 ⟨t.val, by omega⟩) (L0 ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩)
    set infoLower : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩ : Fin (2 ^ (n + 1))) ∈ infoSet
    set resLower := polarSCDecode n infoLower (lowerLayerCoeffs n γ) LLower
    have ihU : resUpper.2 = polarButterflyEncode n (upperLayerCoeffs n γ) resUpper.1 :=
      ih infoUpper (upperLayerCoeffs n γ) LUpper
    have ihL : resLower.2 = polarButterflyEncode n (lowerLayerCoeffs n γ) resLower.1 :=
      ih infoLower (lowerLayerCoeffs n γ) LLower
    have hsplit := polarButterflyEncode_succ_split n γ (polarSCDecode (n + 1) infoSet γ L0).1
    have huU :
        (fun t : Fin (2 ^ n) ↦
          (polarSCDecode (n + 1) infoSet γ L0).1
            ⟨t.val, Nat.lt_of_lt_of_le t.isLt
              (Nat.pow_le_pow_right (by decide) (by omega))⟩) =
        resUpper.1 := by
      ext t
      simp [polarSCDecode, t.isLt, resUpper, infoUpper, LUpper]
    have huL :
        (fun t : Fin (2 ^ n) ↦
          (polarSCDecode (n + 1) infoSet γ L0).1
            ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩) =
        resLower.1 := by
      ext t
      have hnot : ¬(t.val + 2 ^ n < 2 ^ n) := by omega
      simp [polarSCDecode, hnot, resLower, infoLower, LLower, resUpper, infoUpper, LUpper]
    ext i
    by_cases hi : i.val < 2 ^ n
    · have h1 := hsplit.1 ⟨i.val, hi⟩
      rw [huU, huL, ← ihU, ← ihL] at h1
      simpa [polarSCDecode, hi, resUpper, resLower, infoUpper, infoLower, LUpper, LLower] using
        h1.symm
    · have hi' : i.val - 2 ^ n < 2 ^ n := sub_two_pow_lt i.isLt
      have h2 := hsplit.2 ⟨i.val - 2 ^ n, hi'⟩
      have hidx :
          (⟨(⟨i.val - 2 ^ n, hi'⟩ : Fin (2 ^ n)).val + 2 ^ n,
            add_two_pow_lt hi'⟩ : Fin (2 ^ (n + 1))) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.not_lt.mp hi))
      rw [hidx, huL, ← ihL] at h2
      simpa [polarSCDecode, hi, resUpper, resLower, infoUpper, infoLower, LUpper, LLower] using
        h2.symm

/-- **Exact Noiseless Recovery of SC-MS Decoding**: if all stage kernel coefficients
$\gamma^{(l)}_t$ are nonzero, the source vector $u$ vanishes outside `infoSet`, and every channel
LLR $L^{(0)}_i$ is nonnegative and vanishes uniquely at the encoded coordinate
$x_i = (\mathrm{polarButterflyEncode}\; n\; \gamma\; u)_i$, then `polarSCDecode` recovers
$\hat{u} = u$ and back-propagates $\hat{x} = x$. -/
theorem polarSCDecode_noiseless_recovery {F : Type*} [Field F] [Fintype F] [Nonempty F]
    (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) {γ : (l : Fin n) → Fin (2 ^ (n - 1)) → F}
    (hγ : ∀ l t, γ l t ≠ 0) {u : Fin (2 ^ n) → F} (hu : ∀ i ∉ infoSet, u i = 0)
    (L0 : Fin (2 ^ n) → F → ℝ) (hnonneg : ∀ i α, 0 ≤ L0 i α)
    (hzero : ∀ i α, L0 i α = 0 ↔ α = polarButterflyEncode n γ u i) :
    polarSCDecode n infoSet γ L0 = (u, polarButterflyEncode n γ u) := by
  induction n with
  | zero =>
    have hu0 : u 0 = polarButterflyEncode 0 γ u 0 := by
      rw [polarButterflyEncode_def, Fin.foldr_zero]
    have hres0 : (polarSCDecode 0 infoSet γ L0).1 0 = u 0 := by
      dsimp only [polarSCDecode]
      split_ifs with h0
      · exact argMinLLR_eq_of_unique_zero (hnonneg 0) (fun α ↦ (hzero 0 α).trans (by rw [hu0]))
      · exact (hu 0 h0).symm
    have h1 : (polarSCDecode 0 infoSet γ L0).1 = u := by
      ext i
      fin_cases i
      exact hres0
    have h2 : (polarSCDecode 0 infoSet γ L0).2 = polarButterflyEncode 0 γ u := by
      ext i
      fin_cases i
      exact hres0.trans hu0
    exact Prod.ext h1 h2
  | succ n ih =>
    set uUpper : Fin (2 ^ n) → F :=
      fun t ↦ u ⟨t.val, Nat.lt_of_lt_of_le t.isLt
        (Nat.pow_le_pow_right (by decide) (by omega))⟩
    set uLower : Fin (2 ^ n) → F :=
      fun t ↦ u ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩
    set xUpper := polarButterflyEncode n (upperLayerCoeffs n γ) uUpper
    set xLower := polarButterflyEncode n (lowerLayerCoeffs n γ) uLower
    have hsplit := polarButterflyEncode_succ_split n γ u
    have hγU : ∀ l t, upperLayerCoeffs n γ l t ≠ 0 := fun l t ↦ hγ l.succ _
    have hγL : ∀ l t, lowerLayerCoeffs n γ l t ≠ 0 := by
      intro l t
      cases n with
      | zero => exact l.elim0
      | succ m => exact hγ l.succ _
    set infoUpper : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (⟨t.val, by omega⟩ : Fin (2 ^ (n + 1))) ∈ infoSet
    have huU : ∀ t ∉ infoUpper, uUpper t = 0 := by
      intro t ht
      apply hu
      simpa [infoUpper] using ht
    set LUpper : Fin (2 ^ n) → F → ℝ :=
      fun t ↦ minSumCN (γ 0 t) (L0 ⟨t.val, by omega⟩) (L0 ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩)
    have hLU_nonneg : ∀ t α, 0 ≤ LUpper t α := by
      intro t α
      dsimp only [LUpper]
      rw [minSumCN_def, Finset.le_inf'_iff]
      intro η _
      exact add_nonneg (hnonneg _ _) (hnonneg _ _)
    have hLU_zero : ∀ t α, LUpper t α = 0 ↔ α = xUpper t := by
      intro t α
      exact minSumCN_eq_zero_iff (hγ 0 t) (hnonneg _) (hnonneg _)
        (fun a ↦ (hzero _ a).trans (by rw [hsplit.1 t]))
        (fun a ↦ (hzero _ a).trans (by rw [hsplit.2 t])) α
    have ihU : polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper = (uUpper, xUpper) :=
      ih infoUpper hγU huU LUpper hLU_nonneg hLU_zero
    set infoLower : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun t : Fin (2 ^ n) ↦
        (⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩ : Fin (2 ^ (n + 1))) ∈ infoSet
    have huL : ∀ t ∉ infoLower, uLower t = 0 := by
      intro t ht
      apply hu
      simpa [infoLower] using ht
    set LLower : Fin (2 ^ n) → F → ℝ :=
      fun t ↦ minSumVN (γ 0 t)
        ((polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper).2 t)
        (L0 ⟨t.val, by omega⟩) (L0 ⟨t.val + 2 ^ n, add_two_pow_lt t.isLt⟩)
    have hLL_nonneg : ∀ t α, 0 ≤ LLower t α := by
      intro t α
      dsimp only [LLower]
      exact minSumVN_nonneg _ _ _ _ α
    have hLL_zero : ∀ t α, LLower t α = 0 ↔ α = xLower t := by
      intro t α
      have hU2 : (polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper).2 t = xUpper t :=
        congrFun (congrArg Prod.snd ihU) t
      dsimp only [LLower]
      rw [hU2]
      exact minSumVN_eq_zero_iff (hγ 0 t) (hnonneg _) (hnonneg _)
        (fun a ↦ (hzero _ a).trans (by rw [hsplit.1 t]))
        (fun a ↦ (hzero _ a).trans (by rw [hsplit.2 t])) α
    have ihL : polarSCDecode n infoLower (lowerLayerCoeffs n γ) LLower = (uLower, xLower) :=
      ih infoLower hγL huL LLower hLL_nonneg hLL_zero
    have hU1 : (polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper).1 = uUpper :=
      congrArg Prod.fst ihU
    have hL1 : (polarSCDecode n infoLower (lowerLayerCoeffs n γ) LLower).1 = uLower :=
      congrArg Prod.fst ihL
    have h1 : (polarSCDecode (n + 1) infoSet γ L0).1 = u := by
      ext i
      rw [polarSCDecode]
      dsimp only
      change (if hi : i.val < 2 ^ n then
        (polarSCDecode n infoUpper (upperLayerCoeffs n γ) LUpper).1 ⟨i.val, hi⟩
        else (polarSCDecode n infoLower (lowerLayerCoeffs n γ) LLower).1
          ⟨i.val - 2 ^ n, sub_two_pow_lt i.isLt⟩) = u i
      rw [hU1, hL1]
      split_ifs with hi
      · rfl
      · dsimp only [uLower]
        congr 1
        exact Fin.ext (Nat.sub_add_cancel (Nat.not_lt.mp hi))
    have h2 : (polarSCDecode (n + 1) infoSet γ L0).2 = polarButterflyEncode (n + 1) γ u := by
      rw [polarSCDecode_snd_eq_encode, h1]
    exact Prod.ext h1 h2

end SCDecoder

end PaperLib.InformationTheory
