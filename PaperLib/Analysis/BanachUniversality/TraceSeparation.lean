/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Abstract Trace-Separation Obstruction for Separable Banach Spaces

This module proves an abstract, (under standard Lean axioms) separation principle: no separable real
Banach space `E`
can simultaneously complementably contain an uncountable family of Banach spaces `Z α` indexed by
`α : Γ` equipped with almost-disjoint infinite index sets `M α : Set ℕ` and trace-like linear
functionals `β α k` (`k ∈ M α`) satisfying:
1. Uniformly bounded evaluation vectors `u α k j` (`‖u α k j‖ ≤ 1`) and duals `φ α k j`
   (`‖φ α k j‖ ≤ C`) with `β α k id = 1`,
2. Cauchy tail difference `|β α k T - β α k' T| ≤ tail (min k k') * ‖T‖` with `tail m → 0`,
3. Factorization decay: for `k₁ ∈ M α \ M β` sufficiently large, any operator `Z α →L[ℝ] Z α`
   factoring through `Z β` with factor norms bounded by `M₀` has `|β α k₁ T| ≤ 1 / 4`.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace NormedSpace

section TraceSeparation

/-- Abstract uncountable trace-separation obstruction: no separable real normed space `E` can
simultaneously admit uniformly bounded complemented embeddings of a family `Z α` (`α : Γ`,
`Γ` uncountable) equipped with trace functionals `β α k` on infinite almost-disjoint sets
`M α` satisfying Cauchy tail stability and cross-factorization decay. -/
theorem not_exists_uncountable_trace_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {Γ : Type*} (hΓ : Uncountable Γ)
    (Z : Γ → Type*) [∀ α, NormedAddCommGroup (Z α)] [∀ α, NormedSpace ℝ (Z α)]
    (M : Γ → Set ℕ) (hM_inf : ∀ α, (M α).Infinite)
    (hM_diff : ∀ α β, α ≠ β → (M α \ M β).Infinite)
    (N : ℕ → ℕ) (hN_pos : ∀ k, 0 < N k)
    (C : ℝ) (hC : 0 < C)
    (u : ∀ α k, Fin (N k) → Z α)
    (φ : ∀ α k, Fin (N k) → StrongDual ℝ (Z α))
    (hφ_norm : ∀ α k j, ‖φ α k j‖ ≤ C)
    (β_id : ∀ α k, k ∈ M α →
      (∑ j : Fin (N k), φ α k j (u α k j)) / (N k : ℝ) = 1)
    (tail : ℕ → ℝ) (htail : Tendsto tail atTop (𝓝 0))
    (hCauchy : ∀ α k k', k ∈ M α → k' ∈ M α → ∀ T : Z α →L[ℝ] Z α,
      |(∑ j : Fin (N k), φ α k j (T (u α k j))) / (N k : ℝ) -
        (∑ j : Fin (N k'), φ α k' j (T (u α k' j))) / (N k' : ℝ)| ≤
        tail (min k k') * ‖T‖)
    (hFactor : ∀ (α β : Γ) (M₀ : ℝ), α ≠ β → 0 < M₀ →
      ∃ K : ℕ, ∀ k₁ ∈ M α \ M β, K ≤ k₁ →
        ∀ (A : Z β →L[ℝ] Z α) (B : Z α →L[ℝ] Z β), ‖A‖ ≤ M₀ → ‖B‖ ≤ M₀ →
          |(∑ j : Fin (N k₁), φ α k₁ j ((A.comp B) (u α k₁ j))) / (N k₁ : ℝ)| ≤ 1 / 4)
    (J : ∀ α, Z α →L[ℝ] E) (R : ∀ α, E →L[ℝ] Z α)
    (hRJ : ∀ α, (R α).comp (J α) = ContinuousLinearMap.id ℝ (Z α)) :
    False := by
  classical
  -- Step 1: Normalize each `J α` and find an uncountable subfamily with `‖R α‖ ≤ M₀`.
  -- Scale each `J α` by `max ‖J α‖ 1` so `‖J' α‖ ≤ 1` while `‖R' α‖ ≤ max ‖J α‖ 1 * ‖R α‖`.
  let scale : Γ → ℝ := fun α ↦ max ‖J α‖ 1
  have hscale_pos : ∀ α, 0 < scale α := fun α ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let J' : ∀ α, Z α →L[ℝ] E := fun α ↦ (scale α)⁻¹ • J α
  let R' : ∀ α, E →L[ℝ] Z α := fun α ↦ (scale α) • R α
  have hRJ' : ∀ α, (R' α).comp (J' α) = ContinuousLinearMap.id ℝ (Z α) := fun α ↦ by
    ext x
    change scale α • R α ((scale α)⁻¹ • J α x) = x
    rw [map_smul, smul_smul, mul_inv_cancel₀ (hscale_pos α).ne', one_smul]
    exact DFunLike.congr_fun (hRJ α) x
  have hJ'_norm : ∀ α, ‖J' α‖ ≤ 1 := fun α ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hscale_pos α).le)]
    rw [inv_mul_le_iff₀ (hscale_pos α), mul_one]
    exact le_max_left _ _
  -- Pigeonhole on `Γ = ⋃ n : ℕ, {α | ‖R' α‖ ≤ n + 1}`.
  have hunion : (Set.univ : Set Γ) = ⋃ n : ℕ, {α : Γ | ‖R' α‖ ≤ (n : ℝ) + 1} := by
    ext α
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖R' α‖
    exact ⟨n, le_trans hn (by linarith)⟩
  have hnot_all_count : ¬ ∀ n : ℕ, ({α : Γ | ‖R' α‖ ≤ (n : ℝ) + 1}).Countable := by
    intro hAll
    have hc : (Set.univ : Set Γ).Countable := by
      rw [hunion]
      exact Set.countable_iUnion hAll
    exact hΓ.not_countable (Set.countable_univ_iff.mp hc)
  push Not at hnot_all_count
  obtain ⟨n₀, hn₀⟩ := hnot_all_count
  let M₀ : ℝ := (n₀ : ℝ) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let Γ₁ : Set Γ := {α : Γ | ‖R' α‖ ≤ M₀}
  have hΓ₁_unc : ¬ Γ₁.Countable := hn₀
  -- Step 2: Choose `K₀` so `tail m < 1 / (4 * M₀^2)` for all `m ≥ K₀`.
  have hpos_eps : 0 < 1 / (4 * M₀ ^ 2) := by positivity
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htail) (1 / (4 * M₀ ^ 2)) hpos_eps
  -- Step 3: Find a single `k₀ ≥ K₀` such that `{α ∈ Γ₁ | k₀ ∈ M α}` is uncountable.
  have hcov : Γ₁ ⊆ ⋃ k : ℕ, {α ∈ Γ₁ | K₀ ≤ k ∧ k ∈ M α} := by
    intro α hα
    obtain ⟨k, hkM, hkge⟩ := (hM_inf α).exists_gt K₀
    exact Set.mem_iUnion.mpr ⟨k, hα, hkge.le, hkM⟩
  have hnot_k : ¬ ∀ k : ℕ, ({α ∈ Γ₁ | K₀ ≤ k ∧ k ∈ M α}).Countable := by
    intro hAll
    exact hΓ₁_unc ((Set.countable_iUnion hAll).mono hcov)
  push Not at hnot_k
  obtain ⟨k₀, hk₀_unc⟩ := hnot_k
  let Γ₂ : Set Γ := {α ∈ Γ₁ | K₀ ≤ k₀ ∧ k₀ ∈ M α}
  -- Step 4: Use separability of `Fin (N k₀) → E` to find distinct `α, β ∈ Γ₂` with
  -- `‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ < δ` for all `j`.
  let δ : ℝ := 1 / (4 * (M₀ ^ 2 + M₀) * C)
  have hδ_pos : 0 < δ := by positivity
  have hSepProd : TopologicalSpace.SeparableSpace (Fin (N k₀) → E) := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Fin (N k₀) → E)
  let pt : Γ₂ → (Fin (N k₀) → E) := fun α j ↦ J' α.1 (u α.1 k₀ j)
  have hhit : ∀ α : Γ₂, ∃ d : D, (d : Fin (N k₀) → E) ∈ Metric.ball (pt α) (δ / 2) := by
    intro α
    obtain ⟨x, hxB, hxD⟩ := hD_dense.inter_open_nonempty (Metric.ball (pt α) (δ / 2))
      Metric.isOpen_ball ⟨pt α, Metric.mem_ball_self (by positivity)⟩
    exact ⟨⟨x, hxD⟩, hxB⟩
  choose g hg using hhit
  have hnot_inj : ¬ Function.Injective g := by
    intro hinj
    have hcountD : Countable D := hD_count.to_subtype
    have hcountΓ₂ : Countable Γ₂ := hinj.countable
    exact hk₀_unc hcountΓ₂.to_set
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, hgEq, hne⟩ := Function.not_injective_iff.mp hnot_inj
  have hαβ : α ≠ β := fun h ↦ hne (Subtype.ext h)
  have hpt_dist : ∀ j : Fin (N k₀),
      ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ < δ := by
    intro j
    have hdist_pt : dist (pt ⟨α, hα⟩) (pt ⟨β, hβ⟩) < δ := by
      have h1 : dist (pt ⟨α, hα⟩) (g ⟨α, hα⟩) < δ / 2 := by
        simpa [Metric.mem_ball, dist_comm] using hg ⟨α, hα⟩
      have h2 : dist (g ⟨α, hα⟩ : Fin (N k₀) → E) (pt ⟨β, hβ⟩) < δ / 2 := by
        simpa [Metric.mem_ball, hgEq] using hg ⟨β, hβ⟩
      calc dist (pt ⟨α, hα⟩) (pt ⟨β, hβ⟩)
          ≤ dist (pt ⟨α, hα⟩) (g ⟨α, hα⟩) + dist (g ⟨α, hα⟩ : Fin (N k₀) → E) (pt ⟨β, hβ⟩) :=
            dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hle : ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ ≤ dist (pt ⟨α, hα⟩) (pt ⟨β, hβ⟩) := by
      rw [← dist_eq_norm]
      exact dist_le_pi_dist (pt ⟨α, hα⟩) (pt ⟨β, hβ⟩) j
    exact lt_of_le_of_lt hle hdist_pt
  -- Step 5: Define `A : Z β →L[ℝ] Z α`, `B : Z α →L[ℝ] Z β`, `T = A.comp B`.
  let A : Z β →L[ℝ] Z α := (R' α).comp (J' β)
  let B : Z α →L[ℝ] Z β := (R' β).comp (J' α)
  let T : Z α →L[ℝ] Z α := A.comp B
  have hA_norm : ‖A‖ ≤ M₀ := by
    calc ‖A‖ ≤ ‖R' α‖ * ‖J' β‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * 1 := mul_le_mul hα.1 (hJ'_norm β) (norm_nonneg _) hM₀_pos.le
      _ = M₀ := mul_one _
  have hB_norm : ‖B‖ ≤ M₀ := by
    calc ‖B‖ ≤ ‖R' β‖ * ‖J' α‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * 1 := mul_le_mul hβ.1 (hJ'_norm α) (norm_nonneg _) hM₀_pos.le
      _ = M₀ := mul_one _
  have hT_norm : ‖T‖ ≤ M₀ ^ 2 := by
    calc ‖T‖ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * M₀ := mul_le_mul hA_norm hB_norm (norm_nonneg _) hM₀_pos.le
      _ = M₀ ^ 2 := by ring
  -- Step 6: Show `β α k₀ T ≥ 3 / 4`.
  have hT_close : ∀ j : Fin (N k₀), ‖T (u α k₀ j) - u α k₀ j‖ < (M₀ ^ 2 + M₀) * δ := by
    intro j
    have h1 : B (u α k₀ j) - u β k₀ j = (R' β) (J' α (u α k₀ j) - J' β (u β k₀ j)) := by
      have hIdβ : (R' β) (J' β (u β k₀ j)) = u β k₀ j :=
        DFunLike.congr_fun (hRJ' β) (u β k₀ j)
      simp only [B, ContinuousLinearMap.comp_apply, map_sub, hIdβ]
    have h2 : T (u α k₀ j) - u α k₀ j = A (B (u α k₀ j) - u β k₀ j) +
        (R' α) (J' β (u β k₀ j) - J' α (u α k₀ j)) := by
      have hIdα : (R' α) (J' α (u α k₀ j)) = u α k₀ j :=
        DFunLike.congr_fun (hRJ' α) (u α k₀ j)
      simp only [T, A, ContinuousLinearMap.comp_apply, map_sub, hIdα]
      abel
    have hnorm1 : ‖A (B (u α k₀ j) - u β k₀ j)‖ ≤
        M₀ ^ 2 * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by
      calc ‖A (B (u α k₀ j) - u β k₀ j)‖
          ≤ ‖A‖ * ‖B (u α k₀ j) - u β k₀ j‖ := A.le_opNorm _
        _ ≤ M₀ * ‖B (u α k₀ j) - u β k₀ j‖ :=
            mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
        _ = M₀ * ‖(R' β) (J' α (u α k₀ j) - J' β (u β k₀ j))‖ := by rw [h1]
        _ ≤ M₀ * (M₀ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hM₀_pos.le
            exact (R' β).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hβ.1 (norm_nonneg _))
        _ = M₀ ^ 2 * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by ring
    have hnorm2 : ‖(R' α) (J' β (u β k₀ j) - J' α (u α k₀ j))‖ ≤
        M₀ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by
      calc ‖(R' α) (J' β (u β k₀ j) - J' α (u α k₀ j))‖
          ≤ ‖R' α‖ * ‖J' β (u β k₀ j) - J' α (u α k₀ j)‖ := (R' α).le_opNorm _
        _ = ‖R' α‖ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by rw [norm_sub_rev]
        _ ≤ M₀ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ :=
            mul_le_mul_of_nonneg_right hα.1 (norm_nonneg _)
    calc ‖T (u α k₀ j) - u α k₀ j‖
        ≤ ‖A (B (u α k₀ j) - u β k₀ j)‖ + ‖(R' α) (J' β (u β k₀ j) - J' α (u α k₀ j))‖ := by
          rw [h2]; exact norm_add_le _ _
      _ ≤ (M₀ ^ 2 + M₀) * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by linarith
      _ < (M₀ ^ 2 + M₀) * δ := mul_lt_mul_of_pos_left (hpt_dist j) (by positivity)
  have hN₀_pos : (0 : ℝ) < (N k₀ : ℝ) := Nat.cast_pos.mpr (hN_pos k₀)
  have hdiff_k₀ :
      |(∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) - 1| ≤ 1 / 4 := by
    conv_lhs => rw [← β_id α k₀ hα.2.2]
    rw [← sub_div, abs_div, abs_of_pos hN₀_pos, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin (N k₀), (φ α k₀ j (T (u α k₀ j)) - φ α k₀ j (u α k₀ j))| / (N k₀ : ℝ)
        ≤ (∑ j : Fin (N k₀), |φ α k₀ j (T (u α k₀ j)) - φ α k₀ j (u α k₀ j)|) / (N k₀ : ℝ) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j : Fin (N k₀), C * ((M₀ ^ 2 + M₀) * δ)) / (N k₀ : ℝ) := by
          gcongr with j _
          rw [← map_sub]
          calc |φ α k₀ j (T (u α k₀ j) - u α k₀ j)|
              ≤ ‖φ α k₀ j‖ * ‖T (u α k₀ j) - u α k₀ j‖ := (φ α k₀ j).le_opNorm _
            _ ≤ C * ((M₀ ^ 2 + M₀) * δ) :=
                mul_le_mul (hφ_norm α k₀ j) (hT_close j).le (norm_nonneg _) hC.le
      _ = 1 / 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
          field_simp
  -- Step 7: Pick `k₁ ∈ M α \ M β` large enough for both `K₀` and `hFactor`.
  obtain ⟨K₁, hK₁⟩ := hFactor α β M₀ hαβ hM₀_pos
  obtain ⟨k₁, hk₁_mem, hk₁_gt⟩ := (hM_diff α β hαβ).exists_gt (max K₀ (max K₁ k₀))
  have hk₁_K₀ : K₀ ≤ k₁ := le_trans (le_max_left _ _) hk₁_gt.le
  have hk₁_K₁ : K₁ ≤ k₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk₁_gt.le
  have hfac := hK₁ k₁ hk₁_mem hk₁_K₁ A B hA_norm hB_norm
  have hCauch := hCauchy α k₀ k₁ hα.2.2 hk₁_mem.1 T
  have hmin : K₀ ≤ min k₀ k₁ := le_min hα.2.1 hk₁_K₀
  have htail_bound : |tail (min k₀ k₁)| < 1 / (4 * M₀ ^ 2) := by
    simpa [Real.dist_eq] using hK₀ (min k₀ k₁) hmin
  have hCauchy_num : tail (min k₀ k₁) * ‖T‖ < 1 / 4 := by
    have htail_le : tail (min k₀ k₁) ≤ |tail (min k₀ k₁)| := le_abs_self _
    calc tail (min k₀ k₁) * ‖T‖
        ≤ |tail (min k₀ k₁)| * M₀ ^ 2 := by gcongr
      _ < (1 / (4 * M₀ ^ 2)) * M₀ ^ 2 :=
          mul_lt_mul_of_pos_right htail_bound (by positivity)
      _ = 1 / 4 := by field_simp
  have h1 : 3 / 4 ≤ (∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) := by
    linarith [neg_le_abs ((∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) - 1),
      (abs_le.mp hdiff_k₀).1]
  have h2 : (∑ j : Fin (N k₁), φ α k₁ j (T (u α k₁ j))) / (N k₁ : ℝ) ≤ 1 / 4 :=
    (abs_le.mp hfac).2
  have h3 : (∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) -
      (∑ j : Fin (N k₁), φ α k₁ j (T (u α k₁ j))) / (N k₁ : ℝ) < 1 / 4 :=
    lt_of_le_of_lt ((abs_le.mp hCauch).2) hCauchy_num
  linarith

/-- Ordered-parameter variant of `not_exists_uncountable_trace_family`: when `Γ` is an uncountable
subset of `ℝ` (or maps injectively via `p : Γ → ℝ`), `hFactor` is only required for pairs with
`p β < p α`, without needing almost-disjoint sets `M α`. -/
theorem not_exists_uncountable_trace_family_ordered
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    {Γ : Type*} (hΓ : Uncountable Γ)
    (p : Γ → ℝ) (hp_inj : Function.Injective p)
    (Z : Γ → Type*) [∀ α, NormedAddCommGroup (Z α)] [∀ α, NormedSpace ℝ (Z α)]
    (N : ℕ → ℕ) (hN_pos : ∀ k, 0 < N k)
    (C : ℝ) (hC : 0 < C)
    (u : ∀ α k, Fin (N k) → Z α)
    (φ : ∀ α k, Fin (N k) → StrongDual ℝ (Z α))
    (hφ_norm : ∀ α k j, ‖φ α k j‖ ≤ C)
    (β_id : ∀ α k, (∑ j : Fin (N k), φ α k j (u α k j)) / (N k : ℝ) = 1)
    (tail : ℕ → ℝ) (htail : Tendsto tail atTop (𝓝 0))
    (hCauchy : ∀ α k k', ∀ T : Z α →L[ℝ] Z α,
      |(∑ j : Fin (N k), φ α k j (T (u α k j))) / (N k : ℝ) -
        (∑ j : Fin (N k'), φ α k' j (T (u α k' j))) / (N k' : ℝ)| ≤
        tail (min k k') * ‖T‖)
    (hFactor : ∀ (α β : Γ) (M₀ : ℝ), p β < p α → 0 < M₀ →
      ∃ K : ℕ, ∀ k₁, K ≤ k₁ →
        ∀ (A : Z β →L[ℝ] Z α) (B : Z α →L[ℝ] Z β), ‖A‖ ≤ M₀ → ‖B‖ ≤ M₀ →
          |(∑ j : Fin (N k₁), φ α k₁ j ((A.comp B) (u α k₁ j))) / (N k₁ : ℝ)| ≤ 1 / 4)
    (J : ∀ α, Z α →L[ℝ] E) (R : ∀ α, E →L[ℝ] Z α)
    (hRJ : ∀ α, (R α).comp (J α) = ContinuousLinearMap.id ℝ (Z α)) :
    False := by
  classical
  let scale : Γ → ℝ := fun α ↦ max ‖J α‖ 1
  have hscale_pos : ∀ α, 0 < scale α := fun α ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let J' : ∀ α, Z α →L[ℝ] E := fun α ↦ (scale α)⁻¹ • J α
  let R' : ∀ α, E →L[ℝ] Z α := fun α ↦ (scale α) • R α
  have hRJ' : ∀ α, (R' α).comp (J' α) = ContinuousLinearMap.id ℝ (Z α) := fun α ↦ by
    ext x
    change scale α • R α ((scale α)⁻¹ • J α x) = x
    rw [map_smul, smul_smul, mul_inv_cancel₀ (hscale_pos α).ne', one_smul]
    exact DFunLike.congr_fun (hRJ α) x
  have hJ'_norm : ∀ α, ‖J' α‖ ≤ 1 := fun α ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hscale_pos α).le)]
    rw [inv_mul_le_iff₀ (hscale_pos α), mul_one]
    exact le_max_left _ _
  have hunion : (Set.univ : Set Γ) = ⋃ n : ℕ, {α : Γ | ‖R' α‖ ≤ (n : ℝ) + 1} := by
    ext α
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖R' α‖
    exact ⟨n, le_trans hn (by linarith)⟩
  have hnot_all_count : ¬ ∀ n : ℕ, ({α : Γ | ‖R' α‖ ≤ (n : ℝ) + 1}).Countable := by
    intro hAll
    have hc : (Set.univ : Set Γ).Countable := by
      rw [hunion]
      exact Set.countable_iUnion hAll
    exact hΓ.not_countable (Set.countable_univ_iff.mp hc)
  push Not at hnot_all_count
  obtain ⟨n₀, hn₀⟩ := hnot_all_count
  let M₀ : ℝ := (n₀ : ℝ) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let Γ₁ : Set Γ := {α : Γ | ‖R' α‖ ≤ M₀}
  have hΓ₁_unc : ¬ Γ₁.Countable := hn₀
  have hpos_eps : 0 < 1 / (4 * M₀ ^ 2) := by positivity
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htail) (1 / (4 * M₀ ^ 2)) hpos_eps
  let k₀ : ℕ := K₀
  let δ : ℝ := 1 / (4 * (M₀ ^ 2 + M₀) * C)
  have hδ_pos : 0 < δ := by positivity
  have hSepProd : TopologicalSpace.SeparableSpace (Fin (N k₀) → E) := inferInstance
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Fin (N k₀) → E)
  let pt : Γ₁ → (Fin (N k₀) → E) := fun α j ↦ J' α.1 (u α.1 k₀ j)
  have hhit : ∀ α : Γ₁, ∃ d : D, (d : Fin (N k₀) → E) ∈ Metric.ball (pt α) (δ / 2) := by
    intro α
    obtain ⟨x, hxB, hxD⟩ := hD_dense.inter_open_nonempty (Metric.ball (pt α) (δ / 2))
      Metric.isOpen_ball ⟨pt α, Metric.mem_ball_self (by positivity)⟩
    exact ⟨⟨x, hxD⟩, hxB⟩
  choose g hg using hhit
  have hnot_inj : ¬ Function.Injective g := by
    intro hinj
    have hcountD : Countable D := hD_count.to_subtype
    have hcountΓ₁ : Countable Γ₁ := hinj.countable
    exact hΓ₁_unc hcountΓ₁.to_set
  obtain ⟨⟨α₀, hα₀⟩, ⟨β₀, hβ₀⟩, hgEq, hne⟩ := Function.not_injective_iff.mp hnot_inj
  have hαβ₀ : α₀ ≠ β₀ := fun h ↦ hne (Subtype.ext h)
  have hpt_dist₀ : ∀ j : Fin (N k₀), ‖J' α₀ (u α₀ k₀ j) - J' β₀ (u β₀ k₀ j)‖ < δ := by
    intro j
    have hdist_pt : dist (pt ⟨α₀, hα₀⟩) (pt ⟨β₀, hβ₀⟩) < δ := by
      have h1 : dist (pt ⟨α₀, hα₀⟩) (g ⟨α₀, hα₀⟩) < δ / 2 := by
        simpa [Metric.mem_ball, dist_comm] using hg ⟨α₀, hα₀⟩
      have h2 : dist (g ⟨α₀, hα₀⟩ : Fin (N k₀) → E) (pt ⟨β₀, hβ₀⟩) < δ / 2 := by
        simpa [Metric.mem_ball, hgEq] using hg ⟨β₀, hβ₀⟩
      calc dist (pt ⟨α₀, hα₀⟩) (pt ⟨β₀, hβ₀⟩)
          ≤ dist (pt ⟨α₀, hα₀⟩) (g ⟨α₀, hα₀⟩) +
              dist (g ⟨α₀, hα₀⟩ : Fin (N k₀) → E) (pt ⟨β₀, hβ₀⟩) :=
            dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hle : ‖J' α₀ (u α₀ k₀ j) - J' β₀ (u β₀ k₀ j)‖ ≤
        dist (pt ⟨α₀, hα₀⟩) (pt ⟨β₀, hβ₀⟩) := by
      rw [← dist_eq_norm]
      exact dist_le_pi_dist (pt ⟨α₀, hα₀⟩) (pt ⟨β₀, hβ₀⟩) j
    exact lt_of_le_of_lt hle hdist_pt
  have hp_ne : p α₀ ≠ p β₀ := fun h ↦ hαβ₀ (hp_inj h)
  obtain ⟨α, β, hα, hβ, hp_lt, hpt_dist⟩ :
      ∃ α β, ‖R' α‖ ≤ M₀ ∧ ‖R' β‖ ≤ M₀ ∧ p β < p α ∧
        ∀ j : Fin (N k₀), ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ < δ := by
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · refine ⟨β₀, α₀, hβ₀, hα₀, hlt, fun j ↦ ?_⟩
      rw [norm_sub_rev]
      exact hpt_dist₀ j
    · exact ⟨α₀, β₀, hα₀, hβ₀, hgt, hpt_dist₀⟩
  let A : Z β →L[ℝ] Z α := (R' α).comp (J' β)
  let B : Z α →L[ℝ] Z β := (R' β).comp (J' α)
  let T : Z α →L[ℝ] Z α := A.comp B
  have hA_norm : ‖A‖ ≤ M₀ := by
    calc ‖A‖ ≤ ‖R' α‖ * ‖J' β‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * 1 := mul_le_mul hα (hJ'_norm β) (norm_nonneg _) hM₀_pos.le
      _ = M₀ := mul_one _
  have hB_norm : ‖B‖ ≤ M₀ := by
    calc ‖B‖ ≤ ‖R' β‖ * ‖J' α‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * 1 := mul_le_mul hβ (hJ'_norm α) (norm_nonneg _) hM₀_pos.le
      _ = M₀ := mul_one _
  have hT_norm : ‖T‖ ≤ M₀ ^ 2 := by
    calc ‖T‖ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₀ * M₀ := mul_le_mul hA_norm hB_norm (norm_nonneg _) hM₀_pos.le
      _ = M₀ ^ 2 := by ring
  have hT_close : ∀ j : Fin (N k₀), ‖T (u α k₀ j) - u α k₀ j‖ < (M₀ ^ 2 + M₀) * δ := by
    intro j
    have h1 : B (u α k₀ j) - u β k₀ j = (R' β) (J' α (u α k₀ j) - J' β (u β k₀ j)) := by
      have hIdβ : (R' β) (J' β (u β k₀ j)) = u β k₀ j :=
        DFunLike.congr_fun (hRJ' β) (u β k₀ j)
      simp only [B, ContinuousLinearMap.comp_apply, map_sub, hIdβ]
    have h2 : T (u α k₀ j) - u α k₀ j = A (B (u α k₀ j) - u β k₀ j) +
        (R' α) (J' β (u β k₀ j) - J' α (u α k₀ j)) := by
      have hIdα : (R' α) (J' α (u α k₀ j)) = u α k₀ j :=
        DFunLike.congr_fun (hRJ' α) (u α k₀ j)
      simp only [T, A, ContinuousLinearMap.comp_apply, map_sub, hIdα]
      abel
    have hnorm1 : ‖A (B (u α k₀ j) - u β k₀ j)‖ ≤
        M₀ ^ 2 * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by
      calc ‖A (B (u α k₀ j) - u β k₀ j)‖
          ≤ ‖A‖ * ‖B (u α k₀ j) - u β k₀ j‖ := A.le_opNorm _
        _ ≤ M₀ * ‖B (u α k₀ j) - u β k₀ j‖ :=
            mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
        _ = M₀ * ‖(R' β) (J' α (u α k₀ j) - J' β (u β k₀ j))‖ := by rw [h1]
        _ ≤ M₀ * (M₀ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hM₀_pos.le
            exact (R' β).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
        _ = M₀ ^ 2 * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by ring
    have hnorm2 : ‖(R' α) (J' β (u β k₀ j) - J' α (u α k₀ j))‖ ≤
        M₀ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by
      calc ‖(R' α) (J' β (u β k₀ j) - J' α (u α k₀ j))‖
          ≤ ‖R' α‖ * ‖J' β (u β k₀ j) - J' α (u α k₀ j)‖ := (R' α).le_opNorm _
        _ = ‖R' α‖ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by rw [norm_sub_rev]
        _ ≤ M₀ * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ :=
            mul_le_mul_of_nonneg_right hα (norm_nonneg _)
    calc ‖T (u α k₀ j) - u α k₀ j‖
        ≤ ‖A (B (u α k₀ j) - u β k₀ j)‖ + ‖(R' α) (J' β (u β k₀ j) - J' α (u α k₀ j))‖ := by
          rw [h2]; exact norm_add_le _ _
      _ ≤ (M₀ ^ 2 + M₀) * ‖J' α (u α k₀ j) - J' β (u β k₀ j)‖ := by linarith
      _ < (M₀ ^ 2 + M₀) * δ := mul_lt_mul_of_pos_left (hpt_dist j) (by positivity)
  have hN₀_pos : (0 : ℝ) < (N k₀ : ℝ) := Nat.cast_pos.mpr (hN_pos k₀)
  have hdiff_k₀ :
      |(∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) - 1| ≤ 1 / 4 := by
    conv_lhs => rw [← β_id α k₀]
    rw [← sub_div, abs_div, abs_of_pos hN₀_pos, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin (N k₀), (φ α k₀ j (T (u α k₀ j)) - φ α k₀ j (u α k₀ j))| / (N k₀ : ℝ)
        ≤ (∑ j : Fin (N k₀), |φ α k₀ j (T (u α k₀ j)) - φ α k₀ j (u α k₀ j)|) / (N k₀ : ℝ) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ j : Fin (N k₀), C * ((M₀ ^ 2 + M₀) * δ)) / (N k₀ : ℝ) := by
          gcongr with j _
          rw [← map_sub]
          calc |φ α k₀ j (T (u α k₀ j) - u α k₀ j)|
              ≤ ‖φ α k₀ j‖ * ‖T (u α k₀ j) - u α k₀ j‖ := (φ α k₀ j).le_opNorm _
            _ ≤ C * ((M₀ ^ 2 + M₀) * δ) :=
                mul_le_mul (hφ_norm α k₀ j) (hT_close j).le (norm_nonneg _) hC.le
      _ = 1 / 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
          field_simp
  obtain ⟨K₁, hK₁⟩ := hFactor α β M₀ hp_lt hM₀_pos
  let k₁ : ℕ := max K₀ K₁
  have hk₁_K₀ : K₀ ≤ k₁ := le_max_left _ _
  have hk₁_K₁ : K₁ ≤ k₁ := le_max_right _ _
  have hfac := hK₁ k₁ hk₁_K₁ A B hA_norm hB_norm
  have hCauch := hCauchy α k₀ k₁ T
  have hmin : K₀ ≤ min k₀ k₁ := le_min le_rfl hk₁_K₀
  have htail_bound : |tail (min k₀ k₁)| < 1 / (4 * M₀ ^ 2) := by
    simpa [Real.dist_eq] using hK₀ (min k₀ k₁) hmin
  have hCauchy_num : tail (min k₀ k₁) * ‖T‖ < 1 / 4 := by
    have htail_le : tail (min k₀ k₁) ≤ |tail (min k₀ k₁)| := le_abs_self _
    calc tail (min k₀ k₁) * ‖T‖
        ≤ |tail (min k₀ k₁)| * M₀ ^ 2 := by gcongr
      _ < (1 / (4 * M₀ ^ 2)) * M₀ ^ 2 :=
          mul_lt_mul_of_pos_right htail_bound (by positivity)
      _ = 1 / 4 := by field_simp
  have h1 : 3 / 4 ≤ (∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) := by
    linarith [neg_le_abs ((∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) - 1),
      (abs_le.mp hdiff_k₀).1]
  have h2 : (∑ j : Fin (N k₁), φ α k₁ j (T (u α k₁ j))) / (N k₁ : ℝ) ≤ 1 / 4 :=
    (abs_le.mp hfac).2
  have h3 : (∑ j : Fin (N k₀), φ α k₀ j (T (u α k₀ j))) / (N k₀ : ℝ) -
      (∑ j : Fin (N k₁), φ α k₁ j (T (u α k₁ j))) / (N k₁ : ℝ) < 1 / 4 :=
    lt_of_le_of_lt ((abs_le.mp hCauch).2) hCauchy_num
  linarith

end TraceSeparation

end NormedSpace
