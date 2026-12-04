module

public import PaperLib.Combinatorics.Additive.BohrConvolution

/-!
# Localized Dependent Random Choice Sifting

This module formalizes a localized variant of Bloom–Sisask (2023) Lemma 8 on finite additive
abelian groups `G`. When `A, B₁, B₂, U ⊆ G` satisfy `A - B₁ ⊆ U`, sampling random shifts
uniformly from `U` rather than all of `G` yields nonempty sifted subsets `M₁ ⊆ B₁` and
`M₂ ⊆ B₂` such that `⟨μ_{M₁} ∘ μ_{M₂}, 1_S⟩ ≥ 1 - δ` on the large-value locus
`S = {x ∈ G : (μ_A ∘ μ_A)(x) > (1 - ε) L}` and
`min(|M₁| / |B₁|, |M₂| / |B₂|) ≥ ((|A| / |U|) · (𝔼[1_A] · L)) ^ ((C_{ε, δ} + 1) · p)`,
without any `min 1 L` truncation.

## Main declarations

- `AddChar.exists_sifted_subsets_of_subset`
- `AddChar.exists_sifted_subsets_of_subset_univ`
- `AddChar.zmodEleven_localizedSifting_witness`
-/

public section

open Finset
open scoped BigOperators

namespace AddChar

/-! ### Localized Dependent Random Choice Sifting -/

private lemma sum_diff_div_card_eq_expect_diffConv_loc {G : Type*} [AddCommGroup G] [Fintype G]
    (X₁ X₂ : Finset G) (φ : G → ℝ) :
    (∑ b₁ ∈ X₁, ∑ b₂ ∈ X₂, φ (b₂ - b₁)) / ((#X₁ : ℝ) * (#X₂ : ℝ)) =
      𝔼 x : G, diffConv (normalizedIndicator X₁) (normalizedIndicator X₂) x * φ x := by
  classical
  rcases X₁.eq_empty_or_nonempty with rfl | hX₁
  · simp [diffConv_apply, normalizedIndicator_apply]
  rcases X₂.eq_empty_or_nonempty with rfl | hX₂
  · simp [diffConv_apply, normalizedIndicator_apply]
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hX₁_pos : (0 : ℝ) < #X₁ := Nat.cast_pos.mpr hX₁.card_pos
  have hX₂_pos : (0 : ℝ) < #X₂ := Nat.cast_pos.mpr hX₂.card_pos
  have hrhs :
      𝔼 x : G, diffConv (normalizedIndicator X₁) (normalizedIndicator X₂) x * φ x =
        (∑ y : G, ∑ z : G, indicatorFun X₁ y * indicatorFun X₂ z * φ (z - y)) /
          ((#X₁ : ℝ) * (#X₂ : ℝ)) := by
    have h1 : ∀ x : G,
        diffConv (normalizedIndicator X₁) (normalizedIndicator X₂) x * φ x =
          ∑ y : G, normalizedIndicator X₁ y * normalizedIndicator X₂ (x + y) /
            Fintype.card G * φ x := by
      intro x
      rw [diffConv_apply, Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_mul]
    conv_lhs => simp only [h1, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ y : G,
        ∑ x : G, normalizedIndicator X₁ y * normalizedIndicator X₂ (x + y) /
            Fintype.card G * φ x / Fintype.card G =
          (∑ z : G, indicatorFun X₁ y * indicatorFun X₂ z * φ (z - y)) /
            ((#X₁ : ℝ) * (#X₂ : ℝ)) := by
      intro y
      rw [Finset.sum_div]
      refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right, normalizedIndicator_apply]
      field_simp [hG_pos.ne', hX₁_pos.ne', hX₂_pos.ne']
    simp_rw [hinner]
    rw [← Finset.sum_div]
  rw [hrhs]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ X₁) (fun y _ hy ↦
    Finset.sum_eq_zero fun z _ ↦ by rw [indicatorFun_eq_zero_of_notMem hy, zero_mul, zero_mul])]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ X₂) (fun z _ hz ↦ by
    rw [indicatorFun_eq_zero_of_notMem hz, mul_zero, zero_mul])]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [indicatorFun_eq_one_of_mem hy, indicatorFun_eq_one_of_mem hz, one_mul, one_mul]

private lemma expect_double_sum_mul_eq_expect_diffConv_loc {G Ω : Type*}
    [AddCommGroup G] [Fintype G] [Fintype Ω]
    (B₁ B₂ : Finset G) (M₁ M₂ : Ω → Finset G)
    (hsub₁ : ∀ s, M₁ s ⊆ B₁) (hsub₂ : ∀ s, M₂ s ⊆ B₂) (F ψ : G → ℝ)
    (hpair : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂,
      𝔼 s : Ω, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ = F (b₂ - b₁)) :
    𝔼 s : Ω,
        (∑ b₁ ∈ M₁ s, ∑ b₂ ∈ M₂ s, ψ (b₂ - b₁)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) =
      𝔼 x : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) x * (F x * ψ x) := by
  have hrewrite : ∀ s : Ω,
      ∑ b₁ ∈ M₁ s, ∑ b₂ ∈ M₂ s, ψ (b₂ - b₁) =
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁) := by
    intro s
    rw [← Finset.sum_subset (hsub₁ s) (fun b₁ _ hb₁ ↦
      Finset.sum_eq_zero fun _ _ ↦ by rw [indicatorFun_eq_zero_of_notMem hb₁, zero_mul, zero_mul])]
    refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
    rw [← Finset.sum_subset (hsub₂ s) (fun b₂ _ hb₂ ↦ by
      rw [indicatorFun_eq_zero_of_notMem hb₂, mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    rw [indicatorFun_eq_one_of_mem hb₁, indicatorFun_eq_one_of_mem hb₂, one_mul, one_mul]
  conv_lhs => simp only [hrewrite, Fintype.expect_eq_sum_div_card]
  have hcomm :
      (∑ s : Ω, ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
        indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
          (Fintype.card Ω : ℝ) =
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          (𝔼 s : Ω, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂) * ψ (b₂ - b₁) := by
    have hstep :
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          (𝔼 s : Ω, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂) * ψ (b₂ - b₁) =
          (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, ∑ s : Ω,
            indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
            (Fintype.card Ω : ℝ) := by
      simp_rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, Finset.sum_mul,
        ← Finset.sum_div]
    rw [hstep]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
  have hdiv_swap :
      (∑ s : Ω,
        (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
          ((#B₁ : ℝ) * (#B₂ : ℝ))) / (Fintype.card Ω : ℝ) =
      ((∑ s : Ω, ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
        indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
          (Fintype.card Ω : ℝ)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) := by
    rw [← Finset.sum_div, div_div, mul_comm ((#B₁ : ℝ) * (#B₂ : ℝ)), ← div_div]
  rw [hdiv_swap, hcomm]
  have hsub :
      ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
        (𝔼 s : Ω, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂) * ψ (b₂ - b₁) =
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (F (b₂ - b₁) * ψ (b₂ - b₁)) :=
    Finset.sum_congr rfl fun b₁ hb₁ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦ by
      rw [hpair b₁ hb₁ b₂ hb₂]
  rw [hsub]
  exact sum_diff_div_card_eq_expect_diffConv_loc B₁ B₂ (fun x ↦ F x * ψ x)

private lemma diffConv_normalized_basics_loc {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (A : Finset G) :
    let ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
    let f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
    IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) := by
  have hν_prob : IsProbDist (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) :=
    isProbDist_diffConv (isProbDist_normalizedIndicator hB₁) (isProbDist_normalizedIndicator hB₂)
  exact ⟨hν_prob, ((isProbDist_def _).mp hν_prob).1, ((isProbDist_def _).mp hν_prob).2,
    diffConv_nonneg (normalizedIndicator_nonneg A) (normalizedIndicator_nonneg A)⟩

private lemma localized_sifting_close_case {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset G} {p : ℕ} (hp : 1 ≤ p)
    (hL : 0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
      (diffConv (normalizedIndicator A) (normalizedIndicator A)))
    (hf_le_inv : ∀ x : G, diffConv (normalizedIndicator A) (normalizedIndicator A) x ≤
      (𝔼 x : G, indicatorFun A x)⁻¹)
    (hclose : 1 - ε * δ / (4 * (p : ℝ)) ≤ (𝔼 x : G, indicatorFun A x) *
      expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A))) :
    1 - δ ≤ expectInner
      (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂))
      (indicatorFun (Finset.univ.filter fun x : G ↦
        (1 - ε) * expectLpNormWeighted
          (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
          (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
          diffConv (normalizedIndicator A) (normalizedIndicator A) x)) := by
  classical
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  set S : Finset G := Finset.univ.filter fun x : G ↦ (1 - ε) * L < f x
  obtain ⟨_, hν_nn, hν_exp, hf_nn⟩ :
      IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) :=
    diffConv_normalized_basics_loc hB₁ hB₂ A
  set q : ℝ := expectInner ν (indicatorFun S)
  have hq_def : q = 𝔼 x : G, ν x * indicatorFun S x := expectInner_def ν (indicatorFun S)
  have hq_nn : 0 ≤ q := expectInner_nonneg hν_nn (indicatorFun_nonneg S)
  have hLp_eq : L ^ p = 𝔼 x : G, ν x * f x ^ p := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
        (Nat.cast_nonneg _)
    dsimp only [L]
    rw [expectLpNormWeighted_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    exact Finset.expect_congr rfl fun x _ ↦ by rw [abs_of_nonneg (hf_nn x)]
  have hsplit_pt : ∀ x : G, ν x * f x ^ p ≤
      (α⁻¹) ^ p * (ν x * indicatorFun S x) +
        ((1 - ε) * L) ^ p * (ν x * (1 - indicatorFun S x)) := by
    intro x
    by_cases hxS : x ∈ S
    · rw [indicatorFun_eq_one_of_mem hxS, sub_self, mul_zero, mul_zero, add_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hf_nn x) (hf_le_inv x) p) (hν_nn x)).trans_eq (mul_comm _ _)
    · rw [indicatorFun_eq_zero_of_notMem hxS, mul_zero, mul_zero, zero_add, sub_zero, mul_one]
      have hfx_le : f x ≤ (1 - ε) * L := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxS
        exact hxS
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hf_nn x) hfx_le p) (hν_nn x)).trans_eq (mul_comm _ _)
  have hsub_eq : 𝔼 x : G, ν x * (1 - indicatorFun S x) = 1 - q := by
    have hpt : ∀ x : G, ν x * (1 - indicatorFun S x) = ν x - ν x * indicatorFun S x :=
      fun x ↦ by ring
    simp_rw [hpt]
    rw [Finset.expect_sub_distrib Finset.univ ν (fun x ↦ ν x * indicatorFun S x),
      hν_exp, ← hq_def]
  have hLp_bound : L ^ p ≤ (α⁻¹) ^ p * q + ((1 - ε) * L) ^ p * (1 - q) := by
    rw [hLp_eq]
    calc
      𝔼 x : G, ν x * f x ^ p
        ≤ 𝔼 x : G, ((α⁻¹) ^ p * (ν x * indicatorFun S x) +
            ((1 - ε) * L) ^ p * (ν x * (1 - indicatorFun S x))) :=
          Finset.expect_le_expect fun x _ ↦ hsplit_pt x
      _ = (𝔼 x : G, (α⁻¹) ^ p * (ν x * indicatorFun S x)) +
            (𝔼 x : G, ((1 - ε) * L) ^ p * (ν x * (1 - indicatorFun S x))) :=
          Finset.expect_add_distrib Finset.univ _ _
      _ = (α⁻¹) ^ p * q + ((1 - ε) * L) ^ p * (1 - q) := by
          rw [← Finset.mul_expect, ← Finset.mul_expect, ← hq_def, hsub_eq]
  have hαL_nonneg : 0 ≤ 1 - ε * δ / (4 * (p : ℝ)) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hαLp_ge : 1 - ε * δ / 4 ≤ (α * L) ^ p := by
    have hstep : 1 - ε * δ / 4 ≤ (1 - ε * δ / (4 * (p : ℝ))) ^ p := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hsmall : (-2 : ℝ) ≤ -(ε * δ / (4 * (p : ℝ))) := by linarith
      have hbern := one_add_mul_le_pow hsmall p
      have hprod : (p : ℝ) * -(ε * δ / (4 * (p : ℝ))) = -(ε * δ / 4) := by
        field_simp [hp_pos.ne']
      rw [← sub_eq_add_neg, hprod] at hbern
      linarith
    exact hstep.trans (pow_le_pow_left₀ hαL_nonneg hclose p)
  have h1_minus_pos : 0 < 1 - ε * δ / 4 := by nlinarith
  have h1me_pow : (1 - ε) ^ p ≤ 1 - ε := by
    have : (1 - ε) ^ p ≤ (1 - ε) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hp
    simpa using this
  have hLp_pos : 0 < L ^ p := pow_pos hL p
  have hdiv : 1 ≤ ((α * L) ^ p)⁻¹ * q + (1 - ε) ^ p * (1 - q) := by
    have hmul_inv := mul_le_mul_of_nonneg_right hLp_bound (inv_nonneg.mpr hLp_pos.le)
    rw [mul_inv_cancel₀ hLp_pos.ne'] at hmul_inv
    have hterm1 : (α⁻¹) ^ p * q * (L ^ p)⁻¹ = ((α * L) ^ p)⁻¹ * q := by
      rw [mul_pow, mul_inv, inv_pow]
      ring
    have hterm2 : ((1 - ε) * L) ^ p * (1 - q) * (L ^ p)⁻¹ = (1 - ε) ^ p * (1 - q) := by
      rw [mul_pow]
      have : L ^ p * (L ^ p)⁻¹ = 1 := mul_inv_cancel₀ hLp_pos.ne'
      calc
        (1 - ε) ^ p * L ^ p * (1 - q) * (L ^ p)⁻¹
          = (1 - ε) ^ p * (1 - q) * (L ^ p * (L ^ p)⁻¹) := by ring
        _ = (1 - ε) ^ p * (1 - q) := by rw [this, mul_one]
    linarith
  have hq_le_one : q ≤ 1 := by
    calc
      q = 𝔼 x : G, ν x * indicatorFun S x := hq_def
      _ ≤ 𝔼 x : G, ν x * 1 := Finset.expect_le_expect fun x _ ↦
            mul_le_mul_of_nonneg_left (indicatorFun_le_one S x) (hν_nn x)
      _ = 1 := by simp [hν_exp]
  have hinv_le : ((α * L) ^ p)⁻¹ ≤ (1 - ε * δ / 4)⁻¹ :=
    inv_anti₀ h1_minus_pos hαLp_ge
  have hcomb : 1 ≤ (1 - ε * δ / 4)⁻¹ * q + (1 - ε) * (1 - q) := by
    nlinarith
  have hmul_c : 1 - ε * δ / 4 ≤ q + (1 - ε) * (1 - ε * δ / 4) * (1 - q) := by
    have := mul_le_mul_of_nonneg_left hcomb h1_minus_pos.le
    rw [mul_one, mul_add, ← mul_assoc, mul_inv_cancel₀ h1_minus_pos.ne', one_mul] at this
    linarith
  have h1mq_le : 1 - q ≤ δ := by
    have hnonneg : 0 ≤ (1 - q) * (1 - ε) * (ε * δ / 4) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hid : q + (1 - ε) * (1 - ε * δ / 4) * (1 - q) =
        1 - (1 - q) * ε - (1 - q) * (1 - ε) * (ε * δ / 4) := by ring
    rw [hid] at hmul_c
    have hmul_eps : (1 - q) * ε ≤ ε * δ / 4 := by linarith
    have hmul_delta : (1 - q) * ε ≤ δ * ε := by
      refine hmul_eps.trans ?_
      nlinarith
    exact le_of_mul_le_mul_right hmul_delta hε0
  linarith

private lemma localized_sifting_far_dom {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) {p : ℕ} (hp : 1 ≤ p) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)
    (hfar : γ < 1 - ε * δ / (4 * (p : ℝ))) :
    let m : ℕ := ⌈4 / (ε * δ)⌉₊ + 1
    let C₂ : ℕ := ⌈2 / (ε * δ)⌉₊ + 1
    let k : ℕ := p + m
    (1 - ε) ^ k ≤ δ / 4 ∧
      γ ^ ((m + 2 * C₂ + 1) * p) ≤ (3 / 4 : ℝ) * γ ^ k := by
  intro m C₂ k
  have h1me_m : (1 - ε) ^ m ≤ δ / 4 := by
    have hprod : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have hle_inv : 1 - ε ≤ (1 + ε)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]
      exact hprod
    have hbern : 1 + (m : ℝ) * ε ≤ (1 + ε) ^ m := one_add_mul_le_pow (by linarith) m
    have hm_ge : 4 / (ε * δ) ≤ (m : ℝ) := by
      have hceil : 4 / (ε * δ) ≤ (⌈4 / (ε * δ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [m]
      linarith
    have hm_mul : 4 / δ ≤ (m : ℝ) * ε := by
      rw [div_le_iff₀ hδ0]
      have h1 := (div_le_iff₀ (mul_pos hε0 hδ0)).mp hm_ge
      linarith
    have hpow_ge : 4 / δ ≤ (1 + ε) ^ m := by linarith
    calc
      (1 - ε) ^ m ≤ ((1 + ε)⁻¹) ^ m := pow_le_pow_left₀ (by linarith) hle_inv m
      _ = ((1 + ε) ^ m)⁻¹ := inv_pow _ m
      _ ≤ (4 / δ)⁻¹ := inv_anti₀ (by positivity) hpow_ge
      _ = δ / 4 := by field_simp
  have h1me_k : (1 - ε) ^ k ≤ δ / 4 := by
    have hle : (1 - ε) ^ k ≤ (1 - ε) ^ m :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_left m p)
    exact hle.trans h1me_m
  refine ⟨h1me_k, ?_⟩
  have hstep_base : γ ≤ (1 + ε * δ / (4 * (p : ℝ)))⁻¹ := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hprod : (1 + ε * δ / (4 * (p : ℝ))) * γ ≤ 1 := by
      have h1 : (1 + ε * δ / (4 * (p : ℝ))) * (1 - ε * δ / (4 * (p : ℝ))) ≤ 1 := by
        nlinarith [sq_nonneg (ε * δ / (4 * (p : ℝ)))]
      have h2 : (1 + ε * δ / (4 * (p : ℝ))) * γ ≤
          (1 + ε * δ / (4 * (p : ℝ))) * (1 - ε * δ / (4 * (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hfar.le (by positivity)
      exact h2.trans h1
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hprod
  have hbern2p : 1 + ε * δ / 2 ≤ (1 + ε * δ / (4 * (p : ℝ))) ^ (2 * p) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hpos : 0 ≤ ε * δ / (4 * (p : ℝ)) := by positivity
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε * δ / (4 * (p : ℝ))) (2 * p)
    have hprod : ((2 * p : ℕ) : ℝ) * (ε * δ / (4 * (p : ℝ))) = ε * δ / 2 := by
      push_cast
      field_simp [hp_pos.ne']
      ring
    linarith
  have hbernC₂ : 2 ≤ (1 + ε * δ / 2) ^ C₂ := by
    have hpos : 0 ≤ ε * δ / 2 := by positivity
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε * δ / 2) C₂
    have hC₂_ge : 2 / (ε * δ) ≤ (C₂ : ℝ) := by
      have hceil : 2 / (ε * δ) ≤ (⌈2 / (ε * δ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [C₂]
      linarith
    have hprod : 1 ≤ (C₂ : ℝ) * (ε * δ / 2) := by
      have h2 := (div_le_iff₀ (mul_pos hε0 hδ0)).mp hC₂_ge
      linarith
    linarith
  have h34 : γ ^ (2 * C₂ * p) ≤ 3 / 4 := by
    have hpow_eq : γ ^ (2 * C₂ * p) = (γ ^ (2 * p)) ^ C₂ := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow_eq]
    have h2p_le : γ ^ (2 * p) ≤ (1 + ε * δ / 2)⁻¹ := by
      calc
        γ ^ (2 * p) ≤ ((1 + ε * δ / (4 * (p : ℝ)))⁻¹) ^ (2 * p) :=
            pow_le_pow_left₀ hγ_pos.le hstep_base (2 * p)
        _ = ((1 + ε * δ / (4 * (p : ℝ))) ^ (2 * p))⁻¹ := inv_pow _ _
        _ ≤ (1 + ε * δ / 2)⁻¹ := inv_anti₀ (by positivity) hbern2p
    calc
      (γ ^ (2 * p)) ^ C₂ ≤ ((1 + ε * δ / 2)⁻¹) ^ C₂ :=
          pow_le_pow_left₀ (by positivity) h2p_le C₂
      _ = ((1 + ε * δ / 2) ^ C₂)⁻¹ := inv_pow _ _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbernC₂
      _ ≤ 3 / 4 := by norm_num
  have hexp_le : k + 2 * C₂ * p ≤ (m + 2 * C₂ + 1) * p := by
    have hm_le : m ≤ m * p := Nat.le_mul_of_pos_right m hp
    dsimp [k]
    calc
      p + m + 2 * C₂ * p ≤ p + m * p + 2 * C₂ * p := by omega
      _ = (m + 2 * C₂ + 1) * p := by ring
  calc
    γ ^ ((m + 2 * C₂ + 1) * p) ≤ γ ^ (k + 2 * C₂ * p) :=
        pow_le_pow_of_le_one hγ_pos.le hγ_le hexp_le
    _ = γ ^ (2 * C₂ * p) * γ ^ k := by rw [add_comm, pow_add]
    _ ≤ (3 / 4 : ℝ) * γ ^ k := mul_le_mul_of_nonneg_right h34 (by positivity)

private lemma localized_sifting_far_case {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ A U : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hU : U.Nonempty)
    (hU₁ : ∀ a ∈ A, ∀ b ∈ B₁, a - b ∈ U)
    {p : ℕ} (hp : 1 ≤ p)
    (hL : 0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
      (diffConv (normalizedIndicator A) (normalizedIndicator A)))
    (hα_eq : 𝔼 x : G, indicatorFun A x = (#A : ℝ) / Fintype.card G)
    (hα_pos : 0 < 𝔼 x : G, indicatorFun A x)
    (hγ_le : ((#A : ℝ) / (#U : ℝ)) * ((𝔼 x : G, indicatorFun A x) * expectLpNormWeighted
      (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
      (diffConv (normalizedIndicator A) (normalizedIndicator A))) ≤ 1)
    (hfar : ((#A : ℝ) / (#U : ℝ)) * ((𝔼 x : G, indicatorFun A x) * expectLpNormWeighted
      (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
      (diffConv (normalizedIndicator A) (normalizedIndicator A))) <
      1 - ε * δ / (4 * (p : ℝ))) :
    let m : ℕ := ⌈4 / (ε * δ)⌉₊ + 1
    let C₂ : ℕ := ⌈2 / (ε * δ)⌉₊ + 1
    ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
      1 - δ ≤ expectInner
        (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun (Finset.univ.filter fun x : G ↦
          (1 - ε) * expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
            diffConv (normalizedIndicator A) (normalizedIndicator A) x)) ∧
      (((#A : ℝ) / (#U : ℝ)) * ((𝔼 x : G, indicatorFun A x) * expectLpNormWeighted
          (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
          (diffConv (normalizedIndicator A) (normalizedIndicator A)))) ^
          ((m + 2 * C₂ + 1) * p) ≤
        min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  classical
  intro m C₂
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  set β : ℝ := (#A : ℝ) / (#U : ℝ)
  set γ : ℝ := β * (α * L)
  set S : Finset G := Finset.univ.filter fun x : G ↦ (1 - ε) * L < f x
  obtain ⟨hν_prob, hν_nn, hν_exp, hf_nn⟩ :
      IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) :=
    diffConv_normalized_basics_loc hB₁ hB₂ A
  have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hB₂_pos : (0 : ℝ) < #B₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hU_pos : (0 : ℝ) < #U := Nat.cast_pos.mpr hU.card_pos
  have hG_pos : (0 : ℝ) < Fintype.card G :=
    Nat.cast_pos.mpr (@Fintype.card_pos G _ ⟨hB₁.choose⟩)
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hf0 : f = 0 := by
      ext x
      simp [f, hemp, diffConv_apply, normalizedIndicator_apply]
    have hp_ne : p ≠ 0 := by omega
    have hL0 : L = 0 := by
      have h0 : 𝔼 x : G, ν x * |f x| ^ p = 0 := by simp [hf0, hp_ne]
      dsimp only [L]
      rw [expectLpNormWeighted_def, h0]
      exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hp_ne))
    linarith
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hA.card_pos) hU_pos
  have hγ_pos : 0 < γ := mul_pos hβ_pos (mul_pos hα_pos hL)
  set k : ℕ := p + m
  have hk_ge_p : p ≤ k := Nat.le_add_right p m
  obtain ⟨h1me_k, hγ_dom⟩ := localized_sifting_far_dom hε0 hε1 hδ0 hp hγ_pos hγ_le hfar
  have instU_ne : Nonempty ↥U := hU.coe_sort
  let M₁ : (Fin k → ↥U) → Finset G := fun s ↦ B₁.filter fun b₁ ↦ ∀ i : Fin k, (s i : G) + b₁ ∈ A
  let M₂ : (Fin k → ↥U) → Finset G := fun s ↦ B₂.filter fun b₂ ↦ ∀ i : Fin k, (s i : G) + b₂ ∈ A
  let W : (Fin k → ↥U) → ℝ :=
    fun s ↦ ((#(M₁ s) : ℝ) / (#B₁ : ℝ)) * ((#(M₂ s) : ℝ) / (#B₂ : ℝ))
  let Wbad : (Fin k → ↥U) → ℝ := fun s ↦
    (∑ b₁ ∈ M₁ s, ∑ b₂ ∈ M₂ s, indicatorFun (Finset.univ \ S) (b₂ - b₁)) /
      ((#B₁ : ℝ) * (#B₂ : ℝ))
  have hpt_pair : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂,
      𝔼 s : Fin k → ↥U,
        (∏ i : Fin k, indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂)) =
      (β * α * f (b₂ - b₁)) ^ k := by
    intro b₁ hb₁ b₂ _
    have hprod_expect :
        𝔼 s : Fin k → ↥U,
            (∏ i : Fin k, indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂)) =
          (𝔼 u : ↥U, indicatorFun A ((u : G) + b₁) * indicatorFun A ((u : G) + b₂)) ^ k := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
        ← Nat.cast_pow, Fintype.card_fun, Fintype.card_fin]
      congr 1
      symm
      calc
        (∑ u : ↥U, indicatorFun A ((u : G) + b₁) * indicatorFun A ((u : G) + b₂)) ^ k
          = ∏ _i : Fin k, ∑ u : ↥U,
              indicatorFun A ((u : G) + b₁) * indicatorFun A ((u : G) + b₂) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ s : Fin k → ↥U, ∏ i : Fin k,
              indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂) := by
              rw [Fintype.prod_sum]
    rw [hprod_expect]
    congr 1
    have hsum_U :
        ∑ u : ↥U, indicatorFun A ((u : G) + b₁) * indicatorFun A ((u : G) + b₂) =
          ∑ g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂) := by
      have hcoe :
          ∑ u : ↥U, indicatorFun A ((u : G) + b₁) * indicatorFun A ((u : G) + b₂) =
            ∑ u ∈ U, indicatorFun A (u + b₁) * indicatorFun A (u + b₂) := by
        simpa using Finset.sum_coe_sort U fun u ↦
          indicatorFun A (u + b₁) * indicatorFun A (u + b₂)
      rw [hcoe]
      refine Finset.sum_subset (Finset.subset_univ U) fun g _ hgU ↦ ?_
      have hgA : g + b₁ ∉ A := fun hgA ↦ by
        apply hgU
        simpa using hU₁ (g + b₁) hgA b₁ hb₁
      rw [indicatorFun_eq_zero_of_notMem hgA, zero_mul]
    have hshift :
        𝔼 g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂) =
          𝔼 y : G, indicatorFun A y * indicatorFun A ((b₂ - b₁) + y) := by
      refine Fintype.expect_equiv (Equiv.addRight b₁) _ _ fun g ↦ ?_
      simp only [Equiv.coe_addRight]
      congr 2
      abel
    have hconv_val :
        𝔼 g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂) = α ^ 2 * f (b₂ - b₁) := by
      rw [hshift]
      dsimp only [f]
      rw [diffConv_apply, Finset.mul_expect]
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      rw [normalizedIndicator_apply, normalizedIndicator_apply, ← hα_eq]
      field_simp [hα_pos.ne']
    rw [Fintype.expect_eq_sum_div_card, hsum_U, Fintype.card_coe]
    have hG_sum :
        ∑ g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂) =
          (Fintype.card G : ℝ) * (α ^ 2 * f (b₂ - b₁)) := by
      rw [← hconv_val, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hG_pos.ne']
    rw [hG_sum]
    dsimp only [β]
    rw [hα_eq]
    field_simp [hU_pos.ne', hG_pos.ne']
  have hmem_prod : ∀ (s : Fin k → ↥U) (b₁ b₂ : G),
      indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ =
        indicatorFun B₁ b₁ * indicatorFun B₂ b₂ *
          ∏ i : Fin k, indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂) := by
    intro s b₁ b₂
    by_cases hb₁ : b₁ ∈ B₁
    · by_cases hb₂ : b₂ ∈ B₂
      · by_cases ha₁ : ∀ i : Fin k, (s i : G) + b₁ ∈ A
        · by_cases ha₂ : ∀ i : Fin k, (s i : G) + b₂ ∈ A
          · have hm₁ : b₁ ∈ M₁ s := Finset.mem_filter.mpr ⟨hb₁, ha₁⟩
            have hm₂ : b₂ ∈ M₂ s := Finset.mem_filter.mpr ⟨hb₂, ha₂⟩
            rw [indicatorFun_eq_one_of_mem hm₁, indicatorFun_eq_one_of_mem hm₂,
              indicatorFun_eq_one_of_mem hb₁, indicatorFun_eq_one_of_mem hb₂, one_mul, one_mul]
            exact (Finset.prod_eq_one fun i _ ↦ by
              rw [indicatorFun_eq_one_of_mem (ha₁ i), indicatorFun_eq_one_of_mem (ha₂ i),
                mul_one]).symm
          · have hm₂ : b₂ ∉ M₂ s := fun h ↦ ha₂ (Finset.mem_filter.mp h).2
            push Not at ha₂
            obtain ⟨i₀, hi₀⟩ := ha₂
            have hz : ∏ i : Fin k,
                indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀)
                (by rw [indicatorFun_eq_zero_of_notMem hi₀, mul_zero])
            rw [indicatorFun_eq_zero_of_notMem hm₂, mul_zero, hz, mul_zero]
        · have hm₁ : b₁ ∉ M₁ s := fun h ↦ ha₁ (Finset.mem_filter.mp h).2
          push Not at ha₁
          obtain ⟨i₀, hi₀⟩ := ha₁
          have hz : ∏ i : Fin k,
              indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by rw [indicatorFun_eq_zero_of_notMem hi₀, zero_mul])
          rw [indicatorFun_eq_zero_of_notMem hm₁, zero_mul, hz, mul_zero]
      · have hm₂ : b₂ ∉ M₂ s := fun h ↦ hb₂ (Finset.mem_filter.mp h).1
        rw [indicatorFun_eq_zero_of_notMem hm₂, mul_zero,
          indicatorFun_eq_zero_of_notMem hb₂, mul_zero, zero_mul]
    · have hm₁ : b₁ ∉ M₁ s := fun h ↦ hb₁ (Finset.mem_filter.mp h).1
      rw [indicatorFun_eq_zero_of_notMem hm₁, zero_mul,
        indicatorFun_eq_zero_of_notMem hb₁, zero_mul, zero_mul]
  have hprod_eq : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂,
      𝔼 s : Fin k → ↥U, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ =
        (β * α * f (b₂ - b₁)) ^ k := by
    intro b₁ hb₁ b₂ hb₂
    have hpt' : ∀ s : Fin k → ↥U, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ =
        ∏ i : Fin k, indicatorFun A ((s i : G) + b₁) * indicatorFun A ((s i : G) + b₂) := by
      intro s
      rw [hmem_prod, indicatorFun_eq_one_of_mem hb₁, indicatorFun_eq_one_of_mem hb₂,
        mul_one, one_mul]
    simp_rw [hpt']
    exact hpt_pair b₁ hb₁ b₂ hb₂
  have hW_eq_sum : ∀ s : Fin k → ↥U,
      W s = (∑ _b₁ ∈ M₁ s, ∑ _b₂ ∈ M₂ s, (1 : ℝ)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) := by
    intro s
    dsimp [W]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [div_mul_div_comm]
  have hEW : 𝔼 s : Fin k → ↥U, W s = 𝔼 x : G, ν x * (β * α * f x) ^ k := by
    simp_rw [hW_eq_sum]
    simpa only [mul_one] using
      expect_double_sum_mul_eq_expect_diffConv_loc B₁ B₂ M₁ M₂
        (fun s ↦ Finset.filter_subset _ _) (fun s ↦ Finset.filter_subset _ _)
        (fun x ↦ (β * α * f x) ^ k) (fun _ ↦ (1 : ℝ)) hprod_eq
  have hEWbad : 𝔼 s : Fin k → ↥U, Wbad s =
      𝔼 x : G, ν x * ((β * α * f x) ^ k * indicatorFun (Finset.univ \ S) x) :=
    expect_double_sum_mul_eq_expect_diffConv_loc B₁ B₂ M₁ M₂
      (fun s ↦ Finset.filter_subset _ _) (fun s ↦ Finset.filter_subset _ _)
      (fun x ↦ (β * α * f x) ^ k) (indicatorFun (Finset.univ \ S)) hprod_eq
  have hEW_ge : γ ^ k ≤ 𝔼 s : Fin k → ↥U, W s := by
    rw [hEW]
    have hmono := expectLpNormWeighted_mono hν_prob hp hk_ge_p f
    have hLk_le : L ^ k ≤ 𝔼 x : G, ν x * f x ^ k := by
      have hmono_k : L ≤ (𝔼 x : G, ν x * |f x| ^ k) ^ ((k : ℝ)⁻¹) := by
        calc
          L = expectLpNormWeighted ν p f := rfl
          _ ≤ expectLpNormWeighted ν k f := hmono
          _ = (𝔼 x : G, ν x * |f x| ^ k) ^ ((k : ℝ)⁻¹) := expectLpNormWeighted_def ν k f
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hp.trans hk_ge_p)
      have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ k := by
        rw [Fintype.expect_eq_sum_div_card]
        exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
          (Nat.cast_nonneg _)
      have hrpow := Real.rpow_le_rpow hL.le hmono_k hk_pos.le
      rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow
      refine hrpow.trans_eq (Finset.expect_congr rfl fun x _ ↦ ?_)
      rw [abs_of_nonneg (hf_nn x)]
    calc
      γ ^ k = (β * α) ^ k * L ^ k := by
          dsimp only [γ]
          rw [← mul_assoc, mul_pow]
      _ ≤ (β * α) ^ k * (𝔼 x : G, ν x * f x ^ k) :=
          mul_le_mul_of_nonneg_left hLk_le (by positivity)
      _ = 𝔼 x : G, (β * α) ^ k * (ν x * f x ^ k) := Finset.mul_expect Finset.univ _ _
      _ = 𝔼 x : G, ν x * (β * α * f x) ^ k := Finset.expect_congr rfl fun x _ ↦ by
            rw [mul_pow]
            ring
  have hEWbad_le : 𝔼 s : Fin k → ↥U, Wbad s ≤ (δ / 4) * γ ^ k := by
    rw [hEWbad]
    have hpt_bad : ∀ x : G,
        ν x * ((β * α * f x) ^ k * indicatorFun (Finset.univ \ S) x) ≤
          ν x * ((1 - ε) ^ k * γ ^ k) := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (hν_nn x)
      by_cases hxS : x ∈ S
      · have hx_not : x ∉ Finset.univ \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hxS
        rw [indicatorFun_eq_zero_of_notMem hx_not, mul_zero]
        have h1me_nn : 0 ≤ 1 - ε := by linarith
        positivity
      · have hx_mem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        rw [indicatorFun_eq_one_of_mem hx_mem, mul_one]
        have hfx_le : f x ≤ (1 - ε) * L := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxS
          exact hxS
        have hpow1 : (β * α * f x) ^ k ≤ (β * α * ((1 - ε) * L)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg hβ_pos.le hα_pos.le) (hf_nn x))
            (mul_le_mul_of_nonneg_left hfx_le (mul_nonneg hβ_pos.le hα_pos.le)) k
        have hpow2 : (β * α * ((1 - ε) * L)) ^ k = (1 - ε) ^ k * γ ^ k := by
          dsimp only [γ]
          rw [show β * α * ((1 - ε) * L) = (1 - ε) * (β * (α * L)) by ring, mul_pow]
        exact hpow1.trans_eq hpow2
    calc
      𝔼 x : G, ν x * ((β * α * f x) ^ k * indicatorFun (Finset.univ \ S) x)
        ≤ 𝔼 x : G, ν x * ((1 - ε) ^ k * γ ^ k) :=
            Finset.expect_le_expect fun x _ ↦ hpt_bad x
      _ = (𝔼 x : G, ν x) * ((1 - ε) ^ k * γ ^ k) :=
            (Finset.expect_mul Finset.univ ν _).symm
      _ = (1 - ε) ^ k * γ ^ k := by rw [hν_exp, one_mul]
      _ ≤ (δ / 4) * γ ^ k := mul_le_mul_of_nonneg_right h1me_k (by positivity)
  have hscore_avg :
      (3 / 4 : ℝ) * γ ^ k ≤ 𝔼 s : Fin k → ↥U, (W s - δ⁻¹ * Wbad s) := by
    rw [Finset.expect_sub_distrib Finset.univ W (fun s ↦ δ⁻¹ * Wbad s),
      ← Finset.mul_expect Finset.univ Wbad δ⁻¹]
    have hdiv_eq : δ⁻¹ * (𝔼 s : Fin k → ↥U, Wbad s) ≤ (1 / 4 : ℝ) * γ ^ k := by
      calc
        δ⁻¹ * (𝔼 s : Fin k → ↥U, Wbad s)
          ≤ δ⁻¹ * ((δ / 4) * γ ^ k) :=
            mul_le_mul_of_nonneg_left hEWbad_le (inv_nonneg.mpr hδ0.le)
        _ = (1 / 4 : ℝ) * γ ^ k := by field_simp [hδ0.ne']
    linarith
  have hexists_s : ∃ s₀ : Fin k → ↥U,
      (3 / 4 : ℝ) * γ ^ k ≤ W s₀ - δ⁻¹ * Wbad s₀ := by
    by_contra hnone
    push Not at hnone
    have hlt_avg : 𝔼 s : Fin k → ↥U, (W s - δ⁻¹ * Wbad s) < (3 / 4 : ℝ) * γ ^ k := by
      rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      have hsum_lt : ∑ s : Fin k → ↥U, (W s - δ⁻¹ * Wbad s) <
          ∑ _s : Fin k → ↥U, ((3 / 4 : ℝ) * γ ^ k) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hnone s
      simpa [mul_comm] using hsum_lt
    linarith
  obtain ⟨s₀, hs₀⟩ := hexists_s
  have hWbad_nn : 0 ≤ Wbad s₀ := by
    dsimp [Wbad]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      indicatorFun_nonneg _ _) (by positivity)
  have hWs₀_ge : (3 / 4 : ℝ) * γ ^ k ≤ W s₀ := by
    have : 0 ≤ δ⁻¹ * Wbad s₀ := mul_nonneg (inv_nonneg.mpr hδ0.le) hWbad_nn
    linarith
  have hWs₀_pos : 0 < W s₀ := lt_of_lt_of_le (by positivity) hWs₀_ge
  have hM₁_ne : (M₁ s₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    simp [W, hemp] at hWs₀_pos
  have hM₂_ne : (M₂ s₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    simp [W, hemp] at hWs₀_pos
  refine ⟨M₁ s₀, Finset.filter_subset _ _, M₂ s₀, Finset.filter_subset _ _,
    hM₁_ne, hM₂_ne, ?_, ?_⟩
  · have hWbad_le : Wbad s₀ ≤ δ * W s₀ := by
      have hγk_nn : 0 ≤ (3 / 4 : ℝ) * γ ^ k := by positivity
      have h1 : δ⁻¹ * Wbad s₀ ≤ W s₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at h2
    have hinner_eq :
        expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
          (indicatorFun S) = 1 - Wbad s₀ / W s₀ := by
      have hM₁_pos : (0 : ℝ) < #(M₁ s₀) := Nat.cast_pos.mpr hM₁_ne.card_pos
      have hM₂_pos : (0 : ℝ) < #(M₂ s₀) := Nat.cast_pos.mpr hM₂_ne.card_pos
      have hprob_M := isProbDist_diffConv (isProbDist_normalizedIndicator hM₁_ne)
        (isProbDist_normalizedIndicator hM₂_ne)
      have htot :
          expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
            (indicatorFun S) +
          expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
            (indicatorFun (Finset.univ \ S)) = 1 := by
        simp only [expectInner_def]
        rw [← Finset.expect_add_distrib Finset.univ]
        have hpt1 : ∀ x : G,
            diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)) x *
              indicatorFun S x +
            diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)) x *
              indicatorFun (Finset.univ \ S) x =
            diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)) x := by
          intro x
          by_cases hxS : x ∈ S <;> simp [hxS]
        simp_rw [hpt1]
        exact ((isProbDist_def _).mp hprob_M).2
      have hbad_inner :
          expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
            (indicatorFun (Finset.univ \ S)) = Wbad s₀ / W s₀ := by
        rw [expectInner_def,
          ← sum_diff_div_card_eq_expect_diffConv_loc (M₁ s₀) (M₂ s₀)
            (indicatorFun (Finset.univ \ S))]
        dsimp [Wbad, W]
        field_simp [hM₁_pos.ne', hM₂_pos.ne', hB₁_pos.ne', hB₂_pos.ne']
      linarith
    have hdiv_le : Wbad s₀ / W s₀ ≤ δ := (div_le_iff₀ hWs₀_pos).mpr hWbad_le
    linarith
  · have h1_le : (#(M₁ s₀) : ℝ) / (#B₁ : ℝ) ≤ 1 := by
      rw [div_le_one hB₁_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2_le : (#(M₂ s₀) : ℝ) / (#B₂ : ℝ) ≤ 1 := by
      rw [div_le_one hB₂_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hmin_ge : W s₀ ≤ min ((#(M₁ s₀) : ℝ) / (#B₁ : ℝ)) ((#(M₂ s₀) : ℝ) / (#B₂ : ℝ)) := by
      refine le_min ?_ ?_
      · dsimp [W]
        nlinarith [show (0 : ℝ) ≤ (#(M₁ s₀) : ℝ) / (#B₁ : ℝ) by positivity]
      · dsimp [W]
        nlinarith [show (0 : ℝ) ≤ (#(M₂ s₀) : ℝ) / (#B₂ : ℝ) by positivity]
    exact hγ_dom.trans (hWs₀_ge.trans hmin_ge)

/-- **Localized dependent random choice sifting** (Bloom–Sisask Lemma 8 relative to a
difference-set ambient `U`): for all `ε, δ ∈ (0, 1)`, there exists `C_{ε, δ} ≥ 1` such that
for every finite additive abelian group `G`, every integer `p ≥ 1`, all nonempty subsets
`B₁, B₂ ⊆ G` with `ν = μ_{B₁} ∘ μ_{B₂}`, every subset `A ⊆ G` with
`L := ‖μ_A ∘ μ_A‖_{p(ν)} > 0`, and every ambient `U ⊆ G` containing `A - B₁`
(`∀ a ∈ A, ∀ b ∈ B₁, a - b ∈ U`), letting
`S = {x ∈ G : (μ_A ∘ μ_A)(x) > (1 - ε) L}`, there exist nonempty subsets `M₁ ⊆ B₁` and
`M₂ ⊆ B₂` such that `⟨μ_{M₁} ∘ μ_{M₂}, 1_S⟩ ≥ 1 - δ` and
`min(|M₁| / |B₁|, |M₂| / |B₂|) ≥ ((|A| / |U|) · (𝔼[1_A] · L)) ^ ((C_{ε, δ} + 1) · p)`. -/
theorem exists_sifted_subsets_of_subset {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {B₁ B₂ A U : Finset G}, B₁.Nonempty → B₂.Nonempty →
      (∀ a ∈ A, ∀ b ∈ B₁, a - b ∈ U) →
      ∀ {p : ℕ}, 1 ≤ p →
      0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) →
      ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - δ ≤ expectInner
          (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun (Finset.univ.filter fun x : G ↦
            (1 - ε) * expectLpNormWeighted
              (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
              (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
              diffConv (normalizedIndicator A) (normalizedIndicator A) x)) ∧
        (((#A : ℝ) / (#U : ℝ)) * ((𝔼 x : G, indicatorFun A x) * expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)))) ^ ((C + 1) * p) ≤
          min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  classical
  set m : ℕ := ⌈4 / (ε * δ)⌉₊ + 1
  set C₂ : ℕ := ⌈2 / (ε * δ)⌉₊ + 1
  refine ⟨m + 2 * C₂, by positivity, ?_⟩
  intro G _ _ B₁ B₂ A U hB₁ hB₂ hU₁ p hp hL
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  obtain ⟨_, hν_nn, hν_exp, hf_nn⟩ :
      IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) :=
    diffConv_normalized_basics_loc hB₁ hB₂ A
  have hG_ne : Nonempty G := ⟨hB₁.choose⟩
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    have hp_ne : p ≠ 0 := by omega
    intro hemp
    have hf0 : f = 0 := by
      ext x
      simp [f, hemp, diffConv_apply, normalizedIndicator_apply]
    have hL0 : L = 0 := by
      have h0 : 𝔼 x : G, ν x * |f x| ^ p = 0 := by simp [hf0, hp_ne]
      dsimp only [L]
      rw [expectLpNormWeighted_def, h0]
      exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hp_ne))
    linarith
  have hU : U.Nonempty := ⟨hA.choose - hB₁.choose, hU₁ _ hA.choose_spec _ hB₁.choose_spec⟩
  have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hB₂_pos : (0 : ℝ) < #B₂ := Nat.cast_pos.mpr hB₂.card_pos
  have hU_pos : (0 : ℝ) < #U := Nat.cast_pos.mpr hU.card_pos
  have hA_le_U : #A ≤ #U := by
    obtain ⟨b₁, hb₁⟩ := hB₁
    have himg : A.image (· - b₁) ⊆ U := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      exact hU₁ a ha b₁ hb₁
    have hinj : Function.Injective (· - b₁ : G → G) := fun x y h ↦ sub_left_inj.mp h
    rw [← Finset.card_image_of_injective A hinj]
    exact Finset.card_le_card himg
  set β : ℝ := (#A : ℝ) / (#U : ℝ)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hA.card_pos) hU_pos
  have hβ_le : β ≤ 1 := (div_le_one hU_pos).mpr (by exact_mod_cast hA_le_U)
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  have hα_eq : α = (#A : ℝ) / Fintype.card G := expect_indicatorFun A
  have hα_pos : 0 < α := by
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (@Fintype.card_pos G _ hG_ne)
    rw [hα_eq]
    exact div_pos hA_pos hG_pos
  have hf_le_inv : ∀ x : G, f x ≤ α⁻¹ := by
    intro x
    have hinv_eq : (Fintype.card G : ℝ) / (#A : ℝ) = α⁻¹ := by rw [hα_eq, inv_div]
    calc
      f x = 𝔼 y : G, normalizedIndicator A y * normalizedIndicator A (x + y) :=
          diffConv_apply _ _ x
      _ ≤ 𝔼 y : G, normalizedIndicator A y * α⁻¹ :=
          Finset.expect_le_expect fun y _ ↦ mul_le_mul_of_nonneg_left
            (hinv_eq ▸ normalizedIndicator_le_div (x + y)) (normalizedIndicator_nonneg A y)
      _ = (𝔼 y : G, normalizedIndicator A y) * α⁻¹ :=
          (Finset.expect_mul Finset.univ (normalizedIndicator A) α⁻¹).symm
      _ = α⁻¹ := by rw [expect_normalizedIndicator_eq_one hA, one_mul]
  have hL_le_inv : L ≤ α⁻¹ := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hLp_le : 𝔼 x : G, ν x * |f x| ^ p ≤ (α⁻¹) ^ p := by
      calc
        𝔼 x : G, ν x * |f x| ^ p
          = 𝔼 x : G, ν x * f x ^ p := Finset.expect_congr rfl fun x _ ↦ by
              rw [abs_of_nonneg (hf_nn x)]
        _ ≤ 𝔼 x : G, ν x * (α⁻¹) ^ p := Finset.expect_le_expect fun x _ ↦
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hf_nn x) (hf_le_inv x) p) (hν_nn x)
        _ = (𝔼 x : G, ν x) * (α⁻¹) ^ p :=
              (Finset.expect_mul Finset.univ ν ((α⁻¹) ^ p)).symm
        _ = (α⁻¹) ^ p := by rw [hν_exp, one_mul]
    have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
        (Nat.cast_nonneg _)
    calc
      L = (𝔼 x : G, ν x * |f x| ^ p) ^ ((p : ℝ)⁻¹) := expectLpNormWeighted_def ν p f
      _ ≤ ((α⁻¹) ^ p) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow hnn hLp_le (inv_nonneg.mpr hp_pos.le)
      _ = α⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hα_pos.le),
            mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have hαL_le_one : α * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL_le_inv hα_pos.le
    rwa [mul_inv_cancel₀ hα_pos.ne'] at this
  set γ : ℝ := β * (α * L)
  have hγ_le_αL : γ ≤ α * L := mul_le_of_le_one_left (mul_nonneg hα_pos.le hL.le) hβ_le
  have hγ_le_one : γ ≤ 1 := hγ_le_αL.trans hαL_le_one
  by_cases hclose : 1 - ε * δ / (4 * (p : ℝ)) ≤ γ
  · refine ⟨B₁, Finset.Subset.rfl, B₂, Finset.Subset.rfl, hB₁, hB₂, ?_, ?_⟩
    · exact localized_sifting_close_case hε0 hε1 hδ0 hδ1 hB₁ hB₂ hp hL hf_le_inv
        (hclose.trans hγ_le_αL)
    · rw [div_self hB₁_pos.ne', div_self hB₂_pos.ne', min_self]
      exact pow_le_one₀ (by positivity) hγ_le_one
  · push Not at hclose
    exact localized_sifting_far_case hε0 hε1 hδ0 hB₁ hB₂ hU hU₁ hp hL hα_eq hα_pos
      hγ_le_one hclose

/-! ### Global Specialization and Concrete Witness -/

/-- Specialization of `AddChar.exists_sifted_subsets_of_subset` to `U = Finset.univ`, where
`|A| / |U| = 𝔼[1_A]`. -/
theorem exists_sifted_subsets_of_subset_univ {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {B₁ B₂ A : Finset G}, B₁.Nonempty → B₂.Nonempty →
      ∀ {p : ℕ}, 1 ≤ p →
      0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) →
      ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - δ ≤ expectInner
          (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun (Finset.univ.filter fun x : G ↦
            (1 - ε) * expectLpNormWeighted
              (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
              (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
              diffConv (normalizedIndicator A) (normalizedIndicator A) x)) ∧
        ((𝔼 x : G, indicatorFun A x) ^ 2 * expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A))) ^ ((C + 1) * p) ≤
          min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  obtain ⟨C, hC_pos, hsift⟩ := exists_sifted_subsets_of_subset hε0 hε1 hδ0 hδ1
  refine ⟨C, hC_pos, fun {G} _ _ {B₁ B₂ A} hB₁ hB₂ {p} hp hL ↦ ?_⟩
  have hsub := hsift hB₁ hB₂ (fun _ _ _ _ ↦ Finset.mem_univ _) hp hL
  have hpow :
      (𝔼 x : G, indicatorFun A x) ^ 2 *
          expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)) =
        ((#A : ℝ) / (#(Finset.univ : Finset G) : ℝ)) *
          ((𝔼 x : G, indicatorFun A x) *
            expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
              (diffConv (normalizedIndicator A) (normalizedIndicator A))) := by
    rw [Finset.card_univ, ← expect_indicatorFun A, sq, mul_assoc]
  rwa [hpow]

/-- Non-degenerate witness on `G = ZMod 11` for `AddChar.exists_sifted_subsets_of_subset` using a
proper localized ambient set `U = {-2, -1, 0, 1}` (`|U| = 4 < 11`), `A = {-1, 0, 1}`, `B₁ = {0}`,
and `B₂ = {0, 1}` (`|A| / |U| = 3 / 4 > 3 / 11`). -/
theorem zmodEleven_localizedSifting_witness :
    let A : Finset (ZMod 11) := {-1, 0, 1}
    let B₁ : Finset (ZMod 11) := {0}
    let B₂ : Finset (ZMod 11) := {0, 1}
    let U : Finset (ZMod 11) := {-2, -1, 0, 1}
    (∀ a ∈ A, ∀ b ∈ B₁, a - b ∈ U) ∧ (∀ a ∈ A, ∀ b ∈ B₂, a - b ∈ U) ∧
      #U < Fintype.card (ZMod 11) ∧
      0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) 1
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) := by
  intro A B₁ B₂ U
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro a ha b hb
    fin_cases ha <;> fin_cases hb <;> decide
  · intro a ha b hb
    fin_cases ha <;> fin_cases hb <;> decide
  · rw [expectLpNormWeighted_def, Nat.cast_one, inv_one, Real.rpow_one]
    simp only [pow_one]
    rw [Fintype.expect_eq_sum_div_card]
    refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
    have hnn : ∀ x : ZMod 11,
        0 ≤ diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) x *
          |diffConv (normalizedIndicator A) (normalizedIndicator A) x| :=
      fun x ↦ mul_nonneg (diffConv_nonneg (normalizedIndicator_nonneg B₁)
        (normalizedIndicator_nonneg B₂) x) (abs_nonneg _)
    have hB₁_pos : (0 : ℝ) < #B₁ := by simp [B₁]
    have hB₂_pos : (0 : ℝ) < #B₂ := by simp [B₂]
    have hA_pos : (0 : ℝ) < #A := by simp [A]
    have hG_pos : (0 : ℝ) < Fintype.card (ZMod 11) := Nat.cast_pos.mpr Fintype.card_pos
    have h0_pos :
        0 < diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) 0 *
          |diffConv (normalizedIndicator A) (normalizedIndicator A) 0| := by
      have hν0 : 0 < diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) 0 := by
        rw [diffConv_apply, Fintype.expect_eq_sum_div_card]
        refine div_pos ?_ hG_pos
        refine Finset.sum_pos' (fun y _ ↦ mul_nonneg (normalizedIndicator_nonneg B₁ y)
          (normalizedIndicator_nonneg B₂ (0 + y))) ⟨0, Finset.mem_univ 0, ?_⟩
        rw [add_zero, normalizedIndicator_eq_of_mem (by decide),
          normalizedIndicator_eq_of_mem (by decide)]
        positivity
      have hf0 : 0 < diffConv (normalizedIndicator A) (normalizedIndicator A) 0 := by
        rw [diffConv_apply, Fintype.expect_eq_sum_div_card]
        refine div_pos ?_ hG_pos
        refine Finset.sum_pos' (fun y _ ↦ mul_nonneg (normalizedIndicator_nonneg A y)
          (normalizedIndicator_nonneg A (0 + y))) ⟨0, Finset.mem_univ 0, ?_⟩
        rw [add_zero, normalizedIndicator_eq_of_mem (by decide)]
        positivity
      exact mul_pos hν0 (abs_pos.mpr hf0.ne')
    exact Finset.sum_pos' (fun x _ ↦ hnn x) ⟨0, Finset.mem_univ 0, h0_pos⟩

end AddChar
