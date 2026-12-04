/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor

import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Grothendieck Series Representation for Completed Projective Tensor Products

This module proves Grothendieck's explicit series representation theorem for elements of the
completed projective tensor product `LocallyConvex.CompletedProjectiveTensor 𝕜 E F` of two
Fréchet spaces `E` and `F` over `[RCLike 𝕜]`: every `u : CompletedProjectiveTensor 𝕜 E F` admits
an absolutely summable scalar sequence `c : ℕ → 𝕜` and null sequences `x : ℕ → E`, `y : ℕ → F`
such that `∑' n, c n • tmul 𝕜 E F (x n) (y n) = u`.

## Main declarations

- `LocallyConvex.CompletedProjectiveTensor.exists_seminorm_le_of_tendsto_zero`: every continuous
  seminorm is uniformly bounded along any sequence tending to `0`.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_tmul_of_frechet`: Grothendieck's
  explicit series representation theorem on `CompletedProjectiveTensor 𝕜 E F` for Fréchet spaces
  `E` and `F` over `[RCLike 𝕜]`.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_map_tmul_of_frechet`: pushforward of the
  Grothendieck series representation along any continuous linear map
  `T : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_bilinear_of_frechet`: specialization to
  any bilinear map `B : E → F → G` factoring through a continuous linear map
  `Φ : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_tmul_euclideanSpace_fin_two`: concrete
  nontrivial Fréchet witness on `EuclideanSpace 𝕜 (Fin 2)`.

## Source correspondence

- H. H. Schaefer, *Topological Vector Spaces*, Ch. III, Theorem 6.4 (Grothendieck's
  representation theorem for elements of the completed projective tensor product of two Fréchet
  spaces): `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_tmul_of_frechet`,
  `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_map_tmul_of_frechet`,
  `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_bilinear_of_frechet`.
-/

public section

open Filter Set Topology UniformSpace
open scoped NNReal TensorProduct

namespace LocallyConvex.CompletedProjectiveTensor

/-! ### Continuous seminorms along null sequences -/

section SeminormBound

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddGroup E] [SMul 𝕜 E] [TopologicalSpace E]

/-- Every continuous seminorm `p : Seminorm 𝕜 E` is uniformly bounded along a sequence `x : ℕ → E`
converging to `0`. -/
theorem exists_seminorm_le_of_tendsto_zero {p : Seminorm 𝕜 E} (hp : Continuous p) {x : ℕ → E}
    (hx : Tendsto x atTop (𝓝 0)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, p (x n) ≤ M := by
  have hpx : Tendsto (fun n ↦ p (x n)) atTop (𝓝 0) :=
    (hp.tendsto' 0 0 (map_zero p)).comp hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hpx).2 1 zero_lt_one)
  refine ⟨1 + ∑ i ∈ Finset.range N, p (x i),
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ apply_nonneg p (x i)), fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : p (x n) ≤ ∑ i ∈ Finset.range N, p (x i) :=
      Finset.single_le_sum (fun i _ ↦ apply_nonneg p (x i)) (Finset.mem_range.mpr hn)
    linarith
  · have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, p (x i) :=
      Finset.sum_nonneg fun i _ ↦ apply_nonneg p (x i)
    linarith [hN n (Nat.le_of_not_lt hn)]

end SeminormBound

/-! ### Block decomposition and flattening helpers -/

section PrivateHelpers

/-- Strict finite block decomposition for an algebraic tensor whose projective cross-seminorm is
strictly below `ε * (r₁ * r₂)`. Always returns a nonempty block (`0 < m`). -/
private lemma exists_block_decomp {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) {ε r₁ r₂ : ℝ}
    (hε : 0 < ε) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hz : (p.projectiveTensor q) z < ε * (r₁ * r₂)) :
    ∃ (m : ℕ) (c : Fin m → 𝕜) (x : Fin m → E) (y : Fin m → F),
      0 < m ∧
      ∑ i, c i • (x i ⊗ₜ[𝕜] y i) = z ∧
      ∑ i, ‖c i‖ ≤ ε ∧
      (∀ i, p (x i) < r₁) ∧
      (∀ i, q (y i) < r₂) := by
  obtain ⟨m, a, b, hab, hsum⟩ := Seminorm.exists_sum_tmul_eq_of_projectiveTensor_lt hz
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, Nat.zero_lt_one, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hab
      simp [← hab]
    · simpa using hε.le
    · intro _; simpa using hr₁
    · intro _; simpa using hr₂
  · set R : ℝ := ε * (r₁ * r₂)
    have hR : 0 < R := mul_pos hε (mul_pos hr₁ hr₂)
    set gap : ℝ := R - ∑ i : Fin m, p (a i) * q (b i)
    have hgap : 0 < gap := sub_pos.mpr hsum
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set wt : Fin m → ℝ := fun i ↦ (p (a i) * q (b i) + gap / m) / R
    have hwt_pos : ∀ i, 0 < wt i := fun i ↦
      div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (apply_nonneg p _) (apply_nonneg q _))
        (div_pos hgap hmR)) hR
    have hwt_sum : ∑ i : Fin m, wt i = 1 := by
      simp only [wt, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ gap hmR.ne', add_sub_cancel, div_self hR.ne']
    let c : Fin m → 𝕜 := fun i ↦ ((ε * wt i : ℝ) : 𝕜)
    have hc_norm : ∀ i, ‖c i‖ = ε * wt i := fun i ↦ by
      rw [RCLike.norm_ofReal, abs_of_pos (mul_pos hε (hwt_pos i))]
    have hc_sum : ∑ i : Fin m, ‖c i‖ ≤ ε := by
      have heq : ∑ i : Fin m, ‖c i‖ = ε := by
        simp only [hc_norm, ← Finset.mul_sum, hwt_sum, mul_one]
      exact heq.le
    have hterm : ∀ i : Fin m, ∃ (x : E) (y : F),
        p x < r₁ ∧ q y < r₂ ∧ c i • (x ⊗ₜ[𝕜] y) = a i ⊗ₜ[𝕜] b i := fun i ↦ by
      have hci_pos : 0 < ε * wt i := mul_pos hε (hwt_pos i)
      have hci_ne : c i ≠ 0 := by
        dsimp only [c]
        exact_mod_cast hci_pos.ne'
      set u : E := (c i)⁻¹ • a i
      have hpu_qb : p u * q (b i) < r₁ * r₂ := by
        have hpu : p u = (ε * wt i)⁻¹ * p (a i) := by
          rw [map_smul_eq_mul, norm_inv, hc_norm]
        have hlt : p (a i) * q (b i) < (ε * wt i) * (r₁ * r₂) := by
          have hwtR : wt i * R = p (a i) * q (b i) + gap / m := div_mul_cancel₀ _ hR.ne'
          have hmul : (ε * wt i) * (r₁ * r₂) = wt i * R := by ring
          rw [hmul, hwtR]
          linarith [div_pos hgap hmR]
        rw [hpu, mul_assoc]
        exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hci_pos)).trans_eq
          (inv_mul_cancel_left₀ hci_pos.ne' (r₁ * r₂))
      have hs_ex : ∃ s : ℝ, 0 < s ∧ s * p u < r₁ ∧ s⁻¹ * q (b i) < r₂ := by
        by_cases hpu0 : p u = 0
        · have hs_pos : 0 < q (b i) / r₂ + 1 := by positivity
          refine ⟨q (b i) / r₂ + 1, hs_pos, by simpa [hpu0] using hr₁, ?_⟩
          rw [inv_mul_lt_iff₀ hs_pos]
          have hq := mul_lt_mul_of_pos_right (lt_add_one (q (b i) / r₂)) hr₂
          rw [div_mul_cancel₀ _ hr₂.ne'] at hq
          linarith
        · have hpu_pos : 0 < p u := lt_of_le_of_ne (apply_nonneg p u) (Ne.symm hpu0)
          have hlt : q (b i) / r₂ < r₁ / p u := by
            rw [div_lt_div_iff₀ hr₂ hpu_pos]
            simpa only [mul_comm (q (b i)) (p u)] using hpu_qb
          obtain ⟨s, hs1, hs2⟩ := exists_between hlt
          have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (apply_nonneg q _) hr₂.le) hs1
          refine ⟨s, hs_pos, (lt_div_iff₀ hpu_pos).mp hs2, ?_⟩
          rw [inv_mul_lt_iff₀ hs_pos]
          linarith [(div_lt_iff₀ hr₂).mp hs1]
      obtain ⟨s, hs_pos, hsu, hsv⟩ := hs_ex
      have hs_ne : (s : 𝕜) ≠ 0 := by exact_mod_cast hs_pos.ne'
      refine ⟨(s : 𝕜) • u, (s : 𝕜)⁻¹ • b i, ?_, ?_, ?_⟩
      · simpa [map_smul_eq_mul, abs_of_pos hs_pos] using hsu
      · simpa [map_smul_eq_mul, abs_of_pos hs_pos] using hsv
      · rw [TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
          TensorProduct.smul_tmul', smul_smul, mul_inv_cancel₀ hci_ne, one_smul]
    choose x y hx hy hxy using hterm
    refine ⟨m, c, x, y, hm, ?_, hc_sum, hx, hy⟩
    simpa only [hxy] using hab

/-- Prefix sums of block lengths `m : ℕ → ℕ`. -/
private def blockOffset (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockOffset m k + m k

private lemma blockOffset_strictMono {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) :
    StrictMono (blockOffset m) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_add_of_pos_right (hm k)

private lemma blockOffset_bijective {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) :
    Function.Bijective (fun p : (k : ℕ) × Fin (m k) ↦ blockOffset m p.1 + p.2.val) := by
  have hmono := blockOffset_strictMono hm
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
    dsimp only at heq
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have h1 : blockOffset m k₁ + i₁.val < blockOffset m (k₁ + 1) :=
          Nat.add_lt_add_left i₁.isLt _
        have h2 : blockOffset m (k₁ + 1) ≤ blockOffset m k₂ := hmono.monotone hlt
        omega
      · rfl
      · have h1 : blockOffset m k₂ + i₂.val < blockOffset m (k₂ + 1) :=
          Nat.add_lt_add_left i₂.isLt _
        have h2 : blockOffset m (k₂ + 1) ≤ blockOffset m k₁ := hmono.monotone hgt
        omega
    subst hk
    have hi : i₁ = i₂ := Fin.ext (Nat.add_left_cancel heq)
    subst hi
    rfl
  · intro n
    classical
    have hex : ∃ j : ℕ, n < blockOffset m (j + 1) :=
      ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩
    set k : ℕ := Nat.find hex with hk_eq
    have hk_lt : n < blockOffset m (k + 1) := Nat.find_spec hex
    have hk_le : blockOffset m k ≤ n := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]; exact Nat.zero_le n
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        rw [hj]
        exact Nat.le_of_not_lt (Nat.find_min hex (by omega : j < Nat.find hex))
    refine ⟨⟨k, ⟨n - blockOffset m k, by
      have hsucc : blockOffset m (k + 1) = blockOffset m k + m k := rfl
      omega⟩⟩, ?_⟩
    dsimp only
    omega

/-- Flattening bijection `(Σ k, Fin (m k)) ≃ ℕ` sending `⟨k, i⟩` to `blockOffset m k + i`. -/
private noncomputable def blockEquiv {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) :
    ((k : ℕ) × Fin (m k)) ≃ ℕ :=
  Equiv.ofBijective _ (blockOffset_bijective hm)

private lemma blockEquiv_apply {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (p : (k : ℕ) × Fin (m k)) :
    blockEquiv hm p = blockOffset m p.1 + p.2.val := rfl

private lemma lt_blockOffset_iff {m : ℕ → ℕ} (hm : ∀ k, 0 < m k) (n N : ℕ) :
    n < blockOffset m N ↔ (blockEquiv hm |>.symm n).1 < N := by
  have hmono := blockOffset_strictMono hm
  set p := (blockEquiv hm).symm n with hp
  have hn : n = blockOffset m p.1 + p.2.val := by
    have h := (blockEquiv hm).apply_symm_apply n
    simpa only [← hp, blockEquiv_apply] using h.symm
  rw [hn]
  constructor
  · intro hlt
    by_contra hge
    have hle : blockOffset m N ≤ blockOffset m p.1 := hmono.monotone (Nat.le_of_not_lt hge)
    omega
  · intro hlt
    have h1 : blockOffset m p.1 + p.2.val < blockOffset m (p.1 + 1) :=
      Nat.add_lt_add_left p.2.isLt _
    have h2 : blockOffset m (p.1 + 1) ≤ blockOffset m N := hmono.monotone hlt
    omega

private lemma sum_range_blockOffset {M : Type*} [AddCommMonoid M] {m : ℕ → ℕ} (hm : ∀ k, 0 < m k)
    (f : ((k : ℕ) × Fin (m k)) → M) (N : ℕ) :
    ∑ n ∈ Finset.range (blockOffset m N), f ((blockEquiv hm).symm n) =
      ∑ k ∈ Finset.range N, ∑ i : Fin (m k), f ⟨k, i⟩ := by
  induction N with
  | zero => simp [blockOffset]
  | succ N ih =>
    change ∑ n ∈ Finset.range (blockOffset m N + m N), f ((blockEquiv hm).symm n) = _
    rw [Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : blockOffset m N + i.val = blockEquiv hm ⟨N, i⟩ := rfl
    rw [heq, Equiv.symm_apply_apply]

private lemma sum_range_half_pow_succ_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
  have h : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
  linarith

private lemma seminorm_mono_of_le {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    seminorm hp₁ hq₁ ≤ seminorm hp₂ hq₂ := fun v ↦ by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (continuous_seminorm hp₁ hq₁) (continuous_seminorm hp₂ hq₂)
  | ih a =>
    simp only [seminorm_coe]
    exact Seminorm.projectiveTensor_mono hp hq a.toTensorProduct

private lemma tendsto_zero_of_block_bound {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (hp_mono : Monotone p)
    {m : ℕ → ℕ} (hm : ∀ k, 0 < m k)
    {X : ∀ k, Fin (m k) → E}
    (hX : ∀ k i, p k (X (k + 1) i) < (1 / 2 : ℝ) ^ (k + 1)) :
    Tendsto (fun n ↦ X ((blockEquiv hm).symm n).1 ((blockEquiv hm).symm n).2) atTop (𝓝 0) := by
  rw [hp.tendsto_nhds]
  intro k₀ δ hδ
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 δ hδ)
  let K : ℕ := max k₀ K₀
  rw [eventually_atTop]
  refine ⟨blockOffset m (K + 1), fun n hn ↦ ?_⟩
  rw [sub_zero]
  have hk_ge_symm : K + 1 ≤ ((blockEquiv hm).symm n).1 := by
    by_contra hlt
    exact (Nat.not_lt_of_ge hn) ((lt_blockOffset_iff hm n (K + 1)).mpr (Nat.lt_of_not_ge hlt))
  rcases hidx : (blockEquiv hm).symm n with ⟨k, i⟩
  rw [hidx] at hk_ge_symm
  dsimp only at hk_ge_symm ⊢
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hj_ge_K : K ≤ j := by omega
  have hj_ge_k0 : k₀ ≤ j := (le_max_left k₀ K₀).trans hj_ge_K
  have hj_ge_K0 : K₀ ≤ j := (le_max_right k₀ K₀).trans hj_ge_K
  calc p k₀ (X (j + 1) i) ≤ p j (X (j + 1) i) := hp_mono hj_ge_k0 _
    _ < (1 / 2 : ℝ) ^ (j + 1) := hX j i
    _ < δ := hK₀ j hj_ge_K0

private lemma exists_approx_seq {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q)
    (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ w : ℕ → ProjectiveTensor 𝕜 E F,
      (∀ k, seminorm (hp.continuous_seminorm k) (hq.continuous_seminorm k)
          (u - (w k : CompletedProjectiveTensor 𝕜 E F)) < (1 / 16 : ℝ) ^ (k + 1)) ∧
      Tendsto (fun k ↦ (w k : CompletedProjectiveTensor 𝕜 E F)) atTop (𝓝 u) := by
  let r : ℕ → Seminorm 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
    fun k ↦ seminorm (hp.continuous_seminorm k) (hq.continuous_seminorm k)
  have hr : WithSeminorms r := hp.completedProjectiveTensor_monotone hq hp_mono hq_mono
  have hr_mono : Monotone r := fun i j hij ↦
    seminorm_mono_of_le (hp.continuous_seminorm i) (hp.continuous_seminorm j)
      (hq.continuous_seminorm i) (hq.continuous_seminorm j) (hp_mono hij) (hq_mono hij)
  have happrox : ∀ k : ℕ, ∃ w : ProjectiveTensor 𝕜 E F,
      r k (u - (w : CompletedProjectiveTensor 𝕜 E F)) < (1 / 16 : ℝ) ^ (k + 1) := fun k ↦ by
    have hcont : Continuous (fun v : CompletedProjectiveTensor 𝕜 E F ↦ r k (u - v)) :=
      (hr.continuous_seminorm k).comp (continuous_const.sub continuous_id)
    have hopen : IsOpen {v : CompletedProjectiveTensor 𝕜 E F |
        r k (u - v) < (1 / 16 : ℝ) ^ (k + 1)} :=
      isOpen_lt hcont continuous_const
    have hu_mem : u ∈ {v : CompletedProjectiveTensor 𝕜 E F |
        r k (u - v) < (1 / 16 : ℝ) ^ (k + 1)} := by
      simp
    exact (UniformSpace.Completion.denseRange_coe (α := ProjectiveTensor 𝕜 E F)).exists_mem_open
      hopen ⟨u, hu_mem⟩
  choose w hw using happrox
  refine ⟨w, hw, ?_⟩
  rw [hr.tendsto_nhds]
  intro k₀ δ hδ
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 δ hδ)
  rw [eventually_atTop]
  refine ⟨max k₀ K₀, fun k hk ↦ ?_⟩
  rw [map_sub_rev]
  calc r k₀ (u - (w k : CompletedProjectiveTensor 𝕜 E F))
      ≤ r k (u - (w k : CompletedProjectiveTensor 𝕜 E F)) := hr_mono (le_of_max_le_left hk) _
    _ < (1 / 16 : ℝ) ^ (k + 1) := hw k
    _ < δ := hK₀ k (le_of_max_le_right hk)

private lemma projectiveTensor_sub_lt_of_approx {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q)
    {u : CompletedProjectiveTensor 𝕜 E F} {w : ℕ → ProjectiveTensor 𝕜 E F}
    (hw : ∀ k, seminorm (hp.continuous_seminorm k) (hq.continuous_seminorm k)
      (u - (w k : CompletedProjectiveTensor 𝕜 E F)) < (1 / 16 : ℝ) ^ (k + 1))
    (k : ℕ) :
    ((p k).projectiveTensor (q k)) (w (k + 1) - w k).toTensorProduct <
      (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) := by
  let r : ℕ → Seminorm 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
    fun j ↦ seminorm (hp.continuous_seminorm j) (hq.continuous_seminorm j)
  have hsub : ((w (k + 1) - w k : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) =
      (u - (w k : CompletedProjectiveTensor 𝕜 E F)) -
        (u - (w (k + 1) : CompletedProjectiveTensor 𝕜 E F)) := by
    rw [UniformSpace.Completion.coe_sub]
    abel
  have hpow_le : (1 / 16 : ℝ) ^ (k + 2) ≤ (1 / 16 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (k + 1))
  have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  have hpow_eq : (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) =
      (2 : ℝ) ^ (k + 1) * (1 / 16 : ℝ) ^ (k + 1) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  have hr_step : r k ≤ r (k + 1) :=
    seminorm_mono_of_le (hp.continuous_seminorm k) (hp.continuous_seminorm (k + 1))
      (hq.continuous_seminorm k) (hq.continuous_seminorm (k + 1))
      (hp_mono (Nat.le_succ k)) (hq_mono (Nat.le_succ k))
  calc ((p k).projectiveTensor (q k)) (w (k + 1) - w k).toTensorProduct
      = r k ((w (k + 1) - w k : ProjectiveTensor 𝕜 E F) : CompletedProjectiveTensor 𝕜 E F) :=
          (seminorm_coe _ _ _).symm
    _ = r k ((u - (w k : CompletedProjectiveTensor 𝕜 E F)) -
          (u - (w (k + 1) : CompletedProjectiveTensor 𝕜 E F))) := by rw [hsub]
    _ ≤ r k (u - (w k : CompletedProjectiveTensor 𝕜 E F)) +
          r k (u - (w (k + 1) : CompletedProjectiveTensor 𝕜 E F)) := map_sub_le_add _ _ _
    _ ≤ r k (u - (w k : CompletedProjectiveTensor 𝕜 E F)) +
          r (k + 1) (u - (w (k + 1) : CompletedProjectiveTensor 𝕜 E F)) := by
        gcongr
        exact hr_step _
    _ < (1 / 16 : ℝ) ^ (k + 1) + (1 / 16 : ℝ) ^ (k + 2) := add_lt_add (hw k) (hw (k + 1))
    _ ≤ (1 / 16 : ℝ) ^ (k + 1) + (1 / 16 : ℝ) ^ (k + 1) := by linarith
    _ = 2 * (1 / 16 : ℝ) ^ (k + 1) := by ring
    _ ≤ (2 : ℝ) ^ (k + 1) * (1 / 16 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right htwo_le (by positivity)
    _ = (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) := hpow_eq.symm

end PrivateHelpers

/-! ### Grothendieck series representation theorem -/

section GrothendieckTheorem

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]

/-- **Grothendieck series representation theorem**: every element `u` of the completed projective
tensor product of two Fréchet spaces `E` and `F` over `[RCLike 𝕜]` can be written as a convergent
series `∑' n, c n • tmul 𝕜 E F (x n) (y n)` with `Summable (fun n ↦ ‖c n‖)`,
`Tendsto x atTop (𝓝 0)`, and `Tendsto y atTop (𝓝 0)`. -/
theorem exists_hasSum_tmul_of_frechet (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ (c : ℕ → 𝕜) (x : ℕ → E) (y : ℕ → F),
      Summable (fun n ↦ ‖c n‖) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 0) ∧
      HasSum (fun n ↦ c n • tmul 𝕜 E F (x n) (y n)) u := by
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  obtain ⟨q, hq_mono, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F)
  let r : ℕ → Seminorm 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
    fun k ↦ seminorm (hp.continuous_seminorm k) (hq.continuous_seminorm k)
  have hr : WithSeminorms r := hp.completedProjectiveTensor_monotone hq hp_mono hq_mono
  obtain ⟨w, hw, hw_tendsto⟩ := exists_approx_seq hp hq hp_mono hq_mono u
  let z : ℕ → ProjectiveTensor 𝕜 E F
    | 0 => w 0
    | k + 1 => w (k + 1) - w k
  have hz_sum : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), z k = w N := by
    intro N
    induction N with
    | zero => simp [z]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [z]
  have hz_bound : ∀ k : ℕ, ((p k).projectiveTensor (q k)) (z (k + 1)).toTensorProduct <
      (1 / 2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) :=
    fun k ↦ projectiveTensor_sub_lt_of_approx hp hq hp_mono hq_mono hw k
  let ε : ℕ → ℝ
    | 0 => ((p 0).projectiveTensor (q 0)) (z 0).toTensorProduct + 1
    | k + 1 => (1 / 2 : ℝ) ^ (k + 1)
  let ρ : ℕ → ℝ
    | 0 => 1
    | k + 1 => (1 / 2 : ℝ) ^ (k + 1)
  have hblock : ∀ k : ℕ,
      ∃ (m : ℕ) (c : Fin m → 𝕜) (x : Fin m → E) (y : Fin m → F),
        0 < m ∧
        ∑ i, c i • (x i ⊗ₜ[𝕜] y i) = (z k).toTensorProduct ∧
        ∑ i, ‖c i‖ ≤ ε k ∧
        (∀ i, p (k - 1) (x i) < ρ k) ∧
        (∀ i, q (k - 1) (y i) < ρ k) := fun k ↦ by
    cases k with
    | zero =>
      have hε0 : 0 < ε 0 :=
        add_pos_of_nonneg_of_pos (apply_nonneg ((p 0).projectiveTensor (q 0)) _) zero_lt_one
      have hz0 : ((p 0).projectiveTensor (q 0)) (z 0).toTensorProduct < ε 0 * (1 * 1) := by
        simp only [ε, mul_one]
        linarith
      exact exists_block_decomp (p 0) (q 0) (z 0).toTensorProduct hε0 zero_lt_one zero_lt_one hz0
    | succ k =>
      have hpos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      simpa only [Nat.add_sub_cancel, ε, ρ] using
        exists_block_decomp (p k) (q k) (z (k + 1)).toTensorProduct hpos hpos hpos (hz_bound k)
  choose m C X Y hm_pos hsum_block hnorm_block hp_block hq_block using hblock
  let e := blockEquiv hm_pos
  let c : ℕ → 𝕜 := fun n ↦ C (e.symm n).1 (e.symm n).2
  let x : ℕ → E := fun n ↦ X (e.symm n).1 (e.symm n).2
  let y : ℕ → F := fun n ↦ Y (e.symm n).1 (e.symm n).2
  have hc_sum : Summable (fun n ↦ ‖c n‖) := by
    refine summable_of_sum_range_le (c := ε 0 + 1) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hsub : Finset.range N ⊆ Finset.range (blockOffset m N) :=
      Finset.range_mono ((blockOffset_strictMono hm_pos).id_le N)
    calc ∑ n ∈ Finset.range N, ‖c n‖
        ≤ ∑ n ∈ Finset.range (blockOffset m N), ‖c n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
      _ = ∑ k ∈ Finset.range N, ∑ i : Fin (m k), ‖C k i‖ :=
          sum_range_blockOffset hm_pos (fun a ↦ ‖C a.1 a.2‖) N
      _ ≤ ∑ k ∈ Finset.range N, ε k := Finset.sum_le_sum fun k _ ↦ hnorm_block k
      _ ≤ ε 0 + 1 := by
          cases N with
          | zero =>
            have hε0 : 0 ≤ ε 0 :=
              add_nonneg (apply_nonneg ((p 0).projectiveTensor (q 0)) _) zero_le_one
            simp only [Finset.range_zero, Finset.sum_empty]
            linarith
          | succ M =>
            rw [Finset.sum_range_succ']
            have htail : ∑ k ∈ Finset.range M, ε (k + 1) ≤ 1 := sum_range_half_pow_succ_le M
            linarith
  have hx_tendsto : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_of_block_bound hp hp_mono hm_pos fun k i ↦ by
      simpa only [Nat.add_sub_cancel, ρ] using hp_block (k + 1) i
  have hy_tendsto : Tendsto y atTop (𝓝 0) :=
    tendsto_zero_of_block_bound hq hq_mono hm_pos fun k i ↦ by
      simpa only [Nat.add_sub_cancel, ρ] using hq_block (k + 1) i
  have hterm_summable : Summable (fun n ↦ c n • tmul 𝕜 E F (x n) (y n)) := by
    refine hr.summable_of_summable_seminorm fun k₀ ↦ ?_
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_seminorm_le_of_tendsto_zero (hp.continuous_seminorm k₀)
      hx_tendsto
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_seminorm_le_of_tendsto_zero (hq.continuous_seminorm k₀)
      hy_tendsto
    refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg (r k₀) _) (fun n ↦ ?_)
      (hc_sum.mul_right (M₁ * M₂))
    calc r k₀ (c n • tmul 𝕜 E F (x n) (y n))
        = ‖c n‖ * r k₀ (tmul 𝕜 E F (x n) (y n)) := map_smul_eq_mul _ _ _
      _ ≤ ‖c n‖ * (p k₀ (x n) * q k₀ (y n)) :=
          mul_le_mul_of_nonneg_left (seminorm_tmul_le _ _ _ _) (norm_nonneg _)
      _ ≤ ‖c n‖ * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hM₁ n) (hM₂ n) (apply_nonneg (q k₀) _) hM₁_nn) (norm_nonneg _)
  have hblock_eq : ∀ k : ℕ,
      ∑ i : Fin (m k), C k i • tmul 𝕜 E F (X k i) (Y k i) =
        (z k : CompletedProjectiveTensor 𝕜 E F) := fun k ↦ by
    have hproj : ∑ i : Fin (m k), C k i • ProjectiveTensor.tmul 𝕜 E F (X k i) (Y k i) = z k := by
      apply ProjectiveTensor.ext
      rw [← ProjectiveTensor.equiv_apply, map_sum]
      simpa only [map_smul, ProjectiveTensor.equiv_apply, ProjectiveTensor.tmul_apply] using
        hsum_block k
    rw [← hproj]
    let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)
    change ∑ i : Fin (m k), C k i • ι (ProjectiveTensor.tmul 𝕜 E F (X k i) (Y k i)) =
      ι (∑ i : Fin (m k), C k i • ProjectiveTensor.tmul 𝕜 E F (X k i) (Y k i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range (blockOffset m (N + 1)), c n • tmul 𝕜 E F (x n) (y n) =
        (w N : CompletedProjectiveTensor 𝕜 E F) := fun N ↦ by
    rw [sum_range_blockOffset hm_pos (fun a ↦ C a.1 a.2 • tmul 𝕜 E F (X a.1 a.2) (Y a.1 a.2))
      (N + 1)]
    simp only [hblock_eq]
    rw [← hz_sum N]
    let ι := UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)
    exact (map_sum ι z (Finset.range (N + 1))).symm
  have htsum_tendsto :
      Tendsto (fun N ↦ (w N : CompletedProjectiveTensor 𝕜 E F)) atTop
        (𝓝 (∑' n, c n • tmul 𝕜 E F (x n) (y n))) := by
    have hsub : Tendsto (fun N ↦ blockOffset m (N + 1)) atTop atTop :=
      (blockOffset_strictMono hm_pos).tendsto_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, hpartial] using hterm_summable.hasSum.tendsto_sum_nat.comp hsub
  have heq : ∑' n, c n • tmul 𝕜 E F (x n) (y n) = u :=
    tendsto_nhds_unique htsum_tendsto hw_tendsto
  exact ⟨c, x, y, hc_sum, hx_tendsto, hy_tendsto, heq ▸ hterm_summable.hasSum⟩

/-- Pushforward of Grothendieck's series representation along any continuous linear map
`T : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`. -/
theorem exists_hasSum_map_tmul_of_frechet {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] (T : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G)
    (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ (c : ℕ → 𝕜) (x : ℕ → E) (y : ℕ → F),
      Summable (fun n ↦ ‖c n‖) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 0) ∧
      HasSum (fun n ↦ c n • T (tmul 𝕜 E F (x n) (y n))) (T u) := by
  obtain ⟨c, x, y, hc, hx, hy, hu⟩ := exists_hasSum_tmul_of_frechet u
  refine ⟨c, x, y, hc, hx, hy, ?_⟩
  convert hu.map T.toLinearMap.toAddMonoidHom T.continuous using 1
  · ext n
    exact (map_smul T (c n) (tmul 𝕜 E F (x n) (y n))).symm
  · rfl

/-- Grothendieck series representation for any bilinear map `B : E → F → G` factoring through a
continuous linear map `Φ : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`. -/
theorem exists_hasSum_bilinear_of_frechet {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] (Φ : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G) (B : E → F → G)
    (hΦ : ∀ x y, Φ (tmul 𝕜 E F x y) = B x y) (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ (c : ℕ → 𝕜) (x : ℕ → E) (y : ℕ → F),
      Summable (fun n ↦ ‖c n‖) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto y atTop (𝓝 0) ∧
      HasSum (fun n ↦ c n • B (x n) (y n)) (Φ u) := by
  obtain ⟨c, x, y, hc, hx, hy, hu⟩ := exists_hasSum_map_tmul_of_frechet Φ u
  exact ⟨c, x, y, hc, hx, hy, by simpa only [hΦ] using hu⟩

end GrothendieckTheorem

/-! ### Concrete nontrivial Fréchet witness -/

section Witness

/-- Concrete nontrivial Fréchet witness: on `EuclideanSpace 𝕜 (Fin 2)` over `[RCLike 𝕜]`, there
exists a nonzero element of `CompletedProjectiveTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2))
(EuclideanSpace 𝕜 (Fin 2))` admitting a Grothendieck series representation. -/
theorem exists_hasSum_tmul_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ u : CompletedProjectiveTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧
      ∃ (c : ℕ → 𝕜) (x y : ℕ → EuclideanSpace 𝕜 (Fin 2)),
        Summable (fun n ↦ ‖c n‖) ∧
        Tendsto x atTop (𝓝 0) ∧
        Tendsto y atTop (𝓝 0) ∧
        HasSum (fun n ↦ c n • tmul 𝕜 (EuclideanSpace 𝕜 (Fin 2))
          (EuclideanSpace 𝕜 (Fin 2)) (x n) (y n)) u := by
  have : IsFrechetSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := IsFrechetSpace.of_normed
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u : CompletedProjectiveTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
    tmul 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) e₀ e₀
  have hu_ne : u ≠ 0 := by
    intro h0
    let nrm := normSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin 2))
    have hcont : Continuous nrm := continuous_norm
    have hval := congr_arg (seminorm hcont hcont) h0
    rw [seminorm_tmul, map_zero] at hval
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [nrm, he₀] at hval
  exact ⟨u, hu_ne, exists_hasSum_tmul_of_frechet u⟩

end Witness

end LocallyConvex.CompletedProjectiveTensor
