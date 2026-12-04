/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.Approximation.L2SamplingWidth.WeightedLeastSquares
import PaperLib.Analysis.Matrix.SpectralPartition.Subsampling
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Hilbert-Space $L_2$ Sampling Theorem ($r = 2$) and Sharpness

This module proves the Hilbert-space ($r = 2$) $L_2(\mu)$ sampling theorem of Dolbeault, Krieg,
and Ullrich for `n ≥ 1` (Krieg–Ullrich / Dolbeault–Krieg–Ullrich) as a `@[megatheorem_corollary]`
of Srivastava's Kadison–Singer spectral partition theorem (`Matrix.srivastava_spectral_partition`),
together with its nonlinear sampling corollary and unconditional Euclidean and $\ell_2(\mathbb{N})$
sharpness results under standard Lean axioms.

Given a separable Hilbert space `H` satisfying `FunctionSpaceL2 𝕜 H D μ` on an arbitrary nonempty
measurable space `(D, μ)` (without assuming `σ`-finiteness) and `∑' k, a_k^2 < ∞`, the canonical
embedding `ι : H →L[𝕜] Lp 𝕜 2 μ` is compact
(`ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue`) and admits a countable Schmidt
singular value decomposition (`IsCompactOperator.exists_orthonormal_hasSum_rankOne`). Separability
of `LinearMap.ker ι` produces a single measurable `μ`-null exceptional set outside which pointwise
evaluation agrees with the Schmidt expansion for all `f : H` simultaneously. Partitioning the
singular indices at `2 * m` into coarse (`S₁`), subsampled (`S₂`), and integrable tail (`η`)
blocks, applying two-block Matrix Chernoff discretization
(`MeasureTheory.exists_twoBlock_matrixChernoff_discretization`), iterated two-block spectral
subsampling (`Matrix.exists_subset_two_block_quadForm_rclike`), and weighted least-squares
recovery (`MeasureTheory.linearSamplingWidth_le_of_weightedLeastSquares`), and absorbing the
constant `9` into `q = 81` via rank rescaling `m = 81 * n` yields the universal oversampling bound
`b * n`.

## Main declarations

* `MeasureTheory.hilbertDKU_linearSamplingWidth_le`: `@[megatheorem_corollary]` bound on
  `linearSamplingWidth 𝕜 H D μ (b * n)` for `n ≥ 1` on separable Hilbert spaces `H` with
  `FunctionSpaceL2 𝕜 H D μ` and square-summable linear widths.
* `MeasureTheory.hilbertDKU_samplingWidth_le`: `@[megatheorem_corollary]` counterpart for the
  nonlinear sampling width `samplingWidth 𝕜 H D μ (b * n)`.
* `MeasureTheory.hilbertDKU_euclideanSpace_le`: unconditional proof under standard Lean axioms of
  the `r = 2` inequality on `EuclideanSpace ℝ (Fin d)` for all `d : ℕ`, `2 ≤ b`, and `1 ≤ n`.
* `MeasureTheory.not_hilbertDKU_of_le_one`: unconditional counterexample under standard Lean axioms
  on `EuclideanSpace ℝ (Fin 3)` at `n = 2` showing strict failure for `b ≤ 1`.
* `MeasureTheory.not_summable_linearWidth_sq_lpTwoNat`: unconditional divergence witness under
  standard Lean axioms on `lp (fun _ : ℕ ↦ ℝ) 2` over `(ℕ, Measure.count)`.
-/

public section

open Filter TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Subsampled Quadratic-Form Bridge and Rank-Rescaling Helpers -/

section SubsamplingAndRescalingHelpers

private lemma sum_finset_reindexed {α β : Type*} [AddCommMonoid β] (J : Finset α)
    (eJ : Fin J.card ≃ {i : α // i ∈ J}) (g : α → β) :
    (∑ s : Fin J.card, g (eJ s).1) = ∑ i ∈ J, g i := by
  rw [eJ.sum_comp (fun x : {i : α // i ∈ J} ↦ g x.1), Finset.sum_coe_sort J g]

private lemma sum_norm_sq_cons_zero {𝕜 : Type*} [RCLike 𝕜] {d₂ : ℕ} (c : Fin d₂ → 𝕜) :
    (∑ b : Fin (d₂ + 1), ‖(Fin.cons (0 : 𝕜) c : Fin (d₂ + 1) → 𝕜) b‖ ^ 2) =
      ∑ j : Fin d₂, ‖c j‖ ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp

private lemma sum_norm_sq_single_zero_one {𝕜 : Type*} [RCLike 𝕜] (d₂ : ℕ) :
    (∑ b : Fin (d₂ + 1),
      ‖(Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜) : Fin (d₂ + 1) → 𝕜) b‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single (0 : Fin (d₂ + 1))]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ _))

private lemma linearSamplingWidth_le_of_subsampled_quadForm
    {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ]
    {B_err : ℝ} (hB_pos : 0 < B_err) {k_bud r₁ d₂ K N : ℕ} (hN_pos : 0 < N)
    {φ : Fin r₁ → Lp 𝕜 2 μ} {φ_fn : Fin r₁ → D → 𝕜} (hφ_orth : Orthonormal 𝕜 φ)
    {ψ_fn : Fin d₂ → D → 𝕜} {γ : Fin d₂ → ℝ} {η ρ : D → ℝ} {E_bad : Set D}
    {coeff : F → Fin d₂ → 𝕜}
    (hf_props : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ≤ B_err ∧
      (∑ j : Fin d₂, ‖coeff f j‖ ^ 2 ≤ B_err ^ 2) ∧
      (∀ x : D, x ∉ E_bad →
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x -
            ∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
                φ_fn a x‖ ^ 2 ≤
          2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)‖ ^ 2 + 2 * η x))
    {y : Fin N → D} {u : Fin N → Fin r₁ → 𝕜} {w : Fin N → Fin (d₂ + 1) → 𝕜}
    (hy_reg : ∀ i : Fin N, y i ∉ E_bad ∧ 0 < ρ (y i))
    (hu_quad : ∀ (i : Fin N) (z₁ : Fin r₁ → 𝕜),
      ‖star (u i) ⬝ᵥ z₁‖ ^ 2 =
        ((N : ℝ) * ρ (y i))⁻¹ * ‖∑ a : Fin r₁, z₁ a * φ_fn a (y i)‖ ^ 2)
    (hw_zero : ∀ i : Fin N,
      ‖star (w i) ⬝ᵥ (Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜) : Fin (d₂ + 1) → 𝕜)‖ ^ 2 =
        ((N : ℝ) * ρ (y i))⁻¹ * (η (y i) / (2 * B_err ^ 2)))
    (hw_tail : ∀ (i : Fin N) (c : Fin d₂ → 𝕜),
      ‖star (w i) ⬝ᵥ (Fin.cons (0 : 𝕜) c : Fin (d₂ + 1) → 𝕜)‖ ^ 2 =
        ((N : ℝ) * ρ (y i))⁻¹ * ((1 / 2 : ℝ) * ‖∑ j : Fin d₂, c j * (γ j • ψ_fn j (y i))‖ ^ 2))
    {J : Finset (Fin N)} (hJ_card : J.card ≤ k_bud)
    (hJ_lo : ∀ z₁ : Fin r₁ → 𝕜,
      (1 / 2 : ℝ) * ∑ a : Fin r₁, ‖z₁ a‖ ^ 2 ≤ (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (u i) ⬝ᵥ z₁‖ ^ 2)
    (hJ_hi : ∀ z₂ : Fin (d₂ + 1) → 𝕜,
      (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ z₂‖ ^ 2 ≤ 5 * ∑ b : Fin (d₂ + 1), ‖z₂ b‖ ^ 2) :
    linearSamplingWidth 𝕜 F D μ k_bud ≤ 9 * B_err := by
  set E_bound : ℝ := B_err ^ 2
  have hE_pos : 0 < E_bound := by positivity
  let eJ : Fin J.card ≃ {i : Fin N // i ∈ J} := J.equivFin.symm
  let x_sub : Fin J.card → D := fun s ↦ y (eJ s).1
  let lam_sub : Fin J.card → ℝ := fun s ↦ (2 ^ K : ℝ) * ((N : ℝ) * ρ (y (eJ s).1))⁻¹
  have hlam_nn : ∀ s : Fin J.card, 0 ≤ lam_sub s := fun s ↦ by
    have hρ_pos : 0 < ρ (y (eJ s).1) := (hy_reg (eJ s).1).2
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    exact mul_nonneg (by positivity) (inv_nonneg.mpr (mul_pos hN_r hρ_pos).le)
  have hframe_sub : ∀ z : Fin r₁ → 𝕜,
      (1 / 2 : ℝ) * ∑ a : Fin r₁, ‖z a‖ ^ 2 ≤
        ∑ s : Fin J.card, lam_sub s * ‖∑ a : Fin r₁, z a * φ_fn a (x_sub s)‖ ^ 2 := by
    intro z
    have hterm : ∀ s : Fin J.card,
        lam_sub s * ‖∑ a : Fin r₁, z a * φ_fn a (x_sub s)‖ ^ 2 =
          (2 ^ K : ℝ) * ‖star (u (eJ s).1) ⬝ᵥ z‖ ^ 2 := fun s ↦ by
      dsimp [lam_sub, x_sub]
      rw [hu_quad (eJ s).1 z, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_finset_reindexed J eJ (fun i ↦ ‖star (u i) ⬝ᵥ z‖ ^ 2)]
    exact hJ_lo z
  refine (antitone_linearSamplingWidth hJ_card).trans ?_
  refine linearSamplingWidth_le_of_weightedLeastSquares hφ_orth φ_fn x_sub hlam_nn
    (by norm_num : (0 : ℝ) < 1 / 2) hframe_sub (by positivity) fun f hf ↦ ?_
  obtain ⟨hf_coarse, hf_coeff, hf_pt⟩ := hf_props f hf
  have hcoarse_sq :
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ^ 2 ≤
        B_err ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hf_coarse 2
  set v_tail : Fin (d₂ + 1) → 𝕜 := Fin.cons (0 : 𝕜) (coeff f)
  set v_zero : Fin (d₂ + 1) → 𝕜 := Pi.single (0 : Fin (d₂ + 1)) (1 : 𝕜)
  have hpt_sub : ∀ s : Fin J.card,
      lam_sub s *
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x_sub s) -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
              φ_fn a (x_sub s)‖ ^ 2 ≤
        4 * ((2 ^ K : ℝ) * ‖star (w (eJ s).1) ⬝ᵥ v_tail‖ ^ 2) +
          (4 * E_bound) * ((2 ^ K : ℝ) * ‖star (w (eJ s).1) ⬝ᵥ v_zero‖ ^ 2) := by
    intro s
    have hx_not_bad : x_sub s ∉ E_bad := (hy_reg (eJ s).1).1
    have h1 := mul_le_mul_of_nonneg_left (hf_pt (x_sub s) hx_not_bad) (hlam_nn s)
    have heq1 : lam_sub s * (2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j (x_sub s))‖ ^ 2) =
        4 * ((2 ^ K : ℝ) * ‖star (w (eJ s).1) ⬝ᵥ v_tail‖ ^ 2) := by
      dsimp [lam_sub, x_sub, v_tail]
      rw [hw_tail (eJ s).1 (coeff f)]
      ring
    have heq2 : lam_sub s * (2 * η (x_sub s)) =
        (4 * E_bound) * ((2 ^ K : ℝ) * ‖star (w (eJ s).1) ⬝ᵥ v_zero‖ ^ 2) := by
      dsimp [lam_sub, x_sub, v_zero]
      rw [hw_zero (eJ s).1]
      field_simp [hE_pos.ne']
      ring
    linarith
  have hsum_alias :
      ∑ s : Fin J.card, lam_sub s *
        ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x_sub s) -
          ∑ a : Fin r₁,
            ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
              φ_fn a (x_sub s)‖ ^ 2 ≤
        40 * B_err ^ 2 := by
    have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hpt_sub s
    rw [Finset.sum_add_distrib] at hsum_le
    simp_rw [← Finset.mul_sum] at hsum_le
    rw [sum_finset_reindexed J eJ (fun i ↦ ‖star (w i) ⬝ᵥ v_tail‖ ^ 2),
      sum_finset_reindexed J eJ (fun i ↦ ‖star (w i) ⬝ᵥ v_zero‖ ^ 2)] at hsum_le
    have hhi_tail : (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_tail‖ ^ 2 ≤ 5 * B_err ^ 2 := by
      calc (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_tail‖ ^ 2
          ≤ 5 * ∑ b : Fin (d₂ + 1), ‖v_tail b‖ ^ 2 := hJ_hi v_tail
        _ = 5 * ∑ j : Fin d₂, ‖coeff f j‖ ^ 2 := by rw [sum_norm_sq_cons_zero]
        _ ≤ 5 * B_err ^ 2 := mul_le_mul_of_nonneg_left hf_coeff (by positivity)
    have hhi_zero : (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_zero‖ ^ 2 ≤ 5 := by
      calc (2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_zero‖ ^ 2
          ≤ 5 * ∑ b : Fin (d₂ + 1), ‖v_zero b‖ ^ 2 := hJ_hi v_zero
        _ = 5 := by rw [sum_norm_sq_single_zero_one, mul_one]
    have hE_mul : (4 * E_bound) * ((2 ^ K : ℝ) * ∑ i ∈ J, ‖star (w i) ⬝ᵥ v_zero‖ ^ 2) ≤
        20 * B_err ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hhi_zero (by positivity : 0 ≤ 4 * E_bound)
      dsimp [E_bound] at hm1
      linarith
    linarith
  have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 := by norm_num
  rw [hinv2]
  linarith

private lemma tsum_shift_le_of_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hsum : Summable f)
    (s : ℕ) : Summable (fun k : ℕ ↦ f (s + k)) ∧ (∑' k : ℕ, f (s + k)) ≤ ∑' k : ℕ, f k := by
  have h1 : (fun k : ℕ ↦ f (k + s)) = fun k : ℕ ↦ f (s + k) := by
    ext k
    rw [add_comm]
  have hsum_s : Summable (fun k : ℕ ↦ f (s + k)) := h1 ▸ (_root_.summable_nat_add_iff s).mpr hsum
  refine ⟨hsum_s, ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add s
  have hfin_nn : 0 ≤ ∑ i ∈ Finset.range s, f i := Finset.sum_nonneg fun i _ ↦ hf i
  have htsum_eq : (∑' k : ℕ, f (k + s)) = ∑' k : ℕ, f (s + k) := tsum_congr fun k ↦ by rw [add_comm]
  linarith

end SubsamplingAndRescalingHelpers

/-! ### 2. Schmidt SVD Decomposition, Spectral Partition, and Pointwise Tail Envelope -/

section SchmidtDecomposition

private lemma lintegral_ofReal_norm_sq_eq_one {𝕜 : Type*} {D : Type*} [RCLike 𝕜]
    [MeasurableSpace D] {μ : Measure D} {g : Lp 𝕜 2 μ} (hg : ‖g‖ = 1) {g_fn : D → 𝕜}
    (hg_meas : Measurable g_fn) (hg_ae : (g : D → 𝕜) =ᵐ[μ] g_fn) :
    ∫⁻ x : D, ENNReal.ofReal (‖g_fn x‖ ^ 2) ∂μ = 1 := by
  have h_elp : eLpNorm g_fn 2 μ = 1 := by
    rw [← eLpNorm_congr_ae hg_ae, ← Lp.eNorm_def, ← ofReal_norm, hg, ENNReal.ofReal_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg_meas.aestronglyMeasurable, ENNReal.toReal_ofNat] at h_elp
  have h_lint : ∫⁻ x : D, ‖g_fn x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    calc ∫⁻ x : D, ‖g_fn x‖ₑ ^ (2 : ℝ) ∂μ
        = ((∫⁻ x : D, ‖g_fn x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      _ = 1 := by rw [h_elp, ENNReal.one_rpow]
  refine (lintegral_congr fun x ↦ ?_).trans h_lint
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

private lemma finset_sum_sq_le_tsum_decreasingRearrangement_sq {κ : Type*} {s : κ → ℝ}
    (hs_pos : ∀ i, 0 < s i) (hs_bdd : BddAbove (Set.range s))
    {a : ℕ → ℝ} (ha_eq : ∀ k : ℕ, a k = TauCeti.decreasingRearrangement s k)
    (hsum_a : Summable (fun k : ℕ ↦ a k ^ 2)) (F : Finset κ) :
    ∑ i ∈ F, s i ^ 2 ≤ ∑' k : ℕ, a k ^ 2 := by
  classical
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let f : Fin F.card → ℝ := fun k ↦ s (eF k)
  let σ := Tuple.sortDesc f
  let g : Fin F.card ↪ κ :=
    σ.toEmbedding.trans (eF.toEmbedding.trans (Function.Embedding.subtype _))
  have hgk (k : Fin F.card) : g k = (eF (σ k) : κ) := by simp [g]
  have hg : Antitone (s ∘ g) := Tuple.antitone_sortDesc f
  have hle (k : Fin F.card) : s (g k) ≤ a k.1 := by
    rw [ha_eq]
    apply TauCeti.le_decreasingRearrangement hs_bdd (s := (Finset.Iic k).map g)
    · simp
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact hg (Finset.mem_Iic.mp hj)
  have hsq (k : Fin F.card) : s (g k) ^ 2 ≤ a k.1 ^ 2 :=
    pow_le_pow_left₀ (hs_pos _).le (hle k) 2
  calc ∑ i ∈ F, s i ^ 2
      = ∑ k : Fin F.card, s (g k) ^ 2 := by
        rw [← Finset.sum_coe_sort F, ← eF.sum_comp, ← Equiv.sum_comp σ]
        simp only [hgk]
    _ ≤ ∑ k : Fin F.card, a k.1 ^ 2 := Finset.sum_le_sum fun k _ ↦ hsq k
    _ = ∑ k ∈ Finset.range F.card, a k ^ 2 := Fin.sum_univ_eq_sum_range (fun k ↦ a k ^ 2) _
    _ ≤ ∑' k : ℕ, a k ^ 2 := hsum_a.sum_le_tsum (Finset.range F.card) fun _ _ ↦ sq_nonneg _

private lemma exists_coarse_finset_and_tail_bound {κ : Type*} [Nonempty κ] {s : κ → ℝ}
    (hs_pos : ∀ i, 0 < s i) (hs_tend : Tendsto s cofinite (𝓝 0))
    {a : ℕ → ℝ} (ha_eq : ∀ k : ℕ, a k = TauCeti.decreasingRearrangement s k)
    (hsum_a : Summable (fun k : ℕ ↦ a k ^ 2)) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun i : κ ↦ s i ^ 2) ∧
      ∃ S₁ : Finset κ, 1 ≤ S₁.card ∧ S₁.card ≤ 2 * m ∧
        (∀ i ∉ S₁, s i ≤ a (2 * m)) ∧
        ∑' i : {i : κ // i ∉ S₁}, s i.1 ^ 2 ≤ ∑' k : ℕ, a (2 * m + k) ^ 2 := by
  classical
  have hs_bdd : BddAbove (Set.range s) := hs_tend.bddAbove_range_of_cofinite
  have hsum_s : Summable (fun i : κ ↦ s i ^ 2) :=
    summable_of_sum_le (fun i ↦ sq_nonneg (s i))
      (finset_sum_sq_le_tsum_decreasingRearrangement_sq hs_pos hs_bdd ha_eq hsum_a)
  refine ⟨hsum_s, ?_⟩
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    (ha_eq k).symm ▸ TauCeti.decreasingRearrangement_nonneg k
  let T_gt : Finset κ := (TauCeti.finite_setOf_decreasingRearrangement_lt hs_bdd (2 * m)).toFinset
  have hT_gt_mem (i : κ) : i ∈ T_gt ↔ a (2 * m) < s i := by
    simp [T_gt, ha_eq]
  have hT_gt_card : T_gt.card ≤ 2 * m :=
    TauCeti.card_le_of_forall_decreasingRearrangement_lt hs_bdd fun i hi ↦ by
      simpa only [← ha_eq] using (hT_gt_mem i).mp hi
  rcases eq_or_lt_of_le (ha_nn (2 * m)) with ha0 | ha_pos
  · have h_all : ∀ i : κ, i ∈ T_gt := fun i ↦ (hT_gt_mem i).mpr (ha0 ▸ hs_pos i)
    have hne : T_gt.Nonempty := ⟨Classical.arbitrary κ, h_all _⟩
    refine ⟨T_gt, Finset.one_le_card.mpr hne, hT_gt_card, fun i hi ↦ False.elim (hi (h_all i)), ?_⟩
    have hemp : IsEmpty {i : κ // i ∉ T_gt} := ⟨fun x ↦ x.2 (h_all x.1)⟩
    rw [tsum_empty]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  · have hfin_ge : {i : κ | a (2 * m) ≤ s i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hs_tend.eventually_lt_const ha_pos
    let T_ge : Finset κ := hfin_ge.toFinset
    have hT_ge_mem (i : κ) : i ∈ T_ge ↔ a (2 * m) ≤ s i := hfin_ge.mem_toFinset
    have hsub : T_gt ⊆ T_ge := fun i hi ↦ (hT_ge_mem i).mpr ((hT_gt_mem i).mp hi).le
    have hT_ge_card : 2 * m + 1 ≤ T_ge.card := by
      by_contra! hlt
      have hcard_le : T_ge.card ≤ 2 * m := by omega
      have hfin_half : {i : κ | a (2 * m) / 2 ≤ s i}.Finite := by
        simpa only [Filter.eventually_cofinite, not_lt] using
          hs_tend.eventually_lt_const (half_pos ha_pos)
      let T_half : Finset κ := hfin_half.toFinset
      let C_set : Finset ℝ := insert (a (2 * m) / 2) ((T_half \ T_ge).image s)
      have hC_ne : C_set.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
      let M : ℝ := C_set.max' hC_ne
      have hM_nn : 0 ≤ M :=
        (half_pos ha_pos).le.trans (Finset.le_max' C_set _ (Finset.mem_insert_self _ _))
      have hM_lt : M < a (2 * m) := by
        refine (Finset.max'_lt_iff C_set hC_ne).mpr fun y hy ↦ ?_
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact half_lt_self ha_pos
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact lt_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hi).2 ((hT_ge_mem i).mpr hge)
      have hle_M : ∀ i ∉ T_ge, s i ≤ M := by
        intro i hi
        by_cases hh : a (2 * m) / 2 ≤ s i
        · have him : s i ∈ C_set := Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨i, Finset.mem_sdiff.mpr ⟨hfin_half.mem_toFinset.mpr hh, hi⟩, rfl⟩)
          exact Finset.le_max' C_set _ him
        · exact (not_le.mp hh).le.trans (Finset.le_max' C_set _ (Finset.mem_insert_self _ _))
      have ha_le_M : a (2 * m) ≤ M := by
        rw [ha_eq]
        exact TauCeti.decreasingRearrangement_le_of_card_le hM_nn hcard_le hle_M
      linarith
    have hdiff_le : 2 * m - T_gt.card ≤ (T_ge \ T_gt).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨E_add, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hdiff_le
    let S₁ : Finset κ := T_gt ∪ E_add
    have hdisj_add : Disjoint T_gt E_add :=
      Finset.disjoint_left.mpr fun _ hi hE ↦ (Finset.mem_sdiff.mp (hE_sub hE)).2 hi
    have hS₁_card : S₁.card = 2 * m := by
      rw [Finset.card_union_of_disjoint hdisj_add, hE_card]
      omega
    have hS₁_sub_ge : S₁ ⊆ T_ge := Finset.union_subset hsub (hE_sub.trans Finset.sdiff_subset)
    have hS₁_ge : ∀ i ∈ S₁, a (2 * m) ≤ s i := fun i hi ↦ (hT_ge_mem i).mp (hS₁_sub_ge hi)
    have hS₁_le : ∀ i ∉ S₁, s i ≤ a (2 * m) := fun i hi ↦
      not_lt.mp fun hgt ↦ hi (Finset.mem_union_left E_add ((hT_gt_mem i).mpr hgt))
    have hshift : Summable (fun k : ℕ ↦ a (2 * m + k) ^ 2) :=
      (tsum_shift_le_of_nonneg (fun k ↦ sq_nonneg (a k)) hsum_a (2 * m)).1
    have htail_le : ∑' i : {i : κ // i ∉ S₁}, s i.1 ^ 2 ≤ ∑' k : ℕ, a (2 * m + k) ^ 2 := by
      refine Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ ?_
      let F_κ : Finset κ := F.map (Function.Embedding.subtype _)
      have hdisj_FS : Disjoint F_κ S₁ := Finset.disjoint_left.mpr fun i hiF hiS ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hiF
        exact x.2 hiS
      let eF : Fin F_κ.card ≃ F_κ := (Fintype.equivFinOfCardEq (Fintype.card_coe F_κ)).symm
      let f : Fin F_κ.card → ℝ := fun k ↦ s (eF k)
      let σ := Tuple.sortDesc f
      let g : Fin F_κ.card ↪ κ :=
        σ.toEmbedding.trans (eF.toEmbedding.trans (Function.Embedding.subtype _))
      have hgk (k : Fin F_κ.card) : g k = (eF (σ k) : κ) := by simp [g]
      have hg_ant : Antitone (s ∘ g) := Tuple.antitone_sortDesc f
      have hg_mem (k : Fin F_κ.card) : g k ∈ F_κ := by
        rw [hgk]; exact (eF (σ k)).2
      have hle_shift (k : Fin F_κ.card) : s (g k) ≤ a (2 * m + k.1) := by
        let U_k : Finset κ := (Finset.Iic k).map g ∪ S₁
        have hdisj_U : Disjoint ((Finset.Iic k).map g) S₁ :=
          hdisj_FS.mono_left fun i hi ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
            exact hg_mem j
        have hU_card : U_k.card = (2 * m + k.1) + 1 := by
          rw [Finset.card_union_of_disjoint hdisj_U, Finset.card_map, Fin.card_Iic, hS₁_card]
          ring
        rw [ha_eq]
        refine TauCeti.le_decreasingRearrangement hs_bdd hU_card fun i hi ↦ ?_
        rcases Finset.mem_union.mp hi with hiL | hiR
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hiL
          exact hg_ant (Finset.mem_Iic.mp hj)
        · have hg_not_S : g k ∉ S₁ := Finset.disjoint_left.mp hdisj_FS (hg_mem k)
          exact (hS₁_le (g k) hg_not_S).trans (hS₁_ge i hiR)
      have hF_eq_sum : ∑ x ∈ F, s x.1 ^ 2 = ∑ i ∈ F_κ, s i ^ 2 := by
        rw [Finset.sum_map]; rfl
      calc ∑ x ∈ F, s x.1 ^ 2
          = ∑ i ∈ F_κ, s i ^ 2 := hF_eq_sum
        _ = ∑ k : Fin F_κ.card, s (g k) ^ 2 := by
            rw [← Finset.sum_coe_sort F_κ, ← eF.sum_comp, ← Equiv.sum_comp σ]
            simp only [hgk]
        _ ≤ ∑ k : Fin F_κ.card, a (2 * m + k.1) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hs_pos _).le (hle_shift k) 2
        _ = ∑ k ∈ Finset.range F_κ.card, a (2 * m + k) ^ 2 :=
            Fin.sum_univ_eq_sum_range (fun k ↦ a (2 * m + k) ^ 2) _
        _ ≤ ∑' k : ℕ, a (2 * m + k) ^ 2 := hshift.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    exact ⟨S₁, by omega, by omega, hS₁_le, htail_le⟩

private lemma exists_hilbert_schmidt_decomposition
    {𝕜 : Type*} {H : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [SeparableSpace H]
    [MeasurableSpace D] (μ : Measure D) [FunctionSpaceL2 𝕜 H D μ]
    {m : ℕ} (hm : 1 ≤ m) (hsum : Summable (fun k : ℕ ↦ linearWidth 𝕜 H D μ (m + k) ^ 2))
    {ε : ℝ} (hε : 0 < ε)
    {κ : Type*} [Countable κ] [Nonempty κ]
    {e : κ → H} {ψ_lp : κ → Lp 𝕜 2 μ} {s : κ → ℝ}
    (he_orth : Orthonormal 𝕜 e) (hψ_orth : Orthonormal 𝕜 ψ_lp)
    (hs_pos : ∀ i : κ, 0 < s i) (hs_tend : Tendsto s cofinite (𝓝 0))
    (hι_sum : HasSum (fun i : κ ↦ (s i : 𝕜) • rankOne 𝕜 (ψ_lp i) (e i))
      (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ)))
    (hsing : ∀ k : ℕ,
      ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ)).singularValue k : ℝ) =
        TauCeti.decreasingRearrangement s k) :
    let B_err : ℝ :=
      ((m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (m + k) ^ 2) ^ (1 / 2 : ℝ) + ε
    ∃ (r₁ d₂ : ℕ) (φ : Fin r₁ → Lp 𝕜 2 μ) (φ_fn : Fin r₁ → D → 𝕜)
      (ψ : Fin d₂ → Lp 𝕜 2 μ) (ψ_fn : Fin d₂ → D → 𝕜)
      (γ : Fin d₂ → ℝ) (η : D → ℝ) (E_bad : Set D) (coeff : H → Fin d₂ → 𝕜),
      1 ≤ r₁ ∧ r₁ ≤ 2 * m ∧
      Orthonormal 𝕜 φ ∧ (∀ a : Fin r₁, Measurable (φ_fn a)) ∧
      (∀ a : Fin r₁, (φ a : D → 𝕜) =ᵐ[μ] φ_fn a) ∧
      Orthonormal 𝕜 ψ ∧ (∀ j : Fin d₂, Measurable (ψ_fn j)) ∧
      (∀ j : Fin d₂, (ψ j : D → 𝕜) =ᵐ[μ] ψ_fn j) ∧
      (∀ j : Fin d₂, 0 ≤ γ j) ∧ (∀ j : Fin d₂, γ j ≤ 1) ∧
      (∑ j : Fin d₂, γ j ^ 2 ≤ (2 * m : ℝ)) ∧
      Measurable η ∧ (∀ x : D, 0 ≤ η x) ∧ Integrable η μ ∧
      (∫ x : D, η x ∂μ ≤ B_err ^ 2) ∧
      MeasurableSet E_bad ∧ μ E_bad = 0 ∧
      (∀ f : H, ‖f‖ ≤ 1 →
        ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
            ∑ a : Fin r₁,
              ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 • φ a‖ ≤
          B_err ∧
        (∑ j : Fin d₂, ‖coeff f j‖ ^ 2 ≤ B_err ^ 2) ∧
        (∀ x : D, x ∉ E_bad →
          ‖FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f x -
              ∑ a : Fin r₁,
                ⟪φ a, FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f⟫_𝕜 *
                  φ_fn a x‖ ^ 2 ≤
            2 * ‖∑ j : Fin d₂, coeff f j * (γ j • ψ_fn j x)‖ ^ 2 + 2 * η x)) := by
  classical
  intro B_err
  set ι : H →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ)
  let a : ℕ → ℝ := fun k ↦ linearWidth 𝕜 H D μ k
  have ha_eq : ∀ k : ℕ, a k = TauCeti.decreasingRearrangement s k := fun k ↦
    (linearWidth_eq_singularValue (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) k).trans (hsing k)
  have hsum_full : Summable (fun k : ℕ ↦ a k ^ 2) := by
    have h1 : Summable (fun k : ℕ ↦ a (k + m) ^ 2) := by
      simpa only [add_comm] using hsum
    exact (_root_.summable_nat_add_iff m).mp h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hSm_nn : 0 ≤ ((m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) (tsum_nonneg fun _ ↦ sq_nonneg _)) _
  have hB_pos : 0 < B_err := add_pos_of_nonneg_of_pos hSm_nn hε
  have ha_2m_le_Sm : a (2 * m) ≤ ((m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2) ^ (1 / 2 : ℝ) := by
    have hterm : ∀ k ∈ Finset.range m, a (2 * m) ^ 2 ≤ a (m + k) ^ 2 := fun k hk ↦ by
      have hk_lt : k < m := Finset.mem_range.mp hk
      exact pow_le_pow_left₀ (linearWidth_nonneg _) (antitone_linearWidth (by omega)) 2
    have hsum_range : (m : ℝ) * a (2 * m) ^ 2 ≤ ∑' k : ℕ, a (m + k) ^ 2 := by
      have h1 := (Finset.sum_le_sum hterm).trans
        (hsum.sum_le_tsum (Finset.range m) fun _ _ ↦ sq_nonneg _)
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
    have hsq_le : a (2 * m) ^ 2 ≤ (m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2 := by
      calc a (2 * m) ^ 2 = (m : ℝ)⁻¹ * ((m : ℝ) * a (2 * m) ^ 2) := by
            rw [inv_mul_cancel_left₀ hm_pos.ne']
        _ ≤ (m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_range (inv_nonneg.mpr hm_pos.le)
    calc a (2 * m)
        = (a (2 * m) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (a (2 * m)) 2,
            ← Real.rpow_mul (show 0 ≤ a (2 * m) from linearWidth_nonneg _)]
          norm_num
      _ ≤ ((m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num)
  have ha_2m_lt_B : a (2 * m) < B_err := ha_2m_le_Sm.trans_lt (lt_add_of_pos_right _ hε)
  have hι_eval : ∀ j : κ, ι (e j) = (s j : 𝕜) • ψ_lp j := fun j ↦ by
    have hsum_j := (ContinuousLinearMap.apply 𝕜 (Lp 𝕜 2 μ) (e j)).hasSum hι_sum
    simp_rw [ContinuousLinearMap.apply_apply] at hsum_j
    have heq_j : (fun i : κ ↦ ((s i : 𝕜) • rankOne 𝕜 (ψ_lp i) (e i)) (e j)) =
        fun i : κ ↦ if i = j then (s j : 𝕜) • ψ_lp j else 0 := funext fun i ↦ by
      simp only [smul_apply, rankOne_apply, orthonormal_iff_ite.mp he_orth i j]
      split_ifs with h
      · subst h; simp
      · simp
    rw [heq_j] at hsum_j
    exact hsum_j.unique (hasSum_ite_eq j ((s j : 𝕜) • ψ_lp j))
  let U : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range e)).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace U := hU_closed.completeSpace_coe
  have heU_mem : ∀ i : κ, e i ∈ U := fun i ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  let eU : κ → U := fun i ↦ ⟨e i, heU_mem i⟩
  have heU_orth : Orthonormal 𝕜 eU := ⟨fun i ↦ he_orth.1 i, fun _ _ hij ↦ he_orth.2 hij⟩
  have hsp_bot : (Submodule.span 𝕜 (Set.range eU))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨v, hvU⟩ hv_orth
    let K : Submodule 𝕜 H := LinearMap.ker (innerSL 𝕜 v : H →ₗ[𝕜] 𝕜)
    have hK_closed : IsClosed (K : Set H) := (innerSL 𝕜 v).isClosed_ker
    have hspan_K : Submodule.span 𝕜 (Set.range e) ≤ K := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      have horth := (Submodule.mem_orthogonal _ _).mp hv_orth (eU i)
        (Submodule.subset_span ⟨i, rfl⟩)
      simpa only [Submodule.coe_inner, inner_eq_zero_symm] using horth
    have hv_K : v ∈ K := Submodule.topologicalClosure_minimal _ hspan_K hK_closed hvU
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_self_eq_zero] at hv_K
    exact Subtype.ext hv_K
  let bU : HilbertBasis κ 𝕜 U := HilbertBasis.mkOfOrthogonalEqBot heU_orth hsp_bot
  have hbU_coe : ∀ i : κ, (bU i : H) = e i := fun i ↦ by
    change (HilbertBasis.mkOfOrthogonalEqBot heU_orth hsp_bot i : U).1 = e i
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot heU_orth hsp_bot]
  have hproj_hasSum : ∀ f : H, HasSum (fun i : κ ↦ ⟪e i, f⟫_𝕜 • e i) (U.starProjection f) := by
    intro f
    have hrep := U.subtypeL.hasSum (bU.hasSum_repr (U.orthogonalProjectionOnto f))
    have hterm : (fun i : κ ↦ U.subtypeL (bU.repr (U.orthogonalProjectionOnto f) i • bU i)) =
        fun i : κ ↦ ⟪e i, f⟫_𝕜 • e i := funext fun i ↦ by
      rw [map_smul, bU.repr_apply_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        Submodule.coe_inner, hbU_coe, ← U.starProjection_apply,
        ← U.inner_starProjection_left_eq_right (e i) f,
        U.starProjection_eq_self_iff.mpr (heU_mem i)]
    rw [hterm] at hrep
    exact hrep
  have hι_ker_proj : ∀ f : H, ι (f - U.starProjection f) = 0 := fun f ↦ by
    set r := f - U.starProjection f
    have hr_orth : r ∈ Uᗮ := U.sub_starProjection_mem_orthogonal f
    have hsum_r := (ContinuousLinearMap.apply 𝕜 (Lp 𝕜 2 μ) r).hasSum hι_sum
    simp_rw [ContinuousLinearMap.apply_apply] at hsum_r
    have hzero_r : (fun i : κ ↦ ((s i : 𝕜) • rankOne 𝕜 (ψ_lp i) (e i)) r) = fun _ ↦ 0 :=
      funext fun i ↦ by
        have h0 : ⟪e i, r⟫_𝕜 = 0 :=
          (Submodule.mem_orthogonal _ _).mp hr_orth (e i) (heU_mem i)
        simp [rankOne_apply, h0]
    rw [hzero_r] at hsum_r
    exact hsum_r.unique hasSum_zero
  have hι_hasSum : ∀ f : H,
      HasSum (fun i : κ ↦ (⟪e i, f⟫_𝕜 * (s i : 𝕜)) • ψ_lp i) (ι f) := fun f ↦ by
    have h1 := ι.hasSum (hproj_hasSum f)
    have hι_eq : ι (U.starProjection f) = ι f := by
      have hsub := hι_ker_proj f
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub.symm
    rw [hι_eq] at h1
    simpa only [map_smul, hι_eval, smul_smul] using h1
  have hψ_inner_ι : ∀ (f : H) (j : κ), ⟪ψ_lp j, ι f⟫_𝕜 = (s j : 𝕜) * ⟪e j, f⟫_𝕜 := fun f j ↦ by
    have h1 := (innerSL 𝕜 (ψ_lp j)).hasSum (hι_hasSum f)
    have hterm : (fun i : κ ↦ innerSL 𝕜 (ψ_lp j) ((⟪e i, f⟫_𝕜 * (s i : 𝕜)) • ψ_lp i)) =
        fun i : κ ↦ if i = j then (s j : 𝕜) * ⟪e j, f⟫_𝕜 else 0 := funext fun i ↦ by
      by_cases h : i = j
      · subst h
        simp [innerSL_apply_apply, hψ_orth.1 i, mul_comm]
      · simp [innerSL_apply_apply, hψ_orth.inner_eq_zero (Ne.symm h), h]
    rw [hterm] at h1
    exact h1.unique (hasSum_ite_eq j _)
  let K_sub : Submodule 𝕜 H := LinearMap.ker (ι : H →ₗ[𝕜] Lp 𝕜 2 μ)
  have hK_sep : SeparableSpace K_sub := inferInstance
  have hK_ne : Nonempty K_sub := ⟨⟨0, LinearMap.mem_ker.mpr (map_zero _)⟩⟩
  obtain ⟨u_ker, hu_dense⟩ := TopologicalSpace.exists_dense_seq K_sub
  let E_ker_raw : Set D :=
    ⋃ n : ℕ, {x : D | FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ)
      (u_ker n).1 x ≠ 0}
  have hμ_ker : μ E_ker_raw = 0 := by
    refine measure_iUnion_null fun n ↦ ?_
    have h0 : ι (u_ker n).1 = 0 := LinearMap.mem_ker.mp (u_ker n).2
    have hae : FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) (u_ker n).1 =ᵐ[μ]
        (0 : D → 𝕜) :=
      (FunctionSpaceL2.coeFn_toLpCLM_ae (𝕜 := 𝕜) μ (u_ker n).1).symm.trans
        (by rw [h0]; exact Lp.coeFn_zero 𝕜 2 μ)
    exact ae_iff.mp hae
  have hker_pt : ∀ {x : D}, x ∉ E_ker_raw → ∀ f : H,
      HasSum (fun i : κ ↦ ⟪e i, f⟫_𝕜 *
        FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) (e i) x)
        (FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f x) := by
    intro x hx f
    have hzero_seq : ∀ n : ℕ,
        FunctionSpaceL2.pointEvalCLM 𝕜 H μ x (u_ker n).1 = (0 : 𝕜) := fun n ↦ by
      by_contra hne
      rw [FunctionSpaceL2.pointEvalCLM_apply] at hne
      exact hx (Set.mem_iUnion.mpr ⟨n, hne⟩)
    let g_eval : K_sub → 𝕜 := fun y ↦ FunctionSpaceL2.pointEvalCLM 𝕜 H μ x y.1
    have hg_cont : Continuous g_eval :=
      (FunctionSpaceL2.pointEvalCLM 𝕜 H μ x).continuous.comp continuous_subtype_val
    have heq_on : g_eval ∘ u_ker = (fun _ : K_sub ↦ (0 : 𝕜)) ∘ u_ker := funext hzero_seq
    have heq_all := congr_fun (hu_dense.equalizer hg_cont continuous_const heq_on)
      ⟨f - U.starProjection f, LinearMap.mem_ker.mpr (hι_ker_proj f)⟩
    have hpt_eq : FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f x =
        FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) (U.starProjection f) x := by
      have hsub0 : FunctionSpaceL2.pointEvalCLM 𝕜 H μ x (f - U.starProjection f) = 0 := heq_all
      rwa [FunctionSpaceL2.pointEvalCLM_apply, map_sub, Pi.sub_apply, sub_eq_zero] at hsub0
    rw [hpt_eq]
    simpa only [FunctionSpaceL2.pointEvalCLM_apply, map_smul, smul_eq_mul] using
      (FunctionSpaceL2.pointEvalCLM 𝕜 H μ x).hasSum (hproj_hasSum f)
  let u_fn : κ → D → 𝕜 := fun i ↦ (Lp.aestronglyMeasurable (ψ_lp i)).mk (ψ_lp i)
  have hu_meas : ∀ i : κ, Measurable (u_fn i) := fun i ↦
    (Lp.aestronglyMeasurable (ψ_lp i)).measurable_mk
  have hu_ae : ∀ i : κ, (ψ_lp i : D → 𝕜) =ᵐ[μ] u_fn i := fun i ↦
    (Lp.aestronglyMeasurable (ψ_lp i)).ae_eq_mk
  let E_sing : Set D :=
    ⋃ i : κ, {x : D | FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) (e i) x ≠
      (s i : 𝕜) * u_fn i x}
  have hμ_sing : μ E_sing = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    have h1 := (FunctionSpaceL2.coeFn_toLpCLM_ae (𝕜 := 𝕜) μ (e i)).symm
    have h2 : (ι (e i) : D → 𝕜) =ᵐ[μ] fun x ↦ (s i : 𝕜) * u_fn i x := by
      rw [hι_eval i]
      filter_upwards [Lp.coeFn_smul (s i : 𝕜) (ψ_lp i), hu_ae i] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    exact ae_iff.mp (h1.trans h2)
  obtain ⟨hsum_s, S₁, hS₁_one, hS₁_le, hS₁_out, htail_S₁⟩ :=
    exists_coarse_finset_and_tail_bound hs_pos hs_tend ha_eq hsum_full hm
  have hsum_compl : Summable (fun i : {i : κ // i ∉ S₁} ↦ s i.1 ^ 2) := hsum_s.subtype _
  have hexists_S₂ : ∃ S₂_sub : Finset {i : κ // i ∉ S₁},
      ∑' x : {x : {i : κ // i ∉ S₁} // x ∉ S₂_sub}, s x.1.1 ^ 2 ≤ B_err ^ 2 := by
    have hlt : (∑' i : {i : κ // i ∉ S₁}, s i.1 ^ 2) - B_err ^ 2 <
        ∑' i : {i : κ // i ∉ S₁}, s i.1 ^ 2 := by linarith [sq_pos_of_pos hB_pos]
    obtain ⟨S₂_sub, hS₂_sub⟩ := (tendsto_order.mp hsum_compl.hasSum).1 _ hlt |>.exists
    refine ⟨S₂_sub, ?_⟩
    have hsplit := hsum_compl.sum_add_tsum_subtype_compl S₂_sub
    linarith
  obtain ⟨S₂_sub, hS₂_tail⟩ := hexists_S₂
  let S₂ : Finset κ := S₂_sub.map (Function.Embedding.subtype _)
  have hdisj_12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi2
    exact x.2 hi1
  let e₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
  let e₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
  let φ : Fin S₁.card → Lp 𝕜 2 μ := fun j ↦ ψ_lp (e₁ j).1
  let φ_fn : Fin S₁.card → D → 𝕜 := fun j ↦ u_fn (e₁ j).1
  let ψ : Fin S₂.card → Lp 𝕜 2 μ := fun j ↦ ψ_lp (e₂ j).1
  let ψ_fn : Fin S₂.card → D → 𝕜 := fun j ↦ u_fn (e₂ j).1
  have he₁_inj : Function.Injective (fun j : Fin S₁.card ↦ (e₁ j).1) :=
    Subtype.val_injective.comp e₁.injective
  have he₂_inj : Function.Injective (fun j : Fin S₂.card ↦ (e₂ j).1) :=
    Subtype.val_injective.comp e₂.injective
  have hφ_orth : Orthonormal 𝕜 φ := hψ_orth.comp _ he₁_inj
  have hψ_orth' : Orthonormal 𝕜 ψ := hψ_orth.comp _ he₂_inj
  let γ : Fin S₂.card → ℝ := fun j ↦ s (e₂ j).1 / B_err
  have hγ_nn : ∀ j : Fin S₂.card, 0 ≤ γ j := fun j ↦ div_nonneg (hs_pos _).le hB_pos.le
  have hγ_le_one : ∀ j : Fin S₂.card, γ j ≤ 1 := fun j ↦ by
    have hj_not1 : (e₂ j).1 ∉ S₁ := Finset.disjoint_right.mp hdisj_12 (e₂ j).2
    have hs_lt : s (e₂ j).1 ≤ B_err := (hS₁_out _ hj_not1).trans ha_2m_lt_B.le
    exact (div_le_one hB_pos).mpr hs_lt
  have hγ_sum : ∑ j : Fin S₂.card, γ j ^ 2 ≤ (2 * m : ℝ) := by
    have hsum_S₂_sub : ∑ i ∈ S₂, s i ^ 2 = ∑ x ∈ S₂_sub, s x.1 ^ 2 := by
      simp [S₂, Finset.sum_map]
    have hS₂_le_compl : ∑ i ∈ S₂, s i ^ 2 ≤ ∑' i : {i : κ // i ∉ S₁}, s i.1 ^ 2 := by
      rw [hsum_S₂_sub]
      exact hsum_compl.sum_le_tsum S₂_sub fun _ _ ↦ sq_nonneg _
    have hshift_2m : ∑' k : ℕ, a (2 * m + k) ^ 2 ≤ ∑' k : ℕ, a (m + k) ^ 2 := by
      have h2m_eq : (fun k : ℕ ↦ a (2 * m + k) ^ 2) = fun k : ℕ ↦ a (m + (m + k)) ^ 2 := by
        ext k; congr 2; ring
      rw [h2m_eq]
      exact (tsum_shift_le_of_nonneg (fun k ↦ sq_nonneg (a (m + k))) hsum m).2
    have hsum_m_le : ∑' k : ℕ, a (m + k) ^ 2 ≤ (m : ℝ) * B_err ^ 2 := by
      have hSm_sq : (((m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
          (m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
          (mul_nonneg (inv_nonneg.mpr hm_pos.le) (tsum_nonneg fun _ ↦ sq_nonneg _))]
        norm_num
      have hle_B : (m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2 ≤ B_err ^ 2 := by
        rw [← hSm_sq]
        exact pow_le_pow_left₀ hSm_nn (le_add_of_nonneg_right hε.le) 2
      calc ∑' k : ℕ, a (m + k) ^ 2 = (m : ℝ) * ((m : ℝ)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2) := by
            rw [mul_inv_cancel_left₀ hm_pos.ne']
        _ ≤ (m : ℝ) * B_err ^ 2 := mul_le_mul_of_nonneg_left hle_B hm_pos.le
    calc ∑ j : Fin S₂.card, γ j ^ 2
        = (B_err ^ 2)⁻¹ * ∑ j : Fin S₂.card, s (e₂ j).1 ^ 2 := by
          simp only [γ, div_eq_mul_inv, mul_pow, inv_pow, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = (B_err ^ 2)⁻¹ * ∑ i ∈ S₂, s i ^ 2 := by
          congr 1; exact sum_finset_reindexed S₂ e₂ (fun i ↦ s i ^ 2)
      _ ≤ (B_err ^ 2)⁻¹ * ∑' i : {i : κ // i ∉ S₁}, s i.1 ^ 2 :=
          mul_le_mul_of_nonneg_left hS₂_le_compl (by positivity)
      _ ≤ (B_err ^ 2)⁻¹ * ∑' k : ℕ, a (2 * m + k) ^ 2 :=
          mul_le_mul_of_nonneg_left htail_S₁ (by positivity)
      _ ≤ (B_err ^ 2)⁻¹ * ∑' k : ℕ, a (m + k) ^ 2 :=
          mul_le_mul_of_nonneg_left hshift_2m (by positivity)
      _ ≤ (B_err ^ 2)⁻¹ * ((m : ℝ) * B_err ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_m_le (by positivity)
      _ = (m : ℝ) := by field_simp [hB_pos.ne']
      _ ≤ (2 * m : ℝ) := by linarith
  let R_idx := {i : κ // i ∉ S₁ ∪ S₂}
  let eq_R : R_idx ≃ {x : {i : κ // i ∉ S₁} // x ∉ S₂_sub} :=
    { toFun := fun i ↦ ⟨⟨i.1, fun h ↦ i.2 (Finset.mem_union_left S₂ h)⟩,
        fun h ↦ i.2 (Finset.mem_union_right S₁ (Finset.mem_map.mpr ⟨_, h, rfl⟩))⟩
      invFun := fun x ↦ ⟨x.1.1, fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact x.1.2 h1
        · obtain ⟨y, hy, hy_eq⟩ := Finset.mem_map.mp h2
          have hy_sub : y = x.1 := Subtype.ext hy_eq
          exact x.2 (hy_sub ▸ hy)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_R : Summable (fun i : R_idx ↦ s i.1 ^ 2) := hsum_s.subtype _
  have hR_le : ∑' i : R_idx, s i.1 ^ 2 ≤ B_err ^ 2 := by
    have heq : (∑' i : R_idx, s i.1 ^ 2) =
        ∑' x : {x : {i : κ // i ∉ S₁} // x ∉ S₂_sub}, s x.1.1 ^ 2 :=
      eq_R.tsum_eq (fun x ↦ s x.1.1 ^ 2)
    exact heq ▸ hS₂_tail
  let η_enn : D → ℝ≥0∞ := fun x ↦ ∑' i : R_idx, ENNReal.ofReal (s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2)
  have hterm_meas : ∀ i : R_idx,
      Measurable (fun x : D ↦ ENNReal.ofReal (s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2)) :=
    fun i ↦ (((hu_meas i.1).norm.pow_const 2).const_mul (s i.1 ^ 2)).ennreal_ofReal
  have hη_enn_meas : Measurable η_enn := Measurable.tsum hterm_meas
  have hη_enn_lint : ∫⁻ x : D, η_enn x ∂μ ≤ ENNReal.ofReal (B_err ^ 2) := by
    rw [lintegral_tsum fun i ↦ (hterm_meas i).aemeasurable]
    have hterm_lint : ∀ i : R_idx,
        ∫⁻ x : D, ENNReal.ofReal (s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2) ∂μ = ENNReal.ofReal (s i.1 ^ 2) :=
      fun i ↦ by
        have heq : (fun x : D ↦ ENNReal.ofReal (s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2)) =
            fun x : D ↦ ENNReal.ofReal (s i.1 ^ 2) * ENNReal.ofReal (‖u_fn i.1 x‖ ^ 2) :=
          funext fun x ↦ ENNReal.ofReal_mul (sq_nonneg _)
        rw [heq, lintegral_const_mul _ ((hu_meas i.1).norm.pow_const 2).ennreal_ofReal,
          lintegral_ofReal_norm_sq_eq_one (hψ_orth.1 i.1) (hu_meas i.1) (hu_ae i.1), mul_one]
    simp_rw [hterm_lint, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sq_nonneg _) hsum_R]
    exact ENNReal.ofReal_le_ofReal hR_le
  let η : D → ℝ := fun x ↦ (η_enn x).toReal
  have hη_meas : Measurable η := hη_enn_meas.ennreal_toReal
  have hη_nn : ∀ x : D, 0 ≤ η x := fun _ ↦ ENNReal.toReal_nonneg
  have hη_lint_le : ∫⁻ x : D, ENNReal.ofReal (η x) ∂μ ≤ ENNReal.ofReal (B_err ^ 2) :=
    (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le).trans hη_enn_lint
  have hη_int : Integrable η μ := by
    refine ⟨hη_meas.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    have heq : (fun x : D ↦ ‖η x‖ₑ) = fun x : D ↦ ENNReal.ofReal (η x) := funext fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hη_nn x)]
    rw [HasFiniteIntegral, heq]
    exact hη_lint_le.trans_lt ENNReal.ofReal_lt_top
  have hη_integral : ∫ x : D, η x ∂μ ≤ B_err ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hη_nn)
      hη_meas.stronglyMeasurable.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hη_lint_le).trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg B_err))
  have hμ_inf : μ {x : D | η_enn x = ⊤} = 0 := by
    have hae := ae_lt_top hη_enn_meas (hη_enn_lint.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ae_iff, not_lt, top_le_iff] using hae
  let E_raw : Set D := E_ker_raw ∪ E_sing ∪ {x : D | η_enn x = ⊤}
  have hμ_raw : μ E_raw = 0 := measure_union_null (measure_union_null hμ_ker hμ_sing) hμ_inf
  let E_bad : Set D := toMeasurable μ E_raw
  let coeff : H → Fin S₂.card → 𝕜 := fun f j ↦ (B_err : 𝕜) * ⟪e (e₂ j).1, f⟫_𝕜
  refine ⟨S₁.card, S₂.card, φ, φ_fn, ψ, ψ_fn, γ, η, E_bad, coeff, hS₁_one, hS₁_le, hφ_orth,
    fun a ↦ hu_meas _, fun a ↦ hu_ae _, hψ_orth', fun j ↦ hu_meas _, fun j ↦ hu_ae _,
    hγ_nn, hγ_le_one, hγ_sum, hη_meas, hη_nn, hη_int, hη_integral,
    measurableSet_toMeasurable μ E_raw, (measure_toMeasurable E_raw).trans hμ_raw, ?_⟩
  intro f hf_norm
  have hf_bessel : ∑' i : κ, ‖⟪e i, f⟫_𝕜‖ ^ 2 ≤ 1 :=
    (he_orth.tsum_inner_products_le f).trans (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg f) hf_norm 2)
  have hf_coarse : ‖ι f - ∑ a : Fin S₁.card, ⟪φ a, ι f⟫_𝕜 • φ a‖ ≤ B_err := by
    have hsum_proj : (∑ a : Fin S₁.card, ⟪φ a, ι f⟫_𝕜 • φ a) =
        ∑ i ∈ S₁, (⟪e i, f⟫_𝕜 * (s i : 𝕜)) • ψ_lp i := by
      have hterm (a : Fin S₁.card) :
          ⟪φ a, ι f⟫_𝕜 • φ a = (⟪e (e₁ a).1, f⟫_𝕜 * (s (e₁ a).1 : 𝕜)) • ψ_lp (e₁ a).1 := by
        dsimp only [φ]
        rw [hψ_inner_ι f (e₁ a).1, mul_comm]
      simp_rw [hterm]
      exact sum_finset_reindexed S₁ e₁ (fun i ↦ (⟪e i, f⟫_𝕜 * (s i : 𝕜)) • ψ_lp i)
    have htail_hasSum := (S₁.hasSum_iff_compl.mp (hι_hasSum f))
    rw [← hsum_proj] at htail_hasSum
    have hpwise : Pairwise fun (i j : {i : κ // i ∉ S₁}) ↦
        ⟪(⟪e i.1, f⟫_𝕜 * (s i.1 : 𝕜)) • ψ_lp i.1,
          (⟪e j.1, f⟫_𝕜 * (s j.1 : 𝕜)) • ψ_lp j.1⟫_𝕜 = 0 := fun i j hij ↦ by
      have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [inner_smul_left, inner_smul_right, hψ_orth.inner_eq_zero hne]
    have hsq_hasSum := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hpwise htail_hasSum
    have hsq_term : (fun i : {i : κ // i ∉ S₁} ↦
          ‖(⟪e i.1, f⟫_𝕜 * (s i.1 : 𝕜)) • ψ_lp i.1‖ ^ 2) =
        fun i : {i : κ // i ∉ S₁} ↦ ‖⟪e i.1, f⟫_𝕜‖ ^ 2 * s i.1 ^ 2 := funext fun i ↦ by
      rw [norm_smul, hψ_orth.1 i.1, mul_one, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (hs_pos i.1), mul_pow]
    rw [hsq_term] at hsq_hasSum
    have hcompl_summable : Summable (fun i : {i : κ // i ∉ S₁} ↦ ‖⟪e i.1, f⟫_𝕜‖ ^ 2) :=
      (he_orth.inner_products_summable f).subtype _
    have hnorm_sq : ‖ι f - ∑ a : Fin S₁.card, ⟪φ a, ι f⟫_𝕜 • φ a‖ ^ 2 ≤ B_err ^ 2 := by
      calc ‖ι f - ∑ a : Fin S₁.card, ⟪φ a, ι f⟫_𝕜 • φ a‖ ^ 2
          = ∑' i : {i : κ // i ∉ S₁}, ‖⟪e i.1, f⟫_𝕜‖ ^ 2 * s i.1 ^ 2 := hsq_hasSum.tsum_eq.symm
        _ ≤ ∑' i : {i : κ // i ∉ S₁}, ‖⟪e i.1, f⟫_𝕜‖ ^ 2 * B_err ^ 2 :=
            hsq_hasSum.summable.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hs_pos _).le ((hS₁_out i.1 i.2).trans ha_2m_lt_B.le) 2)
              (sq_nonneg _)) (hcompl_summable.mul_right _)
        _ = (∑' i : {i : κ // i ∉ S₁}, ‖⟪e i.1, f⟫_𝕜‖ ^ 2) * B_err ^ 2 := tsum_mul_right
        _ ≤ (∑' i : κ, ‖⟪e i, f⟫_𝕜‖ ^ 2) * B_err ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact Summable.tsum_subtype_le (fun i ↦ ‖⟪e i, f⟫_𝕜‖ ^ 2) {i : κ | i ∉ S₁}
              (fun _ ↦ sq_nonneg _) (he_orth.inner_products_summable f)
        _ ≤ 1 * B_err ^ 2 := mul_le_mul_of_nonneg_right hf_bessel (sq_nonneg _)
        _ = B_err ^ 2 := one_mul _
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB_pos.le two_ne_zero).mp hnorm_sq
  have hf_coeff : ∑ j : Fin S₂.card, ‖coeff f j‖ ^ 2 ≤ B_err ^ 2 := by
    have heq : ∑ j : Fin S₂.card, ‖coeff f j‖ ^ 2 =
        B_err ^ 2 * ∑ i ∈ S₂, ‖⟪e i, f⟫_𝕜‖ ^ 2 := by
      have hterm (j : Fin S₂.card) : ‖coeff f j‖ ^ 2 = B_err ^ 2 * ‖⟪e (e₂ j).1, f⟫_𝕜‖ ^ 2 := by
        simp only [coeff, norm_mul, RCLike.norm_ofReal, abs_of_pos hB_pos, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact sum_finset_reindexed S₂ e₂ (fun i ↦ ‖⟪e i, f⟫_𝕜‖ ^ 2)
    rw [heq]
    have hle_full : ∑ i ∈ S₂, ‖⟪e i, f⟫_𝕜‖ ^ 2 ≤ ∑' i : κ, ‖⟪e i, f⟫_𝕜‖ ^ 2 :=
      (he_orth.inner_products_summable f).sum_le_tsum S₂ fun _ _ ↦ sq_nonneg _
    calc B_err ^ 2 * ∑ i ∈ S₂, ‖⟪e i, f⟫_𝕜‖ ^ 2
        ≤ B_err ^ 2 * ∑' i : κ, ‖⟪e i, f⟫_𝕜‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hle_full (sq_nonneg _)
      _ ≤ B_err ^ 2 * 1 := mul_le_mul_of_nonneg_left hf_bessel (sq_nonneg _)
      _ = B_err ^ 2 := mul_one _
  refine ⟨hf_coarse, hf_coeff, fun x hx_bad ↦ ?_⟩
  have hx_raw : x ∉ E_raw := fun h ↦ hx_bad (subset_toMeasurable μ E_raw h)
  have hx_ker : x ∉ E_ker_raw := fun h ↦ hx_raw (Or.inl (Or.inl h))
  have hx_sing : x ∉ E_sing := fun h ↦ hx_raw (Or.inl (Or.inr h))
  have hx_fin : η_enn x ≠ ⊤ := fun h ↦ hx_raw (Or.inr h)
  have hcoe_ei : ∀ i : κ,
      FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) (e i) x =
        (s i : 𝕜) * u_fn i x := fun i ↦ by
    by_contra hne
    exact hx_sing (Set.mem_iUnion.mpr ⟨i, hne⟩)
  have hx_hasSum : HasSum (fun i : κ ↦ (⟪e i, f⟫_𝕜 * (s i : 𝕜)) * u_fn i x)
      (FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f x) := by
    have h0 := hker_pt hx_ker f
    have hterm : (fun i : κ ↦
          ⟪e i, f⟫_𝕜 * FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) (e i) x) =
        fun i : κ ↦ (⟪e i, f⟫_𝕜 * (s i : 𝕜)) * u_fn i x := funext fun i ↦ by
      rw [hcoe_ei i, mul_assoc]
    rwa [hterm] at h0
  have htail_pt_hasSum := (S₁ ∪ S₂).hasSum_iff_compl.mp hx_hasSum
  have hsum_12 :
      (∑ i ∈ S₁ ∪ S₂, (⟪e i, f⟫_𝕜 * (s i : 𝕜)) * u_fn i x) =
        (∑ a : Fin S₁.card, ⟪φ a, ι f⟫_𝕜 * φ_fn a x) +
          ∑ j : Fin S₂.card, coeff f j * (γ j • ψ_fn j x) := by
    rw [Finset.sum_union hdisj_12]
    congr 1
    · have hterm (a : Fin S₁.card) :
          ⟪φ a, ι f⟫_𝕜 * φ_fn a x = (⟪e (e₁ a).1, f⟫_𝕜 * (s (e₁ a).1 : 𝕜)) * u_fn (e₁ a).1 x := by
        dsimp only [φ, φ_fn]
        rw [hψ_inner_ι f (e₁ a).1, mul_comm (s _ : 𝕜)]
      rw [← sum_finset_reindexed S₁ e₁ (fun i ↦ (⟪e i, f⟫_𝕜 * (s i : 𝕜)) * u_fn i x)]
      exact Finset.sum_congr rfl fun a _ ↦ (hterm a).symm
    · have hterm (j : Fin S₂.card) :
          coeff f j * (γ j • ψ_fn j x) =
            (⟪e (e₂ j).1, f⟫_𝕜 * (s (e₂ j).1 : 𝕜)) * u_fn (e₂ j).1 x := by
        dsimp only [coeff, γ, ψ_fn]
        rw [RCLike.real_smul_eq_coe_mul]
        have hB_coe : ((B_err : 𝕜) * ((s (e₂ j).1 / B_err : ℝ) : 𝕜)) = (s (e₂ j).1 : 𝕜) := by
          rw [← RCLike.ofReal_mul, mul_div_cancel₀ _ hB_pos.ne']
        calc ((B_err : 𝕜) * ⟪e (e₂ j).1, f⟫_𝕜) * (((s (e₂ j).1 / B_err : ℝ) : 𝕜) * u_fn (e₂ j).1 x)
            = (⟪e (e₂ j).1, f⟫_𝕜 * ((B_err : 𝕜) * ((s (e₂ j).1 / B_err : ℝ) : 𝕜))) *
                u_fn (e₂ j).1 x := by ring
          _ = (⟪e (e₂ j).1, f⟫_𝕜 * (s (e₂ j).1 : 𝕜)) * u_fn (e₂ j).1 x := by rw [hB_coe]
      rw [← sum_finset_reindexed S₂ e₂ (fun i ↦ (⟪e i, f⟫_𝕜 * (s i : 𝕜)) * u_fn i x)]
      exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
  let u_sum : 𝕜 := ∑ j : Fin S₂.card, coeff f j * (γ j • ψ_fn j x)
  let v_tail : 𝕜 := ∑' i : R_idx, (⟪e i.1, f⟫_𝕜 * (s i.1 : 𝕜)) * u_fn i.1 x
  have hres_eq :
      FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f x -
          ∑ a : Fin S₁.card, ⟪φ a, ι f⟫_𝕜 * φ_fn a x = u_sum + v_tail := by
    have hv_eq : v_tail =
        FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f x -
          ∑ i ∈ S₁ ∪ S₂, (⟪e i, f⟫_𝕜 * (s i : 𝕜)) * u_fn i x := htail_pt_hasSum.tsum_eq
    rw [hv_eq, hsum_12]
    ring
  let g_nn : R_idx → ℝ≥0 := fun i ↦ ⟨s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2, by positivity⟩
  have hg_coe : (fun i : R_idx ↦ (g_nn i : ℝ≥0∞)) =
      fun i : R_idx ↦ ENNReal.ofReal (s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2) := funext fun i ↦ by
    exact (ENNReal.ofReal_eq_coe_nnreal _).symm
  have hsum_gx : Summable (fun i : R_idx ↦ s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2) := by
    have hne_top : (∑' i : R_idx, (g_nn i : ℝ≥0∞)) ≠ ⊤ := by rwa [hg_coe]
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)
  have hη_eq_tsum : η x = ∑' i : R_idx, s i.1 ^ 2 * ‖u_fn i.1 x‖ ^ 2 := by
    dsimp only [η, η_enn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_gx,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  have htail_sq_le : ‖v_tail‖ ^ 2 ≤ η x := by
    have hpartial : ∀ F : Finset R_idx,
        ‖∑ i ∈ F, (⟪e i.1, f⟫_𝕜 * (s i.1 : 𝕜)) * u_fn i.1 x‖ ^ 2 ≤ η x := fun F ↦ by
      have hnorm : ‖∑ i ∈ F, (⟪e i.1, f⟫_𝕜 * (s i.1 : 𝕜)) * u_fn i.1 x‖ ≤
          ∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ * (s i.1 * ‖u_fn i.1 x‖) := by
        refine (norm_sum_le F _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (hs_pos i.1), mul_assoc]
      have hsq1 : (∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ * (s i.1 * ‖u_fn i.1 x‖)) ^ 2 ≤
          (∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ ^ 2) * (∑ i ∈ F, (s i.1 * ‖u_fn i.1 x‖) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq F _ _
      have hle_e : ∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ ^ 2 ≤ 1 := by
        have hF_emb : (∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ ^ 2) =
            ∑ i ∈ F.map (Function.Embedding.subtype _), ‖⟪e i, f⟫_𝕜‖ ^ 2 := by
          rw [Finset.sum_map]; rfl
        rw [hF_emb]
        exact ((he_orth.inner_products_summable f).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans
          hf_bessel
      have hle_η : ∑ i ∈ F, (s i.1 * ‖u_fn i.1 x‖) ^ 2 ≤ η x := by
        rw [hη_eq_tsum]
        simpa only [mul_pow] using hsum_gx.sum_le_tsum F fun _ _ ↦ by positivity
      calc ‖∑ i ∈ F, (⟪e i.1, f⟫_𝕜 * (s i.1 : 𝕜)) * u_fn i.1 x‖ ^ 2
          ≤ (∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ * (s i.1 * ‖u_fn i.1 x‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ i ∈ F, ‖⟪e i.1, f⟫_𝕜‖ ^ 2) * (∑ i ∈ F, (s i.1 * ‖u_fn i.1 x‖) ^ 2) := hsq1
        _ ≤ 1 * η x := mul_le_mul hle_e hle_η (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one
        _ = η x := one_mul _
    exact le_of_tendsto (htail_pt_hasSum.summable.hasSum.norm.pow 2) (Eventually.of_forall hpartial)
  rw [hres_eq]
  have h1 : ‖u_sum + v_tail‖ ^ 2 ≤ (‖u_sum‖ + ‖v_tail‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u_sum v_tail) 2
  nlinarith [sq_nonneg (‖u_sum‖ - ‖v_tail‖)]

end SchmidtDecomposition

/-! ### 3. Hilbert-Space `r = 2` Dolbeault–Krieg–Ullrich Theorems -/

/-- **Hilbert-space `r = 2` Dolbeault–Krieg–Ullrich linear sampling theorem** (derived as a
`@[megatheorem_corollary]` of `Matrix.srivastava_spectral_partition`): there exists a universal
integer oversampling factor `b ≥ 1` such that for every `𝕜 ∈ {ℝ, ℂ}`, every separable `𝕜`-Hilbert
space `H` embedded into `Lp 𝕜 2 μ` on an arbitrary nonempty measurable space `(D, μ)` with
continuous point evaluations, and every integer `n ≥ 1` with square-summable linear widths,
`linearSamplingWidth 𝕜 H D μ (b * n)` is bounded by
`((n : ℝ)⁻¹ * ∑' k, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ)`. -/
@[megatheorem_corollary]
theorem hilbertDKU_linearSamplingWidth_le.{u, v, w} :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (H : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [SeparableSpace H]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 H D μ]
        (n : ℕ), 1 ≤ n →
        Summable (fun k : ℕ ↦ linearWidth 𝕜 H D μ k ^ 2) →
        linearSamplingWidth 𝕜 H D μ (b * n) ≤
          ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ) := by
  let b₀ : ℕ := 6 * Matrix.twoBlockSubsamplingConst
  have hb₀_pos : 0 < b₀ := Nat.mul_pos (by decide) Matrix.twoBlockSubsamplingConst_pos
  refine ⟨b₀ * 81, Nat.mul_pos hb₀_pos (by decide),
    fun 𝕜 H D _ _ _ _ _ _ _ μ _ n hn hsum ↦ ?_⟩
  let m : ℕ := 81 * n
  have hm_one : 1 ≤ m := by omega
  have hbn_eq : (b₀ * 81) * n = b₀ * m := by dsimp [m]; ring
  set ι : H →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ)
  have hshift_n : Summable (fun k : ℕ ↦ linearWidth 𝕜 H D μ (n + k) ^ 2) :=
    (tsum_shift_le_of_nonneg (fun _ ↦ sq_nonneg _) hsum n).1
  have hshift_80n :
      Summable (fun k : ℕ ↦ linearWidth 𝕜 H D μ (n + (80 * n + k)) ^ 2) ∧
        (∑' k : ℕ, linearWidth 𝕜 H D μ (n + (80 * n + k)) ^ 2) ≤
          ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2 :=
    tsum_shift_le_of_nonneg (fun _ ↦ sq_nonneg _) hshift_n (80 * n)
  have hm_shift : (fun k : ℕ ↦ linearWidth 𝕜 H D μ (m + k) ^ 2) =
      fun k : ℕ ↦ linearWidth 𝕜 H D μ (n + (80 * n + k)) ^ 2 := by
    ext k; congr 2; dsimp [m]; omega
  have hsum_m : Summable (fun k : ℕ ↦ linearWidth 𝕜 H D μ (m + k) ^ 2) :=
    hm_shift ▸ hshift_80n.1
  have htsum_m_le :
      (∑' k : ℕ, linearWidth 𝕜 H D μ (m + k) ^ 2) ≤
        ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2 := by
    simpa only [hm_shift] using hshift_80n.2
  set S_m : ℝ := ((m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (m + k) ^ 2) ^ (1 / 2 : ℝ)
  have hSm_nn : 0 ≤ S_m := Real.rpow_nonneg
    (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)) _
  have hι_tendsto : Tendsto ι.singularValue atTop (𝓝 0) := by
    have hsqrt_tend :
        Tendsto (fun k : ℕ ↦ Real.sqrt (linearWidth 𝕜 H D μ k ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
    have hcoe_tend : Tendsto (fun k : ℕ ↦ (ι.singularValue k : ℝ)) atTop (𝓝 0) := by
      refine hsqrt_tend.congr fun k ↦ ?_
      rw [Real.sqrt_sq (linearWidth_nonneg k), linearWidth_eq_singularValue]
    exact NNReal.tendsto_coe.mp hcoe_tend
  have hι_compact : IsCompactOperator ι :=
    ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue hι_tendsto
  obtain ⟨κ, e, ψ_lp, s, hκ_cnt, he_orth, hψ_orth, hs_pos, hs_tend, hι_sum, hsing⟩ :=
    hι_compact.exists_orthonormal_hasSum_rankOne
  have hfixed_m : linearSamplingWidth 𝕜 H D μ (b₀ * m) ≤ 9 * S_m := by
    rcases isEmpty_or_nonempty κ with hκ_emp | hκ_ne
    · have hι_zero : ι = 0 := hι_sum.unique hasSum_empty
      have h9Sm_nn : 0 ≤ 9 * S_m := by positivity
      refine linearSamplingWidth_le_of_forall (c := 9 * S_m) (fun _ ↦ Classical.arbitrary D) 0
        h9Sm_nn fun f _ ↦ ?_
      have hf0 : FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := H) (D := D) (μ := μ) f = 0 := by
        change ι f = 0; rw [hι_zero, zero_apply]
      rw [hf0]
      simpa using h9Sm_nn
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := δ / 9
      have hε : 0 < ε := by positivity
      let B_err : ℝ := S_m + ε
      have hB_pos : 0 < B_err := add_pos_of_nonneg_of_pos hSm_nn hε
      obtain ⟨r₁, d₂, φ, φ_fn, ψ, ψ_fn, γ, η, E_bad, coeff, hr₁_pos, hr₁_le, hφ_orth, hφ_meas,
        hφ_ae, hψ_orth', hψ_meas, hψ_ae, hγ0, hγ1, hγ_sum, hη_meas, hη_nn, hη_int, hη_le,
        hE_meas, hE_null, hf_props⟩ :=
        exists_hilbert_schmidt_decomposition μ hm_one hsum_m hε he_orth hψ_orth hs_pos hs_tend
          hι_sum hsing
      let M_bud : ℕ := 2 * m
      let B : ℕ := 6 * m
      have hB_one : 1 ≤ B := by omega
      have hM_cast : (2 * m : ℝ) = (M_bud : ℝ) := by dsimp [M_bud]; push_cast; ring
      have hE_pos : 0 < B_err ^ 2 := by positivity
      obtain ⟨N₀, ρ, hDisc⟩ := exists_twoBlock_matrixChernoff_discretization
        (μ := μ) (M_bud := M_bud) hr₁_pos hr₁_le hφ_orth hφ_meas hφ_ae hψ_orth' hψ_meas hψ_ae
        hγ0 hγ1 (hM_cast ▸ hγ_sum) hη_meas hη_nn hη_int hE_pos hη_le hE_meas hE_null
      let K : ℕ := N₀
      have hmul_pos : 0 < 128 * 320 ^ 2 * B := Nat.mul_pos (by positivity) hB_one
      have hN₀_le : N₀ ≤ 2 ^ K * (128 * 320 ^ 2 * B) :=
        Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right (2 ^ K) hmul_pos)
      have hN_pos : 0 < 2 ^ K * (128 * 320 ^ 2 * B) := Nat.mul_pos (Nat.two_pow_pos K) hmul_pos
      obtain ⟨y, u, w, hy_reg, hu_quad, hw_zero, hw_tail, hu_lo, hw_hi, hu_bud, hw_bud⟩ :=
        hDisc hN₀_le hN_pos
      have hbud_eq :
          (3 * M_bud : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B) : ℕ) =
            (B : ℝ) / (2 ^ K * (128 * 320 ^ 2 * B) : ℕ) := by
        congr 1; dsimp [B, M_bud]; push_cast; ring
      obtain ⟨J, hJ_card, hJ_lo, hJ_hi⟩ :=
        Matrix.exists_subset_two_block_quadForm_rclike hB_one u w hu_lo hw_hi
          (fun i ↦ (hu_bud i).trans_eq hbud_eq) (fun i ↦ (hw_bud i).trans_eq hbud_eq)
      have hk_le : J.card ≤ b₀ * m := by
        calc J.card ≤ Matrix.twoBlockSubsamplingConst * B := hJ_card
          _ = b₀ * m := by dsimp [b₀, B]; ring
      have hle := linearSamplingWidth_le_of_subsampled_quadForm μ hB_pos hN_pos hφ_orth hf_props
        hy_reg hu_quad hw_zero hw_tail hk_le hJ_lo hJ_hi
      have hrhs : 9 * B_err = 9 * S_m + δ := by dsimp [B_err, ε]; ring
      exact hle.trans_eq hrhs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprod_n_nn : 0 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hm_cast : (m : ℝ) = (81 : ℝ) * (n : ℝ) := by dsimp [m]; push_cast; ring
  have hSm_le : S_m ≤
      9⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ) := by
    have hbase_le :
        (m : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (m + k) ^ 2 ≤
          (81 : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) := by
      rw [hm_cast, mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htsum_m_le (inv_nonneg.mpr hn_pos.le)) (by norm_num)
    have h81_rpow : ((81 : ℝ)⁻¹) ^ (1 / 2 : ℝ) = 9⁻¹ := by
      rw [Real.inv_rpow (by norm_num)]
      congr 1
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, ← Real.rpow_natCast (9 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc S_m ≤ ((81 : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2)) ^
            (1 / 2 : ℝ) :=
          Real.rpow_le_rpow
            (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _))
            hbase_le (by norm_num)
      _ = 9⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hprod_n_nn, h81_rpow]
  rw [hbn_eq]
  calc linearSamplingWidth 𝕜 H D μ (b₀ * m)
      ≤ 9 * S_m := hfixed_m
    _ ≤ 9 * (9⁻¹ * ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSm_le (by norm_num)
    _ = ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

/-- **Nonlinear sampling width corollary of the `r = 2` Hilbert-space Dolbeault–Krieg–Ullrich
theorem** (derived as a `@[megatheorem_corollary]` of `Matrix.srivastava_spectral_partition`): there
exists `b ≥ 1` such that `samplingWidth 𝕜 H D μ (b * n)` satisfies the same normalized
$\ell_2$-tail bound for all `n ≥ 1`. -/
@[megatheorem_corollary]
theorem hilbertDKU_samplingWidth_le.{u, v, w} :
    ∃ b : ℕ, 1 ≤ b ∧
      ∀ (𝕜 : Type u) (H : Type v) (D : Type w) [RCLike 𝕜]
        [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [SeparableSpace H]
        [MeasurableSpace D] [Nonempty D] (μ : Measure D) [FunctionSpaceL2 𝕜 H D μ]
        (n : ℕ), 1 ≤ n →
        Summable (fun k : ℕ ↦ linearWidth 𝕜 H D μ k ^ 2) →
        samplingWidth 𝕜 H D μ (b * n) ≤
          ((n : ℝ)⁻¹ * ∑' k : ℕ, linearWidth 𝕜 H D μ (n + k) ^ 2) ^ (1 / 2 : ℝ) := by
  obtain ⟨b, hb1, h⟩ := hilbertDKU_linearSamplingWidth_le.{u, v, w}
  exact ⟨b, hb1, fun 𝕜 H D _ _ _ _ _ _ _ μ _ n hn hsum ↦
    (samplingWidth_le_linearSamplingWidth (b * n)).trans (h 𝕜 H D μ n hn hsum)⟩

/-! ### 4. Unconditional Base Cases and Sharpness Witnesses under standard Lean axioms -/

private lemma summable_linearWidth_euclideanSpace_sq (d n : ℕ) :
    Summable (fun k : ℕ ↦
      linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2) := by
  refine summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ ?_
  have hkd : d ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
  have hge : ¬ n + k < d := not_lt.mpr (hkd.trans (Nat.le_add_left k n))
  simp [linearWidth_euclideanSpace, hge]

/-- **Unconditional Euclidean validity for `r = 2`** (proved under standard Lean axioms): for all
`d : ℕ`, `b ≥ 2`, and `n ≥ 1`, the `r = 2` Dolbeault–Krieg–Ullrich inequality holds unconditionally
on `EuclideanSpace ℝ (Fin d)` over `(Fin d, Measure.count)`. -/
theorem hilbertDKU_euclideanSpace_le {d b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    linearSamplingWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (b * n) ≤
      ((n : ℝ)⁻¹ *
        ∑' k : ℕ,
          linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2) ^
        (1 / 2 : ℝ) := by
  rw [linearSamplingWidth_euclideanSpace]
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ,
      linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2 :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)
  split_ifs with hbn
  · have hsum_ge : (n : ℝ) ≤ ∑' k : ℕ,
        linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2 := by
      have hsub := Summable.sum_le_tsum (Finset.range n)
        (fun k _ ↦
          sq_nonneg (linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k)))
        (summable_linearWidth_euclideanSpace_sq d n)
      have heval : (∑ k ∈ Finset.range n,
          linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2) = n := by
        have h1 : ∀ k ∈ Finset.range n,
            linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2 = 1 := by
          intro k hk
          have hk_lt : k < n := Finset.mem_range.mp hk
          have h2n : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb
          have hlt : n + k < d := by omega
          simp [linearWidth_euclideanSpace, hlt]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact heval ▸ hsub
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hone_le : 1 ≤ (n : ℝ)⁻¹ * ∑' k : ℕ,
        linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2 := by
      calc (1 : ℝ) = (n : ℝ)⁻¹ * (n : ℝ) := (inv_mul_cancel₀ hn_pos.ne').symm
        _ ≤ (n : ℝ)⁻¹ * ∑' k : ℕ,
            linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hn_pos.le)
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 2 : ℝ) := (Real.one_rpow (1 / 2)).symm
      _ ≤ ((n : ℝ)⁻¹ * ∑' k : ℕ,
          linearWidth ℝ (EuclideanSpace ℝ (Fin d)) (Fin d) Measure.count (n + k) ^ 2) ^
            (1 / 2 : ℝ) := Real.rpow_le_rpow zero_le_one hone_le (by norm_num)
  · exact Real.rpow_nonneg hnn (1 / 2)

/-- **Strict necessity of oversampling `2 ≤ b` for `r = 2`** (proved under standard Lean axioms):
for every `b ≤ 1`, on `EuclideanSpace ℝ (Fin 3)` over `(Fin 3, Measure.count)` at `n = 2`, the
`r = 2` bound fails strictly since `(1 / 2) ^ (1 / 2 : ℝ) < 1 = linearSamplingWidth ... (b * 2)`. -/
theorem not_hilbertDKU_of_le_one {b : ℕ} (hb : b ≤ 1) :
    ((2 : ℝ)⁻¹ *
      ∑' k : ℕ,
        linearWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (2 + k) ^ 2) ^
        (1 / 2 : ℝ) <
      linearSamplingWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (b * 2) := by
  have hb2 : b * 2 < 3 := by omega
  simp only [linearSamplingWidth_euclideanSpace, hb2, ↓reduceIte]
  have htsum : (∑' k : ℕ,
      linearWidth ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) Measure.count (2 + k) ^ 2) = 1 := by
    rw [tsum_eq_single 0]
    · simp [linearWidth_euclideanSpace]
    · intro k hk0
      have hge : ¬ 2 + k < 3 := by omega
      simp [linearWidth_euclideanSpace, hge]
  rw [htsum, mul_one]
  exact Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)

/-- **Divergence witness on $\ell_2(\mathbb{N})$ for `r = 2`** (proved under standard Lean axioms):
on `lp (fun _ : ℕ ↦ ℝ) 2` over `(ℕ, Measure.count)`, every linear sampling width equals `1`, while
`k ↦ linearWidth ... k ^ 2` fails to be summable. -/
theorem not_summable_linearWidth_sq_lpTwoNat :
    (∀ m : ℕ, linearSamplingWidth ℝ (lp (fun _ ↦ ℝ : ℕ → Type) 2) ℕ Measure.count m = 1) ∧
      ¬ Summable (fun k : ℕ ↦
        linearWidth ℝ (lp (fun _ ↦ ℝ : ℕ → Type) 2) ℕ Measure.count k ^ 2) := by
  refine ⟨linearSamplingWidth_lpTwoNat ℝ, ?_⟩
  simp only [linearWidth_lpTwoNat, one_pow]
  exact fun h ↦ zero_ne_one (tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds)

end MeasureTheory
