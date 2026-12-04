module

public import PaperLib.Analysis.ParadifferentialPropagation.Paraproduct

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuity of Bony's Resonant Remainder and Negative-Smoothness Divergence

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let
`F₁`, `F₂`, `F₃` be complex Banach spaces. Using the ball spectral localization of near-diagonal
resonant blocks, this module proves continuity and absolute `Lᵖ` summability of Bony's resonant
remainder `R_B(u, v)` for positive total smoothness `0 < s₁ + s₂`
(`TauCeti.BesovSpace.resonantRemainderCLM`) as well as at the critical zero-sum endpoint
`s₁ + s₂ = 0`, `q₁⁻¹ + q₂⁻¹ = 1` into `B^0_{p, ∞}`
(`TauCeti.BesovSpace.resonantRemainderZeroCLM`), and establishes sharpness for `s₁ + s₂ < 0` on
`(ℝ, ℂ)` via modulated Schwartz wavepackets whose zero-frequency integral diverges.

## Main declarations

* `TauCeti.BesovSpace.resonantRemainderCLM`, `TauCeti.BesovSpace.summable_norm_resonantBlock`,
  `TauCeti.BesovSpace.tendsto_sum_resonantBlock`,
  `TauCeti.BesovSpace.exists_norm_resonantRemainderCLM_le`: continuity, absolute `Lᵖ` summability,
  distributional convergence, and uniform norm bound for `0 < s₁ + s₂`.
* `TauCeti.BesovSpace.resonantRemainderZeroCLM`,
  `TauCeti.BesovSpace.summable_norm_resonantBlock_of_add_eq_zero`,
  `TauCeti.BesovSpace.exists_norm_resonantRemainderZeroCLM_le`: critical `s₁ + s₂ = 0`,
  `q₁⁻¹ + q₂⁻¹ = 1` continuity into `B^0_{p, ∞}(E; F₃)`.
* `TauCeti.BesovSpace.exists_schwartz_seq_besov_bdd_tendsto_integral_mul_atTop`: sharpness witness
  on `(ℝ, ℂ)` for `s₁ + s₂ < 0`.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric Set TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace SchwartzMap

namespace TauCeti.BesovSpace

/-! ### 4. Continuity of Bony's Resonant Remainder and `s₁ + s₂ < 0` Divergence -/

section ResonantOperators

variable {E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [CompleteSpace F₃]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_lp_backward_shift_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {α : ℕ → ℝ}
    (hα_nonneg : ∀ d, 0 ≤ α d) (hα_sum : Summable α) (c : lp (fun _ : ℕ ↦ ℝ) q)
    (hc_nonneg : ∀ k, 0 ≤ c k) (L : ℕ) :
    ∃ W : lp (fun _ : ℕ ↦ ℝ) q, ‖W‖ ≤ (∑' d, α d) * ‖c‖ ∧
      ∀ (j N : ℕ), ∑ k ∈ Finset.Ico (j - L) N, α (k + L - j) * c k ≤ W j := by
  have hinj (d : ℕ) : {j : ℕ | L ≤ j + d}.InjOn (fun j ↦ j + d - L) := fun j₁ hj₁ j₂ hj₂ h ↦ by
    change L ≤ j₁ + d at hj₁; change L ≤ j₂ + d at hj₂; dsimp only at h; omega
  let T : ℕ → lp (fun _ : ℕ ↦ ℝ) q := fun d ↦
    ⟨{j : ℕ | L ≤ j + d}.indicator (c ∘ fun j ↦ j + d - L), (lp.memℓp c).indicator_comp (hinj d)⟩
  have hT_norm (d : ℕ) : ‖T d‖ ≤ ‖c‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (hinj d) fun _ ↦ rfl
  have hsum_norm : Summable (fun d : ℕ ↦ ‖α d • T d‖) :=
    (hα_sum.mul_right ‖c‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg d)]
      exact mul_le_mul_of_nonneg_left (hT_norm d) (hα_nonneg d)
  let W : lp (fun _ : ℕ ↦ ℝ) q := ∑' d, α d • T d
  have hW_norm : ‖W‖ ≤ (∑' d, α d) * ‖c‖ :=
    calc ‖W‖ ≤ ∑' d, ‖α d • T d‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' d, α d * ‖c‖ := hsum_norm.tsum_le_tsum
          (fun d ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hα_nonneg d)]
            exact mul_le_mul_of_nonneg_left (hT_norm d) (hα_nonneg d))
          (hα_sum.mul_right ‖c‖)
      _ = (∑' d, α d) * ‖c‖ := tsum_mul_right
  refine ⟨W, hW_norm, fun j N ↦ ?_⟩
  have heval : HasSum (fun d : ℕ ↦ α d * T d j) (W j) := by
    have h1 := hsum_norm.of_norm.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q j)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q j).continuous
    exact h1.congr_fun fun d ↦ by simp [lp.evalCLM_apply]
  have hterm_nonneg (d : ℕ) : 0 ≤ α d * T d j := by
    refine mul_nonneg (hα_nonneg d) ?_
    change 0 ≤ {n : ℕ | L ≤ n + d}.indicator (c ∘ fun n ↦ n + d - L) j
    by_cases hd : L ≤ j + d <;> simp [hd, hc_nonneg]
  classical
  let img : Finset ℕ := (Finset.Ico (j - L) N).image (fun k ↦ k + L - j)
  have hrew : ∑ k ∈ Finset.Ico (j - L) N, α (k + L - j) * c k = ∑ d ∈ img, α d * T d j := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j - L ≤ k := (Finset.mem_Ico.1 hk).1
      have hd : L ≤ j + (k + L - j) := by omega
      have hidx : j + (k + L - j) - L = k := by omega
      have hTd : T (k + L - j) j = c k := by
        change {n : ℕ | L ≤ n + (k + L - j)}.indicator (c ∘ fun n ↦ n + (k + L - j) - L) j = c k
        rw [Set.indicator_of_mem hd, Function.comp_apply, hidx]
      rw [hTd]
    · intro k₁ hk₁ k₂ hk₂ h; dsimp only at h
      have := (Finset.mem_Ico.1 hk₁).1; have := (Finset.mem_Ico.1 hk₂).1; omega
  rw [hrew]
  exact (heval.summable.sum_le_tsum img fun d _ ↦ hterm_nonneg d).trans_eq heval.tsum_eq

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem resonantBlock_add_left {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f₁ f₂ : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.resonantBlock φ B p₁ p₂ p (fun m ↦ f₁ m + f₂ m) g k =
      Lp.resonantBlock φ B p₁ p₂ p f₁ g k + Lp.resonantBlock φ B p₁ p₂ p f₂ g k := by
  simp only [Lp.resonantBlock_apply, map_add, _root_.add_apply, Finset.sum_add_distrib]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem resonantBlock_smul_left {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (c : ℂ) (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.resonantBlock φ B p₁ p₂ p (fun m ↦ c • f m) g k =
      c • Lp.resonantBlock φ B p₁ p₂ p f g k := by
  simp only [Lp.resonantBlock_apply, map_smul, _root_.smul_apply, Finset.smul_sum]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem resonantBlock_add_right {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g₁ g₂ : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.resonantBlock φ B p₁ p₂ p f (fun m ↦ g₁ m + g₂ m) k =
      Lp.resonantBlock φ B p₁ p₂ p f g₁ k + Lp.resonantBlock φ B p₁ p₂ p f g₂ k := by
  simp only [Lp.resonantBlock_apply, map_add, Finset.sum_add_distrib]

omit [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃] in
private theorem resonantBlock_smul_right {φ : ContDiffBump (0 : E)}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (c : ℂ) (f : ℕ → Lp F₁ p₁ (volume : Measure E))
    (g : ℕ → Lp F₂ p₂ (volume : Measure E)) (k : ℕ) :
    Lp.resonantBlock φ B p₁ p₂ p f (fun m ↦ c • g m) k =
      c • Lp.resonantBlock φ B p₁ p₂ p f g k := by
  simp only [Lp.resonantBlock_apply, map_smul, Finset.smul_sum]

private theorem exists_resonant_weighted_lp_le (φ : ContDiffBump (0 : E)) (s₁ s₂ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u : BesovSpace G₁ φ s₁ p₁ q₁) (v : BesovSpace G₂ φ s₂ p₂ q₂),
      ∃ cSeq : lp (fun _ : ℕ ↦ ℝ) q,
        (∀ k : ℕ, 0 ≤ cSeq k) ∧
        (∀ k : ℕ, (2 : ℝ) ^ ((s₁ + s₂) * k) *
          ‖Lp.resonantBlock φ B p₁ p₂ p u.block v.block k‖ ≤ cSeq k) ∧
        ‖cSeq‖ ≤ C₁ * ‖B‖ * ‖u‖ * ‖v‖ := by
  set M := φ.bonyOffset
  refine ⟨(2 : ℝ) ^ (|s₂| * M) * (2 * M), by positivity,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂ q} _ _ _ _ _ _ _ _ B u v ↦ ?_⟩
  let bu : lp (fun _ : ℕ ↦ ℝ) q₁ := ⟨fun k ↦ ‖u.weightedBlocks k‖, (lp.memℓp _).norm⟩
  let bv : lp (fun _ : ℕ ↦ ℝ) q₂ := ⟨fun m ↦ ‖v.weightedBlocks m‖, (lp.memℓp _).norm⟩
  let win : lp (fun _ : ℕ ↦ ℝ) q₂ :=
    ⟨fun k ↦ ∑ m ∈ Finset.Ico (k - M) (k + M), bv m, (lp.memℓp bv).sum_Ico_sub_add M⟩
  obtain ⟨cSeq, hc_apply, hc_le_norm⟩ :=
    BesovSpace.exists_lp_mul_le (q := q)
      (‖B‖ * (2 : ℝ) ^ (|s₂| * M)) (by positivity) bu win
  have hbu_apply (k : ℕ) : bu k = (2 : ℝ) ^ (s₁ * k) * ‖u.block k‖ :=
    norm_weightedBlocks_apply u k
  have hwin_apply (k : ℕ) : win k = ∑ m ∈ Finset.Ico (k - M) (k + M), ‖v.weightedBlocks m‖ := rfl
  refine ⟨cSeq, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [hc_apply, hbu_apply, hwin_apply]
    exact mul_nonneg (mul_nonneg (norm_nonneg B) (by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · rw [hc_apply, hbu_apply, hwin_apply, Lp.resonantBlock_apply]
    have hsub : Finset.Ico (k + 1 - M) (k + M) ⊆ Finset.Ico (k - M) (k + M) :=
      Finset.Ico_subset_Ico (by omega) le_rfl
    have hsum_le : (2 : ℝ) ^ (s₂ * k) *
        ‖∑ m ∈ Finset.Ico (k + 1 - M) (k + M), B.holderL volume p₁ p₂ p (u.block k) (v.block m)‖ ≤
        ‖B‖ * (2 : ℝ) ^ (|s₂| * M) * ‖u.block k‖ *
          ∑ m ∈ Finset.Ico (k - M) (k + M), ‖v.weightedBlocks m‖ := by
      calc (2 : ℝ) ^ (s₂ * k) *
            ‖∑ m ∈ Finset.Ico (k + 1 - M) (k + M),
              B.holderL volume p₁ p₂ p (u.block k) (v.block m)‖
          ≤ (2 : ℝ) ^ (s₂ * k) *
              ∑ m ∈ Finset.Ico (k + 1 - M) (k + M), ‖B‖ * ‖u.block k‖ * ‖v.block m‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun m _ ↦ ?_)) (by positivity)
            rw [ContinuousLinearMap.holderL_apply_apply]
            exact B.norm_holder_apply_apply_le _ _
        _ ≤ (2 : ℝ) ^ (s₂ * k) *
              ∑ m ∈ Finset.Ico (k - M) (k + M), ‖B‖ * ‖u.block k‖ * ‖v.block m‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
              (by positivity)
        _ ≤ ∑ m ∈ Finset.Ico (k - M) (k + M),
              ‖B‖ * (2 : ℝ) ^ (|s₂| * M) * ‖u.block k‖ * ‖v.weightedBlocks m‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm' := Finset.mem_Ico.1 hm
            have hrpow : (2 : ℝ) ^ (s₂ * k) ≤ (2 : ℝ) ^ (|s₂| * M) * (2 : ℝ) ^ (s₂ * m) := by
              refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two s₂
                (abs_sub_le_iff.2 ⟨?_, ?_⟩)
              all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
            rw [norm_weightedBlocks_apply]
            calc (2 : ℝ) ^ (s₂ * k) * (‖B‖ * ‖u.block k‖ * ‖v.block m‖)
                ≤ ((2 : ℝ) ^ (|s₂| * M) * (2 : ℝ) ^ (s₂ * m)) *
                    (‖B‖ * ‖u.block k‖ * ‖v.block m‖) :=
                  mul_le_mul_of_nonneg_right hrpow (by positivity)
              _ = ‖B‖ * (2 : ℝ) ^ (|s₂| * M) * ‖u.block k‖ *
                    ((2 : ℝ) ^ (s₂ * m) * ‖v.block m‖) := by ring
        _ = ‖B‖ * (2 : ℝ) ^ (|s₂| * M) * ‖u.block k‖ *
              ∑ m ∈ Finset.Ico (k - M) (k + M), ‖v.weightedBlocks m‖ :=
            (Finset.mul_sum _ _ _).symm
    rw [show (s₁ + s₂) * k = s₁ * k + s₂ * k by ring, Real.rpow_add two_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  · have hwin : ‖win‖ ≤ 2 * M * ‖v‖ :=
      (lp.norm_le_of_forall_eq_sum_Ico_sub_add M fun _ ↦ rfl).trans
        (mul_le_mul_of_nonneg_left (BesovSpace.norm_abs_weightedBlocks_le v) (by positivity))
    exact (hc_le_norm.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (BesovSpace.norm_abs_weightedBlocks_le u) (by positivity))
      hwin (norm_nonneg win) (by positivity))).trans_eq (by ring)

private theorem exists_resonant_pos_besov (φ : ContDiffBump (0 : E)) {s₁ s₂ : ℝ}
    (hs : 0 < s₁ + s₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u : BesovSpace G₁ φ s₁ p₁ q₁) (v : BesovSpace G₂ φ s₂ p₂ q₂),
      Summable (fun k : ℕ ↦ ‖Lp.resonantBlock φ B p₁ p₂ p u.block v.block k‖) ∧
      ∃ R : BesovSpace G₃ φ (s₁ + s₂) p q,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          ((Lp.resonantBlock φ B p₁ p₂ p u.block v.block k :
            Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃))) atTop (𝓝 R.toDistr) ∧
          ‖R‖ ≤ C * ‖B‖ * ‖u‖ * ‖v‖ := by
  set s : ℝ := s₁ + s₂
  obtain ⟨C₁, hC₁, hcSeq⟩ := exists_resonant_weighted_lp_le (E := E) φ s₁ s₂
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le φ
  obtain ⟨L₀, _, _, hL₀_hi⟩ := BesovSpace.exists_annular_overlap_offset (c₁ := 1)
    (c₂ := (1 + 2 ^ φ.bonyOffset) * φ.rOut) one_pos φ
  set L : ℕ := L₀ + 1
  have h2s : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  let α : ℕ → ℝ := fun d ↦ (2 : ℝ) ^ (s * L) * ((2 : ℝ) ^ (-s)) ^ d
  have hα_nn (d : ℕ) : 0 ≤ α d := by dsimp only [α]; positivity
  have hα_sum : Summable α :=
    (summable_geometric_of_lt_one (by positivity) h2s).mul_left ((2 : ℝ) ^ (s * L))
  have hα_tsum : ∑' d, α d = (2 : ℝ) ^ (s * L) * (1 - 2 ^ (-s))⁻¹ := by
    dsimp only [α]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h2s]
  set C : ℝ := K * (2 : ℝ) ^ (s * L) * (1 - 2 ^ (-s))⁻¹ * C₁
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg hK0 (by positivity))
    (inv_nonneg.2 (sub_nonneg.2 h2s.le))) hC₁
  refine ⟨C, hC0, fun {_ _ G₃} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂ q} _ _ _ _ _ _ _ _ B u v ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨cSeq, hc_nn, hc_le, hc_norm⟩ :=
    hcSeq (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) (q := q) B u v
  let r : ℕ → Lp G₃ p (volume : Measure E) := Lp.resonantBlock φ B p₁ p₂ p u.block v.block
  have hr_sum : Summable (fun k : ℕ ↦ ‖r k‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) h2s).mul_left ‖cSeq‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hck : cSeq k ≤ ‖cSeq‖ :=
      (le_abs_self _).trans (by simpa using lp.norm_apply_le_norm hq0 cSeq k)
    calc ‖r k‖ = (2 : ℝ) ^ (-s * k) * ((2 : ℝ) ^ (s * k) * ‖r k‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
      _ ≤ (2 : ℝ) ^ (-s * k) * ‖cSeq‖ :=
          mul_le_mul_of_nonneg_left ((hc_le k).trans hck) (by positivity)
      _ = ‖cSeq‖ * ((2 : ℝ) ^ (-s)) ^ k := by rw [← Real.rpow_mul_natCast zero_le_two, mul_comm]
  refine ⟨hr_sum, ?_⟩
  set R_lp : Lp G₃ p (volume : Measure E) := ∑' k, r k
  have hlim_lp : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, r k) atTop (𝓝 R_lp) :=
    hr_sum.of_norm.hasSum.tendsto_sum_nat
  have hlim_distr : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (r k : 𝓢'(E, G₃))) atTop
      (𝓝 (R_lp : 𝓢'(E, G₃))) :=
    ((Lp.toTemperedDistributionCLM G₃ volume p).continuous.tendsto R_lp).comp hlim_lp |>.congr
      fun N ↦ by simp
  have horth (j k : ℕ) (hkj : k + L ≤ j) :
      littlewoodPaleyBlock G₃ φ j (r k : 𝓢'(E, G₃)) = 0 := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by dsimp only [L] at hkj; omega)
    rw [littlewoodPaleyBlock_apply]
    refine BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn
      (isVanishingOn_fourier_resonantBlock φ B (coe_block u) (coe_block v) k) ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans
      ((φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans fun ξ hξ hmem ↦ ?_)
    have hgt : ((1 + 2 ^ φ.bonyOffset) * φ.rOut) * (2 : ℝ) ^ (k + 1) <
        (2 : ℝ) ^ j' * φ.rIn := by
      have h1 := hL₀_hi (j' + 1) (k + 1) (Nat.succ_pos k) (by dsimp only [L] at hkj; omega)
      rwa [Nat.add_sub_cancel] at h1
    have hle := mem_closedBall_zero_iff.1 hmem
    have h2k : ((1 + 2 ^ φ.bonyOffset) * (2 : ℝ) ^ k * φ.rOut) ≤
        ((1 + 2 ^ φ.bonyOffset) * φ.rOut) * (2 : ℝ) ^ (k + 1) := by
      have hc0 : 0 ≤ (1 + (2 : ℝ) ^ φ.bonyOffset) * φ.rOut :=
        mul_nonneg (by positivity) φ.rOut_pos.le
      calc (1 + 2 ^ φ.bonyOffset) * (2 : ℝ) ^ k * φ.rOut
          = ((1 + 2 ^ φ.bonyOffset) * φ.rOut) * (2 : ℝ) ^ k := by ring
        _ ≤ ((1 + 2 ^ φ.bonyOffset) * φ.rOut) * (2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) hc0
    linarith [hξ.1]
  obtain ⟨W, hW_norm, hW_pt⟩ := exists_lp_backward_shift_le hα_nn hα_sum cSeq hc_nn L
  choose f_blk hf_blk _ using fun j ↦ hK j R_lp
  choose g_jk hg_jk hgn_jk using fun j k ↦ hK j (r k)
  have hf_le (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖f_blk j‖ ≤ K * W j := by
    have hj_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g_jk j k) atTop (𝓝 (f_blk j)) := by
      have hsum_g : Summable (fun k : ℕ ↦ ‖g_jk j k‖) :=
        (hr_sum.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ hgn_jk j k
      have hg_d := (hsum_g.of_norm.hasSum.map (Lp.toTemperedDistributionCLM G₃ volume p)
        (Lp.toTemperedDistributionCLM G₃ volume p).continuous).tendsto_sum_nat
      have hblk_d := ((littlewoodPaleyBlock G₃ φ j).continuous.tendsto (R_lp : 𝓢'(E, G₃))).comp
        hlim_distr
      have heq_d : ((∑' k, g_jk j k : Lp G₃ p volume) : 𝓢'(E, G₃)) = (f_blk j : 𝓢'(E, G₃)) := by
        refine tendsto_nhds_unique (hg_d.congr fun N ↦ ?_) (hf_blk j ▸ hblk_d)
        simp only [Function.comp_apply, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (hg_jk j k).symm
      have heq_lp : (∑' k, g_jk j k) = f_blk j :=
        LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot heq_d
      exact heq_lp ▸ hsum_g.of_norm.hasSum.tendsto_sum_nat
    refine le_of_tendsto ((hj_lim.norm).const_mul ((2 : ℝ) ^ (s * j))) ?_
    filter_upwards [eventually_ge_atTop (j - L)] with N hN
    have hvan_g (k : ℕ) (hk : k < j - L) : g_jk j k = 0 :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, map_zero, Lp.toTemperedDistributionCLM_apply, ← hg_jk j k]
        exact horth j k (by omega)
    have hsplit : ∑ k ∈ Finset.range N, g_jk j k = ∑ k ∈ Finset.Ico (j - L) N, g_jk j k := by
      refine (Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
        fun k hk hkIco ↦ ?_).symm
      have hkN := Finset.mem_range.1 hk
      exact hvan_g k (by rw [Finset.mem_Ico] at hkIco; omega)
    rw [hsplit]
    calc (2 : ℝ) ^ (s * j) * ‖∑ k ∈ Finset.Ico (j - L) N, g_jk j k‖
        ≤ (2 : ℝ) ^ (s * j) * ∑ k ∈ Finset.Ico (j - L) N, K * ‖r k‖ :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hgn_jk j k)) (by positivity)
      _ = K * ∑ k ∈ Finset.Ico (j - L) N, α (k + L - j) * ((2 : ℝ) ^ (s * k) * ‖r k‖) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hjk : j ≤ k + L := by have := (Finset.mem_Ico.1 hk).1; omega
          dsimp only [α]
          rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
          have hexp : (2 : ℝ) ^ (s * j) =
              (2 : ℝ) ^ (s * L + -s * ((k + L - j : ℕ) : ℝ)) * (2 : ℝ) ^ (s * k) := by
            rw [← Real.rpow_add two_pos, Nat.cast_sub hjk, Nat.cast_add k L]; congr 1; ring
          rw [hexp]; ring
      _ ≤ K * ∑ k ∈ Finset.Ico (j - L) N, α (k + L - j) * cSeq k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hc_le k) (hα_nn _)) hK0
      _ ≤ K * W j := mul_le_mul_of_nonneg_left (hW_pt j N) hK0
  have hmem : (R_lp : 𝓢'(E, G₃)).MemBesov φ s p q := by
    refine memBesov_iff.2 ⟨f_blk, hf_blk, ((lp.memℓp W).const_mul K).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hf_le j
  let R : BesovSpace G₃ φ s p q := hmem.toBesovSpace
  have hR_blk (j : ℕ) : R.block j = f_blk j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, coe_block, MemBesov.toDistr_toBesovSpace, hf_blk]
  have hR_norm : ‖R‖ ≤ C * ‖B‖ * ‖u‖ * ‖v‖ := by
    rw [← norm_weightedBlocks]
    have h1 : ‖R.weightedBlocks‖ ≤ K * ‖W‖ := by
      calc ‖R.weightedBlocks‖
          ≤ ‖K • W‖ := lp.norm_mono hq0 fun j ↦ by
              have hWj_nn : 0 ≤ W j := (le_of_eq (by simp)).trans (hW_pt j 0)
              rw [norm_weightedBlocks_apply, hR_blk j, lp.coeFn_smul, Pi.smul_apply, norm_smul,
                Real.norm_of_nonneg hK0, Real.norm_of_nonneg hWj_nn]
              exact hf_le j
        _ = K * ‖W‖ := by rw [norm_smul, Real.norm_of_nonneg hK0]
    rw [hα_tsum] at hW_norm
    calc ‖R.weightedBlocks‖
        ≤ K * ((2 : ℝ) ^ (s * L) * (1 - 2 ^ (-s))⁻¹ * ‖cSeq‖) :=
          h1.trans (mul_le_mul_of_nonneg_left hW_norm hK0)
      _ ≤ K * ((2 : ℝ) ^ (s * L) * (1 - 2 ^ (-s))⁻¹ * (C₁ * ‖B‖ * ‖u‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hc_norm
              (mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 h2s.le)))) hK0
      _ = C * ‖B‖ * ‖u‖ * ‖v‖ := by dsimp only [C]; ring
  exact ⟨R, (MemBesov.toDistr_toBesovSpace hmem).symm ▸ hlim_distr, hR_norm⟩

/-- **Bony's resonant remainder for positive total smoothness (`0 < s₁ + s₂`).**
Whenever `0 < s₁ + s₂`, `p₁⁻¹ + p₂⁻¹ = p⁻¹`, and `q₁⁻¹ + q₂⁻¹ = q⁻¹`, `(u, v) ↦ R_B(u, v)` defines a
continuous `ℂ`-bilinear operator
`B^{s₁}_{p₁, q₁}(E; F₁) →L[ℂ] B^{s₂}_{p₂, q₂}(E; F₂) →L[ℂ] B^{s₁ + s₂}_{p, q}(E; F₃)`. -/
def resonantRemainderCLM (φ : ContDiffBump (0 : E)) {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂)
    (p₁ p₂ p q₁ q₂ q : ℝ≥0∞) [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) :
    BesovSpace F₁ φ s₁ p₁ q₁ →L[ℂ] BesovSpace F₂ φ s₂ p₂ q₂ →L[ℂ]
      BesovSpace F₃ φ (s₁ + s₂) p q :=
  let ex := exists_resonant_pos_besov (E := E) φ hs
  BesovSpace.mkBesovBilinearCLM
    (fun u v ↦ Lp.resonantBlock φ B p₁ p₂ p u.block v.block)
    (fun u v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) (q := q) B u v).2.choose)
    (ex.choose * ‖B‖)
    (fun u₁ u₂ v k ↦ by
      rw [show (u₁ + u₂).block = fun m ↦ u₁.block m + u₂.block m from funext (block_add u₁ u₂)]
      exact resonantBlock_add_left (p₁ := p₁) (p₂ := p₂) (p := p) B u₁.block u₂.block v.block k)
    (fun c u v k ↦ by
      rw [show (c • u).block = fun m ↦ c • u.block m from funext (block_smul c u)]
      exact resonantBlock_smul_left (p₁ := p₁) (p₂ := p₂) (p := p) B c u.block v.block k)
    (fun u v₁ v₂ k ↦ by
      rw [show (v₁ + v₂).block = fun m ↦ v₁.block m + v₂.block m from funext (block_add v₁ v₂)]
      exact resonantBlock_add_right (p₁ := p₁) (p₂ := p₂) (p := p) B u.block v₁.block v₂.block k)
    (fun c u v k ↦ by
      rw [show (c • v).block = fun m ↦ c • v.block m from funext (block_smul c v)]
      exact resonantBlock_smul_right (p₁ := p₁) (p₂ := p₂) (p := p) B c u.block v.block k)
    (fun u v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) (q := q) B u v).2.choose_spec.1)
    (fun u v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) (q := q) B u v).2.choose_spec.2)

/-- **Absolute `Lᵖ` summability of Bony's resonant series (`0 < s₁ + s₂`).** -/
theorem summable_norm_resonantBlock {φ : ContDiffBump (0 : E)} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u : BesovSpace F₁ φ s₁ p₁ q₁) (v : BesovSpace F₂ φ s₂ p₂ q₂) :
    Summable (fun k : ℕ ↦ ‖Lp.resonantBlock φ B p₁ p₂ p u.block v.block k‖) :=
  ((exists_resonant_pos_besov (E := E) φ hs).choose_spec.2
    (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) (q := q) B u v).1

/-- **Distributional partial-sum convergence of `resonantRemainderCLM`.** -/
theorem tendsto_sum_resonantBlock {φ : ContDiffBump (0 : E)} {s₁ s₂ : ℝ} (hs : 0 < s₁ + s₂)
    {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u : BesovSpace F₁ φ s₁ p₁ q₁) (v : BesovSpace F₂ φ s₂ p₂ q₂) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      ((Lp.resonantBlock φ B p₁ p₂ p u.block v.block k :
        Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)))
      atTop (𝓝 (resonantRemainderCLM φ hs p₁ p₂ p q₁ q₂ q B u v).toDistr) :=
  by
    rw [resonantRemainderCLM, BesovSpace.mkBesovBilinearCLM_apply]
    exact ((exists_resonant_pos_besov (E := E) φ hs).choose_spec.2
      (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) (q := q) B u v).2.choose_spec.1

/-- **Uniform norm bound for `resonantRemainderCLM`.**
There exists `C ≥ 0` depending only on `E`, `φ`, `s₁`, and `s₂` (`0 < s₁ + s₂`) such that
`‖resonantRemainderCLM φ hs p₁ p₂ p q₁ q₂ q B u v‖ ≤ C * ‖B‖ * ‖u‖ * ‖v‖`. -/
theorem exists_norm_resonantRemainderCLM_le (φ : ContDiffBump (0 : E)) {s₁ s₂ : ℝ}
    (hs : 0 < s₁ + s₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ q : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ q]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [Fact (1 ≤ q)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u : BesovSpace G₁ φ s₁ p₁ q₁) (v : BesovSpace G₂ φ s₂ p₂ q₂),
      ‖resonantRemainderCLM φ hs p₁ p₂ p q₁ q₂ q B u v‖ ≤ C * ‖B‖ * ‖u‖ * ‖v‖ :=
  let ex := exists_resonant_pos_besov (E := E) φ hs
  ⟨ex.choose, ex.choose_spec.1,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂ q} _ _ _ _ _ _ _ _ B u v ↦ by
      rw [resonantRemainderCLM, BesovSpace.mkBesovBilinearCLM_apply]
      exact (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
        (q₁ := q₁) (q₂ := q₂) (q := q) B u v).2.choose_spec.2⟩

private theorem exists_resonant_zero_besov (φ : ContDiffBump (0 : E)) {s₁ s₂ : ℝ}
    (hs : s₁ + s₂ = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ 1]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u : BesovSpace G₁ φ s₁ p₁ q₁) (v : BesovSpace G₂ φ s₂ p₂ q₂),
      Summable (fun k : ℕ ↦ ‖Lp.resonantBlock φ B p₁ p₂ p u.block v.block k‖) ∧
      ∃ R : BesovSpace G₃ φ 0 p ∞,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
          ((Lp.resonantBlock φ B p₁ p₂ p u.block v.block k :
            Lp G₃ p (volume : Measure E)) : 𝓢'(E, G₃))) atTop (𝓝 R.toDistr) ∧
          ‖R‖ ≤ C₀ * ‖B‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨C₁, hC₁, hcSeq⟩ := exists_resonant_weighted_lp_le (E := E) φ s₁ s₂
  obtain ⟨K, hK0, hK⟩ := Lp.exists_norm_toBesovSpaceCLM_le φ
  refine ⟨K * C₁, mul_nonneg hK0 hC₁,
    fun {_ _ G₃} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂} _ _ _ _ _ _ _ B u v ↦ ?_⟩
  obtain ⟨cSeq, hc_nn, hc_le, hc_norm⟩ :=
    hcSeq (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) (q := 1) B u v
  let r : ℕ → Lp G₃ p (volume : Measure E) := Lp.resonantBlock φ B p₁ p₂ p u.block v.block
  have hr_le (k : ℕ) : ‖r k‖ ≤ cSeq k := by
    have h := hc_le k; rwa [hs, zero_mul, Real.rpow_zero, one_mul] at h
  have hc_hasSum : HasSum (fun k : ℕ ↦ cSeq k) ‖cSeq‖ :=
    (lp.hasSum_norm_one cSeq).congr_fun fun k ↦ (Real.norm_of_nonneg (hc_nn k)).symm
  have hr_sum : Summable (fun k : ℕ ↦ ‖r k‖) :=
    hc_hasSum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hr_le
  set R_lp : Lp G₃ p (volume : Measure E) := ∑' k, r k
  have hR_lp_norm : ‖R_lp‖ ≤ C₁ * ‖B‖ * ‖u‖ * ‖v‖ :=
    (norm_tsum_le_tsum_norm hr_sum).trans
      ((hr_sum.tsum_le_tsum hr_le hc_hasSum.summable).trans (hc_hasSum.tsum_eq.trans_le hc_norm))
  let R : BesovSpace G₃ φ 0 p ∞ := Lp.toBesovSpaceCLM G₃ φ p R_lp
  have hlim_distr : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (r k : 𝓢'(E, G₃))) atTop
      (𝓝 R.toDistr) := by
    rw [Lp.toDistr_toBesovSpaceCLM]
    exact ((Lp.toTemperedDistributionCLM G₃ volume p).continuous.tendsto R_lp).comp
      hr_sum.of_norm.hasSum.tendsto_sum_nat |>.congr fun N ↦ by simp
  exact ⟨hr_sum, R, hlim_distr,
    ((hK R_lp).trans (mul_le_mul_of_nonneg_left hR_lp_norm hK0)).trans_eq (by ring)⟩

/-- **Bony's resonant remainder at the critical endpoint (`s₁ + s₂ = 0`, `q₁⁻¹ + q₂⁻¹ = 1`).**
When `s₁ + s₂ = 0`, `p₁⁻¹ + p₂⁻¹ = p⁻¹`, and `q₁⁻¹ + q₂⁻¹ = 1`, the resonant series defines a
continuous `ℂ`-bilinear operator into `B^0_{p, ∞}(E; F₃)`. -/
def resonantRemainderZeroCLM (φ : ContDiffBump (0 : E)) {s₁ s₂ : ℝ} (hs : s₁ + s₂ = 0)
    (p₁ p₂ p q₁ q₂ : ℝ≥0∞) [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ 1]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) :
    BesovSpace F₁ φ s₁ p₁ q₁ →L[ℂ] BesovSpace F₂ φ s₂ p₂ q₂ →L[ℂ]
      BesovSpace F₃ φ 0 p ∞ :=
  let ex := exists_resonant_zero_besov (E := E) φ hs
  BesovSpace.mkBesovBilinearCLM
    (fun u v ↦ Lp.resonantBlock φ B p₁ p₂ p u.block v.block)
    (fun u v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) B u v).2.choose)
    (ex.choose * ‖B‖)
    (fun u₁ u₂ v k ↦ by
      rw [show (u₁ + u₂).block = fun m ↦ u₁.block m + u₂.block m from funext (block_add u₁ u₂)]
      exact resonantBlock_add_left (p₁ := p₁) (p₂ := p₂) (p := p) B u₁.block u₂.block v.block k)
    (fun c u v k ↦ by
      rw [show (c • u).block = fun m ↦ c • u.block m from funext (block_smul c u)]
      exact resonantBlock_smul_left (p₁ := p₁) (p₂ := p₂) (p := p) B c u.block v.block k)
    (fun u v₁ v₂ k ↦ by
      rw [show (v₁ + v₂).block = fun m ↦ v₁.block m + v₂.block m from funext (block_add v₁ v₂)]
      exact resonantBlock_add_right (p₁ := p₁) (p₂ := p₂) (p := p) B u.block v₁.block v₂.block k)
    (fun c u v k ↦ by
      rw [show (c • v).block = fun m ↦ c • v.block m from funext (block_smul c v)]
      exact resonantBlock_smul_right (p₁ := p₁) (p₂ := p₂) (p := p) B c u.block v.block k)
    (fun u v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) B u v).2.choose_spec.1)
    (fun u v ↦ (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂) B u v).2.choose_spec.2)

/-- **Absolute `Lᵖ` summability of Bony's resonant series at `s₁ + s₂ = 0`.** -/
theorem summable_norm_resonantBlock_of_add_eq_zero {φ : ContDiffBump (0 : E)} {s₁ s₂ : ℝ}
    (hs : s₁ + s₂ = 0) {p₁ p₂ p q₁ q₂ : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ 1]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u : BesovSpace F₁ φ s₁ p₁ q₁) (v : BesovSpace F₂ φ s₂ p₂ q₂) :
    Summable (fun k : ℕ ↦ ‖Lp.resonantBlock φ B p₁ p₂ p u.block v.block k‖) :=
  ((exists_resonant_zero_besov (E := E) φ hs).choose_spec.2
    (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) B u v).1

/-- **Distributional partial-sum convergence of `resonantRemainderZeroCLM`.** -/
theorem tendsto_sum_resonantBlock_of_add_eq_zero {φ : ContDiffBump (0 : E)} {s₁ s₂ : ℝ}
    (hs : s₁ + s₂ = 0) {p₁ p₂ p q₁ q₂ : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ 1]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (u : BesovSpace F₁ φ s₁ p₁ q₁) (v : BesovSpace F₂ φ s₂ p₂ q₂) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      ((Lp.resonantBlock φ B p₁ p₂ p u.block v.block k :
        Lp F₃ p (volume : Measure E)) : 𝓢'(E, F₃)))
      atTop (𝓝 (resonantRemainderZeroCLM φ hs p₁ p₂ p q₁ q₂ B u v).toDistr) := by
  rw [resonantRemainderZeroCLM, BesovSpace.mkBesovBilinearCLM_apply]
  exact ((exists_resonant_zero_besov (E := E) φ hs).choose_spec.2
    (p₁ := p₁) (p₂ := p₂) (p := p) (q₁ := q₁) (q₂ := q₂) B u v).2.choose_spec.1

/-- **Uniform norm bound for `resonantRemainderZeroCLM`.** -/
theorem exists_norm_resonantRemainderZeroCLM_le (φ : ContDiffBump (0 : E)) {s₁ s₂ : ℝ}
    (hs : s₁ + s₂ = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {G₁ G₂ G₃ : Type*}
      [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℂ G₃] [CompleteSpace G₃]
      {p₁ p₂ p q₁ q₂ : ℝ≥0∞} [p₁.HolderTriple p₂ p] [q₁.HolderTriple q₂ 1]
      [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
      [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
      (B : G₁ →L[ℂ] G₂ →L[ℂ] G₃)
      (u : BesovSpace G₁ φ s₁ p₁ q₁) (v : BesovSpace G₂ φ s₂ p₂ q₂),
      ‖resonantRemainderZeroCLM φ hs p₁ p₂ p q₁ q₂ B u v‖ ≤ C₀ * ‖B‖ * ‖u‖ * ‖v‖ :=
  let ex := exists_resonant_zero_besov (E := E) φ hs
  ⟨ex.choose, ex.choose_spec.1,
    fun {_ _ _} _ _ _ _ _ _ _ _ _ {p₁ p₂ p q₁ q₂} _ _ _ _ _ _ _ B u v ↦ by
      rw [resonantRemainderZeroCLM, BesovSpace.mkBesovBilinearCLM_apply]
      exact (ex.choose_spec.2 (p₁ := p₁) (p₂ := p₂) (p := p)
        (q₁ := q₁) (q₂ := q₂) B u v).2.choose_spec.2⟩

/-- **Sharpness at negative total smoothness (`s₁ + s₂ < 0`) on `(ℝ, ℂ)`.**
When `s₁ + s₂ < 0`, there exist Schwartz sequences `u, v : ℕ → 𝓢(ℝ, ℂ)` uniformly bounded in
`B^{s₁}_{2, 2}(ℝ; ℂ)` and `B^{s₂}_{2, 2}(ℝ; ℂ)` whose zero-frequency integral
`‖∫ x : ℝ, u N x * v N x‖` diverges to `+∞` as `N → ∞`. -/
theorem exists_schwartz_seq_besov_bdd_tendsto_integral_mul_atTop {s₁ s₂ : ℝ} (hs : s₁ + s₂ < 0)
    (φ : ContDiffBump (0 : ℝ)) :
    ∃ (u v : ℕ → 𝓢(ℝ, ℂ)) (C₁ C₂ : ℝ),
      (∀ N : ℕ, ‖SchwartzMap.toBesovSpaceCLM ℂ φ s₁ 2 2 (u N)‖ ≤ C₁) ∧
      (∀ N : ℕ, ‖SchwartzMap.toBesovSpaceCLM ℂ φ s₂ 2 2 (v N)‖ ≤ C₂) ∧
      Tendsto (fun N : ℕ ↦ ‖∫ x : ℝ, u N x * v N x‖) atTop atTop := by
  let φ' : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let g₀ : 𝓢(ℝ, ℂ) := (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  have hg₀ (η : ℝ) : g₀ η = (χ η : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _ η
  let χ₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ g₀
  let gShift (c : ℝ) : 𝓢(ℝ, ℂ) :=
    ((χ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c)).comp_left
      Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hF_shift (c x : ℝ) : (𝓕⁻ (gShift c)) x = (Real.fourierChar ⟪c, x⟫ : ℂ) * χ₀ x := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
      Real.fourierInv_eq]
    have hc (ξ : ℝ) : gShift c ξ = g₀ (ξ - c) :=
      (HasCompactSupport.toSchwartzMap_toFun _ _ ξ).trans (hg₀ (ξ - c)).symm
    simp_rw [hc, Circle.smul_def, smul_eq_mul]
    have htr := integral_sub_right_eq_self (μ := volume)
      (fun η : ℝ ↦ (Real.fourierChar ⟪η + c, x⟫ : ℂ) * g₀ η) c
    simp only [sub_add_cancel] at htr; rw [htr]
    have hpt (η : ℝ) : (Real.fourierChar ⟪η + c, x⟫ : ℂ) * g₀ η =
        (Real.fourierChar ⟪c, x⟫ : ℂ) * ((Real.fourierChar ⟪η, x⟫ : ℂ) * g₀ η) := by
      rw [inner_add_left, add_comm, Real.fourierChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
    simp_rw [hpt]; exact integral_const_mul _ _
  have hχ₀_star (x : ℝ) : starRingEnd ℂ (χ₀ x) = χ₀ x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_conj,
      ← integral_neg_eq_self (fun v : ℝ ↦ Real.fourierChar ⟪v, x⟫ • g₀ v)]
    refine integral_congr_ae (.of_forall fun v ↦ ?_); dsimp only
    rw [hg₀, hg₀, χ.neg, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      map_mul, Complex.conj_ofReal, Real.fourierChar_apply, Real.fourierChar_apply,
      inner_neg_left, ← Complex.exp_conj]
    congr 2; push_cast; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
  have hχ₀_pos : 0 < ∫ x : ℝ, ‖χ₀ x‖ ^ 2 := by
    have hne0 : χ₀ ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hg0 : g₀ = 0 := (FourierInvPair.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) g₀).symm.trans
        ((congrArg 𝓕 h0).trans (map_zero (fourierCLM ℂ 𝓢(ℝ, ℂ))))
      have h10 : g₀ 0 = 0 := by rw [hg0]; rfl
      rwa [hg₀, χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num)),
        Complex.ofReal_one] at h10
    exact lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
      (Ne.symm (mt (SchwartzMap.integral_norm_sq_eq_zero_iff (μ := volume)).1 hne0))
  let ξseq : ℕ → ℝ := fun N ↦ (7 / 4 : ℝ) * (2 : ℝ) ^ N
  let mkMod (s sgn : ℝ) (N : ℕ) : 𝓢(ℝ, ℂ) :=
    (((2 : ℝ) ^ (-s * (N + 1 : ℕ)) : ℝ) : ℂ) • 𝓕⁻ (gShift (sgn * ξseq N))
  have hmod_bound (s sgn : ℝ) (hsgn : |sgn| = 1) (N : ℕ) :
      ‖SchwartzMap.toBesovSpaceCLM ℂ φ s 2 2 (mkMod s sgn N)‖ ≤
        ‖(bumpEquiv ℂ φ' φ s 2 2).toContinuousLinearMap‖ * ‖χ₀.toLp 2 (volume : Measure ℝ)‖ := by
    set e := (bumpEquiv ℂ φ' φ s 2 2).toContinuousLinearMap
    have hsupp : ∀ k ξ, 𝓕 (mkMod s sgn N) ξ ≠ 0 →
        φ'.inhomogeneousLittlewoodPaley k ξ = if k = N + 1 then 1 else 0 := fun k ξ hξ ↦ by
      have hg_ne : χ (ξ - sgn * ξseq N) ≠ 0 := fun h0 ↦ hξ <| by
        have hF : 𝓕 (mkMod s sgn N) =
            (((2 : ℝ) ^ (-s * (N + 1 : ℕ)) : ℝ) : ℂ) • gShift (sgn * ξseq N) := by
          dsimp only [mkMod]
          calc 𝓕 ((((2 : ℝ) ^ (-s * (N + 1 : ℕ)) : ℝ) : ℂ) • 𝓕⁻ (gShift (sgn * ξseq N)))
              = (((2 : ℝ) ^ (-s * (N + 1 : ℕ)) : ℝ) : ℂ) • 𝓕 (𝓕⁻ (gShift (sgn * ξseq N))) :=
                map_smul (fourierCLM ℂ 𝓢(ℝ, ℂ)) _ _
            _ = (((2 : ℝ) ^ (-s * (N + 1 : ℕ)) : ℝ) : ℂ) • gShift (sgn * ξseq N) :=
                congrArg _ (FourierInvPair.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) _)
        have hgShift_apply : gShift (sgn * ξseq N) ξ = (χ (ξ - sgn * ξseq N) : ℂ) :=
          HasCompactSupport.toSchwartzMap_toFun _ _ ξ
        rw [hF, _root_.smul_apply, hgShift_apply, h0, Complex.ofReal_zero, smul_zero]
      have hlt : |ξ - sgn * ξseq N| < 1 / 8 := lt_of_not_ge fun hge ↦
        hg_ne (χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hge))
      have h2N1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two
      have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos two_pos N
      have habs_c : |sgn * ξseq N| = (7 / 4 : ℝ) * (2 : ℝ) ^ N := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos (by dsimp only [ξseq]; positivity)]
      have hann : (3 / 2 : ℝ) * (2 : ℝ) ^ N < ‖ξ‖ ∧ ‖ξ‖ ≤ 2 * (2 : ℝ) ^ N := by
        have h1 := abs_sub_abs_le_abs_sub (sgn * ξseq N) ξ
        have h2 := abs_add_le (ξ - sgn * ξseq N) (sgn * ξseq N)
        rw [abs_sub_comm] at h1; rw [sub_add_cancel] at h2
        rw [Real.norm_eq_abs]; constructor <;> linarith
      rcases eq_or_ne k (N + 1) with rfl | hne
      · simp only [↓reduceIte]; rw [φ'.inhomogeneousLittlewoodPaley_succ_apply]
        have h1 : ‖((2 : ℝ) ^ (N + 1))⁻¹ • ξ‖ ≤ φ'.rIn := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos two_pos _), pow_succ]
          change ((2 : ℝ) ^ N * 2)⁻¹ * ‖ξ‖ ≤ 1; have := hann.2; field_simp; linarith
        have h2 : φ'.rOut ≤ dist (((2 : ℝ) ^ N)⁻¹ • ξ) 0 := by
          rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2N]
          change (3 / 2 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹ * ‖ξ‖; rw [le_inv_mul_iff₀ h2N]; linarith [hann.1]
        rw [φ'.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1),
          φ'.zero_of_le_dist h2, sub_zero]
      · simp only [hne, ↓reduceIte]; rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
        · exact φ'.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm <|
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 hlt_k))
              (by norm_num)).trans (by change (2 : ℝ) ^ N * (3 / 2) ≤ ‖ξ‖; linarith [hann.1])
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_add_one.2 (by omega)
          exact φ'.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le <| hann.2.trans <|
            (show 2 * (2 : ℝ) ^ N = (2 : ℝ) ^ (N + 1) * 1 by rw [pow_succ]; ring).trans_le
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by norm_num))
    obtain ⟨U', hU'_d, hU'_n⟩ := exists_toDistr_eq_and_norm_eq
      (φ := φ') (s := s) (p := 2) (q := 2) (N + 1) (mkMod s sgn N) hsupp
    rw [show SchwartzMap.toBesovSpaceCLM ℂ φ s 2 2 (mkMod s sgn N) = e U' from
      ext (by simpa [e] using hU'_d.symm)]
    refine (e.le_opNorm U').trans (le_of_eq ?_)
    set c : ℂ := (((2 : ℝ) ^ (-s * (N + 1 : ℕ)) : ℝ) : ℂ)
    have hun : ‖(mkMod s sgn N).toLp 2 (volume : Measure ℝ)‖ =
        (2 : ℝ) ^ (-s * (N + 1 : ℕ)) * ‖χ₀.toLp 2 (volume : Measure ℝ)‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae ((mkMod s sgn N).coeFn_toLp 2 volume),
        eLpNorm_congr_ae (χ₀.coeFn_toLp 2 volume),
        ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ) ^ (-s * (N + 1 : ℕ))),
        ← ENNReal.toReal_mul]
      congr 1
      rw [show ENNReal.ofReal ((2 : ℝ) ^ (-s * (N + 1 : ℕ))) = ‖c‖ₑ by
        rw [← ofReal_norm, Complex.norm_of_nonneg (by positivity)],
        ← eLpNorm_const_smul (c := c) (f := ⇑χ₀)]
      refine eLpNorm_congr_norm_ae (mkMod s sgn N).continuous.aestronglyMeasurable
        (χ₀.continuous.const_smul c).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [_root_.smul_apply, Pi.smul_apply, norm_smul, norm_smul, hF_shift, norm_mul,
        Circle.norm_coe, one_mul]
    rw [hU'_n, hun, ← mul_assoc ((2 : ℝ) ^ (s * (N + 1 : ℕ))), ← Real.rpow_add two_pos]; simp
  refine ⟨mkMod s₁ 1, mkMod s₂ (-1), _, _, fun N ↦ hmod_bound s₁ 1 (by simp) N,
    fun N ↦ hmod_bound s₂ (-1) (by simp) N, ?_⟩
  have hint_eq (N : ℕ) : ‖∫ x : ℝ, mkMod s₁ 1 N x * mkMod s₂ (-1) N x‖ =
      (∫ x : ℝ, ‖χ₀ x‖ ^ 2) * ((2 : ℝ) ^ (-(s₁ + s₂))) ^ (N + 1) := by
    have hpt (x : ℝ) : mkMod s₁ 1 N x * mkMod s₂ (-1) N x =
        (((2 : ℝ) ^ (-(s₁ + s₂) * (N + 1 : ℕ)) * ‖χ₀ x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [mkMod]
      rw [_root_.smul_apply, _root_.smul_apply, hF_shift, hF_shift, smul_eq_mul, smul_eq_mul,
        one_mul, neg_one_mul]
      have hchar :
          (Real.fourierChar ⟪ξseq N, x⟫ : ℂ) * (Real.fourierChar ⟪-ξseq N, x⟫ : ℂ) = 1 := by
        rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, inner_neg_left, add_neg_cancel,
          Real.fourierChar.map_zero_eq_one, Circle.coe_one]
      have hsq : χ₀ x * χ₀ x = ((‖χ₀ x‖ ^ 2 : ℝ) : ℂ) := by
        have hc := Complex.mul_conj' (χ₀ x); rw [hχ₀_star x] at hc
        exact hc.trans (Complex.ofReal_pow ‖χ₀ x‖ 2).symm
      set a₁ : ℂ := (((2 : ℝ) ^ (-s₁ * (N + 1 : ℕ)) : ℝ) : ℂ)
      set a₂ : ℂ := (((2 : ℝ) ^ (-s₂ * (N + 1 : ℕ)) : ℝ) : ℂ)
      set epos : ℂ := (Real.fourierChar ⟪ξseq N, x⟫ : ℂ)
      set eneg : ℂ := (Real.fourierChar ⟪-ξseq N, x⟫ : ℂ)
      calc (a₁ * (epos * χ₀ x)) * (a₂ * (eneg * χ₀ x))
          = a₁ * a₂ * (epos * eneg) * (χ₀ x * χ₀ x) := by ring
        _ = (((2 : ℝ) ^ (-(s₁ + s₂) * (N + 1 : ℕ)) * ‖χ₀ x‖ ^ 2 : ℝ) : ℂ) := by
            rw [show epos * eneg = 1 from hchar, mul_one, hsq]; dsimp only [a₁, a₂]
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
              show -s₁ * (N + 1 : ℕ) + -s₂ * (N + 1 : ℕ) = -(s₁ + s₂) * (N + 1 : ℕ) by ring]
    rw [integral_congr_ae (.of_forall hpt), integral_complex_ofReal, integral_const_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hχ₀_pos.le),
      ← Real.rpow_mul_natCast zero_le_two, mul_comm]
  simp_rw [hint_eq]
  exact ((tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow one_lt_two (neg_pos.2 hs))).comp
    (tendsto_add_atTop_nat 1)).const_mul_atTop hχ₀_pos
end ResonantOperators

end TauCeti.BesovSpace

end
