module

public import PaperLib.Optimization.FirstOrder.IncrementalQuasiNewton.Basic
public import PaperLib.Optimization.FirstOrder.IncrementalQuasiNewton.Contraction
public import PaperLib.Optimization.FirstOrder.IncrementalQuasiNewton.LinearRate
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Incremental Quasi-Newton (IQN): Mean-Value Superlinear Convergence

Mean-value-superlinear convergence (Mokhtari–Eisen–Ribeiro Theorem 7) and an explicit $C^{2,1}$
non-quadratic `Fin 2` convergence witness for the Incremental Quasi-Newton (IQN) method.

## Main declarations

* **Superlinear convergence**: `Optimization.cycleMaxErr`, `Optimization.dennisMoreCos`,
  `Optimization.dennisMoreCos_def`, `Optimization.dennisMoreCos_self`,
  `Optimization.dennisMoreCos_zero`, `Optimization.summable_dennisMore_of_lemma3`,
  `Optimization.tendsto_dennisMoreRatio_of_lemma3`,
  `Optimization.exists_argmax_cycleMaxErr_tendsto`,
  `Optimization.tendsto_cycleMaxError_div_of_lemma3`,
  `Optimization.mokhtari_theorem7_within`, `Optimization.mokhtari_theorem7`.
* **Non-degenerate intended-domain witness**: `Optimization.iqnWitnessFun`,
  `Optimization.iqnWitnessGrad`, `Optimization.iqnWitnessHess`,
  `Optimization.exists_finTwo_iqn_convergence_witness`.
-/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace Optimization

private lemma norm_sq_eq_dotProduct_conv {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]

private lemma mulVec_dotProduct_mulVec_conv {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x y : ι → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-! ### 4. Mokhtari–Eisen–Ribeiro Theorem 7: Mean-Value Superlinear Convergence -/

section SuperlinearConvergence

/-- Maximum Euclidean error norm over the `m` iterates of cycle `c`. -/
noncomputable def cycleMaxErr {m : ℕ} {ι : Type*} [Fintype ι]
    (seq : ℕ → IQNState m ι) (ω_star : EuclideanSpace ℝ ι) (hm : 0 < m) (c : ℕ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun j : Fin m ↦ ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖

/-- Definitional unfolding of `Optimization.cycleMaxErr`. -/
theorem cycleMaxErr_def {m : ℕ} {ι : Type*} [Fintype ι]
    (seq : ℕ → IQNState m ι) (ω_star : EuclideanSpace ℝ ι) (hm : 0 < m) (c : ℕ) :
    cycleMaxErr seq ω_star hm c =
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun j : Fin m ↦ ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖ := rfl

theorem cycleMaxErr_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    (seq : ℕ → IQNState m ι) (ω_star : EuclideanSpace ℝ ι) (hm : 0 < m) (c : ℕ) :
    0 ≤ cycleMaxErr seq ω_star hm c :=
  (norm_nonneg _).trans
    (Finset.le_sup' (fun j : Fin m ↦ ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))

theorem norm_sub_le_cycleMaxErr {m : ℕ} {ι : Type*} [Fintype ι]
    (seq : ℕ → IQNState m ι) (ω_star : EuclideanSpace ℝ ι) (hm : 0 < m) (c : ℕ) (j : Fin m) :
    ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖ ≤ cycleMaxErr seq ω_star hm c :=
  Finset.le_sup' (fun j : Fin m ↦ ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖)
    (Finset.mem_univ j)

theorem exists_argmax_cycleMaxErr {m : ℕ} {ι : Type*} [Fintype ι]
    (seq : ℕ → IQNState m ι) (ω_star : EuclideanSpace ℝ ι) (hm : 0 < m) (c : ℕ) :
    ∃ j : Fin m, ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖ =
      cycleMaxErr seq ω_star hm c := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun j : Fin m ↦ ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖)
  exact ⟨j, hj.symm⟩

theorem cycleMaxErr_le_iff {m : ℕ} {ι : Type*} [Fintype ι]
    {seq : ℕ → IQNState m ι} {ω_star : EuclideanSpace ℝ ι} {hm : 0 < m} {c : ℕ} {M : ℝ} :
    cycleMaxErr seq ω_star hm c ≤ M ↔
      ∀ j : Fin m, ‖WithLp.toLp 2 (seq (c * m + j.val)).ω - ω_star‖ ≤ M :=
  ⟨fun h j ↦ (norm_sub_le_cycleMaxErr seq ω_star hm c j).trans h,
   fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

/-- Weighted Dennis–Moré directional cosine `θ` between `(B - H) s` and `s` in `H` norm. -/
noncomputable def dennisMoreCos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H B : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) : ℝ :=
  if B = H then 0
  else Real.sqrt (((B - H) *ᵥ s.ofLp) ⬝ᵥ (H⁻¹ *ᵥ ((B - H) *ᵥ s.ofLp))) /
    (weightedFrobNorm (invSqrtMat H) (B - H) * Real.sqrt (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp)))

/-- Definitional unfolding of `Optimization.dennisMoreCos`. -/
theorem dennisMoreCos_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H B : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    dennisMoreCos H B s =
      if B = H then 0
      else Real.sqrt (((B - H) *ᵥ s.ofLp) ⬝ᵥ (H⁻¹ *ᵥ ((B - H) *ᵥ s.ofLp))) /
        (weightedFrobNorm (invSqrtMat H) (B - H) * Real.sqrt (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp))) := rfl

@[simp, grind =]
theorem dennisMoreCos_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) : dennisMoreCos H H s = 0 := by
  simp only [dennisMoreCos, ↓reduceIte]

@[simp, grind =]
theorem dennisMoreCos_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H B : Matrix ι ι ℝ) : dennisMoreCos H B 0 = 0 := by
  dsimp only [dennisMoreCos]; split_ifs
  · rfl
  · simp only [WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, Real.sqrt_zero, mul_zero, div_zero]

private lemma dennisMoreCos_nonneg_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (B : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    0 ≤ dennisMoreCos H B s ∧ dennisMoreCos H B s ≤ 1 := by
  classical
  unfold dennisMoreCos
  split_ifs with hBH
  · exact ⟨le_rfl, zero_le_one⟩
  · have hden_nn : 0 ≤ weightedFrobNorm (invSqrtMat H) (B - H) *
        Real.sqrt (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp)) :=
      mul_nonneg (weightedFrobNorm_nonneg _ _) (Real.sqrt_nonneg _)
    refine ⟨div_nonneg (Real.sqrt_nonneg _) hden_nn, div_le_one_of_le₀ ?_ hden_nn⟩
    set M := invSqrtMat H
    have hM_sym := isSymm_invSqrtMat H
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_invSqrtMat hH).det_pos.ne'
    have hMinv_sym : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hM_sym.eq]
    set u : EuclideanSpace ℝ ι := WithLp.toLp 2 (M *ᵥ ((B - H) *ᵥ s.ofLp))
    set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (M⁻¹ *ᵥ s.ofLp)
    have huv : u = Matrix.toEuclideanCLM (𝕜 := ℝ) (M * (B - H) * M) v := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.ofLp_toEuclideanCLM, show v.ofLp = M⁻¹ *ᵥ s.ofLp from rfl,
        mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv M hM_unit, Matrix.mul_one, ← mulVec_mulVec]
    have hu_sq : ‖u‖ ^ 2 = ((B - H) *ᵥ s.ofLp) ⬝ᵥ (H⁻¹ *ᵥ ((B - H) *ᵥ s.ofLp)) := by
      rw [norm_sq_eq_dotProduct_conv, show u.ofLp = M *ᵥ ((B - H) *ᵥ s.ofLp) from rfl,
        mulVec_dotProduct_mulVec_conv, hM_sym.eq, mulVec_mulVec, invSqrtMat_mul_self hH]
    have hv_sq : ‖v‖ ^ 2 = s.ofLp ⬝ᵥ (H *ᵥ s.ofLp) := by
      rw [norm_sq_eq_dotProduct_conv, show v.ofLp = M⁻¹ *ᵥ s.ofLp from rfl,
        mulVec_dotProduct_mulVec_conv, hMinv_sym.eq, mulVec_mulVec, inv_invSqrtMat_mul_self hH]
    have hbd : ‖u‖ ≤ weightedFrobNorm M (B - H) * ‖v‖ := by
      rw [huv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_toEuclideanCLM_le_frobNorm _) (norm_nonneg v))
    rwa [← hu_sq, ← hv_sq, Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v)]

private lemma sqrt_one_sub_le_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 - t) ≤ 1 - t / 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Dennis–Moré square-residual summability from Lemma 3 invariants and summable iterate error. -/
theorem summable_dennisMore_of_lemma3 {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₂ δ₀ : ℝ}
    (hμ : 0 < μ) (hL₂ : 0 ≤ L₂) (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) {ω₀ : EuclideanSpace ℝ ι} {B₀ : Fin m → Matrix ι ι ℝ}
    (hl1 : ∀ k : ℕ, iqnLemma1At hm fGrad fHess ω_star μ L₂ δ₀ (iqnCyclicSeq hm fGrad ω₀ B₀) k)
    (hsumm : Summable fun k : ℕ ↦ ‖WithLp.toLp 2 (iqnCyclicSeq hm fGrad ω₀ B₀ k).ω - ω_star‖) :
    let seq := iqnCyclicSeq hm fGrad ω₀ B₀
    Summable fun k : ℕ ↦
      let i_k := cyclicIndex m hm k
      let s : EuclideanSpace ℝ ι :=
        WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - WithLp.toLp 2 ((seq k).z i_k)
      dennisMoreCos (fHess i_k ω_star) ((seq k).B i_k) s ^ 2 *
        weightedFrobNorm (invSqrtMat (fHess i_k ω_star)) ((seq k).B i_k - fHess i_k ω_star) := by
  classical
  set seq := iqnCyclicSeq hm fGrad ω₀ B₀
  let φ : ℕ → Fin m → ℝ := fun k i ↦
    weightedFrobNorm (invSqrtMat (fHess i ω_star)) ((seq k).B i - fHess i ω_star)
  let Φ : ℕ → ℝ := fun k ↦ ∑ i : Fin m, φ k i
  let θ_seq : ℕ → ℝ := fun k ↦
    let i_k := cyclicIndex m hm k
    dennisMoreCos (fHess i_k ω_star) ((seq k).B i_k)
      (WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - WithLp.toLp 2 ((seq k).z i_k))
  let σ : ℕ → ℝ := fun k ↦
    let i_k := cyclicIndex m hm k
    max ‖WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - ω_star‖
      ‖WithLp.toLp 2 ((seq k).z i_k) - ω_star‖
  have h1δ₀ : 0 < 1 - δ₀ := sub_pos.mpr hδ₀.2
  have hc_pos : 0 < (1 - δ₀) / 8 := by linarith
  have hσ_summ : Summable σ := by
    have hω_succ : Summable fun k : ℕ ↦
        ‖WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - ω_star‖ := by
      simpa only [seq, iqnCyclicSeq_ω_succ] using (summable_nat_add_iff 1).mpr hsumm
    have hz_shift : ∀ k : ℕ, ‖WithLp.toLp 2 ((seq (k + m)).z (cyclicIndex m hm (k + m))) -
        ω_star‖ = ‖WithLp.toLp 2 (seq (k + 1)).ω - ω_star‖ := fun k ↦ by
      dsimp only [seq]
      rw [iqnCyclicSeq_z_cyclicIndex_eq_ω hm fGrad ω₀ B₀ (Nat.le_add_left m k), Nat.add_sub_cancel]
    have hz_summ : Summable fun k : ℕ ↦
        ‖WithLp.toLp 2 ((seq k).z (cyclicIndex m hm k)) - ω_star‖ :=
      (summable_nat_add_iff m).mp (by
        have hs1 := (summable_nat_add_iff 1).mpr hsumm
        simpa only [hz_shift] using hs1)
    exact (hω_succ.add hz_summ).of_nonneg_of_le (fun k ↦ le_trans (norm_nonneg _) (le_max_left _ _))
      fun k ↦ max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
  have hstep : ∀ k : ℕ, ((1 - δ₀) / 8) * (θ_seq k ^ 2 * φ k (cyclicIndex m hm k)) ≤
      Φ k - Φ (k + 1) + (5 * L₂ / μ) * σ k := fun k ↦ by
    set i_k := cyclicIndex m hm k
    set ω_next := WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g))
    set z_k := WithLp.toLp 2 ((seq k).z i_k); set s := ω_next - z_k
    have hdiff : Φ k - Φ (k + 1) = φ k i_k - φ (k + 1) i_k := by
      dsimp only [Φ]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i_k]
      · intro i _ hne; dsimp only [φ, seq]
        rw [iqnCyclicSeq_B_succ_ne hm fGrad ω₀ B₀ k hne, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ i_k) hmem
    rw [hdiff]
    by_cases hs : s.ofLp = 0
    · have hBeq : (seq (k + 1)).B i_k = (seq k).B i_k := by
        dsimp only [seq, i_k]; rw [iqnCyclicSeq_B_succ_self]; split_ifs with hs'
        · exact absurd (WithLp.ofLp_sub 2 ω_next z_k ▸ hs) hs'
        · rfl
      have hθ0 : θ_seq k = 0 := by
        dsimp only [θ_seq, dennisMoreCos]
        split_ifs
        · rfl
        · have hs0 : (seq k).BsumInv *ᵥ ((seq k).u - (seq k).g) - (seq k).z i_k = 0 := by
            dsimp only [s, ω_next, z_k] at hs; rwa [WithLp.ofLp_sub] at hs
          rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hs0]; simp
      have hσ_nn : 0 ≤ (5 * L₂ / μ) * σ k :=
        mul_nonneg (div_nonneg (by positivity) hμ.le) (le_trans (norm_nonneg _) (le_max_left _ _))
      rw [hθ0]; simp [φ, hBeq, hσ_nn]
    · have hl1k := (hl1 k hs).2
      have hBeq : (seq (k + 1)).B i_k = bfgsUpdate ((seq k).B i_k) s.ofLp
          ((fGrad i_k ω_next - fGrad i_k z_k).ofLp) := by
        dsimp only [seq, i_k]; rw [iqnCyclicSeq_B_succ_self]; split_ifs with hs'
        · rw [iqnCyclicSeq_v_eq_gradF, WithLp.ofLp_sub]; rfl
        · exact absurd (by simpa only [s, ω_next, z_k, WithLp.ofLp_sub] using hs) hs'
      have hφ_bd : φ (k + 1) i_k ≤ Real.sqrt (1 - ((1 - δ₀) / 4) * θ_seq k ^ 2) * φ k i_k +
          (5 * L₂ / μ) * σ k := by
        dsimp only [φ, θ_seq, dennisMoreCos, σ, i_k, ω_next, z_k] at hl1k ⊢
        rw [hBeq]; exact hl1k
      have hθ_bd := dennisMoreCos_nonneg_le_one (hH_pd i_k) ((seq k).B i_k) s
      have ht0 : 0 ≤ ((1 - δ₀) / 4) * θ_seq k ^ 2 :=
        mul_nonneg (div_nonneg h1δ₀.le (by norm_num)) (sq_nonneg _)
      have ht1 : ((1 - δ₀) / 4) * θ_seq k ^ 2 ≤ 1 := by nlinarith [hθ_bd.1, hθ_bd.2, hδ₀.1]
      have hmul := mul_le_mul_of_nonneg_right (sqrt_one_sub_le_one_sub_half ht0 ht1)
        (weightedFrobNorm_nonneg (invSqrtMat (fHess i_k ω_star)) ((seq k).B i_k - fHess i_k ω_star))
      dsimp only [φ] at hmul ⊢; linarith
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M, (Φ k - Φ (k + 1)) = Φ 0 - Φ M := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  refine summable_of_sum_range_le (c := (Φ 0 + (5 * L₂ / μ) * ∑' k, σ k) / ((1 - δ₀) / 8))
    (fun k ↦ mul_nonneg (sq_nonneg _) (weightedFrobNorm_nonneg _ _)) fun N ↦ ?_
  rw [le_div_iff₀' hc_pos, Finset.mul_sum]
  have hsum1 : ∑ k ∈ Finset.range N, ((1 - δ₀) / 8) * (θ_seq k ^ 2 * φ k (cyclicIndex m hm k)) ≤
      ∑ k ∈ Finset.range N, (Φ k - Φ (k + 1) + (5 * L₂ / μ) * σ k) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  have hΦ_nn : 0 ≤ Φ N := Finset.sum_nonneg fun i _ ↦ weightedFrobNorm_nonneg _ _
  have hσ_le : ∑ k ∈ Finset.range N, σ k ≤ ∑' k, σ k :=
    hσ_summ.sum_le_tsum (Finset.range N) fun k _ ↦ le_trans (norm_nonneg _) (le_max_left _ _)
  rw [Finset.sum_add_distrib, htel N, ← Finset.mul_sum (s := Finset.range N) (f := σ)
    (a := 5 * L₂ / μ)] at hsum1
  linarith [mul_le_mul_of_nonneg_left hσ_le (div_nonneg (by positivity : 0 ≤ 5 * L₂) hμ.le)]

/-- Dennis–Moré directional residual ratio `‖(B_{k, i_k} - H_* i_k) s_k‖ / ‖s_k‖` vanishes
along the cyclic IQN trajectory under Lemma 3 conditions. -/
theorem tendsto_dennisMoreRatio_of_lemma3 {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₁ L₂ δ₀ : ℝ}
    (hμ : 0 < μ) (hL₁ : 0 < L₁) (hL₂ : 0 ≤ L₂)
    (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hH_up : ∀ i : Fin m, ∀ v : ι → ℝ, v ⬝ᵥ ((fHess i ω_star) *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) {ω₀ : EuclideanSpace ℝ ι} {B₀ : Fin m → Matrix ι ι ℝ}
    (hB_bd : ∀ k : ℕ, ∀ i : Fin m,
      weightedFrobNorm (invSqrtMat (fHess i ω_star)) ((iqnCyclicSeq hm fGrad ω₀ B₀ k).B i -
        fHess i ω_star) ≤ δ₀)
    (hl1 : ∀ k : ℕ, iqnLemma1At hm fGrad fHess ω_star μ L₂ δ₀ (iqnCyclicSeq hm fGrad ω₀ B₀) k)
    (hsumm : Summable fun k : ℕ ↦ ‖WithLp.toLp 2 (iqnCyclicSeq hm fGrad ω₀ B₀ k).ω - ω_star‖) :
    let seq := iqnCyclicSeq hm fGrad ω₀ B₀
    Filter.Tendsto (fun k : ℕ ↦
      let i_k := cyclicIndex m hm k
      let s : EuclideanSpace ℝ ι :=
        WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - WithLp.toLp 2 ((seq k).z i_k)
      if s.ofLp = 0 then 0
      else ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i_k - fHess i_k ω_star) s‖ / ‖s‖)
      Filter.atTop (nhds 0) := by
  classical
  set seq := iqnCyclicSeq hm fGrad ω₀ B₀
  let φ : ℕ → ℝ := fun k ↦ weightedFrobNorm (invSqrtMat (fHess (cyclicIndex m hm k) ω_star))
    ((seq k).B (cyclicIndex m hm k) - fHess (cyclicIndex m hm k) ω_star)
  let θ_seq : ℕ → ℝ := fun k ↦
    let i_k := cyclicIndex m hm k
    dennisMoreCos (fHess i_k ω_star) ((seq k).B i_k)
      (WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - WithLp.toLp 2 ((seq k).z i_k))
  have hsq_tend : Filter.Tendsto (fun k : ℕ ↦ θ_seq k ^ 2 * φ k) Filter.atTop (nhds 0) :=
    (summable_dennisMore_of_lemma3 hm hμ hL₂ hH_pd hδ₀ hl1 hsumm).tendsto_atTop_zero
  have hθφ_sq_tend : Filter.Tendsto (fun k : ℕ ↦ (θ_seq k * φ k) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsq_tend.const_mul δ₀ |>.trans
      (by simp)) (fun k ↦ sq_nonneg _) fun k ↦ by
        calc (θ_seq k * φ k) ^ 2 = (θ_seq k ^ 2 * φ k) * φ k := by ring
          _ ≤ (θ_seq k ^ 2 * φ k) * δ₀ := mul_le_mul_of_nonneg_left (hB_bd k _)
              (mul_nonneg (sq_nonneg _) (weightedFrobNorm_nonneg _ _))
          _ = δ₀ * (θ_seq k ^ 2 * φ k) := by ring
  have hθφ_tend : Filter.Tendsto (fun k : ℕ ↦ θ_seq k * φ k) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hθφ_sq_tend ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hθφ_sq_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hnn : 0 ≤ θ_seq k * φ k :=
      mul_nonneg (dennisMoreCos_nonneg_le_one (hH_pd _) _ _).1 (weightedFrobNorm_nonneg _ _)
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (sq_lt_sq₀ hnn hε.le).mp hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hθφ_tend.const_mul L₁ |>.trans (by simp))
    (fun k ↦ by dsimp only; split_ifs <;> positivity) fun k ↦ ?_
  dsimp only
  set i_k := cyclicIndex m hm k
  set s : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - WithLp.toLp 2 ((seq k).z i_k)
  set H_k := fHess i_k ω_star; set B_k := (seq k).B i_k
  have hθφ_nn : 0 ≤ L₁ * (θ_seq k * φ k) := mul_nonneg hL₁.le (mul_nonneg
    (dennisMoreCos_nonneg_le_one (hH_pd _) _ _).1 (weightedFrobNorm_nonneg _ _))
  split_ifs with hs
  · exact hθφ_nn
  · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr fun h0 ↦ hs (congrArg WithLp.ofLp h0)
    by_cases hφ0 : φ k = 0
    · have hop0 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B_k - H_k)‖ ≤ 0 := by
        have h := norm_toEuclideanCLM_sub_le_of_weightedFrobNorm (hH_pd i_k) hL₁.le (hH_up i_k) B_k
        rwa [show weightedFrobNorm (invSqrtMat H_k) (B_k - H_k) = φ k from rfl, hφ0, mul_zero] at h
      have hvec0 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B_k - H_k) s‖ = 0 := le_antisymm
        ((ContinuousLinearMap.le_opNorm _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right hop0 (norm_nonneg s))) (norm_nonneg _)
      rw [hvec0, zero_div]; exact hθφ_nn
    · by_cases hBH : B_k = H_k
      · rw [hBH, sub_self, map_zero, zero_apply, norm_zero, zero_div]
        exact hθφ_nn
      · have hnum_sq : (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B_k - H_k) s‖ / Real.sqrt L₁) ^ 2 ≤
            ((B_k - H_k) *ᵥ s.ofLp) ⬝ᵥ (H_k⁻¹ *ᵥ ((B_k - H_k) *ᵥ s.ofLp)) := by
          rw [div_pow, Real.sq_sqrt hL₁.le, norm_sq_eq_dotProduct_conv, Matrix.ofLp_toEuclideanCLM,
            div_eq_inv_mul, ← one_div]
          exact loewner_inv_of_loewner_up (hH_pd i_k) hL₁ (hH_up i_k) ((B_k - H_k) *ᵥ s.ofLp)
        have hden : Real.sqrt (s.ofLp ⬝ᵥ (H_k *ᵥ s.ofLp)) ≤ Real.sqrt L₁ * ‖s‖ :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [mul_pow, Real.sq_sqrt hL₁.le, norm_sq_eq_dotProduct_conv]; exact hH_up i_k s.ofLp⟩
        have hHs_pos : 0 < Real.sqrt (s.ofLp ⬝ᵥ (H_k *ᵥ s.ofLp)) := Real.sqrt_pos.mpr (by
          simpa only [star_trivial] using (hH_pd i_k).dotProduct_mulVec_pos hs)
        have hcos_eq : θ_seq k * φ k = Real.sqrt (((B_k - H_k) *ᵥ s.ofLp) ⬝ᵥ
            (H_k⁻¹ *ᵥ ((B_k - H_k) *ᵥ s.ofLp))) / Real.sqrt (s.ofLp ⬝ᵥ (H_k *ᵥ s.ofLp)) := by
          have hθ_eq : θ_seq k = Real.sqrt (((B_k - H_k) *ᵥ s.ofLp) ⬝ᵥ
              (H_k⁻¹ *ᵥ ((B_k - H_k) *ᵥ s.ofLp))) /
              (φ k * Real.sqrt (s.ofLp ⬝ᵥ (H_k *ᵥ s.ofLp))) := by
            dsimp only [θ_seq, dennisMoreCos, φ]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hBH
          rw [hθ_eq]; field_simp [hφ0, hHs_pos.ne']
        rw [hcos_eq]
        have h1 := div_le_div₀ (Real.sqrt_nonneg _) (Real.le_sqrt_of_sq_le hnum_sq) hHs_pos hden
        have hdiv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B_k - H_k) s‖ / ‖s‖ =
            L₁ * ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B_k - H_k) s‖ / Real.sqrt L₁) /
              (Real.sqrt L₁ * ‖s‖)) := by
          have hsrt : Real.sqrt L₁ ≠ 0 := (Real.sqrt_pos.mpr hL₁).ne'
          field_simp [hsrt, hs_pos.ne']; rw [Real.sq_sqrt hL₁.le]
        rw [hdiv]; exact mul_le_mul_of_nonneg_left h1 hL₁.le

private lemma exists_superlinear_step_majorant {m : ℕ} (hm : 0 < m)
    {E : ℕ → ℝ} (hE_bd : ∃ R, ∀ c, E c ≤ R)
    (hE_dec : ∃ C₀, ∀ c ≥ C₀, E (c + 1) ≤ E c)
    (hE_rat : ∀ η > 0, ∃ C, ∀ c ≥ C, E (c + 1) ≤ η * E c)
    {seq_err : ℕ → ℝ} (herr : ∀ c (j : Fin m), seq_err (c * m + j.val) ≤ E c) :
    ∃ ζ : ℕ → ℝ, (∀ k : ℕ, 0 < ζ k ∧ seq_err k ≤ ζ k) ∧
      Filter.Tendsto (fun k : ℕ ↦ ζ (k + 1) / ζ k) Filter.atTop (nhds 0) := by
  obtain ⟨R, hR⟩ := hE_bd; obtain ⟨C₀, hC₀⟩ := hE_dec
  let B : ℕ → ℝ := Nat.rec (max 1 R) fun c bc ↦
    if c < C₀ then bc else max (E (c + 1)) (bc / (c + 2 : ℝ))
  have hB_pos : ∀ c, 0 < B c := fun c ↦ by
    induction c with
    | zero => exact lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
    | succ c ih =>
      change 0 < if c < C₀ then B c else max (E (c + 1)) (B c / (c + 2 : ℝ))
      split_ifs; exacts [ih, lt_of_lt_of_le (div_pos ih (by positivity)) (le_max_right _ _)]
  have hEB : ∀ c, E c ≤ B c := fun c ↦ by
    induction c with
    | zero => exact (hR 0).trans (le_max_right 1 R)
    | succ c _ =>
      change E (c + 1) ≤ if c < C₀ then B c else max (E (c + 1)) (B c / (c + 2 : ℝ))
      split_ifs with hc
      · have hconst : ∀ t ≤ C₀, B t = max 1 R := fun t ht ↦ by
          induction t with
          | zero => rfl
          | succ t iht =>
            change (if t < C₀ then B t else _) = max 1 R
            split_ifs with htc
            · exact iht (Nat.le_of_lt ht)
            · exact absurd (by omega : t < C₀) htc
        rw [hconst c (Nat.le_of_lt hc)]; exact (hR (c + 1)).trans (le_max_right 1 R)
      · exact le_max_left _ _
  have hB_dec : ∀ c, B (c + 1) ≤ B c := fun c ↦ by
    change (if c < C₀ then B c else max (E (c + 1)) (B c / (c + 2 : ℝ))) ≤ B c
    split_ifs with hc
    · exact le_rfl
    · exact max_le ((hC₀ c (not_lt.mp hc)).trans (hEB c))
        (div_le_self (hB_pos c).le (by linarith [show (0 : ℝ) ≤ c from Nat.cast_nonneg c]))
  have hB_tend : Filter.Tendsto (fun c ↦ B (c + 1) / B c) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨C₁, hC₁⟩ := hE_rat (η / 2) (half_pos hη)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / η)
    refine ⟨max C₀ (max C₁ N₀), fun c hc ↦ ?_⟩
    have hc0 : ¬ c < C₀ := not_lt.mpr ((le_max_left _ _).trans hc)
    have hc1 : C₁ ≤ c := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hc
    have hcN : N₀ ≤ c := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hc
    have hE_le : E (c + 1) ≤ (η / 2) * B c :=
      (hC₁ c hc1).trans (mul_le_mul_of_nonneg_left (hEB c) (half_pos hη).le)
    have hinv_lt : (1 : ℝ) / (c + 2 : ℝ) < η := by
      have hlt : 2 / η < (c + 2 : ℝ) := hN₀.trans (by exact_mod_cast (by omega : N₀ < c + 2))
      have h1 : 2 < (c + 2 : ℝ) * η := (div_lt_iff₀ hη).mp hlt
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < c + 2)]; linarith
    have hdiv_lt : B c / (c + 2 : ℝ) < η * B c := by
      rw [div_eq_mul_one_div, mul_comm]; exact mul_lt_mul_of_pos_right hinv_lt (hB_pos c)
    have hB_next : B (c + 1) = max (E (c + 1)) (B c / (c + 2 : ℝ)) := by
      dsimp only [B]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hB_pos (c + 1)).le (hB_pos c).le),
      div_lt_iff₀ (hB_pos c), hB_next]
    exact max_lt (lt_of_le_of_lt hE_le (by nlinarith [hB_pos c])) hdiv_lt
  let A : ℕ → ℝ := fun c ↦ if c = 0 then B 0 else B (c - 1)
  have hA_pos : ∀ c, 0 < A c := fun c ↦ by
    dsimp only [A]; split_ifs; exacts [hB_pos 0, hB_pos (c - 1)]
  have hA_dec : ∀ c, A (c + 1) ≤ A c := fun c ↦ by
    cases c with
    | zero =>
      dsimp only [A]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, le_rfl]
    | succ c =>
      dsimp only [A]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hB_dec c
  have hEA : ∀ c, E c ≤ A (c + 1) := fun c ↦ by
    dsimp only [A]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact hEB c
  have hA_tend : Filter.Tendsto (fun c ↦ A (c + 1) / A c) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hB_tend ⊢
    intro η hη; obtain ⟨N, hN⟩ := hB_tend η hη
    refine ⟨N + 1, fun c hc ↦ ?_⟩
    cases c with
    | zero => omega
    | succ c =>
      simp only [A, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hN c (by omega)
  let q : ℕ → ℝ := fun c ↦ A (c + 1) / A c
  have hq_pos : ∀ c, 0 < q c := fun c ↦ div_pos (hA_pos _) (hA_pos _)
  have hq_le : ∀ c, q c ≤ 1 := fun c ↦ div_le_one_of_le₀ (hA_dec c) (hA_pos c).le
  let ζ : ℕ → ℝ := fun k ↦ A (k / m) * (q (k / m)) ^ (((k % m : ℕ) : ℝ) / (m : ℝ))
  refine ⟨ζ, fun k ↦ ⟨mul_pos (hA_pos _) (Real.rpow_pos_of_pos (hq_pos _) _), ?_⟩, ?_⟩
  · set c := k / m; set j := k % m
    have hj_lt : j < m := Nat.mod_lt k hm
    have hkj : k = c * m + j := by dsimp only [c, j]; linarith [Nat.div_add_mod k m]
    have herr_k : seq_err k ≤ A (c + 1) := by
      rw [hkj]; exact (herr c ⟨j, hj_lt⟩).trans (hEA c)
    have hpow_ge : q c ≤ (q c) ^ ((j : ℝ) / (m : ℝ)) := by
      have hexp : ((j : ℝ) / (m : ℝ)) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast hj_lt.le)
      calc q c = (q c) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q c) ^ ((j : ℝ) / (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (hq_pos c) (hq_le c) hexp
    have hA_mul : A c * q c = A (c + 1) := mul_div_cancel₀ _ (hA_pos c).ne'
    exact herr_k.trans (by
      dsimp only [ζ, c, j]; rw [← hA_mul]; exact mul_le_mul_of_nonneg_left hpow_ge (hA_pos _).le)
  · have hrat_eq : ∀ k : ℕ, ζ (k + 1) / ζ k = (q (k / m)) ^ (1 / (m : ℝ)) := fun k ↦ by
      set c := k / m; set j := k % m
      have hj_lt : j < m := Nat.mod_lt k hm
      have hkm : k = m * c + j := (Nat.div_add_mod k m).symm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      by_cases hjm : j + 1 < m
      · have hdiv1 : (k + 1) / m = c := by
          rw [show k + 1 = m * c + (j + 1) by omega, Nat.mul_add_div hm, Nat.div_eq_of_lt hjm,
            add_zero]
        have hmod1 : (k + 1) % m = j + 1 := by
          rw [show k + 1 = m * c + (j + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hjm]
        dsimp only [ζ]; rw [hdiv1, hmod1, show k / m = c from rfl, show k % m = j from rfl]
        have hexp : (((j + 1 : ℕ) : ℝ) / (m : ℝ)) = ((j : ℝ) / (m : ℝ)) + 1 / (m : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_add (hq_pos c)]
        field_simp [(hA_pos c).ne', (Real.rpow_pos_of_pos (hq_pos c) _).ne']
      · have hjm_eq : j + 1 = m := by omega
        have hk1 : k + 1 = m * (c + 1) := by nlinarith
        have hdiv1 : (k + 1) / m = c + 1 := by rw [hk1, Nat.mul_div_right _ hm]
        have hmod1 : (k + 1) % m = 0 := by rw [hk1, Nat.mul_mod_right]
        dsimp only [ζ]; rw [hdiv1, hmod1, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
        have hj_eq : ((j : ℝ) / (m : ℝ)) = 1 - 1 / (m : ℝ) := by
          have hjr : (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hjm_eq
          field_simp [hm_ne]; linarith
        rw [hj_eq]
        have hmul_rpow : (q c) ^ (1 - 1 / (m : ℝ)) * (q c) ^ (1 / (m : ℝ)) = q c := by
          rw [← Real.rpow_add (hq_pos c)]; norm_num
        have hden_ne : A c * (q c) ^ (1 - 1 / (m : ℝ)) ≠ 0 :=
          mul_ne_zero (hA_pos c).ne' (Real.rpow_pos_of_pos (hq_pos c) _).ne'
        rw [div_eq_iff hden_ne]
        calc A (c + 1) = A c * q c := (mul_div_cancel₀ _ (hA_pos c).ne').symm
          _ = A c * ((q c) ^ (1 - 1 / (m : ℝ)) * (q c) ^ (1 / (m : ℝ))) := by rw [hmul_rpow]
          _ = (q c) ^ (1 / (m : ℝ)) * (A c * (q c) ^ (1 - 1 / (m : ℝ))) := by ring
    rw [Metric.tendsto_atTop]
    intro η hη; have hη2 : 0 < η / 2 := half_pos hη
    rw [Metric.tendsto_atTop] at hA_tend
    obtain ⟨C, hC⟩ := hA_tend ((η / 2) ^ m) (pow_pos hη2 m)
    refine ⟨C * m, fun k hk ↦ ?_⟩
    have hlt := hC (k / m) ((Nat.le_div_iff_mul_le hm).mpr hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_pos _).le] at hlt
    rw [hrat_eq k, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hq_pos _).le _)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc (q (k / m)) ^ (1 / (m : ℝ))
        ≤ ((η / 2) ^ m) ^ (1 / (m : ℝ)) := Real.rpow_le_rpow (hq_pos _).le hlt.le (by positivity)
      _ = ((η / 2) ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by rw [Real.rpow_natCast]
      _ = (η / 2) ^ ((m : ℝ) * (1 / (m : ℝ))) := (Real.rpow_mul hη2.le _ _).symm
      _ = η / 2 := by rw [mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      _ < η := half_lt_self hη

/-- Extracting a cycle-argmax sequence `tilde_ω c` from cycle-maximum superlinear decay. -/
theorem exists_argmax_cycleMaxErr_tendsto {m : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {seq : ℕ → IQNState m ι} {ω_star : EuclideanSpace ℝ ι}
    (hE : Filter.Tendsto
      (fun c : ℕ ↦ cycleMaxErr seq ω_star hm (c + 1) / cycleMaxErr seq ω_star hm c)
      Filter.atTop (nhds 0)) :
    ∃ tilde_ω : ℕ → EuclideanSpace ℝ ι,
      (∀ c : ℕ, ∃ j : Fin m, tilde_ω c = WithLp.toLp 2 (seq (c * m + j.val)).ω ∧
        ‖tilde_ω c - ω_star‖ = cycleMaxErr seq ω_star hm c) ∧
      Filter.Tendsto (fun c : ℕ ↦ ‖tilde_ω (c + 1) - ω_star‖ / ‖tilde_ω c - ω_star‖)
        Filter.atTop (nhds 0) := by
  classical
  let tilde_ω : ℕ → EuclideanSpace ℝ ι := fun c ↦
    WithLp.toLp 2 (seq (c * m + (exists_argmax_cycleMaxErr seq ω_star hm c).choose.val)).ω
  have htilde_spec : ∀ c : ℕ, ∃ j : Fin m, tilde_ω c = WithLp.toLp 2 (seq (c * m + j.val)).ω ∧
      ‖tilde_ω c - ω_star‖ = cycleMaxErr seq ω_star hm c := fun c ↦
    ⟨_, rfl, (exists_argmax_cycleMaxErr seq ω_star hm c).choose_spec⟩
  have htilde_tend :
      Filter.Tendsto (fun c : ℕ ↦ ‖tilde_ω (c + 1) - ω_star‖ / ‖tilde_ω c - ω_star‖)
        Filter.atTop (nhds 0) := by
    have ht_eq : ∀ c : ℕ, ‖tilde_ω c - ω_star‖ = cycleMaxErr seq ω_star hm c :=
      fun c ↦ (htilde_spec c).choose_spec.2
    have heq : (fun c : ℕ ↦ ‖tilde_ω (c + 1) - ω_star‖ / ‖tilde_ω c - ω_star‖) =
        fun c ↦ cycleMaxErr seq ω_star hm (c + 1) / cycleMaxErr seq ω_star hm c :=
      funext fun c ↦ by rw [ht_eq (c + 1), ht_eq c]
    rw [heq]; exact hE
  exact ⟨tilde_ω, htilde_spec, htilde_tend⟩

/-- Cycle-maximum and sequence superlinear convergence under Lemma 3 conditions. -/
theorem tendsto_cycleMaxError_div_of_lemma3 {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₁ L₂ δ₀ : ℝ}
    (hμ : 0 < μ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hstat : ∑ i : Fin m, fGrad i ω_star = 0)
    (hderiv : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ ι,
      HasFDerivAt (fGrad i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x)) x)
    (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hH_lo : ∀ i : Fin m, ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((fHess i ω_star) *ᵥ v))
    (hH_up : ∀ i : Fin m, ∀ v : ι → ℝ, v ⬝ᵥ ((fHess i ω_star) *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (hHess_lip : ∀ i : Fin m, ∀ x y : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x - fHess i y)‖ ≤ L₂ * ‖x - y‖)
    (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1) (h2L1 : 2 * L₁ * δ₀ / μ ≤ 1 / 2)
    {ω₀ : EuclideanSpace ℝ ι} {B₀ : Fin m → Matrix ι ι ℝ}
    (hinv : ∀ k : ℕ, iqnStateInv (iqnCyclicSeq hm fGrad ω₀ B₀ k))
    (hfrob : ∀ k : ℕ, ∀ i : Fin m, weightedFrobNorm (invSqrtMat (fHess i ω_star))
      ((iqnCyclicSeq hm fGrad ω₀ B₀ k).B i - fHess i ω_star) ≤ δ₀)
    (hlo : ∀ k : ℕ, ∀ i : Fin m, ∀ v : ι → ℝ,
      (1 - δ₀) * μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((iqnCyclicSeq hm fGrad ω₀ B₀ k).B i *ᵥ v))
    (hl1 : ∀ k : ℕ, iqnLemma1At hm fGrad fHess ω_star μ L₂ δ₀ (iqnCyclicSeq hm fGrad ω₀ B₀) k)
    (hsumm : Summable fun k : ℕ ↦ ‖WithLp.toLp 2 (iqnCyclicSeq hm fGrad ω₀ B₀ k).ω - ω_star‖) :
    let seq := iqnCyclicSeq hm fGrad ω₀ B₀
    Filter.Tendsto (fun c : ℕ ↦ cycleMaxErr seq ω_star hm (c + 1) / cycleMaxErr seq ω_star hm c)
      Filter.atTop (nhds 0) ∧
    (∃ ζ : ℕ → ℝ, (∀ k : ℕ, 0 < ζ k ∧ ‖WithLp.toLp 2 (seq k).ω - ω_star‖ ≤ ζ k) ∧
      Filter.Tendsto (fun k : ℕ ↦ ζ (k + 1) / ζ k) Filter.atTop (nhds 0)) := by
  classical
  set seq := iqnCyclicSeq hm fGrad ω₀ B₀
  let E : ℕ → ℝ := cycleMaxErr seq ω_star hm
  by_cases hne : IsEmpty ι
  · have hsub : ∀ x y : EuclideanSpace ℝ ι, x = y := fun x y ↦ by ext i; exact isEmptyElim i
    have hE0 : ∀ c, E c = 0 := fun c ↦ le_antisymm (cycleMaxErr_le_iff.mpr fun j ↦ by
      rw [hsub (WithLp.toLp 2 (seq (c * m + j.val)).ω) ω_star, sub_self, norm_zero])
      (cycleMaxErr_nonneg _ _ _ _)
    refine ⟨by
      rw [show (fun c : ℕ ↦ cycleMaxErr seq ω_star hm (c + 1) / cycleMaxErr seq ω_star hm c) =
          fun _ ↦ 0 from funext fun c ↦ by
        dsimp only [E] at hE0; rw [hE0 (c + 1), hE0 c, zero_div]]
      exact tendsto_const_nhds,
      ⟨fun k ↦ 1 / (Nat.factorial (k + 1) : ℝ), fun k ↦ ⟨by positivity, by
        rw [hsub (WithLp.toLp 2 (seq k).ω) ω_star, sub_self, norm_zero]; positivity⟩, ?_⟩⟩
    have hdiv : ∀ k : ℕ, (1 / (Nat.factorial (k + 2) : ℝ)) / (1 / (Nat.factorial (k + 1) : ℝ)) =
        1 / ((k : ℝ) + 2) := fun k ↦ by
      rw [Nat.factorial_succ]; push_cast
      have hfn : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfn]; ring
    simpa only [hdiv] using tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  · rw [not_isEmpty_iff] at hne; obtain ⟨i₀⟩ := hne
    have hμ_le_L₁ : μ ≤ L₁ := by
      have h1 := (hH_lo ⟨0, hm⟩ (Pi.single i₀ 1)).trans (hH_up ⟨0, hm⟩ (Pi.single i₀ 1))
      have hdot : (Pi.single i₀ (1 : ℝ)) ⬝ᵥ (Pi.single i₀ 1) = 1 := by
        simp [dotProduct, Pi.single_apply]
      rwa [hdot, mul_one, mul_one] at h1
    have hδ₀_le_quarter : δ₀ ≤ 1 / 4 := by
      have h1 : 2 * L₁ * δ₀ ≤ (1 / 2) * μ := (div_le_iff₀ hμ).mp h2L1
      have h2 : 2 * μ * δ₀ ≤ 2 * L₁ * δ₀ := by nlinarith [hδ₀.1]
      nlinarith
    have h1δ₀_ge : (3 / 4 : ℝ) ≤ 1 - δ₀ := by linarith
    have h1δ₀_pos : 0 < 1 - δ₀ := by linarith
    have hα_le : (L₁ * δ₀) / ((1 - δ₀) * μ) ≤ 1 / 3 := by
      rw [div_le_iff₀ (mul_pos h1δ₀_pos hμ)]
      have h1 : L₁ * δ₀ ≤ (1 / 4) * μ := by linarith [(div_le_iff₀ hμ).mp h2L1]
      nlinarith
    have hω_tend := hsumm.tendsto_atTop_zero
    have hγ_tend := tendsto_dennisMoreRatio_of_lemma3 hm hμ hL₁ hL₂.le hH_pd hH_up hδ₀ hfrob hl1
      hsumm
    have hE_bd : ∃ R : ℝ, ∀ c : ℕ, E c ≤ R := by
      rw [Metric.tendsto_atTop] at hω_tend
      obtain ⟨N, hN⟩ := hω_tend 1 zero_lt_one
      let M₀ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun k ↦ ‖WithLp.toLp 2 (seq k).ω - ω_star‖
      refine ⟨max 1 M₀, fun c ↦ cycleMaxErr_le_iff.mpr fun j ↦ ?_⟩
      by_cases hge : N ≤ c * m + j.val
      · have hlt := hN _ hge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        exact hlt.le.trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun k ↦ ‖WithLp.toLp 2 (seq k).ω - ω_star‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hC₀ : ∃ C₀ : ℕ, ∀ c ≥ C₀, E (c + 1) ≤ E c := by
      rw [Metric.tendsto_atTop] at hω_tend
      let thr := ((1 - δ₀) * μ) / (4 * L₂)
      obtain ⟨T₀, hT₀⟩ := hω_tend thr (by positivity)
      refine ⟨T₀ / m + 1, fun c hc ↦ ?_⟩
      have hcT : T₀ ≤ c * m := by
        have := Nat.lt_mul_div_succ T₀ hm; rw [mul_comm] at this
        exact this.le.trans (Nat.mul_le_mul_right m hc)
      have hEc_thr : E c ≤ thr := cycleMaxErr_le_iff.mpr fun j ↦ by
        have hlt := hT₀ (c * m + j.val) (hcT.trans (Nat.le_add_right _ _))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        exact hlt.le
      have hq_le : ∀ q : ℕ, q < m → ‖WithLp.toLp 2 (seq ((c + 1) * m + q)).ω - ω_star‖ ≤ E c := by
        intro q
        induction q using Nat.strong_induction_on with
        | _ q ih =>
          intro hqm
          let k := c * m + (m - 1) + q
          have hk1 : k + 1 = (c + 1) * m + q := by dsimp only [k]; rw [Nat.succ_mul]; omega
          have hcm_le : c * m + m - 1 ≤ k := by dsimp only [k]; omega
          have hz_le : ∀ i : Fin m, ‖WithLp.toLp 2 ((seq k).z i) - ω_star‖ ≤ E c := fun i ↦ by
            obtain ⟨u, _, _, _, heq⟩ := iqnCyclicSeq_z_eq_ω_ge_cycle hm fGrad ω₀ B₀ hcm_le i
            rw [heq]
            by_cases hu : u < (c + 1) * m
            · rw [show u = c * m + (u - c * m) by omega]
              exact norm_sub_le_cycleMaxErr seq ω_star hm c ⟨u - c * m, by omega⟩
            · rw [show u = (c + 1) * m + (u - (c + 1) * m) by omega]
              exact ih _ (by omega) (by omega)
          rcases hinv k with ⟨huk, hgk, hBpd_k, hinvk, _⟩
          have hstep := iqn_step_error_norm_le hm hμ hL₁.le hL₂.le hδ₀.2 hstat hderiv hH_pd
            hH_up hHess_lip (seq k) huk hgk hBpd_k hinvk
            (fun i ↦ iqnCyclicSeq_v_eq_gradF hm fGrad ω₀ B₀ k i) (hfrob k) (hlo k) hz_le
          have hfac : (L₁ * δ₀ + L₂ * E c) / ((1 - δ₀) * μ) ≤ 1 := by
            have hL2E : L₂ * E c ≤ ((1 - δ₀) * μ) / 4 := by
              have h1 := mul_le_mul_of_nonneg_left hEc_thr hL₂.le
              have h2 : L₂ * thr = ((1 - δ₀) * μ) / 4 := by dsimp only [thr]; field_simp [hL₂.ne']
              linarith
            have hL1d := (div_le_iff₀ (mul_pos h1δ₀_pos hμ)).mp hα_le
            rw [div_le_one (mul_pos h1δ₀_pos hμ)]; linarith [mul_pos h1δ₀_pos hμ]
          have h1 : ‖WithLp.toLp 2 (seq (k + 1)).ω - ω_star‖ ≤ E c := by
            change ‖WithLp.toLp 2 ((seq k).BsumInv *ᵥ ((seq k).u - (seq k).g)) - ω_star‖ ≤ E c
            exact hstep.trans (mul_le_of_le_one_left (cycleMaxErr_nonneg _ _ _ _) hfac)
          rwa [hk1] at h1
      exact cycleMaxErr_le_iff.mpr fun j ↦ hq_le j.val j.isLt
    obtain ⟨C₀, hC₀⟩ := hC₀
    have hE_rat : ∀ η > 0, ∃ C : ℕ, ∀ c ≥ C, E (c + 1) ≤ η * E c := by
      intro η hη
      let η₁ := min ((1 / 6 : ℝ) * ((1 - δ₀) * μ))
        (min (η * ((1 - δ₀) * μ) / 4) (η * ((1 - δ₀) * μ) / (4 * L₂)))
      have hη₁_pos : 0 < η₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      rw [Metric.tendsto_atTop] at hγ_tend hω_tend
      obtain ⟨T₁, hT₁⟩ := hγ_tend η₁ hη₁_pos; obtain ⟨T₂, hT₂⟩ := hω_tend η₁ hη₁_pos
      let T := max T₁ T₂
      refine ⟨max C₀ (T / m + 1), fun c hc ↦ ?_⟩
      have hc0 : C₀ ≤ c := (le_max_left _ _).trans hc
      have hcT : T ≤ c * m := by
        have := Nat.lt_mul_div_succ T hm; rw [mul_comm] at this
        exact this.le.trans (Nat.mul_le_mul_right m ((le_max_right _ _).trans hc))
      obtain ⟨j, hj⟩ := exists_argmax_cycleMaxErr seq ω_star hm (c + 1)
      let k := c * m + (m - 1) + j.val
      have hk1 : k + 1 = (c + 1) * m + j.val := by dsimp only [k]; rw [Nat.succ_mul]; omega
      have hcm_le : c * m + m - 1 ≤ k := by dsimp only [k]; omega
      have hk_ge_T : T ≤ k := hcT.trans (by dsimp only [k]; omega)
      rcases hinv k with ⟨huk, hgk, hBpd_k, hinvk, _⟩
      set Bsum := ∑ i : Fin m, (seq k).B i
      have hBsum_pd := posDef_sum_of_posDef hm hBpd_k
      have hBsum_unit : IsUnit Bsum.det := isUnit_iff_ne_zero.mpr hBsum_pd.det_pos.ne'
      have hc_pos : 0 < (m : ℝ) * ((1 - δ₀) * μ) :=
        mul_pos (Nat.cast_pos.mpr hm) (mul_pos h1δ₀_pos hμ)
      have hBsumInv_norm :
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹‖ ≤ 1 / ((m : ℝ) * ((1 - δ₀) * μ)) :=
        norm_toEuclideanCLM_inv_le_of_loewner hBsum_pd hc_pos fun v ↦ by
          have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hlo k i v
          simpa [Bsum, Finset.sum_const, nsmul_eq_mul, sum_mulVec, dotProduct_sum,
            mul_assoc] using hs
      have hid := iqn_step_error_identity (fHess := fHess) hm hstat (seq k) huk hgk hBpd_k hinvk
        (fun i ↦ iqnCyclicSeq_v_eq_gradF hm fGrad ω₀ B₀ k i)
      dsimp only at hid
      have hterm_bd : ∀ i : Fin m,
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i - fHess i ω_star)
              (WithLp.toLp 2 ((seq k).z i) - ω_star) +
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star)
              (WithLp.toLp 2 ((seq k).z i) - ω_star) -
              (fGrad i (WithLp.toLp 2 ((seq k).z i)) - fGrad i ω_star))‖ ≤
            (L₁ * δ₀ + η₁) * E (c + 1) + (η₁ + L₂ * η₁) * E c := fun i ↦ by
        let t_i := nextCyclicStep m k i
        have hkt : k ≤ t_i := le_nextCyclicStep m k i
        have htl : t_i < k + m := nextCyclicStep_lt_add m k i
        have hi_ti : cyclicIndex m hm t_i = i := cyclicIndex_nextCyclicStep m hm k i
        have hBeq : (seq k).B i = (seq t_i).B i :=
          (iqnCyclicSeq_B_eq_of_le_le_nextCyclicStep hm fGrad ω₀ B₀ hkt le_rfl).symm
        have hzeq : (seq k).z i = (seq t_i).z i :=
          (iqnCyclicSeq_z_eq_of_le_le_nextCyclicStep hm fGrad ω₀ B₀ hkt le_rfl).symm
        let ω_next_ti := WithLp.toLp 2 ((seq (t_i + 1)).ω)
        let zE_k := WithLp.toLp 2 ((seq k).z i)
        let s_ti := ω_next_ti - zE_k
        have hω_ti_bd : ‖ω_next_ti - ω_star‖ ≤ E (c + 1) := by
          have hj_lt : j.val < m := j.isLt
          have hm1 : (c + 1) * m = c * m + m := by ring
          have hm2 : (c + 2) * m = c * m + m + m := by ring
          have hm3 : (c + 3) * m = c * m + m + m + m := by ring
          have hkt' : c * m + (m - 1) + j.val ≤ t_i := hkt
          have htl' : t_i < c * m + (m - 1) + j.val + m := htl
          by_cases hdiv : t_i + 1 < (c + 2) * m
          · dsimp only [ω_next_ti]
            rw [show t_i + 1 = (c + 1) * m + (t_i + 1 - (c + 1) * m) by omega]
            exact norm_sub_le_cycleMaxErr seq ω_star hm (c + 1) ⟨_, by omega⟩
          · dsimp only [ω_next_ti]
            rw [show t_i + 1 = (c + 2) * m + (t_i + 1 - (c + 2) * m) by omega]
            exact (norm_sub_le_cycleMaxErr seq ω_star hm (c + 2) ⟨_, by omega⟩).trans
              (hC₀ (c + 1) (by omega))
        have hz_k_bd : ‖zE_k - ω_star‖ ≤ E c ∧ ‖zE_k - ω_star‖ ≤ η₁ := by
          obtain ⟨u, hcu, huk, _, heq_u⟩ := iqnCyclicSeq_z_eq_ω_ge_cycle hm fGrad ω₀ B₀ hcm_le i
          rw [show zE_k = WithLp.toLp 2 (seq u).ω from congrArg (WithLp.toLp 2) heq_u]
          have hlt2 := hT₂ u ((le_max_right T₁ T₂).trans (hcT.trans hcu))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt2
          refine ⟨?_, hlt2.le⟩
          by_cases hu : u < (c + 1) * m
          · rw [show u = c * m + (u - c * m) by omega]
            exact norm_sub_le_cycleMaxErr seq ω_star hm c ⟨_, by omega⟩
          · rw [show u = (c + 1) * m + (u - (c + 1) * m) by omega]
            exact (norm_sub_le_cycleMaxErr seq ω_star hm (c + 1) ⟨_, by omega⟩).trans (hC₀ c hc0)
        have hsplit :
            Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i - fHess i ω_star) (zE_k - ω_star) =
            Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq t_i).B i - fHess i ω_star) (ω_next_ti - ω_star) -
              Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq t_i).B i - fHess i ω_star) s_ti := by
          rw [hBeq, ← map_sub]; congr 1; dsimp only [s_ti]; abel
        have hterm1a : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq t_i).B i - fHess i ω_star)
            (ω_next_ti - ω_star)‖ ≤ (L₁ * δ₀) * E (c + 1) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            ((norm_toEuclideanCLM_sub_le_of_weightedFrobNorm (hH_pd i) hL₁.le (hH_up i) _).trans
              (mul_le_mul_of_nonneg_left (hfrob t_i i) hL₁.le))
            hω_ti_bd (norm_nonneg _) (mul_nonneg hL₁.le (le_trans (weightedFrobNorm_nonneg _ _)
              (hfrob t_i i))))
        have hterm1b : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq t_i).B i - fHess i ω_star) s_ti‖ ≤
            η₁ * (E (c + 1) + E c) := by
          have hlt1 := hT₁ t_i ((le_max_left T₁ T₂).trans (hk_ge_T.trans hkt))
          dsimp only at hlt1
          rw [hi_ti, show WithLp.toLp 2 ((seq t_i).BsumInv *ᵥ ((seq t_i).u - (seq t_i).g)) -
              WithLp.toLp 2 ((seq t_i).z i) = s_ti by
              dsimp only [s_ti, ω_next_ti, zE_k, seq]; rw [iqnCyclicSeq_ω_succ, hzeq]] at hlt1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by split_ifs <;> positivity)] at hlt1
          by_cases hs0 : s_ti.ofLp = 0
          · have hs_eq0 : s_ti = 0 :=
              WithLp.ofLp_injective 2 (by simpa only [WithLp.ofLp_zero] using hs0)
            rw [hs_eq0, map_zero, norm_zero]
            exact mul_nonneg hη₁_pos.le (add_nonneg (cycleMaxErr_nonneg _ _ _ _)
              (cycleMaxErr_nonneg _ _ _ _))
          · split_ifs at hlt1 with hs0'
            · exact absurd hs0' hs0
            · have hs_ne : ‖s_ti‖ ≠ 0 :=
                (norm_pos_iff.mpr fun h0 ↦ hs0 (congrArg WithLp.ofLp h0)).ne'
              have hvec_bd : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq t_i).B i - fHess i ω_star)
                  s_ti‖ ≤ η₁ * ‖s_ti‖ := by
                calc _ = (‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq t_i).B i - fHess i ω_star) s_ti‖ /
                        ‖s_ti‖) * ‖s_ti‖ := (div_mul_cancel₀ _ hs_ne).symm
                  _ ≤ η₁ * ‖s_ti‖ := mul_le_mul_of_nonneg_right hlt1.le (norm_nonneg _)
              have hs_eq : s_ti = (ω_next_ti - ω_star) - (zE_k - ω_star) := by
                dsimp only [s_ti]; abel
              have hs_bd : ‖s_ti‖ ≤ E (c + 1) + E c := by
                rw [hs_eq]; exact (norm_sub_le _ _).trans (add_le_add hω_ti_bd hz_k_bd.1)
              exact hvec_bd.trans (mul_le_mul_of_nonneg_left hs_bd hη₁_pos.le)
        have hterm2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star) (zE_k - ω_star) -
            (fGrad i zE_k - fGrad i ω_star)‖ ≤ L₂ * η₁ * E c := by
          have ht := norm_grad_sub_hess_mul_le (hderiv i) (hHess_lip i) ω_star zE_k ω_star
          rw [norm_sub_rev] at ht
          simp only [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at ht
          calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star) (zE_k - ω_star) -
                (fGrad i zE_k - fGrad i ω_star)‖
              ≤ L₂ * ‖zE_k - ω_star‖ * ‖zE_k - ω_star‖ := ht
            _ = L₂ * (‖zE_k - ω_star‖ * ‖zE_k - ω_star‖) := mul_assoc _ _ _
            _ ≤ L₂ * (η₁ * E c) := mul_le_mul_of_nonneg_left
                (mul_le_mul hz_k_bd.2 hz_k_bd.1 (norm_nonneg _) hη₁_pos.le) hL₂.le
            _ = L₂ * η₁ * E c := (mul_assoc _ _ _).symm
        have hnorm1 := (norm_sub_le _ _).trans (add_le_add hterm1a hterm1b)
        rw [← hsplit] at hnorm1; exact (norm_add_le _ _).trans (by linarith)
      have hsolved : WithLp.toLp 2 (seq (k + 1)).ω - ω_star =
          Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹
            (∑ i : Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i - fHess i ω_star)
                (WithLp.toLp 2 ((seq k).z i) - ω_star) +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star)
                (WithLp.toLp 2 ((seq k).z i) - ω_star) -
                (fGrad i (WithLp.toLp 2 ((seq k).z i)) - fGrad i ω_star)))) := by
        rw [Finset.sum_add_distrib, ← hid, ← ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.mul_def, ← map_mul, nonsing_inv_mul Bsum hBsum_unit, map_one]; rfl
      have hsum_bd : ‖∑ i : Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i - fHess i ω_star)
              (WithLp.toLp 2 ((seq k).z i) - ω_star) +
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star)
              (WithLp.toLp 2 ((seq k).z i) - ω_star) -
              (fGrad i (WithLp.toLp 2 ((seq k).z i)) - fGrad i ω_star)))‖ ≤
          (m : ℝ) * ((L₁ * δ₀ + η₁) * E (c + 1) + (η₁ + L₂ * η₁) * E c) := by
        calc _ ≤ ∑ i : Fin m, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i - fHess i ω_star)
                (WithLp.toLp 2 ((seq k).z i) - ω_star) +
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star)
                (WithLp.toLp 2 ((seq k).z i) - ω_star) -
                (fGrad i (WithLp.toLp 2 ((seq k).z i)) - fGrad i ω_star))‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin m, ((L₁ * δ₀ + η₁) * E (c + 1) + (η₁ + L₂ * η₁) * E c) :=
              Finset.sum_le_sum fun i _ ↦ hterm_bd i
          _ = (m : ℝ) * ((L₁ * δ₀ + η₁) * E (c + 1) + (η₁ + L₂ * η₁) * E c) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_add]
      have hE_step : E (c + 1) ≤ ((L₁ * δ₀ + η₁) / ((1 - δ₀) * μ)) * E (c + 1) +
          ((η₁ + L₂ * η₁) / ((1 - δ₀) * μ)) * E c := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        calc E (c + 1)
            = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹
                (∑ i : Fin m, (Matrix.toEuclideanCLM (𝕜 := ℝ) ((seq k).B i - fHess i ω_star)
                    (WithLp.toLp 2 ((seq k).z i) - ω_star) +
                  (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i ω_star)
                    (WithLp.toLp 2 ((seq k).z i) - ω_star) -
                    (fGrad i (WithLp.toLp 2 ((seq k).z i)) - fGrad i ω_star))))‖ := by
              dsimp only [E]; rw [← hj, ← hk1, hsolved]
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bsum⁻¹‖ * ‖_‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (1 / ((m : ℝ) * ((1 - δ₀) * μ))) *
                ((m : ℝ) * ((L₁ * δ₀ + η₁) * E (c + 1) + (η₁ + L₂ * η₁) * E c)) :=
              mul_le_mul hBsumInv_norm hsum_bd (norm_nonneg _) (one_div_nonneg.mpr hc_pos.le)
          _ = ((L₁ * δ₀ + η₁) / ((1 - δ₀) * μ)) * E (c + 1) +
                ((η₁ + L₂ * η₁) / ((1 - δ₀) * μ)) * E c := by
              field_simp [hm_ne]
      have hcoef1 : (L₁ * δ₀ + η₁) / ((1 - δ₀) * μ) ≤ 1 / 2 := by
        have hη₁_le : η₁ ≤ (1 / 6 : ℝ) * ((1 - δ₀) * μ) := min_le_left _ _
        have hη₁_1 : η₁ / ((1 - δ₀) * μ) ≤ 1 / 6 :=
          (div_le_iff₀ (mul_pos h1δ₀_pos hμ)).mpr (by linarith)
        rw [add_div]; linarith
      have hcoef2 : (η₁ + L₂ * η₁) / ((1 - δ₀) * μ) ≤ η / 2 := by
        have hη₁_2 : η₁ ≤ η * ((1 - δ₀) * μ) / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hη₁_3 : η₁ ≤ η * ((1 - δ₀) * μ) / (4 * L₂) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hL2_bd : L₂ * η₁ ≤ η * ((1 - δ₀) * μ) / 4 := by
          linarith [(le_div_iff₀ (by positivity : 0 < 4 * L₂)).mp hη₁_3]
        rw [div_le_iff₀ (mul_pos h1δ₀_pos hμ)]; linarith
      have h1 := mul_le_mul_of_nonneg_right hcoef1 (cycleMaxErr_nonneg seq ω_star hm (c + 1))
      have h2 := mul_le_mul_of_nonneg_right hcoef2 (cycleMaxErr_nonneg seq ω_star hm c)
      linarith
    have hE_tend : Filter.Tendsto (fun c : ℕ ↦ E (c + 1) / E c) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη; obtain ⟨C, hC⟩ := hE_rat (η / 2) (half_pos hη)
      refine ⟨C, fun c hc ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (cycleMaxErr_nonneg _ _ _ _) (cycleMaxErr_nonneg _ _ _ _))]
      exact (div_le_of_le_mul₀ (cycleMaxErr_nonneg _ _ _ _) (half_pos hη).le (hC c hc)).trans_lt
        (half_lt_self hη)
    exact ⟨hE_tend, exists_superlinear_step_majorant hm hE_bd ⟨C₀, hC₀⟩ hE_rat
      (norm_sub_le_cycleMaxErr seq ω_star hm)⟩

/-- **Mokhtari–Eisen–Ribeiro Theorem 7 (first-order stationarity form)**: for `0 < m` and a
stationary point `ω_star` of the finite sum with positive-definite Hessians `fHess i ω_star`
bounded by `μ I ⪯ fHess i ω_star ⪯ L₁ I` and `L₂`-Lipschitz Hessians, there exist radii `ε, δ > 0`
such that every cyclic IQN trajectory starting within `(ε, δ)` converges to `ω_star`, and both
the cycle-maximum error ratio and a constructive positive stepwise majorant ratio tend to `0`. -/
theorem mokhtari_theorem7_within {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₁ L₂ : ℝ}
    (hμ : 0 < μ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hstat : ∑ i : Fin m, fGrad i ω_star = 0)
    (hderiv : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ ι,
      HasFDerivAt (fGrad i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x)) x)
    (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hH_lo : ∀ i : Fin m, ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((fHess i ω_star) *ᵥ v))
    (hH_up : ∀ i : Fin m, ∀ v : ι → ℝ, v ⬝ᵥ ((fHess i ω_star) *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (hHess_lip : ∀ i : Fin m, ∀ x y : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x - fHess i y)‖ ≤ L₂ * ‖x - y‖) :
    ∃ ε > 0, ∃ δ > 0, ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1,
      δ₀ ≤ μ / (4 * L₁) ∧ 2 * L₁ * δ₀ / μ ≤ 1 / 2 ∧ δ = δ₀ / 2 ∧
      ∀ (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ),
        ‖ω₀ - ω_star‖ < ε →
        (∀ i : Fin m, (B₀ i).IsSymm ∧
          weightedFrobNorm (invSqrtMat (fHess i ω_star)) (B₀ i - fHess i ω_star) < δ) →
        let seq := iqnCyclicSeq hm fGrad ω₀ B₀
        Filter.Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (seq k).ω) Filter.atTop (nhds ω_star) ∧
        Filter.Tendsto
          (fun c : ℕ ↦ cycleMaxErr seq ω_star hm (c + 1) / cycleMaxErr seq ω_star hm c)
          Filter.atTop (nhds 0) ∧
        (∃ tilde_ω : ℕ → EuclideanSpace ℝ ι,
          (∀ c : ℕ, ∃ j : Fin m, tilde_ω c = WithLp.toLp 2 (seq (c * m + j.val)).ω ∧
            ‖tilde_ω c - ω_star‖ = cycleMaxErr seq ω_star hm c) ∧
          Filter.Tendsto (fun c : ℕ ↦ ‖tilde_ω (c + 1) - ω_star‖ / ‖tilde_ω c - ω_star‖)
            Filter.atTop (nhds 0)) ∧
        (∃ ζ : ℕ → ℝ, (∀ k : ℕ, 0 < ζ k ∧ ‖WithLp.toLp 2 (seq k).ω - ω_star‖ ≤ ζ k) ∧
          Filter.Tendsto (fun k : ℕ ↦ ζ (k + 1) / ζ k) Filter.atTop (nhds 0)) := by
  obtain ⟨ε, hε, δ, hδ, δ₀, hδ₀, hδ₀_mu, h2L1, hδ_eq, hlem3⟩ :=
    mokhtari_lemma3 hm hμ hL₁ hL₂ hstat hderiv hH_pd hH_lo hH_up hHess_lip
      (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
  refine ⟨ε, hε, δ, hδ, δ₀, hδ₀, hδ₀_mu, h2L1, hδ_eq, fun ω₀ B₀ hω₀ hB₀ ↦ ?_⟩
  set seq := iqnCyclicSeq hm fGrad ω₀ B₀
  obtain ⟨hω_rate, hB_bd, _, hinv, hl1⟩ := hlem3 ω₀ B₀ hω₀ hB₀
  have hsumm : Summable fun k : ℕ ↦ ‖WithLp.toLp 2 (seq k).ω - ω_star‖ := by
    have hgeom : ∀ C : ℕ, (1 / 2 : ℝ) * ∑ c ∈ Finset.range C, (1 / 2 : ℝ) ^ c =
        1 - (1 / 2 : ℝ) ^ C := fun C ↦ by
      induction C with | zero => simp | succ C ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    refine summable_of_sum_range_le (c := ‖ω₀ - ω_star‖ + (m : ℝ) * ‖ω₀ - ω_star‖ * 2)
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hle1 : ∑ k ∈ Finset.range N, ‖WithLp.toLp 2 (seq k).ω - ω_star‖ ≤
        ‖ω₀ - ω_star‖ + ∑ c ∈ Finset.range (N / m + 1),
          (m : ℝ) * ((1 / 2 : ℝ) ^ c * ‖ω₀ - ω_star‖) := by
      cases N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_div, zero_add, Finset.range_one,
          one_div, inv_pow, Finset.sum_singleton, pow_zero, inv_one, one_mul]
        exact add_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _))
      | succ N =>
        rw [Finset.sum_range_succ', show ‖WithLp.toLp 2 (seq 0).ω - ω_star‖ = ‖ω₀ - ω_star‖
          from rfl, add_comm]
        have hpt : ∀ k ∈ Finset.range N, ‖WithLp.toLp 2 (seq (k + 1)).ω - ω_star‖ ≤
            (1 / 2 : ℝ) ^ (k / m) * ‖ω₀ - ω_star‖ := fun k _ ↦
          (hω_rate (k + 1) (Nat.succ_pos _)).trans (by
            rw [Nat.add_sub_cancel]; exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right (k / m) 2))
              (norm_nonneg _))
        have hsub : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k / m) * ‖ω₀ - ω_star‖ ≤
            ∑ k ∈ Finset.range ((N / m + 1) * m), (1 / 2 : ℝ) ^ (k / m) * ‖ω₀ - ω_star‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr (by
            have hlt := Nat.lt_mul_div_succ N hm; rw [mul_comm] at hlt
            exact (Finset.mem_range.mp hk).trans hlt)) fun _ _ _ ↦ by positivity
        have hblk : ∀ C : ℕ, ∑ k ∈ Finset.range (C * m), (1 / 2 : ℝ) ^ (k / m) * ‖ω₀ - ω_star‖ =
            ∑ c ∈ Finset.range C, (m : ℝ) * ((1 / 2 : ℝ) ^ c * ‖ω₀ - ω_star‖) := fun C ↦ by
          induction C with
          | zero => simp
          | succ C ih =>
            rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
            have hcon : ∑ q ∈ Finset.range m, (1 / 2 : ℝ) ^ ((C * m + q) / m) * ‖ω₀ - ω_star‖ =
                ∑ _q ∈ Finset.range m, (1 / 2 : ℝ) ^ C * ‖ω₀ - ω_star‖ :=
              Finset.sum_congr rfl fun q hq ↦ by
                rw [mul_comm C m, Nat.mul_add_div hm, Nat.div_eq_of_lt (Finset.mem_range.mp hq),
                  add_zero]
            rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsub2 : ∑ c ∈ Finset.range (N / m + 1), (m : ℝ) * ((1 / 2 : ℝ) ^ c * ‖ω₀ - ω_star‖) ≤
            ∑ c ∈ Finset.range ((N + 1) / m + 1), (m : ℝ) * ((1 / 2 : ℝ) ^ c * ‖ω₀ - ω_star‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right (Nat.le_succ _))))
            fun _ _ _ ↦ by positivity
        exact add_le_add le_rfl ((Finset.sum_le_sum hpt).trans
          (hsub.trans ((hblk (N / m + 1)).le.trans hsub2)))
    have hle2 : ∑ c ∈ Finset.range (N / m + 1), (1 / 2 : ℝ) ^ c ≤ 2 := by
      linarith [hgeom (N / m + 1), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N / m + 1)]
    have hfac : ∑ c ∈ Finset.range (N / m + 1), (m : ℝ) * ((1 / 2 : ℝ) ^ c * ‖ω₀ - ω_star‖) =
        (m : ℝ) * ‖ω₀ - ω_star‖ * ∑ c ∈ Finset.range (N / m + 1), (1 / 2 : ℝ) ^ c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
    rw [hfac] at hle1
    exact hle1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle2 (by positivity)))
  obtain ⟨hE, hζ⟩ := tendsto_cycleMaxError_div_of_lemma3 hm hμ hL₁ hL₂ hstat hderiv hH_pd
    hH_lo hH_up hHess_lip hδ₀ h2L1 hinv (fun k i ↦ (hB_bd k i).2.1) (fun k i ↦ (hB_bd k i).2.2)
    hl1 hsumm
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hsumm.tendsto_atTop_zero, hE,
    exists_argmax_cycleMaxErr_tendsto hm hE, hζ⟩

/-- **Mokhtari–Eisen–Ribeiro Theorem 7 (local minimizer form)**: if `ω_star` is a local
minimizer of `(1 / m) * ∑ i, f i x` with `μ`-strongly convex, `L₁`-bounded component Hessians
at `ω_star` and `L₂`-Lipschitz Hessians, cyclic IQN converges superlinearly near `(ω_star, H_*)`. -/
theorem mokhtari_theorem7 {m : ℕ} (hm : 0 < m)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Fin m → EuclideanSpace ℝ ι → ℝ}
    {fGrad : Fin m → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {fHess : Fin m → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {ω_star : EuclideanSpace ℝ ι} {μ L₁ L₂ : ℝ}
    (hμ : 0 < μ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hgrad : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ ι, HasGradientAt (f i) (fGrad i x) x)
    (hmin : IsLocalMin (fun x ↦ (1 / (m : ℝ)) * ∑ i : Fin m, f i x) ω_star)
    (hderiv : ∀ i : Fin m, ∀ x : EuclideanSpace ℝ ι,
      HasFDerivAt (fGrad i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x)) x)
    (hH_pd : ∀ i : Fin m, (fHess i ω_star).PosDef)
    (hH_lo : ∀ i : Fin m, ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((fHess i ω_star) *ᵥ v))
    (hH_up : ∀ i : Fin m, ∀ v : ι → ℝ, v ⬝ᵥ ((fHess i ω_star) *ᵥ v) ≤ L₁ * (v ⬝ᵥ v))
    (hHess_lip : ∀ i : Fin m, ∀ x y : EuclideanSpace ℝ ι,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (fHess i x - fHess i y)‖ ≤ L₂ * ‖x - y‖) :
    ∃ ε > 0, ∃ δ > 0, ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1,
      δ₀ ≤ μ / (4 * L₁) ∧ 2 * L₁ * δ₀ / μ ≤ 1 / 2 ∧ δ = δ₀ / 2 ∧
      ∀ (ω₀ : EuclideanSpace ℝ ι) (B₀ : Fin m → Matrix ι ι ℝ),
        ‖ω₀ - ω_star‖ < ε →
        (∀ i : Fin m, (B₀ i).IsSymm ∧
          weightedFrobNorm (invSqrtMat (fHess i ω_star)) (B₀ i - fHess i ω_star) < δ) →
        let seq := iqnCyclicSeq hm fGrad ω₀ B₀
        Filter.Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (seq k).ω) Filter.atTop (nhds ω_star) ∧
        Filter.Tendsto
          (fun c : ℕ ↦ cycleMaxErr seq ω_star hm (c + 1) / cycleMaxErr seq ω_star hm c)
          Filter.atTop (nhds 0) ∧
        (∃ tilde_ω : ℕ → EuclideanSpace ℝ ι,
          (∀ c : ℕ, ∃ j : Fin m, tilde_ω c = WithLp.toLp 2 (seq (c * m + j.val)).ω ∧
            ‖tilde_ω c - ω_star‖ = cycleMaxErr seq ω_star hm c) ∧
          Filter.Tendsto (fun c : ℕ ↦ ‖tilde_ω (c + 1) - ω_star‖ / ‖tilde_ω c - ω_star‖)
            Filter.atTop (nhds 0)) ∧
        (∃ ζ : ℕ → ℝ, (∀ k : ℕ, 0 < ζ k ∧ ‖WithLp.toLp 2 (seq k).ω - ω_star‖ ≤ ζ k) ∧
          Filter.Tendsto (fun k : ℕ ↦ ζ (k + 1) / ζ k) Filter.atTop (nhds 0)) :=
  mokhtari_theorem7_within hm hμ hL₁ hL₂
    (sum_grad_eq_zero_of_isLocalMin hm (fun i ↦ hgrad i ω_star) hmin)
    hderiv hH_pd hH_lo hH_up hHess_lip

end SuperlinearConvergence

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

section NonDegenerateWitness

/-- Smooth non-quadratic strongly convex component functions on `ℝ²` (`m = 2`) with individually
nonzero gradients at `0` whose sum vanishes at `0`. -/
noncomputable def iqnWitnessFun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then 2 * (x 0) ^ 2 + (3 / 2) * (x 1) ^ 2 + (1 - Real.cos (x 0)) + x 0
  else (3 / 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 + (1 - Real.cos (x 1)) - x 0

/-- Definitional unfolding of `Optimization.iqnWitnessFun`. -/
theorem iqnWitnessFun_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    iqnWitnessFun i x =
      if i = 0 then 2 * (x 0) ^ 2 + (3 / 2) * (x 1) ^ 2 + (1 - Real.cos (x 0)) + x 0
      else (3 / 2) * (x 0) ^ 2 + 2 * (x 1) ^ 2 + (1 - Real.cos (x 1)) - x 0 := rfl

@[simp]
theorem iqnWitnessFun_zero (i : Fin 2) : iqnWitnessFun i 0 = 0 := by
  fin_cases i <;> simp [iqnWitnessFun]

/-- Exact component gradients of `Optimization.iqnWitnessFun`. -/
noncomputable def iqnWitnessGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then WithLp.toLp 2 ![4 * x 0 + Real.sin (x 0) + 1, 3 * x 1]
  else WithLp.toLp 2 ![3 * x 0 - 1, 4 * x 1 + Real.sin (x 1)]

/-- Definitional unfolding of `Optimization.iqnWitnessGrad`. -/
theorem iqnWitnessGrad_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    iqnWitnessGrad i x =
      if i = 0 then WithLp.toLp 2 ![4 * x 0 + Real.sin (x 0) + 1, 3 * x 1]
      else WithLp.toLp 2 ![3 * x 0 - 1, 4 * x 1 + Real.sin (x 1)] := rfl

@[simp]
theorem iqnWitnessGrad_zero_zero : iqnWitnessGrad 0 0 = WithLp.toLp 2 ![1, 0] := by
  ext k; fin_cases k <;> simp [iqnWitnessGrad]

@[simp]
theorem iqnWitnessGrad_one_zero : iqnWitnessGrad 1 0 = WithLp.toLp 2 ![-1, 0] := by
  ext k; fin_cases k <;> simp [iqnWitnessGrad]

/-- Exact component Hessians of `Optimization.iqnWitnessFun`. -/
noncomputable def iqnWitnessHess (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then Matrix.diagonal ![4 + Real.cos (x 0), 3]
  else Matrix.diagonal ![3, 4 + Real.cos (x 1)]

/-- Definitional unfolding of `Optimization.iqnWitnessHess`. -/
theorem iqnWitnessHess_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    iqnWitnessHess i x =
      if i = 0 then Matrix.diagonal ![4 + Real.cos (x 0), 3]
      else Matrix.diagonal ![3, 4 + Real.cos (x 1)] := rfl

@[simp]
theorem iqnWitnessHess_zero_zero : iqnWitnessHess 0 0 = Matrix.diagonal ![5, 3] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [iqnWitnessHess]; norm_num

@[simp]
theorem iqnWitnessHess_one_zero : iqnWitnessHess 1 0 = Matrix.diagonal ![3, 5] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [iqnWitnessHess]; norm_num

private noncomputable def coordCLM2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      change |x i| ≤ 1 * ‖x‖; rw [one_mul]
      have hle : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
        fin_cases i
        · change (x 0) ^ 2 ≤ _; simp only [← sq]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        · change (x 1) ^ 2 ≤ _; simp only [← sq]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa only [sq_abs] using hle)

private lemma coordCLM2_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM2 i x = x i := rfl

private noncomputable def toEuclCLM2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    2 fun v ↦ by
      change ‖WithLp.toLp 2 v‖ ≤ 2 * ‖v‖
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
      rw [mul_pow, norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
      simp only [← sq]
      have h0sq : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v 0) 2
      have h1sq : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v 1) 2
      linarith [sq_nonneg ‖v‖]

private lemma toEuclCLM2_apply (v : Fin 2 → ℝ) (k : Fin 2) : (toEuclCLM2 v) k = v k := rfl

/-- **Non-degenerate intended-domain witness**: exhibits an explicit `C^{2,1}` non-quadratic
finite sum on `ℝ²` (`m = 2`) with distinct component Hessians at `ω_star = 0`, individually
nonzero component gradients at `0`, non-exact initial Hessian approximations `B₀ i ≠ H_* i`, and
`ω₀ ≠ 0`, simultaneously satisfying `Optimization.mokhtari_lemma3` and
`Optimization.mokhtari_theorem7`. -/
theorem exists_finTwo_iqn_convergence_witness :
    ∃ (ω₀ : EuclideanSpace ℝ (Fin 2)) (B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ω₀ ≠ 0 ∧ iqnWitnessGrad 0 0 ≠ 0 ∧ iqnWitnessHess 0 0 ≠ iqnWitnessHess 1 0 ∧
      (∀ i : Fin 2, B₀ i ≠ iqnWitnessHess i 0) ∧
      (∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
        HasGradientAt (iqnWitnessFun i) (iqnWitnessGrad i x) x) ∧
      IsLocalMin (fun x ↦ (1 / (2 : ℝ)) * ∑ i : Fin 2, iqnWitnessFun i x) 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖WithLp.toLp 2 (iqnCyclicSeq (by norm_num : 0 < 2) iqnWitnessGrad ω₀ B₀ k).ω - 0‖ ≤
          (1 / 2 : ℝ) ^ ((k - 1) / 2 + 2) * ‖ω₀ - 0‖) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ WithLp.toLp 2 (iqnCyclicSeq (by norm_num : 0 < 2) iqnWitnessGrad ω₀ B₀ k).ω)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun c : ℕ ↦
          cycleMaxErr (iqnCyclicSeq (by norm_num : 0 < 2) iqnWitnessGrad ω₀ B₀) 0
              (by norm_num) (c + 1) /
            cycleMaxErr (iqnCyclicSeq (by norm_num : 0 < 2) iqnWitnessGrad ω₀ B₀) 0
              (by norm_num) c)
        Filter.atTop (nhds 0) := by
  have hm2 : 0 < (2 : ℕ) := by norm_num
  have hgrad : ∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (iqnWitnessFun i) (iqnWitnessGrad i x) x := fun i x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    let c0 := coordCLM2 0; let c1 := coordCLM2 1
    have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) c0 x := c0.hasFDerivAt
    have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) c1 x := c1.hasFDerivAt
    have hcos0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 0))
        ((-Real.sin (x 0)) • c0) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hc0
    have hcos1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y 1))
        ((-Real.sin (x 1)) • c1) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x hc1
    fin_cases i
    · let hf := ((((hc0.pow 2).const_mul (2 : ℝ)).add ((hc1.pow 2).const_mul (3 / 2 : ℝ))).add
          ((hasFDerivAt_const (1 : ℝ) x).sub hcos0)).add hc0
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iqnWitnessFun 0 y) =
          (((fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y 0) ^ 2) +
            fun y ↦ (3 / 2) * (y 1) ^ 2) +
            ((fun _ ↦ (1 : ℝ)) - fun y ↦ Real.cos (y 0)) + fun y ↦ y 0) :=
        funext fun y ↦ by simp [iqnWitnessFun]
      have hlin : (2 : ℝ) • (((2 : ℕ) • (x 0) ^ (2 - 1)) • c0) +
            (3 / 2 : ℝ) • (((2 : ℕ) • (x 1) ^ (2 - 1)) • c1) +
            ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - (-Real.sin (x 0)) • c0) + c0 =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (iqnWitnessGrad 0 x) := by
        ext y
        simp only [add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          iqnWitnessGrad, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, c0, c1, coordCLM2_apply]
        ring
      change HasFDerivAt (fun y ↦ iqnWitnessFun 0 y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (iqnWitnessGrad 0 x)) x
      rw [hfun, ← hlin]; exact hf
    · let hf := ((((hc0.pow 2).const_mul (3 / 2 : ℝ)).add ((hc1.pow 2).const_mul (2 : ℝ))).add
          ((hasFDerivAt_const (1 : ℝ) x).sub hcos1)).sub hc0
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iqnWitnessFun 1 y) =
          (((fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2) * (y 0) ^ 2) +
            fun y ↦ 2 * (y 1) ^ 2) +
            ((fun _ ↦ (1 : ℝ)) - fun y ↦ Real.cos (y 1)) - fun y ↦ y 0) :=
        funext fun y ↦ by simp [iqnWitnessFun]
      have hlin : (3 / 2 : ℝ) • (((2 : ℕ) • (x 0) ^ (2 - 1)) • c0) +
            (2 : ℝ) • (((2 : ℕ) • (x 1) ^ (2 - 1)) • c1) +
            ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - (-Real.sin (x 1)) • c1) - c0 =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (iqnWitnessGrad 1 x) := by
        ext y
        simp only [add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
          InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
          iqnWitnessGrad, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
          conj_trivial, c0, c1, coordCLM2_apply]
        ring
      change HasFDerivAt (fun y ↦ iqnWitnessFun 1 y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (iqnWitnessGrad 1 x)) x
      rw [hfun, ← hlin]; exact hf
  have hmin : IsLocalMin (fun x ↦ (1 / (2 : ℝ)) * ∑ i : Fin 2, iqnWitnessFun i x) 0 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Fin.sum_univ_two, iqnWitnessFun, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.cos_zero, sub_self, add_zero]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), Real.cos_le_one (x 0), Real.cos_le_one (x 1)]
  have hderiv : ∀ i : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (iqnWitnessGrad i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (iqnWitnessHess i x)) x := by
    intro i x
    let c0 := coordCLM2 0; let c1 := coordCLM2 1
    have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) c0 x := c0.hasFDerivAt
    have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) c1 x := c1.hasFDerivAt
    have hsin0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0))
        ((Real.cos (x 0)) • c0) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hc0
    have hsin1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 1))
        ((Real.cos (x 1)) • c1) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x hc1
    fin_cases i
    · have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
            fun k : Fin 2 ↦ if k = 0 then 4 * y 0 + Real.sin (y 0) + 1 else 3 * y 1)
          (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then (4 : ℝ) • c0 + Real.cos (x 0) • c0 + 0 else (3 : ℝ) • c1) x := by
        rw [hasFDerivAt_pi]; intro k; fin_cases k
        · exact (((hc0.const_mul (4 : ℝ)).add hsin0).add (hasFDerivAt_const 1 x))
        · exact (hc1.const_mul (3 : ℝ))
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iqnWitnessGrad 0 y) =
          (fun y ↦ toEuclCLM2 fun k : Fin 2 ↦
            if k = 0 then 4 * y 0 + Real.sin (y 0) + 1 else 3 * y 1) := by
        ext y k; rw [toEuclCLM2_apply]; fin_cases k <;> simp [iqnWitnessGrad]
      have hlin : toEuclCLM2.comp (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then (4 : ℝ) • c0 + Real.cos (x 0) • c0 + 0 else (3 : ℝ) • c1) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (iqnWitnessHess 0 x) := by
        ext y k
        change (toEuclCLM2.comp (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then (4 : ℝ) • c0 + Real.cos (x 0) • c0 + 0 else (3 : ℝ) • c1) y) k = _
        rw [ContinuousLinearMap.comp_apply, toEuclCLM2_apply, ContinuousLinearMap.pi_apply]
        fin_cases k
        · simp [c0, coordCLM2_apply, iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [c1, coordCLM2_apply, iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two]
      change HasFDerivAt (fun y ↦ iqnWitnessGrad 0 y)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (iqnWitnessHess 0 x)) x
      rw [hfun, ← hlin]; exact toEuclCLM2.hasFDerivAt.comp x hpi
    · have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
            fun k : Fin 2 ↦ if k = 0 then 3 * y 0 - 1 else 4 * y 1 + Real.sin (y 1))
          (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then (3 : ℝ) • c0 - 0 else (4 : ℝ) • c1 + Real.cos (x 1) • c1) x := by
        rw [hasFDerivAt_pi]; intro k; fin_cases k
        · exact ((hc0.const_mul (3 : ℝ)).sub (hasFDerivAt_const 1 x))
        · exact ((hc1.const_mul (4 : ℝ)).add hsin1)
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iqnWitnessGrad 1 y) =
          (fun y ↦ toEuclCLM2 fun k : Fin 2 ↦
            if k = 0 then 3 * y 0 - 1 else 4 * y 1 + Real.sin (y 1)) := by
        ext y k; rw [toEuclCLM2_apply]; fin_cases k <;> simp [iqnWitnessGrad]
      have hlin : toEuclCLM2.comp (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then (3 : ℝ) • c0 - 0 else (4 : ℝ) • c1 + Real.cos (x 1) • c1) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (iqnWitnessHess 1 x) := by
        ext y k
        change (toEuclCLM2.comp (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then (3 : ℝ) • c0 - 0 else (4 : ℝ) • c1 + Real.cos (x 1) • c1) y) k = _
        rw [ContinuousLinearMap.comp_apply, toEuclCLM2_apply, ContinuousLinearMap.pi_apply]
        fin_cases k
        · simp [c0, coordCLM2_apply, iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two]
        · simp [c1, coordCLM2_apply, iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two]; ring
      change HasFDerivAt (fun y ↦ iqnWitnessGrad 1 y)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (iqnWitnessHess 1 x)) x
      rw [hfun, ← hlin]; exact toEuclCLM2.hasFDerivAt.comp x hpi
  have hH_pd : ∀ i : Fin 2, (iqnWitnessHess i 0).PosDef := fun i ↦ by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (IsSymm.ext fun a b ↦ by
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [iqnWitnessHess])) fun v hv ↦ ?_
    rw [star_trivial]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext fun k ↦ by fin_cases k <;> tauto)
    fin_cases i <;> rcases hne with h | h <;>
      simp [iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [sq_pos_iff.mpr h, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hH_lo : ∀ i : Fin 2, ∀ v : Fin 2 → ℝ, 3 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (iqnWitnessHess i 0 *ᵥ v) :=
    fun i v ↦ by fin_cases i <;> simp [iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hH_up : ∀ i : Fin 2, ∀ v : Fin 2 → ℝ, v ⬝ᵥ (iqnWitnessHess i 0 *ᵥ v) ≤ 5 * (v ⬝ᵥ v) :=
    fun i v ↦ by fin_cases i <;> simp [iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hHess_lip : ∀ i : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (iqnWitnessHess i x - iqnWitnessHess i y)‖ ≤
        1 * ‖x - y‖ := fun i x y ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [one_mul]
    have hcos : ∀ a b : ℝ, |Real.cos a - Real.cos b| ≤ |a - b| := fun a b ↦ by
      have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Real.cos)
        (fun t _ ↦ (Real.hasDerivAt_cos t).differentiableAt)
        (fun t _ ↦ by rw [(Real.hasDerivAt_cos t).deriv]; simpa [Real.norm_eq_abs] using
          Real.abs_sin_le_one t) trivial trivial (x := b) (y := a)
      simpa [Real.norm_eq_abs, mul_one] using hmv
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · have h0 : |Real.cos (x 0) - Real.cos (y 0)| ≤ ‖x - y‖ := (hcos (x 0) (y 0)).trans
        ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by
          rw [sq_abs, norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, ← sq]; nlinarith [sq_nonneg (x 1 - y 1)]))
      have hv0 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
        simp only [← sq]; nlinarith [sq_nonneg (v 1)]
      have hv_eq : (iqnWitnessHess 0 x - iqnWitnessHess 0 y) *ᵥ v.ofLp =
          ![(Real.cos (x 0) - Real.cos (y 0)) * v 0, 0] := by
        ext k; fin_cases k <;> simp [iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two]
      have hi0 : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
      rw [Matrix.ofLp_toEuclideanCLM, hi0, hv_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq]
      have hsq : (Real.cos (x 0) - Real.cos (y 0)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      nlinarith [sq_nonneg (v 0), sq_nonneg ‖x - y‖]
    · have h1 : |Real.cos (x 1) - Real.cos (y 1)| ≤ ‖x - y‖ := (hcos (x 1) (y 1)).trans
        ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by
          rw [sq_abs, norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, ← sq]; nlinarith [sq_nonneg (x 0 - y 0)]))
      have hv1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
        simp only [← sq]; nlinarith [sq_nonneg (v 0)]
      have hi1 : (⟨1, by norm_num⟩ : Fin 2) = 1 := rfl
      have hv_eq : (iqnWitnessHess 1 x - iqnWitnessHess 1 y) *ᵥ v.ofLp =
          ![0, (Real.cos (x 1) - Real.cos (y 1)) * v 1] := by
        ext k; fin_cases k <;> simp [iqnWitnessHess, mulVec, dotProduct, Fin.sum_univ_two]
      rw [Matrix.ofLp_toEuclideanCLM, hi1, hv_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq]
      have hsq : (Real.cos (x 1) - Real.cos (y 1)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (v 1), sq_nonneg ‖x - y‖]
  have hstat := sum_grad_eq_zero_of_isLocalMin hm2 (fun i ↦ hgrad i 0) hmin
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, _, _, _, _, _, hlem3⟩ := mokhtari_lemma3 hm2 (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1) hstat hderiv hH_pd hH_lo hH_up
    hHess_lip (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, _, _, _, _, _, hthm7⟩ :=
    mokhtari_theorem7 hm2 (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 1) hgrad hmin hderiv hH_pd hH_lo hH_up hHess_lip
  let ε := min ε₁ ε₂; let δ := min δ₁ δ₂
  have hε : 0 < ε := lt_min hε₁ hε₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let ω₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε / 2, 0]
  let B₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (1 + δ / 4) • iqnWitnessHess i 0
  have hω₀_ne : ω₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [ω₀] at this; linarith
  have hω₀_bd : ‖ω₀ - 0‖ < ε := by
    rw [sub_zero]
    have hnorm : ‖ω₀‖ = ε / 2 := le_antisymm
      ((sq_le_sq₀ (by positivity) (by positivity)).mp (by
        rw [norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
        simp [ω₀, ← sq]))
      ((sq_le_sq₀ (by positivity) (by positivity)).mp (by
        rw [norm_sq_eq_dotProduct_conv, dotProduct, Fin.sum_univ_two]
        simp [ω₀, ← sq]))
    linarith
  have hB₀_bd : ∀ i : Fin 2, (B₀ i).IsSymm ∧
      weightedFrobNorm (invSqrtMat (iqnWitnessHess i 0)) (B₀ i - iqnWitnessHess i 0) < δ :=
    fun i ↦ by
    refine ⟨((hH_pd i).isHermitian.isSymm).smul (1 + δ / 4), ?_⟩
    have hdiff : B₀ i - iqnWitnessHess i 0 = (δ / 4) • iqnWitnessHess i 0 := by
      dsimp only [B₀]; rw [add_smul, one_smul]; abel
    rw [hdiff, weightedFrobNorm_smul, abs_of_pos (by positivity), weightedFrobNorm_def,
      invSqrtMat_mul_H_mul_invSqrtMat (hH_pd i), frobNorm_one]
    have hsqrt2 : Real.sqrt (Fintype.card (Fin 2) : ℝ) < 2 := by
      rw [Fintype.card_fin, Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hB₀_ne : ∀ i : Fin 2, B₀ i ≠ iqnWitnessHess i 0 := fun i heq ↦ by
    have hwf :
        weightedFrobNorm (invSqrtMat (iqnWitnessHess i 0)) (B₀ i - iqnWitnessHess i 0) = 0 := by
      rw [sub_eq_zero.mpr heq, weightedFrobNorm_zero]
    have hwf_pos : 0 < weightedFrobNorm (invSqrtMat (iqnWitnessHess i 0))
        (B₀ i - iqnWitnessHess i 0) := by
      rw [show B₀ i - iqnWitnessHess i 0 = (δ / 4) • iqnWitnessHess i 0 by
        dsimp only [B₀]; rw [add_smul, one_smul]; abel,
        weightedFrobNorm_smul, abs_of_pos (by positivity), weightedFrobNorm_def,
        invSqrtMat_mul_H_mul_invSqrtMat (hH_pd i), frobNorm_one]
      have hpos : 0 < Real.sqrt (Fintype.card (Fin 2) : ℝ) := by simp
      positivity
    linarith
  have hgrad0_ne : iqnWitnessGrad 0 0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [iqnWitnessGrad] at this
  have hHess_ne : iqnWitnessHess 0 0 ≠ iqnWitnessHess 1 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [iqnWitnessHess] at this; norm_num at this
  have h1 := hlem3 ω₀ B₀ (hω₀_bd.trans_le (min_le_left _ _)) fun i ↦
    ⟨(hB₀_bd i).1, (hB₀_bd i).2.trans_le (min_le_left _ _)⟩
  have h2 := hthm7 ω₀ B₀ (hω₀_bd.trans_le (min_le_right _ _)) fun i ↦
    ⟨(hB₀_bd i).1, (hB₀_bd i).2.trans_le (min_le_right _ _)⟩
  exact ⟨ω₀, B₀, hω₀_ne, hgrad0_ne, hHess_ne, hB₀_ne, hgrad, hmin, h1.1, h2.1, h2.2.1⟩

end NonDegenerateWitness

end Optimization
