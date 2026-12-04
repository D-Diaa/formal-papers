/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ahlswede--Daykin Four-Function Theorem, FKG, and Holley Monotonicity

Establishes the continuous Ahlswede--Daykin four-function theorem on compact boxes `[a, b]^K`
by elementary finite-sum induction (`n = 2` algebraic inequality + uniform Riemann sums +
induction on dimension `K`), and derives three immediate consequences under standard Lean axioms:
1. **FKG inequality** (`cov_nonneg_of_logSupermodular`) for continuous log-supermodular densities
   on open sublattices `Ω ⊆ [a, b]^K`, including unbounded `L¹` monotone observables via
   truncation.
2. **Bilinear covariance sandwich** (`abs_cov_le_cov_of_monotone_sandwich`): if `M ± F` and
   `W ± H` are coordinatewise nondecreasing on `Ω`, then `|Cov_σ(F, H)| ≤ Cov_σ(M, W)`.
3. **Holley stochastic monotonicity** (`holley_integral_le`, `holley_tail_upper_le`,
   `holley_tail_lower_le`) for continuous nonnegative densities satisfying the cross-inequality
   `p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)`, and stability under coordinatewise product factors
   (`holley_mul_coord_prod`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Finite and continuous 1D Ahlswede--Daykin four-function theorem -/

private lemma four_func_two {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h11 : a₁ * b₁ ≤ c₁ * d₁) (h22 : a₂ * b₂ ≤ c₂ * d₂)
    (h12 : a₁ * b₂ ≤ c₂ * d₁) (h21 : a₂ * b₁ ≤ c₂ * d₁) :
    (a₁ + a₂) * (b₁ + b₂) ≤ (c₁ + c₂) * (d₁ + d₂) := by
  have hcross : a₁ * b₂ + a₂ * b₁ ≤ c₁ * d₂ + c₂ * d₁ := by
    set M := c₂ * d₁
    have hM_nn : 0 ≤ M := mul_nonneg hc₂ hd₁
    by_cases hM0 : M = 0
    · have h12' : a₁ * b₂ = 0 := le_antisymm (hM0 ▸ h12) (mul_nonneg ha₁ hb₂)
      have h21' : a₂ * b₁ = 0 := le_antisymm (hM0 ▸ h21) (mul_nonneg ha₂ hb₁)
      have hc1d2 : 0 ≤ c₁ * d₂ := mul_nonneg hc₁ hd₂
      linarith
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      have hprod : (a₁ * b₂) * (a₂ * b₁) ≤ M * (c₁ * d₂) := by
        calc (a₁ * b₂) * (a₂ * b₁)
            = (a₁ * b₁) * (a₂ * b₂) := by ring
          _ ≤ (c₁ * d₁) * (c₂ * d₂) :=
              mul_le_mul h11 h22 (mul_nonneg ha₂ hb₂) (mul_nonneg hc₁ hd₁)
          _ = M * (c₁ * d₂) := by ring
      have hsq : 0 ≤ (M - a₁ * b₂) * (M - a₂ * b₁) :=
        mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr h21)
      have hlin : M * (a₁ * b₂ + a₂ * b₁) ≤ M * (c₁ * d₂ + M) := by nlinarith
      exact le_of_mul_le_mul_left hlin hM_pos
  linarith

/-- Discrete 1D Ahlswede--Daykin four-function theorem on `Fin n`. -/
theorem four_func_fin : ∀ (n : ℕ) (a b c d : Fin n → ℝ),
    (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) → (∀ i, 0 ≤ d i) →
    (∀ i j : Fin n, a i * b j ≤ c (max i j) * d (min i j)) →
    (∑ i : Fin n, a i) * (∑ j : Fin n, b j) ≤ (∑ i : Fin n, c i) * (∑ j : Fin n, d j)
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, a, b, c, d, ha, hb, hc, hd, hle => by
      set a' : Fin n → ℝ := fun i ↦ a i.castSucc
      set b' : Fin n → ℝ := fun i ↦ b i.castSucc
      set c' : Fin n → ℝ := fun i ↦ c i.castSucc
      set d' : Fin n → ℝ := fun i ↦ d i.castSucc
      have hih : (∑ i : Fin n, a' i) * (∑ j : Fin n, b' j) ≤
          (∑ i : Fin n, c' i) * (∑ j : Fin n, d' j) := by
        refine four_func_fin n a' b' c' d'
          (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
          (fun i ↦ hc i.castSucc) (fun i ↦ hd i.castSucc) fun i j ↦ ?_
        have h1 := hle i.castSucc j.castSucc
        have hmax : max i.castSucc j.castSucc = (max i j).castSucc := by
          rcases le_total i j with hij | hji
          · rw [max_eq_right hij, max_eq_right (Fin.castSucc_le_castSucc_iff.mpr hij)]
          · rw [max_eq_left hji, max_eq_left (Fin.castSucc_le_castSucc_iff.mpr hji)]
        have hmin : min i.castSucc j.castSucc = (min i j).castSucc := by
          rcases le_total i j with hij | hji
          · rw [min_eq_left hij, min_eq_left (Fin.castSucc_le_castSucc_iff.mpr hij)]
          · rw [min_eq_right hji, min_eq_right (Fin.castSucc_le_castSucc_iff.mpr hji)]
        simpa only [a', b', c', d', hmax, hmin] using h1
      have h22 : a (Fin.last n) * b (Fin.last n) ≤ c (Fin.last n) * d (Fin.last n) := by
        simpa using hle (Fin.last n) (Fin.last n)
      have h12 : (∑ i : Fin n, a' i) * b (Fin.last n) ≤
          c (Fin.last n) * (∑ i : Fin n, d' i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : i.castSucc ≤ Fin.last n := Fin.le_last _
        simpa [a', d', max_eq_right hi, min_eq_left hi] using hle i.castSucc (Fin.last n)
      have h21 : a (Fin.last n) * (∑ j : Fin n, b' j) ≤
          c (Fin.last n) * (∑ j : Fin n, d' j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : j.castSucc ≤ Fin.last n := Fin.le_last _
        simpa [b', d', max_eq_left hj, min_eq_right hj] using hle (Fin.last n) j.castSucc
      simp_rw [Fin.sum_univ_castSucc]
      exact four_func_two
        (Finset.sum_nonneg fun i _ ↦ ha i.castSucc) (ha (Fin.last n))
        (Finset.sum_nonneg fun i _ ↦ hb i.castSucc) (hb (Fin.last n))
        (Finset.sum_nonneg fun i _ ↦ hc i.castSucc) (hc (Fin.last n))
        (Finset.sum_nonneg fun i _ ↦ hd i.castSucc) (hd (Fin.last n))
        hih h22 h12 h21

private lemma tendsto_riemannSum_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ((b - a) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), f (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)))
      atTop (nhds (∫ t in Icc a b, f t)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hIco : ∫ t in Icc a b, f t = ∫ t in Ico a b, f t :=
    MeasureTheory.setIntegral_congr_set Ico_ae_eq_Icc.symm
  rw [hIco]
  let idx : ℕ → ℝ → ℕ := fun n t ↦
    min n (Nat.floor ((t - a) / (b - a) * ((n + 1 : ℕ) : ℝ)))
  let pt : ℕ → ℝ → ℝ := fun n t ↦
    a + (idx n t : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)
  have hpt_mem (n : ℕ) (t : ℝ) : pt n t ∈ Icc a b := by
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hle : (idx n t : ℝ) ≤ (n + 1 : ℕ) := by
      have : idx n t ≤ n := Nat.min_le_left _ _
      exact_mod_cast (this.trans (Nat.le_succ n))
    constructor
    · dsimp only [pt]
      linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg (idx n t)) hba.le) hn_pos.le]
    · dsimp only [pt]
      have : (idx n t : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hn_pos]
        linarith [mul_le_mul_of_nonneg_right hle hba.le]
      linarith
  have hval (n : ℕ) :
      (∫ t in Ico a b, f (pt n t) =
        ((b - a) / ((n + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n + 1), f (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) ∧
      IntegrableOn (fun t ↦ f (pt n t)) (Ico a b) := by
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    let h : ℝ := (b - a) / ((n + 1 : ℕ) : ℝ)
    have hh_pos : 0 < h := div_pos hba hn_pos
    let I : Fin (n + 1) → Set ℝ :=
      fun k ↦ Ico (a + (k.val : ℝ) * h) (a + ((k.val : ℝ) + 1) * h)
    have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin (n + 1))) I := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        have : a + ((i.val : ℝ) + 1) * h ≤ a + (j.val : ℝ) * h := by nlinarith [hh_pos]
        linarith [hti.2, htj.1]
      · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        have : a + ((j.val : ℝ) + 1) * h ≤ a + (i.val : ℝ) * h := by nlinarith [hh_pos]
        linarith [htj.2, hti.1]
    have hunion : Ico a b = ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), I k := by
      ext t
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, I, mem_Ico]
      constructor
      · intro ht
        have hq_nn : 0 ≤ (t - a) / h := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
        have hq_lt : (t - a) / h < (n + 1 : ℕ) := by
          have : (t - a) / h = (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) := by
            dsimp only [h]; field_simp [hba.ne', hn_pos.ne']
          rw [this]
          have ht1 : (t - a) / (b - a) < 1 := (div_lt_one hba).mpr (by linarith [ht.2])
          nlinarith [hn_pos]
        let m : ℕ := Nat.floor ((t - a) / h)
        have hm_lt : m < n + 1 := (Nat.floor_lt hq_nn).mpr hq_lt
        refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
        · have hm_le : (m : ℝ) ≤ (t - a) / h := Nat.floor_le hq_nn
          have := (le_div_iff₀ hh_pos).mp hm_le
          linarith
        · have hm_gt : (t - a) / h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hh_pos).mp hm_gt
          linarith
      · rintro ⟨k, hk1, hk2⟩
        have hk_le : (k.val : ℝ) + 1 ≤ (n + 1 : ℕ) := by
          exact_mod_cast (Nat.succ_le_of_lt k.isLt)
        have hend : ((n + 1 : ℕ) : ℝ) * h = b - a := by
          dsimp only [h]; field_simp [hn_pos.ne']
        exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.val, hh_pos],
          by nlinarith [hk_le, hh_pos, hend]⟩
    have hidx_eq (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ I k) : idx n t = k.val := by
      have hq_eq : (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) = (t - a) / h := by
        dsimp only [h]; field_simp [hba.ne', hn_pos.ne']
      have hlo : (k.val : ℝ) ≤ (t - a) / h := (le_div_iff₀ hh_pos).mpr (by linarith [ht.1])
      have hhi : (t - a) / h < (k.val : ℝ) + 1 := (div_lt_iff₀ hh_pos).mpr (by linarith [ht.2])
      have hfl : Nat.floor ((t - a) / (b - a) * ((n + 1 : ℕ) : ℝ)) = k.val := by
        rw [hq_eq]
        exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo) |>.mpr ⟨hlo, hhi⟩
      dsimp only [idx]
      rw [hfl, Nat.min_eq_right (Nat.le_of_lt_succ k.isLt)]
    have hconst (k : Fin (n + 1)) :
        ∫ t in I k, f (pt n t) =
          h * f (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)) := by
      have hpt_eq : Set.EqOn (fun t ↦ f (pt n t))
          (fun _ ↦ f (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) (I k) :=
        fun t ht ↦ by dsimp only [pt]; rw [hidx_eq k ht]
      rw [setIntegral_congr_fun measurableSet_Ico hpt_eq, setIntegral_const,
        Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [hh_pos]),
        smul_eq_mul]
      ring
    have hint_k (k : Fin (n + 1)) : IntegrableOn (fun t ↦ f (pt n t)) (I k) := by
      have hpt_eq : Set.EqOn (fun t ↦ f (pt n t))
          (fun _ ↦ f (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) (I k) :=
        fun t ht ↦ by dsimp only [pt]; rw [hidx_eq k ht]
      exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun hpt_eq.symm
        measurableSet_Ico
    have hint_all : ∀ s : Finset (Fin (n + 1)),
        IntegrableOn (fun t ↦ f (pt n t)) (⋃ k ∈ s, I k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [integrableOn_empty]
      | insert k s _ ih =>
        have hrew : (⋃ j ∈ insert k s, I j) = I k ∪ ⋃ j ∈ s, I j := by ext x; simp
        rw [hrew]
        exact (hint_k k).union ih
    constructor
    · rw [hunion, integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ico) hdisj
        (fun k _ ↦ hint_k k)]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hconst k
    · rw [hunion]; exact hint_all Finset.univ
  have hval_eq (n : ℕ) :
      ((b - a) / ((n + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (n + 1), f (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)) =
        ∫ t in Ico a b, f (pt n t) := (hval n).1.symm
  simp_rw [hval_eq]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab.le⟩)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_
    (integrableOn_const (hs := measure_Ico_lt_top.ne)) ?_ ?_
  · intro n
    exact (hval n).2.aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun t ↦ hM (pt n t) (hpt_mem n t)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hpt_tend : Tendsto (fun n ↦ pt n t) atTop (nhds t) := by
      have hba_pos : 0 < b - a := hba
      have hnorm : ∀ n : ℕ, |pt n t - t| ≤ (b - a) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hq_nn : 0 ≤ (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le) hn_pos.le
        have hq_lt : (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) < (n + 1 : ℕ) := by
          have : (t - a) / (b - a) < 1 := (div_lt_one hba_pos).mpr (by linarith [ht.2])
          nlinarith
        have hfl_le : Nat.floor ((t - a) / (b - a) * ((n + 1 : ℕ) : ℝ)) ≤ n :=
          Nat.le_of_lt_succ ((Nat.floor_lt hq_nn).mpr hq_lt)
        have hidx : idx n t = Nat.floor ((t - a) / (b - a) * ((n + 1 : ℕ) : ℝ)) :=
          Nat.min_eq_right hfl_le
        have h1 : (idx n t : ℝ) ≤ (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) := by
          rw [hidx]; exact Nat.floor_le hq_nn
        have h2 : (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) < (idx n t : ℝ) + 1 := by
          rw [hidx]; exact Nat.lt_floor_add_one _
        have hstep1 : pt n t ≤ t := by
          dsimp only [pt]
          have : (idx n t : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) ≤ t - a := by
            rw [div_le_iff₀ hn_pos]
            have := mul_le_mul_of_nonneg_right h1 hba_pos.le
            have hsimp : (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) * (b - a) =
                (t - a) * ((n + 1 : ℕ) : ℝ) := by field_simp [hba_pos.ne']
            linarith
          linarith
        have hstep2 : t - pt n t ≤ (b - a) / ((n + 1 : ℕ) : ℝ) := by
          dsimp only [pt]
          have : t - a < ((idx n t : ℝ) + 1) * (b - a) / ((n + 1 : ℕ) : ℝ) := by
            rw [lt_div_iff₀ hn_pos]
            have := mul_lt_mul_of_pos_right h2 hba_pos
            have hsimp : (t - a) / (b - a) * ((n + 1 : ℕ) : ℝ) * (b - a) =
                (t - a) * ((n + 1 : ℕ) : ℝ) := by field_simp [hba_pos.ne']
            linarith
          have hrew : ((idx n t : ℝ) + 1) * (b - a) / ((n + 1 : ℕ) : ℝ) =
              (idx n t : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) +
                (b - a) / ((n + 1 : ℕ) : ℝ) := by
            ring
          linarith
        rw [abs_le]; constructor <;> linarith
      have hzero : Tendsto (fun n : ℕ ↦ (b - a) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := b - a)).mul
            ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop)
      exact Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have h0 := hN₀ n hn
        have hdiv_pos : 0 < (b - a) / ((n + 1 : ℕ) : ℝ) :=
          div_pos hba (Nat.cast_pos.mpr (Nat.succ_pos n))
        rw [Real.dist_eq, sub_zero, abs_of_pos hdiv_pos] at h0
        exact lt_of_le_of_lt (hnorm n) h0
    have hcont_at : ContinuousWithinAt f (Icc a b) t := hf t ⟨ht.1, ht.2.le⟩
    exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_tend
      (Eventually.of_forall fun n ↦ hpt_mem n t))

/-- Continuous 1D Ahlswede--Daykin four-function theorem on `Icc a b`. -/
theorem four_func_Icc {a b : ℝ} (hab : a ≤ b) {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hf₄ : ContinuousOn f₄ (Icc a b))
    (h1 : ∀ t ∈ Icc a b, 0 ≤ f₁ t) (h2 : ∀ t ∈ Icc a b, 0 ≤ f₂ t)
    (h3 : ∀ t ∈ Icc a b, 0 ≤ f₃ t) (h4 : ∀ t ∈ Icc a b, 0 ≤ f₄ t)
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      f₁ x * f₂ y ≤ f₃ (max x y) * f₄ (min x y)) :
    (∫ t in Icc a b, f₁ t) * (∫ t in Icc a b, f₂ t) ≤
      (∫ t in Icc a b, f₃ t) * (∫ t in Icc a b, f₄ t) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hS : ∀ n : ℕ,
      (((b - a) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), f₁ (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) *
      (((b - a) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), f₂ (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) ≤
      (((b - a) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), f₃ (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) *
      (((b - a) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1),
          f₄ (a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ))) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    set h : ℝ := (b - a) / ((n + 1 : ℕ) : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
    let x : Fin (n + 1) → ℝ := fun k ↦ a + (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ)
    have hx_mem (k : Fin (n + 1)) : x k ∈ Icc a b := by
      have hk : (k.val : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast k.isLt.le
      constructor
      · dsimp only [x]
        linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k.val) (sub_nonneg.mpr hab)) hn_pos.le]
      · dsimp only [x]
        have : (k.val : ℝ) * (b - a) / ((n + 1 : ℕ) : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hn_pos]
          linarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab)]
        linarith
    have hx_mono : Monotone x := fun i j hij ↦ by
      dsimp only [x]
      have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
      have := mul_le_mul_of_nonneg_right hij' (sub_nonneg.mpr hab)
      linarith [div_le_div_of_nonneg_right this hn_pos.le]
    have hfin := four_func_fin (n + 1) (f₁ ∘ x) (f₂ ∘ x) (f₃ ∘ x) (f₄ ∘ x)
      (fun k ↦ h1 _ (hx_mem k)) (fun k ↦ h2 _ (hx_mem k))
      (fun k ↦ h3 _ (hx_mem k)) (fun k ↦ h4 _ (hx_mem k)) fun i j ↦ by
        simp only [Function.comp_apply, hx_mono.map_max, hx_mono.map_min]
        exact hle (x i) (hx_mem i) (x j) (hx_mem j)
    calc (h * ∑ k, f₁ (x k)) * (h * ∑ k, f₂ (x k))
        = h ^ 2 * ((∑ k, f₁ (x k)) * (∑ k, f₂ (x k))) := by ring
      _ ≤ h ^ 2 * ((∑ k, f₃ (x k)) * (∑ k, f₄ (x k))) :=
          mul_le_mul_of_nonneg_left hfin (sq_nonneg h)
      _ = (h * ∑ k, f₃ (x k)) * (h * ∑ k, f₄ (x k)) := by ring
  exact le_of_tendsto_of_tendsto
    ((tendsto_riemannSum_Icc hlt hf₁).mul (tendsto_riemannSum_Icc hlt hf₂))
    ((tendsto_riemannSum_Icc hlt hf₃).mul (tendsto_riemannSum_Icc hlt hf₄))
    (Eventually.of_forall hS)

/-! ### 2. Multi-dimensional Ahlswede--Daykin four-function theorem on `[a, b]^K` -/

/-- Closed box `[a, b]^K` inside `Fin K → ℝ`. -/
def closedBox (K : ℕ) (a b : ℝ) : Set (Fin K → ℝ) :=
  Set.univ.pi fun _ : Fin K ↦ Icc a b

/-- Definitional expansion of `ProbabilityTheory.closedBox`. -/
theorem closedBox_def (K : ℕ) (a b : ℝ) :
    closedBox K a b = Set.univ.pi fun _ : Fin K ↦ Icc a b := (rfl)

/-- `closedBox K a b` is compact. -/
theorem isCompact_closedBox (K : ℕ) (a b : ℝ) : IsCompact (closedBox K a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `closedBox K a b` is measurable. -/
theorem measurableSet_closedBox (K : ℕ) (a b : ℝ) : MeasurableSet (closedBox K a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Coordinatewise `max` and `min` preserve `closedBox K a b`. -/
theorem sup_mem_closedBox {K : ℕ} {a b : ℝ} {x y : Fin K → ℝ}
    (hx : x ∈ closedBox K a b) (hy : y ∈ closedBox K a b) :
    x ⊔ y ∈ closedBox K a b := fun i _ ↦
  ⟨le_trans (hx i trivial).1 (le_max_left _ _), max_le (hx i trivial).2 (hy i trivial).2⟩

/-- Coordinatewise `min` preserves `closedBox K a b`. -/
theorem inf_mem_closedBox {K : ℕ} {a b : ℝ} {x y : Fin K → ℝ}
    (hx : x ∈ closedBox K a b) (hy : y ∈ closedBox K a b) :
    x ⊓ y ∈ closedBox K a b := fun i _ ↦
  ⟨le_min (hx i trivial).1 (hy i trivial).1, le_trans (min_le_left _ _) (hx i trivial).2⟩

private lemma continuous_fin_cons (K : ℕ) :
    Continuous (fun p : ℝ × (Fin K → ℝ) ↦
      (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 : Fin (K + 1) → ℝ)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

private lemma setIntegral_closedBox_succ {K : ℕ} {a b : ℝ} {f : (Fin (K + 1) → ℝ) → ℝ}
    (hf : ContinuousOn f (closedBox (K + 1) a b)) :
    ∫ x in closedBox (K + 1) a b, f x =
      ∫ y in closedBox K a b, ∫ t in Icc a b, f (Fin.cons t y) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ (volume : Measure ℝ)) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0
  have he_inv (p : ℝ × (Fin K → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  have hpre : e ⁻¹' (Icc a b ×ˢ closedBox K a b) = closedBox (K + 1) a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, closedBox_def, Set.mem_pi, Set.mem_univ,
      forall_true_left, e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨h0, htail⟩ i
      exact Fin.cases h0 htail i
    · intro hx; exact ⟨hx 0, fun j ↦ hx j.succ⟩
  have hpre_img : e.symm '' (Icc a b ×ˢ closedBox K a b) = closedBox (K + 1) a b := by
    rw [← hpre]; ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
  have hmp_symm : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin K → ℝ)))
      (volume : Measure (Fin (K + 1) → ℝ)) := hmp.symm e
  have h1 : ∫ x in closedBox (K + 1) a b, f x =
      ∫ p in Icc a b ×ˢ closedBox K a b, f (Fin.cons p.1 p.2)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin K → ℝ))) := by
    rw [← hpre_img, hmp_symm.setIntegral_image_emb e.symm.measurableEmbedding f
      (Icc a b ×ˢ closedBox K a b)]
    refine setIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_closedBox K a b))
      fun p _ ↦ by rw [he_inv]
  have hcont_prod : ContinuousOn (fun p : ℝ × (Fin K → ℝ) ↦ f (Fin.cons p.1 p.2))
      (Icc a b ×ˢ closedBox K a b) := by
    refine hf.comp (continuous_fin_cons K).continuousOn fun p hp i _ ↦ ?_
    exact Fin.cases hp.1 (fun j ↦ hp.2 j trivial) i
  have hint : IntegrableOn (fun p : ℝ × (Fin K → ℝ) ↦ f (Fin.cons p.1 p.2))
      (Icc a b ×ˢ closedBox K a b)
      ((volume : Measure ℝ).prod (volume : Measure (Fin K → ℝ))) :=
    hcont_prod.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBox K a b))
  have hint' : Integrable (fun p : ℝ × (Fin K → ℝ) ↦ f (Fin.cons p.1 p.2))
      (((volume : Measure ℝ).restrict (Icc a b)).prod
        ((volume : Measure (Fin K → ℝ)).restrict (closedBox K a b))) := by
    rwa [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [h1, ← Measure.prod_restrict]
  exact integral_prod_symm (fun p : ℝ × (Fin K → ℝ) ↦ f (Fin.cons p.1 p.2)) hint'

private lemma continuousOn_marginal_Icc {K : ℕ} {a b : ℝ} {f : (Fin (K + 1) → ℝ) → ℝ}
    (hf : ContinuousOn f (closedBox (K + 1) a b)) :
    ContinuousOn (fun y : Fin K → ℝ ↦ ∫ t in Icc a b, f (Fin.cons t y))
      (closedBox K a b) := by
  by_cases hab : a ≤ b
  · have hcont_prod : ContinuousOn (fun p : ℝ × (Fin K → ℝ) ↦ f (Fin.cons p.1 p.2))
        (Icc a b ×ˢ closedBox K a b) :=
      hf.comp (continuous_fin_cons K).continuousOn fun p hp i _ ↦
        Fin.cases hp.1 (fun j ↦ hp.2 j trivial) i
    have huc : UniformContinuousOn (fun p : ℝ × (Fin K → ℝ) ↦ f (Fin.cons p.1 p.2))
        (Icc a b ×ˢ closedBox K a b) :=
      (isCompact_Icc.prod (isCompact_closedBox K a b)).uniformContinuousOn_of_continuous hcont_prod
    have hslice (y : Fin K → ℝ) (hy : y ∈ closedBox K a b) :
        IntegrableOn (fun t ↦ f (Fin.cons t y)) (Icc a b) := by
      have hc : ContinuousOn (fun t : ℝ ↦ f (Fin.cons t y)) (Icc a b) :=
        hcont_prod.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, hy⟩
      exact hc.integrableOn_compact isCompact_Icc
    rw [Metric.continuousOn_iff]
    intro y₀ hy₀ ε hε
    have hden_pos : 0 < (b - a) + 1 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε / ((b - a) + 1))
      (div_pos hε hden_pos)
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, ← integral_sub (hslice y hy) (hslice y₀ hy₀)]
    have hpt : ∀ t ∈ Icc a b,
        ‖f (Fin.cons t y) - f (Fin.cons t y₀)‖ ≤ ε / ((b - a) + 1) := fun t ht ↦ by
      have hd : dist (t, y) (t, y₀) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist
      have := hδ (t, y) ⟨ht, hy⟩ (t, y₀) ⟨ht, hy₀⟩ hd
      rw [Real.dist_eq] at this
      exact le_of_lt this
    have habs : |∫ t in Icc a b, (f (Fin.cons t y) - f (Fin.cons t y₀))| ≤
        (ε / ((b - a) + 1)) * (b - a) := by
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
        (hs := measure_Icc_lt_top) hpt
      rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h1
      linarith
    have hlt : (ε / ((b - a) + 1)) * (b - a) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith
    exact lt_of_le_of_lt habs hlt
  · have hemp : Icc a b = ∅ := Set.Icc_eq_empty hab
    have hconst : (fun y : Fin K → ℝ ↦ ∫ t in Icc a b, f (Fin.cons t y)) = fun _ ↦ 0 := by
      funext y; simp [hemp]
    rw [hconst]
    exact continuousOn_const

/-- **Continuous multi-dimensional Ahlswede--Daykin four-function theorem** on `closedBox K a b`:
if continuous nonnegative `f₁, f₂, f₃, f₄` satisfy
`f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)` on `[a, b]^K`, then
`(∫ f₁) * (∫ f₂) ≤ (∫ f₃) * (∫ f₄)`. -/
theorem four_func_closedBox : ∀ (K : ℕ) {a b : ℝ}, a ≤ b →
    ∀ {f₁ f₂ f₃ f₄ : (Fin K → ℝ) → ℝ},
    ContinuousOn f₁ (closedBox K a b) → ContinuousOn f₂ (closedBox K a b) →
    ContinuousOn f₃ (closedBox K a b) → ContinuousOn f₄ (closedBox K a b) →
    (∀ x ∈ closedBox K a b, 0 ≤ f₁ x) → (∀ x ∈ closedBox K a b, 0 ≤ f₂ x) →
    (∀ x ∈ closedBox K a b, 0 ≤ f₃ x) → (∀ x ∈ closedBox K a b, 0 ≤ f₄ x) →
    (∀ x ∈ closedBox K a b, ∀ y ∈ closedBox K a b,
      f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) →
    (∫ x in closedBox K a b, f₁ x) * (∫ x in closedBox K a b, f₂ x) ≤
      (∫ x in closedBox K a b, f₃ x) * (∫ x in closedBox K a b, f₄ x)
  | 0, a, b, _, f₁, f₂, f₃, f₄, _, _, _, _, _, _, _, _, hle => by
      have hbox : closedBox 0 a b = Set.univ := by
        ext x; simp [closedBox_def]
      have hx0 : (0 : Fin 0 → ℝ) ∈ closedBox 0 a b := by rw [hbox]; trivial
      have hcon (g : (Fin 0 → ℝ) → ℝ) : ∫ x in closedBox 0 a b, g x = g 0 := by
        rw [hbox, Measure.restrict_univ]
        have hconst : g = fun _ ↦ g 0 := funext fun x ↦ congr_arg g (Subsingleton.elim x 0)
        rw [hconst, integral_const, Measure.real_def]
        have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
          have : (volume : Measure (Fin 0 → ℝ)) =
              Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) := rfl
          rw [this, Measure.pi_univ]
          simp
        rw [hvol, ENNReal.toReal_one, one_smul]
      rw [hcon f₁, hcon f₂, hcon f₃, hcon f₄]
      have := hle 0 hx0 0 hx0
      simpa [sup_idem, inf_idem] using this
  | K + 1, a, b, hab, f₁, f₂, f₃, f₄, hc₁, hc₂, hc₃, hc₄, h1, h2, h3, h4, hle => by
      rw [setIntegral_closedBox_succ hc₁, setIntegral_closedBox_succ hc₂,
        setIntegral_closedBox_succ hc₃, setIntegral_closedBox_succ hc₄]
      refine four_func_closedBox K hab
        (continuousOn_marginal_Icc hc₁) (continuousOn_marginal_Icc hc₂)
        (continuousOn_marginal_Icc hc₃) (continuousOn_marginal_Icc hc₄)
        (fun y hy ↦ setIntegral_nonneg measurableSet_Icc fun t ht ↦ h1 _ (fun i _ ↦
          Fin.cases ht (fun j ↦ hy j trivial) i))
        (fun y hy ↦ setIntegral_nonneg measurableSet_Icc fun t ht ↦ h2 _ (fun i _ ↦
          Fin.cases ht (fun j ↦ hy j trivial) i))
        (fun y hy ↦ setIntegral_nonneg measurableSet_Icc fun t ht ↦ h3 _ (fun i _ ↦
          Fin.cases ht (fun j ↦ hy j trivial) i))
        (fun y hy ↦ setIntegral_nonneg measurableSet_Icc fun t ht ↦ h4 _ (fun i _ ↦
          Fin.cases ht (fun j ↦ hy j trivial) i))
        fun x hx y hy ↦ ?_
      have hcons_slice (f : (Fin (K + 1) → ℝ) → ℝ)
          (hc : ContinuousOn f (closedBox (K + 1) a b))
          (z : Fin K → ℝ) (hz : z ∈ closedBox K a b) :
          ContinuousOn (fun t : ℝ ↦ f (Fin.cons t z)) (Icc a b) := by
        have hm : Continuous
            (fun t : ℝ ↦ (Fin.cons (α := fun _ ↦ ℝ) t z : Fin (K + 1) → ℝ)) :=
          (continuous_fin_cons K).comp (continuous_id.prodMk continuous_const)
        exact hc.comp hm.continuousOn fun t ht i _ ↦ Fin.cases ht (fun j ↦ hz j trivial) i
      refine four_func_Icc hab
        (hcons_slice f₁ hc₁ x hx) (hcons_slice f₂ hc₂ y hy)
        (hcons_slice f₃ hc₃ (x ⊔ y) (sup_mem_closedBox hx hy))
        (hcons_slice f₄ hc₄ (x ⊓ y) (inf_mem_closedBox hx hy))
        (fun t ht ↦ h1 _ (fun i _ ↦ Fin.cases ht (fun j ↦ hx j trivial) i))
        (fun t ht ↦ h2 _ (fun i _ ↦ Fin.cases ht (fun j ↦ hy j trivial) i))
        (fun t ht ↦ h3 _ (fun i _ ↦
          Fin.cases ht (fun j ↦ sup_mem_closedBox hx hy j trivial) i))
        (fun t ht ↦ h4 _ (fun i _ ↦
          Fin.cases ht (fun j ↦ inf_mem_closedBox hx hy j trivial) i))
        fun s hs t ht ↦ ?_
      have hsup : (Fin.cons (α := fun _ ↦ ℝ) s x : Fin (K + 1) → ℝ) ⊔
          (Fin.cons (α := fun _ ↦ ℝ) t y : Fin (K + 1) → ℝ) =
          Fin.cons (α := fun _ ↦ ℝ) (max s t) (x ⊔ y) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      have hinf : (Fin.cons (α := fun _ ↦ ℝ) s x : Fin (K + 1) → ℝ) ⊓
          (Fin.cons (α := fun _ ↦ ℝ) t y : Fin (K + 1) → ℝ) =
          Fin.cons (α := fun _ ↦ ℝ) (min s t) (x ⊓ y) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [← hsup, ← hinf]
      exact hle (Fin.cons s x) (fun i _ ↦ Fin.cases hs (fun j ↦ hx j trivial) i)
        (Fin.cons t y) (fun i _ ↦ Fin.cases ht (fun j ↦ hy j trivial) i)

/-! ### 3. FKG inequality, bilinear covariance sandwich, and Holley monotonicity -/

private lemma continuousOn_clamp_mul_of_zero_outside {K : ℕ} {a b : ℝ}
    {Ω : Set (Fin K → ℝ)} (hΩ_open : IsOpen Ω) {p g : (Fin K → ℝ) → ℝ}
    (hp_cont : ContinuousOn p (closedBox K a b))
    (hp_zero : ∀ x ∈ closedBox K a b, x ∉ Ω → p x = 0)
    (hg_cont : ContinuousOn g Ω) (M : ℝ) (hM : 0 ≤ M) :
    ContinuousOn (fun x ↦ (max (-M) (min M (g x)) + M) * p x) (closedBox K a b) := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · have h1 : ContinuousAt (fun z ↦ max (-M) (min M (g z)) + M) x := by
      have hg_at : ContinuousAt g x := hg_cont.continuousAt (hΩ_open.mem_nhds hxΩ)
      exact ((continuous_const.max (continuous_const.min continuous_id)).add continuous_const
        |>.continuousAt).comp hg_at
    exact h1.continuousWithinAt.mul (hp_cont x hx)
  · have hpx : p x = 0 := hp_zero x hx hxΩ
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hp_at := Metric.continuousWithinAt_iff.mp (hp_cont x hx)
    have hden : 0 < 2 * M + 1 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := hp_at (ε / (2 * M + 1)) (div_pos hε hden)
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, hpx, mul_zero, sub_zero]
    have hpy : |p y| < ε / (2 * M + 1) := by
      have := hδ hy hdist
      rwa [Real.dist_eq, hpx, sub_zero] at this
    have hclamp_bd : |max (-M) (min M (g y)) + M| ≤ 2 * M := by
      have hlo : 0 ≤ max (-M) (min M (g y)) + M := by
        linarith [le_max_left (-M) (min M (g y))]
      have hhi : max (-M) (min M (g y)) + M ≤ 2 * M := by
        have : max (-M) (min M (g y)) ≤ M := max_le (by linarith) (min_le_left _ _)
        linarith
      rw [abs_of_nonneg hlo]; exact hhi
    calc |(max (-M) (min M (g y)) + M) * p y|
        = |max (-M) (min M (g y)) + M| * |p y| := abs_mul _ _
      _ ≤ (2 * M) * |p y| := mul_le_mul_of_nonneg_right hclamp_bd (abs_nonneg _)
      _ ≤ (2 * M) * (ε / (2 * M + 1)) := by
          exact mul_le_mul_of_nonneg_left hpy.le (by linarith)
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith

/-- **FKG inequality for continuous log-supermodular densities** on an open sublattice
`Ω ⊆ closedBox K a b`, allowing `g` to be unbounded `L¹` (truncated via `clamp` + DCT). -/
theorem cov_nonneg_of_logSupermodular {K : ℕ} {a b : ℝ} (hab : a ≤ b)
    {Ω : Set (Fin K → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_lat : ∀ x ∈ Ω, ∀ y ∈ Ω, x ⊔ y ∈ Ω ∧ x ⊓ y ∈ Ω)
    {p : (Fin K → ℝ) → ℝ} (hp_cont : ContinuousOn p (closedBox K a b))
    (hp_nn : ∀ x ∈ closedBox K a b, 0 ≤ p x)
    (hp_zero : ∀ x ∈ closedBox K a b, x ∉ Ω → p x = 0)
    (hp_sm : ∀ x ∈ Ω, ∀ y ∈ Ω, p x * p y ≤ p (x ⊔ y) * p (x ⊓ y))
    {f g : (Fin K → ℝ) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hg_cont : ContinuousOn g Ω)
    (hf_mono : MonotoneOn f Ω) (hg_mono : MonotoneOn g Ω)
    {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bd : ∀ x ∈ Ω, |f x| ≤ Mf)
    (hg_int : IntegrableOn (fun x ↦ g x * p x) (closedBox K a b)) :
    (∫ x in closedBox K a b, f x * p x) * (∫ x in closedBox K a b, g x * p x) ≤
      (∫ x in closedBox K a b, f x * g x * p x) * (∫ x in closedBox K a b, p x) := by
  have hp_int : IntegrableOn p (closedBox K a b) :=
    hp_cont.integrableOn_compact (isCompact_closedBox K a b)
  let clamp : ℝ → ℝ → ℝ := fun M r ↦ max (-M) (min M r)
  have hclamp_mono : ∀ M : ℝ, Monotone (clamp M) := fun M r₁ r₂ hr ↦
    max_le_max_left (-M) (min_le_min_left M hr)
  have hfp_eq (x : Fin K → ℝ) (hx : x ∈ closedBox K a b) :
      (clamp Mf (f x) + Mf) * p x = (f x + Mf) * p x := by
    by_cases hxΩ : x ∈ Ω
    · have hbd := abs_le.mp (hf_bd x hxΩ)
      dsimp only [clamp]
      rw [min_eq_right hbd.2, max_eq_right hbd.1]
    · simp [hp_zero x hx hxΩ]
  have hstep (M : ℝ) (hM : 0 ≤ M) :
      (∫ x in closedBox K a b, f x * p x) *
        (∫ x in closedBox K a b, clamp M (g x) * p x) ≤
      (∫ x in closedBox K a b, f x * clamp M (g x) * p x) *
        (∫ x in closedBox K a b, p x) ∧
      IntegrableOn (fun x ↦ f x * clamp M (g x) * p x) (closedBox K a b) := by
    let f₁ : (Fin K → ℝ) → ℝ := fun x ↦ (clamp Mf (f x) + Mf) * p x
    let f₂ : (Fin K → ℝ) → ℝ := fun x ↦ (clamp M (g x) + M) * p x
    let f₃ : (Fin K → ℝ) → ℝ := fun x ↦
      (clamp Mf (f x) + Mf) * (clamp M (g x) + M) * p x
    have hc₁ : ContinuousOn f₁ (closedBox K a b) :=
      continuousOn_clamp_mul_of_zero_outside hΩ_open hp_cont hp_zero hf_cont Mf hMf
    have hc₂ : ContinuousOn f₂ (closedBox K a b) :=
      continuousOn_clamp_mul_of_zero_outside hΩ_open hp_cont hp_zero hg_cont M hM
    have hc₃ : ContinuousOn f₃ (closedBox K a b) := by
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · have hcf : ContinuousAt (fun z ↦ clamp Mf (f z) + Mf) x :=
          ((continuous_const.max (continuous_const.min continuous_id)).add continuous_const
            |>.continuousAt).comp (hf_cont.continuousAt (hΩ_open.mem_nhds hxΩ))
        have hmul := hcf.continuousWithinAt.mul (hc₂ x hx)
        refine hmul.congr (fun y _ ↦ ?_) (by dsimp [f₃, f₂]; ring)
        dsimp [f₃, f₂]; ring
      · have hpx : p x = 0 := hp_zero x hx hxΩ
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hp_at := Metric.continuousWithinAt_iff.mp (hp_cont x hx)
        have hden : 0 < 4 * Mf * M + 1 := by positivity
        obtain ⟨δ, hδ_pos, hδ⟩ := hp_at (ε / (4 * Mf * M + 1)) (div_pos hε hden)
        refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
        rw [Real.dist_eq]
        dsimp only [f₃]
        rw [hpx, mul_zero, sub_zero]
        have hpy : |p y| < ε / (4 * Mf * M + 1) := by
          have := hδ hy hdist
          rwa [Real.dist_eq, hpx, sub_zero] at this
        have hcf_bd : 0 ≤ clamp Mf (f y) + Mf ∧ clamp Mf (f y) + Mf ≤ 2 * Mf :=
          ⟨by linarith [le_max_left (-Mf) (min Mf (f y))],
           by linarith [max_le (by linarith : -Mf ≤ Mf) (min_le_left Mf (f y))]⟩
        have hcg_bd : 0 ≤ clamp M (g y) + M ∧ clamp M (g y) + M ≤ 2 * M :=
          ⟨by linarith [le_max_left (-M) (min M (g y))],
           by linarith [max_le (by linarith : -M ≤ M) (min_le_left M (g y))]⟩
        have hprod_bd : |clamp Mf (f y) + Mf| * |clamp M (g y) + M| ≤ 4 * Mf * M := by
          rw [abs_of_nonneg hcf_bd.1, abs_of_nonneg hcg_bd.1]
          nlinarith [hcf_bd.2, hcg_bd.2, hMf, hM]
        calc |(clamp Mf (f y) + Mf) * (clamp M (g y) + M) * p y|
            = |clamp Mf (f y) + Mf| * |clamp M (g y) + M| * |p y| := by
              rw [abs_mul, abs_mul]
          _ ≤ (4 * Mf * M) * |p y| := mul_le_mul_of_nonneg_right hprod_bd (abs_nonneg _)
          _ ≤ (4 * Mf * M) * (ε / (4 * Mf * M + 1)) :=
              mul_le_mul_of_nonneg_left hpy.le (by positivity)
          _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
    have hnn1 : ∀ x ∈ closedBox K a b, 0 ≤ f₁ x := fun x hx ↦
      mul_nonneg (by linarith [le_max_left (-Mf) (min Mf (f x))]) (hp_nn x hx)
    have hnn2 : ∀ x ∈ closedBox K a b, 0 ≤ f₂ x := fun x hx ↦
      mul_nonneg (by linarith [le_max_left (-M) (min M (g x))]) (hp_nn x hx)
    have hnn3 : ∀ x ∈ closedBox K a b, 0 ≤ f₃ x := fun x hx ↦
      mul_nonneg (mul_nonneg (by linarith [le_max_left (-Mf) (min Mf (f x))])
        (by linarith [le_max_left (-M) (min M (g x))])) (hp_nn x hx)
    have hfour := four_func_closedBox K hab hc₁ hc₂ hc₃ hp_cont hnn1 hnn2 hnn3 hp_nn
      fun x hx y hy ↦ by
      by_cases hxΩ : x ∈ Ω
      · by_cases hyΩ : y ∈ Ω
        · obtain ⟨hsup, hinf⟩ := hΩ_lat x hxΩ y hyΩ
          have hfx : clamp Mf (f x) + Mf ≤ clamp Mf (f (x ⊔ y)) + Mf := by
            linarith [hclamp_mono Mf (hf_mono hxΩ hsup le_sup_left)]
          have hgy : clamp M (g y) + M ≤ clamp M (g (x ⊔ y)) + M := by
            linarith [hclamp_mono M (hg_mono hyΩ hsup le_sup_right)]
          have hcf_nn : 0 ≤ clamp Mf (f x) + Mf := by
            linarith [le_max_left (-Mf) (min Mf (f x))]
          have hcg_nn : 0 ≤ clamp M (g y) + M := by
            linarith [le_max_left (-M) (min M (g y))]
          have hprod1 : (clamp Mf (f x) + Mf) * (clamp M (g y) + M) ≤
              (clamp Mf (f (x ⊔ y)) + Mf) * (clamp M (g (x ⊔ y)) + M) :=
            mul_le_mul hfx hgy hcg_nn (le_trans hcf_nn hfx)
          dsimp only [f₁, f₂, f₃]
          calc (clamp Mf (f x) + Mf) * p x * ((clamp M (g y) + M) * p y)
              = ((clamp Mf (f x) + Mf) * (clamp M (g y) + M)) * (p x * p y) := by ring
            _ ≤ ((clamp Mf (f (x ⊔ y)) + Mf) * (clamp M (g (x ⊔ y)) + M)) *
                  (p (x ⊔ y) * p (x ⊓ y)) :=
                mul_le_mul hprod1 (hp_sm x hxΩ y hyΩ)
                  (mul_nonneg (hp_nn x hx) (hp_nn y hy))
                  (mul_nonneg (le_trans hcf_nn hfx) (le_trans hcg_nn hgy))
            _ = (clamp Mf (f (x ⊔ y)) + Mf) * (clamp M (g (x ⊔ y)) + M) * p (x ⊔ y) *
                  p (x ⊓ y) := by ring
        · have hpy : p y = 0 := hp_zero y hy hyΩ
          dsimp only [f₂]; rw [hpy, mul_zero, mul_zero]
          exact mul_nonneg (hnn3 _ (sup_mem_closedBox hx hy)) (hp_nn _ (inf_mem_closedBox hx hy))
      · have hpx : p x = 0 := hp_zero x hx hxΩ
        dsimp only [f₁]; rw [hpx, mul_zero, zero_mul]
        exact mul_nonneg (hnn3 _ (sup_mem_closedBox hx hy)) (hp_nn _ (inf_mem_closedBox hx hy))
    have hi1 : IntegrableOn f₁ (closedBox K a b) :=
      hc₁.integrableOn_compact (isCompact_closedBox K a b)
    have hi2 : IntegrableOn f₂ (closedBox K a b) :=
      hc₂.integrableOn_compact (isCompact_closedBox K a b)
    have hi3 : IntegrableOn f₃ (closedBox K a b) :=
      hc₃.integrableOn_compact (isCompact_closedBox K a b)
    have hf_int : IntegrableOn (fun x ↦ f x * p x) (closedBox K a b) := by
      have heq : EqOn (fun x ↦ f x * p x) (fun x ↦ f₁ x - Mf * p x) (closedBox K a b) :=
        fun x hx ↦ by
          have := hfp_eq x hx
          dsimp only [f₁]; linarith
      exact (hi1.sub (hp_int.const_mul Mf)).congr_fun heq.symm (measurableSet_closedBox K a b)
    have hcg_int : IntegrableOn (fun x ↦ clamp M (g x) * p x) (closedBox K a b) := by
      have heq : EqOn (fun x ↦ clamp M (g x) * p x) (fun x ↦ f₂ x - M * p x)
          (closedBox K a b) := fun x _ ↦ by dsimp only [f₂]; ring
      exact (hi2.sub (hp_int.const_mul M)).congr_fun heq.symm (measurableSet_closedBox K a b)
    have hfg_int : IntegrableOn (fun x ↦ f x * clamp M (g x) * p x) (closedBox K a b) := by
      have heq : EqOn (fun x ↦ f x * clamp M (g x) * p x)
          (fun x ↦ f₃ x - Mf * (clamp M (g x) * p x) - M * (f x * p x) - Mf * M * p x)
          (closedBox K a b) := fun x hx ↦ by
        by_cases hxΩ : x ∈ Ω
        · have hbd := abs_le.mp (hf_bd x hxΩ)
          have hfx : clamp Mf (f x) = f x := by
            dsimp only [clamp]; rw [min_eq_right hbd.2, max_eq_right hbd.1]
          dsimp only [f₃]; rw [hfx]; ring
        · simp [f₃, hp_zero x hx hxΩ]
      exact (((hi3.sub (hcg_int.const_mul Mf)).sub (hf_int.const_mul M)).sub
        (hp_int.const_mul (Mf * M))).congr_fun heq.symm (measurableSet_closedBox K a b)
    have hI1 : ∫ x in closedBox K a b, f₁ x =
        (∫ x in closedBox K a b, f x * p x) + Mf * (∫ x in closedBox K a b, p x) := by
      have heq : EqOn f₁ (fun x ↦ f x * p x + Mf * p x) (closedBox K a b) := fun x hx ↦ by
        dsimp only [f₁]; rw [hfp_eq x hx]; ring
      rw [setIntegral_congr_fun (measurableSet_closedBox K a b) heq,
        integral_add hf_int (hp_int.const_mul Mf), integral_const_mul]
    have hI2 : ∫ x in closedBox K a b, f₂ x =
        (∫ x in closedBox K a b, clamp M (g x) * p x) + M * (∫ x in closedBox K a b, p x) := by
      have heq : EqOn f₂ (fun x ↦ clamp M (g x) * p x + M * p x) (closedBox K a b) :=
        fun x _ ↦ by dsimp only [f₂]; ring
      rw [setIntegral_congr_fun (measurableSet_closedBox K a b) heq,
        integral_add hcg_int (hp_int.const_mul M), integral_const_mul]
    have hI3 : ∫ x in closedBox K a b, f₃ x =
        (∫ x in closedBox K a b, f x * clamp M (g x) * p x) +
          Mf * (∫ x in closedBox K a b, clamp M (g x) * p x) +
          M * (∫ x in closedBox K a b, f x * p x) +
          Mf * M * (∫ x in closedBox K a b, p x) := by
      let t1 : (Fin K → ℝ) → ℝ := fun x ↦ f x * clamp M (g x) * p x
      let t2 : (Fin K → ℝ) → ℝ := fun x ↦ Mf * (clamp M (g x) * p x)
      let t3 : (Fin K → ℝ) → ℝ := fun x ↦ M * (f x * p x)
      let t4 : (Fin K → ℝ) → ℝ := fun x ↦ (Mf * M) * p x
      have heq : EqOn f₃ (fun x ↦ ((t1 x + t2 x) + t3 x) + t4 x) (closedBox K a b) :=
        fun x hx ↦ by
          by_cases hxΩ : x ∈ Ω
          · have hbd := abs_le.mp (hf_bd x hxΩ)
            have hfx : clamp Mf (f x) = f x := by
              dsimp only [clamp]; rw [min_eq_right hbd.2, max_eq_right hbd.1]
            dsimp only [f₃, t1, t2, t3, t4]; rw [hfx]; ring
          · simp [f₃, t1, t2, t3, t4, hp_zero x hx hxΩ]
      have ht1 : IntegrableOn t1 (closedBox K a b) := hfg_int
      have ht2 : IntegrableOn t2 (closedBox K a b) := hcg_int.const_mul Mf
      have ht3 : IntegrableOn t3 (closedBox K a b) := hf_int.const_mul M
      have ht4 : IntegrableOn t4 (closedBox K a b) := hp_int.const_mul (Mf * M)
      have h12 : IntegrableOn (fun x ↦ t1 x + t2 x) (closedBox K a b) := ht1.add ht2
      have h123 : IntegrableOn (fun x ↦ (t1 x + t2 x) + t3 x) (closedBox K a b) := h12.add ht3
      rw [setIntegral_congr_fun (measurableSet_closedBox K a b) heq,
        integral_add h123 ht4, integral_add h12 ht3, integral_add ht1 ht2]
      dsimp only [t1, t2, t3, t4]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hI1, hI2, hI3] at hfour
    exact ⟨by linarith, hfg_int⟩
  have hclamp_abs (n : ℕ) (r : ℝ) : |clamp (n : ℝ) r| ≤ |r| := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [clamp]
    rw [abs_le]
    constructor
    · exact le_max_iff.mpr (by
        rcases le_total (-|r|) (-(n : ℝ)) with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (le_min (by linarith [abs_nonneg r]) (neg_abs_le r)))
    · exact max_le (by linarith [abs_nonneg r])
        (le_trans (min_le_right _ _) (le_abs_self r))
  have htend_g : Tendsto (fun n : ℕ ↦ ∫ x in closedBox K a b, clamp (n : ℝ) (g x) * p x)
      atTop (nhds (∫ x in closedBox K a b, g x * p x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |g x * p x|) ?_ hg_int.norm ?_ ?_
    · intro n
      have hc := continuousOn_clamp_mul_of_zero_outside hΩ_open hp_cont hp_zero hg_cont
        (n : ℝ) (Nat.cast_nonneg n)
      have heq : EqOn (fun x ↦ clamp (n : ℝ) (g x) * p x)
          (fun x ↦ (clamp (n : ℝ) (g x) + (n : ℝ)) * p x - (n : ℝ) * p x)
          (closedBox K a b) :=
        fun x _ ↦ by ring
      exact ((hc.integrableOn_compact (isCompact_closedBox K a b)).sub
        (hp_int.const_mul (n : ℝ))).congr_fun heq.symm (measurableSet_closedBox K a b)
        |>.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn x hx)]
      exact mul_le_mul_of_nonneg_right (hclamp_abs n (g x)) (hp_nn x hx)
    · filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x _
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |g x|) fun n hn ↦ ?_
      have hge : |g x| ≤ (n : ℝ) := (Nat.le_ceil |g x|).trans (by exact_mod_cast hn)
      have hbd := abs_le.mp hge
      dsimp only [clamp]
      rw [min_eq_right hbd.2, max_eq_right hbd.1]
  have htend_fg : Tendsto
      (fun n : ℕ ↦ ∫ x in closedBox K a b, f x * clamp (n : ℝ) (g x) * p x)
      atTop (nhds (∫ x in closedBox K a b, f x * g x * p x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Mf * |g x * p x|) ?_
      (hg_int.norm.const_mul Mf) ?_ ?_
    · intro n
      exact (hstep (n : ℝ) (Nat.cast_nonneg n)).2.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hp_nn x hx)]
        calc |f x| * |clamp (n : ℝ) (g x)| * p x
            ≤ Mf * |g x| * p x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hf_bd x hxΩ) (hclamp_abs n (g x)) (abs_nonneg _) hMf) (hp_nn x hx)
          _ = Mf * (|g x| * p x) := by ring
      · rw [hp_zero x hx hxΩ, mul_zero, mul_zero, norm_zero, abs_zero, mul_zero]
    · filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x _
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |g x|) fun n hn ↦ ?_
      have hge : |g x| ≤ (n : ℝ) := (Nat.le_ceil |g x|).trans (by exact_mod_cast hn)
      have hbd := abs_le.mp hge
      dsimp only [clamp]
      rw [min_eq_right hbd.2, max_eq_right hbd.1]
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul htend_g)
    (htend_fg.mul tendsto_const_nhds)
    (Eventually.of_forall fun n ↦ (hstep (n : ℝ) (Nat.cast_nonneg n)).1)

/-- **Bilinear FKG Covariance Sandwich**: if `M ± F` are bounded continuous nondecreasing on `Ω`
and `W ± H` are continuous nondecreasing `L¹(p)` on `Ω`, then `|Cov_p(F, H)| ≤ Cov_p(M, W)`
(stated in unnormalized form `(∫ F*H*p)*(∫ p) - (∫ F*p)*(∫ H*p)`). -/
theorem abs_cov_le_cov_of_monotone_sandwich {K : ℕ} {a b : ℝ} (hab : a ≤ b)
    {Ω : Set (Fin K → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_lat : ∀ x ∈ Ω, ∀ y ∈ Ω, x ⊔ y ∈ Ω ∧ x ⊓ y ∈ Ω)
    {p : (Fin K → ℝ) → ℝ} (hp_cont : ContinuousOn p (closedBox K a b))
    (hp_nn : ∀ x ∈ closedBox K a b, 0 ≤ p x)
    (hp_zero : ∀ x ∈ closedBox K a b, x ∉ Ω → p x = 0)
    (hp_sm : ∀ x ∈ Ω, ∀ y ∈ Ω, p x * p y ≤ p (x ⊔ y) * p (x ⊓ y))
    {F M H W : (Fin K → ℝ) → ℝ}
    (hF_cont : ContinuousOn F Ω) (hM_cont : ContinuousOn M Ω)
    (hH_cont : ContinuousOn H Ω) (hW_cont : ContinuousOn W Ω)
    (hMpF_mono : MonotoneOn (fun x ↦ M x + F x) Ω)
    (hMmF_mono : MonotoneOn (fun x ↦ M x - F x) Ω)
    (hWpH_mono : MonotoneOn (fun x ↦ W x + H x) Ω)
    (hWmH_mono : MonotoneOn (fun x ↦ W x - H x) Ω)
    {CF CM : ℝ} (hCF : 0 ≤ CF) (hCM : 0 ≤ CM)
    (hF_bd : ∀ x ∈ Ω, |F x| ≤ CF) (hM_bd : ∀ x ∈ Ω, |M x| ≤ CM)
    (hH_int : IntegrableOn (fun x ↦ H x * p x) (closedBox K a b))
    (hW_int : IntegrableOn (fun x ↦ W x * p x) (closedBox K a b)) :
    |(∫ x in closedBox K a b, F x * H x * p x) * (∫ x in closedBox K a b, p x) -
      (∫ x in closedBox K a b, F x * p x) * (∫ x in closedBox K a b, H x * p x)| ≤
      (∫ x in closedBox K a b, M x * W x * p x) * (∫ x in closedBox K a b, p x) -
        (∫ x in closedBox K a b, M x * p x) * (∫ x in closedBox K a b, W x * p x) := by
  have hp_int : IntegrableOn p (closedBox K a b) :=
    hp_cont.integrableOn_compact (isCompact_closedBox K a b)
  have hint_of_bd {f : (Fin K → ℝ) → ℝ} (hf_c : ContinuousOn f Ω) {C : ℝ} (hC : 0 ≤ C)
      (hbd : ∀ x ∈ Ω, |f x| ≤ C) :
      IntegrableOn (fun x ↦ f x * p x) (closedBox K a b) := by
    have hc := continuousOn_clamp_mul_of_zero_outside hΩ_open hp_cont hp_zero hf_c C hC
    have heq : EqOn (fun x ↦ f x * p x)
        (fun x ↦ (max (-C) (min C (f x)) + C) * p x - C * p x) (closedBox K a b) :=
      fun x hx ↦ by
        by_cases hxΩ : x ∈ Ω
        · have hb := abs_le.mp (hbd x hxΩ)
          dsimp only; rw [min_eq_right hb.2, max_eq_right hb.1]; ring
        · simp [hp_zero x hx hxΩ]
    exact ((hc.integrableOn_compact (isCompact_closedBox K a b)).sub
      (hp_int.const_mul C)).congr_fun heq.symm (measurableSet_closedBox K a b)
  have hF_int : IntegrableOn (fun x ↦ F x * p x) (closedBox K a b) := hint_of_bd hF_cont hCF hF_bd
  have hM_int : IntegrableOn (fun x ↦ M x * p x) (closedBox K a b) := hint_of_bd hM_cont hCM hM_bd
  have hprod_int {f g : (Fin K → ℝ) → ℝ} (hf_c : ContinuousOn f Ω) {C : ℝ} (hC : 0 ≤ C)
      (hbd : ∀ x ∈ Ω, |f x| ≤ C)
      (hg_i : IntegrableOn (fun x ↦ g x * p x) (closedBox K a b)) :
      IntegrableOn (fun x ↦ f x * g x * p x) (closedBox K a b) := by
    refine Integrable.mono' (hg_i.norm.const_mul C) ?_ ?_
    · have hfm : AEStronglyMeasurable (Ω.indicator f) (volume.restrict (closedBox K a b)) :=
        (aestronglyMeasurable_indicator_iff hΩ_open.measurableSet).mpr
          (hf_c.aestronglyMeasurable hΩ_open.measurableSet)
      exact (hg_i.aestronglyMeasurable.mul hfm).congr (by
        filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x hx
        by_cases hxΩ : x ∈ Ω
        · simp [Set.indicator_of_mem hxΩ]; ring
        · simp [hp_zero x hx hxΩ])
    · filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn x hx),
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn x hx)]
        calc |f x| * |g x| * p x
            = |f x| * (|g x| * p x) := by ring
          _ ≤ C * (|g x| * p x) :=
              mul_le_mul_of_nonneg_right (hbd x hxΩ) (mul_nonneg (abs_nonneg _) (hp_nn x hx))
      · simp [hp_zero x hx hxΩ]
  have hFW_int := hprod_int hF_cont hCF hF_bd hW_int
  have hFH_int := hprod_int hF_cont hCF hF_bd hH_int
  have hMW_int := hprod_int hM_cont hCM hM_bd hW_int
  have hMH_int := hprod_int hM_cont hCM hM_bd hH_int
  have hcov (sF sH : ℝ) (hsF : sF = 1 ∨ sF = -1) (hsH : sH = 1 ∨ sH = -1) :
      (∫ x in closedBox K a b, (M x + sF * F x) * p x) *
        (∫ x in closedBox K a b, (W x + sH * H x) * p x) ≤
      (∫ x in closedBox K a b, (M x + sF * F x) * (W x + sH * H x) * p x) *
        (∫ x in closedBox K a b, p x) := by
    refine cov_nonneg_of_logSupermodular hab hΩ_open hΩ_lat hp_cont hp_nn hp_zero hp_sm
      (hM_cont.add (continuousOn_const.mul hF_cont))
      (hW_cont.add (continuousOn_const.mul hH_cont)) ?_ ?_ (add_nonneg hCM hCF) ?_ ?_
    · rcases hsF with rfl | rfl
      · simpa only [one_mul] using hMpF_mono
      · simpa only [neg_one_mul, ← sub_eq_add_neg] using hMmF_mono
    · rcases hsH with rfl | rfl
      · simpa only [one_mul] using hWpH_mono
      · simpa only [neg_one_mul, ← sub_eq_add_neg] using hWmH_mono
    · intro x hx
      have hsF_abs : |sF| = 1 := by rcases hsF with rfl | rfl <;> norm_num
      calc |M x + sF * F x|
          ≤ |M x| + |sF * F x| := abs_add_le _ _
        _ = |M x| + |F x| := by rw [abs_mul, hsF_abs, one_mul]
        _ ≤ CM + CF := add_le_add (hM_bd x hx) (hF_bd x hx)
    · have heq : (fun x ↦ (W x + sH * H x) * p x) =
          fun x ↦ W x * p x + sH * (H x * p x) := funext fun x ↦ by ring
      rw [heq]
      exact hW_int.add (hH_int.const_mul sH)
  have hexpand (sF sH : ℝ) :
      (∫ x in closedBox K a b, (M x + sF * F x) * (W x + sH * H x) * p x) *
          (∫ x in closedBox K a b, p x) -
        (∫ x in closedBox K a b, (M x + sF * F x) * p x) *
          (∫ x in closedBox K a b, (W x + sH * H x) * p x) =
        ((∫ x in closedBox K a b, M x * W x * p x) * (∫ x in closedBox K a b, p x) -
          (∫ x in closedBox K a b, M x * p x) * (∫ x in closedBox K a b, W x * p x)) +
        sH * ((∫ x in closedBox K a b, M x * H x * p x) * (∫ x in closedBox K a b, p x) -
          (∫ x in closedBox K a b, M x * p x) * (∫ x in closedBox K a b, H x * p x)) +
        sF * ((∫ x in closedBox K a b, F x * W x * p x) * (∫ x in closedBox K a b, p x) -
          (∫ x in closedBox K a b, F x * p x) * (∫ x in closedBox K a b, W x * p x)) +
        (sF * sH) * ((∫ x in closedBox K a b, F x * H x * p x) * (∫ x in closedBox K a b, p x) -
          (∫ x in closedBox K a b, F x * p x) * (∫ x in closedBox K a b, H x * p x)) := by
    have h1 : ∫ x in closedBox K a b, (M x + sF * F x) * p x =
        (∫ x in closedBox K a b, M x * p x) + sF * (∫ x in closedBox K a b, F x * p x) := by
      have heq : (fun x ↦ (M x + sF * F x) * p x) = fun x ↦ M x * p x + sF * (F x * p x) :=
        funext fun x ↦ by ring
      rw [heq, integral_add hM_int (hF_int.const_mul sF), integral_const_mul]
    have h2 : ∫ x in closedBox K a b, (W x + sH * H x) * p x =
        (∫ x in closedBox K a b, W x * p x) + sH * (∫ x in closedBox K a b, H x * p x) := by
      have heq : (fun x ↦ (W x + sH * H x) * p x) = fun x ↦ W x * p x + sH * (H x * p x) :=
        funext fun x ↦ by ring
      rw [heq, integral_add hW_int (hH_int.const_mul sH), integral_const_mul]
    have h3 : ∫ x in closedBox K a b, (M x + sF * F x) * (W x + sH * H x) * p x =
        (∫ x in closedBox K a b, M x * W x * p x) +
          sH * (∫ x in closedBox K a b, M x * H x * p x) +
          sF * (∫ x in closedBox K a b, F x * W x * p x) +
          (sF * sH) * (∫ x in closedBox K a b, F x * H x * p x) := by
      let t1 : (Fin K → ℝ) → ℝ := fun x ↦ M x * W x * p x
      let t2 : (Fin K → ℝ) → ℝ := fun x ↦ sH * (M x * H x * p x)
      let t3 : (Fin K → ℝ) → ℝ := fun x ↦ sF * (F x * W x * p x)
      let t4 : (Fin K → ℝ) → ℝ := fun x ↦ (sF * sH) * (F x * H x * p x)
      have heq : (fun x ↦ (M x + sF * F x) * (W x + sH * H x) * p x) =
          fun x ↦ ((t1 x + t2 x) + t3 x) + t4 x := funext fun x ↦ by
        dsimp only [t1, t2, t3, t4]; ring
      have ht1 : IntegrableOn t1 (closedBox K a b) := hMW_int
      have ht2 : IntegrableOn t2 (closedBox K a b) := hMH_int.const_mul sH
      have ht3 : IntegrableOn t3 (closedBox K a b) := hFW_int.const_mul sF
      have ht4 : IntegrableOn t4 (closedBox K a b) := hFH_int.const_mul (sF * sH)
      have h12 : IntegrableOn (fun x ↦ t1 x + t2 x) (closedBox K a b) := ht1.add ht2
      have h123 : IntegrableOn (fun x ↦ (t1 x + t2 x) + t3 x) (closedBox K a b) := h12.add ht3
      rw [heq, integral_add h123 ht4, integral_add h12 ht3, integral_add ht1 ht2]
      dsimp only [t1, t2, t3, t4]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
    rw [h1, h2, h3]; ring
  have hpp : (0 : ℝ) ≤ _ := sub_nonneg.mpr (hcov 1 1 (Or.inl rfl) (Or.inl rfl))
  have hmm : (0 : ℝ) ≤ _ := sub_nonneg.mpr (hcov (-1) (-1) (Or.inr rfl) (Or.inr rfl))
  have hpm : (0 : ℝ) ≤ _ := sub_nonneg.mpr (hcov 1 (-1) (Or.inl rfl) (Or.inr rfl))
  have hmp : (0 : ℝ) ≤ _ := sub_nonneg.mpr (hcov (-1) 1 (Or.inr rfl) (Or.inl rfl))
  rw [hexpand 1 1] at hpp
  rw [hexpand (-1) (-1)] at hmm
  rw [hexpand 1 (-1)] at hpm
  rw [hexpand (-1) 1] at hmp
  rw [abs_le]
  constructor <;> linarith

/-- **Holley stochastic monotonicity** on `closedBox K a b`: if `p, q` are continuous nonnegative
densities on `[a, b]^K` satisfying the cross-inequality `p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)`,
then for every continuous nondecreasing function `f` on `[a, b]^K`,
`(∫ f * p) * (∫ q) ≤ (∫ f * q) * (∫ p)`. -/
theorem holley_integral_le {K : ℕ} {a b : ℝ} (hab : a ≤ b)
    {p q f : (Fin K → ℝ) → ℝ}
    (hp_cont : ContinuousOn p (closedBox K a b))
    (hq_cont : ContinuousOn q (closedBox K a b))
    (hp_nn : ∀ x ∈ closedBox K a b, 0 ≤ p x)
    (hq_nn : ∀ x ∈ closedBox K a b, 0 ≤ q x)
    (hholley : ∀ x ∈ closedBox K a b, ∀ y ∈ closedBox K a b,
      p x * q y ≤ q (x ⊔ y) * p (x ⊓ y))
    (hf_cont : ContinuousOn f (closedBox K a b))
    (hf_mono : MonotoneOn f (closedBox K a b)) :
    (∫ x in closedBox K a b, f x * p x) * (∫ x in closedBox K a b, q x) ≤
      (∫ x in closedBox K a b, f x * q x) * (∫ x in closedBox K a b, p x) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBox K a b).exists_bound_of_continuousOn hf_cont
  set C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hf_lo : ∀ x ∈ closedBox K a b, 0 ≤ f x + C := fun x hx ↦ by
    have h := (hM x hx).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  have hfour := four_func_closedBox K hab
    (f₁ := fun x ↦ (f x + C) * p x) (f₂ := q) (f₃ := fun x ↦ (f x + C) * q x) (f₄ := p)
    ((hf_cont.add continuousOn_const).mul hp_cont) hq_cont
    ((hf_cont.add continuousOn_const).mul hq_cont) hp_cont
    (fun x hx ↦ mul_nonneg (hf_lo x hx) (hp_nn x hx)) hq_nn
    (fun x hx ↦ mul_nonneg (hf_lo x hx) (hq_nn x hx)) hp_nn
    fun x hx y hy ↦ by
      have hsup : x ⊔ y ∈ closedBox K a b := sup_mem_closedBox hx hy
      have hf_le : f x + C ≤ f (x ⊔ y) + C := by linarith [hf_mono hx hsup le_sup_left]
      calc (f x + C) * p x * q y
          = (f x + C) * (p x * q y) := by ring
        _ ≤ (f (x ⊔ y) + C) * (q (x ⊔ y) * p (x ⊓ y)) :=
            mul_le_mul hf_le (hholley x hx y hy) (mul_nonneg (hp_nn x hx) (hq_nn y hy))
              (hf_lo _ hsup)
        _ = (f (x ⊔ y) + C) * q (x ⊔ y) * p (x ⊓ y) := by ring
  have hp_int : IntegrableOn p (closedBox K a b) :=
    hp_cont.integrableOn_compact (isCompact_closedBox K a b)
  have hq_int : IntegrableOn q (closedBox K a b) :=
    hq_cont.integrableOn_compact (isCompact_closedBox K a b)
  have hfp_int : IntegrableOn (fun x ↦ f x * p x) (closedBox K a b) :=
    (hf_cont.mul hp_cont).integrableOn_compact (isCompact_closedBox K a b)
  have hfq_int : IntegrableOn (fun x ↦ f x * q x) (closedBox K a b) :=
    (hf_cont.mul hq_cont).integrableOn_compact (isCompact_closedBox K a b)
  have hI1 : ∫ x in closedBox K a b, (f x + C) * p x =
      (∫ x in closedBox K a b, f x * p x) + C * (∫ x in closedBox K a b, p x) := by
    have heq : (fun x ↦ (f x + C) * p x) = fun x ↦ f x * p x + C * p x :=
      funext fun x ↦ by ring
    rw [heq, integral_add hfp_int (hp_int.const_mul C), integral_const_mul]
  have hI3 : ∫ x in closedBox K a b, (f x + C) * q x =
      (∫ x in closedBox K a b, f x * q x) + C * (∫ x in closedBox K a b, q x) := by
    have heq : (fun x ↦ (f x + C) * q x) = fun x ↦ f x * q x + C * q x :=
      funext fun x ↦ by ring
    rw [heq, integral_add hfq_int (hq_int.const_mul C), integral_const_mul]
  rw [hI1, hI3] at hfour
  linarith

/-- **Holley upper-tail monotonicity** for a single coordinate `j`: under Holley's cross-inequality
`p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)` on `closedBox K a b`,
`(∫_{x_j > t} p) * (∫ q) ≤ (∫_{x_j > t} q) * (∫ p)`. -/
theorem holley_tail_upper_le {K : ℕ} {a b : ℝ} (hab : a ≤ b)
    {p q : (Fin K → ℝ) → ℝ}
    (hp_cont : ContinuousOn p (closedBox K a b))
    (hq_cont : ContinuousOn q (closedBox K a b))
    (hp_nn : ∀ x ∈ closedBox K a b, 0 ≤ p x)
    (hq_nn : ∀ x ∈ closedBox K a b, 0 ≤ q x)
    (hholley : ∀ x ∈ closedBox K a b, ∀ y ∈ closedBox K a b,
      p x * q y ≤ q (x ⊔ y) * p (x ⊓ y))
    (j : Fin K) (t : ℝ) :
    (∫ x in closedBox K a b ∩ {x | t < x j}, p x) * (∫ x in closedBox K a b, q x) ≤
      (∫ x in closedBox K a b ∩ {x | t < x j}, q x) * (∫ x in closedBox K a b, p x) := by
  let r : ℕ → (Fin K → ℝ) → ℝ := fun n x ↦ max 0 (min 1 ((n : ℝ) * (x j - t)))
  have hr_cont (n : ℕ) : Continuous (r n) :=
    continuous_const.max (continuous_const.min
      (continuous_const.mul ((continuous_apply j).sub continuous_const)))
  have hr_mono (n : ℕ) : Monotone (r n) := fun x y hxy ↦
    max_le_max_left 0 (min_le_min_left 1 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hxy j) t) (Nat.cast_nonneg n)))
  have hr_bd (n : ℕ) (x : Fin K → ℝ) : 0 ≤ r n x ∧ r n x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hstep (n : ℕ) :
      (∫ x in closedBox K a b, r n x * p x) * (∫ x in closedBox K a b, q x) ≤
        (∫ x in closedBox K a b, r n x * q x) * (∫ x in closedBox K a b, p x) :=
    holley_integral_le hab hp_cont hq_cont hp_nn hq_nn hholley
      (hr_cont n).continuousOn ((hr_mono n).monotoneOn _)
  have hmeas_S : MeasurableSet {x : Fin K → ℝ | t < x j} :=
    (isOpen_lt continuous_const (continuous_apply j)).measurableSet
  have htend_side {w : (Fin K → ℝ) → ℝ} (hw_c : ContinuousOn w (closedBox K a b))
      (hw_nn : ∀ x ∈ closedBox K a b, 0 ≤ w x) :
      Tendsto (fun n : ℕ ↦ ∫ x in closedBox K a b, r n x * w x) atTop
        (nhds (∫ x in closedBox K a b ∩ {x | t < x j}, w x)) := by
    have hw_int : IntegrableOn w (closedBox K a b) :=
      hw_c.integrableOn_compact (isCompact_closedBox K a b)
    have hrew : ∫ x in closedBox K a b ∩ {x | t < x j}, w x =
        ∫ x in closedBox K a b,
          ({x : Fin K → ℝ | t < x j}.indicator (fun _ ↦ (1 : ℝ)) x) * w x := by
      rw [← setIntegral_indicator hmeas_S]
      refine setIntegral_congr_fun (measurableSet_closedBox K a b) fun x _ ↦ ?_
      by_cases hx : t < x j
      · have hxm : x ∈ {y : Fin K → ℝ | t < y j} := hx
        simp [Set.indicator_of_mem hxm]
      · have hxm : x ∉ {y : Fin K → ℝ | t < y j} := hx
        simp [Set.indicator_of_notMem hxm]
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ w x) ?_ hw_int ?_ ?_
    · intro n
      exact (((hr_cont n).continuousOn.mul hw_c).integrableOn_compact
        (isCompact_closedBox K a b)).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr_bd n x).1 (hw_nn x hx))]
      calc r n x * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right (hr_bd n x).2 (hw_nn x hx)
        _ = w x := one_mul _
    · filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x _
      by_cases hx : t < x j
      · have hpos : 0 < x j - t := sub_pos.mpr hx
        have hxm : x ∈ {y : Fin K → ℝ | t < y j} := hx
        rw [Set.indicator_of_mem hxm, one_mul]
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / (x j - t))) fun n hn ↦ ?_
        have hge : 1 ≤ (n : ℝ) * (x j - t) := by
          have h1 : 1 / (x j - t) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
          rwa [div_le_iff₀ hpos] at h1
        dsimp only [r]
        rw [min_eq_left hge, max_eq_right zero_le_one, one_mul]
      · have hle : x j - t ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
        have hxm : x ∉ {y : Fin K → ℝ | t < y j} := hx
        rw [Set.indicator_of_notMem hxm, zero_mul]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        have hnp : (n : ℝ) * (x j - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle
        dsimp only [r]
        rw [min_eq_right (hnp.trans zero_le_one), max_eq_left hnp, zero_mul]
  exact le_of_tendsto_of_tendsto
    ((htend_side hp_cont hp_nn).mul tendsto_const_nhds)
    ((htend_side hq_cont hq_nn).mul tendsto_const_nhds)
    (Eventually.of_forall hstep)

/-- **Holley lower-tail monotonicity** for a single coordinate `j`: under Holley's cross-inequality
`p x * q y ≤ q (x ⊔ y) * p (x ⊓ y)` on `closedBox K a b`,
`(∫_{x_j < t} q) * (∫ p) ≤ (∫_{x_j < t} p) * (∫ q)`. -/
theorem holley_tail_lower_le {K : ℕ} {a b : ℝ} (hab : a ≤ b)
    {p q : (Fin K → ℝ) → ℝ}
    (hp_cont : ContinuousOn p (closedBox K a b))
    (hq_cont : ContinuousOn q (closedBox K a b))
    (hp_nn : ∀ x ∈ closedBox K a b, 0 ≤ p x)
    (hq_nn : ∀ x ∈ closedBox K a b, 0 ≤ q x)
    (hholley : ∀ x ∈ closedBox K a b, ∀ y ∈ closedBox K a b,
      p x * q y ≤ q (x ⊔ y) * p (x ⊓ y))
    (j : Fin K) (t : ℝ) :
    (∫ x in closedBox K a b ∩ {x | x j < t}, q x) * (∫ x in closedBox K a b, p x) ≤
      (∫ x in closedBox K a b ∩ {x | x j < t}, p x) * (∫ x in closedBox K a b, q x) := by
  let r : ℕ → (Fin K → ℝ) → ℝ := fun n x ↦ max 0 (min 1 ((n : ℝ) * (t - x j)))
  have hr_cont (n : ℕ) : Continuous (r n) :=
    continuous_const.max (continuous_const.min
      (continuous_const.mul (continuous_const.sub (continuous_apply j))))
  have hneg_mono (n : ℕ) : Monotone (fun x ↦ -(r n x)) := fun x y hxy ↦ by
    dsimp only [r]
    refine neg_le_neg (max_le_max_left 0 (min_le_min_left 1 ?_))
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hxy j) t) (Nat.cast_nonneg n)
  have hr_bd (n : ℕ) (x : Fin K → ℝ) : 0 ≤ r n x ∧ r n x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hstep (n : ℕ) :
      (∫ x in closedBox K a b, r n x * q x) * (∫ x in closedBox K a b, p x) ≤
        (∫ x in closedBox K a b, r n x * p x) * (∫ x in closedBox K a b, q x) := by
    have h := holley_integral_le hab hp_cont hq_cont hp_nn hq_nn hholley
      (f := fun x ↦ -(r n x)) (hr_cont n).neg.continuousOn ((hneg_mono n).monotoneOn _)
    have h1 : ∫ x in closedBox K a b, -(r n x) * p x =
        -∫ x in closedBox K a b, r n x * p x := by
      simp_rw [neg_mul]; exact integral_neg _
    have h2 : ∫ x in closedBox K a b, -(r n x) * q x =
        -∫ x in closedBox K a b, r n x * q x := by
      simp_rw [neg_mul]; exact integral_neg _
    rw [h1, h2] at h
    linarith
  have hmeas_S : MeasurableSet {x : Fin K → ℝ | x j < t} :=
    (isOpen_lt (continuous_apply j) continuous_const).measurableSet
  have htend_side {w : (Fin K → ℝ) → ℝ} (hw_c : ContinuousOn w (closedBox K a b))
      (hw_nn : ∀ x ∈ closedBox K a b, 0 ≤ w x) :
      Tendsto (fun n : ℕ ↦ ∫ x in closedBox K a b, r n x * w x) atTop
        (nhds (∫ x in closedBox K a b ∩ {x | x j < t}, w x)) := by
    have hw_int : IntegrableOn w (closedBox K a b) :=
      hw_c.integrableOn_compact (isCompact_closedBox K a b)
    have hrew : ∫ x in closedBox K a b ∩ {x | x j < t}, w x =
        ∫ x in closedBox K a b,
          ({x : Fin K → ℝ | x j < t}.indicator (fun _ ↦ (1 : ℝ)) x) * w x := by
      rw [← setIntegral_indicator hmeas_S]
      refine setIntegral_congr_fun (measurableSet_closedBox K a b) fun x _ ↦ ?_
      by_cases hx : x j < t
      · have hxm : x ∈ {y : Fin K → ℝ | y j < t} := hx
        simp [Set.indicator_of_mem hxm]
      · have hxm : x ∉ {y : Fin K → ℝ | y j < t} := hx
        simp [Set.indicator_of_notMem hxm]
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ w x) ?_ hw_int ?_ ?_
    · intro n
      exact (((hr_cont n).continuousOn.mul hw_c).integrableOn_compact
        (isCompact_closedBox K a b)).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr_bd n x).1 (hw_nn x hx))]
      calc r n x * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right (hr_bd n x).2 (hw_nn x hx)
        _ = w x := one_mul _
    · filter_upwards [ae_restrict_mem (measurableSet_closedBox K a b)] with x _
      by_cases hx : x j < t
      · have hpos : 0 < t - x j := sub_pos.mpr hx
        have hxm : x ∈ {y : Fin K → ℝ | y j < t} := hx
        rw [Set.indicator_of_mem hxm, one_mul]
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / (t - x j))) fun n hn ↦ ?_
        have hge : 1 ≤ (n : ℝ) * (t - x j) := by
          have h1 : 1 / (t - x j) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
          rwa [div_le_iff₀ hpos] at h1
        dsimp only [r]
        rw [min_eq_left hge, max_eq_right zero_le_one, one_mul]
      · have hle : t - x j ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
        have hxm : x ∉ {y : Fin K → ℝ | y j < t} := hx
        rw [Set.indicator_of_notMem hxm, zero_mul]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        have hnp : (n : ℝ) * (t - x j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hle
        dsimp only [r]
        rw [min_eq_right (hnp.trans zero_le_one), max_eq_left hnp, zero_mul]
  exact le_of_tendsto_of_tendsto
    ((htend_side hq_cont hq_nn).mul tendsto_const_nhds)
    ((htend_side hp_cont hp_nn).mul tendsto_const_nhds)
    (Eventually.of_forall hstep)

/-- Multiplying any log-supermodular or Holley density by a nonnegative coordinatewise product
`∏ j, w j (u j)` preserves the cross-inequality. -/
theorem holley_mul_coord_prod {K : ℕ} {p q : (Fin K → ℝ) → ℝ}
    {w : Fin K → ℝ → ℝ} (hw : ∀ j t, 0 ≤ w j t)
    (hholley : ∀ u v : Fin K → ℝ, p u * q v ≤ q (u ⊔ v) * p (u ⊓ v))
    (u v : Fin K → ℝ) :
    (p u * ∏ j, w j (u j)) * (q v * ∏ j, w j (v j)) ≤
      (q (u ⊔ v) * ∏ j, w j ((u ⊔ v) j)) * (p (u ⊓ v) * ∏ j, w j ((u ⊓ v) j)) := by
  have heq : (∏ j : Fin K, w j (u j)) * (∏ j : Fin K, w j (v j)) =
      (∏ j : Fin K, w j ((u ⊔ v) j)) * (∏ j : Fin K, w j ((u ⊓ v) j)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases le_total (u j) (v j) with h | h
    · simp [Pi.sup_apply, Pi.inf_apply, max_eq_right h, min_eq_left h, mul_comm]
    · simp [Pi.sup_apply, Pi.inf_apply, max_eq_left h, min_eq_right h]
  have hnn : 0 ≤ (∏ j : Fin K, w j (u j)) * (∏ j : Fin K, w j (v j)) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ hw j _) (Finset.prod_nonneg fun j _ ↦ hw j _)
  calc (p u * ∏ j, w j (u j)) * (q v * ∏ j, w j (v j))
      = (p u * q v) * ((∏ j, w j (u j)) * (∏ j, w j (v j))) := by ring
    _ ≤ (q (u ⊔ v) * p (u ⊓ v)) * ((∏ j, w j (u j)) * (∏ j, w j (v j))) :=
        mul_le_mul_of_nonneg_right (hholley u v) hnn
    _ = (q (u ⊔ v) * ∏ j, w j ((u ⊔ v) j)) * (p (u ⊓ v) * ∏ j, w j ((u ⊓ v) j)) := by
        rw [heq]; ring

end ProbabilityTheory

