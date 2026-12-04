/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.StoneChain

/-!
# Piecewise-Constant Stone Approximants and Strong Cauchy Convergence

This module defines the `N`-step piecewise-constant unitary Stone approximant
`LinearPMap.piecewiseStone` and proves:
1. Uniform `A^{1/2}`-energy propagation (`LinearPMap.piecewiseStone_mem_form`).
2. Quantitative `R_A`-Cauchy, `H`-Cauchy, and strong Cauchy convergence
   (`LinearPMap.norm_refInvSqrt_piecewiseStone_sub_le`, `LinearPMap.norm_piecewiseStone_sub_le`,
   `LinearPMap.cauchySeq_piecewiseStone_apply`).
3. Quantitative `R_A`-adjoint reversal (`LinearPMap.norm_refInvSqrt_piecewiseStone_adjoint_sub_le`),
   uniform-in-`N` `R_A`-Lipschitz continuity
   (`LinearPMap.norm_refInvSqrt_piecewiseStone_time_sub_le`),
   and the telescoping integral identity (`LinearPMap.inner_piecewiseStone_sub_one_eq_sum`).

## Main declarations

* `LinearPMap.piecewiseStone`, `LinearPMap.piecewiseStone_def`, `LinearPMap.piecewiseStone_zero`,
  `LinearPMap.piecewiseStone_of_ne_zero`, `LinearPMap.piecewiseStone_self`,
  `LinearPMap.norm_piecewiseStone_apply`, `LinearPMap.norm_piecewiseStone_le_one`,
  `LinearPMap.affine_mem_Icc`, `LinearPMap.piecewiseStone_mem_form`,
  `LinearPMap.norm_refInvSqrt_piecewiseStone_sub_le`, `LinearPMap.norm_piecewiseStone_sub_le`,
  `LinearPMap.cauchySeq_piecewiseStone_apply`,
  `LinearPMap.norm_refInvSqrt_piecewiseStone_adjoint_sub_le`,
  `LinearPMap.norm_refInvSqrt_piecewiseStone_time_sub_le`,
  `LinearPMap.piecewiseStone_step_prefix_eq`, `LinearPMap.inner_piecewiseStone_sub_one_eq_sum`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace LinearPMap

section PiecewiseStone

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T₀ : H →ₗ.[ℂ] H} {hT₀ : IsSelfAdjoint T₀} {hT₀_nn : T₀.IsNonnegative}
  {H_fam : ℝ → H →ₗ.[ℂ] H} {T μ c₁ c₂ L : ℝ}

/-- The `N`-step **piecewise-constant Stone approximant** `U^{(N)}(t, s)` from `s` to `t`,
evaluating `stoneStep H_fam (s + j / N * (t - s)) ((t - s) / N)` for `j = 0, ..., N - 1`
(totalized to `1` at `N = 0`). -/
def piecewiseStone (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) (N : ℕ) : H →L[ℂ] H :=
  if N = 0 then 1
  else stoneStepChain H_fam (fun j ↦ s + ((j : ℝ) / (N : ℝ)) * (t - s)) ((t - s) / (N : ℝ)) N

theorem piecewiseStone_def (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) (N : ℕ) :
    piecewiseStone H_fam t s N = if N = 0 then 1 else
      stoneStepChain H_fam (fun j ↦ s + ((j : ℝ) / (N : ℝ)) * (t - s)) ((t - s) / (N : ℝ)) N := rfl

@[simp] theorem piecewiseStone_zero (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) :
    piecewiseStone H_fam t s 0 = 1 := ite_eq_left rfl

theorem piecewiseStone_of_ne_zero (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) {N : ℕ} (hN : N ≠ 0) :
    piecewiseStone H_fam t s N =
      stoneStepChain H_fam (fun j ↦ s + ((j : ℝ) / (N : ℝ)) * (t - s))
        ((t - s) / (N : ℝ)) N :=
  ite_eq_right hN

@[simp] theorem piecewiseStone_self (H_fam : ℝ → H →ₗ.[ℂ] H) (s : ℝ) (N : ℕ) :
    piecewiseStone H_fam s s N = 1 := by
  by_cases hN : N = 0
  · simp [hN]
  · rw [piecewiseStone_of_ne_zero _ _ _ hN]
    simp only [sub_self, mul_zero, add_zero, zero_div]
    clear hN; induction N with
    | zero => simp
    | succ j ih => rw [stoneStepChain_succ, stoneStep_zero, ih]; rfl

@[simp] theorem norm_piecewiseStone_apply (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) (N : ℕ) (x : H) :
    ‖piecewiseStone H_fam t s N x‖ = ‖x‖ := by
  by_cases hN : N = 0
  · simp [hN]
  · rw [piecewiseStone_of_ne_zero _ _ _ hN, norm_stoneStepChain_apply]

theorem norm_piecewiseStone_le_one (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) (N : ℕ) :
    ‖piecewiseStone H_fam t s N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_piecewiseStone_apply]

/-- Convex-combination membership in `Icc (-T) T`. -/
theorem affine_mem_Icc {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : s + a * (t - s) ∈ Icc (-T) T :=
  ⟨by nlinarith [ht.1, hs.1], by nlinarith [ht.2, hs.2]⟩

private lemma sum_abs_sub_affine_le {s t : ℝ} {c : ℕ → ℝ} (hc_mono : Monotone c)
    {K : ℕ} (hc0 : 0 ≤ c 0) (hcK : ∀ j < K, c j ≤ 1) :
    ∑ j ∈ Finset.range (K - 1),
      |(s + c (j + 1) * (t - s)) - (s + c j * (t - s))| ≤ |t - s| := by
  by_cases hK : K ≤ 1
  · rw [Nat.sub_eq_zero_of_le hK, Finset.range_zero, Finset.sum_empty]; exact abs_nonneg _
  · have hK1 : 1 < K := by omega
    have hterm (j : ℕ) : |(s + c (j + 1) * (t - s)) - (s + c j * (t - s))| =
        (c (j + 1) - c j) * |t - s| := by
      rw [show (s + c (j + 1) * (t - s)) - (s + c j * (t - s)) = (c (j + 1) - c j) * (t - s)
        by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 (hc_mono (Nat.le_succ j)))]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_range_sub c (K - 1)]
    have hle1 : c (K - 1) - c 0 ≤ 1 := by linarith [hcK (K - 1) (by omega)]
    exact mul_le_of_le_one_left (abs_nonneg _) hle1

/-- Uniform `A^{1/2}`-energy propagation for `piecewiseStone H_fam t s N`. -/
theorem piecewiseStone_mem_form (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) (N : ℕ)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ∃ hmem : piecewiseStone H_fam t s N (u : H) ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖refFormHalf T₀ hT₀ hT₀_nn ⟨piecewiseStone H_fam t s N (u : H), hmem⟩‖ ≤
        Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * |t - s|) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  by_cases hN : N = 0
  · subst hN; refine ⟨u.2, ?_⟩
    have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
    by_cases h0 : ‖refFormHalf T₀ hT₀ hT₀_nn u‖ = 0
    · simp [h0]
    · have h1le : 1 ≤ Real.sqrt (c₂ / c₁) := Real.one_le_sqrt.2 ((one_le_div hc₁).2 <| by
        have hpos : 0 < ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 := sq_pos_of_ne_zero h0
        have heq := hfam.hequiv 0 ⟨by linarith [hfam.T_pos], by linarith [hfam.T_pos]⟩ u
        nlinarith [heq.1, heq.2])
      have hexp : 1 ≤ Real.exp ((L / (2 * c₁)) * |t - s|) := Real.one_le_exp (by positivity)
      have hmul : 1 ≤ Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * |t - s|) :=
        one_le_mul_of_one_le_of_one_le h1le hexp
      exact (le_mul_of_one_le_left (norm_nonneg _) hmul)
  · rw [piecewiseStone_of_ne_zero _ _ _ hN]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    refine stoneStepChain_rpow_bound hfam (abs_nonneg _)
      (fun j hj ↦ affine_mem_Icc ht hs (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le))
      (sum_abs_sub_affine_le (c := fun j ↦ (j : ℝ) / (N : ℝ))
        (fun a b hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab) hNpos.le)
        (by simp) fun j hj ↦ div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le) u

private lemma piecewiseStone_eq_refined_chain {t s : ℝ} {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) :
    piecewiseStone H_fam t s N =
      stoneStepChain H_fam (fun k ↦ s + (((k / M : ℕ) : ℝ) / (N : ℝ)) * (t - s))
        ((t - s) / ((N * M : ℕ) : ℝ)) (N * M) := by
  rw [piecewiseStone_of_ne_zero _ _ _ hN]
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hM_step (r : ℝ) (m : ℕ) :
      stoneStepChain H_fam (fun _ ↦ r) ((t - s) / ((N * M : ℕ) : ℝ)) m =
        stoneStep H_fam r ((m : ℝ) * ((t - s) / ((N * M : ℕ) : ℝ))) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [stoneStepChain_succ, ih, stoneStep_comp]
        congr 1; push_cast; ring
  have hrec (q : ℕ) :
      stoneStepChain H_fam (fun k ↦ s + (((k / M : ℕ) : ℝ) / (N : ℝ)) * (t - s))
        ((t - s) / ((N * M : ℕ) : ℝ)) (q * M) =
      stoneStepChain H_fam (fun j ↦ s + ((j : ℝ) / (N : ℝ)) * (t - s)) ((t - s) / (N : ℝ)) q := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.add_mul, one_mul, stoneStepChain_add, ih, stoneStepChain_succ]
        congr 1
        have hcongr : stoneStepChain H_fam
              (fun j ↦ s + ((((q * M + j) / M : ℕ) : ℝ) / (N : ℝ)) * (t - s))
              ((t - s) / ((N * M : ℕ) : ℝ)) M =
            stoneStepChain H_fam (fun _ ↦ s + ((q : ℝ) / (N : ℝ)) * (t - s))
              ((t - s) / ((N * M : ℕ) : ℝ)) M := by
          refine stoneStepChain_congr H_fam _ fun j hj ↦ ?_
          have hdiv : (q * M + j) / M = q := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hj,
              zero_add]
          rw [hdiv]
        rw [hcongr, hM_step]
        congr 1
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
        have hMN : ((N * M : ℕ) : ℝ) = (N : ℝ) * (M : ℝ) := by push_cast; ring
        rw [hMN]; field_simp [hMne]
  exact (hrec N).symm

private lemma div_nat_div_bounds {k N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0) :
    ((k / M : ℕ) : ℝ) / (N : ℝ) ≤ (k : ℝ) / ((N * M : ℕ) : ℝ) ∧
      (k : ℝ) / ((N * M : ℕ) : ℝ) ≤ ((k / M : ℕ) : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have hNMpos : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by positivity
  have hmod1 : ((k / M : ℕ) : ℝ) * (M : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self k M
  have hmod2 : (k : ℝ) ≤ ((k / M : ℕ) : ℝ) * (M : ℝ) + (M : ℝ) := by
    have hlt : k ≤ (k / M + 1) * M :=
      (Nat.mul_comm M (k / M + 1) ▸ (Nat.lt_mul_div_succ k (Nat.pos_of_ne_zero hM)).le)
    have h1 : (k : ℝ) ≤ ((k / M + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hlt
    push_cast at h1; linarith
  have hNM_eq : ((N * M : ℕ) : ℝ) = (N : ℝ) * (M : ℝ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hNpos hNMpos, hNM_eq]; nlinarith [hNpos]
  · rw [div_le_iff₀ hNMpos, hNM_eq]; field_simp [hNpos.ne', hMpos.ne']; linarith

/-- Quantitative `R_A`-Cauchy bound for `piecewiseStone H_fam t s N`. -/
theorem norm_refInvSqrt_piecewiseStone_sub_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ ((piecewiseStone H_fam t s N - piecewiseStone H_fam t s M) (u : H))‖ ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
        ((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg; have hT := hfam.T_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  let c₁_grid : ℕ → ℝ := fun k ↦ ((k / M : ℕ) : ℝ) / (N : ℝ)
  let c₂_grid : ℕ → ℝ := fun k ↦ ((k / N : ℕ) : ℝ) / (M : ℝ)
  let f₁ : ℕ → ℝ := fun k ↦ s + c₁_grid k * (t - s)
  let f₂ : ℕ → ℝ := fun k ↦ s + c₂_grid k * (t - s)
  let η : ℝ := (t - s) / ((N * M : ℕ) : ℝ)
  have heq_f₁ : piecewiseStone H_fam t s N = stoneStepChain H_fam f₁ η (N * M) :=
    piecewiseStone_eq_refined_chain hN hM
  have heq_f₂ : piecewiseStone H_fam t s M = stoneStepChain H_fam f₂ η (N * M) := by
    rw [piecewiseStone_eq_refined_chain hM hN, show M * N = N * M from Nat.mul_comm M N]
  have hc₁_le (k : ℕ) (hk : k < N * M) : c₁_grid k ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hM)).2 hk).le)
      hNpos.le
  have hc₂_le (k : ℕ) (hk : k < N * M) : c₂_grid k ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hN)).2
      (by simpa [Nat.mul_comm] using hk)).le) hMpos.le
  have hmem₁ : ∀ k < N * M, f₁ k ∈ Icc (-T) T :=
    fun k hk ↦ affine_mem_Icc ht hs (by positivity) (hc₁_le k hk)
  have hmem₂ : ∀ k < N * M, f₂ k ∈ Icc (-T) T :=
    fun k hk ↦ affine_mem_Icc ht hs (by positivity) (hc₂_le k hk)
  have hvar₁ : ∑ j ∈ Finset.range (N * M - 1), |f₁ (j + 1) - f₁ j| ≤ |t - s| :=
    sum_abs_sub_affine_le (c := c₁_grid) (fun a b hab ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.div_le_div_right hab) hNpos.le) (by simp [c₁_grid]) hc₁_le
  have hvar₂ : ∑ j ∈ Finset.range (N * M - 1), |f₂ (j + 1) - f₂ j| ≤ |t - s| :=
    sum_abs_sub_affine_le (c := c₂_grid) (fun a b hab ↦ div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.div_le_div_right hab) hMpos.le) (by simp [c₂_grid]) hc₂_le
  have hdiff (k : ℕ) : |f₂ k - f₁ k| ≤ ((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s| := by
    have hdiv1 := div_nat_div_bounds (k := k) hN hM
    have hdiv2 := div_nat_div_bounds (k := k) hM hN
    have hMN : ((M * N : ℕ) : ℝ) = ((N * M : ℕ) : ℝ) := by rw [Nat.mul_comm]
    rw [hMN] at hdiv2
    have hc_diff : |c₂_grid k - c₁_grid k| ≤ (N : ℝ)⁻¹ + (M : ℝ)⁻¹ := abs_le.2
      ⟨by linarith [hdiv1.2, hdiv2.1, inv_nonneg.2 hMpos.le],
       by linarith [hdiv1.1, hdiv2.2, inv_nonneg.2 hNpos.le]⟩
    rw [show f₂ k - f₁ k = (c₂_grid k - c₁_grid k) * (t - s) by dsimp only [f₁, f₂]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hc_diff (abs_nonneg _)
  have hst := stoneStepChain_refInvSqrt_sub_le_of_var hfam (f₁ := f₁) (f₂ := f₂)
    (η₁ := η) (η₂ := η) (K := N * M) (abs_nonneg (t - s)) (abs_nonneg (t - s))
    (by positivity) hmem₁ hmem₂ hvar₁ hvar₂ (fun k _ ↦ hdiff k) u
  rw [sub_self, abs_zero, mul_zero, add_zero] at hst
  have hswap : ‖refInvSqrt T₀ hT₀ ((piecewiseStone H_fam t s N -
      piecewiseStone H_fam t s M) (u : H))‖ =
      ‖refInvSqrt T₀ hT₀ ((stoneStepChain H_fam f₂ η (N * M) -
        stoneStepChain H_fam f₁ η (N * M)) (u : H))‖ := by
    rw [heq_f₁, heq_f₂, ← norm_neg, ← ContinuousLinearMap.map_neg]
    congr 2; simp only [_root_.sub_apply, neg_sub]
  rw [hswap]
  have hts_le : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hexp_le : Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) ≤
      Real.exp ((L / c₁) * (2 * T)) := Real.exp_le_exp.2 <| by
    rw [show (L / (2 * c₁)) * (|t - s| + |t - s|) = (L / c₁) * |t - s| by ring]
    exact mul_le_mul_of_nonneg_left hts_le (by positivity)
  have hK_eta : ((N * M : ℕ) : ℝ) * |η| = |t - s| := by
    dsimp only [η]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N * M : ℕ) : ℝ)),
      mul_div_cancel₀ _ (by positivity)]
  have hpref_le : (c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) *
        L * |t - s| ≤
      (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T) := by
    have h1 : (c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) * L ≤
        (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hL
    calc (c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) * L * |t - s|
        ≤ (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * |t - s| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T) :=
          mul_le_mul_of_nonneg_left hts_le (by positivity)
  have hmul_le : ((N * M : ℕ) : ℝ) * ((c₂ / c₁) ^ 2 *
        Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) *
        (L * (((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s|) * |η|)) ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
        ((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s| := by
    have hrw : ((N * M : ℕ) : ℝ) * ((c₂ / c₁) ^ 2 *
          Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) *
          (L * (((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s|) * |η|)) =
        ((c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) * L *
          (((N * M : ℕ) : ℝ) * |η|)) * ((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s| := by ring
    rw [hrw, hK_eta]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref_le (by positivity))
      (abs_nonneg _)
  exact hst.trans (mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _))

/-- `H`-norm Cauchy bound for `piecewiseStone H_fam t s N u` (`u ∈ Q`) via `Q`–`R_A`
interpolation. -/
theorem norm_piecewiseStone_sub_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖piecewiseStone H_fam t s N (u : H) - piecewiseStone H_fam t s M (u : H)‖ ^ 2 ≤
      2 * Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T)) *
        ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
        ((N : ℝ)⁻¹ + (M : ℝ)⁻¹) * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg; have hT := hfam.T_pos
  obtain ⟨hmN, hEN⟩ := piecewiseStone_mem_form hfam ht hs N u
  obtain ⟨hmM, hEM⟩ := piecewiseStone_mem_form hfam ht hs M u
  set w : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
    ⟨piecewiseStone H_fam t s N (u : H) - piecewiseStone H_fam t s M (u : H),
      Submodule.sub_mem _ hmN hmM⟩
  have hts_le : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hw_rpow : ‖refFormHalf T₀ hT₀ hT₀_nn w‖ ≤
      2 * Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T)) *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
    have hsub : refFormHalf T₀ hT₀ hT₀_nn w =
        refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmN⟩ - refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmM⟩ :=
      (refFormHalf T₀ hT₀ hT₀_nn).map_sub ⟨_, hmN⟩ ⟨_, hmM⟩
    have hexp_le : Real.exp ((L / (2 * c₁)) * |t - s|) ≤
        Real.exp ((L / (2 * c₁)) * (2 * T)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts_le (by positivity))
    rw [hsub]
    calc ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmN⟩ - refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmM⟩‖
        ≤ ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmN⟩‖ + ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hmM⟩‖ :=
            norm_sub_le _ _
      _ ≤ 2 * (Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * |t - s|) *
            ‖refFormHalf T₀ hT₀ hT₀_nn u‖) := by linarith [hEN, hEM]
      _ ≤ 2 * Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T)) *
            ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
            have : Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * |t - s|) *
                ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ≤
                Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T)) *
                ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by gcongr
            linarith
  have hinterp := norm_sq_le_norm_refInvSqrt_mul_rpow_half hT₀ hT₀_nn w
  have hRA := norm_refInvSqrt_piecewiseStone_sub_le hfam ht hs hN hM u
  exact hinterp.trans ((mul_le_mul hRA hw_rpow (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Strong Cauchy convergence of `piecewiseStone H_fam t s N x` as `N → ∞` for every `x : H`. -/
theorem cauchySeq_piecewiseStone_apply
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) (x : H) :
    CauchySeq (fun N : ℕ ↦ piecewiseStone H_fam t s N x) := by
  have hQ (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
      CauchySeq (fun N : ℕ ↦ piecewiseStone H_fam t s N (u : H)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := 2 * Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (2 * T)) *
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
      |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2
    have hC : 0 ≤ C := by
      have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos
      have hL := hfam.L_nonneg; have hT := hfam.T_pos
      positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (C + 1) / ε ^ 2)
    refine ⟨max N₀ 1, fun m hm n hn ↦ ?_⟩
    have hm1 : m ≠ 0 := by omega
    have hn1 : n ≠ 0 := by omega
    rw [dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
    have hle := norm_piecewiseStone_sub_le hfam ht hs hm1 hn1 u
    have hC1 : 0 < C + 1 := by linarith
    have hinv_lt {k : ℕ} (hk : max N₀ 1 ≤ k) : (k : ℝ)⁻¹ < ε ^ 2 / (2 * (C + 1)) := by
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
      have hgt : 2 * (C + 1) / ε ^ 2 < (k : ℝ) :=
        hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hk)
      rw [inv_lt_comm₀ hk0 (by positivity)]
      calc (ε ^ 2 / (2 * (C + 1)))⁻¹ = 2 * (C + 1) / ε ^ 2 := by rw [inv_div]
        _ < (k : ℝ) := hgt
    have hsum_inv : (m : ℝ)⁻¹ + (n : ℝ)⁻¹ < ε ^ 2 / (C + 1) := by
      calc (m : ℝ)⁻¹ + (n : ℝ)⁻¹
          < ε ^ 2 / (2 * (C + 1)) + ε ^ 2 / (2 * (C + 1)) := add_lt_add (hinv_lt hm) (hinv_lt hn)
        _ = ε ^ 2 / (C + 1) := by field_simp; ring
    have hC_mul : C * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) < ε ^ 2 := by
      calc C * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹)
          ≤ (C + 1) * ((m : ℝ)⁻¹ + (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ < (C + 1) * (ε ^ 2 / (C + 1)) := mul_lt_mul_of_pos_left hsum_inv hC1
        _ = ε ^ 2 := mul_div_cancel₀ _ hC1.ne'
    exact hle.trans_lt (by convert hC_mul using 1; dsimp only [C]; ring)
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hS : IsSelfAdjoint (refFormHalf T₀ hT₀ hT₀_nn) := by
    rw [refFormHalf_def]
    exact isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  obtain ⟨u_val, hu_dom, hu_dist⟩ := Metric.mem_closure_iff.1 (hS.dense_domain x) (ε / 3)
    (by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 (hQ ⟨u_val, hu_dom⟩) (ε / 3) (by linarith)
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  have h1 : ‖piecewiseStone H_fam t s m x - piecewiseStone H_fam t s m u_val‖ < ε / 3 := by
    rw [← ContinuousLinearMap.map_sub, norm_piecewiseStone_apply, ← dist_eq_norm]; exact hu_dist
  have h2 : ‖piecewiseStone H_fam t s n x - piecewiseStone H_fam t s n u_val‖ < ε / 3 := by
    rw [← ContinuousLinearMap.map_sub, norm_piecewiseStone_apply, ← dist_eq_norm]; exact hu_dist
  have h3 := hN₀ m hm n hn
  rw [dist_eq_norm] at h3 ⊢
  calc ‖piecewiseStone H_fam t s m x - piecewiseStone H_fam t s n x‖
      = ‖(piecewiseStone H_fam t s m x - piecewiseStone H_fam t s m u_val) +
          (piecewiseStone H_fam t s m u_val - piecewiseStone H_fam t s n u_val) -
          (piecewiseStone H_fam t s n x - piecewiseStone H_fam t s n u_val)‖ := by
          congr 1; abel
    _ ≤ ‖piecewiseStone H_fam t s m x - piecewiseStone H_fam t s m u_val‖ +
          ‖piecewiseStone H_fam t s m u_val - piecewiseStone H_fam t s n u_val‖ +
          ‖piecewiseStone H_fam t s n x - piecewiseStone H_fam t s n u_val‖ := by
          linarith [norm_sub_le ((piecewiseStone H_fam t s m x - piecewiseStone H_fam t s m u_val) +
            (piecewiseStone H_fam t s m u_val - piecewiseStone H_fam t s n u_val))
            (piecewiseStone H_fam t s n x - piecewiseStone H_fam t s n u_val),
            norm_add_le (piecewiseStone H_fam t s m x - piecewiseStone H_fam t s m u_val)
              (piecewiseStone H_fam t s m u_val - piecewiseStone H_fam t s n u_val)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Quantitative `R_A`-adjoint comparison:
`‖R_A (((U^{(N)}(t, s))^* - U^{(N)}(s, t)) u)‖ = O(1/N)`. -/
theorem norm_refInvSqrt_piecewiseStone_adjoint_sub_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) {N : ℕ} (hN : N ≠ 0)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ (((piecewiseStone H_fam t s N).adjoint -
        piecewiseStone H_fam s t N) (u : H))‖ ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T)) *
        (N : ℝ)⁻¹ * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg; have hT := hfam.T_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  rw [piecewiseStone_of_ne_zero _ _ _ hN, piecewiseStone_of_ne_zero _ _ _ hN,
    stoneStepChain_adjoint_eq]
  set f₁ : ℕ → ℝ := fun j ↦ t + ((j : ℝ) / (N : ℝ)) * (s - t)
  set f₂ : ℕ → ℝ := fun j ↦ s + (((N - 1 - j : ℕ) : ℝ) / (N : ℝ)) * (t - s)
  have hmem₁ : ∀ j < N, f₁ j ∈ Icc (-T) T := fun j hj ↦ affine_mem_Icc hs ht (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le)
  have hmem₂ : ∀ j < N, f₂ j ∈ Icc (-T) T := fun j hj ↦ affine_mem_Icc ht hs (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast (by omega : N - 1 - j ≤ N)) hNpos.le)
  have hvar₁ : ∑ j ∈ Finset.range (N - 1), |f₁ (j + 1) - f₁ j| ≤ |s - t| :=
    sum_abs_sub_affine_le (fun a b hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab)
      hNpos.le) (by simp) fun j hj ↦ div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le
  have hvar₂ : ∑ j ∈ Finset.range (N - 1), |f₂ (j + 1) - f₂ j| ≤ |t - s| := by
    by_cases hN1 : N ≤ 1
    · rw [Nat.sub_eq_zero_of_le hN1, Finset.range_zero, Finset.sum_empty]; exact abs_nonneg _
    · have hsum_eq : ∑ j ∈ Finset.range (N - 1), |f₂ (j + 1) - f₂ j| =
          ∑ j ∈ Finset.range (N - 1), |t - s| / (N : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hcast : ((N - 1 - (j + 1) : ℕ) : ℝ) - ((N - 1 - j : ℕ) : ℝ) = -1 := by
          have h1 : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
          rw [h1]; push_cast; ring
        have hdiff_eq : f₂ (j + 1) - f₂ j = -((t - s) / (N : ℝ)) := by
          dsimp only [f₂]
          calc s + (((N - 1 - (j + 1) : ℕ) : ℝ) / (N : ℝ)) * (t - s) -
                (s + (((N - 1 - j : ℕ) : ℝ) / (N : ℝ)) * (t - s))
              = ((((N - 1 - (j + 1) : ℕ) : ℝ) - ((N - 1 - j : ℕ) : ℝ)) / (N : ℝ)) *
                  (t - s) := by ring
            _ = -((t - s) / (N : ℝ)) := by rw [hcast]; ring
        rw [hdiff_eq, abs_neg, abs_div, abs_of_pos hNpos]
      rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show ((N - 1 : ℕ) : ℝ) * (|t - s| / (N : ℝ)) =
          (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * |t - s| by ring]
      have hle_N : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ hle_N hNpos.le)
  have hdiff : ∀ j < N, |f₂ j - f₁ j| ≤ |t - s| / (N : ℝ) := fun j hj ↦ by
    have hcast : ((N - 1 - j : ℕ) : ℝ) + (j : ℝ) = (N : ℝ) - 1 := by
      have h1 : N - 1 - j + j = N - 1 := by omega
      have h2 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have h3 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub h2, Nat.cast_one]
      rw [← h3]; exact_mod_cast h1
    have heq : f₂ j - f₁ j = -((t - s) / (N : ℝ)) := by
      dsimp only [f₁, f₂]
      calc s + (((N - 1 - j : ℕ) : ℝ) / (N : ℝ)) * (t - s) -
            (t + ((j : ℝ) / (N : ℝ)) * (s - t))
          = ((((N - 1 - j : ℕ) : ℝ) + (j : ℝ)) / (N : ℝ) - 1) * (t - s) := by ring
        _ = ((((N : ℝ) - 1) / (N : ℝ)) - 1) * (t - s) := by rw [hcast]
        _ = -((t - s) / (N : ℝ)) := by field_simp [hNpos.ne']; ring
    rw [heq, abs_neg, abs_div, abs_of_pos hNpos]
  have hst := stoneStepChain_refInvSqrt_sub_le_of_var hfam (f₁ := f₁) (f₂ := f₂) (K := N)
    (η₁ := (s - t) / (N : ℝ)) (η₂ := -((t - s) / (N : ℝ)))
    (abs_nonneg (s - t)) (abs_nonneg (t - s)) (by positivity) hmem₁ hmem₂ hvar₁ hvar₂ hdiff u
  have heta : -((t - s) / (N : ℝ)) = (s - t) / (N : ℝ) := by ring
  rw [heta, sub_self, abs_zero, mul_zero, add_zero] at hst
  rw [show -((t - s) / (N : ℝ)) = (s - t) / (N : ℝ) by ring]
  refine hst.trans ?_
  have hts_le : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hst_abs : |s - t| = |t - s| := abs_sub_comm s t
  rw [hst_abs]
  have hexp_le : Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) ≤
      Real.exp ((L / c₁) * (2 * T)) := Real.exp_le_exp.2 <| by
    rw [show (L / (2 * c₁)) * (|t - s| + |t - s|) = (L / c₁) * |t - s| by ring]
    exact mul_le_mul_of_nonneg_left hts_le (by positivity)
  have hN_eta : (N : ℝ) * |(s - t) / (N : ℝ)| = |t - s| := by
    rw [abs_div, abs_of_pos hNpos, hst_abs, mul_div_cancel₀ _ hNpos.ne']
  calc (N : ℝ) * ((c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) *
        (L * (|t - s| / (N : ℝ)) * |(s - t) / (N : ℝ)|)) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖
      = (c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) * L * |t - s| *
          (N : ℝ)⁻¹ * ((N : ℝ) * |(s - t) / (N : ℝ)|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
          rw [div_eq_mul_inv]; ring
    _ = (c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t - s| + |t - s|)) * L * |t - s| *
          (N : ℝ)⁻¹ * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by rw [hN_eta]
    _ ≤ (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * L * (2 * T) *
          (N : ℝ)⁻¹ * |t - s| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by gcongr

/-- Uniform-in-`N` `R_A`-Lipschitz bound in `(t, s)` for `piecewiseStone H_fam t s N`. -/
theorem norm_refInvSqrt_piecewiseStone_time_sub_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁ : t₁ ∈ Icc (-T) T) (ht₂ : t₂ ∈ Icc (-T) T)
    (hs₁ : s₁ ∈ Icc (-T) T) (hs₂ : s₂ ∈ Icc (-T) T) {N : ℕ} (hN : N ≠ 0)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ ((piecewiseStone H_fam t₂ s₂ N -
        piecewiseStone H_fam t₁ s₁ N) (u : H))‖ ≤
      ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)) *
        (|t₂ - t₁| + |s₂ - s₁|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  have hμ := hfam.μ_nonneg; have hT := hfam.T_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  rw [piecewiseStone_of_ne_zero _ _ _ hN, piecewiseStone_of_ne_zero _ _ _ hN]
  set f₁ : ℕ → ℝ := fun j ↦ s₁ + ((j : ℝ) / (N : ℝ)) * (t₁ - s₁)
  set f₂ : ℕ → ℝ := fun j ↦ s₂ + ((j : ℝ) / (N : ℝ)) * (t₂ - s₂)
  have hmem₁ : ∀ j < N, f₁ j ∈ Icc (-T) T := fun j hj ↦ affine_mem_Icc ht₁ hs₁ (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le)
  have hmem₂ : ∀ j < N, f₂ j ∈ Icc (-T) T := fun j hj ↦ affine_mem_Icc ht₂ hs₂ (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le)
  have hvar₁ : ∑ j ∈ Finset.range (N - 1), |f₁ (j + 1) - f₁ j| ≤ |t₁ - s₁| :=
    sum_abs_sub_affine_le (fun a b hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab)
      hNpos.le) (by simp) fun j hj ↦ div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le
  have hvar₂ : ∑ j ∈ Finset.range (N - 1), |f₂ (j + 1) - f₂ j| ≤ |t₂ - s₂| :=
    sum_abs_sub_affine_le (fun a b hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab)
      hNpos.le) (by simp) fun j hj ↦ div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le
  have hdiff : ∀ j < N, |f₂ j - f₁ j| ≤ |t₂ - t₁| + |s₂ - s₁| := fun j hj ↦ by
    set a : ℝ := (j : ℝ) / (N : ℝ)
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le
    rw [show f₂ j - f₁ j = (1 - a) * (s₂ - s₁) + a * (t₂ - t₁) by dsimp only [f₁, f₂, a]; ring]
    calc |(1 - a) * (s₂ - s₁) + a * (t₂ - t₁)|
        ≤ |(1 - a) * (s₂ - s₁)| + |a * (t₂ - t₁)| := abs_add_le _ _
      _ = (1 - a) * |s₂ - s₁| + a * |t₂ - t₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ha1), abs_of_nonneg ha0]
      _ ≤ 1 * |s₂ - s₁| + 1 * |t₂ - t₁| := by
          refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
      _ = |t₂ - t₁| + |s₂ - s₁| := by ring
  have hst := stoneStepChain_refInvSqrt_sub_le_of_var hfam (f₁ := f₁) (f₂ := f₂) (K := N)
    (η₁ := (t₁ - s₁) / (N : ℝ)) (η₂ := (t₂ - s₂) / (N : ℝ))
    (abs_nonneg (t₁ - s₁)) (abs_nonneg (t₂ - s₂)) (by positivity) hmem₁ hmem₂ hvar₁ hvar₂ hdiff u
  refine hst.trans ?_
  have h1_le : |t₁ - s₁| ≤ 2 * T :=
    abs_le.2 ⟨by linarith [ht₁.1, hs₁.2], by linarith [ht₁.2, hs₁.1]⟩
  have h2_le : |t₂ - s₂| ≤ 2 * T :=
    abs_le.2 ⟨by linarith [ht₂.1, hs₂.2], by linarith [ht₂.2, hs₂.1]⟩
  have hexp_le : Real.exp ((L / (2 * c₁)) * (|t₁ - s₁| + |t₂ - s₂|)) ≤
      Real.exp ((L / c₁) * (2 * T)) := Real.exp_le_exp.2 <| by
    rw [show (L / c₁) * (2 * T) = (L / (2 * c₁)) * (2 * T + 2 * T) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le) (by positivity)
  have hN_eta1 : (N : ℝ) * |(t₁ - s₁) / (N : ℝ)| ≤ 2 * T := by
    rw [abs_div, abs_of_pos hNpos, mul_div_cancel₀ _ hNpos.ne']; exact h1_le
  have hN_eta2 : (N : ℝ) * |(t₂ - s₂) / (N : ℝ) - (t₁ - s₁) / (N : ℝ)| ≤ |t₂ - t₁| + |s₂ - s₁| := by
    rw [← sub_div, abs_div, abs_of_pos hNpos, mul_div_cancel₀ _ hNpos.ne',
      show (t₂ - s₂) - (t₁ - s₁) = (t₂ - t₁) - (s₂ - s₁) by ring]
    exact abs_sub _ _
  calc (N : ℝ) * ((c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t₁ - s₁| + |t₂ - s₂|)) *
        (L * (|t₂ - t₁| + |s₂ - s₁|) * |(t₁ - s₁) / (N : ℝ)| +
          (c₂ + μ) * |(t₂ - s₂) / (N : ℝ) - (t₁ - s₁) / (N : ℝ)|)) *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖
      = (c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (|t₁ - s₁| + |t₂ - s₂|)) *
          (L * (|t₂ - t₁| + |s₂ - s₁|) * ((N : ℝ) * |(t₁ - s₁) / (N : ℝ)|) +
            (c₂ + μ) * ((N : ℝ) * |(t₂ - s₂) / (N : ℝ) - (t₁ - s₁) / (N : ℝ)|)) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by ring
    _ ≤ (c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) *
          (L * (|t₂ - t₁| + |s₂ - s₁|) * (2 * T) + (c₂ + μ) * (|t₂ - t₁| + |s₂ - s₁|)) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by gcongr
    _ = ((c₂ / c₁) ^ 2 * Real.exp ((L / c₁) * (2 * T)) * (L * (2 * T) + c₂ + μ)) *
          (|t₂ - t₁| + |s₂ - s₁|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by ring

/-- Identification of the `j`-th prefix of `piecewiseStone H_fam t s N` with
`piecewiseStone H_fam (s + j / N * (t - s)) s j`. -/
theorem piecewiseStone_step_prefix_eq (H_fam : ℝ → H →ₗ.[ℂ] H) (t s : ℝ) {N j : ℕ}
    (hN : N ≠ 0) (hj0 : j ≠ 0) :
    stoneStepChain H_fam (fun i ↦ s + ((i : ℝ) / (N : ℝ)) * (t - s)) ((t - s) / (N : ℝ)) j =
      piecewiseStone H_fam (s + ((j : ℝ) / (N : ℝ)) * (t - s)) s j := by
  rw [piecewiseStone_of_ne_zero _ _ _ hj0]
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hjpos : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj0
  have heta : (s + ((j : ℝ) / (N : ℝ)) * (t - s) - s) / (j : ℝ) = (t - s) / (N : ℝ) := by
    field_simp [hNpos, hjpos]; ring
  rw [heta]
  refine stoneStepChain_congr H_fam _ fun i _ ↦ ?_
  field_simp [hNpos, hjpos]; ring

/-- Telescoping integral representation of `⟪v, (piecewiseStone H_fam t s N - 1) w⟫_ℂ` on `Q`. -/
theorem inner_piecewiseStone_sub_one_eq_sum
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) {N : ℕ} (hN : N ≠ 0)
    (v w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ⟪(v : H), (piecewiseStone H_fam t s N - 1) (w : H)⟫_ℂ =
      -Complex.I * ∑ j : Fin N, ∫ θ in (0 : ℝ)..((t - s) / (N : ℝ)),
        let τ := s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s)
        let hτ : τ ∈ Icc (-T) T := affine_mem_Icc ht hs (by positivity)
          (div_le_one_of_le₀ (by exact_mod_cast j.isLt.le) (Nat.cast_nonneg N))
        let Ujw : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
          ⟨piecewiseStone H_fam τ s j (w : H), (piecewiseStone_mem_form hfam hτ hs j w).1⟩
        formQuadForm hT₀ hT₀_nn H_fam μ τ (hfam.hsa τ hτ) (hfam.hnn τ hτ) (hfam.hdom τ hτ)
          v ⟨stoneStep H_fam τ θ (Ujw : H), (stoneStep_mem_form hfam hτ θ Ujw.2).1⟩ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set f : ℕ → ℝ := fun j ↦ s + ((j : ℝ) / (N : ℝ)) * (t - s)
  set δ : ℝ := (t - s) / (N : ℝ)
  have hf_mem : ∀ j < N, f j ∈ Icc (-T) T := fun j hj ↦ affine_mem_Icc ht hs (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le)
  have hf_var : ∑ j ∈ Finset.range (N - 1), |f (j + 1) - f j| ≤ |t - s| :=
    sum_abs_sub_affine_le (fun a b hab ↦ div_le_div_of_nonneg_right (by exact_mod_cast hab)
      hNpos.le) (by simp) fun j hj ↦ div_le_one_of_le₀ (by exact_mod_cast hj.le) hNpos.le
  let term (j : ℕ) (hj : j < N) : ℂ :=
    let hfj := hf_mem j hj
    let uj : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
      ⟨stoneStepChain H_fam f δ j (w : H),
        (stoneStepChain_rpow_bound hfam (abs_nonneg _) (K := j) (η := δ)
          (fun i hi ↦ hf_mem i (by omega))
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ abs_nonneg _).trans hf_var) w).1⟩
    ∫ θ in (0 : ℝ)..δ, formQuadForm hT₀ hT₀_nn H_fam μ (f j) (hfam.hsa _ hfj)
      (hfam.hnn _ hfj) (hfam.hdom _ hfj) v
      ⟨stoneStep H_fam (f j) θ (uj : H), (stoneStep_mem_form hfam hfj θ uj.2).1⟩
  have htel : ∀ k (hk : k ≤ N),
      ⟪(v : H), (stoneStepChain H_fam f δ k - 1) (w : H)⟫_ℂ =
        -Complex.I * ∑ j ∈ Finset.range k,
          if hj : j < N then term j hj else 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ j ih =>
        have hjN : j < N := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_succ_le hk)
        have hstep_split :
            (stoneStepChain H_fam f δ (j + 1) - 1) (w : H) =
              (stoneStep H_fam (f j) δ - 1) (stoneStepChain H_fam f δ j (w : H)) +
                (stoneStepChain H_fam f δ j - 1) (w : H) := by
          simp only [_root_.sub_apply, stoneStepChain_succ, ContinuousLinearMap.comp_apply,
            one_apply_eq_self]
          abel
        rw [hstep_split, inner_add_right, ih']
        have hmem_j := (stoneStepChain_rpow_bound hfam (abs_nonneg _) (K := j) (η := δ)
          (fun i hi ↦ hf_mem i (by omega))
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ abs_nonneg _).trans hf_var) w).1
        have h1 := (stoneStep_sub_one_inner hfam (hf_mem j hjN) δ v
          ⟨stoneStepChain H_fam f δ j (w : H), hmem_j⟩).1
        rw [h1, Finset.sum_range_succ, dite_eq_left hjN, mul_add]; ring
  have hN_eq := htel N le_rfl
  rw [← piecewiseStone_of_ne_zero _ _ _ hN] at hN_eq
  rw [hN_eq]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < N then term j hj else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left j.isLt]
  dsimp only [term, f, δ]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hpref : stoneStepChain H_fam (fun i ↦ s + ((i : ℝ) / (N : ℝ)) * (t - s))
      ((t - s) / (N : ℝ)) (j : ℕ) (w : H) =
      piecewiseStone H_fam (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s)) s (j : ℕ) (w : H) := by
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0]
    · rw [piecewiseStone_step_prefix_eq H_fam t s hN hj0]
  exact congrArg (fun u' : (refFormHalf T₀ hT₀ hT₀_nn).domain ↦
    formQuadForm hT₀ hT₀_nn H_fam μ _ _ _ _ v u')
    (Subtype.ext (congrArg (stoneStep H_fam (s + (((j : ℕ) : ℝ) / (N : ℝ)) * (t - s)) θ)
      hpref))

end PiecewiseStone

end LinearPMap

end
