/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Nonarchimedean.SmallDivisor

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ultrametric Herman–Yoccoz–Siegel Linearization Theorem

This module proves the **unconditional ultrametric Herman–Yoccoz–Siegel linearization theorem** in
arbitrary finite dimension over any complete ultrametric normed field $K$: if an eigenvalue tuple
$\lambda : \iota \to K$ satisfies a Siegel–Diophantine bound
$\|\lambda^m - \lambda_j\| > C |m|^{-\alpha}$ (`Dynamics.SatisfiesSiegelBoundWith eig C α`), then
for **every** formal power series map $f : \iota \to K[[X_i]]$ tangent to $\mathrm{diag}(\lambda)$
whose nonlinear coefficients satisfy a Cauchy bound
$\|\mathrm{coeff}_e(f_j - \lambda_j X_j)\| \le M B^{\deg(e)}$ ($\deg(e) \ge 2$), the canonical
normalized formal linearizer `Dynamics.formalLinearizer eig f` has strictly positive radius of
convergence — with **no** auxiliary growth assumption on `formalLinearizer`, and **no**
restriction on $\|\lambda_i\|$ (holding on unit spheres, contracting spheres, expanding spheres,
and mixed-norm tuples alike).

## Main declarations

- `Dynamics.SatisfiesSiegelBoundWith.exists_coeff_bound_formalLinearizer_of_ultrametric`:
  explicit geometric growth bound $\|\mathrm{coeff}_d(\mathrm{formalLinearizer}\,\lambda\,f\,j)\|
  \le R^{\deg(d)}$ for an explicit constant $R > 0$ depending only on $\lambda, C, \alpha, M, B$.
- `Dynamics.SatisfiesSiegelBoundWith.exists_radius_summable_eval_formalLinearizer_of_ultrametric`:
  unconditional open-polydisc summability of `formalLinearizer eig f` on $\|x_i\| < r$ ($r > 0$)
  over any complete ultrametric normed field $K$.
- `Dynamics.SatisfiesSiegelCondition.exists_radius_summable_eval_formalLinearizer_of_ultrametric`:
  intrinsic Siegel-condition wrapper (`SatisfiesSiegelCondition eig`).

## Proof method (Ultrametric Tree-Counting / Siegel–Herman–Yoccoz)

1. **Exact small-divisor separation (`norm_resonanceDenom_gap_of_ultrametric_siegel`)**: when
   $m_2 \le m_1$ with $\delta = m_1 - m_2 \neq 0$ and
   $\|\Delta_{m_1, j}(\lambda)\|, \|\Delta_{m_2, j}(\lambda)\| < \min(\|\lambda_j\|, 2^{-r})$,
   the ultrametric equality forces $\|\lambda^\delta\| = 1$, and
   $\Delta_{\delta + e_j, j}(\lambda) = \Delta_{m_1, j}(\lambda) -
   \lambda^\delta \Delta_{m_2, j}(\lambda)$
   gives $|m_1| - |m_2| \ge N_r := \lfloor (C \cdot 2^r)^{1/\alpha} \rfloor$.
2. **Siegel–Brjuno tree counting (`countNodes_le_two_mul_deg_div`)**: on any finite derivation tree
   $T$ of degree $|d|$, strong structural induction bounds the number of scale-$r$ bad nodes of
   coordinate $i$ by $\max(0, \lfloor 2 |d| / N_r \rfloor - 1) \le 2 |d| / N_r$.
3. **Ultrametric tree-maxima bound (`exists_tree_norm_coeff_formalLinearizer_le`)**: the
   ultrametric inequality bounds $\|\mathrm{coeff}_d(h_j)\|$ by the supremum over valid trees
   (with zero Catalan factor), and $\sum_{r \ge r_0} N_r^{-1} < \infty$ bounds every tree weight
   by $R^{|d|}$.
-/

@[expose] public section

open scoped BigOperators

namespace Dynamics

/-! ### 1. Automatic Nonvanishing and Exact Ultrametric Small-Divisor Separation -/

section SmallDivisorSeparation

variable {ι K : Type*} [Fintype ι] [NormedField K]

private lemma eig_ne_zero_of_siegel {eig : ι → K} {C α : ℝ}
    (hS : SatisfiesSiegelBoundWith eig C α) (j : ι) : eig j ≠ 0 := by
  classical
  intro hj
  let m : ι → ℕ := fun i ↦ if i = j then 2 else 0
  have hm : 2 ≤ multiIndexDegree m := by simp [multiIndexDegree_def, m]
  apply hS.resonanceDenom_ne_zero hm j
  rw [resonanceDenom_def, multiIndexMonomial_def, hj, sub_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [m, hj])

private noncomputable def hyScale (C α : ℝ) (r : ℕ) : ℕ :=
  Nat.floor ((C * (2 : ℝ) ^ r) ^ (1 / α))

private lemma hyScale_le_degree_of_norm_le {eig : ι → K} {C α : ℝ}
    (hS : SatisfiesSiegelBoundWith eig C α) {m : ι → ℕ} {j : ι}
    (hm : 2 ≤ multiIndexDegree m) {r : ℕ}
    (hnorm : ‖resonanceDenom eig m j‖ ≤ ((2 : ℝ) ^ r)⁻¹) :
    hyScale C α r ≤ multiIndexDegree m := by
  have hlt : C * (multiIndexDegree m : ℝ) ^ (-α) < ((2 : ℝ) ^ r)⁻¹ :=
    lt_of_lt_of_le (hS.2.2 m hm j) hnorm
  have hm_pos : (0 : ℝ) < (multiIndexDegree m : ℝ) := by
    exact_mod_cast (by omega : 0 < multiIndexDegree m)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hC2_pos : 0 < C * (2 : ℝ) ^ r := mul_pos hS.1 h2_pos
  have hpow : C * (2 : ℝ) ^ r < (multiIndexDegree m : ℝ) ^ α := by
    have h1 := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hm_pos α)
    rw [mul_assoc, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h1
    have h2 := mul_lt_mul_of_pos_right h1 h2_pos
    have hrhs : ((2 : ℝ) ^ r)⁻¹ * (multiIndexDegree m : ℝ) ^ α * (2 : ℝ) ^ r =
        (multiIndexDegree m : ℝ) ^ α := by
      rw [mul_comm (((2 : ℝ) ^ r)⁻¹), mul_assoc, inv_mul_cancel₀ h2_pos.ne', mul_one]
    rwa [hrhs] at h2
  have hrpow : (C * (2 : ℝ) ^ r) ^ (1 / α) < (multiIndexDegree m : ℝ) := by
    have h := Real.rpow_lt_rpow hC2_pos.le hpow (one_div_pos.mpr hS.2.1)
    rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hS.2.1.ne', Real.rpow_one] at h
  exact ((Nat.floor_lt (Real.rpow_nonneg hC2_pos.le _)).mpr hrpow).le

private lemma exists_r0_and_scale_sum_bound {eig : ι → K} {C α : ℝ}
    (hS : SatisfiesSiegelBoundWith eig C α) :
    ∃ r₀ : ℕ,
      (∀ j : ι, ((2 : ℝ) ^ r₀)⁻¹ < ‖eig j‖) ∧
      (∀ s : ℕ, 1 ≤ hyScale C α (r₀ + s)) ∧
      (∀ S : ℕ, ∑ s ∈ Finset.range S, ((hyScale C α (r₀ + s) : ℝ))⁻¹ ≤
        2 / (1 - (2 : ℝ) ^ (-(1 / α)))) := by
  have hC : 0 < C := hS.1
  have hα : 0 < α := hS.2.1
  have hr1 : ∃ r₁ : ℕ, ∀ j : ι, ((2 : ℝ) ^ r₁)⁻¹ < ‖eig j‖ := by
    by_cases hne : Nonempty ι
    · obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun j : ι ↦ ‖eig j‖)
        Finset.univ_nonempty
      have hmin_pos : 0 < ‖eig j₀‖ := norm_pos_iff.mpr (eig_ne_zero_of_siegel hS j₀)
      obtain ⟨r₁, hr₁⟩ := exists_pow_lt_of_lt_one hmin_pos (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨r₁, fun j ↦ ?_⟩
      rw [← inv_pow]
      exact lt_of_lt_of_le hr₁ (hj₀_min j (Finset.mem_univ j))
    · exact ⟨0, fun j ↦ (hne ⟨j⟩).elim⟩
  obtain ⟨r₁, hr₁⟩ := hr1
  have hr2 : ∃ r₂ : ℕ, (2 : ℝ) ^ α ≤ C * (2 : ℝ) ^ r₂ := by
    obtain ⟨r₂, hr₂⟩ := exists_nat_gt ((2 : ℝ) ^ α / C)
    refine ⟨r₂, ?_⟩
    have hlt : (2 : ℝ) ^ α < C * (r₂ : ℝ) := by
      have h' := (div_lt_iff₀ hC).mp hr₂; rwa [mul_comm] at h'
    have hr_le : (r₂ : ℝ) ≤ (2 : ℝ) ^ r₂ := by exact_mod_cast (Nat.lt_two_pow_self (n := r₂)).le
    exact hlt.le.trans (mul_le_mul_of_nonneg_left hr_le hC.le)
  obtain ⟨r₂, hr₂⟩ := hr2
  set r₀ : ℕ := max r₁ r₂
  have hsmall : ∀ j : ι, ((2 : ℝ) ^ r₀)⁻¹ < ‖eig j‖ := fun j ↦
    lt_of_le_of_lt (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (le_max_left _ _)))
      (hr₁ j)
  have hbase : (2 : ℝ) ^ α ≤ C * (2 : ℝ) ^ r₀ :=
    hr₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (le_max_right _ _)) hC.le)
  have hscale_ge : ∀ s : ℕ, (2 : ℝ) * ((2 : ℝ) ^ (1 / α)) ^ s ≤
      (C * (2 : ℝ) ^ (r₀ + s)) ^ (1 / α) := fun s ↦ by
    have h1 : (2 : ℝ) ^ α * (2 : ℝ) ^ s ≤ C * (2 : ℝ) ^ (r₀ + s) := by
      rw [pow_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hbase (by positivity)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hα).le
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one,
      ← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_mul (by positivity),
      mul_comm (s : ℝ) (1 / α), Real.rpow_mul (by positivity), Real.rpow_natCast] at h2
    exact h2
  have hscale_floor : ∀ s : ℕ, ((2 : ℝ) ^ (1 / α)) ^ s ≤ (hyScale C α (r₀ + s) : ℝ) ∧
      1 ≤ hyScale C α (r₀ + s) := fun s ↦ by
    set x := (C * (2 : ℝ) ^ (r₀ + s)) ^ (1 / α)
    have hq_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (1 / α)) ^ s :=
      one_le_pow₀ (Real.one_le_rpow one_le_two (one_div_pos.mpr hα).le)
    have hx_ge : 2 * ((2 : ℝ) ^ (1 / α)) ^ s ≤ x := hscale_ge s
    have hfl_ge : x - 1 ≤ (Nat.floor x : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hle : ((2 : ℝ) ^ (1 / α)) ^ s ≤ (hyScale C α (r₀ + s) : ℝ) := by unfold hyScale; linarith
    exact ⟨hle, by exact_mod_cast hq_ge1.trans hle⟩
  refine ⟨r₀, hsmall, fun s ↦ (hscale_floor s).2, fun S ↦ ?_⟩
  set q : ℝ := (2 : ℝ) ^ (-(1 / α))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (one_div_pos.mpr hα))
  have hterm : ∀ s : ℕ, ((hyScale C α (r₀ + s) : ℝ))⁻¹ ≤ q ^ s := fun s ↦ by
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (1 / α)) ^ s) (hscale_floor s).1
    refine hinv.trans_eq ?_
    rw [← inv_pow, ← Real.rpow_neg zero_le_two]
  calc ∑ s ∈ Finset.range S, ((hyScale C α (r₀ + s) : ℝ))⁻¹
    _ ≤ ∑ s ∈ Finset.range S, q ^ s := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (1 - q ^ S) / (1 - q) := by rw [geom_sum_eq hq1.ne S, ← neg_div_neg_eq]; ring
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 S]) (by linarith)
    _ ≤ 2 / (1 - q) := div_le_div_of_nonneg_right (by norm_num) (by linarith)

variable [IsUltrametricDist K]

private lemma norm_resonanceDenom_gap_of_ultrametric_siegel {eig : ι → K} {C α : ℝ}
    (hS : SatisfiesSiegelBoundWith eig C α) {m₁ m₂ : ι → ℕ} {j : ι}
    (hle : ∀ i, m₂ i ≤ m₁ i) (hdiff_pos : 0 < multiIndexDegree m₁ - multiIndexDegree m₂)
    (h1 : ‖resonanceDenom eig m₁ j‖ < ‖eig j‖)
    (h2 : ‖resonanceDenom eig m₂ j‖ < ‖eig j‖) :
    C * ((multiIndexDegree m₁ - multiIndexDegree m₂ + 1 : ℕ) : ℝ) ^ (-α) <
      max ‖resonanceDenom eig m₁ j‖ ‖resonanceDenom eig m₂ j‖ := by
  classical
  have hj_ne : eig j ≠ 0 := eig_ne_zero_of_siegel hS j
  have hmon₁ : ‖multiIndexMonomial eig m₁‖ = ‖eig j‖ := by
    have hlt : ‖multiIndexMonomial eig m₁ - eig j‖ < ‖eig j‖ := by rwa [← resonanceDenom_def]
    rw [show multiIndexMonomial eig m₁ = (multiIndexMonomial eig m₁ - eig j) + eig j by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  have hmon₂ : ‖multiIndexMonomial eig m₂‖ = ‖eig j‖ := by
    have hlt : ‖multiIndexMonomial eig m₂ - eig j‖ < ‖eig j‖ := by rwa [← resonanceDenom_def]
    rw [show multiIndexMonomial eig m₂ = (multiIndexMonomial eig m₂ - eig j) + eig j by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  let δ : ι → ℕ := fun i ↦ m₁ i - m₂ i
  have hm₁_eq : ∀ i, m₁ i = δ i + m₂ i := fun i ↦ (Nat.sub_add_cancel (hle i)).symm
  have hdegδ : multiIndexDegree δ = multiIndexDegree m₁ - multiIndexDegree m₂ := by
    have hsum : multiIndexDegree m₁ = multiIndexDegree δ + multiIndexDegree m₂ := by
      simp only [multiIndexDegree_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hm₁_eq i
    omega
  have hmon_mul : multiIndexMonomial eig m₁ =
      multiIndexMonomial eig δ * multiIndexMonomial eig m₂ := by
    simp only [multiIndexMonomial_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, hm₁_eq i]
  have hnorm_δ : ‖multiIndexMonomial eig δ‖ = 1 := by
    have hmul : ‖multiIndexMonomial eig δ‖ * ‖eig j‖ = ‖eig j‖ := by
      calc ‖multiIndexMonomial eig δ‖ * ‖eig j‖
        _ = ‖multiIndexMonomial eig δ‖ * ‖multiIndexMonomial eig m₂‖ := by rw [hmon₂]
        _ = ‖multiIndexMonomial eig δ * multiIndexMonomial eig m₂‖ := (norm_mul _ _).symm
        _ = ‖multiIndexMonomial eig m₁‖ := by rw [hmon_mul]
        _ = ‖eig j‖ := hmon₁
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hj_ne) (by simpa using hmul)
  let m' : ι → ℕ := fun i ↦ δ i + if i = j then 1 else 0
  have hm'_deg : multiIndexDegree m' = multiIndexDegree δ + 1 := by
    simp only [multiIndexDegree_def, m', Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hm'_ge2 : 2 ≤ multiIndexDegree m' := by omega
  have hmon_m' : multiIndexMonomial eig m' = multiIndexMonomial eig δ * eig j := by
    simp only [multiIndexMonomial_def, m', pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  have hsub_id : resonanceDenom eig m' j =
      resonanceDenom eig m₁ j - multiIndexMonomial eig δ * resonanceDenom eig m₂ j := by
    rw [resonanceDenom_def, resonanceDenom_def, resonanceDenom_def, hmon_m', hmon_mul]; ring
  have hnorm_le : ‖resonanceDenom eig m' j‖ ≤
      max ‖resonanceDenom eig m₁ j‖ ‖resonanceDenom eig m₂ j‖ := by
    rw [hsub_id, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg, norm_mul, hnorm_δ, one_mul]
  have hSiegel := hS.2.2 m' hm'_ge2 j
  rw [hm'_deg, hdegδ] at hSiegel
  exact lt_of_lt_of_le hSiegel hnorm_le

private lemma hyScale_le_sub_of_norm_le {eig : ι → K} {C α : ℝ}
    (hS : SatisfiesSiegelBoundWith eig C α) {m₁ m₂ : ι → ℕ} {j : ι}
    (hle : ∀ i, m₂ i ≤ m₁ i) (hdiff_pos : 0 < multiIndexDegree m₁ - multiIndexDegree m₂) {r : ℕ}
    (h1 : ‖resonanceDenom eig m₁ j‖ ≤ ((2 : ℝ) ^ r)⁻¹)
    (h2 : ‖resonanceDenom eig m₂ j‖ ≤ ((2 : ℝ) ^ r)⁻¹)
    (hsmall : ((2 : ℝ) ^ r)⁻¹ < ‖eig j‖) :
    hyScale C α r ≤ multiIndexDegree m₁ - multiIndexDegree m₂ := by
  have hgap := norm_resonanceDenom_gap_of_ultrametric_siegel hS hle hdiff_pos
    (lt_of_le_of_lt h1 hsmall) (lt_of_le_of_lt h2 hsmall)
  have hlt : C * ((multiIndexDegree m₁ - multiIndexDegree m₂ + 1 : ℕ) : ℝ) ^ (-α) <
      ((2 : ℝ) ^ r)⁻¹ := lt_of_lt_of_le hgap (max_le h1 h2)
  set N : ℕ := multiIndexDegree m₁ - multiIndexDegree m₂
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hC2_pos : 0 < C * (2 : ℝ) ^ r := mul_pos hS.1 h2_pos
  have hpow : C * (2 : ℝ) ^ r < ((N + 1 : ℕ) : ℝ) ^ α := by
    have h1' := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hN1_pos α)
    rw [mul_assoc, ← Real.rpow_add hN1_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h1'
    have h2' := mul_lt_mul_of_pos_right h1' h2_pos
    have hrhs : ((2 : ℝ) ^ r)⁻¹ * ((N + 1 : ℕ) : ℝ) ^ α * (2 : ℝ) ^ r =
        ((N + 1 : ℕ) : ℝ) ^ α := by
      rw [mul_comm (((2 : ℝ) ^ r)⁻¹), mul_assoc, inv_mul_cancel₀ h2_pos.ne', mul_one]
    rwa [hrhs] at h2'
  have hrpow : (C * (2 : ℝ) ^ r) ^ (1 / α) < ((N + 1 : ℕ) : ℝ) := by
    have h := Real.rpow_lt_rpow hC2_pos.le hpow (one_div_pos.mpr hS.2.1)
    rwa [← Real.rpow_mul hN1_pos.le, mul_one_div_cancel hS.2.1.ne', Real.rpow_one] at h
  have hfl : hyScale C α r < N + 1 := (Nat.floor_lt (Real.rpow_nonneg hC2_pos.le _)).mpr hrpow
  omega

end SmallDivisorSeparation

/-! ### 2. Derivation Trees and the Siegel–Brjuno Tree-Counting Lemma -/

/-- A derivation tree for a multi-index $d$ and target coordinate $j$ in the formal linearizer
recursion: either a leaf (`leaf j`, degree $1$, multi-index $e_j$), or an internal node (`node j l`)
whose child list `l` has length $\ge 2$ and encodes the substitution factors. -/
private inductive HYTree (ι : Type*) where
  | leaf (j : ι) : HYTree ι
  | node (j : ι) (children : List (HYTree ι)) : HYTree ι

namespace HYTree

section TreeCombinatorics

variable {ι : Type*}

private def rootCoord : HYTree ι → ι
  | leaf j => j
  | node j _ => j

private noncomputable def multiIndex : HYTree ι → (ι →₀ ℕ)
  | leaf j => Finsupp.single j 1
  | node _ cs => (cs.map multiIndex).sum

private def deg : HYTree ι → ℕ
  | leaf _ => 1
  | node _ cs => (cs.map deg).sum

private def numInternal : HYTree ι → ℕ
  | leaf _ => 0
  | node _ cs => 1 + (cs.map numInternal).sum

private def sumArity : HYTree ι → ℕ
  | leaf _ => 0
  | node _ cs => cs.length + (cs.map sumArity).sum

/-- Every internal node has at least $2$ children. -/
private def IsValid : HYTree ι → Prop
  | leaf _ => True
  | node _ cs => 2 ≤ cs.length ∧ ∀ t ∈ cs, IsValid t

@[simp]
private lemma isValid_leaf (j : ι) : (leaf j).IsValid ↔ True := by rw [IsValid]

@[simp]
private lemma isValid_node (j : ι) (cs : List (HYTree ι)) :
    (node j cs).IsValid ↔ 2 ≤ cs.length ∧ ∀ t ∈ cs, t.IsValid := by rw [IsValid]

private lemma sizeOf_lt_node_of_mem {j : ι} {cs : List (HYTree ι)} {c : HYTree ι} (hc : c ∈ cs) :
    sizeOf c < sizeOf (node j cs) := by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
  simp only [node.sizeOf_spec]; omega

private lemma deg_eq_multiIndex_degree : ∀ t : HYTree ι, t.deg = t.multiIndex.degree
  | leaf j => by simp [deg, multiIndex]
  | node j cs => by
    simp only [deg, multiIndex]
    have hrec : ∀ c ∈ cs, c.deg = c.multiIndex.degree := fun c hc ↦
      deg_eq_multiIndex_degree c
    have hlist : ∀ l : List (HYTree ι), (∀ c ∈ l, c.deg = c.multiIndex.degree) →
        (l.map deg).sum = (l.map multiIndex).sum.degree := by
      intro l hl
      induction l with
      | nil => simp
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, map_add]
        rw [hl a List.mem_cons_self, ih fun c hc ↦ hl c (List.mem_cons_of_mem a hc)]
    exact hlist cs hrec
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma deg_pos : ∀ t : HYTree ι, t.IsValid → 1 ≤ t.deg
  | leaf _, _ => by simp [deg]
  | node _ [], hvalid => by rw [isValid_node] at hvalid; simp at hvalid
  | node j (a :: l), hvalid => by
    rw [isValid_node] at hvalid
    simp only [deg, List.map_cons, List.sum_cons]
    have ha := deg_pos a (hvalid.2 a List.mem_cons_self)
    omega
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem List.mem_cons_self

private lemma numInternal_and_sumArity :
    ∀ t : HYTree ι, t.IsValid →
      t.numInternal + 1 ≤ t.deg ∧ t.sumArity + 1 = t.deg + t.numInternal
  | leaf _, _ => by simp [numInternal, sumArity, deg]
  | node j cs, hvalid => by
    rw [isValid_node] at hvalid
    obtain ⟨hlen, hcs⟩ := hvalid
    have hrec : ∀ c ∈ cs, c.numInternal + 1 ≤ c.deg ∧ c.sumArity + 1 = c.deg + c.numInternal :=
      fun c hc ↦ numInternal_and_sumArity c (hcs c hc)
    have hlist : ∀ l : List (HYTree ι),
        (∀ c ∈ l, c.numInternal + 1 ≤ c.deg ∧ c.sumArity + 1 = c.deg + c.numInternal) →
        (l.map numInternal).sum + l.length ≤ (l.map deg).sum ∧
        (l.map sumArity).sum + l.length = (l.map deg).sum + (l.map numInternal).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a xs ih =>
        have ha := hl a List.mem_cons_self
        have htl := ih fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    obtain ⟨h1, h2⟩ := hlist cs hrec
    simp only [numInternal, sumArity, deg]
    omega
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

/-- Predicate expressing that `sub` is a subtree of `t`. -/
private def IsSubtree (sub : HYTree ι) : HYTree ι → Prop
  | leaf j => sub = leaf j
  | node j cs => sub = node j cs ∨ ∃ c : { c // c ∈ cs }, IsSubtree sub c.1
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem c.2

private lemma isSubtree_leaf {sub : HYTree ι} {j : ι} :
    IsSubtree sub (leaf j) ↔ sub = leaf j := by rw [IsSubtree]

private lemma isSubtree_node {sub : HYTree ι} {j : ι} {cs : List (HYTree ι)} :
    IsSubtree sub (node j cs) ↔ sub = node j cs ∨ ∃ c ∈ cs, IsSubtree sub c := by
  rw [IsSubtree]; simp only [Subtype.exists, exists_prop]

private lemma sizeOf_le_of_isSubtree : ∀ {sub t : HYTree ι}, IsSubtree sub t → sizeOf sub ≤ sizeOf t
  | sub, leaf j, h => by rw [isSubtree_leaf] at h; rw [h]
  | sub, node j cs, h => by
    rw [isSubtree_node] at h
    rcases h with rfl | ⟨c, hc, hsub⟩
    · exact le_rfl
    · exact (sizeOf_le_of_isSubtree hsub).trans (sizeOf_lt_node_of_mem hc).le
termination_by _ t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma isValid_of_isSubtree :
    ∀ {sub t : HYTree ι}, IsSubtree sub t → t.IsValid → sub.IsValid
  | sub, leaf j, h, ht => by rw [isSubtree_leaf] at h; rwa [h]
  | sub, node j cs, h, ht => by
    rw [isSubtree_node] at h
    rw [isValid_node] at ht
    rcases h with rfl | ⟨c, hc, hsub⟩
    · exact (isValid_node j cs).mpr ht
    · exact isValid_of_isSubtree hsub (ht.2 c hc)
termination_by _ t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma multiIndex_le_of_isSubtree :
    ∀ {sub t : HYTree ι}, IsSubtree sub t → ∀ i, sub.multiIndex i ≤ t.multiIndex i
  | sub, leaf j, h, i => by rw [isSubtree_leaf] at h; rw [h]
  | sub, node j cs, h, i => by
    rw [isSubtree_node] at h
    rcases h with rfl | ⟨c, hc, hsub⟩
    · exact le_rfl
    · simp only [multiIndex]
      have h1 := multiIndex_le_of_isSubtree hsub i
      have h2 : c.multiIndex i ≤ (cs.map multiIndex).sum i := by
        clear hsub h1
        induction cs with
        | nil => cases hc
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply]
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact Nat.le_add_right _ _
          · exact (ih hmem).trans (Nat.le_add_left _ _)
      exact h1.trans h2
termination_by _ t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma deg_le_of_isSubtree : ∀ {sub t : HYTree ι}, IsSubtree sub t → sub.deg ≤ t.deg
  | sub, leaf j, h => by rw [isSubtree_leaf] at h; rw [h]
  | sub, node j cs, h => by
    rw [isSubtree_node] at h
    rcases h with rfl | ⟨c, hc, hsub⟩
    · exact le_rfl
    · simp only [deg]
      have h1 := deg_le_of_isSubtree hsub
      have h2 : c.deg ≤ (cs.map deg).sum := by
        clear hsub h1
        induction cs with
        | nil => cases hc
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact Nat.le_add_right _ _
          · exact (ih hmem).trans (Nat.le_add_left _ _)
      exact h1.trans h2
termination_by _ t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma deg_lt_of_mem_children {j : ι} {cs : List (HYTree ι)}
    (hvalid : (node j cs).IsValid) {c : HYTree ι} (hc : c ∈ cs) :
    c.deg < (node j cs).deg := by
  rw [isValid_node] at hvalid
  rcases hvalid with ⟨hlen, hcs⟩
  simp only [deg]
  have hsum : ∀ l : List (HYTree ι), (∀ t ∈ l, 1 ≤ t.deg) → ∀ a ∈ l,
      2 ≤ l.length → a.deg < (l.map deg).sum := by
    intro l hl a ha hl2
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · cases xs with
        | nil => simp at hl2
        | cons y ys =>
          simp only [List.map_cons, List.sum_cons]
          have hy := hl y (List.mem_cons_of_mem a List.mem_cons_self)
          omega
      · have hx := hl x List.mem_cons_self
        have hxs : a.deg ≤ (xs.map deg).sum := by
          have hmem_le : ∀ {l' : List (HYTree ι)}, a ∈ l' → a.deg ≤ (l'.map deg).sum := by
            intro l' hm'
            induction l' with
            | nil => cases hm'
            | cons y ys ih' =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hm' with rfl | hm
              · exact Nat.le_add_right _ _
              · exact (ih' hm).trans (Nat.le_add_left _ _)
          exact hmem_le hmem
        omega
  exact hsum cs (fun t ht ↦ deg_pos t (hcs t ht)) c hc hlen

/-- Count of internal nodes in `t` satisfying predicate `P : (ι →₀ ℕ) → ι → Prop`. -/
private noncomputable def countNodes (P : (ι →₀ ℕ) → ι → Prop) : HYTree ι → ℕ
  | leaf _ => 0
  | node j cs => by
      classical
      exact (if P (node j cs).multiIndex j then 1 else 0) + (cs.map (countNodes P)).sum

private def siegelPhi (N k : ℕ) : ℕ :=
  if k < N then 0 else 2 * k / N - 1

private lemma siegelPhi_mono (N : ℕ) {a b : ℕ} (h : a ≤ b) :
    siegelPhi N a ≤ siegelPhi N b := by
  unfold siegelPhi
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) 1

private lemma sum_div_le_div_sum {N : ℕ} (l : List ℕ) :
    (l.map (fun x ↦ x / N)).sum ≤ l.sum / N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · induction l with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : a / N + xs.sum / N ≤ (a + xs.sum) / N := Nat.div_add_div_le_add_div
      omega

/-- **Siegel–Brjuno Tree-Counting Lemma** (for a fixed coordinate $j_0 \in \iota$ and threshold
$N \ge 1$): if every bad node satisfies `N ≤ d.degree`, and every pair of bad nodes with
$d_2 \le d_1$ and $0 < |d_1| - |d_2|$ satisfies `N ≤ |d_1| - |d_2|`, then the number of bad
internal nodes in any valid tree `t` is at most `siegelPhi N t.deg` (with the stronger dichotomy
used in the induction). -/
private lemma countNodes_le_siegelPhi_aux {P : (ι →₀ ℕ) → ι → Prop} {N : ℕ} (hN : 1 ≤ N)
    (hmin : ∀ d j, P d j → N ≤ d.degree)
    (hgap : ∀ d₁ d₂ j₁ j₂, P d₁ j₁ → P d₂ j₂ →
      (∀ i, d₂ i ≤ d₁ i) → 0 < d₁.degree - d₂.degree → N ≤ d₁.degree - d₂.degree) :
    ∀ t : HYTree ι, t.IsValid →
      t.countNodes P ≤ siegelPhi N t.deg ∧
        (0 < t.countNodes P →
          t.countNodes P + 1 ≤ siegelPhi N t.deg ∨
            ∃ v : HYTree ι, IsSubtree v t ∧ P v.multiIndex v.rootCoord ∧
              t.countNodes P = v.countNodes P)
  | leaf _, _ => by simp [countNodes]
  | node j cs, hvalid => by
    classical
    rw [isValid_node] at hvalid
    rcases hvalid with ⟨hlen, hcs⟩
    have hih : ∀ c ∈ cs, c.countNodes P ≤ siegelPhi N c.deg ∧
        (0 < c.countNodes P →
          c.countNodes P + 1 ≤ siegelPhi N c.deg ∨
            ∃ v : HYTree ι, IsSubtree v c ∧ P v.multiIndex v.rootCoord ∧
              c.countNodes P = v.countNodes P) :=
      fun c hc ↦ countNodes_le_siegelPhi_aux hN hmin hgap c (hcs c hc)
    let posCs := cs.filter (fun c ↦ decide (0 < c.countNodes P))
    have hsum_eq : (cs.map (countNodes P)).sum = (posCs.map (countNodes P)).sum := by
      clear hih hlen hcs
      induction cs with
      | nil => simp [posCs]
      | cons a l ih =>
        simp only [posCs, List.filter_cons]
        by_cases ha : 0 < a.countNodes P
        · simp [ha, ih]
        · have ha0 : a.countNodes P = 0 := Nat.eq_zero_of_not_pos ha
          simp [ha0, ih]
    have hpos_mem : ∀ c ∈ posCs, c ∈ cs ∧ 0 < c.countNodes P := fun c hc ↦ by
      have h := List.mem_filter.mp hc
      exact ⟨h.1, of_decide_eq_true h.2⟩
    have hpos_ge_N : ∀ c ∈ posCs, N ≤ c.deg := fun c hc ↦ by
      obtain ⟨hcm, hcpos⟩ := hpos_mem c hc
      have hle := (hih c hcm).1
      by_contra hlt
      have hphi0 : siegelPhi N c.deg = 0 := by simp [siegelPhi, not_le.mp hlt]
      omega
    have hpos_deg_sum : (posCs.map deg).sum ≤ (node j cs).deg := by
      simp only [deg]
      clear hih hlen hcs hsum_eq hpos_mem hpos_ge_N
      induction cs with
      | nil => simp [posCs]
      | cons a l ih =>
        simp only [posCs, List.filter_cons]
        split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
    have hcnt_def : (node j cs).countNodes P =
        (if P (node j cs).multiIndex j then 1 else 0) + (posCs.map (countNodes P)).sum := by
      simp only [countNodes, hsum_eq]
    by_cases h0 : posCs.length = 0
    · have hpos_nil : posCs = [] := List.eq_nil_of_length_eq_zero h0
      rw [hpos_nil, List.map_nil, List.sum_nil, add_zero] at hcnt_def
      by_cases hP : P (node j cs).multiIndex j
      · simp only [hP, ite_true] at hcnt_def
        have hdegN : N ≤ (node j cs).deg := by
          rw [deg_eq_multiIndex_degree]; exact hmin _ _ hP
        have hphi1 : 1 ≤ siegelPhi N (node j cs).deg := by
          simp only [siegelPhi, not_lt.mpr hdegN, ite_false]
          have : 2 ≤ 2 * (node j cs).deg / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        refine ⟨by omega, fun _ ↦ Or.inr ⟨node j cs, isSubtree_node.mpr (Or.inl rfl), hP, rfl⟩⟩
      · simp only [hP, ite_false] at hcnt_def
        exact ⟨by omega, fun h ↦ by omega⟩
    · by_cases h2 : 2 ≤ posCs.length
      · have hsum_le : (posCs.map (countNodes P)).sum + posCs.length ≤
            2 * (posCs.map deg).sum / N := by
          have h1 : (posCs.map (countNodes P)).sum + posCs.length ≤
              (posCs.map (fun c ↦ 2 * c.deg / N)).sum := by
            have hstep : ∀ l : List (HYTree ι), (∀ c ∈ l, c.countNodes P + 1 ≤ 2 * c.deg / N) →
                (l.map (countNodes P)).sum + l.length ≤ (l.map (fun c ↦ 2 * c.deg / N)).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons a xs ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                have ha := hl a List.mem_cons_self
                have hxs := ih fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
                omega
            refine hstep posCs fun c hc ↦ ?_
            have hle := (hih c (hpos_mem c hc).1).1
            have hcN := hpos_ge_N c hc
            simp only [siegelPhi, not_lt.mpr hcN, ite_false] at hle
            have h2c : 2 ≤ 2 * c.deg / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            omega
          have h2' : (posCs.map (fun c ↦ 2 * c.deg / N)).sum ≤
              ((posCs.map (fun c ↦ 2 * c.deg)).sum) / N := by
            have h := sum_div_le_div_sum (N := N) (posCs.map (fun c ↦ 2 * c.deg))
            rwa [List.map_map] at h
          have h3' : (posCs.map (fun c ↦ 2 * c.deg)).sum = 2 * (posCs.map deg).sum := by
            clear h1 h2' hih hpos_mem hpos_ge_N hpos_deg_sum hcnt_def h0 h2 hsum_eq
            induction posCs with
            | nil => simp
            | cons a xs ih => simp [ih, mul_add]
          rw [h3'] at h2'
          omega
        have hdegN : N ≤ (node j cs).deg := by
          cases hpeq : posCs with
          | nil => simp [hpeq] at h0
          | cons a xs =>
            have haN := hpos_ge_N a (by rw [hpeq]; exact List.mem_cons_self)
            have hale : a.deg ≤ (posCs.map deg).sum := by rw [hpeq]; simp
            omega
        have hphi_eq : siegelPhi N (node j cs).deg = 2 * (node j cs).deg / N - 1 := by
          simp [siegelPhi, not_lt.mpr hdegN]
        have hdiv_le : 2 * (posCs.map deg).sum / N ≤ 2 * (node j cs).deg / N :=
          Nat.div_le_div_right (by omega)
        have hslack : (posCs.map (countNodes P)).sum + 1 ≤ siegelPhi N (node j cs).deg := by omega
        by_cases hP : P (node j cs).multiIndex j
        · simp only [hP, ite_true] at hcnt_def
          exact ⟨by omega, fun _ ↦ Or.inr ⟨node j cs, isSubtree_node.mpr (Or.inl rfl), hP, rfl⟩⟩
        · simp only [hP, ite_false] at hcnt_def
          exact ⟨by omega, fun _ ↦ Or.inl (by omega)⟩
      · have hlen1 : posCs.length = 1 := by omega
        rcases List.length_eq_one_iff.mp hlen1 with ⟨c, hpeq⟩
        have hc_mem : c ∈ cs := (hpos_mem c (by rw [hpeq]; exact List.mem_cons_self)).1
        have hc_pos : 0 < c.countNodes P := (hpos_mem c (by rw [hpeq]; exact List.mem_cons_self)).2
        have hsum_c : (posCs.map (countNodes P)).sum = c.countNodes P := by rw [hpeq]; simp
        rw [hsum_c] at hcnt_def
        have hvalid_node : (node j cs).IsValid := (isValid_node j cs).mpr ⟨hlen, hcs⟩
        have hc_deg_le : c.deg ≤ (node j cs).deg :=
          (deg_lt_of_mem_children hvalid_node hc_mem).le
        have hphi_mono := siegelPhi_mono N hc_deg_le
        obtain ⟨hc_le, hc_dich⟩ := hih c hc_mem
        by_cases hP : P (node j cs).multiIndex j
        · simp only [hP, ite_true] at hcnt_def
          have hbound : (node j cs).countNodes P ≤ siegelPhi N (node j cs).deg := by
            rcases hc_dich hc_pos with hslack | ⟨v, hv_sub, hv_P, hv_cnt⟩
            · omega
            · have hv_sub_root : IsSubtree v (node j cs) :=
                isSubtree_node.mpr (Or.inr ⟨c, hc_mem, hv_sub⟩)
              have hv_deg_lt : v.deg < (node j cs).deg :=
                lt_of_le_of_lt (deg_le_of_isSubtree hv_sub)
                  (deg_lt_of_mem_children hvalid_node hc_mem)
              have hv_gap : N ≤ (node j cs).deg - v.deg := by
                rw [deg_eq_multiIndex_degree, deg_eq_multiIndex_degree]
                exact hgap (node j cs).multiIndex v.multiIndex j v.rootCoord hP hv_P
                  (multiIndex_le_of_isSubtree hv_sub_root)
                  (by rw [← deg_eq_multiIndex_degree, ← deg_eq_multiIndex_degree]; omega)
              have hv_degN : N ≤ v.deg := by
                rw [deg_eq_multiIndex_degree]; exact hmin _ _ hv_P
              have hv_size : sizeOf v < sizeOf (node j cs) :=
                (sizeOf_le_of_isSubtree hv_sub).trans_lt (sizeOf_lt_node_of_mem hc_mem)
              have hv_cnt_le : v.countNodes P ≤ siegelPhi N v.deg :=
                (countNodes_le_siegelPhi_aux hN hmin hgap v
                  (isValid_of_isSubtree hv_sub (hcs c hc_mem))).1
              simp only [siegelPhi, not_lt.mpr hv_degN, ite_false] at hv_cnt_le
              simp only [siegelPhi, not_lt.mpr (by omega : N ≤ (node j cs).deg), ite_false]
              have hdiv_step : 2 * v.deg / N + 2 ≤ 2 * (node j cs).deg / N := by
                have hdiv := Nat.div_le_div_right (c := N)
                  (by omega : 2 * v.deg + 2 * N ≤ 2 * (node j cs).deg)
                rwa [show 2 * v.deg + 2 * N = 2 * v.deg + N * 2 by ring,
                  Nat.add_mul_div_left _ _ (by omega : 0 < N)] at hdiv
              omega
          exact ⟨hbound, fun _ ↦ Or.inr ⟨node j cs, isSubtree_node.mpr (Or.inl rfl), hP, rfl⟩⟩
        · simp only [hP, ite_false, zero_add] at hcnt_def
          refine ⟨by omega, fun _ ↦ ?_⟩
          rcases hc_dich hc_pos with hslack | ⟨v, hv_sub, hv_P, hv_cnt⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨v, isSubtree_node.mpr (Or.inr ⟨c, hc_mem, hv_sub⟩), hv_P, by omega⟩
termination_by t _ => sizeOf t
decreasing_by
  · exact sizeOf_lt_node_of_mem hc
  · exact hv_size

private lemma countNodes_le_two_mul_deg_div {P : (ι →₀ ℕ) → ι → Prop} {N : ℕ} (hN : 1 ≤ N)
    (hmin : ∀ d j, P d j → N ≤ d.degree)
    (hgap : ∀ d₁ d₂ j₁ j₂, P d₁ j₁ → P d₂ j₂ →
      (∀ i, d₂ i ≤ d₁ i) → 0 < d₁.degree - d₂.degree → N ≤ d₁.degree - d₂.degree)
    {t : HYTree ι} (hvalid : t.IsValid) :
    t.countNodes P ≤ 2 * t.deg / N := by
  have h := (countNodes_le_siegelPhi_aux hN hmin hgap t hvalid).1
  unfold siegelPhi at h
  split_ifs at h
  · exact h.trans (Nat.zero_le _)
  · exact h.trans (Nat.sub_le _ _)

end TreeCombinatorics

/-! ### 3. Ultrametric Tree-Weight Bound for `formalLinearizer` -/

section TreeWeights

variable {ι K : Type*} [Fintype ι] [NormedField K]

/-- Tree weight: product of $M B^{\text{arity}(v)} \|\Delta_{d(v), j(v)}^{-1}\|$ over all internal
nodes $v$ of `t`. -/
private noncomputable def weight (eig : ι → K) (M B : ℝ) : HYTree ι → ℝ
  | leaf _ => 1
  | node j cs =>
      M * B ^ cs.length * ‖(resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j)⁻¹‖ *
        (cs.map (weight eig M B)).prod

private lemma weight_nonneg (eig : ι → K) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∀ t : HYTree ι, 0 ≤ t.weight eig M B
  | leaf _ => by simp [weight]
  | node _ cs => by
    simp only [weight]
    refine mul_nonneg (mul_nonneg (mul_nonneg hM (pow_nonneg hB _)) (norm_nonneg _)) ?_
    exact List.prod_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact weight_nonneg eig hM hB c
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

/-- Ultrametric tree realization of `formalLinearizer`: for every degree $k \ge 1$, coordinate $j$,
and multi-index $d$ of degree $k$, either `coeff d (formalLinearizer eig f j) = 0`, or there
exists a valid derivation tree `t` with `t.rootCoord = j`, `t.multiIndex = d`, and
`‖coeff d (formalLinearizer eig f j)‖ ≤ t.weight eig M B`. -/
private theorem exists_tree_norm_coeff_formalLinearizer_le [IsUltrametricDist K] {eig : ι → K}
    (hnonres : IsNonResonant eig) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f]
    (hf : ∀ (j : ι) (e : ι →₀ ℕ), 2 ≤ e.degree →
      ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (j : ι) (d : ι →₀ ℕ), d.degree = k →
      MvPowerSeries.coeff d (formalLinearizer eig f j) = 0 ∨
        ∃ t : HYTree ι, t.IsValid ∧ t.rootCoord = j ∧ t.multiIndex = d ∧
          ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤ t.weight eig M B := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 j d hd
    by_cases hk2 : k < 2
    · rw [coeff_formalLinearizer_of_lt_two eig f j (by omega), MvPowerSeries.coeff_X]
      split_ifs with heq
      · subst heq
        exact Or.inr ⟨leaf j, (isValid_leaf j).mpr trivial, rfl, by simp [multiIndex],
          by simp [weight]⟩
      · exact Or.inl rfl
    · have hd2 : 2 ≤ d.degree := by omega
      rw [hnonres.coeff_formalLinearizer_of_two_le f j hd2]
      by_cases h0 : (resonanceDenom eig (fun i ↦ d i) j)⁻¹ *
          MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
            (nonlinearPart eig f j)) = 0
      · exact Or.inl h0
      · right
        have hsubst_ne : MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
            (nonlinearPart eig f j)) ≠ 0 := right_ne_zero_of_mul h0
        let S : Finset (ι →₀ ℕ) :=
          ((Finset.univ : Finset ι).pi fun _ : ι ↦ Finset.Iic d.degree).image
            (fun g ↦ Finsupp.equivFunOnFinite.symm fun i ↦ g i (Finset.mem_univ i))
        have hpow0 : ∀ (a : ι) (r : ℕ) (c : ι →₀ ℕ), c.degree < r →
            MvPowerSeries.coeff c (formalLinearizer eig f a ^ r) = 0 := by
          intro a r
          induction r with
          | zero => intro _ hc; simp at hc
          | succ r ihr =>
            intro c hc
            rw [pow_succ, MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hdegq : q.1.degree + q.2.degree = c.degree := by
              rw [← map_add, Finset.mem_antidiagonal.mp hq]
            by_cases hq2 : q.2.degree = 0
            · rw [(Finsupp.degree_eq_zero_iff q.2).mp hq2,
                MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
                IsTangentToIdentity.constantCoeff_eq_zero, mul_zero]
            · rw [ihr q.1 (by omega), zero_mul]
        have hzero_prod : ∀ (e : ι →₀ ℕ) (s : Finset ι) (d' : ι →₀ ℕ),
            d'.degree < ∑ i ∈ s, e i →
            MvPowerSeries.coeff d' (∏ i ∈ s, formalLinearizer eig f i ^ e i) = 0 := by
          intro e s
          induction s using Finset.induction_on with
          | empty => intro _ h; simp at h
          | @insert a s ha ihs =>
            intro d' hd'
            rw [Finset.sum_insert ha] at hd'
            rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hdegp : p.1.degree + p.2.degree = d'.degree := by
              rw [← map_add, Finset.mem_antidiagonal.mp hp]
            by_cases h1 : p.1.degree < e a
            · rw [hpow0 a (e a) p.1 h1, zero_mul]
            · rw [ihs p.2 (by omega), mul_zero]
        have hsupp : Function.support (fun e : ι →₀ ℕ ↦
            MvPowerSeries.coeff e (nonlinearPart eig f j) •
              MvPowerSeries.coeff d (e.prod fun i k ↦ formalLinearizer eig f i ^ k)) ⊆ S := by
          intro e he
          have he_sum : ∑ i : ι, e i = e.degree := by
            rw [← multiIndexDegree_finsupp_eq_degree, multiIndexDegree_def]
          have hed : e.degree ≤ d.degree := by
            by_contra hlt
            apply he
            dsimp only
            rw [Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _),
              hzero_prod e Finset.univ d (by omega), smul_zero]
          refine Finset.mem_image.mpr ⟨fun i _ ↦ e i, Finset.mem_pi.mpr fun i _ ↦
            Finset.mem_Iic.mpr (le_trans (by
              rw [← he_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)) hed),
            Finsupp.ext fun i ↦ rfl⟩
        have hsubst_eq : MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
            (nonlinearPart eig f j)) =
            ∑ e ∈ S, MvPowerSeries.coeff e (nonlinearPart eig f j) *
              MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i) := by
          rw [MvPowerSeries.coeff_subst IsTangentToIdentity.hasSubst,
            finsum_eq_sum_of_support_subset _ hsupp]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finsupp.prod_fintype e _ (fun _ ↦ pow_zero _), smul_eq_mul]
        have hSne : S.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsubst_eq
          exact hsubst_ne hsubst_eq
        obtain ⟨e, _, hmax⟩ := Finset.exists_max_image S
          (fun e ↦ ‖MvPowerSeries.coeff e (nonlinearPart eig f j) *
            MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i)‖) hSne
        have hsubst_le : ‖MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
            (nonlinearPart eig f j))‖ ≤
            ‖MvPowerSeries.coeff e (nonlinearPart eig f j) *
              MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i)‖ := by
          rw [hsubst_eq]
          exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hSne hmax
        have he_term_ne : MvPowerSeries.coeff e (nonlinearPart eig f j) *
            MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i) ≠ 0 := fun hz ↦
          hsubst_ne (norm_eq_zero.mp (le_antisymm (hsubst_le.trans (by rw [hz, norm_zero]))
            (norm_nonneg _)))
        have he_f_ne : MvPowerSeries.coeff e (nonlinearPart eig f j) ≠ 0 :=
          left_ne_zero_of_mul he_term_ne
        have he_prod_ne : MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i) ≠ 0 :=
          right_ne_zero_of_mul he_term_ne
        have he2 : 2 ≤ e.degree := by
          by_contra hlt
          exact he_f_ne (IsTangentToDiagonal.coeff_nonlinearPart_eq_zero eig f j (not_le.mp hlt))
        have he_sum_univ : ∑ i : ι, e i = e.degree := by
          rw [← multiIndexDegree_finsupp_eq_degree, multiIndexDegree_def]
        have hed : e.degree ≤ d.degree := by
          by_contra hlt
          exact he_prod_ne (hzero_prod e Finset.univ d (by omega))
        set slack : ℕ := d.degree - e.degree
        have hslack_lt : slack + 1 < k := by omega
        -- Helper: decompose `coeff c (h_a ^ r)` when `c.degree ≤ slack + r`
        have hpow_trees : ∀ (a : ι) (r : ℕ) (c : ι →₀ ℕ), c.degree ≤ slack + r →
            MvPowerSeries.coeff c (formalLinearizer eig f a ^ r) ≠ 0 →
            ∃ cs : List (HYTree ι),
              cs.length = r ∧ (cs.map multiIndex).sum = c ∧ (∀ t ∈ cs, t.IsValid) ∧
              ‖MvPowerSeries.coeff c (formalLinearizer eig f a ^ r)‖ ≤
                (cs.map (weight eig M B)).prod := by
          intro a r
          induction r with
          | zero =>
            intro c _ hne
            rw [pow_zero] at hne ⊢
            have hc0 : c = 0 := by
              by_contra hz; exact hne (by simp [MvPowerSeries.coeff_one, hz])
            subst hc0
            exact ⟨[], rfl, by simp, fun _ ht ↦ (List.not_mem_nil ht).elim, by simp⟩
          | succ r ihr =>
            intro c hc hne
            rw [pow_succ, MvPowerSeries.coeff_mul] at hne ⊢
            have hne_ad : (Finset.antidiagonal c).Nonempty :=
              ⟨(c, 0), Finset.mem_antidiagonal.mpr (add_zero c)⟩
            obtain ⟨p, hp, hmaxp⟩ := Finset.exists_max_image (Finset.antidiagonal c)
              (fun p ↦ ‖MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ r) *
                MvPowerSeries.coeff p.2 (formalLinearizer eig f a)‖) hne_ad
            have hle_p : ‖∑ q ∈ Finset.antidiagonal c,
                MvPowerSeries.coeff q.1 (formalLinearizer eig f a ^ r) *
                  MvPowerSeries.coeff q.2 (formalLinearizer eig f a)‖ ≤
                ‖MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ r) *
                  MvPowerSeries.coeff p.2 (formalLinearizer eig f a)‖ :=
              IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hne_ad hmaxp
            have hp_ne : MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ r) *
                MvPowerSeries.coeff p.2 (formalLinearizer eig f a) ≠ 0 := fun hz ↦
              hne (norm_eq_zero.mp (le_antisymm (hle_p.trans (by rw [hz, norm_zero]))
                (norm_nonneg _)))
            have hp1_ne := left_ne_zero_of_mul hp_ne
            have hp2_ne := right_ne_zero_of_mul hp_ne
            have hdegp : p.1.degree + p.2.degree = c.degree := by
              rw [← map_add, Finset.mem_antidiagonal.mp hp]
            have hp2_pos : 1 ≤ p.2.degree := by
              by_contra hlt
              have hz : p.2 = 0 := (Finsupp.degree_eq_zero_iff p.2).mp (by omega)
              exact hp2_ne (by rw [hz, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
                IsTangentToIdentity.constantCoeff_eq_zero])
            obtain ⟨cs₁, hlen₁, hsum₁, hval₁, hwt₁⟩ := ihr p.1 (by omega) hp1_ne
            have hp1_ge_r : r ≤ p.1.degree := by
              have hle_deg : ∀ l : List (HYTree ι), (∀ t ∈ l, t.IsValid) →
                  l.length ≤ (l.map multiIndex).sum.degree := by
                intro l hl
                induction l with
                | nil => simp
                | cons x xs ihx =>
                  simp only [List.length_cons, List.map_cons, List.sum_cons, map_add]
                  have hx := deg_pos x (hl x List.mem_cons_self)
                  rw [deg_eq_multiIndex_degree] at hx
                  have hxs := ihx fun t ht ↦ hl t (List.mem_cons_of_mem x ht)
                  omega
              rw [← hlen₁, ← hsum₁]; exact hle_deg cs₁ hval₁
            have hp2_lt_k : p.2.degree < k := by omega
            rcases ih p.2.degree hp2_lt_k hp2_pos a p.2 rfl with hzero | ⟨t₂, hval₂, _, hmi₂, hwt₂⟩
            · exact absurd hzero hp2_ne
            · refine ⟨t₂ :: cs₁, by simp [hlen₁], by
                simp only [List.map_cons, List.sum_cons, hmi₂, hsum₁, add_comm p.2 p.1,
                  Finset.mem_antidiagonal.mp hp],
                fun t ht ↦ by
                  rcases List.mem_cons.mp ht with rfl | hm
                  · exact hval₂
                  · exact hval₁ t hm, ?_⟩
              simp only [List.map_cons, List.prod_cons]
              calc _ ≤ ‖MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ r)‖ *
                    ‖MvPowerSeries.coeff p.2 (formalLinearizer eig f a)‖ := by
                      rwa [norm_mul] at hle_p
                _ ≤ (cs₁.map (weight eig M B)).prod * t₂.weight eig M B :=
                    mul_le_mul hwt₁ hwt₂ (norm_nonneg _)
                      (List.prod_nonneg fun x hx ↦ by
                        rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
                        exact weight_nonneg eig hM hB t)
                _ = t₂.weight eig M B * (cs₁.map (weight eig M B)).prod := mul_comm _ _
        -- Decompose the product `∏ i ∈ s, h_i ^ (e i)` when `d'.degree ≤ slack + ∑ i ∈ s, e i`
        have hprod_trees : ∀ (s : Finset ι) (d' : ι →₀ ℕ),
            d'.degree ≤ slack + ∑ i ∈ s, e i →
            MvPowerSeries.coeff d' (∏ i ∈ s, formalLinearizer eig f i ^ e i) ≠ 0 →
            ∃ cs : List (HYTree ι),
              cs.length = ∑ i ∈ s, e i ∧
              (cs.map multiIndex).sum = d' ∧
              (∀ c ∈ cs, c.IsValid) ∧
              ‖MvPowerSeries.coeff d' (∏ i ∈ s, formalLinearizer eig f i ^ e i)‖ ≤
                (cs.map (weight eig M B)).prod := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro d' _ hne
            rw [Finset.prod_empty] at hne ⊢
            have hd'0 : d' = 0 := by
              by_contra hz
              exact hne (by simp [MvPowerSeries.coeff_one, hz])
            subst hd'0
            exact ⟨[], by simp, by simp, fun _ hc ↦ (List.not_mem_nil hc).elim, by simp⟩
          | @insert a s ha ihs =>
            intro d' hd' hne
            rw [Finset.sum_insert ha] at hd'
            rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul] at hne ⊢
            have hne_ad : (Finset.antidiagonal d').Nonempty :=
              ⟨(d', 0), Finset.mem_antidiagonal.mpr (add_zero d')⟩
            obtain ⟨p, hp, hmaxp⟩ := Finset.exists_max_image (Finset.antidiagonal d')
              (fun p ↦ ‖MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ e a) *
                MvPowerSeries.coeff p.2 (∏ i ∈ s, formalLinearizer eig f i ^ e i)‖) hne_ad
            have hle_p : ‖∑ q ∈ Finset.antidiagonal d',
                MvPowerSeries.coeff q.1 (formalLinearizer eig f a ^ e a) *
                  MvPowerSeries.coeff q.2 (∏ i ∈ s, formalLinearizer eig f i ^ e i)‖ ≤
                ‖MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ e a) *
                  MvPowerSeries.coeff p.2 (∏ i ∈ s, formalLinearizer eig f i ^ e i)‖ :=
              IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hne_ad hmaxp
            have hp_ne : MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ e a) *
                MvPowerSeries.coeff p.2 (∏ i ∈ s, formalLinearizer eig f i ^ e i) ≠ 0 := fun hz ↦
              hne (norm_eq_zero.mp (le_antisymm (hle_p.trans (by rw [hz, norm_zero]))
                (norm_nonneg _)))
            have hp1_ne := left_ne_zero_of_mul hp_ne
            have hp2_ne := right_ne_zero_of_mul hp_ne
            have hdegp : p.1.degree + p.2.degree = d'.degree := by
              rw [← map_add, Finset.mem_antidiagonal.mp hp]
            have hp1_ge_ea : e a ≤ p.1.degree := by
              by_contra hlt
              exact hp1_ne (hpow0 a (e a) p.1 (not_le.mp hlt))
            obtain ⟨cs₂, hlen₂, hsum₂, hval₂, hwt₂⟩ := ihs p.2 (by omega) hp2_ne
            have hp2_ge_s : ∑ i ∈ s, e i ≤ p.2.degree := by
              have hle_deg : ∀ l : List (HYTree ι), (∀ t ∈ l, t.IsValid) →
                  l.length ≤ (l.map multiIndex).sum.degree := by
                intro l hl
                induction l with
                | nil => simp
                | cons x xs ihx =>
                  simp only [List.length_cons, List.map_cons, List.sum_cons, map_add]
                  have hx := deg_pos x (hl x List.mem_cons_self)
                  rw [deg_eq_multiIndex_degree] at hx
                  have hxs := ihx fun t ht ↦ hl t (List.mem_cons_of_mem x ht)
                  omega
              rw [← hlen₂, ← hsum₂]; exact hle_deg cs₂ hval₂
            obtain ⟨cs₁, hlen₁, hsum₁, hval₁, hwt₁⟩ := hpow_trees a (e a) p.1 (by omega) hp1_ne
            refine ⟨cs₁ ++ cs₂, by rw [List.length_append, hlen₁, hlen₂, Finset.sum_insert ha],
              by rw [List.map_append, List.sum_append, hsum₁, hsum₂, Finset.mem_antidiagonal.mp hp],
              fun c hc ↦ (List.mem_append.mp hc).elim (hval₁ c) (hval₂ c), ?_⟩
            rw [List.map_append, List.prod_append]
            calc _ ≤ ‖MvPowerSeries.coeff p.1 (formalLinearizer eig f a ^ e a)‖ *
                  ‖MvPowerSeries.coeff p.2 (∏ i ∈ s, formalLinearizer eig f i ^ e i)‖ := by
                    rwa [norm_mul] at hle_p
              _ ≤ (cs₁.map (weight eig M B)).prod * (cs₂.map (weight eig M B)).prod :=
                  mul_le_mul hwt₁ hwt₂ (norm_nonneg _)
                    (List.prod_nonneg fun x hx ↦ by
                      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
                      exact weight_nonneg eig hM hB t)
        obtain ⟨cs, hlen, hsum, hval, hwt⟩ := hprod_trees Finset.univ d (by omega) he_prod_ne
        refine ⟨node j cs, (isValid_node j cs).mpr ⟨by omega, hval⟩, rfl,
          by simp [multiIndex, hsum], ?_⟩
        simp only [weight, hlen, he_sum_univ, multiIndex, hsum]
        rw [norm_mul]
        have hsubst_bound : ‖MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
            (nonlinearPart eig f j))‖ ≤
            M * B ^ e.degree * (cs.map (weight eig M B)).prod := by
          calc _ ≤ ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ *
                ‖MvPowerSeries.coeff d (∏ i : ι, formalLinearizer eig f i ^ e i)‖ := by
                  rwa [norm_mul] at hsubst_le
            _ ≤ (M * B ^ e.degree) * (cs.map (weight eig M B)).prod :=
                mul_le_mul (hf j e he2) hwt (norm_nonneg _) (mul_nonneg hM (pow_nonneg hB _))
        calc ‖(resonanceDenom eig (fun i ↦ d i) j)⁻¹‖ *
              ‖MvPowerSeries.coeff d (MvPowerSeries.subst (formalLinearizer eig f)
                (nonlinearPart eig f j))‖
          _ ≤ ‖(resonanceDenom eig (fun i ↦ d i) j)⁻¹‖ *
              (M * B ^ e.degree * (cs.map (weight eig M B)).prod) :=
              mul_le_mul_of_nonneg_left hsubst_bound (norm_nonneg _)
          _ = M * B ^ e.degree * ‖(resonanceDenom eig (fun i ↦ d i) j)⁻¹‖ *
              (cs.map (weight eig M B)).prod := by ring

/-! ### 4. Bounding Every Tree Weight by $R^{\deg(t)}$ via Geometric Scale Summation -/

/-- Dyadic small-divisor level above threshold $r_0$: `dyadicLevel r₀ x = 0` when
$x > 2^{-r_0}$, and otherwise the largest $s \ge 1$ with $x \le 2^{-(r_0 + s - 1)}$,
so that $x^{-1} \le 2^{r_0 + \text{dyadicLevel}\,r_0\,x}$ for every $x > 0$. -/
private noncomputable def dyadicLevel (r₀ : ℕ) (x : ℝ) : ℕ :=
  if 0 < x ∧ x ≤ ((2 : ℝ) ^ r₀)⁻¹ then
    Nat.floor (Real.logb 2 x⁻¹) - r₀ + 1
  else 0

private lemma inv_le_two_pow_dyadicLevel {r₀ : ℕ} {x : ℝ} (hx : 0 < x) :
    x⁻¹ ≤ (2 : ℝ) ^ (r₀ + dyadicLevel r₀ x) := by
  unfold dyadicLevel
  split_ifs with h
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
    have hinv_ge : (2 : ℝ) ^ r₀ ≤ x⁻¹ := by
      have := inv_anti₀ hx h.2; rwa [inv_inv] at this
    have h1_le : (1 : ℝ) ≤ x⁻¹ := le_trans (one_le_pow₀ one_le_two) hinv_ge
    have hlog_ge : (r₀ : ℝ) ≤ Real.logb 2 x⁻¹ := by
      have h := Real.logb_le_logb_of_le one_lt_two h2pos hinv_ge
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
    have hr0_le : r₀ ≤ Nat.floor (Real.logb 2 x⁻¹) :=
      (Nat.le_floor_iff (Real.logb_nonneg one_lt_two h1_le)).mpr hlog_ge
    have hlt_floor : Real.logb 2 x⁻¹ < (Nat.floor (Real.logb 2 x⁻¹) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_floor
    rw [Real.rpow_logb zero_lt_two (ne_of_gt one_lt_two) (inv_pos.mpr hx),
      ← Nat.cast_add_one, Real.rpow_natCast] at hpow
    have hexp : r₀ + (Nat.floor (Real.logb 2 x⁻¹) - r₀ + 1) =
        Nat.floor (Real.logb 2 x⁻¹) + 1 := by omega
    rw [hexp]; exact hpow.le
  · push Not at h
    have hgt : ((2 : ℝ) ^ r₀)⁻¹ < x := h hx
    have hinv_lt := inv_strictAnti₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ r₀)⁻¹) hgt
    rw [inv_inv] at hinv_lt
    simpa using hinv_lt.le

private lemma le_inv_two_pow_of_lt_dyadicLevel {r₀ : ℕ} {x : ℝ} {s : ℕ}
    (hs : s < dyadicLevel r₀ x) : x ≤ ((2 : ℝ) ^ (r₀ + s))⁻¹ := by
  unfold dyadicLevel at hs
  split_ifs at hs with h
  · have hx : 0 < x := h.1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
    have hinv_ge : (2 : ℝ) ^ r₀ ≤ x⁻¹ := by
      have := inv_anti₀ hx h.2; rwa [inv_inv] at this
    have h1_le : (1 : ℝ) ≤ x⁻¹ := le_trans (one_le_pow₀ one_le_two) hinv_ge
    have hlog_ge : (r₀ : ℝ) ≤ Real.logb 2 x⁻¹ := by
      have h' := Real.logb_le_logb_of_le one_lt_two h2pos hinv_ge
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h'
    have hr0_le : r₀ ≤ Nat.floor (Real.logb 2 x⁻¹) :=
      (Nat.le_floor_iff (Real.logb_nonneg one_lt_two h1_le)).mpr hlog_ge
    have hrs_le : r₀ + s ≤ Nat.floor (Real.logb 2 x⁻¹) := by omega
    have hlog_rs : ((r₀ + s : ℕ) : ℝ) ≤ Real.logb 2 x⁻¹ :=
      le_trans (by exact_mod_cast hrs_le)
        (Nat.floor_le (Real.logb_nonneg one_lt_two h1_le))
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two hlog_rs
    rw [Real.rpow_natCast,
      Real.rpow_logb zero_lt_two (ne_of_gt one_lt_two) (inv_pos.mpr hx)] at hpow
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (r₀ + s)) hpow
    rwa [inv_inv] at hinv
  · omega

/-- Total dyadic excess of a tree `t` above scale `r₀`: sum of `dyadicLevel r₀ ‖Δ_v‖` over all
internal nodes `v` of `t`. -/
private noncomputable def totalDyadicExcess (eig : ι → K) (r₀ : ℕ) : HYTree ι → ℕ
  | leaf _ => 0
  | node j cs =>
      dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖ +
        (cs.map (totalDyadicExcess eig r₀)).sum

private lemma exists_max_dyadicLevel (eig : ι → K) (r₀ : ℕ) :
    ∀ t : HYTree ι, ∃ S : ℕ, ∀ v : HYTree ι, IsSubtree v t →
      dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ v.multiIndex i) v.rootCoord‖ ≤ S
  | leaf j' =>
    ⟨dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (leaf j').multiIndex i) j'‖,
      fun v hv ↦ by rw [isSubtree_leaf] at hv; subst hv; simp [rootCoord]⟩
  | node j' cs => by
    have hrec : ∀ c ∈ cs, ∃ S : ℕ, ∀ v : HYTree ι, IsSubtree v c →
        dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ v.multiIndex i) v.rootCoord‖ ≤ S :=
      fun c hc ↦ exists_max_dyadicLevel eig r₀ c
    have hsub : ∀ l : List (HYTree ι),
        (∀ c ∈ l, ∃ S : ℕ, ∀ v, IsSubtree v c →
          dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ v.multiIndex i) v.rootCoord‖ ≤ S) →
        ∃ S : ℕ, ∀ c ∈ l, ∀ v, IsSubtree v c →
          dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ v.multiIndex i) v.rootCoord‖ ≤ S := by
      intro l hl
      induction l with
      | nil => exact ⟨0, fun _ hc ↦ (List.not_mem_nil hc).elim⟩
      | cons a xs ihx =>
        obtain ⟨Sa, hSa⟩ := hl a List.mem_cons_self
        obtain ⟨Sxs, hSxs⟩ := ihx fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
        refine ⟨max Sa Sxs, fun c hc v hv ↦ ?_⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact (hSa v hv).trans (le_max_left _ _)
        · exact (hSxs c hmem v hv).trans (le_max_right _ _)
    obtain ⟨Scs, hScs⟩ := hsub cs hrec
    refine ⟨max (dyadicLevel r₀
        ‖resonanceDenom eig (fun i ↦ (node j' cs).multiIndex i) j'‖) Scs,
      fun v hv ↦ ?_⟩
    rw [isSubtree_node] at hv
    rcases hv with rfl | ⟨c, hc, hvc⟩
    · exact le_max_left _ _
    · exact (hScs c hc v hvc).trans (le_max_right _ _)
termination_by t => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma weight_le_pow_of_totalDyadicExcess {eig : ι → K}
    (hnonres : IsNonResonant eig) {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) (r₀ : ℕ) :
    ∀ (t : HYTree ι), t.IsValid →
      t.weight eig M B ≤
        M ^ t.numInternal * (max 1 B) ^ t.sumArity *
          (2 : ℝ) ^ (r₀ * t.numInternal + t.totalDyadicExcess eig r₀)
  | leaf _, _ => by simp [weight, numInternal, sumArity, totalDyadicExcess]
  | node j cs, hvalid => by
    rw [isValid_node] at hvalid
    obtain ⟨hlen, hcs⟩ := hvalid
    have hdeg2 : 2 ≤ (node j cs).multiIndex.degree := by
      rw [← deg_eq_multiIndex_degree]
      have hle : cs.length ≤ (node j cs).deg := by
        simp only [deg]
        clear hlen
        induction cs with
        | nil => simp
        | cons a l ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ha := deg_pos a (hcs a List.mem_cons_self)
          have hl := ih fun t ht ↦ hcs t (List.mem_cons_of_mem a ht)
          omega
      omega
    have hres_pos : 0 < ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖ :=
      norm_pos_iff.mpr
        (isNonResonant_iff.mp hnonres _ (by rwa [multiIndexDegree_finsupp_eq_degree]) j)
    have hinv_le : ‖(resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j)⁻¹‖ ≤
        (2 : ℝ) ^ (r₀ + dyadicLevel r₀
          ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖) := by
      rw [norm_inv]; exact inv_le_two_pow_dyadicLevel hres_pos
    have hrec : ∀ c ∈ cs, c.weight eig M B ≤
        M ^ c.numInternal * (max 1 B) ^ c.sumArity *
          (2 : ℝ) ^ (r₀ * c.numInternal + c.totalDyadicExcess eig r₀) :=
      fun c hc ↦ weight_le_pow_of_totalDyadicExcess hnonres hM hB r₀ c (hcs c hc)
    have hprod_le : (cs.map (weight eig M B)).prod ≤
        M ^ (cs.map numInternal).sum * (max 1 B) ^ (cs.map sumArity).sum *
          (2 : ℝ) ^ (r₀ * (cs.map numInternal).sum + (cs.map (totalDyadicExcess eig r₀)).sum) := by
      have hlist : ∀ l : List (HYTree ι),
          (∀ c ∈ l, c.weight eig M B ≤ M ^ c.numInternal * (max 1 B) ^ c.sumArity *
            (2 : ℝ) ^ (r₀ * c.numInternal + c.totalDyadicExcess eig r₀)) →
          (l.map (weight eig M B)).prod ≤
            M ^ (l.map numInternal).sum * (max 1 B) ^ (l.map sumArity).sum *
              (2 : ℝ) ^ (r₀ * (l.map numInternal).sum +
                (l.map (totalDyadicExcess eig r₀)).sum) := by
        intro l hl
        induction l with
        | nil => simp
        | cons a xs ih =>
          simp only [List.map_cons, List.prod_cons, List.sum_cons]
          have ha := hl a List.mem_cons_self
          have hxs := ih fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
          have hwl : 0 ≤ (xs.map (weight eig M B)).prod := List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
            exact weight_nonneg eig (zero_le_one.trans hM) hB t
          have hprod := mul_le_mul ha hxs hwl (by positivity)
          refine hprod.trans_eq ?_
          rw [pow_add M, pow_add (max 1 B), mul_add r₀,
            show r₀ * a.numInternal + r₀ * (xs.map numInternal).sum +
              (a.totalDyadicExcess eig r₀ + (xs.map (totalDyadicExcess eig r₀)).sum) =
              (r₀ * a.numInternal + a.totalDyadicExcess eig r₀) +
              (r₀ * (xs.map numInternal).sum + (xs.map (totalDyadicExcess eig r₀)).sum) by omega,
            pow_add (2 : ℝ)]
          ring
      exact hlist cs hrec
    simp only [weight, numInternal, sumArity, totalDyadicExcess]
    have hB_le : B ^ cs.length ≤ (max 1 B) ^ cs.length :=
      pow_le_pow_left₀ hB (le_max_right 1 B) _
    have hnode_le : M * B ^ cs.length *
        ‖(resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j)⁻¹‖ ≤
        M * (max 1 B) ^ cs.length *
          (2 : ℝ) ^ (r₀ + dyadicLevel r₀
            ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hB_le (zero_le_one.trans hM)) hinv_le
        (norm_nonneg _) (by positivity)
    have hwl : 0 ≤ (cs.map (weight eig M B)).prod := List.prod_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      exact weight_nonneg eig (zero_le_one.trans hM) hB t
    calc _ ≤ (M * (max 1 B) ^ cs.length *
            (2 : ℝ) ^ (r₀ + dyadicLevel r₀
              ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖)) *
          (M ^ (cs.map numInternal).sum * (max 1 B) ^ (cs.map sumArity).sum *
            (2 : ℝ) ^ (r₀ * (cs.map numInternal).sum +
              (cs.map (totalDyadicExcess eig r₀)).sum)) :=
          mul_le_mul hnode_le hprod_le hwl (by positivity)
      _ = M ^ (1 + (cs.map numInternal).sum) *
          (max 1 B) ^ (cs.length + (cs.map sumArity).sum) *
          (2 : ℝ) ^ (r₀ * (1 + (cs.map numInternal).sum) +
            (dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖ +
              (cs.map (totalDyadicExcess eig r₀)).sum)) := by
          rw [pow_add M 1, pow_one, pow_add (max 1 B), mul_add r₀, mul_one,
            show r₀ + r₀ * (cs.map numInternal).sum +
              (dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖ +
                (cs.map (totalDyadicExcess eig r₀)).sum) =
              (r₀ + dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖) +
              (r₀ * (cs.map numInternal).sum + (cs.map (totalDyadicExcess eig r₀)).sum) by omega,
            pow_add (2 : ℝ)]
          ring
termination_by t _ => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

private lemma totalDyadicExcess_eq_sum_countNodes (eig : ι → K) (r₀ : ℕ) :
    ∀ (t : HYTree ι) (S : ℕ), t.IsValid →
      (∀ v : HYTree ι, IsSubtree v t →
        dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ v.multiIndex i) v.rootCoord‖ ≤ S) →
      t.totalDyadicExcess eig r₀ =
        ∑ s ∈ Finset.range S, ∑ j₀ : ι,
          t.countNodes (fun d j ↦ 2 ≤ d.degree ∧ j = j₀ ∧
            s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d i) j‖)
  | leaf _, _, _, _ => by simp [totalDyadicExcess, countNodes]
  | node j cs, S, hvalid, hS => by
    classical
    rw [isValid_node] at hvalid
    obtain ⟨hlen, hcs⟩ := hvalid
    have hdeg2 : 2 ≤ (node j cs).multiIndex.degree := by
      rw [← deg_eq_multiIndex_degree]
      have hle : cs.length ≤ (node j cs).deg := by
        simp only [deg]
        clear hlen hS
        induction cs with
        | nil => simp
        | cons a l ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ha := deg_pos a (hcs a List.mem_cons_self)
          have hl := ih fun t ht ↦ hcs t (List.mem_cons_of_mem a ht)
          omega
      omega
    have hroot_le : dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖ ≤ S :=
      hS (node j cs) (isSubtree_node.mpr (Or.inl rfl))
    have hroot_sum : ∀ inst : ∀ s j₀, Decidable (2 ≤ (node j cs).multiIndex.degree ∧ j = j₀ ∧
          s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖),
        dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖ =
          ∑ s ∈ Finset.range S, ∑ j₀ : ι,
            @ite ℕ _ (inst s j₀) 1 0 := fun inst ↦ by
      have hinner : ∀ s : ℕ,
          (∑ j₀ : ι, @ite ℕ _ (inst s j₀) 1 0) =
          if s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖
          then 1 else 0 := fun s ↦ by
        rw [Finset.sum_eq_single j (fun j₀ _ hj₀ ↦ by simp [Ne.symm hj₀]) (by simp)]
        split_ifs <;> simp_all
      simp_rw [hinner]
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.range S).filter
          (fun s ↦ s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖) =
          Finset.range (dyadicLevel r₀
            ‖resonanceDenom eig (fun i ↦ (node j cs).multiIndex i) j‖) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    have hcs_eq : ∀ c ∈ cs, c.totalDyadicExcess eig r₀ =
        ∑ s ∈ Finset.range S, ∑ j₀ : ι,
          c.countNodes (fun d j' ↦ 2 ≤ d.degree ∧ j' = j₀ ∧
            s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d i) j'‖) := fun c hc ↦
      totalDyadicExcess_eq_sum_countNodes eig r₀ c S (hcs c hc) fun v hv ↦
        hS v (isSubtree_node.mpr (Or.inr ⟨c, hc, hv⟩))
    simp only [totalDyadicExcess, countNodes, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (hroot_sum _) ?_
    have hcomm : ∀ (l : List (HYTree ι)),
        (l.map (totalDyadicExcess eig r₀)).sum =
          (l.map (fun c ↦ ∑ s ∈ Finset.range S, ∑ j₀ : ι,
            c.countNodes (fun d j' ↦ 2 ≤ d.degree ∧ j' = j₀ ∧
              s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d i) j'‖))).sum →
        (l.map (totalDyadicExcess eig r₀)).sum =
          ∑ s ∈ Finset.range S, ∑ j₀ : ι,
            (l.map (countNodes (fun d j' ↦ 2 ≤ d.degree ∧ j' = j₀ ∧
              s < dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d i) j'‖))).sum := by
      intro l hl
      rw [hl]
      clear hl hcs_eq hS hroot_le hroot_sum hdeg2 hlen hcs
      induction l with
      | nil => simp
      | cons a xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    exact hcomm cs (congrArg List.sum (List.map_congr_left hcs_eq))
termination_by t _ _ _ => sizeOf t
decreasing_by exact sizeOf_lt_node_of_mem hc

end TreeWeights

end HYTree

section MainTheorems

variable {ι K : Type*} [Fintype ι] [NormedField K] [IsUltrametricDist K]

/-- **Unconditional Ultrametric Herman–Yoccoz–Siegel Coefficient Bound**:
over any ultrametric normed field $K$, if $\lambda : \iota \to K$ satisfies a $(C, \alpha)$-Siegel
bound (`SatisfiesSiegelBoundWith eig C α`), then for any Cauchy parameters $M \ge 1$ and $B \ge 0$,
there exists a growth constant $R \ge 1$ (depending only on $\lambda, C, \alpha, M, B$ — **not** on
$f$) such that for **every** formal power series map $f : \iota \to K[[X_i]]$ tangent to
$\mathrm{diag}(\lambda)$ with
$\|\mathrm{coeff}_e(f_j - \lambda_j X_j)\| \le M B^{\deg(e)}$ ($\deg(e) \ge 2$), the canonical
formal linearizer $h = \mathrm{formalLinearizer}\,\lambda\,f$ satisfies
$\|\mathrm{coeff}_d(h_j)\| \le R^{\deg(d)}$ for all $j \in \iota$ and all $d : \iota \to_0
\mathbb{N}$. -/
theorem SatisfiesSiegelBoundWith.exists_coeff_bound_formalLinearizer_of_ultrametric
    {eig : ι → K} {C α : ℝ} (hS : SatisfiesSiegelBoundWith eig C α)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f],
        (∀ (j : ι) (e : ι →₀ ℕ), 2 ≤ e.degree →
          ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree) →
        ∀ (j : ι) (d : ι →₀ ℕ),
          ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖ ≤ R ^ d.degree := by
  obtain ⟨r₀, hsmall, hscale_pos, hscale_sum⟩ := exists_r0_and_scale_sum_bound hS
  set E : ℝ := (r₀ : ℝ) + 4 * (Fintype.card ι : ℝ) / (1 - (2 : ℝ) ^ (-(1 / α)))
  have h1q_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / α)) := by
    have hlt : (2 : ℝ) ^ (-(1 / α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (one_div_pos.mpr hS.2.1))
    linarith
  have hE0 : 0 ≤ E := by positivity
  set R : ℝ := M * (max 1 B) ^ 2 * (2 : ℝ) ^ E
  have hR1 : 1 ≤ R := by
    have h2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow one_le_two hE0
    have hB1 : (1 : ℝ) ≤ (max 1 B) ^ 2 := one_le_pow₀ (le_max_left 1 B)
    have hMB : 1 ≤ M * (max 1 B) ^ 2 := by nlinarith
    nlinarith
  refine ⟨R, hR1, fun f _ hf j d ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hd1
  · have hz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
    rw [hz, IsTangentToIdentity.coeff_zero_eq_zero j, map_zero, norm_zero, pow_zero]
    exact zero_le_one
  · rcases HYTree.exists_tree_norm_coeff_formalLinearizer_le hS.isNonResonant
        (zero_le_one.trans hM) hB f hf d.degree hd1 j d rfl with hzero | ⟨t, hval, _, hmi, hwt⟩
    · rw [hzero, norm_zero]; exact pow_nonneg (zero_le_one.trans hR1) _
    · have htdeg : t.deg = d.degree := by rw [HYTree.deg_eq_multiIndex_degree, hmi]
      have hwt_bound := HYTree.weight_le_pow_of_totalDyadicExcess hS.isNonResonant hM hB r₀ t hval
      obtain ⟨hI_le, hA_eq⟩ := HYTree.numInternal_and_sumArity t hval
      have hexcess_bound : (t.totalDyadicExcess eig r₀ : ℝ) ≤
          (4 * (Fintype.card ι : ℝ) / (1 - (2 : ℝ) ^ (-(1 / α)))) * (t.deg : ℝ) := by
        obtain ⟨S, hS_max⟩ := HYTree.exists_max_dyadicLevel eig r₀ t
        rw [HYTree.totalDyadicExcess_eq_sum_countNodes eig r₀ t S hval hS_max]
        push_cast
        have hcount_le : ∀ s ∈ Finset.range S, ∀ j₀ : ι,
            (t.countNodes (fun d' j' ↦ 2 ≤ d'.degree ∧
              j' = j₀ ∧ s < HYTree.dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d' i) j'‖) : ℝ) ≤
              2 * (t.deg : ℝ) * ((hyScale C α (r₀ + s) : ℝ))⁻¹ := fun s _ j₀ ↦ by
          have hN : 1 ≤ hyScale C α (r₀ + s) := hscale_pos s
          let P : (ι →₀ ℕ) → ι → Prop := fun d' j' ↦ 2 ≤ d'.degree ∧
            j' = j₀ ∧ s < HYTree.dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d' i) j'‖
          have hcnt : t.countNodes P ≤ 2 * t.deg / hyScale C α (r₀ + s) :=
            HYTree.countNodes_le_two_mul_deg_div (P := P) (N := hyScale C α (r₀ + s)) hN
              (fun d' j' ⟨hd'2, hj', hs⟩ ↦ by
                subst hj'
                have hdeg_le := hyScale_le_degree_of_norm_le hS (m := fun i ↦ d' i)
                  (by rwa [multiIndexDegree_finsupp_eq_degree])
                  (HYTree.le_inv_two_pow_of_lt_dyadicLevel hs)
                rwa [multiIndexDegree_finsupp_eq_degree] at hdeg_le)
              (fun d₁ d₂ j₁ j₂ ⟨_, hj₁, hs₁⟩ ⟨_, hj₂, hs₂⟩ hle hdiff ↦ by
                rw [hj₁] at hs₁; rw [hj₂] at hs₂
                have hsmall_rs : ((2 : ℝ) ^ (r₀ + s))⁻¹ < ‖eig j₀‖ :=
                  lt_of_le_of_lt (inv_anti₀ (by positivity)
                    (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _))) (hsmall j₀)
                have hgap := hyScale_le_sub_of_norm_le hS (m₁ := fun i ↦ d₁ i) (m₂ := fun i ↦ d₂ i)
                  hle (by rwa [multiIndexDegree_finsupp_eq_degree,
                    multiIndexDegree_finsupp_eq_degree])
                  (HYTree.le_inv_two_pow_of_lt_dyadicLevel hs₁)
                  (HYTree.le_inv_two_pow_of_lt_dyadicLevel hs₂) hsmall_rs
                rwa [multiIndexDegree_finsupp_eq_degree,
                  multiIndexDegree_finsupp_eq_degree] at hgap) hval
          have hNpos : (0 : ℝ) < (hyScale C α (r₀ + s) : ℝ) := by
            exact_mod_cast (by omega : 0 < hyScale C α (r₀ + s))
          calc (t.countNodes P : ℝ)
            _ ≤ ((2 * t.deg / hyScale C α (r₀ + s) : ℕ) : ℝ) := by exact_mod_cast hcnt
            _ ≤ (2 * (t.deg : ℝ)) / (hyScale C α (r₀ + s) : ℝ) :=
                (le_div_iff₀ hNpos).mpr
                  (by exact_mod_cast Nat.div_mul_le_self (2 * t.deg) (hyScale C α (r₀ + s)))
            _ = 2 * (t.deg : ℝ) * ((hyScale C α (r₀ + s) : ℝ))⁻¹ := div_eq_mul_inv _ _
        calc ∑ s ∈ Finset.range S, ∑ j₀ : ι,
              (t.countNodes (fun d' j' ↦ 2 ≤ d'.degree ∧
                j' = j₀ ∧ s < HYTree.dyadicLevel r₀ ‖resonanceDenom eig (fun i ↦ d' i) j'‖) : ℝ)
          _ ≤ ∑ s ∈ Finset.range S, ∑ _j₀ : ι,
              (2 * (t.deg : ℝ) * ((hyScale C α (r₀ + s) : ℝ))⁻¹) :=
              Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun j₀ _ ↦ hcount_le s hs j₀
          _ = 2 * (Fintype.card ι : ℝ) * (t.deg : ℝ) *
              ∑ s ∈ Finset.range S, ((hyScale C α (r₀ + s) : ℝ))⁻¹ := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
          _ ≤ 2 * (Fintype.card ι : ℝ) * (t.deg : ℝ) * (2 / (1 - (2 : ℝ) ^ (-(1 / α)))) :=
              mul_le_mul_of_nonneg_left (hscale_sum S) (by positivity)
          _ = (4 * (Fintype.card ι : ℝ) / (1 - (2 : ℝ) ^ (-(1 / α)))) * (t.deg : ℝ) := by ring
      have hM_pow : M ^ t.numInternal ≤ M ^ d.degree := pow_le_pow_right₀ hM (by omega)
      have hB_pow : (max 1 B) ^ t.sumArity ≤ ((max 1 B) ^ 2) ^ d.degree := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (le_max_left 1 B) (by omega)
      have h2_pow : (2 : ℝ) ^ (r₀ * t.numInternal + t.totalDyadicExcess eig r₀) ≤
          ((2 : ℝ) ^ E) ^ d.degree := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast ((2 : ℝ) ^ E),
          ← Real.rpow_mul zero_le_two]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        have h1 : (r₀ : ℝ) * (t.numInternal : ℝ) ≤ (r₀ : ℝ) * (d.degree : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : t.numInternal ≤ d.degree))
            (Nat.cast_nonneg r₀)
        rw [htdeg] at hexcess_bound
        calc (r₀ : ℝ) * (t.numInternal : ℝ) + (t.totalDyadicExcess eig r₀ : ℝ)
          _ ≤ (r₀ : ℝ) * (d.degree : ℝ) +
              (4 * (Fintype.card ι : ℝ) / (1 - (2 : ℝ) ^ (-(1 / α)))) * (d.degree : ℝ) :=
              add_le_add h1 hexcess_bound
          _ = E * (d.degree : ℝ) := by simp only [E]; ring
      calc ‖MvPowerSeries.coeff d (formalLinearizer eig f j)‖
        _ ≤ t.weight eig M B := hwt
        _ ≤ M ^ t.numInternal * (max 1 B) ^ t.sumArity *
            (2 : ℝ) ^ (r₀ * t.numInternal + t.totalDyadicExcess eig r₀) := hwt_bound
        _ ≤ M ^ d.degree * ((max 1 B) ^ 2) ^ d.degree * ((2 : ℝ) ^ E) ^ d.degree :=
            mul_le_mul (mul_le_mul hM_pow hB_pow (by positivity) (by positivity))
              h2_pow (by positivity) (by positivity)
        _ = R ^ d.degree := by rw [← mul_pow, ← mul_pow]

/-- **Unconditional Ultrametric Herman–Yoccoz–Siegel Linearization Theorem (Polydisc Convergence)**:
over any complete ultrametric normed field $K$, if $\lambda : \iota \to K$ satisfies a
$(C, \alpha)$-Siegel bound (`SatisfiesSiegelBoundWith eig C α`), then for any Cauchy parameters
$M \ge 1$ and $B \ge 0$, there exists a positive radius $r > 0$ (depending only on
$\lambda, C, \alpha, M, B$) such that for **every** formal power series map
$f : \iota \to K[[X_i]]$ tangent to $\mathrm{diag}(\lambda)$ with
$\|\mathrm{coeff}_e(f_j - \lambda_j X_j)\| \le M B^{\deg(e)}$ ($\deg(e) \ge 2$), the evaluated
monomial series $\sum_d \mathrm{coeff}_d(\mathrm{formalLinearizer}\,\lambda\,f\,j) x^d$ converges
in $K$ on the open polydisc $\|x_i\| < r$ ($\forall i \in \iota$). -/
theorem SatisfiesSiegelBoundWith.exists_radius_summable_eval_formalLinearizer_of_ultrametric
    [CompleteSpace K] {eig : ι → K} {C α : ℝ} (hS : SatisfiesSiegelBoundWith eig C α)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f],
        (∀ (j : ι) (e : ι →₀ ℕ), 2 ≤ e.degree →
          ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree) →
        ∀ (j : ι) {x : ι → K}, (∀ i : ι, ‖x i‖ < r) →
          Summable (fun d : ι →₀ ℕ ↦
            MvPowerSeries.coeff d (formalLinearizer eig f j) * d.prod (fun i k ↦ x i ^ k)) := by
  obtain ⟨R, hR1, hbound⟩ :=
    SatisfiesSiegelBoundWith.exists_coeff_bound_formalLinearizer_of_ultrametric hS hM hB
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨R⁻¹, inv_pos.mpr hRpos, fun f _ hf j x hx ↦ ?_⟩
  refine Summable.of_norm (summable_norm_series_mul_prod_of_coeff_bound (M := 1)
    (formalLinearizer eig f j) hRpos (fun d _ ↦ ?_) hx)
  rw [one_mul]
  exact hbound f hf j d

/-- **Unconditional Ultrametric Herman–Yoccoz–Siegel Linearization (`SatisfiesSiegelCondition`)**:
over any complete ultrametric normed field $K$, if $\lambda : \iota \to K$ satisfies the
Siegel–Diophantine condition (`SatisfiesSiegelCondition eig`), then for every convergent formal
power series map $f : \iota \to K[[X_i]]$ tangent to $\mathrm{diag}(\lambda)$, its canonical
formal linearizer converges on an open polydisc of positive radius $r > 0$. -/
theorem SatisfiesSiegelCondition.exists_radius_summable_eval_formalLinearizer_of_ultrametric
    [CompleteSpace K] {eig : ι → K} (hS : SatisfiesSiegelCondition eig)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (f : ι → MvPowerSeries ι K) [IsTangentToDiagonal eig f],
        (∀ (j : ι) (e : ι →₀ ℕ), 2 ≤ e.degree →
          ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree) →
        ∀ (j : ι) {x : ι → K}, (∀ i : ι, ‖x i‖ < r) →
          Summable (fun d : ι →₀ ℕ ↦
            MvPowerSeries.coeff d (formalLinearizer eig f j) * d.prod (fun i k ↦ x i ^ k)) := by
  obtain ⟨C, α, hCα⟩ := hS
  exact SatisfiesSiegelBoundWith.exists_radius_summable_eval_formalLinearizer_of_ultrametric
    hCα hM hB

end MainTheorems

end Dynamics
