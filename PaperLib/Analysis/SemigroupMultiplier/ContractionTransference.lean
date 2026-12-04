/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.PhasedPermTransference
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension

/-!
# Coifman–Weiss Transference for Discrete Mellin Polynomials of Contractions on Measure Spaces

This module lifts the weighted finite-matrix Coifman–Weiss transference bound
`MeasureTheory.norm_pow_mellinTotalConv_weightedMatrix_le` from
`PaperLib.Analysis.SemigroupMultiplier.PhasedPermTransference` to arbitrary measure spaces
`(α, μ)` for bounded operators `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` that contract `L¹(μ)`, `L^q(μ)`,
and `L^∞(μ)` ($1 < q \le 2$):

1. **Conditional expectation on finite disjoint measurable partitions**: proves $L^q(\mu)$
   contractivity of the orthogonal projection onto simple functions adapted to a finite disjoint
   collection of positive finite-measure atoms `E : Fin K → Set α`.
2. **Simple-function transference**: approximates the finite trajectory $\{T^j g\}_{j=0}^N$ in
   $L^q(\mu)$ by simple functions, compresses `T` to `Q ∘L T ∘L Q` on their common finite
   measurable refinement, verifies the weighted row/column $\ell^1$ contractivity hypotheses of
   `norm_pow_mellinTotalConv_weightedMatrix_le`, and passes the approximation error to $0$.
3. **General $L^2(\mu)$ transference**: extends the bound from simple functions to every
   `f : Lp ℂ 2 μ` via `ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc`.

## Main declarations

* `MeasureTheory.eLpNorm_mellinTotalConv_contraction_simpleFunc`: discrete Mellin polynomial
  $L^q(\mu)$ bound on simple functions in $L^2(\mu)$ ($1 < q \le 2$).
* `MeasureTheory.eLpNorm_mellinTotalConv_contraction`: full $L^q(\mu)$ bound on `Lp ℂ 2 μ`
  ($1 < q \le 2$).

## Source correspondence

* Literature: R. R. Coifman and G. Weiss, *Transference Methods in Analysis*, CBMS Regional
  Conference Series in Mathematics, No. 31, AMS, 1977; M. G. Cowling (1983), *Ann. of Math.* (2)
  **117**, 267–283.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix
open Filter MeasureTheory Set

namespace MeasureTheory

private lemma eLpNorm_condExpAtoms_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {K : ℕ} (E : Fin K → Set α) (hEm : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise fun i₁ i₂ ↦ Disjoint (E i₁) (E i₂)) (hE_pos : ∀ i, 0 < μ (E i))
    (hE_lt : ∀ i, μ (E i) < ∞) (e_lp : Fin K → Lp ℂ 2 μ)
    (he_ae : ∀ i, (e_lp i : α → ℂ) =ᵐ[μ] (E i).indicator (fun _ ↦ (1 : ℂ)))
    (Q : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hQ_eq : ∀ f : Lp ℂ 2 μ, (Q f : α → ℂ) =ᵐ[μ] fun x ↦
      ∑ i : Fin K, (((((μ (E i)).toReal)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) *
        (E i).indicator (fun _ ↦ (1 : ℂ)) x)
    {q : ℝ} (hq1 : 1 < q) (f : Lp ℂ 2 μ) :
    eLpNorm (Q f : α → ℂ) (ENNReal.ofReal q) μ ≤ eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1
  let p : ℝ := q / (q - 1)
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq1
  let coeff : Fin K → ℂ := fun i ↦ ((((μ (E i)).toReal)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ
  have hcoeff_le : ∀ i : Fin K,
      ‖coeff i‖ₑ ≤ (μ (E i))⁻¹ * ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ∂μ := by
    intro i
    have hinner : ⟪e_lp i, f⟫_ℂ = ∫ y in E i, (f : α → ℂ) y ∂μ := by
      rw [L2.inner_def]
      have hae : (fun y ↦ ⟪(e_lp i : α → ℂ) y, (f : α → ℂ) y⟫_ℂ) =ᵐ[μ]
          (E i).indicator (fun y ↦ (f : α → ℂ) y) := by
        filter_upwards [he_ae i] with y hy
        simp only [RCLike.inner_apply, hy]
        by_cases hyE : y ∈ E i <;> simp [hyE]
      rw [integral_congr_ae hae, integral_indicator (hEm i)]
    dsimp [coeff]
    rw [hinner, eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (hE_pos i).ne' (hE_lt i).ne),
      ENNReal.ofReal_toReal (hE_lt i).ne]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hcell : ∀ i : Fin K,
      μ (E i) * ‖coeff i‖ₑ ^ q ≤ ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := fun i ↦ by
    have hf_ae : AEMeasurable (fun y ↦ ‖(f : α → ℂ) y‖ₑ) (μ.restrict (E i)) :=
      (Lp.aestronglyMeasurable f).restrict.eNorm
    have h1_ae : AEMeasurable (fun _ : α ↦ (1 : ℝ≥0∞)) (μ.restrict (E i)) :=
      aemeasurable_const
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (E i)) hpq hf_ae h1_ae
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, one_mul] at hhold
    have hpow := ENNReal.rpow_le_rpow hhold hq0.le
    have hmul_p : (1 / p) * q = q - 1 := by
      dsimp [p]; field_simp [hq0.ne', hqm1.ne']
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, hmul_p] at hpow
    have hmul_q : μ (E i) * ((μ (E i))⁻¹ * ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ∂μ) ^ q ≤
        ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := by
      have hμ_ne0 : μ (E i) ≠ 0 := (hE_pos i).ne'
      have hμ_netop : μ (E i) ≠ ⊤ := (hE_lt i).ne
      calc μ (E i) * ((μ (E i))⁻¹ * ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ∂μ) ^ q
          = μ (E i) * ((μ (E i))⁻¹ ^ q * (∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ∂μ) ^ q) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        _ ≤ μ (E i) * ((μ (E i))⁻¹ ^ q *
              ((∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ) * (μ (E i)) ^ (q - 1))) := by
            gcongr
        _ = (μ (E i) * (μ (E i))⁻¹ ^ q * (μ (E i)) ^ (q - 1)) *
              ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := by ring
        _ = 1 * ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := by
            congr 1
            calc μ (E i) * (μ (E i))⁻¹ ^ q * (μ (E i)) ^ (q - 1)
                = μ (E i) ^ (1 : ℝ) * (μ (E i) ^ (-1 : ℝ)) ^ q * μ (E i) ^ (q - 1) := by
                  rw [ENNReal.rpow_one, ENNReal.rpow_neg_one]
              _ = μ (E i) ^ (1 : ℝ) * μ (E i) ^ (-q) * μ (E i) ^ (q - 1) := by
                  rw [← ENNReal.rpow_mul, neg_one_mul]
              _ = μ (E i) ^ ((1 + -q) + (q - 1)) := by
                  rw [← ENNReal.rpow_add 1 (-q) hμ_ne0 hμ_netop,
                    ← ENNReal.rpow_add (1 + -q) (q - 1) hμ_ne0 hμ_netop]
              _ = 1 := by norm_num [show 1 + -q + (q - 1) = 0 by ring]
        _ = ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := one_mul _
    calc μ (E i) * ‖coeff i‖ₑ ^ q
        ≤ μ (E i) * ((μ (E i))⁻¹ * ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ∂μ) ^ q := by
          gcongr; exact hcoeff_le i
      _ ≤ ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := hmul_q
  have hpq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq_ne ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq_ne ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _),
    ENNReal.toReal_ofReal hq0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hQ_norm_ae : (fun x ↦ ‖(Q f : α → ℂ) x‖ₑ ^ q) =ᵐ[μ]
      fun x ↦ ∑ i : Fin K, (E i).indicator (fun _ ↦ ‖coeff i‖ₑ ^ q) x := by
    filter_upwards [hQ_eq f] with x hx
    rw [hx]
    by_cases hex : ∃ i₀ : Fin K, x ∈ E i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq : ∀ j : Fin K, x ∈ E j ↔ j = i₀ := fun j ↦ by
        constructor
        · intro hj
          by_contra hne
          exact (hE_disj hne).le_bot ⟨hj, hi₀⟩
        · rintro rfl; exact hi₀
      have hsum1 :
          ∑ i : Fin K, coeff i * (E i).indicator (fun _ ↦ (1 : ℂ)) x = coeff i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hj; simp [(huniq j).not.mpr hj]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      have hsum2 :
          ∑ i : Fin K, (E i).indicator (fun _ ↦ ‖coeff i‖ₑ ^ q) x = ‖coeff i₀‖ₑ ^ q := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hj; simp [(huniq j).not.mpr hj]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      rw [hsum1, hsum2]
    · push Not at hex
      have hzero : ∀ i : Fin K, x ∉ E i := hex
      simp [hzero, hq0]
  rw [lintegral_congr_ae hQ_norm_ae,
    lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hEm i)]
  have hind_eq : ∀ i : Fin K,
      ∫⁻ x, (E i).indicator (fun _ ↦ ‖coeff i‖ₑ ^ q) x ∂μ = μ (E i) * ‖coeff i‖ₑ ^ q :=
    fun i ↦ by rw [lintegral_indicator (hEm i), setLIntegral_const, mul_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ hind_eq i]
  calc ∑ i : Fin K, μ (E i) * ‖coeff i‖ₑ ^ q
      ≤ ∑ i : Fin K, ∫⁻ y in E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ :=
        Finset.sum_le_sum fun i _ ↦ hcell i
    _ = ∫⁻ y in ⋃ i : Fin K, E i, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := by
        rw [lintegral_iUnion hEm hE_disj, tsum_fintype]
    _ ≤ ∫⁻ y, ‖(f : α → ℂ) y‖ₑ ^ q ∂μ := setLIntegral_le_lintegral _ _

/-- **Simple-function Coifman–Weiss transference**: for any measure space `(α, μ)`, any
$T : L^2(\mu) \to L^2(\mu)$ contracting $L^1(\mu)$, $L^q(\mu)$, and $L^\infty(\mu)$
($1 < q \le 2$), and any simple function $g \in L^2(\mu)$, the discrete Mellin polynomial
$\sum_{k=0}^N a_{u,N}(k) T^k g$ satisfies the uniform $L^q(\mu)$ bound with constant
`mellinTotalConvConst q u`. -/
theorem eLpNorm_mellinTotalConv_contraction_simpleFunc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT1 : ∀ f : Lp ℂ 2 μ, eLpNorm (T f : α → ℂ) 1 μ ≤ eLpNorm (f : α → ℂ) 1 μ)
    (hTtop : ∀ f : Lp ℂ 2 μ, eLpNorm (T f : α → ℂ) ⊤ μ ≤ eLpNorm (f : α → ℂ) ⊤ μ)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hTq : ∀ f : Lp ℂ 2 μ,
      eLpNorm (T f : α → ℂ) (ENNReal.ofReal q) μ ≤ eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ)
    (u : ℝ) (N : ℕ) (g : SimpleFunc α ℂ) (hg : MemLp g 2 μ) :
    eLpNorm ((∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) • (T ^ k) (hg.toLp g) : Lp ℂ 2 μ) : α → ℂ)
        (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (g : α → ℂ) (ENNReal.ofReal q) μ := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hqE0 : qE ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqEtop : qE ≠ ∞ := ENNReal.ofReal_ne_top
  have hqE_ge1 : 1 ≤ qE := ENNReal.one_le_ofReal.mpr hq1.le
  let f₀ : Lp ℂ 2 μ := hg.toLp g
  have hg_q : MemLp (g : α → ℂ) qE μ :=
    (SimpleFunc.memLp_iff hqE0 hqEtop).mpr
      ((SimpleFunc.memLp_iff two_ne_zero ENNReal.ofNat_ne_top).mp hg)
  have hf₀_q : MemLp (f₀ : α → ℂ) qE μ := hg_q.ae_eq hg.coeFn_toLp.symm
  let traj : ℕ → Lp ℂ 2 μ := fun k ↦ (T ^ k) f₀
  have hT_pow_q : ∀ k : ℕ, eLpNorm (traj k : α → ℂ) qE μ ≤ eLpNorm (f₀ : α → ℂ) qE μ := by
    intro k
    induction k with
    | zero => simp [traj]
    | succ k ih =>
      have hk : traj (k + 1) = T (traj k) := by
        dsimp [traj]
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hk]
      exact (hTq (traj k)).trans ih
  have htraj_mem_q : ∀ k : ℕ, MemLp (traj k : α → ℂ) qE μ := fun k ↦
    (hT_pow_q k).trans_lt hf₀_q.eLpNorm_lt_top
  let S_ker : ℝ≥0∞ := ∑ k ∈ Finset.range (N + 1), ‖mellinTotalKernel u N (k : ℤ)‖ₑ
  have hS_ker_top : S_ker ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
  have hsum_eps : ∀ ε : ℝ, 0 < ε →
      eLpNorm ((∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) • traj k : Lp ℂ 2 μ) : α → ℂ) qE μ ≤
        ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (g : α → ℂ) qE μ +
          ENNReal.ofReal ε := by
    intro ε hε
    let M : ℝ := 2 * (S_ker.toReal + 1) * ((N : ℝ) + 1)
    have hMpos : 0 < M := by positivity
    let δ₀ : ℝ≥0∞ := ENNReal.ofReal (ε / M)
    have hδ₀0 : δ₀ ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hε hMpos)).ne'
    let s₀_fn : Fin (N + 1) → SimpleFunc α ℂ := fun j ↦
      if hj : j.1 = 0 then g
      else Classical.choose ((htraj_mem_q j.1).exists_simpleFunc_eLpNorm_sub_lt hqEtop hδ₀0)
    have hs_q : ∀ j : Fin (N + 1), MemLp (s₀_fn j : α → ℂ) qE μ := fun j ↦ by
      dsimp only [s₀_fn]
      split_ifs with hj
      · exact hg_q
      · exact (Classical.choose_spec
          ((htraj_mem_q j.1).exists_simpleFunc_eLpNorm_sub_lt hqEtop hδ₀0)).2
    have hs_2 : ∀ j : Fin (N + 1), MemLp (s₀_fn j : α → ℂ) 2 μ := fun j ↦
      (SimpleFunc.memLp_iff two_ne_zero ENNReal.ofNat_ne_top).mpr
        ((SimpleFunc.memLp_iff hqE0 hqEtop).mp (hs_q j))
    have hs_err : ∀ j : Fin (N + 1),
        eLpNorm ((s₀_fn j : α → ℂ) - (traj j.1 : α → ℂ)) qE μ ≤ δ₀ := fun j ↦ by
      dsimp only [s₀_fn]
      split_ifs with hj
      · have hae : (g : α → ℂ) - (traj j.1 : α → ℂ) =ᵐ[μ] 0 := by
          filter_upwards [hg.coeFn_toLp] with x hx
          simp [traj, f₀, hj, hx]
        rw [eLpNorm_congr_ae hae, eLpNorm_zero]
        exact bot_le
      · have hlt := (Classical.choose_spec
            ((htraj_mem_q j.1).exists_simpleFunc_eLpNorm_sub_lt hqEtop hδ₀0)).1
        rw [← eLpNorm_neg, neg_sub] at hlt
        exact hlt.le
    let Φ : α → (Fin (N + 1) → ℂ) := fun x j ↦ s₀_fn j x
    let S_all : Finset (Fin (N + 1) → ℂ) := Fintype.piFinset fun j ↦ (s₀_fn j).range
    let atoms : Finset (Fin (N + 1) → ℂ) :=
      S_all.filter (fun v ↦ v ≠ 0 ∧ 0 < μ (Φ ⁻¹' {v}))
    let zeros : Finset (Fin (N + 1) → ℂ) :=
      S_all.filter (fun v ↦ v ≠ 0 ∧ μ (Φ ⁻¹' {v}) = 0)
    let K : ℕ := atoms.card
    let eAtoms : Fin K ≃ atoms := (Finset.equivFin atoms).symm
    let v_of : Fin K → (Fin (N + 1) → ℂ) := fun i ↦ (eAtoms i).1
    let E : Fin K → Set α := fun i ↦ Φ ⁻¹' {v_of i}
    have hEm : ∀ i : Fin K, MeasurableSet (E i) := fun i ↦ by
      have hpre : E i = ⋂ j : Fin (N + 1), (s₀_fn j) ⁻¹' {v_of i j} := by
        ext x
        simp [E, Φ, Set.mem_iInter, funext_iff]
      rw [hpre]
      exact MeasurableSet.iInter fun j ↦ (s₀_fn j).measurableSet_preimage _
    have hE_disj : Pairwise fun i₁ i₂ ↦ Disjoint (E i₁) (E i₂) := fun i₁ i₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hv_eq : v_of i₁ = v_of i₂ := by
        have h1 : Φ x = v_of i₁ := hx₁
        have h2 : Φ x = v_of i₂ := hx₂
        exact h1.symm.trans h2
      exact hne (eAtoms.injective (Subtype.ext hv_eq))
    have hE_pos : ∀ i : Fin K, 0 < μ (E i) := fun i ↦
      (Finset.mem_filter.mp (eAtoms i).2).2.2
    have hE_lt : ∀ i : Fin K, μ (E i) < ∞ := fun i ↦ by
      have hne0 : v_of i ≠ 0 := (Finset.mem_filter.mp (eAtoms i).2).2.1
      have hex : ∃ j₀ : Fin (N + 1), v_of i j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hne0 (funext h)
      obtain ⟨j₀, hj₀⟩ := hex
      have hsub : E i ⊆ (s₀_fn j₀) ⁻¹' {v_of i j₀} := fun x hx ↦ by
        have h1 : Φ x = v_of i := hx
        simpa [Φ] using congrFun h1 j₀
      exact (measure_mono hsub).trans_lt
        (SimpleFunc.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top
          (s₀_fn j₀) (hs_2 j₀) (v_of i j₀) hj₀)
    let w : Fin K → ℝ := fun i ↦ (μ (E i)).toReal
    have hw_pos : ∀ i : Fin K, 0 < w i := fun i ↦
      ENNReal.toReal_pos (hE_pos i).ne' (hE_lt i).ne
    have hw_ofReal : ∀ i : Fin K, ENNReal.ofReal (w i) = μ (E i) := fun i ↦
      ENNReal.ofReal_toReal (hE_lt i).ne
    let e_lp : Fin K → Lp ℂ 2 μ := fun i ↦
      indicatorConstLp 2 (hEm i) (hE_lt i).ne (1 : ℂ)
    have he_ae : ∀ i : Fin K, (e_lp i : α → ℂ) =ᵐ[μ] (E i).indicator (fun _ ↦ (1 : ℂ)) :=
      fun i ↦ indicatorConstLp_coeFn
    let y : Fin (N + 1) → Lp ℂ 2 μ := fun j ↦ (hs_2 j).toLp (s₀_fn j : α → ℂ)
    have hy_sum : ∀ j : Fin (N + 1), y j = ∑ i : Fin K, (v_of i j) • e_lp i := fun j ↦ by
      apply Lp.ext
      let Z : Set α := ⋃ v ∈ zeros, Φ ⁻¹' {v}
      have hZ_null : μ Z = 0 :=
        (measure_biUnion_null_iff zeros.countable_toSet).mpr fun v hv ↦
          (Finset.mem_filter.mp hv).2.2
      have hZ_ae : ∀ᵐ x ∂μ, x ∉ Z := ae_iff.mpr (by convert hZ_null using 2; ext x; simp)
      have hae_sum : ((∑ i : Fin K, (v_of i j) • e_lp i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
          fun x ↦ ∑ i : Fin K, v_of i j * (E i).indicator (fun _ ↦ (1 : ℂ)) x := by
        have h1 : ((∑ i : Fin K, (v_of i j) • e_lp i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
            fun x ↦ ∑ i : Fin K, ((v_of i j • e_lp i : Lp ℂ 2 μ) : α → ℂ) x :=
          (Lp.coeFn_finsetSum Finset.univ
            (fun i : Fin K ↦ (v_of i j) • e_lp i)).mono fun x hx ↦ by
              simpa [Finset.sum_apply] using hx
        have h2 : (fun x ↦ ∑ i : Fin K, ((v_of i j • e_lp i : Lp ℂ 2 μ) : α → ℂ) x) =ᵐ[μ]
            fun x ↦ ∑ i : Fin K, v_of i j * (E i).indicator (fun _ ↦ (1 : ℂ)) x := by
          have hall : ∀ᵐ x ∂μ, ∀ i : Fin K,
              ((v_of i j • e_lp i : Lp ℂ 2 μ) : α → ℂ) x =
                v_of i j * (E i).indicator (fun _ ↦ (1 : ℂ)) x := by
            rw [ae_all_iff]
            intro i
            filter_upwards [Lp.coeFn_smul (v_of i j) (e_lp i), he_ae i] with x hx1 hx2
            rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
          filter_upwards [hall] with x hx
          exact Finset.sum_congr rfl fun i _ ↦ hx i
        exact h1.trans h2
      filter_upwards [(hs_2 j).coeFn_toLp, hae_sum, hZ_ae] with x hx1 hx2 hxZ
      rw [hx1, hx2]
      by_cases hΦ0 : Φ x = 0
      · have hs0 : s₀_fn j x = 0 := congrFun hΦ0 j
        have hnotE : ∀ i : Fin K, x ∉ E i := fun i hxE ↦
          (Finset.mem_filter.mp (eAtoms i).2).2.1 (hxE.symm.trans hΦ0)
        simp [hs0, hnotE]
      · have hΦS : Φ x ∈ S_all := Fintype.mem_piFinset.mpr fun j' ↦ by
          change s₀_fn j' x ∈ (s₀_fn j').range
          exact SimpleFunc.mem_range.mpr ⟨x, rfl⟩
        have hpos : 0 < μ (Φ ⁻¹' {Φ x}) := by
          by_contra h0
          have hzero : μ (Φ ⁻¹' {Φ x}) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          have hmemZ : Φ x ∈ zeros := Finset.mem_filter.mpr ⟨hΦS, hΦ0, hzero⟩
          exact hxZ (Set.mem_biUnion hmemZ rfl)
        have hmemA : Φ x ∈ atoms := Finset.mem_filter.mpr ⟨hΦS, hΦ0, hpos⟩
        let i₀ : Fin K := eAtoms.symm ⟨Φ x, hmemA⟩
        have hi₀ : v_of i₀ = Φ x :=
          congrArg Subtype.val (eAtoms.apply_symm_apply ⟨Φ x, hmemA⟩)
        have hxE : x ∈ E i₀ := by simp [E, hi₀]
        have huniq : ∀ i : Fin K, i ≠ i₀ → x ∉ E i := fun i hne hxE' ↦ by
          have : v_of i = v_of i₀ := hxE'.symm.trans hxE
          exact hne (eAtoms.injective (Subtype.ext this))
        rw [Finset.sum_eq_single i₀]
        · simp [hxE, hi₀, Φ]
        · intro i _ hne; simp [huniq i hne]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    let Q : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := ∑ i : Fin K,
      (((w i)⁻¹ : ℝ) : ℂ) • (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ) (e_lp i)).smulRight (e_lp i)
    have hQ_ae : ∀ f : Lp ℂ 2 μ, (Q f : α → ℂ) =ᵐ[μ] fun x ↦
        ∑ i : Fin K, ((((μ (E i)).toReal)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ *
          (E i).indicator (fun _ ↦ (1 : ℂ)) x := fun f ↦ by
      have hQ_apply :
          Q f = ∑ i : Fin K, ((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) • e_lp i := by
        simp only [Q, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          InnerProductSpace.toDual_apply_apply, smul_smul]
      rw [hQ_apply]
      have h1 : ((∑ i : Fin K, ((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) • e_lp i : Lp ℂ 2 μ) :
            α → ℂ) =ᵐ[μ] fun x ↦ ∑ i : Fin K,
              ((((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) • e_lp i : Lp ℂ 2 μ) : α → ℂ) x :=
        (Lp.coeFn_finsetSum Finset.univ
          (fun i : Fin K ↦ ((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) • e_lp i)).mono fun x hx ↦ by
            simpa [Finset.sum_apply] using hx
      have hall : ∀ᵐ x ∂μ, ∀ i : Fin K,
          ((((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) • e_lp i : Lp ℂ 2 μ) : α → ℂ) x =
            ((((μ (E i)).toReal)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ *
              (E i).indicator (fun _ ↦ (1 : ℂ)) x := by
        rw [ae_all_iff]
        intro i
        filter_upwards [Lp.coeFn_smul ((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, f⟫_ℂ) (e_lp i),
          he_ae i] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
      filter_upwards [h1, hall] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun i _ ↦ hx2 i
    have hQ_contr : ∀ f : Lp ℂ 2 μ, eLpNorm (Q f : α → ℂ) qE μ ≤ eLpNorm (f : α → ℂ) qE μ :=
      eLpNorm_condExpAtoms_le μ E hEm hE_disj hE_pos hE_lt e_lp he_ae Q hQ_ae hq1
    have hinner_ee : ∀ i j : Fin K,
        ⟪e_lp i, e_lp j⟫_ℂ = if i = j then ((w i : ℝ) : ℂ) else 0 := fun i j ↦ by
      rw [L2.inner_def]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        have hae : (fun x ↦ ⟪(e_lp i : α → ℂ) x, (e_lp i : α → ℂ) x⟫_ℂ) =ᵐ[μ]
            (E i).indicator (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [he_ae i] with x hx
          simp only [RCLike.inner_apply, hx]
          by_cases hxE : x ∈ E i <;> simp [hxE]
        rw [integral_congr_ae hae, integral_indicator (hEm i), setIntegral_const,
          Complex.real_smul, mul_one, Measure.real_def]
      · rw [ite_eq_right hij]
        have hae : (fun x ↦ ⟪(e_lp i : α → ℂ) x, (e_lp j : α → ℂ) x⟫_ℂ) =ᵐ[μ] 0 := by
          filter_upwards [he_ae i, he_ae j] with x hxi hxj
          simp only [RCLike.inner_apply, hxi, hxj]
          by_cases hxE : x ∈ E i
          · have hxnot : x ∉ E j := fun hxjE ↦ (hE_disj hij).le_bot ⟨hxE, hxjE⟩
            simp [hxE, hxnot]
          · simp [hxE]
        rw [integral_congr_ae hae]
        simp
    have hQ_e : ∀ j : Fin K, Q (e_lp j) = e_lp j := fun j ↦ by
      simp only [Q, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        InnerProductSpace.toDual_apply_apply, smul_smul]
      rw [Finset.sum_eq_single j]
      · simp only [hinner_ee j j, ↓reduceIte]
        have hne : ((w j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos j).ne'
        rw [show (((w j)⁻¹ : ℝ) : ℂ) * (w j : ℂ) = 1 by push_cast; exact inv_mul_cancel₀ hne,
          one_smul]
      · intro i _ hij
        simp [hinner_ee i j, hij]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hQ_y : ∀ j : Fin (N + 1), Q (y j) = y j := fun j ↦ by
      rw [hy_sum j, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hQ_e i]
    let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Q ∘L T ∘L Q
    have hA_contr : ∀ f : Lp ℂ 2 μ, eLpNorm (A f : α → ℂ) qE μ ≤ eLpNorm (f : α → ℂ) qE μ :=
      fun f ↦ (hQ_contr (T (Q f))).trans ((hTq (Q f)).trans (hQ_contr f))
    let B : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j ↦
      (((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, T (e_lp j)⟫_ℂ
    have hA_e : ∀ j : Fin K, A (e_lp j) = ∑ i : Fin K, B i j • e_lp i := fun j ↦ by
      change Q (T (Q (e_lp j))) = _
      rw [hQ_e j]
      simp only [Q, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        InnerProductSpace.toDual_apply_apply, smul_smul, B, Matrix.of_apply]
    have hA_pow : ∀ k : ℕ, ∀ v : Fin K → ℂ,
        (A ^ k) (∑ i : Fin K, v i • e_lp i) = ∑ i : Fin K, ((B ^ k) *ᵥ v) i • e_lp i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro v
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_sum]
        simp_rw [map_smul, hA_e, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, pow_succ', ← Matrix.mulVec_mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hB_row : ∀ i : Fin K, ∑ j : Fin K, ‖B i j‖ ≤ 1 := fun i ↦ by
      let θ : Fin K → ℂ := fun j ↦ if B i j = 0 then 1 else ((‖B i j‖ : ℝ) : ℂ) / B i j
      have hθ_norm : ∀ j : Fin K, ‖θ j‖ = 1 := fun j ↦ by
        dsimp [θ]
        split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      have hθ_mul : ∀ j : Fin K, θ j * B i j = ((‖B i j‖ : ℝ) : ℂ) := fun j ↦ by
        dsimp [θ]
        split_ifs with h0
        · simp [h0]
        · exact div_mul_cancel₀ _ h0
      let φ : Lp ℂ 2 μ := ∑ j : Fin K, θ j • e_lp j
      have hφ_ae : (φ : α → ℂ) =ᵐ[μ]
          fun x ↦ ∑ j : Fin K, θ j * (E j).indicator (fun _ ↦ (1 : ℂ)) x := by
        have h1 : (φ : α → ℂ) =ᵐ[μ]
            fun x ↦ ∑ j : Fin K, ((θ j • e_lp j : Lp ℂ 2 μ) : α → ℂ) x :=
          (Lp.coeFn_finsetSum Finset.univ (fun j : Fin K ↦ θ j • e_lp j)).mono fun x hx ↦ by
            simpa [φ, Finset.sum_apply] using hx
        have hall : ∀ᵐ x ∂μ, ∀ j : Fin K,
            ((θ j • e_lp j : Lp ℂ 2 μ) : α → ℂ) x =
              θ j * (E j).indicator (fun _ ↦ (1 : ℂ)) x := by
          rw [ae_all_iff]
          intro j
          filter_upwards [Lp.coeFn_smul (θ j) (e_lp j), he_ae j] with x hx1 hx2
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
        filter_upwards [h1, hall] with x hx1 hx2
        rw [hx1]
        exact Finset.sum_congr rfl fun j _ ↦ hx2 j
      have hφ_top : eLpNorm (φ : α → ℂ) ⊤ μ ≤ 1 := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable φ), eLpNormEssSup_congr_ae hφ_ae]
        refine (eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall fun x ↦ ?_)).trans_eq
          ENNReal.ofReal_one
        by_cases hex : ∃ j₀ : Fin K, x ∈ E j₀
        · obtain ⟨j₀, hj₀⟩ := hex
          have hsum :
              ∑ j : Fin K, θ j * (E j).indicator (fun _ ↦ (1 : ℂ)) x = θ j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp [hj₀]
            · intro j _ hne
              have hnot : x ∉ E j := fun hj ↦ (hE_disj hne).le_bot ⟨hj, hj₀⟩
              simp [hnot]
            · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
          rw [hsum, hθ_norm j₀]
        · push Not at hex
          simp [hex]
      have hTφ_top : eLpNorm (T φ : α → ℂ) ⊤ μ ≤ 1 := (hTtop φ).trans hφ_top
      have hTφ_ae : ∀ᵐ x ∂μ, ‖(T φ : α → ℂ) x‖ₑ ≤ 1 := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hTφ_top
        filter_upwards [eNorm_ae_le_eLpNormEssSup (T φ : α → ℂ) μ] with x hx
        exact hx.trans hTφ_top
      have hinner_eq :
          ⟪e_lp i, T φ⟫_ℂ = ((w i : ℝ) : ℂ) * ∑ j : Fin K, ((‖B i j‖ : ℝ) : ℂ) := by
        have hTφ_sum : T φ = ∑ j : Fin K, θ j • T (e_lp j) := by
          dsimp [φ]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ map_smul T _ _
        rw [hTφ_sum, inner_sum]
        have hterm : ∀ j : Fin K, ⟪e_lp i, θ j • T (e_lp j)⟫_ℂ =
            ((w i : ℝ) : ℂ) * ((‖B i j‖ : ℝ) : ℂ) := fun j ↦ by
          rw [inner_smul_right, ← hθ_mul j]
          have hwi : (((w i)⁻¹ : ℝ) : ℂ) * (w i : ℂ) = 1 := by
            push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos i).ne')
          calc θ j * ⟪e_lp i, T (e_lp j)⟫_ℂ
              = θ j * ((w i : ℂ) * ((((w i)⁻¹ : ℝ) : ℂ) * ⟪e_lp i, T (e_lp j)⟫_ℂ)) := by
                rw [← mul_assoc (w i : ℂ), mul_comm (w i : ℂ), hwi, one_mul]
            _ = (w i : ℂ) * (θ j * B i j) := by dsimp [B]; ring
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum]
      have hinner_int : ⟪e_lp i, T φ⟫_ℂ = ∫ x in E i, (T φ : α → ℂ) x ∂μ := by
        rw [L2.inner_def]
        have hae : (fun x ↦ ⟪(e_lp i : α → ℂ) x, (T φ : α → ℂ) x⟫_ℂ) =ᵐ[μ]
            (E i).indicator (T φ : α → ℂ) := by
          filter_upwards [he_ae i] with x hx
          simp only [RCLike.inner_apply, hx]
          by_cases hxE : x ∈ E i <;> simp [hxE]
        rw [integral_congr_ae hae, integral_indicator (hEm i)]
      have hle_en : ENNReal.ofReal (w i * ∑ j : Fin K, ‖B i j‖) ≤ μ (E i) := by
        have hnorm_sum : ‖((w i : ℝ) : ℂ) * ∑ j : Fin K, ((‖B i j‖ : ℝ) : ℂ)‖ =
            w i * ∑ j : Fin K, ‖B i j‖ := by
          rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_of_nonneg
              (mul_nonneg (hw_pos i).le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
        rw [← hnorm_sum, ← hinner_eq, hinner_int, ofReal_norm]
        calc ‖∫ x in E i, (T φ : α → ℂ) x ∂μ‖ₑ
            ≤ ∫⁻ x in E i, ‖(T φ : α → ℂ) x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ _x in E i, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae (ae_restrict_of_ae hTφ_ae)
          _ = μ (E i) := by simp
      rw [← hw_ofReal i, ENNReal.ofReal_le_ofReal_iff (hw_pos i).le] at hle_en
      exact (le_div_iff₀' (hw_pos i)).mpr hle_en |>.trans_eq (div_self (hw_pos i).ne')
    have hB_col : ∀ j : Fin K, ∑ i : Fin K, w i * ‖B i j‖ ≤ w j := fun j ↦ by
      have hterm : ∀ i : Fin K, ENNReal.ofReal (w i * ‖B i j‖) ≤
          ∫⁻ x in E i, ‖(T (e_lp j) : α → ℂ) x‖ₑ ∂μ := fun i ↦ by
        have heq : ‖⟪e_lp i, T (e_lp j)⟫_ℂ‖ = w i * ‖B i j‖ := by
          have hwi : ((w i : ℝ) : ℂ) * B i j = ⟪e_lp i, T (e_lp j)⟫_ℂ := by
            dsimp [B]
            rw [← mul_assoc]
            have hne : ((w i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos i).ne'
            rw [show (w i : ℂ) * (((w i)⁻¹ : ℝ) : ℂ) = 1 by
                push_cast; exact mul_inv_cancel₀ hne,
              one_mul]
          rw [← hwi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos i).le]
        have hinner_int : ⟪e_lp i, T (e_lp j)⟫_ℂ = ∫ x in E i, (T (e_lp j) : α → ℂ) x ∂μ := by
          rw [L2.inner_def]
          have hae : (fun x ↦ ⟪(e_lp i : α → ℂ) x, (T (e_lp j) : α → ℂ) x⟫_ℂ) =ᵐ[μ]
              (E i).indicator (T (e_lp j) : α → ℂ) := by
            filter_upwards [he_ae i] with x hx
            simp only [RCLike.inner_apply, hx]
            by_cases hxE : x ∈ E i <;> simp [hxE]
          rw [integral_congr_ae hae, integral_indicator (hEm i)]
        rw [← heq, hinner_int, ofReal_norm]
        exact eNorm_integral_le_lintegral_eNorm _
      have hsum_en : ENNReal.ofReal (∑ i : Fin K, w i * ‖B i j‖) ≤ ENNReal.ofReal (w j) := by
        rw [ENNReal.ofReal_sum_of_nonneg
            (fun i _ ↦ mul_nonneg (hw_pos i).le (norm_nonneg _)),
          hw_ofReal j]
        calc ∑ i : Fin K, ENNReal.ofReal (w i * ‖B i j‖)
            ≤ ∑ i : Fin K, ∫⁻ x in E i, ‖(T (e_lp j) : α → ℂ) x‖ₑ ∂μ :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ∫⁻ x in ⋃ i : Fin K, E i, ‖(T (e_lp j) : α → ℂ) x‖ₑ ∂μ := by
              rw [lintegral_iUnion hEm hE_disj, tsum_fintype]
          _ ≤ ∫⁻ x, ‖(T (e_lp j) : α → ℂ) x‖ₑ ∂μ := setLIntegral_le_lintegral _ _
          _ = eLpNorm (T (e_lp j) : α → ℂ) 1 μ := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
                (Lp.aestronglyMeasurable _)]
              simp
          _ ≤ eLpNorm (e_lp j : α → ℂ) 1 μ := hT1 (e_lp j)
          _ = μ (E j) := by
              rw [eLpNorm_congr_ae (he_ae j),
                eLpNorm_indicator_const (hEm j).nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
              simp
      exact (ENNReal.ofReal_le_ofReal_iff (hw_pos j).le).mp hsum_en
    have hnorm_sum_e : ∀ u_vec : Fin K → ℂ,
        eLpNorm ((∑ i : Fin K, u_vec i • e_lp i : Lp ℂ 2 μ) : α → ℂ) qE μ =
          ENNReal.ofReal ((∑ i : Fin K, w i * ‖u_vec i‖ ^ q) ^ (1 / q)) := fun u_vec ↦ by
      have hae : ((∑ i : Fin K, u_vec i • e_lp i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
          fun x ↦ ∑ i : Fin K, u_vec i * (E i).indicator (fun _ ↦ (1 : ℂ)) x := by
        have h1 : ((∑ i : Fin K, u_vec i • e_lp i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
            fun x ↦ ∑ i : Fin K, ((u_vec i • e_lp i : Lp ℂ 2 μ) : α → ℂ) x :=
          (Lp.coeFn_finsetSum Finset.univ (fun i : Fin K ↦ u_vec i • e_lp i)).mono fun x hx ↦ by
            simpa [Finset.sum_apply] using hx
        have hall : ∀ᵐ x ∂μ, ∀ i : Fin K,
            ((u_vec i • e_lp i : Lp ℂ 2 μ) : α → ℂ) x =
              u_vec i * (E i).indicator (fun _ ↦ (1 : ℂ)) x := by
          rw [ae_all_iff]
          intro i
          filter_upwards [Lp.coeFn_smul (u_vec i) (e_lp i), he_ae i] with x hx1 hx2
          rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
        filter_upwards [h1, hall] with x hx1 hx2
        rw [hx1]
        exact Finset.sum_congr rfl fun i _ ↦ hx2 i
      have hnorm_ae :
          (fun x ↦ ‖((∑ i : Fin K, u_vec i • e_lp i : Lp ℂ 2 μ) : α → ℂ) x‖ₑ ^ q) =ᵐ[μ]
            fun x ↦ ∑ i : Fin K, (E i).indicator (fun _ ↦ ‖u_vec i‖ₑ ^ q) x := by
        filter_upwards [hae] with x hx
        rw [hx]
        by_cases hex : ∃ i₀ : Fin K, x ∈ E i₀
        · obtain ⟨i₀, hi₀⟩ := hex
          have hsum1 :
              ∑ i : Fin K, u_vec i * (E i).indicator (fun _ ↦ (1 : ℂ)) x = u_vec i₀ := by
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hne
              have hnot : x ∉ E i := fun hi ↦ (hE_disj hne).le_bot ⟨hi, hi₀⟩
              simp [hnot]
            · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          have hsum2 : ∑ i : Fin K, (E i).indicator (fun _ ↦ ‖u_vec i‖ₑ ^ q) x =
              ‖u_vec i₀‖ₑ ^ q := by
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hne
              have hnot : x ∉ E i := fun hi ↦ (hE_disj hne).le_bot ⟨hi, hi₀⟩
              simp [hnot]
            · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
          rw [hsum1, hsum2]
        · push Not at hex
          simp [hex, hq0]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE0 hqEtop (Lp.aestronglyMeasurable _),
        ENNReal.toReal_ofReal hq0.le, lintegral_congr_ae hnorm_ae,
        lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hEm i)]
      have hterm : ∀ i : Fin K,
          ∫⁻ x, (E i).indicator (fun _ ↦ ‖u_vec i‖ₑ ^ q) x ∂μ =
            ENNReal.ofReal (w i * ‖u_vec i‖ ^ q) := fun i ↦ by
        rw [lintegral_indicator (hEm i), setLIntegral_const, mul_comm, ← hw_ofReal i,
          ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul (hw_pos i).le]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw_pos i).le
          (Real.rpow_nonneg (norm_nonneg _) q)),
        ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le
          (Real.rpow_nonneg (norm_nonneg _) q)) (by positivity)]
    let v₀ : Fin K → ℂ := fun i ↦ v_of i 0
    have hf₀_sum : f₀ = ∑ i : Fin K, v₀ i • e_lp i := by
      have h0 := hy_sum 0
      have hs0 : s₀_fn 0 = g := by simp [s₀_fn]
      have hy0 : y 0 = f₀ := by
        apply Lp.ext
        filter_upwards [(hs_2 0).coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, hs0]
      exact hy0.symm.trans h0
    have hA_poly_bound : eLpNorm ((∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) • (A ^ k) f₀ : Lp ℂ 2 μ) : α → ℂ) qE μ ≤
        ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (g : α → ℂ) qE μ := by
      have hsum_vec : (∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) • (A ^ k) f₀) =
          ∑ i : Fin K, (∑ k ∈ Finset.range (N + 1),
            mellinTotalKernel u N (k : ℤ) • ((B ^ k) *ᵥ v₀)) i • e_lp i := by
        rw [hf₀_sum]
        have hstep : ∀ k ∈ Finset.range (N + 1),
            mellinTotalKernel u N (k : ℤ) • (A ^ k) (∑ i : Fin K, v₀ i • e_lp i) =
              ∑ i : Fin K, (mellinTotalKernel u N (k : ℤ) * ((B ^ k) *ᵥ v₀) i) • e_lp i :=
          fun k _ ↦ by
            rw [hA_pow k v₀, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]
        simp [Finset.sum_apply]
      rw [hsum_vec, hnorm_sum_e, eLpNorm_congr_ae hg.coeFn_toLp.symm]
      change _ ≤ ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (f₀ : α → ℂ) qE μ
      rw [hf₀_sum, hnorm_sum_e]
      have hc0 : 0 ≤ mellinTotalConvConst q u :=
        (one_le_mellinTotalConvConst q u).trans' zero_le_one
      rw [← ENNReal.ofReal_mul hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmat :=
        norm_pow_mellinTotalConv_weightedMatrix_le w hw_pos B hB_row hB_col hq1 hq2 u N v₀
      have hpow_le := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_pos i).le (Real.rpow_nonneg (norm_nonneg _) q))
        hmat (show (0 : ℝ) ≤ 1 / q by positivity)
      rw [Real.mul_rpow (Real.rpow_nonneg hc0 q)
          (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (hw_pos i).le (Real.rpow_nonneg (norm_nonneg _) q)),
        ← Real.rpow_mul hc0, mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow_le
      exact hpow_le
    let s₀_nat : ℕ → SimpleFunc α ℂ := fun j ↦
      if hj : j < N + 1 then s₀_fn ⟨j, hj⟩ else 0
    have hs_nat_err : ∀ j : ℕ, j < N + 1 →
        eLpNorm ((s₀_nat j : α → ℂ) - (traj j : α → ℂ)) qE μ ≤ δ₀ := fun j hj ↦ by
      simp only [s₀_nat, hj, ↓reduceDIte]
      exact hs_err ⟨j, hj⟩
    have herr_ind : ∀ k : ℕ, ∀ hk : k ≤ N,
        eLpNorm (((A ^ k) f₀ - y ⟨k, Nat.lt_succ_of_le hk⟩ : Lp ℂ 2 μ) : α → ℂ) qE μ +
          eLpNorm ((y ⟨k, Nat.lt_succ_of_le hk⟩ - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ ≤
          2 * ∑ j ∈ Finset.Icc 1 k,
            eLpNorm ((s₀_nat j : α → ℂ) - (traj j : α → ℂ)) qE μ := by
      intro k hk
      induction k with
      | zero =>
        have hy0 : y ⟨0, Nat.lt_succ_of_le hk⟩ = f₀ := by
          apply Lp.ext
          have hs0 : s₀_fn ⟨0, Nat.lt_succ_of_le hk⟩ = g := by simp [s₀_fn]
          filter_upwards [(hs_2 ⟨0, _⟩).coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, hs0]
        rw [hy0]
        simp only [pow_zero, one_apply_eq_self, sub_self, traj]
        rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero, add_zero]
        exact bot_le
      | succ k ih =>
        have hk_le : k ≤ N := by omega
        have hk1_lt : k + 1 < N + 1 := Nat.lt_succ_of_le hk
        have hk_lt : k < N + 1 := Nat.lt_succ_of_le hk_le
        let yk : Lp ℂ 2 μ := y ⟨k, hk_lt⟩
        let yk1 : Lp ℂ 2 μ := y ⟨k + 1, hk1_lt⟩
        have hsplit : (A ^ (k + 1)) f₀ - yk1 =
            A ((A ^ k) f₀ - yk) + Q (T (yk - traj k)) + Q (traj (k + 1) - yk1) := by
          have hA1 : (A ^ (k + 1)) f₀ = A ((A ^ k) f₀) := by
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          have hT1' : traj (k + 1) = T (traj k) := by
            dsimp [traj]
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          have hA_yk : A yk = Q (T yk) := by dsimp [A]; rw [hQ_y ⟨k, hk_lt⟩]
          have hQ_yk1 : Q yk1 = yk1 := hQ_y ⟨k + 1, hk1_lt⟩
          rw [hA1, hT1']
          simp only [map_sub]
          rw [hA_yk, hQ_yk1]
          abel
        have hstep1 : eLpNorm (((A ^ (k + 1)) f₀ - yk1 : Lp ℂ 2 μ) : α → ℂ) qE μ ≤
            eLpNorm (((A ^ k) f₀ - yk : Lp ℂ 2 μ) : α → ℂ) qE μ +
              eLpNorm ((yk - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ +
              eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ := by
          rw [hsplit]
          have hcae : ((A ((A ^ k) f₀ - yk) + Q (T (yk - traj k)) +
              Q (traj (k + 1) - yk1) : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
              (A ((A ^ k) f₀ - yk) : α → ℂ) + (Q (T (yk - traj k)) : α → ℂ) +
                (Q (traj (k + 1) - yk1) : α → ℂ) := by
            filter_upwards [Lp.coeFn_add (A ((A ^ k) f₀ - yk) + Q (T (yk - traj k)))
                (Q (traj (k + 1) - yk1)),
              Lp.coeFn_add (A ((A ^ k) f₀ - yk)) (Q (T (yk - traj k)))] with x hx1 hx2
            rw [hx1]
            simp only [Pi.add_apply, hx2]
          rw [eLpNorm_congr_ae hcae]
          have h1 := hA_contr ((A ^ k) f₀ - yk)
          have h2 := (hQ_contr (T (yk - traj k))).trans (hTq (yk - traj k))
          have h3 : eLpNorm (Q (traj (k + 1) - yk1) : α → ℂ) qE μ ≤
              eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ := by
            refine (hQ_contr (traj (k + 1) - yk1)).trans ?_
            rw [show traj (k + 1) - yk1 = -(yk1 - traj (k + 1)) by abel,
              eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
          calc eLpNorm ((A ((A ^ k) f₀ - yk) : α → ℂ) + (Q (T (yk - traj k)) : α → ℂ) +
                (Q (traj (k + 1) - yk1) : α → ℂ)) qE μ
              ≤ eLpNorm ((A ((A ^ k) f₀ - yk) : α → ℂ) + (Q (T (yk - traj k)) : α → ℂ)) qE μ +
                  eLpNorm (Q (traj (k + 1) - yk1) : α → ℂ) qE μ := eLpNorm_add_le hqE_ge1
            _ ≤ (eLpNorm (A ((A ^ k) f₀ - yk) : α → ℂ) qE μ +
                  eLpNorm (Q (T (yk - traj k)) : α → ℂ) qE μ) +
                  eLpNorm (Q (traj (k + 1) - yk1) : α → ℂ) qE μ :=
                add_le_add (eLpNorm_add_le hqE_ge1) le_rfl
            _ ≤ eLpNorm (((A ^ k) f₀ - yk : Lp ℂ 2 μ) : α → ℂ) qE μ +
                  eLpNorm ((yk - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ +
                  eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ :=
                add_le_add (add_le_add h1 h2) h3
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have heq_last : eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ =
            eLpNorm ((s₀_nat (k + 1) : α → ℂ) - (traj (k + 1) : α → ℂ)) qE μ := by
          apply eLpNorm_congr_ae
          filter_upwards [Lp.coeFn_sub yk1 (traj (k + 1)),
            (hs_2 ⟨k + 1, hk1_lt⟩).coeFn_toLp] with x hx1 hx2
          change ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) x =
            s₀_nat (k + 1) x - (traj (k + 1) : α → ℂ) x
          rw [hx1, Pi.sub_apply]
          have hy_x : (yk1 : α → ℂ) x = (s₀_fn ⟨k + 1, hk1_lt⟩ : α → ℂ) x := hx2
          rw [hy_x]
          dsimp only [s₀_nat]
          simp only [hk1_lt, ↓reduceDIte]
        calc eLpNorm (((A ^ (k + 1)) f₀ - yk1 : Lp ℂ 2 μ) : α → ℂ) qE μ +
              eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ
            ≤ (eLpNorm (((A ^ k) f₀ - yk : Lp ℂ 2 μ) : α → ℂ) qE μ +
                eLpNorm ((yk - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ) +
                2 * eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ := by
              calc eLpNorm (((A ^ (k + 1)) f₀ - yk1 : Lp ℂ 2 μ) : α → ℂ) qE μ +
                    eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ
                  ≤ (eLpNorm (((A ^ k) f₀ - yk : Lp ℂ 2 μ) : α → ℂ) qE μ +
                        eLpNorm ((yk - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ +
                        eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ) +
                      eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ :=
                    add_le_add hstep1 le_rfl
                _ = (eLpNorm (((A ^ k) f₀ - yk : Lp ℂ 2 μ) : α → ℂ) qE μ +
                        eLpNorm ((yk - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ) +
                      2 * eLpNorm ((yk1 - traj (k + 1) : Lp ℂ 2 μ) : α → ℂ) qE μ := by ring
          _ ≤ 2 * ∑ j ∈ Finset.Icc 1 k,
                  eLpNorm ((s₀_nat j : α → ℂ) - (traj j : α → ℂ)) qE μ +
                2 * eLpNorm ((s₀_nat (k + 1) : α → ℂ) - (traj (k + 1) : α → ℂ)) qE μ := by
              rw [heq_last]
              exact add_le_add (ih hk_le) le_rfl
          _ = 2 * ∑ j ∈ Finset.Icc 1 (k + 1),
                eLpNorm ((s₀_nat j : α → ℂ) - (traj j : α → ℂ)) qE μ := by
              rw [hIcc, Finset.sum_insert (by simp), mul_add, add_comm]
    have herr_k : ∀ k ∈ Finset.range (N + 1),
        eLpNorm ((traj k - (A ^ k) f₀ : Lp ℂ 2 μ) : α → ℂ) qE μ ≤ 2 * (N : ℝ≥0∞) * δ₀ := by
      intro k hk
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub_eq : eLpNorm ((traj k - (A ^ k) f₀ : Lp ℂ 2 μ) : α → ℂ) qE μ ≤
          eLpNorm (((A ^ k) f₀ - y ⟨k, Nat.lt_succ_of_le hk_le⟩ : Lp ℂ 2 μ) : α → ℂ) qE μ +
            eLpNorm ((y ⟨k, Nat.lt_succ_of_le hk_le⟩ - traj k : Lp ℂ 2 μ) : α → ℂ) qE μ := by
        have h_lp : traj k - (A ^ k) f₀ =
            -(((A ^ k) f₀ - y ⟨k, Nat.lt_succ_of_le hk_le⟩) +
              (y ⟨k, Nat.lt_succ_of_le hk_le⟩ - traj k)) := by abel
        rw [h_lp, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg,
          eLpNorm_congr_ae (Lp.coeFn_add _ _)]
        exact eLpNorm_add_le hqE_ge1
      have hsum_ub : ∑ j ∈ Finset.Icc 1 k,
          eLpNorm ((s₀_nat j : α → ℂ) - (traj j : α → ℂ)) qE μ ≤ (N : ℝ≥0∞) * δ₀ := by
        calc ∑ j ∈ Finset.Icc 1 k,
              eLpNorm ((s₀_nat j : α → ℂ) - (traj j : α → ℂ)) qE μ
            ≤ ∑ _j ∈ Finset.Icc 1 k, δ₀ := Finset.sum_le_sum fun j hj ↦ by
              have hj_lt : j < N + 1 := by
                have := (Finset.mem_Icc.mp hj).2
                omega
              exact hs_nat_err j hj_lt
          _ = (Finset.Icc 1 k).card • δ₀ := Finset.sum_const _
          _ ≤ (N : ℝ≥0∞) * δ₀ := by
              rw [nsmul_eq_mul]
              gcongr
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : k + 1 - 1 ≤ N)
      exact hsub_eq.trans ((herr_ind k hk_le).trans (by
        calc 2 * ∑ j ∈ Finset.Icc 1 k, _ ≤ 2 * ((N : ℝ≥0∞) * δ₀) := by gcongr
          _ = 2 * (N : ℝ≥0∞) * δ₀ := by ring))
    have hdiff_poly :
        eLpNorm (((∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • traj k -
          ∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • (A ^ k) f₀ :
            Lp ℂ 2 μ) : Lp ℂ 2 μ) : α → ℂ) qE μ ≤ ENNReal.ofReal ε := by
      have hsum_eq : (∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • traj k -
          ∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • (A ^ k) f₀) =
          ∑ k ∈ Finset.range (N + 1),
            mellinTotalKernel u N (k : ℤ) • (traj k - (A ^ k) f₀) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      have hcoe_sum : ((∑ k ∈ Finset.range (N + 1),
            mellinTotalKernel u N (k : ℤ) • (traj k - (A ^ k) f₀) : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
          ∑ k ∈ Finset.range (N + 1), fun x ↦
            ((mellinTotalKernel u N (k : ℤ) • (traj k - (A ^ k) f₀) : Lp ℂ 2 μ) : α → ℂ) x :=
        Lp.coeFn_finsetSum _ _
      rw [hsum_eq, eLpNorm_congr_ae hcoe_sum]
      have hsum_tri := eLpNorm_sum_le (μ := μ) hqE_ge1
        (f := fun (k : ℕ) (x : α) ↦
          ((mellinTotalKernel u N (k : ℤ) • (traj k - (A ^ k) f₀) : Lp ℂ 2 μ) : α → ℂ) x)
        (s := Finset.range (N + 1))
      have hterm_le : ∀ k ∈ Finset.range (N + 1),
          eLpNorm ((mellinTotalKernel u N (k : ℤ) • (traj k - (A ^ k) f₀) :
            Lp ℂ 2 μ) : α → ℂ) qE μ ≤
            ‖mellinTotalKernel u N (k : ℤ)‖ₑ * (2 * (N : ℝ≥0∞) * δ₀) := fun k hk ↦ by
        rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
        gcongr
        exact herr_k k hk
      calc eLpNorm (∑ k ∈ Finset.range (N + 1), fun x ↦
            ((mellinTotalKernel u N (k : ℤ) • (traj k - (A ^ k) f₀) :
              Lp ℂ 2 μ) : α → ℂ) x) qE μ
          ≤ ∑ k ∈ Finset.range (N + 1), eLpNorm ((mellinTotalKernel u N (k : ℤ) •
              (traj k - (A ^ k) f₀) : Lp ℂ 2 μ) : α → ℂ) qE μ := hsum_tri
        _ ≤ ∑ k ∈ Finset.range (N + 1), ‖mellinTotalKernel u N (k : ℤ)‖ₑ *
              (2 * (N : ℝ≥0∞) * δ₀) := Finset.sum_le_sum hterm_le
        _ = S_ker * (2 * (N : ℝ≥0∞) * δ₀) := by rw [← Finset.sum_mul]
        _ ≤ ENNReal.ofReal ε := by
            have hS_real : S_ker = ENNReal.ofReal S_ker.toReal :=
              (ENNReal.ofReal_toReal hS_ker_top).symm
            rw [hS_real]
            dsimp only [δ₀]
            rw [← ENNReal.ofReal_natCast N, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
            refine ENNReal.ofReal_le_ofReal ?_
            calc S_ker.toReal * (2 * (N : ℝ) * (ε / M))
                ≤ (S_ker.toReal + 1) * (2 * ((N : ℝ) + 1) * (ε / M)) := by gcongr <;> linarith
              _ = ε := by dsimp [M]; field_simp [hMpos.ne']
    have hsplit_lp :
        (∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • traj k) =
          (∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • (A ^ k) f₀) +
          (∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • traj k -
            ∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • (A ^ k) f₀) := by abel
    rw [hsplit_lp, eLpNorm_congr_ae (Lp.coeFn_add _ _)]
    exact (eLpNorm_add_le hqE_ge1).trans (add_le_add hA_poly_bound hdiff_poly)
  set RHS : ℝ≥0∞ := ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (g : α → ℂ) qE μ
  set LHS : ℝ≥0∞ := eLpNorm ((∑ k ∈ Finset.range (N + 1),
    mellinTotalKernel u N (k : ℤ) • traj k : Lp ℂ 2 μ) : α → ℂ) qE μ
  have hg_lt : eLpNorm (g : α → ℂ) qE μ < ⊤ := by
    rw [eLpNorm_congr_ae hg.coeFn_toLp.symm]
    exact hf₀_q.eLpNorm_lt_top
  have hRHS_ne_top : RHS ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lt.ne
  have hLHS_ne_top : LHS ≠ ⊤ :=
    ((hsum_eps 1 zero_lt_one).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hRHS_ne_top, ENNReal.ofReal_lt_top⟩)).ne
  refine (ENNReal.toReal_le_toReal hLHS_ne_top hRHS_ne_top).mp ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hRHS_ne_top, ENNReal.ofReal_ne_top⟩)
    (hsum_eps ε hε)
  rwa [ENNReal.toReal_add hRHS_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hle

/-- **Coifman–Weiss transference for discrete Mellin polynomials of $L^1$–$L^q$–$L^\infty$
contractions** on an arbitrary measure space `(α, μ)`: for any $1 < q \le 2$, $u \in \mathbb{R}$,
$N \in \mathbb{N}$, and $f \in L^2(\mu)$,
$$\| \sum_{k=0}^N a_{u,N}(k) T^k f \|_{L^q(\mu)} \le M_q(u) \|f\|_{L^q(\mu)}.$$ -/
theorem eLpNorm_mellinTotalConv_contraction {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT1 : ∀ f : Lp ℂ 2 μ, eLpNorm (T f : α → ℂ) 1 μ ≤ eLpNorm (f : α → ℂ) 1 μ)
    (hTtop : ∀ f : Lp ℂ 2 μ, eLpNorm (T f : α → ℂ) ⊤ μ ≤ eLpNorm (f : α → ℂ) ⊤ μ)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hTq : ∀ f : Lp ℂ 2 μ,
      eLpNorm (T f : α → ℂ) (ENNReal.ofReal q) μ ≤ eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ)
    (u : ℝ) (N : ℕ) (f : Lp ℂ 2 μ) :
    eLpNorm ((∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) • (T ^ k) f : Lp ℂ 2 μ) : α → ℂ)
        (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (mellinTotalConvConst q u) * eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ := by
  by_cases hfq : MemLp (f : α → ℂ) (ENNReal.ofReal q) μ
  · let S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      ∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • (T ^ k)
    have hS : ∀ (g : SimpleFunc α ℂ) (hg : MemLp (g : α → ℂ) 2 μ),
        eLpNorm (S (hg.toLp g) : α → ℂ) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (mellinTotalConvConst q u) *
            eLpNorm (g : α → ℂ) (ENNReal.ofReal q) μ := fun g hg ↦ by
      simpa only [S, sum_apply, smul_apply] using
        eLpNorm_mellinTotalConv_contraction_simpleFunc μ T hT1 hTtop hq1 hq2 hTq u N g hg
    simpa only [S, sum_apply, smul_apply] using
      ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc ENNReal.ofNat_ne_top S
        (ENNReal.one_le_ofReal.mpr hq1.le) ENNReal.ofReal_ne_top hS f hfq
  · have htop : eLpNorm (f : α → ℂ) (ENNReal.ofReal q) μ = ⊤ := by
      by_contra hlt
      exact hfq (lt_top_iff_ne_top.mpr hlt)
    have hpos : ENNReal.ofReal (mellinTotalConvConst q u) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (one_le_mellinTotalConvConst q u))).ne'
    rw [htop, ENNReal.mul_top hpos]
    exact le_top

end MeasureTheory
