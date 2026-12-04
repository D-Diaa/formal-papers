/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.ExponentialBasis
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.QuotientGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.SmoothPeriodic

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monogenic Periodization $\Phi_\gamma$ on $\mathcal{S}_E(\mathbb{R}_{>0})$

This module constructs the monogenic $\gamma^{\mathbb{Z}}$-periodization operator $\Phi_\gamma$
for $\gamma > 1$ and proves its analytical, topological, and harmonic-analytic properties:

1. **Uniform exponential-series & geometric tail bounds**:
   For $L = \log \gamma > 0$ and $N \ge 1$, `tsum_exp_neg_abs_shift_le` bounds
   $\sum_{k \in \mathbb{Z}} e^{-N|u + k L|} \le 2 / (1 - \gamma^{-N})$, with explicit tail
   decomposition `(4.2.1.10)`–`(4.2.1.11)` (`tsum_zpow_tail_split`).
2. **Periodization operator $\Phi_\gamma$ (Definition 4.2.1.1 & Lemma 4.2.1.5 (1))**:
   - `periodization γ hγ f : SmoothPosRealQuot γ hγ` given by
     $\Phi_\gamma(f)([t]) = \sum_{k \in \mathbb{Z}} f(\gamma^k t)$.
   - Term-by-term commutation with $t \partial_t$ (`eulerDeriv_periodization`,
     `eulerDeriv_iterate_periodization`), explicit continuity bound
     `seminorm_periodization_le`, continuous linear operator `periodizationCLM γ hγ`,
     and $\gamma$-dilation invariance (`periodizationCLM_dilateCLM_gamma`).
3. **Smooth $\gamma^{\mathbb{Z}}$-partition of unity & continuous linear section**:
   - `smoothPartitionOfUnity γ hγ : ExpSchwartzPosReal` with
     `periodizationCLM γ hγ (smoothPartitionOfUnity γ hγ) = 1`.
   - Continuous linear right inverse `periodizationSectionCLM γ hγ`, surjectivity
     (`surjective_periodizationCLM`), and openness (`isOpenMap_periodizationCLM`).
4. **Mellin–Fourier intertwining, Weil Haar disintegration, and Poisson summation**:
   - `fourierCoeffCLM_periodizationCLM`:
     $a_m(\Phi_\gamma(f)) = (\log \gamma)^{-1} \mathcal{M}(f)(-2\pi i m / \log \gamma)$.
   - `integral_posRealQuotHaar_periodization`:
     $\int_{\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}} \Phi_\gamma(f)(g)\,d\mu_\gamma(g) =
       \mathcal{M}(f)(0)$.
   - `hasSum_poissonSummation_posReal`: pointwise Poisson summation formula on
     $\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$.

## Main declarations

- `LocallyConvex.tsum_exp_neg_abs_shift_le`, `LocallyConvex.tsum_zpow_tail_split`
- `LocallyConvex.periodization`, `LocallyConvex.periodization_mk`,
  `LocallyConvex.eulerDeriv_periodization`, `LocallyConvex.eulerDeriv_iterate_periodization`,
  `LocallyConvex.seminorm_periodization_le`, `LocallyConvex.periodizationCLM`,
  `LocallyConvex.periodizationCLM_dilateCLM_gamma`
- `LocallyConvex.smoothPartitionOfUnity`, `LocallyConvex.periodizationSectionCLM`,
  `LocallyConvex.periodizationCLM_comp_sectionCLM`,
  `LocallyConvex.surjective_periodizationCLM`, `LocallyConvex.isOpenMap_periodizationCLM`
- `LocallyConvex.fourierCoeffCLM_periodizationCLM`,
  `LocallyConvex.integral_posRealQuotHaar_periodization`,
  `LocallyConvex.hasSum_poissonSummation_posReal`

## Source correspondence

Formalizes Definition 4.2.1.1, the geometric tail bounds `(4.2.1.9)`–`(4.2.1.11)`,
Lemma 4.2.1.5 (1), and the Mellin–Fourier intertwining / Poisson summation identity.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace LocallyConvex

open PaperLib.LocallyConvex

/-! ### 1. Geometric series and uniform exponential-sum bounds -/

section GeometricBounds

/-- Uniform geometric bound for the shifted exponential lattice sum: for `L > 0`, `N ≥ 1`, and any
`u ∈ ℝ`, `∑' k : ℤ, exp (-N |u + k * L|) ≤ 2 / (1 - exp (-N * L))`. -/
theorem tsum_exp_neg_abs_shift_le {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-((N : ℝ) * |u + (k : ℝ) * L|))) ∧
      (∑' k : ℤ, Real.exp (-((N : ℝ) * |u + (k : ℝ) * L|))) ≤
        2 / (1 - Real.exp (-((N : ℝ) * L))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set r : ℝ := Real.exp (-((N : ℝ) * L))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr_pos.le hr_lt_one
  let m₀ : ℤ := ⌊-(u / L)⌋
  let v : ℝ := u + (m₀ : ℝ) * L
  have hv_le : v ≤ 0 := by
    have hfl : (m₀ : ℝ) ≤ -(u / L) := Int.floor_le _
    have h1 : (m₀ : ℝ) * L ≤ -(u / L) * L := mul_le_mul_of_nonneg_right hfl hL.le
    have h2 : -(u / L) * L = -u := by field_simp [hL.ne']
    dsimp only [v]
    linarith
  have hv_gt : -L < v := by
    have hfl : -(u / L) < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : -(u / L) * L < ((m₀ : ℝ) + 1) * L := mul_lt_mul_of_pos_right hfl hL
    have h2 : -(u / L) * L = -u := by field_simp [hL.ne']
    dsimp only [v]
    linarith
  have hpos_bound : ∀ n : ℕ,
      Real.exp (-((N : ℝ) * |v + ((n + 1 : ℕ) : ℝ) * L|)) ≤ r ^ n := fun n ↦ by
    have hlow : (n : ℝ) * L ≤ v + ((n + 1 : ℕ) : ℝ) * L := by
      push_cast; linarith
    have habs : (n : ℝ) * L ≤ |v + ((n + 1 : ℕ) : ℝ) * L| := hlow.trans (le_abs_self _)
    calc Real.exp (-((N : ℝ) * |v + ((n + 1 : ℕ) : ℝ) * L|))
        ≤ Real.exp (-((N : ℝ) * ((n : ℝ) * L))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left habs hNpos.le))
      _ = r ^ n := by
          dsimp only [r]
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hnonpos_bound : ∀ n : ℕ,
      Real.exp (-((N : ℝ) * |v - (n : ℝ) * L|)) ≤ r ^ n := fun n ↦ by
    have hlow : (n : ℝ) * L ≤ -(v - (n : ℝ) * L) := by linarith
    have habs : (n : ℝ) * L ≤ |v - (n : ℝ) * L| := hlow.trans (neg_le_abs _)
    calc Real.exp (-((N : ℝ) * |v - (n : ℝ) * L|))
        ≤ Real.exp (-((N : ℝ) * ((n : ℝ) * L))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left habs hNpos.le))
      _ = r ^ n := by
          dsimp only [r]
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  let f : ℤ → ℝ := fun j ↦ Real.exp (-((N : ℝ) * |v + (j : ℝ) * L|))
  have hf_nat : Summable fun n : ℕ ↦ f (n + 1 : ℕ) :=
    hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpos_bound
  have hf_neg : Summable fun n : ℕ ↦ f (-(n : ℤ)) :=
    hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ by
      simpa [f, sub_eq_add_neg] using hnonpos_bound n
  have hf_sum : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_nat_add_iff 1).mp ?_, hf_neg⟩
    exact hf_nat.congr fun n ↦ by push_cast; rfl
  have hshift_eq : (fun k : ℤ ↦ Real.exp (-((N : ℝ) * |u + (k : ℝ) * L|))) =
      fun k : ℤ ↦ f (k - m₀) := funext fun k ↦ by
    have harg : u + (k : ℝ) * L = v + ((k - m₀ : ℤ) : ℝ) * L := by
      dsimp only [v]; push_cast; ring
    dsimp only [f]
    rw [harg]
  have hsum_orig : Summable fun k : ℤ ↦ Real.exp (-((N : ℝ) * |u + (k : ℝ) * L|)) := by
    rw [hshift_eq]
    exact hf_sum.comp_injective (sub_left_injective (b := m₀))
  refine ⟨hsum_orig, ?_⟩
  have htsum_eq : (∑' k : ℤ, Real.exp (-((N : ℝ) * |u + (k : ℝ) * L|))) = ∑' j : ℤ, f j := by
    rw [hshift_eq]
    exact Equiv.tsum_eq (Equiv.subRight m₀) f
  rw [htsum_eq]
  have hsplit : (∑' j : ℤ, f j) = (∑' n : ℕ, f (-(n : ℤ))) + ∑' n : ℕ, f (n + 1 : ℕ) := by
    let e_int : ℤ ≃ ℕ ⊕ ℕ :=
      { toFun := fun j ↦ if 0 < j then Sum.inr (j - 1).toNat else Sum.inl (-j).toNat
        invFun := Sum.elim (fun n ↦ -(n : ℤ)) (fun n ↦ (n + 1 : ℕ))
        left_inv := fun j ↦ by
          by_cases hj : 0 < j
          · simp only [ite_eq_left hj, Sum.elim_inr]; omega
          · simp only [ite_eq_right hj, Sum.elim_inl]; omega
        right_inv := fun s ↦ by
          rcases s with n | n
          · change (if 0 < -(n : ℤ) then Sum.inr (-(n : ℤ) - 1).toNat
              else Sum.inl (- -(n : ℤ)).toNat) = Sum.inl n
            have hnot : ¬(0 < -(n : ℤ)) := by omega
            simp only [ite_eq_right hnot, neg_neg, Int.toNat_natCast]
          · change (if 0 < ((n + 1 : ℕ) : ℤ) then Sum.inr (((n + 1 : ℕ) : ℤ) - 1).toNat
              else Sum.inl (-((n + 1 : ℕ) : ℤ)).toNat) = Sum.inr n
            have hpos : (0 : ℤ) < (n + 1 : ℕ) := by omega
            rw [ite_eq_left hpos]
            congr 1
            omega }
    rw [← e_int.symm.tsum_eq]
    exact Summable.tsum_sum (f := f ∘ e_int.symm) hf_neg hf_nat
  rw [hsplit]
  have hle1 : (∑' n : ℕ, f (-(n : ℤ))) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr_pos.le hr_lt_one]
    exact hf_neg.tsum_le_tsum (fun n ↦ by simpa [f, sub_eq_add_neg] using hnonpos_bound n) hgeom
  have hle2 : (∑' n : ℕ, f (n + 1 : ℕ)) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr_pos.le hr_lt_one]
    exact hf_nat.tsum_le_tsum hpos_bound hgeom
  have hdiv : (1 - r)⁻¹ + (1 - r)⁻¹ = 2 / (1 - r) := by ring
  linarith

/-- Explicit tail decomposition `(4.2.1.10)`–`(4.2.1.11)` for the geometric tail over
`k ≥ k₀` with `k₀ ≤ 0`, `γ > 1`, `t > 0`, `N ≥ 1`. -/
theorem tsum_zpow_tail_split {γ t : ℝ} (hγ : 1 < γ) {N : ℕ} (hN : 1 ≤ N)
    {k₀ : ℤ} (hk₀ : k₀ ≤ 0) :
    Summable (fun k : {k : ℤ // k₀ ≤ k} ↦ ((γ ^ k.1 * t) ^ (-(N : ℤ)))) ∧
      (∑' k : {k : ℤ // k₀ ≤ k}, (γ ^ k.1 * t) ^ (-(N : ℤ))) =
        t ^ (-(N : ℤ)) * (∑ k ∈ Finset.Ico k₀ 0, γ ^ (-(N : ℤ) * k)) +
          t ^ (-(N : ℤ)) / (1 - γ ^ (-(N : ℤ))) := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  set r : ℝ := γ ^ (-(N : ℤ))
  have hr_pos : 0 < r := zpow_pos hγpos _
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hγ (by omega))
  have hgeom : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr_pos.le hr_lt_one
  have hterm : ∀ k : ℤ, (γ ^ k * t) ^ (-(N : ℤ)) = t ^ (-(N : ℤ)) * γ ^ (-(N : ℤ) * k) := fun k ↦ by
    rw [mul_zpow, ← zpow_mul, mul_comm k, mul_comm]
  have hnat_term : ∀ n : ℕ, γ ^ (-(N : ℤ) * (n : ℤ)) = r ^ n := fun n ↦ by
    dsimp only [r]
    rw [zpow_mul, zpow_natCast]
  let S_fin : Finset ℤ := Finset.Ico k₀ 0
  let e_split : {k : ℤ // k₀ ≤ k} ≃ {k : ℤ // k ∈ S_fin} ⊕ ℕ :=
    { toFun := fun k ↦
        if hk : k.1 < 0 then Sum.inl ⟨k.1, Finset.mem_Ico.mpr ⟨k.2, hk⟩⟩
        else Sum.inr k.1.toNat
      invFun := Sum.elim (fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).1⟩)
        (fun n ↦ ⟨n, hk₀.trans (Int.natCast_nonneg n)⟩)
      left_inv := fun k ↦ by
        by_cases hk : k.1 < 0
        · simp [dite_eq_left hk]
        · simp only [dite_eq_right hk, Sum.elim_inr]
          exact Subtype.ext (Int.toNat_of_nonneg (not_lt.mp hk))
      right_inv := fun s ↦ by
        rcases s with ⟨k, hk⟩ | n
        · have hklt : k < 0 := (Finset.mem_Ico.mp hk).2
          change (if h : k < 0 then
              Sum.inl (⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, h⟩⟩ : {k : ℤ // k ∈ S_fin})
            else Sum.inr k.toNat) = Sum.inl ⟨k, hk⟩
          rw [dite_eq_left hklt]
        · have hnot : ¬((n : ℤ) < 0) := by omega
          change (if h : (n : ℤ) < 0 then
              Sum.inl (⟨(n : ℤ), Finset.mem_Ico.mpr ⟨hk₀.trans (Int.natCast_nonneg n), h⟩⟩ :
                {k : ℤ // k ∈ S_fin})
            else Sum.inr (n : ℤ).toNat) = Sum.inr n
          rw [dite_eq_right hnot, Int.toNat_natCast] }
  let g : {k : ℤ // k₀ ≤ k} → ℝ := fun k ↦ (γ ^ k.1 * t) ^ (-(N : ℤ))
  have hsum_inl : Summable ((g ∘ e_split.symm) ∘ Sum.inl) :=
    hasSum_fintype _ |>.summable
  have hsum_inr : Summable ((g ∘ e_split.symm) ∘ Sum.inr) :=
    (hgeom.mul_left (t ^ (-(N : ℤ)))).congr fun n ↦ by
      simp only [Function.comp_apply, g, e_split, Equiv.coe_fn_symm_mk, Sum.elim_inr, hterm,
        hnat_term]
  have hsum_sum : Summable (g ∘ e_split.symm) :=
    Summable.sum (g ∘ e_split.symm) hsum_inl hsum_inr
  have hsum_all : Summable g := (e_split.symm.summable_iff).mp hsum_sum
  refine ⟨hsum_all, ?_⟩
  rw [← e_split.symm.tsum_eq g]
  change (∑' c, (g ∘ e_split.symm) c) = _
  rw [Summable.tsum_sum hsum_inl hsum_inr]
  have hfin_val : (∑' k : {k : ℤ // k ∈ S_fin}, (g ∘ e_split.symm) (Sum.inl k)) =
      t ^ (-(N : ℤ)) * ∑ k ∈ S_fin, γ ^ (-(N : ℤ) * k) := by
    rw [tsum_fintype, Finset.univ_eq_attach]
    change (∑ k ∈ S_fin.attach, (γ ^ (k : ℤ) * t) ^ (-(N : ℤ))) = _
    rw [Finset.sum_attach S_fin (fun k ↦ (γ ^ k * t) ^ (-(N : ℤ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ hterm k
  have hnonneg_val : (∑' n : ℕ, (g ∘ e_split.symm) (Sum.inr n)) = t ^ (-(N : ℤ)) / (1 - r) := by
    have hfun : (fun n : ℕ ↦ (g ∘ e_split.symm) (Sum.inr n)) =
        fun n : ℕ ↦ t ^ (-(N : ℤ)) * r ^ n := funext fun n ↦ by
      simp only [Function.comp_apply, g, e_split, Equiv.coe_fn_symm_mk, Sum.elim_inr, hterm,
        hnat_term]
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one, div_eq_mul_inv]
  exact congrArg₂ (· + ·) hfin_val hnonneg_val

end GeometricBounds

/-! ### 2. The periodization operator $\Phi_\gamma$ (Definition 4.2.1.1 & Lemma 4.2.1.5 (1)) -/

section PeriodizationOperator

variable (γ : ℝ) (hγ : 1 < γ)
include hγ

/-- Summability of the `k`-th logarithmic derivative translates of `f : ExpSchwartzPosReal`
along `(Real.log γ) * ℤ`, uniformly controlled on bounded intervals. -/
theorem summable_iteratedDeriv_logPullback_shift (f : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    Summable fun j : ℤ ↦ iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hgeom := (tsum_exp_neg_abs_shift_le hlog (N := 1) le_rfl u).1
  refine (hgeom.mul_left (ExpSchwartzPosReal.seminorm k 1 f)).of_norm_bounded fun j ↦ ?_
  have hle := ExpSchwartzPosReal.le_seminorm k 1 f (u + (j : ℝ) * Real.log γ)
  rw [Nat.cast_one] at hle ⊢
  calc ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖
      = (Real.exp (1 * |u + (j : ℝ) * Real.log γ|) *
          ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖) *
          Real.exp (-(1 * |u + (j : ℝ) * Real.log γ|)) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ ExpSchwartzPosReal.seminorm k 1 f *
          Real.exp (-(1 * |u + (j : ℝ) * Real.log γ|)) := by
        gcongr

/-- Uniform bound on `∑' j : ℤ, ‖iteratedDeriv k f.logPullback (u + j * log γ)‖` for `N ≥ 1`. -/
theorem norm_tsum_iteratedDeriv_logPullback_shift_le (f : ExpSchwartzPosReal) (k : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    ‖∑' j : ℤ, iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖ ≤
      (2 / (1 - γ ^ (-(N : ℤ)))) * ExpSchwartzPosReal.seminorm k N f := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨hsum_exp, hle_exp⟩ := tsum_exp_neg_abs_shift_le hlog hN u
  have hterm : ∀ j : ℤ,
      ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖ ≤
        ExpSchwartzPosReal.seminorm k N f *
          Real.exp (-((N : ℝ) * |u + (j : ℝ) * Real.log γ|)) := fun j ↦ by
    have hle := ExpSchwartzPosReal.le_seminorm k N f (u + (j : ℝ) * Real.log γ)
    calc ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖
        = (Real.exp ((N : ℝ) * |u + (j : ℝ) * Real.log γ|) *
            ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖) *
            Real.exp (-((N : ℝ) * |u + (j : ℝ) * Real.log γ|)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ ExpSchwartzPosReal.seminorm k N f *
            Real.exp (-((N : ℝ) * |u + (j : ℝ) * Real.log γ|)) := by gcongr
  have hsum_norm : Summable fun j : ℤ ↦
      ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖ :=
    (hsum_exp.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hexp_eq : Real.exp (-((N : ℝ) * Real.log γ)) = γ ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← Real.exp_log hγpos, ← Real.exp_nat_mul, ← Real.exp_neg]
    simp [Real.exp_log hγpos]
  calc ‖∑' j : ℤ, iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖
      ≤ ∑' j : ℤ, ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℤ, ExpSchwartzPosReal.seminorm k N f *
          Real.exp (-((N : ℝ) * |u + (j : ℝ) * Real.log γ|)) :=
        hsum_norm.tsum_le_tsum hterm (hsum_exp.mul_left _)
    _ = ExpSchwartzPosReal.seminorm k N f *
          ∑' j : ℤ, Real.exp (-((N : ℝ) * |u + (j : ℝ) * Real.log γ|)) := tsum_mul_left
    _ ≤ ExpSchwartzPosReal.seminorm k N f * (2 / (1 - Real.exp (-((N : ℝ) * Real.log γ)))) :=
        mul_le_mul_of_nonneg_left hle_exp (apply_nonneg _ _)
    _ = (2 / (1 - γ ^ (-(N : ℤ)))) * ExpSchwartzPosReal.seminorm k N f := by
        rw [hexp_eq, mul_comm]

/-- On every open ball `(-R, R)`, the shifted `k`-th logarithmic derivatives of `f` satisfy a
uniform summable bound. -/
private theorem exists_uniform_bound_on_ball (f : ExpSchwartzPosReal) (R : ℝ) :
    ∃ v : ℕ → ℤ → ℝ,
      (∀ k : ℕ, Summable (v k)) ∧
      ∀ (k : ℕ) (j : ℤ) (u : ℝ), |u| < R →
        ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖ ≤ v k j := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  refine ⟨fun k j ↦ ExpSchwartzPosReal.seminorm k 1 f * Real.exp R *
      Real.exp (-|(j : ℝ) * Real.log γ|), fun k ↦ ?_, fun k j u hu ↦ ?_⟩
  · have hsum0 := (tsum_exp_neg_abs_shift_le hlog (N := 1) le_rfl 0).1
    have hsum1 : Summable fun j : ℤ ↦ Real.exp (-|(j : ℝ) * Real.log γ|) :=
      hsum0.congr fun j ↦ by simp
    exact hsum1.mul_left (ExpSchwartzPosReal.seminorm k 1 f * Real.exp R)
  · have hle := ExpSchwartzPosReal.le_seminorm k 1 f (u + (j : ℝ) * Real.log γ)
    rw [Nat.cast_one, one_mul] at hle
    have htri : |(j : ℝ) * Real.log γ| - R ≤ |u + (j : ℝ) * Real.log γ| := by
      have h1 : |(j : ℝ) * Real.log γ| ≤ |u + (j : ℝ) * Real.log γ| + |u| := by
        have hsub := abs_sub_le ((j : ℝ) * Real.log γ) (-u) 0
        rw [sub_neg_eq_add, sub_zero, sub_zero, add_comm ((j : ℝ) * Real.log γ) u, abs_neg] at hsub
        exact hsub
      linarith
    have hexp_le : Real.exp (-|u + (j : ℝ) * Real.log γ|) ≤
        Real.exp R * Real.exp (-|(j : ℝ) * Real.log γ|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖
        = (Real.exp |u + (j : ℝ) * Real.log γ| *
            ‖iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ)‖) *
            Real.exp (-|u + (j : ℝ) * Real.log γ|) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ ExpSchwartzPosReal.seminorm k 1 f * Real.exp (-|u + (j : ℝ) * Real.log γ|) := by
          gcongr
      _ ≤ ExpSchwartzPosReal.seminorm k 1 f *
            (Real.exp R * Real.exp (-|(j : ℝ) * Real.log γ|)) := by gcongr
      _ = ExpSchwartzPosReal.seminorm k 1 f * Real.exp R *
            Real.exp (-|(j : ℝ) * Real.log γ|) := by ring

/-- The periodized logarithmic pullback `u ↦ ∑' j : ℤ, f.logPullback (u + j * log γ)` is smooth
on `ℝ` and its `k`-th derivative equals the term-by-term sum of `k`-th derivatives. -/
theorem hasDerivAt_tsum_logPullback_shift (f : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑' j : ℤ, iteratedDeriv k f.logPullback (x + (j : ℝ) * Real.log γ))
      (∑' j : ℤ, iteratedDeriv (k + 1) f.logPullback (u + (j : ℝ) * Real.log γ)) u := by
  let R : ℝ := |u| + 1
  obtain ⟨v, hv_sum, hv_bound⟩ := exists_uniform_bound_on_ball γ hγ f R
  have hu_mem : u ∈ Set.Ioo (-R) R := by
    constructor <;> dsimp only [R] <;> linarith [le_abs_self u, neg_le_abs u]
  have hopen : IsOpen (Set.Ioo (-R) R) := isOpen_Ioo
  have hpre : IsPreconnected (Set.Ioo (-R) R) := isPreconnected_Ioo
  have hdiff : ∀ (j : ℤ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      HasDerivAt (fun x : ℝ ↦ iteratedDeriv k f.logPullback (x + (j : ℝ) * Real.log γ))
        (iteratedDeriv (k + 1) f.logPullback (y + (j : ℝ) * Real.log γ)) y := fun j y _ ↦ by
    have hfk : DifferentiableAt ℝ (iteratedDeriv k f.logPullback) (y + (j : ℝ) * Real.log γ) :=
      (f.contDiff_logPullback.differentiable_iteratedDeriv k (mod_cast WithTop.coe_lt_top k)) _
    have hadd : HasDerivAt (fun x : ℝ ↦ x + (j : ℝ) * Real.log γ) 1 y :=
      (hasDerivAt_id y).add_const ((j : ℝ) * Real.log γ)
    have hcomp := hfk.hasDerivAt.scomp y hadd
    rw [one_smul, ← iteratedDeriv_succ] at hcomp
    exact hcomp
  have hbound : ∀ (j : ℤ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      ‖iteratedDeriv (k + 1) f.logPullback (y + (j : ℝ) * Real.log γ)‖ ≤ v (k + 1) j :=
    fun j y hy ↦ hv_bound (k + 1) j y (abs_lt.mpr hy)
  exact hasDerivAt_tsum_of_isPreconnected (hv_sum (k + 1)) hopen hpre hdiff hbound
    hu_mem (summable_iteratedDeriv_logPullback_shift γ hγ f k u) hu_mem

/-- Term-by-term `k`-th derivative of the periodized logarithmic pullback. -/
theorem iteratedDeriv_tsum_logPullback_shift (f : ExpSchwartzPosReal) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ ∑' j : ℤ, f.logPullback (x + (j : ℝ) * Real.log γ)) u =
      ∑' j : ℤ, iteratedDeriv k f.logPullback (u + (j : ℝ) * Real.log γ) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k
        (fun x : ℝ ↦ ∑' j : ℤ, f.logPullback (x + (j : ℝ) * Real.log γ)) =
        fun x : ℝ ↦ ∑' j : ℤ, iteratedDeriv k f.logPullback (x + (j : ℝ) * Real.log γ) from
      funext ih]
    exact (hasDerivAt_tsum_logPullback_shift γ hγ f k u).deriv

/-- The periodized logarithmic pullback is `C^∞` on `ℝ`. -/
theorem contDiff_tsum_logPullback_shift (f : ExpSchwartzPosReal) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ ∑' j : ℤ, f.logPullback (x + (j : ℝ) * Real.log γ)) := by
  have haux : ∀ (n : ℕ) (g : ExpSchwartzPosReal),
      ContDiff ℝ (n : ℕ∞) (fun x : ℝ ↦ ∑' j : ℤ, g.logPullback (x + (j : ℝ) * Real.log γ)) := by
    intro n
    induction n with
    | zero =>
      intro g
      refine contDiff_zero.mpr ?_
      have hdiff : Differentiable ℝ
          (fun x : ℝ ↦ ∑' j : ℤ, g.logPullback (x + (j : ℝ) * Real.log γ)) := fun x ↦ by
        have hd := hasDerivAt_tsum_logPullback_shift γ hγ g 0 x
        simpa only [iteratedDeriv_zero] using hd.differentiableAt
      exact hdiff.continuous
    | succ n ih =>
      intro g
      rw [Nat.cast_add, Nat.cast_one, WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ ?_, fun htop ↦ absurd htop (by simp), ?_⟩
      · have hd := hasDerivAt_tsum_logPullback_shift γ hγ g 0 x
        simpa only [iteratedDeriv_zero] using hd.differentiableAt
      · have hder : deriv (fun x : ℝ ↦ ∑' j : ℤ, g.logPullback (x + (j : ℝ) * Real.log γ)) =
            fun x : ℝ ↦ ∑' j : ℤ,
              (ExpSchwartzPosReal.eulerDeriv g).logPullback (x + (j : ℝ) * Real.log γ) := by
          funext x
          have hd := (hasDerivAt_tsum_logPullback_shift γ hγ g 0 x).deriv
          simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hd
          rw [hd]
          refine tsum_congr fun j ↦ ?_
          rw [ExpSchwartzPosReal.logPullback_eulerDeriv]
        rw [hder]
        exact ih (ExpSchwartzPosReal.eulerDeriv g)
  rw [contDiff_infty]
  exact fun n ↦ haux n f

omit hγ in
/-- Periodicity of `u ↦ ∑' j : ℤ, f.logPullback (u + j * log γ)` with period `Real.log γ`. -/
theorem periodic_tsum_logPullback_shift (f : ExpSchwartzPosReal) :
    Function.Periodic (fun u : ℝ ↦ ∑' j : ℤ, f.logPullback (u + (j : ℝ) * Real.log γ))
      (Real.log γ) := by
  intro u
  dsimp only
  have hfun : (fun j : ℤ ↦ f.logPullback (u + Real.log γ + (j : ℝ) * Real.log γ)) =
      fun j : ℤ ↦ f.logPullback (u + ((j + 1 : ℤ) : ℝ) * Real.log γ) := funext fun j ↦ by
    push_cast; congr 1; ring
  rw [hfun]
  exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
    (fun j : ℤ ↦ f.logPullback (u + (j : ℝ) * Real.log γ))

/-- **Definition 4.2.1.1 (Monogenic periodization over `ℝ_{>0}`)**: for `γ > 1` and
`f : ExpSchwartzPosReal`, `periodization γ hγ f : SmoothPosRealQuot γ hγ` is the smooth periodic
function `[t] ↦ ∑' k : ℤ, f (γ^k * t)`. -/
noncomputable def periodization (f : ExpSchwartzPosReal) : SmoothPosRealQuot γ hγ :=
  SmoothPosRealQuot.ofPeriodicSmooth γ hγ
    (fun u : ℝ ↦ ∑' j : ℤ, f.logPullback (u + (j : ℝ) * Real.log γ))
    (contDiff_tsum_logPullback_shift γ hγ f)
    (periodic_tsum_logPullback_shift γ f)

theorem logPullback_periodization (f : ExpSchwartzPosReal) (u : ℝ) :
    (periodization γ hγ f).logPullback u =
      ∑' j : ℤ, f.logPullback (u + (j : ℝ) * Real.log γ) :=
  SmoothPosRealQuot.logPullback_ofPeriodicSmooth γ hγ _ _ _ u

/-- Pointwise evaluation formula `(4.2.1.2)`:
`periodization γ hγ f (QuotientGroup.mk t) = ∑' k : ℤ, f (γ^k * t)`. -/
theorem periodization_mk (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    periodization γ hγ f (QuotientGroup.mk t) =
      ∑' k : ℤ, f (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t) := by
  have hγpos : 0 < γ := zero_lt_one.trans hγ
  have htpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
  have h1 : periodization γ hγ f (QuotientGroup.mk t) =
      (periodization γ hγ f).logPullback (logPosReal t) := by
    rw [SmoothPosRealQuot.logPullback_def, expPosReal_logPosReal]
  rw [h1, logPullback_periodization]
  refine tsum_congr fun k ↦ ?_
  rw [ExpSchwartzPosReal.logPullback_def]
  congr 1
  apply Units.ext
  apply NNReal.eq
  simp only [Units.val_mul, NNReal.coe_mul, coe_expPosReal, logPosReal_def]
  rw [Real.exp_add, Real.exp_log htpos, mul_comm]
  congr 1
  have hpow : (((posRealUnit γ hγpos ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = γ ^ k := by
    rw [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, coe_posRealUnit]
  rw [hpow, ← Real.rpow_intCast, Real.rpow_def_of_pos hγpos, mul_comm]

/-- Periodization commutes with the Euler derivative `t ∂_t`. -/
theorem eulerDeriv_periodization (f : ExpSchwartzPosReal) :
    SmoothPosRealQuot.eulerDeriv (periodization γ hγ f) =
      periodization γ hγ (ExpSchwartzPosReal.eulerDeriv f) := by
  apply SmoothPosRealQuot.ext_logPullback
  funext u
  rw [SmoothPosRealQuot.logPullback_eulerDeriv, logPullback_periodization]
  have hfun : (periodization γ hγ f).logPullback =
      fun x : ℝ ↦ ∑' j : ℤ, f.logPullback (x + (j : ℝ) * Real.log γ) :=
    funext fun x ↦ logPullback_periodization γ hγ f x
  rw [hfun]
  have hd := (hasDerivAt_tsum_logPullback_shift γ hγ f 0 u).deriv
  simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at hd
  rw [hd]
  refine tsum_congr fun j ↦ ?_
  rw [ExpSchwartzPosReal.logPullback_eulerDeriv]

/-- Periodization commutes with iterates `(t ∂_t)^k`. -/
theorem eulerDeriv_iterate_periodization (f : ExpSchwartzPosReal) (k : ℕ) :
    (SmoothPosRealQuot.eulerDeriv^[k]) (periodization γ hγ f) =
      periodization γ hγ ((ExpSchwartzPosReal.eulerDeriv^[k]) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eulerDeriv_periodization, ih]

/-- Explicit seminorm continuity bound for periodization: for every `k : ℕ` and `N ≥ 1`,
`q_k(Φ_γ(f)) ≤ (2 / (1 - γ^{-N})) * p_{k, N}(f)`. -/
theorem seminorm_periodization_le (f : ExpSchwartzPosReal) (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    SmoothPosRealQuot.seminorm γ hγ k (periodization γ hγ f) ≤
      (2 / (1 - γ ^ (-(N : ℤ)))) * ExpSchwartzPosReal.seminorm k N f := by
  have h1sub : 0 < 1 - γ ^ (-(N : ℤ)) := by
    rw [sub_pos, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hγ (by omega))
  refine SmoothPosRealQuot.seminorm_le_bound k _
    (mul_nonneg (div_nonneg (by norm_num) h1sub.le) (apply_nonneg _ _)) fun u ↦ ?_
  have hfun : (periodization γ hγ f).logPullback =
      fun x : ℝ ↦ ∑' j : ℤ, f.logPullback (x + (j : ℝ) * Real.log γ) :=
    funext fun x ↦ logPullback_periodization γ hγ f x
  rw [hfun, iteratedDeriv_tsum_logPullback_shift γ hγ f k u]
  exact norm_tsum_iteratedDeriv_logPullback_shift_le γ hγ f k hN u

/-- **Lemma 4.2.1.5 (1)**: The monogenic periodization operator `Φ_γ` as a continuous linear map
`ExpSchwartzPosReal →L[ℂ] SmoothPosRealQuot γ hγ`. -/
noncomputable def periodizationCLM : ExpSchwartzPosReal →L[ℂ] SmoothPosRealQuot γ hγ :=
  let L : ExpSchwartzPosReal →ₗ[ℂ] SmoothPosRealQuot γ hγ :=
    { toFun := periodization γ hγ
      map_add' := fun f g ↦ SmoothPosRealQuot.ext_logPullback <| funext fun u ↦ by
        rw [logPullback_periodization, SmoothPosRealQuot.logPullback_add,
          logPullback_periodization, logPullback_periodization]
        have hsf := summable_iteratedDeriv_logPullback_shift γ hγ f 0 u
        have hsg := summable_iteratedDeriv_logPullback_shift γ hγ g 0 u
        simp only [iteratedDeriv_zero] at hsf hsg
        exact hsf.tsum_add hsg
      map_smul' := fun c f ↦ SmoothPosRealQuot.ext_logPullback <| funext fun u ↦ by
        rw [logPullback_periodization, RingHom.id_apply, SmoothPosRealQuot.logPullback_smul,
          logPullback_periodization]
        simp only [ExpSchwartzPosReal.logPullback_smul]
        exact tsum_mul_left }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded ExpSchwartzPosReal.withSeminorms
      (SmoothPosRealQuot.withSeminorms γ hγ) L fun k ↦ by
        have h1sub : 0 < 1 - γ ^ (-(1 : ℤ)) := by
          rw [sub_pos, zpow_neg_one]
          exact inv_lt_one_of_one_lt₀ hγ
        refine ⟨{(k, 1)}, ⟨2 / (1 - γ ^ (-(1 : ℤ))), div_nonneg (by norm_num) h1sub.le⟩, fun f ↦ ?_⟩
        change SmoothPosRealQuot.seminorm γ hγ k (periodization γ hγ f) ≤
          (2 / (1 - γ ^ (-(1 : ℤ)))) *
            (Finset.sup {(k, 1)} (fun p : ℕ × ℕ ↦ ExpSchwartzPosReal.seminorm p.1 p.2)) f
        rw [Finset.sup_singleton]
        exact seminorm_periodization_le γ hγ f k le_rfl }

@[simp]
theorem periodizationCLM_apply (f : ExpSchwartzPosReal) :
    periodizationCLM γ hγ f = periodization γ hγ f := rfl

/-- `γ`-dilation invariance of `periodizationCLM`:
`Φ_γ(D_γ f) = Φ_γ(f)`. -/
theorem periodizationCLM_dilateCLM_gamma (f : ExpSchwartzPosReal) :
    periodizationCLM γ hγ (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ)) f) =
      periodizationCLM γ hγ f := by
  apply SmoothPosRealQuot.ext_logPullback
  funext u
  rw [periodizationCLM_apply, periodizationCLM_apply, logPullback_periodization,
    logPullback_periodization]
  have hfun : (fun j : ℤ ↦
      (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ)) f).logPullback
        (u + (j : ℝ) * Real.log γ)) =
      fun j : ℤ ↦ f.logPullback (u + ((j + 1 : ℤ) : ℝ) * Real.log γ) := funext fun j ↦ by
    rw [ExpSchwartzPosReal.logPullback_dilateCLM, logPosReal_def, coe_posRealUnit]
    push_cast
    congr 1
    ring
  rw [hfun]
  exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
    (fun j : ℤ ↦ f.logPullback (u + (j : ℝ) * Real.log γ))

/-- `γ^k`-dilation invariance of `periodizationCLM` for every `k : ℤ`. -/
theorem periodizationCLM_dilateCLM_gamma_zpow (k : ℤ) (f : ExpSchwartzPosReal) :
    periodizationCLM γ hγ
        (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ k) f) =
      periodizationCLM γ hγ f := by
  apply SmoothPosRealQuot.ext_logPullback
  funext u
  rw [periodizationCLM_apply, periodizationCLM_apply, logPullback_periodization,
    logPullback_periodization]
  have hfun : (fun j : ℤ ↦
      (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ) ^ k) f).logPullback
        (u + (j : ℝ) * Real.log γ)) =
      fun j : ℤ ↦ f.logPullback (u + ((j + k : ℤ) : ℝ) * Real.log γ) := funext fun j ↦ by
    rw [ExpSchwartzPosReal.logPullback_dilateCLM, logPosReal_zpow, logPosReal_def, coe_posRealUnit]
    push_cast
    congr 1
    ring
  rw [hfun]
  exact Equiv.tsum_eq (Equiv.addRight k)
    (fun j : ℤ ↦ f.logPullback (u + (j : ℝ) * Real.log γ))

end PeriodizationOperator

/-! ### 3. Smooth $\gamma^{\mathbb{Z}}$-partition of unity and continuous linear right inverse -/

section PartitionOfUnity

variable (γ : ℝ) (hγ : 1 < γ)
include hγ

/-- Smooth compactly supported bump function on `ℝ` equal to `1` on `[-log γ, log γ]` and
vanishing outside `(-2 log γ, 2 log γ)`. -/
noncomputable def logBump : ContDiffBump (0 : ℝ) where
  rIn := Real.log γ
  rOut := 2 * Real.log γ
  rIn_pos := Real.log_pos hγ
  rIn_lt_rOut := by linarith [Real.log_pos hγ]

/-- Smooth compactly supported element of `ExpSchwartzPosReal` obtained from `logBump γ hγ`. -/
noncomputable def bumpExpSchwartz : ExpSchwartzPosReal :=
  ExpSchwartzPosReal.ofLogCompactSupport
    (fun u : ℝ ↦ Complex.ofRealCLM (logBump γ hγ u))
    (Complex.ofRealCLM.contDiff.comp (logBump γ hγ).contDiff)
    ((logBump γ hγ).hasCompactSupport.comp_left Complex.ofReal_zero)

theorem logPullback_bumpExpSchwartz (u : ℝ) :
    (bumpExpSchwartz γ hγ).logPullback u = ((logBump γ hγ u : ℝ) : ℂ) :=
  ExpSchwartzPosReal.logPullback_ofLogCompactSupport _ _ _ u

/-- Lower bound `1 ≤ Re (Φ_γ(bumpExpSchwartz)([exp u]))` everywhere on `ℝ`. -/
theorem re_periodization_bump_ge_one (u : ℝ) :
    1 ≤ ((periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback u).re := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  rw [logPullback_periodization]
  have hsum := summable_iteratedDeriv_logPullback_shift γ hγ (bumpExpSchwartz γ hγ) 0 u
  simp only [iteratedDeriv_zero] at hsum
  have hre : (∑' j : ℤ, (bumpExpSchwartz γ hγ).logPullback (u + (j : ℝ) * Real.log γ)).re =
      ∑' j : ℤ, logBump γ hγ (u + (j : ℝ) * Real.log γ) := by
    have h1 : (∑' j : ℤ, (bumpExpSchwartz γ hγ).logPullback (u + (j : ℝ) * Real.log γ)).re =
        ∑' j : ℤ, ((bumpExpSchwartz γ hγ).logPullback (u + (j : ℝ) * Real.log γ)).re :=
      Complex.reCLM.map_tsum hsum
    refine h1.trans (tsum_congr fun j ↦ ?_)
    rw [logPullback_bumpExpSchwartz, Complex.ofReal_re]
  rw [hre]
  have hsum_real : Summable fun j : ℤ ↦ logBump γ hγ (u + (j : ℝ) * Real.log γ) := by
    refine (Complex.reCLM.hasSum hsum.hasSum).summable.congr fun j ↦ ?_
    change ((bumpExpSchwartz γ hγ).logPullback (u + (j : ℝ) * Real.log γ)).re = _
    rw [logPullback_bumpExpSchwartz, Complex.ofReal_re]
  let k₀ : ℤ := -⌊u / Real.log γ⌋
  have hk₀_le : |u + (k₀ : ℝ) * Real.log γ| ≤ Real.log γ := by
    have hfl1 : (⌊u / Real.log γ⌋ : ℝ) ≤ u / Real.log γ := Int.floor_le _
    have hfl2 : u / Real.log γ < (⌊u / Real.log γ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul1 : (⌊u / Real.log γ⌋ : ℝ) * Real.log γ ≤ u := (le_div_iff₀ hlog).mp hfl1
    have hmul2 : u < ((⌊u / Real.log γ⌋ : ℝ) + 1) * Real.log γ := (div_lt_iff₀ hlog).mp hfl2
    have hval : u + (k₀ : ℝ) * Real.log γ = u - (⌊u / Real.log γ⌋ : ℝ) * Real.log γ := by
      dsimp only [k₀]; push_cast; ring
    rw [hval, abs_le]
    constructor <;> linarith
  have hone : logBump γ hγ (u + (k₀ : ℝ) * Real.log γ) = 1 := by
    refine (logBump γ hγ).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hk₀_le
  have hge := hsum_real.le_tsum k₀ (fun j _ ↦ (logBump γ hγ).nonneg)
  linarith

/-- Nonvanishing of the periodized bump function everywhere on `ℝ`. -/
theorem periodization_bump_ne_zero (u : ℝ) :
    (periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback u ≠ 0 := fun h ↦ by
  have hge := re_periodization_bump_ge_one γ hγ u
  rw [h, Complex.zero_re] at hge
  linarith

/-- Smooth compactly supported $\gamma^{\mathbb{Z}}$-partition of unity `η : ExpSchwartzPosReal`
satisfying `periodizationCLM γ hγ η = 1` (i.e. `∑' k : ℤ, η (γ^k * t) = 1` for all `t`). -/
noncomputable def smoothPartitionOfUnity : ExpSchwartzPosReal :=
  ExpSchwartzPosReal.ofLogCompactSupport
    (fun u : ℝ ↦
      Complex.ofRealCLM (logBump γ hγ u) *
        ((periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback u)⁻¹)
    ((Complex.ofRealCLM.contDiff.comp (logBump γ hγ).contDiff).mul
      ((periodization γ hγ (bumpExpSchwartz γ hγ)).contDiff_logPullback.inv
        (periodization_bump_ne_zero γ hγ)))
    (((logBump γ hγ).hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)

theorem logPullback_smoothPartitionOfUnity (u : ℝ) :
    (smoothPartitionOfUnity γ hγ).logPullback u =
      ((logBump γ hγ u : ℝ) : ℂ) *
        ((periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback u)⁻¹ :=
  ExpSchwartzPosReal.logPullback_ofLogCompactSupport _ _ _ u

/-- The smooth partition of unity `smoothPartitionOfUnity γ hγ` periodizes identically to `1`. -/
theorem periodization_smoothPartitionOfUnity (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    periodizationCLM γ hγ (smoothPartitionOfUnity γ hγ) g = 1 := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective g
  have h1 : periodizationCLM γ hγ (smoothPartitionOfUnity γ hγ) (QuotientGroup.mk t) =
      (periodization γ hγ (smoothPartitionOfUnity γ hγ)).logPullback (logPosReal t) := by
    rw [periodizationCLM_apply, SmoothPosRealQuot.logPullback_def, expPosReal_logPosReal]
  rw [h1, logPullback_periodization]
  set u : ℝ := logPosReal t
  set D : ℂ := (periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback u
  have hDne : D ≠ 0 := periodization_bump_ne_zero γ hγ u
  have hper_D : ∀ j : ℤ,
      (periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback (u + (j : ℝ) * Real.log γ) = D :=
    fun j ↦ (periodization γ hγ (bumpExpSchwartz γ hγ)).logPullback_periodic.int_mul j u
  have hfun : (fun j : ℤ ↦ (smoothPartitionOfUnity γ hγ).logPullback (u + (j : ℝ) * Real.log γ)) =
      fun j : ℤ ↦ (bumpExpSchwartz γ hγ).logPullback (u + (j : ℝ) * Real.log γ) * D⁻¹ := by
    funext j
    rw [logPullback_smoothPartitionOfUnity, logPullback_bumpExpSchwartz, hper_D j]
  rw [hfun, tsum_mul_right, ← logPullback_periodization]
  exact mul_inv_cancel₀ hDne

/-- Continuous linear right inverse `S_γ : SmoothPosRealQuot γ hγ →L[ℂ] ExpSchwartzPosReal`
defined by multiplying `φ.logPullback` against `smoothPartitionOfUnity γ hγ`. -/
noncomputable def periodizationSectionCLM :
    SmoothPosRealQuot γ hγ →L[ℂ] ExpSchwartzPosReal :=
  let η : ExpSchwartzPosReal := smoothPartitionOfUnity γ hγ
  let L : SmoothPosRealQuot γ hγ →ₗ[ℂ] ExpSchwartzPosReal :=
    { toFun := fun φ ↦ ExpSchwartzPosReal.mulLogBounded φ.logPullback φ.contDiff_logPullback
        (fun k ↦ ⟨SmoothPosRealQuot.seminorm γ hγ k φ,
          fun u ↦ SmoothPosRealQuot.norm_iteratedDeriv_logPullback_le_seminorm k φ u⟩) η
      map_add' := fun φ ψ ↦ ExpSchwartzPosReal.ext fun t ↦ by
        simp [ExpSchwartzPosReal.mulLogBounded_apply, add_mul]
      map_smul' := fun c φ ↦ ExpSchwartzPosReal.ext fun t ↦ by
        simp [ExpSchwartzPosReal.mulLogBounded_apply, mul_assoc] }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (SmoothPosRealQuot.withSeminorms γ hγ)
      ExpSchwartzPosReal.withSeminorms L fun p ↦ by
        set C : ℝ := ∑ i ∈ Finset.range (p.1 + 1),
          ((p.1.choose i : ℝ) * ExpSchwartzPosReal.seminorm (p.1 - i) p.2 η)
        have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
        refine ⟨Finset.range (p.1 + 1), ⟨C, hC0⟩, fun φ ↦ ?_⟩
        change ExpSchwartzPosReal.seminorm p.1 p.2 (L φ) ≤
          C * ((Finset.range (p.1 + 1)).sup (SmoothPosRealQuot.seminorm γ hγ)) φ
        have hle := ExpSchwartzPosReal.seminorm_mulLogBounded_le φ.logPullback
          φ.contDiff_logPullback
          (fun k ↦ ⟨SmoothPosRealQuot.seminorm γ hγ k φ,
            fun u ↦ SmoothPosRealQuot.norm_iteratedDeriv_logPullback_le_seminorm k φ u⟩)
          η p.1 p.2 (fun i ↦ SmoothPosRealQuot.seminorm γ hγ i φ)
          (fun i _ ↦ apply_nonneg _ _)
          (fun i _ u ↦ SmoothPosRealQuot.norm_iteratedDeriv_logPullback_le_seminorm i φ u)
        refine hle.trans ?_
        dsimp only [C]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hsup : SmoothPosRealQuot.seminorm γ hγ i φ ≤
            ((Finset.range (p.1 + 1)).sup (SmoothPosRealQuot.seminorm γ hγ)) φ :=
          (Finset.le_sup (f := SmoothPosRealQuot.seminorm γ hγ) hi) φ
        have hnn : 0 ≤ (p.1.choose i : ℝ) * ExpSchwartzPosReal.seminorm (p.1 - i) p.2 η :=
          mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
        calc (p.1.choose i : ℝ) * SmoothPosRealQuot.seminorm γ hγ i φ *
              ExpSchwartzPosReal.seminorm (p.1 - i) p.2 η
            = ((p.1.choose i : ℝ) * ExpSchwartzPosReal.seminorm (p.1 - i) p.2 η) *
                SmoothPosRealQuot.seminorm γ hγ i φ := by ring
          _ ≤ ((p.1.choose i : ℝ) * ExpSchwartzPosReal.seminorm (p.1 - i) p.2 η) *
                ((Finset.range (p.1 + 1)).sup (SmoothPosRealQuot.seminorm γ hγ)) φ :=
              mul_le_mul_of_nonneg_left hsup hnn }

theorem periodizationSectionCLM_apply (φ : SmoothPosRealQuot γ hγ) (t : ℝ≥0ˣ) :
    periodizationSectionCLM γ hγ φ t =
      φ (QuotientGroup.mk t) * smoothPartitionOfUnity γ hγ t := by
  change φ.logPullback (logPosReal t) * smoothPartitionOfUnity γ hγ t = _
  rw [SmoothPosRealQuot.logPullback_def, expPosReal_logPosReal]

/-- Right-inverse identity: `Φ_γ (S_γ φ) = φ` for every `φ : SmoothPosRealQuot γ hγ`. -/
theorem periodizationCLM_sectionCLM (φ : SmoothPosRealQuot γ hγ) :
    periodizationCLM γ hγ (periodizationSectionCLM γ hγ φ) = φ := by
  apply SmoothPosRealQuot.ext
  intro g
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective g
  rw [periodizationCLM_apply, periodization_mk]
  have hfun : (fun k : ℤ ↦
      periodizationSectionCLM γ hγ φ (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t)) =
      fun k : ℤ ↦
        φ (QuotientGroup.mk t) *
          smoothPartitionOfUnity γ hγ (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t) := by
    funext k
    rw [periodizationSectionCLM_apply, mk_gamma_zpow_mul]
  rw [hfun, tsum_mul_left, ← periodization_mk γ hγ, ← periodizationCLM_apply,
    periodization_smoothPartitionOfUnity, mul_one]

/-- Composition identity `Φ_γ ∘ S_γ = id`. -/
theorem periodizationCLM_comp_sectionCLM :
    (periodizationCLM γ hγ).comp (periodizationSectionCLM γ hγ) =
      ContinuousLinearMap.id ℂ (SmoothPosRealQuot γ hγ) :=
  ContinuousLinearMap.ext fun φ ↦ periodizationCLM_sectionCLM γ hγ φ

/-- `periodizationCLM γ hγ` is surjective. -/
theorem surjective_periodizationCLM : Function.Surjective (periodizationCLM γ hγ) :=
  fun φ ↦ ⟨periodizationSectionCLM γ hγ φ, periodizationCLM_sectionCLM γ hγ φ⟩

/-- `periodizationCLM γ hγ` is an open map (strict topological homomorphism), directly from the
continuous linear right inverse `periodizationSectionCLM γ hγ`. -/
theorem isOpenMap_periodizationCLM : IsOpenMap (periodizationCLM γ hγ) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro φ hφ
  obtain ⟨f, hfU, rfl⟩ := hφ
  let shift : SmoothPosRealQuot γ hγ → ExpSchwartzPosReal :=
    fun ψ ↦ f + periodizationSectionCLM γ hγ (ψ - periodizationCLM γ hγ f)
  have hshift_cont : Continuous shift :=
    continuous_const.add ((periodizationSectionCLM γ hγ).continuous.comp
      (continuous_id.sub continuous_const))
  have hshift_at : shift (periodizationCLM γ hγ f) = f := by
    simp [shift]
  have hpre : shift ⁻¹' U ∈ 𝓝 (periodizationCLM γ hγ f) :=
    hshift_cont.continuousAt.preimage_mem_nhds (hshift_at.symm ▸ hU.mem_nhds hfU)
  refine Filter.mem_of_superset hpre fun ψ hψ ↦ ?_
  refine ⟨shift ψ, hψ, ?_⟩
  dsimp only [shift]
  rw [map_add, periodizationCLM_sectionCLM, add_sub_cancel]

end PartitionOfUnity

/-! ### 4. Mellin–Fourier intertwining, Weil Haar disintegration, and Poisson summation -/

section MellinFourierIntertwining

variable (γ : ℝ) (hγ : 1 < γ)
include hγ

/-- **Mellin–Fourier intertwining (Lemma 4.2.1.5 (2))**:
for every `m : ℤ` and `f : ExpSchwartzPosReal`,
`a_m(Φ_γ(f)) = (log γ)⁻¹ * mellin f (-2πim / log γ)`. -/
theorem fourierCoeffCLM_periodizationCLM (m : ℤ) (f : ExpSchwartzPosReal) :
    SmoothPosRealQuot.fourierCoeffCLM γ hγ m (periodizationCLM γ hγ f) =
      ((Real.log γ)⁻¹ : ℂ) *
        ExpSchwartzPosReal.mellinCLM (-(2 * Real.pi * Complex.I * m / Real.log γ)) f := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have _ : Fact (0 < Real.log γ) := ⟨hlog⟩
  rw [SmoothPosRealQuot.fourierCoeffCLM_eq_fourierCoeff,
    fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Complex.real_smul, one_div,
    Complex.ofReal_inv, ExpSchwartzPosReal.mellinCLM_apply,
    ExpSchwartzPosReal.mellin_eq_integral_logPullback]
  congr 1
  let s : ℂ := -(2 * Real.pi * Complex.I * m / Real.log γ)
  let h : ℝ → ℂ := fun v ↦ Complex.exp (s * v) * f.logPullback v
  let G : ℤ → ℝ → ℂ := fun j u ↦ h (u + (j : ℝ) * Real.log γ)
  have hcongr_int :
      ∫ u in (0 : ℝ)..(Real.log γ),
          fourier (T := Real.log γ) (-m) (u : AddCircle (Real.log γ)) •
            (periodizationCLM γ hγ f).toAddCircle (u : AddCircle (Real.log γ)) =
        ∫ u in Set.Ioc (0 : ℝ) (Real.log γ), ∑' j : ℤ, G j u := by
    rw [intervalIntegral.integral_of_le hlog.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [SmoothPosRealQuot.toAddCircle_coe, periodizationCLM_apply, logPullback_periodization,
      smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [G, h]
    rw [fourier_coe_apply]
    congr 1
    have hexp_per : Complex.exp (s * (((j : ℝ) * Real.log γ : ℝ) : ℂ)) = 1 := by
      dsimp only [s]
      have hlogC : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog.ne'
      have harg : -(2 * Real.pi * Complex.I * (m : ℂ) / Real.log γ) *
            (((j : ℝ) * Real.log γ : ℝ) : ℂ) =
          ((-m * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hlogC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-m * j)
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp_per, mul_one]
    congr 1
    dsimp only [s]
    push_cast
    ring
  rw [hcongr_int]
  have hcont_h : Continuous h :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      f.contDiff_logPullback.continuous
  have hcont_G : ∀ j : ℤ, Continuous (G j) := fun j ↦
    hcont_h.comp (continuous_id.add continuous_const)
  have hG_int : ∀ j : ℤ, IntegrableOn (G j) (Set.Ioc (0 : ℝ) (Real.log γ)) volume := fun j ↦
    ((hcont_G j).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hshift_any : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ℝ → E) (j : ℤ),
      ∫ u in Set.Ioc (0 : ℝ) (Real.log γ), F (u + (j : ℝ) * Real.log γ) =
        ∫ v in Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ), F v :=
    fun F j ↦ by
      have htrans := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun v : ℝ ↦ Set.indicator
          (Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) F v)
        ((j : ℝ) * Real.log γ)
      have hind : (fun u : ℝ ↦ Set.indicator
          (Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) F
            (u + (j : ℝ) * Real.log γ)) =
          Set.indicator (Set.Ioc (0 : ℝ) (Real.log γ))
            (fun u ↦ F (u + (j : ℝ) * Real.log γ)) := by
        funext u
        by_cases hu : u ∈ Set.Ioc (0 : ℝ) (Real.log γ)
        · have hu' : u + (j : ℝ) * Real.log γ ∈
              Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ) := by
            simp only [Set.mem_Ioc] at hu ⊢
            constructor <;> linarith
          simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        · have hu' : u + (j : ℝ) * Real.log γ ∉
              Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ) := by
            simp only [Set.mem_Ioc, not_and, not_le] at hu ⊢
            intro hlt
            have := hu (by linarith)
            linarith
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, ← hind]
      exact htrans
  have hpart_disj : Pairwise fun i j : ℤ ↦
      Disjoint (Set.Ioc ((i : ℝ) * Real.log γ) (((i : ℝ) + 1) * Real.log γ))
        (Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    simp only [Set.mem_Ioc] at hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : ((i : ℝ) + 1) * Real.log γ ≤ (j : ℝ) * Real.log γ :=
        mul_le_mul_of_nonneg_right hle hlog.le
      linarith
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : ((j : ℝ) + 1) * Real.log γ ≤ (i : ℝ) * Real.log γ :=
        mul_le_mul_of_nonneg_right hle hlog.le
      linarith
  have hpart_union : (⋃ j : ℤ, Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) =
      Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    let j : ℤ := ⌈v / Real.log γ⌉ - 1
    refine ⟨j, ?_, ?_⟩
    · have h1 : (j : ℝ) < v / Real.log γ := by
        dsimp only [j]; push_cast
        linarith [Int.ceil_lt_add_one (v / Real.log γ)]
      exact (lt_div_iff₀ hlog).mp h1
    · have h2 : v / Real.log γ ≤ (j : ℝ) + 1 := by
        dsimp only [j]; push_cast
        linarith [Int.le_ceil (v / Real.log γ)]
      exact (div_le_iff₀ hlog).mp h2
  have hG_sum_norm : Summable fun j : ℤ ↦ ∫ u in Set.Ioc (0 : ℝ) (Real.log γ), ‖G j u‖ := by
    have hsum_full : IntegrableOn (fun v : ℝ ↦ ‖h v‖)
        (⋃ j : ℤ, Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) volume :=
      (ExpSchwartzPosReal.integrable_exp_mul_logPullback f s).norm.integrableOn
    have hhas := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hpart_disj hsum_full
    exact hhas.summable.congr fun j ↦ (hshift_any (fun v ↦ ‖h v‖) j).symm
  have hG_int_tsum : (∫ u in Set.Ioc (0 : ℝ) (Real.log γ), ∑' j : ℤ, G j u) =
      ∑' j : ℤ, ∫ u in Set.Ioc (0 : ℝ) (Real.log γ), G j u :=
    (integral_tsum_of_summable_integral_norm hG_int hG_sum_norm).symm
  rw [hG_int_tsum]
  have hsum_C : IntegrableOn h
      (⋃ j : ℤ, Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) volume :=
    (ExpSchwartzPosReal.integrable_exp_mul_logPullback f s).integrableOn
  have hhas_C := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hpart_disj hsum_C
  rw [hpart_union, setIntegral_univ] at hhas_C
  have htsum_shift : (∑' j : ℤ, ∫ u in Set.Ioc (0 : ℝ) (Real.log γ), G j u) =
      ∑' j : ℤ, ∫ v in Set.Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ), h v :=
    tsum_congr fun j ↦ hshift_any h j
  rw [htsum_shift]
  exact hhas_C.tsum_eq

/-- **Weil quotient Haar disintegration**:
`∫ g, Φ_γ(f)(g) ∂posRealQuotHaar γ hγ = mellin f 0`. -/
theorem integral_posRealQuotHaar_periodization (f : ExpSchwartzPosReal) :
    ∫ g, periodizationCLM γ hγ f g ∂posRealQuotHaar γ hγ =
      ExpSchwartzPosReal.mellinCLM 0 f := by
  have hlogC : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne'
  have h0 := fourierCoeffCLM_periodizationCLM γ hγ 0 f
  simp only [Int.cast_zero, mul_zero, zero_div, neg_zero] at h0
  rw [SmoothPosRealQuot.fourierCoeffCLM_apply] at h0
  have hchar : (fun g ↦ periodizationCLM γ hγ f g * star (posRealQuotCharFun γ hγ 0 g)) =
      fun g ↦ periodizationCLM γ hγ f g := funext fun g ↦ by
    rw [posRealQuotCharFun_zero, star_one, mul_one]
  rw [hchar] at h0
  exact mul_left_cancel₀ (inv_ne_zero hlogC) h0

/-- **Pointwise Poisson summation formula on `ℝ_{>0} / γ^ℤ`**:
for every `f : ExpSchwartzPosReal` and `t : ℝ≥0ˣ`,
`∑' m : ℤ, ((log γ)⁻¹ * mellin f (-2πim / log γ)) * t^{2πim / log γ} = ∑' k : ℤ, f (γ^k * t)`. -/
theorem hasSum_poissonSummation_posReal (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ) :
    HasSum
      (fun m : ℤ ↦
        (((Real.log γ)⁻¹ : ℂ) *
          ExpSchwartzPosReal.mellinCLM (-(2 * Real.pi * Complex.I * m / Real.log γ)) f) *
          (((t : ℝ≥0) : ℝ) : ℂ) ^ (2 * Real.pi * Complex.I * m / Real.log γ))
      (∑' k : ℤ, f (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t)) := by
  have hexp := (SmoothPosRealQuot.evalCLM γ hγ (QuotientGroup.mk t)).hasSum
    (SmoothPosRealQuot.hasSum_expBasis γ hγ (periodizationCLM γ hγ f))
  rw [SmoothPosRealQuot.evalCLM_apply, periodizationCLM_apply, periodization_mk] at hexp
  refine hexp.congr_fun fun m ↦ ?_
  rw [SmoothPosRealQuot.evalCLM_apply, SmoothPosRealQuot.smul_apply, ← periodizationCLM_apply,
    fourierCoeffCLM_periodizationCLM, SmoothPosRealQuot.expBasis_mk]

end MellinFourierIntertwining

end LocallyConvex
