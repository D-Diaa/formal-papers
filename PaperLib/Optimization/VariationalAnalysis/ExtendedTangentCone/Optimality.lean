/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PeanoTaylor.PolynomialCurve
public import PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Defs

import PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Calculus
import PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Horizon
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# High-Order Necessary Optimality Conditions via Extended Tangent Cones

This module establishes first-, arbitrary-, and low-order necessary optimality conditions for local
minimizers `IsLocalMinOn f S x` on real normed spaces using `posTangentConeAt`, `properTangentSet`,
and `extendedTangentSlice` together with `IteratedDifferentiableAt` and `polynomialTaylorCoeff`,
alongside private concrete Euclidean witnesses on `cuspSet` and `unitParabolaSet`:

1. **First-order necessary optimality**: for a differentiable objective at `x`, `IsLocalMinOn f S x`
   forces `0 ≤ fderiv ℝ f x h` for every `h ∈ posTangentConeAt S x`.
2. **Arbitrary-order necessary optimality (`2 ≤ k`)**: assuming `IteratedDifferentiableAt k f x`,
   `IsLocalMinOn f S x`, and vanishing lower-order curve Taylor coefficients
   `∀ s ∈ Finset.Icc 1 (k - 1), polynomialTaylorCoeff f x h s = 0`:
   - `0 ≤ fderiv ℝ f x w + polynomialTaylorCoeff f x h k` for every `w ∈ properTangentSet k S x h`;
   - `0 ≤ fderiv ℝ f x w` for every `w ∈ extendedTangentSlice k ⊤ S x h`;
   - `0 ≤ α * fderiv ℝ f x w + polynomialTaylorCoeff f x h k` for `0 < α` and
     `w ∈ extendedTangentSlice k (ENNReal.ofReal α) S x h`;
   - `0 ≤ polynomialTaylorCoeff f x h k` whenever `(extendedTangentSlice k 0 S x h).Nonempty`.
3. **Low-order specializations (`k = 2` and `k = 3`)**: explicit derivative/Hessian/cubic
   optimality conditions along `properTangentSet` and `extendedTangentSlice ... ⊤`.
4. **Concrete Euclidean witnesses**: private non-vacuity and sharpness checks on
   `EuclideanSpace ℝ (Fin 2)` via `cuspSet` and `unitParabolaSet`.

## Main declarations

- `PaperLib.VariationalAnalysis.fderiv_nonneg_of_isLocalMinOn`.
- `PaperLib.VariationalAnalysis.fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis.fderiv_nonneg_of_mem_extendedTangentSlice_top_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis.mul_fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis`
  `.polynomialTaylorCoeff_nonneg_of_nonempty_extendedTangentSlice_zero_of_isLocalMinOn`.
- `PaperLib.VariationalAnalysis.fderiv_add_half_fderiv2_nonneg_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis.fderiv_nonneg_of_mem_extendedTangentSlice_two_top_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis.fderiv_add_fderiv2_add_sixth_fderiv3_nonneg_of_isLocalMinOn`,
  `PaperLib.VariationalAnalysis`
  `.fderiv_nonneg_of_mem_extendedTangentSlice_three_top_of_isLocalMinOn`.
-/

public section

open Asymptotics Filter PaperLib.PeanoTaylor Set
open scoped Topology ENNReal

namespace PaperLib.VariationalAnalysis

/-! ### First-order necessary optimality condition -/

section FirstOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order necessary optimality condition: if `x` is a local minimizer of `f` on `S` and `f`
is Fréchet differentiable at `x`, then `0 ≤ fderiv ℝ f x h` for every `h ∈ posTangentConeAt S x`. -/
theorem fderiv_nonneg_of_isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (hmin : IsLocalMinOn f S x) (hf : DifferentiableAt ℝ f x) {h : E}
    (hh : h ∈ posTangentConeAt S x) : 0 ≤ fderiv ℝ f x h :=
  hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt hh

end FirstOrder

/-! ### Arbitrary-order necessary optimality conditions -/

section HighOrder

private lemma multilinear_apply_const_add_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) ℝ) (u v : E) :
    ‖L (fun _ ↦ u + v) - L (fun _ ↦ u)‖ ≤
      (m : ℝ) * ‖L‖ * ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1) := by
  have hexp : L (fun _ : Fin m ↦ u + v) - L (fun _ : Fin m ↦ u) =
      ∑ i : Fin m, L (fun j ↦ if j < i then u + v else if i = j then v else u) := by
    have hsub := L.toMultilinearMap.map_sub_map_piecewise (fun _ : Fin m ↦ u + v)
      (fun _ : Fin m ↦ u) Finset.univ
    rw [Finset.piecewise_univ] at hsub
    change (L.toMultilinearMap (fun _ : Fin m ↦ u + v) - L.toMultilinearMap (fun _ : Fin m ↦ u)) = _
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg L (funext fun j ↦ by
      simp only [Finset.mem_univ, forall_true_left, add_sub_cancel_left])
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin m,
      ‖L (fun j ↦ if j < i then u + v else if i = j then v else u)‖ ≤
        ‖L‖ * ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1) := fun i ↦ by
    let vec : Fin m → E := fun j ↦ if j < i then u + v else if i = j then v else u
    have hnorm : ‖L vec‖ ≤ ‖L‖ * ∏ j : Fin m, ‖vec j‖ := L.le_opNorm vec
    have hprod : ∏ j : Fin m, ‖vec j‖ ≤ ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin m ↦ ‖vec j‖) (Finset.mem_univ i)]
      have hvec_i : vec i = v := by simp [vec]
      rw [hvec_i]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
      have hle : ∀ j ∈ Finset.univ.erase i, ‖vec j‖ ≤ ‖u‖ + ‖v‖ := fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        dsimp only [vec]
        split_ifs with h1 h2
        · exact norm_add_le u v
        · exact absurd h2.symm hji
        · exact le_add_of_nonneg_right (norm_nonneg v)
      have hpow : (‖u‖ + ‖v‖) ^ (m - 1) =
          ∏ _j ∈ Finset.univ.erase i, (‖u‖ + ‖v‖) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      rw [hpow]
      exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg (vec j)) fun j hj ↦ hle j hj
    calc
      ‖L vec‖ ≤ ‖L‖ * ∏ j : Fin m, ‖vec j‖ := hnorm
      _ ≤ ‖L‖ * (‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1)) := mul_le_mul_of_nonneg_left hprod (norm_nonneg L)
      _ = ‖L‖ * ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1) := by ring
  calc
    ∑ i : Fin m, ‖L (fun j ↦ if j < i then u + v else if i = j then v else u)‖
      ≤ ∑ _i : Fin m, (‖L‖ * ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (m : ℝ) * (‖L‖ * ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (m : ℝ) * ‖L‖ * ‖v‖ * (‖u‖ + ‖v‖) ^ (m - 1) := by ring

private lemma localMinOn_polyCurve_seq_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 2 ≤ k) {f : E → ℝ} {S : Set E} {x : E}
    (hf : IteratedDifferentiableAt k f x) (hmin : IsLocalMinOn f S x)
    {h : Fin (k - 1) → E}
    (hvanish : ∀ s ∈ Finset.Icc 1 (k - 1), polynomialTaylorCoeff f x h s = 0)
    {t τ : ℕ → ℝ} {wseq : ℕ → E} {w : E} {L : ℝ}
    (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hτpos : ∀ n, 0 < τ n) (hτ0 : Tendsto τ atTop (𝓝 0))
    (hrat : Tendsto (fun n ↦ t n / τ n) atTop (𝓝 L))
    (hw : Tendsto wseq atTop (𝓝 w))
    (hS : ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      ((t n) ^ (k - 1) * τ n) • wseq n ∈ S) :
    0 ≤ fderiv ℝ f x w + L * polynomialTaylorCoeff f x h k := by
  have hk1 : 1 ≤ k := by omega
  let Δ : ℕ → E := fun n ↦ ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j
  let a : ℕ → ℝ := fun n ↦ (t n) ^ (k - 1) * τ n
  let r : ℕ → E := fun n ↦ a n • wseq n
  have ha_pos : ∀ n, 0 < a n := fun n ↦ mul_pos (pow_pos (htpos n) (k - 1)) (hτpos n)
  have ha_0 : Tendsto a atTop (𝓝 0) := by
    simpa [a, zero_pow (by omega : k - 1 ≠ 0)] using (ht0.pow (k - 1)).mul hτ0
  have hΔ_bound : ∃ C : ℝ, ∀ᶠ n in atTop, ‖Δ n‖ ≤ C * |t n| := by
    refine ⟨∑ j : Fin (k - 1), ‖h j‖, ?_⟩
    filter_upwards [ht0.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    calc
      ‖Δ n‖ ≤ ∑ j : Fin (k - 1), ‖(t n) ^ (j.val + 1) • h j‖ := norm_sum_le _ _
      _ = ∑ j : Fin (k - 1), |t n| ^ (j.val + 1) * ‖h j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
      _ ≤ ∑ j : Fin (k - 1), |t n| * ‖h j‖ := Finset.sum_le_sum fun j _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (h j))
          rw [pow_succ']
          exact mul_le_of_le_one_right (abs_nonneg (t n))
            (pow_le_one₀ (abs_nonneg (t n)) hn.le)
      _ = (∑ j : Fin (k - 1), ‖h j‖) * |t n| := by rw [← Finset.mul_sum, mul_comm]
  rcases hΔ_bound with ⟨CΔ, hΔ_ev⟩
  have hΔ_bigO : Δ =O[atTop] t := by
    rw [isBigO_iff]
    exact ⟨CΔ, by simpa only [Real.norm_eq_abs] using hΔ_ev⟩
  have hΔ_0 : Tendsto Δ atTop (𝓝 0) := hΔ_bigO.trans_tendsto ht0
  have hr_bound : ∀ᶠ n in atTop, ‖r n‖ ≤ (‖w‖ + 1) * |a n| := by
    filter_upwards [hw.norm.eventually (Iio_mem_nhds (lt_add_one ‖w‖))] with n hn
    calc
      ‖r n‖ = |a n| * ‖wseq n‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |a n| * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hn.le (abs_nonneg (a n))
      _ = (‖w‖ + 1) * |a n| := mul_comm _ _
  have hr_bigO : r =O[atTop] a := by
    rw [isBigO_iff]
    exact ⟨‖w‖ + 1, by simpa only [Real.norm_eq_abs] using hr_bound⟩
  have hr_0 : Tendsto r atTop (𝓝 0) := hr_bigO.trans_tendsto ha_0
  have ha_t_0 : Tendsto (fun n ↦ (t n) ^ (k - 2) * τ n) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (Nat.zero_le (k - 2)) with hk2 | hk2
    · simpa [← hk2] using hτ0
    · simpa [zero_pow hk2.ne'] using (ht0.pow (k - 2)).mul hτ0
  have ha_bigO_t : a =O[atTop] t := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [ha_t_0.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    have ha_eq : a n = ((t n) ^ (k - 2) * τ n) * t n := by
      dsimp only [a]
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
      ring
    rw [ha_eq, Real.norm_eq_abs, abs_mul, one_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg (t n)) hn.le
  have hr_bigO_t : r =O[atTop] t := hr_bigO.trans ha_bigO_t
  have hΔr_bigO_t : (fun n ↦ Δ n + r n) =O[atTop] t := hΔ_bigO.add hr_bigO_t
  have hpow_bigO : ∀ (u : ℕ → E), u =O[atTop] t →
      (fun n ↦ ‖u n‖ ^ k) =O[atTop] (fun n ↦ (t n) ^ k) := fun u hu ↦ by
    rw [isBigO_iff] at hu ⊢
    rcases hu with ⟨C, hC⟩
    refine ⟨C ^ k, ?_⟩
    filter_upwards [hC] with n hn
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn k
  have htk_bigO_a : (fun n ↦ (t n) ^ k) =O[atTop] a := by
    rw [isBigO_iff]
    refine ⟨|L| + 1, ?_⟩
    filter_upwards [hrat.norm.eventually (Iio_mem_nhds (lt_add_one ‖L‖))] with n hn
    have hpow : (t n) ^ k = (t n / τ n) * a n := by
      dsimp only [a]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [(hτpos n).ne']
    rw [hpow, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at hn
    exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg (a n))
  have hΔr_pow_a : (fun n ↦ ‖Δ n + r n‖ ^ k) =O[atTop] a :=
    (hpow_bigO (fun n ↦ Δ n + r n) hΔr_bigO_t).trans htk_bigO_a
  have hΔ_pow_a : (fun n ↦ ‖Δ n‖ ^ k) =O[atTop] a :=
    (hpow_bigO Δ hΔ_bigO).trans htk_bigO_a
  have hxΔ : Tendsto (fun n ↦ x + Δ n) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add hΔ_0
  have hxΔr : Tendsto (fun n ↦ x + Δ n + r n) atTop (𝓝 x) := by
    simpa only [add_zero] using hxΔ.add hr_0
  let e₁ : ℕ → ℝ := fun n ↦ f (x + Δ n + r n) - peanoTaylorPoly f k x (x + Δ n + r n)
  let e₂ : ℕ → ℝ := fun n ↦
    peanoTaylorPoly f k x (x + Δ n + r n) - peanoTaylorPoly f k x (x + Δ n) -
      a n * fderiv ℝ f x (wseq n)
  let e₃ : ℕ → ℝ := fun n ↦ peanoTaylorPoly f k x (x + Δ n) - f (x + Δ n)
  let e₄ : ℕ → ℝ := fun n ↦
    f (x + Δ n) - f x - ∑ s ∈ Finset.Icc 1 k, (t n) ^ s • polynomialTaylorCoeff f x h s
  have he₁ : e₁ =o[atTop] a := by
    have hcomp := (hf.taylor_isLittleO hk1).comp_tendsto hxΔr
    have hcongr : ((fun y ↦ ‖y - x‖ ^ k) ∘ fun n ↦ x + Δ n + r n) =
        fun n ↦ ‖Δ n + r n‖ ^ k := by
      ext n
      simp only [Function.comp_def, add_assoc, add_sub_cancel_left]
    rw [hcongr] at hcomp
    exact hcomp.trans_isBigO hΔr_pow_a
  have he₃ : e₃ =o[atTop] a := by
    have hcomp := ((hf.taylor_isLittleO hk1).comp_tendsto hxΔ).neg_left
    have hcongr : ((fun y ↦ ‖y - x‖ ^ k) ∘ fun n ↦ x + Δ n) = fun n ↦ ‖Δ n‖ ^ k := by
      ext n
      simp only [Function.comp_def, add_sub_cancel_left]
    rw [hcongr] at hcomp
    have heq : (fun n ↦ -((fun y ↦ f y - peanoTaylorPoly f k x y) ∘ fun n ↦ x + Δ n) n) = e₃ := by
      ext n
      simp only [Function.comp_def, e₃]
      ring
    rw [heq] at hcomp
    exact hcomp.trans_isBigO hΔ_pow_a
  have he₄ : e₄ =o[atTop] a := by
    have hcomp := (hf.taylorSum_polynomial_curve hk1 (k - 1) h).comp_tendsto ht0
    exact hcomp.trans_isBigO htk_bigO_a
  have he₂ : e₂ =o[atTop] a := by
    have hIcc_split : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_notMem : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
    have he₂_eq : ∀ n, e₂ n = ∑ m ∈ Finset.Icc 2 k, (m.factorial : ℝ)⁻¹ *
        (iteratedFDeriv ℝ m f x (fun _ ↦ Δ n + r n) -
          iteratedFDeriv ℝ m f x (fun _ ↦ Δ n)) := fun n ↦ by
      dsimp only [e₂]
      rw [peanoTaylorPoly_eq_add_sum_Icc, peanoTaylorPoly_eq_add_sum_Icc,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, hIcc_split,
        Finset.sum_insert h1_notMem]
      have h1_term : (Nat.factorial 1 : ℝ)⁻¹ •
            iteratedFDeriv ℝ 1 f x (fun _ : Fin 1 ↦ (x + Δ n + r n) - x) -
          (Nat.factorial 1 : ℝ)⁻¹ •
            iteratedFDeriv ℝ 1 f x (fun _ : Fin 1 ↦ (x + Δ n) - x) =
          a n * fderiv ℝ f x (wseq n) := by
        rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_smul, add_assoc,
          add_sub_cancel_left, add_sub_cancel_left, iteratedFDeriv_one_apply,
          iteratedFDeriv_one_apply, map_add, add_sub_cancel_left, map_smul, smul_eq_mul]
      rw [h1_term, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [add_assoc, add_sub_cancel_left, add_sub_cancel_left, ← smul_sub, smul_eq_mul]
    have hterm_o : ∀ m ∈ Finset.Icc 2 k, (fun n ↦ (m.factorial : ℝ)⁻¹ *
        (iteratedFDeriv ℝ m f x (fun _ ↦ Δ n + r n) -
          iteratedFDeriv ℝ m f x (fun _ ↦ Δ n))) =o[atTop] a := fun m hm ↦ by
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hzero : Tendsto (fun n ↦
          (m.factorial : ℝ)⁻¹ * ((m : ℝ) * ‖iteratedFDeriv ℝ m f x‖) *
            (‖Δ n‖ + ‖r n‖) ^ (m - 1))
          atTop (𝓝 0) := by
        have hpow_0 : Tendsto (fun n ↦ (‖Δ n‖ + ‖r n‖) ^ (m - 1)) atTop (𝓝 (0 : ℝ)) := by
          have hsum0 : Tendsto (fun n ↦ ‖Δ n‖ + ‖r n‖) atTop (𝓝 (0 : ℝ)) := by
            simpa only [norm_zero, add_zero] using hΔ_0.norm.add hr_0.norm
          simpa [zero_pow (by omega : m - 1 ≠ 0)] using hsum0.pow (m - 1)
        simpa only [mul_zero] using
          hpow_0.const_mul ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * ‖iteratedFDeriv ℝ m f x‖))
      have ho1 : (fun n ↦
          (m.factorial : ℝ)⁻¹ * ((m : ℝ) * ‖iteratedFDeriv ℝ m f x‖) *
            (‖Δ n‖ + ‖r n‖) ^ (m - 1))
          =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
        (isLittleO_one_iff ℝ).mpr hzero
      have hprod_o := hr_bigO.norm_left.mul_isLittleO ho1
      simp only [mul_one] at hprod_o
      refine IsBigO.trans_isLittleO ?_ hprod_o
      rw [isBigO_iff]
      refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      have hbd := multilinear_apply_const_add_sub_le (iteratedFDeriv ℝ m f x) (Δ n) (r n)
      have hnonneg : 0 ≤ ‖r n‖ * ((m.factorial : ℝ)⁻¹ *
          ((m : ℝ) * ‖iteratedFDeriv ℝ m f x‖) * (‖Δ n‖ + ‖r n‖) ^ (m - 1)) := by
        positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
        Real.norm_of_nonneg hnonneg, one_mul]
      calc
        (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m f x (fun _ ↦ Δ n + r n) -
            iteratedFDeriv ℝ m f x (fun _ ↦ Δ n)‖
          ≤ (m.factorial : ℝ)⁻¹ * ((m : ℝ) * ‖iteratedFDeriv ℝ m f x‖ * ‖r n‖ *
              (‖Δ n‖ + ‖r n‖) ^ (m - 1)) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ‖r n‖ * ((m.factorial : ℝ)⁻¹ *
              ((m : ℝ) * ‖iteratedFDeriv ℝ m f x‖) * (‖Δ n‖ + ‖r n‖) ^ (m - 1)) := by ring
    have he₂_fun : e₂ = fun n ↦ ∑ m ∈ Finset.Icc 2 k, (m.factorial : ℝ)⁻¹ *
        (iteratedFDeriv ℝ m f x (fun _ ↦ Δ n + r n) -
          iteratedFDeriv ℝ m f x (fun _ ↦ Δ n)) := funext he₂_eq
    rw [he₂_fun]
    suffices hsum_o : ∀ S : Finset ℕ, (∀ m ∈ S, m ∈ Finset.Icc 2 k) →
        (fun n ↦ ∑ m ∈ S, (m.factorial : ℝ)⁻¹ *
          (iteratedFDeriv ℝ m f x (fun _ ↦ Δ n + r n) -
            iteratedFDeriv ℝ m f x (fun _ ↦ Δ n))) =o[atTop] a from
      hsum_o (Finset.Icc 2 k) fun _ hm ↦ hm
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert m S hm_notMem ih =>
      simp_rw [Finset.sum_insert hm_notMem]
      exact (hterm_o m (hS m (Finset.mem_insert_self m S))).add
        (ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
  have herr : (fun n ↦ e₁ n + e₂ n + e₃ n + e₄ n) =o[atTop] a :=
    ((he₁.add he₂).add he₃).add he₄
  have hpoly_sum : ∀ n, ∑ s ∈ Finset.Icc 1 k, (t n) ^ s • polynomialTaylorCoeff f x h s =
      (t n / τ n) * a n * polynomialTaylorCoeff f x h k := fun n ↦ by
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_notMem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    have hzero_sum :
        ∑ s ∈ Finset.Icc 1 (k - 1), (t n) ^ s • polynomialTaylorCoeff f x h s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [hvanish s hs, smul_zero]
    rw [hsplit, Finset.sum_insert hk_notMem, hzero_sum, add_zero, smul_eq_mul]
    have hpow : (t n) ^ k = (t n / τ n) * a n := by
      dsimp only [a]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [(hτpos n).ne']
    rw [hpow]
  have hdecomp : ∀ n, f (x + Δ n + r n) - f x =
      (e₁ n + e₂ n + e₃ n + e₄ n) + (t n / τ n) * a n * polynomialTaylorCoeff f x h k +
        a n * fderiv ℝ f x (wseq n) := fun n ↦ by
    dsimp only [e₁, e₂, e₃, e₄]
    rw [← hpoly_sum n]
    ring
  have hev_nonneg : ∀ᶠ n in atTop, 0 ≤ f (x + Δ n + r n) - f x := by
    have htend : Tendsto (fun n ↦ x + Δ n + r n) atTop (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hxΔr, Eventually.of_forall hS⟩
    exact (htend.eventually hmin).mono fun n hn ↦ sub_nonneg.mpr hn
  have hquot_nonneg : ∀ᶠ n in atTop,
      0 ≤ (e₁ n + e₂ n + e₃ n + e₄ n) / a n + (t n / τ n) * polynomialTaylorCoeff f x h k +
        fderiv ℝ f x (wseq n) := by
    refine hev_nonneg.mono fun n hn ↦ ?_
    rw [hdecomp n] at hn
    have hdiv := div_nonneg hn (ha_pos n).le
    have hne : a n ≠ 0 := (ha_pos n).ne'
    have heq : ((e₁ n + e₂ n + e₃ n + e₄ n) +
        (t n / τ n) * a n * polynomialTaylorCoeff f x h k + a n * fderiv ℝ f x (wseq n)) / a n =
        (e₁ n + e₂ n + e₃ n + e₄ n) / a n + (t n / τ n) * polynomialTaylorCoeff f x h k +
          fderiv ℝ f x (wseq n) := by
      field_simp [hne]
    rwa [heq] at hdiv
  have hlim : Tendsto
      (fun n ↦ (e₁ n + e₂ n + e₃ n + e₄ n) / a n + (t n / τ n) * polynomialTaylorCoeff f x h k +
        fderiv ℝ f x (wseq n))
      atTop (𝓝 (0 + L * polynomialTaylorCoeff f x h k + fderiv ℝ f x w)) := by
    refine (herr.tendsto_div_nhds_zero.add (hrat.mul_const _)).add ?_
    exact (fderiv ℝ f x).continuous.tendsto w |>.comp hw
  have hle := ge_of_tendsto hlim hquot_nonneg
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arbitrary-order (`2 ≤ k`) necessary optimality along `properTangentSet`: if
`IteratedDifferentiableAt k f x`, `IsLocalMinOn f S x`, and all lower-order polynomial curve
Taylor coefficients `1 ≤ s ≤ k - 1` vanish, then
`0 ≤ fderiv ℝ f x w + polynomialTaylorCoeff f x h k` for every `w ∈ properTangentSet k S x h`. -/
theorem fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn {k : ℕ} (hk : 2 ≤ k)
    {f : E → ℝ} {S : Set E} {x : E} (hf : IteratedDifferentiableAt k f x)
    (hmin : IsLocalMinOn f S x) {h : Fin (k - 1) → E}
    (hvanish : ∀ s ∈ Finset.Icc 1 (k - 1), polynomialTaylorCoeff f x h s = 0)
    {w : E} (hw : w ∈ properTangentSet k S x h) :
    0 ≤ fderiv ℝ f x w + polynomialTaylorCoeff f x h k := by
  rcases mem_properTangentSet_iff.mp hw with ⟨-, t, wseq, htpos, ht0, hwlim, hS⟩
  have hrat : Tendsto (fun n ↦ t n / t n) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (htpos n).ne').symm
  have hS' : ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      ((t n) ^ (k - 1) * t n) • wseq n ∈ S := fun n ↦ by
    have hpow : (t n) ^ (k - 1) * t n = (t n) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    simpa only [hpow] using hS n
  have hres := localMinOn_polyCurve_seq_limit hk hf hmin hvanish htpos ht0 htpos ht0 hrat hwlim hS'
  simpa only [one_mul] using hres

/-- Arbitrary-order (`2 ≤ k`) asymptotic necessary optimality along `extendedTangentSlice k ⊤`:
if `IteratedDifferentiableAt k f x`, `IsLocalMinOn f S x`, and all lower-order polynomial curve
Taylor coefficients `1 ≤ s ≤ k - 1` vanish, then `0 ≤ fderiv ℝ f x w` for every
`w ∈ extendedTangentSlice k ⊤ S x h`. -/
theorem fderiv_nonneg_of_mem_extendedTangentSlice_top_of_isLocalMinOn {k : ℕ} (hk : 2 ≤ k)
    {f : E → ℝ} {S : Set E} {x : E} (hf : IteratedDifferentiableAt k f x)
    (hmin : IsLocalMinOn f S x) {h : Fin (k - 1) → E}
    (hvanish : ∀ s ∈ Finset.Icc 1 (k - 1), polynomialTaylorCoeff f x h s = 0)
    {w : E} (hw : w ∈ extendedTangentSlice k ⊤ S x h) :
    0 ≤ fderiv ℝ f x w := by
  rcases mem_extendedTangentSlice_top_iff.mp hw with
    ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwlim, hS⟩
  have hinv : Tendsto (fun n ↦ t n / τ n) atTop (𝓝 (0 : ℝ)) := by
    have heq : (fun n ↦ t n / τ n) = fun n ↦ (τ n / t n)⁻¹ := by
      ext n
      rw [inv_div]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp hrat
  have hres := localMinOn_polyCurve_seq_limit hk hf hmin hvanish htpos ht0 hτpos hτ0 hinv hwlim hS
  simpa only [zero_mul, add_zero] using hres

/-- Arbitrary-order (`2 ≤ k`) finite-slice necessary optimality along
`extendedTangentSlice k (ENNReal.ofReal α)` (`0 < α`): under the vanishing hypotheses,
`0 ≤ α * fderiv ℝ f x w + polynomialTaylorCoeff f x h k`. -/
theorem mul_fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn
    {k : ℕ} (hk : 2 ≤ k) {f : E → ℝ} {S : Set E} {x : E} (hf : IteratedDifferentiableAt k f x)
    (hmin : IsLocalMinOn f S x) {h : Fin (k - 1) → E}
    (hvanish : ∀ s ∈ Finset.Icc 1 (k - 1), polynomialTaylorCoeff f x h s = 0)
    {α : ℝ} (hα : 0 < α) {w : E} (hw : w ∈ extendedTangentSlice k (ENNReal.ofReal α) S x h) :
    0 ≤ α * fderiv ℝ f x w + polynomialTaylorCoeff f x h k := by
  rw [extendedTangentSlice_ofReal_eq_inv_smul hα, Set.mem_inv_smul_set_iff₀ hα.ne'] at hw
  have hres := fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn hk hf hmin hvanish hw
  rwa [(fderiv ℝ f x).map_smul α w, smul_eq_mul] at hres

/-- Arbitrary-order (`2 ≤ k`) zero-slice necessary optimality: whenever
`(extendedTangentSlice k 0 S x h).Nonempty` and lower-order polynomial curve Taylor coefficients
vanish, `0 ≤ polynomialTaylorCoeff f x h k`. -/
theorem polynomialTaylorCoeff_nonneg_of_nonempty_extendedTangentSlice_zero_of_isLocalMinOn
    {k : ℕ} (hk : 2 ≤ k) {f : E → ℝ} {S : Set E} {x : E} (hf : IteratedDifferentiableAt k f x)
    (hmin : IsLocalMinOn f S x) {h : Fin (k - 1) → E}
    (hvanish : ∀ s ∈ Finset.Icc 1 (k - 1), polynomialTaylorCoeff f x h s = 0)
    (hne : (extendedTangentSlice k 0 S x h).Nonempty) :
    0 ≤ polynomialTaylorCoeff f x h k := by
  have h0 : (0 : E) ∈ properTangentSet k S x h :=
    zero_mem_properTangentSet_of_nonempty_extendedTangentSlice_zero hne
  have hres := fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn hk hf hmin hvanish h0
  simpa only [map_zero, zero_add] using hres

end HighOrder

/-! ### Low-order specializations (`k = 2` and `k = 3`) -/

section LowOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma vanish_two_of_fderiv_eq_zero {f : E → ℝ} {x h : E} (hh : fderiv ℝ f x h = 0) :
    ∀ s ∈ Finset.Icc 1 (2 - 1), polynomialTaylorCoeff f x ![h] s = 0 := by
  intro s hs
  have hs1 : s = 1 := by
    simp only [Finset.mem_Icc] at hs
    omega
  subst hs1
  simpa [polynomialTaylorCoeff_one_one] using hh

private lemma vanish_three_of_fderiv_eq_zero {f : E → ℝ} {x h₁ h₂ : E}
    (hh₁ : fderiv ℝ f x h₁ = 0)
    (hh₂ : fderiv ℝ f x h₂ + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x h₁ h₁ = 0) :
    ∀ s ∈ Finset.Icc 1 (3 - 1), polynomialTaylorCoeff f x ![h₁, h₂] s = 0 := by
  intro s hs
  simp only [Finset.mem_Icc] at hs
  rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
  · simpa [polynomialTaylorCoeff_two_one] using hh₁
  · rw [polynomialTaylorCoeff_two_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    linarith

/-- Second-order necessary optimality along `properTangentSet 2 S x ![h]`: if `f` is twice
pointwise Fréchet differentiable at a local minimizer `x`, `fderiv ℝ f x h = 0`, and
`w ∈ properTangentSet 2 S x ![h]`, then
`0 ≤ fderiv ℝ f x w + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x h h`. -/
theorem fderiv_add_half_fderiv2_nonneg_of_isLocalMinOn {f : E → ℝ} {S : Set E} {x : E}
    (hf : IteratedDifferentiableAt 2 f x) (hmin : IsLocalMinOn f S x) {h : E}
    (hh : fderiv ℝ f x h = 0) {w : E} (hw : w ∈ properTangentSet 2 S x ![h]) :
    0 ≤ fderiv ℝ f x w + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x h h := by
  have hres := fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn (by omega) hf hmin
    (vanish_two_of_fderiv_eq_zero hh) hw
  rwa [polynomialTaylorCoeff_one_two, Matrix.cons_val_zero, smul_eq_mul] at hres

/-- Second-order asymptotic necessary optimality along `extendedTangentSlice 2 ⊤ S x ![h]`. -/
theorem fderiv_nonneg_of_mem_extendedTangentSlice_two_top_of_isLocalMinOn {f : E → ℝ}
    {S : Set E} {x : E} (hf : IteratedDifferentiableAt 2 f x) (hmin : IsLocalMinOn f S x)
    {h : E} (hh : fderiv ℝ f x h = 0) {w : E}
    (hw : w ∈ extendedTangentSlice 2 ⊤ S x ![h]) :
    0 ≤ fderiv ℝ f x w :=
  fderiv_nonneg_of_mem_extendedTangentSlice_top_of_isLocalMinOn (by omega) hf hmin
    (vanish_two_of_fderiv_eq_zero hh) hw

/-- Third-order necessary optimality along `properTangentSet 3 S x ![h₁, h₂]`: under vanishing
first- and second-order directional coefficients,
`0 ≤ fderiv ℝ f x w + fderiv ℝ (fderiv ℝ f) x h₁ h₂ +`
`(6 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h₁ h₁ h₁`. -/
theorem fderiv_add_fderiv2_add_sixth_fderiv3_nonneg_of_isLocalMinOn {f : E → ℝ} {S : Set E}
    {x : E} (hf : IteratedDifferentiableAt 3 f x) (hmin : IsLocalMinOn f S x) {h₁ h₂ : E}
    (hh₁ : fderiv ℝ f x h₁ = 0)
    (hh₂ : fderiv ℝ f x h₂ + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x h₁ h₁ = 0)
    {w : E} (hw : w ∈ properTangentSet 3 S x ![h₁, h₂]) :
    0 ≤ fderiv ℝ f x w + fderiv ℝ (fderiv ℝ f) x h₁ h₂ +
      (6 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h₁ h₁ h₁ := by
  have hres := fderiv_add_polynomialTaylorCoeff_nonneg_of_isLocalMinOn (by omega) hf hmin
    (vanish_three_of_fderiv_eq_zero hh₁ hh₂) hw
  rw [polynomialTaylorCoeff_two_three] at hres
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hres
  linarith

/-- Third-order asymptotic necessary optimality along `extendedTangentSlice 3 ⊤ S x ![h₁, h₂]`.
-/
theorem fderiv_nonneg_of_mem_extendedTangentSlice_three_top_of_isLocalMinOn {f : E → ℝ}
    {S : Set E} {x : E} (hf : IteratedDifferentiableAt 3 f x) (hmin : IsLocalMinOn f S x)
    {h₁ h₂ : E} (hh₁ : fderiv ℝ f x h₁ = 0)
    (hh₂ : fderiv ℝ f x h₂ + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ f) x h₁ h₁ = 0)
    {w : E} (hw : w ∈ extendedTangentSlice 3 ⊤ S x ![h₁, h₂]) :
    0 ≤ fderiv ℝ f x w :=
  fderiv_nonneg_of_mem_extendedTangentSlice_top_of_isLocalMinOn (by omega) hf hmin
    (vanish_three_of_fderiv_eq_zero hh₁ hh₂) hw

end LowOrder

/-! ### Concrete Euclidean non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness on `cuspSet`: for `f p = -p 0 + (p 1) ^ 3` at `0 ∈ cuspSet`,
`fderiv ℝ f 0 = -(EuclideanSpace.proj 0)` vanishes on `e₁ = (0, 1)` (so `0 ≤ fderiv ℝ f 0 e₁`),
and `properTangentSet 2 cuspSet 0 ![e₁] = ∅`, yet
`e₀ = (1, 0) ∈ extendedTangentSlice 2 ⊤ cuspSet 0 ![e₁]` with `fderiv ℝ f 0 e₀ < 0`, which rules
out `IsLocalMinOn f cuspSet 0`. -/
private theorem not_isLocalMinOn_cuspSet_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -p 0 + (p 1) ^ 3
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ cuspSet ∧
      fderiv ℝ f 0 = -(EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      0 ≤ fderiv ℝ f 0 e₁ ∧
      fderiv ℝ f 0 e₀ < 0 ∧
      e₀ ∈ extendedTangentSlice 2 ⊤ cuspSet 0 ![e₁] ∧
      properTangentSet 2 cuspSet 0 ![e₁] = ∅ ∧
      ¬ IsLocalMinOn f cuspSet 0 := by
  intro f e₀ e₁
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cuspSet := by
    rw [mem_cuspSet_iff]
    norm_num
  have hcd : ContDiff ℝ ⊤ f := by
    change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) p) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) p) ^ 3)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 3)
  have hf2 : IteratedDifferentiableAt 2 f 0 :=
    (hcd.contDiffAt (x := 0)).iteratedDifferentiableAt (by simp)
  have hfderiv : fderiv ℝ f 0 =
      -(EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) := by
    let π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (0 : Fin 2)
    let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (1 : Fin 2)
    have hd0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ -p 0) (-π₀) 0 := by
      change HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ -π₀ p) (-π₀) 0
      exact π₀.hasFDerivAt.neg
    have hd1 :
        HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1) ^ 3) (0 : StrongDual ℝ _) 0 := by
      have hp := (π₁.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 3
      simpa [π₁] using hp
    have hd := hd0.fun_add hd1
    simpa only [add_zero] using hd.fderiv
  have he1_nonneg : 0 ≤ fderiv ℝ f 0 e₁ := by
    rw [hfderiv]
    simp [e₁]
  have he0_neg : fderiv ℝ f 0 e₀ < 0 := by
    rw [hfderiv]
    simp [e₀]
  have he0_slice : e₀ ∈ extendedTangentSlice 2 ⊤ cuspSet 0 ![e₁] :=
    euclideanSingle_zero_mem_extendedTangentSlice_two_top_cuspSet
  have hempty : properTangentSet 2 cuspSet 0 ![e₁] = ∅ :=
    properTangentSet_two_cuspSet_empty
  refine ⟨h0_mem, hfderiv, he1_nonneg, he0_neg, he0_slice, hempty, fun hmin ↦ ?_⟩
  have he1_eq0 : fderiv ℝ f 0 e₁ = 0 := by
    rw [hfderiv]
    simp [e₁]
  have hopt := fderiv_nonneg_of_mem_extendedTangentSlice_two_top_of_isLocalMinOn hf2 hmin he1_eq0
    he0_slice
  linarith

/-- Tight positive `k = 2` non-vacuity witness on `unitParabolaSet`: for
`g p = 2 * p 1 - (p 0) ^ 2` at `0 ∈ unitParabolaSet`, `IsLocalMinOn g unitParabolaSet 0`,
`IteratedDifferentiableAt 2 g 0`, `fderiv ℝ g 0 e₀ = 0`,
`e₁ ∈ properTangentSet 2 unitParabolaSet 0 ![e₀]`, and the second-order necessary quantity equals
`1` (`0 ≤ 1`). -/
private theorem isLocalMinOn_unitParabolaSet_witness :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ 2 * p 1 - (p 0) ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitParabolaSet ∧
      IsLocalMinOn g unitParabolaSet 0 ∧
      IteratedDifferentiableAt 2 g 0 ∧
      fderiv ℝ g 0 e₀ = 0 ∧
      e₁ ∈ properTangentSet 2 unitParabolaSet 0 ![e₀] ∧
      fderiv ℝ g 0 e₁ + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) 0 e₀ e₀ = 1 := by
  intro g e₀ e₁
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitParabolaSet := by
    rw [mem_unitParabolaSet_iff]
    norm_num
  have hmin : IsLocalMinOn g unitParabolaSet 0 := by
    refine IsMinOn.isLocalMinOn fun p hp ↦ ?_
    rw [mem_unitParabolaSet_iff] at hp
    change 2 * (0 : EuclideanSpace ℝ (Fin 2)) 1 - ((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≤
      2 * p 1 - (p 0) ^ 2
    rw [hp]
    simp only [PiLp.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    nlinarith [sq_nonneg (p 0)]
  have hcd : ContDiff ℝ ⊤ g := by
    change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) p) -
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) p) ^ 2)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.const_smul (2 : ℝ)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)
  have hg2 : IteratedDifferentiableAt 2 g 0 :=
    (hcd.contDiffAt (x := 0)).iteratedDifferentiableAt (by simp)
  let π₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (1 : Fin 2)
  have hfderiv_all : fderiv ℝ g = fun p ↦ (2 : ℝ) • π₁ - (2 * p 0) • π₀ := by
    funext p
    have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * q 1) ((2 : ℝ) • π₁) p := by
      have h := (π₁.hasFDerivAt (x := p)).const_mul (2 : ℝ)
      simpa only [π₁, EuclideanSpace.coe_proj, smul_eq_mul] using h
    have hd0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0) ^ 2) ((2 * p 0) • π₀) p := by
      have hp := (π₀.hasFDerivAt (x := p)).pow 2
      simpa [π₀, mul_comm, mul_assoc] using hp
    exact (hd1.sub hd0).fderiv
  have hg0_e0 : fderiv ℝ g 0 e₀ = 0 := by
    rw [hfderiv_all]
    simp [π₀, π₁, e₀]
  have hg0_e1 : fderiv ℝ g 0 e₁ = 2 := by
    rw [hfderiv_all]
    simp [π₀, π₁, e₁]
  have hg2_0 : fderiv ℝ (fderiv ℝ g) 0 e₀ e₀ = -2 := by
    have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • π₁ - (2 * p 0) • π₀)
        (-((2 : ℝ) • π₀.smulRight π₀)) 0 := by
      have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • π₁)
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 :=
        hasFDerivAt_const (𝕜 := ℝ) ((2 : ℝ) • π₁) 0
      have hl : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ (2 * p 0) • π₀)
          ((2 : ℝ) • π₀.smulRight π₀) 0 := by
        have hlin : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ 2 * p 0) ((2 : ℝ) • π₀) 0 :=
          (π₀.hasFDerivAt (x := 0)).const_mul 2
        convert hlin.smul_const π₀ using 1
        ext u v
        simp [π₀, ContinuousLinearMap.smulRight_apply]
        ring
      simpa using hc.fun_sub hl
    rw [hfderiv_all, hd.fderiv]
    simp [π₀, e₀]
  have he1_mem : e₁ ∈ properTangentSet 2 unitParabolaSet 0 ![e₀] :=
    euclideanSingle_one_mem_properTangentSet_two_unitParabolaSet
  refine ⟨h0_mem, hmin, hg2, hg0_e0, he1_mem, ?_⟩
  rw [hg0_e1, hg2_0]
  norm_num

end Witnesses

end PaperLib.VariationalAnalysis
