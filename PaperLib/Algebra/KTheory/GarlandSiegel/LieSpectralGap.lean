/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinitesimal Kazhdan Spectral Gap for Special Linear Groups

This module builds on `SmoothLieAction` and `KazhdanFactorGap` (under standard Lean axioms)
to establish the one-parameter exponential displacement bound via the fundamental theorem of
calculus and convert the five-element Kazhdan bound into an explicit infinitesimal spectral gap
on the Cartan orthonormal basis of `𝔰𝔩(N, 𝕜)` for `3 ≤ N` (`𝕜 = ℝ` or `ℂ`).

## Main declarations

- `lieDeriv_norm_disp`: FTC displacement bound `‖ρ(slExp Y) v - v‖ ≤ ‖dρ(Y) v‖`.
- `lie_gap_bound`: explicit infinitesimal Kazhdan spectral gap
  `‖v‖² ≤ 3600 * (2 * (3 * log 4)² + 1) * (∑_a ‖dρ(X_a) v‖² + ∑_r ‖dρ(A_r) v‖²)` (`3 ≤ N`).
- `ground_lie_gap`: concrete ground witness at `N = 3`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot
open PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction

namespace PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap

/-- Fundamental theorem of calculus displacement bound `‖ρ(slExp Y) v - v‖ ≤ ‖dρ(Y) v‖`
(`\label{lem:gs-lsg-disp}`). -/
theorem lieDeriv_norm_disp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) {v w : W}
    (h : HasLieDeriv ρ Y hY v w) :
    ‖ρ (slExp Y hY) v - v‖ ≤ ‖w‖ := by
  let f : ℝ → W := fun t ↦
    ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v
  let f' : ℝ → W := fun t ↦
    ρ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) w
  have hf_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t _ ↦ by
    let eT := slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])
    have hcomp : HasDerivAt (fun u : ℝ ↦
        ρ eT (ρ (slExp (u • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) v))
        (ρ eT w) (t - t) := by
      simpa only [Function.comp_def, sub_self] using (ρ eT).hasFDerivAt.comp_hasDerivAt 0 h
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).sub_const t
    have hcomp2 := HasDerivAt.scomp (h := fun s : ℝ ↦ s - t) t hcomp hsub
    rw [one_smul] at hcomp2
    refine hcomp2.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    symm
    dsimp only [Function.comp_def, f, eT]
    rw [← rep_mul_apply, ← slExp_add (hY := hY)]
    congr 2
    ext i j
    rw [slExp_val, slExp_val, add_sub_cancel]
  have hf'_int : IntervalIntegrable f' volume (0 : ℝ) 1 :=
    ((hsc.continuous_apply w).comp (cont_slExp Y hY)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf'_int
  have hf1 : f 1 = ρ (slExp Y hY) v := by
    dsimp only [f]
    congr 2
    ext i j
    rw [slExp_val, slExp_val, one_smul]
  have hf0 : f 0 = v := by
    dsimp only [f]
    have h0 : slExp ((0 : ℝ) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) = 1 := by
      ext i j
      rw [slExp_val, zero_smul, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]
    rw [h0, rep_one_apply]
  rw [hf1, hf0] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := f') (a := (0 : ℝ)) (b := 1)
    (C := ‖w‖) fun t _ ↦ (hunit.norm_map _ w).le
  simpa using hle

private theorem exp_single_of_ne {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {a b : Fin N} (hab : a ≠ b) (c : 𝕜) :
    NormedSpace.exp (Matrix.single a b c) = 1 + Matrix.single a b c := by
  have hsq : Matrix.single a b c * Matrix.single a b c = 0 :=
    Matrix.single_mul_single_of_ne c a b a hab.symm c
  have hpow : ∀ n : ℕ, 2 ≤ n → (Matrix.single a b c) ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, pow_two, hsq, Matrix.mul_zero]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have htsum : ∑' n : ℕ, ((n.factorial : ℚ)⁻¹ • (Matrix.single a b c) ^ n) =
      ∑ n ∈ Finset.range 2, ((n.factorial : ℚ)⁻¹ • (Matrix.single a b c) ^ n) :=
    tsum_eq_sum fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [hpow n hn, smul_zero]
  rw [htsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- **Infinitesimal Kazhdan spectral gap for `SL(N, 𝕜)` (`3 ≤ N`)**: every `C^1` vector `v` in an
invariant-free unitary jointly continuous Hilbert representation satisfies
`‖v‖² ≤ 3600 * (2 * (3 * log 4)² + 1) * (∑_a ‖dρ(X_a) v‖² + ∑_r ‖dρ(A_r) v‖²)`
(`\label{thm:gs-lsg-gap}`). -/
theorem lie_gap_bound {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hinv : ρ.invariants = ⊥)
    {v : W} (hv : IsDiffVec ρ v) :
    ‖v‖ ^ 2 ≤
      (3600 * (2 * (3 * Real.log 4) ^ 2 + 1)) *
        ((∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
            ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v‖ ^ 2) +
         (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
            ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v‖ ^ 2)) := by
  let E : ℝ :=
    (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ‖lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v‖ ^ 2) +
    (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v‖ ^ 2)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hgen_le : ∀ (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0),
      ‖lieDeriv ρ Y hY v‖ ^ 2 ≤ RCLike.re (Yᴴ * Y).trace * E := by
    intro Y hY
    obtain ⟨L, hL⟩ := hv
    rw [(hL Y hY).eq_lieDeriv]
    have hexp : L Y =
        (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re (Y * (symBasis 𝕜 N a).val).trace •
            lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          (-RCLike.re (Y * (skewBasis 𝕜 N r).val).trace) •
            lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v) := by
      conv_lhs => rw [cartan_decomp Y hY]
      rw [map_add, map_sum, map_sum]
      simp_rw [map_smul]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [(hL _ (symBasis 𝕜 N a).tr).eq_lieDeriv]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [(hL _ (skewBasis 𝕜 N r).tr).eq_lieDeriv]
    rw [hexp]
    let c : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ⊕ Fin (Module.finrank ℝ (SkewLie 𝕜 N)) → ℝ :=
      Sum.elim (fun a ↦ RCLike.re (Y * (symBasis 𝕜 N a).val).trace)
        (fun r ↦ -RCLike.re (Y * (skewBasis 𝕜 N r).val).trace)
    let u : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ⊕ Fin (Module.finrank ℝ (SkewLie 𝕜 N)) → W :=
      Sum.elim (fun a ↦ lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)
        (fun r ↦ lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v)
    have hsum_eq : (∑ a, RCLike.re (Y * (symBasis 𝕜 N a).val).trace •
          lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v) +
        (∑ r, (-RCLike.re (Y * (skewBasis 𝕜 N r).val).trace) •
          lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v) =
        ∑ i, c i • u i := by
      rw [Fintype.sum_sum_type]
      rfl
    rw [hsum_eq]
    have hnorm : ‖∑ i, c i • u i‖ ≤ ∑ i, |c i| * ‖u i‖ := by
      calc ‖∑ i, c i • u i‖ ≤ ∑ i, ‖c i • u i‖ := norm_sum_le _ _
        _ = ∑ i, |c i| * ‖u i‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
    have hcs : (∑ i, |c i| * ‖u i‖) ^ 2 ≤ (∑ i, c i ^ 2) * (∑ i, ‖u i‖ ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |c i|) (fun i ↦ ‖u i‖)
      simpa only [sq_abs] using h
    have hc_sq : ∑ i, c i ^ 2 = RCLike.re (Yᴴ * Y).trace := by
      rw [Fintype.sum_sum_type]
      exact cartan_parseval Y hY
    have hu_sq : ∑ i, ‖u i‖ ^ 2 = E := by
      rw [Fintype.sum_sum_type]
      rfl
    calc ‖∑ i, c i • u i‖ ^ 2 ≤ (∑ i, |c i| * ‖u i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ i, c i ^ 2) * (∑ i, ‖u i‖ ^ 2) := hcs
      _ = RCLike.re (Yᴴ * Y).trace * E := by rw [hc_sq, hu_sq]
  let p0 : Fin N := ⟨0, by omega⟩
  let p1 : Fin N := ⟨1, by omega⟩
  have h01 : p0 ≠ p1 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [p0, p1] at hv
  let C0 : ℝ := 2 * (3 * Real.log 4) ^ 2 + 1
  have hC0_nn : 0 ≤ C0 := by
    dsimp only [C0]
    positivity
  let M : ℝ := Real.sqrt (C0 * E)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hdisp_gen : ∀ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
      (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0),
      g = slExp Y hY → RCLike.re (Yᴴ * Y).trace ≤ C0 → ‖ρ g v - v‖ ≤ M := by
    intro g Y hY hg htr
    rw [hg]
    have h1 := lieDeriv_norm_disp hunit hsc Y hY (isDiffVec_hasDeriv hv Y hY)
    have h2 : ‖lieDeriv ρ Y hY v‖ ^ 2 ≤ C0 * E :=
      (hgen_le Y hY).trans (mul_le_mul_of_nonneg_right htr hE_nn)
    have h3 : ‖lieDeriv ρ Y hY v‖ ≤ M := by
      dsimp only [M]
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt h2
    exact h1.trans h3
  have hdiag_k : ∀ (k : ℕ), k ≤ 3 →
      ‖ρ (blockSL (𝕜 := 𝕜) hN (slTwoDiag k)) v - v‖ ≤ M := by
    intro k hk
    let a : ℝ := (k : ℝ) * Real.log 4
    let d : Fin N → 𝕜 := fun i ↦
      if i = p0 then (a : 𝕜) else if i = p1 then (-a : 𝕜) else 0
    let Y : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal d
    have hY : Y.trace = 0 := by
      rw [Matrix.trace_diagonal,
        ← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin N)))]
      · rw [Finset.sum_pair h01]
        simp [d, h01.symm]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [d, hi.1, hi.2]
    refine hdisp_gen _ Y hY ?_ ?_
    · ext i j
      rw [slExp_val, Matrix.exp_diagonal]
      change algebraMap ℝ 𝕜 (if hi : i.1 < 2 then
          if hj : j.1 < 2 then
            if (⟨i.1, hi⟩ : Fin 2) = 0 ∧ (⟨j.1, hj⟩ : Fin 2) = 0 then (4 : ℝ) ^ k
            else if (⟨i.1, hi⟩ : Fin 2) = 1 ∧ (⟨j.1, hj⟩ : Fin 2) = 1 then ((4 : ℝ) ^ k)⁻¹
            else 0
          else 0
        else if i = j then 1 else 0) = Matrix.diagonal (NormedSpace.exp d) i j
      have hexp_a : NormedSpace.exp ((a : ℝ) : 𝕜) = (4 : 𝕜) ^ k := by
        have hr : Real.exp a = (4 : ℝ) ^ k := by
          dsimp only [a]
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
        have hmap := NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜) a
        rw [← Real.exp_eq_exp_ℝ, hr] at hmap
        simpa only [← RCLike.ofReal_alg, map_pow, map_ofNat] using hmap.symm
      have hexp_na : NormedSpace.exp (-((a : ℝ) : 𝕜)) = ((4 : 𝕜) ^ k)⁻¹ := by
        have hmul : NormedSpace.exp ((a : ℝ) : 𝕜) * NormedSpace.exp (-((a : ℝ) : 𝕜)) = 1 := by
          rw [← NormedSpace.exp_add_of_commute (Commute.all _ _), add_neg_cancel,
            NormedSpace.exp_zero]
        rw [hexp_a] at hmul
        exact eq_inv_of_mul_eq_one_right hmul
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, d]
        by_cases hi0 : i = p0
        · subst hi0
          simp [p0, hexp_a, map_ofNat]
        · by_cases hi1 : i = p1
          · subst hi1
            simp [p1, hi0, hexp_na, map_ofNat]
          · have hge2 : ¬ i.1 < 2 := fun hlt ↦ by
              have hor : i.1 = 0 ∨ i.1 = 1 := by omega
              rcases hor with h0 | h1
              · exact hi0 (Fin.ext h0)
              · exact hi1 (Fin.ext h1)
            simp [hge2, hi0, hi1]
      · rw [Matrix.diagonal_apply_ne _ hij]
        by_cases hi : i.1 < 2
        · by_cases hj : j.1 < 2
          · simp only [hi, hj, ↓reduceDIte]
            have hne : (⟨i.1, hi⟩ : Fin 2) ≠ ⟨j.1, hj⟩ := fun h ↦
              hij (Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) h))
            by_cases h0 : (⟨i.1, hi⟩ : Fin 2) = 0 ∧ (⟨j.1, hj⟩ : Fin 2) = 0
            · exact absurd (h0.1.trans h0.2.symm) hne
            · by_cases h1 : (⟨i.1, hi⟩ : Fin 2) = 1 ∧ (⟨j.1, hj⟩ : Fin 2) = 1
              · exact absurd (h1.1.trans h1.2.symm) hne
              · simp only [h0, h1, ↓reduceIte, map_zero]
          · simp [hi, hj]
        · simp [hi, hij]
    · rw [re_trace_star]
      have hsum : ∑ i : Fin N, ∑ j : Fin N, ‖Y i j‖ ^ 2 = 2 * a ^ 2 := by
        have hrow : ∀ i : Fin N, ∑ j : Fin N, ‖Y i j‖ ^ 2 = ‖d i‖ ^ 2 := fun i ↦ by
          rw [Finset.sum_eq_single i]
          · simp [Y]
          · intro j _ hj
            simp [Y, Matrix.diagonal_apply_ne _ hj.symm]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        simp_rw [hrow]
        rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin N)))]
        · rw [Finset.sum_pair h01]
          simp only [d, ↓reduceIte, h01.symm, norm_neg, RCLike.norm_ofReal, sq_abs]
          ring
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [d, hi.1, hi.2]
      rw [hsum]
      have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hle : a ≤ 3 * Real.log 4 := by
        dsimp only [a]
        have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
        exact mul_le_mul_of_nonneg_right hk' hlog
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hlog
      have hsq : a ^ 2 ≤ (3 * Real.log 4) ^ 2 := pow_le_pow_left₀ ha_nn hle 2
      dsimp only [C0]
      linarith
  have hdisp : ∀ g ∈ kazhdanSet (𝕜 := 𝕜) hN, ‖ρ g v - v‖ ≤ M := by
    intro g hg
    rw [mem_kazhdanSet] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · let Y : Matrix (Fin N) (Fin N) 𝕜 := Matrix.single p0 p1 1
      have hY : Y.trace = 0 := by
        rw [Matrix.trace]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [Y, Matrix.diag_apply, Matrix.single_apply]
        by_cases h : p0 = i ∧ p1 = i
        · exact absurd (h.1.trans h.2.symm) h01
        · simp [h]
      refine hdisp_gen _ Y hY ?_ ?_
      · ext i j
        rw [slExp_val, exp_single_of_ne h01]
        change algebraMap ℝ 𝕜 (if hi : i.1 < 2 then
            if hj : j.1 < 2 then (Dynamics.sl2UpperHorocycle 1).1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else if i = j then 1 else 0) = (1 + Matrix.single p0 p1 (1 : 𝕜)) i j
        simp only [Dynamics.sl2UpperHorocycle_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply]
        by_cases hi : i.1 < 2
        · by_cases hj : j.1 < 2
          · simp only [hi, hj, ↓reduceDIte]
            have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
            have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases hi01 with hi0 | hi1
            · rcases hj01 with hj0 | hj1
              · have hi' : i = p0 := Fin.ext hi0
                have hj' : j = p0 := Fin.ext hj0
                simp [hi', hj', p0, h01.symm]
              · have hi' : i = p0 := Fin.ext hi0
                have hj' : j = p1 := Fin.ext hj1
                simp [hi', hj', p0, p1, h01]
            · rcases hj01 with hj0 | hj1
              · have hi' : i = p1 := Fin.ext hi1
                have hj' : j = p0 := Fin.ext hj0
                simp [hi', hj', p0, p1, h01, h01.symm]
              · have hi' : i = p1 := Fin.ext hi1
                have hj' : j = p1 := Fin.ext hj1
                simp [hi', hj', p1, h01]
          · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            have hj1 : p1 ≠ j := fun h ↦ hj (h ▸ by simp [p1])
            simp [hi, hj, hij, hj1]
        · have hi0 : p0 ≠ i := fun h ↦ hi (h ▸ by simp [p0])
          by_cases hij : i = j
          · subst hij
            simp [hi, hi0]
          · simp [hi, hi0, hij]
      · rw [re_trace_star]
        have hsum : ∑ i : Fin N, ∑ j : Fin N, ‖Y i j‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single p0]
          · rw [Finset.sum_eq_single p1]
            · simp [Y]
            · intro j _ hj
              simp [Y, Ne.symm hj]
            · intro hm
              exact absurd (Finset.mem_univ _) hm
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [Y, Ne.symm hi]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        rw [hsum]
        dsimp only [C0]
        linarith [sq_nonneg (3 * Real.log 4)]
    · let Y : Matrix (Fin N) (Fin N) 𝕜 := Matrix.single p1 p0 1
      have hY : Y.trace = 0 := by
        rw [Matrix.trace]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [Y, Matrix.diag_apply, Matrix.single_apply]
        by_cases h : p1 = i ∧ p0 = i
        · exact absurd (h.2.trans h.1.symm) h01
        · simp [h]
      refine hdisp_gen _ Y hY ?_ ?_
      · ext i j
        rw [slExp_val, exp_single_of_ne h01.symm]
        change algebraMap ℝ 𝕜 (if hi : i.1 < 2 then
            if hj : j.1 < 2 then (Dynamics.sl2LowerHorocycle 1).1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else if i = j then 1 else 0) = (1 + Matrix.single p1 p0 (1 : 𝕜)) i j
        simp only [Dynamics.sl2LowerHorocycle_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.single_apply]
        by_cases hi : i.1 < 2
        · by_cases hj : j.1 < 2
          · simp only [hi, hj, ↓reduceDIte]
            have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
            have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases hi01 with hi0 | hi1
            · rcases hj01 with hj0 | hj1
              · have hi' : i = p0 := Fin.ext hi0
                have hj' : j = p0 := Fin.ext hj0
                simp [hi', hj', p0, h01.symm]
              · have hi' : i = p0 := Fin.ext hi0
                have hj' : j = p1 := Fin.ext hj1
                simp [hi', hj', p0, p1, h01, h01.symm]
            · rcases hj01 with hj0 | hj1
              · have hi' : i = p1 := Fin.ext hi1
                have hj' : j = p0 := Fin.ext hj0
                simp [hi', hj', p0, p1, h01.symm]
              · have hi' : i = p1 := Fin.ext hi1
                have hj' : j = p1 := Fin.ext hj1
                simp [hi', hj', p1, h01]
          · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            have hj0 : p0 ≠ j := fun h ↦ hj (h ▸ by simp [p0])
            simp [hi, hj, hij, hj0]
        · have hi1 : p1 ≠ i := fun h ↦ hi (h ▸ by simp [p1])
          by_cases hij : i = j
          · subst hij
            simp [hi, hi1]
          · simp [hi, hi1, hij]
      · rw [re_trace_star]
        have hsum : ∑ i : Fin N, ∑ j : Fin N, ‖Y i j‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single p1]
          · rw [Finset.sum_eq_single p0]
            · simp [Y]
            · intro j _ hj
              simp [Y, Ne.symm hj]
            · intro hm
              exact absurd (Finset.mem_univ _) hm
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [Y, Ne.symm hi]
          · intro hm
            exact absurd (Finset.mem_univ _) hm
        rw [hsum]
        dsimp only [C0]
        linarith [sq_nonneg (3 * Real.log 4)]
    · exact hdiag_k 1 (by norm_num)
    · exact hdiag_k 2 (by norm_num)
    · exact hdiag_k 3 (by norm_num)
  have hgap := kazhdan_set_gap hN hunit hsc hinv v M hM_nn hdisp
  have hsq : ‖v‖ ^ 2 ≤ (60 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hgap 2
  have hM2 : M ^ 2 = C0 * E := Real.sq_sqrt (mul_nonneg hC0_nn hE_nn)
  calc ‖v‖ ^ 2 ≤ (60 * M) ^ 2 := hsq
    _ = 3600 * M ^ 2 := by ring
    _ = (3600 * C0) * E := by
        rw [hM2]
        ring

/-- Ground realization exercising `lieDeriv_norm_disp` at `N = 3`
(`\label{prop:gs-lsg-ground}`). -/
theorem ground_lie_gap
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) :
    ‖ρ (slExp (0 : Matrix (Fin 3) (Fin 3) ℝ) (Matrix.trace_zero (Fin 3) ℝ)) 0 - 0‖ ≤ ‖(0 : ℝ)‖ :=
  lieDeriv_norm_disp hunit hsc 0 (Matrix.trace_zero (Fin 3) ℝ)
    (hasLieDeriv_zero ρ 0 (Matrix.trace_zero (Fin 3) ℝ))

end PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
