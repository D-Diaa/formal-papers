/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.TorusFourier

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Multidimensional Torus Fourier Inversion and Fréchet Convergence

This module proves pointwise Fourier inversion for smooth $\mathbb{Z}^d$-periodic functions on
$\mathbb{R}^d$ with summable Fourier coefficients (`hasPointwiseSum_torusIntegral_of_summable`),
defines the torus Fourier coefficient functional `smoothTorusFourierCoeff` on `SmoothTorusFin d Q`,
establishes multi-index rapid decay (`norm_smoothTorusFourierCoeff_multi_le`), and proves
unconditional Fréchet convergence of the multidimensional Fourier series in `SmoothTorusFin d Q`
(`hasSum_fourierSeries_smoothTorus`).
-/

public section

noncomputable section

open Bornology Filter Function LocallyConvex MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal Uniformity

namespace PaperLib.PeriodicSchauder

open _root_.PeriodicSchauder

/-! ### Smoothness of parametric interval integrals and multidimensional Fourier inversion -/

section TorusFourierInversion

private theorem contDiff_intervalIntegral_param
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {g : ℝ → E → F} (hg : ContDiff ℝ ∞ (fun p : ℝ × E ↦ g p.1 p.2)) :
    ContDiff ℝ (k : ℕ∞ω) (fun y : E ↦ ∫ t in (0 : ℝ)..(1 : ℝ), g t y) := by
  induction k generalizing F with
  | zero =>
    refine contDiff_zero.mpr ?_
    have hcont : Continuous (Function.uncurry fun y t ↦ g t y) := by
      change Continuous fun p : E × ℝ ↦ g p.2 p.1
      exact hg.continuous.comp (continuous_snd.prodMk continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1
  | succ k ih =>
    let post : ((ℝ × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ E))
    let g' : ℝ → E → (E →L[ℝ] F) := fun t y ↦
      post (fderiv ℝ (fun p : ℝ × E ↦ g p.1 p.2) (t, y))
    have hg' : ContDiff ℝ ∞ (fun p : ℝ × E ↦ g' p.1 p.2) :=
      post.contDiff.comp (hg.fderiv_right (by simp))
    have hfd : ∀ y₀ : E,
        HasFDerivAt (fun y : E ↦ ∫ t in (0 : ℝ)..(1 : ℝ), g t y)
          (∫ t in (0 : ℝ)..(1 : ℝ), g' t y₀) y₀ := fun y₀ ↦ by
      let K : Set (ℝ × E) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y₀ 1
      have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall y₀ 1)
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg'.continuous.continuousOn
      let M : ℝ := max B 0
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℝ) (μ := volume) (a := 0) (b := 1) (s := Metric.ball y₀ 1)
        (bound := fun _ : ℝ ↦ M) (F := fun y t ↦ g t y) (F' := fun y t ↦ g' t y) (x₀ := y₀)
        (Metric.ball_mem_nhds y₀ one_pos)
        (Eventually.of_forall fun y ↦
          (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        ((hg.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
        (hg'.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun t ht y hy ↦ by
          have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le zero_le_one] at ht
            exact Set.Ioc_subset_Icc_self ht
          exact (hB (t, y) ⟨ht', Metric.ball_subset_closedBall hy⟩).trans (le_max_left _ _))
        intervalIntegrable_const
        (Eventually.of_forall fun t _ y _ ↦ ?_)
      exact ((hg.differentiable (by simp) (t, y)).hasFDerivAt).comp y
        ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
    have hfderiv_eq : (fderiv ℝ fun y : E ↦ ∫ t in (0 : ℝ)..(1 : ℝ), g t y) =
        fun y ↦ ∫ t in (0 : ℝ)..(1 : ℝ), g' t y := funext fun y ↦ (hfd y).fderiv
    refine (contDiff_succ_iff_fderiv (n := (k : ℕ∞ω))).mpr ⟨?_, fun hk ↦ absurd hk (by simp), ?_⟩
    · exact fun y ↦ (hfd y).differentiableAt
    · rw [hfderiv_eq]
      exact ih hg'

/-- Pointwise multidimensional Fourier inversion on $\mathbb{R}^d / \mathbb{Z}^d$:
any smooth $\mathbb{Z}^d$-periodic function $f : \mathbb{R}^d \to \mathbb{C}$ whose torus Fourier
coefficients are summable is everywhere the unconditional sum of its Fourier series. -/
theorem hasPointwiseSum_torusIntegral_of_summable {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hsm : ContDiff ℝ ∞ f)
    (hper : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ), f (fun i ↦ z i + (k i : ℝ)) = f z)
    (hsum : Summable fun n : Fin d → ℤ ↦
      torusIntegral fun t : Fin d → ℝ ↦
        Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) * f t)
    (z : Fin d → ℝ) :
    HasSum (fun n : Fin d → ℤ ↦
        (torusIntegral fun t : Fin d → ℝ ↦
          Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) * f t) *
          Complex.exp ((2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * z i : ℝ) * Complex.I))
      (f z) := by
  induction d with
  | zero =>
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    subst hz
    have h1 := hasSum_unique (fun n : Fin 0 → ℤ ↦
      (torusIntegral fun t : Fin 0 → ℝ ↦
        Complex.exp (-(2 * Real.pi * ∑ i : Fin 0, (n i : ℝ) * t i : ℝ) * Complex.I) * f t) *
        Complex.exp ((2 * Real.pi * ∑ i : Fin 0, (n i : ℝ) * Fin.elim0 i : ℝ) * Complex.I))
    simp [torusIntegral_zero]
  | succ d ih =>
    let c : (Fin (d + 1) → ℤ) → ℂ := fun n ↦ torusIntegral fun t : Fin (d + 1) → ℝ ↦
      Complex.exp (-(2 * Real.pi * ∑ i : Fin (d + 1), (n i : ℝ) * t i : ℝ) * Complex.I) * f t
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      (Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ)).symm
    have hsum_prod : Summable fun p : ℤ × (Fin d → ℤ) ↦ c (Fin.cons p.1 p.2) :=
      (e.symm.summable_iff).mpr hsum
    let z₀ : ℝ := z 0
    let y : Fin d → ℝ := Fin.tail z
    have hz_eq : z = Fin.cons z₀ y := (Fin.cons_self_tail z).symm
    let g : ℤ → (Fin d → ℝ) → ℂ := fun k w ↦ ∫ t in (0 : ℝ)..(1 : ℝ),
      Complex.exp (-(2 * Real.pi * (k : ℝ) * t : ℝ) * Complex.I) * f (Fin.cons t w)
    have hg_sm (k : ℤ) : ContDiff ℝ ∞ (g k) := by
      refine contDiff_infty.mpr fun m ↦ contDiff_intervalIntegral_param m ?_
      have harg : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) ↦
          Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := by
        refine contDiff_pi.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.cons_zero] using contDiff_fst
        · have hj : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) ↦ p.2 j :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff.comp
              contDiff_snd
          simpa only [Fin.cons_succ] using hj
      have hexp : ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) ↦
          Complex.exp (-(2 * Real.pi * (k : ℝ) * p.1 : ℝ) * Complex.I) :=
        Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).neg.mul
            contDiff_const)
      exact hexp.mul (hsm.comp harg)
    have hg_per (k : ℤ) (w : Fin d → ℝ) (m : Fin d → ℤ) :
        g k (fun i ↦ w i + (m i : ℝ)) = g k w := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      congr 1
      have harg : Fin.cons (α := fun _ ↦ ℝ) t (fun i ↦ w i + (m i : ℝ)) =
          fun i ↦ Fin.cons (α := fun _ ↦ ℝ) t w i +
            ((Fin.cons (α := fun _ ↦ ℤ) (0 : ℤ) m i : ℤ) : ℝ) := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      rw [harg, hper]
    have hg_coeff (k : ℤ) (n' : Fin d → ℤ) :
        (torusIntegral fun w : Fin d → ℝ ↦
          Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * w i : ℝ) * Complex.I) *
            g k w) = c (Fin.cons k n') := by
      dsimp only [g, c]
      have hswap : (torusIntegral fun w : Fin d → ℝ ↦
          Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * w i : ℝ) * Complex.I) *
            ∫ t in (0 : ℝ)..(1 : ℝ),
              Complex.exp (-(2 * Real.pi * (k : ℝ) * t : ℝ) * Complex.I) * f (Fin.cons t w)) =
          torusIntegral fun w : Fin d → ℝ ↦ ∫ t in (0 : ℝ)..(1 : ℝ),
            Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * w i : ℝ) * Complex.I) *
              (Complex.exp (-(2 * Real.pi * (k : ℝ) * t : ℝ) * Complex.I) *
                f (Fin.cons t w)) := by
        congr 1; funext w; exact (intervalIntegral.integral_const_mul _ _).symm
      rw [hswap, ← intervalIntegral_torusIntegral_swap]
      · rw [torusIntegral_succ]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 1; funext w
        have hsum_e : (∑ i : Fin (d + 1),
              (Fin.cons (α := fun _ ↦ ℤ) k n' i : ℝ) * Fin.cons (α := fun _ ↦ ℝ) t w i) =
            (k : ℝ) * t + ∑ i : Fin d, (n' i : ℝ) * w i := by
          rw [Fin.sum_univ_succ]; simp
        have hexp : Complex.exp (-(2 * Real.pi * ∑ i : Fin (d + 1),
              (Fin.cons (α := fun _ ↦ ℤ) k n' i : ℝ) *
                Fin.cons (α := fun _ ↦ ℝ) t w i : ℝ) * Complex.I) =
            Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * w i : ℝ) * Complex.I) *
              Complex.exp (-(2 * Real.pi * (k : ℝ) * t : ℝ) * Complex.I) := by
          have ha : (-(2 * Real.pi * ∑ i : Fin (d + 1),
                (Fin.cons (α := fun _ ↦ ℤ) k n' i : ℝ) *
                  Fin.cons (α := fun _ ↦ ℝ) t w i : ℝ) : ℂ) * Complex.I =
              (-(2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * w i : ℝ) : ℂ) * Complex.I +
                (-(2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
            rw [hsum_e]; push_cast; ring
          rw [ha, Complex.exp_add]
        rw [hexp]; ring
      · have hc_f : Continuous fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.cons p.1 p.2) :=
          hsm.continuous.comp (continuous_finCons continuous_fst continuous_snd)
        exact Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) hc_f)
    have hg_sum (k : ℤ) : HasSum (fun n' : Fin d → ℤ ↦
        c (Fin.cons k n') *
          Complex.exp ((2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * y i : ℝ) * Complex.I))
        (g k y) := by
      have hs : Summable fun n' : Fin d → ℤ ↦
          torusIntegral fun w : Fin d → ℝ ↦
            Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * w i : ℝ) * Complex.I) *
              g k w := by
        have hsub : Summable fun n' : Fin d → ℤ ↦ c (Fin.cons k n') :=
          hsum_prod.comp_injective (i := fun n' : Fin d → ℤ ↦ (k, n'))
            fun _ _ h ↦ (Prod.mk.inj h).2
        exact Summable.congr hsub fun n' ↦ (hg_coeff k n').symm
      exact (ih (f := g k) (hg_sm k) (hg_per k) hs y).congr_fun fun n' ↦ by rw [hg_coeff k n']
    have hc_norm_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦ ‖c (Fin.cons p.1 p.2)‖ :=
      hsum_prod.norm
    have hg_norm_le (k : ℤ) : ‖g k y‖ ≤ ∑' n' : Fin d → ℤ, ‖c (Fin.cons k n')‖ := by
      have hterm : HasSum (fun n' : Fin d → ℤ ↦
          c (Fin.cons k n') *
            Complex.exp ((2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * y i : ℝ) * Complex.I))
          (g k y) := hg_sum k
      have hexp_norm (n' : Fin d → ℤ) :
          ‖Complex.exp ((2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * y i : ℝ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      have hsnorm : Summable fun n' : Fin d → ℤ ↦
          ‖c (Fin.cons k n') *
            Complex.exp ((2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * y i : ℝ) * Complex.I)‖ := by
        have hsub : Summable fun n' : Fin d → ℤ ↦ ‖c (Fin.cons k n')‖ :=
          hc_norm_sum.comp_injective (i := fun n' : Fin d → ℤ ↦ (k, n'))
            fun _ _ h ↦ (Prod.mk.inj h).2
        refine hsub.congr fun n' ↦ ?_
        rw [norm_mul, hexp_norm n', mul_one]
      have hle := norm_tsum_le_tsum_norm hsnorm
      rw [hterm.tsum_eq] at hle
      refine hle.trans_eq (tsum_congr fun n' ↦ ?_)
      rw [norm_mul, hexp_norm n', mul_one]
    have hg_summable : Summable fun k : ℤ ↦ g k y := by
      have hsig_norm : HasSum (fun s : (k : ℤ) × (Fin d → ℤ) ↦ ‖c (Fin.cons s.1 s.2)‖)
          (∑' p : ℤ × (Fin d → ℤ), ‖c (Fin.cons p.1 p.2)‖) :=
        (Equiv.sigmaEquivProd ℤ (Fin d → ℤ)).hasSum_iff.mpr hc_norm_sum.hasSum
      have hrow : Summable fun k : ℤ ↦ ∑' n' : Fin d → ℤ, ‖c (Fin.cons k n')‖ :=
        (HasSum.sigma hsig_norm fun k ↦
          (hc_norm_sum.comp_injective (i := fun n' : Fin d → ℤ ↦ (k, n'))
            fun _ _ h ↦ (Prod.mk.inj h).2).hasSum).summable
      refine Summable.of_norm_bounded hrow hg_norm_le
    let fy : ℝ → ℂ := fun t ↦ f (Fin.cons t y)
    have hfy_per : Function.Periodic fy (1 : ℝ) := fun t ↦ by
      have harg : Fin.cons (α := fun _ ↦ ℝ) (t + 1) y =
          fun i ↦ Fin.cons (α := fun _ ↦ ℝ) t y i +
            ((Pi.single (M := fun _ : Fin (d + 1) ↦ ℤ) 0 (1 : ℤ) i : ℤ) : ℝ) := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      change f (Fin.cons (t + 1) y) = f (Fin.cons t y)
      rw [harg, hper]
    have hfy_cont : Continuous fy :=
      hsm.continuous.comp (continuous_finCons continuous_id continuous_const)
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let Fy : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨hfy_per.lift, continuous_coinduced_dom.mpr hfy_cont⟩
    have hfc_eq (k : ℤ) : fourierCoeff (⇑Fy) k = g k y := by
      rw [fourierCoeff_eq_intervalIntegral (f := ⇑Fy) k 0, zero_add, div_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hval : Fy (t : AddCircle (1 : ℝ)) = fy t := rfl
      rw [smul_eq_mul, hval, fourier_neg_unit_coe]
    have h1d_sum : HasSum (fun k : ℤ ↦ g k y *
        Complex.exp ((2 * Real.pi * (k : ℝ) * z₀ : ℝ) * Complex.I)) (f z) := by
      have hs1 : Summable (fourierCoeff (⇑Fy)) := hg_summable.congr fun k ↦ (hfc_eq k).symm
      have hfs := hasSum_fourier_series_of_summable hs1
      let evZ : C(AddCircle (1 : ℝ), ℂ) →+ ℂ :=
        { toFun := fun F ↦ F (z₀ : AddCircle (1 : ℝ))
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have heval : HasSum (fun k : ℤ ↦ (fourierCoeff (⇑Fy) k • fourier (T := (1 : ℝ)) k)
          (z₀ : AddCircle (1 : ℝ))) (Fy (z₀ : AddCircle (1 : ℝ))) :=
        hfs.map evZ (continuous_eval_const (z₀ : AddCircle (1 : ℝ)))
      have hval_z : Fy (z₀ : AddCircle (1 : ℝ)) = f z := by
        change fy z₀ = f z; rw [hz_eq]
      rw [hval_z] at heval
      refine heval.congr_fun fun k ↦ ?_
      change _ = fourierCoeff (⇑Fy) k * fourier (T := (1 : ℝ)) k (z₀ : AddCircle (1 : ℝ))
      rw [hfc_eq k, fourier_unit_coe]
    let term : ℤ × (Fin d → ℤ) → ℂ := fun p ↦
      c (Fin.cons p.1 p.2) *
        Complex.exp ((2 * Real.pi * ∑ i : Fin (d + 1),
          (Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 i : ℝ) * z i : ℝ) * Complex.I)
    have hterm_eq (k : ℤ) (n' : Fin d → ℤ) :
        term (k, n') =
          (c (Fin.cons k n') *
            Complex.exp ((2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * y i : ℝ) * Complex.I)) *
              Complex.exp ((2 * Real.pi * (k : ℝ) * z₀ : ℝ) * Complex.I) := by
      dsimp only [term]
      have hsum_z : (∑ i : Fin (d + 1), (Fin.cons (α := fun _ ↦ ℤ) k n' i : ℝ) * z i) =
          (k : ℝ) * z₀ + ∑ i : Fin d, (n' i : ℝ) * y i := by
        rw [hz_eq, Fin.sum_univ_succ]; simp [z₀, y]
      have ha : ((2 * Real.pi * ∑ i : Fin (d + 1),
            (Fin.cons (α := fun _ ↦ ℤ) k n' i : ℝ) * z i : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ∑ i : Fin d, (n' i : ℝ) * y i : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * (k : ℝ) * z₀ : ℝ) : ℂ) * Complex.I := by
        rw [hsum_z]; push_cast; ring
      rw [ha, Complex.exp_add]; ring
    have hterm_sum : Summable term := by
      refine Summable.of_norm_bounded hc_norm_sum fun p ↦ ?_
      dsimp only [term]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfiber (k : ℤ) : HasSum (fun n' : Fin d → ℤ ↦ term (k, n'))
        (g k y * Complex.exp ((2 * Real.pi * (k : ℝ) * z₀ : ℝ) * Complex.I)) := by
      have hmul := (hg_sum k).mul_right
        (Complex.exp ((2 * Real.pi * (k : ℝ) * z₀ : ℝ) * Complex.I))
      exact hmul.congr_fun fun n' ↦ hterm_eq k n'
    let sigEquiv : ((k : ℤ) × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      (Equiv.sigmaEquivProd ℤ (Fin d → ℤ)).trans e.symm
    have hsig : HasSum (fun s : (k : ℤ) × (Fin d → ℤ) ↦ term (s.1, s.2)) (f z) := by
      refine HasSum.sigma_of_hasSum h1d_sum hfiber ?_
      exact (Equiv.sigmaEquivProd ℤ (Fin d → ℤ)).summable_iff.mpr hterm_sum
    exact (sigEquiv.symm.hasSum_iff.mpr hsig).congr_fun fun n ↦ by
      have hn : Fin.cons (e n).1 (e n).2 = n := e.symm_apply_apply n
      change _ = term (e n)
      dsimp only [term, c]
      rw [hn]

end TorusFourierInversion

/-! ### Fourier expansion on `SmoothTorusFin d Q` -/

section SmoothTorusFourier

/-- The `(n, q₀)`-th Fourier coefficient
$\hat{g}(n, q_0) = \int_{[0, 1]^d} e^{-2\pi i \langle n, t\rangle} g(t, q_0)\,dt$
of `g : SmoothTorusFin d Q`. -/
@[expose] def smoothTorusFourierCoeff {d : ℕ} {Q : Type*} [Fintype Q]
    (n : Fin d → ℤ) (q₀ : Q) (g : SmoothTorusFin d Q) : ℂ :=
  torusIntegral fun t : Fin d → ℝ ↦
    Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) * g.toFun t q₀

theorem smoothTorusFourierCoeff_eq {d : ℕ} {Q : Type*} [Fintype Q]
    (n : Fin d → ℤ) (q₀ : Q) (g : SmoothTorusFin d Q) :
    smoothTorusFourierCoeff n q₀ g =
      torusIntegral fun t : Fin d → ℝ ↦
        Complex.exp (-(2 * Real.pi * ∑ i : Fin d, (n i : ℝ) * t i : ℝ) * Complex.I) *
          g.toFun t q₀ := rfl

private noncomputable def bumpFun : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def bumpExpSchwartzLift {d : ℕ} {Q : Type*} [Fintype Q]
    (g : SmoothTorusFin d Q) : ExpSchwartzTorusReal d Q where
  toFun := fun z q u ↦ g.toFun z q * (bumpFun u : ℂ)
  periodic' := fun z k q u ↦ by rw [g.periodic']
  smooth' := fun q ↦
    ((g.smooth' q).comp contDiff_fst).mul
      (Complex.ofRealCLM.contDiff.comp (bumpFun.contDiff.comp contDiff_snd))
  decay' := fun α m ↦ by
    let χC : ℝ → ℂ := fun u ↦ (bumpFun u : ℂ)
    have hχC : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp bumpFun.contDiff
    have hK_χ : ∀ i : ℕ, ∃ Cχ : ℝ, 0 ≤ Cχ ∧
        ∀ u : ℝ, Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ i χC u‖ ≤ Cχ := fun i ↦ by
      let fnorm : ℝ → ℝ := fun u ↦ Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ i χC u‖
      have hfnorm_cont : Continuous fnorm :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          ((hχC.continuous_iteratedFDeriv (mod_cast le_top)).norm)
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
        hfnorm_cont.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
      by_cases hu : u ∈ Metric.closedBall (0 : ℝ) 2
      · change fnorm u ≤ max B 0
        have hnorm_eq : fnorm u = ‖fnorm u‖ :=
          (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).symm
        rw [hnorm_eq]
        exact (hB u hu).trans (le_max_left _ _)
      · have hzero : iteratedFDeriv ℝ i χC u = 0 := by
          have hopen : IsOpen (Metric.closedBall (0 : ℝ) 2)ᶜ :=
            Metric.isClosed_closedBall.isOpen_compl
          have hnhds : χC =ᶠ[𝓝 u] 0 := by
            filter_upwards [hopen.mem_nhds hu] with v hv
            have hbv : bumpFun v = 0 := by
              by_contra hne
              exact hv (Metric.ball_subset_closedBall
                (bumpFun.support_eq ▸ Function.mem_support.mpr hne))
            simp [χC, hbv]
          have hfd := (hnhds.iteratedFDeriv ℝ i).eq_of_nhds
          simpa using hfd
        rw [hzero, norm_zero, mul_zero]
        exact le_max_right _ _
    let Cχ : ℕ → ℝ := fun i ↦ Classical.choose (hK_χ i)
    have hCχ0 (i : ℕ) : 0 ≤ Cχ i := (Classical.choose_spec (hK_χ i)).1
    have hCχ (i : ℕ) (u : ℝ) : Real.exp ((α : ℝ) * |u|) * ‖iteratedFDeriv ℝ i χC u‖ ≤ Cχ i :=
      (Classical.choose_spec (hK_χ i)).2 u
    have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    let Mχ : ℝ := (Finset.range (m + 1)).sup' hne Cχ
    let Mg : ℝ := (Finset.range (m + 1)).sup' hne fun k ↦ SmoothTorusFin.seminorm ℂ d Q k g
    have hMg0 : 0 ≤ Mg := le_trans (apply_nonneg _ _)
      (Finset.le_sup' (fun k ↦ SmoothTorusFin.seminorm ℂ d Q k g)
        (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
    refine ⟨(∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * Mg * Mχ, fun q p ↦ ?_⟩
    let fstCLM : ((Fin d → ℝ) × ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ
    let sndCLM : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ
    have hfst_le : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [fstCLM] using norm_fst_le x
    have hsnd_le : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [sndCLM] using norm_snd_le x
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
      ((g.smooth' q).comp fstCLM.contDiff) (hχC.comp sndCLM.contDiff) p
      (WithTop.coe_le_coe.2 le_top)
    calc Real.exp ((α : ℝ) * |p.2|) *
          ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ g.slice q (fstCLM x) * χC (sndCLM x))
            p‖
        ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g.slice q ∘ fstCLM) p‖ *
              ‖iteratedFDeriv ℝ (m - i) (χC ∘ sndCLM) p‖ :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (g.slice q ∘ fstCLM) p‖ *
              (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (χC ∘ sndCLM) p‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * Mg * Mχ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hg1 : ‖iteratedFDeriv ℝ i (g.slice q ∘ fstCLM) p‖ ≤ Mg := by
            have hD := fstCLM.norm_iteratedFDeriv_comp_right_le (g.smooth' q) p (i := i)
              (WithTop.coe_le_coe.2 le_top)
            have hsem := SmoothTorusFin.le_seminorm ℂ i g q (fstCLM p)
            have hle_Mg : SmoothTorusFin.seminorm ℂ d Q i g ≤ Mg :=
              Finset.le_sup' (fun k ↦ SmoothTorusFin.seminorm ℂ d Q k g)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
            exact hD.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hfst_le)
              (norm_nonneg _)).trans_eq (mul_one _) |>.trans (hsem.trans hle_Mg))
          have hχ1 : Real.exp ((α : ℝ) * |p.2|) *
              ‖iteratedFDeriv ℝ (m - i) (χC ∘ sndCLM) p‖ ≤ Mχ := by
            have hD := sndCLM.norm_iteratedFDeriv_comp_right_le hχC p (i := m - i)
              (WithTop.coe_le_coe.2 le_top)
            have hle_i : Real.exp ((α : ℝ) * |p.2|) *
                ‖iteratedFDeriv ℝ (m - i) χC p.2‖ ≤ Cχ (m - i) := hCχ (m - i) p.2
            have hle_Mχ : Cχ (m - i) ≤ Mχ :=
              Finset.le_sup' Cχ (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le m i)))
            exact (mul_le_mul_of_nonneg_left (hD.trans ((mul_le_mul_of_nonneg_left
              (pow_le_one₀ (norm_nonneg _) hsnd_le) (norm_nonneg _)).trans_eq (mul_one _)))
              (Real.exp_pos _).le).trans (hle_i.trans hle_Mχ)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg _))
            hχ1 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hMg0)
      _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * Mg * Mχ := by
          simp_rw [← Finset.sum_mul]

private theorem fourierCoeff_bumpLift_eval_zero {d : ℕ} {Q : Type*} [Fintype Q]
    (n : Fin d → ℤ) (q₀ : Q) (g : SmoothTorusFin d Q) :
    (fourierCoeffRealCLM d Q n q₀ (bumpExpSchwartzLift g)).eval 0 =
      smoothTorusFourierCoeff n q₀ g := by
  rw [fourierCoeffRealCLM_eval]
  dsimp only [smoothTorusFourierCoeff, bumpExpSchwartzLift]
  have hχ0 : bumpFun 0 = 1 :=
    bumpFun.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  congr 1; funext t
  simp only [hχ0, Complex.ofReal_one, mul_one]

/-- Rapid decay of `smoothTorusFourierCoeff n q₀ g` for any fixed `g : SmoothTorusFin d Q` and
total derivative budget `R : ℕ`: there exists a constant `C ≥ 0` (depending only on `g` and `R`)
such that for every frequency `n` and multi-order `r` with `∑ i, r i ≤ R` supported on `n i ≠ 0`,
`‖smoothTorusFourierCoeff n q₀ g‖ ≤ (∏ i, (2π |n_i|)⁻¹ ^ (r i)) * C`. -/
theorem norm_smoothTorusFourierCoeff_multi_le {d : ℕ} {Q : Type*} [Fintype Q]
    (g : SmoothTorusFin d Q) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q₀ : Q) (n : Fin d → ℤ) (r : Fin d → ℕ),
        (∀ i, r i ≠ 0 → n i ≠ 0) → ∑ i : Fin d, r i ≤ R →
        ‖smoothTorusFourierCoeff n q₀ g‖ ≤
          (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) * C := by
  let G := bumpExpSchwartzLift g
  have hne : (Finset.range (R + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ R)⟩
  let C : ℝ := (Finset.range (R + 1)).sup' hne fun k ↦
    ExpSchwartzTorusReal.seminorm ℂ d Q 0 k G
  refine ⟨C, ?_, fun q₀ n r hr hR ↦ ?_⟩
  · exact le_trans (apply_nonneg _ _)
      (Finset.le_sup' (fun k ↦ ExpSchwartzTorusReal.seminorm ℂ d Q 0 k G)
        (Finset.mem_range.mpr (Nat.zero_lt_succ R)))
  · rw [← fourierCoeff_bumpLift_eval_zero n q₀ g]
    have h1 : ‖(fourierCoeffRealCLM d Q n q₀ G).eval 0‖ ≤
        ExpSchwartzTorusReal.seminorm ℂ 0 PUnit 0 0 (fourierCoeffRealCLM d Q n q₀ G) := by
      simpa [ExpSchwartzReal.eval] using
        ExpSchwartzTorusReal.norm_toFun_le_seminorm (fourierCoeffRealCLM d Q n q₀ G) 0
          Fin.elim0 PUnit.unit 0
    have h2 := seminorm_fourierCoeffRealCLM_multi_le n q₀ r hr 0 0 G
    rw [zero_add] at h2
    have hsem : ExpSchwartzTorusReal.seminorm ℂ d Q 0 (∑ i : Fin d, r i) G ≤ C :=
      Finset.le_sup' (fun k ↦ ExpSchwartzTorusReal.seminorm ℂ d Q 0 k G)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hR))
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hsem
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (inv_nonneg.mpr (by positivity)) _)))

private theorem finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul
      (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

/-- Unconditional Fréchet convergence of the multidimensional Fourier series in
`SmoothTorusFin d Q`:
`∑_{(n, q₀)} smoothTorusFourierCoeff n q₀ g • fourierModeSmoothAt n q₀ = g`. -/
theorem hasSum_fourierSeries_smoothTorus {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (g : SmoothTorusFin d Q) :
    HasSum (fun nq : (Fin d → ℤ) × Q ↦
        smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2) g := by
  let w : (Fin d → ℤ) → ℝ := fun n ↦
    ∏ i : Fin d, if n i = 0 then (1 : ℝ) else ((2 * Real.pi * |(n i : ℝ)|)⁻¹) ^ 2
  have hpi_gt_one : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hcoeff_bd : ∀ (m : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q₀ : Q) (n : Fin d → ℤ),
        ‖smoothTorusFourierCoeff n q₀ g‖ *
          (2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)|) ^ m ≤ C * w n := fun m ↦ by
    obtain ⟨C₀, hC₀, hbd⟩ := norm_smoothTorusFourierCoeff_multi_le g (d * (m + 2))
    refine ⟨max ((d : ℝ) ^ m * C₀) C₀, by positivity, fun q₀ n ↦ ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : ‖smoothTorusFourierCoeff 0 q₀ g‖ ≤ C₀ := by
        have := hbd q₀ 0 (fun _ ↦ 0) (fun _ h ↦ absurd rfl h) (by simp)
        simpa using this
      have hpow : (2 * Real.pi * ∑ i : Fin d, |((0 : ℤ) : ℝ)|) ^ m ≤ 1 := by
        simp only [Int.cast_zero, abs_zero, Finset.sum_const_zero, mul_zero]
        by_cases hm : m = 0
        · simp [hm]
        · simp [hm]
      have hw0 : w 0 = 1 := by simp [w]
      rw [hw0, mul_one]
      calc ‖smoothTorusFourierCoeff 0 q₀ g‖ * _
          ≤ C₀ * 1 := mul_le_mul h0 hpow (by positivity) hC₀
        _ = C₀ := mul_one _
        _ ≤ max ((d : ℝ) ^ m * C₀) C₀ := le_max_right _ _
    · have hne_ex : ∃ i₀ : Fin d, n i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hn0 (funext h)
      obtain ⟨i₀, hi₀⟩ := hne_ex
      have hne_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
        (fun i ↦ |(n i : ℝ)|) hne_ne
      have hnk : n k ≠ 0 := by
        intro hk0
        have hle := hkmax i₀ (Finset.mem_univ i₀)
        rw [hk0, Int.cast_zero, abs_zero] at hle
        exact hi₀ (Int.cast_eq_zero.mp (abs_nonpos_iff.mp hle))
      have hk_ge_one : (1 : ℝ) ≤ |(n k : ℝ)| := by exact_mod_cast Int.one_le_abs hnk
      have hsum_le : ∑ i : Fin d, |(n i : ℝ)| ≤ (d : ℝ) * |(n k : ℝ)| := by
        calc ∑ i : Fin d, |(n i : ℝ)| ≤ ∑ _i : Fin d, |(n k : ℝ)| :=
              Finset.sum_le_sum fun i _ ↦ hkmax i (Finset.mem_univ i)
          _ = (d : ℝ) * |(n k : ℝ)| := by simp [Finset.sum_const, nsmul_eq_mul]
      let r : Fin d → ℕ := fun i ↦ if n i = 0 then 0 else m + 2
      have hr_hn : ∀ i, r i ≠ 0 → n i ≠ 0 := fun i hri hni ↦ by simp [r, hni] at hri
      have hr_sum : ∑ i : Fin d, r i ≤ d * (m + 2) := by
        calc ∑ i : Fin d, r i ≤ ∑ _i : Fin d, (m + 2) :=
              Finset.sum_le_sum fun i _ ↦ by dsimp [r]; split_ifs <;> omega
          _ = d * (m + 2) := by simp
      have hbd_n := hbd q₀ n r hr_hn hr_sum
      have hpow_le : (2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)|) ^ m ≤
          (d : ℝ) ^ m * (2 * Real.pi * |(n k : ℝ)|) ^ m := by
        calc (2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)|) ^ m
            ≤ (2 * Real.pi * ((d : ℝ) * |(n k : ℝ)|)) ^ m :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hsum_le (by positivity)) m
          _ = (d : ℝ) ^ m * (2 * Real.pi * |(n k : ℝ)|) ^ m := by ring
      have hprod_le : (∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) *
            (2 * Real.pi * |(n k : ℝ)|) ^ m ≤ w n := by
        have hpos_k : 0 < 2 * Real.pi * |(n k : ℝ)| := by positivity
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hrest_le : ∏ i ∈ Finset.univ.erase k, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i ≤
            ∏ i ∈ Finset.univ.erase k,
              (if n i = 0 then (1 : ℝ) else ((2 * Real.pi * |(n i : ℝ)|)⁻¹) ^ 2) := by
          refine finset_prod_le_prod_nonneg (Finset.univ.erase k) _ _
            (fun i _ ↦ by positivity) fun i _ ↦ ?_
          by_cases hni : n i = 0
          · simp [r, hni]
          · have hi1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hni
            have hbase_le : (2 * Real.pi * |(n i : ℝ)|)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])
            simp only [r, hni, ↓reduceIte]
            exact pow_le_pow_of_le_one (by positivity) hbase_le (by omega)
        have hk_factor : (2 * Real.pi * |(n k : ℝ)|)⁻¹ ^ r k *
              (2 * Real.pi * |(n k : ℝ)|) ^ m =
            (if n k = 0 then (1 : ℝ) else ((2 * Real.pi * |(n k : ℝ)|)⁻¹) ^ 2) := by
          simp only [r, hnk, ↓reduceIte, pow_add, inv_pow]
          have hnz : (2 * Real.pi * |(n k : ℝ)|) ^ m ≠ 0 := pow_ne_zero _ hpos_k.ne'
          field_simp [hnz]
        have hreord : ((2 * Real.pi * |(n k : ℝ)|)⁻¹ ^ r k *
              ∏ i ∈ Finset.univ.erase k, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) *
              (2 * Real.pi * |(n k : ℝ)|) ^ m =
            ((2 * Real.pi * |(n k : ℝ)|)⁻¹ ^ r k * (2 * Real.pi * |(n k : ℝ)|) ^ m) *
              ∏ i ∈ Finset.univ.erase k, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i := by ring
        rw [hreord, hk_factor]
        calc (if n k = 0 then (1 : ℝ) else ((2 * Real.pi * |(n k : ℝ)|)⁻¹) ^ 2) *
              ∏ i ∈ Finset.univ.erase k, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i
            ≤ (if n k = 0 then (1 : ℝ) else ((2 * Real.pi * |(n k : ℝ)|)⁻¹) ^ 2) *
              ∏ i ∈ Finset.univ.erase k,
                (if n i = 0 then (1 : ℝ) else ((2 * Real.pi * |(n i : ℝ)|)⁻¹) ^ 2) :=
              mul_le_mul_of_nonneg_left hrest_le (by positivity)
          _ = w n := Finset.mul_prod_erase Finset.univ
                (fun i ↦ if n i = 0 then (1 : ℝ) else ((2 * Real.pi * |(n i : ℝ)|)⁻¹) ^ 2)
                (Finset.mem_univ k)
      calc ‖smoothTorusFourierCoeff n q₀ g‖ * (2 * Real.pi * ∑ i : Fin d, |(n i : ℝ)|) ^ m
          ≤ ((∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) * C₀) *
              ((d : ℝ) ^ m * (2 * Real.pi * |(n k : ℝ)|) ^ m) :=
            mul_le_mul hbd_n hpow_le (by positivity) (by positivity)
        _ = ((d : ℝ) ^ m * C₀) *
              ((∏ i : Fin d, (2 * Real.pi * |(n i : ℝ)|)⁻¹ ^ r i) *
                (2 * Real.pi * |(n k : ℝ)|) ^ m) := by ring
        _ ≤ ((d : ℝ) ^ m * C₀) * w n :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ ≤ max ((d : ℝ) ^ m * C₀) C₀ * w n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Finset.prod_nonneg fun i _ ↦ by
                by_cases hi : n i = 0 <;> simp only [hi, ↓reduceIte] <;> positivity)
  have hw_pair : Summable fun nq : (Fin d → ℤ) × Q ↦ w nq.1 := by
    have hq (q : Q) : Summable fun nq : (Fin d → ℤ) × Q ↦ if nq.2 = q then w nq.1 else 0 :=
      (Function.Injective.summable_iff (f := fun nq : (Fin d → ℤ) × Q ↦
          if nq.2 = q then w nq.1 else 0)
        (g := fun n : Fin d → ℤ ↦ (n, q))
        (fun a b h ↦ by simpa using h)
        (fun x hx ↦ ite_eq_right_iff.mpr fun hq ↦ absurd ⟨x.1, Prod.ext rfl hq.symm⟩ hx)).mp
        (by simpa [Function.comp_def, w] using summable_prod_inv_two_pi_abs_sq d)
    have hsum := summable_sum (s := (Finset.univ : Finset Q))
      (f := fun (q : Q) (nq : (Fin d → ℤ) × Q) ↦ if nq.2 = q then w nq.1 else 0)
      fun q _ ↦ hq q
    refine hsum.congr fun nq ↦ ?_
    simp
  have hs_series : Summable fun nq : (Fin d → ℤ) × Q ↦
      smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2 := by
    refine summable_of_summable_seminorm (SmoothTorusFin.withSeminorms ℂ) fun m ↦ ?_
    obtain ⟨C, _, hC⟩ := hcoeff_bd m
    refine Summable.of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (fun nq ↦ ?_)
      (hw_pair.mul_left C)
    rw [map_smul_eq_mul]
    calc ‖smoothTorusFourierCoeff nq.1 nq.2 g‖ *
          SmoothTorusFin.seminorm ℂ d Q m (fourierModeSmoothAt nq.1 nq.2)
        ≤ ‖smoothTorusFourierCoeff nq.1 nq.2 g‖ *
            (2 * Real.pi * ∑ i : Fin d, |(nq.1 i : ℝ)|) ^ m :=
          mul_le_mul_of_nonneg_left (seminorm_fourierModeSmoothAt_le nq.1 nq.2 m) (norm_nonneg _)
      _ ≤ C * w nq.1 := hC nq.2 nq.1
  have hsum_eq : (∑' nq : (Fin d → ℤ) × Q,
      smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2) = g := by
    apply SmoothTorusFin.ext; intro z q
    let S : SmoothTorusFin d Q := ∑' nq : (Fin d → ℤ) × Q,
      smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2
    let ev : SmoothTorusFin d Q →L[ℂ] ℂ :=
      ⟨{ toFun := fun h ↦ h.toFun z q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
        SmoothTorusFin.continuous_eval z q⟩
    have hS_pt := ev.hasSum hs_series.hasSum
    obtain ⟨C₀, _, hC₀⟩ := hcoeff_bd 0
    have hfc_sum : Summable fun n : Fin d → ℤ ↦ smoothTorusFourierCoeff n q g := by
      refine Summable.of_norm_bounded ((summable_prod_inv_two_pi_abs_sq d).mul_left C₀) fun n ↦ ?_
      simpa [w] using hC₀ q n
    have hpt_g := hasPointwiseSum_torusIntegral_of_summable (g.smooth' q)
      (fun z' k' ↦ g.periodic' z' k' q) hfc_sum z
    let e : ((Fin d → ℤ) × Q) ≃ Q × (Fin d → ℤ) := Equiv.prodComm _ _
    have hg_pt : HasSum (fun nq : (Fin d → ℤ) × Q ↦
        ev (smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2))
        (g.toFun z q) := by
      refine e.symm.hasSum_iff.mp ?_
      have hsub : ∀ q' : Q, HasSum (fun n : Fin d → ℤ ↦
          ev (smoothTorusFourierCoeff n q' g • fourierModeSmoothAt n q'))
          (if q' = q then g.toFun z q else 0) := fun q' ↦ by
        by_cases hqq : q' = q
        · subst hqq
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          refine hpt_g.congr_fun fun n ↦ ?_
          simp [ev, smoothTorusFourierCoeff]
        · have hzero : (fun n : Fin d → ℤ ↦
              ev (smoothTorusFourierCoeff n q' g • fourierModeSmoothAt n q')) = fun _ ↦ 0 :=
            funext fun n ↦ by
              simp [ev, fourierModeSmoothAt_toFun, Ne.symm hqq]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqq, hzero]
          exact hasSum_zero
      let sigEquiv : ((q' : Q) × (Fin d → ℤ)) ≃ Q × (Fin d → ℤ) :=
        Equiv.sigmaEquivProd Q (Fin d → ℤ)
      have htop : HasSum (fun q' : Q ↦ if q' = q then g.toFun z q else 0) (g.toFun z q) := by
        simpa using hasSum_ite_eq q (g.toFun z q)
      have hs_all : Summable fun s : (q' : Q) × (Fin d → ℤ) ↦
          ev (smoothTorusFourierCoeff s.2 s.1 g • fourierModeSmoothAt s.2 s.1) :=
        (sigEquiv.summable_iff (f := fun p : Q × (Fin d → ℤ) ↦
          ev (smoothTorusFourierCoeff p.2 p.1 g • fourierModeSmoothAt p.2 p.1))).mpr
          ((e.symm.summable_iff (f := fun nq : (Fin d → ℤ) × Q ↦
            ev (smoothTorusFourierCoeff nq.1 nq.2 g • fourierModeSmoothAt nq.1 nq.2))).mpr
            (hs_series.map ev.toLinearMap ev.continuous))
      exact sigEquiv.hasSum_iff.mp (HasSum.sigma_of_hasSum htop hsub hs_all)
    exact hS_pt.unique hg_pt
  have hs := hs_series.hasSum
  rwa [hsum_eq] at hs

end SmoothTorusFourier

end PaperLib.PeriodicSchauder
