/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierCutoffs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Calculus.MalgrangeDivision.FourierDivision
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Finite-Regularity Quantitative Malgrange Division on `ℝ × E`

This module establishes a quantitative finite-regularity version of Malgrange's Fourier-series
division by real monic Weierstrass polynomials `weierstrassPolyReal k t a`, designed to supply
the shell-by-shell estimates in smooth/flat division without needing `ContDiff ℝ ∞` on cutoffs.

For fixed degree `k : ℕ`, target regularity `m : ℕ`, and parameter radius `R : ℝ`, there exist an
input derivative order `M : ℕ` and constant `B ≥ 0` (independent of the input function `f` and
ambient norm bound `A`) such that every `f : ℝ × E → ℝ` of class `C^M` supported in `|t| ≤ 3/4`
with uniform `C^M` bound `A` admits globally `C^m` quotient `Q` and remainder coefficients
`R_rem j` satisfying:
1. global `C^m` norm bounds `≤ B * A`;
2. exact Weierstrass division `f (t, x) = weierstrassPolyReal k t a * Q (t, x, a) + ∑ j, ...` on
   `t ∈ [-1, 1]`, `‖a‖ ≤ R`;
3. zero-slice preservation: if `f (t, x) = 0` for all `t`, then `Q (t, x, a) = 0` and
   `R_rem j (x, a) = 0` for all `t, a, j`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MalgrangeDivision.exists_finiteReg_fourier_division`: quantitative finite-regularity Weierstrass
  division with zero-slice preservation.
* `MalgrangeDivision.finiteReg_fourier_division_degree_one_witness`: degree-1 non-trivial witness.
* `MalgrangeDivision.finiteReg_fourier_division_quadratic_witness`: degree-2 non-trivial witness
  exercising `C^2` regularity, remainder evaluation at `t = ±1/2`, and zero-slice vanishing.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace MalgrangeDivision

private def partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × E → ℝ) (q : ℝ × E) : ℝ :=
  fderiv ℝ g q (1, 0)

private lemma contDiff_partialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {g : ℝ × E → ℝ} (hg : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) g) :
    ContDiff ℝ (n : ℕ∞ω) (partialT g) :=
  (hg.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma norm_iteratedFDeriv_partialT_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {g : ℝ × E → ℝ} (hg : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) g)
    {d : ℕ} (hd : d ≤ n) (y : ℝ × E) :
    ‖iteratedFDeriv ℝ d (partialT g) y‖ ≤ ‖iteratedFDeriv ℝ (d + 1) g y‖ := by
  let v : ℝ × E := (1, 0)
  let ev : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hv_norm : ‖v‖ = 1 := by
    simp [v, Prod.norm_def]
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    calc ‖ev L‖ = ‖L v‖ := rfl
      _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ = 1 * ‖L‖ := by rw [hv_norm, mul_one, one_mul]
  have hfd : ContDiff ℝ (n : ℕ∞ω) (fderiv ℝ g) := hg.fderiv_right (by norm_cast)
  have hfd_at : ContDiffAt ℝ d (fderiv ℝ g) y :=
    (hfd.of_le (by exact_mod_cast hd)).contDiffAt
  have hcomp : partialT g = ev ∘ fderiv ℝ g := rfl
  rw [hcomp, ev.iteratedFDeriv_comp_left hfd_at le_rfl]
  calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ d (fderiv ℝ g) y)‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ d (fderiv ℝ g) y‖ :=
        ev.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ d (fderiv ℝ g) y‖ :=
        mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (d + 1) g y‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

private lemma partialT_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → ℝ} (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → g (t, x) = 0)
    (t : ℝ) (x : E) (ht : 3 / 4 < |t|) :
    partialT g (t, x) = 0 := by
  let U : Set (ℝ × E) := {q | 3 / 4 < |q.1|}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hev : g =ᶠ[𝓝 (t, x)] 0 := by
    filter_upwards [hU.mem_nhds ht] with q hq
    exact hsupp q.1 q.2 hq
  simp [partialT, hev.fderiv_eq]

private lemma partialT_iter_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℕ) : ∀ (m : ℕ) {f : ℝ × E → ℝ} {A : ℝ},
    ContDiff ℝ ((m + K : ℕ) : ℕ∞ω) f →
    (∀ (t : ℝ) (x : E), 3 / 4 < |t| → f (t, x) = 0) →
    (∀ i ≤ m + K, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ i f y‖ ≤ A) →
    ContDiff ℝ (m : ℕ∞ω) (partialT^[K] f) ∧
      (∀ (t : ℝ) (x : E), 3 / 4 < |t| → (partialT^[K] f) (t, x) = 0) ∧
      (∀ d ≤ m, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ d (partialT^[K] f) y‖ ≤ A) := by
  induction K with
  | zero =>
    intro m f A hf hsupp hA
    exact ⟨by simpa using hf, hsupp, fun i hi y ↦ hA i hi y⟩
  | succ K ih =>
    intro m f A hf hsupp hA
    have hf' : ContDiff ℝ (((m + 1) + K : ℕ) : ℕ∞ω) f := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 K] using hf
    have hA' : ∀ i ≤ (m + 1) + K, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ i f y‖ ≤ A := by
      intro i hi y
      exact hA i (by omega) y
    obtain ⟨hcd, hvan, hbd⟩ := ih (m + 1) hf' hsupp hA'
    rw [Function.iterate_succ_apply']
    refine ⟨contDiff_partialT hcd, partialT_vanish hvan, fun d hd y ↦ ?_⟩
    exact (norm_iteratedFDeriv_partialT_le hcd hd y).trans (hbd (d + 1) (by omega) y)

private lemma summable_one_add_abs_inv_sq :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|)⁻¹ ^ 2) := by
  have hnat : Summable (fun n : ℕ ↦ (1 + |((n : ℤ) : ℝ)|)⁻¹ ^ 2) := by
    have h0 := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h0.congr fun n ↦ ?_
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Int.cast_natCast, abs_of_nonneg hn, one_div]
    rw [abs_of_nonneg (by linarith),
      show ((n : ℝ) + 1) ^ (2 : ℝ) = (1 + (n : ℝ)) ^ 2 by norm_cast; ring, inv_pow]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun n ↦ ?_⟩
  simp

private lemma fourierCoeffOn_slice_smooth_and_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {g : ℝ × E → ℝ} {A : ℝ}
    (hg : ContDiff ℝ (m : ℕ∞ω) g)
    (hA : ∀ d ≤ m, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ d g y‖ ≤ A) (n : ℤ) :
    ContDiff ℝ (m : ℕ∞ω) (fun x : E ↦
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (g (t, x) : ℂ)) n) ∧
    (∀ d ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ d (fun x' : E ↦
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (g (t, x') : ℂ)) n) x‖ ≤ A) := by
  let hab : (-1 : ℝ) < 1 := by norm_num
  let F : ℝ → E → ℂ := fun t x ↦
    Complex.exp (Real.pi * Complex.I * (-n : ℤ) * (t : ℂ)) * (g (t, x) : ℂ)
  have hF_joint : ContDiff ℝ (m : ℕ∞ω) (fun q : ℝ × E ↦ F q.1 q.2) := by
    have hlin : ContDiff ℝ ∞ (fun q : ℝ × E ↦ Real.pi * Complex.I * (-n : ℤ) * (q.1 : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    exact ((contDiff_exp (𝕜 := ℂ).restrict_scalars ℝ).comp hlin |>.of_le (by simp)).mul
      (Complex.ofRealCLM.contDiff.comp hg)
  have hu : ∀ᵐ t ∂volume.restrict (Ι (-1 : ℝ) 1), ContDiff ℝ m (F t) :=
    Eventually.of_forall fun t ↦ hF_joint.comp (contDiff_const.prodMk contDiff_id)
  have hmeas : ∀ k ≤ m, ∀ x : E,
      AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (F t) x) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    fun k hk x ↦ ((_root_.ContDiff.continuous_iteratedFDeriv_prod_right hF_joint k
      (by exact_mod_cast hk)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hb : ∀ k ≤ m, IntervalIntegrable (fun _ : ℝ ↦ A) volume (-1) 1 :=
    fun _ _ ↦ intervalIntegrable_const
  have hub_all : ∀ k ≤ m, ∀ (t : ℝ) (x : E),
      ‖iteratedFDeriv ℝ k (F t) x‖ ≤ A := fun k hk t x ↦ by
    let c : ℂ := Complex.exp (Real.pi * Complex.I * (-n : ℤ) * (t : ℂ))
    let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
    have hM_norm : ‖M‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ c).trans ?_
      have hre : (Real.pi * Complex.I * (-n : ℤ) * (t : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hgx : ContDiffAt ℝ k (fun x' : E ↦ (g (t, x') : ℂ)) x :=
      ((Complex.ofRealCLM.contDiff.comp
        (hg.comp (contDiff_const.prodMk contDiff_id))).of_le (by exact_mod_cast hk)).contDiffAt
    have heq_f : F t = M ∘ fun x' ↦ (g (t, x') : ℂ) := funext fun _ ↦ rfl
    rw [heq_f, M.iteratedFDeriv_comp_left hgx le_rfl]
    refine (M.norm_compContinuousMultilinearMap_le _).trans ?_
    have h_ofReal : ‖iteratedFDeriv ℝ k (fun x' : E ↦ (g (t, x') : ℂ)) x‖ =
        ‖iteratedFDeriv ℝ k (fun x' : E ↦ g (t, x')) x‖ := by
      change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ fun x' : E ↦ g (t, x')) x‖ = _
      exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        (((hg.comp (contDiff_const.prodMk contDiff_id)).of_le
          (by exact_mod_cast hk)).contDiffAt) le_rfl
    rw [h_ofReal]
    calc ‖M‖ * ‖iteratedFDeriv ℝ k (fun x' : E ↦ g (t, x')) x‖
        ≤ 1 * ‖iteratedFDeriv ℝ k (fun x' : E ↦ g (t, x')) x‖ :=
          mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ k (fun x' : E ↦ g (t, x')) x‖ := one_mul _
      _ ≤ ‖iteratedFDeriv ℝ k g (t, x)‖ :=
          hg.contDiffAt.norm_iteratedFDeriv_prod_right_le k (by exact_mod_cast hk)
      _ ≤ A := hA k hk (t, x)
  have hub : ∀ k ≤ m, ∀ᵐ t ∂volume.restrict (Ι (-1 : ℝ) 1), ∀ x : E,
      ‖iteratedFDeriv ℝ k (F t) x‖ ≤ A := fun k hk ↦ Eventually.of_forall (hub_all k hk)
  have hcd_int : ContDiff ℝ (m : ℕ∞ω) (fun x : E ↦ ∫ t in (-1 : ℝ)..1, F t x) :=
    TauCeti.contDiff_intervalIntegral hu hmeas hb hub
  have hfc_eq (x : E) :
      fourierCoeffOn hab (fun t ↦ (g (t, x) : ℂ)) n =
        (1 / 2 : ℝ) • ∫ t in (-1 : ℝ)..1, F t x := by
    rw [fourierCoeffOn_eq_integral]
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    simp only [h2, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply]
    simp only [F]
    congr 2
    push_cast
    field_simp
    ring
  have hfn_eq : (fun x : E ↦ fourierCoeffOn hab (fun t ↦ (g (t, x) : ℂ)) n) =
      fun x : E ↦ (1 / 2 : ℝ) • ∫ t in (-1 : ℝ)..1, F t x := funext hfc_eq
  refine ⟨?_, fun d hd x ↦ ?_⟩
  · rw [hfn_eq]
    exact (contDiff_const (c := (1 / 2 : ℝ))).smul hcd_int
  · rw [hfn_eq]
    change ‖iteratedFDeriv ℝ d ((1 / 2 : ℝ) • fun x' : E ↦ ∫ t in (-1 : ℝ)..1, F t x') x‖ ≤ A
    rw [iteratedFDeriv_const_smul_apply ((hcd_int.of_le (by exact_mod_cast hd)).contDiffAt),
      norm_smul, Real.norm_of_nonneg (by norm_num),
      TauCeti.iteratedFDeriv_intervalIntegral hu hmeas hb hub hd]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := A) (f := fun t ↦ iteratedFDeriv ℝ d (F t) x) (fun t _ ↦ hub_all d hd t x)
    have hdist : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
    rw [hdist] at hnorm
    linarith

private lemma fourierCoeffOn_partialT_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ × E → ℝ} (hg : ContDiff ℝ (1 : ℕ∞ω) g)
    (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → g (t, x) = 0)
    {n : ℤ} (hn : n ≠ 0) (x : E) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (g (t, x) : ℂ)) n =
      (Real.pi * Complex.I * n)⁻¹ *
        fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (partialT g (t, x) : ℂ)) n := by
  let hab : (-1 : ℝ) < 1 := by norm_num
  have hderiv : ∀ t ∈ [[-1, 1]], HasDerivAt (fun s : ℝ ↦ (g (s, x) : ℂ))
      (partialT g (t, x) : ℂ) t := by
    intro t _
    have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hgd : HasFDerivAt g (fderiv ℝ g (t, x)) (t, x) :=
      (hg.differentiable (by simp) (t, x)).hasFDerivAt
    have hreal : HasDerivAt (fun s : ℝ ↦ g (s, x)) (partialT g (t, x)) t := by
      simpa [partialT, Function.comp_def] using hgd.comp_hasDerivAt t hp
    exact hreal.ofReal_comp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (partialT g (t, x) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp ((contDiff_partialT (n := 0) hg).continuous.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable (-1) 1
  have hibp := fourierCoeffOn_of_hasDerivAt hab hn hderiv hint
  have hg_pos1 : g (1, x) = 0 := hsupp 1 x (by norm_num)
  have hg_neg1 : g (-1, x) = 0 := hsupp (-1) x (by norm_num)
  rw [hibp, hg_pos1, hg_neg1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simp only [Complex.ofReal_zero, sub_self, mul_zero, zero_sub]
  field_simp [hpi, Complex.I_ne_zero, hnC]
  push_cast
  ring

private lemma fourierCoeffOn_partialT_iter {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℤ} (hn : n ≠ 0) (x : E) :
    ∀ (K : ℕ) {f : ℝ × E → ℝ}, ContDiff ℝ (K : ℕ∞ω) f →
      (∀ (t : ℝ) (x' : E), 3 / 4 < |t| → f (t, x') = 0) →
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun t ↦ (f (t, x) : ℂ)) n =
        (Real.pi * Complex.I * n)⁻¹ ^ K *
          fourierCoeffOn (by norm_num : (-1 : ℝ) < 1)
            (fun t ↦ ((partialT^[K] f) (t, x) : ℂ)) n := by
  intro K
  induction K with
  | zero =>
    intro f _ _
    simp
  | succ K ih =>
    intro f hf hsupp
    have hf1 : ContDiff ℝ (1 : ℕ∞ω) f :=
      hf.of_le (by exact_mod_cast Nat.succ_pos K)
    have hf_step : ContDiff ℝ (K : ℕ∞ω) (partialT f) :=
      contDiff_partialT (n := K) (by simpa only [Nat.cast_add, Nat.cast_one] using hf)
    have hvan_step : ∀ (t : ℝ) (x' : E), 3 / 4 < |t| → partialT f (t, x') = 0 :=
      partialT_vanish hsupp
    rw [fourierCoeffOn_partialT_step hf1 hsupp hn x, ih hf_step hvan_step,
      Function.iterate_succ_apply, pow_succ]
    ring

private lemma finiteReg_fourier_division_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {q : ℤ → ℝ × (Fin k → ℝ) → ℂ} {r : ℤ → Fin k → (Fin k → ℝ) → ℂ}
    (hq_cd : ∀ n, ContDiff ℝ ∞ (q n)) (hr_cd : ∀ n j, ContDiff ℝ ∞ (r n j))
    (m p : ℕ) {C : ℝ} (hC0 : 0 ≤ C)
    (hpC : ∀ n : ℤ,
      (∀ d ≤ m, ∀ x : ℝ × (Fin k → ℝ), ‖iteratedFDeriv ℝ d (q n) x‖ ≤ C * (1 + |(n : ℝ)|) ^ p) ∧
      (∀ j, ∀ d ≤ m, ∀ a : Fin k → ℝ, ‖iteratedFDeriv ℝ d (r n j) a‖ ≤ C * (1 + |(n : ℝ)|) ^ p))
    {f : ℝ × E → ℝ} {A : ℝ}
    (hf : ContDiff ℝ ((m + (p + 2) : ℕ) : ℕ∞ω) f)
    (hsupp : ∀ (t : ℝ) (x : E), 3 / 4 < |t| → f (t, x) = 0)
    (hA : ∀ i ≤ m + (p + 2), ∀ y : ℝ × E, ‖iteratedFDeriv ℝ i f y‖ ≤ A) :
    let hab : (-1 : ℝ) < 1 := by norm_num
    let c : ℤ → E → ℂ := fun n x ↦ fourierCoeffOn hab (fun t ↦ (f (t, x) : ℂ)) n
    let Q : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ ∑' n : ℤ, (c n y.2.1 * q n (y.1, y.2.2)).re
    let R_rem : Fin k → E × (Fin k → ℝ) → ℝ :=
      fun j z ↦ ∑' n : ℤ, (c n z.1 * r n j z.2).re
    ContDiff ℝ (m : ℕ∞ω) Q ∧
      (∀ j, ContDiff ℝ (m : ℕ∞ω) (R_rem j)) ∧
      (∀ d ≤ m, ∀ y : ℝ × E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ d Q y‖ ≤
          ((2 : ℝ) ^ m * C * ∑' n : ℤ, (1 + |(n : ℝ)|)⁻¹ ^ 2) * A) ∧
      (∀ j, ∀ d ≤ m, ∀ z : E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ d (R_rem j) z‖ ≤
          ((2 : ℝ) ^ m * C * ∑' n : ℤ, (1 + |(n : ℝ)|)⁻¹ ^ 2) * A) ∧
      (∀ n : ℤ, ∀ d ≤ m, ∀ x : E,
        (1 + |(n : ℝ)|) ^ (p + 2) * ‖iteratedFDeriv ℝ d (c n) x‖ ≤ A) := by
  let K : ℕ := p + 2
  let S₂ : ℝ := ∑' n : ℤ, (1 + |(n : ℝ)|)⁻¹ ^ 2
  let B : ℝ := (2 : ℝ) ^ m * C * S₂
  have hA0 : 0 ≤ A := (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans (hA 0 (Nat.zero_le _) 0)
  let hab : (-1 : ℝ) < 1 := by norm_num
  let c : ℤ → E → ℂ := fun n x ↦
    fourierCoeffOn hab (fun t ↦ (f (t, x) : ℂ)) n
  have hbase_cd : ContDiff ℝ (m : ℕ∞ω) f := hf.of_le (by exact_mod_cast Nat.le_add_right m K)
  have hbase_A : ∀ d ≤ m, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ d f y‖ ≤ A :=
    fun d hd y ↦ hA d (hd.trans (Nat.le_add_right m K)) y
  have hK_props := partialT_iter_props K m hf hsupp hA
  have hc_cd_bd : ∀ n : ℤ, ContDiff ℝ (m : ℕ∞ω) (c n) ∧
      (∀ d ≤ m, ∀ x : E, (1 + |(n : ℝ)|) ^ K * ‖iteratedFDeriv ℝ d (c n) x‖ ≤ A) := by
    intro n
    have h0 := fourierCoeffOn_slice_smooth_and_bound hbase_cd hbase_A n
    refine ⟨h0.1, fun d hd x ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn
      simpa using h0.2 d hd x
    · let a_sc : ℂ := (Real.pi * Complex.I * n)⁻¹ ^ K
      let M_clm : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a_sc
      let cK : E → ℂ := fun x' ↦
        fourierCoeffOn hab (fun t ↦ ((partialT^[K] f) (t, x') : ℂ)) n
      have hcK := fourierCoeffOn_slice_smooth_and_bound hK_props.1 hK_props.2.2 n
      have hfn : c n = M_clm ∘ cK := by
        ext x'
        exact fourierCoeffOn_partialT_iter hn x' K
          (hf.of_le (by exact_mod_cast Nat.le_add_left K m)) hsupp
      have hcKd : ContDiffAt ℝ d cK x := (hcK.1.of_le (by exact_mod_cast hd)).contDiffAt
      rw [hfn, M_clm.iteratedFDeriv_comp_left hcKd le_rfl]
      have hM_norm : ‖M_clm‖ ≤ (Real.pi * |(n : ℝ)|)⁻¹ ^ K := by
        refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ a_sc).trans_eq ?_
        have hden : ‖Real.pi * Complex.I * (n : ℂ)‖ = Real.pi * |(n : ℝ)| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
        dsimp [a_sc]
        rw [norm_pow, norm_inv, hden]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        simpa using (show (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) by exact_mod_cast Int.one_le_abs hn)
      have hratio : (1 + |(n : ℝ)|) / (Real.pi * |(n : ℝ)|) ≤ 1 := by
        have hpi2 : 2 ≤ Real.pi := by linarith [Real.two_le_pi]
        rw [div_le_one (mul_pos Real.pi_pos (by linarith))]
        nlinarith
      have hpow_le : (1 + |(n : ℝ)|) ^ K * (Real.pi * |(n : ℝ)|)⁻¹ ^ K ≤ 1 := by
        rw [← mul_pow, ← div_eq_mul_inv]
        exact pow_le_one₀ (by positivity) hratio
      have hle_iter : ‖M_clm.compContinuousMultilinearMap (iteratedFDeriv ℝ d cK x)‖ ≤
          (Real.pi * |(n : ℝ)|)⁻¹ ^ K * A :=
        (M_clm.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul hM_norm (hcK.2 d hd x) (norm_nonneg _) (by positivity))
      calc (1 + |(n : ℝ)|) ^ K * ‖M_clm.compContinuousMultilinearMap (iteratedFDeriv ℝ d cK x)‖
          ≤ (1 + |(n : ℝ)|) ^ K * ((Real.pi * |(n : ℝ)|)⁻¹ ^ K * A) :=
            mul_le_mul_of_nonneg_left hle_iter (by positivity)
        _ = ((1 + |(n : ℝ)|) ^ K * (Real.pi * |(n : ℝ)|)⁻¹ ^ K) * A := by ring
        _ ≤ 1 * A := mul_le_mul_of_nonneg_right hpow_le hA0
        _ = A := one_mul _
  have hS_pos (n : ℤ) : 0 < 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  let proj_x : ℝ × E × (Fin k → ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E (Fin k → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ)))
  let proj_ta : ℝ × E × (Fin k → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ (E × (Fin k → ℝ)))
      ((ContinuousLinearMap.snd ℝ E (Fin k → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × (Fin k → ℝ))))
  have hproj_x_norm : ‖proj_x‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      simpa [proj_x, one_mul] using (norm_fst_le y.2).trans (norm_snd_le y)
  have hproj_ta_norm : ‖proj_ta‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      change max ‖y.1‖ ‖y.2.2‖ ≤ 1 * max ‖y.1‖ (max ‖y.2.1‖ ‖y.2.2‖)
      rw [one_mul]
      exact max_le (le_max_left _ _) ((norm_snd_le y.2).trans (le_max_right _ _))
  let Qn : ℤ → ℝ × E × (Fin k → ℝ) → ℝ := fun n y ↦ (c n y.2.1 * q n (y.1, y.2.2)).re
  let Q : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ ∑' n : ℤ, Qn n y
  let Rnj : Fin k → ℤ → E × (Fin k → ℝ) → ℝ := fun j n z ↦ (c n z.1 * r n j z.2).re
  let R_rem : Fin k → E × (Fin k → ℝ) → ℝ := fun j z ↦ ∑' n : ℤ, Rnj j n z
  let Bmul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hBmul_norm : ‖Bmul‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖ContinuousLinearMap.mul ℝ ℂ z‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ z
  have hQn_cd : ∀ n : ℤ, ContDiff ℝ (m : ℕ∞ω) (Qn n) := fun n ↦ by
    have hc_cd : ContDiff ℝ (m : ℕ∞ω) (fun y : ℝ × E × (Fin k → ℝ) ↦ c n (proj_x y)) :=
      (hc_cd_bd n).1.comp proj_x.contDiff
    have hq_cd' : ContDiff ℝ (m : ℕ∞ω) (fun y : ℝ × E × (Fin k → ℝ) ↦ q n (proj_ta y)) :=
      ((hq_cd n).of_le (by simp)).comp proj_ta.contDiff
    exact Complex.reCLM.contDiff.comp (hc_cd.mul hq_cd')
  have hQn_bd : ∀ (d : ℕ) (n : ℤ) (y : ℝ × E × (Fin k → ℝ)), (d : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ d (Qn n) y‖ ≤ (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
    intro d n y hd
    have hd' : d ≤ m := by exact_mod_cast hd
    have hc_comp : ContDiff ℝ m (fun y' : ℝ × E × (Fin k → ℝ) ↦ c n (proj_x y')) :=
      (hc_cd_bd n).1.comp proj_x.contDiff
    have hq_comp : ContDiff ℝ m (fun y' : ℝ × E × (Fin k → ℝ) ↦ q n (proj_ta y')) :=
      ((hq_cd n).of_le (by simp)).comp proj_ta.contDiff
    have hc_bd : ∀ i ≤ m, ∀ y' : ℝ × E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ i (fun y'' ↦ c n (proj_x y'')) y'‖ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ K := by
      intro i hi y'
      change ‖iteratedFDeriv ℝ i (c n ∘ proj_x) y'‖ ≤ _
      rw [proj_x.iteratedFDeriv_comp_right (hc_cd_bd n).1 y' (by exact_mod_cast hi)]
      have hcomp_le :=
        (iteratedFDeriv ℝ i (c n) (proj_x y')).norm_compContinuousLinearMap_le
          (fun _ ↦ proj_x)
      calc ‖(iteratedFDeriv ℝ i (c n) (proj_x y')).compContinuousLinearMap (fun _ ↦ proj_x)‖
          ≤ ‖iteratedFDeriv ℝ i (c n) (proj_x y')‖ * ∏ _j : Fin i, ‖proj_x‖ := hcomp_le
        _ = ‖iteratedFDeriv ℝ i (c n) (proj_x y')‖ * ‖proj_x‖ ^ i := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ i (c n) (proj_x y')‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hproj_x_norm) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ i (c n) (proj_x y')‖ := mul_one _
        _ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ K := by
            rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hS_pos n) K), mul_comm]
            exact (hc_cd_bd n).2 i hi (proj_x y')
    have hq_bd : ∀ i ≤ m, ∀ y' : ℝ × E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ i (fun y'' ↦ q n (proj_ta y'')) y'‖ ≤ C * (1 + |(n : ℝ)|) ^ p := by
      intro i hi y'
      have hq_cd_m : ContDiff ℝ (m : ℕ∞ω) (q n) := (hq_cd n).of_le (by simp)
      change ‖iteratedFDeriv ℝ i (q n ∘ proj_ta) y'‖ ≤ _
      rw [proj_ta.iteratedFDeriv_comp_right hq_cd_m y' (by exact_mod_cast hi)]
      have hcomp_le :=
        (iteratedFDeriv ℝ i (q n) (proj_ta y')).norm_compContinuousLinearMap_le
          (fun _ ↦ proj_ta)
      calc ‖(iteratedFDeriv ℝ i (q n) (proj_ta y')).compContinuousLinearMap (fun _ ↦ proj_ta)‖
          ≤ ‖iteratedFDeriv ℝ i (q n) (proj_ta y')‖ * ∏ _j : Fin i, ‖proj_ta‖ := hcomp_le
        _ = ‖iteratedFDeriv ℝ i (q n) (proj_ta y')‖ * ‖proj_ta‖ ^ i := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ i (q n) (proj_ta y')‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hproj_ta_norm) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ i (q n) (proj_ta y')‖ := mul_one _
        _ ≤ C * (1 + |(n : ℝ)|) ^ p := (hpC n).1 i hi (proj_ta y')
    have hprod_bd := Bmul.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hBmul_norm hc_comp hq_comp
      hc_bd hq_bd hd' y
    have hre_eq : Qn n = Complex.reCLM ∘
        fun y' : ℝ × E × (Fin k → ℝ) ↦ Bmul (c n (proj_x y')) (q n (proj_ta y')) :=
      funext fun _ ↦ rfl
    have hmul_at : ContDiffAt ℝ d
        (fun y' : ℝ × E × (Fin k → ℝ) ↦ Bmul (c n (proj_x y')) (q n (proj_ta y'))) y :=
      (hc_comp.mul hq_comp).of_le (by exact_mod_cast hd') |>.contDiffAt
    rw [hre_eq, Complex.reCLM.iteratedFDeriv_comp_left hmul_at le_rfl]
    have hre_norm : ‖Complex.reCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      simpa [one_mul] using Complex.abs_re_le_norm z
    refine ((Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul_of_nonneg_right hre_norm (norm_nonneg _)).trans_eq (one_mul _))).trans
      (hprod_bd.trans ?_)
    have h2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hd'
    have hS_pow : (1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p = (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
      have hsne : 1 + |(n : ℝ)| ≠ 0 := (hS_pos n).ne'
      dsimp only [K]
      rw [pow_add, inv_pow, inv_pow]
      field_simp [hsne]
    calc (2 : ℝ) ^ d * (A * (1 + |(n : ℝ)|)⁻¹ ^ K * (C * (1 + |(n : ℝ)|) ^ p))
        = (2 : ℝ) ^ d * C * A * ((1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p) := by ring
      _ = (2 : ℝ) ^ d * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by rw [hS_pow]
      _ ≤ (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by gcongr
  let proj_zx : E × (Fin k → ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (Fin k → ℝ)
  let proj_za : E × (Fin k → ℝ) →L[ℝ] Fin k → ℝ := ContinuousLinearMap.snd ℝ E (Fin k → ℝ)
  have hproj_zx_norm : ‖proj_zx‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [proj_zx, one_mul] using norm_fst_le z
  have hproj_za_norm : ‖proj_za‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [proj_za, one_mul] using norm_snd_le z
  have hRnj_cd : ∀ (j : Fin k) (n : ℤ), ContDiff ℝ (m : ℕ∞ω) (Rnj j n) := fun j n ↦ by
    have hc_cd : ContDiff ℝ (m : ℕ∞ω) (fun z : E × (Fin k → ℝ) ↦ c n (proj_zx z)) :=
      (hc_cd_bd n).1.comp proj_zx.contDiff
    have hr_cd' : ContDiff ℝ (m : ℕ∞ω) (fun z : E × (Fin k → ℝ) ↦ r n j (proj_za z)) :=
      ((hr_cd n j).of_le (by simp)).comp proj_za.contDiff
    exact Complex.reCLM.contDiff.comp (hc_cd.mul hr_cd')
  have hRnj_bd : ∀ (j : Fin k) (d : ℕ) (n : ℤ) (z : E × (Fin k → ℝ)), (d : ℕ∞) ≤ m →
      ‖iteratedFDeriv ℝ d (Rnj j n) z‖ ≤ (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
    intro j d n z hd
    have hd' : d ≤ m := by exact_mod_cast hd
    have hc_comp : ContDiff ℝ m (fun z' : E × (Fin k → ℝ) ↦ c n (proj_zx z')) :=
      (hc_cd_bd n).1.comp proj_zx.contDiff
    have hr_comp : ContDiff ℝ m (fun z' : E × (Fin k → ℝ) ↦ r n j (proj_za z')) :=
      ((hr_cd n j).of_le (by simp)).comp proj_za.contDiff
    have hc_bd : ∀ i ≤ m, ∀ z' : E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ i (fun z'' ↦ c n (proj_zx z'')) z'‖ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ K := by
      intro i hi z'
      change ‖iteratedFDeriv ℝ i (c n ∘ proj_zx) z'‖ ≤ _
      rw [proj_zx.iteratedFDeriv_comp_right (hc_cd_bd n).1 z' (by exact_mod_cast hi)]
      have hcomp_le :=
        (iteratedFDeriv ℝ i (c n) (proj_zx z')).norm_compContinuousLinearMap_le
          (fun _ ↦ proj_zx)
      calc ‖(iteratedFDeriv ℝ i (c n) (proj_zx z')).compContinuousLinearMap (fun _ ↦ proj_zx)‖
          ≤ ‖iteratedFDeriv ℝ i (c n) (proj_zx z')‖ * ∏ _j : Fin i, ‖proj_zx‖ := hcomp_le
        _ = ‖iteratedFDeriv ℝ i (c n) (proj_zx z')‖ * ‖proj_zx‖ ^ i := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ i (c n) (proj_zx z')‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hproj_zx_norm) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ i (c n) (proj_zx z')‖ := mul_one _
        _ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ K := by
            rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hS_pos n) K), mul_comm]
            exact (hc_cd_bd n).2 i hi (proj_zx z')
    have hr_bd : ∀ i ≤ m, ∀ z' : E × (Fin k → ℝ),
        ‖iteratedFDeriv ℝ i (fun z'' ↦ r n j (proj_za z'')) z'‖ ≤ C * (1 + |(n : ℝ)|) ^ p := by
      intro i hi z'
      have hr_cd_m : ContDiff ℝ (m : ℕ∞ω) (r n j) := (hr_cd n j).of_le (by simp)
      change ‖iteratedFDeriv ℝ i (r n j ∘ proj_za) z'‖ ≤ _
      rw [proj_za.iteratedFDeriv_comp_right hr_cd_m z' (by exact_mod_cast hi)]
      have hcomp_le :=
        (iteratedFDeriv ℝ i (r n j) (proj_za z')).norm_compContinuousLinearMap_le
          (fun _ ↦ proj_za)
      calc ‖(iteratedFDeriv ℝ i (r n j) (proj_za z')).compContinuousLinearMap (fun _ ↦ proj_za)‖
          ≤ ‖iteratedFDeriv ℝ i (r n j) (proj_za z')‖ * ∏ _j : Fin i, ‖proj_za‖ := hcomp_le
        _ = ‖iteratedFDeriv ℝ i (r n j) (proj_za z')‖ * ‖proj_za‖ ^ i := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ‖iteratedFDeriv ℝ i (r n j) (proj_za z')‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hproj_za_norm) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ i (r n j) (proj_za z')‖ := mul_one _
        _ ≤ C * (1 + |(n : ℝ)|) ^ p := (hpC n).2 j i hi (proj_za z')
    have hprod_bd := Bmul.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hBmul_norm hc_comp hr_comp
      hc_bd hr_bd hd' z
    have hre_eq : Rnj j n = Complex.reCLM ∘
        fun z' : E × (Fin k → ℝ) ↦ Bmul (c n (proj_zx z')) (r n j (proj_za z')) :=
      funext fun _ ↦ rfl
    have hmul_at : ContDiffAt ℝ d
        (fun z' : E × (Fin k → ℝ) ↦ Bmul (c n (proj_zx z')) (r n j (proj_za z'))) z :=
      (hc_comp.mul hr_comp).of_le (by exact_mod_cast hd') |>.contDiffAt
    rw [hre_eq, Complex.reCLM.iteratedFDeriv_comp_left hmul_at le_rfl]
    have hre_norm : ‖Complex.reCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      simpa [one_mul] using Complex.abs_re_le_norm w
    refine ((Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul_of_nonneg_right hre_norm (norm_nonneg _)).trans_eq (one_mul _))).trans
      (hprod_bd.trans ?_)
    have h2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hd'
    have hS_pow : (1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p = (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
      have hsne : 1 + |(n : ℝ)| ≠ 0 := (hS_pos n).ne'
      dsimp only [K]
      rw [pow_add, inv_pow, inv_pow]
      field_simp [hsne]
    calc (2 : ℝ) ^ d * (A * (1 + |(n : ℝ)|)⁻¹ ^ K * (C * (1 + |(n : ℝ)|) ^ p))
        = (2 : ℝ) ^ d * C * A * ((1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p) := by ring
      _ = (2 : ℝ) ^ d * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by rw [hS_pow]
      _ ≤ (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by gcongr
  let v : ℕ → ℤ → ℝ := fun _ n ↦ (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2
  have hv_sum : ∀ d : ℕ, (d : ℕ∞) ≤ m → Summable (v d) := fun _ _ ↦
    summable_one_add_abs_inv_sq.mul_left _
  have hQ_cd : ContDiff ℝ (m : ℕ∞ω) Q :=
    contDiff_tsum hQn_cd hv_sum fun d n y hd ↦ hQn_bd d n y hd
  have hR_cd : ∀ j, ContDiff ℝ (m : ℕ∞ω) (R_rem j) := fun j ↦
    contDiff_tsum (hRnj_cd j) hv_sum fun d n z hd ↦ hRnj_bd j d n z hd
  refine ⟨hQ_cd, hR_cd, fun d hd y ↦ ?_, fun j d hd z ↦ ?_, fun n d hd x ↦ (hc_cd_bd n).2 d hd x⟩
  · have hd' : (d : ℕ∞) ≤ m := by exact_mod_cast hd
    rw [iteratedFDeriv_tsum_apply hQn_cd hv_sum (fun d' n' y' hd'' ↦ hQn_bd d' n' y' hd'') hd' y]
    calc ‖∑' n : ℤ, iteratedFDeriv ℝ d (Qn n) y‖
        ≤ ∑' n : ℤ, v d n := tsum_of_norm_bounded (hv_sum d hd').hasSum fun n ↦ hQn_bd d n y hd'
      _ = B * A := by
            change ∑' n : ℤ, ((2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2) = _
            rw [tsum_mul_left]
            dsimp only [B, S₂]
            ring
  · have hd' : (d : ℕ∞) ≤ m := by exact_mod_cast hd
    rw [iteratedFDeriv_tsum_apply (hRnj_cd j) hv_sum
      (fun d' n' z' hd'' ↦ hRnj_bd j d' n' z' hd'') hd' z]
    calc ‖∑' n : ℤ, iteratedFDeriv ℝ d (Rnj j n) z‖
        ≤ ∑' n : ℤ, v d n :=
          tsum_of_norm_bounded (hv_sum d hd').hasSum fun n ↦ hRnj_bd j d n z hd'
      _ = B * A := by
            change ∑' n : ℤ, ((2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2) = _
            rw [tsum_mul_left]
            dsimp only [B, S₂]
            ring

/-- **Quantitative finite-regularity Weierstrass division via Fourier modes.** For fixed degree
`k : ℕ`, target regularity `m : ℕ`, and parameter radius `R : ℝ`, there exist a required input
regularity `M : ℕ` and uniform constant `B ≥ 0` (both independent of `f` and `A`) such that any
`f : ℝ × E → ℝ` of class `C^M` vanishing for `3 / 4 < |t|` with uniform `C^M` bound `A` can be
divided as `f (t, x) = weierstrassPolyReal k t a * Q (t, x, a) + ∑ j, R_rem j (x, a) * t ^ j` on
`t ∈ [-1, 1]`, `‖a‖ ≤ R`, with globally `C^m` quotient/remainder bounded by `B * A`,
zero-slice preservation, and global `C^∞` regularity whenever `f` is `C^∞` with globally bounded
derivatives of every order. -/
theorem exists_finiteReg_fourier_division {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k m : ℕ) (R : ℝ) :
    ∃ (M : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ (f : ℝ × E → ℝ) (A : ℝ),
        ContDiff ℝ (M : ℕ∞ω) f →
        (∀ (t : ℝ) (x : E), 3 / 4 < |t| → f (t, x) = 0) →
        (∀ i ≤ M, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ i f y‖ ≤ A) →
        ∃ (Q : ℝ × E × (Fin k → ℝ) → ℝ) (R_rem : Fin k → E × (Fin k → ℝ) → ℝ),
          ContDiff ℝ (m : ℕ∞ω) Q ∧
          (∀ j, ContDiff ℝ (m : ℕ∞ω) (R_rem j)) ∧
          (∀ d ≤ m, ∀ y : ℝ × E × (Fin k → ℝ), ‖iteratedFDeriv ℝ d Q y‖ ≤ B * A) ∧
          (∀ j, ∀ d ≤ m, ∀ z : E × (Fin k → ℝ), ‖iteratedFDeriv ℝ d (R_rem j) z‖ ≤ B * A) ∧
          (∀ (t : ℝ) (x : E) (a : Fin k → ℝ),
            t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ R →
            f (t, x) = weierstrassPolyReal k t a * Q (t, x, a) +
              ∑ j : Fin k, R_rem j (x, a) * t ^ (j : ℕ)) ∧
          (∀ x : E, (∀ t : ℝ, f (t, x) = 0) →
            (∀ (t : ℝ) (a : Fin k → ℝ), Q (t, x, a) = 0) ∧
            (∀ j (a : Fin k → ℝ), R_rem j (x, a) = 0)) ∧
          (ContDiff ℝ ∞ f →
            (∀ N : ℕ, ∃ A_N : ℝ, ∀ i ≤ N, ∀ y : ℝ × E, ‖iteratedFDeriv ℝ i f y‖ ≤ A_N) →
            ContDiff ℝ ∞ Q ∧ ∀ j, ContDiff ℝ ∞ (R_rem j)) := by
  obtain ⟨q, r, hq_cd, hr_cd, hdiv, hbd⟩ := exists_fourierMode_division k R
  obtain ⟨p, C, hC0, hpC⟩ := hbd m
  let K : ℕ := p + 2
  let S₂ : ℝ := ∑' n : ℤ, (1 + |(n : ℝ)|)⁻¹ ^ 2
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  let B : ℝ := (2 : ℝ) ^ m * C * S₂
  refine ⟨m + K, B, by positivity, fun f A hf hsupp hA ↦ ?_⟩
  let hab : (-1 : ℝ) < 1 := by norm_num
  let c : ℤ → E → ℂ := fun n x ↦
    fourierCoeffOn hab (fun t ↦ (f (t, x) : ℂ)) n
  let Qn : ℤ → ℝ × E × (Fin k → ℝ) → ℝ := fun n y ↦ (c n y.2.1 * q n (y.1, y.2.2)).re
  let Q : ℝ × E × (Fin k → ℝ) → ℝ := fun y ↦ ∑' n : ℤ, Qn n y
  let Rnj : Fin k → ℤ → E × (Fin k → ℝ) → ℝ := fun j n z ↦ (c n z.1 * r n j z.2).re
  let R_rem : Fin k → E × (Fin k → ℝ) → ℝ := fun j z ↦ ∑' n : ℤ, Rnj j n z
  obtain ⟨hQ_cd, hR_cd, hQ_bd, hR_bd, hc_bd_k⟩ :=
    finiteReg_fourier_division_order hq_cd hr_cd m p hC0 hpC hf hsupp hA
  have hS_pos (n : ℤ) : 0 < 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hS_ge1 (n : ℤ) : 1 ≤ 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  let v : ℕ → ℤ → ℝ := fun _ n ↦ (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2
  have hv_sum : ∀ d : ℕ, (d : ℕ∞) ≤ m → Summable (v d) := fun _ _ ↦
    summable_one_add_abs_inv_sq.mul_left _
  have hA0 : 0 ≤ A := (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans (hA 0 (Nat.zero_le _) 0)
  have hbase_cd : ContDiff ℝ (m : ℕ∞ω) f := hf.of_le (by exact_mod_cast Nat.le_add_right m K)
  have hQn_bd0 : ∀ (n : ℤ) (y : ℝ × E × (Fin k → ℝ)), ‖Qn n y‖ ≤ v 0 n := fun n y ↦ by
    have hc0 := hc_bd_k n 0 (Nat.zero_le m) y.2.1
    rw [norm_iteratedFDeriv_zero] at hc0
    have hc_le : ‖c n y.2.1‖ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ K := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hS_pos n) K), mul_comm]
      exact hc0
    have hq0 := (hpC n).1 0 (Nat.zero_le m) (y.1, y.2.2)
    rw [norm_iteratedFDeriv_zero] at hq0
    have hS_pow : (1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p = (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
      have hsne : 1 + |(n : ℝ)| ≠ 0 := (hS_pos n).ne'
      dsimp only [K]
      rw [pow_add, inv_pow, inv_pow]
      field_simp [hsne]
    calc ‖Qn n y‖ ≤ ‖c n y.2.1 * q n (y.1, y.2.2)‖ := Complex.abs_re_le_norm _
      _ = ‖c n y.2.1‖ * ‖q n (y.1, y.2.2)‖ := norm_mul _ _
      _ ≤ (A * (1 + |(n : ℝ)|)⁻¹ ^ K) * (C * (1 + |(n : ℝ)|) ^ p) :=
            mul_le_mul hc_le hq0 (norm_nonneg _) (by positivity)
      _ = C * A * ((1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p) := by ring
      _ = C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by rw [hS_pow]
      _ ≤ (2 : ℝ) ^ m * (C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by ring
  have hRnj_bd0 : ∀ (j : Fin k) (n : ℤ) (z : E × (Fin k → ℝ)), ‖Rnj j n z‖ ≤ v 0 n := fun j n z ↦ by
    have hc0 := hc_bd_k n 0 (Nat.zero_le m) z.1
    rw [norm_iteratedFDeriv_zero] at hc0
    have hc_le : ‖c n z.1‖ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ K := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hS_pos n) K), mul_comm]
      exact hc0
    have hr0 := (hpC n).2 j 0 (Nat.zero_le m) z.2
    rw [norm_iteratedFDeriv_zero] at hr0
    have hS_pow : (1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p = (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
      have hsne : 1 + |(n : ℝ)| ≠ 0 := (hS_pos n).ne'
      dsimp only [K]
      rw [pow_add, inv_pow, inv_pow]
      field_simp [hsne]
    calc ‖Rnj j n z‖ ≤ ‖c n z.1 * r n j z.2‖ := Complex.abs_re_le_norm _
      _ = ‖c n z.1‖ * ‖r n j z.2‖ := norm_mul _ _
      _ ≤ (A * (1 + |(n : ℝ)|)⁻¹ ^ K) * (C * (1 + |(n : ℝ)|) ^ p) :=
            mul_le_mul hc_le hr0 (norm_nonneg _) (by positivity)
      _ = C * A * ((1 + |(n : ℝ)|)⁻¹ ^ K * (1 + |(n : ℝ)|) ^ p) := by ring
      _ = C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by rw [hS_pow]
      _ ≤ (2 : ℝ) ^ m * (C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = (2 : ℝ) ^ m * C * A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by ring
  refine ⟨Q, R_rem, hQ_cd, hR_cd, hQ_bd, hR_bd, ?_, ?_, ?_⟩
  · intro t x a ht ha
    have hT : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let φ : ℝ → ℂ := fun s ↦ (f (s, x) : ℂ)
    have hφ_cont : Continuous φ :=
      Complex.continuous_ofReal.comp
        (hbase_cd.continuous.comp (continuous_id.prodMk continuous_const))
    have hφ_per : φ (-1) = φ (-1 + (2 : ℝ)) := by
      have h1 : f (-1, x) = 0 := hsupp (-1) x (by norm_num)
      have h2 : f (-1 + (2 : ℝ), x) = 0 := hsupp (-1 + 2) x (by norm_num)
      simp [φ, h1, h2]
    let Φ : C(AddCircle (2 : ℝ), ℂ) :=
      ⟨AddCircle.liftIoc (2 : ℝ) (-1) φ,
        AddCircle.liftIoc_continuous hφ_per hφ_cont.continuousOn⟩
    have hcoeff (n : ℤ) : fourierCoeff Φ n = c n x := by
      change fourierCoeff (AddCircle.liftIoc (2 : ℝ) (-1) φ) n = _
      rw [fourierCoeff_liftIoc_eq]
      dsimp [c, φ]
      congr 1
      norm_num
    have hc_bd (n : ℤ) : ‖c n x‖ ≤ A * (1 + |(n : ℝ)|)⁻¹ ^ 2 := by
      have hbd0 := hc_bd_k n 0 (Nat.zero_le _) x
      rw [norm_iteratedFDeriv_zero] at hbd0
      have hle2 : (1 + |(n : ℝ)|) ^ 2 ≤ (1 + |(n : ℝ)|) ^ K :=
        pow_le_pow_right₀ (hS_ge1 n) (by dsimp [K]; omega)
      have hbd2 : (1 + |(n : ℝ)|) ^ 2 * ‖c n x‖ ≤ A :=
        (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)).trans hbd0
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (hS_pos n) 2), mul_comm]
      exact hbd2
    have hsumm : Summable (fourierCoeff Φ) := by
      refine Summable.of_norm_bounded (g := fun n : ℤ ↦ A * (1 + |(n : ℝ)|)⁻¹ ^ 2)
        (summable_one_add_abs_inv_sq.mul_left A) fun n ↦ ?_
      rw [hcoeff n]
      exact hc_bd n
    have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (t : AddCircle (2 : ℝ))
    have hΦ_val : Φ (t : AddCircle (2 : ℝ)) = φ t := by
      change AddCircle.liftIoc (2 : ℝ) (-1) φ (t : AddCircle (2 : ℝ)) = φ t
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · rw [AddCircle.liftIoc_eq_liftIco hφ_per,
          AddCircle.liftIco_coe_apply (⟨le_rfl, by norm_num⟩ : (-1 : ℝ) ∈ Set.Ico (-1) (-1 + 2))]
      · rw [AddCircle.liftIoc_coe_apply (⟨ht_gt, by linarith [ht.2]⟩ : t ∈ Set.Ioc (-1) (-1 + 2))]
    rw [hΦ_val] at hsum
    have hsum_c : HasSum (fun n : ℤ ↦ c n x * Complex.exp (Real.pi * Complex.I * n * t))
        (f (t, x) : ℂ) := by
      refine hsum.congr_fun fun n ↦ ?_
      rw [hcoeff n, smul_eq_mul, fourier_coe_apply]
      congr 1
      push_cast
      field_simp
    have hsum_q : Summable (fun n : ℤ ↦ Qn n (t, x, a)) := by
      refine .of_norm_bounded (g := fun n : ℤ ↦ v 0 n) (hv_sum 0 (by simp)) fun n ↦ ?_
      exact hQn_bd0 n (t, x, a)
    have hsum_r : ∀ j : Fin k, Summable (fun n : ℤ ↦ Rnj j n (x, a)) := fun j ↦ by
      refine .of_norm_bounded (g := fun n : ℤ ↦ v 0 n) (hv_sum 0 (by simp)) fun n ↦ ?_
      exact hRnj_bd0 j n (x, a)
    have hsum_re :
        HasSum (fun n : ℤ ↦ (c n x * Complex.exp (Real.pi * Complex.I * n * t)).re) (f (t, x)) := by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsum_c
    have hterm_eq (n : ℤ) :
        (c n x * Complex.exp (Real.pi * Complex.I * n * t)).re =
          weierstrassPolyReal k t a * Qn n (t, x, a) +
            ∑ j : Fin k, Rnj j n (x, a) * t ^ (j : ℕ) := by
      have hdiv_n := hdiv n t a ht ha
      have hmul : c n x * Complex.exp (Real.pi * Complex.I * n * t) =
          (weierstrassPolyReal k t a : ℂ) * (c n x * q n (t, a)) +
            ∑ j : Fin k, ((t ^ (j : ℕ) : ℝ) : ℂ) * (c n x * r n j a) := by
        rw [hdiv_n, mul_add, Finset.mul_sum]
        congr 1
        · rw [weierstrassPoly_ofReal]; ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast; ring
      rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.re_ofReal_mul, mul_comm]
    have hsum_rhs :
        HasSum (fun n : ℤ ↦ weierstrassPolyReal k t a * Qn n (t, x, a) +
          ∑ j : Fin k, Rnj j n (x, a) * t ^ (j : ℕ))
          (weierstrassPolyReal k t a * Q (t, x, a) +
            ∑ j : Fin k, R_rem j (x, a) * t ^ (j : ℕ)) := by
      refine (hsum_q.hasSum.mul_left _).add (hasSum_sum fun j _ ↦ (hsum_r j).hasSum.mul_right _)
    exact (hsum_re.congr_fun fun n ↦ (hterm_eq n).symm).unique hsum_rhs
  · intro x hx0
    have hc0 : ∀ n : ℤ, c n x = 0 := fun n ↦ by
      dsimp [c]
      simp [fourierCoeffOn_eq_integral, hx0]
    exact ⟨fun t a ↦ by simp [Q, Qn, hc0], fun j a ↦ by simp [R_rem, Rnj, hc0]⟩
  · intro hf_inf hbounded
    refine ⟨contDiff_infty.mpr fun N ↦ ?_, fun j ↦ contDiff_infty.mpr fun N ↦ ?_⟩
    · obtain ⟨pN, CN, hCN0, hpCN⟩ := hbd N
      obtain ⟨AN, hAN⟩ := hbounded (N + (pN + 2))
      exact (finiteReg_fourier_division_order hq_cd hr_cd N pN hCN0 hpCN
        (hf_inf.of_le (by simp)) hsupp hAN).1
    · obtain ⟨pN, CN, hCN0, hpCN⟩ := hbd N
      obtain ⟨AN, hAN⟩ := hbounded (N + (pN + 2))
      exact (finiteReg_fourier_division_order hq_cd hr_cd N pN hCN0 hpCN
        (hf_inf.of_le (by simp)) hsupp hAN).2.1 j

/-! ### 2. Concrete Non-Degenerate Witnesses -/

/-- Degree-1 quantitative finite-regularity Fourier division witness. -/
theorem finiteReg_fourier_division_degree_one_witness :
    ∃ (M : ℕ) (A B : ℝ) (f : ℝ × ℝ → ℝ) (Q : ℝ × ℝ × (Fin 1 → ℝ) → ℝ)
      (R_rem : Fin 1 → ℝ × (Fin 1 → ℝ) → ℝ),
      0 ≤ A ∧ 0 ≤ B ∧ ContDiff ℝ (M : ℕ∞ω) f ∧
      (∀ t x : ℝ, 3 / 4 < |t| → f (t, x) = 0) ∧
      (∀ i ≤ M, ∀ y : ℝ × ℝ, ‖iteratedFDeriv ℝ i f y‖ ≤ A) ∧
      ContDiff ℝ 1 Q ∧ ContDiff ℝ 1 (R_rem 0) ∧
      (∀ d ≤ 1, ∀ y : ℝ × ℝ × (Fin 1 → ℝ), ‖iteratedFDeriv ℝ d Q y‖ ≤ B * A) ∧
      (∀ d ≤ 1, ∀ z : ℝ × (Fin 1 → ℝ), ‖iteratedFDeriv ℝ d (R_rem 0) z‖ ≤ B * A) ∧
      (∀ (t x : ℝ) (a : Fin 1 → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
        f (t, x) = weierstrassPolyReal 1 t a * Q (t, x, a) + R_rem 0 (x, a)) ∧
      f (0, 0) = 1 ∧ R_rem 0 (0, ![0]) = 1 ∧
      (∀ (t : ℝ) (a : Fin 1 → ℝ), Q (t, 1, a) = 0 ∧ R_rem 0 (1, a) = 0) := by
  obtain ⟨M, B, hB0, hdiv⟩ := exists_finiteReg_fourier_division (E := ℝ) 1 1 1
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - 4 * t ^ 2)
  let f : ℝ × ℝ → ℝ := fun q ↦ β q.1 * β q.2
  have hβ_cd : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hβ_zero {t : ℝ} (ht : 3 / 4 < |t|) : β t = 0 := by
    have hsq : (3 / 4 : ℝ) ^ 2 < t ^ 2 := by
      have : (3 / 4 : ℝ) ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith) ht
      simpa [sq_abs] using this
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hf_cd : ContDiff ℝ ∞ f :=
    (hβ_cd.comp contDiff_fst).mul (hβ_cd.comp contDiff_snd)
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 1) fun q hq ↦ ?_
    rw [mem_closedBall_zero_iff, not_le, Prod.norm_def] at hq
    rcases lt_max_iff.mp hq with h1 | h2
    · simp [f, hβ_zero (by simpa [Real.norm_eq_abs] using h1.trans_le' (by norm_num))]
    · simp [f, hβ_zero (by simpa [Real.norm_eq_abs] using h2.trans_le' (by norm_num))]
  obtain ⟨A, _, hA⟩ :=
    hf_cs.exists_bound_iteratedFDeriv_of_contDiff (n := M) (hf_cd.of_le (by simp))
  have hA0 : 0 ≤ A := (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans (hA 0 (Nat.zero_le _) 0)
  have hsupp : ∀ t x : ℝ, 3 / 4 < |t| → f (t, x) = 0 := fun t x ht ↦ by simp [f, hβ_zero ht]
  obtain ⟨Q, R_rem, hQ, hR, hQ_bd, hR_bd, hrel, hzero, _⟩ :=
    hdiv f A (hf_cd.of_le (by simp)) hsupp hA
  have hf0 : f (0, 0) = 1 := by
    simp [f, β, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  have ha0 : ‖(![0] : Fin 1 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; fin_cases j; norm_num
  have hev := hrel 0 0 ![0] (by constructor <;> norm_num) ha0
  have hR0 : R_rem 0 (0, ![0]) = 1 := by
    simpa [hf0, weierstrassPolyReal_apply] using hev.symm
  have hβ1 : β 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hslice1 : ∀ t : ℝ, f (t, 1) = 0 := fun t ↦ by simp [f, hβ1]
  exact ⟨M, A, B, f, Q, R_rem, hA0, hB0, hf_cd.of_le (by simp), hsupp, hA, hQ, hR 0,
    hQ_bd, hR_bd 0, fun t x a ht ha ↦ by simpa using hrel t x a ht ha, hf0, hR0,
    fun t a ↦ ⟨(hzero 1 hslice1).1 t a, (hzero 1 hslice1).2 0 a⟩⟩

/-- Degree-2 quantitative finite-regularity Fourier division witness at `C^2` regularity,
evaluating `R_rem` at roots `t = ±1/2` of `t^2 - 1/4` and checking zero-slice vanishing. -/
theorem finiteReg_fourier_division_quadratic_witness :
    ∃ (M : ℕ) (A B : ℝ) (f : ℝ × ℝ → ℝ) (Q : ℝ × ℝ × (Fin 2 → ℝ) → ℝ)
      (R_rem : Fin 2 → ℝ × (Fin 2 → ℝ) → ℝ),
      0 ≤ A ∧ 0 ≤ B ∧ ContDiff ℝ (M : ℕ∞ω) f ∧
      (∀ t x : ℝ, 3 / 4 < |t| → f (t, x) = 0) ∧
      (∀ i ≤ M, ∀ y : ℝ × ℝ, ‖iteratedFDeriv ℝ i f y‖ ≤ A) ∧
      ContDiff ℝ 2 Q ∧ (∀ j, ContDiff ℝ 2 (R_rem j)) ∧
      (∀ d ≤ 2, ∀ y : ℝ × ℝ × (Fin 2 → ℝ), ‖iteratedFDeriv ℝ d Q y‖ ≤ B * A) ∧
      (∀ j, ∀ d ≤ 2, ∀ z : ℝ × (Fin 2 → ℝ), ‖iteratedFDeriv ℝ d (R_rem j) z‖ ≤ B * A) ∧
      (∀ (t x : ℝ) (a : Fin 2 → ℝ), t ∈ Set.Icc (-1 : ℝ) 1 → ‖a‖ ≤ 1 →
        f (t, x) = weierstrassPolyReal 2 t a * Q (t, x, a) +
          ∑ j : Fin 2, R_rem j (x, a) * t ^ (j : ℕ)) ∧
      f (0, 0) = 1 ∧
      R_rem 0 (0, ![(-1 / 4 : ℝ), 0]) = 1 ∧
      R_rem 1 (0, ![(-1 / 4 : ℝ), 0]) = 0 ∧
      (∀ (t : ℝ) (a : Fin 2 → ℝ), Q (t, 1, a) = 0 ∧ ∀ j, R_rem j (1, a) = 0) := by
  obtain ⟨M, B, hB0, hdiv⟩ := exists_finiteReg_fourier_division (E := ℝ) 2 2 1
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - 4 * t ^ 2)
  let f : ℝ × ℝ → ℝ := fun q ↦ β q.1 * β q.2
  have hβ_cd : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hβ_zero {t : ℝ} (ht : 3 / 4 < |t|) : β t = 0 := by
    have hsq : (3 / 4 : ℝ) ^ 2 < t ^ 2 := by
      have : (3 / 4 : ℝ) ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith) ht
      simpa [sq_abs] using this
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hf_cd : ContDiff ℝ ∞ f :=
    (hβ_cd.comp contDiff_fst).mul (hβ_cd.comp contDiff_snd)
  have hf_cs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 1) fun q hq ↦ ?_
    rw [mem_closedBall_zero_iff, not_le, Prod.norm_def] at hq
    rcases lt_max_iff.mp hq with h1 | h2
    · simp [f, hβ_zero (by simpa [Real.norm_eq_abs] using h1.trans_le' (by norm_num))]
    · simp [f, hβ_zero (by simpa [Real.norm_eq_abs] using h2.trans_le' (by norm_num))]
  obtain ⟨A, _, hA⟩ :=
    hf_cs.exists_bound_iteratedFDeriv_of_contDiff (n := M) (hf_cd.of_le (by simp))
  have hA0 : 0 ≤ A := (norm_nonneg (iteratedFDeriv ℝ 0 f 0)).trans (hA 0 (Nat.zero_le _) 0)
  have hsupp : ∀ t x : ℝ, 3 / 4 < |t| → f (t, x) = 0 := fun t x ht ↦ by simp [f, hβ_zero ht]
  obtain ⟨Q, R_rem, hQ, hR, hQ_bd, hR_bd, hrel, hzero, _⟩ :=
    hdiv f A (hf_cd.of_le (by simp)) hsupp hA
  let a : Fin 2 → ℝ := ![(-1 / 4 : ℝ), 0]
  have ha : ‖a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; fin_cases j <;> norm_num [a]
  have hpos := hrel (1 / 2) 0 a (by constructor <;> norm_num) ha
  have hneg := hrel (-1 / 2) 0 a (by constructor <;> norm_num) ha
  have hβ_half : β (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hβ_nhalf : β (-1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hβ_0 : β 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hf0 : f (0, 0) = 1 := by dsimp [f]; rw [hβ_0, mul_one]
  have hf_pos : f (1 / 2, 0) = 1 := by dsimp [f]; rw [hβ_half, hβ_0, mul_one]
  have hf_neg : f (-1 / 2, 0) = 1 := by dsimp [f]; rw [hβ_nhalf, hβ_0, mul_one]
  have hPpos : weierstrassPolyReal 2 (1 / 2) a = 0 := by
    simp [weierstrassPolyReal_apply, Fin.sum_univ_two, a]; norm_num
  have hPneg : weierstrassPolyReal 2 (-1 / 2) a = 0 := by
    simp [weierstrassPolyReal_apply, Fin.sum_univ_two, a]; norm_num
  rw [hf_pos, hPpos, zero_mul, zero_add, Fin.sum_univ_two] at hpos
  rw [hf_neg, hPneg, zero_mul, zero_add, Fin.sum_univ_two] at hneg
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, pow_zero, mul_one,
    pow_one] at hpos hneg
  have hβ1 : β 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hslice1 : ∀ t : ℝ, f (t, 1) = 0 := fun t ↦ by simp [f, hβ1]
  exact ⟨M, A, B, f, Q, R_rem, hA0, hB0, hf_cd.of_le (by simp), hsupp, hA, hQ, hR,
    hQ_bd, hR_bd, hrel, hf0,
    by linear_combination -(hpos + hneg) / 2,
    by linear_combination -(hpos - hneg),
    fun t a' ↦ ⟨(hzero 1 hslice1).1 t a', fun j ↦ (hzero 1 hslice1).2 j a'⟩⟩

end MalgrangeDivision
