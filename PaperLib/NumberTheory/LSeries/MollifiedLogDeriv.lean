/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.SelbergMollifierQuad

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Right-Edge Cauchy Bounds and Ordinate Selection for Selberg's Mollified Zeta Function

This module establishes the right half-plane `4 ≤ z.re` slit-plane and boundary integral bounds
together with Jensen–Borel–Carathéodory horizontal ordinate selection for Selberg's mollified zeta
function `Φ(z) = riemannZeta z * selbergMollifierPoly X δ z`.

## Main declarations

- `PaperLib.LSeries.norm_mollifiedZeta_sub_one_le_of_four_le_re`,
  `PaperLib.LSeries.mollifiedZeta_slitPlane_of_four_le_re`: proximity to `1` and slit-plane
  membership on `4 ≤ z.re`.
- `PaperLib.LSeries.abs_integral_log_norm_mollifiedZeta_five_le`,
  `PaperLib.LSeries.abs_integral_re_logDeriv_mollifiedZeta_five_le`: right-edge Littlewood bounds
  on `Re s = 5`.
- `PaperLib.LSeries.exists_good_ordinate_mollifiedZeta`: horizontal ordinate selection avoiding
  zeros on `[1 / 2, 5]` with `O((log τ) ^ 2)` logarithmic derivative bound.

## References

- A. Selberg, Arch. Math. Naturv. B **48** (1946), no. 5, 89–155, §§4–5.
-/

public section

open Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

private lemma summable_and_tsum_inv_fourth_ge_two_loc :
    (Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 4) ∧
      (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 4) ≤ 1 / 4 := by
  have htele : HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
    have h1 : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
      have ha : (k : ℝ) + 1 ≠ 0 := by positivity
      have hb : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    simp_rw [h1]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by rw [← h1 k]; positivity) 1).mpr ?_
    have hpar : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hpar]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpt : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 4 ≤
      (1 / 4 : ℝ) * ((1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := fun k ↦ by
    rw [div_mul_div_comm, one_mul]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 4 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    have h2 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    calc 4 * (((k : ℝ) + 1) * ((k : ℝ) + 2))
        ≤ ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 2) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((k : ℝ) + 2) ^ 4 := by ring
  have hdom := htele.summable.mul_left (1 / 4 : ℝ)
  have hs : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 4 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hdom
  have hle := hs.tsum_le_tsum hpt hdom
  rw [tsum_mul_left, htele.tsum_eq, mul_one] at hle
  exact ⟨hs, hle⟩

private lemma norm_riemannZeta_sub_one_le_of_four_le_re {z : ℂ} (hz : 4 ≤ z.re) :
    ‖riemannZeta z - 1‖ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) := by
  have hz1 : 1 < z.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ z) := by
    refine Summable.of_norm ?_
    refine (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hz1).summable.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, Real.rpow_neg hn.le]
  have hsplit : riemannZeta z - 1 = ∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ z := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz1, hsum.tsum_eq_zero_add]
    simp
  rw [hsplit]
  have hshift_norm : Summable (fun k : ℕ ↦ ‖(1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ z‖) :=
    (summable_nat_add_iff 1).mpr hsum.norm
  obtain ⟨hs4, htsum4⟩ := summable_and_tsum_inv_fourth_ge_two_loc
  have hpt : ∀ k : ℕ, ‖(1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ z‖ ≤
      ((1 : ℝ) / ((k : ℝ) + 2) ^ 4) * (2 : ℝ) ^ (-(z.re - 4)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcast : (((k + 1 : ℕ) : ℂ) + 1) = (((k : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
      ← Real.rpow_neg hk_pos.le]
    have hrp : ((k : ℝ) + 2) ^ (-z.re) =
        ((1 : ℝ) / ((k : ℝ) + 2) ^ 4) * ((k : ℝ) + 2) ^ (-(z.re - 4)) := by
      rw [one_div, ← Real.rpow_natCast _ 4, ← Real.rpow_neg hk_pos.le,
        ← Real.rpow_add hk_pos, Nat.cast_ofNat]
      congr 1; ring
    rw [hrp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos zero_lt_two hk2 (by linarith)) (by positivity)
  calc ‖∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ z‖
      ≤ ∑' k : ℕ, ‖(1 : ℂ) / (((k + 1 : ℕ) : ℂ) + 1) ^ z‖ := norm_tsum_le_tsum_norm hshift_norm
    _ ≤ ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 2) ^ 4) * (2 : ℝ) ^ (-(z.re - 4)) :=
        hshift_norm.tsum_le_tsum hpt (hs4.mul_right _)
    _ = (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ 4) * (2 : ℝ) ^ (-(z.re - 4)) := tsum_mul_right
    _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) :=
        mul_le_mul_of_nonneg_right htsum4 (by positivity)

theorem norm_mollifiedZeta_sub_one_le_of_four_le_re {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : 4 ≤ z.re) :
    ‖riemannZeta z * selbergMollifierPoly X δ z - 1‖ ≤
      (9 / 16 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) := by
  have hζ := norm_riemannZeta_sub_one_le_of_four_le_re hz
  have hM := norm_selbergMollifierPoly_sub_one_le_of_four_le_re hX hδ hz
  set r : ℝ := (2 : ℝ) ^ (-(z.re - 4))
  have hr_nn : 0 ≤ r := by positivity
  have hr_le1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hfac : riemannZeta z * selbergMollifierPoly X δ z - 1 =
      (riemannZeta z - 1) * (selbergMollifierPoly X δ z - 1) +
        (riemannZeta z - 1) + (selbergMollifierPoly X δ z - 1) := by ring
  rw [hfac]
  have hprod : ‖(riemannZeta z - 1) * (selbergMollifierPoly X δ z - 1)‖ ≤ (1 / 16 : ℝ) * r := by
    rw [norm_mul]
    calc ‖riemannZeta z - 1‖ * ‖selbergMollifierPoly X δ z - 1‖
        ≤ ((1 / 4 : ℝ) * r) * ((1 / 4 : ℝ) * r) :=
          mul_le_mul hζ hM (norm_nonneg _) (by positivity)
      _ = (1 / 16 : ℝ) * (r * r) := by ring
      _ ≤ (1 / 16 : ℝ) * (r * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le1 hr_nn) (by norm_num)
      _ = (1 / 16 : ℝ) * r := by ring
  have htri1 := norm_add_le
    ((riemannZeta z - 1) * (selbergMollifierPoly X δ z - 1) + (riemannZeta z - 1))
    (selbergMollifierPoly X δ z - 1)
  have htri2 := norm_add_le
    ((riemannZeta z - 1) * (selbergMollifierPoly X δ z - 1)) (riemannZeta z - 1)
  linarith

theorem mollifiedZeta_slitPlane_of_four_le_re {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : 4 ≤ z.re) :
    riemannZeta z * selbergMollifierPoly X δ z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hbd := norm_mollifiedZeta_sub_one_le_of_four_le_re hX hδ hz
  have hr_le1 : (2 : ℝ) ^ (-(z.re - 4)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hre := (neg_le_abs _).trans
    ((Complex.abs_re_le_norm (riemannZeta z * selbergMollifierPoly X δ z - 1)).trans hbd)
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith

private lemma norm_clog_le_four_mul_norm_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 3 / 4) :
    ‖Complex.log w‖ ≤ 4 * ‖w - 1‖ := by
  let γ : ℝ → ℂ := fun u ↦ 1 + (u : ℂ) * (w - 1)
  have hγ_re : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ (γ u).re := fun u hu ↦ by
    have h1 : ‖(u : ℂ) * (w - 1)‖ ≤ 3 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      nlinarith [hu.2, norm_nonneg (w - 1)]
    have h2 := (neg_le_abs _).trans (Complex.abs_re_le_norm ((u : ℂ) * (w - 1)))
    dsimp only [γ]; rw [Complex.add_re, Complex.one_re]; linarith
  have hγ_slit : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ Complex.slitPlane := fun u hu ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hγ_re u hu]))
  have hγ_norm : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ ‖γ u‖ := fun u hu ↦
    (hγ_re u hu).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Complex.log (γ x)) ((w - 1) / γ u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : HasDerivAt γ (w - 1) u := by
      simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (w - 1)).const_add (1 : ℂ)
    exact h1.clog_real (hγ_slit u hu)
  have hcont : ContinuousOn (fun u : ℝ ↦ (w - 1) / γ u) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun u hu ↦
      Complex.slitPlane_ne_zero (hγ_slit u hu)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hends : Complex.log (γ 1) - Complex.log (γ 0) = Complex.log w := by simp [γ]
  rw [hends] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (g := fun _ ↦ 4 * ‖w - 1‖) (Eventually.of_forall fun u hu ↦ ?_)
    intervalIntegrable_const).trans (by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith)
  have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
  rw [norm_div]
  calc ‖w - 1‖ / ‖γ u‖ ≤ ‖w - 1‖ / (1 / 4) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (hγ_norm u hu_icc)
    _ = 4 * ‖w - 1‖ := by ring

theorem abs_integral_log_norm_mollifiedZeta_five_le {X δ T₁ T₂ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 ≤ δ) (hT : T₁ < T₂) :
    |∫ t in T₁..T₂,
        Real.log ‖riemannZeta ((5 : ℂ) + (t : ℂ) * I) *
          selbergMollifierPoly X δ ((5 : ℂ) + (t : ℂ) * I)‖| ≤ 12 := by
  set Φ : ℂ → ℂ := fun z ↦ riemannZeta z * selbergMollifierPoly X δ z
  set g : ℂ → ℂ := fun z ↦ Complex.log (Φ z)
  set R : ℝ := 5 + (T₂ - T₁)
  have h5R : 5 ≤ R := by dsimp [R]; linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hg_diff : ∀ z : ℂ, 4 < z.re → DifferentiableAt ℂ g z := fun z hz ↦ by
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz; norm_num at hz
    have hΦd : DifferentiableAt ℂ Φ z :=
      (differentiableAt_riemannZeta hz1).mul (differentiable_selbergMollifierPoly X δ z)
    exact hΦd.clog (mollifiedZeta_slitPlane_of_four_le_re hX hδ hz.le)
  have hg_norm : ∀ z : ℂ, 4 ≤ z.re → ‖g z‖ ≤ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) := fun z hz ↦ by
    have h1 := norm_mollifiedZeta_sub_one_le_of_four_le_re hX hδ hz
    have hr1 : (2 : ℝ) ^ (-(z.re - 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have h2 : ‖Φ z - 1‖ ≤ 3 / 4 := h1.trans (by linarith)
    calc ‖g z‖ ≤ 4 * ‖Φ z - 1‖ := norm_clog_le_four_mul_norm_sub_one h2
      _ ≤ 4 * ((9 / 16 : ℝ) * (2 : ℝ) ^ (-(z.re - 4))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (9 / 4 : ℝ) * (2 : ℝ) ^ (-(z.re - 4)) := by ring
  have hrect0 : RiemannZeta.rectInt g 5 R T₁ T₂ = 0 :=
    RiemannZeta.rectInt_eq_zero_of_diff h5R hT.le fun z hz ↦
      (hg_diff z (by linarith [hz.1.1])).differentiableWithinAt
  rw [RiemannZeta.rectInt_def] at hrect0
  have hhor_bd : ∀ y : ℝ, ‖∫ x in (5 : ℝ)..R, g ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 := fun y ↦ by
    have hdom_deriv : ∀ x ∈ Set.uIcc (5 : ℝ) R,
        HasDerivAt (fun u : ℝ ↦ -((9 / (4 * Real.log 2)) * (2 : ℝ) ^ (-(u - 4))))
          ((9 / 4 : ℝ) * (2 : ℝ) ^ (-(x - 4))) x := fun x _ ↦ by
      have hexp : (fun u : ℝ ↦ -((9 / (4 * Real.log 2)) * (2 : ℝ) ^ (-(u - 4)))) =
          fun u : ℝ ↦ -((9 / (4 * Real.log 2)) * Real.exp (-(u - 4) * Real.log 2)) := by
        ext u; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
      rw [hexp]
      have hlin : HasDerivAt (fun u : ℝ ↦ -(u - 4) * Real.log 2) (-Real.log 2) x := by
        simpa using (((hasDerivAt_id x).sub_const 4).neg.mul_const (Real.log 2))
      have hd := (hlin.exp.const_mul (9 / (4 * Real.log 2))).neg
      refine hd.congr_deriv ?_
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
      field_simp [hlog2_pos.ne']
    have hdom_cont : Continuous (fun u : ℝ ↦ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(u - 4))) := by
      have hexp : (fun u : ℝ ↦ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(u - 4))) =
          fun u : ℝ ↦ (9 / 4 : ℝ) * Real.exp (-(u - 4) * Real.log 2) := by
        ext u; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
      rw [hexp]; fun_prop
    have hdom_int : ∫ x in (5 : ℝ)..R, (9 / 4 : ℝ) * (2 : ℝ) ^ (-(x - 4)) ≤ 3 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdom_deriv
        (hdom_cont.intervalIntegrable 5 R)]
      have h5_val : (2 : ℝ) ^ (-((5 : ℝ) - 4)) = 1 / 2 := by norm_num
      rw [h5_val]
      have hdiv : 9 / (4 * Real.log 2) * (1 / 2) ≤ 9 / 4 := by
        rw [show 9 / (4 * Real.log 2) * (1 / 2) = 9 / (8 * Real.log 2) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hnn : 0 ≤ (9 / (4 * Real.log 2)) * (2 : ℝ) ^ (-(R - 4)) := by positivity
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le h5R
      (g := fun x ↦ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(x - 4)))
      (Eventually.of_forall fun x hx ↦ ?_)
      (hdom_cont.intervalIntegrable 5 R)).trans hdom_int
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have h := hg_norm _ (by rw [hre]; linarith [hx.1])
    rwa [hre] at h
  have hright_bd : ‖I * ∫ t in T₁..T₂, g ((R : ℂ) + (t : ℂ) * I)‖ ≤ 3 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    set u : ℝ := T₂ - T₁
    have hu_pos : 0 < u := sub_pos.mpr hT
    have hu_rpow : u * (2 : ℝ) ^ (-(1 + u)) ≤ 1 := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one,
        Real.rpow_def_of_pos zero_lt_two]
      have hexp_lb : u / 2 ≤ Real.exp (Real.log 2 * u) := by
        have h1 := Real.add_one_le_exp (Real.log 2 * u); nlinarith
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le hT.le
      (g := fun _ ↦ (9 / 4 : ℝ) * (2 : ℝ) ^ (-(1 + u)))
      (Eventually.of_forall fun t _ ↦ ?_) intervalIntegrable_const).trans ?_
    · have hre : ((R : ℂ) + (t : ℂ) * I).re = R := by simp
      have hR4 : R - 4 = 1 + u := by dsimp [R, u]; ring
      have h := hg_norm _ (by rw [hre]; linarith)
      rwa [hre, hR4] at h
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      change u * ((9 / 4 : ℝ) * (2 : ℝ) ^ (-(1 + u))) ≤ 3
      calc u * ((9 / 4 : ℝ) * (2 : ℝ) ^ (-(1 + u)))
          = (9 / 4 : ℝ) * (u * (2 : ℝ) ^ (-(1 + u))) := by ring
        _ ≤ (9 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hu_rpow (by norm_num)
        _ ≤ 3 := by norm_num
  have hleft_eq : I * (∫ t in T₁..T₂, g ((5 : ℂ) + (t : ℂ) * I)) =
      (∫ x in (5 : ℝ)..R, g ((x : ℂ) + (T₁ : ℂ) * I)) -
        (∫ x in (5 : ℝ)..R, g ((x : ℂ) + (T₂ : ℂ) * I)) +
        I * (∫ t in T₁..T₂, g ((R : ℂ) + (t : ℂ) * I)) := by
    have hcast5 : ((5 : ℝ) : ℂ) = (5 : ℂ) := by norm_num
    rw [hcast5] at hrect0
    linear_combination -hrect0
  have hnorm_left : ‖∫ t in T₁..T₂, g ((5 : ℂ) + (t : ℂ) * I)‖ ≤ 9 := by
    have hI : ‖∫ t in T₁..T₂, g ((5 : ℂ) + (t : ℂ) * I)‖ =
        ‖I * ∫ t in T₁..T₂, g ((5 : ℂ) + (t : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [hI, hleft_eq]
    have ht1 := norm_add_le
      ((∫ x in (5 : ℝ)..R, g ((x : ℂ) + (T₁ : ℂ) * I)) -
        (∫ x in (5 : ℝ)..R, g ((x : ℂ) + (T₂ : ℂ) * I)))
      (I * (∫ t in T₁..T₂, g ((R : ℂ) + (t : ℂ) * I)))
    have ht2 := norm_sub_le
      (∫ x in (5 : ℝ)..R, g ((x : ℂ) + (T₁ : ℂ) * I))
      (∫ x in (5 : ℝ)..R, g ((x : ℂ) + (T₂ : ℂ) * I))
    linarith [hhor_bd T₁, hhor_bd T₂]
  have hg_cont : Continuous (fun t : ℝ ↦ g ((5 : ℂ) + (t : ℂ) * I)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hg_diff _ (by simp; norm_num)).continuousAt.comp
        (f := fun u : ℝ ↦ (5 : ℂ) + (u : ℂ) * I) (Continuous.continuousAt (by fun_prop))
  have hre_int : (∫ t in T₁..T₂, g ((5 : ℂ) + (t : ℂ) * I)).re =
      ∫ t in T₁..T₂, Real.log ‖Φ ((5 : ℂ) + (t : ℂ) * I)‖ := by
    have h :=
      Complex.reCLM.intervalIntegral_comp_comm (hg_cont.intervalIntegrable (μ := volume) T₁ T₂)
    simpa only [Complex.reCLM_apply, g, Complex.log_re] using h.symm
  rw [← hre_int]
  exact (Complex.abs_re_le_norm _).trans (hnorm_left.trans (by norm_num))

theorem abs_integral_re_logDeriv_mollifiedZeta_five_le {X δ T₁ T₂ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 ≤ δ) :
    |∫ t in T₁..T₂,
        (logDeriv (fun z ↦ riemannZeta z * selbergMollifierPoly X δ z)
          ((5 : ℂ) + (t : ℂ) * I)).re| ≤ 2 * Real.pi := by
  set Φ : ℂ → ℂ := fun z ↦ riemannZeta z * selbergMollifierPoly X δ z
  have hΦ_diff : ∀ z : ℂ, 4 < z.re → DifferentiableAt ℂ Φ z := fun z hz ↦ by
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz; norm_num at hz
    exact (differentiableAt_riemannZeta hz1).mul (differentiable_selbergMollifierPoly X δ z)
  have hderiv : ∀ t ∈ Set.uIcc T₁ T₂,
      HasDerivAt (fun u : ℝ ↦ (Complex.log (Φ ((5 : ℂ) + (u : ℂ) * I))).im)
        ((logDeriv Φ ((5 : ℂ) + (t : ℂ) * I)).re) t := fun t _ ↦ by
    have hline : HasDerivAt (fun w : ℂ ↦ (5 : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (5 : ℂ)
    have hcomp : HasDerivAt (fun u : ℝ ↦ Φ ((5 : ℂ) + (u : ℂ) * I))
        (deriv Φ ((5 : ℂ) + (t : ℂ) * I) * I) t :=
      ((hΦ_diff _ (by simp; norm_num)).hasDerivAt.comp (t : ℂ) hline).comp_ofReal
    have hlog :=
      hcomp.clog_real (mollifiedZeta_slitPlane_of_four_le_re hX hδ (by simp; norm_num))
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
    refine him.congr_deriv ?_
    rw [Complex.imCLM_apply, show deriv Φ ((5 : ℂ) + (t : ℂ) * I) * I /
        Φ ((5 : ℂ) + (t : ℂ) * I) = I * logDeriv Φ ((5 : ℂ) + (t : ℂ) * I) by
      rw [logDeriv_apply]; ring, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
      one_mul, zero_add]
  have hcont : Continuous (fun t : ℝ ↦ (logDeriv Φ ((5 : ℂ) + (t : ℂ) * I)).re) := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have han : AnalyticAt ℂ Φ ((5 : ℂ) + (t : ℂ) * I) :=
      ((differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) _
        (fun h ↦ by have := congrArg Complex.re h; simp at this)).mul
        ((differentiable_selbergMollifierPoly X δ).analyticAt _)
    have hnz : Φ ((5 : ℂ) + (t : ℂ) * I) ≠ 0 :=
      Complex.slitPlane_ne_zero
        (mollifiedZeta_slitPlane_of_four_le_re hX hδ (by simp; norm_num))
    have hcont_line : ContinuousAt (fun u : ℝ ↦ (5 : ℂ) + (u : ℂ) * I) t :=
      Continuous.continuousAt (by fun_prop)
    have hdiv_cont : ContinuousAt (logDeriv Φ) ((5 : ℂ) + (t : ℂ) * I) := by
      rw [logDeriv]
      exact han.deriv.continuousAt.div han.continuousAt hnz
    exact ContinuousAt.comp (g := logDeriv Φ) (f := fun u : ℝ ↦ (5 : ℂ) + (u : ℂ) * I)
      hdiv_cont hcont_line
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable T₁ T₂)]
  have h1 : |(Complex.log (Φ ((5 : ℂ) + (T₂ : ℂ) * I))).im| ≤ Real.pi := by
    rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
  have h2 : |(Complex.log (Φ ((5 : ℂ) + (T₁ : ℂ) * I))).im| ≤ Real.pi := by
    rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
  exact (abs_sub _ _).trans (by linarith)

/-! ### 2. Jensen Zero Count, Borel–Carathéodory Log-Derivative, and Ordinate Selection -/

private lemma norm_selbergMollifierPoly_le_rpow_three_of_neg_two_le_re {X δ : ℝ}
    (hX : 1 ≤ X) (hδ : 0 ≤ δ) {z : ℂ} (hz : (-2 : ℝ) ≤ z.re) :
    ‖selbergMollifierPoly X δ z‖ ≤ X ^ (3 : ℝ) := by
  classical
  have hX_pos : 0 < X := by linarith
  set Q := selbergPrimeSets ⌊X⌋₊
  have hinj : Set.InjOn (fun A : Finset ℕ ↦ ∏ p ∈ A, p) (Q : Set (Finset ℕ)) :=
    fun A₁ hA₁ A₂ hA₂ hEq ↦
      prod_injOn_prime_finset (mem_selbergPrimeSets_iff.mp hA₁).2.1
        (mem_selbergPrimeSets_iff.mp hA₂).2.1 hEq
  have hsub : Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p) ⊆ Finset.Icc 1 ⌊X⌋₊ := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨A, hA, rfl⟩
    obtain ⟨_, hAp, hAprod⟩ := mem_selbergPrimeSets_iff.mp hA
    exact Finset.mem_Icc.mpr ⟨prod_pos_of_forall_prime hAp, hAprod⟩
  have hcard_le : (Q.card : ℝ) ≤ X := by
    have hc : Q.card ≤ ⌊X⌋₊ := by
      calc Q.card = (Q.image (fun A : Finset ℕ ↦ ∏ p ∈ A, p)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_le_card hsub
        _ = ⌊X⌋₊ := by simp
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hX_pos.le)
  rw [selbergMollifierPoly_def]
  calc ‖∑ A ∈ Q, (selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z)‖
      ≤ ∑ A ∈ Q, ‖(selbergMollifierWeight X δ A : ℂ) * ((∏ p ∈ A, p : ℕ) : ℂ) ^ (-z)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ ∈ Q, X ^ (2 : ℝ) := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        obtain ⟨_, hAp, hAprod⟩ := mem_selbergPrimeSets_iff.mp hA
        set m : ℝ := ((∏ p ∈ A, p : ℕ) : ℝ)
        have hm1 : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast prod_pos_of_forall_prime hAp
        have hmX : m ≤ X :=
          (show m ≤ (⌊X⌋₊ : ℝ) by dsimp [m]; exact_mod_cast hAprod).trans (Nat.floor_le hX_pos.le)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show ((∏ p ∈ A, p : ℕ) : ℂ) = (m : ℂ) by simp [m],
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
        calc |selbergMollifierWeight X δ A| * m ^ (-z.re)
            ≤ 1 * m ^ (2 : ℝ) :=
              mul_le_mul (abs_selbergMollifierWeight_le_one hX hδ A)
                (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by positivity) zero_le_one
          _ = m ^ (2 : ℝ) := one_mul _
          _ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow (by linarith) hmX zero_le_two
    _ = (Q.card : ℝ) * X ^ (2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ X * X ^ (2 : ℝ) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = X ^ (3 : ℝ) := by
        rw [show X * X ^ (2 : ℝ) = X ^ (1 : ℝ) * X ^ (2 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hX_pos]
        norm_num

private lemma logDeriv_prod_sub_pow_loc {S : Finset ℂ} (m : ℂ → ℕ) {z : ℂ}
    (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have hza : z ≠ a := hz a (Finset.mem_cons_self a s)
    have hzs : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hfa : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
    have hfs : (∏ ρ ∈ s, (z - ρ) ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hzs ρ hρ))
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    rw [hfn, logDeriv_mul z hfa hfs (by fun_prop)
      (DifferentiableAt.fun_finsetProd fun _ _ ↦ by fun_prop), ih hzs, Finset.sum_cons]
    congr 1
    rw [logDeriv_apply, show deriv (fun w : ℂ ↦ (w - a) ^ m a) z =
      (m a : ℂ) * (z - a) ^ (m a - 1) by simp]
    rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · simp [hm0]
    · have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
      rw [show (z - a) ^ m a = (z - a) ^ (m a - 1) * (z - a) by
        rw [← pow_succ, Nat.sub_add_cancel hmpos] ]
      field_simp [hsub, pow_ne_zero _ hsub]

private lemma meromorphicOrderAt_prod_sub_pow_loc (S : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      if z ∈ S then ((m z : ℤ) : WithTop ℤ) else 0 := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    rw [(analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
      (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero]
    rfl
  | cons a s has ih =>
    have hfn : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a) * (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; simp only [Finset.prod_cons, Pi.mul_apply]
    have hm1 : MeromorphicAt (fun w : ℂ ↦ (w - a) ^ m a) z :=
      ((analyticAt_id.sub analyticAt_const).pow (m a)).meromorphicAt
    have hm2 : MeromorphicAt (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      ((Differentiable.fun_finsetProd fun ρ _ ↦
        (differentiable_id.sub_const ρ).pow (m ρ)).analyticAt z).meromorphicAt
    rw [hfn, meromorphicOrderAt_mul hm1 hm2, ih]
    have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
    have hpow_ord : meromorphicOrderAt (fun w : ℂ ↦ (w - a) ^ m a) z =
        if z = a then ((m a : ℤ) : WithTop ℤ) else 0 := by
      change meromorphicOrderAt ((fun w : ℂ ↦ w - a) ^ m a) z = _
      rw [meromorphicOrderAt_pow hsub_an.meromorphicAt]
      by_cases hza : z = a
      · subst hza; simp [meromorphicOrderAt_id_sub_const]
      · simp only [hza, ↓reduceIte]
        have h0 : meromorphicOrderAt (fun w : ℂ ↦ w - a) z = 0 := by
          rw [hsub_an.meromorphicOrderAt_eq,
            hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]; rfl
        simp [h0]
    rw [hpow_ord]
    by_cases hza : z = a
    · subst hza; simp [has]
    · simp only [Finset.mem_cons, hza, false_or, ↓reduceIte, zero_add]

private lemma exists_mem_Icc_dist_ge_quarter_finset (F : Finset ℝ) (τ : ℝ) :
    ∃ T' ∈ Set.Icc (τ - 1 / 4) (τ + 1 / 4),
      ∀ y ∈ F, (1 : ℝ) / (4 * (F.card + 1 : ℝ)) ≤ |T' - y| := by
  classical
  set M : ℕ := F.card + 1
  set δ : ℝ := (1 : ℝ) / (4 * (M : ℝ))
  set pts : Finset ℕ := Finset.range (M + 1)
  let p : ℕ → ℝ := fun k ↦ τ - 1 / 4 + (k : ℝ) / (2 * (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hbad_card : (pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ).card ≤ F.card := by
    let bad := pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ
    have hchoose : ∀ k ∈ bad, ∃ y ∈ F, |p k - y| < δ := fun k hk ↦ (Finset.mem_filter.mp hk).2
    let f : ℕ → ℝ := fun k ↦ if h : ∃ y ∈ F, |p k - y| < δ then h.choose else 0
    refine Finset.card_le_card_of_injOn f (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hfeq ↦ ?_)
    · have hex := hchoose k hk; simp only [f, hex, ↓reduceDIte]; exact hex.choose_spec.1
    · have hex₁ := hchoose k₁ hk₁; have hex₂ := hchoose k₂ hk₂
      simp only [f, hex₁, hex₂, ↓reduceDIte] at hfeq
      have h1 : |p k₁ - hex₁.choose| < δ := hex₁.choose_spec.2
      have h2 : |p k₂ - hex₁.choose| < δ := by rw [hfeq]; exact hex₂.choose_spec.2
      have hdiff : |p k₁ - p k₂| < 2 * δ := by
        have htri := abs_sub_le (p k₁) hex₁.choose (p k₂)
        rw [abs_sub_comm hex₁.choose (p k₂)] at htri
        linarith
      have hpdiff : |p k₁ - p k₂| = |(k₁ : ℝ) - (k₂ : ℝ)| / (2 * (M : ℝ)) := by
        dsimp only [p]
        rw [show τ - 1 / 4 + (k₁ : ℝ) / (2 * (M : ℝ)) -
          (τ - 1 / 4 + (k₂ : ℝ) / (2 * (M : ℝ))) =
          ((k₁ : ℝ) - (k₂ : ℝ)) / (2 * (M : ℝ)) by ring, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
      rw [hpdiff, show 2 * δ = 1 / (2 * (M : ℝ)) by dsimp [δ]; ring,
        div_lt_div_iff_of_pos_right (by positivity)] at hdiff
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)] at hdiff; linarith
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)] at hdiff; linarith
  have hlt : (pts.filter fun k ↦ ∃ y ∈ F, |p k - y| < δ).card < pts.card := by
    rw [Finset.card_range]; omega
  obtain ⟨k, hkpts, hkbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hk_le : (k : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (by have := Finset.mem_range.mp hkpts; omega : k ≤ M)
  refine ⟨p k, ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
  · have hnn : (0 : ℝ) ≤ (k : ℝ) / (2 * (M : ℝ)) := by positivity
    dsimp [p]; linarith
  · have hhi : (k : ℝ) / (2 * (M : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    dsimp [p]; linarith
  · by_contra hlt'; push Not at hlt'
    exact hkbad (Finset.mem_filter.mpr ⟨hkpts, ⟨y, hy, by dsimp [δ, M]; push_cast; exact hlt'⟩⟩)

theorem exists_good_ordinate_mollifiedZeta :
    ∃ C_ld : ℝ, 0 < C_ld ∧
      ∀ (X δ τ : ℝ), 1 ≤ X → X ≤ τ → 0 ≤ δ → 8 ≤ τ →
        ∃ T' ∈ Set.Icc (τ - 1 / 4) (τ + 1 / 4),
          (∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
            riemannZeta ((x : ℂ) + (T' : ℂ) * I) *
              selbergMollifierPoly X δ ((x : ℂ) + (T' : ℂ) * I) ≠ 0) ∧
          (∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
            ‖logDeriv (fun z ↦ riemannZeta z * selbergMollifierPoly X δ z)
              ((x : ℂ) + (T' : ℂ) * I)‖ ≤ C_ld * (Real.log τ) ^ 2) := by
  obtain ⟨C₁, A₁, hC₁, hA₁, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta₁_le_on_strip (-2) 12
  have hlog76 : 0 < Real.log ((7 : ℝ) / 6) := Real.log_pos (by norm_num)
  let K_sup : ℝ := |Real.log (max 1 C₁)| + (A₁ + 3) * Real.log 3 + A₁ + 4
  let C_cnt : ℝ := K_sup / Real.log ((7 : ℝ) / 6)
  let K_bc : ℝ := K_sup + C_cnt * Real.log 6 + 1
  let C_ld : ℝ := 44 * K_bc + 4 * C_cnt * (C_cnt + 1) + 2
  refine ⟨C_ld, by positivity, fun X δ τ hX1 hXτ hδ0 hτ8 ↦ ?_⟩
  classical
  have hτ_pos : 0 < τ := by linarith
  have hlogτ_ge1 : 1 ≤ Real.log τ := by
    have hexp1 : Real.exp 1 ≤ 8 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hτ8))
  set c : ℂ := (5 : ℂ) + (τ : ℂ) * I
  set Φ : ℂ → ℂ := fun z ↦ riemannZeta z * selbergMollifierPoly X δ z
  set F : ℂ → ℂ := fun z ↦ riemannZeta₁ z * selbergMollifierPoly X δ z
  have hF_diff : Differentiable ℂ F :=
    differentiable_riemannZeta₁.mul (differentiable_selbergMollifierPoly X δ)
  have hF_an : AnalyticOnNhd ℂ F univ := fun z _ ↦ hF_diff.analyticAt z
  have hFc_ge1 : (1 : ℝ) ≤ ‖F c‖ := by
    have hc1 : c ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [c] at this
    have hζ1 : riemannZeta₁ c = (c - 1) * riemannZeta c := by
      rw [riemannZeta_eq_inv_sub_mul hc1, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hc1), one_mul]
    have hF_eq : F c = (c - 1) * Φ c := by dsimp [F, Φ]; rw [hζ1, mul_assoc]
    have hc_sub : (4 : ℝ) ≤ ‖c - 1‖ := by
      have hre : |(c - 1).re| = 4 := by simp [c]; norm_num
      exact hre.symm.le.trans (Complex.abs_re_le_norm _)
    have hΦ_ge : (7 / 16 : ℝ) ≤ ‖Φ c‖ := by
      have hbd :=
        norm_mollifiedZeta_sub_one_le_of_four_le_re hX1 hδ0 (z := c) (by simp [c]; norm_num)
      have hr : (2 : ℝ) ^ (-(c.re - 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp [c]; norm_num)
      have hre := (neg_le_abs _).trans ((Complex.abs_re_le_norm (Φ c - 1)).trans hbd)
      rw [Complex.sub_re, Complex.one_re] at hre
      have hre_pos : (7 / 16 : ℝ) ≤ (Φ c).re := by linarith
      exact hre_pos.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [hF_eq, norm_mul]
    nlinarith
  have hFc_ne : F c ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hFc_ge1; linarith
  have hF_ne_top : ∀ z : ℂ, analyticOrderAt F z ≠ ⊤ := fun z ↦
    hF_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c) (mem_univ z)
      (by rw [(hF_an c (mem_univ c)).analyticOrderAt_eq_zero.mpr hFc_ne]; simp)
  have han6 : AnalyticOnNhd ℂ F (closedBall c 6) := fun z _ ↦ hF_diff.analyticAt z
  have hfin_supp : (Function.support (MeromorphicOn.divisor F (closedBall c 6))).Finite :=
    (hF_an.mono (subset_univ (closedBall c 7))).meromorphicOn.divisor_support_finite_of_subset
      (isCompact_closedBall c 7) (closedBall_subset_closedBall (by norm_num : (6 : ℝ) ≤ 7))
  let S : Finset ℂ := hfin_supp.toFinset
  have hS_iff : ∀ z : ℂ, z ∈ S ↔ z ∈ closedBall c 6 ∧ F z = 0 := fun z ↦ by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro hdiv
      have hzB : z ∈ closedBall c 6 := by
        by_contra hnot
        exact hdiv (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
      rw [han6.meromorphicOn.divisor_apply hzB, (han6 z hzB).meromorphicOrderAt_eq] at hdiv
      refine ⟨hzB, ?_⟩
      by_contra hnz
      exact hdiv (by simp [(han6 z hzB).analyticOrderAt_eq_zero.mpr hnz])
    · rintro ⟨hzB, hFz⟩
      rw [han6.meromorphicOn.divisor_apply hzB, (han6 z hzB).meromorphicOrderAt_eq]
      have hpos : 0 < analyticOrderNatAt F z := by
        by_contra hle
        have h0 : analyticOrderAt F z = 0 := by
          rw [← ENat.natCast_toNat (hF_ne_top z)]
          exact_mod_cast Nat.eq_zero_of_not_pos hle
        exact ((hF_an z (mem_univ z)).analyticOrderAt_eq_zero.mp h0) hFz
      have hcast : (analyticOrderAt F z).map (Nat.cast : ℕ → ℤ) =
          ((analyticOrderNatAt F z : ℤ) : WithTop ℤ) := by
        rw [analyticOrderNatAt, ← ENat.natCast_toNat (hF_ne_top z)]; simp
      rw [hcast, WithTop.untop₀_coe]; exact_mod_cast hpos.ne'
  set mF : ℂ → ℕ := fun ρ ↦ analyticOrderNatAt F ρ
  set N_S : ℕ := ∑ ρ ∈ S, mF ρ
  have hcard_le_NS : S.card ≤ N_S := by
    rw [show S.card = ∑ _ ∈ S, 1 by simp]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hF0 := (hS_iff ρ).mp hρ |>.2
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hord0 : analyticOrderAt F ρ = 0 := by
      have hcast := ENat.natCast_toNat (hF_ne_top ρ)
      dsimp only [mF, analyticOrderNatAt] at h0
      rw [h0, Nat.cast_zero] at hcast
      exact hcast.symm
    exact ((hF_an ρ (mem_univ ρ)).analyticOrderAt_eq_zero.mp hord0) hF0
  set M_sup : ℝ := max 1 C₁ * (3 * τ) ^ (A₁ + 3)
  have hM_ge1 : 1 ≤ M_sup := by
    have h1 : 1 ≤ max 1 C₁ := le_max_left _ _
    have h2 : 1 ≤ (3 * τ) ^ (A₁ + 3) := Real.one_le_rpow (by linarith) (by positivity)
    nlinarith
  have hF_sphere : ∀ z ∈ sphere c 7, ‖F z‖ ≤ M_sup := fun z hz ↦ by
    have hdist : ‖z - c‖ = 7 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hre_diff : |z.re - 5| ≤ 7 := by
      have h := Complex.abs_re_le_norm (z - c)
      simpa only [c, sub_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, hdist] using h
    have him_diff : |z.im - τ| ≤ 7 := by
      have h := Complex.abs_im_le_norm (z - c)
      simpa only [c, sub_im, add_im, im_ofNat, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
        mul_one, zero_add, add_zero, hdist] using h
    have hzre_lo : (-2 : ℝ) ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hzre_hi : z.re ≤ 12 := by linarith [(abs_le.mp hre_diff).2]
    have hzim : 2 + |z.im| ≤ 3 * τ := by
      have := abs_sub_abs_le_abs_sub z.im τ
      rw [abs_of_pos hτ_pos] at this
      linarith
    have h1 := hstrip z hzre_lo hzre_hi
    have h2 := norm_selbergMollifierPoly_le_rpow_three_of_neg_two_le_re hX1 hδ0 hzre_lo
    have hX3 : X ^ (3 : ℝ) ≤ (3 * τ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    dsimp only [F]; rw [norm_mul]
    calc ‖riemannZeta₁ z‖ * ‖selbergMollifierPoly X δ z‖
        ≤ (max 1 C₁ * (3 * τ) ^ A₁) * (3 * τ) ^ (3 : ℝ) :=
          mul_le_mul
            (h1.trans (mul_le_mul (le_max_right _ _)
              (Real.rpow_le_rpow (by positivity) hzim hA₁) (by positivity) (by positivity)))
            (h2.trans hX3) (norm_nonneg _) (by positivity)
      _ = M_sup := by dsimp [M_sup]; rw [Real.rpow_add (by positivity)]; ring
  have hlog_Msup : Real.log M_sup ≤ K_sup * Real.log τ := by
    have hp1 : (0 : ℝ) < max 1 C₁ := by positivity
    have hp2 : (0 : ℝ) < 3 * τ := by positivity
    rw [show M_sup = max 1 C₁ * (3 * τ) ^ (A₁ + 3) from rfl,
      Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hp2 _).ne',
      Real.log_rpow hp2, Real.log_mul (by norm_num) hτ_pos.ne']
    have hle1 : Real.log (max 1 C₁) ≤ |Real.log (max 1 C₁)| * Real.log τ :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogτ_ge1)
    have hle2 : (A₁ + 3) * Real.log 3 ≤ ((A₁ + 3) * Real.log 3) * Real.log τ :=
      le_mul_of_one_le_right (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) hlogτ_ge1
    dsimp only [K_sup]
    nlinarith
  have hNS_eq_div : ((N_S : ℕ) : ℝ) =
      ((∑ᶠ u, MeromorphicOn.divisor F (closedBall c 6) u : ℤ) : ℝ) := by
    have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor F (closedBall c 6) u =
        if u ∈ S then (mF u : ℤ) else 0 := fun u ↦ by
      by_cases hu : u ∈ closedBall c 6
      · rw [han6.meromorphicOn.divisor_apply hu, (han6 u hu).meromorphicOrderAt_eq]
        have hord : ((analyticOrderAt F u).map (Nat.cast : ℕ → ℤ)).untop₀ = (mF u : ℤ) := by
          dsimp only [mF, analyticOrderNatAt]
          rw [← ENat.natCast_toNat (hF_ne_top u)]; simp
        rw [hord]
        by_cases hFu : F u = 0
        · simp [(hS_iff u).mpr ⟨hu, hFu⟩]
        · have hnS : u ∉ S := fun h ↦ hFu ((hS_iff u).mp h).2
          have hm0 : mF u = 0 := by
            dsimp only [mF, analyticOrderNatAt]
            rw [(hF_an u (mem_univ u)).analyticOrderAt_eq_zero.mpr hFu]; rfl
          simp [hnS, hm0]
      · have hnS : u ∉ S := fun h ↦ hu ((hS_iff u).mp h).1
        simp only [hnS, ↓reduceIte]
        exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
    simp_rw [hdiv_eq]
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun u hu ↦ by
      rw [Function.mem_support] at hu
      by_contra h
      exact hu (by simp [Finset.mem_coe.not.mp h])]
    rw [Finset.sum_congr rfl (g := fun u ↦ (mF u : ℤ)) fun u hu ↦ by simp [hu] ]
    dsimp [N_S]; push_cast; rfl
  have hNS_le : (N_S : ℝ) ≤ C_cnt * Real.log τ := by
    have han7 : AnalyticOnNhd ℂ F (closedBall c |(7 : ℝ)|) := fun z _ ↦ hF_diff.analyticAt z
    have hsph7 : ∀ z ∈ sphere c |(7 : ℝ)|, ‖F z‖ ≤ M_sup := by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 7)] using hF_sphere
    have hjen := han7.sum_divisor_le (r := 6) (R := 7) (M := M_sup)
      (by norm_num) (by norm_num) hM_ge1 hFc_ne hsph7
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6), ← hNS_eq_div] at hjen
    have hdiv_le : M_sup / ‖F c‖ ≤ M_sup := div_le_self (by linarith) hFc_ge1
    have hlog_div : Real.log (M_sup / ‖F c‖) ≤ K_sup * Real.log τ :=
      (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv_le).trans hlog_Msup
    calc (N_S : ℝ) ≤ Real.log (M_sup / ‖F c‖) / Real.log ((7 : ℝ) / 6) := hjen
      _ ≤ (K_sup * Real.log τ) / Real.log ((7 : ℝ) / 6) :=
          div_le_div_of_nonneg_right hlog_div hlog76.le
      _ = C_cnt * Real.log τ := by dsimp [C_cnt]; ring
  set P : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ mF ρ
  have hP_diff : Differentiable ℂ P :=
    Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
  have hP_ne_of_notMem : ∀ z : ℂ, z ∉ S → P z ≠ 0 := fun z hzS ↦
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hzS (h ▸ hρ))
  set q : ℂ → ℂ := toMeromorphicNFOn (fun z ↦ F z / P z) univ
  have hqm : MeromorphicOn (fun z ↦ F z / P z) univ := fun z _ ↦
    (hF_diff.analyticAt z).meromorphicAt.div (hP_diff.analyticAt z).meromorphicAt
  have hqnf : MeromorphicNFOn q univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hF_ord : ∀ z : ℂ, meromorphicOrderAt F z = ((mF z : ℤ) : WithTop ℤ) := fun z ↦ by
    rw [(hF_diff.analyticAt z).meromorphicOrderAt_eq]
    dsimp only [mF, analyticOrderNatAt]
    rw [← ENat.natCast_toNat (hF_ne_top z)]; simp
  have hqord : ∀ z : ℂ, meromorphicOrderAt q z =
      if z ∈ S then 0 else ((mF z : ℤ) : WithTop ℤ) := fun z ↦ by
    dsimp only [q]
    rw [meromorphicOrderAt_toMeromorphicNFOn hqm (mem_univ z),
      fun_meromorphicOrderAt_div (hF_diff.analyticAt z).meromorphicAt
        (hP_diff.analyticAt z).meromorphicAt,
      meromorphicOrderAt_prod_sub_pow_loc S mF z, hF_ord z]
    split_ifs <;> simp
  have hq_an : ∀ z : ℂ, AnalyticAt ℂ q z := fun z ↦
    (hqnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
      rw [hqord z]; split_ifs <;> simp)
  have hq_diff : Differentiable ℂ q := fun z ↦ (hq_an z).differentiableAt
  have hprod : ∀ z : ℂ, F z = P z * q z := fun z ↦ by
    have hge : F =ᶠ[𝓝[≠] z] fun w ↦ P w * q w := by
      have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ (S : Set ℂ) := by
        have hopen : ((S : Set ℂ) \ {z})ᶜ ∈ 𝓝[≠] z :=
          nhdsWithin_le_nhds
            ((S.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
        filter_upwards [hopen, self_mem_nhdsWithin] with w hw hne hwS using hw ⟨hwS, hne⟩
      filter_upwards [hqm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z), hnot] with w hqw hwS
      have hqw' : q w = F w / P w := hqw
      rw [hqw', mul_div_cancel₀ _ (hP_ne_of_notMem w hwS)]
    exact (((hF_diff.analyticAt z).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hP_diff.analyticAt z).mul (hq_an z)).continuousAt).mp hge).eq_of_nhds
  have hq_ne : ∀ z ∈ closedBall c 6, q z ≠ 0 := fun z hz ↦ by
    refine (hqnf (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp ?_
    rw [hqord z]
    by_cases hzS : z ∈ S
    · simp [hzS]
    · simp only [hzS, ↓reduceIte]
      have hFz : F z ≠ 0 := fun h0 ↦ hzS ((hS_iff z).mpr ⟨hz, h0⟩)
      have hm0 : mF z = 0 := by
        dsimp only [mF, analyticOrderNatAt]
        rw [(hF_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hFz]; rfl
      simp [hm0]
  have hq_sphere : ∀ z ∈ sphere c 7, ‖q z‖ ≤ M_sup := fun z hz ↦ by
    have hdist : ‖z - c‖ = 7 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hP_ge1 : (1 : ℝ) ≤ ‖P z‖ := by
      rw [norm_prod, show (1 : ℝ) = ∏ _ ∈ S, (1 : ℝ) by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun ρ hρ ↦ ?_
      rw [norm_pow]; refine one_le_pow₀ ?_
      have hρd : ‖ρ - c‖ ≤ 6 := by
        simpa only [mem_closedBall, dist_eq_norm] using ((hS_iff ρ).mp hρ).1
      have htri : ‖z - c‖ ≤ ‖z - ρ‖ + ‖ρ - c‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - ρ) (ρ - c)
      linarith
    have hPz_ne : P z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hP_ge1; linarith
    have hq_eq : ‖q z‖ = ‖F z‖ / ‖P z‖ := by
      have h : ‖F z‖ = ‖P z‖ * ‖q z‖ := (congrArg norm (hprod z)).trans (norm_mul _ _)
      rw [eq_div_iff (norm_pos_iff.mpr hPz_ne).ne', mul_comm, ← h]
    rw [hq_eq]
    exact (div_le_self (norm_nonneg _) hP_ge1).trans (hF_sphere z hz)
  have hq_ball7 : ∀ z ∈ closedBall c 7, ‖q z‖ ≤ M_sup := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hq_diff.diffContOnCl
      (fun w hw ↦ hq_sphere w (Metric.frontier_ball_subset_sphere hw))
      (by rwa [closure_ball c (by norm_num : (7 : ℝ) ≠ 0)])
  have hsc : IsSimplyConnected (ball c 6) :=
    @SimplyConnectedSpace.ofContractible _ _ (Metric.contractibleSpace_ball (by norm_num))
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hq_diff.differentiableOn (by rintro ⟨z, hz, hz0⟩; exact hq_ne z (ball_subset_closedBall hz) hz0)
  set L₀ : ℂ → ℂ := fun w ↦ L (c + w) - L c
  have hL₀_diff : DifferentiableOn ℂ L₀ (ball 0 6) := fun w hw ↦ by
    have hcw : c + w ∈ ball c 6 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    exact (((hLd (c + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
      (differentiableAt_id.const_add c) |>.sub_const (L c)).differentiableWithinAt
  have hPc_le : ‖P c‖ ≤ (6 : ℝ) ^ N_S := by
    rw [norm_prod]
    calc ∏ ρ ∈ S, ‖(c - ρ) ^ mF ρ‖
        = ∏ ρ ∈ S, ‖c - ρ‖ ^ mF ρ := Finset.prod_congr rfl fun _ _ ↦ norm_pow _ _
      _ ≤ ∏ ρ ∈ S, (6 : ℝ) ^ mF ρ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ρ hρ ↦ by
          have hρd : ‖c - ρ‖ ≤ 6 := by
            rw [norm_sub_rev]
            simpa only [mem_closedBall, dist_eq_norm] using ((hS_iff ρ).mp hρ).1
          gcongr
      _ = (6 : ℝ) ^ N_S := by rw [← Finset.prod_pow_eq_pow_sum]
  have hqc_ge : ((6 : ℝ) ^ N_S)⁻¹ ≤ ‖q c‖ := by
    have h1 : ‖F c‖ = ‖P c‖ * ‖q c‖ := (congrArg norm (hprod c)).trans (norm_mul _ _)
    have h6pos : (0 : ℝ) < (6 : ℝ) ^ N_S := by positivity
    rw [inv_eq_one_div, div_le_iff₀ h6pos]
    calc (1 : ℝ) ≤ ‖F c‖ := hFc_ge1
      _ = ‖P c‖ * ‖q c‖ := h1
      _ ≤ (6 : ℝ) ^ N_S * ‖q c‖ := mul_le_mul_of_nonneg_right hPc_le (norm_nonneg _)
      _ = ‖q c‖ * (6 : ℝ) ^ N_S := mul_comm _ _
  set B_re : ℝ := K_bc * Real.log τ
  have hB_pos : 0 < B_re := mul_pos (by positivity) (by linarith)
  have hL₀_re : Set.MapsTo L₀ (ball 0 6) {z | z.re ≤ B_re} := fun w hw ↦ by
    have hcw : c + w ∈ ball c 6 := by
      simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hw
    have hcw7 : c + w ∈ closedBall c 7 := mem_closedBall.mpr (by linarith [mem_ball.mp hcw])
    have hexp : Complex.exp (L₀ w) = q (c + w) / q c := by
      simp only [L₀, Complex.exp_sub]
      rw [show Complex.exp (L (c + w)) = q (c + w) from hLeq hcw,
        show Complex.exp (L c) = q c from hLeq (mem_ball_self (by norm_num))]
    have hnorm_exp : Real.exp (L₀ w).re = ‖q (c + w)‖ / ‖q c‖ := by
      rw [← Complex.norm_exp, hexp, norm_div]
    have hqc_pos : 0 < ‖q c‖ := norm_pos_iff.mpr (hq_ne c (mem_closedBall_self (by norm_num)))
    have hqcw_pos : 0 < ‖q (c + w)‖ := norm_pos_iff.mpr (hq_ne (c + w) (ball_subset_closedBall hcw))
    have hrat : ‖q (c + w)‖ / ‖q c‖ ≤ M_sup * (6 : ℝ) ^ N_S := by
      calc ‖q (c + w)‖ / ‖q c‖ ≤ M_sup / ((6 : ℝ) ^ N_S)⁻¹ :=
            div_le_div₀ (by linarith) (hq_ball7 (c + w) hcw7) (by positivity) hqc_ge
        _ = M_sup * (6 : ℝ) ^ N_S := div_inv_eq_mul _ _
    rw [Set.mem_ofPred_eq, ← Real.log_exp (L₀ w).re, hnorm_exp]
    have hlog_le := Real.log_le_log (div_pos hqcw_pos hqc_pos) hrat
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog_le
    have hN6 : (N_S : ℝ) * Real.log 6 ≤ C_cnt * Real.log 6 * Real.log τ := by
      calc (N_S : ℝ) * Real.log 6 ≤ (C_cnt * Real.log τ) * Real.log 6 :=
            mul_le_mul_of_nonneg_right hNS_le (Real.log_nonneg (by norm_num))
        _ = C_cnt * Real.log 6 * Real.log τ := by ring
    dsimp only [B_re, K_bc]; linarith
  have hL₀_norm : ∀ w ∈ closedBall (0 : ℂ) (11 / 2), ‖L₀ w‖ ≤ 22 * B_re := fun w hw ↦ by
    have hwn : ‖w‖ ≤ 11 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hw
    have hw6 : w ∈ ball (0 : ℂ) 6 := by rw [mem_ball, dist_zero_right]; linarith
    have hbc :=
      Complex.borelCaratheodory_zero hB_pos hL₀_diff hL₀_re (by norm_num) hw6 (by simp [L₀])
    calc ‖L₀ w‖ ≤ 2 * B_re * ‖w‖ / (6 - ‖w‖) := hbc
      _ ≤ 2 * B_re * (11 / 2) / (1 / 2) :=
          div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
      _ = 22 * B_re := by ring
  obtain ⟨T', hT'_icc, hT'_sep⟩ := exists_mem_Icc_dist_ge_quarter_finset (S.image Complex.im) τ
  have hT'_ge2 : 2 ≤ T' := by linarith [hT'_icc.1]
  have him_den_pos : (0 : ℝ) < 4 * (((S.image Complex.im).card : ℝ) + 1) :=
    mul_pos (by norm_num) (Nat.cast_add_one_pos _)
  have him_inv_pos : (0 : ℝ) < 1 / (4 * (((S.image Complex.im).card : ℝ) + 1)) :=
    div_pos one_pos him_den_pos
  have hs_norm5_all : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 5, ‖((x : ℂ) + (T' : ℂ) * I) - c‖ ≤ 5 :=
    fun x hx ↦ by
      have hre : |(((x : ℂ) + (T' : ℂ) * I) - c).re| ≤ 9 / 2 := by
        simp only [c, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, re_ofNat]
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      have him : |(((x : ℂ) + (T' : ℂ) * I) - c).im| ≤ 1 / 4 := by
        simp only [c, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, im_ofNat]
        rw [abs_le]; constructor <;> linarith [hT'_icc.1, hT'_icc.2]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  refine ⟨T', hT'_icc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · set s : ℂ := (x : ℂ) + (T' : ℂ) * I
    have hs_ball6 : s ∈ closedBall c 6 := by
      rw [mem_closedBall, dist_eq_norm]; linarith [hs_norm5_all x hx]
    have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
    intro hΦ0
    have hF0 : F s = 0 := by
      have hζ1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc,
          mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
      dsimp [F]; rw [hζ1, mul_assoc, hΦ0, mul_zero]
    have hsS : s ∈ S := (hS_iff s).mpr ⟨hs_ball6, hF0⟩
    have hsep := hT'_sep s.im (Finset.mem_image.mpr ⟨s, hsS, rfl⟩)
    simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sub_self, abs_zero]
      at hsep
    linarith
  · set s : ℂ := (x : ℂ) + (T' : ℂ) * I
    have hs_norm5 : ‖s - c‖ ≤ 5 := hs_norm5_all x hx
    have hs_ball6 : s ∈ ball c 6 := by rw [mem_ball, dist_eq_norm]; linarith
    have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
    have hs_notS : ∀ ρ ∈ S, s ≠ ρ := fun ρ hρ hEq ↦ by
      have hsep := hT'_sep ρ.im (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
      have him : s.im = T' := by simp [s]
      rw [← hEq, him, sub_self, abs_zero] at hsep
      linarith
    have hPs_ne : P s ≠ 0 := hP_ne_of_notMem s fun h ↦ hs_notS s h rfl
    have hqs_ne : q s ≠ 0 := hq_ne s (ball_subset_closedBall hs_ball6)
    have hFs_ne : F s ≠ 0 := by rw [hprod s]; exact mul_ne_zero hPs_ne hqs_ne
    have hΦs_ne : Φ s ≠ 0 := fun h0 ↦ hFs_ne (by
      have hζ1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc,
          mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
      dsimp [F, Φ] at h0 ⊢; rw [hζ1, mul_assoc, h0, mul_zero])
    have hsub_cl : closedBall (s - c) (1 / 2) ⊆ ball (0 : ℂ) 6 := fun w hw ↦ by
      have h1 : ‖w - (s - c)‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hw
      have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
      rw [mem_ball, dist_zero_right]; linarith
    have hsub_sph : sphere (s - c) (1 / 2) ⊆ closedBall (0 : ℂ) (11 / 2) := fun w hw ↦ by
      have h1 : ‖w - (s - c)‖ = 1 / 2 := by simpa only [mem_sphere, dist_eq_norm] using hw
      have h2 : ‖w‖ ≤ ‖w - (s - c)‖ + ‖s - c‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - (s - c)) (s - c)
      rw [mem_closedBall, dist_zero_right]; linarith
    have hdiffcl : DiffContOnCl ℂ L₀ (ball (s - c) (1 / 2)) := by
      have hcl : closure (ball (s - c) (1 / 2)) ⊆ ball (0 : ℂ) 6 := by
        rw [closure_ball _ (by norm_num)]; exact hsub_cl
      exact ⟨hL₀_diff.mono (ball_subset_closedBall.trans hsub_cl), hL₀_diff.continuousOn.mono hcl⟩
    have hderiv_bd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := s - c)
      (R := 1 / 2) (C := 22 * B_re) (by norm_num) hdiffcl fun w hw ↦ hL₀_norm w (hsub_sph hw)
    have hderiv_L₀ : deriv L₀ (s - c) = logDeriv q s := by
      have h1 : HasDerivAt L (deriv L s) s :=
        ((hLd s hs_ball6).differentiableAt (isOpen_ball.mem_nhds hs_ball6)).hasDerivAt
      have h1' : HasDerivAt L (deriv L (c + (s - c))) (c + (s - c)) := by
        simpa only [add_sub_cancel] using h1
      have h3 : HasDerivAt L₀ (deriv L (c + (s - c)) * 1) (s - c) :=
        (h1'.comp (s - c) ((hasDerivAt_id (s - c)).const_add c)).sub_const (L c)
      rw [h3.deriv, add_sub_cancel, mul_one,
        TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ball6]
    have hld_F : logDeriv F s = (∑ ρ ∈ S, (mF ρ : ℂ) / (s - ρ)) + deriv L₀ (s - c) := by
      rw [show F = P * q from funext hprod, logDeriv_mul s hPs_ne hqs_ne (hP_diff s) (hq_diff s),
        logDeriv_prod_sub_pow_loc mF hs_notS, hderiv_L₀]
    have hld_Φ : logDeriv Φ s = logDeriv F s - (s - 1)⁻¹ := by
      have hFeq : ∀ w : ℂ, w ≠ 1 → F w = (w - 1) * Φ w := fun w hw1 ↦ by
        have hζ1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
          rw [riemannZeta_eq_inv_sub_mul hw1, ← mul_assoc,
            mul_inv_cancel₀ (sub_ne_zero.mpr hw1), one_mul]
        dsimp [F, Φ]; rw [hζ1, mul_assoc]
      have hdF : HasDerivAt F (1 * Φ s + (s - 1) * deriv Φ s) s := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (w - 1) * Φ w) (1 * Φ s + (s - 1) * deriv Φ s) s :=
          ((hasDerivAt_id s).sub_const 1).mul
            (((differentiableAt_riemannZeta hs1).mul
              (differentiable_selbergMollifierPoly X δ s)).hasDerivAt)
        exact h1.congr_of_eventuallyEq
          ((eventually_ne_nhds hs1).mono fun w hw ↦ hFeq w hw)
      rw [logDeriv_apply, logDeriv_apply, hdF.deriv, hFeq s hs1]
      have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hsub1, hΦs_ne]; ring
    have hinv_le1 : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have him : |(s - 1).im| = T' := by simp [s, abs_of_pos (by linarith : 0 < T')]
      exact (by linarith : (1 : ℝ) ≤ T').trans (him.symm.le.trans (Complex.abs_im_le_norm _))
    have hsum_le : ‖∑ ρ ∈ S, (mF ρ : ℂ) / (s - ρ)‖ ≤
        4 * C_cnt * (C_cnt + 1) * (Real.log τ) ^ 2 := by
      have hcard_im : ((S.image Complex.im).card : ℝ) ≤ (N_S : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans hcard_le_NS)
      calc ‖∑ ρ ∈ S, (mF ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ S, ‖(mF ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S, (mF ρ : ℝ) * (4 * ((N_S : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hsep := hT'_sep ρ.im (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
            have hdist : (1 : ℝ) / (4 * ((N_S : ℝ) + 1)) ≤ ‖s - ρ‖ := by
              have h1 : (1 : ℝ) / (4 * ((N_S : ℝ) + 1)) ≤
                  1 / (4 * ((S.image Complex.im).card + 1 : ℝ)) :=
                one_div_le_one_div_of_le him_den_pos (by linarith)
              have him : |(s - ρ).im| = |T' - ρ.im| := by simp [s]
              exact (h1.trans hsep).trans (him.symm.le.trans (Complex.abs_im_le_norm _))
            rw [norm_div, Complex.norm_natCast]
            calc (mF ρ : ℝ) / ‖s - ρ‖
                ≤ (mF ρ : ℝ) / ((1 : ℝ) / (4 * ((N_S : ℝ) + 1))) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdist
              _ = (mF ρ : ℝ) * (4 * ((N_S : ℝ) + 1)) := by field_simp
        _ = (N_S : ℝ) * (4 * ((N_S : ℝ) + 1)) := by
            rw [← Finset.sum_mul]; dsimp [N_S]; push_cast; rfl
        _ ≤ (C_cnt * Real.log τ) * (4 * (C_cnt * Real.log τ + 1 * Real.log τ)) :=
            mul_le_mul hNS_le (by linarith [hNS_le, hlogτ_ge1]) (by positivity) (by positivity)
        _ = 4 * C_cnt * (C_cnt + 1) * (Real.log τ) ^ 2 := by ring
    have hq_ld_le : ‖deriv L₀ (s - c)‖ ≤ 44 * K_bc * (Real.log τ) ^ 2 := by
      have h1 : 22 * B_re / (1 / 2) = 44 * K_bc * Real.log τ := by dsimp [B_re]; ring
      calc ‖deriv L₀ (s - c)‖ ≤ 44 * K_bc * Real.log τ := hderiv_bd.trans_eq h1
        _ ≤ 44 * K_bc * Real.log τ * Real.log τ :=
            le_mul_of_one_le_right (by positivity) hlogτ_ge1
        _ = 44 * K_bc * (Real.log τ) ^ 2 := by ring
    have h1_sq : (1 : ℝ) ≤ (Real.log τ) ^ 2 := one_le_pow₀ hlogτ_ge1
    rw [hld_Φ, hld_F]
    have htri1 := norm_sub_le ((∑ ρ ∈ S, (mF ρ : ℂ) / (s - ρ)) + deriv L₀ (s - c)) (s - 1)⁻¹
    have htri2 := norm_add_le (∑ ρ ∈ S, (mF ρ : ℂ) / (s - ρ)) (deriv L₀ (s - c))
    dsimp only [C_ld]; nlinarith

end PaperLib.LSeries
