/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.LSeries.Quadratic.Character

/-!
# Bourgain Strip Subconvexity and Odd Quadratic Convexity Bounds

This module develops vertical-strip growth bounds for the Riemann zeta function `riemannZeta`
and for odd quadratic Dirichlet $L$-functions attached to negative fundamental discriminants,
proved under standard Lean axioms together with Bourgain's critical-line subconvexity pillar
`PaperLib.RiemannZeta.bourgain_criticalLine_subconvexity`:

1. **Pole-canceled zeta auxiliary (`PaperLib.RiemannZeta.poleCanceledZeta`)**:
   analytic on `Re z > -3 / 2`, bounded polynomially on `-1 / 2 ≤ Re z ≤ 7 / 2`
   (`PaperLib.RiemannZeta.exists_norm_poleCanceledZeta_le_on_strip`), and satisfying
   `‖poleCanceledZeta z‖ ≤ ‖ζ z‖` and `‖ζ z‖ ≤ 6 * ‖poleCanceledZeta z‖` away from `z = 1`.
2. **Bourgain's critical-line subconvexity pillar and strip interpolation**
   (`PaperLib.RiemannZeta.bourgain_criticalLine_subconvexity`,
   `PaperLib.RiemannZeta.bourgain_strip_subconvexity`):
   states Bourgain's decoupling subconvexity bound `‖ζ(1/2 + i t)‖ ≤ C * (1 + |t|) ^ (13/84 + ε)`
   as a canonical `megatheorem` and derives the interpolated critical-strip bound
   `‖ζ(σ + i t)‖ ≤ C * (1 + |t|) ^ (max ((13/42) * (1 - σ)) 0 + ε)` (`1/2 ≤ σ ≤ 1 + ε`,
   `1 ≤ |t|`) via the Phragmén–Lindelöf maximum principle, complemented under standard Lean axioms
   by the right-half-plane base case
   `PaperLib.RiemannZeta.norm_riemannZeta_add_mul_I_le_two_of_two_le` and the polar sharpness
   refutation `PaperLib.RiemannZeta.not_exists_uniform_strip_bound_without_im_gap`.
3. **Critical-strip convexity for odd negative fundamental discriminants**
   (`PaperLib.DirichletCharacter.exists_norm_LFunction_strip_le_of_neg_fundamentalDiscr`,
   `PaperLib.DirichletCharacter.pos_re_LFunction_one_of_neg_fundamentalDiscr`,
   `PaperLib.DirichletCharacter.nonneg_LFunction_one_of_neg_fundamentalDiscr`,
   `PaperLib.DirichletCharacter.im_LFunction_one_of_neg_fundamentalDiscr`):
   proved under standard Lean axioms using the odd functional equation
   `DirichletCharacter.LFunction_one_sub_eq_of_odd`, Stirling bounds, and Phragmén–Lindelöf
   interpolation.

## Main definitions

* `PaperLib.RiemannZeta.poleCanceledZeta`
* `PaperLib.RiemannZeta.BourgainCriticalLineSubconvexity`

## Main results

* `PaperLib.RiemannZeta.differentiableOn_poleCanceledZeta`,
  `PaperLib.RiemannZeta.continuous_poleCanceledZeta_line`,
  `PaperLib.RiemannZeta.norm_poleCanceledZeta_le_norm_riemannZeta`,
  `PaperLib.RiemannZeta.norm_riemannZeta_le_six_mul_norm_poleCanceledZeta`,
  `PaperLib.RiemannZeta.exists_norm_poleCanceledZeta_le_on_strip`
* `PaperLib.RiemannZeta.bourgain_criticalLine_subconvexity` (`megatheorem`),
  `PaperLib.RiemannZeta.bourgain_strip_subconvexity` (`@[megatheorem_corollary]`)
* `PaperLib.RiemannZeta.norm_riemannZeta_add_mul_I_le_two_of_two_le`,
  `PaperLib.RiemannZeta.not_exists_uniform_strip_bound_without_im_gap`
* `PaperLib.DirichletCharacter.odd_fundamentalDiscriminantChar_complex`,
  `PaperLib.DirichletCharacter.im_LFunction_one_of_neg_fundamentalDiscr`,
  `PaperLib.DirichletCharacter.pos_re_LFunction_one_of_neg_fundamentalDiscr`,
  `PaperLib.DirichletCharacter.nonneg_LFunction_one_of_neg_fundamentalDiscr`,
  `PaperLib.DirichletCharacter.exists_norm_LFunction_half_add_mul_I_le_of_odd`,
  `PaperLib.DirichletCharacter.exists_norm_LFunction_strip_le_of_neg_fundamentalDiscr`

## References

* J. Bourgain, *Decoupling, exponential sums and the Riemann zeta function*,
  J. Amer. Math. Soc. **30** (2017), no. 1, 205–224, `doi:10.1090/jams/860`.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (revised by
  D. R. Heath-Brown), Oxford University Press, Oxford, 1986.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed. (revised by H. L. Montgomery),
  Graduate Texts in Mathematics **74**, Springer-Verlag, New York, 1980,
  `doi:10.1007/978-1-4757-5927-3`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, Cambridge, 2006,
  `doi:10.1017/cbo9780511618314`.

## Tags

Riemann zeta function, subconvexity, Bourgain decoupling, Phragmén–Lindelöf,
Dirichlet L-function, odd quadratic character
-/

public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace PaperLib.RiemannZeta

/-! ### Section 1: Pole-canceled zeta auxiliary and Gaussian vertical-strip shift -/

/-- Pole-canceled auxiliary function `((z - 1) / (z + 2)) * ζ(z) = riemannZeta₁ z / (z + 2)`,
holomorphic on `{z : ℂ | -3 / 2 < z.re}`. -/
noncomputable def poleCanceledZeta (z : ℂ) : ℂ :=
  riemannZeta₁ z / (z + 2)

/-- `poleCanceledZeta` is complex-differentiable on `{z : ℂ | -3 / 2 < z.re}`. -/
lemma differentiableOn_poleCanceledZeta :
    DifferentiableOn ℂ poleCanceledZeta {z : ℂ | (-3 / 2 : ℝ) < z.re} := by
  intro z hz
  have hz_re : (-3 / 2 : ℝ) < z.re := hz
  have hz2 : z + 2 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, re_ofNat, zero_re] at this
    linarith
  exact (differentiable_riemannZeta₁ z |>.div
    (differentiableAt_id.add_const 2) hz2).differentiableWithinAt

/-- Continuity of `y ↦ poleCanceledZeta (x + y * I)` along vertical lines `x > -3 / 2`. -/
lemma continuous_poleCanceledZeta_line {x : ℝ} (hx : (-3 / 2 : ℝ) < x) :
    Continuous (fun y : ℝ ↦ poleCanceledZeta ((x : ℂ) + (y : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hopen : IsOpen {z : ℂ | (-3 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hmem : (x : ℂ) + (y : ℂ) * I ∈ {z : ℂ | (-3 / 2 : ℝ) < z.re} := by
    simp [hx]
  exact ContinuousAt.comp (g := poleCanceledZeta) (f := fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I)
    ((differentiableOn_poleCanceledZeta _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
    (by fun_prop)

private lemma poleCanceledZeta_eq_mul_riemannZeta {z : ℂ} (hz1 : z ≠ 1) :
    poleCanceledZeta z = ((z - 1) / (z + 2)) * riemannZeta z := by
  dsimp only [poleCanceledZeta]
  have hz : riemannZeta₁ z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul hz1]
    field_simp [sub_ne_zero.mpr hz1]
  rw [hz]
  ring

private lemma norm_sub_one_div_add_two_le_one {z : ℂ} (hz : (-1 / 2 : ℝ) ≤ z.re) :
    ‖(z - 1) / (z + 2)‖ ≤ 1 := by
  have hz2_pos : 0 < ‖z + 2‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg Complex.re h0
    simp only [add_re, re_ofNat, zero_re] at this
    linarith
  rw [norm_div, div_le_one hz2_pos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
    add_zero]
  nlinarith

/-- On `Re z ≥ -1 / 2` (`z ≠ 1`), `‖poleCanceledZeta z‖ ≤ ‖riemannZeta z‖`. -/
lemma norm_poleCanceledZeta_le_norm_riemannZeta {z : ℂ} (hz1 : z ≠ 1)
    (hz : (-1 / 2 : ℝ) ≤ z.re) :
    ‖poleCanceledZeta z‖ ≤ ‖riemannZeta z‖ := by
  rw [poleCanceledZeta_eq_mul_riemannZeta hz1, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_sub_one_div_add_two_le_one hz)

/-- On `1 / 2 ≤ Re z ≤ 3` with `1 ≤ |Im z|`, `‖riemannZeta z‖ ≤ 6 * ‖poleCanceledZeta z‖`. -/
lemma norm_riemannZeta_le_six_mul_norm_poleCanceledZeta {z : ℂ}
    (hlo : (1 / 2 : ℝ) ≤ z.re) (hhi : z.re ≤ 3) (him : 1 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 6 * ‖poleCanceledZeta z‖ := by
  have hz1 : z ≠ 1 := fun h0 ↦ by
    rw [h0, one_im, abs_zero] at him
    linarith
  have hz2 : z + 2 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, re_ofNat, zero_re] at this
    linarith
  have h_eq : riemannZeta z = ((z + 2) / (z - 1)) * poleCanceledZeta z := by
    rw [poleCanceledZeta_eq_mul_riemannZeta hz1]
    field_simp [sub_ne_zero.mpr hz1, hz2]
  have hrat : ‖(z + 2) / (z - 1)‖ ≤ 6 := by
    have hz1_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    rw [norm_div, div_le_iff₀ hz1_pos, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, re_ofNat, add_im, im_ofNat, add_zero, sub_re, one_re, sub_im, one_im,
      sub_zero]
    have him2 : 1 ≤ z.im ^ 2 := by
      have := pow_le_pow_left₀ zero_le_one him 2
      rwa [one_pow, sq_abs] at this
    nlinarith
  rw [h_eq, norm_mul]
  exact mul_le_mul_of_nonneg_right hrat (norm_nonneg _)

/-- Polynomial vertical-strip bound for `poleCanceledZeta` on `-1 / 2 ≤ Re z ≤ 7 / 2`. -/
lemma exists_norm_poleCanceledZeta_le_on_strip :
    ∃ C_G A_G : ℝ, 0 < C_G ∧ 1 ≤ A_G ∧ ∀ z : ℂ,
      (-1 / 2 : ℝ) ≤ z.re → z.re ≤ 7 / 2 → ‖poleCanceledZeta z‖ ≤ C_G * (1 + |z.im|) ^ A_G := by
  obtain ⟨Cs, As, hCs, _, hstrip⟩ :=
    _root_.RiemannZeta.exists_norm_riemannZeta_le_on_strip (-1 / 2) (7 / 2)
  have hcomp : IsCompact (Set.Icc (-1 / 2 : ℝ) (7 / 2) ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hcont :
      ContinuousOn poleCanceledZeta (Set.Icc (-1 / 2 : ℝ) (7 / 2) ×ℂ Set.Icc (-2 : ℝ) 2) := by
    refine differentiableOn_poleCanceledZeta.continuousOn.mono fun z hz ↦ ?_
    have hre := (Complex.mem_reProdIm.mp hz).1
    change (-3 / 2 : ℝ) < z.re
    linarith [hre.1]
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hcont
  set C_G : ℝ := max 1 M₀ + Cs
  set A_G : ℝ := max 1 As
  refine ⟨C_G, A_G, by positivity, le_max_left _ _, fun z hz_lo hz_hi ↦ ?_⟩
  have hbase : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
  by_cases him : |z.im| ≤ 1
  · have hmem : z ∈ Set.Icc (-1 / 2 : ℝ) (7 / 2) ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hz_lo, hz_hi⟩, by have := abs_le.mp him; constructor <;> linarith⟩
    have hbd := hM₀ z hmem
    have h1p : (1 : ℝ) ≤ (1 + |z.im|) ^ A_G := Real.one_le_rpow hbase (by positivity)
    calc ‖poleCanceledZeta z‖ ≤ M₀ := hbd
      _ ≤ C_G * 1 := by dsimp only [C_G]; linarith [le_max_right 1 M₀]
      _ ≤ C_G * (1 + |z.im|) ^ A_G := mul_le_mul_of_nonneg_left h1p (by positivity)
  · push Not at him
    have hz1 : z ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him; linarith
    calc ‖poleCanceledZeta z‖
        ≤ ‖riemannZeta z‖ := norm_poleCanceledZeta_le_norm_riemannZeta hz1 hz_lo
      _ ≤ Cs * (1 + |z.im|) ^ As := hstrip z hz_lo hz_hi him.le
      _ ≤ C_G * (1 + |z.im|) ^ A_G := by
          gcongr
          · dsimp only [C_G]; linarith [le_max_left 1 M₀]
          · exact le_max_right _ _


/-! ### Section 2: Bourgain's decoupling subconvexity pillar, strip interpolation, and sharpness -/

/-- Shared vertical-strip Phragmén–Lindelöf interpolation helper on `[a, b]` (`-2 ≤ a < b ≤ 2`). -/
private lemma vertical_strip_rpow_interp {f : ℂ → ℂ} {a b M₁ M₂ α C_g B_g : ℝ}
    (ha_lo : (-2 : ℝ) ≤ a) (hab : a < b) (hb_hi : b ≤ 2)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hα : 0 ≤ α) (hCg : 0 ≤ C_g) (hBg : 0 ≤ B_g)
    (hf_diff : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc a b))
    (hf_poly : ∀ w : ℂ, a < w.re → w.re < b → ‖f w‖ ≤ C_g * (1 + |w.im|) ^ B_g)
    (h_left : ∀ y : ℝ, ‖f ((a : ℂ) + (y : ℂ) * I)‖ ≤ M₁ * (1 + |y|) ^ α)
    (h_right : ∀ y : ℝ, ‖f ((b : ℂ) + (y : ℂ) * I)‖ ≤ M₂)
    {σ t : ℝ} (hσ_lo : a ≤ σ) (hσ_hi : σ ≤ b) :
    ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      max (M₁ * Real.exp 4 * (3 ^ α * (⌈α⌉₊.factorial : ℝ) * Real.exp (1 / 4 + 1)))
        (M₂ * Real.exp 4) * (1 + |t|) ^ (α * (b - σ) / (b - a)) := by
  set R : ℝ := 1 + |t|
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg t]
  have hR_pos : 0 < R := by linarith
  set k : ℕ := ⌈α⌉₊
  set K_α : ℝ := 3 ^ α * (k.factorial : ℝ) * Real.exp (1 / 4 + 1)
  set C_strip : ℝ := max (M₁ * Real.exp 4 * K_α) (M₂ * Real.exp 4)
  set F : ℂ → ℂ := fun w ↦
    f w * Complex.exp ((w - (t : ℂ) * I) ^ 2) *
      (R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ)))
  have hF_diff : DifferentiableOn ℂ F (Complex.re ⁻¹' Set.Icc a b) := fun w hw ↦ by
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((z - (t : ℂ) * I) ^ 2)) w :=
      ((differentiableAt_id.sub_const _).pow 2).cexp
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦
        (R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - z) / ((b - a : ℝ) : ℂ)))) w :=
      (((differentiableAt_const _).sub differentiableAt_id |>.const_mul _).div_const _
        |>.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hR_pos.ne'))
    exact ((hf_diff w hw).mul h1.differentiableWithinAt).mul h2.differentiableWithinAt
  have hF_diffCont : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo a b) :=
    ⟨hF_diff.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hF_diff.continuousOn.mono (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re))⟩
  have h_growth : ∃ A B : ℝ,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo a b)]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    set B_pow : ℝ := max 1 B_g
    refine ⟨1, B_pow, Asymptotics.IsBigO.of_bound (C_g * Real.exp 4 * 2 ^ B_g * R ^ (α + 1)) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)]
      with w hw_norm hw_mem
    have hfw := hf_poly w hw_mem.1 hw_mem.2
    have h1w : 1 + |w.im| ≤ 2 * ‖w‖ := by linarith [Complex.abs_im_le_norm w]
    have hpow_w : (1 + |w.im|) ^ B_g ≤ 2 ^ B_g * Real.exp (B_pow * ‖w‖ ^ (1 : ℝ)) := by
      have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hmul_log : Real.log ‖w‖ * B_g ≤ B_pow * ‖w‖ := by
        calc Real.log ‖w‖ * B_g = B_g * Real.log ‖w‖ := mul_comm _ _
          _ ≤ B_g * ‖w‖ := mul_le_mul_of_nonneg_left hlog hBg
          _ ≤ B_pow * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      have h2 : ‖w‖ ^ B_g ≤ Real.exp (B_pow * ‖w‖) := by
        rw [Real.rpow_def_of_pos (by linarith)]
        exact Real.exp_le_exp.mpr hmul_log
      calc (1 + |w.im|) ^ B_g ≤ (2 * ‖w‖) ^ B_g := Real.rpow_le_rpow (by positivity) h1w hBg
        _ = 2 ^ B_g * ‖w‖ ^ B_g := Real.mul_rpow zero_le_two (by linarith)
        _ ≤ 2 ^ B_g * Real.exp (B_pow * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
    have hexp_w : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤ Real.exp 4 := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
        simp [sq, Complex.mul_re]
      rw [hsq]
      have hwre2 : w.re ^ 2 ≤ 4 := by nlinarith [hw_mem.1, hw_mem.2]
      nlinarith [sq_nonneg (w.im - t)]
    have hRw : ‖(R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ)))‖ ≤ R ^ (α + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
      have hre_eq : (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ))).re =
          -α * (b - w.re) / (b - a) := by
        simp only [neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, div_ofReal_re]
        ring
      rw [hre_eq]
      refine Real.rpow_le_rpow_of_exponent_le hR_ge1 ?_
      have hnn : 0 ≤ α * (b - w.re) / (b - a) :=
        div_nonneg (mul_nonneg hα (by linarith [hw_mem.2])) (by linarith)
      have hneg : -α * (b - w.re) / (b - a) = -(α * (b - w.re) / (b - a)) := by ring
      linarith
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [F]; rw [norm_mul, norm_mul]
    calc ‖f w‖ * ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ *
            ‖(R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ)))‖
        ≤ (C_g * (2 ^ B_g * Real.exp (B_pow * ‖w‖ ^ (1 : ℝ)))) * Real.exp 4 * R ^ (α + 1) :=
          mul_le_mul (mul_le_mul (hfw.trans (mul_le_mul_of_nonneg_left hpow_w hCg))
            hexp_w (norm_nonneg _) (by positivity)) hRw (norm_nonneg _) (by positivity)
      _ = C_g * Real.exp 4 * 2 ^ B_g * R ^ (α + 1) * Real.exp (B_pow * ‖w‖ ^ (1 : ℝ)) := by ring
  have hF_right : ∀ w : ℂ, w.re = b → ‖F w‖ ≤ C_strip := fun w hw ↦ by
    set y : ℝ := w.im
    have hw_eq : w = (b : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [hw, y]
    have hfw : ‖f w‖ ≤ M₂ := by simpa [← hw_eq] using h_right y
    have hexp_w : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤ Real.exp 4 := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t) ^ 2 := by
        simp [sq, Complex.mul_re]
      rw [hsq, hw]; nlinarith [sq_nonneg (w.im - t)]
    have hRw : ‖(R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
      have hre_eq : (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ))).re = 0 := by
        simp only [neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, hw, sub_self, mul_zero,
          div_ofReal_re]
        ring
      rw [hre_eq, Real.rpow_zero]
    dsimp only [F]; rw [norm_mul, norm_mul, hRw, mul_one]
    exact (mul_le_mul hfw hexp_w (norm_nonneg _) (by positivity)).trans (le_max_right _ _)
  have hF_left : ∀ w : ℂ, w.re = a → ‖F w‖ ≤ C_strip := fun w hw ↦ by
    set y : ℝ := w.im
    have hw_eq : w = (a : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [hw, y]
    have hfw : ‖f w‖ ≤ M₁ * (1 + |y|) ^ α := by simpa [← hw_eq] using h_left y
    have h1y : 1 + |y| ≤ R * (1 + |y - t|) := by
      have htri : |y| ≤ |t| + |y - t| := by simpa [sub_add_cancel] using abs_add_le t (y - t)
      dsimp only [R]; nlinarith [abs_nonneg t, abs_nonneg (y - t)]
    have hpow_split : (1 + |y|) ^ α ≤ R ^ α * (1 + |y - t|) ^ α := by
      calc (1 + |y|) ^ α ≤ (R * (1 + |y - t|)) ^ α := Real.rpow_le_rpow (by positivity) h1y hα
        _ = R ^ α * (1 + |y - t|) ^ α := Real.mul_rpow hR_pos.le (by positivity)
    have hexp_w : ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ ≤
        Real.exp 4 * Real.exp (-((y - t) ^ 2)) := by
      rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : ((w - (t : ℂ) * I) ^ 2).re = w.re ^ 2 - (y - t) ^ 2 := by
        simp [sq, Complex.mul_re, y]
      rw [hsq, hw]; nlinarith
    have hRw : ‖(R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ)))‖ = R ^ (-α) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
      have hre_eq : (-((α : ℂ) * ((b : ℂ) - w) / ((b - a : ℝ) : ℂ))).re = -α := by
        simp only [neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, hw, div_ofReal_re]
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba]; ring
      rw [hre_eq]
    have hK_bd : (1 + |y - t|) ^ α * Real.exp (-((y - t) ^ 2)) ≤ K_α := by
      set u : ℝ := |y - t|
      have hu_nn : 0 ≤ u := abs_nonneg _
      have h1 : (1 + u) ^ α ≤ (1 + u) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil α)
      have h2 : (1 + u) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + u) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + u) (by positivity) k)).trans_eq (mul_comm _ _)
      have hq : 1 + u + -(y - t) ^ 2 ≤ 1 / 4 + 1 := by
        have hu2 : u ^ 2 = (y - t) ^ 2 := sq_abs _; nlinarith [sq_nonneg (u - 1 / 2)]
      have h3_ge : (1 : ℝ) ≤ 3 ^ α := Real.one_le_rpow (by norm_num) hα
      calc (1 + u) ^ α * Real.exp (-((y - t) ^ 2))
          ≤ (k.factorial : ℝ) * Real.exp (1 + u) * Real.exp (-((y - t) ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * Real.exp (1 + u + -(y - t) ^ 2) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * Real.exp (1 / 4 + 1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
        _ ≤ K_α := by
            calc (k.factorial : ℝ) * Real.exp (1 / 4 + 1)
                = 1 * ((k.factorial : ℝ) * Real.exp (1 / 4 + 1)) := (one_mul _).symm
              _ ≤ 3 ^ α * ((k.factorial : ℝ) * Real.exp (1 / 4 + 1)) := by gcongr
              _ = K_α := by dsimp only [K_α]; ring
    dsimp only [F]; rw [norm_mul, norm_mul, hRw]
    have hRR : R ^ α * R ^ (-α) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    calc ‖f w‖ * ‖Complex.exp ((w - (t : ℂ) * I) ^ 2)‖ * R ^ (-α)
        ≤ (M₁ * (R ^ α * (1 + |y - t|) ^ α)) *
            (Real.exp 4 * Real.exp (-((y - t) ^ 2))) * R ^ (-α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hfw.trans (mul_le_mul_of_nonneg_left hpow_split hM₁))
              hexp_w (norm_nonneg _) (by positivity)) (by positivity)
      _ = M₁ * Real.exp 4 * ((1 + |y - t|) ^ α * Real.exp (-((y - t) ^ 2))) *
            (R ^ α * R ^ (-α)) := by ring
      _ ≤ M₁ * Real.exp 4 * K_α * 1 := by rw [hRR]; gcongr
      _ ≤ C_strip := by rw [mul_one]; exact le_max_left _ _
  have h_mid := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow hab hF_diffCont
    h_growth hF_left hF_right (z := (σ : ℂ) + (t : ℂ) * I)
    (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, Set.mem_Icc]
        exact ⟨hσ_lo, hσ_hi⟩)
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hexp_s : ‖Complex.exp ((s - (t : ℂ) * I) ^ 2)‖ = Real.exp (σ ^ 2) := by
    have hdiff : s - (t : ℂ) * I = (σ : ℂ) := by simp [s]
    rw [hdiff, ← Complex.ofReal_pow, Complex.norm_exp, Complex.ofReal_re]
  have h_one_le_exp : 1 ≤ Real.exp (σ ^ 2) := Real.one_le_exp (sq_nonneg σ)
  set Eσ : ℝ := α * (b - σ) / (b - a)
  have hRs : ‖(R : ℂ) ^ (-((α : ℂ) * ((b : ℂ) - s) / ((b - a : ℝ) : ℂ)))‖ = R ^ (-Eσ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR_pos]
    congr 1
    simp only [neg_re, mul_re, ofReal_re, sub_re, add_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, sub_im, div_ofReal_re, s]
    dsimp only [Eσ]; ring
  dsimp only [F] at h_mid
  rw [norm_mul, norm_mul, hexp_s, hRs] at h_mid
  have h1 : ‖f s‖ * 1 * R ^ (-Eσ) ≤ C_strip :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_one_le_exp (norm_nonneg _)) (by positivity)).trans h_mid
  rwa [mul_one, Real.rpow_neg hR_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)] at h1

/-- Predicate asserting Bourgain's `13 / 84` decoupling subconvexity bound on `Re s = 1 / 2`:
for every `ε > 0`, there exists `C > 0` such that
`‖riemannZeta (1 / 2 + t * I)‖ ≤ C * (1 + |t|) ^ (13 / 84 + ε)` for all `t : ℝ`. -/
@[expose] def BourgainCriticalLineSubconvexity : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (13 / 84 + ε)

/-- **Bourgain's decoupling subconvexity bound** for `riemannZeta` on the critical line
`Re s = 1 / 2`, proved in J. Bourgain, *Decoupling, exponential sums and the Riemann zeta
function*, J. Amer. Math. Soc. 30 (2017), no. 1, 205–224, Theorem 5 (`13 / 84 ≈ 0.15476...`). -/
megatheorem bourgain_criticalLine_subconvexity : BourgainCriticalLineSubconvexity

/-- **Interpolated Bourgain strip subconvexity bound**: for every `ε > 0`, there exists `C > 0`
such that for all `σ ∈ [1/2, 1 + ε]` and all `t : ℝ` with `1 ≤ |t|`,
`‖riemannZeta (σ + t * I)‖ ≤ C * (1 + |t|) ^ (max ((13 / 42) * (1 - σ)) 0 + ε)`.
Derived from `PaperLib.RiemannZeta.bourgain_criticalLine_subconvexity` via the Phragmén–Lindelöf
vertical-strip maximum principle. -/
@[megatheorem_corollary]
theorem bourgain_strip_subconvexity {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 + ε → ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ (max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε) := by
  set η : ℝ := min (ε / 4) (1 / 2)
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨M₁, hM₁, hbour⟩ := bourgain_criticalLine_subconvexity η hη_pos
  obtain ⟨C_G, A_G, hCG, hAG, hG_bd⟩ := exists_norm_poleCanceledZeta_le_on_strip
  set α : ℝ := 13 / 84 + η
  set M₂ : ℝ := 1 + 1 / δ
  set C_strip : ℝ :=
    max (M₁ * Real.exp 4 * (3 ^ α * (⌈α⌉₊.factorial : ℝ) * Real.exp (1 / 4 + 1)))
      (M₂ * Real.exp 4)
  set C_out : ℝ := max (1 + 1 / δ) (6 * C_strip)
  refine ⟨C_out, by positivity, fun σ hσ_lo _ t ht ↦ ?_⟩
  rcases le_or_gt (1 + δ) σ with hσ_right | hσ_left
  · have hσ_gt1 : 1 < σ := by linarith
    have hζ := _root_.RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := (σ : ℂ) + (t : ℂ) * I) (by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        exact hσ_gt1)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] at hζ
    have hinv : 1 / (σ - 1) ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos (by linarith)
    have hpow : 1 ≤ (1 + |t|) ^ (max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (add_nonneg (le_max_right _ _) hε.le)
    calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 1 + 1 / (σ - 1) := hζ
      _ ≤ 1 + 1 / δ := by linarith
      _ ≤ C_out * 1 := by have : 1 + 1 / δ ≤ C_out := le_max_left _ _; linarith
      _ ≤ C_out * (1 + |t|) ^ (max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  · have hf_diff :
        DifferentiableOn ℂ poleCanceledZeta (Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) (1 + δ)) := by
      intro w hw
      have hw_gt : (-3 / 2 : ℝ) < w.re := by linarith [hw.1]
      have hopen : IsOpen {z : ℂ | (-3 / 2 : ℝ) < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      exact ((differentiableOn_poleCanceledZeta _ hw_gt).differentiableAt
        (hopen.mem_nhds hw_gt)).differentiableWithinAt
    have hf_poly : ∀ w : ℂ, (1 / 2 : ℝ) < w.re → w.re < 1 + δ →
        ‖poleCanceledZeta w‖ ≤ C_G * (1 + |w.im|) ^ A_G := fun w hw1 hw2 ↦
      hG_bd w (by linarith) (by linarith [min_le_right (ε / 4) (1 / 4)])
    have h_left : ∀ y : ℝ, ‖poleCanceledZeta ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ M₁ * (1 + |y|) ^ α :=
      fun y ↦ by
        have hw1 : (1 / 2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have h1 := norm_poleCanceledZeta_le_norm_riemannZeta hw1 (by simp; norm_num)
        exact h1.trans (by simpa [α] using hbour y)
    have h_right : ∀ y : ℝ, ‖poleCanceledZeta (((1 + δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M₂ := fun y ↦ by
      have hw1 : ((1 + δ : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      refine (norm_poleCanceledZeta_le_norm_riemannZeta hw1 (by simp; linarith)).trans ?_
      have hζ := _root_.RiemannZeta.norm_riemannZeta_le_one_add_inv
        (s := ((1 + δ : ℝ) : ℂ) + (y : ℂ) * I) (by simp; linarith)
      simpa [M₂] using hζ
    have h_interp := vertical_strip_rpow_interp (a := 1 / 2) (b := 1 + δ) (M₁ := M₁) (M₂ := M₂)
      (α := α) (C_g := C_G) (B_g := A_G) (by norm_num) (by linarith)
      (by linarith [min_le_right (ε / 4) (1 / 4)]) hM₁.le (by positivity)
      (by dsimp only [α]; positivity) hCG.le (by linarith) hf_diff hf_poly
      (fun y ↦ by
        simpa [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h_left y)
      h_right (σ := σ) (t := t) hσ_lo hσ_left.le
    have hE_le : α * (1 + δ - σ) / (1 + δ - 1 / 2) ≤ max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε := by
      have hden_eq : 1 + δ - (1 / 2 : ℝ) = 1 / 2 + δ := by ring
      rw [hden_eq]
      have hnum_nn : 0 ≤ α * (1 + δ - σ) := mul_nonneg (by dsimp only [α]; positivity) (by linarith)
      have hstep : α * (1 + δ - σ) / (1 / 2 + δ) ≤ 2 * α * (1 + δ - σ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hnum_nn]
      rcases le_or_gt σ 1 with _ | hσ1
      · have h1 : 2 * α * (1 + δ - σ) =
            (13 / 42 : ℝ) * (1 - σ) + 2 * η * (1 - σ) + 2 * α * δ := by
          dsimp only [α]; ring
        have h2 : 2 * η * (1 - σ) ≤ η := by nlinarith
        have h3 : 2 * α * δ ≤ 2 * δ := by
          have : α ≤ 1 := by dsimp only [α]; linarith [min_le_right (ε / 4) (1 / 2)]
          nlinarith
        have h4 : (13 / 42 : ℝ) * (1 - σ) + η + 2 * δ ≤
            max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε := by
          have := le_max_left ((13 / 42 : ℝ) * (1 - σ)) 0
          linarith
        linarith
      · have h1 : 2 * α * (1 + δ - σ) ≤ 2 * α * δ := by
          have : 1 + δ - σ ≤ δ := by linarith
          nlinarith [show 0 ≤ α by dsimp only [α]; positivity]
        have h2 : 2 * α * δ ≤ 2 * δ := by
          have : α ≤ 1 := by dsimp only [α]; linarith [min_le_right (ε / 4) (1 / 2)]
          nlinarith
        have h3 : 2 * δ ≤ max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε := by
          have := le_max_right ((13 / 42 : ℝ) * (1 - σ)) 0
          linarith
        linarith
    have hR_pow : (1 + |t|) ^ (α * (1 + δ - σ) / (1 + δ - 1 / 2)) ≤
        (1 + |t|) ^ (max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hE_le
    have hζ_to_G : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        6 * ‖poleCanceledZeta ((σ : ℂ) + (t : ℂ) * I)‖ :=
      norm_riemannZeta_le_six_mul_norm_poleCanceledZeta (by simp; linarith)
        (by
          have hle : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
          linarith [min_le_right (ε / 4) (1 / 4)])
        (by
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
          exact ht)
    have hC6 : 6 * C_strip ≤ C_out := le_max_right _ _
    calc ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ 6 * ‖poleCanceledZeta ((σ : ℂ) + (t : ℂ) * I)‖ := hζ_to_G
      _ ≤ 6 * (C_strip * (1 + |t|) ^ (α * (1 + δ - σ) / (1 + δ - 1 / 2))) := by gcongr
      _ = (6 * C_strip) * (1 + |t|) ^ (α * (1 + δ - σ) / (1 + δ - 1 / 2)) := by ring
      _ ≤ C_out * (1 + |t|) ^ (max ((13 / 42 : ℝ) * (1 - σ)) 0 + ε) :=
          mul_le_mul hC6 hR_pow (by positivity) (by positivity)

/-- **Unconditional base case** of strip bounds in `Re s ≥ 2`: `‖riemannZeta (σ + t * I)‖ ≤ 2`
with exponent `0` (proved under standard Lean axioms). -/
theorem norm_riemannZeta_add_mul_I_le_two_of_two_le {σ t : ℝ} (hσ : 2 ≤ σ) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
  have hre : (2 : ℝ) ≤ ((σ : ℂ) + (t : ℂ) * Complex.I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero]
    exact hσ
  exact ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re hre

/-- **Polar sharpness refutation**: there does not exist any uniform constant `C` bounding
`‖riemannZeta σ‖ ≤ C` across `σ ∈ [1/2, 3/2]`, witnessing the necessity of the height separation
`1 ≤ |t|` in `PaperLib.RiemannZeta.bourgain_strip_subconvexity`
(proved under standard Lean axioms). -/
theorem not_exists_uniform_strip_bound_without_im_gap :
    ¬ ∃ C : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 → ‖riemannZeta (σ : ℂ)‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * riemannZeta (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h0 : Tendsto (fun σ : ℝ ↦ (σ - 1) * max C 0) (𝓝[>] (1 : ℝ)) (𝓝 ((1 - 1) * max C 0)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).continuousWithinAt
      simpa using h0)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 3 / 2)] with σ hσ
    have hbd := hC σ (by linarith [hσ.1]) hσ.2.le
    rw [norm_mul, show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hσ.1.le)]
    exact mul_le_mul_of_nonneg_left (hbd.trans (le_max_left C 0)) (sub_nonneg.mpr hσ.1.le)
  have hres : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * riemannZeta (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun σ hσ ↦ by simpa using (Set.mem_Ioi.mp hσ).ne'))
  exact one_ne_zero (tendsto_nhds_unique hres hlim)

end PaperLib.RiemannZeta

/-! ### Section 3: Critical-strip convexity and `s = 1` positivity for odd fundamental
discriminants -/

namespace PaperLib.DirichletCharacter

open TauCeti.Multiquadratic

/-- The complex-valued Dirichlet character attached to a negative fundamental discriminant
`D₀ < 0` is odd (`χ_{D₀}(-1) = -1`), nonprincipal, and self-inverse. -/
lemma odd_fundamentalDiscriminantChar_complex {D₀ : ℤ}
    (hD₀ : Int.IsFundamentalDiscr D₀) (hD₀_neg : D₀ < 0) :
    let χ : _root_.DirichletCharacter ℂ D₀.natAbs :=
      fundamentalDiscriminantCharCast ℂ D₀ hD₀
    χ.Odd ∧ χ ≠ 1 ∧ χ⁻¹ = χ := by
  intro χ
  have hodd : χ.Odd := by
    rw [_root_.DirichletCharacter.Odd]
    have hneg1 : χ (-1) = ((fundamentalDiscriminantChar D₀ hD₀ (-1) : ℤ) : ℂ) := by
      simp [χ, fundamentalDiscriminantCharCast_apply]
    rw [hneg1, fundamentalDiscriminantChar_neg_one hD₀, Int.sign_eq_neg_one_of_neg hD₀_neg]
    norm_num
  have hne1 : χ ≠ 1 := by
    dsimp only [χ]
    intro h1
    rw [fundamentalDiscriminantCharCast_eq_one_iff (R := ℂ) hD₀] at h1
    omega
  have hquad : χ.IsQuadratic := by
    dsimp only [χ]; exact fundamentalDiscriminantCharCast_isQuadratic (R := ℂ) hD₀
  exact ⟨hodd, hne1, hquad.inv⟩

/-- For a negative fundamental discriminant `D₀ < 0`, `Im (L(1, χ_{D₀})) = 0`. -/
theorem im_LFunction_one_of_neg_fundamentalDiscr {D₀ : ℤ}
    (hD₀ : Int.IsFundamentalDiscr D₀) (hD₀_neg : D₀ < 0) :
    (@_root_.DirichletCharacter.LFunction D₀.natAbs hD₀.neZero_natAbs
      (fundamentalDiscriminantCharCast ℂ D₀ hD₀) 1).im = 0 := by
  let _ : NeZero D₀.natAbs := hD₀.neZero_natAbs
  obtain ⟨_, hne1, _⟩ := odd_fundamentalDiscriminantChar_complex hD₀ hD₀_neg
  have hpos := _root_.DirichletCharacter.LFunction_apply_one_pos
    (fundamentalDiscriminantCharCast_isQuadratic hD₀) hne1
  exact (Complex.pos_iff.mp hpos).2.symm

/-- For a negative fundamental discriminant `D₀ < 0`, `0 < Re (L(1, χ_{D₀}))` and hence
`0 < L(1, χ_{D₀})` in the complex order. -/
theorem pos_re_LFunction_one_of_neg_fundamentalDiscr {D₀ : ℤ}
    (hD₀ : Int.IsFundamentalDiscr D₀) (hD₀_neg : D₀ < 0) :
    0 < (@_root_.DirichletCharacter.LFunction D₀.natAbs hD₀.neZero_natAbs
      (fundamentalDiscriminantCharCast ℂ D₀ hD₀) 1).re := by
  let _ : NeZero D₀.natAbs := hD₀.neZero_natAbs
  obtain ⟨_, hne1, _⟩ := odd_fundamentalDiscriminantChar_complex hD₀ hD₀_neg
  have hpos := _root_.DirichletCharacter.LFunction_apply_one_pos
    (fundamentalDiscriminantCharCast_isQuadratic hD₀) hne1
  exact (Complex.pos_iff.mp hpos).1

/-- Real nonnegativity `0 ≤ (L(1, χ_{D₀})).re` for a negative fundamental discriminant `D₀ < 0`. -/
theorem nonneg_LFunction_one_of_neg_fundamentalDiscr {D₀ : ℤ}
    (hD₀ : Int.IsFundamentalDiscr D₀) (hD₀_neg : D₀ < 0) :
    0 ≤ (@_root_.DirichletCharacter.LFunction D₀.natAbs hD₀.neZero_natAbs
      (fundamentalDiscriminantCharCast ℂ D₀ hD₀) 1).re :=
  (pos_re_LFunction_one_of_neg_fundamentalDiscr hD₀ hD₀_neg).le

private lemma norm_LFunction_le_one_add_inv {q : ℕ} [NeZero q]
    (χ : _root_.DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs
  have hsum1 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hzeta_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re)) :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).summable
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)‖ ≤
      ((n : ℝ) + 1) ^ (-s.re) := fun n ↦ by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hn.le, ← one_div]
    push_cast
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  have hzeta_real : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) ≤ 1 + 1 / (s.re - 1) := by
    have hz_eq : riemannZeta (s.re : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hn.le, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hn.le,
        Complex.ofReal_cpow hn.le]
    have hnorm : ‖riemannZeta (s.re : ℂ)‖ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (by positivity) _)]
    rw [← hnorm]
    exact _root_.RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hs)
  rw [χ.LFunction_eq_LSeries hs, LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  exact (norm_tsum_le_tsum_norm hsum1.norm).trans
    ((hsum1.norm.tsum_le_tsum hterm_le hzeta_sum).trans hzeta_real)

/-- Odd primitive character `L`-function convexity bound on the critical line `Re s = 1 / 2`. -/
theorem exists_norm_LFunction_half_add_mul_I_le_of_odd {N : ℕ} [NeZero N]
    {χ : _root_.DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (1 / 4 + ε) := by
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C₀, A₀, B₀, hC₀, _, hB₀, hL_bd⟩ :=
    _root_.DirichletCharacter.exists_norm_LFunction_le_on_strip (-η) (1 + η)
  obtain ⟨_, c₂, _, hc₂, hstir⟩ :=
    _root_.RiemannZeta.exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  set M_r : ℝ := 1 + 1 / η
  set C_feq : ℝ := 2 * (N : ℝ) ^ (1 / 2 + η) * c₂ * M_r
  set α : ℝ := 1 / 2 + η
  set C_strip : ℝ :=
    max (C_feq * Real.exp 4 * (3 ^ α * (⌈α⌉₊.factorial : ℝ) * Real.exp (1 / 4 + 1)))
      (M_r * Real.exp 4)
  refine ⟨C_strip, by positivity, fun t ↦ ?_⟩
  have h_diff : DifferentiableOn ℂ χ.LFunction (Complex.re ⁻¹' Set.Icc (-η) (1 + η)) :=
    (_root_.DirichletCharacter.differentiable_LFunction hne).differentiableOn
  have h_poly : ∀ w : ℂ, -η < w.re → w.re < 1 + η →
      ‖χ.LFunction w‖ ≤ (C₀ * (N : ℝ) ^ A₀ * 4 ^ B₀) * (1 + |w.im|) ^ B₀ := fun w hw1 hw2 ↦ by
    have h1 := hL_bd χ hχ hne w hw1.le hw2.le
    have hbase : |w.im| + 4 ≤ 4 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
    have hpow : (|w.im| + 4) ^ B₀ ≤ (4 * (1 + |w.im|)) ^ B₀ :=
      Real.rpow_le_rpow (by positivity) hbase (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    calc ‖χ.LFunction w‖ ≤ C₀ * (N : ℝ) ^ A₀ * (|w.im| + 4) ^ B₀ := h1
      _ ≤ C₀ * (N : ℝ) ^ A₀ * (4 ^ B₀ * (1 + |w.im|) ^ B₀) := by gcongr
      _ = (C₀ * (N : ℝ) ^ A₀ * 4 ^ B₀) * (1 + |w.im|) ^ B₀ := by ring
  have h_right : ∀ y : ℝ, ‖χ.LFunction (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M_r := fun y ↦ by
    have h1 := norm_LFunction_le_one_add_inv χ (s := ((1 + η : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp; linarith)
    simpa [M_r] using h1
  have h_left : ∀ y : ℝ, ‖χ.LFunction (((-η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      C_feq * (1 + |y|) ^ α := fun y ↦ by
    set w : ℂ := ((-η : ℝ) : ℂ) + (y : ℂ) * I
    set z : ℂ := 1 - w
    have hz_re : z.re = 1 + η := by simp [z, w]
    have hz_im : z.im = -y := by simp [z, w]
    have hfe := _root_.DirichletCharacter.LFunction_one_sub_eq_of_odd hχ hne ho (s := z)
      (by rw [hz_re]; linarith)
    rw [show 1 - z = w by simp [z]] at hfe
    have hLz : ‖χ⁻¹.LFunction z‖ ≤ M_r := by
      have h1 := norm_LFunction_le_one_add_inv χ⁻¹ (by linarith : 1 < z.re)
      rwa [hz_re, add_sub_cancel_left] at h1
    have hN_pow : ‖(N : ℂ) ^ (z - 1 / 2)‖ = (N : ℝ) ^ α := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
        (Nat.cast_pos.mpr (NeZero.pos N))]
      congr 1; simp [hz_re, α]; ring
    have hG : ‖Complex.Gamma z‖ ≤ c₂ * (1 + |y|) ^ α * Real.exp (-π * |y| / 2) := by
      have hg := (hstir z (by linarith : (1 / 4 : ℝ) ≤ z.re) (by linarith : z.re ≤ 2)).2
      rwa [hz_re, hz_im, abs_neg, show 1 + η - 1 / 2 = α by dsimp only [α]; ring] at hg
    have hsin : ‖Complex.sin (π * z / 2)‖ ≤ Real.exp (π * |y| / 2) := by
      rw [Complex.sin]
      have him1 : (π * z / 2 * I).re = -(π * z.im / 2) := by
        simp [Complex.mul_re, Complex.div_ofNat_re]
      have him2 : (-(π * z / 2) * I).re = π * z.im / 2 := by
        simp [Complex.mul_re, Complex.div_ofNat_re]
      calc ‖(Complex.exp (-(π * z / 2) * I) - Complex.exp (π * z / 2 * I)) * I / 2‖
          = ‖Complex.exp (-(π * z / 2) * I) - Complex.exp (π * z / 2 * I)‖ * ‖I‖ / 2 := by
              rw [norm_div, norm_mul, Complex.norm_ofNat]
        _ ≤ (‖Complex.exp (-(π * z / 2) * I)‖ + ‖Complex.exp (π * z / 2 * I)‖) * 1 / 2 := by
              rw [Complex.norm_I]; gcongr; exact norm_sub_le _ _
        _ = (Real.exp (π * z.im / 2) + Real.exp (-(π * z.im / 2))) / 2 := by
              rw [Complex.norm_exp, Complex.norm_exp, him1, him2, mul_one]
        _ ≤ (Real.exp (π * |y| / 2) + Real.exp (π * |y| / 2)) / 2 := by
              rw [hz_im]
              gcongr
              · have : -y ≤ |y| := neg_le_abs y; nlinarith [Real.pi_pos]
              · have : -(-y) ≤ |y| := by rw [neg_neg]; exact le_abs_self _
                nlinarith [Real.pi_pos]
        _ = Real.exp (π * |y| / 2) := by ring
    have h2pi : ‖(2 * (π : ℂ)) ^ (-z)‖ ≤ 1 := by
      have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re, hz_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
    have hroot : ‖χ.rootNumber‖ = 1 :=
      _root_.DirichletCharacter.norm_rootNumber_of_isPrimitive hχ
    rw [hfe, Complex.Gammaℂ_def]
    have hrew : χ.rootNumber * (N : ℂ) ^ (z - 1 / 2) *
        (2 * (2 * (π : ℂ)) ^ (-z) * Complex.Gamma z) * Complex.sin (π * z / 2) *
        χ⁻¹.LFunction z =
        χ.rootNumber * (N : ℂ) ^ (z - 1 / 2) * ((2 : ℂ) * (2 * (π : ℂ)) ^ (-z)) *
          (Complex.Gamma z * Complex.sin (π * z / 2)) * χ⁻¹.LFunction z := by ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, hroot, one_mul, hN_pow]
    have h2pi2 : ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-z)‖ ≤ 2 := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    have hGs_bd : ‖Complex.Gamma z * Complex.sin (π * z / 2)‖ ≤ c₂ * (1 + |y|) ^ α := by
      rw [norm_mul]
      calc ‖Complex.Gamma z‖ * ‖Complex.sin (π * z / 2)‖
          ≤ (c₂ * (1 + |y|) ^ α * Real.exp (-π * |y| / 2)) * Real.exp (π * |y| / 2) :=
            mul_le_mul hG hsin (norm_nonneg _) (by positivity)
        _ = c₂ * (1 + |y|) ^ α * (Real.exp (-π * |y| / 2) * Real.exp (π * |y| / 2)) := by ring
        _ = c₂ * (1 + |y|) ^ α := by
            rw [← Real.exp_add, show -π * |y| / 2 + π * |y| / 2 = 0 by ring, Real.exp_zero, mul_one]
    calc (N : ℝ) ^ α * ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-z)‖ *
          ‖Complex.Gamma z * Complex.sin (π * z / 2)‖ * ‖χ⁻¹.LFunction z‖
        ≤ (N : ℝ) ^ α * 2 * (c₂ * (1 + |y|) ^ α) * M_r := by gcongr
      _ = C_feq * (1 + |y|) ^ α := by dsimp only [C_feq, α]; ring
  have h_interp := PaperLib.RiemannZeta.vertical_strip_rpow_interp (a := -η) (b := 1 + η)
    (M₁ := C_feq) (M₂ := M_r) (α := α) (C_g := C₀ * (N : ℝ) ^ A₀ * 4 ^ B₀) (B_g := B₀)
    (by linarith) (by linarith) (by linarith) (by positivity) (by positivity)
    (by dsimp only [α]; positivity) (by positivity) (by linarith)
    h_diff h_poly (fun y ↦ by simpa using h_left y) h_right (σ := 1 / 2) (t := t)
    (by linarith) (by linarith)
  have hexp_eq : α * (1 + η - 1 / 2) / (1 + η - -η) = 1 / 4 + η / 2 := by
    have hden : 1 + 2 * η ≠ 0 := by linarith
    dsimp only [α]
    rw [show 1 + η - -η = 1 + 2 * η by ring]
    field_simp [hden]; ring
  have hR_mono : (1 + |t|) ^ (1 / 4 + η / 2) ≤ (1 + |t|) ^ (1 / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
      (by linarith [min_le_left (ε / 2) (1 / 2)])
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [← h12]
  exact h_interp.trans (by rw [hexp_eq]; exact mul_le_mul_of_nonneg_left hR_mono (by positivity))

/-- **Critical-strip convexity bound for odd negative fundamental discriminants**: for any negative
fundamental discriminant `D₀ < 0` and any `ε > 0`, there exists `C > 0` such that for all
`σ ∈ [1/2, 1 + ε]` and all `t : ℝ`,
`‖L(σ + t * I, χ_{D₀})‖ ≤ C * (1 + |t|) ^ (max ((1 / 2) * (1 - σ)) 0 + ε)` (proved under
standard Lean axioms). -/
theorem exists_norm_LFunction_strip_le_of_neg_fundamentalDiscr {D₀ : ℤ}
    (hD₀ : Int.IsFundamentalDiscr D₀) (hD₀_neg : D₀ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 + ε → ∀ t : ℝ,
      ‖@_root_.DirichletCharacter.LFunction D₀.natAbs hD₀.neZero_natAbs
        (fundamentalDiscriminantCharCast ℂ D₀ hD₀) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (1 + |t|) ^ (max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε) := by
  let _ : NeZero D₀.natAbs := hD₀.neZero_natAbs
  set χ : _root_.DirichletCharacter ℂ D₀.natAbs := fundamentalDiscriminantCharCast ℂ D₀ hD₀
  have hprim : χ.IsPrimitive := isPrimitive_fundamentalDiscriminantCharCast hD₀
  obtain ⟨ho, hne, _⟩ := odd_fundamentalDiscriminantChar_complex hD₀ hD₀_neg
  set η : ℝ := min (ε / 4) (1 / 2)
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hη_le : η ≤ ε / 4 := min_le_left _ _
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  obtain ⟨M₁, hM₁, hhalf⟩ := exists_norm_LFunction_half_add_mul_I_le_of_odd hprim hne ho hη_pos
  obtain ⟨C₀, A₀, B₀, hC₀, _, hB₀, hL_bd⟩ :=
    _root_.DirichletCharacter.exists_norm_LFunction_le_on_strip (1 / 2) (1 + δ)
  set α : ℝ := 1 / 4 + η
  set M₂ : ℝ := 1 + 1 / δ
  set C_strip : ℝ :=
    max (M₁ * Real.exp 4 * (3 ^ α * (⌈α⌉₊.factorial : ℝ) * Real.exp (1 / 4 + 1)))
      (M₂ * Real.exp 4)
  set C_out : ℝ := max M₂ C_strip
  refine ⟨C_out, by positivity, fun σ hσ_lo _ t ↦ ?_⟩
  rcases le_or_gt (1 + δ) σ with hσ_right | hσ_left
  · have hL := norm_LFunction_le_one_add_inv χ (s := (σ : ℂ) + (t : ℂ) * I)
      (by simp; linarith)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero] at hL
    have hinv : 1 / (σ - 1) ≤ 1 / δ := one_div_le_one_div_of_le hδ_pos (by linarith)
    have hpow : 1 ≤ (1 + |t|) ^ (max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (add_nonneg (le_max_right _ _) hε.le)
    calc ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 1 + 1 / (σ - 1) := hL
      _ ≤ M₂ := by dsimp only [M₂]; linarith
      _ ≤ C_out * 1 := by have : M₂ ≤ C_out := le_max_left _ _; linarith
      _ ≤ C_out * (1 + |t|) ^ (max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  · have hf_diff : DifferentiableOn ℂ χ.LFunction (Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) (1 + δ)) :=
      (_root_.DirichletCharacter.differentiable_LFunction hne).differentiableOn
    have hf_poly : ∀ w : ℂ, (1 / 2 : ℝ) < w.re → w.re < 1 + δ →
        ‖χ.LFunction w‖ ≤ (C₀ * (D₀.natAbs : ℝ) ^ A₀ * 4 ^ B₀) * (1 + |w.im|) ^ B₀ :=
      fun w hw1 hw2 ↦ by
        have h1 := hL_bd χ hprim hne w hw1.le hw2.le
        have hbase : |w.im| + 4 ≤ 4 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
        have hpow : (|w.im| + 4) ^ B₀ ≤ (4 * (1 + |w.im|)) ^ B₀ :=
          Real.rpow_le_rpow (by positivity) hbase (by linarith)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
        calc ‖χ.LFunction w‖ ≤ C₀ * (D₀.natAbs : ℝ) ^ A₀ * (|w.im| + 4) ^ B₀ := h1
          _ ≤ C₀ * (D₀.natAbs : ℝ) ^ A₀ * (4 ^ B₀ * (1 + |w.im|) ^ B₀) := by gcongr
          _ = (C₀ * (D₀.natAbs : ℝ) ^ A₀ * 4 ^ B₀) * (1 + |w.im|) ^ B₀ := by ring
    have h_right : ∀ y : ℝ, ‖χ.LFunction (((1 + δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M₂ := fun y ↦ by
      have h1 := norm_LFunction_le_one_add_inv χ (s := ((1 + δ : ℝ) : ℂ) + (y : ℂ) * I)
        (by simp; linarith)
      simpa [M₂] using h1
    have h_interp := PaperLib.RiemannZeta.vertical_strip_rpow_interp (a := 1 / 2) (b := 1 + δ)
      (M₁ := M₁) (M₂ := M₂) (α := α) (C_g := C₀ * (D₀.natAbs : ℝ) ^ A₀ * 4 ^ B₀) (B_g := B₀)
      (by norm_num) (by linarith) (by linarith [min_le_right (ε / 4) (1 / 4)])
      hM₁.le (by positivity) (by dsimp only [α]; positivity) (by positivity) (by linarith)
      hf_diff hf_poly
      (fun y ↦ by
        simpa [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, α] using hhalf y)
      h_right (σ := σ) (t := t) hσ_lo hσ_left.le
    have hE_le : α * (1 + δ - σ) / (1 + δ - 1 / 2) ≤ max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε := by
      have hden_eq : 1 + δ - (1 / 2 : ℝ) = 1 / 2 + δ := by ring
      rw [hden_eq]
      have hnum_nn : 0 ≤ α * (1 + δ - σ) := mul_nonneg (by dsimp only [α]; positivity) (by linarith)
      have hstep : α * (1 + δ - σ) / (1 / 2 + δ) ≤ 2 * α * (1 + δ - σ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hnum_nn]
      rcases le_or_gt σ 1 with _ | hσ1
      · have h1 : 2 * α * (1 + δ - σ) =
            (1 / 2 : ℝ) * (1 - σ) + 2 * η * (1 - σ) + 2 * α * δ := by
          dsimp only [α]; ring
        have h2 : 2 * η * (1 - σ) ≤ η := by nlinarith
        have h3 : 2 * α * δ ≤ 2 * δ := by
          have : α ≤ 1 := by dsimp only [α]; linarith [min_le_right (ε / 4) (1 / 2)]
          nlinarith
        have h4 : (1 / 2 : ℝ) * (1 - σ) + η + 2 * δ ≤
            max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε := by
          have := le_max_left ((1 / 2 : ℝ) * (1 - σ)) 0
          linarith
        linarith
      · have h1 : 2 * α * (1 + δ - σ) ≤ 2 * α * δ := by
          have : 1 + δ - σ ≤ δ := by linarith
          nlinarith [show 0 ≤ α by dsimp only [α]; positivity]
        have h2 : 2 * α * δ ≤ 2 * δ := by
          have : α ≤ 1 := by dsimp only [α]; linarith [min_le_right (ε / 4) (1 / 2)]
          nlinarith
        have h3 : 2 * δ ≤ max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε := by
          have := le_max_right ((1 / 2 : ℝ) * (1 - σ)) 0
          linarith
        linarith
    have hR_pow : (1 + |t|) ^ (α * (1 + δ - σ) / (1 + δ - 1 / 2)) ≤
        (1 + |t|) ^ (max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hE_le
    calc ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ C_strip * (1 + |t|) ^ (α * (1 + δ - σ) / (1 + δ - 1 / 2)) := h_interp
      _ ≤ C_out * (1 + |t|) ^ (max ((1 / 2 : ℝ) * (1 - σ)) 0 + ε) :=
          mul_le_mul (le_max_right _ _) hR_pow (by positivity) (by positivity)

end PaperLib.DirichletCharacter
