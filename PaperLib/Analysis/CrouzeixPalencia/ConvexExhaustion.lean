module

public import PaperLib.Analysis.CrouzeixPalencia.Basic

import PaperLib.Analysis.CrouzeixPalencia.PolarGauge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Contour.Curve.Reparam
import TauCeti.Analysis.Contour.Dixon.H2.Diff

/-!
# Smooth Convex Domain Exhaustion Around Compact Convex Sets

Proves that every nonempty compact convex set in an open planar set is enclosed in a smooth
convex domain.

## Main declarations

- `Complex.exists_smoothConvexBoundary_between`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval

namespace Complex

section PolarBoundary

private theorem convex_polarDomain (z₀ : ℂ) (p : ℕ) (F : Finset (StrongDual ℝ ℂ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Convex ℝ {w : ℂ | polarGauge p F ε₀ (w - z₀) < 1} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq] at hx hy ⊢
  have hc : a • x + b • y - z₀ = a • (x - z₀) + b • (y - z₀) := by
    have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc a • x + b • y - z₀
        = (a : ℂ) * x + (b : ℂ) * y - ((a : ℂ) + (b : ℂ)) * z₀ := by
            rw [Complex.real_smul, Complex.real_smul, hab_c, one_mul]
      _ = a • (x - z₀) + b • (y - z₀) := by
            rw [Complex.real_smul, Complex.real_smul]; ring
  rw [hc]
  calc polarGauge p F ε₀ (a • (x - z₀) + b • (y - z₀))
      ≤ a * polarGauge p F ε₀ (x - z₀) + b * polarGauge p F ε₀ (y - z₀) :=
        (convexOn_polarGauge p F hε₀).2 (mem_univ _) (mem_univ _) ha hb hab
    _ < a * 1 + b * 1 := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simp [hy]
        · nlinarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]
    _ = 1 := by linarith

/-- Frontier characterization of the polar gauge sublevel domain
$\Omega = \{z \in \mathbb{C} : G(z - z_0) < 1\}$. -/
private theorem frontier_polarDomain_eq_range_polarCurve (z₀ : ℂ) (p : ℕ)
    (F : Finset (StrongDual ℝ ℂ)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    frontier {z : ℂ | polarGauge p F ε₀ (z - z₀) < 1} =
      Set.range (polarCurve z₀ p F ε₀) := by
  have hG_cont : Continuous (polarGauge p F ε₀) := (contDiff_polarGauge p F ε₀).continuous
  have hΩ_open : IsOpen {z : ℂ | polarGauge p F ε₀ (z - z₀) < 1} :=
    isOpen_lt (hG_cont.comp (continuous_id.sub continuous_const)) continuous_const
  have hcl_eq : closure {z : ℂ | polarGauge p F ε₀ (z - z₀) < 1} =
      {z : ℂ | polarGauge p F ε₀ (z - z₀) ≤ 1} := by
    apply Set.Subset.antisymm
    · exact closure_minimal
        (fun z (hz : polarGauge p F ε₀ (z - z₀) < 1) ↦
          show polarGauge p F ε₀ (z - z₀) ≤ 1 from le_of_lt hz)
        (isClosed_le (hG_cont.comp (continuous_id.sub continuous_const)) continuous_const)
    · intro z hz
      rw [Set.mem_ofPred_eq] at hz
      rcases lt_or_eq_of_le hz with hlt | heq
      · exact subset_closure hlt
      · rw [mem_closure_iff_seq_limit]
        let c_seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 1 + 1)
        let u_seq : ℕ → ℂ := fun n ↦ z₀ + (c_seq n) • (z - z₀)
        refine ⟨u_seq, fun n ↦ ?_, ?_⟩
        · rw [Set.mem_ofPred_eq]
          dsimp only [u_seq]
          rw [add_sub_cancel_left]
          have hc_pos : 0 < c_seq n := by
            dsimp only [c_seq]
            have : (1 : ℝ) / ((n : ℝ) + 1 + 1) < 1 :=
              div_lt_one (by positivity) |>.mpr (by linarith)
            linarith
          have hc_lt1 : c_seq n < 1 := by dsimp only [c_seq]; exact sub_lt_self 1 (by positivity)
          rw [polarGauge_smul_nonneg p F ε₀ hc_pos.le, heq, mul_one]
          exact pow_lt_one₀ hc_pos.le hc_lt1 (by omega)
        · have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) := by
            simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have htend : Tendsto c_seq atTop (𝓝 1) := by
            simpa only [c_seq, sub_zero] using tendsto_const_nhds.sub hzero
          have hlim := (tendsto_const_nhds (x := z₀)).add (htend.smul_const (z - z₀))
          simpa [u_seq] using hlim
  rw [hΩ_open.frontier_eq, hcl_eq]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, Set.mem_range]
  constructor
  · rintro ⟨hle, hge⟩
    have heq : polarGauge p F ε₀ (z - z₀) = 1 := le_antisymm hle hge
    have hw_ne : z - z₀ ≠ 0 := by
      intro h0; rw [h0, polarGauge_zero] at heq; norm_num at heq
    have hw_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr hw_ne
    let u : ℂ := (z - z₀) / ‖z - z₀‖
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos, div_self hw_pos.ne']
    let θ : ℝ := u.arg
    have hu_eq : Complex.exp (Complex.I * (θ : ℂ)) = u := by
      dsimp only [θ]
      have h := Complex.norm_mul_exp_arg_mul_I u
      rwa [hu_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    refine ⟨θ, ?_⟩
    have hscale : z - z₀ = ‖z - z₀‖ • Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [hu_eq]; dsimp only [u]
      rw [Complex.real_smul]
      have hc0 : (‖z - z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      field_simp [hc0]
    have hG_scale : polarGauge p F ε₀ (z - z₀) =
        ‖z - z₀‖ ^ (2 * p + 4) * polarGauge p F ε₀ (Complex.exp (Complex.I * (θ : ℂ))) := by
      conv_lhs => rw [hscale]
      exact polarGauge_smul_nonneg p F ε₀ hw_pos.le _
    have hr_pow : polarRadius p F ε₀ θ ^ (2 * p + 4) *
        polarGauge p F ε₀ (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      have h1 := polarGauge_polarRadius_exp_I_mul p F hε₀ θ
      rwa [polarGauge_smul_nonneg p F ε₀ (polarRadius_pos p F hε₀ θ).le] at h1
    have hq_pos : 0 < polarGauge p F ε₀ (Complex.exp (Complex.I * (θ : ℂ))) :=
      lt_of_lt_of_le hε₀ (polarGauge_exp_I_mul_ge p F ε₀ θ)
    have hpow_eq : ‖z - z₀‖ ^ (2 * p + 4) = polarRadius p F ε₀ θ ^ (2 * p + 4) :=
      mul_right_cancel₀ hq_pos.ne' (by rw [← hG_scale, heq, hr_pow])
    have hr_eq : ‖z - z₀‖ = polarRadius p F ε₀ θ :=
      pow_left_inj₀ hw_pos.le (polarRadius_pos p F hε₀ θ).le (by omega) |>.mp hpow_eq
    rw [polarCurve_apply, ← hr_eq, ← Complex.real_smul, ← hscale, add_sub_cancel]
  · rintro ⟨θ, rfl⟩
    have heq : polarGauge p F ε₀ (polarCurve z₀ p F ε₀ θ - z₀) = 1 := by
      rw [polarCurve_apply, add_sub_cancel_left, ← Complex.real_smul]
      exact polarGauge_polarRadius_exp_I_mul p F hε₀ θ
    exact ⟨heq.le, heq.ge⟩

/-- Strict inward tangent-half-plane positivity for the unit-speed reparameterization of the polar
gauge curve. -/
private theorem inner_outwardNormal_polarCurve_pos (z₀ : ℂ) (p : ℕ)
    (F : Finset (StrongDual ℝ ℂ)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {Θ : ℝ → ℝ}
    (hΘ_deriv : ∀ s, HasDerivAt Θ ((‖deriv (polarCurve z₀ p F ε₀) (Θ s)‖)⁻¹) s)
    {z : ℂ} (hz : polarGauge p F ε₀ (z - z₀) < 1) (s : ℝ) :
    0 < ((deriv (polarCurve z₀ p F ε₀ ∘ Θ) s / Complex.I) *
      star ((polarCurve z₀ p F ε₀ ∘ Θ) s - z)).re := by
  let γ := polarCurve z₀ p F ε₀
  let θ : ℝ := Θ s
  let w : ℂ := γ θ - z₀
  have hspd_pos : 0 < ‖deriv γ θ‖ :=
    lt_of_lt_of_le (polarRadius_pos p F hε₀ θ) (radius_le_norm_deriv_polarCurve z₀ p F hε₀ θ)
  have hd_comp : deriv (γ ∘ Θ) s = (‖deriv γ θ‖)⁻¹ • deriv γ θ := by
    have hdγ := ((contDiff_polarCurve z₀ p F hε₀).differentiable (by decide) θ).hasDerivAt
    exact (HasDerivAt.scomp s hdγ (hΘ_deriv s)).deriv
  let ν : ℂ := deriv (γ ∘ Θ) s / Complex.I
  have hν_norm : ‖ν‖ = 1 := by
    dsimp only [ν]
    rw [hd_comp, norm_div, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspd_pos),
      Complex.norm_I, div_one, inv_mul_cancel₀ hspd_pos.ne']
  have hνu : ν * star ν = 1 := by
    rw [Complex.star_def, mul_comm, Complex.conj_mul', hν_norm, Complex.ofReal_one, one_pow]
  let Λ : ℂ →L[ℝ] ℝ := fderiv ℝ (polarGauge p F ε₀) w
  have hΛ_tan : Λ (Complex.I * ν) = 0 := by
    have hIν : Complex.I * ν = deriv (γ ∘ Θ) s := by
      dsimp only [ν]; field_simp [Complex.I_ne_zero]
    rw [hIν, hd_comp, map_smul, smul_eq_mul]
    have hconst : ∀ τ : ℝ, polarGauge p F ε₀ (γ τ - z₀) = 1 := fun τ ↦ by
      dsimp only [γ]
      rw [polarCurve_apply, add_sub_cancel_left, ← Complex.real_smul]
      exact polarGauge_polarRadius_exp_I_mul p F hε₀ τ
    have hd_zero : HasDerivAt (fun τ ↦ polarGauge p F ε₀ (γ τ - z₀)) 0 θ := by
      simpa [hconst] using hasDerivAt_const θ (1 : ℝ)
    have hd_chain : HasDerivAt (fun τ ↦ polarGauge p F ε₀ (γ τ - z₀)) (Λ (deriv γ θ)) θ := by
      have hg := ((contDiff_polarGauge p F ε₀).differentiable (by decide) w).hasFDerivAt
      have hγd :=
        ((contDiff_polarCurve z₀ p F hε₀).differentiable (by decide) θ).hasDerivAt.sub_const z₀
      exact hg.comp_hasDerivAt θ hγd
    rw [hd_chain.unique hd_zero, mul_zero]
  have hΛ_repr : ∀ v : ℂ, Λ v = (ν * star v).re * Λ ν := by
    intro v
    have hv_orth : v = (ν * star v).re • ν + ((Complex.I * ν) * star v).re • (Complex.I * ν) := by
      have h1 : (ν * star v).re = (v * star ν).re := by
        have hst : ν * star v = star (v * star ν) := by rw [star_mul, star_star, mul_comm]
        rw [hst, Complex.star_def, conj_re]
      have h2 : ((Complex.I * ν) * star v).re = (v * star ν).im := by
        have hst : (Complex.I * ν) * star v = Complex.I * star (v * star ν) := by
          rw [star_mul, star_star, mul_assoc]
        rw [hst, Complex.I_mul_re, Complex.star_def, conj_im, neg_neg]
      rw [h1, h2]
      calc v = v * (ν * star ν) := by rw [hνu, mul_one]
        _ = (v * star ν) * ν := by ring
        _ = (((v * star ν).re : ℂ) + ((v * star ν).im : ℂ) * Complex.I) * ν := by
            rw [Complex.re_add_im]
        _ = (v * star ν).re • ν + (v * star ν).im • (Complex.I * ν) := by
            simp only [Complex.real_smul]; ring
    conv_lhs => rw [hv_orth]
    rw [map_add, map_smul, map_smul, hΛ_tan, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hGw : polarGauge p F ε₀ w = 1 := by
    dsimp only [w, γ]
    rw [polarCurve_apply, add_sub_cancel_left, ← Complex.real_smul]
    exact polarGauge_polarRadius_exp_I_mul p F hε₀ θ
  have hΛ_w_pos : 0 < Λ w := by
    dsimp only [Λ]
    rw [fderiv_polarGauge_self p F ε₀ w, hGw, mul_one]
    exact_mod_cast (by omega : 0 < 2 * p + 4)
  have hν_w_pos : 0 < (ν * star w).re := by
    let sp : ℝ := ‖deriv γ θ‖
    have hsp_pos : 0 < sp := hspd_pos
    let u₀ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hu_norm : ‖u₀‖ = 1 := by dsimp only [u₀]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have huu : u₀ * star u₀ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
    let dr : ℝ := deriv (polarRadius p F ε₀) θ
    let r : ℝ := polarRadius p F ε₀ θ
    change 0 < (((deriv (γ ∘ Θ) s / Complex.I) * star (γ θ - z₀))).re
    rw [hd_comp]
    change 0 < (((sp⁻¹ • deriv (polarCurve z₀ p F ε₀) θ) / Complex.I) *
      star (polarCurve z₀ p F ε₀ θ - z₀)).re
    rw [(hasDerivAt_polarCurve z₀ p F hε₀ θ).deriv, polarCurve_apply, add_sub_cancel_left]
    change 0 < (((sp⁻¹ • (((dr : ℂ) + Complex.I * (r : ℂ)) * u₀)) / Complex.I) *
      star ((r : ℂ) * u₀)).re
    have hprod : ((sp⁻¹ • (((dr : ℂ) + Complex.I * (r : ℂ)) * u₀)) / Complex.I) *
        star ((r : ℂ) * u₀) =
        (((sp⁻¹ * r ^ 2 : ℝ) : ℂ) - Complex.I * ((sp⁻¹ * dr * r : ℝ) : ℂ)) := by
      rw [Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      calc (((sp⁻¹ : ℝ) : ℂ) * (((dr : ℂ) + Complex.I * (r : ℂ)) * u₀) / Complex.I) *
              (star u₀ * (r : ℂ))
          = (u₀ * star u₀) *
              ((((sp⁻¹ : ℝ) : ℂ) * ((dr : ℂ) + Complex.I * (r : ℂ)) * (r : ℂ)) / Complex.I) := by
              field_simp [Complex.I_ne_zero]
        _ = (((sp⁻¹ * r ^ 2 : ℝ) : ℂ) - Complex.I * ((sp⁻¹ * dr * r : ℝ) : ℂ)) := by
              rw [huu, one_mul]
              push_cast
              field_simp [Complex.I_ne_zero]
              ring_nf
              simp [Complex.I_sq]
    rw [hprod]
    simp only [sub_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, sub_zero]
    exact mul_pos (inv_pos.mpr hsp_pos) (pow_pos (polarRadius_pos p F hε₀ θ) 2)
  have hΛ_ν_pos : 0 < Λ ν := by
    have h := hΛ_repr w
    rw [h] at hΛ_w_pos
    exact pos_of_mul_pos_right hΛ_w_pos hν_w_pos.le
  have hsubgrad := fderiv_polarGauge_le_sub p F hε₀ w (z - z₀)
  have hdiff_eq : (z - z₀) - w = -((γ ∘ Θ) s - z) := by
    dsimp only [w, θ, Function.comp_apply]; ring
  change Λ ((z - z₀) - w) ≤ polarGauge p F ε₀ (z - z₀) - polarGauge p F ε₀ w at hsubgrad
  rw [hdiff_eq, map_neg, hGw] at hsubgrad
  have hΛ_pos : 0 < Λ ((γ ∘ Θ) s - z) := by linarith
  rw [hΛ_repr] at hΛ_pos
  exact pos_of_mul_pos_left hΛ_pos hΛ_ν_pos.le

/-- Winding integral identity $\int_0^L \frac{\sigma'(s)}{\sigma(s) - z}\,ds = 2\pi i$ for all
$z \in \Omega$ on the polar gauge domain. -/
private theorem winding_integral_polarCurve_eq (z₀ : ℂ) (p : ℕ)
    (F : Finset (StrongDual ℝ ℂ)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {L : ℝ}
    {Θ : ℝ → ℝ} (hΘ_c2 : ContDiff ℝ 2 Θ) (hΘ_zero : Θ 0 = 0) (hΘ_L : Θ L = 2 * Real.pi)
    {z : ℂ} (hz : polarGauge p F ε₀ (z - z₀) < 1) :
    ∫ s in (0 : ℝ)..L,
      ((polarCurve z₀ p F ε₀ ∘ Θ) s - z)⁻¹ * deriv (polarCurve z₀ p F ε₀ ∘ Θ) s =
      2 * (Real.pi : ℂ) * Complex.I := by
  let γ := polarCurve z₀ p F ε₀
  let Ω : Set ℂ := {w : ℂ | polarGauge p F ε₀ (w - z₀) < 1}
  have hG_cont : Continuous (polarGauge p F ε₀) := (contDiff_polarGauge p F ε₀).continuous
  have hΩ_open : IsOpen Ω := isOpen_lt (hG_cont.comp (continuous_id.sub continuous_const))
    continuous_const
  have hΩ_conv : Convex ℝ Ω := convex_polarDomain z₀ p F hε₀
  have hγ_not_Ω : ∀ θ : ℝ, γ θ ∉ Ω := by
    intro θ hmem
    rw [Set.mem_ofPred_eq] at hmem
    dsimp only [γ] at hmem
    rw [polarCurve_apply, add_sub_cancel_left, ← Complex.real_smul,
      polarGauge_polarRadius_exp_I_mul p F hε₀ θ] at hmem
    exact lt_irrefl 1 hmem
  have hreparam : (∫ s in (0 : ℝ)..L, ((γ ∘ Θ) s - z)⁻¹ * deriv (γ ∘ Θ) s) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ - z)⁻¹ * deriv γ θ := by
    have hΘ_diff := hΘ_c2.differentiable (by decide)
    have hΘ_dcont := hΘ_c2.continuous_deriv (by decide)
    have hγ_diff := (contDiff_polarCurve z₀ p F hε₀).differentiable (by decide)
    have hγ_dcont := (contDiff_polarCurve z₀ p F hε₀).continuous_deriv (by decide)
    have hf_cont : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (γ '' (Θ '' uIcc 0 L)) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun w hw ↦ by
        rcases hw with ⟨θ, _, rfl⟩
        intro heq
        have hwz : γ θ = z := sub_eq_zero.mp heq
        exact hγ_not_Ω θ (hwz.symm ▸ hz)
    have hrep := TauCeti.Contour.integral_deriv_smul_comp_reparam (a := 0) (b := L)
      (γ := γ) (φ := Θ) (φ' := deriv Θ) (f := fun w : ℂ ↦ (w - z)⁻¹)
      (fun s _ ↦ (hΘ_diff s).hasDerivAt) hΘ_dcont.continuousOn
      (fun θ _ ↦ hγ_diff θ) hγ_dcont.continuousOn hf_cont
    rw [hΘ_zero, hΘ_L] at hrep
    simpa only [smul_eq_mul, mul_comm (deriv _ _)] using hrep
  rw [hreparam]
  let W : ℂ → ℂ := fun w ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ - w)⁻¹ * deriv γ θ
  have hW_dixon : W = TauCeti.Contour.dixonH2 (fun _ ↦ 1) γ 0 (2 * Real.pi) := by
    ext w
    rw [TauCeti.Contour.dixonH2_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [one_div]
  have hW_deriv_zero : ∀ w ∈ Ω, HasDerivAt W 0 w := by
    intro w hw
    rw [hW_dixon]
    have hγ_c2 := contDiff_polarCurve z₀ p F hε₀
    have hoff : ∀ θ ∈ uIcc 0 (2 * Real.pi), γ θ ≠ w :=
      fun θ _ heq ↦ hγ_not_Ω θ (by simpa only [heq] using hw)
    have hd := TauCeti.Contour.hasDerivAt_dixonH2 (f := fun _ ↦ (1 : ℂ))
      hγ_c2.continuous.continuousOn hoff
    refine hd.congr_deriv ?_
    have hprim : ∀ θ ∈ uIcc 0 (2 * Real.pi),
        HasDerivAt (fun τ ↦ -(γ τ - w)⁻¹) (1 / (γ θ - w) ^ 2 * deriv γ θ) θ := by
      intro θ hθ
      have hne : γ θ - w ≠ 0 := sub_ne_zero.mpr (hoff θ hθ)
      have hdγ := (hγ_c2.differentiable (by decide) θ).hasDerivAt.sub_const w
      have hd_inv : HasDerivAt (fun τ ↦ -(γ τ - w)⁻¹) (-(-deriv γ θ / (γ θ - w) ^ 2)) θ :=
        (hdγ.inv hne).neg
      exact hd_inv.congr_deriv (by ring)
    have hint_sq : IntervalIntegrable (fun θ ↦ 1 / (γ θ - w) ^ 2 * deriv γ θ)
        volume 0 (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_
        (hγ_c2.continuous_deriv (by decide)).continuousOn)
      exact continuousOn_const.div ((hγ_c2.continuous.continuousOn.sub continuousOn_const).pow 2)
        fun θ hθ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hoff θ hθ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_sq]
    have hp : γ (2 * Real.pi) = γ 0 := by
      simpa only [γ, zero_add] using periodic_polarCurve z₀ p F ε₀ 0
    rw [hp, sub_self]
  have hz₀_mem : z₀ ∈ Ω := by
    rw [Set.mem_ofPred_eq, sub_self, polarGauge_zero]; exact zero_lt_one
  have hW_const : W z = W z₀ :=
    hΩ_open.is_const_of_deriv_eq_zero hΩ_conv.isPreconnected
      (fun w hw ↦ (hW_deriv_zero w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hW_deriv_zero w hw).deriv) hz hz₀_mem
  change W z = 2 * (Real.pi : ℂ) * Complex.I
  rw [hW_const]
  dsimp only [W]
  have hcongr_z₀ : ∀ θ : ℝ, (γ θ - z₀)⁻¹ * deriv γ θ =
      ((deriv (polarRadius p F ε₀) θ / polarRadius p F ε₀ θ : ℝ) : ℂ) + Complex.I := by
    intro θ
    dsimp only [γ]
    rw [(hasDerivAt_polarCurve z₀ p F hε₀ θ).deriv, polarCurve_apply, add_sub_cancel_left]
    have hr_ne : ((polarRadius p F ε₀ θ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (polarRadius_pos p F hε₀ θ).ne'
    have hu_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp [hr_ne, hu_ne]
  simp_rw [hcongr_z₀]
  have hr_c2 := contDiff_polarRadius p F hε₀
  have hcont_rlog : Continuous (fun θ : ℝ ↦
      ((deriv (polarRadius p F ε₀) θ / polarRadius p F ε₀ θ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((hr_c2.continuous_deriv (by decide)).div hr_c2.continuous
      fun θ ↦ (polarRadius_pos p F hε₀ θ).ne')
  rw [intervalIntegral.integral_add (hcont_rlog.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)]
  have hlog_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((deriv (polarRadius p F ε₀) θ / polarRadius p F ε₀ θ : ℝ) : ℂ) = 0 := by
    have hreal_int : IntervalIntegrable
        (fun θ ↦ deriv (polarRadius p F ε₀) θ / polarRadius p F ε₀ θ) volume 0 (2 * Real.pi) :=
      ((hr_c2.continuous_deriv (by decide)).div hr_c2.continuous
        fun θ ↦ (polarRadius_pos p F hε₀ θ).ne').intervalIntegrable _ _
    have hcomm := (Complex.ofRealCLM.intervalIntegral_comp_comm hreal_int).symm
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    have hftc : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (polarRadius p F ε₀) θ / polarRadius p F ε₀ θ =
        Real.log (polarRadius p F ε₀ (2 * Real.pi)) - Real.log (polarRadius p F ε₀ 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ Real.log (polarRadius p F ε₀ θ)) (fun θ _ ↦ ?_) hreal_int
      have hdr := (hr_c2.differentiable (by decide) θ).hasDerivAt
      exact hdr.log (polarRadius_pos p F hε₀ θ).ne'
    have hp := periodic_polarRadius p F ε₀ 0
    rw [zero_add] at hp
    rw [hftc, hp, sub_self, Complex.ofReal_zero]
  rw [hlog_zero, zero_add, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast; ring

/-- Construction of a `SmoothConvexBoundary` structure on the polar gauge sublevel set
$\Omega = \{z \in \mathbb{C} : G(z - z_0) < 1\}$. -/
private noncomputable def smoothConvexBoundaryOfPolarGauge (z₀ : ℂ) (p : ℕ)
    (F : Finset (StrongDual ℝ ℂ)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    SmoothConvexBoundary {z : ℂ | polarGauge p F ε₀ (z - z₀) < 1} := by
  let γ := polarCurve z₀ p F ε₀
  let ϑ : ℝ → ℝ := fun θ ↦ ‖deriv γ θ‖
  have hϑ_c1 : ContDiff ℝ 1 ϑ := contDiff_one_polarSpeed z₀ p F hε₀
  have hϑ_per : Function.Periodic ϑ (2 * Real.pi) := by
    intro θ
    dsimp only [ϑ]
    have hd : HasDerivAt (fun t ↦ γ (t + 2 * Real.pi)) (deriv γ (θ + 2 * Real.pi)) θ := by
      let tr : ℝ → ℝ := fun t ↦ t + 2 * Real.pi
      have hd1 := ((contDiff_polarCurve z₀ p F hε₀).differentiable (by decide) (tr θ)).hasDerivAt
      have hd2 : HasDerivAt tr 1 θ := by
        change HasDerivAt (fun t : ℝ ↦ id t + 2 * Real.pi) 1 θ
        exact (hasDerivAt_id θ).add_const (2 * Real.pi)
      exact (HasDerivAt.scomp θ hd1 hd2).congr_deriv (one_smul ℝ _)
    have heq : (fun t ↦ γ (t + 2 * Real.pi)) = γ := funext (periodic_polarCurve z₀ p F ε₀)
    rw [heq] at hd
    rw [← hd.deriv]
  have hex_min := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_isMinOn
    ⟨0, le_rfl, by positivity⟩ (contDiff_polarRadius p F hε₀).continuous.continuousOn
  let r_min_pt : ℝ := hex_min.choose
  have hr_min : IsMinOn (polarRadius p F ε₀) (Icc 0 (2 * Real.pi)) r_min_pt :=
    hex_min.choose_spec.2
  let c_min : ℝ := polarRadius p F ε₀ r_min_pt
  have hc_pos : 0 < c_min := polarRadius_pos p F hε₀ r_min_pt
  have hϑ_ge : ∀ θ : ℝ, c_min ≤ ϑ θ := by
    intro θ
    let red : ℝ := θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hred_mem : red ∈ Icc 0 (2 * Real.pi) :=
      ⟨by linarith [(le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))],
       by linarith [(div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))]⟩
    have hr_per : polarRadius p F ε₀ red = polarRadius p F ε₀ θ :=
      (periodic_polarRadius p F ε₀).sub_int_mul_eq ⌊θ / (2 * Real.pi)⌋
    calc c_min ≤ polarRadius p F ε₀ red := isMinOn_iff.mp hr_min red hred_mem
      _ = polarRadius p F ε₀ θ := hr_per
      _ ≤ ϑ θ := radius_le_norm_deriv_polarCurve z₀ p F hε₀ θ
  have hex := Real.exists_arclength_inverse hϑ_c1 hϑ_per hc_pos hϑ_ge
  let L : ℝ := hex.choose
  let S : ℝ → ℝ := hex.choose_spec.choose
  let Θ : ℝ → ℝ := hex.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec
  have hL_pos : 0 < L := hspec.1
  have hΘ_c2 : ContDiff ℝ 2 Θ := hspec.2.1
  have hΘ_strict : StrictMono Θ := hspec.2.2.1
  have hΘ_left : ∀ θ, Θ (S θ) = θ := hspec.2.2.2.1
  have hΘ_zero : Θ 0 = 0 := hspec.2.2.2.2.2.1
  have hΘ_L : Θ L = 2 * Real.pi := hspec.2.2.2.2.2.2.1
  have hΘ_per : ∀ s, Θ (s + L) = Θ s + 2 * Real.pi := hspec.2.2.2.2.2.2.2.1
  have hΘ_deriv : ∀ s, HasDerivAt Θ ((ϑ (Θ s))⁻¹) s := hspec.2.2.2.2.2.2.2.2
  refine
    { arcLength := L
      arcLength_pos := hL_pos
      param := γ ∘ Θ
      contDiff_param := (contDiff_polarCurve z₀ p F hε₀).comp hΘ_c2
      periodic_param := fun s ↦ by
        dsimp only [Function.comp_apply, γ]
        rw [hΘ_per s, periodic_polarCurve z₀ p F ε₀ (Θ s)]
      norm_deriv_param := fun s ↦ by
        have hdγ := ((contDiff_polarCurve z₀ p F hε₀).differentiable (by decide) (Θ s)).hasDerivAt
        have hd := (HasDerivAt.scomp s hdγ (hΘ_deriv s)).deriv
        have hpos : 0 < ϑ (Θ s) := lt_of_lt_of_le hc_pos (hϑ_ge (Θ s))
        rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      injOn_param := fun s₁ hs₁ s₂ hs₂ heq ↦ by
        rw [Set.mem_Ico] at hs₁ hs₂
        have hθ₁ : Θ s₁ ∈ Ico 0 (2 * Real.pi) :=
          ⟨hΘ_zero ▸ hΘ_strict.monotone hs₁.1, hΘ_L ▸ hΘ_strict hs₁.2⟩
        have hθ₂ : Θ s₂ ∈ Ico 0 (2 * Real.pi) :=
          ⟨hΘ_zero ▸ hΘ_strict.monotone hs₂.1, hΘ_L ▸ hΘ_strict hs₂.2⟩
        simp only [Function.comp_apply, γ, polarCurve_apply] at heq
        have hmul_eq := add_left_cancel heq
        have hnorm_eq : polarRadius p F ε₀ (Θ s₁) = polarRadius p F ε₀ (Θ s₂) := by
          have hn := congrArg norm hmul_eq
          have he1 : ‖Complex.exp (Complex.I * ((Θ s₁ : ℝ) : ℂ))‖ = 1 := by
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          have he2 : ‖Complex.exp (Complex.I * ((Θ s₂ : ℝ) : ℂ))‖ = 1 := by
            rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (polarRadius_pos p F hε₀ _), he1, he2] using hn
        rw [hnorm_eq] at hmul_eq
        have hr0 : ((polarRadius p F ε₀ (Θ s₂) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (polarRadius_pos p F hε₀ (Θ s₂)).ne'
        have hexp_eq := mul_left_cancel₀ hr0 hmul_eq
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
        obtain ⟨k, hk⟩ := hexp_eq
        have him := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, one_mul, mul_one,
          zero_add, add_zero] at him
        have h2pi_re : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by norm_cast
        rw [h2pi_re] at him
        have hk0 : k = 0 := by
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hklt | hkgt
          · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
            nlinarith [hθ₁.1, hθ₂.2, Real.pi_pos]
          · have hge : (1 : ℝ) ≤ k := by exact_mod_cast hkgt
            nlinarith [hθ₁.2, hθ₂.1, Real.pi_pos]
        subst hk0
        simp only [Int.cast_zero, zero_mul, add_zero] at him
        exact hΘ_strict.injective him
      isOpen_domain := isOpen_lt
        ((contDiff_polarGauge p F ε₀).continuous.comp (continuous_id.sub continuous_const))
        continuous_const
      isBounded_domain := by
        rw [Metric.isBounded_iff_subset_closedBall z₀]
        refine ⟨(1 / ε₀) ^ (1 / ((2 * p + 4 : ℕ) : ℝ)), fun z hz ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ε₀ * ‖z - z₀‖ ^ (2 * p + 4) ≤ 1 :=
          (polarGauge_ge_eps_norm_pow p F ε₀ (z - z₀)).trans (le_of_lt hz)
        have hpow_le : ‖z - z₀‖ ^ (2 * p + 4) ≤ 1 / ε₀ := (le_div_iff₀' hε₀).mpr h1
        have hm0 : ((2 * p + 4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * p + 4 ≠ 0)
        calc ‖z - z₀‖ = (‖z - z₀‖ ^ (2 * p + 4)) ^ (1 / ((2 * p + 4 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hm0,
                Real.rpow_one]
          _ ≤ (1 / ε₀) ^ (1 / ((2 * p + 4 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
      nonempty_domain :=
        ⟨z₀, by rw [Set.mem_ofPred_eq, sub_self, polarGauge_zero]; exact zero_lt_one⟩
      convex_domain := convex_polarDomain z₀ p F hε₀
      frontier_eq_range := by
        rw [frontier_polarDomain_eq_range_polarCurve z₀ p F hε₀]
        ext z; simp only [Set.mem_range, Function.comp_apply]
        exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨S θ, by dsimp only [γ]; rw [hΘ_left, hθ]⟩, fun ⟨s, hs⟩ ↦ ⟨Θ s, hs⟩⟩
      inner_outwardNormal_pos := fun z hz s ↦
        inner_outwardNormal_polarCurve_pos z₀ p F hε₀ hΘ_deriv hz s
      winding_integral_eq := fun z hz ↦
        winding_integral_polarCurve_eq z₀ p F hε₀ hΘ_c2 hΘ_zero hΘ_L hz }

end PolarBoundary

section SmoothExhaustionTheorem

/-- Finite separating functional family between a nonempty compact convex set $K$ ($z_0 \in K$) and
an open neighborhood $U \supseteq K$. -/
private theorem exists_separating_functional_finset {K U : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hU_open : IsOpen U) (hKU : K ⊆ U)
    {R : ℝ} (hR_pos : 0 < R) (hK_ball : K ⊆ Metric.ball z₀ R) :
    ∃ F : Finset (StrongDual ℝ ℂ),
      (∀ ℓ ∈ F, ∀ z ∈ K, ℓ (z - z₀) < 1) ∧
      (∀ w : ℂ, w ∉ U → ∃ ℓ ∈ F, 1 < ℓ (w - z₀)) := by
  classical
  let M_shell : Set ℂ := Metric.closedBall z₀ (2 * R) \ U
  have hM_compact : IsCompact M_shell := (isCompact_closedBall z₀ (2 * R)).diff hU_open
  have hex_sep : ∀ w : ℂ, ∃ ℓ : StrongDual ℝ ℂ,
      (∀ z ∈ K, ℓ (z - z₀) < 1) ∧ (w ∈ M_shell → 1 < ℓ (w - z₀)) := by
    intro w
    by_cases hw : w ∈ M_shell
    · have hw_not_K : w ∉ K := fun h ↦ hw.2 (hKU h)
      obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed hK_convex hK_compact
        (convex_singleton w) isClosed_singleton (Set.disjoint_singleton_right.mpr hw_not_K)
      have hb_w : b < f w := hb w (Set.mem_singleton w)
      have ha_z₀ : f z₀ < a := ha z₀ hz₀
      let mid : ℝ := (a + b) / 2 - f z₀
      have hmid_pos : 0 < mid := by dsimp only [mid]; linarith
      refine ⟨mid⁻¹ • f, fun z hz ↦ ?_, fun _ ↦ ?_⟩
      · rw [smul_apply, smul_eq_mul, map_sub, inv_mul_lt_iff₀ hmid_pos, mul_one]
        dsimp only [mid]; linarith [ha z hz]
      · rw [smul_apply, smul_eq_mul, map_sub, lt_inv_mul_iff₀ hmid_pos, mul_one]
        dsimp only [mid]; linarith
    · exact ⟨0, fun _ _ ↦ by simp, fun h ↦ False.elim (hw h)⟩
  choose ℓ_sep hℓ_K hℓ_M using hex_sep
  obtain ⟨S_pts, hS_cov⟩ := hM_compact.elim_nhds_subcover
    (fun w ↦ {v : ℂ | 1 < ℓ_sep w (v - z₀)})
    fun w hw ↦ IsOpen.mem_nhds
      (isOpen_lt continuous_const ((ℓ_sep w).continuous.comp (continuous_id.sub continuous_const)))
      (hℓ_M w hw)
  let c_box : ℝ := 5 / (6 * R)
  let F_box : Finset (StrongDual ℝ ℂ) :=
    {c_box • Complex.reCLM, (-c_box) • Complex.reCLM,
     c_box • Complex.imCLM, (-c_box) • Complex.imCLM}
  let F : Finset (StrongDual ℝ ℂ) := S_pts.image ℓ_sep ∪ F_box
  refine ⟨F, fun ℓ hℓ z hz ↦ ?_, fun w hw_not_U ↦ ?_⟩
  · rw [Finset.mem_union] at hℓ
    rcases hℓ with h_img | h_box
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h_img
      exact hℓ_K w z hz
    · have hzn : ‖z - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hK_ball hz
      have hre_lt : |(z - z₀).re| < R := (Complex.abs_re_le_norm _).trans_lt hzn
      have him_lt : |(z - z₀).im| < R := (Complex.abs_im_le_norm _).trans_lt hzn
      have hcR : c_box * R = 5 / 6 := by dsimp only [c_box]; field_simp [hR_pos.ne']
      simp only [F_box, Finset.mem_insert, Finset.mem_singleton] at h_box
      rcases h_box with rfl | rfl | rfl | rfl
      · simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul]
        nlinarith [le_abs_self (z - z₀).re]
      · simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul]
        nlinarith [neg_abs_le (z - z₀).re]
      · simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]
        nlinarith [le_abs_self (z - z₀).im]
      · simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]
        nlinarith [neg_abs_le (z - z₀).im]
  · by_cases hw_ball : w ∈ Metric.closedBall z₀ (2 * R)
    · have hw_M : w ∈ M_shell := ⟨hw_ball, hw_not_U⟩
      have hw_u := hS_cov.2 hw_M
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hw_u
      obtain ⟨p_pt, hp_in, hp_gt⟩ := hw_u
      exact ⟨ℓ_sep p_pt, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp_in), hp_gt⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw_ball
      have hsq_gt : (2 * R) ^ 2 < (w - z₀).re ^ 2 + (w - z₀).im ^ 2 := by
        have hn : (2 * R) ^ 2 < ‖w - z₀‖ ^ 2 := by nlinarith [norm_nonneg (w - z₀)]
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hn
      have hmax_gt : (6 / 5 : ℝ) * R < |(w - z₀).re| ∨ (6 / 5 : ℝ) * R < |(w - z₀).im| := by
        by_contra hnot
        rw [not_or, not_lt, not_lt] at hnot
        have h1 : (w - z₀).re ^ 2 ≤ ((6 / 5 : ℝ) * R) ^ 2 := by
          rw [← sq_abs]; nlinarith [hnot.1, abs_nonneg (w - z₀).re]
        have h2 : (w - z₀).im ^ 2 ≤ ((6 / 5 : ℝ) * R) ^ 2 := by
          rw [← sq_abs]; nlinarith [hnot.2, abs_nonneg (w - z₀).im]
        nlinarith [sq_pos_of_pos hR_pos]
      have hcR : c_box * ((6 / 5 : ℝ) * R) = 1 := by
        dsimp only [c_box]; field_simp [hR_pos.ne']
      rcases hmax_gt with hre | him
      · rcases lt_abs.mp hre with hpos | hneg
        · refine ⟨c_box • Complex.reCLM, Finset.mem_union_right _ (by simp [F_box]), ?_⟩
          simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul]; nlinarith
        · refine ⟨(-c_box) • Complex.reCLM, Finset.mem_union_right _ (by simp [F_box]), ?_⟩
          simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul]; nlinarith
      · rcases lt_abs.mp him with hpos | hneg
        · refine ⟨c_box • Complex.imCLM, Finset.mem_union_right _ (by simp [F_box]), ?_⟩
          simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]; nlinarith
        · refine ⟨(-c_box) • Complex.imCLM, Finset.mem_union_right _ (by simp [F_box]), ?_⟩
          simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]; nlinarith

/-- **Smooth Bounded Convex Exhaustion Theorem**: for every nonempty
compact convex set $K \subset \mathbb{C}$ and every open neighborhood $U \supseteq K$, there exist
an open set $\Omega \subset \mathbb{C}$ and a `SmoothConvexBoundary Ω` structure such that
$K \subseteq \Omega$ and $\overline{\Omega} \subseteq U$. -/
theorem exists_smoothConvexBoundary_between {K U : Set ℂ} (hK_ne : K.Nonempty)
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hU_open : IsOpen U) (hKU : K ⊆ U) :
    ∃ (Ω : Set ℂ) (_ : SmoothConvexBoundary Ω), K ⊆ Ω ∧ closure Ω ⊆ U := by
  classical
  have ⟨z₀, hz₀⟩ := hK_ne
  obtain ⟨R₀, hR₀_sub⟩ := Metric.isBounded_iff_subset_ball z₀ |>.mp hK_compact.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right zero_lt_one
  have hK_ball : K ⊆ Metric.ball z₀ R :=
    hR₀_sub.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨F, hF_K, hF_out⟩ :=
    exists_separating_functional_finset hz₀ hK_compact hK_convex hU_open hKU hR_pos hK_ball
  have hex_θ : ∃ θ_max : ℝ, 0 ≤ θ_max ∧ θ_max < 1 ∧
      ∀ ℓ ∈ F, ∀ z ∈ K, ℓ (z - z₀) ≤ θ_max := by
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    have hex_ℓ : ∀ ℓ : StrongDual ℝ ℂ, ∃ m_ℓ : ℝ,
        (ℓ ∈ F → m_ℓ < 1) ∧ (∀ z ∈ K, ℓ (z - z₀) ≤ m_ℓ) := by
      intro ℓ
      obtain ⟨z_m, hz_m_in, hz_m_max⟩ := hK_compact.exists_isMaxOn hK_ne
        (ℓ.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      exact ⟨ℓ (z_m - z₀), fun hℓ ↦ hF_K ℓ hℓ z_m hz_m_in,
        fun z hz ↦ isMaxOn_iff.mp hz_m_max z hz⟩
    choose m_ℓ hm_lt1 hm_ge using hex_ℓ
    let θ_max : ℝ := max 0 (F.sup' hF_ne m_ℓ)
    refine ⟨θ_max, le_max_left _ _, max_lt zero_lt_one ((Finset.sup'_lt_iff hF_ne).mpr hm_lt1),
      fun ℓ hℓ z hz ↦ (hm_ge ℓ z hz).trans ((Finset.le_sup' m_ℓ hℓ).trans (le_max_right _ _))⟩
  obtain ⟨θ_max, hθ_nn, hθ_lt1, hθ_bound⟩ := hex_θ
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
  obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hcard_pos) hθ_lt1
  let p : ℕ := N
  have hp_pow : (F.card : ℝ) * θ_max ^ (2 * p + 4) < 1 / 2 := by
    have hpow_le : θ_max ^ (2 * p + 4) ≤ θ_max ^ N :=
      pow_le_pow_of_le_one hθ_nn hθ_lt1.le (by dsimp [p]; omega)
    have hlt : ((F.card : ℝ) + 1) * θ_max ^ N < 1 / 2 := by
      calc ((F.card : ℝ) + 1) * θ_max ^ N
          < ((F.card : ℝ) + 1) * ((1 / 2 : ℝ) / ((F.card : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hN_pow hcard_pos
        _ = 1 / 2 := mul_div_cancel₀ _ hcard_pos.ne'
    nlinarith [pow_nonneg hθ_nn N]
  let ε₀ : ℝ := 1 / (4 * (R + 1) ^ (2 * p + 4))
  have hε₀_pos : 0 < ε₀ := by positivity
  let Ω : Set ℂ := {z : ℂ | polarGauge p F ε₀ (z - z₀) < 1}
  refine ⟨Ω, smoothConvexBoundaryOfPolarGauge z₀ p F hε₀_pos, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rw [Set.mem_ofPred_eq]
    have hzn : ‖z - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hK_ball hz
    have heps_le : ε₀ * ‖z - z₀‖ ^ (2 * p + 4) ≤ 1 / 4 := by
      have hpow_R : ‖z - z₀‖ ^ (2 * p + 4) ≤ (R + 1) ^ (2 * p + 4) :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      calc ε₀ * ‖z - z₀‖ ^ (2 * p + 4)
          ≤ ε₀ * (R + 1) ^ (2 * p + 4) := mul_le_mul_of_nonneg_left hpow_R hε₀_pos.le
        _ = 1 / 4 := by dsimp only [ε₀]; field_simp [(by positivity : (0 : ℝ) < R + 1).ne']
    exact polarGauge_lt_one_of_forall_le hθ_nn hp_pow heps_le fun ℓ hℓ ↦ hθ_bound ℓ hℓ z hz
  · have hw_le : polarGauge p F ε₀ (w - z₀) ≤ 1 := by
      have hclosed : IsClosed {v : ℂ | polarGauge p F ε₀ (v - z₀) ≤ 1} :=
        isClosed_le ((contDiff_polarGauge p F ε₀).continuous.comp
          (continuous_id.sub continuous_const)) continuous_const
      have hsub : Ω ⊆ {v : ℂ | polarGauge p F ε₀ (v - z₀) ≤ 1} := fun _ hv ↦ by
        rw [Set.mem_ofPred_eq]; exact le_of_lt hv
      exact closure_minimal hsub hclosed hw
    by_contra hw_not_U
    have hgt := one_lt_polarGauge_of_exists_one_lt (p := p) hε₀_pos (hF_out w hw_not_U)
    linarith

end SmoothExhaustionTheorem

end Complex
