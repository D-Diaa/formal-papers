module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCurves
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellStratify

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellFrobenius
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellPluriharmonic
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellWiener
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Bishop Disc Obstruction for Levi Strata of Homogeneous PSH Functions

Combines Bishop discs (`NoellWiener`), pluriharmonic subtraction (`NoellPluriharmonic`), a
zero-integral Hopf barrier, and the harmonic curve obstruction (`NoellCurves`) to show that every
stratum of the Levi stratification of a homogeneous PSH function without harmonic complex lines has
full rank `2 * n`, and hence `matrixBH` has trivial kernel on every stratum.

## Main declarations

* `Complex.cr_stratum_obstruction`: for every `LeviStratum n Q` and `x₀ ∈ st.Y \ st.YNext`,
  `st.rH = 2 * n`.
* `Complex.kernel_matrixBH_eq_zero_on_stratum`: at every `x₀ ∈ st.Y \ st.YNext`, the kernel of
  `(matrixBH Q st.f).map (MvPolynomial.eval x₀)` is trivial.
-/

open Set Metric Filter Topology Matrix
open scoped BigOperators ContDiff NNReal ENNReal ComplexConjugate

namespace Complex

open PaperLib.Analysis.SeveralComplexVariablesDbar

public section

/-! ### Part 3: Second-order Taylor bound and zero-integral Hopf barrier -/

private lemma taylor_quad_bound_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {r : ℝ} (_hr : 0 < r) (hf : ContDiffOn ℝ 2 f (ball (0 : E) r))
    {r' : ℝ} (_hr' : 0 < r') (hr'r : r' < r)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ closedBall (0 : E) r', ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    {x₀ x : E} (hx₀ : x₀ ∈ closedBall (0 : E) r') (hx : x ∈ closedBall (0 : E) r')
    (hf0 : f x₀ = 0) (hDf0 : fderiv ℝ f x₀ = 0) :
    |f x| ≤ M * ‖x - x₀‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x₀ + t • (x - x₀)
  let ψ : ℝ → ℝ := f ∘ γ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : E) r' := fun t ht ↦ by
    have hconv : Convex ℝ (closedBall (0 : E) r') := convex_closedBall 0 r'
    have hcomb : γ t = (1 - t) • x₀ + t • x := by dsimp only [γ]; module
    rw [hcomb]
    exact hconv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_open : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : E) r := fun t ht ↦
    closedBall_subset_ball hr'r (hγ_mem t ht)
  have hf_at : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (γ t) := fun t ht ↦
    hf.contDiffAt (isOpen_ball.mem_nhds (hγ_open t ht))
  have hγ_hd : ∀ t : ℝ, HasDerivAt γ (x - x₀) t := fun t ↦ by
    convert ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀ using 1
    · rfl
    · simp
  have hψ_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (fderiv ℝ f (γ t) (x - x₀)) t :=
    fun t ht ↦
    ((hf_at t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_hd t)
  have hψ'_hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ fderiv ℝ f (γ s) (x - x₀))
        (fderiv ℝ (fderiv ℝ f) (γ t) (x - x₀) (x - x₀)) t := fun t ht ↦ by
    have hfd_d : DifferentiableAt ℝ (fderiv ℝ f) (γ t) :=
      ((hf_at t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (x - x₀)
    exact (ev.hasFDerivAt.comp (γ t) hfd_d.hasFDerivAt).comp_hasDerivAt t (hγ_hd t)
  have hψ'_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |fderiv ℝ f (γ t) (x - x₀)| ≤ M * ‖x - x₀‖ ^ 2 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : fderiv ℝ f (γ 0) (x - x₀) = 0 := by simp [γ, hDf0]
      rw [h0, abs_zero]
      positivity
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ fderiv ℝ f (γ s) (x - x₀))
        (fun s ↦ fderiv ℝ (fderiv ℝ f) (γ s) (x - x₀) (x - x₀)) ht_pos
        (fun s hs ↦ (hψ'_hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hψ'_hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have h0 : fderiv ℝ f (γ 0) (x - x₀) = 0 := by simp [γ, hDf0]
      rw [h0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      rw [← hslope, abs_mul, abs_of_pos ht_pos]
      have h2 : |fderiv ℝ (fderiv ℝ f) (γ c) (x - x₀) (x - x₀)| ≤
          M * ‖x - x₀‖ ^ 2 := by
        calc |fderiv ℝ (fderiv ℝ f) (γ c) (x - x₀) (x - x₀)|
            = ‖fderiv ℝ (fderiv ℝ f) (γ c) (x - x₀) (x - x₀)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ f) (γ c) (x - x₀)‖ * ‖x - x₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) (γ c)‖ * ‖x - x₀‖) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (M * ‖x - x₀‖) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hbound _ (hγ_mem c hc_mem)) (norm_nonneg _))
                (norm_nonneg _)
          _ = M * ‖x - x₀‖ ^ 2 := by ring
      calc |fderiv ℝ (fderiv ℝ f) (γ c) (x - x₀) (x - x₀)| * t
          ≤ (M * ‖x - x₀‖ ^ 2) * 1 := mul_le_mul h2 ht.2 ht_pos.le (by positivity)
        _ = M * ‖x - x₀‖ ^ 2 := mul_one _
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun s ↦ fderiv ℝ f (γ s) (x - x₀)) zero_lt_one
    (fun s hs ↦ (hψ_hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ_hd s (Ioo_subset_Icc_self hs))
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ, hf0]
  have hψ1 : ψ 1 = f x := by simp [ψ, γ]
  rw [hψ0, hψ1, sub_zero, sub_zero, div_one] at hslope
  rw [← hslope]
  exact hψ'_bd c (Ioo_subset_Icc_self hc)

private lemma re_leviForm_norm_sq_complex (c ζ : ℂ) :
    (TauCeti.leviForm (fun w : ℂ ↦ ‖w - c‖ ^ 2) ζ 1 1).re = 1 := by
  have hsub : ContDiffAt ℂ 2 (fun w : ℂ ↦ w - c) ζ :=
    (contDiff_id.sub contDiff_const).contDiffAt
  have hfd : fderiv ℂ (fun w : ℂ ↦ w - c) ζ 1 = 1 := by
    have hd : HasFDerivAt (fun w : ℂ ↦ w - c) (ContinuousLinearMap.id ℂ ℂ) ζ :=
      (hasFDerivAt_id ζ).sub_const c
    rw [hd.fderiv]; rfl
  change (TauCeti.leviForm ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (fun w : ℂ ↦ w - c)) ζ 1 1).re = 1
  rw [TauCeti.leviForm_comp_apply (contDiff_norm_sq ℝ).contDiffAt hsub, hfd,
    TauCeti.leviForm_norm_sq]
  simp

private lemma re_leviForm_hopf_barrier {c : ℂ} {α R : ℝ} (hα : 0 < α) {ζ : ℂ}
    (hζ : 1 < α * ‖ζ - c‖ ^ 2) :
    0 < (TauCeti.leviForm
      (fun w : ℂ ↦ Real.exp (-α * ‖w - c‖ ^ 2) - Real.exp (-α * R ^ 2))
      ζ 1 1).re := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-α * s) - Real.exp (-α * R ^ 2)
  let qf : ℂ → ℝ := fun w ↦ ‖w - c‖ ^ 2
  have hφ_sm : ContDiff ℝ 2 φ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hqf_sm : ContDiff ℝ 2 qf := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hφ'_at : ∀ s : ℝ, HasDerivAt φ (-α * Real.exp (-α * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    convert (h1.exp).sub_const (Real.exp (-α * R ^ 2)) using 1; ring
  have hφ' : deriv φ (qf ζ) = -α * Real.exp (-α * qf ζ) := (hφ'_at (qf ζ)).deriv
  have hφ'' : iteratedDeriv 2 φ (qf ζ) = α ^ 2 * Real.exp (-α * qf ζ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_eq : deriv φ = fun s : ℝ ↦ -α * Real.exp (-α * s) :=
      funext fun s ↦ (hφ'_at s).deriv
    rw [hderiv_eq]
    have hd2 : HasDerivAt (fun s : ℝ ↦ -α * Real.exp (-α * s))
        (α ^ 2 * Real.exp (-α * qf ζ)) (qf ζ) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) (qf ζ) := by
        simpa using (hasDerivAt_id (qf ζ)).const_mul (-α)
      convert (h1.exp).const_mul (-α) using 1; ring
    exact hd2.deriv
  have hfd : fderiv ℝ qf ζ = (2 : ℝ) • (innerSL ℝ (ζ - c)) := by
    have h1 := ((hasFDerivAt_id ζ).sub_const c).norm_sq.fderiv
    ext v; simpa [qf] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) h1
  have hre1 : (fderiv ℝ qf ζ) 1 = 2 * (ζ - c).re := by
    rw [hfd]; simp [Complex.inner]
  have him1 : (fderiv ℝ qf ζ) I = 2 * (ζ - c).im := by
    rw [hfd]; simp [Complex.inner]
  have hDsq : (fderiv ℝ qf ζ 1) ^ 2 + (fderiv ℝ qf ζ (I • (1 : ℂ))) ^ 2 = 4 * qf ζ := by
    rw [smul_eq_mul, mul_one, hre1, him1]
    have hns : qf ζ = (ζ - c).re ^ 2 + (ζ - c).im ^ 2 := by
      dsimp only [qf]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns]; ring
  have hre : ((TauCeti.leviForm (φ ∘ qf) ζ) 1 1).re =
      (α ^ 2 * qf ζ - α) * Real.exp (-α * qf ζ) := by
    have hscalar : ((TauCeti.leviForm (φ ∘ qf) ζ) 1 1).re =
        deriv φ (qf ζ) * ((TauCeti.leviForm qf ζ) 1 1).re +
          iteratedDeriv 2 φ (qf ζ) *
            ((fderiv ℝ qf ζ 1) ^ 2 + (fderiv ℝ qf ζ (I • (1 : ℂ))) ^ 2) / 4 := by
      simp only [TauCeti.re_leviForm_apply,
        TauCeti.fderiv_fderiv_scalar_comp_apply hφ_sm.contDiffAt hqf_sm.contDiffAt, smul_eq_mul]
      ring
    rw [hscalar, hφ', hφ'', re_leviForm_norm_sq_complex c ζ, hDsq]; ring
  change 0 < ((TauCeti.leviForm (φ ∘ qf) ζ) 1 1).re
  rw [hre]
  exact mul_pos (by nlinarith [show qf ζ = ‖ζ - c‖ ^ 2 from rfl]) (Real.exp_pos _)

private lemma eq_zero_of_subharmonic_quad_vanish {g : ℂ → ℝ}
    (hg_c2 : ContDiffOn ℝ 2 g (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hg_subh : ∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ (TauCeti.leviForm g ζ 1 1).re)
    (hg_bdry : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hg_quad : ∀ ζ ∈ closedBall (0 : ℂ) 1, |g ζ| ≤ K * (1 - ‖ζ‖) ^ 2) :
    ∀ ζ ∈ ball (0 : ℂ) 1, g ζ = 0 := by
  -- Step 1: Maximum principle `g ≤ 0` on `closedBall 0 1`.
  have hg_nonpos : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ ≤ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ζ₁, hζ₁_mem, hζ₁_pos⟩ := hnot
    let η : ℝ := g ζ₁ / 2
    have hη_pos : 0 < η := by positivity
    let gη : ℂ → ℝ := fun w ↦ g w + η * ‖w - 0‖ ^ 2
    have hgη_cont : ContinuousOn gη (closedBall (0 : ℂ) 1) :=
      hg_cont.add (continuousOn_const.mul ((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2).continuousOn)
    obtain ⟨ζ_m, hζm_mem, hζm_max⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨ζ₁, hζ₁_mem⟩ hgη_cont
    have hζm_in : ζ_m ∈ ball (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hζm_mem
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne hζm_mem fun hEq ↦ ?_
      have hsph : ζ_m ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hEq
      have hm_val : gη ζ_m = η := by simp [gη, hg_bdry ζ_m hsph, hEq]
      have h1_val : gη ζ₁ ≥ g ζ₁ := by
        simp only [gη, sub_zero]; linarith [mul_nonneg hη_pos.le (sq_nonneg ‖ζ₁‖)]
      have hle : gη ζ₁ ≤ gη ζ_m := isMaxOn_iff.mp hζm_max ζ₁ hζ₁_mem
      dsimp only [η] at hm_val
      linarith
    have hloc : IsLocalMax gη ζ_m :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζm_in) fun w hw ↦
        hζm_max (ball_subset_closedBall hw)
    have hq_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - 0‖ ^ 2) ζ_m :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hg_at : ContDiffAt ℝ 2 g ζ_m := hg_c2.contDiffAt (isOpen_ball.mem_nhds hζm_in)
    have hgη_c2 : ContDiffAt ℝ 2 gη ζ_m := hg_at.add (contDiffAt_const.mul hq_c2)
    have hle0 := TauCeti.re_leviForm_nonpos_of_isLocalMax hgη_c2 hloc 1
    have hpos : 0 < (TauCeti.leviForm gη ζ_m 1 1).re := by
      have hsm_c2 : ContDiffAt ℝ 2 (η • (fun w : ℂ ↦ ‖w - 0‖ ^ 2)) ζ_m :=
        hq_c2.const_smul η
      have hfun : gη = g + (η • fun w : ℂ ↦ ‖w - 0‖ ^ 2) := rfl
      rw [hfun, TauCeti.leviForm_add hg_at hsm_c2, TauCeti.leviForm_smul]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, smul_eq_mul,
        Complex.re_ofReal_mul, re_leviForm_norm_sq_complex, mul_one]
      linarith [hg_subh ζ_m hζm_in]
    linarith
  -- Step 2: Hopf barrier rules out `g c < 0` for any `c ∈ ball 0 1`.
  intro c hc
  refine le_antisymm (hg_nonpos c (ball_subset_closedBall hc)) ?_
  by_contra hlt
  push Not at hlt
  let R : ℝ := 1 - ‖c‖
  have hR_pos : 0 < R := by rw [mem_ball_zero_iff] at hc; linarith
  have hgc_cont : ContinuousAt g c := (hg_c2.contDiffAt (isOpen_ball.mem_nhds hc)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (hgc_cont.eventually (Iio_mem_nhds (show g c < g c / 2 by linarith)))
  let r₀ : ℝ := min (r₁ / 2) (R / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_lt_R : r₀ < R := (min_le_right _ _).trans_lt (by linarith)
  let δ : ℝ := -g c / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hinner_bd : ∀ ζ ∈ sphere c r₀, g ζ ≤ -δ := fun ζ hζ ↦ by
    have hζ_r1 : ζ ∈ ball c r₁ := by
      rw [mem_sphere] at hζ; rw [mem_ball, hζ]
      exact (min_le_left _ _).trans_lt (by linarith)
    dsimp only [δ]; linarith [hr₁_prop ζ hζ_r1]
  let α : ℝ := 2 / r₀ ^ 2
  have hα_pos : 0 < α := by positivity
  let hBar : ℂ → ℝ := fun w ↦ Real.exp (-α * ‖w - c‖ ^ 2) - Real.exp (-α * R ^ 2)
  have hBar_r0_pos : 0 < Real.exp (-α * r₀ ^ 2) - Real.exp (-α * R ^ 2) := by
    have hsq : r₀ ^ 2 < R ^ 2 := by nlinarith
    have hlt_exp : -α * R ^ 2 < -α * r₀ ^ 2 := by nlinarith
    linarith [Real.exp_lt_exp.mpr hlt_exp]
  let ε_h : ℝ := δ / (Real.exp (-α * r₀ ^ 2) - Real.exp (-α * R ^ 2))
  have hεh_pos : 0 < ε_h := div_pos hδ_pos hBar_r0_pos
  let A : Set ℂ := {w : ℂ | r₀ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R}
  have hA_sub : A ⊆ closedBall (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
      _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ R + ‖c‖ := by linarith [hw.2]
      _ = 1 := by dsimp only [R]; ring
  have hA_cpct : IsCompact A := by
    have hcl : IsClosed A :=
      (isClosed_le continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl hA_sub
  let F : ℂ → ℝ := fun w ↦ g w + ε_h * hBar w
  have hF_nonpos : ∀ w ∈ A, F w ≤ 0 := by
    by_contra hF_not
    push Not at hF_not
    obtain ⟨w₀, hw₀A, hw₀_pos⟩ := hF_not
    have hF_cont : ContinuousOn F A := (hg_cont.mono hA_sub).add (continuousOn_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul ((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2))).sub continuous_const).continuousOn)
    obtain ⟨wm, hwmA, hwm_max⟩ := hA_cpct.exists_isMaxOn ⟨w₀, hw₀A⟩ hF_cont
    have hwm_pos : 0 < F wm := hw₀_pos.trans_le (hwm_max hw₀A)
    have hwm_gt_r0 : r₀ < ‖wm - c‖ := by
      refine lt_of_le_of_ne hwmA.1 fun hEq ↦ ?_
      have hsph : wm ∈ sphere c r₀ := by rw [mem_sphere, dist_eq_norm, ← hEq]
      have hbv : hBar wm = Real.exp (-α * r₀ ^ 2) - Real.exp (-α * R ^ 2) := by
        simp [hBar, ← hEq]
      have hFv : F wm = g wm + δ := by
        simp only [F, hbv, ε_h]; rw [div_mul_cancel₀ _ hBar_r0_pos.ne']
      linarith [hinner_bd wm hsph]
    have hwm_lt_R : ‖wm - c‖ < R := by
      refine lt_of_le_of_ne hwmA.2 fun hEq ↦ ?_
      have hbv : hBar wm = 0 := by simp [hBar, hEq]
      have hFv : F wm = g wm := by simp [F, hbv]
      linarith [hg_nonpos wm (hA_sub hwmA)]
    have hwm_in_ball : wm ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖wm‖ = ‖(wm - c) + c‖ := by ring_nf
        _ ≤ ‖wm - c‖ + ‖c‖ := norm_add_le _ _
        _ < R + ‖c‖ := by linarith
        _ = 1 := by dsimp only [R]; ring
    have hopenA : IsOpen {w : ℂ | r₀ < ‖w - c‖ ∧ ‖w - c‖ < R} :=
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
    have hloc : IsLocalMax F wm :=
      Filter.eventually_of_mem (hopenA.mem_nhds ⟨hwm_gt_r0, hwm_lt_R⟩) fun w hw ↦
        hwm_max ⟨hw.1.le, hw.2.le⟩
    have hg_at : ContDiffAt ℝ 2 g wm := hg_c2.contDiffAt (isOpen_ball.mem_nhds hwm_in_ball)
    have hBar_at : ContDiffAt ℝ 2 hBar wm :=
      ((Real.contDiff_exp.comp (contDiff_const.mul
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).sub
        contDiff_const).contDiffAt
    have hF_at : ContDiffAt ℝ 2 F wm := hg_at.add (contDiffAt_const.mul hBar_at)
    have hle0 := TauCeti.re_leviForm_nonpos_of_isLocalMax hF_at hloc 1
    have hα_gt : 1 < α * ‖wm - c‖ ^ 2 := by
      have hsq : r₀ ^ 2 < ‖wm - c‖ ^ 2 := by nlinarith
      have hpos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
      dsimp only [α]
      rw [div_mul_eq_mul_div, one_lt_div hpos]
      linarith
    have hpos : 0 < (TauCeti.leviForm F wm 1 1).re := by
      have hsm_c2 : ContDiffAt ℝ 2 (ε_h • hBar) wm := hBar_at.const_smul ε_h
      have hfun : F = g + ε_h • hBar := rfl
      rw [hfun, TauCeti.leviForm_add hg_at hsm_c2, TauCeti.leviForm_smul]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, smul_eq_mul,
        Complex.re_ofReal_mul]
      linarith [hg_subh wm hwm_in_ball,
        mul_pos hεh_pos (re_leviForm_hopf_barrier (R := R) hα_pos hα_gt)]
    linarith
  -- Step 3: Compare exponential barrier lower bound with quadratic upper bound along radial ray.
  let u : ℂ := if c = 0 then 1 else ((‖c‖⁻¹ : ℝ) : ℂ) * c
  have hu_norm : ‖u‖ = 1 := by
    by_cases hc0 : c = 0
    · simp [u, hc0]
    · simp only [u, hc0, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)
  have hnorm_ray : ∀ t : ℝ, 0 ≤ t → ‖c + (t : ℂ) * u‖ = ‖c‖ + t := fun t ht ↦ by
    by_cases hc0 : c = 0
    · simp [u, hc0, Real.norm_of_nonneg ht]
    · have hfactor : c + (t : ℂ) * u = (((‖c‖ + t : ℝ) : ℂ)) * u := by
        simp only [u, hc0, ↓reduceIte]; push_cast
        have h1 : (‖c‖ : ℂ) * ((‖c‖ : ℂ)⁻¹ * c) = c := by
          rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hc0), one_mul]
        rw [add_mul, h1]
      rw [hfactor, norm_mul, hu_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [norm_nonneg c])]
  let cBar : ℝ := ε_h * Real.exp (-α * R ^ 2) * α * R
  have hcBar_pos : 0 < cBar := by positivity
  let s : ℝ := min ((R - r₀) / 2) (cBar / (2 * (K + 1)))
  have hs_pos : 0 < s := lt_min (by linarith) (by positivity)
  let t : ℝ := R - s
  have ht_ge_r0 : r₀ ≤ t := by
    dsimp only [t]
    linarith [min_le_left ((R - r₀) / 2) (cBar / (2 * (K + 1)))]
  have ht_lt_R : t < R := by dsimp only [t]; linarith
  have ht_pos : 0 < t := hr₀_pos.trans_le ht_ge_r0
  let ζt : ℂ := c + (t : ℂ) * u
  have hζt_dist : ‖ζt - c‖ = t := by
    simp [ζt, hu_norm, Real.norm_of_nonneg ht_pos.le]
  have hζt_A : ζt ∈ A := ⟨by linarith, by linarith⟩
  have hζt_norm : ‖ζt‖ = 1 - s := by
    rw [hnorm_ray t ht_pos.le]; dsimp only [t, R]; ring
  have hF_t := hF_nonpos ζt hζt_A
  have hexp_ge : Real.exp (-α * t ^ 2) - Real.exp (-α * R ^ 2) ≥
      Real.exp (-α * R ^ 2) * (α * (R ^ 2 - t ^ 2)) := by
    have hx := Real.add_one_le_exp (α * (R ^ 2 - t ^ 2))
    have hmul : Real.exp (-α * t ^ 2) =
        Real.exp (-α * R ^ 2) * Real.exp (α * (R ^ 2 - t ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    nlinarith [Real.exp_pos (-α * R ^ 2)]
  have hquad_t := hg_quad ζt (hA_sub hζt_A)
  have hneg_g_le : -g ζt ≤ K * s ^ 2 := by
    have h1 : 1 - ‖ζt‖ = s := by linarith
    rw [h1] at hquad_t
    exact (neg_le_abs _).trans hquad_t
  have hR2_t2 : R * s ≤ R ^ 2 - t ^ 2 := by
    have : R ^ 2 - t ^ 2 = (R + t) * s := by dsimp only [t]; ring
    rw [this]; nlinarith
  have hneg_g_ge : cBar * s ≤ -g ζt := by
    have h1 : ε_h * (Real.exp (-α * t ^ 2) - Real.exp (-α * R ^ 2)) ≤ -g ζt := by
      simp only [F, hBar, hζt_dist] at hF_t; linarith
    calc cBar * s = ε_h * Real.exp (-α * R ^ 2) * α * (R * s) := by dsimp only [cBar]; ring
      _ ≤ ε_h * Real.exp (-α * R ^ 2) * α * (R ^ 2 - t ^ 2) :=
          mul_le_mul_of_nonneg_left hR2_t2 (by positivity)
      _ = ε_h * (Real.exp (-α * R ^ 2) * (α * (R ^ 2 - t ^ 2))) := by ring
      _ ≤ ε_h * (Real.exp (-α * t ^ 2) - Real.exp (-α * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_ge hεh_pos.le
      _ ≤ -g ζt := h1
  have hs_le : s ≤ cBar / (2 * (K + 1)) := min_le_right _ _
  have hK_s : K * s < cBar := by
    have h1 : 2 * (K + 1) * s ≤ cBar := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).mp hs_le
      linarith
    nlinarith
  nlinarith

/-! ### Part 4: CR stratum obstruction and triviality of `matrixBH` kernel -/

private lemma exists_ball_fderiv_injective {d n : ℕ} {r : ℝ} (hr : 0 < r)
    {ι : (Fin d → ℂ) → EuclideanSpace ℂ (Fin n)}
    (hι_an : AnalyticOnNhd ℂ ι (ball (0 : Fin d → ℂ) r))
    (hinj0 : Function.Injective (fderiv ℂ ι 0)) :
    ∃ r_inj : ℝ, 0 < r_inj ∧ r_inj ≤ r ∧
      ∀ z ∈ ball (0 : Fin d → ℂ) r_inj, Function.Injective (fderiv ℂ ι z) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨r, hr, le_rfl, fun _ _ v₁ v₂ _ ↦ Subsingleton.elim v₁ v₂⟩
  · have hne : (sphere (0 : Fin d → ℂ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hd0⟩ (1 : ℂ), ?_⟩
      simp [Pi.norm_single]
    obtain ⟨v₀, hv₀_sph, hv₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℂ) 1).exists_isMinOn hne
      (continuous_norm.comp (fderiv ℂ ι 0).continuous).continuousOn
    have hc_pos : 0 < ‖fderiv ℂ ι 0 v₀‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hv0 : v₀ = 0 := hinj0 (by rw [h0, map_zero])
      rw [hv0, mem_sphere_zero_iff_norm, norm_zero] at hv₀_sph
      norm_num at hv₀_sph
    have hlow : ∀ v : Fin d → ℂ,
        ‖fderiv ℂ ι 0 v₀‖ * ‖v‖ ≤ ‖fderiv ℂ ι 0 v‖ := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let w : Fin d → ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        have hw_sph : w ∈ sphere (0 : Fin d → ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
        have hmin : ‖fderiv ℂ ι 0 v₀‖ ≤ ‖fderiv ℂ ι 0 w‖ := isMinOn_iff.mp hv₀_min w hw_sph
        dsimp only [w] at hmin
        rw [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)] at hmin
        have hmul := mul_le_mul_of_nonneg_right hmin hvn.le
        rwa [mul_assoc, mul_comm ‖fderiv ℂ ι 0 v‖ ‖v‖, ← mul_assoc,
          inv_mul_cancel₀ hvn.ne', one_mul] at hmul
    have hfd_cont : ContinuousAt (fderiv ℂ ι) 0 :=
      (hι_an 0 (mem_ball_self hr)).fderiv.continuousAt
    obtain ⟨r₁, hr₁_pos, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (hfd_cont.eventually (ball_mem_nhds (fderiv ℂ ι 0) (half_pos hc_pos)))
    refine ⟨min r₁ r, lt_min hr₁_pos hr, min_le_right _ _, fun z hz ↦ ?_⟩
    have hdist : ‖fderiv ℂ ι z - fderiv ℂ ι 0‖ < ‖fderiv ℂ ι 0 v₀‖ / 2 := by
      simpa [mem_ball, dist_eq_norm] using hr₁_prop z (ball_subset_ball (min_le_left _ _) hz)
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    by_contra hv_ne
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have h1 := hlow v
    have h2 : ‖fderiv ℂ ι 0 v‖ = ‖(fderiv ℂ ι z - fderiv ℂ ι 0) v‖ := by
      simp [hv]
    have h3 : ‖(fderiv ℂ ι z - fderiv ℂ ι 0) v‖ ≤
        ‖fderiv ℂ ι z - fderiv ℂ ι 0‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    nlinarith

/-- Localized **CR Stratum Obstruction**: if no nonconstant holomorphic harmonic curve passes
through an open neighborhood `U` of `(realCoordsCLE n).symm x₀`, then `st.rH = 2 * n`. -/
theorem cr_stratum_obstruction_of_no_curve {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    (hx₀ : x₀ ∈ st.Y \ st.YNext) {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU_open : IsOpen U) (hx₀_U : (realCoordsCLE n).symm x₀ ∈ U)
    (hno_curve : ∀ (f : ℂ → EuclideanSpace ℂ (Fin n)) (h : ℂ → ℂ),
      AnalyticOnNhd ℂ f (ball 0 1) → AnalyticOnNhd ℂ h (ball 0 1) →
      (∀ ζ ∈ ball 0 1, P (f ζ) = (h ζ).re) → f 0 ∈ U →
      ∀ ζ ∈ ball 0 1, f ζ = f 0) : st.rH = 2 * n := by
  have hrH_le : st.rH ≤ 2 * n := by
    have := Fintype.card_le_of_injective st.colsH st.colsH.injective
    simpa using this
  by_contra hne
  have hrH_lt : st.rH < 2 * n := lt_of_le_of_ne hrH_le hne
  obtain ⟨p, q, r_ι, r_h, ι, h, hp, hr_ι, hr_h, hι_an, hinj0, hι0_eq, hh_an, hh0, hDh0, hlevi⟩ :=
    exists_generic_cr_graph_of_leviStratum_at hk hP_psh hP_hom hPQ st hx₀ hrH_lt
  have hι0_U : ι 0 ∈ U := by
    have heq : ι 0 = (realCoordsCLE n).symm x₀ :=
      (realCoordsCLE n).injective (by rw [hι0_eq, ContinuousLinearEquiv.apply_symm_apply])
    rwa [heq]
  obtain ⟨r_U, hr_U, hr_U_mem⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hι_an 0 (mem_ball_self hr_ι)).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hι0_U))
  have hP_an : AnalyticOnNhd ℝ P univ := by
    intro z _
    have hQ_an : ∀ R_p : MvPolynomial (Fin (2 * n)) ℝ, AnalyticOnNhd ℝ
        (fun x : Fin (2 * n) → ℝ ↦ MvPolynomial.eval x R_p) univ := fun R_p ↦ by
      induction R_p using MvPolynomial.induction_on with
      | C a => intro x _; simpa using analyticAt_const (v := a) (x := x)
      | add p₁ p₂ h₁ h₂ =>
        intro x hx
        exact ((h₁ x hx).add (h₂ x hx)).congr
          (Filter.Eventually.of_forall fun y ↦ by simp [Pi.add_apply, map_add])
      | mul_X p₁ i h₁ =>
        intro x hx
        exact ((h₁ x hx).mul ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x)).congr
          (Filter.Eventually.of_forall fun y ↦ by simp [Pi.mul_apply, map_mul, MvPolynomial.eval_X])
    have hP_eq : P = (fun x ↦ MvPolynomial.eval x Q) ∘ (realCoordsCLE n) := funext hPQ
    rw [hP_eq]
    exact (hQ_an Q _ (mem_univ _)).comp ((realCoordsCLE n).toContinuousLinearMap.analyticAt z)
  have hu_an : AnalyticOnNhd ℝ (fun z ↦ P (ι z)) (ball (0 : Fin (p + q) → ℂ) r_ι) :=
    fun z hz ↦ (hP_an (ι z) (mem_univ _)).comp (hι_an z hz).restrictScalars
  obtain ⟨r₁, r₂, F, hr₁, hr₂, hr₁_le, hr₂_le, hF_an, hvan⟩ :=
    exists_pluriharmonic_subtraction_on_cr_graph hr_ι hr_h hu_an hh_an hh0 hDh0 hlevi
  obtain ⟨r_inj, hr_inj, hr_inj_le, hinj_ball⟩ :=
    exists_ball_fderiv_injective hr_ι hι_an hinj0
  let r₁' : ℝ := min (r₁ / 2) (min (r_inj / 2) (r_U / 2))
  have hr₁'_pos : 0 < r₁' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₁'_lt : r₁' < r₁ := (min_le_left _ _).trans_lt (by linarith)
  have hr₁'_inj : r₁' < r_inj :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr₁'_U : r₁' < r_U :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hh_an2 : AnalyticOnNhd ℝ h (ball 0 r₂) := hh_an.mono (ball_subset_ball hr₂_le)
  obtain ⟨φ, L_φ, hLφ_nn, hφ_an, hφ_d0, hφ_in, hφ_lip, hφ_bdry⟩ :=
    exists_bishop_disc hp hr₁'_pos hr₂ hh_an2 hh0 hDh0
  let vFn : (Fin (p + q) → ℂ) → ℝ := fun z ↦ P (ι z) - (F z).re
  have hv_an : AnalyticOnNhd ℝ vFn (ball (0 : Fin (p + q) → ℂ) r₁) := fun z hz ↦
    (hu_an z (ball_subset_ball hr₁_le hz)).sub
      ((Complex.reCLM.analyticAt _).comp (hF_an z hz).restrictScalars)
  have hv_c2 : ContDiffOn ℝ 2 vFn (ball (0 : Fin (p + q) → ℂ) r₁) :=
    fun z hz ↦ (hv_an z hz).contDiffAt.contDiffWithinAt
  have hD2_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ vFn) z‖)
      (closedBall (0 : Fin (p + q) → ℂ) r₁') := fun z hz ↦ by
    have ha := hv_an z (closedBall_subset_ball hr₁'_lt hz)
    exact (continuous_norm.continuousAt.comp ha.fderiv.fderiv.continuousAt).continuousWithinAt
  obtain ⟨zM, _, hzM_max⟩ :=
    (isCompact_closedBall (0 : Fin (p + q) → ℂ) r₁').exists_isMaxOn
    ⟨0, mem_closedBall_self hr₁'_pos.le⟩ hD2_cont
  let M_v : ℝ := ‖fderiv ℝ (fderiv ℝ vFn) zM‖
  have hMv_nn : 0 ≤ M_v := norm_nonneg _
  let g : ℂ → ℝ := fun ζ ↦ vFn (φ ζ)
  have hg_c2 : ContDiffOn ℝ 2 g (ball (0 : ℂ) 1) := fun ζ hζ ↦
    ((hv_an _ (ball_subset_ball hr₁'_lt.le (hφ_in ζ (ball_subset_closedBall hζ)))).comp
      (hφ_an ζ hζ).restrictScalars).contDiffAt.contDiffWithinAt
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1) := by
    intro ζ hζ
    refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε / (L_φ + 1), by positivity, ?_⟩
    intro w hw hdist
    rw [dist_eq_norm] at hdist ⊢
    calc ‖φ w - φ ζ‖ ≤ L_φ * ‖w - ζ‖ := hφ_lip w hw ζ hζ
      _ ≤ (L_φ + 1) * ‖w - ζ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ε := (lt_div_iff₀' (by positivity)).mp hdist
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    ((hv_an _ (ball_subset_ball hr₁'_lt.le (hφ_in ζ hζ))).continuousAt).comp_continuousWithinAt
      (hφ_cont ζ hζ)
  have hg_subh : ∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ (TauCeti.leviForm g ζ 1 1).re := by
    intro ζ hζ
    have hφζ_r1 : φ ζ ∈ ball (0 : Fin (p + q) → ℂ) r₁ :=
      ball_subset_ball hr₁'_lt.le (hφ_in ζ (ball_subset_closedBall hζ))
    have hφζ_ri : φ ζ ∈ ball (0 : Fin (p + q) → ℂ) r_ι :=
      ball_subset_ball hr₁_le hφζ_r1
    have hP_c2 : ContDiffAt ℝ 2 P (ι (φ ζ)) := (hP_sm.of_le (by simp)).contDiffAt
    have hιφ_c2 : ContDiffAt ℂ 2 (ι ∘ φ) ζ :=
      ((hι_an _ hφζ_ri).comp (hφ_an ζ hζ)).contDiffAt
    have hFφ_c2 : ContDiffAt ℂ 2 (F ∘ φ) ζ :=
      ((hF_an _ hφζ_r1).comp (hφ_an ζ hζ)).contDiffAt
    have hPφ_c2 : ContDiffAt ℝ 2 (P ∘ (ι ∘ φ)) ζ :=
      hP_c2.comp ζ (hιφ_c2.restrict_scalars ℝ)
    have hFre_c2 : ContDiffAt ℝ 2 (fun w ↦ (F (φ w)).re) ζ :=
      (Complex.reCLM.contDiff.contDiffAt).comp ζ (hFφ_c2.restrict_scalars ℝ)
    have hg_eq : g = (P ∘ (ι ∘ φ)) + (fun w ↦ -(F (φ w)).re) :=
      funext fun _ ↦ sub_eq_add_neg _ _
    have hneg0 : TauCeti.leviForm (fun w ↦ -(F (φ w)).re) ζ 1 1 = 0 := by
      change TauCeti.leviForm (-(fun w ↦ ((F ∘ φ) w).re)) ζ 1 1 = 0
      rw [TauCeti.leviForm_neg, TauCeti.leviForm_re_eq_zero hFφ_c2]; simp
    have hP_nn : 0 ≤ (TauCeti.leviForm (P ∘ (ι ∘ φ)) ζ 1 1).re := by
      rw [TauCeti.leviForm_comp_apply (g := ι ∘ φ) hP_c2 hιφ_c2]
      exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
        (hP_sm.of_le (by simp)).contDiffOn).1 hP_psh (ι (φ ζ)) (mem_univ _) _
    rw [hg_eq, TauCeti.leviForm_add hPφ_c2 hFre_c2.neg]
    simp only [LinearMap.add_apply, hneg0, add_zero]
    exact hP_nn
  have hg_bdry : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ = 0 := fun ζ hζ ↦ by
    obtain ⟨t, ht, hφt⟩ := hφ_bdry ζ hζ
    simpa [g, vFn, hφt] using (hvan t ht).2.1
  let K : ℝ := max |g 0| (M_v * L_φ ^ 2)
  have hK_nn : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  have hg_quad : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      |g ζ| ≤ K * (1 - ‖ζ‖) ^ 2 := fun ζ hζ ↦ by
    by_cases hζ0 : ζ = 0
    · subst hζ0; simp only [norm_zero, sub_zero, one_pow, mul_one]; exact le_max_left _ _
    · have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      let ζb : ℂ := ((‖ζ‖⁻¹ : ℝ) : ℂ) * ζ
      have hζb_sph : ζb ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hζn.le), inv_mul_cancel₀ hζn.ne']
      obtain ⟨t, ht, hφt⟩ := hφ_bdry ζb hζb_sph
      have hdist : ‖ζ - ζb‖ = 1 - ‖ζ‖ := by
        have hfac : ζ - ζb = (((1 - ‖ζ‖⁻¹ : ℝ) : ℂ)) * ζ := by
          simp only [ζb]; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hle1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
        have hge1 : 1 ≤ ‖ζ‖⁻¹ := one_le_inv₀ hζn |>.mpr hle1
        rw [abs_of_nonpos (by linarith)]
        have : -(1 - ‖ζ‖⁻¹) * ‖ζ‖ = ‖ζ‖⁻¹ * ‖ζ‖ - ‖ζ‖ := by ring
        rw [this, inv_mul_cancel₀ hζn.ne']
      have hφ_d : ‖φ ζ - φ ζb‖ ≤ L_φ * (1 - ‖ζ‖) := by
        rw [← hdist]
        exact hφ_lip ζ hζ ζb (sphere_subset_closedBall hζb_sph)
      have htb := taylor_quad_bound_of_zero hr₁ hv_c2 hr₁'_pos hr₁'_lt hMv_nn
        (fun z hz ↦ hzM_max hz)
        (ball_subset_closedBall (hφ_in ζb (sphere_subset_closedBall hζb_sph)))
        (ball_subset_closedBall (hφ_in ζ hζ))
        (by simpa [vFn, hφt] using (hvan t ht).2.1)
        (by simpa [vFn, hφt] using (hvan t ht).2.2)
      calc |g ζ| ≤ M_v * ‖φ ζ - φ ζb‖ ^ 2 := htb
        _ ≤ M_v * (L_φ * (1 - ‖ζ‖)) ^ 2 := by
            gcongr
        _ = (M_v * L_φ ^ 2) * (1 - ‖ζ‖) ^ 2 := by ring
        _ ≤ K * (1 - ‖ζ‖) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hg_zero : ∀ ζ ∈ ball (0 : ℂ) 1, g ζ = 0 :=
    eq_zero_of_subharmonic_quad_vanish hg_c2 hg_cont hg_subh hg_bdry hK_nn hg_quad
  have hιφ_an : AnalyticOnNhd ℂ (ι ∘ φ) (ball (0 : ℂ) 1) := fun ζ hζ ↦
    (hι_an _ (ball_subset_ball (hr₁'_lt.le.trans hr₁_le)
      (hφ_in ζ (ball_subset_closedBall hζ)))).comp
      (hφ_an ζ hζ)
  have hFφ_an : AnalyticOnNhd ℂ (F ∘ φ) (ball (0 : ℂ) 1) := fun ζ hζ ↦
    (hF_an _ (ball_subset_ball hr₁'_lt.le (hφ_in ζ (ball_subset_closedBall hζ)))).comp
      (hφ_an ζ hζ)
  have hP_harm : ∀ ζ ∈ ball (0 : ℂ) 1,
      P ((ι ∘ φ) ζ) = ((F ∘ φ) ζ).re := fun ζ hζ ↦
    sub_eq_zero.mp (hg_zero ζ hζ)
  have hιφ0_U : (ι ∘ φ) 0 ∈ U :=
    hr_U_mem (φ 0) (ball_subset_ball hr₁'_U.le (hφ_in 0 (mem_closedBall_self zero_le_one)))
  have hconst := hno_curve (ι ∘ φ) (F ∘ φ) hιφ_an hFφ_an hP_harm hιφ0_U
  have hd_zero : deriv (ι ∘ φ) 0 = 0 := by
    have hev : (ι ∘ φ) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (ι ∘ φ) 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hconst
    rw [hev.deriv_eq, deriv_const]
  have hchain : deriv (ι ∘ φ) 0 = fderiv ℂ ι (φ 0) (deriv φ 0) :=
    ((hι_an _ (ball_subset_ball (hr₁'_lt.le.trans hr₁_le)
      (hφ_in 0 (mem_closedBall_self zero_le_one)))).differentiableAt.hasFDerivAt.comp_hasDerivAt
      0 (hφ_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt).deriv
  have hinj_φ0 : Function.Injective (fderiv ℂ ι (φ 0)) :=
    hinj_ball (φ 0) (ball_subset_ball hr₁'_inj.le (hφ_in 0 (mem_closedBall_self zero_le_one)))
  exact hφ_d0 (hinj_φ0 (by rw [← hchain, hd_zero, map_zero]))

/-- **CR Stratum Obstruction**: if `P : ℂ^n → ℝ` is a smooth `2k`-homogeneous PSH function
without harmonic complex lines (`P = eval ∘ realCoordsCLE n` of `Q`), then every stratum `st` of
its Levi stratification has full rank `st.rH = 2 * n` at every point `x₀ ∈ st.Y \ st.YNext`. -/
theorem cr_stratum_obstruction {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine n P v)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    (hx₀ : x₀ ∈ st.Y \ st.YNext) : st.rH = 2 * n :=
  cr_stratum_obstruction_of_no_curve hk hP_psh hP_sm hP_hom hPQ st hx₀ isOpen_univ (mem_univ _)
    fun _ _ hf hh hPf _ ↦
      no_harmonic_holomorphic_curve hk hP_sm hP_hom hno_harm zero_lt_one hf hh hPf

/-- Localized variant of `kernel_matrixBH_eq_zero_on_stratum`: at `x₀ ∈ st.Y \ st.YNext`, if no
nonconstant holomorphic harmonic curve passes through an open neighborhood `U` of
`(realCoordsCLE n).symm x₀`, then `(matrixBH Q st.f).map (MvPolynomial.eval x₀)` has trivial
kernel. -/
theorem kernel_matrixBH_eq_zero_of_no_curve {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    (hx₀ : x₀ ∈ st.Y \ st.YNext) {U : Set (EuclideanSpace ℂ (Fin n))}
    (hU_open : IsOpen U) (hx₀_U : (realCoordsCLE n).symm x₀ ∈ U)
    (hno_curve : ∀ (f : ℂ → EuclideanSpace ℂ (Fin n)) (h : ℂ → ℂ),
      AnalyticOnNhd ℂ f (ball 0 1) → AnalyticOnNhd ℂ h (ball 0 1) →
      (∀ ζ ∈ ball 0 1, P (f ζ) = (h ζ).re) → f 0 ∈ U →
      ∀ ζ ∈ ball 0 1, f ζ = f 0)
    (v : Fin (2 * n) → ℝ)
    (hv : ((matrixBH Q st.f).map (MvPolynomial.eval x₀)) *ᵥ v = 0) : v = 0 := by
  have hrH : st.rH = 2 * n :=
    cr_stratum_obstruction_of_no_curve hk hP_psh hP_sm hP_hom hPQ st hx₀ hU_open hx₀_U hno_curve
  have hdet_ne : (((matrixBH Q st.f).submatrix st.rowsH st.colsH).map
      (MvPolynomial.eval x₀)).det ≠ 0 := st.hH_det_ne x₀ hx₀
  have hsub_zero : (((matrixBH Q st.f).submatrix st.rowsH st.colsH).map
      (MvPolynomial.eval x₀)) *ᵥ (v ∘ st.colsH) = 0 := by
    have hbij : Function.Bijective st.colsH := by
      let e : Fin st.rH ≃ Fin (2 * n) := finCongr hrH
      have hinj : Function.Injective (st.colsH ∘ e.symm) :=
        st.colsH.injective.comp e.symm.injective
      have hsurj : Function.Surjective (st.colsH ∘ e.symm) :=
        Finite.injective_iff_surjective.mp hinj
      refine ⟨st.colsH.injective, fun j ↦ ?_⟩
      obtain ⟨i, hi⟩ := hsurj j
      exact ⟨e.symm i, hi⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      Function.comp_apply, Pi.zero_apply]
    have hsum := Fintype.sum_bijective st.colsH hbij
      (fun j' ↦ MvPolynomial.eval x₀ (matrixBH Q st.f (st.rowsH i) (st.colsH j')) *
        v (st.colsH j'))
      (fun j ↦ MvPolynomial.eval x₀ (matrixBH Q st.f (st.rowsH i) j) * v j)
      (fun _ ↦ rfl)
    rw [hsum]
    exact congrFun hv (st.rowsH i)
  have hvc0 : v ∘ st.colsH = 0 := by
    have h1 := congrArg (((((matrixBH Q st.f).submatrix st.rowsH st.colsH).map
      (MvPolynomial.eval x₀)).adjugate) *ᵥ ·) hsub_zero
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdet_ne
  have hsurj : Function.Surjective st.colsH := by
    let e : Fin st.rH ≃ Fin (2 * n) := finCongr hrH
    have h1 := Finite.injective_iff_surjective.mp (st.colsH.injective.comp e.symm.injective)
    intro j; obtain ⟨i, hi⟩ := h1 j; exact ⟨e.symm i, hi⟩
  ext j
  obtain ⟨i, rfl⟩ := hsurj j
  exact congrFun hvc0 i

/-- At every point `x₀ ∈ st.Y \ st.YNext` of a Levi stratum, the real rank-matrix
`(matrixBH Q st.f).map (MvPolynomial.eval x₀)` has trivial kernel. -/
theorem kernel_matrixBH_eq_zero_on_stratum {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine n P v)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    (hx₀ : x₀ ∈ st.Y \ st.YNext) (v : Fin (2 * n) → ℝ)
    (hv : ((matrixBH Q st.f).map (MvPolynomial.eval x₀)) *ᵥ v = 0) : v = 0 :=
  kernel_matrixBH_eq_zero_of_no_curve hk hP_psh hP_sm hP_hom hPQ st hx₀ isOpen_univ (mem_univ _)
    (fun _ _ hf hh hPf _ ↦ no_harmonic_holomorphic_curve hk hP_sm hP_hom hno_harm zero_lt_one
      hf hh hPf) v hv

end

end Complex
