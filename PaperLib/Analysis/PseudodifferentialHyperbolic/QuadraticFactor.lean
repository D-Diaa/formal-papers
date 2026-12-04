module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.PhaseSpaceCovering
public import PaperLib.Analysis.Pseudodifferential.PhaseSpaceFactor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Implicit Function Theorem and Local Quadratic Factorization (Case 2)

This module proves the Case 2 local quadratic factorization of a nonnegative `S(R⁴, R⁻²)` symbol
around a point `z₀` where `a z₀ < fpDelta0 * M_sc * ρ₀⁴` and `‖D² a z₀‖ ≥ fpDelta2 * M_sc * ρ₀²`:

* **Smooth implicit root** (`exists_smooth_implicit_root`): 1D strict monotonicity + IVT +
  inverse function theorem (`ContDiffAt.to_localInverse`) yields a smooth solution `h (θ y, y) = 0`
  on `ball 0 r_y`.
* **Unit-scale Hadamard factorization** (`exists_unitScale_factorization`): uses `θ_ext` and
  the Hadamard integral `e(s, y) = ∫₀¹ (1 - t) ∂²_s g(θ y + t (s - θ y), y) dt` to produce
  globally smooth `(φ_re, r_cut, e_cut)` with uniform `C^K` bounds and exact factorization on
  `‖w‖ ≤ 4 * fpCovRadius`.
* **Rescaled Case 2 factorization** (`exists_case2_factorization`): combines
  `exists_unit_hessian_pos_of_small_val`, `exists_symplectic_alignment`, and
  `exists_unitScale_factorization` to decompose
  `a (z₀ + L z) = R_slice (phaseFst z 0) (phaseTail z) + (phaseSnd z 0 - (Θ z).re)² * E z`
  on `‖z‖ ≤ 4 * fpCovRadius * ρ₀` with all uniform bounds needed for the `n → n - 1` induction.
-/

public section

noncomputable section

open MeasureTheory Real Finset Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap

namespace TauCeti.Symbol

open PaperLib.Analysis.Pseudodifferential

section FeffermanPhongConstants

/-- Phase-space covering radius `c = 10⁻⁶²` (`0 < fpCovRadius ≤ 1 / 8`). -/
def fpCovRadius : ℝ := (10 : ℝ) ^ (-62 : ℤ)

/-- Uniform ellipticity constant `(1 / 12) * fpDelta2` for the Hadamard factor `E`. -/
def fpEllipConst : ℝ := (1 / 12 : ℝ) * fpDelta2

/-- Scale-function constant `M_sc = max(1, M 0, M 1, M 2, M 3, M 4)`. -/
def fpScaleBound (M : ℕ → ℝ) : ℝ :=
  max 1 (max (M 0) (max (M 1) (max (M 2) (max (M 3) (M 4)))))

@[simp]
theorem fpCovRadius_eq : fpCovRadius = (10 : ℝ) ^ (-62 : ℤ) := by rfl

@[simp]
theorem fpEllipConst_eq : fpEllipConst = (1 / 12 : ℝ) * fpDelta2 := by rfl

theorem fpCovRadius_pos : 0 < fpCovRadius := by rw [fpCovRadius_eq]; positivity

theorem fpCovRadius_le_eighth : fpCovRadius ≤ 1 / 8 := by rw [fpCovRadius_eq]; norm_num

theorem fpEllipConst_pos : 0 < fpEllipConst := by
  rw [fpEllipConst_eq]; exact mul_pos (by norm_num) fpDelta2_pos

theorem one_le_fpScaleBound (M : ℕ → ℝ) : 1 ≤ fpScaleBound M := le_max_left _ _

theorem fpScaleBound_pos (M : ℕ → ℝ) : 0 < fpScaleBound M := by linarith [one_le_fpScaleBound M]

theorem le_fpScaleBound_of_le_four (M : ℕ → ℝ) {k : ℕ} (hk : k ≤ 4) :
    M k ≤ fpScaleBound M := by
  interval_cases k
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)

end FeffermanPhongConstants

/-! ### Section 1: Smooth Implicit Root and Smooth Cutoff Extension -/

section ImplicitAndCutoff

/-- Given `h : ℝ × Y → ℝ` smooth with `∂_s h ≥ c_lo > 0` on `[-r_s, r_s] × closedBall 0 r_y`
and `|h (0, y)| < c_lo * (r_s / 2)` for `y ∈ closedBall 0 r_y`, there exists `θ : Y → ℝ` smooth
on `ball 0 r_y` with `|θ y| < r_s / 2` and `h (θ y, y) = 0`. -/
theorem exists_smooth_implicit_root {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y]
    {h : ℝ × Y → ℝ} (hh : ContDiff ℝ ∞ h)
    {c_lo r_s r_y : ℝ} (hc : 0 < c_lo) (hrs : 0 < r_s) (_hry : 0 < r_y)
    (hhs_lo : ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
      c_lo ≤ fderiv ℝ h p (1, 0))
    (hh0_bd : ∀ y ∈ closedBall (0 : Y) r_y, |h (0, y)| < c_lo * (r_s / 2)) :
    ∃ θ : Y → ℝ,
      ContDiffOn ℝ ∞ θ (ball 0 r_y) ∧
      (∀ y ∈ ball 0 r_y, |θ y| < r_s / 2) ∧
      (∀ y ∈ ball 0 r_y, h (θ y, y) = 0) := by
  have hderiv_s : ∀ (y : Y) (s : ℝ),
      HasDerivAt (fun t : ℝ ↦ h (t, y)) (fderiv ℝ h (s, y) (1, 0)) s := fun y s ↦ by
    have h1 := (hh.differentiable (by simp) (s, y)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : Y)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    exact h1.comp_hasDerivAt s h2
  have hmono : ∀ y ∈ closedBall (0 : Y) r_y,
      StrictMonoOn (fun t : ℝ ↦ h (t, y)) (Set.Icc (-r_s) r_s) := fun y hy ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-r_s) r_s)
      (fun t _ ↦ (hderiv_s y t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv_s y t).deriv]
    have hmem : (t, y) ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := by
      refine ⟨?_, hy⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact ⟨ht.1.le, ht.2.le⟩
    exact lt_of_lt_of_le hc (hhs_lo (t, y) hmem)
  have hex : ∀ y ∈ closedBall (0 : Y) r_y, ∃ s : ℝ, |s| < r_s / 2 ∧ h (s, y) = 0 := fun y hy ↦ by
    have hpos_r : 0 < h (r_s / 2, y) := by
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ h (t, y))
        (fun t ↦ fderiv ℝ h (t, y) (1, 0)) (by positivity : (0 : ℝ) < r_s / 2)
        (fun t _ ↦ (hderiv_s y t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hderiv_s y t)
      have hcm : (c, y) ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := by
        refine ⟨?_, hy⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have hlo := hhs_lo (c, y) hcm
      rw [hc_eq, sub_zero, le_div_iff₀ (by positivity : (0 : ℝ) < r_s / 2)] at hlo
      have h0 := (abs_lt.1 (hh0_bd y hy)).1
      linarith
    have hneg_l : h (-(r_s / 2), y) < 0 := by
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ h (t, y))
        (fun t ↦ fderiv ℝ h (t, y) (1, 0)) (by linarith : -(r_s / 2) < (0 : ℝ))
        (fun t _ ↦ (hderiv_s y t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hderiv_s y t)
      have hcm : (c, y) ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := by
        refine ⟨?_, hy⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have hlo := hhs_lo (c, y) hcm
      rw [hc_eq, zero_sub, neg_neg, le_div_iff₀ (by positivity : (0 : ℝ) < r_s / 2)] at hlo
      have h0 := (abs_lt.1 (hh0_bd y hy)).2
      linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ h (t, y)) (Set.Icc (-(r_s / 2)) (r_s / 2)) :=
      fun t _ ↦ (hderiv_s y t).continuousAt.continuousWithinAt
    have hmem0 : (0 : ℝ) ∈ Set.Icc (h (-(r_s / 2), y)) (h (r_s / 2, y)) :=
      ⟨hneg_l.le, hpos_r.le⟩
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (by linarith) hcont hmem0
    refine ⟨s, abs_lt.2 ⟨?_, ?_⟩, hs_eq⟩
    · refine lt_of_le_of_ne hs_mem.1 fun heq ↦ ?_
      dsimp only at hs_eq; rw [heq] at hneg_l; linarith
    · refine lt_of_le_of_ne hs_mem.2 fun heq ↦ ?_
      dsimp only at hs_eq; rw [← heq] at hpos_r; linarith
  classical
  let θ : Y → ℝ := fun y ↦ if hy : y ∈ closedBall (0 : Y) r_y then (hex y hy).choose else 0
  have hθ_lt : ∀ y ∈ closedBall (0 : Y) r_y, |θ y| < r_s / 2 := fun y hy ↦ by
    simp only [θ, hy, ↓reduceDIte]; exact (hex y hy).choose_spec.1
  have hθ_zero : ∀ y ∈ closedBall (0 : Y) r_y, h (θ y, y) = 0 := fun y hy ↦ by
    simp only [θ, hy, ↓reduceDIte]; exact (hex y hy).choose_spec.2
  refine ⟨θ, ?_, fun y hy ↦ hθ_lt y (ball_subset_closedBall hy),
    fun y hy ↦ hθ_zero y (ball_subset_closedBall hy)⟩
  intro y₀ hy₀
  have hy₀_cl : y₀ ∈ closedBall (0 : Y) r_y := ball_subset_closedBall hy₀
  set p₀ : ℝ × Y := (θ y₀, y₀)
  have hp₀_mem : p₀ ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := by
    refine ⟨?_, hy₀_cl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    linarith [hθ_lt y₀ hy₀_cl]
  let a : ℝ := fderiv ℝ h p₀ (1, 0)
  have ha_pos : 0 < a := lt_of_lt_of_le hc (hhs_lo p₀ hp₀_mem)
  let inr : Y →L[ℝ] ℝ × Y := ContinuousLinearMap.inr ℝ ℝ Y
  let L : Y →L[ℝ] ℝ := (fderiv ℝ h p₀).comp inr
  let f' : (ℝ × Y) ≃L[ℝ] (ℝ × Y) :=
    { toFun := fun q ↦ (a * q.1 + L q.2, q.2)
      invFun := fun q ↦ (a⁻¹ * (q.1 - L q.2), q.2)
      map_add' := fun q₁ q₂ ↦ by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
        · rfl
      map_smul' := fun r q ↦ by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, RingHom.id_apply]; ring
        · rfl
      left_inv := fun q ↦ by
        apply Prod.ext
        · simp only [add_sub_cancel_right]; field_simp [ha_pos.ne']
        · rfl
      right_inv := fun q ↦ by
        apply Prod.ext
        · simp only; field_simp [ha_pos.ne']; ring
        · rfl
      continuous_toFun := ((continuous_const.mul continuous_fst).add
        (L.continuous.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun := (continuous_const.mul
        (continuous_fst.sub (L.continuous.comp continuous_snd))).prodMk continuous_snd }
  let Φ : ℝ × Y → ℝ × Y := fun q ↦ (h q, q.2)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ p₀ := (hh.prodMk contDiff_snd).contDiffAt
  have hΦ_fd : HasFDerivAt Φ (f' : (ℝ × Y) →L[ℝ] (ℝ × Y)) p₀ := by
    have hprod := (hh.differentiable (by simp) p₀).hasFDerivAt.prodMk (hasFDerivAt_snd (p := p₀))
    convert hprod using 1
    apply ContinuousLinearMap.ext
    rintro ⟨ds, dy⟩
    apply Prod.ext
    · simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.prod_apply]
      have hdecomp : (ds, dy) = ds • ((1 : ℝ), (0 : Y)) + inr dy := by ext <;> simp [inr]
      conv_rhs => rw [hdecomp]
      rw [map_add, map_smul, smul_eq_mul]
      change a * ds + L dy = ds * a + L dy
      ring
    · rfl
  let Ψ := hΦ_cd.localInverse hΦ_fd (by simp)
  have hΦ_p₀ : Φ p₀ = (0, y₀) := Prod.ext (hθ_zero y₀ hy₀_cl) rfl
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (0, y₀) := by
    rw [← hΦ_p₀]; exact hΦ_cd.to_localInverse hΦ_fd (by simp)
  have hΨ_val : Ψ (0, y₀) = p₀ := by
    rw [← hΦ_p₀]; exact hΦ_cd.localInverse_apply_image hΦ_fd (by simp)
  have hΨ_rinv : ∀ᶠ q in 𝓝 ((0 : ℝ), y₀), Φ (Ψ q) = q := by
    rw [← hΦ_p₀]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_fd (by simp)).eventually_right_inverse
  have hg₀_tend : Tendsto (fun y : Y ↦ ((0 : ℝ), y)) (𝓝 y₀) (𝓝 ((0 : ℝ), y₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hev_rinv : ∀ᶠ y in 𝓝 y₀, Φ (Ψ (0, y)) = (0, y) := hg₀_tend.eventually hΨ_rinv
  have hev_ball : ∀ᶠ y in 𝓝 y₀, y ∈ ball (0 : Y) r_y := isOpen_ball.mem_nhds hy₀
  have hΨ1_cont : ContinuousAt (fun y : Y ↦ (Ψ (0, y)).1) y₀ :=
    (continuous_fst.continuousAt.comp hΨ_cd.continuousAt).comp hg₀_tend
  have hev_s : ∀ᶠ y in 𝓝 y₀, |(Ψ (0, y)).1| < r_s := by
    have hlt : |(Ψ (0, y₀)).1| < r_s := by
      rw [hΨ_val]; linarith [hθ_lt y₀ hy₀_cl]
    exact (continuous_abs.continuousAt.comp hΨ1_cont).eventually (Iio_mem_nhds hlt)
  have hev_eq : θ =ᶠ[𝓝 y₀] fun y ↦ (Ψ (0, y)).1 := by
    filter_upwards [hev_rinv, hev_ball, hev_s] with y hΦy hyb hsy
    have hy_cl : y ∈ closedBall (0 : Y) r_y := ball_subset_closedBall hyb
    have h2 : (Ψ (0, y)).2 = y := congrArg Prod.snd hΦy
    have h1 : h ((Ψ (0, y)).1, y) = 0 := by
      have hfst := congrArg Prod.fst hΦy
      dsimp only [Φ] at hfst
      have hpair : ((Ψ (0, y)).1, y) = Ψ (0, y) := Prod.ext rfl h2.symm
      rw [hpair]; exact hfst
    have hmem1 : θ y ∈ Set.Icc (-r_s) r_s := by
      have := abs_lt.1 (hθ_lt y hy_cl)
      exact ⟨by linarith, by linarith⟩
    have hmem2 : (Ψ (0, y)).1 ∈ Set.Icc (-r_s) r_s := by
      have := abs_lt.1 hsy
      exact ⟨this.1.le, this.2.le⟩
    exact (hmono y hy_cl).injOn hmem1 hmem2 ((hθ_zero y hy_cl).trans h1.symm)
  have hcomp_cd : ContDiffAt ℝ ∞ (fun y : Y ↦ (Ψ (0, y)).1) y₀ :=
    contDiffAt_fst.comp _ (hΨ_cd.comp y₀ (contDiff_const.prodMk contDiff_id).contDiffAt)
  exact (hcomp_cd.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Extend a function `f` that is `C^∞` on `ball 0 R` by multiplying with a `ContDiffBump` `χ`
supported inside `closedBall 0 χ.rOut ⊆ ball 0 R`. -/
private theorem contDiff_bump_mul_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E]
    (χ : ContDiffBump (0 : E)) {R : ℝ} (hR : χ.rOut < R)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 R)) :
    let g : E → ℝ := Set.indicator (ball 0 R) (fun x ↦ χ x * f x)
    ContDiff ℝ ∞ g ∧
    (∀ x ∈ closedBall 0 χ.rIn, g x = f x) ∧
    (∀ x, χ.rOut ≤ ‖x‖ → g x = 0) ∧
    (∀ (k : ℕ) (B_χ B_f : ℕ → ℝ),
      (∀ i ≤ k, 0 ≤ B_χ i) → (∀ i ≤ k, 0 ≤ B_f i) →
      (∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ B_χ i) →
      (∀ i ≤ k, ∀ y ∈ ball 0 R, ‖iteratedFDeriv ℝ i f y‖ ≤ B_f i) →
      ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_χ i * B_f (k - i)) := by
  intro g
  have hzero_nhds : ∀ x, x ∉ ball (0 : E) R → g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := fun x hx ↦ by
    have hgt : χ.rOut < ‖x‖ := by
      have : R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx
      linarith
    have hopen : IsOpen {y : E | χ.rOut < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hgt] with y hy
    dsimp only [g]
    by_cases hyb : y ∈ ball (0 : E) R
    · rw [Set.indicator_of_mem hyb, χ.zero_of_le_dist (by simpa [dist_zero_right] using hy.le),
        zero_mul]
    · rw [Set.indicator_of_notMem hyb]
  have hcd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : E) R
    · have hev : g =ᶠ[𝓝 x] fun y ↦ χ y * f y :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _
      exact (χ.contDiff.contDiffAt.mul ((hf x hx).contDiffAt
        (isOpen_ball.mem_nhds hx))).congr_of_eventuallyEq hev
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero_nhds x hx)
  refine ⟨hcd, ?_, ?_, ?_⟩
  · intro x hx
    have hball : x ∈ ball (0 : E) R := by
      rw [mem_ball, dist_zero_right]
      have h1 : ‖x‖ ≤ χ.rIn := by simpa [mem_closedBall, dist_zero_right] using hx
      linarith [χ.rIn_lt_rOut]
    dsimp only [g]
    rw [Set.indicator_of_mem hball, χ.one_of_mem_closedBall hx, one_mul]
  · intro x hx
    dsimp only [g]
    by_cases hxb : x ∈ ball (0 : E) R
    · rw [Set.indicator_of_mem hxb, χ.zero_of_le_dist (by simpa [dist_zero_right] using hx),
        zero_mul]
    · rw [Set.indicator_of_notMem hxb]
  · intro k B_χ B_f hBχ0 hBf0 hBχ hBf x
    by_cases hx : x ∈ ball (0 : E) R
    · have hev : g =ᶠ[𝓝 x] fun y ↦ χ y * f y :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen k isOpen_ball hx]
      have hsmul := norm_iteratedFDerivWithin_smul_le (f := χ) (g := f) (N := ∞)
        χ.contDiff.contDiffOn hf isOpen_ball.uniqueDiffOn hx (by simp) (n := k)
      refine hsmul.trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx,
        iteratedFDerivWithin_of_isOpen (k - i) isOpen_ball hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hBχ i hi_le x) (Nat.cast_nonneg _))
        (hBf (k - i) (by omega) x hx) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hBχ0 i hi_le))
    · rw [((hzero_nhds x hx).iteratedFDeriv ℝ k).eq_of_nhds]
      have h0 : ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : ℝ)) x‖ = 0 := by
        cases k with
        | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
        | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      rw [h0]
      exact Finset.sum_nonneg fun i hi ↦ by
        have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχ0 i hi_le)) (hBf0 (k - i) (by omega))

end ImplicitAndCutoff

/-! ### Section 2: Unit-Scale Hadamard Quadratic Factorization -/

section UnitScale

private theorem exists_hadamard_ellip_cutoff {m : ℕ}
    {hs_fn : ℝ × (ℝ × CoordinateSpace (m + m)) → ℝ}
    {θ_ext : ℝ × CoordinateSpace (m + m) → ℝ}
    {c_lo r_s r_y : ℝ} (hclo_eq : c_lo = (1 / 6 : ℝ) * fpDelta2)
    (hr_s : r_s = (10 : ℝ) ^ (-14 : ℤ)) (hr_y : r_y = (10 : ℝ) ^ (-28 : ℤ))
    (hry : 0 < r_y)
    {B_gs C_θext Bχz : ℕ → ℝ} (hBgs0 : ∀ k, 0 ≤ B_gs k) (hCθext0 : ∀ k, 0 ≤ C_θext k)
    (hBχz0 : ∀ k, 0 ≤ Bχz k)
    (hhs_cd : ContDiff ℝ ∞ hs_fn) (hθext_cd : ContDiff ℝ ∞ θ_ext)
    (hhs_bd : ∀ k, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall 0 r_y,
      ‖iteratedFDeriv ℝ k hs_fn p‖ ≤ B_gs (k + 2))
    (hhs_lo : ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall 0 r_y, c_lo ≤ hs_fn p)
    (hθext_bd : ∀ k y, ‖iteratedFDeriv ℝ k θ_ext y‖ ≤ C_θext k)
    (hθext_abs : ∀ y, |θ_ext y| ≤ r_s / 2)
    (χ_z : ContDiffBump (0 : CoordinateSpace ((m + 1) + (m + 1))))
    (hχz_in : χ_z.rIn = 4 * fpCovRadius) (hχz_out_eq : χ_z.rOut = 6 * fpCovRadius)
    (hBχz : ∀ k z, ‖iteratedFDeriv ℝ k χ_z z‖ ≤ Bχz k) :
    let D_θmax : ℕ → ℝ := fun k ↦ 1 + ∑ i ∈ Finset.range (k + 1), C_θext i
    let M_hs : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), B_gs (j + 2)
    let C_eext : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ) * M_hs k * (1 + D_θmax k) ^ k
    let C_e0 : ℕ → ℝ := fun k ↦ if k = 0 then C_eext 0 + fpEllipConst else C_eext k
    let C_e : ℕ → ℝ := fun k ↦
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bχz i * C_e0 (k - i)
    ∃ e_cut : CoordinateSpace ((m + 1) + (m + 1)) → ℝ,
      ContDiff ℝ ∞ e_cut ∧ (∀ w, 0 ≤ e_cut w) ∧
      (∀ w, 6 * fpCovRadius ≤ ‖w‖ → e_cut w = 0) ∧
      (∀ k w, ‖iteratedFDeriv ℝ k e_cut w‖ ≤ C_e k) ∧
      (∀ w : CoordinateSpace ((m + 1) + (m + 1)), ‖w‖ ≤ 4 * fpCovRadius →
        fpEllipConst + e_cut w = ∫ t in Set.Icc (0 : ℝ) 1,
          (1 - t) * hs_fn ((1 - t) * θ_ext (phaseFst w 0, phaseTail w) +
            t * phaseSnd w 0, (phaseFst w 0, phaseTail w))) := by
  let Y := ℝ × CoordinateSpace (m + m)
  let Z := CoordinateSpace ((m + 1) + (m + 1))
  let D_θmax : ℕ → ℝ := fun k ↦ 1 + ∑ i ∈ Finset.range (k + 1), C_θext i
  have hDθmax1 : ∀ k, 1 ≤ D_θmax k := fun k ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hCθext0 i)
  let M_hs : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), B_gs (j + 2)
  let C_eext : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ) * M_hs k * (1 + D_θmax k) ^ k
  let C_e0 : ℕ → ℝ := fun k ↦ if k = 0 then C_eext 0 + fpEllipConst else C_eext k
  have hCeext0 : ∀ k, 0 ≤ C_eext k := fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ hBgs0 (j + 2)))
      (pow_nonneg (by linarith [hDθmax1 k]) k)
  have hCe0_nn : ∀ k, 0 ≤ C_e0 k := fun k ↦ by
    dsimp only [C_e0]; split_ifs
    · exact add_nonneg (hCeext0 0) fpEllipConst_pos.le
    · exact hCeext0 k
  let q_t : ℝ → ℝ × Y → ℝ × Y := fun t p ↦ ((1 - t) * θ_ext p.2 + t * p.1, p.2)
  let u_t : ℝ → ℝ × Y → ℝ := fun t p ↦ (1 - t) * hs_fn (q_t t p)
  let μ_Icc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hqt_cd : ∀ t, ContDiff ℝ ∞ (q_t t) := fun t ↦
    ((contDiff_const.mul (hθext_cd.comp contDiff_snd)).add
      (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hut_joint : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × Y) ↦ u_t q.1 q.2) := by
    have hq_j : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × Y) ↦ q_t q.1 q.2) :=
      (((contDiff_const.sub contDiff_fst).mul (hθext_cd.comp (contDiff_snd.comp contDiff_snd))).add
        (contDiff_fst.mul (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_snd.comp contDiff_snd)
    exact (contDiff_const.sub contDiff_fst).mul (hhs_cd.comp hq_j)
  have hqt_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ ball (0 : ℝ × Y) (r_y / 2),
      q_t t p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := fun t ht p hp ↦ by
    have hpn : ‖p‖ < r_y / 2 := by simpa [mem_ball, dist_zero_right] using hp
    have hp1 : |p.1| ≤ r_y / 2 := by
      have : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      rw [Real.norm_eq_abs] at this; linarith
    have hp2 : ‖p.2‖ ≤ r_y / 2 := (le_max_right ‖p.1‖ ‖p.2‖).trans hpn.le
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; dsimp only [q_t]
      have h1 : |(1 - t) * θ_ext p.2 + t * p.1| ≤ (1 - t) * |θ_ext p.2| + t * |p.1| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1])
      have hry_rs : r_y / 2 ≤ r_s / 2 := by rw [hr_s, hr_y]; norm_num
      have ha := mul_le_mul_of_nonneg_left (hθext_abs p.2) (by linarith [ht.2] : 0 ≤ 1 - t)
      have hb := mul_le_mul_of_nonneg_left (hp1.trans hry_rs) ht.1
      linarith
    · rw [mem_closedBall, dist_zero_right]; dsimp only [q_t]; linarith
  have hclm_le : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (L : ℝ × Y →L[ℝ] F), ‖L‖ ≤ 1 → ∀ j ≥ 1, ∀ p, ‖iteratedFDeriv ℝ j L p‖ ≤ 1 := by
    intro F _ _ L hL j hj p
    match j with
    | 0 => omega
    | 1 => rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; exact hL
    | j + 2 =>
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      have hf : (fderiv ℝ fun q : ℝ × Y ↦ L q) = fun _ ↦ L := funext fun _ ↦ L.fderiv
      rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, map_zero, norm_zero]
      exact zero_le_one
  have hfst_op : ‖ContinuousLinearMap.fst ℝ ℝ Y‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
      rw [one_mul]; exact norm_fst_le q
  have hsnd_op : ‖ContinuousLinearMap.snd ℝ ℝ Y‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
      rw [one_mul]; exact norm_snd_le q
  have hut_bd : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ ball (0 : ℝ × Y) (r_y / 2),
      ‖iteratedFDeriv ℝ k (u_t t) p‖ ≤ C_eext k := fun k t ht p hp ↦ by
    have hu_eq : u_t t = fun x ↦ (1 - t) • (hs_fn ∘ q_t t) x := rfl
    rw [hu_eq, iteratedFDeriv_const_smul_apply'
      ((hhs_cd.comp (hqt_cd t)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    have h1t : 1 - t ≤ 1 := by linarith [ht.1]
    refine (mul_le_mul_of_nonneg_right h1t (norm_nonneg _)).trans ?_
    rw [one_mul, ← iteratedFDerivWithin_univ]
    refine norm_iteratedFDerivWithin_comp_le (s := Set.univ) (t := Set.univ) (N := ∞)
      (C := M_hs k) (D := 1 + D_θmax k) hhs_cd.contDiffOn (hqt_cd t).contDiffOn
      (WithTop.coe_le_coe.2 le_top) uniqueDiffOn_univ uniqueDiffOn_univ
      (Set.mapsTo_univ _ _) (Set.mem_univ p) ?_ ?_
    · intro j hj
      rw [iteratedFDerivWithin_univ]
      exact (hhs_bd j (q_t t p) (hqt_mem t ht p hp)).trans
        (Finset.single_le_sum (fun l _ ↦ hBgs0 (l + 2)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    · intro j hj1 hjk
      rw [iteratedFDerivWithin_univ]
      have hf1_cd : ContDiff ℝ ∞ (fun q : ℝ × Y ↦ (1 - t) * θ_ext q.2 + t * q.1) :=
        (contDiff_const.mul (hθext_cd.comp contDiff_snd)).add (contDiff_const.mul contDiff_fst)
      have hmk := norm_iteratedFDeriv_prodMk_le (n := j) (x := p)
        (hf1_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (contDiffAt_snd (n := j))
      have hfst_le : ‖iteratedFDeriv ℝ j (fun q : ℝ × Y ↦ (1 - t) * θ_ext q.2 + t * q.1) p‖ ≤
          1 + D_θmax k := by
        have h1_cd : ContDiff ℝ ∞ (fun q : ℝ × Y ↦ (1 - t) * θ_ext q.2) :=
          contDiff_const.mul (hθext_cd.comp contDiff_snd)
        have h2_cd : ContDiff ℝ ∞ (fun q : ℝ × Y ↦ t * q.1) := contDiff_const.mul contDiff_fst
        have hadd := iteratedFDeriv_add_apply (x := p) (i := j)
          (h1_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
          (h2_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        change ‖iteratedFDeriv ℝ j ((fun q : ℝ × Y ↦ (1 - t) * θ_ext q.2) +
          (fun q : ℝ × Y ↦ t * q.1)) p‖ ≤ _
        rw [hadd]; refine (norm_add_le _ _).trans ?_
        have hA : ‖iteratedFDeriv ℝ j (fun q : ℝ × Y ↦ (1 - t) * θ_ext q.2) p‖ ≤ D_θmax k := by
          have hA_eq : (fun q : ℝ × Y ↦ (1 - t) * θ_ext q.2) =
              fun q ↦ (1 - t) • (θ_ext ∘ ContinuousLinearMap.snd ℝ ℝ Y) q := rfl
          rw [hA_eq, iteratedFDeriv_const_smul_apply'
            ((hθext_cd.comp (ContinuousLinearMap.snd ℝ ℝ Y).contDiff).of_le
              (WithTop.coe_le_coe.2 le_top)).contDiffAt,
            norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            (ContinuousLinearMap.snd ℝ ℝ Y).iteratedFDeriv_comp_right hθext_cd p
              (WithTop.coe_le_coe.2 le_top)]
          have hn := (iteratedFDeriv ℝ j θ_ext p.2).norm_compContinuousLinearMap_le
            (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ Y)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
          have hcs : ‖(iteratedFDeriv ℝ j θ_ext p.2).compContinuousLinearMap
              (fun _ ↦ ContinuousLinearMap.snd ℝ ℝ Y)‖ ≤ C_θext j :=
            hn.trans ((mul_le_mul (hθext_bd j p.2)
              (pow_le_pow_left₀ (norm_nonneg _) hsnd_op j) (by positivity)
              (hCθext0 j)).trans_eq (by simp))
          have hle_sum : C_θext j ≤ D_θmax k := by
            have := Finset.single_le_sum (f := C_θext) (fun l _ ↦ hCθext0 l)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))
            dsimp only [D_θmax]; linarith
          exact (mul_le_mul h1t hcs (norm_nonneg _) zero_le_one).trans (by linarith)
        have hB : ‖iteratedFDeriv ℝ j (fun q : ℝ × Y ↦ t * q.1) p‖ ≤ 1 := by
          have hB_eq : (fun q : ℝ × Y ↦ t * q.1) =
              fun q ↦ t • ContinuousLinearMap.fst ℝ ℝ Y q := rfl
          rw [hB_eq, iteratedFDeriv_const_smul_apply'
            (((ContinuousLinearMap.fst ℝ ℝ Y).contDiff.of_le
              (WithTop.coe_le_coe.2 le_top)).contDiffAt),
            norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul ht.2 (hclm_le _ hfst_op j hj1 p) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        linarith
      have hsnd_le : ‖iteratedFDeriv ℝ j (fun q : ℝ × Y ↦ q.2) p‖ ≤ 1 + D_θmax k :=
        (hclm_le (ContinuousLinearMap.snd ℝ ℝ Y) hsnd_op j hj1 p).trans (by linarith [hDθmax1 k])
      have hpow : 1 + D_θmax k ≤ (1 + D_θmax k) ^ j := by
        simpa using pow_le_pow_right₀ (by linarith [hDθmax1 k] : 1 ≤ 1 + D_θmax k) hj1
      exact hmk.trans ((max_le hfst_le hsnd_le).trans hpow)
  let e_ext : ℝ × Y → ℝ := fun p ↦ ∫ t, u_t t p ∂μ_Icc
  have heext_cd : ContDiffOn ℝ ∞ e_ext (ball 0 (r_y / 2)) := by
    rw [contDiffOn_infty]; intro N
    refine contDiffOn_integral_ball (u := u_t) (μ := μ_Icc) (z₀ := 0) (R := r_y / 2)
      (.of_forall fun t ↦ ((contDiff_const.mul (hhs_cd.comp (hqt_cd t))).of_le (by simp)))
      (fun k hk p _ ↦
        (continuous_iteratedFDeriv_param (hut_joint.of_le (by simp)) hk p).aestronglyMeasurable)
      (bound := fun k _ ↦ C_eext k) (fun k _ ↦ integrable_const _)
      (fun k _ ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht p hp ↦ hut_bd k t ht p hp)
  have heext_deriv : ∀ k, ∀ p ∈ ball (0 : ℝ × Y) (r_y / 2),
      ‖iteratedFDeriv ℝ k e_ext p‖ ≤ C_eext k := fun k p hp ↦ by
    have heq := iteratedFDeriv_integral_ball (u := u_t) (μ := μ_Icc) (z₀ := 0) (R := r_y / 2)
      (N := k) (.of_forall fun t ↦ ((contDiff_const.mul (hhs_cd.comp (hqt_cd t))).of_le (by simp)))
      (fun j hj q _ ↦
        (continuous_iteratedFDeriv_param (hut_joint.of_le (by simp)) hj q).aestronglyMeasurable)
      (bound := fun j _ ↦ C_eext j) (fun j _ ↦ integrable_const _)
      (fun j _ ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht q hq ↦ hut_bd j t ht q hq)
      le_rfl hp
    rw [heq]
    calc ‖∫ t, iteratedFDeriv ℝ k (u_t t) p ∂μ_Icc‖
        ≤ ∫ t, ‖iteratedFDeriv ℝ k (u_t t) p‖ ∂μ_Icc := norm_integral_le_integral_norm _
      _ ≤ ∫ _, C_eext k ∂μ_Icc := by
          refine integral_mono_ae ?_ (integrable_const _)
            ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hut_bd k t ht p hp)
          exact (integrable_const (C_eext k)).mono'
            (continuous_iteratedFDeriv_param
              (hut_joint.of_le (by simp)) le_rfl p).norm.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hut_bd k t ht p hp)
      _ = C_eext k := by simp [μ_Icc]
  have heext_lo : ∀ p ∈ ball (0 : ℝ × Y) (r_y / 2), fpEllipConst ≤ e_ext p := fun p hp ↦ by
    have hint_lo : ∫ t in Set.Icc (0 : ℝ) 1, (1 - t) * c_lo = fpEllipConst := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ 2 / 2) * c_lo) ((1 - t) * c_lo) t := fun t _ ↦ by
        have hs : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
        convert (((hs.pow 2).div_const 2).neg).mul_const c_lo using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1),
        hclo_eq, fpEllipConst_eq]; ring
    rw [← hint_lo]
    refine integral_mono_ae
      (((continuous_const.sub continuous_id).mul continuous_const).integrableOn_Icc)
      ((integrable_const (C_eext 0)).mono'
        (hut_joint.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          simpa [norm_iteratedFDeriv_zero] using hut_bd 0 t ht p hp))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        mul_le_mul_of_nonneg_left (hhs_lo (q_t t p) (hqt_mem t ht p hp)) (by linarith [ht.2]))
  let S_fwd : Z →L[ℝ] ℝ × Y := (splitSndZero m).toContinuousLinearMap
  have hSfwd_le : ‖S_fwd‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦
    (norm_splitSndZero_le m w).trans_eq (one_mul _).symm
  have hmaps_ball : Set.MapsTo S_fwd (ball (0 : Z) (r_y / 2)) (ball (0 : ℝ × Y) (r_y / 2)) := by
    intro w hw; rw [mem_ball, dist_zero_right] at hw ⊢
    exact (norm_splitSndZero_le m w).trans_lt hw
  let f_e : Z → ℝ := fun w ↦ e_ext (S_fwd w) - fpEllipConst
  have hfe_cd : ContDiffOn ℝ ∞ f_e (ball 0 (r_y / 2)) :=
    (heext_cd.comp S_fwd.contDiff.contDiffOn hmaps_ball).sub contDiffOn_const
  have hfe_bd : ∀ k, ∀ w ∈ ball (0 : Z) (r_y / 2), ‖iteratedFDeriv ℝ k f_e w‖ ≤ C_e0 k :=
    fun k w hw ↦ by
      have hSw : S_fwd w ∈ ball (0 : ℝ × Y) (r_y / 2) := hmaps_ball hw
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]; simp only [f_e, C_e0, ↓reduceIte]
        have h0 := heext_deriv 0 (S_fwd w) hSw; rw [norm_iteratedFDeriv_zero] at h0
        exact (norm_sub_le _ _).trans
          (add_le_add h0 (by rw [Real.norm_of_nonneg fpEllipConst_pos.le]))
      | succ k =>
        have hsub : iteratedFDeriv ℝ (k + 1) f_e w =
            iteratedFDeriv ℝ (k + 1) (e_ext ∘ S_fwd) w := by
          have hfe_eq : f_e = (e_ext ∘ S_fwd) - (fun _ ↦ fpEllipConst) := rfl
          have hcd_comp : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞) (e_ext ∘ S_fwd) w :=
            (((heext_cd (S_fwd w) hSw).contDiffAt (isOpen_ball.mem_nhds hSw)).comp w
              S_fwd.contDiff.contDiffAt).of_le (by simp)
          rw [hfe_eq, iteratedFDeriv_sub_apply hcd_comp contDiffAt_const,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, sub_zero]
        dsimp only [C_e0]; simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [hsub]
        have hpre : IsOpen (S_fwd ⁻¹' ball (0 : ℝ × Y) (r_y / 2)) :=
          isOpen_ball.preimage S_fwd.continuous
        rw [← iteratedFDerivWithin_of_isOpen (k + 1) hpre hSw,
          S_fwd.iteratedFDerivWithin_comp_right heext_cd isOpen_ball.uniqueDiffOn
            hpre.uniqueDiffOn hSw (WithTop.coe_le_coe.2 le_top),
          iteratedFDerivWithin_of_isOpen (k + 1) isOpen_ball hSw]
        have hn := (iteratedFDeriv ℝ (k + 1) e_ext (S_fwd w)).norm_compContinuousLinearMap_le
          (fun _ ↦ S_fwd)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
        exact hn.trans ((mul_le_mul (heext_deriv (k + 1) (S_fwd w) hSw)
          (pow_le_pow_left₀ (norm_nonneg _) hSfwd_le (k + 1)) (by positivity)
          (hCeext0 (k + 1))).trans_eq (by simp))
  have hχz_out : χ_z.rOut < r_y / 2 := by rw [hχz_out_eq, hr_y, fpCovRadius_eq]; norm_num
  obtain ⟨hecut_cd, hecut_eq, hecut_zero, hecut_deriv⟩ := contDiff_bump_mul_ite χ_z hχz_out hfe_cd
  let e_cut : Z → ℝ := Set.indicator (ball (0 : Z) (r_y / 2)) (fun w ↦ χ_z w * f_e w)
  refine ⟨e_cut, hecut_cd, fun w ↦ ?_, fun w hw ↦ hecut_zero w (by rwa [hχz_out_eq]),
    fun k w ↦ hecut_deriv k Bχz C_e0 (fun i _ ↦ hBχz0 i) (fun i _ ↦ hCe0_nn i)
      (fun i _ z ↦ hBχz i z) (fun i _ z hz ↦ hfe_bd i z hz) w, fun w hw ↦ ?_⟩
  · dsimp only [e_cut]
    by_cases hw : w ∈ ball (0 : Z) (r_y / 2)
    · rw [Set.indicator_of_mem hw]
      exact mul_nonneg (χ_z.nonneg' w) (sub_nonneg.2 (heext_lo (S_fwd w) (hmaps_ball hw)))
    · rw [Set.indicator_of_notMem hw]
  · have hw_cl : w ∈ closedBall (0 : Z) χ_z.rIn := by
      rw [hχz_in, mem_closedBall, dist_zero_right]; exact hw
    have hmatch : fpEllipConst + e_cut w = e_ext (S_fwd w) := by
      dsimp only [e_cut]; rw [hecut_eq w hw_cl]; dsimp only [f_e]; ring
    rw [hmatch]
    have hS1 : (S_fwd w).1 = phaseSnd w 0 := congrArg Prod.fst (splitSndZero_apply m w)
    have hS2 : (S_fwd w).2 = (phaseFst w 0, phaseTail w) :=
      congrArg Prod.snd (splitSndZero_apply m w)
    dsimp only [e_ext, u_t, q_t, μ_Icc]; simp only [hS1, hS2]

/-- Unit-scale quadratic factorization for Case 2: given uniform bounds `B_g` on `closedBall 0 1`,
produces globally smooth `(φ_re, r_cut, e_cut)` with uniform `C^K` bounds depending only on
`(m, B_g)`, `r_cut ≥ 0`, `e_cut ≥ 0`, all supported in `closedBall 0 (6 * fpCovRadius)`, and
exact factorization on `‖w‖ ≤ 4 * fpCovRadius`. -/
theorem exists_unitScale_factorization (m : ℕ) (B_g : ℕ → ℝ) (hBg : ∀ k, 0 ≤ B_g k) :
    ∃ (C_φ C_r C_e : ℕ → ℝ),
      (∀ k, 0 ≤ C_φ k) ∧ (∀ k, 0 ≤ C_r k) ∧ (∀ k, 0 ≤ C_e k) ∧
      ∀ (g : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
        ContDiff ℝ ∞ g → (∀ z, 0 ≤ g z) →
        g 0 < fpDelta0 →
        (1 / 3 : ℝ) * fpDelta2 ≤
          iteratedFDeriv ℝ 2 g 0 ![phaseSndZeroVec m, phaseSndZeroVec m] →
        (∀ z ∈ closedBall 0 1, ‖iteratedFDeriv ℝ 2 g z‖ ≤ 117) →
        (∀ z ∈ closedBall 0 1, ‖iteratedFDeriv ℝ 3 g z‖ ≤ 108) →
        (∀ k, ∀ z ∈ closedBall 0 1, ‖iteratedFDeriv ℝ k g z‖ ≤ B_g k) →
        ∃ (φ_re : CoordinateSpace ((m + 1) + (m + 1)) → ℝ)
          (r_cut : ℝ × CoordinateSpace (m + m) → ℝ)
          (e_cut : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
          ContDiff ℝ ∞ φ_re ∧ ContDiff ℝ ∞ r_cut ∧ ContDiff ℝ ∞ e_cut ∧
          (∀ y, 0 ≤ r_cut y) ∧ (∀ w, 0 ≤ e_cut w) ∧
          (∀ w, 6 * fpCovRadius ≤ ‖w‖ → φ_re w = 0) ∧
          (∀ y, 6 * fpCovRadius ≤ ‖y‖ → r_cut y = 0) ∧
          (∀ w, 6 * fpCovRadius ≤ ‖w‖ → e_cut w = 0) ∧
          (∀ k w, ‖iteratedFDeriv ℝ k φ_re w‖ ≤ C_φ k) ∧
          (∀ k y, ‖iteratedFDeriv ℝ k r_cut y‖ ≤ C_r k) ∧
          (∀ k w, ‖iteratedFDeriv ℝ k e_cut w‖ ≤ C_e k) ∧
          (∀ w : CoordinateSpace ((m + 1) + (m + 1)), ‖w‖ ≤ 4 * fpCovRadius →
            g w = r_cut (phaseFst w 0, phaseTail w) +
              (phaseSnd w 0 - φ_re w) ^ 2 * (fpEllipConst + e_cut w)) := by
  let Y := ℝ × CoordinateSpace (m + m)
  let Z := CoordinateSpace ((m + 1) + (m + 1))
  obtain ⟨r_s, r_y, hr_s, hr_y⟩ :
      ∃ a b : ℝ, a = (10 : ℝ) ^ (-14 : ℤ) ∧ b = (10 : ℝ) ^ (-28 : ℤ) := ⟨_, _, rfl, rfl⟩
  obtain ⟨c_lo, hclo_eq⟩ : ∃ c : ℝ, c = (1 / 6 : ℝ) * fpDelta2 := ⟨_, rfl⟩
  have hrs : 0 < r_s := by rw [hr_s]; positivity
  have hry : 0 < r_y := by rw [hr_y]; positivity
  have hclo : 0 < c_lo := by rw [hclo_eq]; exact mul_pos (by norm_num) fpDelta2_pos
  -- Uniform derivative bounds for `g_split` and `h = ∂_s g_split` on the product ball.
  let B_gs : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * B_g k
  let B_h : ℕ → ℝ := fun k ↦ B_gs (k + 1)
  have hBh_nn : ∀ k, 0 ≤ B_h k := fun k ↦ mul_nonneg (by positivity) (hBg (k + 1))
  -- Obtain uniform `C^K` bounds for `θ` on `ball 0 r_y`.
  choose D_θ hDθ1 hDθ using exists_implicit_deriv_bound (Y := Y) B_h hBh_nn hclo (r_s := r_s)
    (r_y := r_y)
  -- Fixed smooth cutoffs `χ_θ` on `Y`, `χ_y` on `Y`, and `χ_z` on `Z`.
  let χ_θ : ContDiffBump (0 : Y) := ⟨r_y / 2, 3 * r_y / 4, by positivity, by linarith⟩
  let χ_y : ContDiffBump (0 : Y) :=
    ⟨4 * fpCovRadius, 6 * fpCovRadius, by have := fpCovRadius_pos; positivity,
      by have := fpCovRadius_pos; linarith⟩
  let χ_z : ContDiffBump (0 : Z) :=
    ⟨4 * fpCovRadius, 6 * fpCovRadius, by have := fpCovRadius_pos; positivity,
      by have := fpCovRadius_pos; linarith⟩
  have hcs_bd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : E → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B := fun hf hcs k ↦ by
    rcases (hf.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
        (hcs.iteratedFDeriv k) with ⟨B, hB⟩
    exact ⟨max 0 B, le_max_left _ _, fun x ↦ (hB x).trans (le_max_right _ _)⟩
  choose Bχθ hBχθ0 hBχθ using hcs_bd χ_θ.contDiff χ_θ.hasCompactSupport
  choose Bχy hBχy0 hBχy using hcs_bd χ_y.contDiff χ_y.hasCompactSupport
  choose Bχz hBχz0 hBχz using hcs_bd χ_z.contDiff χ_z.hasCompactSupport
  -- Explicit uniform constants for `θ_ext`, `φ_re`, `r_cut`, `e_ext`, `e_cut`.
  let C_θext : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bχθ i * D_θ (k - i)
  have hCθext0 : ∀ k, 0 ≤ C_θext k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχθ0 i)) (by linarith [hDθ1 (k - i)])
  let D_θmax : ℕ → ℝ := fun k ↦ 1 + ∑ i ∈ Finset.range (k + 1), C_θext i
  have hDθmax1 : ∀ k, 1 ≤ D_θmax k := fun k ↦ by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), C_θext i :=
      Finset.sum_nonneg fun i _ ↦ hCθext0 i
    dsimp only [D_θmax]; linarith
  let C_φ : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bχz i * C_θext (k - i)
  let M_gs : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), B_gs j
  let C_rext : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ) * M_gs k * (D_θmax k) ^ k
  let C_r : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bχy i * C_rext (k - i)
  let M_hs : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), B_gs (j + 2)
  let C_eext : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ) * M_hs k * (1 + D_θmax k) ^ k
  let C_e0 : ℕ → ℝ := fun k ↦ if k = 0 then C_eext 0 + fpEllipConst else C_eext k
  let C_e : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bχz i * C_e0 (k - i)
  have hCφ0 : ∀ k, 0 ≤ C_φ k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχz0 i)) (hCθext0 (k - i))
  have hCrext0 : ∀ k, 0 ≤ C_rext k := fun k ↦ by
    have hM0 : 0 ≤ M_gs k :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hBg j)
    have hD0 : 0 ≤ D_θmax k := by linarith [hDθmax1 k]
    dsimp only [C_rext]; positivity
  have hCr0 : ∀ k, 0 ≤ C_r k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχy0 i)) (hCrext0 (k - i))
  have hCeext0 : ∀ k, 0 ≤ C_eext k := fun k ↦ by
    have hM0 : 0 ≤ M_hs k :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hBg (j + 2))
    have hD0 : 0 ≤ 1 + D_θmax k := by linarith [hDθmax1 k]
    dsimp only [C_eext]; positivity
  have hCe0_nn : ∀ k, 0 ≤ C_e0 k := fun k ↦ by
    dsimp only [C_e0]; split_ifs
    · exact add_nonneg (hCeext0 0) fpEllipConst_pos.le
    · exact hCeext0 k
  have hCe0 : ∀ k, 0 ≤ C_e k := fun k ↦
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχz0 i)) (hCe0_nn (k - i))
  refine ⟨C_φ, C_r, C_e, hCφ0, hCr0, hCe0, fun g hg hnn hg0 hD2_0 hD2_b hD3_b hBg_g ↦ ?_⟩
  -- Pull `g` back to `ℝ × Y` via `(splitSndZero m).symm`.
  let S_inv : ℝ × Y →L[ℝ] Z := (splitSndZero m).symm.toContinuousLinearMap
  have hSinv_le : ‖S_inv‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p ↦ norm_splitSndZero_symm_le m p
  let g_split : ℝ × Y → ℝ := fun p ↦ g (S_inv p)
  have hgs_cd : ContDiff ℝ ∞ g_split := hg.comp S_inv.contDiff
  have hgs_ball : ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
      S_inv p ∈ closedBall (0 : Z) 1 := fun p hp ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hpn : ‖p‖ ≤ r_s := by
      rw [Prod.norm_def]
      have h1 : ‖p.1‖ ≤ r_s := by simpa [mem_closedBall, dist_zero_right] using hp.1
      have h2 : ‖p.2‖ ≤ r_y := by simpa [mem_closedBall, dist_zero_right] using hp.2
      have hry_rs : r_y ≤ r_s := by rw [hr_s, hr_y]; norm_num
      exact max_le h1 (h2.trans hry_rs)
    have h2rs : 2 * r_s ≤ 1 := by rw [hr_s]; norm_num
    exact (norm_splitSndZero_symm_le m p).trans (by linarith)
  have hgs_bd : ∀ k, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
      ‖iteratedFDeriv ℝ k g_split p‖ ≤ B_gs k := fun k p hp ↦ by
    have hcomp := S_inv.iteratedFDeriv_comp_right hg p (by simp : (k : ℕ∞) ≤ ∞)
    have hnorm := (iteratedFDeriv ℝ k g (S_inv p)).norm_compContinuousLinearMap_le (fun _ ↦ S_inv)
    have heq : g_split = g ∘ S_inv := rfl
    rw [heq, hcomp]
    calc ‖(iteratedFDeriv ℝ k g (S_inv p)).compContinuousLinearMap (fun _ ↦ S_inv)‖
        ≤ ‖iteratedFDeriv ℝ k g (S_inv p)‖ * ∏ _ : Fin k, ‖S_inv‖ := hnorm
      _ ≤ B_g k * (2 : ℝ) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul (hBg_g k (S_inv p) (hgs_ball p hp))
            (pow_le_pow_left₀ (norm_nonneg _) hSinv_le k) (by positivity) (hBg k)
      _ = B_gs k := by dsimp only [B_gs]; ring
  -- Define `h p = ∂_s g_split p` and `hs_fn p = ∂²_s g_split p`.
  let ev1 : (ℝ × Y →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Y))
  have hev1_le : ‖ev1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    have h1 : ‖((1 : ℝ), (0 : Y))‖ = 1 := by simp [Prod.norm_def]
    simpa [ev1, h1] using L.le_opNorm ((1 : ℝ), (0 : Y))
  let h : ℝ × Y → ℝ := fun p ↦ ev1 (fderiv ℝ g_split p)
  have hh_cd : ContDiff ℝ ∞ h := ev1.contDiff.comp (hgs_cd.fderiv_right (by simp))
  let hs_fn : ℝ × Y → ℝ := fun p ↦ ev1 (fderiv ℝ h p)
  have hhs_cd : ContDiff ℝ ∞ hs_fn := ev1.contDiff.comp (hh_cd.fderiv_right (by simp))
  have hh_bd : ∀ k, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
      ‖iteratedFDeriv ℝ k h p‖ ≤ B_h k := fun k p hp ↦ by
    have h1 : iteratedFDeriv ℝ k h p =
        ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g_split) p) :=
      ev1.iteratedFDeriv_comp_left
        ((hgs_cd.fderiv_right (m := ∞) (by simp)).contDiffAt)
        (WithTop.coe_le_coe.2 le_top)
    rw [h1]
    have h2 := ev1.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k (fderiv ℝ g_split) p)
    rw [norm_iteratedFDeriv_fderiv] at h2
    calc ‖ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ g_split) p)‖
        ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) g_split p‖ :=
          h2.trans (mul_le_mul_of_nonneg_right hev1_le (norm_nonneg _))
      _ ≤ B_h k := by simpa [B_h] using hgs_bd (k + 1) p hp
  have hhs_bd : ∀ k, ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
      ‖iteratedFDeriv ℝ k hs_fn p‖ ≤ B_gs (k + 2) := fun k p hp ↦ by
    have h1 : iteratedFDeriv ℝ k hs_fn p =
        ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ h) p) :=
      ev1.iteratedFDeriv_comp_left
        ((hh_cd.fderiv_right (m := ∞) (by simp)).contDiffAt)
        (WithTop.coe_le_coe.2 le_top)
    rw [h1]
    have h2 := ev1.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k (fderiv ℝ h) p)
    rw [norm_iteratedFDeriv_fderiv] at h2
    calc ‖ev1.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ h) p)‖
        ≤ 1 * ‖iteratedFDeriv ℝ (k + 1) h p‖ :=
          h2.trans (mul_le_mul_of_nonneg_right hev1_le (norm_nonneg _))
      _ ≤ B_gs (k + 2) := by simpa [B_h] using hh_bd (k + 1) p hp
  -- Explicit formula `h p = fderiv ℝ g (S_inv p) eζ₀` and `hs_fn p = D² g (S_inv p) ![eζ₀, eζ₀]`.
  have hh_eq_g : ∀ p, h p = fderiv ℝ g (S_inv p) (phaseSndZeroVec m) := fun p ↦ by
    have h1 := ((hg.differentiable (by simp) (S_inv p)).hasFDerivAt.comp p
      S_inv.hasFDerivAt).fderiv
    have heq : g_split = g ∘ S_inv := rfl
    change fderiv ℝ g_split p ((1 : ℝ), (0 : Y)) = _
    rw [heq, h1, ContinuousLinearMap.comp_apply]
    change fderiv ℝ g (S_inv p) ((splitSndZero m).symm ((1 : ℝ), (0 : Y))) = _
    rw [splitSndZero_symm_one_zero]
  have hhs_eq_g : ∀ p, hs_fn p =
      iteratedFDeriv ℝ 2 g (S_inv p) ![phaseSndZeroVec m, phaseSndZeroVec m] := fun p ↦ by
    have h1 : fderiv ℝ h p =
        (ev1.comp (fderiv ℝ (fderiv ℝ g_split) p)) := by
      exact (ev1.hasFDerivAt.comp p
        ((hgs_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt).fderiv
    change fderiv ℝ h p ((1 : ℝ), (0 : Y)) = _
    rw [h1, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fderiv ℝ g_split) p ((1 : ℝ), (0 : Y)) ((1 : ℝ), (0 : Y)) = _
    have h2 : iteratedFDeriv ℝ 2 g_split p ![((1 : ℝ), (0 : Y)), ((1 : ℝ), (0 : Y))] =
        fderiv ℝ (fderiv ℝ g_split) p ((1 : ℝ), (0 : Y)) ((1 : ℝ), (0 : Y)) :=
      iteratedFDeriv_two_apply g_split p _
    rw [← h2]
    have hcomp := S_inv.iteratedFDeriv_comp_right hg p (by simp : (2 : ℕ∞) ≤ ∞)
    have heq : g_split = g ∘ S_inv := rfl
    rw [heq, hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1; funext i; fin_cases i <;> exact splitSndZero_symm_one_zero m
  -- Lower bound `c_lo ≤ hs_fn p` on `closedBall 0 r_s ×ˢ closedBall 0 r_y`.
  have hhs_lo : ∀ p ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y,
      c_lo ≤ fderiv ℝ h p (1, 0) := fun p hp ↦ by
    change c_lo ≤ hs_fn p
    rw [hhs_eq_g p]
    have hlip : ‖iteratedFDeriv ℝ 2 g (S_inv p) - iteratedFDeriv ℝ 2 g 0‖ ≤ 108 * ‖S_inv p‖ := by
      have hconv := convex_closedBall (0 : Z) 1
      have hsub := hconv.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ 2 g)
        (s := closedBall 0 1) (C := 108)
        (fun z _ ↦ hg.differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2)) z)
        (fun z hz ↦ by
          rw [norm_fderiv_iteratedFDeriv]
          exact hD3_b z hz)
        (mem_closedBall_self zero_le_one) (hgs_ball p hp)
      simpa [sub_zero] using hsub
    have hdiff : |iteratedFDeriv ℝ 2 g (S_inv p) ![phaseSndZeroVec m, phaseSndZeroVec m] -
        iteratedFDeriv ℝ 2 g 0 ![phaseSndZeroVec m, phaseSndZeroVec m]| ≤ 108 * ‖S_inv p‖ := by
      rw [← Real.norm_eq_abs, ← sub_apply]
      have hle := (iteratedFDeriv ℝ 2 g (S_inv p) - iteratedFDeriv ℝ 2 g 0).le_opNorm
        ![phaseSndZeroVec m, phaseSndZeroVec m]
      have hprod : (∏ i : Fin 2, ‖(![phaseSndZeroVec m, phaseSndZeroVec m] i)‖) = 1 := by
        simp [Fin.prod_univ_two]
      rw [hprod, mul_one] at hle
      exact hle.trans hlip
    have hSinv_small : ‖S_inv p‖ ≤ 2 * r_s := by
      have hpn : ‖p‖ ≤ r_s := by
        rw [Prod.norm_def]
        have h1 : ‖p.1‖ ≤ r_s := by simpa [mem_closedBall, dist_zero_right] using hp.1
        have h2 : ‖p.2‖ ≤ r_y := by simpa [mem_closedBall, dist_zero_right] using hp.2
        have hry_rs : r_y ≤ r_s := by rw [hr_s, hr_y]; norm_num
        exact max_le h1 (h2.trans hry_rs)
      exact (norm_splitSndZero_symm_le m p).trans (by linarith)
    have hnum : 108 * (2 * r_s) ≤ (1 / 6 : ℝ) * fpDelta2 := by
      rw [hr_s, fpDelta2_eq]; norm_num
    have h1 := (abs_le.1 hdiff).1
    rw [hclo_eq]
    linarith [hD2_0]
  -- Glaeser + MVT bound `|h (0, y)| < c_lo * (r_s / 2)` for `y ∈ closedBall 0 r_y`.
  have hh0_bd : ∀ y ∈ closedBall (0 : Y) r_y, |h (0, y)| < c_lo * (r_s / 2) := fun y hy ↦ by
    obtain ⟨t₀, ht₀⟩ : ∃ t : ℝ, t = (10 : ℝ) ^ (-30 : ℤ) := ⟨_, rfl⟩
    have ht₀_pos : 0 < t₀ := by rw [ht₀]; positivity
    have ht₀_le : t₀ ≤ 1 := by rw [ht₀]; norm_num
    have hgl := glaeser_ball_ineq (hg.of_le (by norm_num)) hnn (by norm_num : (0 : ℝ) ≤ 117)
      hD2_b (t := t₀) ht₀_pos.le ht₀_le
    have hfd0 : ‖fderiv ℝ g 0‖ ≤ 60 * t₀ := by
      have h1 : ‖fderiv ℝ g 0‖ * t₀ < 60 * t₀ ^ 2 := by
        have hnum : fpDelta0 + (117 / 2 : ℝ) * t₀ ^ 2 < 60 * t₀ ^ 2 := by
          rw [ht₀, fpDelta0_eq]; norm_num
        linarith [hg0]
      nlinarith
    have hh00 : |h (0, 0)| ≤ 60 * t₀ := by
      rw [hh_eq_g (0, 0), show S_inv (0, 0) = 0 from map_zero S_inv, ← Real.norm_eq_abs]
      have hle := (fderiv ℝ g 0).le_opNorm (phaseSndZeroVec m)
      rw [norm_phaseSndZeroVec, mul_one] at hle
      exact hle.trans hfd0
    have hp_mem : ((0 : ℝ), y) ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y :=
      ⟨mem_closedBall_self hrs.le, hy⟩
    have hlip : ‖fderiv ℝ g (S_inv (0, y)) - fderiv ℝ g 0‖ ≤ 117 * ‖S_inv (0, y)‖ := by
      have hconv := convex_closedBall (0 : Z) 1
      have hsub := hconv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ g)
        (s := closedBall 0 1) (C := 117)
        (fun z _ ↦ (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
        (fun z hz ↦ by
          have : ‖fderiv ℝ (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ 2 g z‖ := by
            rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          rw [this]
          exact hD2_b z hz)
        (mem_closedBall_self zero_le_one) (hgs_ball (0, y) hp_mem)
      simpa [sub_zero] using hsub
    have hSinv_y : ‖S_inv (0, y)‖ ≤ 2 * r_y := by
      have hy_n : ‖((0 : ℝ), y)‖ ≤ r_y := by
        rw [Prod.norm_def, norm_zero]
        exact max_le hry.le (by simpa [mem_closedBall, dist_zero_right] using hy)
      exact (norm_splitSndZero_symm_le m (0, y)).trans (by linarith)
    have hdiff : |h (0, y) - h (0, 0)| ≤ 117 * (2 * r_y) := by
      rw [hh_eq_g (0, y), hh_eq_g (0, 0), show S_inv (0, 0) = 0 from map_zero S_inv,
        ← Real.norm_eq_abs, ← sub_apply]
      have hle := (fderiv ℝ g (S_inv (0, y)) - fderiv ℝ g 0).le_opNorm (phaseSndZeroVec m)
      rw [norm_phaseSndZeroVec, mul_one] at hle
      exact hle.trans (hlip.trans (by linarith))
    have htri : |h (0, y)| ≤ |h (0, 0)| + |h (0, y) - h (0, 0)| := by
      have := abs_add_le (h (0, 0)) (h (0, y) - h (0, 0))
      simpa using this
    have hnum : 60 * t₀ + 117 * (2 * r_y) < c_lo * (r_s / 2) := by
      rw [ht₀, hr_s, hr_y, hclo_eq, fpDelta2_eq]; norm_num
    linarith
  -- Apply `exists_smooth_implicit_root` to obtain `θ` on `ball 0 r_y`.
  obtain ⟨θ, hθ_cd, hθ_lt, hθ_zero⟩ := exists_smooth_implicit_root hh_cd hclo hrs hry hhs_lo hh0_bd
  have hθ_bd_k : ∀ K k, k ≤ K → ∀ y ∈ ball (0 : Y) r_y, ‖iteratedFDeriv ℝ k θ y‖ ≤ D_θ K :=
    fun K ↦ hDθ K h θ hh_cd hθ_cd (fun y hy ↦ by linarith [hθ_lt y hy]) hθ_zero hhs_lo hh_bd
  -- Extend `θ` smoothly to `θ_ext : Y → ℝ` via `χ_θ`.
  have hχθ_out : χ_θ.rOut < r_y := by change 3 * r_y / 4 < r_y; linarith
  obtain ⟨hθext_cd, hθext_eq, hθext_zero, hθext_deriv⟩ :=
    contDiff_bump_mul_ite χ_θ hχθ_out hθ_cd
  let θ_ext : Y → ℝ := Set.indicator (ball (0 : Y) r_y) (fun y ↦ χ_θ y * θ y)
  have hθext_bd : ∀ k y, ‖iteratedFDeriv ℝ k θ_ext y‖ ≤ C_θext k := fun k y ↦
    hθext_deriv k Bχθ D_θ (fun i _ ↦ hBχθ0 i) (fun i _ ↦ by linarith [hDθ1 i])
      (fun i _ z ↦ hBχθ i z) (fun i _ z hz ↦ hθ_bd_k i i le_rfl z hz) y
  have hθext_abs : ∀ y, |θ_ext y| ≤ r_s / 2 := fun y ↦ by
    dsimp only [θ_ext]
    by_cases hy : y ∈ ball (0 : Y) r_y
    · rw [Set.indicator_of_mem hy, abs_mul, abs_of_nonneg (χ_θ.nonneg' y)]
      calc χ_θ y * |θ y| ≤ 1 * (r_s / 2) :=
            mul_le_mul (χ_θ.le_one) (hθ_lt y hy).le (abs_nonneg _) zero_le_one
        _ = r_s / 2 := one_mul _
    · rw [Set.indicator_of_notMem hy, abs_zero]; positivity
  -- Define `φ_re`, `r_cut`, and Hadamard integral `e_ext` / `e_cut`.
  let projY : Z →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ ℝ Y).comp (splitSndZero m).toContinuousLinearMap
  have hprojY_le : ‖projY‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    have h1 : ‖projY w‖ ≤ ‖splitSndZero m w‖ := by
      change ‖(splitSndZero m w).2‖ ≤ ‖splitSndZero m w‖
      exact le_max_right _ _
    exact (h1.trans (norm_splitSndZero_le m w)).trans_eq (one_mul _).symm
  let φ_re : Z → ℝ := fun w ↦ χ_z w * θ_ext (projY w)
  have hφ_cd : ContDiff ℝ ∞ φ_re := χ_z.contDiff.mul (hθext_cd.comp projY.contDiff)
  have hφ_supp : ∀ w, 6 * fpCovRadius ≤ ‖w‖ → φ_re w = 0 := fun w hw ↦ by
    dsimp only [φ_re]
    rw [χ_z.zero_of_le_dist (by change 6 * fpCovRadius ≤ dist w 0; rwa [dist_zero_right]), zero_mul]
  have hφ_bd : ∀ k w, ‖iteratedFDeriv ℝ k φ_re w‖ ≤ C_φ k := fun k w ↦ by
    have hsmul := norm_iteratedFDeriv_smul_le (f := χ_z) (g := fun z ↦ θ_ext (projY z)) (N := ∞)
      χ_z.contDiff (hθext_cd.comp projY.contDiff) w (by simp) (n := k)
    refine hsmul.trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hcomp := projY.iteratedFDeriv_comp_right hθext_cd w
      (WithTop.coe_le_coe.2 le_top : ((k - i : ℕ) : WithTop ℕ∞) ≤ ∞)
    have hnorm := (iteratedFDeriv ℝ (k - i) θ_ext (projY w)).norm_compContinuousLinearMap_le
      (fun _ ↦ projY)
    have h2 : ‖iteratedFDeriv ℝ (k - i) (fun z ↦ θ_ext (projY z)) w‖ ≤ C_θext (k - i) := by
      change ‖iteratedFDeriv ℝ (k - i) (θ_ext ∘ projY) w‖ ≤ _
      rw [hcomp]
      refine hnorm.trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_le_mul (hθext_bd (k - i) (projY w))
        (pow_le_pow_left₀ (norm_nonneg _) hprojY_le (k - i)) (by positivity)
        (hCθext0 (k - i))).trans_eq (by simp)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hBχz i w) (Nat.cast_nonneg _)) h2
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hBχz0 i))
  -- Remainder `r_cut y = χ_y y * g_split (θ_ext y, y)`.
  let p_ext : Y → ℝ × Y := fun y ↦ (θ_ext y, y)
  have hpext_cd : ContDiff ℝ ∞ p_ext := hθext_cd.prodMk contDiff_id
  let r_ext : Y → ℝ := g_split ∘ p_ext
  have hrext_cd : ContDiff ℝ ∞ r_ext := hgs_cd.comp hpext_cd
  let r_cut : Y → ℝ := fun y ↦ χ_y y * r_ext y
  have hr_cd : ContDiff ℝ ∞ r_cut := χ_y.contDiff.mul hrext_cd
  have hr_nn : ∀ y, 0 ≤ r_cut y := fun y ↦ mul_nonneg (χ_y.nonneg' y) (hnn _)
  have hr_supp : ∀ y, 6 * fpCovRadius ≤ ‖y‖ → r_cut y = 0 := fun y hy ↦ by
    dsimp only [r_cut]
    rw [χ_y.zero_of_le_dist (by change 6 * fpCovRadius ≤ dist y 0; rwa [dist_zero_right]), zero_mul]
  have hr_bd : ∀ k y, ‖iteratedFDeriv ℝ k r_cut y‖ ≤ C_r k := fun k y ↦ by
    by_cases hy : 6 * fpCovRadius < ‖y‖
    · have hopen : IsOpen {z : Y | 6 * fpCovRadius < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : r_cut =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact hr_supp z hz.le
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; exact hCr0 0
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
        exact hCr0 _
    · push Not at hy
      have hy_ry : y ∈ closedBall (0 : Y) r_y := by
        rw [mem_closedBall, dist_zero_right]
        have h6 : 6 * fpCovRadius ≤ r_y := by rw [hr_y, fpCovRadius_eq]; norm_num
        linarith
      have hpe_mem : p_ext y ∈ closedBall (0 : ℝ) r_s ×ˢ closedBall (0 : Y) r_y := by
        refine ⟨?_, hy_ry⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        dsimp only [p_ext]; linarith [hθext_abs y]
      have hrext_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j r_ext y‖ ≤ C_rext j := fun j _ ↦ by
        rw [← iteratedFDerivWithin_univ]
        refine norm_iteratedFDerivWithin_comp_le (s := Set.univ) (t := Set.univ) (N := ∞)
          (C := M_gs j) (D := D_θmax j) hgs_cd.contDiffOn hpext_cd.contDiffOn
          (WithTop.coe_le_coe.2 le_top) uniqueDiffOn_univ uniqueDiffOn_univ
          (Set.mapsTo_univ _ _) (Set.mem_univ y) ?_ ?_
        · intro i hi
          rw [iteratedFDerivWithin_univ]
          exact (hgs_bd i (p_ext y) hpe_mem).trans
            (Finset.single_le_sum (fun l _ ↦ mul_nonneg (by positivity) (hBg l))
              (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
        · intro i hi1 hij
          rw [iteratedFDerivWithin_univ]
          have h1 := norm_iteratedFDeriv_prodMk_le (n := i) (x := y)
            (hθext_cd.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            (contDiffAt_id (n := i))
          have h2 : ‖iteratedFDeriv ℝ i θ_ext y‖ ≤ D_θmax j := by
            have hle := Finset.single_le_sum (f := C_θext) (fun l _ ↦ hCθext0 l)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hij))
            exact (hθext_bd i y).trans (hle.trans (le_add_of_nonneg_left zero_le_one))
          have h3 : ‖iteratedFDeriv ℝ i (fun z : Y ↦ z) y‖ ≤ D_θmax j :=
            (norm_iteratedFDeriv_id_le hi1 y).trans (hDθmax1 j)
          have hpow : D_θmax j ≤ (D_θmax j) ^ i := by
            simpa using pow_le_pow_right₀ (hDθmax1 j) hi1
          exact h1.trans ((max_le h2 h3).trans hpow)
      have hsmul := norm_iteratedFDeriv_smul_le (f := χ_y) (g := r_ext) (N := ∞)
        χ_y.contDiff hrext_cd y (by simp) (n := k)
      refine hsmul.trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi_le : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hBχy i y) (Nat.cast_nonneg _))
        (hrext_bd (k - i) (by omega)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hBχy0 i))
  obtain ⟨e_cut, hecut_cd, hecut_nn, hecut_zero, hecut_bd, hecut_eq⟩ :=
    exists_hadamard_ellip_cutoff (m := m) hclo_eq hr_s hr_y hry
      (fun k ↦ mul_nonneg (by positivity) (hBg k)) hCθext0 hBχz0
      hhs_cd hθext_cd hhs_bd hhs_lo hθext_bd hθext_abs χ_z rfl rfl hBχz
  refine ⟨φ_re, r_cut, e_cut, hφ_cd, hr_cd, hecut_cd, hr_nn, hecut_nn, hφ_supp, hr_supp,
    hecut_zero, hφ_bd, hr_bd, hecut_bd, fun w hw ↦ ?_⟩
  have hw_cl : w ∈ closedBall (0 : Z) χ_z.rIn := by
    change w ∈ closedBall (0 : Z) (4 * fpCovRadius); rwa [mem_closedBall, dist_zero_right]
  have hpy_le : ‖projY w‖ ≤ 4 * fpCovRadius :=
    ((projY.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hprojY_le (norm_nonneg w)).trans_eq
      (one_mul _))).trans hw
  have hy_cl : projY w ∈ closedBall (0 : Y) χ_y.rIn := by
    rw [mem_closedBall, dist_zero_right]; exact hpy_le
  have hy_θ : projY w ∈ closedBall (0 : Y) χ_θ.rIn := by
    rw [mem_closedBall, dist_zero_right]
    exact hpy_le.trans (by change 4 * fpCovRadius ≤ r_y / 2; rw [hr_y, fpCovRadius_eq]; norm_num)
  have hy_ball : projY w ∈ ball (0 : Y) r_y := by
    rw [mem_ball, dist_zero_right]
    exact ((mem_closedBall_zero_iff.1 hy_θ).trans_lt (half_lt_self hry))
  have hθ_match : θ_ext (projY w) = θ (projY w) := hθext_eq (projY w) hy_θ
  have hφ_match : φ_re w = θ (projY w) := by
    dsimp only [φ_re]; rw [χ_z.one_of_mem_closedBall hw_cl, one_mul, hθ_match]
  have hr_match : r_cut (projY w) = g_split (θ (projY w), projY w) := by
    dsimp only [r_cut, r_ext, p_ext, Function.comp_apply]
    rw [χ_y.one_of_mem_closedBall hy_cl, one_mul, hθ_match]
  have hS1 : (splitSndZero m w).1 = phaseSnd w 0 := congrArg Prod.fst (splitSndZero_apply m w)
  have hpy : projY w = (phaseFst w 0, phaseTail w) := congrArg Prod.snd (splitSndZero_apply m w)
  have hgw : g w = g_split (phaseSnd w 0, projY w) := by
    rw [show (phaseSnd w 0, projY w) = splitSndZero m w from Prod.ext hS1.symm rfl]
    exact congrArg g ((splitSndZero m).symm_apply_apply w).symm
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s, projY w)) ((1 : ℝ), (0 : Y)) t := fun t ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert (hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t (projY w)).hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro s; apply Prod.ext <;> simp
  have hgd : ∀ t, HasDerivAt (fun s ↦ g_split (s, projY w)) (h (t, projY w)) t := fun t ↦ by
    have h1 := ((hgs_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hpath t)
    exact h1
  have hhd : ∀ t, HasDerivAt (fun s ↦ h (s, projY w)) (hs_fn (t, projY w)) t := fun t ↦ by
    have h1 := ((hh_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hpath t)
    exact h1
  have hhad := hadamard_quad_eq hgd hhd
    (hhs_cd.continuous.comp (continuous_id.prodMk continuous_const))
    (hθ_zero (projY w) hy_ball) (phaseSnd w 0)
  have he_match : fpEllipConst + e_cut w = ∫ t in Set.Icc (0 : ℝ) 1,
      (1 - t) * hs_fn ((1 - t) * θ (projY w) + t * phaseSnd w 0, projY w) := by
    rw [hecut_eq w hw]; refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [← hpy]; change (1 - t) * hs_fn ((1 - t) * θ_ext (projY w) + _, _) = _; rw [hθ_match]
  rw [← hpy, hgw, hr_match, hφ_match, he_match]; linarith [hhad]

end UnitScale

/-! ### Section 3: Rescaled Case 2 Factorization -/

section CaseTwoRescaled

/-- **Rescaled Case 2 factorization**: given uniform `S(R⁴, R⁻²)` bounds `M` on `a`, at any
Case 2 point `z₀` (`a z₀ < fpDelta0 * M_sc * ρ₀⁴`, `‖D² a z₀‖ ≥ fpDelta2 * M_sc * ρ₀²`) with
`ρ₀ = fpScale a M_sc z₀`, produces bounded symplectic alignment `(L, U, U_inv)` and global
factors `(R_slice, φ_Θ, E)` with exact factorization on `‖z‖ ≤ 4 * fpCovRadius * ρ₀` and uniform
bounds depending only on `(m, M)`. -/
theorem exists_case2_factorization (m : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∃ (M_slice B_Θ M_E : ℕ → ℝ),
      (∀ k, 0 ≤ M_slice k) ∧ (∀ k, 0 ≤ B_Θ k) ∧ (∀ k, 0 ≤ M_E k) ∧
      ∀ (R : ℝ), 1 ≤ R →
      ∀ (a : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
        ContDiff ℝ ∞ a → (∀ z, 0 ≤ a z) →
        (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ))) →
        ∀ z₀ : CoordinateSpace ((m + 1) + (m + 1)),
          let M_sc := fpScaleBound M
          let ρ₀ := fpScale a M_sc z₀
          a z₀ < fpDelta0 * M_sc * ρ₀ ^ 4 →
          fpDelta2 * M_sc * ρ₀ ^ 2 ≤ ‖iteratedFDeriv ℝ 2 a z₀‖ →
          ∃ (L : CoordinateSpace ((m + 1) + (m + 1)) ≃L[ℝ]
              CoordinateSpace ((m + 1) + (m + 1)))
            (U U_inv : 𝓢(CoordinateSpace (m + 1), ℂ) → 𝓢(CoordinateSpace (m + 1), ℂ))
            (R_slice : ℝ → CoordinateSpace (m + m) → ℝ)
            (φ_Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ))
            (E : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
            (∀ z, ‖L z‖ ≤ 3 * ‖z‖) ∧ (∀ z, ‖L.symm z‖ ≤ 3 * ‖z‖) ∧
            (∀ u, U (U_inv u) = u) ∧ (∀ u, U_inv (U u) = u) ∧
            (∀ (f : CoordinateSpace ((m + 1) + (m + 1)) → ℂ)
              (u w : 𝓢(CoordinateSpace (m + 1), ℂ)),
              quadTau (1 / 2) f (U u) (U w) = quadTau (1 / 2) (fun z ↦ f (z₀ + L z)) u w) ∧
            (∀ u : 𝓢(CoordinateSpace (m + 1), ℂ),
              ‖(U u).toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ =
                ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖) ∧
            ContDiff ℝ ∞ (Function.uncurry R_slice) ∧
            (∀ x₀ z', 0 ≤ R_slice x₀ z') ∧
            (∀ x₀ z', 6 * fpCovRadius * ρ₀ ≤ ‖(x₀, z')‖ → R_slice x₀ z' = 0) ∧
            (∀ x₀ k z', ‖iteratedFDeriv ℝ k (R_slice x₀) z'‖ ≤
              M_slice k * ρ₀ ^ (4 - (k : ℤ))) ∧
            (∀ k z, ‖iteratedFDeriv ℝ k (fun w ↦ R_slice (phaseFst w 0) (phaseTail w)) z‖ ≤
              M_slice k * ρ₀ ^ (4 - (k : ℤ))) ∧
            (∀ w, (φ_Θ w).im = 0) ∧
            (∀ w, 6 * fpCovRadius < ‖w‖ → φ_Θ w = 0) ∧
            (∀ k w, ‖iteratedFDeriv ℝ k φ_Θ w‖ ≤ B_Θ k) ∧
            ContDiff ℝ ∞ E ∧
            (∀ z, fpEllipConst * M_sc * ρ₀ ^ 2 ≤ E z) ∧
            (∀ z, 6 * fpCovRadius * ρ₀ ≤ ‖z‖ → E z = fpEllipConst * M_sc * ρ₀ ^ 2) ∧
            (∀ k z, ‖iteratedFDeriv ℝ k E z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ))) ∧
            (∀ z, ‖z‖ ≤ 4 * fpCovRadius * ρ₀ →
              let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
                (ρ₀ : ℂ) • schwartzRescaleBump 0 (fpScale_pos a M_sc z₀) φ_Θ
              a (z₀ + L z) = R_slice (phaseFst z 0) (phaseTail z) +
                (phaseSnd z 0 - (Θ z).re) ^ 2 * E z) := by
  let M_sc := fpScaleBound M
  have hMsc1 : 1 ≤ M_sc := one_le_fpScaleBound M
  have hMsc_pos : 0 < M_sc := fpScaleBound_pos M
  let B_g : ℕ → ℝ := fun k ↦ max 121 (M k * (3 : ℝ) ^ k)
  have hBg0 : ∀ k, 0 ≤ B_g k := fun k ↦ le_max_of_le_left (by norm_num)
  obtain ⟨C_φ, C_r, C_e, hCφ0, hCr0, hCe0, hunit⟩ := exists_unitScale_factorization m B_g hBg0
  let M_slice : ℕ → ℝ := fun k ↦ M_sc * C_r k
  let B_Θ : ℕ → ℝ := C_φ
  let M_E : ℕ → ℝ := fun k ↦ if k = 0 then M_sc * (fpEllipConst + C_e 0) else M_sc * C_e k
  have hMs0 : ∀ k, 0 ≤ M_slice k := fun k ↦ mul_nonneg hMsc_pos.le (hCr0 k)
  have hME0 : ∀ k, 0 ≤ M_E k := fun k ↦ by
    dsimp only [M_E]; split_ifs
    · exact mul_nonneg hMsc_pos.le (add_nonneg fpEllipConst_pos.le (hCe0 0))
    · exact mul_nonneg hMsc_pos.le (hCe0 k)
  refine ⟨M_slice, B_Θ, M_E, hMs0, hCφ0, hME0, fun R hR a ha hnn haM z₀ hval hD2 ↦ ?_⟩
  set ρ₀ := fpScale a M_sc z₀
  have hρ1 : 1 ≤ ρ₀ := one_le_fpScale a M_sc z₀
  have hρ_pos : 0 < ρ₀ := fpScale_pos a M_sc z₀
  have hR_pos : 0 < R := by linarith
  have hD4_a : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc := fun z ↦ by
    have h4 := haM 4 z
    simp only [Nat.cast_ofNat, sub_self, zpow_zero, mul_one] at h4
    exact h4.trans (le_fpScaleBound_of_le_four M le_rfl)
  have hρ_le_R : ρ₀ ≤ R := by
    refine fpScale_le_of_bounds hMsc_pos hR hnn z₀ fun j hj ↦ ?_
    have hjM := haM j z₀
    have hpow : R ^ (4 - (j : ℤ)) = R ^ (4 - j) := by
      have hsub : (4 : ℤ) - (j : ℤ) = ((4 - j : ℕ) : ℤ) := by omega
      rw [hsub, zpow_natCast]
    rw [hpow] at hjM
    exact hjM.trans (mul_le_mul_of_nonneg_right
      (le_fpScaleBound_of_le_four M (by omega)) (by positivity))
  -- Pick positive Hessian direction `v` and bounded symplectic alignment `(L, U, U_inv)`.
  obtain ⟨v, hv, hD2v⟩ := exists_unit_hessian_pos_of_small_val
    (ha.of_le (by simp)) hnn hMsc_pos hD4_a hval hD2
  obtain ⟨L, U, U_inv, lam, hlam1, hlam2, hLe, hLn, hLsn, hri, hli, hquad, hnormU⟩ :=
    exists_symplectic_alignment z₀ v hv
  -- Rescale `a` to unit scale: `g w = (M_sc * ρ₀⁴)⁻¹ * a (z₀ + ρ₀ • L w)`.
  let A_lin : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ]
      CoordinateSpace ((m + 1) + (m + 1)) := ρ₀ • L.toContinuousLinearMap
  have hAlin_le : ‖A_lin‖ ≤ 3 * ρ₀ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      simp only [A_lin, smul_apply, ContinuousLinearEquiv.coe_coe,
        norm_smul, Real.norm_of_nonneg hρ_pos.le]
      calc ρ₀ * ‖L w‖ ≤ ρ₀ * (3 * ‖w‖) := mul_le_mul_of_nonneg_left (hLn w) hρ_pos.le
        _ = 3 * ρ₀ * ‖w‖ := by ring
  let g : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
    fun w ↦ (M_sc * ρ₀ ^ 4)⁻¹ * a (z₀ + A_lin w)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.mul (ha.comp (contDiff_const.add A_lin.contDiff))
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ mul_nonneg (by positivity) (hnn _)
  have hg_0 : g 0 < fpDelta0 := by
    dsimp only [g]; rw [map_zero, add_zero]
    have hpos : 0 < M_sc * ρ₀ ^ 4 := by positivity
    rw [inv_mul_lt_iff₀ hpos]; linarith
  have hshift_a_cd : ContDiff ℝ ∞ (fun y ↦ a (z₀ + y)) :=
    ha.comp (contDiff_const.add contDiff_id)
  have hg_deriv_eq : ∀ k w, iteratedFDeriv ℝ k g w =
      (M_sc * ρ₀ ^ 4)⁻¹ •
        ((iteratedFDeriv ℝ k a (z₀ + A_lin w)).compContinuousLinearMap (fun _ ↦ A_lin)) := by
    intro k w
    have hcd1 : ContDiff ℝ ∞ (fun z ↦ a (z₀ + A_lin z)) :=
      ha.comp (contDiff_const.add A_lin.contDiff)
    have hg_eq : g = fun z ↦ (M_sc * ρ₀ ^ 4)⁻¹ • a (z₀ + A_lin z) := rfl
    have h1 : iteratedFDeriv ℝ k g w =
        (M_sc * ρ₀ ^ 4)⁻¹ • iteratedFDeriv ℝ k (fun z ↦ a (z₀ + A_lin z)) w := by
      rw [hg_eq]
      exact iteratedFDeriv_const_smul_apply' (hcd1.of_le (by simp)).contDiffAt
    rw [h1]
    congr 1
    have hshift : (fun z ↦ a (z₀ + A_lin z)) = (fun y ↦ a (z₀ + y)) ∘ A_lin := rfl
    rw [hshift, A_lin.iteratedFDeriv_comp_right hshift_a_cd w (by simp),
      iteratedFDeriv_comp_add_left]
  have hg_deriv_le : ∀ k w, ‖iteratedFDeriv ℝ k g w‖ ≤
      (M_sc * ρ₀ ^ 4)⁻¹ * (3 * ρ₀) ^ k * ‖iteratedFDeriv ℝ k a (z₀ + A_lin w)‖ := fun k w ↦ by
    rw [hg_deriv_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 := (iteratedFDeriv ℝ k a (z₀ + A_lin w)).norm_compContinuousLinearMap_le (fun _ ↦ A_lin)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
    calc (M_sc * ρ₀ ^ 4)⁻¹ *
          ‖(iteratedFDeriv ℝ k a (z₀ + A_lin w)).compContinuousLinearMap (fun _ ↦ A_lin)‖
        ≤ (M_sc * ρ₀ ^ 4)⁻¹ * (‖iteratedFDeriv ℝ k a (z₀ + A_lin w)‖ * ‖A_lin‖ ^ k) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (M_sc * ρ₀ ^ 4)⁻¹ * (‖iteratedFDeriv ℝ k a (z₀ + A_lin w)‖ * (3 * ρ₀) ^ k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hAlin_le k) (norm_nonneg _))
            (by positivity)
      _ = (M_sc * ρ₀ ^ 4)⁻¹ * (3 * ρ₀) ^ k * ‖iteratedFDeriv ℝ k a (z₀ + A_lin w)‖ := by ring
  have hg_at0 : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g 0‖ ≤ (3 : ℝ) ^ j := fun j hj ↦ by
    have h1 := hg_deriv_le j 0
    rw [map_zero, add_zero] at h1
    have h2 := norm_iteratedFDeriv_le_fpScale hMsc_pos hnn hj z₀
    have hpow : ρ₀ ^ j * ρ₀ ^ (4 - j) = ρ₀ ^ 4 := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc ‖iteratedFDeriv ℝ j g 0‖
        ≤ (M_sc * ρ₀ ^ 4)⁻¹ * (3 * ρ₀) ^ j * (M_sc * ρ₀ ^ (4 - j)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (3 : ℝ) ^ j * ((M_sc * ρ₀ ^ 4)⁻¹ * (M_sc * (ρ₀ ^ j * ρ₀ ^ (4 - j)))) := by
          rw [mul_pow]; ring
      _ = (3 : ℝ) ^ j := by rw [hpow, inv_mul_cancel₀ (by positivity), mul_one]
  have hg_D4 : ∀ w, ‖iteratedFDeriv ℝ 4 g w‖ ≤ 81 := fun w ↦ by
    have h1 := hg_deriv_le 4 w
    have h2 := hD4_a (z₀ + A_lin w)
    calc ‖iteratedFDeriv ℝ 4 g w‖
        ≤ (M_sc * ρ₀ ^ 4)⁻¹ * (3 * ρ₀) ^ 4 * M_sc :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 81 * ((M_sc * ρ₀ ^ 4)⁻¹ * (M_sc * ρ₀ ^ 4)) := by ring
      _ = 81 := by rw [inv_mul_cancel₀ (by positivity), mul_one]
  have hmvt : ∀ (k : ℕ) (C : ℝ), (∀ z ∈ closedBall 0 1, ‖iteratedFDeriv ℝ (k + 1) g z‖ ≤ C) →
      ∀ w ∈ closedBall 0 1, ‖iteratedFDeriv ℝ k g w‖ ≤ ‖iteratedFDeriv ℝ k g 0‖ + C := by
    intro k C hC w hw
    have hconv := convex_closedBall (0 : CoordinateSpace ((m + 1) + (m + 1))) 1
    have hsub := hconv.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ k g)
      (s := closedBall 0 1) (C := C)
      (fun z _ ↦ hg_cd.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k) z)
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hC z hz)
      (mem_closedBall_self zero_le_one) hw
    have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
    have htri := norm_le_insert' (iteratedFDeriv ℝ k g w) (iteratedFDeriv ℝ k g 0)
    simp only [sub_zero] at hsub
    nlinarith
  have hg_D3 : ∀ w ∈ closedBall 0 1, ‖iteratedFDeriv ℝ 3 g w‖ ≤ 108 := fun w hw ↦ by
    have h0 := hg_at0 3 le_rfl; norm_num at h0
    linarith [hmvt 3 81 (fun z _ ↦ hg_D4 z) w hw]
  have hg_D2 : ∀ w ∈ closedBall 0 1, ‖iteratedFDeriv ℝ 2 g w‖ ≤ 117 := fun w hw ↦ by
    have h0 := hg_at0 2 (by omega); norm_num at h0
    linarith [hmvt 2 108 hg_D3 w hw]
  have hg_D1 : ∀ w ∈ closedBall 0 1, ‖iteratedFDeriv ℝ 1 g w‖ ≤ 120 := fun w hw ↦ by
    have h0 := hg_at0 1 (by omega); rw [pow_one] at h0
    linarith [hmvt 1 117 hg_D2 w hw]
  have hg_D0 : ∀ w ∈ closedBall 0 1, ‖iteratedFDeriv ℝ 0 g w‖ ≤ 121 := fun w hw ↦ by
    have h0 := hg_at0 0 (by omega); rw [pow_zero] at h0
    linarith [hmvt 0 120 hg_D1 w hw]
  have hg_all : ∀ k, ∀ w ∈ closedBall 0 1, ‖iteratedFDeriv ℝ k g w‖ ≤ B_g k := fun k w hw ↦ by
    by_cases hk : k ≤ 3
    · interval_cases k
      · exact (hg_D0 w hw).trans (le_max_left _ _)
      · exact (hg_D1 w hw).trans (by dsimp only [B_g]; linarith [le_max_left 121 (M 1 * 3 ^ 1)])
      · exact (hg_D2 w hw).trans (by dsimp only [B_g]; linarith [le_max_left 121 (M 2 * 3 ^ 2)])
      · exact (hg_D3 w hw).trans (by dsimp only [B_g]; linarith [le_max_left 121 (M 3 * 3 ^ 3)])
    · push Not at hk
      have h1 := hg_deriv_le k w
      have h2 := haM k (z₀ + A_lin w)
      have hpow : ρ₀ ^ k * R ^ (4 - (k : ℤ)) = ρ₀ ^ 4 * (ρ₀ / R) ^ (k - 4) := by
        have hsub : (4 : ℤ) - (k : ℤ) = -((k - 4 : ℕ) : ℤ) := by omega
        have hk4 : ρ₀ ^ k = ρ₀ ^ 4 * ρ₀ ^ (k - 4) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hsub, zpow_neg, zpow_natCast, div_pow, hk4]
        field_simp [hR_pos.ne']
      have hratio : (ρ₀ / R) ^ (k - 4) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hR_pos).2 hρ_le_R)
      have hMk0 : 0 ≤ M k * (3 : ℝ) ^ k := mul_nonneg (hM k) (by positivity)
      calc ‖iteratedFDeriv ℝ k g w‖
          ≤ (M_sc * ρ₀ ^ 4)⁻¹ * (3 * ρ₀) ^ k * (M k * R ^ (4 - (k : ℤ))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (M k * (3 : ℝ) ^ k) * M_sc⁻¹ * (ρ₀ ^ 4)⁻¹ * (ρ₀ ^ k * R ^ (4 - (k : ℤ))) := by
            rw [mul_inv, mul_pow]; ring
        _ = (M k * (3 : ℝ) ^ k) * M_sc⁻¹ * (ρ₀ / R) ^ (k - 4) := by
            rw [hpow]; field_simp [hρ_pos.ne']
        _ ≤ (M k * (3 : ℝ) ^ k) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hMsc1) hMk0)
              hratio (by positivity) (by positivity)
        _ = M k * (3 : ℝ) ^ k := by ring
        _ ≤ B_g k := le_max_right _ _
  have hg_hess : (1 / 3 : ℝ) * fpDelta2 ≤
      iteratedFDeriv ℝ 2 g 0 ![phaseSndZeroVec m, phaseSndZeroVec m] := by
    have h1 := hg_deriv_eq 2 0
    rw [map_zero, add_zero] at h1
    rw [h1, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_eq_mul]
    have hAv : (fun i : Fin 2 ↦ A_lin (![phaseSndZeroVec m, phaseSndZeroVec m] i)) =
        fun i : Fin 2 ↦ (ρ₀ * lam) • (![v, v] i) := by
      funext i; fin_cases i <;>
        simp [A_lin, hLe, smul_smul]
    rw [hAv, (iteratedFDeriv ℝ 2 a z₀).map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hlam_sq : 1 ≤ lam ^ 2 := by nlinarith
    have hval_ge : (1 / 3 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2 ≤
        lam ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v] := by
      have hnn2 : 0 ≤ iteratedFDeriv ℝ 2 a z₀ ![v, v] :=
        le_trans (by have := fpDelta2_pos; positivity) hD2v
      calc (1 / 3 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2
          ≤ 1 * iteratedFDeriv ℝ 2 a z₀ ![v, v] := by linarith
        _ ≤ lam ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v] :=
            mul_le_mul_of_nonneg_right hlam_sq hnn2
    calc (1 / 3 : ℝ) * fpDelta2
        = (M_sc * ρ₀ ^ 4)⁻¹ * (ρ₀ ^ 2 * ((1 / 3 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2)) := by
          field_simp [hMsc_pos.ne', hρ_pos.ne']
      _ ≤ (M_sc * ρ₀ ^ 4)⁻¹ * (ρ₀ ^ 2 * (lam ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v])) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hval_ge (by positivity))
            (by positivity)
      _ = (M_sc * ρ₀ ^ 4)⁻¹ * ((ρ₀ * lam) ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v]) := by ring
  -- Apply unit-scale factorization to `g`.
  obtain ⟨φ_re, r_cut, e_cut, hφ_cd, hr_cd, he_cd, hr_nn, he_nn, hφ_supp, hr_supp, he_supp,
    hφ_bd, hr_bd, he_bd, hfact⟩ := hunit g hg_cd hg_nn hg_0 hg_hess hg_D2 hg_D3 hg_all
  -- Build rescaled `R_slice`, `φ_Θ`, `E`.
  let R_slice : ℝ → CoordinateSpace (m + m) → ℝ :=
    fun x₀ z' ↦ M_sc * ρ₀ ^ 4 * r_cut (ρ₀⁻¹ * x₀, ρ₀⁻¹ • z')
  have hφ_cs : HasCompactSupport (fun w ↦ (φ_re w : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (6 * fpCovRadius))
      fun w hw ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    exact hw (by simp [hφ_supp w hlt.le])
  let φ_Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
    compactSupportToSchwartz (fun w ↦ (φ_re w : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ_cd) hφ_cs
  let E : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
    fun z ↦ M_sc * ρ₀ ^ 2 * (fpEllipConst + e_cut (ρ₀⁻¹ • z))
  -- Derivative bounds for `R_slice` (both slicewise and phase-space lifted) and `E`.
  have hR_cd : ContDiff ℝ ∞ (Function.uncurry R_slice) := by
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × CoordinateSpace (m + m) ↦ (ρ₀⁻¹ * p.1, ρ₀⁻¹ • p.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul ρ₀⁻¹)
    exact contDiff_const.mul (hr_cd.comp hsm)
  have hR_slice_bd : ∀ x₀ k z', ‖iteratedFDeriv ℝ k (R_slice x₀) z'‖ ≤
      M_slice k * ρ₀ ^ (4 - (k : ℤ)) := fun x₀ k z' ↦ by
    let T : CoordinateSpace (m + m) →L[ℝ] ℝ × CoordinateSpace (m + m) :=
      ρ₀⁻¹ • ContinuousLinearMap.inr ℝ ℝ (CoordinateSpace (m + m))
    have hT_le : ‖T‖ ≤ ρ₀⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simp only [T, smul_apply, ContinuousLinearMap.inr_apply,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg v)]
      exact le_rfl
    have heq : R_slice x₀ = fun w ↦ (M_sc * ρ₀ ^ 4) • r_cut ((ρ₀⁻¹ * x₀, 0) + T w) := by
      funext w
      simp [R_slice, T, smul_eq_mul]
    have hcd_T : ContDiff ℝ ∞ (fun w ↦ r_cut ((ρ₀⁻¹ * x₀, 0) + T w)) :=
      hr_cd.comp (contDiff_const.add T.contDiff)
    have hshift_r : ContDiff ℝ ∞ (fun y ↦ r_cut ((ρ₀⁻¹ * x₀, 0) + y)) :=
      hr_cd.comp (contDiff_const.add contDiff_id)
    rw [heq, iteratedFDeriv_const_smul_apply' (hcd_T.of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hshift : (fun w ↦ r_cut ((ρ₀⁻¹ * x₀, 0) + T w)) =
        (fun y ↦ r_cut ((ρ₀⁻¹ * x₀, 0) + y)) ∘ T := rfl
    rw [hshift, T.iteratedFDeriv_comp_right hshift_r z' (by simp),
      iteratedFDeriv_comp_add_left]
    have hn := (iteratedFDeriv ℝ k r_cut ((ρ₀⁻¹ * x₀, 0) + T z')).norm_compContinuousLinearMap_le
      (fun _ ↦ T)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hpow : ρ₀ ^ 4 * (ρ₀⁻¹) ^ k = ρ₀ ^ (4 - (k : ℤ)) := by
      rw [zpow_sub₀ hρ_pos.ne', zpow_ofNat, zpow_natCast, div_eq_mul_inv, inv_pow]
    calc M_sc * ρ₀ ^ 4 *
          ‖(iteratedFDeriv ℝ k r_cut ((ρ₀⁻¹ * x₀, 0) + T z')).compContinuousLinearMap (fun _ ↦ T)‖
        ≤ M_sc * ρ₀ ^ 4 * (C_r k * (ρ₀⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul (hr_bd k _)
            (pow_le_pow_left₀ (norm_nonneg _) hT_le k) (by positivity) (hCr0 k))) (by positivity)
      _ = M_slice k * (ρ₀ ^ 4 * (ρ₀⁻¹) ^ k) := by dsimp only [M_slice]; ring
      _ = M_slice k * ρ₀ ^ (4 - (k : ℤ)) := by rw [hpow]
  have hR_lift_bd : ∀ k z,
      ‖iteratedFDeriv ℝ k (fun w ↦ R_slice (phaseFst w 0) (phaseTail w)) z‖ ≤
        M_slice k * ρ₀ ^ (4 - (k : ℤ)) := fun k z ↦ by
    let P : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ] ℝ × CoordinateSpace (m + m) :=
      ρ₀⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ (ℝ × CoordinateSpace (m + m))).comp
        (splitSndZero m).toContinuousLinearMap)
    have hP_le : ‖P‖ ≤ ρ₀⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      simp only [P, smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le)]
      have h1 : ‖(splitSndZero m w).2‖ ≤ ‖w‖ :=
        (le_max_right _ _).trans (norm_splitSndZero_le m w)
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hρ_pos.le)
    have heq : (fun w ↦ R_slice (phaseFst w 0) (phaseTail w)) =
        fun w ↦ (M_sc * ρ₀ ^ 4) • (r_cut ∘ P) w := by
      funext w
      simp [R_slice, P, smul_eq_mul]
    rw [heq, iteratedFDeriv_const_smul_apply' ((hr_cd.comp P.contDiff).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by positivity), P.iteratedFDeriv_comp_right hr_cd z (by simp)]
    have hn := (iteratedFDeriv ℝ k r_cut (P z)).norm_compContinuousLinearMap_le (fun _ ↦ P)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hpow : ρ₀ ^ 4 * (ρ₀⁻¹) ^ k = ρ₀ ^ (4 - (k : ℤ)) := by
      rw [zpow_sub₀ hρ_pos.ne', zpow_ofNat, zpow_natCast, div_eq_mul_inv, inv_pow]
    calc M_sc * ρ₀ ^ 4 * ‖(iteratedFDeriv ℝ k r_cut (P z)).compContinuousLinearMap (fun _ ↦ P)‖
        ≤ M_sc * ρ₀ ^ 4 * (C_r k * (ρ₀⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul (hr_bd k _)
            (pow_le_pow_left₀ (norm_nonneg _) hP_le k) (by positivity) (hCr0 k))) (by positivity)
      _ = M_slice k * (ρ₀ ^ 4 * (ρ₀⁻¹) ^ k) := by dsimp only [M_slice]; ring
      _ = M_slice k * ρ₀ ^ (4 - (k : ℤ)) := by rw [hpow]
  have hE_bd : ∀ k z, ‖iteratedFDeriv ℝ k E z‖ ≤ M_E k * ρ₀ ^ (2 - (k : ℤ)) := fun k z ↦ by
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      simp only [Nat.cast_zero, sub_zero, zpow_two, ← sq, M_E, ↓reduceIte, E]
      have h0 := he_bd 0 (ρ₀⁻¹ • z)
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (he_nn _)] at h0
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (add_nonneg fpEllipConst_pos.le (he_nn _)))]
      calc M_sc * ρ₀ ^ 2 * (fpEllipConst + e_cut (ρ₀⁻¹ • z))
          ≤ M_sc * ρ₀ ^ 2 * (fpEllipConst + C_e 0) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl h0) (by positivity)
        _ = M_sc * (fpEllipConst + C_e 0) * ρ₀ ^ 2 := by ring
    | succ k =>
      let S_sc : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ]
          CoordinateSpace ((m + 1) + (m + 1)) :=
        ρ₀⁻¹ • ContinuousLinearMap.id ℝ _
      have hSsc_le : ‖S_sc‖ ≤ ρ₀⁻¹ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
          simp [S_sc, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le)]
      have heq : E = (fun _ ↦ M_sc * ρ₀ ^ 2 * fpEllipConst) +
          (fun w ↦ (M_sc * ρ₀ ^ 2) • (e_cut ∘ S_sc) w) := by
        funext w; simp [E, S_sc, smul_eq_mul]; ring
      have hcd_eS : ContDiff ℝ ∞ (e_cut ∘ S_sc) := he_cd.comp S_sc.contDiff
      rw [heq, iteratedFDeriv_add_apply contDiffAt_const
        ((hcd_eS.const_smul (M_sc * ρ₀ ^ 2)).of_le (by simp)).contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, zero_add,
        iteratedFDeriv_const_smul_apply' (hcd_eS.of_le (by simp)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (by positivity),
        S_sc.iteratedFDeriv_comp_right he_cd z (by simp)]
      have hn := (iteratedFDeriv ℝ (k + 1) e_cut (S_sc z)).norm_compContinuousLinearMap_le
        (fun _ ↦ S_sc)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
      have hpow : ρ₀ ^ 2 * (ρ₀⁻¹) ^ (k + 1) = ρ₀ ^ (2 - ((k + 1 : ℕ) : ℤ)) := by
        rw [zpow_sub₀ hρ_pos.ne', zpow_ofNat, zpow_natCast, div_eq_mul_inv, inv_pow]
      dsimp only [M_E]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      calc M_sc * ρ₀ ^ 2 *
            ‖(iteratedFDeriv ℝ (k + 1) e_cut (S_sc z)).compContinuousLinearMap (fun _ ↦ S_sc)‖
          ≤ M_sc * ρ₀ ^ 2 * (C_e (k + 1) * (ρ₀⁻¹) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul (he_bd (k + 1) _)
              (pow_le_pow_left₀ (norm_nonneg _) hSsc_le (k + 1)) (by positivity) (hCe0 (k + 1))))
              (by positivity)
        _ = M_sc * C_e (k + 1) * (ρ₀ ^ 2 * (ρ₀⁻¹) ^ (k + 1)) := by ring
        _ = M_sc * C_e (k + 1) * ρ₀ ^ (2 - ((k + 1 : ℕ) : ℤ)) := by rw [hpow]
  have hφ_Θ_apply : ∀ w, φ_Θ w = (φ_re w : ℂ) := fun w ↦
    compactSupportToSchwartz_apply (fun w ↦ (φ_re w : ℂ))
      (Complex.ofRealCLM.contDiff.comp hφ_cd) hφ_cs w
  refine ⟨L, U, U_inv, R_slice, φ_Θ, E, hLn, hLsn, hri, hli, hquad, hnormU, hR_cd,
    fun x₀ z' ↦ mul_nonneg (by positivity) (hr_nn _),
    fun x₀ z' hge ↦ ?_, hR_slice_bd, hR_lift_bd,
    fun w ↦ by rw [hφ_Θ_apply, Complex.ofReal_im],
    fun w hgt ↦ by rw [hφ_Θ_apply, hφ_supp w hgt.le, Complex.ofReal_zero],
    fun k w ↦ ?_,
    contDiff_const.mul (contDiff_const.add (he_cd.comp (contDiff_id.const_smul ρ₀⁻¹))),
    fun z ↦ ?_, fun z hge ↦ ?_, hE_bd, fun z hz ↦ ?_⟩
  · dsimp only [R_slice]
    have hnorm : 6 * fpCovRadius ≤ ‖(ρ₀⁻¹ * x₀, ρ₀⁻¹ • z')‖ := by
      have h1 : (ρ₀⁻¹ * x₀, ρ₀⁻¹ • z') = ρ₀⁻¹ • (x₀, z') := rfl
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le),
        le_inv_mul_iff₀ hρ_pos, mul_comm]
      exact hge
    rw [hr_supp _ hnorm, mul_zero]
  · have hφ_eq : (φ_Θ : CoordinateSpace ((m + 1) + (m + 1)) → ℂ) = Complex.ofRealLI ∘ φ_re :=
      funext fun x ↦ hφ_Θ_apply x
    rw [hφ_eq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hφ_cd.contDiffAt (by simp)]
    exact hφ_bd k w
  · dsimp only [E]
    have h1 : fpEllipConst ≤ fpEllipConst + e_cut (ρ₀⁻¹ • z) :=
      le_add_of_nonneg_right (he_nn _)
    calc fpEllipConst * M_sc * ρ₀ ^ 2 = M_sc * ρ₀ ^ 2 * fpEllipConst := by ring
      _ ≤ M_sc * ρ₀ ^ 2 * (fpEllipConst + e_cut (ρ₀⁻¹ • z)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  · dsimp only [E]
    have hnorm : 6 * fpCovRadius ≤ ‖ρ₀⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), le_inv_mul_iff₀ hρ_pos, mul_comm]
      exact hge
    rw [he_supp _ hnorm, add_zero]; ring
  · set w := ρ₀⁻¹ • z
    have hw_le : ‖w‖ ≤ 4 * fpCovRadius := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), inv_mul_le_iff₀ hρ_pos, mul_comm]
      exact hz
    have hzw : z = ρ₀ • w := by rw [smul_inv_smul₀ hρ_pos.ne']
    have ha_eq : a (z₀ + L z) = M_sc * ρ₀ ^ 4 * g w := by
      dsimp only [g, A_lin]
      rw [smul_apply, ContinuousLinearEquiv.coe_coe, ← map_smul, ← hzw,
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hΘ_re : (((ρ₀ : ℂ) • schwartzRescaleBump 0 hρ_pos φ_Θ) z).re = ρ₀ * φ_re w := by
      rw [smul_apply, schwartzRescaleBump_apply, sub_zero, hφ_Θ_apply, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR_eq : R_slice (phaseFst z 0) (phaseTail z) =
        M_sc * ρ₀ ^ 4 * r_cut (phaseFst w 0, phaseTail w) := by
      dsimp only [R_slice]; congr 2; apply Prod.ext
      · simp [w, phaseFst_smul]
      · have h2 := congrArg (fun p ↦ p.2.2) ((splitSndZero m).map_smul ρ₀⁻¹ z)
        simp only [splitSndZero_apply, Prod.smul_snd] at h2; exact h2.symm
    have hζ_eq : phaseSnd z 0 = ρ₀ * phaseSnd w 0 := by
      conv_lhs => rw [hzw]
      simp [phaseSnd_smul]
    dsimp only; rw [ha_eq, hfact w hw_le, hR_eq, hΘ_re, hζ_eq]; dsimp only [E, w]; ring

end CaseTwoRescaled

end TauCeti.Symbol

end
