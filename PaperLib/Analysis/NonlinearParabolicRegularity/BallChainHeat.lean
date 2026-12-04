module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Ball-Chain Heat Positivity Propagation and Uniform Connectivity

standard Lean axioms Euclidean heat-kernel positivity lemmas and uniform ball-chain
connectivity:

1. **Single-ball measure-to-pointwise heat step** (`heat_ball_measure_step`), ball-chain
   propagation (`heat_ball_chain_prop`), and time-holding (`heat_ball_hold`) for nonnegative
   classical heat supersolutions `∂_t W - Δ W ≥ 0`.
2. **Uniform ball-chain connectivity** (`exists_uniform_ball_chain_of_isCompact`): on any open
   connected subset `G` of a real normed space and compact `K ⊆ G`, every point of `K` is reached
   from a basepoint `p₀ ∈ G` by a ball chain of fixed length `N` and uniform safe radius `r > 0`.

## Main declarations

* `TauCeti.PDE.heatBallStepConst`, `TauCeti.PDE.heatBallStepConst_pos`
* `TauCeti.PDE.heat_ball_measure_step`, `TauCeti.PDE.heat_ball_chain_prop`,
  `TauCeti.PDE.heat_ball_hold`
* `TauCeti.PDE.exists_uniform_ball_chain_of_isCompact`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution

/-! ### Single-ball heat kernel positivity step -/

section HeatBallPositivity

variable {n : ℕ}

private lemma heatKernel_radial_mono (hn : 0 < n) {d s s₁ : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hss₁ : s ≤ s₁) (hs₁ : s₁ ≤ d ^ 2 / (2 * (n : ℝ))) :
    (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-d ^ 2 / (4 * s)) ≤
      (4 * Real.pi * s₁) ^ (-(n : ℝ) / 2) * Real.exp (-d ^ 2 / (4 * s₁)) := by
  let g : ℝ → ℝ := fun t ↦ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-d ^ 2 / (4 * t))
  have hderiv : ∀ t ∈ Icc s s₁,
      HasDerivAt g (g t * (d ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t))) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hs ht.1
    have h4πt : 0 < 4 * Real.pi * t := by positivity
    have h1 : HasDerivAt (fun r : ℝ ↦ (4 * Real.pi * r) ^ (-(n : ℝ) / 2))
        ((-(n : ℝ) / (2 * t)) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2)) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 4 * Real.pi * r) (4 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
      have hrp : HasDerivAt (fun u : ℝ ↦ u ^ (-(n : ℝ) / 2))
          ((-(n : ℝ) / 2) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2 - 1)) (4 * Real.pi * t) :=
        Real.hasDerivAt_rpow_const (Or.inl h4πt.ne')
      have hcomp := hrp.comp t hlin
      refine hcomp.congr_deriv ?_
      rw [Real.rpow_sub_one h4πt.ne']
      field_simp [ht_pos.ne', Real.pi_pos.ne']
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-d ^ 2 / (4 * r)))
        (Real.exp (-d ^ 2 / (4 * t)) * (d ^ 2 / (4 * t ^ 2))) t := by
      have harg : HasDerivAt (fun r : ℝ ↦ -d ^ 2 / (4 * r)) (d ^ 2 / (4 * t ^ 2)) t := by
        have hinv : HasDerivAt (fun r : ℝ ↦ (-d ^ 2 / 4) * r⁻¹)
            ((-d ^ 2 / 4) * (-(t ^ 2)⁻¹)) t :=
          (hasDerivAt_inv ht_pos.ne').const_mul (-d ^ 2 / 4)
        refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv
          (by field_simp [ht_pos.ne'])
        ring
      exact harg.exp
    exact (h1.mul h2).congr_deriv (by dsimp [g]; ring)
  have hmono : MonotoneOn g (Icc s s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s s₁)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht_cc : t ∈ Icc s s₁ := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs ht_cc.1
    rw [(hderiv t ht_cc).deriv]
    have hg_pos : 0 < g t := by dsimp [g]; positivity
    have hnn : 0 ≤ d ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ht_le : t ≤ d ^ 2 / (2 * (n : ℝ)) := ht_cc.2.trans hs₁
      have hmul : 2 * (n : ℝ) * t ≤ d ^ 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp ht_le
        linarith
      have hden : 0 < 4 * t ^ 2 := by positivity
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) hden]
      nlinarith
    exact mul_nonneg hg_pos.le hnn
  exact hmono ⟨le_rfl, hss₁⟩ ⟨hss₁, le_rfl⟩ hss₁

/-- Explicit constant for a single Euclidean heat-ball measure-to-pointwise step (strictly positive
for `0 < n`, `0 < r`, and `0 < s₁`). -/
def heatBallStepConst (n : ℕ) (r s₁ : ℝ) : ℝ :=
  (4 * Real.pi * s₁) ^ (-(n : ℝ) / 2) *
    (Real.exp (-(5 * r / 16) ^ 2 / (2 * s₁)) - Real.exp (-(15 * r / 16) ^ 2 / (4 * s₁))) *
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32))).toReal / 2)

/-- For `0 < n`, `0 < r`, and `0 < s₁`, the heat-ball step constant `heatBallStepConst n r s₁` is
strictly positive. -/
theorem heatBallStepConst_pos (hn : 0 < n) {r s₁ : ℝ} (hr : 0 < r) (hs₁ : 0 < s₁) :
    0 < heatBallStepConst n r s₁ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpow : 0 < (4 * Real.pi * s₁) ^ (-(n : ℝ) / 2) := by positivity
  have hexp : Real.exp (-(15 * r / 16) ^ 2 / (4 * s₁)) <
      Real.exp (-(5 * r / 16) ^ 2 / (2 * s₁)) := by
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hr]
  have hvol_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32))).toReal :=
    ENNReal.toReal_pos
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) (by positivity)).ne'
      (measure_ball_lt_top (μ := volume)).ne
  dsimp only [heatBallStepConst]
  exact mul_pos (mul_pos hpow (sub_pos.mpr hexp)) (half_pos hvol_pos)

/-- Single-ball measure-to-pointwise positivity step: for `0 < n`, `0 < r`,
`0 < s₁ ≤ (15 * r / 16) ^ 2 / (2 * n)`, and `0 < a₀`, if a nonnegative classical heat supersolution
`W` on `[t₀, t₀ + s₁] × closedBall p r` satisfies `a₀ ≤ W t₀` on a measurable subset
`E ⊆ ball p (r / 32)` of at least half the ball's measure, then `heatBallStepConst n r s₁ * a₀ ≤ W`
on `[t₀ + s₁ / 2, t₀ + s₁] × closedBall p (r / 4)`. -/
theorem heat_ball_measure_step (hn : 0 < n) {p : EuclideanSpace ℝ (Fin n)}
    {t₀ r s₁ a₀ : ℝ} (hr : 0 < r) (hs₁_pos : 0 < s₁)
    (hs₁_le : s₁ ≤ (15 * r / 16) ^ 2 / (2 * (n : ℝ))) (ha₀ : 0 < a₀)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ ball p (r / 32)) (hE_vol : volume (ball p (r / 32)) ≤ 2 * volume E)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W) (Icc t₀ (t₀ + s₁) ×ˢ closedBall p r))
    (hnonneg : ∀ t ∈ Icc t₀ (t₀ + s₁), ∀ x ∈ closedBall p r, 0 ≤ W t x)
    (hreg : ∀ t ∈ Ioo t₀ (t₀ + s₁), ∀ x ∈ ball p r,
      DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x ∧
      0 ≤ deriv (fun s ↦ W s x) t - Laplacian.laplacian (W t) x)
    (hinit : ∀ x ∈ E, a₀ ≤ W t₀ x) :
    ∀ t ∈ Icc (t₀ + s₁ / 2) (t₀ + s₁), ∀ x ∈ closedBall p (r / 4),
      heatBallStepConst n r s₁ * a₀ ≤ W t x := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let η : ContDiffBump p := ⟨r / 32, r / 16, by positivity, by linarith⟩
  let ζ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η x * min (W t₀ x) a₀
  have hζ_zero_out : ∀ x, r / 16 ≤ dist x p → ζ x = 0 := fun x hx ↦ by
    dsimp only [ζ]
    rw [η.zero_of_le_dist (by simpa [η] using hx), zero_mul]
  have hζ_nonneg : ∀ x, 0 ≤ ζ x := fun x ↦ by
    by_cases hx : dist x p < r / 16
    · have hx_cb : x ∈ closedBall p r := by rw [mem_closedBall]; linarith
      exact mul_nonneg η.nonneg (le_min (hnonneg t₀ ⟨le_rfl, by linarith⟩ x hx_cb) ha₀.le)
    · rw [hζ_zero_out x (not_lt.mp hx)]
  have hζ_le : ∀ x, ζ x ≤ a₀ := fun x ↦ by
    by_cases hx : dist x p < r / 16
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) η.nonneg).trans
        (by nlinarith [η.le_one (x := x)])
    · rw [hζ_zero_out x (not_lt.mp hx)]; exact ha₀.le
  have hζ_norm : ∀ x, ‖ζ x‖ ≤ a₀ := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hζ_nonneg x)]; exact hζ_le x
  have hζ_cont : Continuous ζ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : dist x p < r
    · have hW0_cont : ContinuousOn (W t₀) (closedBall p r) :=
        hcont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
          ⟨⟨le_rfl, by linarith⟩, hy⟩
      have hW0_at : ContinuousAt (W t₀) x :=
        hW0_cont.continuousAt (closedBall_mem_nhds_of_mem (mem_ball.mpr hx))
      exact η.continuous.continuousAt.mul (hW0_at.min continuousAt_const)
    · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin n) | r / 16 < dist z p} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hx_in : r / 16 < dist x p := by linarith [not_lt.mp hx]
      have hev : ζ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx_in] with z hz
        exact hζ_zero_out z hz.le
      exact continuousAt_const.congr hev.symm
  have hζ_supp : HasCompactSupport ζ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (r / 16)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [mem_closedBall]
    by_contra! hgt
    exact hx (hζ_zero_out x hgt.le)
  have hζ_int : Integrable ζ := hζ_cont.integrable_of_hasCompactSupport hζ_supp
  -- Lower bound on `∫ ζ`: at least `a₀ * (volume (ball 0 (r / 32))).toReal / 2`.
  have hζ_int_ge :
      ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32))).toReal / 2) * a₀ ≤ ∫ z, ζ z := by
    have hE_fin : volume E ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hE_sub) (measure_ball_lt_top (μ := volume))).ne
    have hset : ∫ z in E, a₀ ≤ ∫ z in E, ζ z := by
      refine setIntegral_mono_on (integrableOn_const (hs := hE_fin)) hζ_int.integrableOn
        hE_meas fun z hz ↦ ?_
      have hz_in : z ∈ closedBall p η.rIn := ball_subset_closedBall (hE_sub hz)
      dsimp only [ζ]
      rw [η.one_of_mem_closedBall hz_in, one_mul, min_eq_right (hinit z hz)]
    have hconst : ∫ _ in E, a₀ = (volume E).toReal * a₀ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have hvol_real :
        (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32))).toReal / 2 ≤ (volume E).toReal := by
      have h1 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32)) ≤ 2 * volume E := by
        rwa [← Measure.addHaar_ball_center volume p (r / 32)]
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hE_fin) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
      linarith
    calc ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32))).toReal / 2) * a₀
        ≤ (volume E).toReal * a₀ := mul_le_mul_of_nonneg_right hvol_real ha₀.le
      _ = ∫ _ in E, a₀ := hconst.symm
      _ ≤ ∫ z in E, ζ z := hset
      _ ≤ ∫ z, ζ z := setIntegral_le_integral hζ_int (ae_of_all _ hζ_nonneg)
  have hζ_int_nonneg : 0 ≤ ∫ z, ζ z := integral_nonneg hζ_nonneg
  let g_bdy : ℝ :=
    (4 * Real.pi * s₁) ^ (-(n : ℝ) / 2) * Real.exp (-(15 * r / 16) ^ 2 / (4 * s₁))
  have hg_bdy_nonneg : 0 ≤ g_bdy := by dsimp [g_bdy]; positivity
  let C_sub : ℝ := g_bdy * ∫ z, ζ z
  have hC_sub_nonneg : 0 ≤ C_sub := mul_nonneg hg_bdy_nonneg hζ_int_nonneg
  let h_sub : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    TauCeti.heatCauchyPotential ζ s x - C_sub
  let W_shift : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ W (t₀ + s) x
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  -- Comparison on `[0, s₁] × closedBall p r`.
  have hle : ∀ s ∈ Icc 0 s₁, ∀ x ∈ closedBall p r, h_sub s x ≤ W_shift s x := by
    refine TauCeti.le_of_deriv_sub_laplacian_le_of_le_parabolicBoundary
      (u := h_sub) (v := W_shift) (T := s₁) (isCompact_closedBall p r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ((TauCeti.continuous_heatCauchyPotential hζ_cont hζ_norm).sub
        continuous_const).continuousOn
    · refine hcont.comp ((continuousOn_const.add continuousOn_fst).prodMk continuousOn_snd) ?_
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      exact ⟨⟨by dsimp; linarith [hs.1], by dsimp; linarith [hs.2]⟩, hx⟩
    · intro s hs x _
      have hconv : ContDiff ℝ ∞ (TauCeti.heatKernel s ⋆ ζ) :=
        TauCeti.contDiff_heatKernel_convolution hs.1 (ae_of_all _ hζ_norm)
      have heq : h_sub s = fun y ↦ (TauCeti.heatKernel s ⋆ ζ) y - C_sub := funext fun y ↦ by
        dsimp [h_sub]; rw [TauCeti.heatCauchyPotential_eq_convolution ζ hs.1 y]
      rw [heq]
      exact ((hconv.of_le (by simp)).sub contDiff_const).contDiffAt
    · intro s hs x hx
      rw [interior_closedBall p hr.ne'] at hx
      exact (hreg (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx).2.1
    · intro s hs x _
      have hd := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hζ_norm) hs.1 x
      exact (hd.sub_const C_sub).differentiableAt
    · intro s hs x hx
      rw [interior_closedBall p hr.ne'] at hx
      have hd := (hreg (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx).1
      exact hd.hasDerivAt.comp s ((hasDerivAt_id s).const_add t₀) |>.differentiableAt
    · intro s hs x hx
      rw [interior_closedBall p hr.ne'] at hx
      have hd_h := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hζ_norm) hs.1 x
      have hderiv_h : deriv (fun τ ↦ h_sub τ x) s =
          Laplacian.laplacian (TauCeti.heatCauchyPotential ζ s) x := (hd_h.sub_const C_sub).deriv
      have hconv : ContDiff ℝ ∞ (TauCeti.heatKernel s ⋆ ζ) :=
        TauCeti.contDiff_heatKernel_convolution hs.1 (ae_of_all _ hζ_norm)
      have hc2_hc : ContDiffAt ℝ 2 (TauCeti.heatCauchyPotential ζ s) x := by
        rw [TauCeti.heatCauchyPotential_eq_convolution_fun ζ hs.1]
        exact (hconv.of_le (by simp)).contDiffAt
      have hlap_h : Laplacian.laplacian (h_sub s) x =
          Laplacian.laplacian (TauCeti.heatCauchyPotential ζ s) x := by
        have hsub_lap := hc2_hc.laplacian_sub (contDiffAt_const (c := C_sub))
        have heq_sub : h_sub s = (TauCeti.heatCauchyPotential ζ s) - fun _ ↦ C_sub := rfl
        rw [heq_sub, hsub_lap]
        have h0 : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ C_sub) x = 0 := by
          rw [InnerProductSpace.laplacian_const]; rfl
        rw [h0, sub_zero]
      have hreg_s := hreg (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
      have hderiv_W : deriv (fun τ ↦ W_shift τ x) s = deriv (fun τ ↦ W τ x) (t₀ + s) := by
        have hcomp := hreg_s.1.hasDerivAt.comp s ((hasDerivAt_id s).const_add t₀)
        simpa [W_shift, Function.comp_def] using hcomp.deriv
      rw [hderiv_h, hlap_h, sub_self, hderiv_W]
      exact hreg_s.2.2
    · intro x hx
      dsimp only [h_sub, W_shift]
      rw [add_zero, TauCeti.heatCauchyPotential_zero]
      have hζ_le_W : ζ x ≤ W t₀ x := by
        have hmin_le : min (W t₀ x) a₀ ≤ W t₀ x := min_le_left _ _
        have hmin_nn : 0 ≤ min (W t₀ x) a₀ :=
          le_min (hnonneg t₀ ⟨le_rfl, by linarith⟩ x hx) ha₀.le
        exact (mul_le_of_le_one_left hmin_nn η.le_one).trans hmin_le
      linarith
    · intro s hs x hx
      rw [frontier_closedBall p hr.ne'] at hx
      have hx_dist : dist x p = r := mem_sphere.mp hx
      have hW_nn : 0 ≤ W_shift s x :=
        hnonneg (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x (sphere_subset_closedBall hx)
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · dsimp only [h_sub]
        rw [TauCeti.heatCauchyPotential_zero, hζ_zero_out x (by linarith)]
        linarith
      · dsimp only [h_sub]
        rw [TauCeti.heatCauchyPotential_eq_convolution ζ hs_pos x, convolution_def]
        have hint_lhs : Integrable (fun z ↦ TauCeti.heatKernel s z * ζ (x - z)) := by
          refine ((TauCeti.integrable_heatKernel hs_pos).mul_const a₀).mono'
            (((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
              (hζ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs_pos z)]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hζ_norm (x - z))
            (TauCeti.heatKernel_pos hs_pos z).le
        have hint_rhs : Integrable (fun z ↦ g_bdy * ζ (x - z)) :=
          (hζ_int.comp_sub_left x).const_mul g_bdy
        have hpt : ∀ z, TauCeti.heatKernel s z * ζ (x - z) ≤ g_bdy * ζ (x - z) := fun z ↦ by
          by_cases hxz : dist (x - z) p < r / 16
          · have hz_ge : 15 * r / 16 ≤ ‖z‖ := by
              have htri : dist x p ≤ ‖z‖ + dist (x - z) p := by
                rw [dist_eq_norm, dist_eq_norm]
                calc ‖x - p‖ = ‖z + (x - z - p)‖ := by abel_nf
                  _ ≤ ‖z‖ + ‖x - z - p‖ := norm_add_le _ _
              linarith
            have hK_le : TauCeti.heatKernel s z ≤ g_bdy := by
              rw [TauCeti.heatKernel_apply, hfin]
              have hsq : (15 * r / 16) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
              have hexp_le : Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
                  Real.exp (-(15 * r / 16) ^ 2 / (4 * s)) := by
                apply Real.exp_le_exp.mpr
                exact div_le_div_of_nonneg_right (by linarith) (by positivity)
              calc (4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * s))
                  ≤ (4 * Real.pi * s) ^ (-(n : ℝ) / 2) *
                      Real.exp (-(15 * r / 16) ^ 2 / (4 * s)) :=
                    mul_le_mul_of_nonneg_left hexp_le (by positivity)
                _ ≤ g_bdy := heatKernel_radial_mono hn (by positivity) hs_pos hs.2 hs₁_le
            exact mul_le_mul_of_nonneg_right hK_le (hζ_nonneg (x - z))
          · rw [hζ_zero_out (x - z) (not_lt.mp hxz), mul_zero, mul_zero]
        have hint_le : ∫ z, TauCeti.heatKernel s z * ζ (x - z) ≤ C_sub := by
          calc ∫ z, TauCeti.heatKernel s z * ζ (x - z)
              ≤ ∫ z, g_bdy * ζ (x - z) := integral_mono hint_lhs hint_rhs hpt
            _ = g_bdy * ∫ z, ζ (x - z) := integral_const_mul g_bdy _
            _ = C_sub := by rw [integral_sub_left_eq_self ζ volume x]
        have hconv_eq : (∫ z, ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s z) (ζ (x - z))) =
            ∫ z, TauCeti.heatKernel s z * ζ (x - z) := rfl
        rw [hconv_eq]
        linarith
  -- Evaluate the lower bound on `[t₀ + s₁ / 2, t₀ + s₁] × closedBall p (r / 4)`.
  intro t ht x hx
  set s : ℝ := t - t₀
  have hs_lo : s₁ / 2 ≤ s := by dsimp [s]; linarith [ht.1]
  have hs_hi : s ≤ s₁ := by dsimp [s]; linarith [ht.2]
  have hs_pos : 0 < s := by linarith
  have hx_cb : x ∈ closedBall p r := closedBall_subset_closedBall (by linarith) hx
  have hcmp : h_sub s x ≤ W t x := by
    simpa [W_shift, s] using hle s ⟨hs_pos.le, hs_hi⟩ x hx_cb
  let g_in : ℝ :=
    (4 * Real.pi * s₁) ^ (-(n : ℝ) / 2) * Real.exp (-(5 * r / 16) ^ 2 / (2 * s₁))
  have hint_lhs : Integrable (fun z ↦ g_in * ζ (x - z)) :=
    (hζ_int.comp_sub_left x).const_mul g_in
  have hint_rhs : Integrable (fun z ↦ TauCeti.heatKernel s z * ζ (x - z)) := by
    refine ((TauCeti.integrable_heatKernel hs_pos).mul_const a₀).mono'
      (((TauCeti.contDiff_heatKernel (k := 0) s).continuous.mul
        (hζ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs_pos z)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hζ_norm (x - z))
      (TauCeti.heatKernel_pos hs_pos z).le
  have hpt : ∀ z, g_in * ζ (x - z) ≤ TauCeti.heatKernel s z * ζ (x - z) := fun z ↦ by
    by_cases hxz : dist (x - z) p < r / 16
    · have hz_le : ‖z‖ ≤ 5 * r / 16 := by
        have htri : ‖z‖ ≤ dist x p + dist (x - z) p := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖z‖ = ‖(x - p) - (x - z - p)‖ := by abel_nf
            _ ≤ ‖x - p‖ + ‖x - z - p‖ := norm_sub_le _ _
        linarith [mem_closedBall.mp hx]
      have hK_ge : g_in ≤ TauCeti.heatKernel s z := by
        rw [TauCeti.heatKernel_apply, hfin]
        have hpow_ge : (4 * Real.pi * s₁) ^ (-(n : ℝ) / 2) ≤
            (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) ?_
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        have hexp_ge : Real.exp (-(5 * r / 16) ^ 2 / (2 * s₁)) ≤
            Real.exp (-‖z‖ ^ 2 / (4 * s)) := by
          apply Real.exp_le_exp.mpr
          have hsq : ‖z‖ ^ 2 ≤ (5 * r / 16) ^ 2 := by nlinarith [norm_nonneg z]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact mul_le_mul hpow_ge hexp_ge (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hK_ge (hζ_nonneg (x - z))
    · rw [hζ_zero_out (x - z) (not_lt.mp hxz), mul_zero, mul_zero]
  have hconv_ge : g_in * ∫ z, ζ z ≤ TauCeti.heatCauchyPotential ζ s x := by
    rw [TauCeti.heatCauchyPotential_eq_convolution ζ hs_pos x, convolution_def]
    have hconv_eq : (∫ z, ContinuousLinearMap.lsmul ℝ ℝ (TauCeti.heatKernel s z) (ζ (x - z))) =
        ∫ z, TauCeti.heatKernel s z * ζ (x - z) := rfl
    rw [hconv_eq]
    calc g_in * ∫ z, ζ z = g_in * ∫ z, ζ (x - z) := by rw [integral_sub_left_eq_self ζ volume x]
      _ = ∫ z, g_in * ζ (x - z) := (integral_const_mul g_in _).symm
      _ ≤ ∫ z, TauCeti.heatKernel s z * ζ (x - z) := integral_mono hint_lhs hint_rhs hpt
  have hdiff_pos : 0 ≤ g_in - g_bdy := by
    dsimp only [g_in, g_bdy]
    rw [← mul_sub]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg r]
  have hfinal : heatBallStepConst n r s₁ * a₀ ≤ h_sub s x := by
    calc heatBallStepConst n r s₁ * a₀
        = (g_in - g_bdy) *
            (((volume (ball (0 : EuclideanSpace ℝ (Fin n)) (r / 32))).toReal / 2) * a₀) := by
          dsimp only [heatBallStepConst, g_in, g_bdy]; ring
      _ ≤ (g_in - g_bdy) * ∫ z, ζ z := mul_le_mul_of_nonneg_left hζ_int_ge hdiff_pos
      _ = g_in * (∫ z, ζ z) - C_sub := by dsimp only [C_sub]; ring
      _ ≤ h_sub s x := by dsimp only [h_sub]; linarith
  exact hfinal.trans hcmp

/-- Positivity propagation along a finite ball chain in `G` with safe radius `r > 0` and step length
`≤ r / 8`: for a nonnegative classical heat supersolution `W` on `[T, t_end] × G` with
`T + (N + 2) * (s₁ / 2) ≤ t_end` and `a₀ ≤ W T` on a half-measure subset
`E ⊆ ball (pts 0) (r / 32)`, `W` satisfies `(min (heatBallStepConst n r s₁) 1) ^ (N + 1) * a₀ ≤ W`
on `closedBall (pts (Fin.last N)) (r / 4)` at time `T + (N + 1) * (s₁ / 2)`. -/
theorem heat_ball_chain_prop (hn : 0 < n) {G : Set (EuclideanSpace ℝ (Fin n))}
    {T t_end r s₁ a₀ : ℝ} (hr : 0 < r) (hs₁_pos : 0 < s₁)
    (hs₁_le : s₁ ≤ (15 * r / 16) ^ 2 / (2 * (n : ℝ))) (ha₀ : 0 < a₀)
    {N : ℕ} {pts : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hend : T + ((N + 2 : ℕ) : ℝ) * (s₁ / 2) ≤ t_end)
    (hpts_G : ∀ i : Fin (N + 1), closedBall (pts i) r ⊆ G)
    (hpts_step : ∀ i : Fin N, dist (pts i.succ) (pts i.castSucc) ≤ r / 8)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ ball (pts 0) (r / 32))
    (hE_vol : volume (ball (pts 0) (r / 32)) ≤ 2 * volume E)
    {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W) (Icc T t_end ×ˢ G))
    (hnonneg : ∀ t ∈ Icc T t_end, ∀ x ∈ G, 0 ≤ W t x)
    (hreg : ∀ t ∈ Ioo T t_end, ∀ x ∈ G,
      DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x ∧
      0 ≤ deriv (fun s ↦ W s x) t - Laplacian.laplacian (W t) x)
    (hinit : ∀ x ∈ E, a₀ ≤ W T x) :
    ∀ x ∈ closedBall (pts (Fin.last N)) (r / 4),
      (min (heatBallStepConst n r s₁) 1) ^ (N + 1) * a₀ ≤
        W (T + ((N + 1 : ℕ) : ℝ) * (s₁ / 2)) x := by
  set c' : ℝ := min (heatBallStepConst n r s₁) 1
  have hc'_pos : 0 < c' := lt_min (heatBallStepConst_pos hn hr hs₁_pos) zero_lt_one
  have hc'_le : c' ≤ heatBallStepConst n r s₁ := min_le_left _ _
  have hstep : ∀ k : ℕ, (hk : k ≤ N) →
      ∀ x ∈ closedBall (pts ⟨k, Nat.lt_succ_of_le hk⟩) (r / 4),
        c' ^ (k + 1) * a₀ ≤ W (T + ((k + 1 : ℕ) : ℝ) * (s₁ / 2)) x := by
    intro k
    induction k with
    | zero =>
      intro hk x hx
      have hsub_t : Icc T (T + s₁) ⊆ Icc T t_end := by
        refine Icc_subset_Icc_right ?_
        have : (2 : ℝ) ≤ (N + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 N
        nlinarith
      have hge := heat_ball_measure_step hn hr hs₁_pos hs₁_le ha₀ hE_meas hE_sub hE_vol
        (hcont.mono (prod_mono hsub_t (hpts_G 0)))
        (fun t ht y hy ↦ hnonneg t (hsub_t ht) y (hpts_G 0 hy))
        (fun t ht y hy ↦ hreg t ⟨ht.1, lt_of_lt_of_le ht.2 (by
          have : (2 : ℝ) ≤ (N + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 N
          nlinarith)⟩ y (hpts_G 0 (ball_subset_closedBall hy)))
        hinit (T + s₁ / 2) ⟨le_rfl, by linarith⟩ x hx
      have ht_eq : T + ((0 + 1 : ℕ) : ℝ) * (s₁ / 2) = T + s₁ / 2 := by norm_num
      rw [ht_eq, pow_one]
      exact (mul_le_mul_of_nonneg_right hc'_le ha₀.le).trans hge
    | succ k ih =>
      intro hk x hx
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      let t_k : ℝ := T + ((k + 1 : ℕ) : ℝ) * (s₁ / 2)
      let i_k : Fin N := ⟨k, hk⟩
      have hcast : i_k.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
      have hsucc : i_k.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      have hball_sub : ball (pts ⟨k + 1, Nat.lt_succ_of_le hk⟩) (r / 32) ⊆
          closedBall (pts ⟨k, Nat.lt_succ_of_le hk_le⟩) (r / 4) := fun y hy ↦ by
        rw [mem_closedBall]
        have h1 : dist y (pts ⟨k + 1, Nat.lt_succ_of_le hk⟩) < r / 32 := mem_ball.mp hy
        have h2 : dist (pts ⟨k + 1, Nat.lt_succ_of_le hk⟩) (pts ⟨k, Nat.lt_succ_of_le hk_le⟩) ≤
            r / 8 := by simpa [hcast, hsucc] using hpts_step i_k
        linarith [dist_triangle y (pts ⟨k + 1, Nat.lt_succ_of_le hk⟩)
          (pts ⟨k, Nat.lt_succ_of_le hk_le⟩)]
      have ht_k_ge : T ≤ t_k := by
        dsimp [t_k]; linarith [show 0 ≤ ((k + 1 : ℕ) : ℝ) * (s₁ / 2) by positivity]
      have hsub_t : Icc t_k (t_k + s₁) ⊆ Icc T t_end := by
        refine Icc_subset_Icc ht_k_ge ?_
        dsimp [t_k]
        have hle_N : ((k + 3 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k + 3 ≤ N + 2)
        have heq : T + ((k + 1 : ℕ) : ℝ) * (s₁ / 2) + s₁ = T + ((k + 3 : ℕ) : ℝ) * (s₁ / 2) := by
          push_cast; ring
        rw [heq]; nlinarith
      have hge := heat_ball_measure_step hn hr hs₁_pos hs₁_le
        (mul_pos (pow_pos hc'_pos (k + 1)) ha₀) isOpen_ball.measurableSet Subset.rfl
        (by rw [two_mul]; exact le_self_add)
        (hcont.mono (prod_mono hsub_t (hpts_G ⟨k + 1, Nat.lt_succ_of_le hk⟩)))
        (fun t ht y hy ↦ hnonneg t (hsub_t ht) y (hpts_G ⟨k + 1, Nat.lt_succ_of_le hk⟩ hy))
        (fun t ht y hy ↦ hreg t ⟨lt_of_le_of_lt ht_k_ge ht.1,
          lt_of_lt_of_le ht.2 (hsub_t ⟨by linarith, le_rfl⟩).2⟩ y
          (hpts_G ⟨k + 1, Nat.lt_succ_of_le hk⟩ (ball_subset_closedBall hy)))
        (fun y hy ↦ ih hk_le y (hball_sub hy))
        (t_k + s₁ / 2) ⟨le_rfl, by linarith⟩ x hx
      have ht_eq : T + ((k + 1 + 1 : ℕ) : ℝ) * (s₁ / 2) = t_k + s₁ / 2 := by
        dsimp [t_k]; push_cast; ring
      rw [ht_eq]
      calc c' ^ (k + 1 + 1) * a₀ = c' * (c' ^ (k + 1) * a₀) := by rw [pow_succ']; ring
        _ ≤ heatBallStepConst n r s₁ * (c' ^ (k + 1) * a₀) :=
          mul_le_mul_of_nonneg_right hc'_le (mul_pos (pow_pos hc'_pos (k + 1)) ha₀).le
        _ ≤ W (t_k + s₁ / 2) x := hge
  exact hstep N le_rfl

/-- Time-holding on a closed ball: for a nonnegative classical heat supersolution `W` on
`[t₁, t₁ + (K + 2) * (s₁ / 2)] × closedBall p r` with `b ≤ W t₁` (`0 < b`) on
`closedBall p (r / 4)`, `W` stays at least `(min (heatBallStepConst n r s₁) 1) ^ (K + 1) * b` on
`[t₁ + s₁ / 2, t₁ + (K + 2) * (s₁ / 2)] × closedBall p (r / 4)`. -/
theorem heat_ball_hold (hn : 0 < n) {p : EuclideanSpace ℝ (Fin n)}
    {t₁ r s₁ b : ℝ} (hr : 0 < r) (hs₁_pos : 0 < s₁)
    (hs₁_le : s₁ ≤ (15 * r / 16) ^ 2 / (2 * (n : ℝ))) (hb : 0 < b)
    (K : ℕ) {W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn (Function.uncurry W)
      (Icc t₁ (t₁ + ((K + 2 : ℕ) : ℝ) * (s₁ / 2)) ×ˢ closedBall p r))
    (hnonneg : ∀ t ∈ Icc t₁ (t₁ + ((K + 2 : ℕ) : ℝ) * (s₁ / 2)),
      ∀ x ∈ closedBall p r, 0 ≤ W t x)
    (hreg : ∀ t ∈ Ioo t₁ (t₁ + ((K + 2 : ℕ) : ℝ) * (s₁ / 2)), ∀ x ∈ ball p r,
      DifferentiableAt ℝ (fun s ↦ W s x) t ∧ ContDiffAt ℝ 2 (W t) x ∧
      0 ≤ deriv (fun s ↦ W s x) t - Laplacian.laplacian (W t) x)
    (hinit : ∀ x ∈ closedBall p (r / 4), b ≤ W t₁ x) :
    ∀ t ∈ Icc (t₁ + s₁ / 2) (t₁ + ((K + 2 : ℕ) : ℝ) * (s₁ / 2)),
      ∀ x ∈ closedBall p (r / 4),
        (min (heatBallStepConst n r s₁) 1) ^ (K + 1) * b ≤ W t x := by
  set c' : ℝ := min (heatBallStepConst n r s₁) 1
  have hc'_pos : 0 < c' := lt_min (heatBallStepConst_pos hn hr hs₁_pos) zero_lt_one
  have hc'_le1 : c' ≤ 1 := min_le_right _ _
  have hc'_le : c' ≤ heatBallStepConst n r s₁ := min_le_left _ _
  have hball_sub : ball p (r / 32) ⊆ closedBall p (r / 4) := fun y hy ↦ by
    rw [mem_closedBall]; linarith [mem_ball.mp hy]
  have hstep : ∀ j : ℕ, j ≤ K →
      ∀ t ∈ Icc (t₁ + ((j + 1 : ℕ) : ℝ) * (s₁ / 2)) (t₁ + ((j + 2 : ℕ) : ℝ) * (s₁ / 2)),
        ∀ x ∈ closedBall p (r / 4), c' ^ (j + 1) * b ≤ W t x := by
    intro j
    induction j with
    | zero =>
      intro hj t ht x hx
      have hsub_t : Icc t₁ (t₁ + s₁) ⊆ Icc t₁ (t₁ + ((K + 2 : ℕ) : ℝ) * (s₁ / 2)) := by
        refine Icc_subset_Icc_right ?_
        have : (2 : ℝ) ≤ (K + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 K
        nlinarith
      have hge := heat_ball_measure_step hn hr hs₁_pos hs₁_le hb isOpen_ball.measurableSet
        Subset.rfl (by rw [two_mul]; exact le_self_add)
        (hcont.mono (prod_mono hsub_t Subset.rfl))
        (fun s hs y hy ↦ hnonneg s (hsub_t hs) y hy)
        (fun s hs y hy ↦ hreg s ⟨hs.1, lt_of_lt_of_le hs.2 (hsub_t ⟨by linarith, le_rfl⟩).2⟩ y hy)
        (fun y hy ↦ hinit y (hball_sub hy)) t
        ⟨by push_cast at ht; linarith [ht.1], by push_cast at ht; linarith [ht.2]⟩ x hx
      rw [pow_one]
      exact (mul_le_mul_of_nonneg_right hc'_le hb.le).trans hge
    | succ j ih =>
      intro hj t ht x hx
      let t_j : ℝ := t₁ + ((j + 1 : ℕ) : ℝ) * (s₁ / 2)
      have ht_j_ge : t₁ ≤ t_j := by
        dsimp [t_j]; linarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) * (s₁ / 2) by positivity]
      have hsub_t : Icc t_j (t_j + s₁) ⊆ Icc t₁ (t₁ + ((K + 2 : ℕ) : ℝ) * (s₁ / 2)) := by
        refine Icc_subset_Icc ht_j_ge ?_
        dsimp [t_j]
        have hle_K : ((j + 3 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 3 ≤ K + 2)
        have heq : t₁ + ((j + 1 : ℕ) : ℝ) * (s₁ / 2) + s₁ =
            t₁ + ((j + 3 : ℕ) : ℝ) * (s₁ / 2) := by push_cast; ring
        rw [heq]; nlinarith
      have hinit_j : ∀ y ∈ ball p (r / 32), c' ^ (j + 1) * b ≤ W t_j y := fun y hy ↦
        ih (Nat.le_of_succ_le hj) t_j ⟨le_rfl, by dsimp [t_j]; push_cast; linarith⟩ y (hball_sub hy)
      have hge := heat_ball_measure_step hn hr hs₁_pos hs₁_le
        (mul_pos (pow_pos hc'_pos (j + 1)) hb) isOpen_ball.measurableSet Subset.rfl
        (by rw [two_mul]; exact le_self_add)
        (hcont.mono (prod_mono hsub_t Subset.rfl))
        (fun s hs y hy ↦ hnonneg s (hsub_t hs) y hy)
        (fun s hs y hy ↦ hreg s ⟨lt_of_le_of_lt ht_j_ge hs.1,
          lt_of_lt_of_le hs.2 (hsub_t ⟨by linarith, le_rfl⟩).2⟩ y hy)
        hinit_j t
        ⟨by dsimp [t_j]; push_cast at ht ⊢; linarith [ht.1],
         by dsimp [t_j]; push_cast at ht ⊢; linarith [ht.2]⟩ x hx
      calc c' ^ (j + 1 + 1) * b = c' * (c' ^ (j + 1) * b) := by rw [pow_succ']; ring
        _ ≤ heatBallStepConst n r s₁ * (c' ^ (j + 1) * b) :=
          mul_le_mul_of_nonneg_right hc'_le (mul_pos (pow_pos hc'_pos (j + 1)) hb).le
        _ ≤ W t x := hge
  intro t ht x hx
  -- Locate the subinterval `[t₁ + (j + 1) * (s₁ / 2), t₁ + (j + 2) * (s₁ / 2)]` containing `t`.
  have hpos_diff : 0 ≤ (t - (t₁ + s₁ / 2)) / (s₁ / 2) :=
    div_nonneg (sub_nonneg.mpr ht.1) (half_pos hs₁_pos).le
  let j : ℕ := min K (Nat.floor ((t - (t₁ + s₁ / 2)) / (s₁ / 2)))
  have hj_le : j ≤ K := min_le_left _ _
  have ht_mem : t ∈ Icc (t₁ + ((j + 1 : ℕ) : ℝ) * (s₁ / 2))
      (t₁ + ((j + 2 : ℕ) : ℝ) * (s₁ / 2)) := by
    constructor
    · have hj_fl : (j : ℝ) ≤ (t - (t₁ + s₁ / 2)) / (s₁ / 2) :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hpos_diff)
      have hmul := (le_div_iff₀ (half_pos hs₁_pos)).mp hj_fl
      push_cast; linarith
    · by_cases hK : K ≤ Nat.floor ((t - (t₁ + s₁ / 2)) / (s₁ / 2))
      · have hj_eq : j = K := min_eq_left hK
        rw [hj_eq]; exact ht.2
      · have hj_eq : j = Nat.floor ((t - (t₁ + s₁ / 2)) / (s₁ / 2)) :=
          min_eq_right (le_of_not_ge hK)
        have hlt := Nat.lt_floor_add_one ((t - (t₁ + s₁ / 2)) / (s₁ / 2))
        rw [← hj_eq, div_lt_iff₀ (half_pos hs₁_pos)] at hlt
        push_cast; linarith
  have hpow_le : c' ^ (K + 1) ≤ c' ^ (j + 1) :=
    pow_le_pow_of_le_one hc'_pos.le hc'_le1 (Nat.add_le_add_right hj_le 1)
  exact (mul_le_mul_of_nonneg_right hpow_le hb.le).trans (hstep j hj_le t ht_mem x hx)

end HeatBallPositivity

/-! ### Uniform ball-chain connectivity on open connected Euclidean sets -/

section BallChainConnectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def PLReachable (G : Set E) (p₀ q : E) : Prop :=
  ∃ (m : ℕ) (v : Fin (m + 1) → E),
    v 0 = p₀ ∧ v (Fin.last m) = q ∧ ∀ i : Fin m, segment ℝ (v i.castSucc) (v i.succ) ⊆ G

private lemma plReachable_append {G : Set E} {p₀ q z : E} (hq : PLReachable G p₀ q)
    (hseg : segment ℝ q z ⊆ G) : PLReachable G p₀ z := by
  obtain ⟨m, v, hv0, hvlast, hvseg⟩ := hq
  let w : Fin (m + 2) → E := Fin.snoc (α := fun _ ↦ E) v z
  refine ⟨m + 1, w, ?_, ?_, ?_⟩
  · simp [w, hv0]
  · exact Fin.snoc_last (α := fun _ ↦ E) z v
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have h1 : w (Fin.last m).castSucc = q := by
        simpa [w, Fin.snoc_castSucc] using hvlast
      have h2 : w (Fin.last m).succ = z := Fin.snoc_last (α := fun _ ↦ E) z v
      rw [h1, h2]; exact hseg
    · have h1 : w j.castSucc.castSucc = v j.castSucc :=
        Fin.snoc_castSucc (α := fun _ ↦ E) z v j.castSucc
      have h2 : w j.castSucc.succ = v j.succ := by
        have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [hidx]
        exact Fin.snoc_castSucc (α := fun _ ↦ E) z v j.succ
      rw [h1, h2]; exact hvseg j

private lemma plReachable_of_isConnected {G : Set E} (hG_open : IsOpen G)
    (hG_conn : IsConnected G) {p₀ : E} (hp₀ : p₀ ∈ G) :
    ∀ q ∈ G, PLReachable G p₀ q := by
  let S : Set E := {q ∈ G | PLReachable G p₀ q}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro q ⟨hqG, hqR⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hG_open q hqG
    refine ⟨ρ, hρ_pos, fun z hz ↦ ⟨hρ_sub hz, plReachable_append hqR ?_⟩⟩
    exact ((convex_ball q ρ).segment_subset (mem_ball_self hρ_pos) hz).trans hρ_sub
  have hT_open : IsOpen (G \ S) := by
    rw [Metric.isOpen_iff]
    rintro q ⟨hqG, hqS⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hG_open q hqG
    refine ⟨ρ, hρ_pos, fun z hz ↦ ⟨hρ_sub hz, fun hzS ↦ hqS ⟨hqG, plReachable_append hzS.2 ?_⟩⟩⟩
    exact ((convex_ball q ρ).segment_subset hz (mem_ball_self hρ_pos)).trans hρ_sub
  have hp₀_S : p₀ ∈ S := ⟨hp₀, 0, fun _ ↦ p₀, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  have hG_sub : G ⊆ S ∪ (G \ S) := fun q hq ↦ by
    by_cases hqS : q ∈ S
    · exact Or.inl hqS
    · exact Or.inr ⟨hq, hqS⟩
  have hne : (G ∩ S).Nonempty := ⟨p₀, hp₀, hp₀_S⟩
  have hdisj : Disjoint (G ∩ S) (G ∩ (G \ S)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2
  have hsub : G ⊆ S := by
    by_contra hnot
    obtain ⟨q, hqG, hqS⟩ := Set.not_subset.mp hnot
    have hne2 : (G ∩ (G \ S)).Nonempty := ⟨q, hqG, hqG, hqS⟩
    obtain ⟨x, hxG, hxS, hxT⟩ := hG_conn.isPreconnected S (G \ S) hS_open hT_open hG_sub hne hne2
    exact hxT.2 hxS
  intro q hq
  exact (hsub hq).2

omit [NormedSpace ℝ E] in
private lemma exists_closedBall_subset_of_isCompact {C G : Set E} (hC : IsCompact C)
    (hG : IsOpen G) (hCG : C ⊆ G) :
    ∃ r > 0, ∀ z ∈ C, closedBall z r ⊆ G := by
  by_cases hne : C.Nonempty
  · have hcov : ∀ z ∈ C, ∃ ρ > 0, ball z ρ ⊆ G := fun z hz ↦ Metric.isOpen_iff.mp hG z (hCG hz)
    choose! ρ_fn hρ_pos hρ_sub using hcov
    obtain ⟨F, hF_cov⟩ := hC.elim_nhds_subcover' (fun z _ ↦ ball z (ρ_fn z / 2))
      (fun z hz ↦ ball_mem_nhds z (half_pos (hρ_pos z hz)))
    have hF_ne : F.Nonempty := by
      obtain ⟨z, hz⟩ := hne
      obtain ⟨i, hiF, _⟩ := mem_iUnion₂.mp (hF_cov hz)
      exact ⟨i, hiF⟩
    obtain ⟨i₀, hi₀F, hi₀_min⟩ := F.exists_min_image (fun i : C ↦ ρ_fn i.1 / 4) hF_ne
    let r : ℝ := ρ_fn i₀.1 / 4
    have hr_pos : 0 < r := by dsimp [r]; linarith [hρ_pos i₀.1 i₀.2]
    refine ⟨r, hr_pos, fun z hz x hx ↦ ?_⟩
    obtain ⟨i, hiF, hz_i⟩ := mem_iUnion₂.mp (hF_cov hz)
    have hr_le : r ≤ ρ_fn i.1 / 4 := hi₀_min i hiF
    have hx_ball : x ∈ ball i.1 (ρ_fn i.1) := by
      rw [mem_ball]
      have h1 : dist x z ≤ r := mem_closedBall.mp hx
      have h2 : dist z i.1 < ρ_fn i.1 / 2 := mem_ball.mp hz_i
      linarith [dist_triangle x z i.1]
    exact hρ_sub i.1 i.2 hx_ball
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, by simp [hne]⟩

private lemma isCompact_segment (a b : E) : IsCompact (segment ℝ a b) := by
  have heq : segment ℝ a b = (fun t : ℝ ↦ (1 - t) • a + t • b) '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
      have : s = 1 - t := by linarith
      rw [this]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  rw [heq]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma exists_subdivided_segment {a b : E} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (pts : Fin (k + 1) → E),
      pts 0 = a ∧ pts (Fin.last k) = b ∧
      (∀ i, pts i ∈ segment ℝ a b) ∧
      (∀ i : Fin k, dist (pts i.succ) (pts i.castSucc) ≤ δ) := by
  let k : ℕ := Nat.ceil (dist a b / δ) + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  let pts : Fin (k + 1) → E := fun i ↦
    (1 - (i.1 : ℝ) / (k : ℝ)) • a + ((i.1 : ℝ) / (k : ℝ)) • b
  refine ⟨k, pts, ?_, ?_, ?_, ?_⟩
  · simp [pts]
  · simp [pts, hk_pos.ne']
  · intro i
    have hi_le : (i.1 : ℝ) / (k : ℝ) ≤ 1 :=
      (div_le_one hk_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))
    refine ⟨1 - (i.1 : ℝ) / (k : ℝ), (i.1 : ℝ) / (k : ℝ), by linarith, by positivity, by ring, rfl⟩
  · intro i
    have hdiff : pts i.succ - pts i.castSucc = ((1 : ℝ) / (k : ℝ)) • (b - a) := by
      dsimp only [pts, Fin.val_succ, Fin.val_castSucc]
      push_cast
      rw [smul_sub, sub_smul, sub_smul, one_smul]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, dist_comm]
    have hceil : dist a b / δ ≤ k := by
      have : dist a b / δ ≤ Nat.ceil (dist a b / δ) := Nat.le_ceil _
      dsimp only [k]; push_cast; linarith
    have hmul : dist a b ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hceil
    rw [one_div, inv_mul_le_iff₀ hk_pos]
    exact hmul

private lemma exists_concat_chain {E' : Type*} [PseudoMetricSpace E'] {a b c : E'} {δ : ℝ}
    {m₁ m₂ : ℕ} {p₁ : Fin (m₁ + 1) → E'} {p₂ : Fin (m₂ + 1) → E'}
    (h10 : p₁ 0 = a) (h1l : p₁ (Fin.last m₁) = b) (h20 : p₂ 0 = b) (h2l : p₂ (Fin.last m₂) = c)
    (hstep1 : ∀ i : Fin m₁, dist (p₁ i.succ) (p₁ i.castSucc) ≤ δ)
    (hstep2 : ∀ i : Fin m₂, dist (p₂ i.succ) (p₂ i.castSucc) ≤ δ)
    {P : E' → Prop} (hP1 : ∀ i, P (p₁ i)) (hP2 : ∀ i, P (p₂ i)) :
    ∃ p : Fin (m₁ + m₂ + 1) → E',
      p 0 = a ∧ p (Fin.last (m₁ + m₂)) = c ∧ (∀ i, P (p i)) ∧
      (∀ i : Fin (m₁ + m₂), dist (p i.succ) (p i.castSucc) ≤ δ) := by
  let p : Fin (m₁ + m₂ + 1) → E' := fun i ↦
    if h : i.1 ≤ m₁ then p₁ ⟨i.1, Nat.lt_succ_of_le h⟩ else p₂ ⟨i.1 - m₁, by omega⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p, h10]
  · dsimp only [p, Fin.val_last]
    split_ifs with h
    · have hm₂ : m₂ = 0 := by omega
      subst hm₂
      have h0 : (⟨m₁ + 0, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext (Nat.add_zero m₁)
      have h2eq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, h1l, ← h20, h2eq, h2l]
    · have hsub : m₁ + m₂ - m₁ = m₂ := Nat.add_sub_cancel_left m₁ m₂
      have heq : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := Fin.ext hsub
      rw [heq, h2l]
  · intro i
    dsimp only [p]
    split_ifs <;> [exact hP1 _; exact hP2 _]
  · intro i
    dsimp only [p, Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : i.1 + 1 ≤ m₁
    · have h0 : i.1 ≤ m₁ := by omega
      simp only [h1, h0, ↓reduceDIte]
      exact hstep1 ⟨i.1, by omega⟩
    · by_cases h0 : i.1 ≤ m₁
      · have hi_eq : i.1 = m₁ := by omega
        simp only [h1, h0, ↓reduceDIte]
        have heq1 : (⟨i.1, Nat.lt_succ_of_le h0⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext hi_eq
        have heq2 : (⟨i.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) = (⟨0, by omega⟩ : Fin m₂).succ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, h1l, ← h20, heq2]
        exact hstep2 ⟨0, by omega⟩
      · simp only [h1, h0, ↓reduceDIte]
        have heq1 : (⟨i.1 + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, by omega⟩ : Fin m₂).succ := Fin.ext (by dsimp; omega)
        have heq2 : (⟨i.1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨i.1 - m₁, by omega⟩ : Fin m₂).castSucc := Fin.ext rfl
        rw [heq1, heq2]
        exact hstep2 ⟨i.1 - m₁, by omega⟩

private lemma exists_padded_chain {E' : Type*} [PseudoMetricSpace E'] {a b : E'} {δ : ℝ}
    (hδ : 0 ≤ δ) {m N : ℕ} (hmN : m ≤ N) {p : Fin (m + 1) → E'}
    (h0 : p 0 = a) (hl : p (Fin.last m) = b)
    (hstep : ∀ i : Fin m, dist (p i.succ) (p i.castSucc) ≤ δ)
    {P : E' → Prop} (hP : ∀ i, P (p i)) :
    ∃ q : Fin (N + 1) → E',
      q 0 = a ∧ q (Fin.last N) = b ∧ (∀ i, P (q i)) ∧
      (∀ i : Fin N, dist (q i.succ) (q i.castSucc) ≤ δ) := by
  let q : Fin (N + 1) → E' := fun i ↦
    if h : i.1 ≤ m then p ⟨i.1, Nat.lt_succ_of_le h⟩ else b
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · simp [q, h0]
  · dsimp only [q, Fin.val_last]
    split_ifs with h
    · have hm : N = m := le_antisymm h hmN
      have heq : (⟨N, Nat.lt_succ_of_le h⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hm
      rw [heq, hl]
    · rfl
  · intro i
    dsimp only [q]
    split_ifs
    · exact hP _
    · rw [← hl]; exact hP _
  · intro i
    dsimp only [q, Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : i.1 + 1 ≤ m
    · have h0' : i.1 ≤ m := by omega
      simp only [h1, h0', ↓reduceDIte]
      exact hstep ⟨i.1, by omega⟩
    · by_cases h0' : i.1 ≤ m
      · have hi_eq : i.1 = m := by omega
        simp only [h1, h0', ↓reduceDIte]
        have heq : (⟨i.1, Nat.lt_succ_of_le h0'⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hi_eq
        rw [heq, hl, dist_self]; exact hδ
      · simp only [h1, h0', ↓reduceDIte, dist_self]; exact hδ

private lemma exists_subdivided_pl_path {G : Set E} {p₀ q : E} {m : ℕ} {v : Fin (m + 1) → E}
    (hv0 : v 0 = p₀) (hvl : v (Fin.last m) = q) {r : ℝ} (hr : 0 < r)
    (hseg : ∀ i : Fin m, ∀ z ∈ segment ℝ (v i.castSucc) (v i.succ), closedBall z r ⊆ G)
    (hp₀ : closedBall p₀ r ⊆ G) :
    ∃ (L : ℕ) (pts : Fin (L + 1) → E),
      pts 0 = p₀ ∧ pts (Fin.last L) = q ∧
      (∀ i, closedBall (pts i) r ⊆ G) ∧
      (∀ i : Fin L, dist (pts i.succ) (pts i.castSucc) ≤ r / 8) := by
  induction m generalizing q with
  | zero =>
    refine ⟨0, fun _ ↦ p₀, rfl, ?_, fun _ ↦ hp₀, fun i ↦ Fin.elim0 i⟩
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [← hv0, h0, hvl]
  | succ m ih =>
    let v' : Fin (m + 1) → E := fun j ↦ v j.castSucc
    have hv'0 : v' 0 = p₀ := by simpa [v'] using hv0
    obtain ⟨L₁, p₁, hp₁0, hp₁l, hp₁G, hp₁s⟩ :=
      ih hv'0 rfl (fun j z hz ↦ hseg j.castSucc z hz)
    obtain ⟨L₂, p₂, hp₂0, hp₂l, hp₂seg, hp₂s⟩ :=
      exists_subdivided_segment (a := v (Fin.last m).castSucc) (b := q) (δ := r / 8)
        (by positivity)
    have hlast_eq : v (Fin.last m).succ = q := hvl
    have hp₂G : ∀ i, closedBall (p₂ i) r ⊆ G := fun i ↦ by
      have hmem : p₂ i ∈ segment ℝ (v (Fin.last m).castSucc) (v (Fin.last m).succ) := by
        rw [hlast_eq]; exact hp₂seg i
      exact hseg (Fin.last m) (p₂ i) hmem
    obtain ⟨p, hp0, hpl, hpG, hps⟩ :=
      exists_concat_chain (P := fun z ↦ closedBall z r ⊆ G)
        hp₁0 hp₁l hp₂0 hp₂l hp₁s hp₂s hp₁G hp₂G
    exact ⟨L₁ + L₂, p, hp0, hpl, hpG, hps⟩

/-- Uniform ball-chain connectivity: in an open connected subset `G` of a real normed space `E`,
for any compact `K ⊆ G` and basepoint `p₀ ∈ G`, there exist a uniform safe radius `r > 0` with
`closedBall p₀ r ⊆ G` and a fixed chain length `N` such that every `x ∈ K` is connected to `p₀` by
a chain of `N + 1` points with `closedBall (pts i) r ⊆ G` and step length `≤ r / 8`. -/
theorem exists_uniform_ball_chain_of_isCompact {G K : Set E} (hG_open : IsOpen G)
    (hG_conn : IsConnected G) (hK : IsCompact K) (hKG : K ⊆ G) {p₀ : E} (hp₀ : p₀ ∈ G) :
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ closedBall p₀ r ⊆ G ∧
      ∀ x ∈ K, ∃ pts : Fin (N + 1) → E,
        pts 0 = p₀ ∧ pts (Fin.last N) = x ∧
        (∀ i, closedBall (pts i) r ⊆ G) ∧
        (∀ i : Fin N, dist (pts i.succ) (pts i.castSucc) ≤ r / 8) := by
  obtain ⟨r_K, hr_K_pos, hr_K_sub⟩ := exists_closedBall_subset_of_isCompact hK hG_open hKG
  obtain ⟨F, hF_cov⟩ := hK.elim_nhds_subcover' (fun y _ ↦ ball y (r_K / 2))
    (fun y _ ↦ ball_mem_nhds y (half_pos hr_K_pos))
  have hpl : ∀ y : K, PLReachable G p₀ y.1 := fun y ↦
    plReachable_of_isConnected hG_open hG_conn hp₀ y.1 (hKG y.2)
  choose! m_fn v_fn hv0 hvl hvseg using hpl
  let C : Set E := {p₀} ∪ ⋃ y ∈ F, ⋃ i : Fin (m_fn y),
    segment ℝ (v_fn y i.castSucc) (v_fn y i.succ)
  have hC_comp : IsCompact C :=
    isCompact_singleton.union (F.isCompact_biUnion fun y _ ↦
      isCompact_iUnion fun i ↦ isCompact_segment _ _)
  have hC_sub : C ⊆ G := by
    rintro z (rfl | hz)
    · exact hp₀
    · obtain ⟨y, _, hz1⟩ := mem_iUnion₂.mp hz
      obtain ⟨i, hz2⟩ := mem_iUnion.mp hz1
      exact hvseg y i hz2
  obtain ⟨r_C, hr_C_pos, hr_C_sub⟩ := exists_closedBall_subset_of_isCompact hC_comp hG_open hC_sub
  let r : ℝ := min r_C (r_K / 2)
  have hr_pos : 0 < r := lt_min hr_C_pos (half_pos hr_K_pos)
  have hr_C : r ≤ r_C := min_le_left _ _
  have hr_K : r ≤ r_K / 2 := min_le_right _ _
  have hp₀_cb : closedBall p₀ r ⊆ G :=
    (closedBall_subset_closedBall hr_C).trans (hr_C_sub p₀ (Or.inl rfl))
  -- Subdivide each path from `p₀` to `y ∈ F`.
  have hsub_F : ∀ y : K, y ∈ F →
      ∃ (L : ℕ) (pts : Fin (L + 1) → E),
        pts 0 = p₀ ∧ pts (Fin.last L) = y.1 ∧
        (∀ i, closedBall (pts i) r ⊆ G) ∧
        (∀ i : Fin L, dist (pts i.succ) (pts i.castSucc) ≤ r / 8) := fun y hyF ↦ by
    refine exists_subdivided_pl_path (hv0 y) (hvl y) hr_pos (fun i z hz ↦ ?_) hp₀_cb
    have hzC : z ∈ C := Or.inr (mem_iUnion₂.mpr ⟨y, hyF, mem_iUnion.mpr ⟨i, hz⟩⟩)
    exact (closedBall_subset_closedBall hr_C).trans (hr_C_sub z hzC)
  choose! L_fn pts_fn hpts0 hptsl hptsG hptss using hsub_F
  let M_tail : ℕ := Nat.ceil ((r_K / 2) / (r / 8)) + 1
  let N : ℕ := F.sup L_fn + M_tail
  refine ⟨r, N, hr_pos, hp₀_cb, fun x hxK ↦ ?_⟩
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF_cov hxK)
  have hdist_xy : dist y.1 x < r_K / 2 := by rw [dist_comm]; exact mem_ball.mp hxy
  -- Tail segment `[y.1, x]` subdivided into `M_tail` steps.
  have hM_pos : (0 : ℝ) < M_tail := by positivity
  let p_tail : Fin (M_tail + 1) → E := fun i ↦
    (1 - (i.1 : ℝ) / (M_tail : ℝ)) • y.1 + ((i.1 : ℝ) / (M_tail : ℝ)) • x
  have hp_tail0 : p_tail 0 = y.1 := by simp [p_tail]
  have hp_taill : p_tail (Fin.last M_tail) = x := by simp [p_tail, hM_pos.ne']
  have hp_tailG : ∀ i, closedBall (p_tail i) r ⊆ G := fun i w hw ↦ by
    have hi_le : (i.1 : ℝ) / (M_tail : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2))
    have hpt_dist : dist (p_tail i) y.1 < r_K / 2 := by
      have hdiff : p_tail i - y.1 = ((i.1 : ℝ) / (M_tail : ℝ)) • (x - y.1) := by
        dsimp only [p_tail]; rw [smul_sub, sub_smul, one_smul]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ← dist_eq_norm, dist_comm]
      have hle : ((i.1 : ℝ) / (M_tail : ℝ)) * dist y.1 x ≤ 1 * dist y.1 x :=
        mul_le_mul_of_nonneg_right hi_le dist_nonneg
      linarith
    have hw_y : w ∈ closedBall y.1 r_K := by
      rw [mem_closedBall]
      have h1 : dist w (p_tail i) ≤ r := mem_closedBall.mp hw
      linarith [dist_triangle w (p_tail i) y.1]
    exact hr_K_sub y.1 y.2 hw_y
  have hp_tails : ∀ i : Fin M_tail, dist (p_tail i.succ) (p_tail i.castSucc) ≤ r / 8 := fun i ↦ by
    have hdiff : p_tail i.succ - p_tail i.castSucc = ((1 : ℝ) / (M_tail : ℝ)) • (x - y.1) := by
      dsimp only [p_tail, Fin.val_succ, Fin.val_castSucc]; push_cast
      rw [smul_sub, sub_smul, sub_smul, one_smul]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, dist_comm]
    have hceil : (r_K / 2) / (r / 8) ≤ M_tail := by
      have : (r_K / 2) / (r / 8) ≤ Nat.ceil ((r_K / 2) / (r / 8)) := Nat.le_ceil _
      dsimp only [M_tail]; push_cast; linarith
    have hmul : r_K / 2 ≤ (M_tail : ℝ) * (r / 8) := (div_le_iff₀ (by positivity)).mp hceil
    rw [one_div, inv_mul_le_iff₀ hM_pos]
    linarith
  obtain ⟨p_cat, hc0, hcl, hcG, hcs⟩ :=
    exists_concat_chain (P := fun z ↦ closedBall z r ⊆ G)
      (hpts0 y hyF) (hptsl y hyF) hp_tail0 hp_taill (hptss y hyF) hp_tails
      (hptsG y hyF) hp_tailG
  have hle_N : L_fn y + M_tail ≤ N := Nat.add_le_add_right (Finset.le_sup hyF) M_tail
  exact exists_padded_chain (P := fun z ↦ closedBall z r ⊆ G) (by positivity) hle_N hc0 hcl hcs hcG

end BallChainConnectivity

end TauCeti.PDE

end
