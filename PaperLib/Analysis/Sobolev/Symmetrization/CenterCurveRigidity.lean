/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Symmetrization.EccentricShellEnergy

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Center-Curve Rigidity for Sobolev Functions with Spherical Superlevel Sets

This module proves that if a `W_0^{1,p}(Ω)` function (`n ≥ 2`, `1 < p < ∞`) has nested spherical
superlevel sets `{u > v(r)} =_{a.e.} B(c(r), r)` along a `1`-Lipschitz center curve `c` on an
interval `(rM, Rpos)` where `v' < 0` almost everywhere, and its Dirichlet `p`-energy is bounded by
the radial symmetrized energy `n ω_n ∫_{rM}^{Rpos} r^{n-1} |v'(r)|^p dr`, then the center curve
`c` is constant on `(rM, Rpos)`. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.SobolevSymmetrization.centerCurve_const_of_eccentric_energy_le`: constancy of a
  `1`-Lipschitz superlevel ball-center curve under radial symmetrized energy control.

## References

* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*, J. Reine Angew.
  Math. **384** (1988), 153–179.
-/

public section

noncomputable section

namespace PaperLib.SobolevSymmetrization

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti
open scoped ENNReal InnerProductSpace NNReal Pointwise

section CenterCurveRigidity

private lemma clamped_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    max a (min x b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma monotone_clamped {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    Monotone fun x : ℝ ↦ f (max a (min x b)) := fun _ _ hxy ↦
  hf (clamped_mem_Icc hab _) (clamped_mem_Icc hab _)
    (max_le_max_left a (min_le_min_right b hxy))

private lemma eventuallyEq_clamped_nhds {X : Type*} (f : ℝ → X) {a b x : ℝ}
    (hx : x ∈ Ioo a b) :
    (fun y : ℝ ↦ f (max a (min y b))) =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp [min_eq_left hy.2.le, max_eq_right hy.1.le]

private lemma monotoneOn_ae_hasDerivAt_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b), HasDerivAt f (deriv f x) x ∧ 0 ≤ deriv f x := by
  have hg := monotone_clamped hf hab
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg.ae_hasDerivAt] with x hx_deriv hx_mem
  have h_eq : (fun y ↦ f (max a (min y b))) =ᶠ[𝓝 x] f := eventuallyEq_clamped_nhds f hx_mem
  have hx_f : HasDerivAt f (hg.stieltjesFunction.measure.rnDeriv volume x).toReal x :=
    hx_deriv.congr_of_eventuallyEq h_eq.symm
  have hnn : 0 ≤ deriv f x := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx_mem.1 hx_mem.2)]
    exact hf.derivWithin_nonneg
  refine ⟨?_, hnn⟩
  rw [hx_f.deriv]
  exact hx_f

private lemma monotoneOn_setLIntegral_ofReal_deriv_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (deriv f x) ∂volume ≤ ENNReal.ofReal (f b - f a) := by
  let g : ℝ → ℝ := fun x ↦ f (max a (min x b))
  have hg : Monotone g := monotone_clamped hf hab
  have hae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ENNReal.ofReal (deriv f x) =
        ENNReal.ofReal (hg.stieltjesFunction.measure.rnDeriv volume x).toReal := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg.ae_hasDerivAt] with x hx_deriv hx_mem
    have h_eq : g =ᶠ[𝓝 x] f := eventuallyEq_clamped_nhds f hx_mem
    rw [h_eq.symm.deriv_eq, hx_deriv.deriv]
  have hga : f a ≤ hg.stieltjesFunction a := by
    have h_eq_a : g a = f a := by dsimp [g]; rw [min_eq_left hab, max_self]
    rw [← h_eq_a, hg.stieltjesFunction_eq]
    exact hg.le_rightLim le_rfl
  have hgb : Function.leftLim hg.stieltjesFunction b ≤ f b := by
    refine (hg.stieltjesFunction.mono.leftLim_le le_rfl).trans ?_
    rw [hg.stieltjesFunction_eq]
    refine le_of_tendsto (hg.tendsto_rightLim b) (Eventually.of_forall fun y ↦ ?_)
    exact hf (clamped_mem_Icc hab y) ⟨hab, le_rfl⟩ (max_le hab (min_le_right y b))
  calc ∫⁻ x in Ioo a b, ENNReal.ofReal (deriv f x) ∂volume
      = ∫⁻ x in Ioo a b,
          ENNReal.ofReal (hg.stieltjesFunction.measure.rnDeriv volume x).toReal ∂volume :=
        lintegral_congr_ae hae
    _ ≤ ∫⁻ x in Ioo a b, hg.stieltjesFunction.measure.rnDeriv volume x ∂volume :=
        lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
    _ ≤ hg.stieltjesFunction.measure (Ioo a b) :=
        Measure.setLIntegral_rnDeriv_le (Ioo a b)
    _ = ENNReal.ofReal (Function.leftLim hg.stieltjesFunction b - hg.stieltjesFunction a) :=
        hg.stieltjesFunction.measure_Ioo
    _ ≤ ENNReal.ofReal (f b - f a) :=
        ENNReal.ofReal_le_ofReal (sub_le_sub hgb hga)

private lemma lipschitzOnWith_one_ae_hasDerivAt_Ioo {n : ℕ}
    {rM Rpos : ℝ} (hrM_lt : rM < Rpos)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc_lip : LipschitzOnWith 1 c (Ioo rM Rpos)) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioo rM Rpos), HasDerivAt c (deriv c r) r ∧ ‖deriv c r‖ ≤ 1 := by
  let a : ℕ → ℝ := fun k ↦ rM + (Rpos - rM) / ((k : ℝ) + 3)
  let b : ℕ → ℝ := fun k ↦ Rpos - (Rpos - rM) / ((k : ℝ) + 3)
  have hlen : 0 < Rpos - rM := sub_pos.mpr hrM_lt
  have hab : ∀ k, rM < a k ∧ a k < b k ∧ b k < Rpos := fun k ↦ by
    have hpos : 0 < (Rpos - rM) / ((k : ℝ) + 3) := div_pos hlen (by positivity)
    have hthird : 2 * ((Rpos - rM) / ((k : ℝ) + 3)) < Rpos - rM := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact ⟨by dsimp [a]; linarith, by dsimp [a, b]; linarith, by dsimp [b]; linarith⟩
  have hsub_k : ∀ k, ∀ᵐ r : ℝ ∂volume, r ∈ Ioo (a k) (b k) → DifferentiableAt ℝ c r := by
    intro k
    have hIcc : Icc (a k) (b k) ⊆ Ioo rM Rpos := fun x hx ↦
      ⟨(hab k).1.trans_le hx.1, hx.2.trans_lt (hab k).2.2⟩
    let ck : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ c (max (a k) (min x (b k)))
    have hclamp_lip : LipschitzWith 1 (fun x : ℝ ↦ max (a k) (min x (b k))) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      have h1 :
          |max (a k) (min x (b k)) - max (a k) (min y (b k))| ≤ |min x (b k) - min y (b k)| := by
        rw [max_comm (a k), max_comm (a k)]
        exact abs_max_sub_max_le_abs _ _ _
      have h2 : |min x (b k) - min y (b k)| ≤ |x - y| := by
        rw [abs_le]
        constructor <;> rcases le_total x (b k) with hx | hx <;>
          rcases le_total y (b k) with hy | hy <;>
          simp only [min_eq_left, min_eq_right, hx, hy] <;>
          linarith [le_abs_self (x - y), neg_le_abs (x - y)]
      exact h1.trans h2
    have hck_lip : LipschitzWith 1 ck := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      have hx := clamped_mem_Icc (hab k).2.1.le x
      have hy := clamped_mem_Icc (hab k).2.1.le y
      have h1 := hc_lip.dist_le_mul _ (hIcc hx) _ (hIcc hy)
      have h2 := hclamp_lip.dist_le_mul x y
      simp only [NNReal.coe_one, one_mul] at h1 h2 ⊢
      exact h1.trans h2
    filter_upwards [hck_lip.ae_differentiableAt (μ := volume)] with r hr hrmem
    exact hr.congr_of_eventuallyEq (eventuallyEq_clamped_nhds c hrmem).symm
  have hall : ∀ᵐ r : ℝ ∂volume, ∀ k : ℕ, r ∈ Ioo (a k) (b k) → DifferentiableAt ℝ c r :=
    ae_all_iff.mpr hsub_k
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hall] with r hr hrmem
  have hk_ex : ∃ k : ℕ, r ∈ Ioo (a k) (b k) := by
    have hgap : 0 < min (r - rM) (Rpos - r) := lt_min (sub_pos.mpr hrmem.1) (sub_pos.mpr hrmem.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((Rpos - rM) / min (r - rM) (Rpos - r))
    refine ⟨k, ?_, ?_⟩
    · dsimp [a]
      have hlt : (Rpos - rM) / ((k : ℝ) + 3) < min (r - rM) (Rpos - r) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (Rpos - rM) < (k : ℝ) * min (r - rM) (Rpos - r) := (div_lt_iff₀ hgap).mp hk
        nlinarith
      linarith [min_le_left (r - rM) (Rpos - r)]
    · dsimp [b]
      have hlt : (Rpos - rM) / ((k : ℝ) + 3) < min (r - rM) (Rpos - r) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (Rpos - rM) < (k : ℝ) * min (r - rM) (Rpos - r) := (div_lt_iff₀ hgap).mp hk
        nlinarith
      linarith [min_le_right (r - rM) (Rpos - r)]
  obtain ⟨k, hkr⟩ := hk_ex
  have hdiff : DifferentiableAt ℝ c r := hr k hkr
  refine ⟨hdiff.hasDerivAt, ?_⟩
  have hsub0 : Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun x (hx : 0 < x) ↦ hx.ne'
  have hslope : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (c (r + h) - c r)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv c r‖) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt).norm.mono_left
      (nhdsWithin_mono 0 hsub0)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hrmem.2)] with h hh
  have hrh : r + h ∈ Ioo rM Rpos := ⟨by linarith [hrmem.1, hh.1], by linarith [hh.2]⟩
  have hdist := hc_lip.dist_le_mul (r + h) hrh r hrmem
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] at hdist
  rw [Real.norm_of_nonneg hh.1.le] at hdist
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh.1]
  calc h⁻¹ * ‖c (r + h) - c r‖ ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh.1.le)
    _ = 1 := inv_mul_cancel₀ hh.1.ne'

private lemma eccentric_pointwise_deriv_bound {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω p)
    {rM Rpos : ℝ} (hrM_nn : 0 ≤ rM)
    {v g' F : ℝ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_anti : AntitoneOn v (Ioo rM Rpos))
    (hc_lip : LipschitzOnWith 1 c (Ioo rM Rpos))
    (hu_ball : ∀ r ∈ Ioo rM Rpos,
      {x : EuclideanSpace ℝ (Fin n) |
        v r < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball (c r) r)
    (hF_diff : ∀ r₁ ∈ Ioo rM Rpos, ∀ r₂ ∈ Ioo rM Rpos, r₁ < r₂ →
      F r₂ - F r₁ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
        (Metric.ball (c r₂) r₂ \ Metric.ball (c r₁) r₁),
          ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal)
    {r : ℝ} (hr : r ∈ Ioo rM Rpos)
    (hv_deriv : HasDerivAt v (g' r) r) (hg_neg : g' r < 0)
    (hF_deriv : HasDerivAt F (deriv F r) r)
    (hc_deriv : HasDerivAt c (deriv c r) r) :
    ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ p.toReal) *
        ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (p.toReal - 1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ≤
      ENNReal.ofReal (deriv F r) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure E).toSphere
  let q := p.toReal
  have hq : 1 < q := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hr_pos : 0 < r := hrM_nn.trans_lt hr.1
  let hseq : ℕ → ℝ := fun k ↦ (Rpos - r) / ((k : ℝ) + 2)
  have hh_pos : ∀ k, 0 < hseq k := fun k ↦ div_pos (sub_pos.mpr hr.2) (by positivity)
  have hrh_mem : ∀ k, r + hseq k ∈ Ioo rM Rpos := fun k ↦ by
    refine ⟨hr.1.trans (lt_add_of_pos_right r (hh_pos k)), ?_⟩
    dsimp [hseq]
    have hlt : (Rpos - r) / ((k : ℝ) + 2) < Rpos - r := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.mpr hr.2]
    linarith
  have hh_lim : Tendsto hseq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ hh_pos k⟩
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [hseq, div_eq_mul_inv] using h1.const_mul (Rpos - r)
  let G : ℕ → Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun k θ ↦
    ENNReal.ofReal (r ^ (n - 1) * ((v r - v (r + hseq k)) / hseq k) ^ q) *
      (ENNReal.ofReal
        ((rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r) / hseq k))⁻¹ ^ (q - 1)
  have hG_meas : ∀ k, AEMeasurable (G k) μS := fun k ↦ by
    have hray_cont : Continuous fun θ : Metric.sphere (0 : E) 1 ↦
        rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 := by
      have hfun : (fun θ : Metric.sphere (0 : E) 1 ↦
            rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1) =
          fun θ ↦ ⟪c (r + hseq k) - c r, θ.1⟫_ℝ +
            Real.sqrt ((r + hseq k) ^ 2 - ‖c (r + hseq k) - c r‖ ^ 2 +
              ⟪c (r + hseq k) - c r, θ.1⟫_ℝ ^ 2) := by
        funext θ; exact rayExitRadius_def _ _ _
      rw [hfun]
      have hin : Continuous fun θ : Metric.sphere (0 : E) 1 ↦
          ⟪c (r + hseq k) - c r, θ.1⟫_ℝ :=
        continuous_const.inner continuous_subtype_val
      exact hin.add (Real.continuous_sqrt.comp (continuous_const.add (hin.pow 2)))
    exact (measurable_const.mul
      (((ENNReal.continuous_rpow_const.comp continuous_inv).comp
        (ENNReal.continuous_ofReal.comp
          ((hray_cont.sub continuous_const).div_const (hseq k)))).measurable)).aemeasurable
  have hsub0 : Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun x (hx : 0 < x) ↦ hx.ne'
  have hv_slope : Tendsto (fun k ↦ (v r - v (r + hseq k)) / hseq k) atTop (𝓝 |g' r|) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hv_deriv).mono_left
      (nhdsWithin_mono 0 hsub0)
    have hs' := hs.comp hh_lim
    have hneg := hs'.neg
    rw [abs_of_neg hg_neg]
    refine hneg.congr fun k ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  have hcoeff_lim : Tendsto
      (fun k ↦ ENNReal.ofReal (r ^ (n - 1) * ((v r - v (r + hseq k)) / hseq k) ^ q))
      atTop (𝓝 (ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q))) := by
    have h1 : Tendsto (fun k ↦ r ^ (n - 1) * ((v r - v (r + hseq k)) / hseq k) ^ q)
        atTop (𝓝 (r ^ (n - 1) * |g' r| ^ q)) :=
      ((Real.continuous_rpow_const hq_pos.le).tendsto _ |>.comp hv_slope).const_mul _
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  have hcoeff_ne0 : ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      (mul_pos (pow_pos hr_pos _) (Real.rpow_pos_of_pos (abs_pos.mpr hg_neg.ne) _))).ne'
  have hG_pt : ∀ θ : Metric.sphere (0 : E) 1,
      Tendsto (fun k ↦ G k θ) atTop
        (𝓝 (ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) *
          (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1))) := by
    intro θ
    have hray_lim : Tendsto (fun k ↦
        (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r) / hseq k)
        atTop (𝓝 (1 + ⟪deriv c r, θ.1⟫_ℝ)) :=
      (tendsto_rayExitRadius_sub_div hr_pos hc_deriv).comp hh_lim
    have hinv_lim : Tendsto (fun k ↦
        (ENNReal.ofReal
          ((rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r) / hseq k))⁻¹ ^ (q - 1))
        atTop (𝓝 ((ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1))) :=
      ((ENNReal.continuous_rpow_const.comp continuous_inv).comp ENNReal.continuous_ofReal).tendsto _
        |>.comp hray_lim
    exact ENNReal.Tendsto.mul hcoeff_lim (Or.inl hcoeff_ne0) hinv_lim (Or.inr ENNReal.ofReal_ne_top)
  have hstep_le : ∀ k, ∫⁻ θ, G k θ ∂μS ≤ ENNReal.ofReal ((F (r + hseq k) - F r) / hseq k) := by
    intro k
    have hh : 0 < hseq k := hh_pos k
    have hrh : r + hseq k ∈ Ioo rM Rpos := hrh_mem k
    have hsep : ‖c (r + hseq k) - c r‖ ≤ (r + hseq k) - r := by
      have hd := hc_lip.dist_le_mul (r + hseq k) hrh r hr
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
        Real.norm_of_nonneg hh.le] at hd ⊢
      exact hd
    have hv_le : v (r + hseq k) ≤ v r := hv_anti hr hrh (lt_add_of_pos_right r hh).le
    have hecc := eccentric_shell_energy_lower_bound hn hp1 hp_top u hr_pos
      (lt_add_of_pos_right r hh) hsep hv_le (hu_ball r hr) (hu_ball (r + hseq k) hrh)
    rw [← hF_diff r hr (r + hseq k) hrh (lt_add_of_pos_right r hh)] at hecc
    have hG_eq : ∀ θ : Metric.sphere (0 : E) 1, G k θ =
        (ENNReal.ofReal (hseq k))⁻¹ *
          (ENNReal.ofReal (r ^ (n - 1) * (v r - v (r + hseq k)) ^ q) *
            (ENNReal.ofReal (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r))⁻¹ ^
              (q - 1)) := by
      intro θ
      dsimp only [G]
      have hdiv_rpow : ENNReal.ofReal (r ^ (n - 1) * ((v r - v (r + hseq k)) / hseq k) ^ q) =
          ENNReal.ofReal (r ^ (n - 1) * (v r - v (r + hseq k)) ^ q) *
            (ENNReal.ofReal (hseq k))⁻¹ ^ q := by
        rw [Real.div_rpow (sub_nonneg.mpr hv_le) hh.le, ← mul_div_assoc, div_eq_mul_inv,
          ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr_pos.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hv_le) _)),
          ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hh _),
          ← ENNReal.ofReal_rpow_of_pos hh, ENNReal.inv_rpow]
      have hray_rpow :
          (ENNReal.ofReal
            ((rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r) / hseq k))⁻¹ ^
              (q - 1) =
          (ENNReal.ofReal
            (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r))⁻¹ ^ (q - 1) *
            (ENNReal.ofReal (hseq k)) ^ (q - 1) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr hh.le),
          ENNReal.ofReal_inv_of_pos hh,
          ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne'))
            (Or.inr (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)),
          inv_inv, ENNReal.mul_rpow_of_nonneg _ _ hq1_pos.le]
      have hcomb : (ENNReal.ofReal (hseq k))⁻¹ ^ q * (ENNReal.ofReal (hseq k)) ^ (q - 1) =
          (ENNReal.ofReal (hseq k))⁻¹ := by
        rw [ENNReal.inv_rpow,
          ← ENNReal.rpow_neg (ENNReal.ofReal (hseq k)) q,
          ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top,
          show -q + (q - 1) = -1 by ring, ENNReal.rpow_neg_one]
      rw [hdiv_rpow, hray_rpow]
      calc ENNReal.ofReal (r ^ (n - 1) * (v r - v (r + hseq k)) ^ q) *
              (ENNReal.ofReal (hseq k))⁻¹ ^ q *
            ((ENNReal.ofReal
              (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r))⁻¹ ^ (q - 1) *
              (ENNReal.ofReal (hseq k)) ^ (q - 1))
          = ((ENNReal.ofReal (hseq k))⁻¹ ^ q * (ENNReal.ofReal (hseq k)) ^ (q - 1)) *
            (ENNReal.ofReal (r ^ (n - 1) * (v r - v (r + hseq k)) ^ q) *
              (ENNReal.ofReal
                (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r))⁻¹ ^ (q - 1)) := by
            ring
        _ = (ENNReal.ofReal (hseq k))⁻¹ *
            (ENNReal.ofReal (r ^ (n - 1) * (v r - v (r + hseq k)) ^ q) *
              (ENNReal.ofReal
                (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r))⁻¹ ^ (q - 1)) := by
            rw [hcomb]
    have hpull : ∫⁻ θ, G k θ ∂μS =
        (ENNReal.ofReal (hseq k))⁻¹ *
          (ENNReal.ofReal (r ^ (n - 1) * (v r - v (r + hseq k)) ^ q) *
            ∫⁻ θ, (ENNReal.ofReal
              (rayExitRadius (c (r + hseq k) - c r) (r + hseq k) θ.1 - r))⁻¹ ^ (q - 1) ∂μS) := by
      simp_rw [hG_eq]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne'),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hpull, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),
      ENNReal.ofReal_inv_of_pos hh]
    exact mul_le_mul_right hecc _
  have hF_lim : Tendsto (fun k ↦ ENNReal.ofReal ((F (r + hseq k) - F r) / hseq k))
      atTop (𝓝 (ENNReal.ofReal (deriv F r))) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hF_deriv).mono_left
      (nhdsWithin_mono 0 hsub0)
    have hs' : Tendsto (fun k ↦ (F (r + hseq k) - F r) / hseq k) atTop (𝓝 (deriv F r)) :=
      (hs.comp hh_lim).congr fun k ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hs'
  have hLHS_le : ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) *
      ∫⁻ θ : Metric.sphere (0 : E) 1,
        (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1) ∂μS ≤
      liminf (fun k ↦ ∫⁻ θ, G k θ ∂μS) atTop := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hlim_eq : (fun θ : Metric.sphere (0 : E) 1 ↦
        ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) *
          (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1)) =
        fun θ ↦ liminf (fun k ↦ G k θ) atTop := by
      funext θ; exact (hG_pt θ).liminf_eq.symm
    rw [hlim_eq]
    exact lintegral_liminf_le' hG_meas
  calc ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) *
        ∫⁻ θ : Metric.sphere (0 : E) 1,
          (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1) ∂μS
      ≤ liminf (fun k ↦ ∫⁻ θ, G k θ ∂μS) atTop := hLHS_le
    _ ≤ liminf (fun k ↦ ENNReal.ofReal ((F (r + hseq k) - F r) / hseq k)) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep_le)
    _ = ENNReal.ofReal (deriv F r) := hF_lim.liminf_eq

/-- **Center-curve rigidity under eccentric-shell energy control**: if `u ∈ W_0^{1,p}(Ω)`
(`n ≥ 2`, `1 < p < ∞`) has spherical superlevel sets `{u > v(r)} =_{a.e.} B(c(r), r)` along a
`1`-Lipschitz center curve `c` on `(rM, Rpos)` with `v' < 0` a.e. and total Dirichlet `p`-energy at
most `n ω_n ∫_{rM}^{Rpos} r^{n-1} |v'(r)|^p dr`, then `c` is constant on `(rM, Rpos)`. -/
theorem centerCurve_const_of_eccentric_energy_le {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω p)
    {rM Rpos : ℝ} (hrM_nn : 0 ≤ rM) (hrM_lt : rM < Rpos)
    {v g' : ℝ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv_anti : AntitoneOn v (Ioo rM Rpos))
    (hderiv_neg : ∀ᵐ r ∂volume.restrict (Ioo rM Rpos), HasDerivAt v (g' r) r ∧ g' r < 0)
    (hpow_int : IntegrableOn (fun r ↦ r ^ (n - 1) * |g' r| ^ p.toReal) (Ioo rM Rpos) volume)
    (hc_lip : LipschitzOnWith 1 c (Ioo rM Rpos))
    (hu_ball : ∀ r ∈ Ioo rM Rpos,
      {x : EuclideanSpace ℝ (Fin n) |
        v r < (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
          (W1p.value (u : W1p volume Ω p)) x} =ᵐ[volume] Metric.ball (c r) r)
    (henergy : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ p.toReal) ≤
      (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ p.toReal) :
    ∃ c₀ : EuclideanSpace ℝ (Fin n), ∀ r ∈ Ioo rM Rpos, c r = c₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  let μS := μ.toSphere
  let q := p.toReal
  have hq : 1 < q := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < q := by linarith
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let gradPow : E → ℝ := fun x ↦ ‖W1p.gradient (u : W1p volume Ω p) x‖ ^ q
  have hgrad_int : IntegrableOn gradPow (Ω : Set E) μ :=
    (Lp.memLp _).integrable_norm_rpow hp0 hp_top
  have hgrad_nn : ∀ x, 0 ≤ gradPow x := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let F : ℝ → ℝ := fun r ↦
    if r ≤ rM then 0
    else if r < Rpos then ∫ x in (Ω : Set E) ∩ Metric.ball (c r) r, gradPow x ∂μ
    else ∫ x in (Ω : Set E), gradPow x ∂μ
  have hball_sub : ∀ r₁ ∈ Ioo rM Rpos, ∀ r₂ ∈ Ioo rM Rpos, r₁ ≤ r₂ →
      Metric.ball (c r₁) r₁ ⊆ Metric.ball (c r₂) r₂ := by
    intro r₁ hr₁ r₂ hr₂ h12 x hx
    rw [Metric.mem_ball] at hx ⊢
    have hd := hc_lip.dist_le_mul r₁ hr₁ r₂ hr₂
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h12)] at hd
    calc dist x (c r₂) ≤ dist x (c r₁) + dist (c r₁) (c r₂) := dist_triangle _ _ _
      _ < r₁ + (r₂ - r₁) := by linarith
      _ = r₂ := by ring
  have hF_mono : MonotoneOn F (Icc rM Rpos) := by
    intro r₁ hr₁ r₂ hr₂ h12
    by_cases h1M : r₁ ≤ rM
    · have hF1 : F r₁ = 0 := by simp [F, h1M]
      rw [hF1]
      dsimp only [F]
      split_ifs
      · exact le_rfl
      · exact setIntegral_nonneg (Ω.isOpen.measurableSet.inter Metric.isOpen_ball.measurableSet)
          fun x _ ↦ hgrad_nn x
      · exact setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦ hgrad_nn x
    · push Not at h1M
      have h2M : ¬ r₂ ≤ rM := not_le.mpr (h1M.trans_le h12)
      by_cases h2R : r₂ < Rpos
      · have h1R : r₁ < Rpos := h12.trans_lt h2R
        simp only [F, not_le.mpr h1M, h2M, h1R, h2R, ↓reduceIte]
        refine setIntegral_mono_set (hgrad_int.mono_set Set.inter_subset_left)
          (Eventually.of_forall hgrad_nn) ?_
        exact Eventually.of_forall (Set.inter_subset_inter_right _
          (hball_sub r₁ ⟨h1M, h1R⟩ r₂ ⟨h1M.trans_le h12, h2R⟩ h12))
      · by_cases h1R : r₁ < Rpos
        · simp only [F, not_le.mpr h1M, h2M, h1R, h2R, ↓reduceIte]
          exact setIntegral_mono_set hgrad_int (Eventually.of_forall hgrad_nn)
            (Eventually.of_forall Set.inter_subset_left)
        · simp only [F, not_le.mpr h1M, h2M, h1R, h2R, ↓reduceIte, le_rfl]
  have hF_rM : F rM = 0 := by simp [F]
  have hF_Rpos : F Rpos = ∫ x in (Ω : Set E), gradPow x ∂μ := by
    simp [F, not_le.mpr hrM_lt]
  have hF_diff : ∀ r₁ ∈ Ioo rM Rpos, ∀ r₂ ∈ Ioo rM Rpos, r₁ < r₂ →
      F r₂ - F r₁ = ∫ x in (Ω : Set E) ∩ (Metric.ball (c r₂) r₂ \ Metric.ball (c r₁) r₁),
        gradPow x ∂μ := by
    intro r₁ hr₁ r₂ hr₂ h12
    simp only [F, not_le.mpr hr₁.1, not_le.mpr hr₂.1, hr₁.2, hr₂.2, ↓reduceIte]
    have hsub : (Ω : Set E) ∩ Metric.ball (c r₁) r₁ ⊆ (Ω : Set E) ∩ Metric.ball (c r₂) r₂ :=
      Set.inter_subset_inter_right _ (hball_sub r₁ hr₁ r₂ hr₂ h12.le)
    have hunion : ((Ω : Set E) ∩ Metric.ball (c r₁) r₁) ∪
        ((Ω : Set E) ∩ (Metric.ball (c r₂) r₂ \ Metric.ball (c r₁) r₁)) =
        (Ω : Set E) ∩ Metric.ball (c r₂) r₂ := by
      ext x
      simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro (⟨hΩ, h1⟩ | ⟨hΩ, h2, _⟩)
        · exact ⟨hΩ, hball_sub r₁ hr₁ r₂ hr₂ h12.le h1⟩
        · exact ⟨hΩ, h2⟩
      · rintro ⟨hΩ, h2⟩
        by_cases h1 : x ∈ Metric.ball (c r₁) r₁
        · exact Or.inl ⟨hΩ, h1⟩
        · exact Or.inr ⟨hΩ, h2, h1⟩
    have hdisj : Disjoint ((Ω : Set E) ∩ Metric.ball (c r₁) r₁)
        ((Ω : Set E) ∩ (Metric.ball (c r₂) r₂ \ Metric.ball (c r₁) r₁)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2.2 hx1.2
    have hmeas_sdiff :
        MeasurableSet ((Ω : Set E) ∩ (Metric.ball (c r₂) r₂ \ Metric.ball (c r₁) r₁)) :=
      Ω.isOpen.measurableSet.inter
        (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
    have hadd := setIntegral_union hdisj hmeas_sdiff
      (hgrad_int.mono_set Set.inter_subset_left) (hgrad_int.mono_set Set.inter_subset_left)
    rw [hunion] at hadd
    linarith
  have hF_ae := monotoneOn_ae_hasDerivAt_Ioo hF_mono hrM_lt.le
  have hc_ae := lipschitzOnWith_one_ae_hasDerivAt_Ioo hrM_lt hc_lip
  have hpt_bound : ∀ᵐ r ∂volume.restrict (Ioo rM Rpos),
      ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) *
          ∫⁻ θ : Metric.sphere (0 : E) 1,
            (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1) ∂μS ≤
        ENNReal.ofReal (deriv F r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv_neg, hF_ae, hc_ae] with
      r hr ⟨hv_d, hg_neg⟩ ⟨hF_d, _⟩ ⟨hc_d, _⟩
    exact eccentric_pointwise_deriv_bound hn hp1 hp_top u hrM_nn hv_anti hc_lip hu_ball
      hF_diff hr hv_d hg_neg hF_d hc_d
  have hle_ae : ∀ᵐ r ∂volume.restrict (Ioo rM Rpos),
      μS Set.univ * ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ≤ ENNReal.ofReal (deriv F r) := by
    filter_upwards [hpt_bound, hc_ae] with r hbound ⟨_, hnorm⟩
    calc μS Set.univ * ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q)
        = ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) * μS Set.univ := mul_comm _ _
      _ ≤ ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) *
            ∫⁻ θ : Metric.sphere (0 : E) 1,
              (ENNReal.ofReal (1 + ⟪deriv c r, θ.1⟫_ℝ))⁻¹ ^ (q - 1) ∂μS :=
          mul_le_mul_right (toSphere_le_lintegral_one_add_inner_rpow hp1 hp_top hnorm) _
      _ ≤ ENNReal.ofReal (deriv F r) := hbound
  have hμS_eq : μS Set.univ = ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E) 1)) := by
    rw [Measure.toSphere_apply_univ μ, finrank_euclideanSpace_fin, Measure.real_def,
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hpow_nn_ae : ∀ᵐ r ∂volume.restrict (Ioo rM Rpos), 0 ≤ r ^ (n - 1) * |g' r| ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (pow_nonneg (hrM_nn.trans_lt hr.1).le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hLHS_lint : ∫⁻ r in Ioo rM Rpos,
      μS Set.univ * ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ∂volume =
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E) 1) *
        ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ q) := by
    rw [lintegral_const_mul' _ _ (measure_lt_top μS Set.univ).ne, hμS_eq,
      ← ofReal_integral_eq_lintegral_ofReal hpow_int hpow_nn_ae,
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)]
  have hRHS_le_LHS : ∫⁻ r in Ioo rM Rpos, ENNReal.ofReal (deriv F r) ∂volume ≤
      ∫⁻ r in Ioo rM Rpos, μS Set.univ * ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ∂volume := by
    calc ∫⁻ r in Ioo rM Rpos, ENNReal.ofReal (deriv F r) ∂volume
        ≤ ENNReal.ofReal (F Rpos - F rM) :=
          monotoneOn_setLIntegral_ofReal_deriv_le hF_mono hrM_lt.le
      _ = ENNReal.ofReal (∫ x in (Ω : Set E), gradPow x ∂μ) := by rw [hF_rM, sub_zero, hF_Rpos]
      _ ≤ ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E) 1) *
            ∫ r in Ioo rM Rpos, r ^ (n - 1) * |g' r| ^ q) := ENNReal.ofReal_le_ofReal henergy
      _ = ∫⁻ r in Ioo rM Rpos,
            μS Set.univ * ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ∂volume := hLHS_lint.symm
  have hLHS_fin : ∫⁻ r in Ioo rM Rpos,
      μS Set.univ * ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ∂volume ≠ ⊤ := by
    rw [hLHS_lint]; exact ENNReal.ofReal_ne_top
  have hderivF_aem : AEMeasurable (fun r ↦ ENNReal.ofReal (deriv F r))
      (volume.restrict (Ioo rM Rpos)) :=
    (ENNReal.continuous_ofReal.measurable.comp (measurable_deriv F)).aemeasurable
  have heq_ae := ae_eq_of_ae_le_of_lintegral_le hle_ae hLHS_fin hderivF_aem hRHS_le_LHS
  have hc_zero_ae : ∀ᵐ r ∂volume.restrict (Ioo rM Rpos), HasDerivAt c 0 r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hderiv_neg, hc_ae, hpt_bound, heq_ae] with
      r hr ⟨_, hg_neg⟩ ⟨hc_d, hnorm⟩ hbound heq
    have hcoeff_pos : 0 < r ^ (n - 1) * |g' r| ^ q :=
      mul_pos (pow_pos (hrM_nn.trans_lt hr.1) _) (Real.rpow_pos_of_pos (abs_pos.mpr hg_neg.ne) _)
    have hcoeff_ne0 : ENNReal.ofReal (r ^ (n - 1) * |g' r| ^ q) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hcoeff_pos).ne'
    have hdw0 : deriv c r = 0 := by
      by_contra hne
      have hlt := toSphere_lt_lintegral_one_add_inner_rpow hp1 hp_top hnorm hne
      have hmul_lt := ENNReal.mul_lt_mul_right hcoeff_ne0 ENNReal.ofReal_ne_top hlt
      rw [mul_comm] at heq
      rw [← heq] at hbound
      exact hmul_lt.not_ge hbound
    rwa [hdw0] at hc_d
  let r₀ : ℝ := (rM + Rpos) / 2
  have hr₀ : r₀ ∈ Ioo rM Rpos := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  refine ⟨c r₀, fun r hr ↦ ?_⟩
  have huIcc_sub : uIcc r₀ r ⊆ Ioo rM Rpos := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hr₀.1.trans_le h1, h2.trans_lt hr.2⟩
    · exact ⟨hr.1.trans_le h1, h2.trans_lt hr₀.2⟩
  have hac : AbsolutelyContinuousOnInterval c r₀ r :=
    (hc_lip.mono huIcc_sub).absolutelyContinuousOnInterval
  have hzero_uIcc : ∀ᵐ x ∂volume, x ∈ uIcc r₀ r → HasDerivAt c 0 x := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hc_zero_ae
    filter_upwards [hc_zero_ae] with x hx hmem
    exact hx (huIcc_sub hmem)
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hzero_uIcc
  rw [hC r Set.right_mem_uIcc, hC r₀ Set.left_mem_uIcc]

end CenterCurveRigidity

end PaperLib.SobolevSymmetrization
