module

public import PaperLib.Analysis.PDE.MongeAmpere.HessianSpectral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Section.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.MongeAmpere.Vitali
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Normalized Laplacian `L¹` Estimate and Markov Good Subset

This module proves the core interior `L¹` Laplacian bound and good-subset lemma for convex `C²`
solutions of `λ ≤ det D²u ≤ Λ` in the De Philippis–Figalli–Savin `W^{2,1+ε}` estimate:

* `exists_lintegral_laplacian_le_of_normalized`: `L¹` bound for `Δ v` on `{v < -t}` on any
  normalized domain `G ⊆ ball 0 1`, via 1D sublevel cutoffs and Green's first identity;
* `setLIntegral_comp_affineEquiv`: affine change of variables for `setLIntegral`;
* `exists_laplacian_integral_and_good_subset_of_convexSection`: combined `L¹` Laplacian estimate
  on `S(y, H/2)` and Markov good subset `E_S ⊆ S(y, H/2)` of fixed relative measure where
  `c₀ K(S) ≤ Δ u ≤ M₀ K(S)` for `K(S) = H * frobSq T.linear`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Normalized `L¹` Laplacian estimate via 1D sublevel cutoffs and Green's identity -/

section NormalizedL1

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

include μ in
private lemma nonpos_of_convexOn_frontier_zero {G : Set E} {v : E → ℝ}
    (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hv : ConvexOn ℝ G v)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x = 0)
    {x : E} (hx : x ∈ G) : v x ≤ 0 := by
  classical
  have h0MA : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then ((0 : ℝ) : EReal) else ⊤) ≤
      mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_const μ 0]
    exact bot_le
  exact le_of_mongeAmpereMeasure_le_of_le_frontier μ hGo hGb (convexOn_const 0 hv.1) hv
    continuousOn_const hvc h0MA (fun y hy ↦ (hfr y hy).le) hx

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Interior gradient bound for a nonpositive convex function bounded below by `-M` on a ball
`ball x d ⊆ G`. -/
private lemma norm_gradient_le_of_convexOn_ball {G : Set E} {v : E → ℝ} {x : E} {d M : ℝ}
    (hv : ConvexOn ℝ G v) (hd : 0 < d) (hM : 0 ≤ M)
    (hball : ball x d ⊆ G) (hbounds : ∀ y ∈ ball x d, -M ≤ v y ∧ v y ≤ 0)
    (hdiff : DifferentiableAt ℝ v x) : ‖∇ v x‖ ≤ 2 * M / d := by
  rcases eq_or_ne (∇ v x) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  have hgn : 0 < ‖∇ v x‖ := norm_pos_iff.2 hne
  set w : E := (d / (2 * ‖∇ v x‖)) • ∇ v x
  have hxw : x + w ∈ ball x d := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : d / (2 * ‖∇ v x‖) * ‖∇ v x‖ = d / 2 := by field_simp
    linarith
  have hsub : v x + fderiv ℝ v x w ≤ v (x + w) := by
    have hgrad := hdiff.hasGradientAt
    have hfg : fderiv ℝ v x w = ⟪∇ v x, w⟫_ℝ := by
      rw [hgrad.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    have hconv_seg : ∀ t ∈ Ioo (0 : ℝ) 1,
        (v (x + t • w) - v x) / t ≤ v (x + w) - v x := fun t ht ↦ by
      have hxG : x ∈ G := hball (mem_ball_self hd)
      have hxwG : x + w ∈ G := hball hxw
      have hcomb := hv.2 hxG hxwG (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      have hid : (1 - t) • x + t • (x + w) = x + t • w := by module
      rw [hid] at hcomb
      simp only [smul_eq_mul] at hcomb
      exact (div_le_iff₀ ht.1).2 (by linarith)
    have hd_line : HasDerivAt (fun t : ℝ ↦ v (x + t • w)) (fderiv ℝ v x w) 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hdiff' : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt 0 hl
    have htend : Tendsto (fun t : ℝ ↦ (v (x + t • w) - v x) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ v x w)) := by
      have h := hd_line.tendsto_slope_zero_right
      simpa only [smul_eq_mul, zero_add, zero_smul, add_zero, div_eq_inv_mul] using h
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (v (x + t • w) - v x) / t ≤ v (x + w) - v x :=
      Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hconv_seg
    linarith [le_of_tendsto htend hev]
  have hinner : fderiv ℝ v x w = (d / 2) * ‖∇ v x‖ := by
    rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h1 := (hbounds x (mem_ball_self hd)).1
  have h2 := (hbounds (x + w) hxw).2
  rw [hinner] at hsub
  have : (d / 2) * ‖∇ v x‖ ≤ M := by linarith
  exact (le_div_iff₀ hd).2 (by linarith)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Smooth global sublevel cutoff built from a 1D cutoff composed with `v`:
equals `1` on `{v ≤ -a}`, supported in `{v ≤ -b}`, globally `C²`, compactly supported, and
`‖∇ ψ x‖ ≤ (2 / (a - b)) * ‖∇ v x‖` on `G`. -/
private lemma exists_sublevel_cutoff {G : Set E} {v : E → ℝ} {C a b : ℝ}
    (hGo : IsOpen G) (hG1 : G ⊆ ball 0 1) (hv_cd : ContDiffOn ℝ 2 v G)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x = 0)
    (hC : 1 ≤ C) (hv_lo : ∀ x ∈ G, -C ≤ v x) (hb : 0 < b) (hba : b < a) (haC : a ≤ 1) :
    ∃ ψ : E → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ G, v x ≤ -a → ψ x = 1) ∧
      tsupport ψ ⊆ {x ∈ closure G | v x ≤ -b} ∧
      {x ∈ closure G | v x ≤ -b} ⊆ G ∧
      ∀ x ∈ G, ‖∇ ψ x‖ ≤ (2 / (a - b)) * ‖∇ v x‖ := by
  classical
  set x₀ : ℝ := -(C + 2)
  set r₁ : ℝ := C + 2 - a
  set R₁ : ℝ := C + 2 - b
  have hrR : r₁ < R₁ := by dsimp only [r₁, R₁]; linarith
  set K : ℝ≥0 := (2 / (a - b)).toNNReal
  have hK_val : (K : ℝ) = 2 / (a - b) := Real.coe_toNNReal _ (by positivity)
  have hK_gt : (R₁ - r₁)⁻¹ < (K : ℝ) := by
    rw [hK_val, show R₁ - r₁ = a - b by dsimp only [R₁, r₁]; ring, inv_eq_one_div]
    exact div_lt_div_of_pos_right (by norm_num) (sub_pos.2 hba)
  obtain ⟨φ, hφ_cd, hφ_range, hφ_one, hφ_supp, hφ_lip⟩ :=
    TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith x₀ hrR hK_gt
  set ψ : E → ℝ := fun x ↦ if x ∈ G then φ (v x) else 0
  set Kset : Set E := {x ∈ closure G | v x ≤ -b}
  have hK_closed : IsClosed Kset :=
    hvc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hK_sub_G : Kset ⊆ G := fun x hx ↦ by
    by_contra hxG
    have hxfr : x ∈ frontier G := ⟨hx.1, by rwa [hGo.interior_eq]⟩
    linarith [hfr x hxfr, hx.2]
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset hK_closed
      (fun x hx ↦ ((closure_mono hG1).trans closure_ball_subset_closedBall) hx.1)
  have hsupp_sub : Function.support ψ ⊆ Kset := fun x hx ↦ by
    have hxG : x ∈ G := by
      by_contra hnot
      exact hx (by simp only [ψ, hnot, ↓reduceIte])
    have hφne : φ (v x) ≠ 0 := by simpa [ψ, hxG] using hx
    have hball : v x ∈ ball x₀ R₁ := hφ_supp hφne
    rw [Real.ball_eq_Ioo] at hball
    refine ⟨subset_closure hxG, ?_⟩
    have : x₀ + R₁ = -b := by dsimp only [x₀, R₁]; ring
    linarith [hball.2]
  have htsupp : tsupport ψ ⊆ Kset := closure_minimal hsupp_sub hK_closed
  have hψ_cpt : HasCompactSupport ψ := hK_compact.of_isClosed_subset isClosed_closure htsupp
  have hψ_cd : ContDiff ℝ 2 ψ := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ G
    · have heq : ψ =ᶠ[𝓝 x] fun y ↦ φ (v y) :=
        Filter.eventually_of_mem (hGo.mem_nhds hx) fun y hy ↦ by simp only [ψ, hy, ↓reduceIte]
      exact ((hφ_cd.of_le (by norm_num)).contDiffAt.comp x
        (hv_cd.contDiffAt (hGo.mem_nhds hx))).congr_of_eventuallyEq heq
    · have hxnotK : x ∈ Ksetᶜ := fun h ↦ hx (hK_sub_G h)
      have heq : ψ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hxnotK) fun y hy ↦ by
          by_contra hne
          exact hy (hsupp_sub hne)
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨ψ, hψ_cd, hψ_cpt, fun x ↦ ?_, fun x hx hvx ↦ ?_, htsupp, hK_sub_G,
    fun x hx ↦ ?_⟩
  · dsimp only [ψ]
    split_ifs
    · exact hφ_range ⟨v x, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp only [ψ, hx, ↓reduceIte]
    have hmem : v x ∈ closedBall x₀ r₁ := by
      rw [Real.closedBall_eq_Icc]
      have h1 : x₀ - r₁ = -(2 * C + 4 - a) := by dsimp only [x₀, r₁]; ring
      have h2 : x₀ + r₁ = -a := by dsimp only [x₀, r₁]; ring
      exact ⟨by linarith [hv_lo x hx], by linarith⟩
    exact hφ_one hmem
  · have heq : ψ =ᶠ[𝓝 x] φ ∘ v :=
      Filter.eventually_of_mem (hGo.mem_nhds hx) fun y hy ↦ by
        simp only [ψ, hy, ↓reduceIte, Function.comp_apply]
    have hfd_eq : fderiv ℝ ψ x = fderiv ℝ (φ ∘ v) x := heq.fderiv_eq
    have hv_diff : DifferentiableAt ℝ v x :=
      (hv_cd.contDiffAt (hGo.mem_nhds hx)).differentiableAt two_ne_zero
    have hφ_diff : DifferentiableAt ℝ φ (v x) :=
      (hφ_cd.of_le (m := 1) (by norm_num)).differentiable one_ne_zero (v x)
    have hcomp : fderiv ℝ (φ ∘ v) x = (fderiv ℝ φ (v x)).comp (fderiv ℝ v x) :=
      fderiv_comp x hφ_diff hv_diff
    have hngψ : ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    have hngv : ‖∇ v x‖ = ‖fderiv ℝ v x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hngψ, hngv, hfd_eq, hcomp]
    calc ‖(fderiv ℝ φ (v x)).comp (fderiv ℝ v x)‖
        ≤ ‖fderiv ℝ φ (v x)‖ * ‖fderiv ℝ v x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K : ℝ) * ‖fderiv ℝ v x‖ :=
          mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hφ_lip) (norm_nonneg _)
      _ = (2 / (a - b)) * ‖fderiv ℝ v x‖ := by rw [hK_val]

/-- **Normalized `L¹` Laplacian bound.** On an open `G ⊆ ball 0 1`, for any convex `C²` function
`v` continuous on `closure G`, vanishing on `frontier G`, with `MA_v ≤ Lam μ`, and any
`t ∈ (0, 1]`, we have `∫⁻_{v < -t} Δ v ≤ C_norm * μ G`, with `C_norm` depending only on
`(E, μ, Lam, t)`. -/
theorem exists_lintegral_laplacian_le_of_normalized (Lam : ℝ≥0) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ C_norm : ℝ, 0 < C_norm ∧
      ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
        IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContDiffOn ℝ 2 v G →
        ContinuousOn v (closure G) → (∀ x ∈ frontier G, v x = 0) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict G →
        ∫⁻ x in {y ∈ G | v y < -t}, ENNReal.ofReal (Δ v x) ∂μ ≤
          ENNReal.ofReal C_norm * μ G := by
  classical
  set n := finrank ℝ E
  have hn : 1 ≤ n := finrank_pos
  set B1 : ℝ := (μ (ball (0 : E) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  -- Depth bound `C_depth` and boundary distance bound `d₂` from Aleksandrov maximum principle.
  set K_abp : ℝ := 2 ^ (n + 1) * 2 ^ (n - 1) * ((Lam : ℝ) + 1)
  have hKabp_pos : 0 < K_abp := by positivity
  set C_depth : ℝ := max 1 ((2 * K_abp) ^ (1 / (n : ℝ)))
  have hC_ge1 : 1 ≤ C_depth := le_max_left _ _
  set d₂ : ℝ := (t / 2) ^ n / K_abp
  have hd₂_pos : 0 < d₂ := by positivity
  set G_grad : ℝ := 2 * C_depth / d₂
  set C_norm : ℝ := (4 / t) * G_grad ^ 2 + 1
  refine ⟨C_norm, by positivity, fun G _ v hGo hG1 hv hv_cd hvc hfr hMAhi ↦ ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG1
  have hdiam : diam G ≤ 2 := by
    calc diam G ≤ diam (ball (0 : E) 1) := diam_mono hG1 isBounded_ball
      _ = 2 := by rw [diam_ball_eq 0 zero_le_one]; ring
  have hμG_le : μ G ≤ μ (ball (0 : E) 1) := measure_mono hG1
  have hMAG_le : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) G ≤
      ENNReal.ofReal ((Lam : ℝ) + 1) * μ (ball 0 1) := by
    have h1 := Measure.le_iff'.1 hMAhi G
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_self] at h1
    refine h1.trans ?_
    have hLam_le : (Lam : ℝ≥0∞) ≤ ENNReal.ofReal ((Lam : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    gcongr
  -- Pointwise Aleksandrov inequality `(-v x)^n ≤ K_abp * infDist x Gᶜ`.
  have habp : ∀ x ∈ G, (-v x) ^ n ≤ K_abp * infDist x Gᶜ := fun x hx ↦ by
    have hvle0 : v x ≤ 0 := nonpos_of_convexOn_frontier_zero μ hGo hGb hv hvc hfr hx
    have hamp := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ hGo hGb hv hvc
      (fun y hy ↦ (hfr y hy).ge) hx
    have hB1_ne0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
    have hB1_top : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have h2 : ENNReal.ofReal ((-v x) ^ n) * μ (ball 0 1) ≤
        ENNReal.ofReal (K_abp * infDist x Gᶜ) * μ (ball 0 1) := by
      rw [ENNReal.ofReal_pow (by linarith : 0 ≤ -v x)]
      refine hamp.trans ?_
      have hdiam_pow : diam G ^ (n - 1) * infDist x Gᶜ ≤ 2 ^ (n - 1) * infDist x Gᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ diam_nonneg hdiam _) infDist_nonneg
      calc 2 ^ (n + 1) * ENNReal.ofReal (diam G ^ (n - 1) * infDist x Gᶜ) *
            mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) G
          ≤ 2 ^ (n + 1) * ENNReal.ofReal (2 ^ (n - 1) * infDist x Gᶜ) *
              (ENNReal.ofReal ((Lam : ℝ) + 1) * μ (ball 0 1)) := by
            gcongr
        _ = ENNReal.ofReal (K_abp * infDist x Gᶜ) * μ (ball 0 1) := by
            have h2pow : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
              rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
            have hnn1 : 0 ≤ (2 : ℝ) ^ (n + 1) * (2 ^ (n - 1) * infDist x Gᶜ) :=
              mul_nonneg (by positivity) (mul_nonneg (by positivity) infDist_nonneg)
            rw [h2pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hnn1]
            congr 2
            dsimp only [K_abp]
            ring
    have h3 : ENNReal.ofReal ((-v x) ^ n) ≤ ENNReal.ofReal (K_abp * infDist x Gᶜ) :=
      (ENNReal.mul_le_mul_iff_left hB1_ne0 hB1_top).1 h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKabp_pos.le infDist_nonneg)).1 h3
  have hv_lo : ∀ x ∈ G, -C_depth ≤ v x := fun x hx ↦ by
    have hvle0 : v x ≤ 0 := nonpos_of_convexOn_frontier_zero μ hGo hGb hv hvc hfr hx
    have hinf_le : infDist x Gᶜ ≤ 2 := by
      have hex : ∃ w ∈ Gᶜ, ‖w‖ = 1 := by
        refine ⟨stdOrthonormalBasis ℝ E ⟨0, hn⟩, fun h ↦ ?_,
          (stdOrthonormalBasis ℝ E).norm_eq_one _⟩
        have h1 := mem_ball_zero_iff.1 (hG1 h)
        rw [(stdOrthonormalBasis ℝ E).norm_eq_one _] at h1
        linarith
      rcases hex with ⟨w, hw, hwn⟩
      calc infDist x Gᶜ ≤ dist x w := infDist_le_dist_of_mem hw
        _ ≤ ‖x‖ + ‖w‖ := by rw [dist_eq_norm]; exact norm_sub_le x w
        _ ≤ 2 := by linarith [mem_ball_zero_iff.1 (hG1 hx)]
    have hpow : (-v x) ^ n ≤ 2 * K_abp := by
      calc (-v x) ^ n ≤ K_abp * infDist x Gᶜ := habp x hx
        _ ≤ K_abp * 2 := mul_le_mul_of_nonneg_left hinf_le hKabp_pos.le
        _ = 2 * K_abp := by ring
    have hnv : -v x ≤ (2 * K_abp) ^ (1 / (n : ℝ)) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (by linarith) n) hpow
        (by positivity : (0 : ℝ) ≤ 1 / n)
      rw [← Real.rpow_natCast (-v x) n, ← Real.rpow_mul (by linarith),
        mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one] at h1
      exact h1
    linarith [le_max_right (1 : ℝ) ((2 * K_abp) ^ (1 / (n : ℝ)))]
  -- Cutoffs `ψ` (1 on `{v ≤ -t}`, supported in `{v ≤ -t/2}`) and `η` (1 on `{v ≤ -3t/8}`,
  -- supported in `{v ≤ -t/4}`).
  obtain ⟨ψ, hψ_cd, hψ_cpt, hψ_Icc, hψ_one, hψ_supp, hKψ_sub_G, hψ_grad⟩ :=
    exists_sublevel_cutoff hGo hG1 hv_cd hvc hfr hC_ge1 hv_lo
      (show (0 : ℝ) < t / 2 by linarith) (show t / 2 < t by linarith) ht1
  obtain ⟨η, hη_cd, _, _, hη_one, hη_supp, hKη_sub_G, _⟩ :=
    exists_sublevel_cutoff hGo hG1 hv_cd hvc hfr hC_ge1 hv_lo
      (show (0 : ℝ) < t / 4 by linarith) (show t / 4 < 3 * t / 8 by linarith) (by linarith)
  set Kψ : Set E := {x ∈ closure G | v x ≤ -(t / 2)}
  set Kη : Set E := {x ∈ closure G | v x ≤ -(t / 4)}
  have hKψ_closed : IsClosed Kψ :=
    hvc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hKη_closed : IsClosed Kη :=
    hvc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  -- Global `C²` extension `v_ext = η * v` on `G`, `0` outside `G`.
  set v_ext : E → ℝ := fun x ↦ if x ∈ G then η x * v x else 0
  have hv_ext_cd : ContDiff ℝ 2 v_ext := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ G
    · have heq : v_ext =ᶠ[𝓝 x] fun y ↦ η y * v y :=
        Filter.eventually_of_mem (hGo.mem_nhds hx) fun y hy ↦ by
          simp only [v_ext, hy, ↓reduceIte]
      exact (hη_cd.contDiffAt.mul (hv_cd.contDiffAt (hGo.mem_nhds hx))).congr_of_eventuallyEq heq
    · have hxnot : x ∈ Kηᶜ := fun h ↦ hx (hKη_sub_G h)
      have heq : v_ext =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hKη_closed.isOpen_compl.mem_nhds hxnot) fun y hy ↦ by
          by_cases hyG : y ∈ G
          · have hη0 : η y = 0 := by
              by_contra hne
              exact hy (hη_supp (subset_closure hne))
            simp only [v_ext, hyG, ↓reduceIte, hη0, zero_mul]
          · simp only [v_ext, hyG, ↓reduceIte]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  -- On an open neighborhood of `Kψ`, `v_ext = v`, so `∇ v_ext = ∇ v` and `Δ v_ext = Δ v`.
  have hv_ext_eq_nhds : ∀ x ∈ Kψ, v_ext =ᶠ[𝓝 x] v := fun x hx ↦ by
    have hxG : x ∈ G := hKψ_sub_G hx
    set U : Set E := {y ∈ G | v y < -(3 * t / 8)}
    have hUo : IsOpen U := (hvc.mono subset_closure).isOpen_inter_preimage hGo isOpen_Iio
    have hxU : x ∈ U := ⟨hxG, by linarith [hx.2]⟩
    refine Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ ?_
    simp only [v_ext, hy.1, ↓reduceIte, hη_one y hy.1 hy.2.le, one_mul]
  -- Green's first identity: `∫ ψ * Δ v_ext = -∫ ⟪∇ v_ext, ∇ ψ⟫`.
  have hgreen : ∫ x, ψ x * Δ v_ext x ∂μ = -∫ x, ⟪∇ v_ext x, ∇ ψ x⟫_ℝ ∂μ := by
    have h := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
      hv_ext_cd (hψ_cd.of_le (by norm_num)) hψ_cpt
    linarith
  -- Pointwise bound on `-⟪∇ v_ext x, ∇ ψ x⟫_ℝ`.
  have hgrad_bd : ∀ x : E,
      -⟪∇ v_ext x, ∇ ψ x⟫_ℝ ≤
        Kψ.indicator (fun _ ↦ (4 / t) * G_grad ^ 2) x := fun x ↦ by
    by_cases hx : x ∈ Kψ
    · rw [indicator_of_mem hx]
      have hxG : x ∈ G := hKψ_sub_G hx
      have hdist_ge : d₂ ≤ infDist x Gᶜ := by
        have h1 : (t / 2) ^ n ≤ (-v x) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) n
        have h2 : (t / 2) ^ n ≤ K_abp * infDist x Gᶜ := h1.trans (habp x hxG)
        exact (div_le_iff₀ hKabp_pos).2 (by linarith)
      have hballG : ball x d₂ ⊆ G :=
        (ball_subset_ball hdist_ge).trans
          (by simpa using ball_infDist_subset_compl (x := x) (s := Gᶜ))
      have hgv : ‖∇ v x‖ ≤ G_grad :=
        norm_gradient_le_of_convexOn_ball hv hd₂_pos (by linarith) hballG
          (fun y hy ↦ ⟨hv_lo y (hballG hy),
            nonpos_of_convexOn_frontier_zero μ hGo hGb hv hvc hfr (hballG hy)⟩)
          ((hv_cd.contDiffAt (hGo.mem_nhds hxG)).differentiableAt two_ne_zero)
      have hgψ : ‖∇ ψ x‖ ≤ (4 / t) * G_grad := by
        have h1 := hψ_grad x hxG
        have h2 : 2 / (t - t / 2) = 4 / t := by field_simp; ring
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hgv (by positivity))
      have hveq : ∇ v_ext x = ∇ v x := (hv_ext_eq_nhds x hx).gradient_eq
      rw [hveq]
      calc -⟪∇ v x, ∇ ψ x⟫_ℝ ≤ |⟪∇ v x, ∇ ψ x⟫_ℝ| := neg_le_abs _
        _ ≤ ‖∇ v x‖ * ‖∇ ψ x‖ := abs_real_inner_le_norm _ _
        _ ≤ G_grad * ((4 / t) * G_grad) :=
            mul_le_mul hgv hgψ (norm_nonneg _) (by positivity)
        _ = (4 / t) * G_grad ^ 2 := by ring
    · rw [indicator_of_notMem hx]
      have hψ0 : ψ =ᶠ[𝓝 x] Function.const E (0 : ℝ) :=
        Filter.eventually_of_mem (hKψ_closed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
          by_contra hne
          exact hy (hψ_supp (subset_closure hne))
      have hg0 : ∇ ψ x = 0 := by
        rw [hψ0.gradient_eq, gradient_const]
      rw [hg0, inner_zero_right, neg_zero]
  -- Integrability and Bochner integral bound.
  have hKψ_cpt : IsCompact Kψ :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset hKψ_closed
      (fun x hx ↦ ((closure_mono hG1).trans closure_ball_subset_closedBall) hx.1)
  have hint_inner : Integrable (fun x ↦ -⟪∇ v_ext x, ∇ ψ x⟫_ℝ) μ := by
    have hc1 : Continuous (fun x ↦ ∇ v_ext x) := by
      have hfd := (hv_ext_cd.continuous_fderiv two_ne_zero)
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd
    have hc2 : Continuous (fun x ↦ ∇ ψ x) := by
      have hfd := (hψ_cd.continuous_fderiv two_ne_zero)
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfd
    have hsupp : HasCompactSupport (fun x ↦ -⟪∇ v_ext x, ∇ ψ x⟫_ℝ) :=
      HasCompactSupport.of_support_subset_isCompact hKψ_cpt fun x hx ↦ by
        by_contra hnot
        have h0 : ψ =ᶠ[𝓝 x] Function.const E (0 : ℝ) :=
          Filter.eventually_of_mem (hKψ_closed.isOpen_compl.mem_nhds hnot) fun y hy ↦ by
            by_contra hne
            exact hy (hψ_supp (subset_closure hne))
        have hg0 : ∇ ψ x = 0 := by rw [h0.gradient_eq, gradient_const]
        exact hx (by simp only [hg0, inner_zero_right, neg_zero])
    exact ((hc1.inner hc2).neg).integrable_of_hasCompactSupport hsupp
  have hμK_top : μ Kψ ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne ((measure_mono hKψ_sub_G).trans hμG_le)
  have hint_ind : Integrable (Kψ.indicator (fun _ ↦ (4 / t) * G_grad ^ 2)) μ :=
    (integrableOn_const hμK_top).integrable_indicator hKψ_closed.measurableSet
  have hbochner : ∫ x, ψ x * Δ v_ext x ∂μ ≤ C_norm * (μ G).toReal := by
    have h1 : ∫ x, ψ x * Δ v_ext x ∂μ ≤ ((4 / t) * G_grad ^ 2) * (μ Kψ).toReal := by
      rw [hgreen, ← integral_neg]
      calc ∫ x, -⟪∇ v_ext x, ∇ ψ x⟫_ℝ ∂μ
          ≤ ∫ x, Kψ.indicator (fun _ ↦ (4 / t) * G_grad ^ 2) x ∂μ :=
            integral_mono hint_inner hint_ind hgrad_bd
        _ = (μ Kψ).toReal • ((4 / t) * G_grad ^ 2) := by
            rw [integral_indicator hKψ_closed.measurableSet, setIntegral_const, Measure.real]
        _ = ((4 / t) * G_grad ^ 2) * (μ Kψ).toReal := by rw [smul_eq_mul, mul_comm]
    have hμ_le : (μ Kψ).toReal ≤ (μ G).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne hμG_le)
        (measure_mono hKψ_sub_G)
    have hC_ge : (4 / t) * G_grad ^ 2 ≤ C_norm := by dsimp only [C_norm]; linarith
    calc ∫ x, ψ x * Δ v_ext x ∂μ
        ≤ ((4 / t) * G_grad ^ 2) * (μ Kψ).toReal := h1
      _ ≤ C_norm * (μ G).toReal :=
          mul_le_mul hC_ge hμ_le ENNReal.toReal_nonneg (by positivity)
  have hv_ext_Δ_eq : ∀ x ∈ Kψ, Δ v_ext x = Δ v x := fun x hx ↦ by
    have hfd_eq : fderiv ℝ v_ext =ᶠ[𝓝 x] fderiv ℝ v :=
      (hv_ext_eq_nhds x hx).eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
    rw [laplacian_eq_traceL, laplacian_eq_traceL, hfd_eq.fderiv_eq]
  -- Convert Bochner bound to `lintegral` bound over `{y ∈ G | v y < -t}`.
  have hprod_nn : ∀ x : E, 0 ≤ ψ x * Δ v_ext x := fun x ↦ by
    by_cases hx : x ∈ Kψ
    · rw [hv_ext_Δ_eq x hx]
      exact mul_nonneg (hψ_Icc x).1
        (laplacian_nonneg_and_iteratedFDeriv_two_le_of_convexOn hGo hv hv_cd (hKψ_sub_G hx)).1
    · have hψ0 : ψ x = 0 := by
        by_contra hne
        exact hx (hψ_supp (subset_closure hne))
      rw [hψ0, zero_mul]
  have hint_prod : Integrable (fun x ↦ ψ x * Δ v_ext x) μ :=
    (hψ_cd.continuous.mul hv_ext_cd.continuous_laplacian).integrable_of_hasCompactSupport
      hψ_cpt.mul_right
  have hS_meas : MeasurableSet {y ∈ G | v y < -t} :=
    ((hvc.mono subset_closure).isOpen_inter_preimage hGo isOpen_Iio).measurableSet
  calc ∫⁻ x in {y ∈ G | v y < -t}, ENNReal.ofReal (Δ v x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (ψ x * Δ v_ext x) ∂μ := by
        rw [← lintegral_indicator hS_meas]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ {y ∈ G | v y < -t}
        · rw [indicator_of_mem hx]
          have hxK : x ∈ Kψ := ⟨subset_closure hx.1, by linarith [hx.2]⟩
          rw [hψ_one x hx.1 hx.2.le, one_mul, hv_ext_Δ_eq x hxK]
        · rw [indicator_of_notMem hx]
          exact bot_le
    _ = ENNReal.ofReal (∫ x, ψ x * Δ v_ext x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all μ hprod_nn)).symm
    _ ≤ ENNReal.ofReal (C_norm * (μ G).toReal) := ENNReal.ofReal_le_ofReal hbochner
    _ = ENNReal.ofReal C_norm * μ G := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top measure_ball_lt_top.ne hμG_le)]

/-! ### Affine change of variables for `lintegral` and Markov good-subset lemma -/

omit [Nontrivial E] in
/-- Change of variables for `setLIntegral` under an affine equivalence `T : E ≃ᵃ[ℝ] E`. -/
theorem setLIntegral_comp_affineEquiv (T : E ≃ᵃ[ℝ] E) {A : Set E} (hA : MeasurableSet A)
    (g : E → ℝ≥0∞) :
    ∫⁻ x in T ⁻¹' A, g (T x) ∂μ =
      ENNReal.ofReal |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)| *
        ∫⁻ y in A, g y ∂μ := by
  set e : E ≃ᵐ E := (AffineEquiv.toContinuousAffineEquiv T).toHomeomorph.toMeasurableEquiv
  have he : ∀ x, e x = T x := fun _ ↦ rfl
  have hmap : μ.map e =
      ENNReal.ofReal |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)| • μ := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, _root_.smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s = T.symm '' s := by
      ext x
      simp only [mem_preimage, mem_image, he]
      constructor
      · intro hx; exact ⟨T x, hx, T.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [hpre, Measure.addHaar_image_affineEquiv μ T.symm s]
  calc ∫⁻ x in T ⁻¹' A, g (T x) ∂μ
      = ∫⁻ x, (T ⁻¹' A).indicator (fun x ↦ g (T x)) x ∂μ := (lintegral_indicator
          (e.measurable hA) _).symm
    _ = ∫⁻ x, (A.indicator g) (e x) ∂μ := rfl
    _ = ∫⁻ y, A.indicator g y ∂(μ.map e) :=
        (e.measurableEmbedding.lintegral_map (A.indicator g)).symm
    _ = ENNReal.ofReal |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)| *
          ∫⁻ y in A, g y ∂μ := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hA]

/-- **Section `L¹` Laplacian bound and Markov good-subset lemma.**
Given a bounded interior section `S = convexSection Ω u y ℓ H` normalized by `T` with
`ball 0 r ⊆ T '' S ⊆ ball 0 1`, setting `K(S) = H * frobSq T.linear`:
1. `∫⁻_{S(y, H/2)} Δ u ≤ C_int * K(S) * μ S`;
2. there exists a measurable subset `E_S ⊆ S(y, H/2)` with `μ E_S ≥ δ₁ * μ S` on which
   `c₀ * K(S) ≤ Δ u ≤ M₀ * K(S)`. -/
theorem exists_laplacian_integral_and_good_subset_of_convexSection (lam Lam : ℝ≥0) {r : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hr : 0 < r) :
    ∃ (C_int M₀ c₀ δ₁ : ℝ), 0 < C_int ∧ 0 < M₀ ∧ 0 < c₀ ∧ 0 < δ₁ ∧
      ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (y : E) (ℓ : E →ₗ[ℝ] ℝ)
        (H : ℝ) (T : E ≃ᵃ[ℝ] E),
        IsOpen Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω → y ∈ Ω →
        (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) → 0 < H →
        Bornology.IsBounded (convexSection Ω u y ℓ H) →
        closure (convexSection Ω u y ℓ H) ⊆ Ω →
        ball 0 r ⊆ T '' convexSection Ω u y ℓ H →
        T '' convexSection Ω u y ℓ H ⊆ ball 0 1 →
        (lam : ℝ≥0∞) • μ.restrict Ω ≤
          mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict Ω →
        (∫⁻ x in convexSection Ω u y ℓ (H / 2), ENNReal.ofReal (Δ u x) ∂μ ≤
          ENNReal.ofReal (C_int * (H * frobSq (T.linear : E →ₗ[ℝ] E))) *
            μ (convexSection Ω u y ℓ H)) ∧
        ∃ E_S ⊆ convexSection Ω u y ℓ (H / 2), MeasurableSet E_S ∧
          ENNReal.ofReal δ₁ * μ (convexSection Ω u y ℓ H) ≤ μ E_S ∧
          ∀ x ∈ E_S,
            c₀ * (H * frobSq (T.linear : E →ₗ[ℝ] E)) ≤ Δ u x ∧
            Δ u x ≤ M₀ * (H * frobSq (T.linear : E →ₗ[ℝ] E)) := by
  classical
  obtain ⟨C_up, hC_up⟩ := exists_mul_measure_convexSection_sq_le_mul_ofReal_pow μ (E := E)
  obtain ⟨C_lo, hC_lo⟩ :=
    exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure μ (E := E)
  obtain ⟨C_dbl, hC_dbl⟩ := exists_measure_convexSection_le_sqrt_mul μ (E := E)
  set n := finrank ℝ E
  set B1 := (μ (ball (0 : E) 1)).toReal
  set Br := (μ (ball (0 : E) r)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hBr_pos : 0 < Br :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have hLam_pos : (0 : ℝ) < Lam := NNReal.coe_pos.2 (hlam.trans_le hlamLam)
  set c_min : ℝ := 1 / (((C_lo : ℝ) + 1) * (Lam : ℝ) * B1 ^ 2)
  set c_max : ℝ := ((C_up : ℝ) + 1) / ((lam : ℝ) * Br ^ 2)
  set lam' : ℝ≥0 := (min ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)).toNNReal
  set Lam' : ℝ≥0 := (max ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)).toNNReal
  have hlam'_pos : (0 : ℝ) < lam' := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact lt_min (by positivity) (by positivity)
  obtain ⟨C_norm, hC_norm_pos, hnorm_int⟩ :=
    exists_lintegral_laplacian_le_of_normalized μ Lam' (show (0 : ℝ) < 1 / 2 by norm_num)
      (by norm_num)
  set D_half : ℝ := max 1 (NNReal.sqrt (C_dbl * 2 ^ n * Lam / lam) : ℝ)
  have hD_ge1 : 1 ≤ D_half := le_max_left _ _
  have hD_pos : 0 < D_half := by linarith
  set M₀ : ℝ := 2 * C_norm * D_half
  have hM₀_pos : 0 < M₀ := by positivity
  set c₀ : ℝ := (lam' : ℝ) / M₀ ^ (n - 1)
  have hc₀_pos : 0 < c₀ := by positivity
  set δ₁ : ℝ := 1 / (2 * D_half)
  have hδ₁_pos : 0 < δ₁ := by positivity
  refine ⟨C_norm, M₀, c₀, δ₁, hC_norm_pos, hM₀_pos, hc₀_pos, hδ₁_pos,
    fun Ω _ u y ℓ H T hΩ hu hu_cd hy hℓ hH hSb hSΩ hTr hT1 hMAlo hMAhi ↦ ?_⟩
  set S := convexSection Ω u y ℓ H
  set S_half := convexSection Ω u y ℓ (H / 2)
  set G' := T.symm ⁻¹' S
  have hG'_eq : G' = T '' S := (T.toEquiv.image_eq_preimage_symm S).symm
  rw [← hG'_eq] at hTr hT1
  have huc : ContinuousOn u Ω := hu.continuousOn hΩ
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hSo : IsOpen S := isOpen_convexSection hΩ huc hℓc
  have hS_half_o : IsOpen S_half := isOpen_convexSection hΩ huc hℓc
  set d := |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)|
  have hd_pos : 0 < d := by
    refine abs_pos.2 ?_
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det T.symm.linear).ne_zero
  have hμS : μ S = ENNReal.ofReal d * μ G' := by
    rw [← Measure.addHaar_image_affineEquiv μ T.symm, image_preimage_eq _ T.symm.surjective]
  have hμG'_top : μ G' ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hT1)
  -- Two-sided bound `c_min ≤ d² / H^n ≤ c_max`.
  have hratio_lo : c_min ≤ d ^ 2 / H ^ n := by
    have hvol := hC_lo Ω u y ℓ H hΩ hu hy hSb hSΩ
    have hMAS : mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) S ≤
        (Lam : ℝ≥0∞) * μ S := by
      refine (Measure.le_iff'.1 hMAhi S).trans ?_
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hSo.measurableSet,
        inter_eq_left.2 convexSection_subset]
    have h1 : ENNReal.ofReal H ^ n ≤ (C_lo : ℝ≥0∞) * (Lam : ℝ≥0∞) * μ S ^ 2 := by
      calc ENNReal.ofReal H ^ n
          ≤ C_lo * μ S * ((Lam : ℝ≥0∞) * μ S) := hvol.trans (by gcongr)
        _ = (C_lo : ℝ≥0∞) * (Lam : ℝ≥0∞) * μ S ^ 2 := by ring
    have h2 : μ S ≤ ENNReal.ofReal d * μ (ball 0 1) := by
      rw [hμS]; exact mul_le_mul_right (measure_mono hT1) _
    have hB1eq : μ (ball (0 : E) 1) = ENNReal.ofReal B1 :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have h3 : ENNReal.ofReal (H ^ n) ≤
        ENNReal.ofReal (((C_lo : ℝ) + 1) * (Lam : ℝ) * (d * B1) ^ 2) := by
      rw [ENNReal.ofReal_pow hH.le]
      refine h1.trans ?_
      have hC_le : (C_lo : ℝ≥0∞) ≤ ENNReal.ofReal ((C_lo : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc (C_lo : ℝ≥0∞) * (Lam : ℝ≥0∞) * μ S ^ 2
          ≤ ENNReal.ofReal ((C_lo : ℝ) + 1) * ENNReal.ofReal (Lam : ℝ) *
              (ENNReal.ofReal d * ENNReal.ofReal B1) ^ 2 := by
            rw [ENNReal.ofReal_coe_nnreal, ← hB1eq]; gcongr
        _ = ENNReal.ofReal (((C_lo : ℝ) + 1) * (Lam : ℝ) * (d * B1) ^ 2) := by
            rw [← ENNReal.ofReal_mul hd_pos.le, ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    dsimp only [c_min]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hratio_hi : d ^ 2 / H ^ n ≤ c_max := by
    have hvol := hC_up Ω u y ℓ H lam hΩ hu hℓ hSb hSΩ hMAlo
    have h2 : ENNReal.ofReal d * μ (ball 0 r) ≤ μ S := by
      rw [hμS]; exact mul_le_mul_right (measure_mono hTr) _
    have hBreq : μ (ball (0 : E) r) = ENNReal.ofReal Br :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    have h3 : ENNReal.ofReal ((lam : ℝ) * (d * Br) ^ 2) ≤
        ENNReal.ofReal (((C_up : ℝ) + 1) * H ^ n) := by
      have hC_le : (C_up : ℝ≥0∞) ≤ ENNReal.ofReal ((C_up : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal ((lam : ℝ) * (d * Br) ^ 2)
          = (lam : ℝ≥0∞) * (ENNReal.ofReal d * μ (ball 0 r)) ^ 2 := by
            rw [hBreq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul hd_pos.le]
        _ ≤ (lam : ℝ≥0∞) * μ S ^ 2 := by gcongr
        _ ≤ C_up * ENNReal.ofReal H ^ n := hvol
        _ ≤ ENNReal.ofReal ((C_up : ℝ) + 1) * ENNReal.ofReal (H ^ n) := by
            rw [ENNReal.ofReal_pow hH.le]; gcongr
        _ = ENNReal.ofReal (((C_up : ℝ) + 1) * H ^ n) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    dsimp only [c_max]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Normalized potential `v'` on `G'`.
  set c_sh : ℝ := ℓ y - u y - H
  set v₀ : E → ℝ := fun x ↦ u x + (-ℓ) x + c_sh
  set v : E → ℝ := fun x ↦ H⁻¹ * v₀ x
  set v' : E → ℝ := fun x' ↦ H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)
  have hv'_eq_v : ∀ x' : E, v' x' = v (T.symm x') := fun x' ↦ by
    simp only [v', v, v₀, c_sh, LinearMap.neg_apply, map_sub]; ring
  set Hhomeo := (AffineEquiv.toContinuousAffineEquiv T.symm).toHomeomorph
  have hG'o : IsOpen G' := hSo.preimage Hhomeo.continuous
  have hv_conv : ConvexOn ℝ S v :=
    (convexOn_convexSection_add_linearMap hu (-ℓ) c_sh).smul (inv_pos.2 hH).le
  have hv_cont : ContinuousOn v (closure S) :=
    continuousOn_const.mul
      (continuousOn_closure_convexSection_add_linearMap huc hℓc.neg hSΩ c_sh)
  have hv'_conv : ConvexOn ℝ G' v' := by
    rw [show v' = fun x' ↦ v (T.symm x') from funext hv'_eq_v]
    exact hv_conv.comp_affineMap (T.symm : E →ᵃ[ℝ] E)
  have hv'_cont : ContinuousOn v' (closure G') := by
    rw [show v' = fun x' ↦ v (T.symm x') from funext hv'_eq_v,
      show closure G' = T.symm ⁻¹' closure S from (Hhomeo.preimage_closure S).symm]
    exact hv_cont.comp Hhomeo.continuous.continuousOn fun _ hx' ↦ hx'
  have hv'_cd : ContDiffOn ℝ 2 v' G' := by
    have hT_cd : ContDiff ℝ 2 (T.symm : E → E) := affineEquiv_contDiff T.symm
    have hu_comp : ContDiffOn ℝ 2 (fun x' ↦ u (T.symm x')) G' :=
      (hu_cd.mono convexSection_subset).comp hT_cd.contDiffOn fun _ hx' ↦ hx'
    exact contDiffOn_const.mul
      (((hu_comp.sub contDiffOn_const).sub
        (ℓ.toContinuousLinearMap.contDiff.contDiffOn.comp
          (hT_cd.contDiffOn.sub contDiffOn_const) (mapsTo_univ _ _))).sub contDiffOn_const)
  have hv'_fr : ∀ x' ∈ frontier G', v' x' = 0 := fun x' hx' ↦ by
    rw [hv'_eq_v]
    have hxfr : T.symm x' ∈ frontier S := by
      have hfr' : frontier G' = T.symm ⁻¹' frontier S := (Hhomeo.preimage_frontier S).symm
      rw [hfr'] at hx'; exact hx'
    have heq := eq_of_mem_frontier_convexSection hΩ huc hℓc hSΩ hxfr
    simp only [v, v₀, c_sh, LinearMap.neg_apply, map_sub] at heq ⊢
    have : u (T.symm x') + -ℓ (T.symm x') + (ℓ y - u y - H) = 0 := by linarith
    rw [this, mul_zero]
  -- Transfer two-sided MA measure bounds to `v'` on `G'`.
  have hMAv : mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (v x : EReal) else ⊤) =
      ENNReal.ofReal ((H⁻¹) ^ n) •
        (mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)).restrict S := by
    rw [show (fun x ↦ if x ∈ S then (v x : EReal) else ⊤) =
        (fun x ↦ if x ∈ S then ((H⁻¹ * v₀ x : ℝ) : EReal) else ⊤) from rfl,
      mongeAmpereMeasure_ite_mul_of_pos μ (inv_pos.2 hH),
      mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu (-ℓ) c_sh]
  have hMAv'_lo : (lam' : ℝ≥0∞) • μ.restrict G' ≤
      mongeAmpereMeasure μ (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) := by
    rw [show (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) =
      (fun x' ↦ if x' ∈ G' then (v (T.symm x') : EReal) else ⊤) by funext x'; simp [hv'_eq_v]]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [mongeAmpereMeasure_ite_comp_symm_apply μ T S v hs, hMAv]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply' hSo.measurableSet]
    have hlo_s := Measure.le_iff'.1 hMAlo (T.symm '' s ∩ S)
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans convexSection_subset)] at hlo_s
    have hμeq : μ (T.symm '' s ∩ S) = ENNReal.ofReal d * μ (s ∩ G') := by
      rw [show T.symm '' s ∩ S = T.symm '' (s ∩ G') by rw [image_inter_preimage],
        Measure.addHaar_image_affineEquiv μ T.symm]
    have hlam'_le : (lam' : ℝ≥0∞) ≤
        ENNReal.ofReal (d ^ 2 / H ^ n) * (lam : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      calc min ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)
          ≤ (lam : ℝ) * c_min := min_le_left _ _
        _ ≤ (lam : ℝ) * (d ^ 2 / H ^ n) := by gcongr
        _ = d ^ 2 / H ^ n * (lam : ℝ) := by ring
    calc (lam' : ℝ≥0∞) * μ (s ∩ G')
        ≤ (ENNReal.ofReal (d ^ 2 / H ^ n) * (lam : ℝ≥0∞)) * μ (s ∩ G') := by gcongr
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) * ((lam : ℝ≥0∞) *
            (ENNReal.ofReal d * μ (s ∩ G')))) := by
          rw [inv_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hd_pos.le]; ring
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((lam : ℝ≥0∞) * μ (T.symm '' s ∩ S))) := by rw [hμeq]
      _ ≤ _ := by gcongr
  have hMAv'_hi : mongeAmpereMeasure μ (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) ≤
      (Lam' : ℝ≥0∞) • μ.restrict G' := by
    rw [show (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) =
      (fun x' ↦ if x' ∈ G' then (v (T.symm x') : EReal) else ⊤) by funext x'; simp [hv'_eq_v]]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [mongeAmpereMeasure_ite_comp_symm_apply μ T S v hs, hMAv]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply' hSo.measurableSet]
    have hhi_s := Measure.le_iff'.1 hMAhi (T.symm '' s ∩ S)
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans convexSection_subset)] at hhi_s
    have hμeq : μ (T.symm '' s ∩ S) = ENNReal.ofReal d * μ (s ∩ G') := by
      rw [show T.symm '' s ∩ S = T.symm '' (s ∩ G') by rw [image_inter_preimage],
        Measure.addHaar_image_affineEquiv μ T.symm]
    have hLam'_ge : ENNReal.ofReal (d ^ 2 / H ^ n) * (Lam : ℝ≥0∞) ≤
        (Lam' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      calc d ^ 2 / H ^ n * (Lam : ℝ) = (Lam : ℝ) * (d ^ 2 / H ^ n) := by ring
        _ ≤ (Lam : ℝ) * c_max := by gcongr
        _ ≤ max ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max) := le_max_right _ _
    calc ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)
              (T.symm '' s ∩ S))
        ≤ ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((Lam : ℝ≥0∞) * μ (T.symm '' s ∩ S))) := by gcongr
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((Lam : ℝ≥0∞) * (ENNReal.ofReal d * μ (s ∩ G')))) := by rw [hμeq]
      _ = (ENNReal.ofReal (d ^ 2 / H ^ n) * (Lam : ℝ≥0∞)) * μ (s ∩ G') := by
          rw [inv_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hd_pos.le]; ring
      _ ≤ (Lam' : ℝ≥0∞) * μ (s ∩ G') := by gcongr
  -- Normalized `L¹` Laplacian bound on `G'_{1/2} = {y' ∈ G' | v' y' < -1 / 2}`.
  set G'_half : Set E := {y' ∈ G' | v' y' < -(1 / 2)}
  have hG'_half_o : IsOpen G'_half :=
    (hv'_cont.mono subset_closure).isOpen_inter_preimage hG'o isOpen_Iio
  have hS_half_pre : S_half = T ⁻¹' G'_half := by
    ext x
    simp only [S_half, G'_half, G', S, mem_preimage, mem_ofPred_eq, mem_convexSection_iff,
      v', AffineEquiv.symm_apply_apply]
    constructor
    · rintro ⟨hxΩ, hlt⟩
      refine ⟨⟨hxΩ, by linarith⟩, ?_⟩
      rw [show -(1 / 2 : ℝ) = H⁻¹ * (-(H / 2)) by field_simp]
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hH)
    · rintro ⟨⟨hxΩ, _⟩, hlt⟩
      refine ⟨hxΩ, ?_⟩
      rw [show -(1 / 2 : ℝ) = H⁻¹ * (-(H / 2)) by field_simp] at hlt
      have h1 := lt_of_mul_lt_mul_left hlt (inv_pos.2 hH).le
      linarith
  have hL1_norm : ∫⁻ y' in G'_half, ENNReal.ofReal (Δ v' y') ∂μ ≤
      ENNReal.ofReal C_norm * μ G' :=
    hnorm_int G' v' hG'o hT1 hv'_conv hv'_cd hv'_cont hv'_fr hMAv'_hi
  set KS : ℝ := H * frobSq (T.linear : E →ₗ[ℝ] E)
  have hKS_nn : 0 ≤ KS := mul_nonneg hH.le (frobSq_nonneg _)
  -- Part 1: `L¹` Laplacian bound on `S_half`.
  have hL1_S : ∫⁻ x in S_half, ENNReal.ofReal (Δ u x) ∂μ ≤
      ENNReal.ofReal (C_norm * KS) * μ S := by
    have hpt : ∀ x ∈ S_half, ENNReal.ofReal (Δ u x) ≤
        ENNReal.ofReal KS * ENNReal.ofReal (Δ v' (T x)) := fun x hx ↦ by
      rw [← ENNReal.ofReal_mul hKS_nn]
      exact ENNReal.ofReal_le_ofReal
        (laplacian_le_mul_frobSq_mul_laplacian_affine hSo hH (hu.subset convexSection_subset
          (convex_convexSection hu)) (hu_cd.mono convexSection_subset)
          (convexSection_mono_height (by linarith) hx))
    calc ∫⁻ x in S_half, ENNReal.ofReal (Δ u x) ∂μ
        ≤ ∫⁻ x in S_half, ENNReal.ofReal KS * ENNReal.ofReal (Δ v' (T x)) ∂μ :=
          setLIntegral_mono' hS_half_o.measurableSet hpt
      _ = ENNReal.ofReal KS * ∫⁻ x in T ⁻¹' G'_half, ENNReal.ofReal (Δ v' (T x)) ∂μ := by
          rw [lintegral_const_mul', hS_half_pre]; exact ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal KS *
            (ENNReal.ofReal d * ∫⁻ y' in G'_half, ENNReal.ofReal (Δ v' y') ∂μ) := by
          rw [setLIntegral_comp_affineEquiv μ T hG'_half_o.measurableSet
            (g := fun y' ↦ ENNReal.ofReal (Δ v' y'))]
      _ ≤ ENNReal.ofReal KS * (ENNReal.ofReal d * (ENNReal.ofReal C_norm * μ G')) := by gcongr
      _ = ENNReal.ofReal (C_norm * KS) * μ S := by
          rw [hμS, ENNReal.ofReal_mul hC_norm_pos.le]; ring
  -- Part 2: Markov good subset `E_S = T ⁻¹' {y' ∈ G'_half | Δ v' y' ≤ M₀}`.
  have hμS_dbl : μ S ≤ ENNReal.ofReal D_half * μ S_half := by
    have h2H : (2 : ℝ≥0) * (H / 2) = H := by norm_num; ring
    have hdbl := hC_dbl Ω u y ℓ (H / 2) 2 lam Lam hΩ hu hy hℓ (by norm_num)
      (by rw [h2H]; exact hSb) (by rw [h2H]; exact hSΩ) hlam hMAlo hMAhi
    simp only [h2H] at hdbl
    refine hdbl.trans ?_
    have hle : (NNReal.sqrt (C_dbl * 2 ^ n * Lam / lam) : ℝ≥0∞) ≤
        ENNReal.ofReal D_half := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    gcongr
  have hμS_half : μ S_half = ENNReal.ofReal d * μ G'_half := by
    rw [hS_half_pre, show T ⁻¹' G'_half = T.symm '' G'_half by
      ext x; simp only [mem_image, mem_preimage]
      exact ⟨fun h ↦ ⟨T x, h, T.symm_apply_apply x⟩,
        fun ⟨z, hz, hzx⟩ ↦ by simpa [← hzx] using hz⟩,
      Measure.addHaar_image_affineEquiv μ T.symm]
  have hμG'_dbl : μ G' ≤ ENNReal.ofReal D_half * μ G'_half := by
    rw [hμS, hμS_half, ← mul_assoc, mul_comm (ENNReal.ofReal D_half), mul_assoc] at hμS_dbl
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hd_pos).ne'
      ENNReal.ofReal_ne_top).1 hμS_dbl
  set E' : Set E := {y' ∈ G'_half | Δ v' y' ≤ M₀}
  set B' : Set E := {y' ∈ G'_half | M₀ < Δ v' y'}
  have hΔ_cont : ContinuousOn (Δ v') G'_half :=
    (hv'_cd.continuousOn_laplacian hG'o).mono fun _ hy ↦ hy.1
  have hB'_o : IsOpen B' := hΔ_cont.isOpen_inter_preimage hG'_half_o isOpen_Ioi
  have hE'_meas : MeasurableSet E' := by
    have hEq : E' = G'_half \ B' := by
      ext y'; simp only [E', B', Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩
    rw [hEq]
    exact hG'_half_o.measurableSet.diff hB'_o.measurableSet
  have hμB'_le : μ B' ≤ ENNReal.ofReal δ₁ * μ G' := by
    have hmarkov : ENNReal.ofReal M₀ * μ B' ≤ ENNReal.ofReal C_norm * μ G' := by
      calc ENNReal.ofReal M₀ * μ B'
          = ∫⁻ _y' in B', ENNReal.ofReal M₀ ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y' in B', ENNReal.ofReal (Δ v' y') ∂μ :=
            setLIntegral_mono' hB'_o.measurableSet fun y' hy' ↦ ENNReal.ofReal_le_ofReal hy'.2.le
        _ ≤ ∫⁻ y' in G'_half, ENNReal.ofReal (Δ v' y') ∂μ :=
            lintegral_mono_set fun _ hy' ↦ hy'.1
        _ ≤ ENNReal.ofReal C_norm * μ G' := hL1_norm
    have hEq : ENNReal.ofReal C_norm * μ G' =
        ENNReal.ofReal M₀ * (ENNReal.ofReal δ₁ * μ G') := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM₀_pos.le]
      congr 2
      dsimp only [M₀, δ₁]
      field_simp
    rw [hEq] at hmarkov
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hM₀_pos).ne'
      ENNReal.ofReal_ne_top).1 hmarkov
  have hμE'_ge : ENNReal.ofReal δ₁ * μ G' ≤ μ E' := by
    have hcov : G'_half ⊆ E' ∪ B' := fun y' hy' ↦ by
      rcases le_or_gt (Δ v' y') M₀ with hle | hgt
      · exact Or.inl ⟨hy', hle⟩
      · exact Or.inr ⟨hy', hgt⟩
    have hsum : μ G'_half ≤ μ E' + μ B' := (measure_mono hcov).trans (measure_union_le E' B')
    have hlo : ENNReal.ofReal (2 * δ₁) * μ G' ≤ μ G'_half := by
      have h1 : ENNReal.ofReal (2 * δ₁) * μ G' ≤
          ENNReal.ofReal (2 * δ₁) * (ENNReal.ofReal D_half * μ G'_half) := by gcongr
      refine h1.trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hprod : 2 * δ₁ * D_half = 1 := by dsimp only [δ₁]; field_simp
      rw [hprod, ENNReal.ofReal_one, one_mul]
    have hsplit :
        ENNReal.ofReal δ₁ * μ G' + ENNReal.ofReal δ₁ * μ G' ≤ μ E' + μ B' := by
      calc ENNReal.ofReal δ₁ * μ G' + ENNReal.ofReal δ₁ * μ G'
          = ENNReal.ofReal (2 * δ₁) * μ G' := by
            rw [← add_mul, ← ENNReal.ofReal_add hδ₁_pos.le hδ₁_pos.le]; ring_nf
        _ ≤ μ G'_half := hlo
        _ ≤ μ E' + μ B' := hsum
    have hfin : ENNReal.ofReal δ₁ * μ G' ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμG'_top
    have hadd : ENNReal.ofReal δ₁ * μ G' + ENNReal.ofReal δ₁ * μ G' ≤
        μ E' + ENNReal.ofReal δ₁ * μ G' := hsplit.trans (add_le_add_right hμB'_le _)
    exact (ENNReal.add_le_add_iff_right hfin).1 hadd
  set E_S : Set E := T ⁻¹' E'
  have hE_S_sub : E_S ⊆ S_half := by
    rw [hS_half_pre]
    exact preimage_mono fun _ hy' ↦ hy'.1
  have hE_S_meas : MeasurableSet E_S :=
    (AffineEquiv.toContinuousAffineEquiv T).continuous.measurable hE'_meas
  have hμE_S : ENNReal.ofReal δ₁ * μ S ≤ μ E_S := by
    have hEq : μ E_S = ENNReal.ofReal d * μ E' := by
      rw [show E_S = T.symm '' E' by
        ext x; simp only [E_S, mem_preimage, mem_image]
        exact ⟨fun h ↦ ⟨T x, h, T.symm_apply_apply x⟩,
          fun ⟨z, hz, hzx⟩ ↦ by simpa [← hzx] using hz⟩,
        Measure.addHaar_image_affineEquiv μ T.symm]
    rw [hEq, hμS, ← mul_assoc, mul_comm (ENNReal.ofReal δ₁), mul_assoc]
    gcongr
  have hdet_v' : ∀ x' ∈ G', (lam' : ℝ) ≤ (fderiv ℝ (∇ v') x').det :=
    det_fderiv_gradient_ge_of_smul_le_mongeAmpereMeasure μ hG'o hv'_conv hv'_cd hMAv'_lo
  refine ⟨hL1_S, E_S, hE_S_sub, hE_S_meas, hμE_S, fun x hx ↦ ?_⟩
  have hxS : x ∈ S := convexSection_mono_height (by linarith) (hE_S_sub hx)
  have hTxG' : T x ∈ G' := hx.1.1
  have hΔv'_le : Δ v' (T x) ≤ M₀ := hx.2
  have hu_convS : ConvexOn ℝ S u := hu.subset convexSection_subset (convex_convexSection hu)
  have hu_cdS : ContDiffOn ℝ 2 u S := hu_cd.mono convexSection_subset
  refine ⟨?_, ?_⟩
  · have hlo := mul_frobSq_le_laplacian_affine hSo hH hlam'_pos hM₀_pos hu_convS hu_cdS hxS
      (hdet_v' (T x) hTxG') hΔv'_le
    dsimp only [c₀]
    linarith
  · have hhi := laplacian_le_mul_frobSq_mul_laplacian_affine
      (T := T) (y := y) (ℓ := ℓ) hSo hH hu_convS hu_cdS hxS
    exact hhi.trans (mul_le_mul_of_nonneg_left hΔv'_le hKS_nn |>.trans_eq (mul_comm _ _))

end NormalizedL1

end TauCeti.PDE.MongeAmpere

