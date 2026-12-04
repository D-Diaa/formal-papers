module

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandraPolydisk
public import PaperLib.Geometry.BoundedSymmetricDomain.RectangularMatrixAutomorphism

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Harish-Chandra Bergman Kernels, Rectangular Matrix Domains, and Proper Isometries

Bergman kernel generic-norm formulas and Bergman–Kähler metric proportionality via the genus on
`PaperLib.Complex.HarishChandraDomain` (with unit-ball and unit-disk specializations), product
Bergman kernel and metric splitting on `PaperLib.Complex.piLpDomain`, the classical Type
$\mathrm{I}_{p,q}$ rectangular contractive matrix Harish-Chandra domain
`Complex.matrixHarishChandraDomain` and its irreducibility, and global generic-norm real-power
identities and topological properness for holomorphic Kähler isometries between scaled direct
products.

## Main declarations

* `PaperLib.Complex.HarishChandraDomain.measureReal_domain_pos`,
  `PaperLib.Complex.HarishChandraDomain.bergmanKernel_self`,
  `PaperLib.Complex.HarishChandraDomain.genericNorm_ne_zero`,
  `PaperLib.Complex.HarishChandraDomain.bergmanKernel_eq`,
  `PaperLib.Complex.HarishChandraDomain.bergmanMetric_eq`,
  `Complex.bergmanMetric_unitBall`, `Complex.bergmanMetric_unitDisk`,
  `Complex.half_smul_bergmanMetric_unitDisk`.
* `Complex.bergmanKernel_piLpDomain`, `Complex.bergmanMetric_piLpDomain`,
  `Complex.half_smul_bergmanMetric_standardPolydisk`.
* `Complex.matrixHarishChandraDomain`, `Complex.isIrreducible_matrixHarishChandraDomain`.
* `Complex.IsHolomorphicIsometryOn.mapsTo`,
  `Complex.IsHolomorphicIsometryOn.prod_genericNorm_rpow_eq`,
  `Complex.IsHolomorphicIsometryOn.isProperMap_scaledProduct`,
  `Complex.exists_isProperMap_scaledProduct_witness`,
  `Complex.exists_not_isProperMap_scaledProduct_witness`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Complex

open PaperLib.Complex

/-! ### Part 1: Bergman kernel and Bergman metric proportionality on `HarishChandraDomain` -/

section BergmanContinuityAndPolarization

private lemma norm_sub_le_of_differentiableOn_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {w₀ : E} {r M : ℝ} (hr : 0 < r) {h : E → ℂ}
    (hh : DifferentiableOn ℂ h (closedBall w₀ (2 * r)))
    (hM : ∀ y ∈ closedBall w₀ (2 * r), ‖h y‖ ≤ M) {w : E} (hw : w ∈ ball w₀ r) :
    ‖h w - h w₀‖ ≤ (M / r) * ‖w - w₀‖ := by
  rcases eq_or_ne w w₀ with rfl | hne
  · simp
  have hpos : 0 < ‖w - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let e : E := ((‖w - w₀‖⁻¹ : ℝ) : ℂ) • (w - w₀)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  let φ : ℂ → ℂ := fun ζ ↦ h (w₀ + ζ • e)
  have hmem_cb {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) (2 * r)) :
      w₀ + ζ • e ∈ closedBall w₀ (2 * r) := by
    rw [mem_closedBall_zero_iff] at hζ
    simpa [mem_closedBall, dist_eq_norm, norm_smul, he] using hζ
  have hφ_diff : DifferentiableOn ℂ φ (closedBall 0 (2 * r)) :=
    hh.comp ((differentiable_const w₀).add (differentiable_id.smul_const e)).differentiableOn
      fun _ hζ ↦ hmem_cb hζ
  have hφ_at {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) r) : DifferentiableAt ℂ φ ξ :=
    hφ_diff.differentiableAt (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hξ).trans (by linarith))))
  have hφ_deriv {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) r) : ‖deriv φ ξ‖ ≤ M / r := by
    have hsub : closedBall ξ r ⊆ closedBall (0 : ℂ) (2 * r) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff]
      linarith [mem_closedBall_iff_norm.mp hζ, mem_ball_zero_iff.mp hξ, norm_sub_norm_le ζ ξ]
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hφ_diff.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
      fun ζ hζ ↦ hM _ (hmem_cb (hsub (sphere_subset_closedBall hζ)))
  have ht_mem : (‖w - w₀‖ : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hpos.le]; exact mem_ball_iff_norm.mp hw
  have hconv := Convex.norm_image_sub_le_of_norm_deriv_le (fun _ hξ ↦ hφ_at hξ)
    (fun _ hξ ↦ hφ_deriv hξ) (convex_ball 0 r) (mem_ball_self hr) ht_mem
  have hφt : φ (‖w - w₀‖ : ℂ) = h w := by
    dsimp only [φ, e]
    rw [smul_smul, ← ofReal_mul, mul_inv_cancel₀ hpos.ne', ofReal_one, one_smul, add_sub_cancel]
  simpa [hφt, φ, norm_real, Real.norm_of_nonneg hpos.le] using hconv

private lemma continuousOn_bergmanKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) :
    ContinuousOn (fun p : E × E ↦ bergmanKernel μ U p.1 p.2) (U ×ˢ U) := by
  rintro ⟨z₀, w₀⟩ ⟨hz₀, hw₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r₁, hr₁, hcb₁_orig⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  obtain ⟨r₂, hr₂, hcb₂_orig⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hw₀)
  let r : ℝ := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hcb₁ : closedBall z₀ r ⊆ U :=
    (closedBall_subset_closedBall (min_le_left r₁ (r₂ / 2))).trans hcb₁_orig
  have hcb₂ : closedBall w₀ (2 * r) ⊆ U :=
    (closedBall_subset_closedBall (by dsimp only [r]; linarith [min_le_right r₁ (r₂ / 2)])).trans
      hcb₂_orig
  obtain ⟨C₁, hC₁, hb₁⟩ := BergmanSpace.exists_norm_representative_le (μ := μ) hU
    (isCompact_closedBall z₀ r) hcb₁
  obtain ⟨C₂, _, hb₂⟩ := BergmanSpace.exists_norm_representative_le (μ := μ) hU
    (isCompact_closedBall w₀ (2 * r)) hcb₂
  have hlip {z w : E} (hz : z ∈ ball z₀ r) (hw : w ∈ ball w₀ r) :
      ‖bergmanKernel μ U z w - bergmanKernel μ U z w₀‖ ≤ C₁ * (C₂ / r) * ‖w - w₀‖ := by
    have hwU : w ∈ U := hcb₂ (ball_subset_closedBall (ball_subset_ball (by linarith) hw))
    have hz_cb : z ∈ closedBall z₀ r := ball_subset_closedBall hz
    let g : E → ℂ := fun x ↦ bergmanKernel μ U x w - bergmanKernel μ U x w₀
    have hg_d : DifferentiableOn ℂ g U :=
      (differentiableOn_bergmanKernel_left hU hwU).sub (differentiableOn_bergmanKernel_left hU hw₀)
    have hg_m : MemLp g 2 (μ.restrict U) :=
      (memLp_bergmanKernel_left hU hwU).sub (memLp_bergmanKernel_left hU hw₀)
    let u : bergmanSpace μ U := BergmanSpace.of g hg_d hg_m
    have hrep {x : E} (hx : x ∈ U) : BergmanSpace.representative u x = g x :=
      BergmanSpace.representative_of hU g hg_d hg_m hx
    have hgw_sub : ‖g w - g w₀‖ ≤ (C₂ * ‖u‖ / r) * ‖w - w₀‖ :=
      norm_sub_le_of_differentiableOn_closedBall hr (hg_d.mono hcb₂)
        (fun y hy ↦ (hrep (hcb₂ hy)) ▸ hb₂ u y hy) hw
    have hint_y {y : E} (hy : y ∈ U) : IntegrableOn (fun x ↦ bergmanKernel μ U y x * g x) U μ := by
      have hm_y := memLp_bergmanKernel_left (μ := μ) hU hy
      exact (L2.integrable_inner (hm_y.toLp _) (hg_m.toLp g)).congr (by
        filter_upwards [hm_y.coeFn_toLp, hg_m.coeFn_toLp] with x hx₁ hx₂
        rw [hx₁, hx₂, RCLike.inner_apply, ← bergmanKernel_conj_symm, mul_comm])
    have hu_sq : ‖u‖ ^ 2 = (g w - g w₀).re := by
      have hinner : inner ℂ u u = ∫ x in U, conj (g x) * g x ∂μ := by
        rw [Submodule.coe_inner, L2.inner_def]
        exact integral_congr_ae ((BergmanSpace.coeFn_of g hg_d hg_m).mono fun x hx ↦ by
          dsimp only; rw [hx, RCLike.inner_apply, mul_comm])
      have hpoint : ∀ x ∈ U, conj (g x) * g x =
          bergmanKernel μ U w x * g x - bergmanKernel μ U w₀ x * g x := fun x _ ↦ by
        dsimp only [g]
        rw [map_sub, sub_mul, ← bergmanKernel_conj_symm μ U x w, ← bergmanKernel_conj_symm μ U x w₀]
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, setIntegral_congr_fun hU.measurableSet hpoint,
        integral_sub (hint_y hwU) (hint_y hw₀), integral_bergmanKernel_mul_eq hU hwU hg_d hg_m,
        integral_bergmanKernel_mul_eq hU hw₀ hg_d hg_m]
      rfl
    have hu_le : ‖u‖ ≤ (C₂ / r) * ‖w - w₀‖ := by
      rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
      · rw [← hu0]; positivity
      · refine le_of_mul_le_mul_right ?_ hupos
        calc ‖u‖ * ‖u‖ = (g w - g w₀).re := by rw [← sq, hu_sq]
          _ ≤ ‖g w - g w₀‖ := re_le_norm _
          _ ≤ (C₂ * ‖u‖ / r) * ‖w - w₀‖ := hgw_sub
          _ = ((C₂ / r) * ‖w - w₀‖) * ‖u‖ := by ring
    calc ‖bergmanKernel μ U z w - bergmanKernel μ U z w₀‖
        = ‖BergmanSpace.representative u z‖ := by rw [hrep (hcb₁ hz_cb)]
      _ ≤ C₁ * ‖u‖ := hb₁ u z hz_cb
      _ ≤ C₁ * ((C₂ / r) * ‖w - w₀‖) := mul_le_mul_of_nonneg_left hu_le hC₁
      _ = C₁ * (C₂ / r) * ‖w - w₀‖ := by ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hz_cont : ContinuousAt (fun z ↦ bergmanKernel μ U z w₀) z₀ :=
    (differentiableOn_bergmanKernel_left (μ := μ) hU hw₀).continuousOn.continuousAt
      (hU.mem_nhds hz₀)
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousAt_iff.mp hz_cont (ε / 2) (half_pos hε)
  let L : ℝ := C₁ * (C₂ / r) + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let δ : ℝ := min r (min δ₁ ((ε / 2) / L))
  refine ⟨δ, lt_min hr (lt_min hδ₁ (div_pos (half_pos hε) hL_pos)), fun p hp ↦ ?_⟩
  rw [Prod.dist_eq] at hp
  have hp1_r : p.1 ∈ ball z₀ r :=
    ((le_max_left _ _).trans_lt hp).trans_le (min_le_left _ _)
  have hp2_r : p.2 ∈ ball w₀ r :=
    ((le_max_right _ _).trans_lt hp).trans_le (min_le_left _ _)
  have hp1_δ₁ : dist p.1 z₀ < δ₁ :=
    ((le_max_left _ _).trans_lt hp).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp2_L : dist p.2 w₀ < (ε / 2) / L :=
    ((le_max_right _ _).trans_lt hp).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hterm1 : ‖bergmanKernel μ U p.1 p.2 - bergmanKernel μ U p.1 w₀‖ < ε / 2 := by
    calc ‖bergmanKernel μ U p.1 p.2 - bergmanKernel μ U p.1 w₀‖
        ≤ C₁ * (C₂ / r) * ‖p.2 - w₀‖ := hlip hp1_r hp2_r
      _ ≤ L * dist p.2 w₀ := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
      _ < L * ((ε / 2) / L) := mul_lt_mul_of_pos_left hp2_L hL_pos
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hL_pos.ne'
  have hterm2 : ‖bergmanKernel μ U p.1 w₀ - bergmanKernel μ U z₀ w₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁_bound hp1_δ₁
  rw [dist_eq_norm, show bergmanKernel μ U p.1 p.2 - bergmanKernel μ U z₀ w₀ =
    (bergmanKernel μ U p.1 p.2 - bergmanKernel μ U p.1 w₀) +
      (bergmanKernel μ U p.1 w₀ - bergmanKernel μ U z₀ w₀) by abel]
  linarith [norm_add_le (bergmanKernel μ U p.1 p.2 - bergmanKernel μ U p.1 w₀)
    (bergmanKernel μ U p.1 w₀ - bergmanKernel μ U z₀ w₀)]

private lemma analyticOnNhd_prod_ball_of_separate {K : ℂ × ℂ → ℂ} {r₀ : ℝ}
    (hcont : ContinuousOn K (ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀))
    (hd₁ : ∀ η ∈ ball (0 : ℂ) r₀, DifferentiableOn ℂ (fun ζ ↦ K (ζ, η)) (ball 0 r₀))
    (hd₂ : ∀ ζ ∈ ball (0 : ℂ) r₀, DifferentiableOn ℂ (fun η ↦ K (ζ, η)) (ball 0 r₀)) :
    AnalyticOnNhd ℂ K (ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀) := by
  let toPi : (ℂ × ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ])
    ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).prod
      (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)))
    (fun ⟨_, _⟩ ↦ rfl) (fun y ↦ funext fun i ↦ by fin_cases i <;> rfl)
  let S : Set (Fin 2 → ℂ) := toPi.symm ⁻¹' (ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀)
  have hS_open : IsOpen S := (isOpen_ball.prod isOpen_ball).preimage toPi.symm.continuous
  have hana_pi : AnalyticOnNhd ℂ (K ∘ toPi.symm) S :=
    ContinuousOn.analyticOnNhd_of_differentiableAt_update
      (hcont.comp toPi.symm.continuous.continuousOn fun _ hy ↦ hy) hS_open fun y hy i ↦ by
        fin_cases i
        · change DifferentiableAt ℂ (fun x ↦ (K ∘ toPi.symm) (Function.update y 0 x)) (y 0)
          have hfn : (fun x ↦ (K ∘ toPi.symm) (Function.update y 0 x)) = fun x ↦ K (x, y 1) :=
            funext fun x ↦ by dsimp only [Function.comp_apply, toPi]; congr 1
          rw [hfn]; exact (hd₁ (y 1) hy.2).differentiableAt (isOpen_ball.mem_nhds hy.1)
        · change DifferentiableAt ℂ (fun x ↦ (K ∘ toPi.symm) (Function.update y 1 x)) (y 1)
          have hfn : (fun x ↦ (K ∘ toPi.symm) (Function.update y 1 x)) = fun x ↦ K (y 0, x) :=
            funext fun x ↦ by dsimp only [Function.comp_apply, toPi]; congr 1
          rw [hfn]; exact (hd₂ (y 0) hy.1).differentiableAt (isOpen_ball.mem_nhds hy.2)
  intro p hp
  rw [show K = (K ∘ toPi.symm) ∘ toPi from funext fun _ ↦ by simp]
  exact (hana_pi (toPi p) (by simpa [S] using hp)).comp (toPi.analyticAt p)

private lemma eqOn_zero_ball_of_real_zero {f : ℂ → ℂ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hreal : ∀ t : ℝ, |t| < δ → f (t : ℂ) = 0) :
    EqOn f 0 (ball 0 R) := by
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 R).isPreconnected
    (mem_ball_self hR) (Filter.frequently_iff.mpr fun {V} hV ↦ ?_)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let t : ℝ := min (δ / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hε)
  refine ⟨(t : ℂ), hsub ⟨?_, by simp [ht_pos.ne']⟩,
    hreal t (by rw [abs_of_pos ht_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))⟩
  rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ht_pos.le]
  exact (min_le_right _ _).trans_lt (half_lt_self hε)

private lemma eqOn_zero_prod_ball_of_diag_conj {K : ℂ × ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hK : AnalyticOnNhd ℂ K (ball 0 r₀ ×ˢ ball 0 r₀))
    (hdiag : ∀ ζ ∈ ball (0 : ℂ) r₀, K (ζ, starRingEnd ℂ ζ) = 0) :
    ∀ ζ ∈ ball (0 : ℂ) (r₀ / 3), ∀ η ∈ ball (0 : ℂ) (r₀ / 3), K (ζ, η) = 0 := by
  let r : ℝ := r₀ / 3
  have hr : 0 < r := div_pos hr₀ (by norm_num)
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have hmem_pair {a b : ℂ} (hab : ‖a‖ + ‖b‖ < r₀) :
      (a + I * b, a - I * b) ∈ ball (0 : ℂ) r₀ ×ˢ ball (0 : ℂ) r₀ :=
    ⟨mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by simpa using hab)),
      mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by simpa using hab))⟩
  have hstep1 (u : ℝ) (hu : |u| < r) :
      EqOn (fun w : ℂ ↦ K ((u : ℂ) + I * w, (u : ℂ) - I * w)) 0 (ball 0 (2 * r)) := by
    have hmem {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) := hmem_pair (a := (u : ℂ)) (b := w) <| by
      rw [norm_real, Real.norm_eq_abs]
      have hwn := mem_ball_zero_iff.mp hw; dsimp only [r] at hu hwn; linarith
    refine eqOn_zero_ball_of_real_zero h2r h2r (DifferentiableOn.analyticOnNhd
      (fun w hw ↦ ((hK _ (hmem hw)).differentiableAt.comp w (by fun_prop)).differentiableWithinAt)
      isOpen_ball) fun t ht ↦ ?_
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) (2 * r) := by
      rwa [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
    exact (show starRingEnd ℂ ((u : ℂ) + I * (t : ℂ)) = (u : ℂ) - I * (t : ℂ) by
      simp [sub_eq_add_neg]) ▸ hdiag _ (hmem ht_mem).1
  have hstep2 (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) :
      EqOn (fun z : ℂ ↦ K (z + I * w, z - I * w)) 0 (ball 0 (2 * r)) := by
    have hmem {z : ℂ} (hz : z ∈ ball (0 : ℂ) (2 * r)) := hmem_pair (a := z) (b := w) <| by
      have hzn := mem_ball_zero_iff.mp hz; have hwn := mem_ball_zero_iff.mp hw
      dsimp only [r] at hzn hwn; linarith
    exact eqOn_zero_ball_of_real_zero h2r hr (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ ((hK _ (hmem hz)).differentiableAt.comp z (by fun_prop)).differentiableWithinAt)
      isOpen_ball) fun t ht ↦ hstep1 t ht (ball_subset_ball (by linarith : r ≤ 2 * r) hw)
  intro ζ hζ η hη
  let z : ℂ := (ζ + η) / 2
  let w : ℂ := -I * (ζ - η) / 2
  have hζn : ‖ζ‖ < r := mem_ball_zero_iff.mp hζ
  have hηn : ‖η‖ < r := mem_ball_zero_iff.mp hη
  have hz_mem : z ∈ ball (0 : ℂ) (2 * r) := mem_ball_zero_iff.mpr <| by
    rw [norm_div, norm_ofNat]; linarith [norm_add_le ζ η]
  have hw_mem : w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr <| by
    rw [norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_ofNat]; linarith [norm_sub_le ζ η]
  have hIw : I * w = (ζ - η) / 2 := by
    dsimp only [w]
    rw [show I * (-I * (ζ - η) / 2) = -(I * I) * (ζ - η) / 2 by ring, I_mul_I]; ring
  rw [← show z + I * w = ζ by rw [hIw]; dsimp only [z]; ring,
    ← show z - I * w = η by rw [hIw]; dsimp only [z]; ring]
  exact hstep2 w hw_mem hz_mem

end BergmanContinuityAndPolarization

end Complex

namespace PaperLib.Complex.HarishChandraDomain

open _root_.Complex

section IrreducibleBergman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Every ambient Hilbert space `E` carrying a `HarishChandraDomain` is nontrivial (`1 ≤ rank`). -/
theorem nontrivial (D : HarishChandraDomain E) : Nontrivial E := by
  obtain ⟨e, _, he, -⟩ := D.exists_spectral_frame 0
  let i₀ : Fin D.rank := ⟨0, D.rank_pos⟩
  refine ⟨⟨e i₀, 0, fun h0 ↦ ?_⟩⟩
  have hn := (he i₀).norm_eq_one
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

variable (D : HarishChandraDomain E)

/-- Strict positivity `0 < μ.real D.domain` of any additive Haar measure on `D.domain`. -/
theorem measureReal_domain_pos [MeasurableSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : 0 < μ.real D.domain := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  exact ENNReal.toReal_pos (D.isOpen_domain.measure_pos μ ⟨0, D.zero_mem_domain⟩).ne'
    D.isBounded_domain.measure_lt_top.ne

/-- Diagonal Bergman kernel formula `K_D(z, z) = (μ.real D)⁻¹ * (Re N(z, z)) ^ (-g(D))` on
`D.domain`. -/
theorem bergmanKernel_self [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ D.domain) :
    bergmanKernel μ D.domain z z =
      ((μ.real D.domain)⁻¹ : ℂ) * (((D.genericNorm z z).re ^ (-(D.genus : ℝ)) : ℝ) : ℂ) := by
  rw [bergmanKernel_of_automorphism (μ := μ) D.isOpen_domain (D.isBiholomorphicOn_symmetry z hz)
      hz hz,
    D.symmetry_self z hz,
    bergmanKernel_zero_zero D.isOpen_domain D.isBounded_domain D.zero_mem_domain D.balanced_domain,
    mul_conj', ← ofReal_pow, D.norm_det_fderiv_symmetry_sq z hz, ← D.genus_def]

/-- Real part of the diagonal Bergman kernel `(K_D(z, z)).re = (μ.real D)⁻¹ * (Re N(z, z)) ^ (-g)`
on `D.domain`. -/
theorem re_bergmanKernel_self [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ D.domain) :
    (bergmanKernel μ D.domain z z).re =
      (μ.real D.domain)⁻¹ * (D.genericNorm z z).re ^ (-(D.genus : ℝ)) := by
  rw [D.bergmanKernel_self μ hz, ← ofReal_inv, ← ofReal_mul, ofReal_re]

/-- Off-diagonal product identity `K_D(z, w) * N(z, w) ^ g(D) = (μ.real D)⁻¹` for all
`z, w ∈ D.domain`. -/
theorem bergmanKernel_mul_genericNorm_pow_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z w : E} (hz : z ∈ D.domain) (hw : w ∈ D.domain) :
    bergmanKernel μ D.domain z w * D.genericNorm z w ^ D.genus =
      ((μ.real D.domain)⁻¹ : ℂ) := by
  let Φ : E → E → ℂ := fun x y ↦
    bergmanKernel μ D.domain x y * D.genericNorm x y ^ D.genus - ((μ.real D.domain)⁻¹ : ℂ)
  obtain ⟨_, _, _, M, ε, P, hP, hsum⟩ := isSesquiPolynomial_iff.mp D.isSesquiPolynomial_genericNorm
  have hgen_diff_left (y : E) : Differentiable ℂ (fun x ↦ D.genericNorm x y) := by
    rw [show (fun x ↦ D.genericNorm x y) =
        fun x ↦ ∑ β : Fin M, (ε β : ℂ) * P β x * starRingEnd ℂ (P β y) from
      funext fun x ↦ hsum x y]
    exact Differentiable.fun_sum fun β _ ↦ ((hP β).const_mul _).mul_const _
  have hgen_cont : Continuous (fun p : E × E ↦ D.genericNorm p.1 p.2) := by
    rw [show (fun p : E × E ↦ D.genericNorm p.1 p.2) =
        fun p ↦ ∑ β : Fin M, (ε β : ℂ) * P β p.1 * starRingEnd ℂ (P β p.2) from
      funext fun p ↦ hsum p.1 p.2]
    exact continuous_finsetSum Finset.univ fun β _ ↦
      (continuous_const.mul ((hP β).continuous.comp continuous_fst)).mul
        (continuous_conj.comp ((hP β).continuous.comp continuous_snd))
  have hΦ_diag {x : E} (hx : x ∈ D.domain) : Φ x x = 0 := by
    have hr : 0 < (D.genericNorm x x).re := D.re_genericNorm_pos x hx
    have hpow : D.genericNorm x x ^ D.genus = (((D.genericNorm x x).re ^ D.genus : ℝ) : ℂ) := by
      rw [ofReal_pow, D.isSesquiPolynomial_genericNorm.ofReal_re_diag x]
    dsimp only [Φ]
    rw [D.bergmanKernel_self μ hx, hpow, mul_assoc, ← ofReal_mul, Real.rpow_neg hr.le,
      Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero D.genus hr.ne'), ofReal_one, mul_one,
      sub_self]
  have hΦ_conj (x y : E) : Φ y x = starRingEnd ℂ (Φ x y) := by
    dsimp only [Φ]
    rw [bergmanKernel_conj_symm μ D.domain x y, D.isSesquiPolynomial_genericNorm.conj_symm x y,
      map_sub, map_mul, map_pow, map_inv₀, conj_ofReal]
  have hΦ_diff {y : E} (hy : y ∈ D.domain) : DifferentiableOn ℂ (fun x ↦ Φ x y) D.domain :=
    (((differentiableOn_bergmanKernel_left D.isOpen_domain hy).mul
      ((hgen_diff_left y).differentiableOn.pow D.genus)).sub (differentiableOn_const _))
  have hΦ_cont : ContinuousOn (fun p : E × E ↦ Φ p.1 p.2) (D.domain ×ˢ D.domain) :=
    (((continuousOn_bergmanKernel (μ := μ) D.isOpen_domain).mul
      (hgen_cont.pow D.genus).continuousOn).sub continuousOn_const)
  have hΦ_ana : AnalyticOnNhd ℂ (fun x ↦ Φ x w) D.domain :=
    (hΦ_diff hw).analyticOnNhd_of_finiteDimensional D.isOpen_domain
  suffices hzero : EqOn (fun x ↦ Φ x w) 0 D.domain from sub_eq_zero.mp (hzero hz)
  refine hΦ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero D.convex_domain.isPreconnected hw ?_
  obtain ⟨r₀, hr₀, hball_D⟩ := Metric.isOpen_iff.mp D.isOpen_domain w hw
  filter_upwards [ball_mem_nhds w (div_pos hr₀ (by norm_num : (0 : ℝ) < 4))] with x hx
  let v : E := x - w
  have hv_lt : ‖v‖ < r₀ / 4 := mem_ball_iff_norm.mp hx
  have hmem_slice {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 4) : w + ξ • v ∈ D.domain := by
    refine hball_D ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    nlinarith [mem_ball_zero_iff.mp hξ, norm_nonneg ξ, norm_nonneg v]
  let K : ℂ × ℂ → ℂ := fun p ↦ Φ (w + p.1 • v) (w + starRingEnd ℂ p.2 • v)
  have hconj_mem {η : ℂ} (hη : η ∈ ball (0 : ℂ) 4) : starRingEnd ℂ η ∈ ball (0 : ℂ) 4 := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hη
  have hK_cont : ContinuousOn K (ball 0 4 ×ˢ ball 0 4) :=
    hΦ_cont.comp (((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
      (continuous_const.add ((continuous_conj.comp continuous_snd).smul
        continuous_const))).continuousOn)
      fun p hp ↦ ⟨hmem_slice hp.1, hmem_slice (hconj_mem hp.2)⟩
  have hK_d1 {η : ℂ} (hη : η ∈ ball (0 : ℂ) 4) :
      DifferentiableOn ℂ (fun ζ ↦ K (ζ, η)) (ball 0 4) :=
    (hΦ_diff (hmem_slice (hconj_mem hη))).comp
      ((differentiable_const w).add (differentiable_id.smul_const v)).differentiableOn
      fun _ hζ ↦ hmem_slice hζ
  have hK_d2 {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 4) :
      DifferentiableOn ℂ (fun η ↦ K (ζ, η)) (ball 0 4) := fun η hη ↦ by
    have h1 : AnalyticAt ℂ (fun ξ ↦ K (ξ, starRingEnd ℂ ζ)) (starRingEnd ℂ η) :=
      (hK_d1 (hconj_mem hζ)).analyticAt (isOpen_ball.mem_nhds (hconj_mem hη))
    have h2 : AnalyticAt ℂ (fun ξ ↦ starRingEnd ℂ (K (starRingEnd ℂ ξ, starRingEnd ℂ ζ))) η :=
      TauCeti.analyticAt_conj_conj_iff.mpr h1
    rw [show (fun ξ ↦ K (ζ, ξ)) =
        fun ξ ↦ starRingEnd ℂ (K (starRingEnd ℂ ξ, starRingEnd ℂ ζ)) from funext fun ξ ↦ by
      dsimp only [K]; rw [RingHomCompTriple.comp_apply, RingHom.id_apply, hΦ_conj]]
    exact h2.differentiableAt.differentiableWithinAt
  have hK_ana : AnalyticOnNhd ℂ K (ball 0 4 ×ˢ ball 0 4) :=
    analyticOnNhd_prod_ball_of_separate hK_cont (fun _ hη ↦ hK_d1 hη) (fun _ hζ ↦ hK_d2 hζ)
  have hK_zero := eqOn_zero_prod_ball_of_diag_conj (by norm_num : (0 : ℝ) < 4) hK_ana fun ζ hζ ↦ by
    dsimp only [K]; rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact hΦ_diag (hmem_slice hζ)
  simpa [K, v] using hK_zero 1 (by rw [mem_ball_zero_iff]; norm_num) 0
    (by rw [mem_ball_zero_iff]; norm_num)

/-- Nonvanishing of the off-diagonal generic norm `D.genericNorm z w ≠ 0` for all `z, w ∈ D.domain`,
valid without external measure-space assumptions on `E`. -/
theorem genericNorm_ne_zero {z w : E} (hz : z ∈ D.domain) (hw : w ∈ D.domain) :
    D.genericNorm z w ≠ 0 := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  let μ : Measure E := Measure.addHaar
  have hmul := D.bergmanKernel_mul_genericNorm_pow_eq μ hz hw
  have hvol : ((μ.real D.domain)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.mpr (D.measureReal_domain_pos μ).ne')
  intro h0
  rw [h0, zero_pow (by have := D.two_le_genus; omega), mul_zero] at hmul
  exact hvol hmul.symm

/-- **Bergman kernel formula on a Harish-Chandra domain**: for all `z, w ∈ D.domain`,
`K_D(z, w) = (μ.real D)⁻¹ * (N(z, w) ^ g(D))⁻¹`. -/
theorem bergmanKernel_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z w : E} (hz : z ∈ D.domain) (hw : w ∈ D.domain) :
    bergmanKernel μ D.domain z w =
      ((μ.real D.domain)⁻¹ : ℂ) * (D.genericNorm z w ^ D.genus)⁻¹ :=
  (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero D.genus (D.genericNorm_ne_zero hz hw))).mpr
    (D.bergmanKernel_mul_genericNorm_pow_eq μ hz hw)

/-- **Bergman metric proportionality**: on `D.domain`, the Bergman metric equals `g(D)` times the
canonical Kähler metric `D.kahlerMetric`. -/
theorem bergmanMetric_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ D.domain) :
    bergmanMetric μ D.domain z = (D.genus : ℝ) • D.kahlerMetric z := by
  let c₀ : ℝ := Real.log (μ.real D.domain)⁻¹
  have hvol_pos : 0 < (μ.real D.domain)⁻¹ := inv_pos.mpr (D.measureReal_domain_pos μ)
  have hev : bergmanPotential μ D.domain =ᶠ[𝓝 z]
      (fun _ : E ↦ ((c₀ : ℂ)).re) + (D.genus : ℝ) • D.kahlerPotential := by
    filter_upwards [D.isOpen_domain.mem_nhds hz] with y hy
    have hy_pos : 0 < (D.genericNorm y y).re := D.re_genericNorm_pos y hy
    rw [bergmanPotential_def, D.re_bergmanKernel_self μ hy,
      Real.log_mul hvol_pos.ne' (Real.rpow_pos_of_pos hy_pos _).ne',
      Real.log_rpow hy_pos, Pi.add_apply, Pi.smul_apply, D.kahlerPotential_def, ofReal_re,
      smul_eq_mul]
    dsimp only [c₀]; ring
  have hcd_pot : ContDiffAt ℝ 2 ((D.genus : ℝ) • D.kahlerPotential) z :=
    contDiffAt_const.smul
      ((D.contDiffOn_kahlerPotential.contDiffAt (D.isOpen_domain.mem_nhds hz)).of_le le_top)
  rw [bergmanMetric_apply, TauCeti.leviForm_congr_of_eventuallyEq hev,
    TauCeti.leviForm_add contDiffAt_const hcd_pot,
    TauCeti.leviForm_re_eq_zero (contDiffAt_const (c := (c₀ : ℂ))), zero_add,
    TauCeti.leviForm_smul, ← D.kahlerMetric_def]
  exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by simp [real_smul]

/-- Sesquilinear evaluation form of `HarishChandraDomain.bergmanMetric_eq`. -/
theorem bergmanMetric_apply_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ D.domain) (u v : E) :
    bergmanMetric μ D.domain z u v = (D.genus : ℂ) * D.kahlerMetric z u v := by
  rw [D.bergmanMetric_eq μ hz, LinearMap.smul_apply, LinearMap.smul_apply, real_smul,
    ofReal_natCast]

end IrreducibleBergman

end PaperLib.Complex.HarishChandraDomain

namespace Complex

open PaperLib.Complex

section UnitBallAndDiskBergman

/-- The genus of `unitBallHarishChandraDomain E` on a nontrivial finite-dimensional complex Hilbert
space `E` is `Module.finrank ℂ E + 1`. -/
@[simp] theorem unitBallHarishChandraDomain_genus (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] :
    (unitBallHarishChandraDomain E).genus = Module.finrank ℂ E + 1 := by
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
  rw [HarishChandraDomain.genus_def, unitBallHarishChandraDomain_peirceDim]
  omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- On the open Hilbert unit ball `ball (0 : E) 1` (`[Nontrivial E]`), the Bergman metric equals
`(Module.finrank ℂ E + 1)` times `(unitBallHarishChandraDomain E).kahlerMetric`. -/
theorem bergmanMetric_unitBall [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {z : E} (hz : z ∈ Metric.ball (0 : E) 1) :
    bergmanMetric μ (Metric.ball (0 : E) 1) z =
      (Module.finrank ℂ E + 1 : ℝ) • (unitBallHarishChandraDomain E).kahlerMetric z := by
  have hz' : z ∈ (unitBallHarishChandraDomain E).domain := by simpa using hz
  simpa using (unitBallHarishChandraDomain E).bergmanMetric_eq μ hz'

/-- On the open unit disk `ball (0 : ℂ) 1`, the Bergman metric equals `2` times the canonical
Poincaré–Kähler metric `unitDiskHarishChandraDomain.kahlerMetric`. -/
theorem bergmanMetric_unitDisk (μ : Measure ℂ) [μ.IsAddHaarMeasure] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bergmanMetric μ (Metric.ball (0 : ℂ) 1) z =
      (2 : ℝ) • unitDiskHarishChandraDomain.kahlerMetric z := by
  have hz' : z ∈ unitDiskHarishChandraDomain.domain := by simpa using hz
  simpa using unitDiskHarishChandraDomain.bergmanMetric_eq μ hz'

/-- Half the Bergman metric on `ball (0 : ℂ) 1` recovers the canonical unit-disk Kähler metric. -/
theorem half_smul_bergmanMetric_unitDisk (μ : Measure ℂ) [μ.IsAddHaarMeasure] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (2⁻¹ : ℝ) • bergmanMetric μ (Metric.ball (0 : ℂ) 1) z =
      unitDiskHarishChandraDomain.kahlerMetric z := by
  rw [bergmanMetric_unitDisk μ hz, smul_smul]; norm_num

end UnitBallAndDiskBergman

/-! ### Part 2: Product Bergman kernel and metric splitting on `piLpDomain` -/

section ProductBergmanSplitting

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]
  [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]

/-- **Product Bergman kernel multiplicativity** on `piLpDomain (fun j ↦ (D j).domain)`. -/
theorem bergmanKernel_piLpDomain (D : ∀ j, HarishChandraDomain (E j))
    (μ : ∀ j, Measure (E j)) [∀ j, (μ j).IsAddHaarMeasure]
    {z w : PiLp 2 E} (hz : z ∈ piLpDomain fun j ↦ (D j).domain)
    (hw : w ∈ piLpDomain fun j ↦ (D j).domain) :
    bergmanKernel (piLpMeasure μ) (piLpDomain fun j ↦ (D j).domain) z w =
      ∏ j, bergmanKernel (μ j) (D j).domain (z j) (w j) := by
  rw [piLpDomain_def]
  exact bergmanKernel_piLp μ (fun j ↦ (D j).isOpen_domain) (mem_piLpDomain_iff.mp hz)
    (mem_piLpDomain_iff.mp hw)

/-- **Product Bergman metric splitting**: on `piLpDomain (fun j ↦ (D j).domain)`, the Bergman
metric equals `scaledProductMetric D (fun j ↦ ((D j).genus : ℝ))`. -/
theorem bergmanMetric_piLpDomain (D : ∀ j, HarishChandraDomain (E j))
    (μ : ∀ j, Measure (E j)) [∀ j, (μ j).IsAddHaarMeasure]
    {z : PiLp 2 E} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) :
    bergmanMetric (piLpMeasure μ) (piLpDomain fun j ↦ (D j).domain) z =
      scaledProductMetric D (fun j ↦ ((D j).genus : ℝ)) z := by
  let U : Set (PiLp 2 E) := piLpDomain fun j ↦ (D j).domain
  have hU : IsOpen U := isOpen_piLpDomain fun j ↦ (D j).isOpen_domain
  let c₀ : ℝ := ∑ j, Real.log ((μ j).real (D j).domain)⁻¹
  have hev : bergmanPotential (piLpMeasure μ) U =ᶠ[𝓝 z]
      (fun _ : PiLp 2 E ↦ ((c₀ : ℂ)).re) +
        scaledProductPotential D (fun j ↦ ((D j).genus : ℝ)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    have hyj (j : ι) : y j ∈ (D j).domain := mem_piLpDomain_iff.mp hy j
    have hK_prod : (bergmanKernel (piLpMeasure μ) U y y).re =
        ∏ j, (bergmanKernel (μ j) (D j).domain (y j) (y j)).re := by
      have hself (j : ι) : bergmanKernel (μ j) (D j).domain (y j) (y j) =
          ((bergmanKernel (μ j) (D j).domain (y j) (y j)).re : ℂ) := Complex.ext rfl (by simp)
      rw [bergmanKernel_piLpDomain D μ hy hy, Finset.prod_congr rfl fun j _ ↦ hself j,
        ← ofReal_prod, ofReal_re]
    have hK_pos (j : ι) : 0 < (bergmanKernel (μ j) (D j).domain (y j) (y j)).re :=
      re_bergmanKernel_self_pos (D j).isOpen_domain (D j).isBounded_domain (hyj j)
    rw [bergmanPotential_def, hK_prod, Real.log_prod fun j _ ↦ (hK_pos j).ne',
      Pi.add_apply, ofReal_re, scaledProductPotential_def]
    dsimp only [c₀]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv_pos : 0 < ((μ j).real (D j).domain)⁻¹ :=
      inv_pos.mpr ((D j).measureReal_domain_pos (μ j))
    have hn_pos : 0 < ((D j).genericNorm (y j) (y j)).re := (D j).re_genericNorm_pos _ (hyj j)
    rw [(D j).re_bergmanKernel_self (μ j) (hyj j),
      Real.log_mul hv_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos, (D j).kahlerPotential_def]
    ring
  have hcd_pot : ContDiffAt ℝ 2 (scaledProductPotential D (fun j ↦ ((D j).genus : ℝ))) z :=
    ((contDiffOn_scaledProductPotential D _).contDiffAt (hU.mem_nhds hz)).of_le le_top
  rw [bergmanMetric_apply, TauCeti.leviForm_congr_of_eventuallyEq hev,
    TauCeti.leviForm_add contDiffAt_const hcd_pot,
    TauCeti.leviForm_re_eq_zero (contDiffAt_const (c := (c₀ : ℂ))), zero_add,
    ← scaledProductMetric_def]

/-- Half the product Bergman metric on the standard `r`-polydisk equals the unscaled standard
polydisk Kähler metric `scaledProductMetric (standardPolydiskHarishChandraFamily r) (fun _ ↦ 1)`. -/
theorem half_smul_bergmanMetric_standardPolydisk {r : ℕ}
    (μ : Fin r → Measure ℂ) [∀ i, (μ i).IsAddHaarMeasure]
    {z : PiLp 2 fun _ : Fin r ↦ ℂ}
    (hz : z ∈ piLpDomain fun i ↦ (standardPolydiskHarishChandraFamily r i).domain) :
    (2⁻¹ : ℝ) • bergmanMetric (piLpMeasure μ)
        (piLpDomain fun i ↦ (standardPolydiskHarishChandraFamily r i).domain) z =
      scaledProductMetric (standardPolydiskHarishChandraFamily r) (fun _ ↦ 1) z := by
  rw [bergmanMetric_piLpDomain (standardPolydiskHarishChandraFamily r) μ hz]
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, real_smul,
    scaledProductMetric_apply _ _ hz, scaledProductMetric_apply _ _ hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [standardPolydiskHarishChandraFamily_apply, unitDiskHarishChandraDomain_genus,
    Nat.cast_ofNat, ofReal_inv, ofReal_ofNat, ofReal_one]
  ring

end ProductBergmanSplitting

/-! ### Part 3: Classical Type $\mathrm{I}_{p,q}$ rectangular contractive matrix domain -/

section RectangularMatrixHarishChandra

/-- Classical Type $\mathrm{I}_{p,q}$ Harish-Chandra bounded symmetric domain
$D^{\mathrm{I}}_{p,q}$ on `EuclideanSpace ℂ (Fin p × Fin q)` (`p, q ≥ 1`), with
`rank = min p q`, `peirceDim = p + q - 2`, `genus = p + q`, and Potapov–Hua symmetries. -/
noncomputable def matrixHarishChandraDomain (p q : ℕ) [NeZero p] [NeZero q] :
    HarishChandraDomain (EuclideanSpace ℂ (Fin p × Fin q)) where
  jordan := matrixJordanTriple p q
  domain := matrixBall p q
  rank := min p q
  genericNorm := matrixGenericNorm p q
  peirceDim := p + q - 2
  symmetry := matrixMobius p q
  rank_pos := le_min (NeZero.pos p) (NeZero.pos q)
  isOpen_domain := isOpen_matrixBall p q
  isBounded_domain := isBounded_matrixBall p q
  convex_domain := convex_matrixBall p q
  balanced_domain Z hZ c hc := balanced_matrixBall p q c hc ⟨Z, hZ, rfl⟩
  zero_mem_domain := zero_mem_matrixBall p q
  isSesquiPolynomial_genericNorm := isSesquiPolynomial_matrixGenericNorm p q
  genericNorm_neg := matrixGenericNorm_neg p q
  re_genericNorm_pos _ hZ := re_matrixGenericNorm_pos hZ
  isCompact_sublevel _ hε := isCompact_matrixBall_sublevel p q hε
  card_le_rank_of_isUnitTripotent e he horth := matrix_tripotent_rank_le_min e he horth
  exists_spectral_frame := exists_matrixBall_svd_tripotents p q
  genericNorm_sum_isUnitTripotent e he horth ζ η :=
    matrixGenericNorm_sum_isUnitTripotent e he horth ζ η
  leviForm_potential_zero u v := by
    rw [show (fun z ↦ -Real.log (matrixGenericNorm p q z z).re) = matrixPotential p q from
      funext fun z ↦ (matrixPotential_def p q z).symm]
    exact leviForm_matrixPotential_zero p q u v
  re_leviForm_leviForm_potential_zero u v := by
    rw [show (fun w ↦ -Real.log (matrixGenericNorm p q w w).re) = matrixPotential p q from
      funext fun w ↦ (matrixPotential_def p q w).symm]
    exact re_leviForm_leviForm_matrixPotential_zero p q u v
  symmetry_self a _ := matrixMobius_self p q a
  symmetry_zero _ ha := matrixMobius_zero_right ha
  isBiholomorphicOn_symmetry _ ha := isBiholomorphicOn_matrixMobius ha
  leviForm_potential_symmetry _ ha _ hz u v := by
    rw [show (fun w ↦ -Real.log (matrixGenericNorm p q w w).re) = matrixPotential p q from
      funext fun w ↦ (matrixPotential_def p q w).symm]
    exact leviForm_matrixPotential_matrixMobius ha hz u v
  norm_det_fderiv_symmetry_sq a ha := by
    have hp : 1 ≤ p := NeZero.pos p
    have hq : 1 ≤ q := NeZero.pos q
    rw [show p + q - 2 + 2 = p + q by omega, Nat.cast_add]
    exact norm_det_fderiv_matrixMobius_sq ha

@[simp] theorem matrixHarishChandraDomain_jordan (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).jordan = matrixJordanTriple p q := by rfl

@[simp] theorem matrixHarishChandraDomain_domain (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).domain = matrixBall p q := by rfl

@[simp] theorem matrixHarishChandraDomain_rank (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).rank = min p q := by rfl

@[simp] theorem matrixHarishChandraDomain_genericNorm (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).genericNorm = matrixGenericNorm p q := by rfl

@[simp] theorem matrixHarishChandraDomain_peirceDim (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).peirceDim = p + q - 2 := by rfl

@[simp] theorem matrixHarishChandraDomain_genus (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).genus = p + q := by
  have hp : 1 ≤ p := NeZero.pos p
  have hq : 1 ≤ q := NeZero.pos q
  rw [HarishChandraDomain.genus_def, matrixHarishChandraDomain_peirceDim]; omega

@[simp] theorem matrixHarishChandraDomain_symmetry (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).symmetry = matrixMobius p q := by rfl

/-- Every classical Type $\mathrm{I}_{p,q}$ rectangular contractive matrix domain (`p, q ≥ 1`) is
irreducible in the Peirce–Jordan spin sense. -/
theorem isIrreducible_matrixHarishChandraDomain (p q : ℕ) [NeZero p] [NeZero q] :
    (matrixHarishChandraDomain p q).IsIrreducible := by
  rw [HarishChandraDomain.isIrreducible_iff, matrixHarishChandraDomain_jordan,
    matrixHarishChandraDomain_rank]
  exact fun e he horth _ _ hik ↦ exists_matrixJordanTriple_spin_element e he horth hik

end RectangularMatrixHarishChandra

/-! ### Part 4: Generic-norm power identity and topological properness of holomorphic isometries -/

section PropernessOfIsometries

/-- Underlying `Set.MapsTo` property of a holomorphic Kähler isometry. -/
theorem IsHolomorphicIsometryOn.mapsTo {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] {g₁ : V₁ → V₁ →ₗ⋆[ℂ] V₁ →ₗ[ℂ] ℂ}
    {g₂ : V₂ → V₂ →ₗ⋆[ℂ] V₂ →ₗ[ℂ] ℂ} {U₁ : Set V₁} {W : Set V₂} {F : V₁ → V₂}
    (hF : IsHolomorphicIsometryOn g₁ g₂ U₁ W F) : MapsTo F U₁ W :=
  (isHolomorphicIsometryOn_iff.mp hF).1

section ScaledProductProperness

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  {E₁ : ι₁ → Type*} [∀ j, NormedAddCommGroup (E₁ j)] [∀ j, InnerProductSpace ℂ (E₁ j)]
  [∀ j, FiniteDimensional ℂ (E₁ j)]
  {E₂ : ι₂ → Type*} [∀ l, NormedAddCommGroup (E₂ l)] [∀ l, InnerProductSpace ℂ (E₂ l)]
  [∀ l, FiniteDimensional ℂ (E₂ l)]
  {D : ∀ j, HarishChandraDomain (E₁ j)} {Ω : ∀ l, HarishChandraDomain (E₂ l)}
  {lam : ι₁ → ℝ} {μ' : ι₂ → ℝ} {F : PiLp 2 E₁ → PiLp 2 E₂}

/-- **Global generic-norm real-power product identity**: any basepoint-preserving (`F 0 = 0`)
holomorphic isometry between scaled direct products of Harish-Chandra domains satisfies
`∏ l, (Re N_{Ω_l}(F_l(z), F_l(z))) ^ (μ' l) = ∏ j, (Re N_{D_j}(z_j, z_j)) ^ (lam j)` on the
source product domain. -/
theorem IsHolomorphicIsometryOn.prod_genericNorm_rpow_eq
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ')
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    (hF0 : F 0 = 0) {z : PiLp 2 E₁} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) :
    ∏ l, ((Ω l).genericNorm (F z l) (F z l)).re ^ (μ' l) =
      ∏ j, ((D j).genericNorm (z j) (z j)).re ^ (lam j) := by
  let U : Set (PiLp 2 E₁) := piLpDomain fun j ↦ (D j).domain
  let W : Set (PiLp 2 E₂) := piLpDomain fun l ↦ (Ω l).domain
  have hU_open : IsOpen U := isOpen_piLpDomain fun j ↦ (D j).isOpen_domain
  have hW_open : IsOpen W := isOpen_piLpDomain fun l ↦ (Ω l).isOpen_domain
  obtain ⟨hFM, hFd, hF_met⟩ := isHolomorphicIsometryOn_iff.mp hF
  refine (eq_and_prod_rpow_eq_of_leviForm_sum_neg_log_eq hU_open
    (balanced_piLpDomain fun j ↦ (D j).balanced_domain)
    (fun j ↦ (D j).isSesquiPolynomial_genericNorm)
    (fun l ↦ (Ω l).isSesquiPolynomial_genericNorm)
    (fun j ↦ (PiLp.proj (𝕜 := ℂ) 2 E₁ j).differentiable.differentiableOn) (fun _ ↦ rfl)
    (fun l ↦ (PiLp.proj (𝕜 := ℂ) 2 E₂ l).differentiable.comp_differentiableOn hFd)
    (fun l ↦ by simp [hF0])
    (fun j w hw ↦ (D j).re_genericNorm_pos (w j) (mem_piLpDomain_iff.mp hw j))
    (fun l w hw ↦ (Ω l).re_genericNorm_pos (F w l) (mem_piLpDomain_iff.mp (hFM hw) l))
    lam μ' fun w hw ↦ ?_).2 z hz
  have hpot₁ : (fun x : PiLp 2 E₁ ↦ ∑ j, lam j *
      (-Real.log ((D j).genericNorm (PiLp.proj (𝕜 := ℂ) 2 E₁ j x)
        (PiLp.proj (𝕜 := ℂ) 2 E₁ j x)).re)) = scaledProductPotential D lam :=
    funext fun x ↦ by simp [scaledProductPotential_def, HarishChandraDomain.kahlerPotential_def]
  have hpot₂ : (fun x : PiLp 2 E₁ ↦ ∑ l, μ' l *
      (-Real.log ((Ω l).genericNorm ((PiLp.proj (𝕜 := ℂ) 2 E₂ l ∘ F) x)
        ((PiLp.proj (𝕜 := ℂ) 2 E₂ l ∘ F) x)).re)) = scaledProductPotential Ω μ' ∘ F :=
    funext fun x ↦ by simp [scaledProductPotential_def, HarishChandraDomain.kahlerPotential_def]
  have hFc2 : ContDiffAt ℂ 2 F w :=
    (hFd.contDiffOn_of_finiteDimensional hU_open).contDiffAt (hU_open.mem_nhds hw)
  have hΩc2 : ContDiffAt ℝ 2 (scaledProductPotential Ω μ') (F w) :=
    ((contDiffOn_scaledProductPotential Ω μ').contDiffAt (hW_open.mem_nhds (hFM hw))).of_le le_top
  rw [hpot₁, hpot₂, ← scaledProductMetric_def]
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  rw [TauCeti.leviForm_comp_apply hΩc2 hFc2, ← scaledProductMetric_def]
  exact hF_met w hw u v

private lemma isProperMap_scaledProduct_of_map_zero
    (hlam : ∀ j, 0 < lam j) (hμ' : ∀ l, 0 < μ' l)
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ')
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F)
    (hF0 : F 0 = 0) :
    IsProperMap (hF.mapsTo.restrict F (piLpDomain fun j ↦ (D j).domain)
      (piLpDomain fun l ↦ (Ω l).domain)) := by
  let U : Set (PiLp 2 E₁) := piLpDomain fun j ↦ (D j).domain
  let W : Set (PiLp 2 E₂) := piLpDomain fun l ↦ (Ω l).domain
  obtain ⟨_, hFd, _⟩ := isHolomorphicIsometryOn_iff.mp hF
  let f : U → W := hF.mapsTo.restrict F U W
  have hf_cont : Continuous f :=
    (hFd.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf_cont, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  have hg_min (l : ι₂) : ∃ ε > 0, ∀ y ∈ K, ε ≤ ((Ω l).genericNorm (y.1 l) (y.1 l)).re := by
    have hcont : Continuous (fun y : W ↦ ((Ω l).genericNorm (y.1 l) (y.1 l)).re) :=
      (Ω l).isSesquiPolynomial_genericNorm.contDiff_diag.continuous.comp
        ((PiLp.continuous_apply 2 E₂ l).comp continuous_subtype_val)
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hK_ne hcont.continuousOn
    exact ⟨_, (Ω l).re_genericNorm_pos _ (mem_piLpDomain_iff.mp y₀.2 l), hmin⟩
  choose ε hε_pos hε_le using hg_min
  let δ : ℝ := ∏ l, (ε l) ^ (μ' l)
  have hδ_pos : 0 < δ := Finset.prod_pos fun l _ ↦ Real.rpow_pos_of_pos (hε_pos l) _
  let C : ∀ j, Set (E₁ j) := fun j ↦
    {x ∈ (D j).domain | δ ^ (lam j)⁻¹ ≤ ((D j).genericNorm x x).re}
  have hC_comp (j : ι₁) : IsCompact (C j) :=
    (D j).isCompact_sublevel (δ ^ (lam j)⁻¹) (Real.rpow_pos_of_pos hδ_pos _)
  let eL : PiLp 2 E₁ ≃L[ℂ] (∀ j, E₁ j) := PiLp.continuousLinearEquiv 2 ℂ E₁
  let M_amb : Set (PiLp 2 E₁) := eL.symm '' (Set.univ.pi C)
  have hM_amb_sub : M_amb ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; exact mem_piLpDomain_iff.mpr fun j ↦ (hx j trivial).1
  let M_sub : Set U := (Subtype.val : U → PiLp 2 E₁) ⁻¹' M_amb
  have hM_sub_comp : IsCompact M_sub := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hM_amb_sub]
    exact (isCompact_univ_pi hC_comp).image eL.symm.continuous
  refine hM_sub_comp.of_isClosed_subset (hK.isClosed.preimage hf_cont) fun z hz ↦ ?_
  refine ⟨eL z.1, fun j _ ↦ ⟨mem_piLpDomain_iff.mp z.2 j, ?_⟩, eL.symm_apply_apply z.1⟩
  have hδ_le_prod : δ ≤ ∏ j', ((D j').genericNorm (z.1 j') (z.1 j')).re ^ (lam j') :=
    (Finset.prod_le_prod₀ (fun l _ ↦ Real.rpow_nonneg (hε_pos l).le _) fun l _ ↦
      Real.rpow_le_rpow (hε_pos l).le (hε_le l (f z) hz) (hμ' l).le).trans_eq
      (hF.prod_genericNorm_rpow_eq hF0 z.2)
  have hr_pos (j' : ι₁) : 0 < ((D j').genericNorm (z.1 j') (z.1 j')).re :=
    (D j').re_genericNorm_pos _ (mem_piLpDomain_iff.mp z.2 j')
  have hr_le1 (j' : ι₁) : ((D j').genericNorm (z.1 j') (z.1 j')).re ≤ 1 :=
    (D j').re_genericNorm_le_one (mem_piLpDomain_iff.mp z.2 j')
  have hprod_le : ∏ j', ((D j').genericNorm (z.1 j') (z.1 j')).re ^ (lam j') ≤
      ((D j).genericNorm (z.1 j) (z.1 j)).re ^ (lam j) := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hr_pos j).le _)
      (Finset.prod_le_one₀ (fun x _ ↦ Real.rpow_nonneg (hr_pos x).le _)
        fun x _ ↦ Real.rpow_le_one (hr_pos x).le (hr_le1 x) (hlam x).le)
  calc δ ^ (lam j)⁻¹
      ≤ (((D j).genericNorm (z.1 j) (z.1 j)).re ^ (lam j)) ^ (lam j)⁻¹ :=
        Real.rpow_le_rpow hδ_pos.le (hδ_le_prod.trans hprod_le) (inv_nonneg.mpr (hlam j).le)
    _ = ((D j).genericNorm (z.1 j) (z.1 j)).re := by
        rw [← Real.rpow_mul (hr_pos j).le, mul_inv_cancel₀ (hlam j).ne', Real.rpow_one]

/-- **Topological properness of holomorphic isometries between scaled product domains**: assuming
positive scaling weights `∀ j, 0 < lam j` and `∀ l, 0 < μ' l`, every holomorphic Kähler isometry
`F` between `piLpDomain (fun j ↦ (D j).domain)` and `piLpDomain (fun l ↦ (Ω l).domain)` restricts
to a proper map (without requiring `F 0 = 0`). -/
theorem IsHolomorphicIsometryOn.isProperMap_scaledProduct
    (hlam : ∀ j, 0 < lam j) (hμ' : ∀ l, 0 < μ' l)
    (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ')
      (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun l ↦ (Ω l).domain) F) :
    IsProperMap (hF.mapsTo.restrict F (piLpDomain fun j ↦ (D j).domain)
      (piLpDomain fun l ↦ (Ω l).domain)) := by
  let U : Set (PiLp 2 E₁) := piLpDomain fun j ↦ (D j).domain
  let W : Set (PiLp 2 E₂) := piLpDomain fun l ↦ (Ω l).domain
  have hU_open : IsOpen U := isOpen_piLpDomain fun j ↦ (D j).isOpen_domain
  have hW_open : IsOpen W := isOpen_piLpDomain fun l ↦ (Ω l).isOpen_domain
  obtain ⟨hFM, hFd, hF_met⟩ := isHolomorphicIsometryOn_iff.mp hF
  let a : PiLp 2 E₂ := F 0
  have hal (l : ι₂) : a l ∈ (Ω l).domain :=
    mem_piLpDomain_iff.mp (hFM (zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain)) l
  choose ψ_inv hψ_inv_bihol hleft hright using
    fun l ↦ ((Ω l).isBiholomorphicOn_symmetry (a l) (hal l)).exists_symm
  let e₂ : PiLp 2 E₂ ≃L[ℂ] (∀ l, E₂ l) := PiLp.continuousLinearEquiv 2 ℂ E₂
  let Ψ : PiLp 2 E₂ → PiLp 2 E₂ := fun y ↦ e₂.symm fun l ↦ (Ω l).symmetry (a l) (y l)
  let Ψ_inv : PiLp 2 E₂ → PiLp 2 E₂ := fun y ↦ e₂.symm fun l ↦ ψ_inv l (y l)
  have hΨ_M : MapsTo Ψ W W := fun y hy ↦ mem_piLpDomain_iff.mpr fun l ↦
    (isBiholomorphicOn_iff.mp ((Ω l).isBiholomorphicOn_symmetry (a l) (hal l))).2.1.mapsTo
      (mem_piLpDomain_iff.mp hy l)
  have hΨ_inv_M : MapsTo Ψ_inv W W := fun y hy ↦ mem_piLpDomain_iff.mpr fun l ↦
    (isBiholomorphicOn_iff.mp (hψ_inv_bihol l)).2.1.mapsTo (mem_piLpDomain_iff.mp hy l)
  have hΨ_diff : DifferentiableOn ℂ Ψ W := e₂.symm.differentiable.comp_differentiableOn <|
    differentiableOn_pi.mpr fun l ↦
      ((isBiholomorphicOn_iff.mp ((Ω l).isBiholomorphicOn_symmetry (a l) (hal l))).1).comp
        (PiLp.proj (𝕜 := ℂ) 2 E₂ l).differentiable.differentiableOn
        fun y hy ↦ mem_piLpDomain_iff.mp hy l
  have hΨ_inv_diff : DifferentiableOn ℂ Ψ_inv W := e₂.symm.differentiable.comp_differentiableOn <|
    differentiableOn_pi.mpr fun l ↦
      ((isBiholomorphicOn_iff.mp (hψ_inv_bihol l)).1).comp
        (PiLp.proj (𝕜 := ℂ) 2 E₂ l).differentiable.differentiableOn
        fun y hy ↦ mem_piLpDomain_iff.mp hy l
  have hΨ_fd {y : PiLp 2 E₂} (hy : y ∈ W) (w : PiLp 2 E₂) (l : ι₂) :
      fderiv ℂ Ψ y w l = fderiv ℂ ((Ω l).symmetry (a l)) (y l) (w l) := by
    let pr := PiLp.proj (𝕜 := ℂ) 2 E₂ l
    have h1 : HasFDerivAt (pr ∘ Ψ) (pr.comp (fderiv ℂ Ψ y)) y :=
      pr.hasFDerivAt.comp y (hΨ_diff.differentiableAt (hW_open.mem_nhds hy)).hasFDerivAt
    have hsym_d : DifferentiableAt ℂ ((Ω l).symmetry (a l)) (pr y) :=
      ((isBiholomorphicOn_iff.mp
        ((Ω l).isBiholomorphicOn_symmetry (a l) (hal l))).1).differentiableAt
          ((Ω l).isOpen_domain.mem_nhds (mem_piLpDomain_iff.mp hy l))
    have h2 : HasFDerivAt (((Ω l).symmetry (a l)) ∘ pr)
        ((fderiv ℂ ((Ω l).symmetry (a l)) (pr y)).comp pr) y :=
      hsym_d.hasFDerivAt.comp y pr.hasFDerivAt
    have heq : pr ∘ Ψ = ((Ω l).symmetry (a l)) ∘ pr := funext fun _ ↦ rfl
    exact DFunLike.congr_fun (h1.unique (heq ▸ h2)) w
  have hΨF_iso : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric Ω μ')
      U W (Ψ ∘ F) := by
    refine isHolomorphicIsometryOn_iff.mpr ⟨hΨ_M.comp hFM, hΨ_diff.comp hFd hFM, fun z hz u v ↦ ?_⟩
    have hy : F z ∈ W := hFM hz
    have hcd (x : PiLp 2 E₁) : fderiv ℂ (Ψ ∘ F) z x = fderiv ℂ Ψ (F z) (fderiv ℂ F z x) := by
      rw [fderiv_comp z (hΨ_diff.differentiableAt (hW_open.mem_nhds hy))
        (hFd.differentiableAt (hU_open.mem_nhds hz)), ContinuousLinearMap.comp_apply]
    rw [Function.comp_apply, hcd u, hcd v, scaledProductMetric_apply Ω μ' (hΨ_M hy)]
    have hsum_eq : (∑ l, (μ' l : ℂ) * (Ω l).kahlerMetric (Ψ (F z) l)
        (fderiv ℂ Ψ (F z) (fderiv ℂ F z u) l) (fderiv ℂ Ψ (F z) (fderiv ℂ F z v) l)) =
        ∑ l, (μ' l : ℂ) * (Ω l).kahlerMetric (F z l) (fderiv ℂ F z u l) (fderiv ℂ F z v l) :=
      Finset.sum_congr rfl fun l _ ↦ congrArg ((μ' l : ℂ) * ·) <| by
        rw [hΨ_fd hy (fderiv ℂ F z u) l, hΨ_fd hy (fderiv ℂ F z v) l, (Ω l).kahlerMetric_def,
          show (Ω l).kahlerPotential = fun w ↦ -Real.log ((Ω l).genericNorm w w).re from
            funext (Ω l).kahlerPotential_def]
        exact (Ω l).leviForm_potential_symmetry (a l) (hal l) (F z l)
          (mem_piLpDomain_iff.mp hy l) _ _
    rw [hsum_eq, ← scaledProductMetric_apply Ω μ' hy, hF_met z hz u v]
  have hΨF0 : (Ψ ∘ F) 0 = 0 := PiLp.ext fun l ↦ (Ω l).symmetry_self (a l) (hal l)
  have hproper_tilde := isProperMap_scaledProduct_of_map_zero hlam hμ' hΨF_iso hΨF0
  let eΨ : W ≃ₜ W :=
    { toFun := hΨ_M.restrict Ψ W W
      invFun := hΨ_inv_M.restrict Ψ_inv W W
      left_inv := fun y ↦ Subtype.ext (PiLp.ext fun l ↦ hleft l (mem_piLpDomain_iff.mp y.2 l))
      right_inv := fun y ↦ Subtype.ext (PiLp.ext fun l ↦ hright l (mem_piLpDomain_iff.mp y.2 l))
      continuous_toFun :=
        (hΨ_diff.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
      continuous_invFun := (hΨ_inv_diff.continuousOn.comp_continuous
        continuous_subtype_val Subtype.prop).subtype_mk _ }
  have hfeq : hF.mapsTo.restrict F U W = eΨ.symm ∘ (hΨF_iso.mapsTo.restrict (Ψ ∘ F) U W) :=
    funext fun ⟨z, hz⟩ ↦ Subtype.ext <| PiLp.ext fun l ↦
      (hleft l (mem_piLpDomain_iff.mp (hFM hz) l)).symm
  rw [hfeq]
  exact eΨ.symm.isProperMap.comp hproper_tilde

end ScaledProductProperness

/-- Non-vacuity positive witness: on any nonempty finite scaled product of Harish-Chandra domains
with positive scaling weights, origin reflection `z ↦ -z` is a non-identity holomorphic Kähler
isometry whose domain-codomain restriction is a proper map. -/
theorem exists_isProperMap_scaledProduct_witness {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, FiniteDimensional ℂ (E j)] (D : ∀ j, HarishChandraDomain (E j)) {lam : ι → ℝ}
    (hlam : ∀ j, 0 < lam j) :
    ∃ (F : PiLp 2 E → PiLp 2 E)
      (hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric D lam)
        (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun j ↦ (D j).domain) F),
      F ≠ id ∧ IsProperMap (hF.mapsTo.restrict F
        (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun j ↦ (D j).domain)) := by
  classical
  let U : Set (PiLp 2 E) := piLpDomain fun j ↦ (D j).domain
  let negL : PiLp 2 E →L[ℂ] PiLp 2 E := -ContinuousLinearMap.id ℂ (PiLp 2 E)
  have hM : MapsTo negL U U := fun z hz ↦ by
    simpa [negL] using balanced_piLpDomain (fun j ↦ (D j).balanced_domain) z hz (-1 : ℂ) (by simp)
  have hF : IsHolomorphicIsometryOn (scaledProductMetric D lam) (scaledProductMetric D lam) U U
      negL := by
    refine isHolomorphicIsometryOn_iff.mpr ⟨hM, negL.differentiable.differentiableOn,
      fun z _ u v ↦ ?_⟩
    rw [negL.fderiv]
    change scaledProductMetric D lam (-z) (-u) (-v) = scaledProductMetric D lam z u v
    rw [scaledProductMetric_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  refine ⟨negL, hF, fun hid ↦ ?_, hF.isProperMap_scaledProduct hlam hlam⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have : Nontrivial (E j₀) := (D j₀).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E j₀)
  let x : PiLp 2 E := PiLp.single 2 j₀ v₀
  have hx₀ : -(x j₀) = x j₀ :=
    congrArg (fun y : PiLp 2 E ↦ y j₀) (by simpa [negL] using congr_fun hid x)
  rw [PiLp.single_eq_same] at hx₀
  have h2 : (2 : ℂ) • v₀ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hx₀.symm
  exact hv₀ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Non-tautology negative witness: on any nonempty finite product of Harish-Chandra domains, the
constant zero map is holomorphic and maps the product domain into itself, yet its restriction is
not a proper map. -/
theorem exists_not_isProperMap_scaledProduct_witness {ι : Type*} [Finite ι] [Nonempty ι]
    {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, FiniteDimensional ℂ (E j)] (D : ∀ j, HarishChandraDomain (E j)) :
    ∃ (F : PiLp 2 E → PiLp 2 E)
      (hM : MapsTo F (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun j ↦ (D j).domain)),
      DifferentiableOn ℂ F (piLpDomain fun j ↦ (D j).domain) ∧
        ¬ IsProperMap (hM.restrict F
          (piLpDomain fun j ↦ (D j).domain) (piLpDomain fun j ↦ (D j).domain)) := by
  classical
  cases nonempty_fintype ι
  let U : Set (PiLp 2 E) := piLpDomain fun j ↦ (D j).domain
  have h0U : (0 : PiLp 2 E) ∈ U := zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain
  have hM : MapsTo (fun _ : PiLp 2 E ↦ (0 : PiLp 2 E)) U U := fun _ _ ↦ h0U
  refine ⟨fun _ ↦ 0, hM, differentiableOn_const 0, fun hp ↦ ?_⟩
  have hpre : (hM.restrict (fun _ ↦ 0) U U) ⁻¹' ({⟨0, h0U⟩} : Set U) = Set.univ :=
    Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Subtype.ext rfl⟩
  have hcomp_univ : IsCompact (Set.univ : Set U) := hpre ▸ hp.isCompact_preimage isCompact_singleton
  have hcomp_U : IsCompact U := by
    simpa [Subtype.image_preimage_coe] using hcomp_univ.image continuous_subtype_val
  have hclopen : IsClopen U := ⟨hcomp_U.isClosed, isOpen_piLpDomain fun j ↦ (D j).isOpen_domain⟩
  have huniv : U = Set.univ := hclopen.eq_univ ⟨0, h0U⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have : Nontrivial (E j₀) := (D j₀).nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E j₀)
  have : Nontrivial (PiLp 2 E) := ⟨⟨PiLp.single 2 j₀ v₀, 0, fun h0 ↦ hv₀ <| by
    simpa using congrArg (fun y : PiLp 2 E ↦ y j₀) h0⟩⟩
  exact NormedSpace.unbounded_univ ℂ (PiLp 2 E)
    (huniv ▸ isBounded_piLpDomain fun j ↦ (D j).isBounded_domain)

end PropernessOfIsometries

end Complex
end
