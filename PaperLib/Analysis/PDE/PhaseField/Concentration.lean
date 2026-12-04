/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.PhaseField.TubularCoarea
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sharp-Interface Concentration and $L^2$-Dual Unboundedness

Reusable three-dimensional sharp-interface concentration limits and dual-norm sharpness results on
eikonal tubular neighborhoods in `EuclideanSpace ℝ (Fin 3)` with surface measure `μHE[2]`:

1. **Sharp-interface concentration limit**: equivalence between joint filter convergence along
   `𝓝[>] 0 ×ˢ 𝓝 x` and sequential convergence, continuity of the interfacial limit function,
   rigorous dominated-convergence concentration limits on open eikonal tubes `openTube d δ` and on
   finite-measure domains `Ω ⊇ openTube d δ` under algebraic tail decay of the 1D profile kernel
   `p`, parameter-dependent convergence for jointly continuous coupling kernels `c (x, y ε)`, and
   convergence of the `L¹` / `(C⁰)'` concentration norm.
2. **Failure of uniform `(L²(Ω))'` boundedness**: quantitative $\varepsilon^{-1/2}$ dual-norm
   blow-up rate and unboundedness witness on the unit sphere `Metric.sphere 0 1 ⊆ Metric.ball 0 2`
   with the optimal Allen–Cahn energy density `(optimalProfileDeriv) ^ 2`.

## Main declarations

- Section 1 (Sharp-interface concentration): `PhaseField.tendsto_nhdsGT_prod_nhds_iff_seq`,
  `PhaseField.continuousOn_of_tendsto_nhdsGT_prod_nhds`,
  `PhaseField.integrableOn_concentration_tube`,
  `PhaseField.tendsto_concentration_integral_tube`,
  `PhaseField.tendsto_concentration_integral`,
  `PhaseField.tendsto_concentration_integral_uniform`,
  `PhaseField.tendsto_concentration_l1_norm`.
- Section 2 (`L²` dual unboundedness witness):
  `PhaseField.concentration_l2_dual_blowup_rate`,
  `PhaseField.concentration_l2_dual_unbounded`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

namespace PhaseField

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Sharp-interface concentration limit -/

section ConcentrationLimit

/-- Equivalence between filter convergence along `𝓝[>] (0 : ℝ) ×ˢ 𝓝 x` and sequential convergence
for all sequences `ε_n → 0⁺` and `y_n → x`. -/
theorem tendsto_nhdsGT_prod_nhds_iff_seq {f_ε : ℝ → E3 → ℝ} {x : E3} {L : ℝ} :
    Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 L) ↔
      ∀ (ε : ℕ → ℝ) (y : ℕ → E3), (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
        Tendsto y atTop (𝓝 x) → Tendsto (fun n ↦ f_ε (ε n) (y n)) atTop (𝓝 L) := by
  constructor
  · intro h ε y hε_pos hε_lim hy_lim
    have hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (Eventually.of_forall hε_pos)
    exact h.comp (hε.prodMk hy_lim)
  · intro h
    rw [tendsto_iff_seq_tendsto]
    intro q hq
    have hq1 : Tendsto (fun n ↦ (q n).1) atTop (𝓝[>] (0 : ℝ)) := tendsto_fst.comp hq
    have hq2 : Tendsto (fun n ↦ (q n).2) atTop (𝓝 x) := tendsto_snd.comp hq
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hq1 (self_mem_nhdsWithin))
    exact (tendsto_add_atTop_iff_nat N).mp <| h (fun n ↦ (q (n + N)).1) (fun n ↦ (q (n + N)).2)
      (fun n ↦ hN (n + N) (Nat.le_add_left N n))
      ((tendsto_nhds_of_tendsto_nhdsWithin hq1).comp (tendsto_add_atTop_nat N))
      (hq2.comp (tendsto_add_atTop_nat N))

/-- Joint convergence `f_ε ε y → f x` as `(ε, y) → (0⁺, x)` at every `x ∈ s` forces the limit
function `f` to be continuous on `s`. -/
theorem continuousOn_of_tendsto_nhdsGT_prod_nhds {s : Set E3} {f_ε : ℝ → E3 → ℝ} {f : E3 → ℝ}
    (hlim : ∀ x ∈ s, Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (f x))) :
    ContinuousOn f s := by
  have hmet : ∀ z ∈ s, ∀ η > 0, ∃ δ > 0, ∀ (t : ℝ) (w : E3),
      0 < t → t < δ → dist w z < δ → dist (f_ε t w) (f z) < η := by
    intro z hz η hη
    have hz' : Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2)
        (𝓝[Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E3)] ((0 : ℝ), z)) (𝓝 (f z)) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact hlim z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz' η hη
    refine ⟨δ, hδ, fun t w ht_pos ht_lt hw_lt ↦ @hball (t, w) ⟨ht_pos, trivial⟩ ?_⟩
    rw [Prod.dist_eq, Real.dist_0_eq_abs, abs_of_pos ht_pos]
    exact max_lt ht_lt hw_lt
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := hmet x hx (η / 2) (half_pos hη)
  refine ⟨δ₁, hδ₁, fun y hy hdist ↦ ?_⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ := hmet y hy (η / 2) (half_pos hη)
  set t := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ₁ hδ₂)
  have htx : dist (f_ε t y) (f x) < η / 2 :=
    h₁ t y ht_pos (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)) hdist
  have hty : dist (f_ε t y) (f y) < η / 2 :=
    h₂ t y ht_pos (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _))
      (by simpa [dist_self] using hδ₂)
  calc dist (f y) (f x)
      ≤ dist (f y) (f_ε t y) + dist (f_ε t y) (f x) := dist_triangle _ _ _
    _ = dist (f_ε t y) (f y) + dist (f_ε t y) (f x) := by rw [dist_comm (f y)]
    _ < η / 2 + η / 2 := add_lt_add hty htx
    _ = η := add_halves η

/-- Integrability of `x ↦ p (d x / ε) * f x` on `openTube d δ` for any measurable `p ∈ L¹(ℝ)` and
bounded continuous `f` on `openTube d δ`. -/
theorem integrableOn_concentration_tube {d : E3 → ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {f : E3 → ℝ} (hf_cont : ContinuousOn f (EuclideanGeometry.openTube d δ))
    {M : ℝ} (hM : ∀ x ∈ EuclideanGeometry.openTube d δ, |f x| ≤ M) (hε : 0 < ε) :
    IntegrableOn (fun x ↦ p (d x / ε) * f x) (EuclideanGeometry.openTube d δ) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have haesm : AEStronglyMeasurable (fun x ↦ p (d x / ε) * f x)
      (volume.restrict (EuclideanGeometry.openTube d δ)) :=
    (hp_meas.comp (hcont.measurable.div_const ε)).aestronglyMeasurable.mul
      (hf_cont.aestronglyMeasurable hU.measurableSet)
  refine ⟨haesm, ?_⟩; rw [HasFiniteIntegral]
  set M' := max M 0
  obtain ⟨C_J, _, hCJ⟩ := exists_bound_shiftDet hδ hcont hC2 hcomp
  have hfinΓ := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp
  have hp_div : Integrable (fun r : ℝ ↦ |p (r / ε)|) := by
    simpa [Real.norm_eq_abs] using hp_int.norm.comp_div hε.ne'
  have hdom_meas : Measurable (fun x : E3 ↦ ENNReal.ofReal (|p (d x / ε)| * M')) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (hp_meas.comp (hcont.measurable.div_const ε))).mul_const M')
  calc ∫⁻ x in EuclideanGeometry.openTube d δ, ‖p (d x / ε) * f x‖ₑ
      ≤ ∫⁻ x in EuclideanGeometry.openTube d δ, ENNReal.ofReal (|p (d x / ε)| * M') := by
        refine setLIntegral_mono' hU.measurableSet fun x hx ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (abs_nonneg _))
    _ = ∫⁻ r in Set.Ioo (-δ) δ,
          ∫⁻ x in EuclideanGeometry.openTube d δ ∩ EuclideanGeometry.levelSet d r,
            ENNReal.ofReal (|p (d x / ε)| * M') ∂μHE[2] :=
        lintegral_tubular_coarea heik hU.measurableSet Subset.rfl hdom_meas
    _ ≤ ∫⁻ r in Set.Ioo (-δ) δ,
          ENNReal.ofReal (|p (r / ε)| * M') *
            (ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        rw [inter_eq_right.mpr (EuclideanGeometry.levelSet_subset_openTube (abs_lt.mpr hr))]
        have hcongr : ∫⁻ x in EuclideanGeometry.levelSet d r,
              ENNReal.ofReal (|p (d x / ε)| * M') ∂μHE[2] =
            ENNReal.ofReal (|p (r / ε)| * M') * μHE[2] (EuclideanGeometry.levelSet d r) := by
          rw [← setLIntegral_const (EuclideanGeometry.levelSet d r)
            (ENNReal.ofReal (|p (r / ε)| * M'))]
          exact setLIntegral_congr_fun (EuclideanGeometry.isClosed_levelSet hcont r).measurableSet
            fun x hx ↦ by rw [EuclideanGeometry.mem_levelSet_iff.mp hx]
        rw [hcongr]
        exact mul_le_mul_right (hausdorffMeasure_levelSet_le hcont hC2 heik hcomp
          (abs_lt.mpr hr) (hCJ r ⟨hr.1.le, hr.2.le⟩)) _
    _ = (∫⁻ r in Set.Ioo (-δ) δ, ENNReal.ofReal (|p (r / ε)| * M')) *
          (ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0)) :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (hp_meas.comp (measurable_id.div_const ε))).mul_const
            M'))
    _ ≤ (∫⁻ r : ℝ, ENNReal.ofReal (|p (r / ε)| * M')) *
          (ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0)) :=
        mul_le_mul_left (setLIntegral_le_lintegral _ _) _
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinΓ)
        have hint_M : Integrable (fun r : ℝ ↦ |p (r / ε)| * M') := hp_div.mul_const M'
        have heq : (fun r : ℝ ↦ ENNReal.ofReal (|p (r / ε)| * M')) =
            fun r : ℝ ↦ ‖|p (r / ε)| * M'‖ₑ := funext fun r ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (abs_nonneg _) (le_max_right M 0))]
        rw [heq]; exact hint_M.2

/-- **Sharp-interface concentration limit on an open $C^2$ eikonal tube** (no tail decay or outer
finite-volume assumption required on `openTube d δ` itself):
$$\lim_{\varepsilon \downarrow 0} \varepsilon^{-1}
  \int_{N_\delta(\Gamma)} p\!\left(\frac{d(x)}{\varepsilon}\right) f_\varepsilon(x)\,\mathrm{d}x
  = \left(\int_{-\infty}^{\infty} p(s)\,\mathrm{d}s\right)
    \int_{\Gamma} f(x)\,\mathrm{d}\mathcal{H}^2(x).$$ -/
theorem tendsto_concentration_integral_tube {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    {f_ε : ℝ → E3 → ℝ} {f : E3 → ℝ}
    (hf_cont : ∀ ε > 0, ContinuousOn (f_ε ε) (EuclideanGeometry.openTube d δ))
    (hf_bdd : ∃ M ≥ 0, ∀ ε > 0, ∀ x ∈ EuclideanGeometry.openTube d δ, |f_ε ε x| ≤ M)
    (hf_lim : ∀ x ∈ EuclideanGeometry.levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ x in EuclideanGeometry.openTube d δ, p (d x / ε) * f_ε ε x)
      (𝓝[>] 0) (𝓝 ((∫ s : ℝ, p s) * ∫ x in EuclideanGeometry.levelSet d 0, f x ∂μHE[2])) := by
  obtain ⟨M, hM0, hM⟩ := hf_bdd
  obtain ⟨C_J, hCJ0, hCJ⟩ := exists_bound_shiftDet hδ hcont hC2 hcomp
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hΓ_closed := EuclideanGeometry.isClosed_levelSet hcont 0
  have hΓ_sub : EuclideanGeometry.levelSet d 0 ⊆ EuclideanGeometry.openTube d δ :=
    EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ)
  have hfinΓ := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp
  let G : ℝ → ℝ → ℝ := fun ε z ↦
    (Set.Ioo (-(δ / ε)) (δ / ε)).indicator
      (fun z ↦ p z * ∫ x in EuclideanGeometry.levelSet d 0,
        (1 - (ε * z) * extMeanCurv d x + (ε * z) ^ 2 * extGaussCurv d x) *
          f_ε ε (EuclideanGeometry.levelShiftMap d (ε * z) x) ∂μHE[2]) z
  have hrew : ∀ ε > 0,
      ε⁻¹ * ∫ x in EuclideanGeometry.openTube d δ, p (d x / ε) * f_ε ε x = ∫ z : ℝ, G ε z := by
    intro ε hε
    have hint := integrableOn_concentration_tube hδ hcont hC2 heik hcomp hp_meas hp_int
      (hf_cont ε hε) (hM ε hε) hε
    rw [tubular_coarea_rescaled hcont heik hε hint, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [G]
    by_cases hz : z ∈ Set.Ioo (-(δ / ε)) (δ / ε)
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have hεz : |ε * z| < δ := by
        rw [abs_lt, ← lt_div_iff₀' hε, ← div_lt_iff₀' hε, neg_div]; exact hz
      rw [integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet hcont hC2 heik hcomp hεz,
        ← integral_const_mul]
      refine setIntegral_congr_fun hΓ_closed.measurableSet fun x hx ↦ ?_
      rw [EuclideanGeometry.mem_levelSet_iff.mp
          (EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hεz hx),
        mul_div_cancel_left₀ z hε.ne']
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  have hG_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G ε) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint := integrableOn_concentration_tube hδ hcont hC2 heik hcomp hp_meas hp_int
      (hf_cont ε hε) (hM ε hε) hε
    have hslice := integrableOn_levelSet_integral heik hU.measurableSet Subset.rfl hint
    let F : ℝ → ℝ := fun r ↦
      ∫ x in EuclideanGeometry.openTube d δ ∩ EuclideanGeometry.levelSet d r,
        p (d x / ε) * f_ε ε x ∂μHE[2]
    have hF_scale : Integrable (fun z ↦ (Set.Ioo (-δ) δ).indicator F (ε * z)) :=
      (integrable_comp_smul_iff volume ((Set.Ioo (-δ) δ).indicator F) hε.ne').mpr
        ((integrable_indicator_iff measurableSet_Ioo).mpr hslice)
    have hEq : G ε = fun z ↦ (Set.Ioo (-δ) δ).indicator F (ε * z) := by
      funext z
      have hiff : ε * z ∈ Set.Ioo (-δ) δ ↔ z ∈ Set.Ioo (-(δ / ε)) (δ / ε) := by
        rw [mem_Ioo, mem_Ioo, ← neg_div, div_lt_iff₀' hε, lt_div_iff₀' hε]
      dsimp only [G]
      by_cases hz : z ∈ Set.Ioo (-(δ / ε)) (δ / ε)
      · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
        have hεz : |ε * z| < δ := abs_lt.mpr (hiff.mpr hz)
        dsimp only [F]
        rw [inter_eq_right.mpr (EuclideanGeometry.levelSet_subset_openTube hεz),
          integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet hcont hC2 heik hcomp hεz,
          ← integral_const_mul]
        refine setIntegral_congr_fun hΓ_closed.measurableSet fun x hx ↦ ?_
        rw [EuclideanGeometry.mem_levelSet_iff.mp
            (EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hεz hx),
          mul_div_cancel_left₀ z hε.ne']
        ring
      · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
    rw [hEq]; exact hF_scale.aestronglyMeasurable
  let bound : ℝ → ℝ := fun z ↦ |p z| * (C_J * M * (μHE[2] (EuclideanGeometry.levelSet d 0)).toReal)
  have hG_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ z : ℝ, ‖G ε z‖ ≤ bound z := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only [G, bound]
    by_cases hz : z ∈ Set.Ioo (-(δ / ε)) (δ / ε)
    · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
      have hεz : |ε * z| < δ := by
        rw [abs_lt, ← lt_div_iff₀' hε, ← div_lt_iff₀' hε, neg_div]; exact hz
      have hinner : ‖∫ x in EuclideanGeometry.levelSet d 0,
            (1 - (ε * z) * extMeanCurv d x + (ε * z) ^ 2 * extGaussCurv d x) *
              f_ε ε (EuclideanGeometry.levelShiftMap d (ε * z) x) ∂μHE[2]‖ ≤
          C_J * M * (μHE[2] (EuclideanGeometry.levelSet d 0)).toReal := by
        refine norm_setIntegral_le_of_norm_le_const hfinΓ fun x hx ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hsh_tube := EuclideanGeometry.levelSet_subset_openTube hεz
          (EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hεz hx)
        exact mul_le_mul (hCJ (ε * z) (abs_le.mp hεz.le) x hx) (hM ε hε _ hsh_tube)
          (abs_nonneg _) hCJ0.le
      rw [← Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    · rw [indicator_of_notMem hz, norm_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hCJ0.le hM0) ENNReal.toReal_nonneg)
  have hG_lim : ∀ᵐ z : ℝ, Tendsto (fun ε ↦ G ε z) (𝓝[>] (0 : ℝ))
      (𝓝 (p z * ∫ x in EuclideanGeometry.levelSet d 0, f x ∂μHE[2])) := by
    refine Eventually.of_forall fun z ↦ ?_
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * z| < δ := by
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ / (|z| + 1))] with ε ⟨hε_pos, hε_lt⟩
      rw [abs_mul, abs_of_pos hε_pos]
      have h1 : ε * |z| < (δ / (|z| + 1)) * (|z| + 1) := calc
        ε * |z| ≤ ε * (|z| + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ < (δ / (|z| + 1)) * (|z| + 1) := mul_lt_mul_of_pos_right hε_lt (by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    have hinner_lim : Tendsto (fun ε ↦ ∫ x in EuclideanGeometry.levelSet d 0,
          (1 - (ε * z) * extMeanCurv d x + (ε * z) ^ 2 * extGaussCurv d x) *
            f_ε ε (EuclideanGeometry.levelShiftMap d (ε * z) x) ∂μHE[2])
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in EuclideanGeometry.levelSet d 0, f x ∂μHE[2])) := by
      have _ : IsFiniteMeasure (μHE[2].restrict (EuclideanGeometry.levelSet d 0)) :=
        ⟨by simpa using hfinΓ⟩
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_J * M)
        ?_ ?_ (integrable_const _) ?_
      · filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hεz
        have hgrad_cont : ContinuousOn (gradient d) (EuclideanGeometry.levelSet d 0) :=
          ((EuclideanGeometry.contDiffOn_gradient_of_contDiffOn (n := 1) hU hC2).continuousOn).mono
            hΓ_sub
        have hshift_cont : ContinuousOn (EuclideanGeometry.levelShiftMap d (ε * z))
            (EuclideanGeometry.levelSet d 0) := by
          rw [show EuclideanGeometry.levelShiftMap d (ε * z) =
              fun x ↦ x + (ε * z) • gradient d x from
            funext (EuclideanGeometry.levelShiftMap_def d (ε * z))]
          exact continuousOn_id.add (hgrad_cont.const_smul (ε * z))
        have hmaps : MapsTo (EuclideanGeometry.levelShiftMap d (ε * z))
            (EuclideanGeometry.levelSet d 0) (EuclideanGeometry.openTube d δ) := fun x hx ↦
          EuclideanGeometry.levelSet_subset_openTube hεz
            (EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hεz hx)
        exact (((continuousOn_const.sub (continuousOn_const.mul
            ((continuousOn_extMeanCurv hcont hC2).mono hΓ_sub))).add
          (continuousOn_const.mul ((continuousOn_extGaussCurv hcont hC2).mono hΓ_sub))).mul
          ((hf_cont ε hε).comp hshift_cont hmaps)).aestronglyMeasurable hΓ_closed.measurableSet
      · filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hεz
        filter_upwards [ae_restrict_mem hΓ_closed.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have hsh_tube := EuclideanGeometry.levelSet_subset_openTube hεz
          (EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hεz hx)
        exact mul_le_mul (hCJ (ε * z) (abs_le.mp hεz.le) x hx) (hM ε hε _ hsh_tube)
          (abs_nonneg _) hCJ0.le
      · filter_upwards [ae_restrict_mem hΓ_closed.measurableSet] with x hx
        have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hJ_lim : Tendsto (fun ε : ℝ ↦
            1 - (ε * z) * extMeanCurv d x + (ε * z) ^ 2 * extGaussCurv d x)
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa using ((tendsto_const_nhds.sub
            ((h0.mul_const z).mul_const (extMeanCurv d x))).add
            (((h0.mul_const z).pow 2).mul_const (extGaussCurv d x)))
        have hshift_lim : Tendsto (fun ε : ℝ ↦ EuclideanGeometry.levelShiftMap d (ε * z) x)
            (𝓝[>] (0 : ℝ)) (𝓝 x) := by
          rw [show (fun ε : ℝ ↦ EuclideanGeometry.levelShiftMap d (ε * z) x) =
              fun ε ↦ x + (ε * z) • gradient d x from
            funext fun ε ↦ EuclideanGeometry.levelShiftMap_def d (ε * z) x]
          simpa using tendsto_const_nhds.add ((h0.mul_const z).smul_const (gradient d x))
        have hf_pt : Tendsto (fun ε : ℝ ↦ f_ε ε (EuclideanGeometry.levelShiftMap d (ε * z) x))
            (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
          (hf_lim x hx).comp (tendsto_id.prodMk hshift_lim)
        simpa only [one_mul] using hJ_lim.mul hf_pt
    refine (hinner_lim.const_mul (p z)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε (hε : 0 < ε) hεz
    have hz_mem : z ∈ Set.Ioo (-(δ / ε)) (δ / ε) := by
      rw [mem_Ioo, ← neg_div, div_lt_iff₀' hε, lt_div_iff₀' hε]; exact abs_lt.mp hεz
    dsimp only [G]; rw [indicator_of_mem hz_mem]
  have hmain := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hG_meas
    hG_bound (hp_int.norm.mul_const _) hG_lim
  rw [integral_mul_const] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hrew ε hε).symm

/-- **Sharp-interface concentration limit on a finite-measure domain `Ω ⊇ openTube d δ`**:
under algebraic tail decay `|p t * t| ≤ C / s ^ m` (`m > 0`) for `|t| > s > 0`,
$$\lim_{\varepsilon \downarrow 0} \varepsilon^{-1}
  \int_\Omega p\!\left(\frac{d(x)}{\varepsilon}\right) f_\varepsilon(x)\,\mathrm{d}x
  = \left(\int_{-\infty}^{\infty} p(s)\,\mathrm{d}s\right)
    \int_{\Gamma} f(x)\,\mathrm{d}\mathcal{H}^2(x).$$ -/
theorem tendsto_concentration_integral {Ω : Set E3} {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    (htube : EuclideanGeometry.openTube d δ ⊆ Ω)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hp_decay : ∃ C ≥ 0, ∃ m : ℝ, 0 < m ∧ ∀ s > 0, ∀ t : ℝ, s < |t| → |p t * t| ≤ C / s ^ m)
    {f_ε : ℝ → E3 → ℝ} {f : E3 → ℝ}
    (hf_cont : ∀ ε > 0, ContinuousOn (f_ε ε) Ω)
    (hf_bdd : ∃ M ≥ 0, ∀ ε > 0, ∀ x ∈ Ω, |f_ε ε x| ≤ M)
    (hf_lim : ∀ x ∈ EuclideanGeometry.levelSet d 0,
      Tendsto (fun q : ℝ × E3 ↦ f_ε q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ x in Ω, p (d x / ε) * f_ε ε x)
      (𝓝[>] 0) (𝓝 ((∫ s : ℝ, p s) * ∫ x in EuclideanGeometry.levelSet d 0, f x ∂μHE[2])) := by
  obtain ⟨C, hC0, m, hm, hdec⟩ := hp_decay
  obtain ⟨M, hM0, hM⟩ := hf_bdd
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have htube_lim := tendsto_concentration_integral_tube hδ hcont hC2 heik hcomp hp_meas hp_int
    (fun ε hε ↦ (hf_cont ε hε).mono htube)
    ⟨M, hM0, fun ε hε x hx ↦ hM ε hε x (htube hx)⟩ hf_lim
  set K_out := C / (δ * (δ / 2) ^ m)
  have hK_out_nonneg : 0 ≤ K_out := by positivity
  have hout_pt (ε : ℝ) (hε : 0 < ε) (x : E3) (hx : x ∈ Ω \ EuclideanGeometry.openTube d δ) :
      ε⁻¹ * |p (d x / ε)| ≤ K_out * ε ^ m := by
    have hdx_ge : δ ≤ |d x| := not_lt.mp hx.2
    have ht_ge : δ / ε ≤ |d x / ε| := by
      rw [abs_div, abs_of_pos hε]; exact div_le_div_of_nonneg_right hdx_ge hε.le
    have hs_lt : δ / (2 * ε) < |d x / ε| := lt_of_lt_of_le
      (by rw [div_lt_div_iff₀ (by positivity) hε]; nlinarith) ht_ge
    have hbound := hdec (δ / (2 * ε)) (by positivity) (d x / ε) hs_lt
    rw [abs_mul] at hbound
    have h1 : |p (d x / ε)| * (δ / ε) ≤ C / (δ / (2 * ε)) ^ m :=
      (mul_le_mul_of_nonneg_left ht_ge (abs_nonneg _)).trans hbound
    have hrpow : (δ / (2 * ε)) ^ m = (δ / 2) ^ m / ε ^ m := by
      rw [show δ / (2 * ε) = (δ / 2) / ε by ring, Real.div_rpow (by positivity) hε.le]
    rw [hrpow, div_div_eq_mul_div] at h1
    have hrp_pos : 0 < (δ / 2) ^ m := Real.rpow_pos_of_pos (by positivity) m
    have h2 : ε⁻¹ * |p (d x / ε)| * δ ≤ C * ε ^ m / (δ / 2) ^ m := by
      calc ε⁻¹ * |p (d x / ε)| * δ = |p (d x / ε)| * (δ / ε) := by field_simp [hε.ne']
        _ ≤ C * ε ^ m / (δ / 2) ^ m := h1
    calc ε⁻¹ * |p (d x / ε)| = (ε⁻¹ * |p (d x / ε)| * δ) / δ := by field_simp [hδ.ne']
      _ ≤ (C * ε ^ m / (δ / 2) ^ m) / δ := div_le_div_of_nonneg_right h2 hδ.le
      _ = K_out * ε ^ m := by dsimp only [K_out]; field_simp [hδ.ne', hrp_pos.ne']
  have hout_int (ε : ℝ) (hε : 0 < ε) :
      IntegrableOn (fun x ↦ p (d x / ε) * f_ε ε x) (Ω \ EuclideanGeometry.openTube d δ) := by
    have hfin_diff : volume (Ω \ EuclideanGeometry.openTube d δ) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hΩ_fin
    have _ : IsFiniteMeasure (volume.restrict (Ω \ EuclideanGeometry.openTube d δ)) :=
      ⟨by simpa using hfin_diff⟩
    have haesm : AEStronglyMeasurable (fun x ↦ p (d x / ε) * f_ε ε x)
        (volume.restrict (Ω \ EuclideanGeometry.openTube d δ)) :=
      (hp_meas.comp (hcont.measurable.div_const ε)).aestronglyMeasurable.mul
        (((hf_cont ε hε).mono Set.sdiff_subset).aestronglyMeasurable
          (hΩ_meas.diff hU.measurableSet))
    refine Integrable.of_bound haesm (ε * (K_out * ε ^ m) * M) ?_
    filter_upwards [ae_restrict_mem (hΩ_meas.diff hU.measurableSet)] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hp_le : |p (d x / ε)| ≤ ε * (K_out * ε ^ m) := by
      have := mul_le_mul_of_nonneg_left (hout_pt ε hε x hx) hε.le
      rwa [mul_inv_cancel_left₀ hε.ne'] at this
    exact mul_le_mul hp_le (hM ε hε x hx.1) (abs_nonneg _) (by positivity)
  have hout_lim : Tendsto
      (fun ε ↦ ε⁻¹ * ∫ x in Ω \ EuclideanGeometry.openTube d δ, p (d x / ε) * f_ε ε x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrpow_lim : Tendsto (fun ε : ℝ ↦ K_out * M * (volume Ω).toReal * ε ^ m)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ε ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow hm.ne'] using
          (Real.continuousAt_rpow_const 0 m (Or.inr hm.le)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [mul_zero] using h0.const_mul (K_out * M * (volume Ω).toReal)
    refine squeeze_zero_norm' ?_ hrpow_lim
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hfin_diff : volume (Ω \ EuclideanGeometry.openTube d δ) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) hΩ_fin
    have hnorm_int : ‖∫ x in Ω \ EuclideanGeometry.openTube d δ, p (d x / ε) * f_ε ε x‖ ≤
        (ε * (K_out * ε ^ m) * M) * (volume (Ω \ EuclideanGeometry.openTube d δ)).toReal := by
      refine norm_setIntegral_le_of_norm_le_const hfin_diff fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hp_le : |p (d x / ε)| ≤ ε * (K_out * ε ^ m) := by
        have := mul_le_mul_of_nonneg_left (hout_pt ε hε x hx) hε.le
        rwa [mul_inv_cancel_left₀ hε.ne'] at this
      exact mul_le_mul hp_le (hM ε hε x hx.1) (abs_nonneg _) (by positivity)
    have hvol_le : (volume (Ω \ EuclideanGeometry.openTube d δ)).toReal ≤ (volume Ω).toReal :=
      ENNReal.toReal_mono hΩ_fin.ne (measure_mono Set.sdiff_subset)
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    calc ε⁻¹ * ‖∫ x in Ω \ EuclideanGeometry.openTube d δ, p (d x / ε) * f_ε ε x‖
        ≤ ε⁻¹ * ((ε * (K_out * ε ^ m) * M) *
            (volume (Ω \ EuclideanGeometry.openTube d δ)).toReal) := by gcongr
      _ = K_out * M * (volume (Ω \ EuclideanGeometry.openTube d δ)).toReal * ε ^ m := by
          field_simp [hε.ne']
      _ ≤ K_out * M * (volume Ω).toReal * ε ^ m := by gcongr
  have hsum := htube_lim.add hout_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint_tube := integrableOn_concentration_tube hδ hcont hC2 heik hcomp hp_meas hp_int
    ((hf_cont ε hε).mono htube) (fun x hx ↦ hM ε hε x (htube hx)) hε
  have hsplit : Ω = EuclideanGeometry.openTube d δ ∪ (Ω \ EuclideanGeometry.openTube d δ) :=
    (Set.union_sdiff_cancel htube).symm
  conv_rhs => rw [hsplit]
  rw [setIntegral_union disjoint_sdiff_self_right (hΩ_meas.diff hU.measurableSet)
    hint_tube (hout_int ε hε), mul_add]

/-- **Parameter-dependent concentration limit for jointly continuous kernels**: on a bounded
measurable domain `Ω ⊇ openTube d δ`, for any jointly continuous `c : E3 × E3 → ℝ` and
`y ε → y₀` as `ε → 0⁺`,
$$\lim_{\varepsilon \downarrow 0} \varepsilon^{-1}
  \int_\Omega p\!\left(\frac{d(x)}{\varepsilon}\right) c(x, y_\varepsilon)\,\mathrm{d}x
  = \left(\int_{-\infty}^{\infty} p(s)\,\mathrm{d}s\right)
    \int_{\Gamma} c(x, y_0)\,\mathrm{d}\mathcal{H}^2(x).$$ -/
theorem tendsto_concentration_integral_uniform {Ω : Set E3} {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (htube : EuclideanGeometry.openTube d δ ⊆ Ω)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hp_decay : ∃ C ≥ 0, ∃ m : ℝ, 0 < m ∧ ∀ s > 0, ∀ t : ℝ, s < |t| → |p t * t| ≤ C / s ^ m)
    {c : E3 × E3 → ℝ} (hc : Continuous c)
    {y : ℝ → E3} {y₀ : E3} (hy : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 y₀)) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ x in Ω, p (d x / ε) * c (x, y ε))
      (𝓝[>] 0) (𝓝 ((∫ s : ℝ, p s) * ∫ x in EuclideanGeometry.levelSet d 0, c (x, y₀) ∂μHE[2])) := by
  obtain ⟨ε₁, hε₁, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hy.eventually (Metric.closedBall_mem_nhds y₀ zero_lt_one))
  obtain ⟨M, hM⟩ :=
    ((hΩ_bdd.isCompact_closure).prod (isCompact_closedBall y₀ 1)).exists_bound_of_continuousOn
      hc.continuousOn
  let f_ε : ℝ → E3 → ℝ := fun ε x ↦ if ε < ε₁ then c (x, y ε) else 0
  have hmain := tendsto_concentration_integral hδ hΩ_meas hΩ_bdd.measure_lt_top htube hcont hC2 heik
    hcomp hp_meas hp_int hp_decay (f_ε := f_ε) (f := fun x ↦ c (x, y₀))
    (fun ε _ ↦ by
      by_cases hlt : ε < ε₁
      · rw [show f_ε ε = fun x ↦ c (x, y ε) from funext fun x ↦ by simp [f_ε, hlt]]
        exact (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
      · rw [show f_ε ε = fun _ ↦ (0 : ℝ) from funext fun x ↦ by simp [f_ε, hlt]]
        exact continuousOn_const)
    ⟨max M 0, le_max_right _ _, fun ε hε x hx ↦ by
      by_cases hlt : ε < ε₁
      · rw [show f_ε ε x = c (x, y ε) by simp [f_ε, hlt]]
        have hMx : |c (x, y ε)| ≤ M :=
          Real.norm_eq_abs (c (x, y ε)) ▸ hM (x, y ε) ⟨subset_closure hx, hIoo ⟨hε, hlt⟩⟩
        exact hMx.trans (le_max_left _ _)
      · rw [show f_ε ε x = 0 by simp [f_ε, hlt], abs_zero]
        exact le_max_right _ _⟩
    (fun x _ ↦ by
      have hlim_c : Tendsto (fun q : ℝ × E3 ↦ c (q.2, y q.1))
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (c (x, y₀))) := by
        have hpair : Tendsto (fun q : ℝ × E3 ↦ (q.2, y q.1)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x)
            (𝓝 (x, y₀)) := by
          rw [nhds_prod_eq]; exact tendsto_snd.prodMk (hy.comp tendsto_fst)
        exact (hc.tendsto (x, y₀)).comp hpair
      refine hlim_c.congr' ?_
      have hlt_ev : ∀ᶠ q : ℝ × E3 in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x, q.1 < ε₁ :=
        (tendsto_fst.eventually (Ioo_mem_nhdsGT hε₁)).mono fun _ h ↦ h.2
      filter_upwards [hlt_ev] with q hq
      simp [f_ε, hq])
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε
  simp [f_ε, hε.2]

/-- **Convergence of the `L¹` / `(C⁰)'` concentration norm**:
$$\lim_{\varepsilon \downarrow 0} \varepsilon^{-1}
  \int_\Omega \left|p\!\left(\frac{d(x)}{\varepsilon}\right)\right|\mathrm{d}x
  = \left(\int_{-\infty}^{\infty} |p(s)|\,\mathrm{d}s\right) \mathcal{H}^2(\Gamma).$$ -/
theorem tendsto_concentration_l1_norm {Ω : Set E3} {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    (htube : EuclideanGeometry.openTube d δ ⊆ Ω)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0))
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_int : Integrable p)
    (hp_decay : ∃ C ≥ 0, ∃ m : ℝ, 0 < m ∧ ∀ s > 0, ∀ t : ℝ, s < |t| → |p t * t| ≤ C / s ^ m) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ x in Ω, |p (d x / ε)|) (𝓝[>] 0)
      (𝓝 ((∫ s : ℝ, |p s|) * (μHE[2] (EuclideanGeometry.levelSet d 0)).toReal)) := by
  have hp_abs_decay : ∃ C ≥ 0, ∃ m : ℝ, 0 < m ∧
      ∀ s > 0, ∀ t : ℝ, s < |t| → |(|p t| * t)| ≤ C / s ^ m := by
    obtain ⟨C, hC, m, hm, hdec⟩ := hp_decay
    refine ⟨C, hC, m, hm, fun s hs t hst ↦ ?_⟩
    have h1 := hdec s hs t hst
    rwa [abs_mul, abs_abs, ← abs_mul]
  have hmain := tendsto_concentration_integral hδ hΩ_meas hΩ_fin htube hcont hC2 heik hcomp
    (continuous_abs.measurable.comp hp_meas) hp_int.abs hp_abs_decay
    (f_ε := fun _ _ ↦ (1 : ℝ)) (f := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ continuousOn_const) ⟨1, zero_le_one, fun _ _ _ _ ↦ by norm_num⟩
    (fun _ _ ↦ tendsto_const_nhds)
  simpa [mul_one, setIntegral_const, smul_eq_mul, Measure.real] using hmain

end ConcentrationLimit

/-! ### Section 2: Sharpness witness — failure of `(L²(Ω))'` uniform boundedness -/

section L2UnboundednessWitness

private lemma sphere_tube_geom :
    let d : E3 → ℝ := EuclideanGeometry.sphereSignedDist 1
    EuclideanGeometry.openTube d (1 / 2) ⊆ Metric.ball (0 : E3) 2 ∧
    ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d (1 / 2)) ∧
    EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d (1 / 2)) ∧
    IsCompact (EuclideanGeometry.levelSet d 0) ∧
    (EuclideanGeometry.levelSet d 0).Nonempty := by
  let d : E3 → ℝ := EuclideanGeometry.sphereSignedDist 1
  have hne0 : ∀ x ∈ EuclideanGeometry.openTube d (1 / 2), x ≠ 0 := fun x hx h0 ↦ by
    rw [EuclideanGeometry.mem_openTube_iff] at hx
    change |‖x‖ - 1| < 1 / 2 at hx
    rw [h0, norm_zero] at hx; norm_num at hx
  have hsub : EuclideanGeometry.openTube d (1 / 2) ⊆ Metric.ball (0 : E3) 2 := fun x hx ↦ by
    rw [EuclideanGeometry.mem_openTube_iff] at hx
    change |‖x‖ - 1| < 1 / 2 at hx
    rw [Metric.mem_ball, dist_zero_right]; linarith [(abs_lt.mp hx).2]
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d (1 / 2)) := fun x hx ↦ by
    have hnorm : ContDiffAt ℝ 2 (fun y : E3 ↦ ‖y‖) x := contDiffAt_norm ℝ (hne0 x hx)
    change ContDiffWithinAt ℝ 2 (fun y : E3 ↦ ‖y‖ - 1) (EuclideanGeometry.openTube d (1 / 2)) x
    exact (hnorm.sub contDiffAt_const).contDiffWithinAt
  have heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d (1 / 2)) :=
    (EuclideanGeometry.isEikonalOn_sphereSignedDist 1).mono hne0
  have hlev_eq : EuclideanGeometry.levelSet d 0 = Metric.sphere (0 : E3) 1 := by
    ext x
    rw [EuclideanGeometry.mem_levelSet_iff, Metric.mem_sphere, dist_zero_right]
    change ‖x‖ - 1 = 0 ↔ ‖x‖ = 1
    exact sub_eq_zero
  have hcomp : IsCompact (EuclideanGeometry.levelSet d 0) := by
    rw [hlev_eq]; exact isCompact_sphere (0 : E3) 1
  have hne : (EuclideanGeometry.levelSet d 0).Nonempty := by
    refine ⟨EuclideanGeometry.stdBasisVec 0, ?_⟩
    rw [hlev_eq, Metric.mem_sphere, dist_zero_right, EuclideanGeometry.norm_stdBasisVec]
  exact ⟨hsub, hC2, heik, hcomp, hne⟩

private lemma optimalProfileDeriv_pow4_props :
    let p2 : ℝ → ℝ := fun z ↦ (optimalProfileDeriv z ^ 2) ^ 2
    Measurable p2 ∧ Integrable p2 ∧
    (∃ C ≥ 0, ∃ m : ℝ, 0 < m ∧ ∀ s > 0, ∀ t : ℝ, s < |t| → |p2 t * t| ≤ C / s ^ m) ∧
    0 < ∫ z : ℝ, p2 z := by
  let p2 : ℝ → ℝ := fun z ↦ (optimalProfileDeriv z ^ 2) ^ 2
  have hp_le : ∀ z : ℝ, optimalProfileDeriv z ^ 2 ≤ 1 / 2 := fun z ↦ by
    rw [optimalProfileDeriv_def, div_pow, Real.sq_sqrt zero_le_two]
    have hlt : optimalProfile z ^ 2 < 1 := by nlinarith [abs_lt.mp (abs_optimalProfile_lt_one z)]
    nlinarith [sq_nonneg (optimalProfile z)]
  have hp2_cont : Continuous p2 := ((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).pow 2
  have hp2_int : Integrable p2 := by
    refine (integrable_optimalProfileDeriv_sq.const_mul (1 / 2 : ℝ)).mono'
      hp2_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hp_le z) (sq_nonneg _)
  have hp2_decay : ∃ C ≥ 0, ∃ m : ℝ, 0 < m ∧
      ∀ s > 0, ∀ t : ℝ, s < |t| → |p2 t * t| ≤ C / s ^ m := by
    obtain ⟨C, hC, hdec⟩ := optimalProfileDeriv_sq_mul_decay 1
    refine ⟨(1 / 2 : ℝ) * C, by positivity, 1, zero_lt_one, fun s hs t hst ↦ ?_⟩
    have h1 := hdec s hs t hst
    rw [pow_one] at h1
    rw [Real.rpow_one, show p2 t * t = optimalProfileDeriv t ^ 2 * (optimalProfileDeriv t ^ 2 * t)
      by dsimp only [p2]; ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc optimalProfileDeriv t ^ 2 * |optimalProfileDeriv t ^ 2 * t|
        ≤ (1 / 2 : ℝ) * (C / s) := mul_le_mul (hp_le t) h1 (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * C / s := by ring
  have hp2_pos : 0 < ∫ z : ℝ, p2 z := by
    have h0 : p2 0 ≠ 0 := by dsimp only [p2]; rw [optimalProfileDeriv_zero]; positivity
    exact integral_pos_of_integrable_nonneg_ne_zero hp2_cont hp2_int (fun z ↦ sq_nonneg _) h0
  exact ⟨hp2_cont.measurable, hp2_int, hp2_decay, hp2_pos⟩

/-- **Quantitative $\varepsilon^{-1/2}$ blow-up of the $(L^2(\Omega))'$ dual norm**: on the unit
sphere `Metric.sphere 0 1 ⊆ Metric.ball 0 2` with kernel `p(z) = (optimalProfileDeriv z) ^ 2`,
there exist `c₀ > 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀]`, a continuous nonzero test
function `g` supported inside `openTube (sphereSignedDist 1) (1 / 2)` achieves
`|(ε⁻¹ ∫_Ω p(d/ε) g)| ≥ (c₀ / √ε) * √(∫_Ω g²)`. -/
theorem concentration_l2_dual_blowup_rate :
    ∃ c₀ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∃ g : E3 → ℝ,
      Continuous g ∧ g ≠ 0 ∧
      Function.support g ⊆
        EuclideanGeometry.openTube (EuclideanGeometry.sphereSignedDist 1) (1 / 2) ∧
      (c₀ / Real.sqrt ε) * Real.sqrt (∫ x in Metric.ball (0 : E3) 2, g x ^ 2) ≤
        |ε⁻¹ * ∫ x in Metric.ball (0 : E3) 2,
          optimalProfileDeriv (EuclideanGeometry.sphereSignedDist 1 x / ε) ^ 2 * g x| := by
  let Ω : Set E3 := Metric.ball (0 : E3) 2
  let d : E3 → ℝ := EuclideanGeometry.sphereSignedDist 1
  let p : ℝ → ℝ := fun z ↦ optimalProfileDeriv z ^ 2
  let p2 : ℝ → ℝ := fun z ↦ p z ^ 2
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hcont : Continuous d := EuclideanGeometry.continuous_sphereSignedDist 1
  obtain ⟨htube, hC2, heik, hcomp, hne⟩ := sphere_tube_geom
  obtain ⟨hp2_meas, hp2_int, hp2_decay, hp2_pos⟩ := optimalProfileDeriv_pow4_props
  have hΩ_meas : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hΩ_fin : volume Ω < ⊤ := MeasureTheory.measure_ball_lt_top
  have hΓ_fin := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp
  have hΓ_pos := levelSet_zero_hausdorffMeasure_pos hδ hcont hC2 heik hcomp hne
  have hΓ_toReal_pos : 0 < (μHE[2] (EuclideanGeometry.levelSet d 0)).toReal :=
    ENNReal.toReal_pos hΓ_pos.ne' hΓ_fin.ne
  let χ : ℝ → ℝ := fun r ↦ max (1 - 4 * |r|) 0
  have hχ_cont : Continuous χ := (continuous_const.sub (continuous_const.mul continuous_abs)).max
    continuous_const
  have hχ_bdd : ∀ r : ℝ, |χ r| ≤ 1 := fun r ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [abs_nonneg r]) zero_le_one
  have hχ_zero : χ 0 = 1 := by simp [χ]
  let g_ε : ℝ → E3 → ℝ := fun ε x ↦ χ (d x) * p (d x / ε)
  set L : ℝ := (∫ z : ℝ, p2 z) * (μHE[2] (EuclideanGeometry.levelSet d 0)).toReal
  have hL_pos : 0 < L := mul_pos hp2_pos hΓ_toReal_pos
  have hlim1 : Tendsto (fun ε ↦ ε⁻¹ * ∫ x in Ω, p (d x / ε) * g_ε ε x) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h := tendsto_concentration_integral hδ hΩ_meas hΩ_fin htube hcont hC2 heik hcomp
      hp2_meas hp2_int hp2_decay (f_ε := fun _ x ↦ χ (d x)) (f := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ (hχ_cont.comp hcont).continuousOn)
      ⟨1, zero_le_one, fun _ _ x _ ↦ hχ_bdd (d x)⟩
      (fun x hx ↦ by
        have h1 : Tendsto (fun q : ℝ × E3 ↦ χ (d q.2)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (χ (d x))) :=
          ((hχ_cont.comp hcont).tendsto x).comp tendsto_snd
        dsimp only [d] at h1 ⊢
        rw [EuclideanGeometry.mem_levelSet_iff.mp hx, hχ_zero] at h1; exact h1)
    have hL_eq : (∫ z : ℝ, p2 z) * ∫ _ in EuclideanGeometry.levelSet d 0, (1 : ℝ) ∂μHE[2] = L := by
      simp [L, Measure.real]
    rw [hL_eq] at h
    exact h.congr fun ε ↦ congrArg (ε⁻¹ * ·)
      (setIntegral_congr_fun hΩ_meas fun x _ ↦ by dsimp only [g_ε, p2]; ring)
  have hlim2 : Tendsto (fun ε ↦ ε⁻¹ * ∫ x in Ω, g_ε ε x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h := tendsto_concentration_integral hδ hΩ_meas hΩ_fin htube hcont hC2 heik hcomp
      hp2_meas hp2_int hp2_decay (f_ε := fun _ x ↦ χ (d x) ^ 2) (f := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ ((hχ_cont.comp hcont).pow 2).continuousOn)
      ⟨1, zero_le_one, fun _ _ x _ ↦ by
        rw [abs_pow]; have := hχ_bdd (d x); nlinarith [abs_nonneg (χ (d x))]⟩
      (fun x hx ↦ by
        have h1 : Tendsto (fun q : ℝ × E3 ↦ χ (d q.2) ^ 2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x)
            (𝓝 (χ (d x) ^ 2)) := (((hχ_cont.comp hcont).pow 2).tendsto x).comp tendsto_snd
        dsimp only [d] at h1 ⊢
        rw [EuclideanGeometry.mem_levelSet_iff.mp hx, hχ_zero, one_pow] at h1; exact h1)
    have hL_eq : (∫ z : ℝ, p2 z) * ∫ _ in EuclideanGeometry.levelSet d 0, (1 : ℝ) ∂μHE[2] = L := by
      simp [L, Measure.real]
    rw [hL_eq] at h
    exact h.congr fun ε ↦ congrArg (ε⁻¹ * ·)
      (setIntegral_congr_fun hΩ_meas fun x _ ↦ by dsimp only [g_ε, p2]; ring)
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L / 2 ≤ ε⁻¹ * ∫ x in Ω, p (d x / ε) * g_ε ε x :=
    (hlim1.eventually (Ioi_mem_nhds (half_lt_self hL_pos))).mono fun _ h ↦ h.le
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ * ∫ x in Ω, g_ε ε x ^ 2 ≤ 2 * L :=
    (hlim2.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  obtain ⟨r₀, hr₀, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hev1.and hev2)
  refine ⟨L / (2 * Real.sqrt (2 * L)), by positivity, r₀ / 2, half_pos hr₀, fun ε hε ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hIoo ⟨hε.1, lt_of_le_of_lt hε.2 (half_lt_self hr₀)⟩
  refine ⟨g_ε ε, ?_, ?_, ?_, ?_⟩
  · exact (hχ_cont.comp hcont).mul
      (((contDiff_optimalProfileDeriv (n := ⊤)).continuous.pow 2).comp (hcont.div_const ε))
  · intro h0
    have hx0 := congrFun h0 (EuclideanGeometry.stdBasisVec 0)
    have hd0 : d (EuclideanGeometry.stdBasisVec 0) = 0 := by
      change ‖EuclideanGeometry.stdBasisVec (d := 3) 0‖ - 1 = 0
      rw [EuclideanGeometry.norm_stdBasisVec, sub_self]
    have hval : 0 < g_ε ε (EuclideanGeometry.stdBasisVec 0) := by
      dsimp only [g_ε, p]; rw [hd0, hχ_zero, one_mul, zero_div]
      exact sq_pos_of_pos (optimalProfileDeriv_pos 0)
    rw [hx0] at hval; exact lt_irrefl 0 hval
  · intro x hx
    rw [Function.mem_support] at hx
    have hχne : χ (d x) ≠ 0 := left_ne_zero_of_mul hx
    have hgt : 0 < 1 - 4 * |d x| := by
      by_contra hle; push Not at hle; exact hχne (max_eq_right hle)
    rw [EuclideanGeometry.mem_openTube_iff]; linarith
  · have hInt2_le : ∫ x in Ω, g_ε ε x ^ 2 ≤ ε * (2 * L) := by
      have := mul_le_mul_of_nonneg_left hhigh hε.1.le
      rwa [mul_inv_cancel_left₀ hε.1.ne'] at this
    have hsqrt : Real.sqrt (∫ x in Ω, g_ε ε x ^ 2) ≤ Real.sqrt ε * Real.sqrt (2 * L) := by
      rw [← Real.sqrt_mul hε.1.le]; exact Real.sqrt_le_sqrt hInt2_le
    have hsq2L_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by linarith)
    have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
    calc (L / (2 * Real.sqrt (2 * L)) / Real.sqrt ε) * Real.sqrt (∫ x in Ω, g_ε ε x ^ 2)
        ≤ (L / (2 * Real.sqrt (2 * L)) / Real.sqrt ε) * (Real.sqrt ε * Real.sqrt (2 * L)) := by
          gcongr
      _ = L / 2 := by field_simp [hsq2L_pos.ne', hsqε_pos.ne']
      _ ≤ ε⁻¹ * ∫ x in Ω, p (d x / ε) * g_ε ε x := hlow
      _ ≤ |ε⁻¹ * ∫ x in Ω, p (d x / ε) * g_ε ε x| := le_abs_self _

/-- **Failure of $(L^2(\Omega))'$ uniform boundedness**: on `Ω = Metric.ball 0 2 ⊂ ℝ³` with unit
sphere signed distance `d = sphereSignedDist 1` and kernel `p(z) = (optimalProfileDeriv z) ^ 2`,
for every `B : ℝ` there exist `ε > 0` and a continuous nonzero function `g` supported in
`openTube d (1 / 2) ⊆ Ω` with
`|ε⁻¹ ∫_Ω p(d/ε) g| > B * √(∫_Ω g²)`. -/
theorem concentration_l2_dual_unbounded (B : ℝ) :
    ∃ ε > 0, ∃ g : E3 → ℝ,
      Continuous g ∧ g ≠ 0 ∧
      Function.support g ⊆
        EuclideanGeometry.openTube (EuclideanGeometry.sphereSignedDist 1) (1 / 2) ∧
      B * Real.sqrt (∫ x in Metric.ball (0 : E3) 2, g x ^ 2) <
        |ε⁻¹ * ∫ x in Metric.ball (0 : E3) 2,
          optimalProfileDeriv (EuclideanGeometry.sphereSignedDist 1 x / ε) ^ 2 * g x| := by
  let Ω : Set E3 := Metric.ball (0 : E3) 2
  let d : E3 → ℝ := EuclideanGeometry.sphereSignedDist 1
  obtain ⟨c₀, hc₀, ε₀, hε₀, hrate⟩ := concentration_l2_dual_blowup_rate
  set B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  set ε : ℝ := min ε₀ ((c₀ / (2 * B')) ^ 2)
  have hε_pos : 0 < ε := lt_min hε₀ (by positivity)
  obtain ⟨g, hg_cont, hg_ne, hg_supp, hbound⟩ := hrate ε ⟨hε_pos, min_le_left _ _⟩
  refine ⟨ε, hε_pos, g, hg_cont, hg_ne, hg_supp, ?_⟩
  have hsqε_le : Real.sqrt ε ≤ c₀ / (2 * B') := by
    calc Real.sqrt ε ≤ Real.sqrt ((c₀ / (2 * B')) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = c₀ / (2 * B') := Real.sqrt_sq (by positivity)
  have hratio : 2 * B' ≤ c₀ / Real.sqrt ε := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hε_pos)]
    calc 2 * B' * Real.sqrt ε ≤ 2 * B' * (c₀ / (2 * B')) := by gcongr
      _ = c₀ := by field_simp [hB'_pos.ne']
  have hg2_pos : 0 < ∫ x in Ω, g x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, g x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hg_ne (funext h)
    have hx₀_Ω : x₀ ∈ Ω := sphere_tube_geom.1 (hg_supp hx₀)
    have hg2_int : IntegrableOn (fun x ↦ g x ^ 2) Ω := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 2).exists_bound_of_continuousOn
        (hg_cont.pow 2).continuousOn
      have _ : IsFiniteMeasure (volume.restrict Ω) :=
        ⟨by simpa [Ω] using MeasureTheory.measure_ball_lt_top⟩
      refine Integrable.of_bound ((hg_cont.pow 2).continuousOn.aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) M ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hM x (Metric.ball_subset_closedBall hx)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const (hg_cont.pow 2))) x₀
      ⟨hx₀_Ω, half_lt_self (sq_pos_of_ne_zero hx₀)⟩
    have hsub_Ω : Metric.ball x₀ r ⊆ Ω := fun y hy ↦ (hball hy).1
    have hlow : (g x₀ ^ 2 / 2) * (volume (Metric.ball x₀ r)).toReal ≤ ∫ x in Ω, g x ^ 2 :=
      calc (g x₀ ^ 2 / 2) * (volume (Metric.ball x₀ r)).toReal
          = ∫ _ in Metric.ball x₀ r, (g x₀ ^ 2 / 2) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
        _ ≤ ∫ x in Metric.ball x₀ r, g x ^ 2 :=
            setIntegral_mono_on (integrableOn_const MeasureTheory.measure_ball_lt_top.ne)
              (hg2_int.mono_set hsub_Ω) Metric.isOpen_ball.measurableSet fun y hy ↦ (hball hy).2.le
        _ ≤ ∫ x in Ω, g x ^ 2 :=
            setIntegral_mono_set hg2_int (Eventually.of_forall fun y ↦ sq_nonneg (g y))
              hsub_Ω.eventuallySubset
    have hvol_pos : 0 < (volume (Metric.ball x₀ r)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne'
        MeasureTheory.measure_ball_lt_top.ne
    exact lt_of_lt_of_le (mul_pos (half_pos (sq_pos_of_ne_zero hx₀)) hvol_pos) hlow
  have hB_lt : B < c₀ / Real.sqrt ε := lt_of_lt_of_le (by linarith [le_max_left B 0]) hratio
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hB_lt (Real.sqrt_pos.mpr hg2_pos)) hbound

end L2UnboundednessWitness

end PhaseField
