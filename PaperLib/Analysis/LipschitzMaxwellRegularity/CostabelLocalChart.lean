module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelStarDomain
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelChartGeom
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelSlobodeckij
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth Star Domains in Local Lipschitz Boundary Charts

This module proves **`exists_smoothStarDomain_in_chart`**: for any Lipschitz boundary chart
parameters `(r₀, M)` and any $M$-Lipschitz profile $\psi$ with $\psi(0) = 0$, constructs a
one-parameter family of smooth star-shaped subdomains $D \Subset \{y : y_3 > \psi(y')\}$ with
uniform star parameters `(rMin_c, rMax_c, M_c)` that approximate the graph within $O(s)$ near the
origin and satisfy a Markov/mean-value surface-by-volume bound on the upper dome.
-/

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

/-! ### Part 4: Main Chart Star Domain Construction with Dome Markov Bound -/

public section

/-- **Smooth star domains in local Lipschitz boundary charts with dome Markov bound**:
for any cylinder radius `r₀ > 0` and Lipschitz constant `M ≥ 0`, there exist uniform parameters
`(rMin_c, rMax_c, M_c, C_dome, a, h)` such that for every `M`-Lipschitz profile `ψ` with `ψ 0 = 0`,
every scale `0 < s ≤ a / 4`, and every continuous `F ≥ 0`, there exists a `SmoothStarDomain` `D`
centered at `p_c = (0, h)` satisfying:
1. Uniform star parameters `(D.rMin, D.rMax, D.M) = (rMin_c, rMax_c, M_c)`;
2. Strict inclusion `p_c + closure D ⊆ boundaryCylinder 3 (r₀ / 2) M ∩ {ψ(y') < y₃}`;
3. Near-origin containment and distance comparison up to `s / 4` on `ball 0 (a / 8)`;
4. Dome surface integral bounded by `C_dome` times the volume integral of `F` on
   `ball p_c rMax_c`. -/
theorem exists_smoothStarDomain_in_chart {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) :
    ∃ (rMin_c rMax_c M_c C_dome a h : ℝ),
      0 < rMin_c ∧ rMin_c ≤ rMax_c ∧ 0 ≤ M_c ∧ 0 < C_dome ∧
      0 < a ∧ a < r₀ / 4 ∧ 0 < h ∧ h + rMax_c + a / 2 < r₀ ∧
      ∀ {ψ : EuclideanSpace ℝ (Fin 2) → ℝ},
        ψ 0 = 0 →
        (∀ x y, |ψ x - ψ y| ≤ M * ‖x - y‖) →
        ∀ {s : ℝ}, 0 < s → s ≤ a / 4 →
        ∀ {F : Euclid3 → ℝ}, Continuous F → (∀ y, 0 ≤ F y) →
          ∃ D : SmoothStarDomain,
            D.rMin = rMin_c ∧ D.rMax = rMax_c ∧ D.M = M_c ∧
            (∀ q ∈ closure D.openSet,
              euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + q ∈
                boundaryCylinder 3 (r₀ / 2) M ∧
              ψ (tangentialCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + q)) <
                verticalCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + q)) ∧
            (∀ y ∈ ball (0 : Euclid3) (a / 8),
              ψ (tangentialCoord y) + s / 4 < verticalCoord y →
                y - euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h ∈ D.openSet ∧
                Metric.infDist y {z : Euclid3 | ψ (tangentialCoord z) < verticalCoord z}ᶜ -
                    s / 4 ≤
                  Metric.infDist (y - euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h)
                    D.openSetᶜ) ∧
            ∫ Q in {Q : Euclid3 |
                ψ (tangentialCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + Q)) +
                  s / 2 ≤
                verticalCoord (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + Q)},
              F (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h + Q) ∂D.surfaceMeasure ≤
              C_dome *
                ∫ y in ball (euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h) rMax_c, F y := by
  set a : ℝ := r₀ / (16 * (M + 2))
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < r₀ / 4 := by
    dsimp only [a]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hr₀, hM]
  set h : ℝ := (4 * M + 6) * a
  have hh_pos : 0 < h := by positivity
  set b : ℝ := 2 * h
  have hb_pos : 0 < b := by positivity
  have hab : a ≤ b := by nlinarith only [ha_pos, hM]
  have hsum_lt : h + b + a / 2 < r₀ := by
    have hr₀_eq : r₀ = (16 * M + 32) * a := by
      dsimp only [a]; field_simp [show M + 2 ≠ 0 by linarith]; ring
    nlinarith only [hr₀_eq, ha_pos, hM]
  set L : ℝ := max (2 * b ^ 3 / a ^ 2) (3 * (M + 1) * b)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set rMin_c : ℝ := a / 2
  set rMax_c : ℝ := b
  set M_c : ℝ := (8 / 3) * L
  have hrMin_pos : 0 < rMin_c := by positivity
  have hrMinMax : rMin_c ≤ rMax_c := by dsimp only [rMin_c, rMax_c]; linarith only [ha_pos, hab]
  have hMc_nn : 0 ≤ M_c := by positivity
  set C_J : ℝ := rMax_c ^ 3 * Real.sqrt (rMin_c ^ 2 + M_c ^ 2) / rMin_c ^ 2
  have hCJ_pos : 0 < C_J := div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
    (by positivity)
  set C_dome : ℝ := 16 * C_J / a ^ 3
  have hCdome_pos : 0 < C_dome := by positivity
  refine ⟨rMin_c, rMax_c, M_c, C_dome, a, h, hrMin_pos, hrMinMax, hMc_nn, hCdome_pos,
    ha_pos, ha_lt, hh_pos, hsum_lt, ?_⟩
  intro ψ hψ0 hψ_lip s hs_pos hs_le F hF_c hF_nn
  set p_c : Euclid3 := euclideanSplitJoin (0 : EuclideanSpace ℝ (Fin 2)) h
  set ε : ℝ := min (1 / 8) (min (a / (100 * L)) (s / (4 * (M + 1) * (10 * L + 3 * b + 1))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_le_8 : ε ≤ 1 / 8 := min_le_left _ _
  have hε_le_a : ε ≤ a / (100 * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_s : ε ≤ s / (4 * (M + 1) * (10 * L + 3 * b + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h7Lε_a : 7 * L * ε ≤ (7 / 100) * a := by
    have h1 : L * ε ≤ a / 100 := by
      have h2 := mul_le_mul_of_nonneg_left hε_le_a hL_pos.le
      have h3 : L * (a / (100 * L)) = a / 100 := by field_simp [hL_pos.ne']
      linarith only [h2, h3]
    linarith only [h1]
  have hmargin_s : (M + 1) * (10 * L + 3 * b) * ε < s / 4 := by
    have hden_pos : 0 < 4 * (M + 1) * (10 * L + 3 * b + 1) := by positivity
    have h1 : (M + 1) * (10 * L + 3 * b) * ε ≤
        (M + 1) * (10 * L + 3 * b) * (s / (4 * (M + 1) * (10 * L + 3 * b + 1))) :=
      mul_le_mul_of_nonneg_left hε_le_s (by positivity)
    have h2 : (M + 1) * (10 * L + 3 * b) * (s / (4 * (M + 1) * (10 * L + 3 * b + 1))) < s / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hden_pos (by norm_num)]
      nlinarith only [hs_pos, hM, hL_pos, hb_pos]
    exact h1.trans_lt h2
  let φ : ContDiffBump (0 : Euclid3) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  have hφ_rOut : φ.rOut = ε := rfl
  -- Smooth star domain constructor for any parameter `R ∈ [3/4, 1]`
  have hmkDom : ∀ {R : ℝ}, 3 / 4 ≤ R → R ≤ 1 →
      ∃ D : SmoothStarDomain,
        D.rMin = rMin_c ∧ D.rMax = rMax_c ∧ D.M = M_c ∧
        (∀ x : Euclid3,
          D.ρ x = mollifyRadial φ (chartStarRad a b h ψ R) (chartUnitDir x) - 4 * L * ε) := by
    intro R hR_lo hR_hi
    have hg_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 →
        |chartStarRad a b h ψ R θ₁ - chartStarRad a b h ψ R θ₂| ≤ L * ‖θ₁ - θ₂‖ :=
      fun h₁ h₂ ↦ chartStarRad_lipschitz_sphere ha_pos hab hM rfl hR_lo hR_hi hψ0 hψ_lip h₁ h₂
    have hg_bdd : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |chartStarRad a b h ψ R θ| ≤ b := fun hθ ↦ by
      obtain ⟨hm, _, _, hle⟩ :=
        chartStarRad_mem_and_bounds ha_pos hab hM rfl hR_lo hR_hi hψ0 hψ_lip hθ
      rw [mem_chartStarSet_iff] at hm
      exact abs_le.mpr ⟨by linarith only [hm.1, hb_pos], hle⟩
    have hm_cd : ContDiff ℝ ∞ (mollifyRadial φ (chartStarRad a b h ψ R)) :=
      contDiff_mollifyRadial φ hg_lip hg_bdd
    let ρR : Euclid3 → ℝ :=
      fun x ↦ mollifyRadial φ (chartStarRad a b h ψ R) (chartUnitDir x) - 4 * L * ε
    have hρR_sand : ∀ {x : Euclid3}, x ≠ 0 →
        chartStarRad a b h ψ R (chartUnitDir x) - 7 * L * ε ≤ ρR x ∧
        ρR x ≤ chartStarRad a b h ψ R (chartUnitDir x) - L * ε := fun {x} hx ↦ by
      have hdist := mollifyRadial_dist_le φ (hφ_rOut ▸ hε_le_8) hL_pos.le hg_lip hg_bdd
        (norm_chartUnitDir hx)
      rw [hφ_rOut] at hdist
      have habs := abs_le.mp hdist
      dsimp only [ρR]
      exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
    refine ⟨{
      ρ := ρR
      rMin := rMin_c
      rMax := rMax_c
      M := M_c
      hrMin_pos := hrMin_pos
      hrMin_le_rMax := hrMinMax
      hM_nonneg := hMc_nn
      hρ_contDiffOn := (hm_cd.comp_contDiffOn contDiffOn_chartUnitDir).sub contDiffOn_const
      hρ_hom := fun t ht x hx ↦ by dsimp only [ρR]; rw [chartUnitDir_smul ht hx]
      hρ_lo := fun x hx ↦ by
        obtain ⟨_, hge, _, _⟩ := chartStarRad_mem_and_bounds ha_pos hab hM rfl hR_lo hR_hi hψ0
          hψ_lip (norm_chartUnitDir hx)
        dsimp only [rMin_c]
        linarith only [(hρR_sand hx).1, hge, h7Lε_a, ha_pos]
      hρ_hi := fun x hx ↦ by
        obtain ⟨_, _, _, hle⟩ := chartStarRad_mem_and_bounds ha_pos hab hM rfl hR_lo hR_hi hψ0
          hψ_lip (norm_chartUnitDir hx)
        have hLε : 0 < L * ε := mul_pos hL_pos hε_pos
        dsimp only [rMax_c]
        linarith only [(hρR_sand hx).2, hle, hLε]
      hρ_fderiv := fun θ hθ ↦ by
        have hθ0 : θ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hθ; norm_num at hθ
        have hfu := hasFDerivAt_chartUnitDir_of_norm_one hθ
        have hfm : HasFDerivAt (mollifyRadial φ (chartStarRad a b h ψ R))
            (fderiv ℝ (mollifyRadial φ (chartStarRad a b h ψ R)) θ) (chartUnitDir θ) := by
          rw [chartUnitDir_of_norm_one hθ]
          exact (hm_cd.differentiable (by simp) θ).hasFDerivAt
        have hcomp : HasFDerivAt ρR
            ((fderiv ℝ (mollifyRadial φ (chartStarRad a b h ψ R)) θ).comp
              (chartTangentProj θ)) θ :=
          (hfm.comp θ hfu).sub_const (4 * L * ε)
        rw [hcomp.fderiv]
        have hnm := norm_fderiv_mollifyRadial_le φ (hφ_rOut ▸ hε_le_8) hL_pos.le hg_lip hg_bdd hθ
        have hnt : ‖chartTangentProj θ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            simpa using norm_chartTangentProj_le hθ v
        calc ‖(fderiv ℝ (mollifyRadial φ (chartStarRad a b h ψ R)) θ).comp (chartTangentProj θ)‖
            ≤ ‖fderiv ℝ (mollifyRadial φ (chartStarRad a b h ψ R)) θ‖ * ‖chartTangentProj θ‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M_c * 1 := mul_le_mul hnm hnt (norm_nonneg _) hMc_nn
          _ = M_c := mul_one _
    }, rfl, rfl, rfl, fun _ ↦ rfl⟩
  -- Pick optimal `R₀ ∈ [3/4, 1]` by minimizing the continuous dome majorant `Φ(R)`
  let αE : Euclid3 → ℝ := mollifyRadial φ (ellipRad a b)
  have hE_lip : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 →
      |ellipRad a b θ₁ - ellipRad a b θ₂| ≤ L * ‖θ₁ - θ₂‖ := fun h₁ h₂ ↦
    (ellipRad_lipschitz_sphere ha_pos hab h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hE_bdd : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |ellipRad a b θ| ≤ b := fun {θ} hθ ↦ by
    have hθ0 : θ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hθ; norm_num at hθ
    obtain ⟨hlo, hhi⟩ := ellipRad_bounds ha_pos hab hθ0
    exact abs_le.mpr ⟨by linarith only [hlo, ha_pos, hb_pos], hhi⟩
  have hαE_cont : Continuous αE := (contDiff_mollifyRadial φ hE_lip hE_bdd).continuous
  have hαE_bounds : ∀ θ : sphere (0 : Euclid3) 1, a ≤ αE θ ∧ αE θ ≤ b := fun θ ↦ by
    have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    exact mollifyRadial_bounds φ (hφ_rOut ▸ hε_le_8) ha_pos hab hE_lip
      (fun hu ↦ (ellipRad_bounds ha_pos hab
        (fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu)).1)
      (fun hu ↦ (ellipRad_bounds ha_pos hab
        (fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu)).2) hθ1
  have : IsFiniteMeasure (volume : Measure Euclid3).toSphere :=
    SmoothStarDomain.isFiniteMeasure_toSphere3
  let Ψ : ℝ → sphere (0 : Euclid3) 1 → ℝ := fun R θ ↦
    C_J * F (p_c + (R * αE θ - 4 * L * ε) • (θ : Euclid3))
  have hΨ_cont : Continuous (Function.uncurry Ψ) := by
    have harg : Continuous (fun p : ℝ × sphere (0 : Euclid3) 1 ↦
        p_c + (p.1 * αE p.2 - 4 * L * ε) • (p.2 : Euclid3)) :=
      continuous_const.add
        (((continuous_fst.mul (hαE_cont.comp (continuous_subtype_val.comp continuous_snd))).sub
          continuous_const).smul (continuous_subtype_val.comp continuous_snd))
    exact continuous_const.mul (hF_c.comp harg)
  let Φ : ℝ → ℝ := fun R ↦ ∫ θ : sphere (0 : Euclid3) 1, Ψ R θ ∂(volume : Measure Euclid3).toSphere
  have hΦ_cont : ContinuousOn Φ (Icc (3 / 4) 1) := by
    have hpair_comp : IsCompact (Icc (3 / 4 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : Euclid3) 1))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨BΨ, hBΨ⟩ := hpair_comp.exists_bound_of_continuousOn hΨ_cont.continuousOn
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine continuous_iff_continuousAt.mpr fun ⟨R, hR⟩ ↦ ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ max BΨ 0) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun ⟨R', _⟩ ↦
        (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun ⟨R', hR'⟩ ↦ ae_of_all _ fun θ ↦
        (hBΨ (R', θ) ⟨hR', mem_univ θ⟩).trans (le_max_left _ _)
    · exact ae_of_all _ fun θ ↦
        (hΨ_cont.comp (continuous_subtype_val.prodMk continuous_const)).continuousAt
  obtain ⟨R₀, hR₀_mem, hR₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (3 / 4 : ℝ) ≤ 1)) hΦ_cont
  -- Bound `∫ R in Icc (3/4) 1, Φ R` by Fubini + affine change of variables + polar coordinates
  have hΦ_int_le : ∫ R in Icc (3 / 4 : ℝ) 1, Φ R ≤
      (4 * C_J / a ^ 3) * ∫ y in ball p_c rMax_c, F y := by
    have hswap : ∫ R in Icc (3 / 4 : ℝ) 1, Φ R =
        ∫ θ : sphere (0 : Euclid3) 1, (∫ R in Icc (3 / 4 : ℝ) 1, Ψ R θ)
          ∂(volume : Measure Euclid3).toSphere := by
      have hpair_int : Integrable (Function.uncurry Ψ)
          ((volume.restrict (Icc (3 / 4 : ℝ) 1)).prod (volume : Measure Euclid3).toSphere) := by
        have hcomp : IsCompact (Icc (3 / 4 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : Euclid3) 1))) :=
          isCompact_Icc.prod isCompact_univ
        obtain ⟨BΨ, hBΨ⟩ := hcomp.exists_bound_of_continuousOn hΨ_cont.continuousOn
        have hfin : IsFiniteMeasure (volume.restrict (Icc (3 / 4 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        refine Integrable.mono' (integrable_const (max BΨ 0)) hΨ_cont.aestronglyMeasurable ?_
        have hsupp : ∀ᵐ p ∂((volume.restrict (Icc (3 / 4 : ℝ) 1)).prod
            (volume : Measure Euclid3).toSphere), p.1 ∈ Icc (3 / 4 : ℝ) 1 := by
          have h1 : ∀ᵐ R ∂(volume.restrict (Icc (3 / 4 : ℝ) 1)), R ∈ Icc (3 / 4 : ℝ) 1 :=
            ae_restrict_mem measurableSet_Icc
          exact Measure.quasiMeasurePreserving_fst.ae h1
        filter_upwards [hsupp] with p hp
        exact (hBΨ p ⟨hp, mem_univ _⟩).trans (le_max_left _ _)
      exact MeasureTheory.integral_integral_swap hpair_int
    have hray_le : ∀ θ : sphere (0 : Euclid3) 1,
        ∫ R in Icc (3 / 4 : ℝ) 1, Ψ R θ ≤
          (4 * C_J / a ^ 3) *
            ∫ r in Ioi (0 : ℝ),
              r ^ (3 - 1) • (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
                (r • (θ : Euclid3)) := fun θ ↦ by
      have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      obtain ⟨hα_lo, hα_hi⟩ := hαE_bounds θ
      have hα_pos : 0 < αE θ := ha_pos.trans_le hα_lo
      set r₁ : ℝ := (3 / 4) * αE θ - 4 * L * ε
      set r₂ : ℝ := αE θ - 4 * L * ε
      have hr₁_ge : a / 2 ≤ r₁ := by
        have h4Lε : 4 * L * ε ≤ (4 / 7) * ((7 / 100) * a) := by nlinarith only [h7Lε_a]
        dsimp only [r₁]; nlinarith only [hα_lo, h4Lε, ha_pos]
      have hr₁_le_r₂ : r₁ ≤ r₂ := by dsimp only [r₁, r₂]; linarith only [hα_pos]
      have hr₂_lt : r₂ < rMax_c := by
        have hLε : 0 < L * ε := mul_pos hL_pos hε_pos
        dsimp only [r₂, rMax_c]; linarith only [hα_hi, hLε]
      have hchange : ∫ R in Icc (3 / 4 : ℝ) 1, Ψ R θ =
          C_J * ((αE θ)⁻¹ * ∫ r in r₁..r₂, F (p_c + r • (θ : Euclid3))) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)]
        dsimp only [Ψ]
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hc := intervalIntegral.integral_comp_mul_sub
          (f := fun r : ℝ ↦ F (p_c + r • (θ : Euclid3))) (a := 3 / 4) (b := 1)
          (c := αE θ) (d := 4 * L * ε) hα_pos.ne'
        have hcomm : (fun R : ℝ ↦ F (p_c + (R * αE θ - 4 * L * ε) • (θ : Euclid3))) =
            fun R : ℝ ↦ F (p_c + (αE θ * R - 4 * L * ε) • (θ : Euclid3)) := by
          ext R; rw [mul_comm]
        rw [hcomm, hc, smul_eq_mul, mul_comm (αE θ) (3 / 4), mul_one]
      have hf_c : Continuous (fun r : ℝ ↦ F (p_c + r • (θ : Euclid3))) :=
        hF_c.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h1 : ∫ r in r₁..r₂, F (p_c + r • (θ : Euclid3)) ≤
          (4 / a ^ 2) * ∫ r in r₁..r₂, r ^ 2 * F (p_c + r • (θ : Euclid3)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hr₁_le_r₂ (hf_c.intervalIntegrable r₁ r₂)
          ((continuous_const.mul ((continuous_pow 2).mul hf_c)).intervalIntegrable r₁ r₂)
          fun r hr ↦ ?_
        have hr_ge : a / 2 ≤ r := hr₁_ge.trans hr.1
        have hr2 : a ^ 2 / 4 ≤ r ^ 2 := by nlinarith only [hr_ge, ha_pos]
        have hcoef : 1 ≤ (4 / a ^ 2) * r ^ 2 := by
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith only [hr2]
        nlinarith only [hcoef, hF_nn (p_c + r • (θ : Euclid3))]
      have h2 : ∫ r in r₁..r₂, r ^ 2 * F (p_c + r • (θ : Euclid3)) ≤
          ∫ r in Ioi (0 : ℝ),
            r ^ (3 - 1) • (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
              (r • (θ : Euclid3)) := by
        rw [intervalIntegral.integral_of_le hr₁_le_r₂]
        have hsub : Ioc r₁ r₂ ⊆ Ioi (0 : ℝ) := fun r hr ↦ by
          change 0 < r; linarith only [hr.1, hr₁_ge, ha_pos]
        have heq_on : Set.EqOn (fun r : ℝ ↦ r ^ 2 * F (p_c + r • (θ : Euclid3)))
            (fun r : ℝ ↦ r ^ (3 - 1) • (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
              (r • (θ : Euclid3))) (Ioc r₁ r₂) := fun r hr ↦ by
          have hr_pos : 0 < r := by linarith only [hr.1, hr₁_ge, ha_pos]
          have hmem : r • (θ : Euclid3) ∈ ball (0 : Euclid3) rMax_c := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hθ1, mul_one]
            exact hr.2.trans_lt hr₂_lt
          dsimp only; rw [indicator_of_mem hmem]; simp [smul_eq_mul]
        rw [setIntegral_congr_fun measurableSet_Ioc heq_on]
        refine setIntegral_mono_set ?_ ?_ (Eventually.of_forall hsub)
        · have hunion : Ioi (0 : ℝ) = Ioo 0 rMax_c ∪ Ici rMax_c := by
            ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
            constructor
            · intro hr; by_cases hlt : r < rMax_c
              · exact Or.inl ⟨hr, hlt⟩
              · exact Or.inr (not_lt.mp hlt)
            · rintro (⟨hr, _⟩ | hr)
              · exact hr
              · exact lt_of_lt_of_le (by positivity : 0 < rMax_c) hr
          rw [hunion, integrableOn_union]
          refine ⟨?_, ?_⟩
          · have heq2 : Set.EqOn
                (fun r : ℝ ↦ r ^ (3 - 1) •
                  (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q)) (r • (θ : Euclid3)))
                (fun r : ℝ ↦ r ^ 2 * F (p_c + r • (θ : Euclid3))) (Ioo 0 rMax_c) := fun r hr ↦ by
              have hmem : r • (θ : Euclid3) ∈ ball (0 : Euclid3) rMax_c := by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le, hθ1, mul_one]
                exact hr.2
              dsimp only; rw [indicator_of_mem hmem]; simp [smul_eq_mul]
            exact (((continuous_pow 2).mul hf_c).continuousOn.integrableOn_Icc.mono_set
              Ioo_subset_Icc_self).congr_fun heq2.symm measurableSet_Ioo
          · have hzero : Set.EqOn
                (fun r : ℝ ↦ r ^ (3 - 1) •
                  (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q)) (r • (θ : Euclid3)))
                (fun _ : ℝ ↦ (0 : ℝ)) (Ici rMax_c) := fun r hr ↦ by
              have hr0 : 0 < r := lt_of_lt_of_le (by positivity : 0 < rMax_c) hr
              have hnot : r • (θ : Euclid3) ∉ ball (0 : Euclid3) rMax_c := by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, hθ1, mul_one]
                exact not_lt.mpr hr
              dsimp only; rw [indicator_of_notMem hnot, smul_zero]
            exact (integrableOn_zero (μ := volume) (s := Ici rMax_c)).congr_fun hzero.symm
              measurableSet_Ici
        · refine (ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_
          dsimp only
          by_cases hmem : r • (θ : Euclid3) ∈ ball (0 : Euclid3) rMax_c
          · rw [indicator_of_mem hmem, smul_eq_mul]
            exact mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (hF_nn _)
          · rw [indicator_of_notMem hmem, smul_zero]; exact le_rfl
      have hinv_le : (αE θ)⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hα_lo
      have hint_nn : 0 ≤ ∫ r in r₁..r₂, F (p_c + r • (θ : Euclid3)) :=
        intervalIntegral.integral_nonneg hr₁_le_r₂ fun r _ ↦ hF_nn _
      have hint2_nn : 0 ≤ ∫ r in r₁..r₂, r ^ 2 * F (p_c + r • (θ : Euclid3)) :=
        intervalIntegral.integral_nonneg hr₁_le_r₂ fun r _ ↦ mul_nonneg (sq_nonneg r) (hF_nn _)
      rw [hchange]
      calc C_J * ((αE θ)⁻¹ * ∫ r in r₁..r₂, F (p_c + r • (θ : Euclid3)))
          ≤ C_J * (a⁻¹ * ((4 / a ^ 2) * ∫ r in r₁..r₂, r ^ 2 * F (p_c + r • (θ : Euclid3)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hinv_le h1 hint_nn (inv_nonneg.mpr ha_pos.le)) hCJ_pos.le
        _ = (4 * C_J / a ^ 3) * ∫ r in r₁..r₂, r ^ 2 * F (p_c + r • (θ : Euclid3)) := by
            field_simp [ha_pos.ne']
        _ ≤ (4 * C_J / a ^ 3) *
              ∫ r in Ioi (0 : ℝ),
                r ^ (3 - 1) • (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
                  (r • (θ : Euclid3)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hF_ind_int : Integrable
        ((ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))) volume := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact ((hF_c.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 rMax_c)).mono_set ball_subset_closedBall
    have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := volume) _ hF_ind_int
    rw [integral_indicator measurableSet_ball, finrank_euclideanSpace_fin] at hpol
    have htrans : ∫ q in ball (0 : Euclid3) rMax_c, F (p_c + q) = ∫ y in ball p_c rMax_c, F y := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self (fun y ↦ (ball p_c rMax_c).indicator F y) p_c]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have hiff : p_c + q ∈ ball p_c rMax_c ↔ q ∈ ball (0 : Euclid3) rMax_c := by
        simp [mem_ball, dist_eq_norm]
      dsimp only
      by_cases hq : q ∈ ball (0 : Euclid3) rMax_c
      · rw [indicator_of_mem hq, indicator_of_mem (hiff.mpr hq)]
      · rw [indicator_of_notMem hq, indicator_of_notMem (mt hiff.mp hq)]
    have hlhs_int : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦ ∫ R in Icc (3 / 4 : ℝ) 1, Ψ R θ)
        (volume : Measure Euclid3).toSphere := by
      have hcomp : IsCompact (Icc (3 / 4 : ℝ) 1 ×ˢ (univ : Set (sphere (0 : Euclid3) 1))) :=
        isCompact_Icc.prod isCompact_univ
      obtain ⟨BΨ, hBΨ⟩ := hcomp.exists_bound_of_continuousOn hΨ_cont.continuousOn
      have hcont_int :
          Continuous (fun θ : sphere (0 : Euclid3) 1 ↦ ∫ R in Icc (3 / 4 : ℝ) 1, Ψ R θ) := by
        have hfin : IsFiniteMeasure (volume.restrict (Icc (3 / 4 : ℝ) 1)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
        refine continuousAt_of_dominated (bound := fun _ ↦ max BΨ 0) ?_ ?_ (integrable_const _) ?_
        · exact Eventually.of_forall fun θ' ↦
            (hΨ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        · exact Eventually.of_forall fun θ' ↦ (ae_restrict_mem measurableSet_Icc).mono fun R hR ↦
            (hBΨ (R, θ') ⟨hR, mem_univ _⟩).trans (le_max_left _ _)
        · exact ae_of_all _ fun R ↦
            (hΨ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
      exact hcont_int.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦
        (4 * C_J / a ^ 3) * ∫ r in Ioi (0 : ℝ),
          r ^ (3 - 1) • (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
            (r • (θ : Euclid3))) (volume : Measure Euclid3).toSphere := by
      obtain ⟨hint, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere
        ((ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))) hF_ind_int
      have hbase : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦
          ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) •
            (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q)) (r • (θ : Euclid3)))
          (volume : Measure Euclid3).toSphere := by
        refine hint.integral_prod_left.congr (ae_of_all _ fun θ ↦ ?_)
        simpa [finrank_euclideanSpace_fin] using
          TauCeti.integral_volumeIoiPow (Module.finrank ℝ Euclid3 - 1)
            (fun r ↦ (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
              (r • (θ : Euclid3)))
      exact hbase.const_mul (4 * C_J / a ^ 3)
    rw [hswap]
    calc ∫ θ : sphere (0 : Euclid3) 1, (∫ R in Icc (3 / 4 : ℝ) 1, Ψ R θ)
            ∂(volume : Measure Euclid3).toSphere
        ≤ ∫ θ : sphere (0 : Euclid3) 1,
            ((4 * C_J / a ^ 3) * ∫ r in Ioi (0 : ℝ),
              r ^ (3 - 1) • (ball (0 : Euclid3) rMax_c).indicator (fun q ↦ F (p_c + q))
                (r • (θ : Euclid3)))
            ∂(volume : Measure Euclid3).toSphere := integral_mono hlhs_int hrhs_int hray_le
      _ = (4 * C_J / a ^ 3) * ∫ y in ball p_c rMax_c, F y := by
          rw [integral_const_mul, ← hpol, htrans]
  have hΦR₀_le : Φ R₀ ≤ C_dome * ∫ y in ball p_c rMax_c, F y := by
    have hvol : (1 / 4 : ℝ) * Φ R₀ ≤ ∫ R in Icc (3 / 4 : ℝ) 1, Φ R := by
      have hconst : ∫ _ in Icc (3 / 4 : ℝ) 1, Φ R₀ = (1 / 4 : ℝ) * Φ R₀ := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
          smul_eq_mul]
        norm_num
      rw [← hconst]
      exact setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        (hΦ_cont.integrableOn_compact isCompact_Icc) measurableSet_Icc fun R hR ↦ hR₀_min hR
    have hcd : C_dome = 4 * (4 * C_J / a ^ 3) := by dsimp only [C_dome]; ring
    rw [hcd]; linarith only [hvol, hΦ_int_le]
  -- Instantiate `D` at `R₀` and verify all four required properties
  obtain ⟨D, hDmin, hDmax, hDM, hDρ⟩ := hmkDom hR₀_mem.1 hR₀_mem.2
  have hg_lip₀ : ∀ {θ₁ θ₂ : Euclid3}, ‖θ₁‖ = 1 → ‖θ₂‖ = 1 →
      |chartStarRad a b h ψ R₀ θ₁ - chartStarRad a b h ψ R₀ θ₂| ≤ L * ‖θ₁ - θ₂‖ :=
    fun h₁ h₂ ↦ chartStarRad_lipschitz_sphere ha_pos hab hM rfl hR₀_mem.1 hR₀_mem.2 hψ0 hψ_lip h₁ h₂
  have hg_bdd₀ : ∀ {θ : Euclid3}, ‖θ‖ = 1 → |chartStarRad a b h ψ R₀ θ| ≤ b := fun hθ ↦ by
    obtain ⟨hm, _, _, hle⟩ := chartStarRad_mem_and_bounds ha_pos hab hM rfl hR₀_mem.1 hR₀_mem.2
      hψ0 hψ_lip hθ
    rw [mem_chartStarSet_iff] at hm
    exact abs_le.mpr ⟨by linarith only [hm.1, hb_pos], hle⟩
  have hDρ_sand : ∀ {x : Euclid3}, x ≠ 0 →
      chartStarRad a b h ψ R₀ (chartUnitDir x) - 7 * L * ε ≤ D.ρ x ∧
      D.ρ x ≤ chartStarRad a b h ψ R₀ (chartUnitDir x) - L * ε := fun {x} hx ↦ by
    have hdist := mollifyRadial_dist_le φ (hφ_rOut ▸ hε_le_8) hL_pos.le hg_lip₀ hg_bdd₀
      (norm_chartUnitDir hx)
    rw [hφ_rOut] at hdist
    have habs := abs_le.mp hdist
    rw [hDρ x]
    exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
  -- Auxiliary lemma: every `z ∈ ball 0 (a / 4)` with `ψ(z') + s / 4 < z₃` satisfies `z - p_c ∈ D`
  have hball4_in : ∀ z ∈ ball (0 : Euclid3) (a / 4),
      ψ (tangentialCoord z) + s / 4 < verticalCoord z → z - p_c ∈ D.openSet := by
    intro z hz habove
    rw [mem_ball_zero_iff] at hz
    set w : Euclid3 := z - p_c
    have hpc_t : tangentialCoord p_c = 0 := tangentialCoord_euclideanSplitJoin 0 h
    have hpc_v : verticalCoord p_c = h := verticalCoord_euclideanSplitJoin (by norm_num) 0 h
    have hwt : tangentialCoord w = tangentialCoord z := by
      have h1 : tangentialCoord (w + p_c) = tangentialCoord z := by
        dsimp only [w]; rw [sub_add_cancel]
      rw [tangentialCoord_add, hpc_t, add_zero] at h1
      exact h1
    have hwv : verticalCoord w = verticalCoord z - h := by
      have h1 : verticalCoord (w + p_c) = verticalCoord z := by
        dsimp only [w]; rw [sub_add_cancel]
      rw [verticalCoord_add, hpc_v] at h1
      linarith only [h1]
    have hzv : |verticalCoord z| < a / 4 := (abs_verticalCoord_le_norm z).trans_lt hz
    have hwv_neg : verticalCoord w < -(3 * a) := by
      have := (abs_lt.mp hzv).2; dsimp only [h] at hwv; nlinarith only [hwv, this, ha_pos, hM]
    have hw0 : w ≠ 0 := fun h0 ↦ by
      rw [h0] at hwv_neg
      have : verticalCoord (0 : Euclid3) = 0 := by simp
      linarith only [hwv_neg, this, ha_pos]
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set θ : Euclid3 := chartUnitDir w
    have hθ1 : ‖θ‖ = 1 := norm_chartUnitDir hw0
    have hE_margin : ‖w‖ < (3 / 5) * ellipRad a b θ := by
      have hq_le : ‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2 < (3 / 5) ^ 2 := by
        have ht1 : ‖tangentialCoord w‖ < a / 4 := by
          rw [hwt]; exact (norm_tangentialCoord_le z).trans_lt hz
        have ht2 : ‖tangentialCoord w‖ ^ 2 / a ^ 2 < 1 / 16 := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith only [ht1, norm_nonneg (tangentialCoord w), ha_pos]
        have hv1 : |verticalCoord w| < h + a / 4 := by
          rw [hwv]; exact (abs_sub _ _).trans_lt (by linarith only [hzv, abs_of_pos hh_pos])
        have hv2 : |verticalCoord w| / b < 25 / 48 := by
          rw [div_lt_iff₀ hb_pos]
          nlinarith only [hv1, ha_pos, hM]
        have hv3 : verticalCoord w ^ 2 / b ^ 2 < (25 / 48) ^ 2 := by
          rw [← sq_abs (verticalCoord w), ← div_pow]
          exact pow_lt_pow_left₀ hv2 (div_nonneg (abs_nonneg _) hb_pos.le) (by norm_num)
        linarith only [ht2, hv3]
      have hE_eq : ellipRad a b θ =
          ‖w‖ / Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) :=
        ellipRad_unitDir hw0
      rw [hE_eq]
      have hsq_lt :
          Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) < 3 / 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
        exact Real.sqrt_lt_sqrt (by positivity) hq_le
      have hsq_pos :
          0 < Real.sqrt (‖tangentialCoord w‖ ^ 2 / a ^ 2 + verticalCoord w ^ 2 / b ^ 2) := by
        obtain ⟨hlo, _⟩ := ellipRad_quad_bounds ha_pos hab w
        exact Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hlo)
      rw [mul_div_assoc', lt_div_iff₀ hsq_pos]
      nlinarith only [hsq_lt, hwn_pos]
    set t₀ : ℝ := ‖w‖ + 7 * L * ε + L * ε
    have ht₀_mem : t₀ ∈ chartStarSet a b h ψ R₀ θ := by
      rw [mem_chartStarSet_iff]
      have hE_ge : a ≤ ellipRad a b θ :=
        (ellipRad_bounds ha_pos hab (fun h0 ↦ by rw [h0, norm_zero] at hθ1; norm_num at hθ1)).1
      refine ⟨by positivity, ?_, ?_⟩
      · have h8Lε : 8 * L * ε ≤ (8 / 100) * a := by
          have h1 := mul_le_mul_of_nonneg_left hε_le_a hL_pos.le
          have h2 : L * (a / (100 * L)) = a / 100 := by field_simp [hL_pos.ne']
          linarith only [h1, h2]
        dsimp only [t₀]
        nlinarith only [hE_margin, hR₀_mem.1, hE_ge, h8Lε, ha_pos]
      · have hstep_vec : t₀ • θ = w + (8 * L * ε) • θ := by
          have hw_eq : ‖w‖ • θ = w := by
            dsimp only [θ]; rw [chartUnitDir_def, smul_smul, mul_inv_cancel₀ hwn_pos.ne', one_smul]
          calc t₀ • θ = (‖w‖ + 8 * L * ε) • θ := by dsimp only [t₀]; congr 1; ring
            _ = ‖w‖ • θ + (8 * L * ε) • θ := add_smul _ _ _
            _ = w + (8 * L * ε) • θ := by rw [hw_eq]
        have ht_eq : t₀ • tangentialCoord θ = tangentialCoord (t₀ • θ) := by ext i; simp
        have hv_eq : t₀ * verticalCoord θ = verticalCoord (t₀ • θ) := by simp
        have hψ_d : ψ (t₀ • tangentialCoord θ) - ψ (tangentialCoord z) ≤ M * (8 * L * ε) := by
          rw [ht_eq, hstep_vec, tangentialCoord_add, hwt]
          have h1 := (le_abs_self _).trans
            (hψ_lip (tangentialCoord z + tangentialCoord ((8 * L * ε) • θ)) (tangentialCoord z))
          rw [add_sub_cancel_left] at h1
          have h2 : ‖tangentialCoord ((8 * L * ε) • θ)‖ ≤ 8 * L * ε :=
            (norm_tangentialCoord_le _).trans (by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), hθ1, mul_one])
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)
        have hv_d : -(8 * L * ε) ≤ verticalCoord ((8 * L * ε) • θ) := by
          have h1 := abs_verticalCoord_le_norm ((8 * L * ε) • θ)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hθ1, mul_one] at h1
          exact (abs_le.mp h1).1
        have h8_lt : (M + 1) * (8 * L * ε) < s / 4 := by
          have h1 : (M + 1) * (8 * L * ε) ≤ (M + 1) * (10 * L + 3 * b) * ε := by
            have h2 : 8 * L ≤ 10 * L + 3 * b := by linarith only [hL_pos, hb_pos]
            have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hM] : 0 ≤ M + 1)
            have h4 := mul_le_mul_of_nonneg_right h3 hε_pos.le
            linarith only [h4]
          exact h1.trans_lt hmargin_s
        rw [hv_eq, hstep_vec, verticalCoord_add, hwv]
        linarith only [habove, hψ_d, hv_d, h8_lt]
    have ht₀_le : t₀ ≤ chartStarRad a b h ψ R₀ θ :=
      le_chartStarRad (chartStarSet_closed_bdd (a := a) (b := b) (h := h) (R := R₀) hψ_lip θ).2
        ht₀_mem
    have hLε_pos : 0 < L * ε := mul_pos hL_pos hε_pos
    rw [D.mem_openSet_iff_norm_lt hw0]
    linarith only [(hDρ_sand hw0).1, ht₀_le, hLε_pos]
  refine ⟨D, hDmin, hDmax, hDM, ?_, ?_, ?_⟩
  · -- Property 1: Strict inclusion `p_c + closure D ⊆ boundaryCylinder 3 (r₀ / 2) M ∩ {ψ < y₃}`
    intro q hq
    have hpc_t : tangentialCoord p_c = 0 := tangentialCoord_euclideanSplitJoin 0 h
    have hpc_v : verticalCoord p_c = h := verticalCoord_euclideanSplitJoin (by norm_num) 0 h
    by_cases hq0 : q = 0
    · subst hq0
      simp only [add_zero, mem_boundaryCylinder, hpc_t, norm_zero, hpc_v, hψ0]
      refine ⟨⟨by positivity, ?_⟩, hh_pos⟩
      rw [abs_of_pos hh_pos]
      have hr₀_eq : r₀ = (16 * M + 32) * a := by
        dsimp only [a]; field_simp [show M + 2 ≠ 0 by linarith]; ring
      have hh_lt : h < r₀ := by dsimp only [h]; nlinarith only [hr₀_eq, ha_pos, hM]
      nlinarith only [hh_lt, hr₀, hM]
    · have hqn_le : ‖q‖ ≤ D.ρ q := by
        have h1 : D.gauge q ≤ 1 := by
          rw [D.closure_openSet_eq] at hq; exact hq
        rw [D.gauge_apply, div_le_one (D.ρ_pos hq0)] at h1
        exact h1
      have hLε_pos : 0 < L * ε := mul_pos hL_pos hε_pos
      have hlt_rad : ‖q‖ < chartStarRad a b h ψ R₀ (chartUnitDir q) := by
        linarith only [hqn_le, (hDρ_sand hq0).2, hLε_pos]
      obtain ⟨hltE, hstrict⟩ := chartStarRad_strict_inside ha_pos hab hM rfl hR₀_mem.1 hR₀_mem.2
        hψ0 hψ_lip (norm_chartUnitDir hq0) (norm_nonneg q) hlt_rad
      have hq_eq : ‖q‖ • chartUnitDir q = q := by
        rw [chartUnitDir_def, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hq0).ne', one_smul]
      have hqt : ‖q‖ • tangentialCoord (chartUnitDir q) = tangentialCoord q := by
        have : ‖q‖ • tangentialCoord (chartUnitDir q) = tangentialCoord (‖q‖ • chartUnitDir q) := by
          ext i; simp
        rw [this, hq_eq]
      have hqv : ‖q‖ * verticalCoord (chartUnitDir q) = verticalCoord q := by
        have : ‖q‖ * verticalCoord (chartUnitDir q) = verticalCoord (‖q‖ • chartUnitDir q) := by
          simp
        rw [this, hq_eq]
      rw [hqt, hqv] at hstrict
      refine ⟨?_, ?_⟩
      · rw [mem_boundaryCylinder, tangentialCoord_add, verticalCoord_add, hpc_t, zero_add, hpc_v]
        have hqt_le : ‖tangentialCoord q‖ ≤ a := by
          have h1 : ‖q‖ * ‖tangentialCoord (chartUnitDir q)‖ = ‖tangentialCoord q‖ := by
            rw [← hqt, norm_smul, Real.norm_of_nonneg (norm_nonneg q)]
          rw [← h1]
          have hqu0 : chartUnitDir q ≠ 0 := fun h0 ↦ by
            have := norm_chartUnitDir hq0; rw [h0, norm_zero] at this; norm_num at this
          calc ‖q‖ * ‖tangentialCoord (chartUnitDir q)‖
              ≤ (R₀ * ellipRad a b (chartUnitDir q)) * ‖tangentialCoord (chartUnitDir q)‖ :=
                mul_le_mul_of_nonneg_right hltE.le (norm_nonneg _)
            _ = R₀ * (ellipRad a b (chartUnitDir q) * ‖tangentialCoord (chartUnitDir q)‖) := by ring
            _ ≤ 1 * a := mul_le_mul hR₀_mem.2
                (ellipRad_tangential_le ha_pos hab (norm_chartUnitDir hq0))
                (mul_nonneg (ha_pos.le.trans (ellipRad_bounds ha_pos hab hqu0).1) (norm_nonneg _))
                zero_le_one
            _ = a := one_mul a
        have hqv_le : |h + verticalCoord q| ≤ h + b := by
          have hqb : ‖q‖ ≤ b := by
            have hDmax' : D.rMax = b := hDmax
            rw [← hDmax']; exact hqn_le.trans (D.hρ_hi q hq0)
          exact (abs_add_le _ _).trans (by
            linarith only [abs_of_pos hh_pos, abs_verticalCoord_le_norm q, hqb])
        refine ⟨hqt_le.trans_lt (by linarith only [ha_lt, ha_pos]), hqv_le.trans_lt ?_⟩
        have hhb : h + b < r₀ := by
          dsimp only [rMax_c, rMin_c] at hsum_lt; linarith only [hsum_lt, ha_pos]
        nlinarith only [hhb, hr₀, hM]
      · rw [tangentialCoord_add, verticalCoord_add, hpc_t, zero_add, hpc_v]
        exact hstrict
  · -- Property 2: Containment and distance comparison on `ball 0 (a / 8)`
    intro y hy habove
    have hy4 : y ∈ ball (0 : Euclid3) (a / 4) := by
      rw [mem_ball_zero_iff] at hy ⊢; linarith only [hy, ha_pos]
    refine ⟨hball4_in y hy4 habove, ?_⟩
    set Ωψ : Set Euclid3 := {z : Euclid3 | ψ (tangentialCoord z) < verticalCoord z}
    have h0_compl : (0 : Euclid3) ∈ Ωψᶜ := by
      have ht0 : tangentialCoord (0 : Euclid3) = 0 := by ext i; simp
      simp [Ωψ, ht0, hψ0]
    have hinf_le : Metric.infDist y Ωψᶜ < a / 8 :=
      (Metric.infDist_le_dist_of_mem h0_compl).trans_lt (by simpa [mem_ball_zero_iff] using hy)
    have hcompl_ne : D.openSetᶜ.Nonempty := by
      have hθ0 : (EuclideanSpace.single 0 (1 : ℝ) : Euclid3) ∈ sphere (0 : Euclid3) 1 := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp
      exact ⟨D.bdryMap ⟨EuclideanSpace.single 0 1, hθ0⟩,
        (D.isOpen_openSet.frontier_eq ▸ D.bdryMap_mem_frontier _).2⟩
    refine (Metric.le_infDist hcompl_ne).mpr fun q' hq' ↦ ?_
    set z : Euclid3 := p_c + q'
    have hdist_eq : dist (y - p_c) q' = dist y z := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; dsimp only [z]; abel
    rw [hdist_eq]
    by_cases hfar : a / 8 ≤ dist y z
    · linarith only [hinf_le, hfar, hs_pos]
    · push Not at hfar
      have hz4 : z ∈ ball (0 : Euclid3) (a / 4) := by
        rw [mem_ball_zero_iff]
        have h1 := dist_triangle z y 0
        rw [dist_zero_right, dist_zero_right, dist_comm] at h1
        rw [mem_ball_zero_iff] at hy
        linarith only [h1, hy, hfar]
      have hz_not_above : ¬ (ψ (tangentialCoord z) + s / 4 < verticalCoord z) := fun hab ↦ by
        have hm := hball4_in z hz4 hab
        have : z - p_c = q' := by dsimp only [z]; abel
        exact hq' (this ▸ hm)
      have hz_le : verticalCoord z ≤ ψ (tangentialCoord z) + s / 4 := not_lt.mp hz_not_above
      set zstar : Euclid3 := z + (-(s / 4)) • unitVert3
      have hzstar_compl : zstar ∈ Ωψᶜ := by
        simp only [mem_compl_iff, Ωψ, mem_ofPred_eq, not_lt, zstar,
          tangentialCoord_add_smul_unitVert3, verticalCoord_add_smul_unitVert3]
        linarith only [hz_le]
      have hdist_zz : dist z zstar = s / 4 := by
        rw [dist_eq_norm]
        have hsub : z - zstar = (s / 4) • unitVert3 := by dsimp only [zstar]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_unitVert3, mul_one]
      have htri : Metric.infDist y Ωψᶜ ≤ dist y z + dist z zstar :=
        (Metric.infDist_le_dist_of_mem hzstar_compl).trans (dist_triangle y z zstar)
      linarith only [htri, hdist_zz]
  · -- Property 3: Dome surface integral bounded by `C_dome * ∫_{ball p_c rMax_c} F`
    set Dome : Set Euclid3 :=
      {Q : Euclid3 | ψ (tangentialCoord (p_c + Q)) + s / 2 ≤ verticalCoord (p_c + Q)}
    have hψ_c : Continuous ψ := by
      refine Metric.continuous_iff.mpr fun x δ hδ ↦
        ⟨δ / (max M 0 + 1), by positivity, fun y hy ↦ ?_⟩
      rw [Real.dist_eq]; rw [dist_eq_norm] at hy
      calc |ψ y - ψ x| ≤ M * ‖y - x‖ := hψ_lip y x
        _ ≤ (max M 0 + 1) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [le_max_left M 0]) (norm_nonneg _)
        _ < (max M 0 + 1) * (δ / (max M 0 + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have hDome_closed : IsClosed Dome :=
      isClosed_le
        ((hψ_c.comp (by
          have : Continuous (@tangentialCoord 3) :=
            LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
              have hts : tangentialCoord x - tangentialCoord y = tangentialCoord (x - y) := by
                ext i; simp
              simpa [dist_eq_norm, hts] using norm_tangentialCoord_le (x - y))
          exact this.comp (continuous_const.add continuous_id))).add continuous_const)
        ((continuous_verticalCoord 3).comp (continuous_const.add continuous_id))
    have hdome_affine : ∀ θ : sphere (0 : Euclid3) 1,
        D.bdryMap θ ∈ Dome → D.ρ θ = R₀ * αE θ - 4 * L * ε := fun θ hθDome ↦ by
      have hθ1 : ‖(θ : Euclid3)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hθ0 := SmoothStarDomain.sphere_ne_zero θ
      have hQ_eq : D.bdryMap θ = D.ρ θ • (θ : Euclid3) := D.bdryMap_apply θ
      have hcongr : ∀ y ∈ ball (θ : Euclid3) φ.rOut,
          chartStarRad a b h ψ R₀ (chartUnitDir y) = R₀ * ellipRad a b (chartUnitDir y) := by
        intro y hy
        rw [mem_ball, dist_eq_norm, hφ_rOut] at hy
        have hyn : 3 / 4 ≤ ‖y‖ := by
          have h1 := norm_sub_norm_le (θ : Euclid3) y
          rw [norm_sub_rev] at h1
          linarith only [h1, hθ1, hy, hε_le_8]
        have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hyn; linarith
        set u : Euclid3 := chartUnitDir y
        have hu1 : ‖u‖ = 1 := norm_chartUnitDir hy0
        obtain ⟨hmu, _, hleE, hleb⟩ := chartStarRad_mem_and_bounds ha_pos hab hM rfl
          hR₀_mem.1 hR₀_mem.2 hψ0 hψ_lip hu1
        by_contra hne
        have hlt : chartStarRad a b h ψ R₀ u < R₀ * ellipRad a b u := lt_of_le_of_ne hleE hne
        have hgraph : h + chartStarRad a b h ψ R₀ u * verticalCoord u =
            ψ (chartStarRad a b h ψ R₀ u • tangentialCoord u) :=
          chartStarRad_eq_of_lt hψ_lip hlt hmu
        have hdu : ‖(θ : Euclid3) - u‖ ≤ 3 * ε := by
          have h1 := norm_chartUnitDir_sub_le (x := (θ : Euclid3)) (y := y)
            (by linarith only [hθ1]) hyn
          rw [chartUnitDir_of_norm_one hθ1, norm_sub_rev (θ : Euclid3) y] at h1
          dsimp only [u]; linarith only [h1, hy, hε_pos]
        set Q : Euclid3 := D.bdryMap θ
        set q0 : Euclid3 := chartStarRad a b h ψ R₀ u • u
        have hQ_sub : ‖Q - q0‖ ≤ (10 * L + 3 * b) * ε := by
          have h1 : |D.ρ θ - chartStarRad a b h ψ R₀ θ| ≤ 7 * L * ε := by
            have hsand := hDρ_sand hθ0
            rw [chartUnitDir_of_norm_one hθ1] at hsand
            exact abs_le.mpr ⟨by linarith only [hsand.1],
              by linarith only [hsand.2, mul_pos hL_pos hε_pos]⟩
          have h2 : |chartStarRad a b h ψ R₀ θ - chartStarRad a b h ψ R₀ u| ≤ 3 * L * ε :=
            (hg_lip₀ hθ1 hu1).trans (by nlinarith only [hL_pos, hdu])
          have h3 : |D.ρ θ - chartStarRad a b h ψ R₀ u| ≤ 10 * L * ε := by
            calc |D.ρ θ - chartStarRad a b h ψ R₀ u|
                ≤ |D.ρ θ - chartStarRad a b h ψ R₀ θ| +
                    |chartStarRad a b h ψ R₀ θ - chartStarRad a b h ψ R₀ u| :=
                  abs_sub_le _ _ _
              _ ≤ 10 * L * ε := by linarith only [h1, h2]
          have hmu0 : 0 ≤ chartStarRad a b h ψ R₀ u := (mem_chartStarSet_iff.mp hmu).1
          have hdecomp : Q - q0 =
              (D.ρ θ - chartStarRad a b h ψ R₀ u) • (θ : Euclid3) +
                chartStarRad a b h ψ R₀ u • ((θ : Euclid3) - u) := by
            calc Q - q0 = D.ρ θ • (θ : Euclid3) - chartStarRad a b h ψ R₀ u • u := by
                  rw [hQ_eq]
              _ = (D.ρ θ - chartStarRad a b h ψ R₀ u) • (θ : Euclid3) +
                    chartStarRad a b h ψ R₀ u • ((θ : Euclid3) - u) := by
                  rw [sub_smul, smul_sub]; abel
          calc ‖Q - q0‖
              ≤ ‖(D.ρ θ - chartStarRad a b h ψ R₀ u) • (θ : Euclid3)‖ +
                  ‖chartStarRad a b h ψ R₀ u • ((θ : Euclid3) - u)‖ := by
                rw [hdecomp]; exact norm_add_le _ _
            _ = |D.ρ θ - chartStarRad a b h ψ R₀ u| * 1 +
                  chartStarRad a b h ψ R₀ u * ‖(θ : Euclid3) - u‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hmu0, hθ1]
            _ ≤ 10 * L * ε + b * (3 * ε) := by
                nlinarith only [h3, hleb, hmu0, hdu, norm_nonneg ((θ : Euclid3) - u)]
            _ = (10 * L + 3 * b) * ε := by ring
        have hpc_t : tangentialCoord p_c = 0 := tangentialCoord_euclideanSplitJoin 0 h
        have hpc_v : verticalCoord p_c = h := verticalCoord_euclideanSplitJoin (by norm_num) 0 h
        have hq0_eq : verticalCoord (p_c + q0) = ψ (tangentialCoord (p_c + q0)) := by
          rw [verticalCoord_add, tangentialCoord_add, hpc_v, hpc_t, zero_add]
          have hv0 : verticalCoord q0 = chartStarRad a b h ψ R₀ u * verticalCoord u := by
            simp [q0]
          have ht0 : tangentialCoord q0 = chartStarRad a b h ψ R₀ u • tangentialCoord u := by
            ext i; simp [q0]
          rw [hv0, ht0, hgraph]
        have hgap : verticalCoord (p_c + Q) - ψ (tangentialCoord (p_c + Q)) ≤
            (M + 1) * ‖Q - q0‖ := by
          have hv_d : verticalCoord (p_c + Q) - verticalCoord (p_c + q0) ≤ ‖Q - q0‖ := by
            have hsub : verticalCoord (p_c + Q) - verticalCoord (p_c + q0) =
                verticalCoord (Q - q0) := by
              simp
            rw [hsub]; exact (le_abs_self _).trans (abs_verticalCoord_le_norm _)
          have hψ_d : ψ (tangentialCoord (p_c + q0)) - ψ (tangentialCoord (p_c + Q)) ≤
              M * ‖Q - q0‖ := by
            have h1 := (le_abs_self _).trans
              (hψ_lip (tangentialCoord (p_c + q0)) (tangentialCoord (p_c + Q)))
            have hsub : tangentialCoord (p_c + q0) - tangentialCoord (p_c + Q) =
                tangentialCoord (q0 - Q) := by ext i; simp
            rw [hsub] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              ((norm_tangentialCoord_le _).trans (by rw [norm_sub_rev])) hM)
          linarith only [hq0_eq, hv_d, hψ_d]
        have hgap_lt : verticalCoord (p_c + Q) - ψ (tangentialCoord (p_c + Q)) < s / 4 :=
          hgap.trans_lt ((mul_le_mul_of_nonneg_left hQ_sub (by linarith only [hM])).trans_lt
            (by simpa [mul_assoc] using hmargin_s))
        have hQ_in : s / 2 ≤ verticalCoord (p_c + Q) - ψ (tangentialCoord (p_c + Q)) := by
          have := hθDome; dsimp only [Dome, mem_ofPred_eq] at this; linarith only [this]
        linarith only [hgap_lt, hQ_in, hs_pos]
      rw [hDρ θ, chartUnitDir_of_norm_one hθ1,
        mollifyRadial_congr_ball φ (g₂ := fun z ↦ R₀ * ellipRad a b z) hcongr,
        mollifyRadial_const_mul]
    have hDome_int : Integrable (fun θ : sphere (0 : Euclid3) 1 ↦
        D.surfaceJacobian θ * Dome.indicator (fun Q ↦ F (p_c + Q)) (D.bdryMap θ))
        (volume : Measure Euclid3).toSphere := by
      have hmeas : Measurable (fun θ : sphere (0 : Euclid3) 1 ↦
          D.surfaceJacobian θ * Dome.indicator (fun Q ↦ F (p_c + Q)) (D.bdryMap θ)) :=
        D.continuous_surfaceJacobian.measurable.mul
          (((hF_c.comp (continuous_const.add continuous_id)).measurable.indicator
            hDome_closed.measurableSet).comp D.continuous_bdryMap.measurable)
      obtain ⟨BF, hBF⟩ := isCompact_univ.exists_bound_of_continuousOn
        (D.continuous_surfaceJacobian.mul
          (hF_c.comp (continuous_const.add D.continuous_bdryMap))).continuousOn
      refine Integrable.mono' (integrable_const (max BF 0)) hmeas.aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      by_cases hθD : D.bdryMap θ ∈ Dome
      · rw [indicator_of_mem hθD]
        exact (hBF θ (mem_univ θ)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hθD, mul_zero, norm_zero]
        exact le_max_right _ _
    have hΨR₀_int : Integrable (Ψ R₀) (volume : Measure Euclid3).toSphere :=
      (hΨ_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hset_eq : ∫ Q in Dome, F (p_c + Q) ∂D.surfaceMeasure =
        ∫ θ : sphere (0 : Euclid3) 1,
          D.surfaceJacobian θ * Dome.indicator (fun Q ↦ F (p_c + Q)) (D.bdryMap θ)
          ∂(volume : Measure Euclid3).toSphere := by
      rw [← integral_indicator hDome_closed.measurableSet, D.integral_surfaceMeasure]
    rw [hset_eq]
    calc ∫ θ : sphere (0 : Euclid3) 1,
            D.surfaceJacobian θ * Dome.indicator (fun Q ↦ F (p_c + Q)) (D.bdryMap θ)
            ∂(volume : Measure Euclid3).toSphere
        ≤ Φ R₀ := by
          refine integral_mono hDome_int hΨR₀_int fun θ ↦ ?_
          by_cases hθD : D.bdryMap θ ∈ Dome
          · rw [indicator_of_mem hθD, D.bdryMap_apply, hdome_affine θ hθD]
            have hJ : D.surfaceJacobian θ ≤ C_J := by
              have h1 := D.surfaceJacobian_le θ; rwa [hDmin, hDmax, hDM] at h1
            exact mul_le_mul_of_nonneg_right hJ (hF_nn _)
          · rw [indicator_of_notMem hθD, mul_zero]
            exact mul_nonneg hCJ_pos.le (hF_nn _)
      _ ≤ C_dome * ∫ y in ball p_c rMax_c, F y := hΦR₀_le

end

end MeasureTheory
