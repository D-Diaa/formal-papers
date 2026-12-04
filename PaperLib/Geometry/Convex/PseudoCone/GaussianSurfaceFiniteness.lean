module

public import PaperLib.Geometry.Convex.PseudoCone.GaussianSurfaceMeasure

import PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Finiteness and Infinite-Mass Sharpness of $L_p$ Gaussian Surface Area Measures

This module establishes finiteness criteria, support restrictions for $C$-determined pseudo-cones,
and an explicit infinite-mass sharpness witness for the $L_p$ Gaussian surface area measure
`Convex.lpGaussianSurfaceAreaMeasure` in a finite-dimensional real inner product space $E$:

- **Finiteness for $p \le 1$**: `Convex.isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_le_one`
  proves that $S_{p,\gamma_E}(K, \cdot)$ is a finite Borel measure on $S_E$ for every
  $C$-pseudo-cone $K$ whenever $p \le 1$ (specializing at $p = 1$ to
  `Convex.isFiniteMeasure_gaussianSurfaceAreaMeasure`), via dyadic/annular $(n - 1)$-Hausdorff
  bounds against Euclidean spheres.
- **Support and finiteness on $C$-determined pseudo-cones**: for any $C$-determined pseudo-cone $K$
  associated with a compact set $\omega \subseteq \Omega_{C^\circ}$,
  `Convex.radialGaussMapPC_mem_of_isCDetermined` shows $\alpha_K(v) \in \omega$ for every
  nonsingular $v \in \Omega_C$, yielding measure concentration on $\omega$
  (`Convex.lpGaussianSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined`,
  `Convex.lpGaussianSurfaceAreaMeasure_restrict_eq_self_of_isCDetermined`), finiteness for all
  $p \in \mathbb{R}$ (`Convex.isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_isCDetermined`), and
  integrability of continuous functions on $\omega$
  (`Convex.integrable_of_continuousOn_isCDetermined`).
- **Sharpness for $p > 1$**: `Convex.quadParaFinTwo` defines the parabolic
  $[0, \infty)^2$-pseudo-cone
  $K = \{ (x_0, x_1) \in [0, \infty)^2 \mid x_0 \le 1 \implies (1 - x_0)^2 \le x_1 \}$ in
  `EuclideanSpace ℝ (Fin 2)` and proves in
  `Convex.not_isFiniteMeasure_lpGaussianSurfaceAreaMeasure_quadParaFinTwo` that
  $S_{2,\gamma_2}(K, S^1) = \infty$.

## Main declarations

- `Convex.isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_le_one`,
  `Convex.isFiniteMeasure_gaussianSurfaceAreaMeasure`.
- `Convex.radialGaussMapPC_mem_of_isCDetermined`,
  `Convex.isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_pos_le`,
  `Convex.isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_isCDetermined`,
  `Convex.lpGaussianSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined`,
  `Convex.lpGaussianSurfaceAreaMeasure_restrict_eq_self_of_isCDetermined`,
  `Convex.aestronglyMeasurable_of_continuousOn_isCDetermined`,
  `Convex.integrable_of_continuousOn_isCDetermined`.
- `Convex.quadParaFinTwo`, `Convex.quadParaFinTwo_def`, `Convex.mem_quadParaFinTwo`,
  `Convex.isCPseudoCone_quadParaFinTwo`,
  `Convex.not_isFiniteMeasure_lpGaussianSurfaceAreaMeasure_quadParaFinTwo`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma norm_sphere_one {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    ‖(u : E)‖ = 1 :=
  norm_eq_of_mem_sphere u

private lemma nontrivial_of_isPseudoCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsPseudoCone K) : Nontrivial E :=
  let ⟨y, hy⟩ := hK.nonempty
  ⟨⟨y, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hy)⟩⟩

private lemma exists_rpow_mul_exp_bound (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-r ^ 2 / 2) ≤ M := by
  refine ⟨max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)), by positivity, fun r hr ↦ ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · calc r ^ k * Real.exp (-r ^ 2 / 2) ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hr hr1)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
      _ ≤ max 1 ((2 : ℝ) ^ k * (k.factorial : ℝ)) := le_max_left _ _
  · have hpow_le : r ^ k ≤ r ^ (2 * k) :=
      two_mul k ▸ pow_le_pow_right₀ hr1.le (Nat.le_add_left k k)
    have hexp := Real.pow_div_factorial_le_exp (r ^ 2 / 2) (by positivity) k
    have hk_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : (r ^ 2 / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (r ^ 2 / 2) := by
      rwa [div_le_iff₀ hk_pos, mul_comm] at hexp
    have hr2k : r ^ (2 * k) * Real.exp (-r ^ 2 / 2) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
      rw [show r ^ (2 * k) = (2 : ℝ) ^ k * (r ^ 2 / 2) ^ k by
        rw [← mul_pow, mul_div_cancel₀ _ two_ne_zero, ← pow_mul, mul_comm 2 k]]
      calc (2 : ℝ) ^ k * (r ^ 2 / 2) ^ k * Real.exp (-r ^ 2 / 2)
          = (2 : ℝ) ^ k * ((r ^ 2 / 2) ^ k * Real.exp (-r ^ 2 / 2)) := by ring
        _ ≤ (2 : ℝ) ^ k * (((k.factorial : ℝ) * Real.exp (r ^ 2 / 2)) *
              Real.exp (-r ^ 2 / 2)) := by gcongr
        _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := by
            rw [mul_assoc, ← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero,
              mul_one]
    exact ((mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hr2k).trans
      (le_max_right _ _)

private lemma summable_exp_neg_sq_div_two_mul_nat_add_pow (N₀ d : ℕ) :
    Summable fun k : ℕ ↦ Real.exp (-(k : ℝ) ^ 2 / 2) * ((N₀ : ℝ) + k + 1) ^ d := by
  have hnorm_lt : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable (fun k : ℕ ↦ (k : ℝ) ^ d * (Real.exp (-1)) ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one d hnorm_lt
  have hsumm : Summable fun k : ℕ ↦ ((N₀ : ℝ) + 2) ^ d * ((k : ℝ) ^ d * (Real.exp (-1)) ^ k) :=
    hgeom.mul_left (((N₀ : ℝ) + 2) ^ d)
  refine Summable.of_norm_bounded_eventually_nat hsumm ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))]
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp : Real.exp (-(k : ℝ) ^ 2 / 2) ≤ (Real.exp (-1)) ^ k := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hrad : ((N₀ : ℝ) + k + 1) ^ d ≤ ((N₀ : ℝ) + 2) ^ d * (k : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  calc Real.exp (-(k : ℝ) ^ 2 / 2) * ((N₀ : ℝ) + k + 1) ^ d
      ≤ (Real.exp (-1)) ^ k * (((N₀ : ℝ) + 2) ^ d * (k : ℝ) ^ d) :=
        mul_le_mul hexp hrad (by positivity) (by positivity)
    _ = ((N₀ : ℝ) + 2) ^ d * ((k : ℝ) ^ d * (Real.exp (-1)) ^ k) := by ring

/-! ### Finiteness and support theorems -/

section Finiteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma aemeasurable_radialGaussMapPC_finiteness {C : ProperCone ℝ E} {K : Set E}
    (hK : IsCPseudoCone C K) :
    AEMeasurable (radialGaussMapPC K)
      ((volume : Measure E).toSphere.restrict (omegaCone C)) := by
  by_cases hint : (interior (C : Set E)).Nonempty
  · obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
      exists_measurable_superset_of_null (toSphere_singularRadialDirs_eq_zero hK)
    have hrestr : (volume : Measure E).toSphere.restrict (omegaCone C \ N) =
        (volume : Measure E).toSphere.restrict (omegaCone C) :=
      Measure.restrict_congr_set (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
        hN_zero))
    rw [← hrestr]
    exact ((continuousOn_radialGaussMapPC hK hint).mono
      (Set.sdiff_subset_sdiff_right hN_sub)).aemeasurable
      ((isOpen_omegaCone C).measurableSet.diff hN_meas)
  · have hemp : omegaCone C = ∅ := by
      ext v; simp only [mem_omegaCone, Set.mem_empty_iff_false, iff_false]
      exact fun hv ↦ hint ⟨v.1, hv⟩
    rw [hemp, Measure.restrict_empty]; exact aemeasurable_zero_measure

private lemma aemeasurable_sphericalImageMap_innerFrontier_finiteness [Nontrivial E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) :
    AEMeasurable (sphericalImageMap K)
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) := by
  let e : ↥(omegaCone C) → E := (omegaCone C).domRestrict (pseudoRadialMap K)
  have he : MeasurableEmbedding e :=
    (continuousOn_pseudoRadialMap hK).measurableEmbedding (isOpen_omegaCone C).measurableSet
      ((pseudoRadialMap_injOn hK.isPseudoCone).mono (omegaCone_subset_omegaConeSet hK))
  let w : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (pseudoRadialFun K v.1 ^ (Module.finrank ℝ E - 1) /
      |⟪v.1, (radialGaussMapPC K v).1⟫|)
  let μ_dom : Measure ↥(omegaCone C) :=
    Measure.comap ((↑) : ↥(omegaCone C) → Metric.sphere (0 : E) 1)
      (((volume : Measure E).toSphere).withDensity w)
  have haem_map : AEMeasurable (radialGaussMapPC K)
      (μ_dom.map ((↑) : ↥(omegaCone C) → Metric.sphere (0 : E) 1)) := by
    rw [map_comap_subtype_coe (isOpen_omegaCone C).measurableSet _,
      restrict_withDensity (isOpen_omegaCone C).measurableSet]
    exact (aemeasurable_radialGaussMapPC_finiteness hK).mono_ac
      (withDensity_absolutelyContinuous ((volume : Measure E).toSphere.restrict (omegaCone C)) w)
  obtain ⟨g, hg_meas, hg_ae⟩ :=
    (show AEMeasurable (sphericalImageMap K ∘ e) μ_dom from
      haem_map.comp_measurable measurable_subtype_coe)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  obtain ⟨g', hg'_meas, hg'_eq⟩ := he.exists_measurable_extend hg_meas
    (fun _ ↦ ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩)
  obtain ⟨T, hT_sub, hT_meas, hT_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  have hbad_null : (Measure.map e μ_dom) ((e '' T) ∪ (Set.range e)ᶜ) = 0 := by
    rw [Measure.map_apply he.measurable ((he.measurableSet_image.mpr hT_meas).union
      he.measurableSet_range.compl)]
    have hpre : e ⁻¹' ((e '' T) ∪ (Set.range e)ᶜ) = T := by
      ext a; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
        Set.mem_range, not_exists]
      refine ⟨?_, fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩
      rintro (⟨b, hb, hba⟩ | hnot)
      · exact (he.injective hba) ▸ hb
      · exact False.elim (hnot a rfl)
    rwa [hpre]
  rw [restrict_euclideanHausdorffMeasure_innerFrontier_eq_map hK]
  refine ⟨g', hg'_meas, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) hbad_null
  by_contra hnot
  simp only [Set.mem_union, Set.mem_image, Set.mem_compl_iff, Set.mem_range, not_or, not_exists,
    not_and, not_forall, not_not] at hnot
  obtain ⟨hnotT, a, rfl⟩ := hnot
  exact hy ((by_contra fun hne ↦ hnotT a (hT_sub hne) rfl :
    sphericalImageMap K (e a) = g a).trans (congrFun hg'_eq a).symm)

/-- **Finiteness of `lpGaussianSurfaceAreaMeasure` for `p ≤ 1`**. -/
theorem isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_le_one [Nontrivial E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) {p : ℝ} (hp : p ≤ 1) :
    IsFiniteMeasure (lpGaussianSurfaceAreaMeasure C p K) := by
  refine ⟨?_⟩
  let dens : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      |⟪x, (sphericalImageMap K x).1⟫| ^ (1 - p) * Real.exp (-‖x‖ ^ 2 / 2))
  have haem_s := (aemeasurable_sphericalImageMap_innerFrontier_finiteness hK).mono_ac
    (withDensity_absolutelyContinuous
      ((μHE[Module.finrank ℝ E - 1] : Measure E).restrict (innerFrontier C K)) dens)
  have hle_if : lpGaussianSurfaceAreaMeasure C p K Set.univ ≤
      ∫⁻ x in innerFrontier C K, dens x ∂μHE[Module.finrank ℝ E - 1] := by
    rw [lpGaussianSurfaceAreaMeasure_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,
      Measure.map_apply_of_aemeasurable haem_s (isOpen_omegaDualCone C).measurableSet]
    refine (measure_mono (Set.subset_univ _)).trans_eq ?_
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨y₀, hy₀⟩ := hK.nonempty
  have hdens_le : ∀ x ∈ innerFrontier C K,
      dens x ≤ ENNReal.ofReal
        ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖y₀‖ ^ (1 - p)) *
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) := fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := (pseudoRadialMap_image_omegaCone_eq_innerFrontier hK).symm ▸ hx
    have hnor := isPseudoOuterNormal_radialGaussMapPC hK hv
    have hinner_le : |⟪pseudoRadialMap K v, (radialGaussMapPC K v).1⟫| ≤ ‖y₀‖ := by
      have hρ_pos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
        (omegaCone_subset_omegaConeSet hK hv)).1
      have hneg : ⟪pseudoRadialMap K v, (radialGaussMapPC K v).1⟫ < 0 := by
        rw [pseudoRadialMap_def, real_inner_smul_left]
        exact mul_neg_of_pos_of_neg hρ_pos (inner_radialGaussMapPC_neg hK hv)
      rw [abs_of_neg hneg, hnor.eq_pseudoSupportFun hK]
      have hcs := abs_real_inner_le_norm y₀ (radialGaussMapPC K v).1
      rw [norm_sphere_one (radialGaussMapPC K v), mul_one] at hcs
      have h2 := inner_le_pseudoSupportFun hK.subset (hnor.mem_polarCone hK) hy₀
      rw [real_inner_comm] at h2; linarith [(neg_le_abs _).trans hcs]
    dsimp [dens]; rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        |⟪pseudoRadialMap K v, (radialGaussMapPC K v).1⟫| ^ (1 - p) *
        Real.exp (-‖pseudoRadialMap K v‖ ^ 2 / 2) ≤ _
    have hrpow_le := Real.rpow_le_rpow (abs_nonneg _) hinner_le (sub_nonneg.mpr hp)
    gcongr
  have hgauss_lt :
      ∫⁻ x in innerFrontier C K, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))
        ∂μHE[Module.finrank ℝ E - 1] < ⊤ := by
    by_cases hint : (interior (C : Set E)).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty hint
      let N₀ : ℕ := Nat.ceil ‖p₀‖ + 1
      have hN₀_gt : ‖p₀‖ < N₀ := by
        have h1 : ‖p₀‖ ≤ Nat.ceil ‖p₀‖ := Nat.le_ceil ‖p₀‖
        have h2 : (Nat.ceil ‖p₀‖ : ℝ) < N₀ := by exact_mod_cast Nat.lt_succ_self (Nat.ceil ‖p₀‖)
        linarith
      have hN₀_pos : (0 : ℝ) < N₀ := lt_of_le_of_lt (norm_nonneg _) hN₀_gt
      have hcov : innerFrontier C K ⊆
          (innerFrontier C K ∩ Metric.ball 0 N₀) ∪ ⋃ k : ℕ, innerFrontier C K ∩
            (Metric.ball 0 (N₀ + k + 1 : ℝ) \ Metric.ball 0 (N₀ + k : ℝ)) := fun x hx ↦ by
        by_cases hlt : ‖x‖ < N₀
        · exact Or.inl ⟨hx, mem_ball_zero_iff.mpr hlt⟩
        · push Not at hlt
          refine Or.inr (Set.mem_iUnion.mpr ⟨Nat.floor (‖x‖ - N₀), hx, ?_, ?_⟩)
          · rw [mem_ball_zero_iff]; linarith [Nat.lt_floor_add_one (‖x‖ - N₀)]
          · rw [mem_ball_zero_iff, not_lt]; linarith [Nat.floor_le (sub_nonneg.mpr hlt)]
      set C₀ : ℝ≥0∞ := (Module.finrank ℝ E : ℝ≥0∞) * volume (Metric.ball (0 : E) 1)
      have hC₀_lt : C₀ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top
      have hball_bound : ∀ R : ℝ, (N₀ : ℝ) ≤ R →
          μHE[Module.finrank ℝ E - 1] (innerFrontier C K ∩ Metric.ball 0 R) ≤
            C₀ * ENNReal.ofReal R ^ (Module.finrank ℝ E - 1) := fun R hR ↦ by
        have hR_pos : 0 < R := hN₀_pos.trans_le hR
        let A : ConvexBody E :=
          { carrier := K ∩ Metric.closedBall (0 : E) R
            convex' := hK.convex.inter (convex_closedBall 0 R)
            isCompact' := (isCompact_closedBall 0 R).of_isClosed_subset
              (hK.isClosed.inter Metric.isClosed_closedBall) Set.inter_subset_right
            nonempty' := ⟨p₀, interior_subset hp₀,
              mem_closedBall_zero_iff.mpr (hN₀_gt.le.trans hR)⟩ }
        let B : ConvexBody E :=
          { carrier := Metric.closedBall (0 : E) R, convex' := convex_closedBall 0 R
            isCompact' := isCompact_closedBall 0 R
            nonempty' := ⟨0, mem_closedBall_self hR_pos.le⟩ }
        have hA_int : (interior (A : Set E)).Nonempty := ⟨p₀, by
          change p₀ ∈ interior (K ∩ Metric.closedBall (0 : E) R); rw [interior_inter]
          exact ⟨hp₀, ball_subset_interior_closedBall
            (mem_ball_zero_iff.mpr (hN₀_gt.trans_le hR))⟩⟩
        have hsub_fr : innerFrontier C K ∩ Metric.ball (0 : E) R ⊆ frontier (A : Set E) := by
          rintro x ⟨⟨hx_fr, _⟩, hx_ball⟩
          rw [A.isClosed.frontier_eq]
          exact ⟨⟨hK.isClosed.frontier_subset hx_fr, ball_subset_closedBall hx_ball⟩,
            fun hx_int ↦ hx_fr.2 (interior_mono (show (A : Set E) ⊆ K from Set.inter_subset_left)
              hx_int)⟩
        calc μHE[Module.finrank ℝ E - 1] (innerFrontier C K ∩ Metric.ball 0 R)
            ≤ μHE[Module.finrank ℝ E - 1] (frontier (A : Set E)) := measure_mono hsub_fr
          _ ≤ μHE[Module.finrank ℝ E - 1] (frontier (B : Set E)) :=
              euclideanHausdorffMeasure_frontier_mono Set.inter_subset_right hA_int
          _ = C₀ * ENNReal.ofReal R ^ (Module.finrank ℝ E - 1) := by
              change μHE[Module.finrank ℝ E - 1] (frontier (Metric.closedBall (0 : E) R)) = _
              rw [frontier_closedBall (0 : E) hR_pos.ne',
                TauCeti.euclideanHausdorffMeasure_sphere (0 : E) hR_pos]
      have h0_bound : ∫⁻ x in innerFrontier C K ∩ Metric.ball 0 N₀,
          ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) ∂μHE[Module.finrank ℝ E - 1] ≤
          C₀ * ENNReal.ofReal N₀ ^ (Module.finrank ℝ E - 1) := by
        calc _ ≤ ∫⁻ _ in innerFrontier C K ∩ Metric.ball 0 N₀, (1 : ℝ≥0∞)
                ∂μHE[Module.finrank ℝ E - 1] :=
              setLIntegral_mono (by fun_prop) fun x _ ↦
                ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖]))
          _ ≤ _ := by rw [setLIntegral_one]; exact hball_bound N₀ le_rfl
      have hk_bound : ∀ k : ℕ, ∫⁻ x in innerFrontier C K ∩
              (Metric.ball 0 (N₀ + k + 1 : ℝ) \ Metric.ball 0 (N₀ + k : ℝ)),
            ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) ∂μHE[Module.finrank ℝ E - 1] ≤
            C₀ * ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2) *
              ((N₀ : ℝ) + k + 1) ^ (Module.finrank ℝ E - 1)) := fun k ↦ by
        let S_k := innerFrontier C K ∩
          (Metric.ball 0 (N₀ + k + 1 : ℝ) \ Metric.ball 0 (N₀ + k : ℝ))
        have hS_le : ∫⁻ x in S_k, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))
            ∂μHE[Module.finrank ℝ E - 1] ≤
            ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2)) * μHE[Module.finrank ℝ E - 1] S_k := by
          calc _ ≤ ∫⁻ _ in S_k, ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2))
                  ∂μHE[Module.finrank ℝ E - 1] := by
                refine setLIntegral_mono (by fun_prop) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
                have hnx : (k : ℝ) ≤ ‖x‖ := by
                  have h1 : (N₀ + k : ℝ) ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx.2.2)
                  linarith
                have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - (k : ℝ))])
            _ = _ := setLIntegral_const _ _
        have hμ_le := (measure_mono
          (show S_k ⊆ innerFrontier C K ∩ Metric.ball 0 (N₀ + k + 1 : ℝ) from
            fun x hx ↦ ⟨hx.1, hx.2.1⟩)).trans
          (hball_bound (N₀ + k + 1 : ℝ) (by linarith))
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity)]
        calc _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2)) * μHE[Module.finrank ℝ E - 1] S_k :=
              hS_le
          _ ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2)) *
                (C₀ * ENNReal.ofReal ((N₀ : ℝ) + k + 1) ^ (Module.finrank ℝ E - 1)) := by gcongr
          _ = _ := by ring
      have htsum_lt :=
        (summable_exp_neg_sq_div_two_mul_nat_add_pow N₀ (Module.finrank ℝ E - 1)).tsum_ofReal_lt_top
      calc _ ≤ _ := lintegral_mono_set hcov
        _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_iUnion_le _ _) _)
        _ ≤ C₀ * ENNReal.ofReal N₀ ^ (Module.finrank ℝ E - 1) +
              ∑' k : ℕ, C₀ * ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2) *
                ((N₀ : ℝ) + k + 1) ^ (Module.finrank ℝ E - 1)) :=
            add_le_add h0_bound (tsum_le_tsum hk_bound)
        _ = C₀ * ENNReal.ofReal N₀ ^ (Module.finrank ℝ E - 1) +
              C₀ * ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(k : ℝ) ^ 2 / 2) *
                ((N₀ : ℝ) + k + 1) ^ (Module.finrank ℝ E - 1)) := by rw [ENNReal.tsum_mul_left]
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC₀_lt
            (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), ENNReal.mul_lt_top hC₀_lt htsum_lt⟩
    · have hemp : innerFrontier C K = ∅ := by
        ext x; simp only [mem_innerFrontier, Set.mem_empty_iff_false, iff_false]
        exact fun hx ↦ hint ⟨x, hx.2⟩
      rw [hemp, setLIntegral_empty]; exact ENNReal.zero_lt_top
  refine hle_if.trans_lt ?_
  calc _ ≤ ∫⁻ x in innerFrontier C K,
          ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖y₀‖ ^ (1 - p)) *
            ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2)) ∂μHE[Module.finrank ℝ E - 1] := by
        refine setLIntegral_mono_ae' ?_ (Eventually.of_forall hdens_le)
        rw [innerFrontier_def]
        exact isClosed_frontier.measurableSet.inter isOpen_interior.measurableSet
    _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖y₀‖ ^ (1 - p)) *
          ∫⁻ x in innerFrontier C K, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2 / 2))
            ∂μHE[Module.finrank ℝ E - 1] := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgauss_lt

/-- **Finiteness of `gaussianSurfaceAreaMeasure`** ($p = 1$). -/
theorem isFiniteMeasure_gaussianSurfaceAreaMeasure [Nontrivial E] {C : ProperCone ℝ E}
    {K : Set E} (hK : IsCPseudoCone C K) :
    IsFiniteMeasure (gaussianSurfaceAreaMeasure C K) :=
  isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_le_one hK le_rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a $C$-determined pseudo-cone `L` on a compact set `ω ⊆ omegaDualCone C`, the radial Gauss
map sends every nonsingular direction in `omegaCone C` into `ω`. -/
theorem radialGaussMapPC_mem_of_isCDetermined {C : ProperCone ℝ E}
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_sub : ω ⊆ omegaDualCone C)
    {L : Set E} (hL : IsCDetermined C ω L) {v : Metric.sphere (0 : E) 1}
    (hv : v ∈ omegaCone C \ singularRadialDirs L) :
    radialGaussMapPC L v ∈ ω := by
  have : Nontrivial E := nontrivial_of_isPseudoCone hL.isCPseudoCone.isPseudoCone
  set y : E := pseudoRadialMap L v
  have hy_if : y ∈ innerFrontier C L := pseudoRadialMap_mem_innerFrontier hL.isCPseudoCone hv.1
  have hω_ne : ω.Nonempty := by
    by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h0 : (0 : E) ∈ L := by
      rw [hL.eq_coneTrunc, h_empty, mem_coneTrunc]
      exact ⟨zero_mem C, fun _ hu ↦ False.elim hu⟩
    exact hL.isCPseudoCone.zero_notMem h0
  by_contra hnot
  have hstrict : ∀ u ∈ ω, ⟪y, u.1⟫ < pseudoSupportFun L u.1 := fun u hu ↦ by
    have hyL := hL.isCPseudoCone.isClosed.frontier_subset hy_if.1
    have hle : ⟪y, u.1⟫ ≤ pseudoSupportFun L u.1 := by
      rw [hL.eq_coneTrunc] at hyL; exact (mem_coneTrunc.mp hyL).2 u hu
    refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
    have heq_map : u = radialGaussMapPC L v :=
      eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hy_if.1, hv.2⟩
        ((isPseudoOuterNormal_iff_inner_eq_pseudoSupportFun hL.isCPseudoCone hy_if.1
          (subset_closure (hω_sub hu))).mpr heq)
    exact heq_map ▸ hu
  have hcont : ContinuousOn
      (fun u : Metric.sphere (0 : E) 1 ↦ pseudoSupportFun L u.1 - ⟪y, u.1⟫) ω :=
    ((continuousOn_pseudoSupportFun hL.isCPseudoCone.nonempty hL.isCPseudoCone.subset).comp
      continuous_subtype_val.continuousOn
      fun _ hu ↦ mem_omegaDualCone.mp (hω_sub hu)).sub
      (continuous_const.inner continuous_subtype_val).continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := hω_cpt.exists_isMinOn hω_ne hcont
  set δ : ℝ := pseudoSupportFun L u₀.1 - ⟪y, u₀.1⟫
  have hδ_pos : 0 < δ := sub_pos.mpr (hstrict u₀ hu₀)
  have hball_sub : Metric.ball y δ ∩ interior (C : Set E) ⊆ L := fun z ⟨hz_ball, hzC⟩ ↦ by
    rw [hL.eq_coneTrunc, mem_coneTrunc]
    refine ⟨interior_subset hzC, fun u hu ↦ ?_⟩
    have h1 : pseudoSupportFun L u₀.1 - ⟪y, u₀.1⟫ ≤ pseudoSupportFun L u.1 - ⟪y, u.1⟫ := hmin hu
    have hcs := abs_real_inner_le_norm (z - y) u.1; rw [norm_sphere_one u, mul_one] at hcs
    have h2 : ⟪z - y, u.1⟫ < δ :=
      (le_abs_self _).trans_lt (hcs.trans_lt (mem_ball_iff_norm.mp hz_ball))
    rw [show ⟪z, u.1⟫ = ⟪y, u.1⟫ + ⟪z - y, u.1⟫ by rw [← inner_add_left, add_sub_cancel]]
    linarith
  exact hy_if.1.2 (interior_maximal hball_sub (Metric.isOpen_ball.inter isOpen_interior)
    ⟨Metric.mem_ball_self hδ_pos, hy_if.2⟩)

/-- **Finiteness of `lpGaussianSurfaceAreaMeasure` under a uniform lower bound on
`absPseudoSupportFun`**. -/
theorem isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_pos_le [Nontrivial E]
    {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K) (p : ℝ)
    (hlow : ∃ m > 0, ∀ᵐ v ∂((volume : Measure E).toSphere.restrict (omegaCone C)),
      radialGaussMapPC K v ∈ omegaDualCone C →
        m ≤ absPseudoSupportFun K (radialGaussMapPC K v).1) :
    IsFiniteMeasure (lpGaussianSurfaceAreaMeasure C p K) := by
  rcases le_or_gt p 1 with hp | hp
  · exact isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_le_one hK hp
  obtain ⟨m, hm_pos, hm_ae⟩ := hlow
  obtain ⟨M_r, _, hM_r⟩ := exists_rpow_mul_exp_bound (Module.finrank ℝ E)
  refine ⟨?_⟩
  have huniv_eq : lpGaussianSurfaceAreaMeasure C p K Set.univ =
      ∫⁻ u in omegaDualCone C, 1 ∂lpGaussianSurfaceAreaMeasure C p K := by
    rw [setLIntegral_one, lpGaussianSurfaceAreaMeasure_def,
      Measure.restrict_apply (isOpen_omegaDualCone C).measurableSet, Set.inter_self,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [huniv_eq, lintegral_lpGaussianSurfaceAreaMeasure hK p measurable_const]
  have hle : ∫⁻ v in omegaCone C,
      (omegaDualCone C).indicator (1 : Metric.sphere (0 : E) 1 → ℝ≥0∞) (radialGaussMapPC K v) *
        ENNReal.ofReal
          (absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
            pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
            Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)) ∂(volume : Measure E).toSphere ≤
      ∫⁻ _ in omegaCone C, ENNReal.ofReal (m ^ (-p) * M_r) ∂(volume : Measure E).toSphere := by
    refine setLIntegral_mono_ae' (isOpen_omegaCone C).measurableSet ?_
    filter_upwards [(ae_restrict_iff' (isOpen_omegaCone C).measurableSet).mp hm_ae]
      with v hv_low hv_om
    by_cases hv_dual : radialGaussMapPC K v ∈ omegaDualCone C
    · rw [Set.indicator_of_mem hv_dual, Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrad_le := hM_r (pseudoRadialFun K v.1) (pseudoRadialFun_nonneg K v.1)
      have hsup_le : absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) ≤ m ^ (-p) := by
        rw [Real.rpow_neg (absPseudoSupportFun_radialGaussMapPC_pos hK hv_om).le,
          Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos p)
          (Real.rpow_le_rpow hm_pos.le (hv_low hv_om hv_dual) (by linarith))
      calc absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
              Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)
          = absPseudoSupportFun K (radialGaussMapPC K v).1 ^ (-p) *
              (pseudoRadialFun K v.1 ^ Module.finrank ℝ E *
                Real.exp (-pseudoRadialFun K v.1 ^ 2 / 2)) := by ring
        _ ≤ m ^ (-p) * M_r := mul_le_mul hsup_le hrad_le
            (mul_nonneg (pow_nonneg (pseudoRadialFun_nonneg _ _) _) (Real.exp_pos _).le)
            (Real.rpow_nonneg hm_pos.le _)
    · rw [Set.indicator_of_notMem hv_dual, zero_mul]
      exact bot_le
  have hfin_int : ∫⁻ _ in omegaCone C, ENNReal.ofReal (m ^ (-p) * M_r)
      ∂(volume : Measure E).toSphere < ⊤ := by
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact (mul_le_mul_right hle _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_int)

/-- **Finiteness of `lpGaussianSurfaceAreaMeasure` for `IsCDetermined` pseudo-cones** at all
exponents `p : ℝ`. -/
theorem isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_isCDetermined [Nontrivial E]
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK : IsCDetermined C ω K) (p : ℝ) :
    IsFiniteMeasure (lpGaussianSurfaceAreaMeasure C p K) := by
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_le_absPseudoSupportFun_of_isCDetermined hω_cpt hω_sub hK
  refine isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_pos_le hK.isCPseudoCone p ⟨m, hm_pos, ?_⟩
  rw [ae_restrict_iff' (isOpen_omegaCone C).measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (toSphere_singularRadialDirs_eq_zero hK.isCPseudoCone)] with v hv_ns hv_om _
  exact hm _ (radialGaussMapPC_mem_of_isCDetermined hω_cpt hω_sub hK ⟨hv_om, hv_ns⟩)

/-- For a $C$-determined pseudo-cone `K` on compact `ω ⊆ omegaDualCone C`, the $L_p$ Gaussian
surface area measure vanishes outside `ω`. -/
theorem lpGaussianSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined [Nontrivial E]
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK_det : IsCDetermined C ω K) (p : ℝ) :
    lpGaussianSurfaceAreaMeasure C p K (ωᶜ) = 0 := by
  rw [lpGaussianSurfaceAreaMeasure_apply hK_det.isCPseudoCone p hω_cpt.isClosed.measurableSet.compl,
    mul_eq_zero]
  refine Or.inr ?_
  have hnull_set : (volume : Measure E).toSphere
      {v ∈ omegaCone C | radialGaussMapPC K v ∈ ωᶜ ∩ omegaDualCone C} = 0 := by
    refine measure_mono_null (fun v ⟨hv_om, hv_mem⟩ ↦ ?_)
      (toSphere_singularRadialDirs_eq_zero hK_det.isCPseudoCone)
    by_contra hv_ns
    exact hv_mem.1 (radialGaussMapPC_mem_of_isCDetermined hω_cpt hω_sub hK_det ⟨hv_om, hv_ns⟩)
  rw [Measure.restrict_eq_zero.mpr hnull_set, lintegral_zero_measure]

/-- For a $C$-determined pseudo-cone `K` on compact `ω ⊆ omegaDualCone C`, restricting
`lpGaussianSurfaceAreaMeasure C p K` to `ω` leaves the measure unchanged. -/
theorem lpGaussianSurfaceAreaMeasure_restrict_eq_self_of_isCDetermined [Nontrivial E]
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK_det : IsCDetermined C ω K) (p : ℝ) :
    (lpGaussianSurfaceAreaMeasure C p K).restrict ω = lpGaussianSurfaceAreaMeasure C p K := by
  have hnull := lpGaussianSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined hω_cpt hω_sub hK_det p
  ext s hs; rw [Measure.restrict_apply hs]
  have hsub_u : s ⊆ (s ∩ ω) ∪ ωᶜ := fun x hx ↦
    (Classical.em (x ∈ ω)).imp (fun hxw ↦ ⟨hx, hxw⟩) id
  exact le_antisymm (measure_mono Set.inter_subset_left) ((measure_mono hsub_u).trans
    ((measure_union_le _ _).trans (by rw [hnull, add_zero])))

/-- Any function continuous on compact `ω ⊆ omegaDualCone C` is `AEStronglyMeasurable` with respect
to `lpGaussianSurfaceAreaMeasure C p K` for a $C$-determined pseudo-cone `K`. -/
theorem aestronglyMeasurable_of_continuousOn_isCDetermined [Nontrivial E]
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK_det : IsCDetermined C ω K) (p : ℝ)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g ω) :
    AEStronglyMeasurable g (lpGaussianSurfaceAreaMeasure C p K) := by
  rw [← lpGaussianSurfaceAreaMeasure_restrict_eq_self_of_isCDetermined hω_cpt hω_sub hK_det p]
  exact hg_cont.aestronglyMeasurable hω_cpt.isClosed.measurableSet

/-- Any function continuous on compact `ω ⊆ omegaDualCone C` is integrable with respect to
`lpGaussianSurfaceAreaMeasure C p K` for a $C$-determined pseudo-cone `K`. -/
theorem integrable_of_continuousOn_isCDetermined [Nontrivial E]
    {C : ProperCone ℝ E} {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω)
    (hω_sub : ω ⊆ omegaDualCone C) {K : Set E} (hK_det : IsCDetermined C ω K) (p : ℝ)
    {g : Metric.sphere (0 : E) 1 → ℝ} (hg_cont : ContinuousOn g ω) :
    Integrable g (lpGaussianSurfaceAreaMeasure C p K) := by
  have := isFiniteMeasure_lpGaussianSurfaceAreaMeasure_of_isCDetermined hω_cpt hω_sub hK_det p
  rw [← lpGaussianSurfaceAreaMeasure_restrict_eq_self_of_isCDetermined hω_cpt hω_sub hK_det p]
  by_cases hω_ne : ω.Nonempty
  · obtain ⟨u₀, _, hmax⟩ := hω_cpt.exists_isMaxOn hω_ne hg_cont.norm
    refine Integrable.of_bound (hg_cont.aestronglyMeasurable hω_cpt.isClosed.measurableSet)
      ‖g u₀‖ ?_
    filter_upwards [ae_restrict_mem hω_cpt.isClosed.measurableSet] with u hu
    exact hmax hu
  · rw [Set.not_nonempty_iff_eq_empty.mp hω_ne, Measure.restrict_empty]
    exact integrable_zero_measure

end Finiteness

/-! ### Sharpness witness for `p = 2` on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanFinTwoSharpness

private def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp]
private lemma vecFinTwo_zero (a b : ℝ) : vecFinTwo a b 0 = a := by simp [vecFinTwo]

@[simp]
private lemma vecFinTwo_one (a b : ℝ) : vecFinTwo a b 1 = b := by simp [vecFinTwo]

private lemma norm_vecFinTwo (a b : ℝ) : ‖vecFinTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vecFinTwo, Real.norm_eq_abs, sq_abs]

private lemma mem_interior_nonnegQuadrantFinTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior (nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 < x 0 ∧ 0 < x 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hbv : ∀ a b : ℝ, Real.sqrt (a ^ 2 + b ^ 2) < r →
        x - vecFinTwo a b ∈ nonnegQuadrantFinTwo := fun a b hlt ↦ interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo]; exact hlt
    have h0 := (hbv (r / 2) 0 (by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr)).1
    have h1 := (hbv 0 (r / 2) (by
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr)).2
    change 0 ≤ x 0 - r / 2 at h0; change 0 ≤ x 1 - r / 2 at h1; exact ⟨by linarith, by linarith⟩
  · refine mem_interior.mpr ⟨Metric.ball x (min (x 0) (x 1)), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hx0 hx1)⟩
    have hc : ∀ i : Fin 2, |y i - x i| < min (x 0) (x 1) := fun i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    exact ⟨by linarith [(abs_lt.mp (hc 0)).1, min_le_left (x 0) (x 1)],
      by linarith [(abs_lt.mp (hc 1)).1, min_le_right (x 0) (x 1)]⟩

/-- Sharpness witness for `p = 2`: parabolic $C$-pseudo-cone
$K = \{ (x_0, x_1) \in [0,\infty)^2 \mid x_0 \le 1 \implies (1 - x_0)^2 \le x_1 \}$. -/
@[expose] def quadParaFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (x 0 ≤ 1 → (1 - x 0) ^ 2 ≤ x 1)}

theorem quadParaFinTwo_def :
    quadParaFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (x 0 ≤ 1 → (1 - x 0) ^ 2 ≤ x 1)} := rfl

@[simp, grind =]
theorem mem_quadParaFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quadParaFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (x 0 ≤ 1 → (1 - x 0) ^ 2 ≤ x 1) := Iff.rfl

/-- `quadParaFinTwo` is a `nonnegQuadrantFinTwo`-pseudo-cone in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCPseudoCone_quadParaFinTwo :
    IsCPseudoCone nonnegQuadrantFinTwo quadParaFinTwo := by
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ quadParaFinTwo ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ (max 0 (1 - x 0)) ^ 2 ≤ x 1 := fun x ↦ by
    simp only [mem_quadParaFinTwo]
    refine and_congr_right fun _ ↦ and_congr_right fun hx1 ↦ ?_
    rcases le_or_gt (x 0) 1 with h | h
    · rw [max_eq_right (sub_nonneg.mpr h)]; exact ⟨fun f ↦ f h, fun f _ ↦ f⟩
    · rw [max_eq_left (sub_nonpos.mpr h.le), zero_pow two_ne_zero]
      exact ⟨fun _ ↦ hx1, fun _ hbad ↦ False.elim (not_lt_of_ge hbad h)⟩
  let p : EuclideanSpace ℝ (Fin 2) := vecFinTwo 1 1
  have hp : p ∈ quadParaFinTwo :=
    ⟨by simp [p], by simp [p], fun _ ↦ by simp [p]⟩
  have hclosed : IsClosed quadParaFinTwo := by
    have heq : quadParaFinTwo = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        {x | 0 ≤ x 1} ∩ {x | (max 0 (1 - x 0)) ^ 2 ≤ x 1} := by
      ext x; rw [hmem_iff]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    exact ((isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)).inter
      (isClosed_le (((continuous_const.max (continuous_const.sub
        (EuclideanSpace.proj (0 : Fin 2)).continuous)).pow 2))
        (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hconv : Convex ℝ quadParaFinTwo := fun x hx y hy a b ha hb hab ↦ by
    rw [hmem_iff] at hx hy ⊢
    refine ⟨by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    have hmax_conv : max 0 (1 - (a • x + b • y) 0) ≤ a * max 0 (1 - x 0) + b * max 0 (1 - y 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show 1 - (a * x 0 + b * y 0) = a * (1 - x 0) + b * (1 - y 0) by
        calc (1 : ℝ) - (a * x 0 + b * y 0) = (a + b) - (a * x 0 + b * y 0) := by rw [hab]
          _ = _ := by ring]
      exact max_le (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
    have hsq_conv : (a * max 0 (1 - x 0) + b * max 0 (1 - y 0)) ^ 2 ≤
        a * (max 0 (1 - x 0)) ^ 2 + b * (max 0 (1 - y 0)) ^ 2 := by
      have hdiff : a * (max 0 (1 - x 0)) ^ 2 + b * (max 0 (1 - y 0)) ^ 2 -
          (a * max 0 (1 - x 0) + b * max 0 (1 - y 0)) ^ 2 =
          a * b * (max 0 (1 - x 0) - max 0 (1 - y 0)) ^ 2 := by
        calc _ = a * (1 - a) * (max 0 (1 - x 0)) ^ 2 + b * (1 - b) * (max 0 (1 - y 0)) ^ 2 -
                2 * a * b * max 0 (1 - x 0) * max 0 (1 - y 0) := by ring
          _ = a * b * (max 0 (1 - x 0)) ^ 2 + b * a * (max 0 (1 - y 0)) ^ 2 -
                2 * a * b * max 0 (1 - x 0) * max 0 (1 - y 0) := by
              rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
          _ = _ := by ring
      have hnn : 0 ≤ a * b * (max 0 (1 - x 0) - max 0 (1 - y 0)) ^ 2 := by positivity
      linarith
    exact ((pow_le_pow_left₀ (le_max_left _ _) hmax_conv 2).trans hsq_conv).trans (by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb))
  have hsmul : ∀ y ∈ quadParaFinTwo, ∀ r : ℝ, 1 ≤ r → r • y ∈ quadParaFinTwo := fun y hy r hr ↦ by
    rw [hmem_iff] at hy ⊢
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    refine ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg hr0 hy.1,
      by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg hr0 hy.2.1, ?_⟩
    have hle_m : max 0 (1 - (r • y) 0) ≤ max 0 (1 - y 0) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact max_le (le_max_left _ _) ((sub_le_sub_left (by nlinarith [hy.1]) 1).trans
        (le_max_right _ _))
    exact (pow_le_pow_left₀ (le_max_left _ _) hle_m 2).trans
      (hy.2.2.trans (by simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith [hy.2.1]))
  refine ⟨⟨⟨p, hp⟩, hclosed, hconv, fun h0 ↦ by have := h0.2.2 (by norm_num); norm_num at this,
    hsmul⟩, ?_⟩
  ext v; simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone, mem_nonnegQuadrantFinTwo]
  refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun hv x hx t ht ↦ ?_⟩
  · by_contra hneg; push Not at hneg
    have h0 := (hv p hp (-2 / v 0) (div_nonneg_of_nonpos (by norm_num) hneg.le)).1
    simp only [p, vecFinTwo_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
    rw [div_mul_cancel₀ _ hneg.ne] at h0; linarith
  · by_contra hneg; push Not at hneg
    have h1 := (hv p hp (-2 / v 1) (div_nonneg_of_nonpos (by norm_num) hneg.le)).2.1
    simp only [p, vecFinTwo_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    rw [div_mul_cancel₀ _ hneg.ne] at h1; linarith
  · rw [hmem_iff] at hx ⊢
    refine ⟨by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg hx.1 (mul_nonneg ht hv.1),
      by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg hx.2.1 (mul_nonneg ht hv.2), ?_⟩
    have hle_m : max 0 (1 - (x + t • v) 0) ≤ max 0 (1 - x 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact max_le (le_max_left _ _) ((sub_le_sub_left (by nlinarith [hv.1]) 1).trans
        (le_max_right _ _))
    exact (pow_le_pow_left₀ (le_max_left _ _) hle_m 2).trans
      (hx.2.2.trans (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hv.2]))

/-- **Sharpness witness for `p = 2`**: on `quadParaFinTwo`, `lpGaussianSurfaceAreaMeasure
nonnegQuadrantFinTwo 2 quadParaFinTwo` has infinite total mass. -/
theorem not_isFiniteMeasure_lpGaussianSurfaceAreaMeasure_quadParaFinTwo :
    ¬ IsFiniteMeasure
      (lpGaussianSurfaceAreaMeasure nonnegQuadrantFinTwo 2 quadParaFinTwo) := by
  intro hfin
  have hK := isCPseudoCone_quadParaFinTwo
  have huniv_lt := hfin.measure_univ_lt_top
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vecFinTwo (1 - t) (t ^ 2)
  have hγ_if : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      γ t ∈ innerFrontier nonnegQuadrantFinTwo quadParaFinTwo := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · rw [hK.isClosed.frontier_eq, Set.mem_sdiff]
      refine ⟨⟨by simp only [γ, vecFinTwo_zero]; linarith [ht.2],
        by simp only [γ, vecFinTwo_one]; positivity,
        fun _ ↦ by simp only [γ, vecFinTwo_zero, vecFinTwo_one, sub_sub_cancel, le_refl]⟩,
        fun hint ↦ ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (γ t) hint
      have hbad : γ t - vecFinTwo 0 (r / 2) ∈ quadParaFinTwo := interior_subset <| hball <| by
        rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_vecFinTwo, zero_pow two_ne_zero,
          zero_add, Real.sqrt_sq (half_pos hr).le]; exact half_lt_self hr
      have hbad2 := hbad.2.2 (by
        simp only [γ, PiLp.sub_apply, vecFinTwo_zero, sub_zero]; linarith [ht.1])
      simp only [γ, PiLp.sub_apply, vecFinTwo_zero, vecFinTwo_one, sub_zero, sub_sub_cancel]
        at hbad2
      linarith
    · rw [mem_interior_nonnegQuadrantFinTwo_iff]
      exact ⟨by simp only [γ, vecFinTwo_zero]; linarith [ht.2],
        by simp only [γ, vecFinTwo_one]; exact sq_pos_of_pos ht.1⟩
  have hγ_norm_pos : ∀ t : ℝ, 0 < ‖vecFinTwo (-2 * t) (-1)‖ := fun t ↦ by
    rw [norm_vecFinTwo]; exact Real.sqrt_pos.mpr (by positivity)
  let u_of : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun t ↦
    ⟨‖vecFinTwo (-2 * t) (-1)‖⁻¹ • vecFinTwo (-2 * t) (-1), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hγ_norm_pos t).ne']⟩
  have hγ_outer : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      IsPseudoOuterNormal quadParaFinTwo (γ t) (u_of t).1 := fun t ht ↦ by
    rw [isPseudoOuterNormal_iff]
    refine ⟨(hγ_if t ht).1, norm_sphere_one _, fun z hz ↦ ?_⟩
    rw [real_inner_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) ?_
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [γ, PiLp.sub_apply, vecFinTwo_zero, vecFinTwo_one, RCLike.inner_apply, conj_trivial]
    rcases le_or_gt (z 0) 1 with hz0 | hz0
    · have hz1 := hz.2.2 hz0; nlinarith [sq_nonneg (1 - z 0 - t)]
    · nlinarith [hz.2.1, ht.1]
  have hγ_uniq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, sphericalImageMap quadParaFinTwo (γ t) = u_of t :=
    fun t ht ↦ by
    have huniq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        IsPseudoOuterNormal quadParaFinTwo (γ t) u.1 → u = u_of t := fun u hu ↦ by
      rw [isPseudoOuterNormal_iff] at hu
      have hu_slope : -u.1 0 + 2 * t * u.1 1 = 0 := by
        obtain ⟨δ, hδ, hIoo⟩ := show ∃ δ > 0, ∀ s, |s| < δ → t + s ∈ Set.Ioo (0 : ℝ) 1 from
          ⟨min t (1 - t), lt_min ht.1 (sub_pos.mpr ht.2), fun s hs ↦
            ⟨by linarith [abs_lt.mp (hs.trans_le (min_le_left _ _))],
             by linarith [abs_lt.mp (hs.trans_le (min_le_right _ _))]⟩⟩
        have hquad : ∀ s, |s| < δ → s * (-u.1 0 + 2 * t * u.1 1) + s ^ 2 * u.1 1 ≤ 0 :=
          fun s hs ↦ by
          have hle := hu.2.2 (γ (t + s))
            (hK.isClosed.frontier_subset (hγ_if (t + s) (hIoo s hs)).1)
          rw [PiLp.inner_apply, Fin.sum_univ_two] at hle
          simp only [γ, PiLp.sub_apply, vecFinTwo_zero, vecFinTwo_one, RCLike.inner_apply,
            conj_trivial] at hle
          linarith
        have hpos : -u.1 0 + 2 * t * u.1 1 ≤ 0 := by
          by_contra hgt; push Not at hgt
          set s := min (δ / 2) ((-u.1 0 + 2 * t * u.1 1) / (2 * (|u.1 1| + 1)))
          have hs_pos : 0 < s := lt_min (half_pos hδ) (div_pos hgt (by positivity))
          have hs_lt : |s| < δ := by
            rw [abs_of_pos hs_pos]
            linarith [min_le_left (δ / 2) ((-u.1 0 + 2 * t * u.1 1) / (2 * (|u.1 1| + 1)))]
          have h1 := hquad s hs_lt
          have hs_le : s * (|u.1 1| + 1) ≤ (-u.1 0 + 2 * t * u.1 1) / 2 := by
            have := min_le_right (δ / 2) ((-u.1 0 + 2 * t * u.1 1) / (2 * (|u.1 1| + 1)))
            rw [le_div_iff₀ (by positivity)] at this; linarith
          nlinarith [le_abs_self (u.1 1), neg_le_abs (u.1 1)]
        have hneg : 0 ≤ -u.1 0 + 2 * t * u.1 1 := by
          by_contra hlt; push Not at hlt
          set s := min (δ / 2) ((u.1 0 - 2 * t * u.1 1) / (2 * (|u.1 1| + 1)))
          have hs_pos : 0 < s := lt_min (half_pos hδ) (div_pos (by linarith) (by positivity))
          have hs_lt : |-s| < δ := by
            rw [abs_neg, abs_of_pos hs_pos]
            linarith [min_le_left (δ / 2) ((u.1 0 - 2 * t * u.1 1) / (2 * (|u.1 1| + 1)))]
          have h1 := hquad (-s) hs_lt
          have hs_le : s * (|u.1 1| + 1) ≤ (u.1 0 - 2 * t * u.1 1) / 2 := by
            have := min_le_right (δ / 2) ((u.1 0 - 2 * t * u.1 1) / (2 * (|u.1 1| + 1)))
            rw [le_div_iff₀ (by positivity)] at this; linarith
          nlinarith [le_abs_self (u.1 1), neg_le_abs (u.1 1)]
        linarith
      have hu1_nonpos : u.1 1 ≤ 0 := by
        have h01 : vecFinTwo 0 1 ∈ nonnegQuadrantFinTwo := by
          rw [mem_nonnegQuadrantFinTwo, vecFinTwo_zero, vecFinTwo_one]
          exact ⟨le_rfl, zero_le_one⟩
        have hle := hu.2.2 (γ t + vecFinTwo 0 1) (hK.add_mem_of_mem_cone
          (hK.isClosed.frontier_subset (hγ_if t ht).1) h01)
        rw [add_sub_cancel_left, PiLp.inner_apply, Fin.sum_univ_two] at hle
        simp only [vecFinTwo_zero, vecFinTwo_one, RCLike.inner_apply, conj_trivial] at hle
        linarith
      have hu_norm : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
        have h1 : ‖u.1‖ ^ 2 = 1 := by rw [norm_sphere_one u, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1
      have hu0_eq : u.1 0 = 2 * t * u.1 1 := by linarith
      have hsq1 : (4 * t ^ 2 + 1) * (u.1 1) ^ 2 = 1 := by rw [hu0_eq] at hu_norm; linarith
      have hu1_eq : u.1 1 = -(Real.sqrt (4 * t ^ 2 + 1))⁻¹ := by
        have hsq' : (u.1 1) ^ 2 = ((Real.sqrt (4 * t ^ 2 + 1))⁻¹) ^ 2 := by
          rw [inv_pow, Real.sq_sqrt (by positivity)]
          field_simp [(by positivity : (0 : ℝ) < 4 * t ^ 2 + 1).ne']
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
        · exfalso; have hlt : (Real.sqrt (4 * t ^ 2 + 1))⁻¹ > 0 :=
            inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
          linarith
        · exact hneg
      ext i; fin_cases i
      · change u.1 0 = ‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (-2 * t)
        rw [hu0_eq, hu1_eq, norm_vecFinTwo,
          show (-2 * t) ^ 2 + (-1 : ℝ) ^ 2 = 4 * t ^ 2 + 1 by ring]
        ring
      · change u.1 1 = ‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (-1)
        rw [hu1_eq, norm_vecFinTwo, show (-2 * t) ^ 2 + (-1 : ℝ) ^ 2 = 4 * t ^ 2 + 1 by ring]
        ring
    exact (eq_sphericalImageMap_of_isPseudoOuterNormal
      ⟨(hγ_if t ht).1, fun hsing ↦ hsing.2 ⟨u_of t, hγ_outer t ht, huniq⟩⟩ (hγ_outer t ht)).symm
  let I_k : ℕ → Set ℝ := fun k ↦ Set.Ico (((k : ℝ) + 2)⁻¹) (((k : ℝ) + 1)⁻¹)
  let S_k : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ γ '' I_k (k + 1)
  have hS_sub_if : ∀ k : ℕ, S_k k ⊆ innerFrontier nonnegQuadrantFinTwo quadParaFinTwo := by
    rintro k _ ⟨t, ht, rfl⟩; refine hγ_if t ⟨lt_of_lt_of_le (by positivity) ht.1,
      ht.2.trans_le (inv_le_one_of_one_le₀ (by norm_cast; omega))⟩
  have hS_dual : ∀ k : ℕ, ∀ x ∈ S_k k,
      sphericalImageMap quadParaFinTwo x ∈ omegaDualCone nonnegQuadrantFinTwo := by
    rintro k _ ⟨t, ht, rfl⟩
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by positivity) ht.1,
      ht.2.trans_le (inv_le_one_of_one_le₀ (by norm_cast; omega))⟩
    rw [hγ_uniq t ht_ioo, mem_omegaDualCone, interior_polarCone_iff]
    intro y hy hy0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [u_of, PiLp.smul_apply, smul_eq_mul, vecFinTwo_zero, vecFinTwo_one,
      RCLike.inner_apply, conj_trivial]
    have hnorm_pos := hγ_norm_pos t
    change 0 ≤ y.ofLp 0 ∧ 0 ≤ y.ofLp 1 at hy
    have hy_pos : 0 < 2 * t * y.ofLp 0 + y.ofLp 1 := by
      rcases eq_or_lt_of_le hy.1 with h0 | h0
      · rcases eq_or_lt_of_le hy.2 with h1 | h1
        · exfalso; apply hy0; ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
        · rw [← h0]; linarith
      · have : 0 < 2 * t * y.ofLp 0 := mul_pos (mul_pos two_pos ht_ioo.1) h0
        linarith [hy.2]
    nlinarith [inv_pos.mpr hnorm_pos]
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
    (1 / 2) * Real.exp (-1)
  have hc₀_pos : 0 < c₀ := by positivity
  let dens : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
      |⟪x, (sphericalImageMap quadParaFinTwo x).1⟫| ^ (1 - (2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / 2))
  have hdens_ge : ∀ k : ℕ, ∀ x ∈ S_k k, ENNReal.ofReal (c₀ * ((k : ℝ) + 2)) ≤ dens x := by
    rintro k _ ⟨t, ht, rfl⟩
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by positivity) ht.1,
      ht.2.trans_le (inv_le_one_of_one_le₀ (by norm_cast; omega))⟩
    have hnorm_ge : 1 ≤ ‖vecFinTwo (-2 * t) (-1)‖ := by
      rw [norm_vecFinTwo]
      exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg t])
    have hinner_le : |⟪γ t, (sphericalImageMap quadParaFinTwo (γ t)).1⟫| ≤
        2 / ((k : ℝ) + 2) := by
      rw [hγ_uniq t ht_ioo, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [γ, u_of, PiLp.smul_apply, smul_eq_mul, vecFinTwo_zero, vecFinTwo_one,
        RCLike.inner_apply, conj_trivial]
      have heq : (‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (-2 * t)) * (1 - t) +
          (‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (-1)) * t ^ 2 =
          -(‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (t * (2 - t))) := by ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonneg ht_ioo.1.le (by linarith [ht_ioo.2])))]
      have hinv1 : ‖vecFinTwo (-2 * t) (-1)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_ge
      have ht_le : t ≤ ((k : ℝ) + 2)⁻¹ := by
        have h := ht.2.le; simp only [Nat.cast_add, Nat.cast_one] at h
        rwa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at h
      calc ‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (t * (2 - t)) ≤ 1 * (t * 2) :=
            mul_le_mul hinv1 (mul_le_mul_of_nonneg_left (by linarith [ht_ioo.1]) ht_ioo.1.le)
              (mul_nonneg ht_ioo.1.le (by linarith [ht_ioo.2])) zero_le_one
        _ = 2 * t := by ring
        _ ≤ 2 * ((k : ℝ) + 2)⁻¹ := by gcongr
        _ = 2 / ((k : ℝ) + 2) := by ring
    have hinner_pos : 0 < |⟪γ t, (sphericalImageMap quadParaFinTwo (γ t)).1⟫| := by
      rw [hγ_uniq t ht_ioo, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [γ, u_of, PiLp.smul_apply, smul_eq_mul, vecFinTwo_zero, vecFinTwo_one,
        RCLike.inner_apply, conj_trivial]
      rw [show (‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (-2 * t)) * (1 - t) +
          (‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (-1)) * t ^ 2 =
          -(‖vecFinTwo (-2 * t) (-1)‖⁻¹ * (t * (2 - t))) by ring, abs_neg]
      exact abs_pos.mpr (mul_pos (inv_pos.mpr (hγ_norm_pos t))
        (mul_pos ht_ioo.1 (by linarith [ht_ioo.2]))).ne'
    have hpow_ge : (1 / 2 : ℝ) * ((k : ℝ) + 2) ≤
        |⟪γ t, (sphericalImageMap quadParaFinTwo (γ t)).1⟫| ^ (1 - (2 : ℝ)) := by
      rw [show (1 - (2 : ℝ)) = -1 by ring, Real.rpow_neg_one]
      calc (1 / 2 : ℝ) * ((k : ℝ) + 2) = (2 / ((k : ℝ) + 2))⁻¹ := by
            field_simp [(by positivity : (0 : ℝ) < k + 2).ne']
        _ ≤ |⟪γ t, (sphericalImageMap quadParaFinTwo (γ t)).1⟫|⁻¹ :=
            inv_anti₀ hinner_pos hinner_le
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-‖γ t‖ ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_sq : ‖γ t‖ ^ 2 = (1 - t) ^ 2 + t ^ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [γ, vecFinTwo_zero, vecFinTwo_one, Real.norm_eq_abs, sq_abs]; ring
      have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht_ioo.1, ht_ioo.2]
      have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht_ioo.1.le ht_ioo.2.le
      rw [hn_sq]; linarith
    dsimp [dens, c₀]; refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
        (1 / 2) * Real.exp (-1) * ((k : ℝ) + 2) =
        (2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
          ((1 / 2) * ((k : ℝ) + 2)) * Real.exp (-1) := by ring
    rw [h1]; gcongr
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - x 0
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    calc |(1 - x 0) - (1 - y 0)| = |y 0 - x 0| := by
          rw [show (1 - x 0) - (1 - y 0) = y 0 - x 0 by ring]
      _ = ‖(y - x) 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y - x‖ := PiLp.norm_apply_le _ _
      _ = ‖x - y‖ := norm_sub_rev y x
  have hproj_img : ∀ k : ℕ, proj '' S_k k = I_k (k + 1) := fun k ↦ by
    ext t; simp only [Set.mem_image, S_k, proj]
    refine ⟨?_, fun ht ↦ ⟨γ t, ⟨t, ht, rfl⟩, by simp only [γ, vecFinTwo_zero, sub_sub_cancel]⟩⟩
    rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    simpa only [γ, vecFinTwo_zero, sub_sub_cancel] using hs
  have hmeas_S : ∀ k : ℕ, MeasurableSet (S_k k) := fun k ↦ by
    have hI_eq : I_k (k + 1) = ⋃ n : ℕ, Set.Icc (((k + 1 : ℕ) : ℝ) + 2)⁻¹
        (max (((k + 1 : ℕ) : ℝ) + 2)⁻¹ ((((k + 1 : ℕ) : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹)) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ico, I_k, Nat.cast_add, Nat.cast_one]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans_lt (max_lt
        (by rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith)
        (sub_lt_self _ (by positivity)))⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h2)
      refine ⟨n, h1, le_max_of_le_right ?_⟩
      have h1' : (1 : ℝ) / ((n : ℝ) + 1) < ((k : ℝ) + 1 + 1)⁻¹ - t := by
        simpa only [Nat.cast_add, Nat.cast_one] using hn
      linarith [(one_div ((n : ℝ) + 1)).symm]
    rw [show S_k k = ⋃ n : ℕ, γ '' Set.Icc (((k + 1 : ℕ) : ℝ) + 2)⁻¹
        (max (((k + 1 : ℕ) : ℝ) + 2)⁻¹ ((((k + 1 : ℕ) : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹)) by
      dsimp [S_k]; rw [hI_eq, Set.image_iUnion]]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hγ_cont : Continuous γ := by
      change Continuous (fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - t, t ^ 2])
      fun_prop
    exact (isCompact_Icc.image hγ_cont).isClosed.measurableSet
  have hS_disj : Pairwise (Disjoint on S_k) := fun k₁ k₂ hne ↦ by
    dsimp [Function.onFun]; rw [Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
    have hI_disj_lt : ∀ m₁ m₂ : ℕ, m₁ < m₂ → Disjoint (I_k (m₁ + 1)) (I_k (m₂ + 1)) :=
      fun m₁ m₂ hlt ↦ by
      rw [Set.disjoint_iff]; rintro t ⟨ht₁, ht₂⟩
      have hle : (((m₂ : ℝ) + 1 + 1)⁻¹ : ℝ) ≤ ((m₁ : ℝ) + 1 + 2)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast (by omega : m₁ + 1 + 2 ≤ m₂ + 1 + 1)
      have ht₁' : (((m₁ : ℝ) + 1 + 2)⁻¹ : ℝ) ≤ t := by
        simpa only [I_k, Set.mem_Ico, Nat.cast_add, Nat.cast_one] using ht₁.1
      have ht₂' : t < (((m₂ : ℝ) + 1 + 1)⁻¹ : ℝ) := by
        simpa only [I_k, Set.mem_Ico, Nat.cast_add, Nat.cast_one] using ht₂.2
      linarith [hle]
    have hI_disj : Disjoint (I_k (k₁ + 1)) (I_k (k₂ + 1)) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hI_disj_lt k₁ k₂ hlt
      · exact (hI_disj_lt k₂ k₁ hgt).symm
    exact hI_disj.ne_of_mem (hproj_img k₁ ▸ Set.mem_image_of_mem proj hx₁)
      (hproj_img k₂ ▸ Set.mem_image_of_mem proj hx₂) rfl
  have hμ_ge : ∀ k : ℕ, ENNReal.ofReal (((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹) ≤
      μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] (S_k k) := fun k ↦ by
    have hle := (hproj_lip.lipschitzOnWith (s := S_k k)).euclideanHausdorffMeasure_image_le 1
    have hmu1 : (μHE[1] : Measure ℝ) = volume := by
      simpa only [Module.finrank_self] using
        (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
    rw [ENNReal.coe_one, pow_one, one_mul, hproj_img k, hmu1, Real.volume_Ico] at hle
    have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
      rw [finrank_euclideanSpace_fin]
    rw [hfin2]
    convert hle using 2
    push_cast; ring
  have hsum_le : ∑' k : ℕ, ENNReal.ofReal (c₀ / (2 * ((k : ℝ) + 4))) ≤
      lpGaussianSurfaceAreaMeasure nonnegQuadrantFinTwo 2 quadParaFinTwo Set.univ := by
    have hterm_le : ∀ k : ℕ, ENNReal.ofReal (c₀ / (2 * ((k : ℝ) + 4))) ≤
        ∫⁻ x in S_k k, dens x ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] := fun k ↦ by
      have hdiff_nn : 0 ≤ ((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹ :=
        sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
      have heq : c₀ / (2 * ((k : ℝ) + 4)) ≤
          c₀ * ((k : ℝ) + 2) * (((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹) := by
        have h1 : (k : ℝ) + 2 ≠ 0 := by positivity
        have h2 : (k : ℝ) + 3 ≠ 0 := by positivity
        have h3 : (k : ℝ) + 4 ≠ 0 := by positivity
        have hident : c₀ * ((k : ℝ) + 2) * (((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹) -
            c₀ / (2 * ((k : ℝ) + 4)) =
            c₀ * ((k : ℝ) + 5) / (2 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
          field_simp [h1, h2, h3]; ring
        have hpos_rhs : 0 ≤ c₀ * ((k : ℝ) + 5) / (2 * ((k : ℝ) + 3) * ((k : ℝ) + 4)) := by
          positivity
        linarith
      calc ENNReal.ofReal (c₀ / (2 * ((k : ℝ) + 4)))
          ≤ ENNReal.ofReal (c₀ * ((k : ℝ) + 2) * (((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹)) :=
            ENNReal.ofReal_le_ofReal heq
        _ = ENNReal.ofReal (c₀ * ((k : ℝ) + 2)) *
              ENNReal.ofReal (((k : ℝ) + 2)⁻¹ - ((k : ℝ) + 3)⁻¹) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (c₀ * ((k : ℝ) + 2)) *
              μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] (S_k k) := by
            gcongr; exact hμ_ge k
        _ = ∫⁻ _ in S_k k, ENNReal.ofReal (c₀ * ((k : ℝ) + 2))
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in S_k k, dens x ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :=
            setLIntegral_mono_ae' (hmeas_S k) (Eventually.of_forall (hdens_ge k))
    have hsum_union : ∑' k : ℕ, ∫⁻ x in S_k k, dens x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] =
        ∫⁻ x in ⋃ k : ℕ, S_k k, dens x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :=
      (lintegral_iUnion hmeas_S hS_disj _).symm
    have hU_sub : (⋃ k : ℕ, S_k k) ⊆
        innerFrontier nonnegQuadrantFinTwo quadParaFinTwo ∩
          (sphericalImageMap quadParaFinTwo) ⁻¹' omegaDualCone nonnegQuadrantFinTwo :=
      Set.iUnion_subset fun k x hx ↦ ⟨hS_sub_if k hx, hS_dual k x hx⟩
    have hU_meas : MeasurableSet (⋃ k : ℕ, S_k k) := MeasurableSet.iUnion hmeas_S
    have haem_s := (aemeasurable_sphericalImageMap_innerFrontier_finiteness hK).mono_ac
      (withDensity_absolutelyContinuous
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 2))).restrict
          (innerFrontier nonnegQuadrantFinTwo quadParaFinTwo)) dens)
    have huniv_eq : ∫⁻ x in ⋃ k : ℕ, S_k k, dens x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] ≤
        lpGaussianSurfaceAreaMeasure nonnegQuadrantFinTwo 2 quadParaFinTwo Set.univ := by
      rw [lpGaussianSurfaceAreaMeasure_def, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,
        Measure.map_apply_of_aemeasurable haem_s
          (isOpen_omegaDualCone nonnegQuadrantFinTwo).measurableSet]
      calc ∫⁻ x in ⋃ k : ℕ, S_k k, dens x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]
          = ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 2))).restrict
              (innerFrontier nonnegQuadrantFinTwo quadParaFinTwo) |>.withDensity dens)
              (⋃ k : ℕ, S_k k) := by
            rw [withDensity_apply _ hU_meas, Measure.restrict_restrict hU_meas,
              Set.inter_eq_left.mpr (Set.iUnion_subset fun k _ hx ↦ hS_sub_if k hx)]
        _ ≤ ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :
              Measure (EuclideanSpace ℝ (Fin 2))).restrict
              (innerFrontier nonnegQuadrantFinTwo quadParaFinTwo) |>.withDensity dens)
              (sphericalImageMap quadParaFinTwo ⁻¹' omegaDualCone nonnegQuadrantFinTwo) :=
            measure_mono (hU_sub.trans Set.inter_subset_right)
    exact (tsum_le_tsum hterm_le).trans (hsum_union ▸ huniv_eq)
  have htsum_ne_top : ∑' k : ℕ, ENNReal.ofReal (c₀ / (2 * ((k : ℝ) + 4))) ≠ ⊤ :=
    ne_of_lt (hsum_le.trans_lt huniv_lt)
  have hsumm : Summable (fun k : ℕ ↦ c₀ / (2 * ((k : ℝ) + 4))) := by
    have h1 := ENNReal.summable_toReal htsum_ne_top
    refine h1.congr fun k ↦ ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hinv_summ : Summable (fun k : ℕ ↦ ((k : ℝ) + 4)⁻¹) := by
    refine (hsumm.mul_left (2 / c₀)).congr fun k ↦ ?_
    field_simp [hc₀_pos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 4).ne']
  have hnat_summ : Summable (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ)⁻¹) :=
    hinv_summ.congr fun k ↦ by push_cast; rfl
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 4).mp hnat_summ)

end EuclideanFinTwoSharpness

end Convex
