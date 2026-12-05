module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Local Energy Inequality and Quartic Gagliardo–Nirenberg Velocity Bounds

For a global suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (-1, 0)$, this module
establishes:
1. Radius-scaling monotonicity for the origin-centered functionals $A, C, D, E$ and $L^3(Q_\rho)$
   integrability of $u$.
2. The Caffarelli–Kohn–Nirenberg local energy estimate
   $A(u; \rho/2) + E(u; \rho/2) \le c_1 (C(u; \rho)^{2/3} + C(u; \rho) +
   C(u; \rho)^{1/3} D(\pi; \rho)^{2/3})$ for $0 < \rho \le 1$, proved with a dilated product
   bump cutoff $\varphi_\rho(x, t) = \psi_x(\rho^{-1} x) \psi_t(\rho^{-2} t)$.
3. The explicit measurable slice upper bound `gagliardoSliceBound` for $\int_{B_\rho} \|u\|^4$
   under `HasLocalL4GagliardoBoundOn (-1) 0 B u`, yielding the scale-invariant $L^3$ velocity
   bound $C(u; \rho) \le c_2 B^{3/2} (A(u; 2\rho) + E(u; 2\rho))^{3/4}$ for $0 < \rho \le 1/2$.

## Main declarations
* `scaledL3VelC_nonneg`, `scaledPressureD_nonneg`, `scaledDirichletE_nonneg`
* `hasSliceL2BoundOn_origin_of_suitable`, `integrableOn_unitParabolicCyl_norm_pow_three_of_suitable`
* `scaledEnergyA_mono_scale`, `scaledL3VelC_mono_scale`, `scaledPressureD_mono_scale`,
  `scaledDirichletE_mono_scale`
* `localEnergyConst`, `localEnergyConst_pos`, `scaledEnergyA_add_scaledDirichletE_half_le`
* `gagliardoSliceBound`, `gagliardoSliceBound_nonneg`, `integrableOn_gagliardoSliceBound`,
  `setIntegral_gagliardoSliceBound_le`, `ae_setIntegral_ball_norm_pow_four_le_gagliardoSliceBound`
* `l4GagliardoVelConst`, `l4GagliardoVelConst_pos`, `scaledL3VelC_le_of_gagliardo`
-/

public section
noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace
open scoped ContDiff ENNReal Gradient Laplacian RealInnerProductSpace Topology

/-! ### Nonnegativity, slice bounds, and scale monotonicity -/

/-- Nonnegativity $C(u; z_0, r) \ge 0$ of the scaled $L^3$ velocity functional. -/
theorem scaledL3VelC_nonneg (u : Spacetime3 → Vec3) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ scaledL3VelC u z₀ r := by
  rw [scaledL3VelC_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)

/-- Nonnegativity $D(\pi; z_0, r) \ge 0$ of the scaled $L^{3/2}$ pressure functional. -/
theorem scaledPressureD_nonneg (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (r : ℝ) :
    0 ≤ scaledPressureD π z₀ r := by
  rw [scaledPressureD_apply]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (setIntegral_nonneg
    (measurableSet_parabolicCyl _ _) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- Nonnegativity $E(u; z_0, r) \ge 0$ of the scaled Dirichlet dissipation functional
for $r \ge 0$. -/
theorem scaledDirichletE_nonneg (u : Spacetime3 → Vec3) (z₀ : Spacetime3)
    {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scaledDirichletE u z₀ r := by
  rw [scaledDirichletE_apply]
  exact mul_nonneg (inv_nonneg.mpr hr)
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sliceDirichletIntegral_nonneg _ _)

/-- Volume of the open ball $B(0, r) \subseteq \mathbb{R}^3$ scales as $r^3 \mathrm{vol}(B_1)$. -/
theorem volume_real_ball_vec3 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : Vec3) r) = r ^ 3 * volume.real (ball (0 : Vec3) 1) := by
  rw [Measure.real, Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), ← Measure.real]
  simp [finrank_euclideanSpace, Fintype.card_fin]

/-- Positive volume of the unit ball $B(0, 1) \subseteq \mathbb{R}^3$. -/
theorem volume_real_unitBall_pos : 0 < volume.real (ball (0 : Vec3) 1) :=
  ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

/-- Volume of the origin-centered parabolic cylinder $Q_r$ ($r \ge 0$). -/
theorem volume_real_unitParabolicCyl {r : ℝ} (hr : 0 ≤ r) :
    volume.real (unitParabolicCyl r) = r ^ 5 * volume.real (ball (0 : Vec3) 1) := by
  rw [unitParabolicCyl_def, parabolicCyl_def, Measure.real, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo]
  simp only [zero_sub, sub_neg_eq_add, zero_add]
  rw [ENNReal.toReal_ofReal (sq_nonneg r), ← Measure.real, volume_real_ball_vec3 hr]
  ring

private lemma Ioo_neg_sq_subset_Ioo_neg_one {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Ioo (-(r ^ 2)) 0 ⊆ Ioo (-1) 0 :=
  Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl

private lemma unitParabolicCyl_subset_slab {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    unitParabolicCyl r ⊆ Set.univ ×ˢ Ioo (-1) 0 := by
  rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub]
  exact prod_mono (subset_univ _) (Ioo_neg_sq_subset_Ioo_neg_one hr hr1)

/-- Every global suitable weak solution on $\mathbb{R}^3 \times (-1, 0)$ satisfies
`HasSliceL2BoundOn u (0, 0) r` for all $0 < r \le 1$. -/
theorem hasSliceL2BoundOn_origin_of_suitable {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasSliceL2BoundOn u (0, 0) r := by
  obtain ⟨_, _, _, _, _, _, _, _, E₀, _, hE₀, hslice, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  refine hasSliceL2BoundOn_iff.mpr ⟨E₀, hE₀, ?_⟩
  rw [zero_sub]
  refine (ae_restrict_of_ae_restrict_of_subset (Ioo_neg_sq_subset_Ioo_neg_one hr.le hr1)
    hslice).mono fun t ⟨hlp, hle, _⟩ ↦ ?_
  refine ⟨hlp.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl), ?_⟩
  exact (setIntegral_mono_set hlp.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (subset_univ _).eventuallySubset).trans hle

/-- Every global suitable weak solution on $\mathbb{R}^3 \times (-1, 0)$ has $L^3(Q_\rho)$
integrable velocity for every $0 < \rho \le 1$. -/
theorem integrableOn_unitParabolicCyl_norm_pow_three_of_suitable {u : Spacetime3 → Vec3}
    {π : Spacetime3 → ℝ} (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume := by
  obtain ⟨_, _, hu_m, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hsub := unitParabolicCyl_subset_slab hρ.le hρ1
  have hu_mρ : AEStronglyMeasurable u (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    hu_m.mono_measure (Measure.restrict_mono (by rwa [← unitParabolicCyl_def]) le_rfl)
  have h103 := integrableOn_parabolicCyl_norm_rpow_ten_div_three hρ hu_mρ
    (hasSliceL2BoundOn_origin_of_suitable hsw hρ hρ1)
    (hH_int.mono_set (by rwa [← unitParabolicCyl_def]))
    (by
      rw [zero_sub]
      exact (ae_restrict_of_ae_restrict_of_subset (Ioo_neg_sq_subset_Ioo_neg_one hρ.le hρ1)
        hslice).mono fun _ ht ↦ ht.2.2.mono (subset_univ _))
  have : IsFiniteMeasure (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_parabolicCyl_lt_top _ _⟩
  have hm103 : MemLp u (ENNReal.ofReal (10 / 3)) (volume.restrict (parabolicCyl (0, 0) ρ)) :=
    (integrable_norm_rpow_iff hu_mρ (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact h103)
  have hm3 := hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))
  simpa [unitParabolicCyl_def, IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
    Real.rpow_ofNat] using hm3.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top

/-- Scale monotonicity $A(u; (0, 0), r) \le (\rho / r) A(u; (0, 0), \rho)$ for $0 < r \le \rho$. -/
theorem scaledEnergyA_mono_scale {u : Spacetime3 → Vec3} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ)
    (hbdd : HasSliceL2BoundOn u (0, 0) ρ) :
    HasSliceL2BoundOn u (0, 0) r ∧
      scaledEnergyA u (0, 0) r ≤ (ρ / r) * scaledEnergyA u (0, 0) ρ := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hIsub : Ioo ((0 : ℝ) - r ^ 2) 0 ⊆ Ioo ((0 : ℝ) - ρ ^ 2) 0 :=
    Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr.le hrρ 2) _) le_rfl
  have hBsub : euclidBall (0 : Vec3) r ⊆ euclidBall (0 : Vec3) ρ := ball_subset_ball hrρ
  have haeρ := ae_setIntegral_ball_norm_sq_le_scaledEnergyA hρ hbdd
  have hbdd_r : HasSliceL2BoundOn u (0, 0) r := by
    refine hasSliceL2BoundOn_iff.mpr ⟨ρ * scaledEnergyA u (0, 0) ρ,
      mul_nonneg hρ.le (scaledEnergyA_nonneg u (0, 0) hρ.le),
      (ae_restrict_of_ae_restrict_of_subset hIsub haeρ).mono fun t ⟨hlp, hle⟩ ↦
        ⟨hlp.mono_measure (Measure.restrict_mono hBsub le_rfl),
          (setIntegral_mono_set hlp.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
            hBsub.eventuallySubset).trans hle⟩⟩
  refine ⟨hbdd_r, (scaledEnergyA_le_iff hr hbdd_r).mpr
    ⟨mul_nonneg (div_nonneg hρ.le hr.le) (scaledEnergyA_nonneg u (0, 0) hρ.le),
      (ae_restrict_of_ae_restrict_of_subset hIsub haeρ).mono fun t ⟨hlp, hle⟩ ↦ ?_⟩⟩
  calc r⁻¹ * ∫ x in euclidBall 0 r, ‖u (x, t)‖ ^ 2
      ≤ r⁻¹ * ∫ x in euclidBall 0 ρ, ‖u (x, t)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hlp.norm.integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hBsub.eventuallySubset) (inv_nonneg.mpr hr.le)
    _ ≤ r⁻¹ * (ρ * scaledEnergyA u (0, 0) ρ) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
    _ = (ρ / r) * scaledEnergyA u (0, 0) ρ := by ring

/-- Scale monotonicity $C(u; (0, 0), r) \le (\rho / r)^2 C(u; (0, 0), \rho)$
for $0 < r \le \rho$. -/
theorem scaledL3VelC_mono_scale {u : Spacetime3 → Vec3} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ)
    (hint : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume) :
    scaledL3VelC u (0, 0) r ≤ (ρ / r) ^ 2 * scaledL3VelC u (0, 0) ρ := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  rw [scaledL3VelC_apply, scaledL3VelC_apply]
  have hsub := parabolicCyl_mono (0, 0) hr.le hrρ
  have hle : (∫ z in parabolicCyl (0, 0) r, ‖u z‖ ^ 3) ≤
      ∫ z in parabolicCyl (0, 0) ρ, ‖u z‖ ^ 3 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
      hsub.eventuallySubset
  calc (r ^ 2)⁻¹ * ∫ z in parabolicCyl (0, 0) r, ‖u z‖ ^ 3
      ≤ (r ^ 2)⁻¹ * ∫ z in parabolicCyl (0, 0) ρ, ‖u z‖ ^ 3 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (ρ / r) ^ 2 * ((ρ ^ 2)⁻¹ * ∫ z in parabolicCyl (0, 0) ρ, ‖u z‖ ^ 3) := by
        field_simp [hr.ne', hρ.ne']

/-- Scale monotonicity $D(\pi; (0, 0), r) \le (\rho / r)^2 D(\pi; (0, 0), \rho)$ for
$0 < r \le \rho$. -/
theorem scaledPressureD_mono_scale {π : Spacetime3 → ℝ} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ)
    (hint : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume) :
    scaledPressureD π (0, 0) r ≤ (ρ / r) ^ 2 * scaledPressureD π (0, 0) ρ := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  rw [scaledPressureD_apply, scaledPressureD_apply]
  have hsub := parabolicCyl_mono (0, 0) hr.le hrρ
  have hle : (∫ z in parabolicCyl (0, 0) r, |π z| ^ (3 / 2 : ℝ)) ≤
      ∫ z in parabolicCyl (0, 0) ρ, |π z| ^ (3 / 2 : ℝ) :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsub.eventuallySubset
  calc (r ^ 2)⁻¹ * ∫ z in parabolicCyl (0, 0) r, |π z| ^ (3 / 2 : ℝ)
      ≤ (r ^ 2)⁻¹ * ∫ z in parabolicCyl (0, 0) ρ, |π z| ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (ρ / r) ^ 2 *
          ((ρ ^ 2)⁻¹ * ∫ z in parabolicCyl (0, 0) ρ, |π z| ^ (3 / 2 : ℝ)) := by
        field_simp [hr.ne', hρ.ne']

/-- Scale monotonicity $E(u; (0, 0), r) \le (\rho / r) E(u; (0, 0), \rho)$ for
$0 < r \le \rho \le 1$. -/
theorem scaledDirichletE_mono_scale {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π) {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ) (hρ1 : ρ ≤ 1) :
    scaledDirichletE u (0, 0) r ≤ (ρ / r) * scaledDirichletE u (0, 0) ρ := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  obtain ⟨_, _, _, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hE_eq : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      scaledDirichletE u (0, 0) s = s⁻¹ * ∫ z in parabolicCyl (0, 0) s, velGradNormSq (H z) :=
    fun {s} hs hs1 ↦ scaledDirichletE_eq_of_hasWeakVelGradOn
      (hH_int.mono_set (by simpa only [← unitParabolicCyl_def] using
        unitParabolicCyl_subset_slab hs.le hs1))
      (by
        rw [zero_sub]
        exact (ae_restrict_of_ae_restrict_of_subset (Ioo_neg_sq_subset_Ioo_neg_one hs.le hs1)
          hslice).mono fun _ ht ↦ ht.2.2.mono (subset_univ _))
  rw [hE_eq hr (hrρ.trans hρ1), hE_eq hρ hρ1]
  have hsub := parabolicCyl_mono (0, 0) hr.le hrρ
  have hH_intρ : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) ρ) volume :=
    hH_int.mono_set (by simpa only [← unitParabolicCyl_def] using
      unitParabolicCyl_subset_slab hρ.le hρ1)
  have hle := setIntegral_mono_set hH_intρ
    (Eventually.of_forall fun _ ↦ velGradNormSq_nonneg _) hsub.eventuallySubset
  calc r⁻¹ * ∫ z in parabolicCyl (0, 0) r, velGradNormSq (H z)
      ≤ r⁻¹ * ∫ z in parabolicCyl (0, 0) ρ, velGradNormSq (H z) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
    _ = (ρ / r) * (ρ⁻¹ * ∫ z in parabolicCyl (0, 0) ρ, velGradNormSq (H z)) := by
        field_simp [hr.ne', hρ.ne']

/-! ### Local energy estimate via dilated smooth parabolic cutoffs -/

private def spatialBump : ContDiffBump (0 : Vec3) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def temporalBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

private lemma exists_spatialBump_bounds :
    ∃ K : ℝ, 0 < K ∧ (∀ x : Vec3, ‖∇ (spatialBump : Vec3 → ℝ) x‖ ≤ K) ∧
      ∀ x : Vec3, |Δ (spatialBump : Vec3 → ℝ) x| ≤ K := by
  have hb : ContDiff ℝ ∞ (spatialBump : Vec3 → ℝ) := spatialBump.contDiff
  obtain ⟨C₁, hC₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (spatialBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ :=
    ((hb.of_le (by simp)).continuous_laplacian).bounded_above_of_compact_support
      (spatialBump.hasCompactSupport.mono'
        ((subset_tsupport _).trans (TauCeti.tsupport_laplacian_subset _)))
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hng :
        ‖∇ (spatialBump : Vec3 → ℝ) x‖ =
          ‖fderiv ℝ (spatialBump : Vec3 → ℝ) x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hng]
    exact (hC₁ x).trans ((le_max_left C₁ C₂).trans (le_max_left _ 1))
  · simpa only [Real.norm_eq_abs] using
      (hC₂ x).trans ((le_max_right C₁ C₂).trans (le_max_left _ 1))

private lemma exists_temporalBump_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, |deriv (temporalBump : ℝ → ℝ) s| ≤ K := by
  have hb : ContDiff ℝ ∞ (temporalBump : ℝ → ℝ) := temporalBump.contDiff
  obtain ⟨C, hC⟩ := (hb.continuous_deriv (by simp)).bounded_above_of_compact_support
    (temporalBump.hasCompactSupport.deriv)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s ↦ by
    simpa only [Real.norm_eq_abs] using (hC s).trans (le_max_left _ 1)⟩

private def localEnergyCutoff (ρ : ℝ) (z : Spacetime3) : ℝ :=
  spatialBump (ρ⁻¹ • z.1) * temporalBump ((ρ ^ 2)⁻¹ * z.2)

private lemma localEnergyCutoff_tsupport_subset_ball_prod {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport (localEnergyCutoff ρ) ⊆
      closedBall (0 : Vec3) (3 / 4 * ρ) ×ˢ closedBall (0 : ℝ) (3 / 4 * ρ ^ 2) := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  refine closure_minimal (fun w hw ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
  have hx_ne : spatialBump (ρ⁻¹ • w.1) ≠ 0 :=
    fun h0 ↦ hw (by simp [localEnergyCutoff, h0])
  have ht_ne : temporalBump ((ρ ^ 2)⁻¹ * w.2) ≠ 0 :=
    fun h0 ↦ hw (by simp [localEnergyCutoff, h0])
  have hx_lt : ‖ρ⁻¹ • w.1‖ < (3 / 4 : ℝ) := by
    have hmem : ρ⁻¹ • w.1 ∈ ball (0 : Vec3) spatialBump.rOut :=
      spatialBump.support_eq ▸ Function.mem_support.mpr hx_ne
    simpa only [spatialBump, mem_ball_zero_iff] using hmem
  have ht_lt : |(ρ ^ 2)⁻¹ * w.2| < (3 / 4 : ℝ) := by
    have hmem : (ρ ^ 2)⁻¹ * w.2 ∈ ball (0 : ℝ) temporalBump.rOut :=
      temporalBump.support_eq ▸ Function.mem_support.mpr ht_ne
    simpa only [temporalBump, mem_ball_zero_iff, Real.norm_eq_abs] using hmem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ] at hx_lt
  rw [abs_mul, abs_of_pos (inv_pos.mpr hρ2), inv_mul_lt_iff₀ hρ2] at ht_lt
  exact ⟨mem_closedBall_zero_iff.mpr (by linarith),
    mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith)⟩

private lemma localEnergyCutoff_admissible {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    IsLocalEnergyCutoffOn Set.univ (-1) (localEnergyCutoff ρ) := by
  have hsub := localEnergyCutoff_tsupport_subset_ball_prod hρ
  refine isLocalEnergyCutoffOn_iff.mpr ⟨?_, ?_, ?_, fun z ↦
    mul_nonneg spatialBump.nonneg temporalBump.nonneg⟩
  · exact (spatialBump.contDiff.comp (contDiff_fst.const_smul ρ⁻¹)).mul
      (temporalBump.contDiff.comp (contDiff_const.mul contDiff_snd))
  · exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Vec3) (3 / 4 * ρ)).prod
        (isCompact_closedBall (0 : ℝ) (3 / 4 * ρ ^ 2))) ((subset_tsupport _).trans hsub)
  · intro z hz
    refine ⟨mem_univ _, mem_Ioi.mpr ?_⟩
    have ht := (hsub hz).2
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at ht
    have hρ2_le : ρ ^ 2 ≤ 1 := by nlinarith
    linarith [ht.1]

private lemma localEnergyCutoff_eq_one_of_mem {ρ : ℝ} (hρ : 0 < ρ) {x : Vec3} {t : ℝ}
    (hx : x ∈ ball (0 : Vec3) (ρ / 2)) (ht : t ∈ Ioo (-((ρ / 2) ^ 2)) 0) :
    localEnergyCutoff ρ (x, t) = 1 := by
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hx1 : spatialBump (ρ⁻¹ • x) = 1 := by
    refine spatialBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ]
    have hxn : ‖x‖ < ρ / 2 := mem_ball_zero_iff.mp hx
    change ‖x‖ ≤ ρ * (1 / 2)
    linarith
  have ht1 : temporalBump ((ρ ^ 2)⁻¹ * t) = 1 := by
    refine temporalBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hρ2), inv_mul_le_iff₀ hρ2, abs_le]
    change -(ρ ^ 2 * (1 / 4)) ≤ t ∧ t ≤ ρ ^ 2 * (1 / 4)
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  simp [localEnergyCutoff, hx1, ht1]

private lemma localEnergyCutoff_laplacian_eq (ρ : ℝ) (z : Spacetime3) :
    Δ (fun x ↦ localEnergyCutoff ρ (x, z.2)) z.1 =
      temporalBump ((ρ ^ 2)⁻¹ * z.2) *
        ((ρ⁻¹) ^ 2 * Δ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)) := by
  have hfn : (fun x ↦ localEnergyCutoff ρ (x, z.2)) =
      temporalBump ((ρ ^ 2)⁻¹ * z.2) • fun x ↦ spatialBump (ρ⁻¹ • x) := by
    funext x; simp [localEnergyCutoff, mul_comm, smul_eq_mul]
  have hcd : ContDiffAt ℝ 2 (fun x : Vec3 ↦ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • x)) z.1 :=
    ((spatialBump.contDiff (n := 2)).comp (contDiff_id.const_smul ρ⁻¹)).contDiffAt
  rw [hfn, laplacian_smul _ hcd, TauCeti.laplacian_comp_smul_right]
  simp [smul_eq_mul]

private lemma localEnergyCutoff_gradient_eq (ρ : ℝ) (z : Spacetime3) :
    ∇ (fun x ↦ localEnergyCutoff ρ (x, z.2)) z.1 =
      (temporalBump ((ρ ^ 2)⁻¹ * z.2) * ρ⁻¹) •
        ∇ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, gradient, inner_smul_left, RCLike.conj_to_real, toDual_symm_apply,
    toDual_symm_apply]
  have hd : HasFDerivAt (fun x ↦ localEnergyCutoff ρ (x, z.2))
      (temporalBump ((ρ ^ 2)⁻¹ * z.2) •
        ((fderiv ℝ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)).comp
          (ρ⁻¹ • ContinuousLinearMap.id ℝ Vec3))) z.1 := by
    have h1 : HasFDerivAt (fun x ↦ spatialBump (ρ⁻¹ • x))
        ((fderiv ℝ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)).comp
          (ρ⁻¹ • ContinuousLinearMap.id ℝ Vec3)) z.1 :=
      (spatialBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        (ρ⁻¹ • z.1)).hasFDerivAt.comp z.1
        (ρ⁻¹ • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
    simpa [localEnergyCutoff, mul_comm, smul_eq_mul] using
      h1.const_mul (temporalBump ((ρ ^ 2)⁻¹ * z.2))
  rw [hd.fderiv]
  simp [mul_assoc, mul_left_comm, mul_comm]

private lemma localEnergyCutoff_timeDeriv_eq (ρ : ℝ) (z : Spacetime3) :
    deriv (fun s ↦ localEnergyCutoff ρ (z.1, s)) z.2 =
      spatialBump (ρ⁻¹ • z.1) *
        ((ρ ^ 2)⁻¹ * deriv temporalBump ((ρ ^ 2)⁻¹ * z.2)) := by
  have hd_t : DifferentiableAt ℝ (temporalBump : ℝ → ℝ) ((ρ ^ 2)⁻¹ * z.2) :=
    temporalBump.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
  have hd_lin : DifferentiableAt ℝ (fun s : ℝ ↦ (ρ ^ 2)⁻¹ * s) z.2 :=
    differentiableAt_id.const_mul _
  have hd_comp :
      DifferentiableAt ℝ (fun s : ℝ ↦ (temporalBump : ℝ → ℝ) ((ρ ^ 2)⁻¹ * s)) z.2 :=
    hd_t.comp z.2 hd_lin
  change deriv (fun s ↦ spatialBump (ρ⁻¹ • z.1) * temporalBump ((ρ ^ 2)⁻¹ * s)) z.2 = _
  rw [deriv_const_mul _ hd_comp,
    show (fun s : ℝ ↦ (temporalBump : ℝ → ℝ) ((ρ ^ 2)⁻¹ * s)) =
      (temporalBump : ℝ → ℝ) ∘ fun s ↦ (ρ ^ 2)⁻¹ * s from rfl,
    deriv_comp z.2 hd_t hd_lin, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
    mul_comm (deriv (temporalBump : ℝ → ℝ) _)]

private lemma localEnergyCutoff_deriv_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    let Kx := exists_spatialBump_bounds.choose
    let Kt := exists_temporalBump_bound.choose
    ∀ z : Spacetime3,
      |deriv (fun s ↦ localEnergyCutoff ρ (z.1, s)) z.2| ≤ Kt * (ρ ^ 2)⁻¹ ∧
      |Δ (fun x ↦ localEnergyCutoff ρ (x, z.2)) z.1| ≤ Kx * (ρ ^ 2)⁻¹ ∧
      ‖∇ (fun x ↦ localEnergyCutoff ρ (x, z.2)) z.1‖ ≤ Kx * ρ⁻¹ := by
  intro Kx Kt z
  have hKx := exists_spatialBump_bounds.choose_spec
  have hKt := exists_temporalBump_bound.choose_spec
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  refine ⟨?_, ?_, ?_⟩
  · rw [localEnergyCutoff_timeDeriv_eq, abs_mul, abs_mul, abs_of_nonneg spatialBump.nonneg,
      abs_of_pos (inv_pos.mpr hρ2)]
    calc spatialBump (ρ⁻¹ • z.1) *
          ((ρ ^ 2)⁻¹ * |deriv temporalBump ((ρ ^ 2)⁻¹ * z.2)|)
        ≤ 1 * ((ρ ^ 2)⁻¹ * Kt) :=
          mul_le_mul spatialBump.le_one
            (mul_le_mul_of_nonneg_left (hKt.2 _) (inv_nonneg.mpr hρ2.le))
            (by positivity) zero_le_one
      _ = Kt * (ρ ^ 2)⁻¹ := by ring
  · rw [localEnergyCutoff_laplacian_eq, abs_mul, abs_mul, abs_of_nonneg temporalBump.nonneg,
      abs_of_nonneg (sq_nonneg ρ⁻¹), inv_pow]
    calc temporalBump ((ρ ^ 2)⁻¹ * z.2) *
          ((ρ ^ 2)⁻¹ * |Δ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)|)
        ≤ 1 * ((ρ ^ 2)⁻¹ * Kx) :=
          mul_le_mul temporalBump.le_one
            (mul_le_mul_of_nonneg_left (hKx.2.2 _) (inv_nonneg.mpr hρ2.le))
            (by positivity) zero_le_one
      _ = Kx * (ρ ^ 2)⁻¹ := by ring
  · rw [localEnergyCutoff_gradient_eq, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg temporalBump.nonneg, abs_of_pos (inv_pos.mpr hρ)]
    calc temporalBump ((ρ ^ 2)⁻¹ * z.2) * ρ⁻¹ *
          ‖∇ (spatialBump : Vec3 → ℝ) (ρ⁻¹ • z.1)‖
        ≤ 1 * ρ⁻¹ * Kx :=
          mul_le_mul (mul_le_mul_of_nonneg_right temporalBump.le_one (inv_nonneg.mpr hρ.le))
            (hKx.2.1 _) (norm_nonneg _) (by positivity)
      _ = Kx * ρ⁻¹ := by ring

/-- Universal constant in the local energy estimate `scaledEnergyA_add_scaledDirichletE_half_le`. -/
def localEnergyConst : ℝ :=
  let Kx := exists_spatialBump_bounds.choose
  let Kt := exists_temporalBump_bound.choose
  3 * max ((Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ)) (2 * Kx)

/-- Positivity of `localEnergyConst`. -/
theorem localEnergyConst_pos : 0 < localEnergyConst := by
  have hKx := exists_spatialBump_bounds.choose_spec.1
  dsimp only [localEnergyConst]
  positivity

private lemma holder_norm_sq_unitParabolicCyl {u : Spacetime3 → Vec3} {ρ : ℝ} (hρ : 0 < ρ)
    (hu_m : AEStronglyMeasurable u (volume.restrict (unitParabolicCyl ρ)))
    (hu_l3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (unitParabolicCyl ρ) volume ∧
      (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) ≤
        volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) * ρ ^ 3 *
          scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) := by
  let Q := unitParabolicCyl ρ; let μQ := volume.restrict Q
  have : IsFiniteMeasure μQ := ⟨by
    dsimp only [μQ, Q]
    rw [Measure.restrict_apply_univ, unitParabolicCyl_def]
    exact volume_parabolicCyl_lt_top _ _⟩
  have hm3 : MemLp u 3 μQ := (integrable_norm_rpow_iff hu_m (by norm_num) (by norm_num)).mp
    (by
      have h3 : (3 : ℝ≥0∞).toReal = (3 : ℕ) := by norm_num
      simp_rw [h3, Real.rpow_natCast]
      exact hu_l3)
  have hu2_int : Integrable (fun z ↦ ‖u z‖ ^ 2) μQ := by
    have hm2 := hm3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
    simpa [Real.rpow_ofNat] using hm2.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hu2_int, ?_⟩
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hf_mem : MemLp (fun z ↦ ‖u z‖ ^ 2) (ENNReal.ofReal (3 / 2)) μQ :=
    (integrable_norm_rpow_iff ((continuous_pow 2).comp_aestronglyMeasurable hu_m.norm)
      (by norm_num) ENNReal.ofReal_ne_top).1 (by
      have h32 : (ENNReal.ofReal (3 / 2)).toReal = 3 / 2 :=
        ENNReal.toReal_ofReal (by norm_num)
      simp_rw [h32, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖u _‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
      exact hu_l3)
  have h1_mem : MemLp (fun _ : Spacetime3 ↦ (1 : ℝ)) (ENNReal.ofReal 3) μQ := memLp_const 1
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ ↦ zero_le_one)
    hf_mem h1_mem
  have hpow : (fun z ↦ (‖u z‖ ^ 2) ^ (3 / 2 : ℝ)) = fun z ↦ ‖u z‖ ^ 3 :=
    funext fun z ↦ by
      rw [← Real.rpow_natCast ‖u z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have hI3_eq : ∫ z in Q, ‖u z‖ ^ 3 = ρ ^ 2 * scaledL3VelC u (0, 0) ρ := by
    rw [scaledL3VelC_apply, ← unitParabolicCyl_def,
      mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne']
  have hvolQ : ∫ _ in Q, (1 : ℝ) ^ (3 : ℝ) = ρ ^ 5 * volume.real (ball (0 : Vec3) 1) := by
    simp [smul_eq_mul, Q, volume_real_unitParabolicCyl hρ.le]
  rw [show (fun z ↦ ‖u z‖ ^ 2 * 1) = fun z ↦ ‖u z‖ ^ 2 from funext fun _ ↦ mul_one _,
    hpow, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num, hI3_eq, hvolQ] at hhold
  refine hhold.trans_eq ?_
  have hρ2 : (ρ ^ 2) ^ (2 / 3 : ℝ) = ρ ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hρ5 : (ρ ^ 5) ^ (1 / 3 : ℝ) = ρ ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 5, ← Real.rpow_mul hρ.le]; norm_num
  have hρ_exp : ρ ^ (4 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ) = ρ ^ 3 := by
    rw [← Real.rpow_add hρ, show (4 / 3 : ℝ) + 5 / 3 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [Real.mul_rpow (sq_nonneg ρ) (scaledL3VelC_nonneg u (0, 0) ρ),
    Real.mul_rpow (pow_nonneg hρ.le 5) measureReal_nonneg, hρ2, hρ5]
  calc ρ ^ (4 / 3 : ℝ) * scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) *
        (ρ ^ (5 / 3 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ))
      = volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) *
        (ρ ^ (4 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ)) *
        scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) := by ring
    _ = volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) * ρ ^ 3 *
        scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) := by rw [hρ_exp]

private lemma holder_norm_mul_abs_unitParabolicCyl
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hu_m : AEStronglyMeasurable u (volume.restrict (unitParabolicCyl ρ)))
    (hπ_m : AEStronglyMeasurable π (volume.restrict (unitParabolicCyl ρ)))
    (hu_l3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume)
    (hπ_l32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume) :
    IntegrableOn (fun z ↦ ‖u z‖ * |π z|) (unitParabolicCyl ρ) volume ∧
      (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) ≤
        ρ ^ 2 * scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
          scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ) := by
  let Q := unitParabolicCyl ρ; let μQ := volume.restrict Q
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hu_mem : MemLp (fun z ↦ ‖u z‖) (ENNReal.ofReal 3) μQ :=
    (integrable_norm_rpow_iff hu_m.norm (by norm_num) ENNReal.ofReal_ne_top).1 (by
      have h3 : (ENNReal.ofReal 3).toReal = (3 : ℕ) := by
        rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
      simp_rw [h3, Real.rpow_natCast, Real.norm_of_nonneg (norm_nonneg _)]
      exact hu_l3)
  have hπ_mem : MemLp (fun z ↦ |π z|) (ENNReal.ofReal (3 / 2)) μQ :=
    (integrable_norm_rpow_iff (continuous_abs.comp_aestronglyMeasurable hπ_m)
      (by norm_num) ENNReal.ofReal_ne_top).1 (by
      have h32 : (ENNReal.ofReal (3 / 2)).toReal = 3 / 2 :=
        ENNReal.toReal_ofReal (by norm_num)
      simp_rw [h32, Real.norm_eq_abs, abs_abs]
      exact hπ_l32)
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal 3) (ENNReal.ofReal (3 / 2)) :=
    hpq.ennrealOfReal
  refine ⟨hu_mem.integrable_mul hπ_mem, ?_⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hu_mem hπ_mem
  have hI3_eq : ∫ z in Q, ‖u z‖ ^ (3 : ℝ) = ρ ^ 2 * scaledL3VelC u (0, 0) ρ := by
    simp_rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [scaledL3VelC_apply, ← unitParabolicCyl_def,
      mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne']
  have hI32_eq : ∫ z in Q, |π z| ^ (3 / 2 : ℝ) = ρ ^ 2 * scaledPressureD π (0, 0) ρ := by
    rw [scaledPressureD_apply, ← unitParabolicCyl_def,
      mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne']
  rw [hI3_eq, hI32_eq, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  refine hhold.trans_eq ?_
  have hρ13 : (ρ ^ 2) ^ (1 / 3 : ℝ) = ρ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hρ23 : (ρ ^ 2) ^ (2 / 3 : ℝ) = ρ ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hρ_exp : ρ ^ (2 / 3 : ℝ) * ρ ^ (4 / 3 : ℝ) = ρ ^ 2 := by
    rw [← Real.rpow_add hρ, show (2 / 3 : ℝ) + 4 / 3 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [Real.mul_rpow (sq_nonneg ρ) (scaledL3VelC_nonneg u (0, 0) ρ),
    Real.mul_rpow (sq_nonneg ρ) (scaledPressureD_nonneg π (0, 0) ρ), hρ13, hρ23]
  calc ρ ^ (2 / 3 : ℝ) * scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
        (ρ ^ (4 / 3 : ℝ) * scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ))
      = (ρ ^ (2 / 3 : ℝ) * ρ ^ (4 / 3 : ℝ)) *
        scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
        scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ) := by ring
    _ = ρ ^ 2 * scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
        scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ) := by rw [hρ_exp]

private lemma localEnergyRHS_bound_on_slab {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≤ 0)
    (hu_m : AEStronglyMeasurable u (volume.restrict (Set.univ ×ˢ Ioo (-1) 0)))
    (hπ_m : AEStronglyMeasurable π (volume.restrict (Set.univ ×ˢ Ioo (-1) 0)))
    (hu_l3 : IntegrableOn (fun z ↦ ‖u z‖ ^ 3) (unitParabolicCyl ρ) volume)
    (hπ_l32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume)
    (hρ1 : ρ ≤ 1) :
    let Kx := exists_spatialBump_bounds.choose
    let Kt := exists_temporalBump_bound.choose
    let φ := localEnergyCutoff ρ
    (∫ z in Set.univ ×ˢ Ioo (-1) t,
      (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))) ≤
      (Kt + Kx) * (ρ ^ 2)⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) +
        Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) +
        2 * Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) := by
  intro Kx Kt φ
  have hKx := exists_spatialBump_bounds.choose_spec
  have hKt := exists_temporalBump_bound.choose_spec
  have hsubQ := unitParabolicCyl_subset_slab hρ.le hρ1
  have hu_mQ := hu_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have hπ_mQ := hπ_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have hu2_int := (holder_norm_sq_unitParabolicCyl hρ hu_mQ hu_l3).1
  have huπ_int := (holder_norm_mul_abs_unitParabolicCyl hρ hu_mQ hπ_mQ hu_l3 hπ_l32).1
  let maj : Spacetime3 → ℝ := fun z ↦
    (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 + Kx * ρ⁻¹ * ‖u z‖ ^ 3 +
      2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|)
  have hmaj_intQ : IntegrableOn maj (unitParabolicCyl ρ) volume :=
    ((hu2_int.const_mul _).add (hu_l3.const_mul _)).add (huπ_int.const_mul _)
  let rhs : Spacetime3 → ℝ := fun z ↦
    ‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
      ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)
  have hrhs_zero : ∀ z ∈ Set.univ ×ˢ Ioo (-1) t, z ∉ unitParabolicCyl ρ → rhs z = 0 := by
    intro z hz hnot
    have hnot_ts : z ∉ tsupport φ := fun hm ↦ hnot <| by
      have hsub := localEnergyCutoff_tsupport_subset_ball_prod hρ hm
      rw [mem_unitParabolicCyl_iff]
      have hx := mem_closedBall_zero_iff.mp hsub.1
      have htb := mem_closedBall_zero_iff.mp hsub.2
      rw [Real.norm_eq_abs, abs_le] at htb
      exact ⟨by linarith, by nlinarith [sq_pos_of_pos hρ, htb.1], hz.2.2.trans_le ht⟩
    have hev : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
    have hev_x : (fun x ↦ φ (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
      hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    have hev_s : (fun s ↦ φ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
      hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
    have hdt0 : deriv (fun s ↦ φ (z.1, s)) z.2 = 0 := by rw [hev_s.deriv_eq]; simp
    have hx_not := notMem_tsupport_iff_eventuallyEq.mpr hev_x
    have hlap0 : Δ (fun x ↦ φ (x, z.2)) z.1 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (TauCeti.tsupport_laplacian_subset _ hm)
    dsimp only [rhs]
    rw [hdt0, hlap0, TauCeti.gradient_of_notMem_tsupport hx_not]
    simp
  have hrhs_le : ∀ z : Spacetime3, |rhs z| ≤ maj z := fun z ↦ by
    obtain ⟨hdt, hlap, hgr⟩ := localEnergyCutoff_deriv_bounds hρ z
    have hKx_pos := hKx.1
    have hinner : |⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫| ≤ Kx * ρ⁻¹ * ‖u z‖ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hgr (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h1 :
        |‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)| ≤
          (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc ‖u z‖ ^ 2 * |deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1|
          ≤ ‖u z‖ ^ 2 * ((Kt + Kx) * (ρ ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (sq_nonneg _)
        _ = (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 := by ring
    have h2 : |⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)| ≤
        Kx * ρ⁻¹ * ‖u z‖ ^ 3 + 2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|) := by
      rw [abs_mul]
      calc |⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫| * |‖u z‖ ^ 2 + 2 * π z|
          ≤ (Kx * ρ⁻¹ * ‖u z‖) * (‖u z‖ ^ 2 + 2 * |π z|) :=
            mul_le_mul hinner ((abs_add_le _ _).trans (by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg zero_le_two]))
              (abs_nonneg _) (by positivity)
        _ = Kx * ρ⁻¹ * ‖u z‖ ^ 3 + 2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|) := by ring
    exact (abs_add_le _ _).trans (by dsimp only [maj]; linarith)
  have hsub_t : (Set.univ : Set Vec3) ×ˢ Ioo (-1) t ⊆ (Set.univ : Set Vec3) ×ˢ Ioo (-1) 0 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl ht)
  have hu_mt := hu_m.mono_measure (Measure.restrict_mono hsub_t le_rfl)
  have hπ_mt := hπ_m.mono_measure (Measure.restrict_mono hsub_t le_rfl)
  have hdt_c : Continuous fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2 := by
    simp_rw [φ, localEnergyCutoff_timeDeriv_eq]
    exact (spatialBump.continuous.comp (continuous_fst.const_smul ρ⁻¹)).mul
      (continuous_const.mul
        ((temporalBump.contDiff (n := 1)).continuous_deriv le_rfl |>.comp
          (continuous_const.mul continuous_snd)))
  have hgr_c : Continuous fun z : Spacetime3 ↦ ∇ (fun x ↦ φ (x, z.2)) z.1 := by
    simp_rw [φ, localEnergyCutoff_gradient_eq]
    exact ((temporalBump.continuous.comp (continuous_const.mul continuous_snd)).mul
      continuous_const).smul
      (((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
        ((spatialBump.contDiff (n := 1)).continuous_fderiv (by simp))).comp
        (continuous_fst.const_smul ρ⁻¹))
  have hlap_c : Continuous fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1 := by
    simp_rw [φ, localEnergyCutoff_laplacian_eq]
    exact (temporalBump.continuous.comp (continuous_const.mul continuous_snd)).mul
      (continuous_const.mul ((spatialBump.contDiff (n := 2)).continuous_laplacian.comp
        (continuous_fst.const_smul ρ⁻¹)))
  have hrhs_m : AEStronglyMeasurable rhs (volume.restrict (Set.univ ×ˢ Ioo (-1) t)) :=
    (((continuous_pow 2).comp_aestronglyMeasurable hu_mt.norm).mul
      (hdt_c.aestronglyMeasurable.add hlap_c.aestronglyMeasurable)).add
      ((hu_mt.inner hgr_c.aestronglyMeasurable).mul
        (((continuous_pow 2).comp_aestronglyMeasurable hu_mt.norm).add (hπ_mt.const_mul 2)))
  have hmaj_ind : Integrable ((unitParabolicCyl ρ).indicator maj)
      (volume.restrict (Set.univ ×ˢ Ioo (-1) t)) :=
    ((hmaj_intQ.integrable_indicator (measurableSet_parabolicCyl _ _)).integrableOn)
  have hrhs_int : IntegrableOn rhs (Set.univ ×ˢ Ioo (-1) t) volume :=
    hmaj_ind.mono' hrhs_m ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono
      fun z hz ↦ by
        by_cases hQ : z ∈ unitParabolicCyl ρ
        · rw [indicator_of_mem hQ, Real.norm_eq_abs]; exact hrhs_le z
        · rw [indicator_of_notMem hQ, hrhs_zero z hz hQ, norm_zero])
  have hmaj_nn : ∀ z, 0 ≤ maj z := fun z ↦ by
    dsimp only [maj]
    have h1 := hKt.1; have h2 := hKx.1
    positivity
  calc ∫ z in Set.univ ×ˢ Ioo (-1) t, rhs z
      ≤ ∫ z in Set.univ ×ˢ Ioo (-1) t, (unitParabolicCyl ρ).indicator maj z :=
        integral_mono_ae hrhs_int hmaj_ind
          ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun z hz ↦ by
            by_cases hQ : z ∈ unitParabolicCyl ρ
            · rw [indicator_of_mem hQ]; exact (le_abs_self _).trans (hrhs_le z)
            · rw [indicator_of_notMem hQ, hrhs_zero z hz hQ])
    _ ≤ ∫ z, (unitParabolicCyl ρ).indicator maj z :=
        setIntegral_le_integral (hmaj_intQ.integrable_indicator (measurableSet_parabolicCyl _ _))
          (Eventually.of_forall fun z ↦ indicator_nonneg (fun w _ ↦ hmaj_nn w) z)
    _ = ∫ z in unitParabolicCyl ρ, maj z := integral_indicator (measurableSet_parabolicCyl _ _)
    _ = (Kt + Kx) * (ρ ^ 2)⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) +
          Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) +
          2 * Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) := by
        dsimp only [maj]
        have h1 : IntegrableOn (fun z ↦ (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2)
            (unitParabolicCyl ρ) volume := hu2_int.const_mul _
        have h2 : IntegrableOn (fun z ↦ Kx * ρ⁻¹ * ‖u z‖ ^ 3)
            (unitParabolicCyl ρ) volume := hu_l3.const_mul _
        have h3 : IntegrableOn (fun z ↦ 2 * Kx * ρ⁻¹ * (‖u z‖ * |π z|))
            (unitParabolicCyl ρ) volume := huπ_int.const_mul _
        have h12 : IntegrableOn
            (fun z ↦ (Kt + Kx) * (ρ ^ 2)⁻¹ * ‖u z‖ ^ 2 + Kx * ρ⁻¹ * ‖u z‖ ^ 3)
            (unitParabolicCyl ρ) volume := h1.add h2
        rw [integral_add h12 h3, integral_add h1 h2,
          integral_const_mul, integral_const_mul, integral_const_mul]

/-- Caffarelli–Kohn–Nirenberg local energy estimate for a global suitable weak solution on
$\mathbb{R}^3 \times (-1, 0)$: for every $0 < \rho \le 1$,
$A(u; (0, 0), \rho/2) + E(u; (0, 0), \rho/2) \le c_1 (C(u; (0, 0), \rho)^{2/3} +
C(u; (0, 0), \rho) + C(u; (0, 0), \rho)^{1/3} D(\pi; (0, 0), \rho)^{2/3})$. -/
theorem scaledEnergyA_add_scaledDirichletE_half_le
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    scaledEnergyA u (0, 0) (ρ / 2) + scaledDirichletE u (0, 0) (ρ / 2) ≤
      localEnergyConst * (scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) + scaledL3VelC u (0, 0) ρ +
        scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
          scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by
  obtain ⟨_, _, hu_m, hπ_m, hπ_int, _, _, _, _, H, _, hslice, _, hH_int, _, hlocE⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ
  have hρ2_le1 : ρ / 2 ≤ 1 := by linarith
  have hsubQ := unitParabolicCyl_subset_slab hρ.le hρ1
  have hu_l3 := integrableOn_unitParabolicCyl_norm_pow_three_of_suitable hsw hρ hρ1
  have hπ_l32 : IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (unitParabolicCyl ρ) volume :=
    hπ_int.mono_set hsubQ
  let Kx := exists_spatialBump_bounds.choose
  let Kt := exists_temporalBump_bound.choose
  let φ := localEnergyCutoff ρ
  let R : ℝ :=
    (Kt + Kx) * (ρ ^ 2)⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) +
      Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) +
      2 * Kx * ρ⁻¹ * (∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|)
  have hKx := exists_spatialBump_bounds.choose_spec
  have hKt := exists_temporalBump_bound.choose_spec
  have hR_nn : 0 ≤ R := by
    have h1 : 0 ≤ ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3 :=
      setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
    have h3 : 0 ≤ ∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z| :=
      setIntegral_nonneg (measurableSet_parabolicCyl _ _) fun _ _ ↦
        mul_nonneg (norm_nonneg _) (abs_nonneg _)
    have hKx_nn := hKx.1.le; have hKt_nn := hKt.1.le
    dsimp only [R]; positivity
  have hI_sub_Ioc : Ioo (-((ρ / 2) ^ 2)) 0 ⊆ Ioc (-1) 0 :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by nlinarith) le_rfl)
  have hI_sub_Ioo : Ioo (-((ρ / 2) ^ 2)) 0 ⊆ Ioo (-1) 0 :=
    Ioo_neg_sq_subset_Ioo_neg_one hρ2_pos.le hρ2_le1
  have hae_loc := ae_restrict_of_ae_restrict_of_subset hI_sub_Ioc
    (hlocE φ (localEnergyCutoff_admissible hρ hρ1))
  have hae_sl := ae_restrict_of_ae_restrict_of_subset hI_sub_Ioo hslice
  have hae_good : ∀ᵐ t ∂volume.restrict (Ioo (-((ρ / 2) ^ 2)) 0),
      (∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2) ≤ R ∧
      2 * (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t,
        velGradNormSq (H z)) ≤ R := by
    refine ((hae_loc.and hae_sl).and (ae_restrict_mem measurableSet_Ioo)).mono
      fun t ⟨⟨hineq, hlp, _, _⟩, ht⟩ ↦ ?_
    have hRHS := localEnergyRHS_bound_on_slab hρ ht.2.le hu_m hπ_m hu_l3 hπ_l32 hρ1
    have hleR := hineq.trans hRHS
    have hφ_nn : ∀ z, 0 ≤ φ z := (localEnergyCutoff_admissible hρ hρ1).2.2.2
    have hφ_le1 : ∀ z, φ z ≤ 1 := fun z ↦
      (mul_le_mul_of_nonneg_right spatialBump.le_one temporalBump.nonneg).trans
        (by rw [one_mul]; exact temporalBump.le_one)
    have ht1 : 0 ≤ ∫ x in Set.univ, ‖u (x, t)‖ ^ 2 * φ (x, t) :=
      setIntegral_nonneg MeasurableSet.univ fun x _ ↦ mul_nonneg (sq_nonneg _) (hφ_nn _)
    have ht2 : 0 ≤ ∫ z in Set.univ ×ˢ Ioo (-1) t, velGradNormSq (H z) * φ z :=
      setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Ioo) fun z _ ↦
        mul_nonneg (velGradNormSq_nonneg _) (hφ_nn _)
    have hu_int_φ : IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 2 * φ (x, t)) Set.univ volume :=
      hlp.norm.integrable_sq.mono'
        (((continuous_pow 2).comp_aestronglyMeasurable hlp.aestronglyMeasurable.norm).mul
          ((localEnergyCutoff_admissible hρ hρ1).1.continuous.comp
            (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hφ_nn _))]
          exact mul_le_of_le_one_right (sq_nonneg _) (hφ_le1 _))
    have hA_t : (∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2) ≤
        ∫ x in Set.univ, ‖u (x, t)‖ ^ 2 * φ (x, t) := by
      calc ∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2
          = ∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2 * φ (x, t) :=
            setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
              dsimp only [φ]; rw [localEnergyCutoff_eq_one_of_mem hρ hx ht, mul_one]
        _ ≤ ∫ x in Set.univ, ‖u (x, t)‖ ^ 2 * φ (x, t) :=
            setIntegral_mono_set hu_int_φ
              (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hφ_nn _))
              (subset_univ _).eventuallySubset
    have hH_t := hH_int.mono_set (prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl ht.2.le))
    have hH_int_t : IntegrableOn (fun z ↦ velGradNormSq (H z) * φ z)
        (Set.univ ×ˢ Ioo (-1) t) volume :=
      hH_t.mono'
        (hH_t.aestronglyMeasurable.mul
          (localEnergyCutoff_admissible hρ hρ1).1.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (velGradNormSq_nonneg _) (hφ_nn _))]
          exact mul_le_of_le_one_right (velGradNormSq_nonneg _) (hφ_le1 z))
    have hE_t :
        (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t, velGradNormSq (H z)) ≤
          ∫ z in Set.univ ×ˢ Ioo (-1) t, velGradNormSq (H z) * φ z := by
      have hsub_t :
          ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t ⊆ Set.univ ×ˢ Ioo (-1) t :=
        prod_mono (subset_univ _) (Ioo_subset_Ioo (by nlinarith) le_rfl)
      calc ∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t, velGradNormSq (H z)
          = ∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t,
              velGradNormSq (H z) * φ z :=
            setIntegral_congr_fun (measurableSet_ball.prod measurableSet_Ioo) fun z hz ↦ by
              have hφ1 : φ z = 1 :=
                localEnergyCutoff_eq_one_of_mem hρ hz.1 ⟨hz.2.1, hz.2.2.trans ht.2⟩
              rw [hφ1, mul_one]
        _ ≤ ∫ z in Set.univ ×ˢ Ioo (-1) t, velGradNormSq (H z) * φ z :=
            setIntegral_mono_set hH_int_t
              (Eventually.of_forall fun z ↦ mul_nonneg (velGradNormSq_nonneg _) (hφ_nn _))
              hsub_t.eventuallySubset
    exact ⟨by linarith, by linarith⟩
  -- Bound `A(ρ/2) ≤ 2 * ρ⁻¹ * R`.
  have hA_le : scaledEnergyA u (0, 0) (ρ / 2) ≤ 2 * ρ⁻¹ * R := by
    rw [scaledEnergyA_le_iff hρ2_pos (hasSliceL2BoundOn_origin_of_suitable hsw hρ2_pos hρ2_le1)]
    refine ⟨by positivity, ?_⟩
    rw [zero_sub]
    refine hae_good.mono fun t ht ↦ ?_
    calc (ρ / 2)⁻¹ * ∫ x in euclidBall 0 (ρ / 2), ‖u (x, t)‖ ^ 2
        ≤ (ρ / 2)⁻¹ * R := mul_le_mul_of_nonneg_left ht.1 (inv_nonneg.mpr hρ2_pos.le)
      _ = 2 * ρ⁻¹ * R := by field_simp [hρ.ne']
  -- Bound `E(ρ/2) ≤ ρ⁻¹ * R` via a sequence `t_n ↑ 0` in the full-measure set.
  have hE_le : scaledDirichletE u (0, 0) (ρ / 2) ≤ ρ⁻¹ * R := by
    have hex_seq : ∀ n : ℕ, ∃ t ∈ Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0,
        2 * (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) t,
          velGradNormSq (H z)) ≤ R := by
      intro n
      have hsub_n : Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0 ⊆ Ioo (-((ρ / 2) ^ 2)) 0 := by
        refine Ioo_subset_Ioo ?_ le_rfl
        have hpos : (0 : ℝ) < (ρ / 2) ^ 2 := sq_pos_of_pos hρ2_pos
        have hgt : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [neg_div, neg_le_neg_iff]
        exact div_le_self hpos.le hgt
      have hvol_pos : 0 < volume (Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by
          have hpos : (0 : ℝ) < (ρ / 2) ^ 2 := sq_pos_of_pos hρ2_pos
          have hd : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [neg_div, sub_neg_eq_add, zero_add]
          exact div_pos hpos hd)
      have hne : Filter.NeBot (ae (volume.restrict (Ioo (-((ρ / 2) ^ 2) / ((n : ℝ) + 2)) 0))) :=
        ae_neBot.mpr fun h0 ↦ hvol_pos.ne' (by
          simpa using congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) h0)
      have hae_n := (ae_restrict_of_ae_restrict_of_subset hsub_n hae_good).and
        (ae_restrict_mem measurableSet_Ioo)
      obtain ⟨t, ht_good, ht_mem⟩ := hae_n.exists
      exact ⟨t, ht_mem, ht_good.2⟩
    choose t_seq ht_mem ht_le using hex_seq
    have ht_tendsto : Tendsto t_seq atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ -((ρ / 2) ^ 2) / ((n : ℝ) + 2)) (h := fun _ ↦ (0 : ℝ)) ?_
        tendsto_const_nhds (fun n ↦ (ht_mem n).1.le) (fun n ↦ (ht_mem n).2.le)
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have hH_int_half : IntegrableOn (fun z ↦ velGradNormSq (H z))
        (unitParabolicCyl (ρ / 2)) volume :=
      hH_int.mono_set (unitParabolicCyl_subset_slab hρ2_pos.le hρ2_le1)
    have hlim : Tendsto
        (fun n ↦ ∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n),
          velGradNormSq (H z)) atTop
        (𝓝 (∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z))) := by
      have hrewrite : ∀ n,
          (∫ z in ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n),
            velGradNormSq (H z)) = ∫ z in unitParabolicCyl (ρ / 2),
          (ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n)).indicator
            (fun z ↦ velGradNormSq (H z)) z := fun n ↦ by
        rw [setIntegral_indicator (measurableSet_ball.prod measurableSet_Ioo),
          inter_eq_right.mpr (by
            rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub]
            exact prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (ht_mem n).2.le))]
      simp_rw [hrewrite]
      refine tendsto_integral_of_dominated_convergence (fun z ↦ velGradNormSq (H z))
        (fun n ↦ hH_int_half.aestronglyMeasurable.indicator
          (measurableSet_ball.prod measurableSet_Ioo))
        hH_int_half (fun n ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n)
          · rw [indicator_of_mem hz, Real.norm_of_nonneg (velGradNormSq_nonneg _)]
          · rw [indicator_of_notMem hz, norm_zero]; exact velGradNormSq_nonneg _)
        ((ae_restrict_mem (measurableSet_parabolicCyl _ _)).mono fun z hz ↦ ?_)
      rw [← unitParabolicCyl_def, mem_unitParabolicCyl_iff] at hz
      have hev : ∀ᶠ n in atTop, z.2 < t_seq n := ht_tendsto.eventually (Ioi_mem_nhds hz.2.2)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      have hmem : z ∈ ball (0 : Vec3) (ρ / 2) ×ˢ Ioo (-((ρ / 2) ^ 2)) (t_seq n) :=
        ⟨mem_ball_zero_iff.mpr hz.1, hz.2.1, hn⟩
      exact (indicator_of_mem hmem (fun z ↦ velGradNormSq (H z))).symm
    have h2E_le : 2 * (∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z)) ≤ R :=
      le_of_tendsto (hlim.const_mul 2) (Eventually.of_forall ht_le)
    have hE_eq : scaledDirichletE u (0, 0) (ρ / 2) =
        (ρ / 2)⁻¹ * ∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z) := by
      rw [unitParabolicCyl_def]
      exact scaledDirichletE_eq_of_hasWeakVelGradOn hH_int_half (by
        rw [zero_sub]
        exact hae_sl.mono fun _ ht ↦ ht.2.2.mono (subset_univ _))
    rw [hE_eq]
    calc (ρ / 2)⁻¹ * ∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z)
        = ρ⁻¹ * (2 * ∫ z in unitParabolicCyl (ρ / 2), velGradNormSq (H z)) := by
          field_simp [hρ.ne']
      _ ≤ ρ⁻¹ * R := mul_le_mul_of_nonneg_left h2E_le (inv_nonneg.mpr hρ.le)
  -- Combine `A(ρ/2) + E(ρ/2) ≤ 3 * ρ⁻¹ * R` and apply Hölder on `Q_ρ`.
  have hu_mQ := hu_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have hπ_mQ := hπ_m.mono_measure (Measure.restrict_mono hsubQ le_rfl)
  have h1 := (holder_norm_sq_unitParabolicCyl hρ hu_mQ hu_l3).2
  have h2 : ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3 = ρ ^ 2 * scaledL3VelC u (0, 0) ρ := by
    rw [scaledL3VelC_apply, ← unitParabolicCyl_def,
      mul_inv_cancel_left₀ (sq_pos_of_pos hρ).ne']
  have h3 := (holder_norm_mul_abs_unitParabolicCyl hρ hu_mQ hπ_mQ hu_l3 hπ_l32).2
  let M := max ((Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ)) (2 * Kx)
  have hM1 : (Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) ≤ M := le_max_left _ _
  have hM2 : Kx ≤ M := (by linarith [hKx.1] : Kx ≤ 2 * Kx).trans (le_max_right _ _)
  have hM3 : 2 * Kx ≤ M := le_max_right _ _
  have hρR : ρ⁻¹ * R ≤ M * (scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) +
      scaledL3VelC u (0, 0) ρ +
      scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) * scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by
    have hKx_nn := hKx.1.le; have hKt_nn := hKt.1.le
    have ht1 :
        ρ⁻¹ * ((Kt + Kx) * (ρ ^ 2)⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2) ≤
          M * scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) := by
      calc ρ⁻¹ * ((Kt + Kx) * (ρ ^ 2)⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 2)
          ≤ ρ⁻¹ * ((Kt + Kx) * (ρ ^ 2)⁻¹ *
              (volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) *
                ρ ^ 3 * scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
              (inv_nonneg.mpr hρ.le)
        _ = (Kt + Kx) * volume.real (ball (0 : Vec3) 1) ^ (1 / 3 : ℝ) *
              scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) := by field_simp [hρ.ne']
        _ ≤ M * scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hM1 (Real.rpow_nonneg (scaledL3VelC_nonneg _ _ _) _)
    have ht2 : ρ⁻¹ * (Kx * ρ⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) ≤
        M * scaledL3VelC u (0, 0) ρ := by
      rw [h2, show ρ⁻¹ * (Kx * ρ⁻¹ * (ρ ^ 2 * scaledL3VelC u (0, 0) ρ)) =
        Kx * scaledL3VelC u (0, 0) ρ by field_simp [hρ.ne']]
      exact mul_le_mul_of_nonneg_right hM2 (scaledL3VelC_nonneg _ _ _)
    have ht3 : ρ⁻¹ * (2 * Kx * ρ⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|) ≤
        M * (scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
          scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by
      calc ρ⁻¹ * (2 * Kx * ρ⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ * |π z|)
          ≤ ρ⁻¹ * (2 * Kx * ρ⁻¹ * (ρ ^ 2 * scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
              scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
              (inv_nonneg.mpr hρ.le)
        _ = 2 * Kx * (scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
              scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by field_simp [hρ.ne']
        _ ≤ M * (scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
              scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hM3
              (mul_nonneg (Real.rpow_nonneg (scaledL3VelC_nonneg _ _ _) _)
                (Real.rpow_nonneg (scaledPressureD_nonneg _ _ _) _))
    dsimp only [R]; linarith
  calc scaledEnergyA u (0, 0) (ρ / 2) + scaledDirichletE u (0, 0) (ρ / 2)
      ≤ 3 * (ρ⁻¹ * R) := by linarith
    _ ≤ localEnergyConst * (scaledL3VelC u (0, 0) ρ ^ (2 / 3 : ℝ) + scaledL3VelC u (0, 0) ρ +
          scaledL3VelC u (0, 0) ρ ^ (1 / 3 : ℝ) *
            scaledPressureD π (0, 0) ρ ^ (2 / 3 : ℝ)) := by
        rw [show localEnergyConst = 3 * M from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left hρR (by norm_num)

/-! ### Quartic Gagliardo–Nirenberg slice upper bound and `C(u; ρ)` estimate -/

/-- Explicit measurable slice upper bound
$g_\rho(t) = 2 B^2 (2 \rho^{-1} A(u; 2\rho) + \int_{B_{2\rho}} \|\nabla u\|^2\,dx)$
for $\int_{B_\rho} \|u(x, t)\|^4\,dx$. -/
@[expose] def gagliardoSliceBound (u : Spacetime3 → Vec3) (H : Spacetime3 → VelGrad3)
    (B ρ t : ℝ) : ℝ :=
  2 * B ^ 2 * (2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ) +
    ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))

/-- Formula for `gagliardoSliceBound`. -/
@[simp] theorem gagliardoSliceBound_apply (u : Spacetime3 → Vec3) (H : Spacetime3 → VelGrad3)
    (B ρ t : ℝ) :
    gagliardoSliceBound u H B ρ t = 2 * B ^ 2 * (2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ) +
      ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) := rfl

private lemma volume_restrict_unitParabolicCyl_eq_prod (r : ℝ) :
    (volume : Measure Spacetime3).restrict (unitParabolicCyl r) =
      (volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0)) := by
  rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
    Measure.prod_restrict]

private lemma integrable_prod_of_integrableOn_unitParabolicCyl {f : Spacetime3 → ℝ} {r : ℝ}
    (hf : IntegrableOn f (unitParabolicCyl r) volume) :
    Integrable f ((volume.restrict (ball (0 : Vec3) r)).prod
      (volume.restrict (Ioo (-(r ^ 2)) 0))) := by
  rwa [IntegrableOn, volume_restrict_unitParabolicCyl_eq_prod] at hf

/-- Nonnegativity of `gagliardoSliceBound` for $\rho > 0$. -/
theorem gagliardoSliceBound_nonneg (u : Spacetime3 → Vec3) (H : Spacetime3 → VelGrad3)
    (B : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    0 ≤ gagliardoSliceBound u H B ρ t := by
  rw [gagliardoSliceBound_apply]
  have hA := scaledEnergyA_nonneg u (0, 0) (by positivity : 0 ≤ 2 * ρ)
  have hG : 0 ≤ ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)) :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ velGradNormSq_nonneg _
  positivity

/-- Integrability of `gagliardoSliceBound u H B ρ` on $(-(2\rho)^2, 0)$. -/
theorem integrableOn_gagliardoSliceBound (u : Spacetime3 → Vec3) {H : Spacetime3 → VelGrad3}
    (B : ℝ) {ρ : ℝ}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (unitParabolicCyl (2 * ρ)) volume) :
    IntegrableOn (gagliardoSliceBound u H B ρ) (Ioo (-((2 * ρ) ^ 2)) 0) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-((2 * ρ) ^ 2)) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hH_prod := integrable_prod_of_integrableOn_unitParabolicCyl hH_int
  exact ((integrable_const _).add hH_prod.integral_prod_right).const_mul (2 * B ^ 2)

/-- Integral bound for `gagliardoSliceBound u H B ρ` over $(-s^2, 0)$ ($0 < s \le \rho$,
$2\rho \le 1$). -/
theorem setIntegral_gagliardoSliceBound_le {u : Spacetime3 → Vec3} {H : Spacetime3 → VelGrad3}
    (B : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hsρ : s ≤ ρ)
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (unitParabolicCyl (2 * ρ)) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (-((2 * ρ) ^ 2)) 0),
      HasWeakVelGradOn (euclidBall 0 (2 * ρ)) (fun x ↦ u (x, t)) (fun x ↦ H (x, t))) :
    (∫ t in Ioo (-(s ^ 2)) 0, gagliardoSliceBound u H B ρ t) ≤
      4 * B ^ 2 * ρ * (scaledEnergyA u (0, 0) (2 * ρ) + scaledDirichletE u (0, 0) (2 * ρ)) := by
  have hH_prod := integrable_prod_of_integrableOn_unitParabolicCyl hH_int
  have hsubI : Ioo (-(s ^ 2)) 0 ⊆ Ioo (-(ρ ^ 2)) 0 :=
    Ioo_subset_Ioo (neg_le_neg (pow_le_pow_left₀ hs.le hsρ 2)) le_rfl
  have hsubI2 : Ioo (-(ρ ^ 2)) 0 ⊆ Ioo (-((2 * ρ) ^ 2)) 0 :=
    Ioo_subset_Ioo (by nlinarith) le_rfl
  have hint_g := integrableOn_gagliardoSliceBound u B hH_int
  have hstep1 : (∫ t in Ioo (-(s ^ 2)) 0, gagliardoSliceBound u H B ρ t) ≤
      ∫ t in Ioo (-(ρ ^ 2)) 0, gagliardoSliceBound u H B ρ t :=
    setIntegral_mono_set (hint_g.mono_set hsubI2)
      (Eventually.of_forall (gagliardoSliceBound_nonneg u H B hρ)) hsubI.eventuallySubset
  have hE2 : ∫ t in Ioo (-((2 * ρ) ^ 2)) 0,
      (∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) =
      2 * ρ * scaledDirichletE u (0, 0) (2 * ρ) := by
    have h1 := integral_prod_symm (fun z ↦ velGradNormSq (H z)) hH_prod
    have h2 := scaledDirichletE_eq_of_hasWeakVelGradOn (u := u) (G := H) (z₀ := (0, 0))
      (r := 2 * ρ) (by rwa [← unitParabolicCyl_def]) (by rwa [zero_sub])
    rw [← unitParabolicCyl_def] at h2
    rw [← h1, ← volume_restrict_unitParabolicCyl_eq_prod, h2,
      mul_inv_cancel_left₀ (by positivity)]
  have hG_sub : (∫ t in Ioo (-(ρ ^ 2)) 0,
      ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) ≤
      2 * ρ * scaledDirichletE u (0, 0) (2 * ρ) := by
    rw [← hE2]
    exact setIntegral_mono_set hH_prod.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ velGradNormSq_nonneg _)
      hsubI2.eventuallySubset
  have : IsFiniteMeasure (volume.restrict (Ioo (-(ρ ^ 2)) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hvol_I : volume.real (Ioo (-(ρ ^ 2)) 0) = ρ ^ 2 := by
    rw [Measure.real, Real.volume_Ioo, sub_neg_eq_add, zero_add,
      ENNReal.toReal_ofReal (sq_nonneg ρ)]
  calc ∫ t in Ioo (-(s ^ 2)) 0, gagliardoSliceBound u H B ρ t
      ≤ ∫ t in Ioo (-(ρ ^ 2)) 0, gagliardoSliceBound u H B ρ t := hstep1
    _ = 2 * B ^ 2 * (ρ ^ 2 * (2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ)) +
          ∫ t in Ioo (-(ρ ^ 2)) 0,
            ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) := by
        simp_rw [gagliardoSliceBound_apply]
        have hG_int_ρ : Integrable
            (fun t ↦ ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))
            (volume.restrict (Ioo (-(ρ ^ 2)) 0)) :=
          IntegrableOn.mono_set hH_prod.integral_prod_right hsubI2
        rw [integral_const_mul, integral_add (integrable_const _) hG_int_ρ,
          setIntegral_const, hvol_I, smul_eq_mul]
    _ ≤ 2 * B ^ 2 * (ρ ^ 2 * (2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ)) +
          2 * ρ * scaledDirichletE u (0, 0) (2 * ρ)) := by
        gcongr
    _ = 4 * B ^ 2 * ρ *
          (scaledEnergyA u (0, 0) (2 * ρ) + scaledDirichletE u (0, 0) (2 * ρ)) := by
        field_simp [hρ.ne']; ring

/-- Almost-everywhere quartic slice bound on $B_\rho$ controlled by `gagliardoSliceBound`. -/
theorem ae_setIntegral_ball_norm_pow_four_le_gagliardoSliceBound
    {u : Spacetime3 → Vec3} {H : Spacetime3 → VelGrad3} {B ρ : ℝ}
    (hρ : 0 < ρ) (h2ρ1 : 2 * ρ ≤ 1)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u)
    (hbdd : HasSliceL2BoundOn u (0, 0) (2 * ρ))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (unitParabolicCyl (2 * ρ)) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (-((2 * ρ) ^ 2)) 0),
      HasWeakVelGradOn (euclidBall 0 (2 * ρ)) (fun x ↦ u (x, t)) (fun x ↦ H (x, t))) :
    ∀ᵐ t ∂volume.restrict (Ioo (-((2 * ρ) ^ 2)) 0),
      IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ 4) (ball (0 : Vec3) ρ) volume ∧
        (∫ x in ball (0 : Vec3) ρ, ‖u (x, t)‖ ^ 4) ≤ gagliardoSliceBound u H B ρ t := by
  have hH_prod := integrable_prod_of_integrableOn_unitParabolicCyl hH_int
  have hH_slice := ((integrable_prod_iff' hH_prod.aestronglyMeasurable).mp hH_prod).1
  have hA_ae := ae_setIntegral_ball_norm_sq_le_scaledEnergyA (by positivity : 0 < 2 * ρ) hbdd
  rw [zero_sub] at hA_ae
  have hB_ae := ae_restrict_of_ae_restrict_of_subset
    (Ioo_neg_sq_subset_Ioo_neg_one (by positivity : 0 ≤ 2 * ρ) h2ρ1)
    (hasLocalL4GagliardoBoundOn_iff.mp hB).2
  refine ((hB_ae.and (hw.and hH_slice)).and hA_ae).mono
    fun t ⟨⟨htB, hwt, hHt⟩, hlp_u, hAu⟩ ↦ ?_
  obtain ⟨hu4_int, hu4_le⟩ := htB 0 hρ (fun x ↦ H (x, t)) hwt hlp_u.norm.integrable_sq
    (by rwa [euclidBall_def])
  rw [euclidBall_def] at hu4_int hu4_le hAu
  refine ⟨hu4_int, hu4_le.trans ?_⟩
  have hI2_nn : 0 ≤ ∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hIG_nn : 0 ≤ ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)) :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ velGradNormSq_nonneg _
  have hsq2 : (ρ⁻¹ * √(∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) +
      √(∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))) ^ 2 ≤
      2 * ((ρ⁻¹) ^ 2 * (∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) +
        ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) := by
    have hxy : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    calc (ρ⁻¹ * √(∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) +
            √(∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))) ^ 2
        ≤ 2 * ((ρ⁻¹ * √(∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2)) ^ 2 +
            (√(∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))) ^ 2) := hxy _ _
      _ = 2 * ((ρ⁻¹) ^ 2 * (∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) +
            ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) := by
          rw [mul_pow, Real.sq_sqrt hI2_nn, Real.sq_sqrt hIG_nn]
  have hAu' : (ρ⁻¹) ^ 2 * (∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) ≤
      2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ) := by
    calc (ρ⁻¹) ^ 2 * (∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2)
        ≤ (ρ⁻¹) ^ 2 * (2 * ρ * scaledEnergyA u (0, 0) (2 * ρ)) :=
          mul_le_mul_of_nonneg_left hAu (sq_nonneg _)
      _ = 2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ) := by field_simp [hρ.ne']
  rw [gagliardoSliceBound_apply]
  calc B ^ 2 * (ρ⁻¹ * √(∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) +
          √(∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))) ^ 2
      ≤ B ^ 2 * (2 * ((ρ⁻¹) ^ 2 * (∫ x in ball (0 : Vec3) (2 * ρ), ‖u (x, t)‖ ^ 2) +
          ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t)))) :=
        mul_le_mul_of_nonneg_left hsq2 (sq_nonneg B)
    _ ≤ 2 * B ^ 2 * (2 * ρ⁻¹ * scaledEnergyA u (0, 0) (2 * ρ) +
          ∫ x in ball (0 : Vec3) (2 * ρ), velGradNormSq (H (x, t))) := by
        nlinarith [sq_nonneg B]

/-- Universal constant in the quartic Gagliardo–Nirenberg `C`-bound
`scaledL3VelC_le_of_gagliardo`. -/
def l4GagliardoVelConst : ℝ :=
  (4 : ℝ) ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ)

/-- Positivity of `l4GagliardoVelConst`. -/
theorem l4GagliardoVelConst_pos : 0 < l4GagliardoVelConst := by
  dsimp only [l4GagliardoVelConst]
  have hvol := volume_real_unitBall_pos
  positivity

/-- Hölder `(4/3, 4)` bound for a nonnegative integrable function $g$ on a finite-measure space. -/
theorem integral_rpow_three_fourths_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) :
    Integrable (fun x ↦ g x ^ (3 / 4 : ℝ)) μ ∧
      (∫ x, g x ^ (3 / 4 : ℝ) ∂μ) ≤
        (∫ x, g x ∂μ) ^ (3 / 4 : ℝ) * (μ.real Set.univ) ^ (1 / 4 : ℝ) := by
  have hpq : Real.HolderConjugate (4 / 3 : ℝ) 4 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hg_mem : MemLp (fun x ↦ g x ^ (3 / 4 : ℝ)) (ENNReal.ofReal (4 / 3)) μ :=
    (integrable_norm_rpow_iff
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).comp_aestronglyMeasurable
        hg_int.aestronglyMeasurable) (by norm_num) ENNReal.ofReal_ne_top).1 (by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn _) _),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3),
        ← Real.rpow_mul (hg_nn _), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
        Real.rpow_one] using hg_int)
  refine ⟨hg_mem.integrable (by rw [ENNReal.one_le_ofReal]; norm_num), ?_⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) _)
    (Eventually.of_forall fun _ ↦ zero_le_one) hg_mem (memLp_const 1)
  simpa only [mul_one, ← Real.rpow_mul (hg_nn _), show (3 / 4 : ℝ) * (4 / 3) = 1 by norm_num,
    Real.rpow_one, Real.one_rpow, integral_const, smul_eq_mul,
    show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] using hhold

/-- Scale-invariant $L^3$ velocity estimate from `HasLocalL4GagliardoBoundOn (-1) 0 B u`:
for every $0 < \rho \le 1/2$,
$C(u; (0, 0), \rho) \le c_2 B^{3/2} (A(u; (0, 0), 2\rho) + E(u; (0, 0), 2\rho))^{3/4}$. -/
theorem scaledL3VelC_le_of_gagliardo {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    {B ρ : ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u) (hρ : 0 < ρ) (h2ρ1 : 2 * ρ ≤ 1) :
    scaledL3VelC u (0, 0) ρ ≤ l4GagliardoVelConst * B ^ (3 / 2 : ℝ) *
      (scaledEnergyA u (0, 0) (2 * ρ) + scaledDirichletE u (0, 0) (2 * ρ)) ^ (3 / 4 : ℝ) := by
  have hB_nn : 0 ≤ B := (hasLocalL4GagliardoBoundOn_iff.mp hB).1
  obtain ⟨_, _, _, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have h2ρ_pos : 0 < 2 * ρ := by positivity
  have hH_int2 : IntegrableOn (fun z ↦ velGradNormSq (H z)) (unitParabolicCyl (2 * ρ)) volume :=
    hH_int.mono_set (unitParabolicCyl_subset_slab h2ρ_pos.le h2ρ1)
  have hw2 : ∀ᵐ t ∂volume.restrict (Ioo (-((2 * ρ) ^ 2)) 0),
      HasWeakVelGradOn (euclidBall 0 (2 * ρ)) (fun x ↦ u (x, t)) (fun x ↦ H (x, t)) :=
    (ae_restrict_of_ae_restrict_of_subset (Ioo_neg_sq_subset_Ioo_neg_one h2ρ_pos.le h2ρ1)
      hslice).mono fun _ ht ↦ ht.2.2.mono (subset_univ _)
  have hae4 := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo (by nlinarith : -((2 * ρ) ^ 2) ≤ -(ρ ^ 2)) le_rfl)
    (ae_setIntegral_ball_norm_pow_four_le_gagliardoSliceBound hρ h2ρ1 hB
      (hasSliceL2BoundOn_origin_of_suitable hsw h2ρ_pos h2ρ1) hH_int2 hw2)
  have hu_l3 := integrableOn_unitParabolicCyl_norm_pow_three_of_suitable hsw hρ (by linarith)
  have hprod : (volume : Measure Spacetime3).restrict (unitParabolicCyl ρ) =
      (volume.restrict (ball (0 : Vec3) ρ)).prod (volume.restrict (Ioo (-(ρ ^ 2)) 0)) := by
    rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
      Measure.prod_restrict]
  have hu3_prod : Integrable (fun z ↦ ‖u z‖ ^ 3)
      ((volume.restrict (ball (0 : Vec3) ρ)).prod (volume.restrict (Ioo (-(ρ ^ 2)) 0))) := by
    rwa [IntegrableOn, hprod] at hu_l3
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (-(ρ ^ 2)) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg_int : IntegrableOn (gagliardoSliceBound u H B ρ) (Ioo (-(ρ ^ 2)) 0) volume :=
    (integrableOn_gagliardoSliceBound u B hH_int2).mono_set (Ioo_subset_Ioo (by nlinarith) le_rfl)
  obtain ⟨hg34_int, hg34_le⟩ := integral_rpow_three_fourths_le
    (gagliardoSliceBound_nonneg u H B hρ) hg_int
  have hslice_le : ∀ᵐ t ∂volume.restrict (Ioo (-(ρ ^ 2)) 0),
      (∫ x in ball (0 : Vec3) ρ, ‖u (x, t)‖ ^ 3) ≤
        volume.real (ball (0 : Vec3) ρ) ^ (1 / 4 : ℝ) *
          gagliardoSliceBound u H B ρ t ^ (3 / 4 : ℝ) := by
    refine hae4.mono fun t ⟨hu4_int, hu4_le⟩ ↦ ?_
    have hsp := (integral_rpow_three_fourths_le (fun x ↦ pow_nonneg (norm_nonneg (u (x, t))) 4)
      hu4_int).2
    have hpow : (fun x ↦ (‖u (x, t)‖ ^ 4) ^ (3 / 4 : ℝ)) = fun x ↦ ‖u (x, t)‖ ^ 3 :=
      funext fun x ↦ by
        rw [← Real.rpow_natCast ‖u (x, t)‖ 4, ← Real.rpow_mul (norm_nonneg _),
          show (4 : ℕ) * (3 / 4 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hpow, Measure.real, Measure.restrict_apply_univ, ← Measure.real] at hsp
    exact hsp.trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun _ _ ↦
        pow_nonneg (norm_nonneg _) 4) hu4_le (by norm_num))
      (Real.rpow_nonneg measureReal_nonneg _)).trans_eq (mul_comm _ _))
  have hI3_le : (∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3) ≤
      volume.real (ball (0 : Vec3) ρ) ^ (1 / 4 : ℝ) *
        (∫ t in Ioo (-(ρ ^ 2)) 0, gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ) *
        volume.real (Ioo (-(ρ ^ 2)) 0) ^ (1 / 4 : ℝ) := by
    calc ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3
        = ∫ t in Ioo (-(ρ ^ 2)) 0, ∫ x in ball (0 : Vec3) ρ, ‖u (x, t)‖ ^ 3 := by
          rw [hprod]; exact integral_prod_symm _ hu3_prod
      _ ≤ ∫ t in Ioo (-(ρ ^ 2)) 0,
            volume.real (ball (0 : Vec3) ρ) ^ (1 / 4 : ℝ) *
              gagliardoSliceBound u H B ρ t ^ (3 / 4 : ℝ) :=
          integral_mono_ae hu3_prod.integral_prod_right (hg34_int.const_mul _) hslice_le
      _ = volume.real (ball (0 : Vec3) ρ) ^ (1 / 4 : ℝ) *
            ∫ t in Ioo (-(ρ ^ 2)) 0, gagliardoSliceBound u H B ρ t ^ (3 / 4 : ℝ) :=
          integral_const_mul _ _
      _ ≤ volume.real (ball (0 : Vec3) ρ) ^ (1 / 4 : ℝ) *
            ((∫ t in Ioo (-(ρ ^ 2)) 0, gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ) *
              volume.real (Ioo (-(ρ ^ 2)) 0) ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg measureReal_nonneg _)
          simpa only [Measure.real, Measure.restrict_apply_univ] using hg34_le
      _ = _ := by ring
  have hg_sum := setIntegral_gagliardoSliceBound_le B hρ hρ le_rfl hH_int2 hw2
  have hg_int_nn : 0 ≤ ∫ t in Ioo (-(ρ ^ 2)) 0, gagliardoSliceBound u H B ρ t :=
    setIntegral_nonneg measurableSet_Ioo fun t _ ↦ gagliardoSliceBound_nonneg u H B hρ t
  have hAE_nn : 0 ≤ scaledEnergyA u (0, 0) (2 * ρ) + scaledDirichletE u (0, 0) (2 * ρ) :=
    add_nonneg (scaledEnergyA_nonneg u (0, 0) h2ρ_pos.le)
      (scaledDirichletE_nonneg u (0, 0) h2ρ_pos.le)
  have hvol_I : volume.real (Ioo (-(ρ ^ 2)) 0) = ρ ^ 2 := by
    rw [Measure.real, Real.volume_Ioo, sub_neg_eq_add, zero_add,
      ENNReal.toReal_ofReal (sq_nonneg ρ)]
  rw [scaledL3VelC_apply, ← unitParabolicCyl_def]
  let AE := scaledEnergyA u (0, 0) (2 * ρ) + scaledDirichletE u (0, 0) (2 * ρ)
  have hρ3 : (ρ ^ 3) ^ (1 / 4 : ℝ) = ρ ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ.le]; norm_num
  have hρ2 : (ρ ^ 2) ^ (1 / 4 : ℝ) = ρ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; norm_num
  have hB2 : (B ^ 2) ^ (3 / 4 : ℝ) = B ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_nn]; norm_num
  have hρ_id :
      (ρ ^ 2)⁻¹ * (ρ ^ (3 / 4 : ℝ) * ρ ^ (3 / 4 : ℝ) * ρ ^ (1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ,
      show (3 / 4 : ℝ) + 3 / 4 + 1 / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast, inv_mul_cancel₀ (sq_pos_of_pos hρ).ne']
  calc (ρ ^ 2)⁻¹ * ∫ z in unitParabolicCyl ρ, ‖u z‖ ^ 3
      ≤ (ρ ^ 2)⁻¹ * (volume.real (ball (0 : Vec3) ρ) ^ (1 / 4 : ℝ) *
          (4 * B ^ 2 * ρ * AE) ^ (3 / 4 : ℝ) *
          volume.real (Ioo (-(ρ ^ 2)) 0) ^ (1 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (hI3_le.trans ?_) (by positivity)
        gcongr
    _ = l4GagliardoVelConst * B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by
        rw [volume_real_ball_vec3 hρ.le, hvol_I,
          Real.mul_rpow (pow_nonneg hρ.le 3) measureReal_nonneg,
          Real.mul_rpow (by positivity : 0 ≤ 4 * B ^ 2 * ρ) hAE_nn,
          Real.mul_rpow (by positivity : 0 ≤ 4 * B ^ 2) hρ.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg B), hρ3, hρ2, hB2]
        dsimp only [l4GagliardoVelConst]
        calc (ρ ^ 2)⁻¹ * (ρ ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) *
              ((4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) *
                ρ ^ (3 / 4 : ℝ) * AE ^ (3 / 4 : ℝ)) *
              ρ ^ (1 / 2 : ℝ))
            = ((ρ ^ 2)⁻¹ * (ρ ^ (3 / 4 : ℝ) * ρ ^ (3 / 4 : ℝ) * ρ ^ (1 / 2 : ℝ))) *
              ((4 : ℝ) ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) *
                B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ)) := by ring
          _ = _ := by rw [hρ_id, one_mul]

end IncompressibleNavierStokes
end
