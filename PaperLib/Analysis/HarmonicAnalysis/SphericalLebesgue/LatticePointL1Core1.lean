module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore1
public import PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichletCore2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

/-!
# Lattice-Point Sphere Averaging and `L¹` Bounds for Spherical Dirichlet Kernels

This module establishes sharp two-sided bounds of order `R ^ ((d - 1) / 2)` for the `L¹(𝕋^d)`
norm (Lebesgue constant) of the `d`-dimensional spherical Dirichlet kernel
`D_R(x) = ∑_{‖k‖ ≤ R} e^{2π i ⟨k, x⟩}` for every dimension `d ≥ 2`:

1. **Upper bound (`sphericalLebesgueConstant_le`)**: Splitting `D_R = S_{R,1} + (D_R - S_{R,1})`
   using the Gaussian-smoothed Dirichlet kernel `S_{R,1}` at scale `σ = 1`, we control
   `‖D_R - S_{R,1}‖_{L²(𝕋^d)} ≲ R^{(d-1)/2}` via Parseval's identity, Gaussian tail decay, and
   lattice-shell counting, while controlling `‖S_{R,1}‖_{L¹(𝕋^d)} ≲ R^{(d-1)/2}` via Poisson
   summation and the `O(t^{-1/2})` Bessel decay bound.
2. **Lower bound (`sphericalLebesgueConstant_ge`)**: Restricting to a small centered ball
   `B_ε(0) ⊆ [-1/2, 1/2]^d`, the `m = 0` Hankel main term contributes `≳ ε^{(d-1)/2} R^{(d-1)/2}`
   via radial integration and `|cos θ| ≥ cos² θ`, whereas the `m ≠ 0` Poisson tail contributes
   `≲ ε^d R^{(d-1)/2}` and the `L²` smoothing discrepancy contributes `≲ ε^{d/2} R^{(d-1)/2}`
   by Cauchy–Schwarz. Since `(d - 1) / 2 < d / 2 < d`, choosing `ε = ε(d)` sufficiently small
   yields `‖D_R‖_{L¹(𝕋^d)} ≥ c_d R^{(d-1)/2}` for all `R ≥ 1`.
3. **Two-sided asymptotic order and divergence** (`sphericalLebesgueConstant_asymp`,
   `tendsto_sphericalLebesgueConstant_atTop`).
-/

@[expose] public section

namespace PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1

open MeasureTheory Filter Topology Real
open PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.BesselDirichlet

/-! ### Core Definitions -/

/-- The centered unit cube `[-1/2, 1/2]^d` in `ℝ^d`, serving as a fundamental domain
for the `d`-torus `𝕋^d = ℝ^d / ℤ^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}

/-- The volume `ω_d = π^{d/2} / Γ(d/2 + 1)` of the Euclidean unit ball in `ℝ^d`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- The finite set of integer lattice points `k ∈ ℤ^d` lying in the closed spherical shell
`r₁ ≤ ‖k‖ ≤ r₂`. -/
noncomputable def latticeShell (d : ℕ) (r₁ r₂ : ℝ) : Finset (Fin d → ℤ) :=
  (latticeBall d r₂).filter (fun k => r₁ ≤ ‖latticePoint k‖)

/-- The `L¹(𝕋^d)` norm (Lebesgue constant) of the `d`-dimensional spherical Dirichlet kernel
of radius `R`, computed over the centered fundamental domain `[-1/2, 1/2]^d`. -/
noncomputable def sphericalLebesgueConstant (d : ℕ) (R : ℝ) : ℝ :=
  ∫ x in unitCube d, ‖sphericalDirichletKernel d R x‖

/-- The Gaussian-smoothed spherical Dirichlet kernel (with smoothing width `σ = 1`). -/
noncomputable def smoothedDirichletKernel (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' k : Fin d → ℤ,
    (smoothedBallIndicator d R 1 (latticePoint k) : ℂ) *
      (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)

/-- The non-zero lattice translate sum (`m ≠ 0`) in the Poisson summation representation
of `smoothedDirichletKernel d R`. -/
noncomputable def poissonTailKernel (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' m : {m : Fin d → ℤ // m ≠ 0},
    ballFourierKernel d R (x + latticePoint m.1) *
      Real.exp (-Real.pi * ‖x + latticePoint m.1‖ ^ 2)

/-! ### Elementary Geometric Facts -/

/-- The volume of the Euclidean unit ball in `ℝ^d` is strictly positive. -/
lemma unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Every closed ball of radius `r ≤ 1 / 2` centered at the origin lies inside the centered
unit cube `[-1/2, 1/2]^d`. -/
lemma closedBall_subset_unitCube (d : ℕ) {r : ℝ} (hr : r ≤ 1 / 2) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ unitCube d := by
  intro x hx i
  have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hcoord : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hle : |x i| ≤ 1 / 2 := hcoord.trans (hnorm.trans hr)
  rw [abs_le] at hle
  exact ⟨by linarith [hle.1], hle.2⟩

/-! ### Section 1: Unit Cube Measure, Radial Integration, and Fourier Orthogonality -/

/-- The centered unit cube `[-1/2, 1/2]^d` has Lebesgue measure `1`. -/
lemma volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpre : unitCube d = e ⁻¹' Set.univ.pi (fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [hpre, hmp.measure_preimage_emb e.measurableEmbedding]
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi (fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2))) = 1
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc]
  norm_num

/-- Radial integration over a closed spherical annulus `a ≤ ‖x‖ ≤ b` in `ℝ^d` (`d ≥ 1`). -/
lemma integral_radial_annulus (d : ℕ) (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, g ‖x‖ =
      (d : ℝ) * unitBallVol d * ∫ r in a..b, r ^ (d - 1) * g r := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 b
  set μ : Measure ℝ := Measure.map (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) (volume.restrict B)
  set w : ℝ → ℝ := Set.indicator (Set.Ioi 0) (fun r => (d : ℝ) * unitBallVol d * r ^ (d - 1))
  set ν : Measure ℝ := (volume.restrict (Set.Iic b)).withDensity (fun r => ENNReal.ofReal (w r))
  have hw_meas : Measurable w :=
    (by fun_prop : Measurable fun r : ℝ => (d : ℝ) * unitBallVol d * r ^ (d - 1)).indicator
      measurableSet_Ioi
  have hball_eq : ∀ s : ℝ,
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) s) =
        ∫⁻ r in Set.Iic s, ENNReal.ofReal (w r) := by
    intro s
    rcases le_or_gt s 0 with hs | hs
    · have hd0 : d ≠ 0 := by omega
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
        ENNReal.ofReal_eq_zero.mpr hs, zero_pow hd0, zero_mul]
      symm
      rw [lintegral_eq_zero_iff hw_meas.ennreal_ofReal]
      filter_upwards [ae_restrict_mem measurableSet_Iic] with r hr
      have hnr : r ∉ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi, not_lt]; exact hr.trans hs
      simp [w, hnr]
    · rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
      have hball : ENNReal.ofReal s ^ d *
          ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) =
          ENNReal.ofReal (s ^ d * unitBallVol d) := by
        unfold unitBallVol
        rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul (by positivity)]
      rw [hball]
      have hset : ∫⁻ r in Set.Iic s, ENNReal.ofReal (w r) =
          ∫⁻ r in Set.Ioc 0 s, ENNReal.ofReal ((d : ℝ) * unitBallVol d * r ^ (d - 1)) := by
        rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
        congr 1; ext r
        by_cases hr1 : r ≤ s <;> by_cases hr2 : 0 < r <;> simp [w, hr1, hr2]
      rw [hset]
      have hint : IntegrableOn (fun r : ℝ => (d : ℝ) * unitBallVol d * r ^ (d - 1))
          (Set.Ioc 0 s) volume :=
        (by fun_prop : Continuous fun r : ℝ => (d : ℝ) * unitBallVol d * r ^ (d - 1)
          ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hnonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioc 0 s)),
          0 ≤ (d : ℝ) * unitBallVol d * r ^ (d - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hvol := unitBallVol_pos d
        have hr0 : 0 ≤ r := hr.1.le
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
        ← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul,
        integral_pow]
      have hd1 : d - 1 + 1 = d := by omega
      have hd1' : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
        rw [Nat.cast_sub hd]; push_cast; ring
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      congr 1
      rw [hd1, hd1', zero_pow (by omega : d ≠ 0), sub_zero]
      field_simp [hd0]
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.map_apply continuous_norm.measurable MeasurableSet.univ]
    simp [B, measure_closedBall_lt_top]⟩
  have hμν : μ = ν := by
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic,
      Measure.restrict_apply (continuous_norm.measurable measurableSet_Iic),
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) ⁻¹' Set.Iic t ∩ B =
        Metric.closedBall 0 (min t b) := by
      ext y; simp [B, Metric.mem_closedBall, dist_zero_right]
    have hIic_inter : Set.Iic t ∩ Set.Iic b = Set.Iic (min t b) := Set.Iic_inter_Iic
    rw [hpre, hIic_inter, hball_eq]
  set g' : ℝ → ℝ := Set.indicator (Set.Icc a b) g
  have hg'_meas : AEStronglyMeasurable g' μ :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hg.aestronglyMeasurable measurableSet_Icc)
  have hpre_ann : (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) ⁻¹' Set.Icc a b =
      {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := rfl
  have hsub_B : {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} ⊆ B := by
    intro x hx; simp [B, Metric.mem_closedBall, dist_zero_right, hx.2]
  have hlhs : ∫ x in {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, g ‖x‖ =
      ∫ y in Set.Icc a b, g' y ∂μ := by
    rw [setIntegral_map measurableSet_Icc hg'_meas continuous_norm.aemeasurable,
      Measure.restrict_restrict (continuous_norm.measurable measurableSet_Icc),
      hpre_ann, Set.inter_eq_left.mpr hsub_B]
    refine setIntegral_congr_fun (continuous_norm.measurable measurableSet_Icc) (fun x hx => ?_)
    have hx' : ‖x‖ ∈ Set.Icc a b := hx
    simp only [g', Set.indicator_of_mem hx']
  rw [hlhs, hμν, restrict_withDensity measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Iic_self),
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∫ r in Set.Icc a b, (ENNReal.ofReal (w r)).toReal • g' r =
      ∫ r in Set.Icc a b, ((d : ℝ) * unitBallVol d) * (r ^ (d - 1) * g r) := by
    refine setIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hvol := unitBallVol_pos d
    have hw_eq : w r = (d : ℝ) * unitBallVol d * r ^ (d - 1) := by
      simp [w, Set.indicator_of_mem (Set.mem_Ioi.mpr hr0)]
    have hw_nonneg : 0 ≤ w r := by rw [hw_eq]; positivity
    rw [smul_eq_mul, ENNReal.toReal_ofReal hw_nonneg, hw_eq]
    simp only [g', Set.indicator_of_mem hr]
    ring
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul]

/-- Radial integration of a nonnegative measurable function over all of `ℝ^d` (`d ≥ 1`). -/
lemma integral_radial_univ (d : ℕ) (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (_hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_int : IntegrableOn (fun r : ℝ => r ^ (d - 1) * g r) (Set.Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => g ‖x‖) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), g ‖x‖ =
        (d : ℝ) * unitBallVol d * ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * g r := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let μ : Measure ℝ := Measure.map (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) volume
  let f : ℝ → ℝ := fun r => (d : ℝ) * unitBallVol d * r ^ (d - 1)
  let ν : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (f r))
  have hf_meas : Measurable f := by fun_prop
  have hμ_Iic : ∀ r : ℝ, μ (Set.Iic r) =
      if 0 < r then ENNReal.ofReal (unitBallVol d * r ^ d) else 0 := by
    intro r
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) ⁻¹' Set.Iic r =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      ext x
      simp [Metric.mem_closedBall, dist_zero_right]
    rw [hpre, EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin]
    split_ifs with hr
    · rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le d), mul_comm]
      rfl
    · have hle : r ≤ 0 := le_of_not_gt hr
      rw [ENNReal.ofReal_eq_zero.mpr hle, zero_pow (by omega), zero_mul]
  have hν_Iic : ∀ r : ℝ, ν (Set.Iic r) =
      if 0 < r then ENNReal.ofReal (unitBallVol d * r ^ d) else 0 := by
    intro r
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Set.Iic r ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 r := Set.inter_comm _ _
    rw [hset]
    split_ifs with hr
    · have hf_cont : Continuous f := by fun_prop
      have hf_int : IntegrableOn f (Set.Ioc 0 r) :=
        hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hf_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 r)), 0 ≤ f t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (unitBallVol_pos d).le)
          (pow_nonneg ht.1.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
      congr 1
      rw [← intervalIntegral.integral_of_le hr.le]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : ∫ t in (0 : ℝ)..r, t ^ (d - 1) = r ^ d / (d : ℝ) := by
        rw [integral_pow]
        have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
        have hd1' : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hd1
        rw [hd1, hd1', zero_pow (by omega), sub_zero]
      calc
        ∫ t in (0 : ℝ)..r, f t
            = (d : ℝ) * unitBallVol d * ∫ t in (0 : ℝ)..r, t ^ (d - 1) := by
              simp only [f, intervalIntegral.integral_const_mul]
        _ = (d : ℝ) * unitBallVol d * (r ^ d / (d : ℝ)) := by rw [hpow]
        _ = unitBallVol d * r ^ d := by field_simp [hd0]
    · have hempty : Set.Ioc (0 : ℝ) r = ∅ := Set.Ioc_eq_empty hr
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
  have hμν_restrict : ∀ n : ℕ, μ.restrict (Set.Iic (n : ℝ)) = ν.restrict (Set.Iic (n : ℝ)) := by
    intro n
    have : IsFiniteMeasure (μ.restrict (Set.Iic (n : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, hμ_Iic]; split_ifs <;> simp⟩
    apply Measure.ext_of_Iic
    intro r
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Set.Iic_inter_Iic, hμ_Iic, hν_Iic]
  have hμν : μ = ν := by
    ext s hs
    have hs_eq : s = ⋃ n : ℕ, s ∩ Set.Iic (n : ℝ) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun hx => let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ => hx⟩
    have hmono : Monotone (fun n : ℕ => s ∩ Set.Iic (n : ℝ)) := by
      intro m n hmn x ⟨hx, hxm⟩
      exact ⟨hx, hxm.trans (Nat.cast_le.mpr hmn)⟩
    rw [hs_eq, hmono.measure_iUnion, hmono.measure_iUnion]
    congr 1; ext n
    rw [← Measure.restrict_apply hs, hμν_restrict n, Measure.restrict_apply hs]
  have hf_nn : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ f r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (unitBallVol_pos d).le)
      (pow_nonneg (le_of_lt hr) _)
  have hfg_ae : (fun r => (Real.toNNReal (f r) : ℝ) • g r) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun r => ((d : ℝ) * unitBallVol d) * (r ^ (d - 1) * g r)) := by
    filter_upwards [hf_nn] with r hr
    rw [smul_eq_mul, Real.coe_toNNReal (f r) hr]
    dsimp only [f]
    ring
  have hfg_int : Integrable (fun r => (Real.toNNReal (f r) : ℝ) • g r)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hg_int.const_mul ((d : ℝ) * unitBallVol d)).congr hfg_ae.symm
  have hg_int_ν : Integrable g ν := by
    change Integrable g
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun r => (Real.toNNReal (f r) : ENNReal)))
    rw [integrable_withDensity_iff_integrable_smul hf_meas.real_toNNReal]
    simpa [NNReal.smul_def] using hfg_int
  have hg_int_μ : Integrable g μ := hμν ▸ hg_int_ν
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure hg_meas.aestronglyMeasurable
      continuous_norm.measurable.aemeasurable).mp hg_int_μ
  · have h1 : ∫ x : EuclideanSpace ℝ (Fin d), g ‖x‖ = ∫ r, g r ∂μ :=
      (integral_map continuous_norm.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [h1, hμν]
    change ∫ r, g r ∂((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun r => (Real.toNNReal (f r) : ENNReal))) = _
    rw [integral_withDensity_eq_integral_smul hf_meas.real_toNNReal]
    have h2 : ∫ r in Set.Ioi (0 : ℝ), (Real.toNNReal (f r)) • g r =
        ∫ r in Set.Ioi (0 : ℝ), ((d : ℝ) * unitBallVol d) * (r ^ (d - 1) * g r) := by
      refine integral_congr_ae ?_
      filter_upwards [hfg_ae] with r hr
      simpa [NNReal.smul_def] using hr
    rw [h2, integral_const_mul]

/-- Orthogonality of lattice Fourier characters over the centered unit cube `[-1/2, 1/2]^d`. -/
lemma integral_fourierChar_unitCube (d : ℕ) (k : Fin d → ℤ) :
    ∫ x in unitCube d, (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) =
      if k = 0 then 1 else 0 := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hpre : e ⁻¹' unitCube d =
      Set.univ.pi (fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext y
    simp [unitCube, e, Pi.le_def, forall_and]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding, hpre]
  have hinner : ∀ y : Fin d → ℝ,
      inner ℝ (latticePoint k) (e y) = ∑ i : Fin d, (k i : ℝ) * y i := by
    intro y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [latticePoint, e, mul_comm]
  have hfun : (fun y : Fin d → ℝ => (Real.fourierChar (inner ℝ (latticePoint k) (e y)) : ℂ)) =
      fun y => ∏ i : Fin d, (Real.fourierChar ((k i : ℝ) * y i) : ℂ) := by
    ext y
    simp only [hinner y, Real.fourierChar_apply, Finset.mul_sum, Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  rw [hfun]
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict
      (Set.univ.pi (fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2))) =
      Measure.pi (fun _ : Fin d => volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [hmeas, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun i t => (Real.fourierChar ((k i : ℝ) * t) : ℂ))]
  have h1d : ∀ i : Fin d,
      ∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2), (Real.fourierChar ((k i : ℝ) * t) : ℂ) =
        if k i = 0 then 1 else 0 := by
    intro i
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    split_ifs with hki
    · simp [hki]
      norm_num
    · have hc : (2 * ↑Real.pi * Complex.I * (k i : ℂ)) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Int.cast_ne_zero.mpr hki
      have hint : (fun t : ℝ => (Real.fourierChar ((k i : ℝ) * t) : ℂ)) =
          fun t : ℝ => Complex.exp ((2 * ↑Real.pi * Complex.I * (k i : ℂ)) * t) := by
        ext t
        rw [Real.fourierChar_apply]
        push_cast
        ring_nf
      rw [hint, integral_exp_mul_complex hc]
      have hexp : (2 * ↑Real.pi * Complex.I * (k i : ℂ)) * ((1 / 2 : ℝ) : ℂ) =
          (2 * ↑Real.pi * Complex.I * (k i : ℂ)) * ((-1 / 2 : ℝ) : ℂ) +
            (k i : ℤ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]
  simp_rw [h1d]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Parseval's identity on the centered unit cube for absolutely convergent trigonometric series. -/
lemma parseval_fourierSeries_unitCube (d : ℕ) {c : (Fin d → ℤ) → ℝ}
    (hc : Summable (fun k => |c k|)) :
    ∫ x in unitCube d,
        ‖∑' k : Fin d → ℤ,
          (c k : ℂ) * (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)‖ ^ 2 =
      ∑' k : Fin d → ℤ, (c k) ^ 2 := by
  let e : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ := fun k x =>
    (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)
  apply Complex.ofReal_injective
  trans (∫ x in unitCube d, ((‖∑' k : Fin d → ℤ, (c k : ℂ) * e k x‖ ^ 2 : ℝ) : ℂ))
  · exact integral_ofReal.symm
  have he_norm : ∀ k x, ‖e k x‖ = 1 := fun k x => by simp [e]
  have he_mul_conj : ∀ k j x, e k x * starRingEnd ℂ (e j x) = e (k - j) x := by
    intro k j x
    have hlat : latticePoint (k - j) = latticePoint k - latticePoint j := by
      ext i
      simp [latticePoint]
    simp only [e, hlat, inner_sub_left]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hterm_norm : ∀ x, Summable (fun k => ‖(c k : ℂ) * e k x‖) := fun x => by
    simpa [he_norm] using hc
  have hprod_abs : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) => |c p.1| * |c p.2|) :=
    hc.mul_of_nonneg hc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      ((‖∑' k : Fin d → ℤ, (c k : ℂ) * e k x‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : (Fin d → ℤ) × (Fin d → ℤ), ((c p.1 * c p.2 : ℝ) : ℂ) * e (p.1 - p.2) x := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.conj_tsum]
    have hconj_norm : Summable (fun j => ‖starRingEnd ℂ ((c j : ℂ) * e j x)‖) := by
      simpa using hterm_norm x
    rw [tsum_mul_tsum_of_summable_norm (hterm_norm x) hconj_norm]
    refine tsum_congr fun p => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [← he_mul_conj p.1 p.2 x]
    ring
  simp_rw [hpoint]
  have hf_meas : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin d) => ((c p.1 * c p.2 : ℝ) : ℂ) * e (p.1 - p.2) x)
        (volume.restrict (unitCube d)) := by
    intro p
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_const.mul
      (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)))
  have hf_lint :
      (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        ∫⁻ x in unitCube d, ‖((c p.1 * c p.2 : ℝ) : ℂ) * e (p.1 - p.2) x‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
        (∫⁻ x in unitCube d, ‖((c p.1 * c p.2 : ℝ) : ℂ) * e (p.1 - p.2) x‖ₑ) =
          ENNReal.ofReal (|c p.1| * |c p.2|) := by
      intro p
      have hnorm : ∀ x, ‖((c p.1 * c p.2 : ℝ) : ℂ) * e (p.1 - p.2) x‖ₑ =
          ENNReal.ofReal (|c p.1| * |c p.2|) := fun x => by
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          he_norm, mul_one]
      simp_rw [hnorm]
      rw [setLIntegral_const, volume_unitCube, mul_one]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hprod_abs]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hf_meas hf_lint]
  have hint_term : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
      (∫ x in unitCube d, ((c p.1 * c p.2 : ℝ) : ℂ) * e (p.1 - p.2) x) =
        if p.2 = p.1 then ((c p.1 ^ 2 : ℝ) : ℂ) else 0 := by
    intro ⟨k, j⟩
    rw [MeasureTheory.integral_const_mul, integral_fourierChar_unitCube]
    by_cases h : j = k
    · subst h
      simp [sq]
    · have hsub : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, hsub]
  simp_rw [hint_term]
  have hdiag_sum : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      if p.2 = p.1 then ((c p.1 ^ 2 : ℝ) : ℂ) else 0) := by
    refine hprod_abs.of_norm_bounded fun p => ?_
    split_ifs with h
    · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_pow, sq]
    · simp [mul_nonneg]
  rw [hdiag_sum.tsum_prod]
  simp only [tsum_ite_eq]
  rw [Complex.ofReal_tsum]

/-- The spherical Lebesgue constant is always at least `1` for every `R ≥ 0`, since the
zero-frequency Fourier coefficient of `D_R` equals `1`. -/
lemma one_le_sphericalLebesgueConstant (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ sphericalLebesgueConstant d R := by
  have : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    ⟨by simp [volume_unitCube]⟩
  have hint : ∀ k : Fin d → ℤ,
      IntegrableOn (fun x => (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ))
        (unitCube d) := by
    intro k
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1
      (Filter.Eventually.of_forall fun x => by simp)
    fun_prop
  have h0 : (0 : Fin d → ℤ) ∈ latticeBall d R := by
    suffices (∀ _ : Fin d, 0 ≤ ⌈R⌉) ∧ ‖WithLp.toLp 2 (fun _ : Fin d => (0 : ℝ))‖ ≤ R by
      simpa [latticeBall, latticePoint, hR] using this
    refine ⟨fun _ => Int.ceil_nonneg hR, ?_⟩
    have hz : (WithLp.toLp 2 (fun _ : Fin d => (0 : ℝ))) = 0 := by ext; rfl
    rw [hz, norm_zero]
    exact hR
  have hsum : ∀ s : Finset (Fin d → ℤ),
      IntegrableOn (fun x => ∑ k ∈ s, (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ))
        (unitCube d) ∧
      ∫ x in unitCube d, (∑ k ∈ s, (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) =
        ∑ k ∈ s, ∫ x in unitCube d, (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  have hval : ∫ x in unitCube d, sphericalDirichletKernel d R x = 1 := by
    simp only [sphericalDirichletKernel]
    rw [(hsum (latticeBall d R)).2]
    simp [integral_fourierChar_unitCube, h0]
  calc
    (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    _ = ‖∫ x in unitCube d, sphericalDirichletKernel d R x‖ := by rw [hval]
    _ ≤ ∫ x in unitCube d, ‖sphericalDirichletKernel d R x‖ :=
      norm_integral_le_integral_norm _
    _ = sphericalLebesgueConstant d R := rfl

/-! ### Section 2: Lattice-Shell Counting and Gaussian Smoothing Discrepancy -/

/-- Volume-packing upper bound for the number of integer lattice points in the spherical shell
`r₁ ≤ ‖k‖ ≤ r₂` in `ℝ^d` (`d ≥ 1`). -/
lemma card_latticeShell_le (d : ℕ) (hd : 1 ≤ d) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    ((latticeShell d r₁ r₂).card : ℝ) ≤
      (d : ℝ) * unitBallVol d * ((r₂ - r₁) + √d) * (r₂ + √d / 2) ^ (d - 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set a : ℝ := r₂ + √(d : ℝ) / 2 with ha_def
  set b : ℝ := max 0 (r₁ - √(d : ℝ) / 2) with hb_def
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr
  have ha_nn : 0 ≤ a := by linarith [Real.sqrt_nonneg (d : ℝ)]
  have hb_nn : 0 ≤ b := le_max_left _ _
  have hba : b ≤ a := max_le ha_nn (by linarith [Real.sqrt_nonneg (d : ℝ)])
  have hab_sub : a - b ≤ r₂ - r₁ + √(d : ℝ) := by
    have h1 : r₁ - √(d : ℝ) / 2 ≤ b := le_max_right _ _
    linarith
  let C : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k => {x | ∀ i : Fin d, x i ∈ Set.Ico ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2)}
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k => by
    have hEq : C k = ⋂ i : Fin d,
        (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
          Set.Ico ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2) := by
      ext x; simp [C]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hC_disj : Set.PairwiseDisjoint (latticeShell d r₁ r₂ : Set (Fin d → ℤ)) C := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h₁ := hx₁ i
    have h₂ := hx₂ i
    simp only [Set.mem_Ico] at h₁ h₂
    have hlt₁ : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by linarith
    have hlt₂ : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by linarith
    have hi₁ : k₁ i < k₂ i + 1 := by exact_mod_cast hlt₁
    have hi₂ : k₂ i < k₁ i + 1 := by exact_mod_cast hlt₂
    omega
  have hC_vol : ∀ k, volume (C k) = 1 := fun k => by
    let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hpre : C k = e ⁻¹'
        (Set.univ.pi fun i : Fin d => Set.Ico ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2)) := by
      ext x
      simp [C, e]
    rw [hpre, he.measure_preimage_equiv]
    rw [Real.volume_pi_Ico]
    refine Finset.prod_eq_one fun i _ => ?_
    have : ((k i : ℝ) + 1 / 2) - ((k i : ℝ) - 1 / 2) = 1 := by ring
    rw [this, ENNReal.ofReal_one]
  have hC_sub : (⋃ k ∈ latticeShell d r₁ r₂, C k) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨k, hk, hxk⟩
    have hk_shell : k ∈ latticeBall d r₂ ∧ r₁ ≤ ‖latticePoint k‖ := by
      simpa [latticeShell] using hk
    have hk_le : ‖latticePoint k‖ ≤ r₂ := by
      have h := hk_shell.1
      simp only [latticeBall, Finset.mem_filter] at h
      exact h.2
    have hk_ge : r₁ ≤ ‖latticePoint k‖ := hk_shell.2
    have hdiff_sq : ‖x - latticePoint k‖ ^ 2 ≤ (√(d : ℝ) / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin d, ‖(x - latticePoint k) i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i => by
        have hi := hxk i
        simp only [Set.mem_Ico] at hi
        rw [Real.norm_eq_abs, sq_abs]
        have hsub : (x - latticePoint k) i = x i - (k i : ℝ) := by
          simp [latticePoint]
        rw [hsub]
        nlinarith
      calc
        ∑ i : Fin d, ‖(x - latticePoint k) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
        _ = (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
        _ = (√(d : ℝ) / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
    have hdiff : ‖x - latticePoint k‖ ≤ √(d : ℝ) / 2 := by
      nlinarith [norm_nonneg (x - latticePoint k), Real.sqrt_nonneg (d : ℝ)]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖x‖ = ‖(x - latticePoint k) + latticePoint k‖ := by abel_nf
        _ ≤ ‖x - latticePoint k‖ + ‖latticePoint k‖ := norm_add_le _ _
        _ ≤ √(d : ℝ) / 2 + r₂ := add_le_add hdiff hk_le
        _ = a := by rw [ha_def]; ring
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      have hge : r₁ - √(d : ℝ) / 2 ≤ ‖x‖ := by
        have htri : ‖latticePoint k‖ ≤ ‖x - latticePoint k‖ + ‖x‖ := by
          calc
            ‖latticePoint k‖ = ‖(latticePoint k - x) + x‖ := by abel_nf
            _ ≤ ‖latticePoint k - x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x - latticePoint k‖ + ‖x‖ := by rw [norm_sub_rev]
        linarith
      exact max_le (norm_nonneg x) hge
  have hvol_a : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a) =
      ENNReal.ofReal (a ^ d * unitBallVol d) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow ha_nn, ← ENNReal.ofReal_mul (pow_nonneg ha_nn d)]
    rfl
  have hvol_b : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b) =
      ENNReal.ofReal (b ^ d * unitBallVol d) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hb_nn, ← ENNReal.ofReal_mul (pow_nonneg hb_nn d)]
    rfl
  have hcard_ennreal : ((latticeShell d r₁ r₂).card : ENNReal) ≤
      ENNReal.ofReal ((a ^ d - b ^ d) * unitBallVol d) := by
    calc
      ((latticeShell d r₁ r₂).card : ENNReal)
          = ∑ k ∈ latticeShell d r₁ r₂, volume (C k) := by simp [hC_vol]
      _ = volume (⋃ k ∈ latticeShell d r₁ r₂, C k) :=
          (measure_biUnion_finset hC_disj (fun k _ => hC_meas k)).symm
      _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b) := measure_mono hC_sub
      _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a) -
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b) := by
          rw [measure_sdiff (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall hba))
            Metric.isOpen_ball.measurableSet.nullMeasurableSet]
          rw [hvol_b]
          exact ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (a ^ d * unitBallVol d) - ENNReal.ofReal (b ^ d * unitBallVol d) := by
          rw [hvol_a, hvol_b]
      _ = ENNReal.ofReal ((a ^ d - b ^ d) * unitBallVol d) := by
          rw [← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hb_nn d) (unitBallVol_pos d).le)]
          ring_nf
  have hcard_real : ((latticeShell d r₁ r₂).card : ℝ) ≤ (a ^ d - b ^ d) * unitBallVol d := by
    have hnn : 0 ≤ (a ^ d - b ^ d) * unitBallVol d :=
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb_nn hba d)) (unitBallVol_pos d).le
    rw [← ENNReal.ofReal_le_ofReal_iff hnn]
    simpa [ENNReal.ofReal_natCast] using hcard_ennreal
  have hpow_sub : a ^ d - b ^ d ≤ (d : ℝ) * (a - b) * a ^ (d - 1) := by
    have hgeom : a ^ d - b ^ d = (a - b) * ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) := by
      have h := geom_sum₂_mul a b d
      linarith
    rw [hgeom]
    have hsum : ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) ≤ (d : ℝ) * a ^ (d - 1) := by
      calc
        ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)
            ≤ ∑ _i ∈ Finset.range d, a ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt : i < d := Finset.mem_range.mp hi
              calc
                a ^ i * b ^ (d - 1 - i) ≤ a ^ i * a ^ (d - 1 - i) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_nn hba _) (pow_nonneg ha_nn _)
                _ = a ^ (i + (d - 1 - i)) := (pow_add a i (d - 1 - i)).symm
                _ = a ^ (d - 1) := by congr 1; omega
        _ = (d : ℝ) * a ^ (d - 1) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)
    linarith
  calc
    ((latticeShell d r₁ r₂).card : ℝ) ≤ (a ^ d - b ^ d) * unitBallVol d := hcard_real
    _ ≤ ((d : ℝ) * (a - b) * a ^ (d - 1)) * unitBallVol d :=
        mul_le_mul_of_nonneg_right hpow_sub (unitBallVol_pos d).le
    _ = (d : ℝ) * unitBallVol d * (a - b) * a ^ (d - 1) := by ring
    _ ≤ (d : ℝ) * unitBallVol d * (r₂ - r₁ + √(d : ℝ)) * a ^ (d - 1) := by
        have hcoeff : 0 ≤ (d : ℝ) * unitBallVol d :=
          mul_nonneg (Nat.cast_nonneg d) (unitBallVol_pos d).le
        have hpow_nn : 0 ≤ a ^ (d - 1) := pow_nonneg ha_nn _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hab_sub hcoeff) hpow_nn

/-- Pointwise Gaussian tail bound for the difference between the sharp ball indicator
`1_{‖y‖ ≤ R}` and its unit-scale Gaussian smoothing `smoothedBallIndicator d R 1 y`. -/
lemma abs_indicator_sub_smoothedBallIndicator_le (d : ℕ) (_hd : 1 ≤ d) {R : ℝ} (_hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin d)) :
    |(if ‖y‖ ≤ R then (1 : ℝ) else 0) - smoothedBallIndicator d R 1 y| ≤
      (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖y‖ - R) ^ 2) := by
  have h_gauss : ∀ c : ℝ, 0 < c →
      Integrable (fun u : EuclideanSpace ℝ (Fin d) => Real.exp (-c * ‖u‖ ^ 2)) ∧
      ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-c * ‖u‖ ^ 2) = (Real.sqrt (Real.pi / c)) ^ d := by
    intro c hc
    have he := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    let g : (Fin d → ℝ) → ℝ := fun x => ∏ i : Fin d, Real.exp (-c * (x i) ^ 2)
    have hg_int : Integrable g :=
      Integrable.fintype_prod (fun _ : Fin d => integrable_exp_neg_mul_sq hc)
    have h1 := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg_int
    have h2 := he.integral_comp' (g := g)
    refine ⟨?_, ?_⟩
    · convert h1 using 1
      ext u
      simp only [Function.comp_apply, g]
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      congr 1; ext i
      simp [Real.norm_eq_abs, sq_abs]
    · trans ∫ y : Fin d → ℝ, g y
      · rw [← h2]
        congr 1; ext u
        simp only [g]
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
        congr 1; ext i
        simp [Real.norm_eq_abs, sq_abs]
      · change ∫ y : Fin d → ℝ, ∏ i : Fin d, Real.exp (-c * (y i) ^ 2)
            ∂Measure.pi (fun _ => volume) = _
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun (_ : Fin d) (t : ℝ) => Real.exp (-c * t ^ 2))]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian c]
  have h1_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) => Real.exp (-Real.pi * ‖y -
    z‖ ^ 2)) :=
    (h_gauss Real.pi Real.pi_pos).1.comp_sub_left y
  have h1_val : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-Real.pi * ‖y - z‖ ^ 2) = 1 := by
    rw [integral_sub_left_eq_self (fun z => Real.exp (-Real.pi * ‖z‖ ^ 2)) volume y,
      (h_gauss Real.pi Real.pi_pos).2, div_self Real.pi_ne_zero, Real.sqrt_one, one_pow]
  have h2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(Real.pi / 2) * ‖y - z‖ ^ 2)) :=
    (h_gauss (Real.pi / 2) (by positivity)).1.comp_sub_left y
  have h2_val : ∫ z : EuclideanSpace ℝ (Fin d),
      Real.exp (-(Real.pi / 2) * ‖y - z‖ ^ 2) = (√2) ^ d := by
    rw [integral_sub_left_eq_self (fun z => Real.exp (-(Real.pi / 2) * ‖z‖ ^ 2)) volume y,
      (h_gauss (Real.pi / 2) (by positivity)).2]
    have hpi : Real.pi / (Real.pi / 2) = 2 := by field_simp [Real.pi_ne_zero]
    rw [hpi]
  have h_smooth : smoothedBallIndicator d R 1 y =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        Real.exp (-Real.pi * ‖y - z‖ ^ 2) := by
    simp [smoothedBallIndicator, gaussianKernel]
  have h_bound : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      (∀ z ∈ S, (‖y‖ - R) ^ 2 ≤ ‖y - z‖ ^ 2) →
      ∫ z in S, Real.exp (-Real.pi * ‖y - z‖ ^ 2) ≤
        (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖y‖ - R) ^ 2) := by
    intro S hSm hS
    calc ∫ z in S, Real.exp (-Real.pi * ‖y - z‖ ^ 2)
        ≤ ∫ z in S, Real.exp (-(Real.pi / 2) * (‖y‖ - R) ^ 2) *
            Real.exp (-(Real.pi / 2) * ‖y - z‖ ^ 2) := by
          refine setIntegral_mono_on h1_int.integrableOn
            (h2_int.const_mul _).integrableOn hSm fun z hz => ?_
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hS z hz, Real.pi_pos])
      _ = Real.exp (-(Real.pi / 2) * (‖y‖ - R) ^ 2) *
            ∫ z in S, Real.exp (-(Real.pi / 2) * ‖y - z‖ ^ 2) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(Real.pi / 2) * (‖y‖ - R) ^ 2) *
            ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-(Real.pi / 2) * ‖y - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral h2_int (Filter.Eventually.of_forall fun _ => by positivity))
            (by positivity)
      _ = (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖y‖ - R) ^ 2) := by
          rw [h2_val, mul_comm]
  by_cases hy : ‖y‖ ≤ R
  · rw [ite_eq_left hy, h_smooth]
    have hsplit := integral_add_compl (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      measurableSet_closedBall h1_int
    have hdiff : 1 - ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        Real.exp (-Real.pi * ‖y - z‖ ^ 2) =
        ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
          Real.exp (-Real.pi * ‖y - z‖ ^ 2) := by
      linarith [hsplit, h1_val]
    rw [hdiff, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall.compl fun
      _ _ => by positivity)]
    refine h_bound _ measurableSet_closedBall.compl fun z hz => ?_
    have hz' : R < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have htri : ‖z‖ - ‖y‖ ≤ ‖y - z‖ := by
      have := norm_sub_norm_le z y
      rwa [norm_sub_rev] at this
    have h1 : R - ‖y‖ ≤ ‖y - z‖ := by linarith
    nlinarith
  · rw [ite_eq_right hy, zero_sub, abs_neg, h_smooth,
      abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall fun _ _ => by positivity)]
    refine h_bound _ measurableSet_closedBall fun z hz => ?_
    have hz' : ‖z‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have htri : ‖y‖ - ‖z‖ ≤ ‖y - z‖ := norm_sub_norm_le y z
    have h1 : ‖y‖ - R ≤ ‖y - z‖ := by linarith
    nlinarith


private lemma exists_bound_lattice_gaussian (d : ℕ) (hd : 1 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 1 ≤ R →
      Summable (fun k : Fin d → ℤ =>
        Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2)) ∧
      ∑' k : Fin d → ℤ,
        Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) ≤ M * R ^ (d - 1) := by
  set r : ℝ := Real.exp (-(Real.pi / 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt
  set w : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (d - 1) * r ^ (n + 1)
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by positivity
  have hw_sum : Summable w :=
    (summable_pow_mul_geometric_of_norm_lt_one (d - 1) hr_norm).comp_injective Nat.succ_injective
  have hw_pos : 0 < ∑' n, w n :=
    lt_of_lt_of_le (by dsimp [w]; positivity) (hw_sum.le_tsum 0 (fun n _ => hw_nn n))
  set A : ℝ :=
    2 * (d : ℝ) * unitBallVol d * (1 + √d) * (2 + √d) ^ (d - 1) * Real.exp (Real.pi / 2)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < A := by
    have hv := unitBallVol_pos d
    positivity
  refine ⟨A * ∑' n, w n, mul_pos hA_pos hw_pos, fun R hR => ?_⟩
  set g : (Fin d → ℤ) → ℝ :=
    fun k => Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2)
  have hg_nn : 0 ≤ g := fun k => (Real.exp_pos _).le
  have hbound : ∀ u : Finset (Fin d → ℤ), ∑ k ∈ u, g k ≤ A * (∑' n, w n) * R ^ (d - 1) := by
    intro u
    let idx : (Fin d → ℤ) → ℕ := fun k => ⌊|‖latticePoint k‖ - R|⌋₊
    let N : ℕ := u.sup idx + 1
    have hmaps : ∀ k ∈ u, idx k ∈ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := idx) hk))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
    have hslice : ∀ n ∈ Finset.range N,
        ∑ k ∈ u with idx k = n, g k ≤ A * R ^ (d - 1) * w n := by
      intro n _
      set un := u.filter (fun k => idx k = n)
      have hterm : ∀ k ∈ un, g k ≤ Real.exp (Real.pi / 2) * r ^ (n + 1) := by
        intro k hk
        have hidx : ⌊|‖latticePoint k‖ - R|⌋₊ = n := (Finset.mem_filter.mp hk).2
        have hle1 : (n : ℝ) ≤ |‖latticePoint k‖ - R| := hidx ▸ Nat.floor_le (abs_nonneg _)
        have hle2 : (n : ℝ) ≤ (‖latticePoint k‖ - R) ^ 2 := by
          have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rw [sq]
            exact_mod_cast Nat.le_mul_self n
          have hsq : (n : ℝ) ^ 2 ≤ (‖latticePoint k‖ - R) ^ 2 := by
            rw [← sq_abs (‖latticePoint k‖ - R)]
            exact pow_le_pow_left₀ (Nat.cast_nonneg n) hle1 2
          exact hnsq.trans hsq
        have hexp : Real.exp (Real.pi / 2) * r ^ (n + 1) = Real.exp (-(Real.pi / 2) * n) := by
          dsimp [r]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      have hsum_le : ∑ k ∈ un, g k ≤ (un.card : ℝ) * (Real.exp (Real.pi / 2) * r ^ (n + 1)) := by
        calc ∑ k ∈ un, g k
            ≤ ∑ _k ∈ un, (Real.exp (Real.pi / 2) * r ^ (n + 1)) := Finset.sum_le_sum hterm
          _ = (un.card : ℝ) * (Real.exp (Real.pi / 2) * r ^ (n + 1)) := by simp
      set s₁ := latticeShell d (R + n) (R + n + 1)
      set s₂ := latticeShell d (max 0 (R - (n + 1))) (max 0 (R - n))
      have hsub : un ⊆ s₁ ∪ s₂ := by
        intro k hk
        have hidx : ⌊|‖latticePoint k‖ - R|⌋₊ = n := (Finset.mem_filter.mp hk).2
        have hge : (n : ℝ) ≤ |‖latticePoint k‖ - R| := hidx ▸ Nat.floor_le (abs_nonneg _)
        have hlt : |‖latticePoint k‖ - R| < (n : ℝ) + 1 := hidx ▸ Nat.lt_floor_add_one _
        rw [Finset.mem_union]
        rcases le_or_gt R ‖latticePoint k‖ with hgeR | hltR
        · left
          rw [abs_of_nonneg (sub_nonneg.mpr hgeR)] at hge hlt
          simp only [s₁, latticeShell, Finset.mem_filter, mem_latticeBall_iff]
          exact ⟨by linarith, by linarith⟩
        · right
          rw [abs_of_neg (sub_neg.mpr hltR)] at hge hlt
          simp only [s₂, latticeShell, Finset.mem_filter, mem_latticeBall_iff]
          refine ⟨le_max_of_le_right (by linarith), max_le (norm_nonneg _) (by linarith)⟩
      have hcard_le : (un.card : ℝ) ≤ (s₁.card : ℝ) + (s₂.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le s₁ s₂)
      have hs₁ : (s₁.card : ℝ) ≤
          (d : ℝ) * unitBallVol d * (1 + √d) * (R + n + 1 + √d / 2) ^ (d - 1) := by
        have h := card_latticeShell_le d hd (r₁ := R + n) (r₂ := R + n + 1)
          (by positivity) (by linarith)
        have heq : R + (n : ℝ) + 1 - (R + n) = 1 := by ring
        simpa [s₁, heq] using h
      have hs₂ : (s₂.card : ℝ) ≤
          (d : ℝ) * unitBallVol d * (1 + √d) * (R + n + 1 + √d / 2) ^ (d - 1) := by
        have hr1 : 0 ≤ max 0 (R - ((n : ℝ) + 1)) := le_max_left _ _
        have hr12 : max 0 (R - ((n : ℝ) + 1)) ≤ max 0 (R - n) :=
          max_le_max_left 0 (by linarith)
        have h := card_latticeShell_le d hd hr1 hr12
        have hdiff : max 0 (R - (n : ℝ)) - max 0 (R - (n + 1)) ≤ 1 := by
          rcases le_total 0 (R - n) with h1 | h1
          · rw [max_eq_right h1]
            have : R - (n + 1) ≤ max 0 (R - (n + 1)) := le_max_right _ _
            linarith
          · rw [max_eq_left h1, max_eq_left (by linarith : R - (n + 1) ≤ 0)]
            norm_num
        have hr2_le : max 0 (R - (n : ℝ)) ≤ R + n + 1 :=
          max_le (by positivity) (by linarith)
        have hpow : (max 0 (R - (n : ℝ)) + √d / 2) ^ (d - 1) ≤
            (R + n + 1 + √d / 2) ^ (d - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (d - 1)
        have hv : 0 ≤ (d : ℝ) * unitBallVol d := by
          have := unitBallVol_pos d
          positivity
        have hbase : 0 ≤ (max 0 (R - (n : ℝ)) - max 0 (R - (n + 1))) + √d := by
          linarith [Real.sqrt_nonneg (d : ℝ)]
        calc (s₂.card : ℝ)
            ≤ (d : ℝ) * unitBallVol d *
                ((max 0 (R - n) - max 0 (R - (n + 1))) + √d) *
                (max 0 (R - n) + √d / 2) ^ (d - 1) := h
          _ ≤ (d : ℝ) * unitBallVol d * (1 + √d) * (R + n + 1 + √d / 2) ^ (d - 1) := by
              gcongr
      have hrad : (R + (n : ℝ) + 1 + √d / 2) ^ (d - 1) ≤
          R ^ (d - 1) * (2 + √d) ^ (d - 1) * ((n + 1 : ℕ) : ℝ) ^ (d - 1) := by
        have hlin : R + (n : ℝ) + 1 + √d / 2 ≤ R * (2 + √d) * ((n + 1 : ℕ) : ℝ) := by
          have h1 : 0 ≤ (R - 1) * (2 * (n : ℝ) + 1 + ((n : ℝ) + 1) * √d) := by
            have : 0 ≤ R - 1 := sub_nonneg.mpr hR
            positivity
          have h2 : 0 ≤ (n : ℝ) * √d := by positivity
          push_cast
          linarith [Real.sqrt_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) n]
        calc (R + (n : ℝ) + 1 + √d / 2) ^ (d - 1)
            ≤ (R * (2 + √d) * ((n + 1 : ℕ) : ℝ)) ^ (d - 1) :=
              pow_le_pow_left₀ (by positivity) hlin (d - 1)
          _ = R ^ (d - 1) * (2 + √d) ^ (d - 1) * ((n + 1 : ℕ) : ℝ) ^ (d - 1) := by
              rw [mul_pow, mul_pow]
      have hcard_bound : (un.card : ℝ) ≤
          2 * (d : ℝ) * unitBallVol d * (1 + √d) *
            (R ^ (d - 1) * (2 + √d) ^ (d - 1) * ((n + 1 : ℕ) : ℝ) ^ (d - 1)) := by
        have hcoeff : 0 ≤ 2 * (d : ℝ) * unitBallVol d * (1 + √d) := by
          have := unitBallVol_pos d
          positivity
        calc (un.card : ℝ)
            ≤ (s₁.card : ℝ) + (s₂.card : ℝ) := hcard_le
          _ ≤ 2 * (d : ℝ) * unitBallVol d * (1 + √d) *
                (R + (n : ℝ) + 1 + √d / 2) ^ (d - 1) := by linarith
          _ ≤ 2 * (d : ℝ) * unitBallVol d * (1 + √d) *
                (R ^ (d - 1) * (2 + √d) ^ (d - 1) * ((n + 1 : ℕ) : ℝ) ^ (d - 1)) :=
              mul_le_mul_of_nonneg_left hrad hcoeff
      calc ∑ k ∈ un, g k
          ≤ (un.card : ℝ) * (Real.exp (Real.pi / 2) * r ^ (n + 1)) := hsum_le
        _ ≤ (2 * (d : ℝ) * unitBallVol d * (1 + √d) *
              (R ^ (d - 1) * (2 + √d) ^ (d - 1) * ((n + 1 : ℕ) : ℝ) ^ (d - 1))) *
              (Real.exp (Real.pi / 2) * r ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right hcard_bound (by positivity)
        _ = A * R ^ (d - 1) * w n := by dsimp [A, w]; ring
    calc ∑ n ∈ Finset.range N, ∑ k ∈ u with idx k = n, g k
        ≤ ∑ n ∈ Finset.range N, (A * R ^ (d - 1) * w n) := Finset.sum_le_sum hslice
      _ = A * R ^ (d - 1) * ∑ n ∈ Finset.range N, w n := by rw [← Finset.mul_sum]
      _ ≤ A * R ^ (d - 1) * ∑' n, w n :=
          mul_le_mul_of_nonneg_left (hw_sum.sum_le_tsum _ (fun n _ => hw_nn n)) (by positivity)
      _ = A * (∑' n, w n) * R ^ (d - 1) := by ring
  exact ⟨summable_of_sum_le hg_nn hbound, Real.tsum_le_of_sum_le hg_nn hbound⟩

/-- Uniform `L²(𝕋^d)` bound of order `R^{(d-1)/2}` for the difference between the spherical
Dirichlet kernel and its unit-scale Gaussian smoothing. -/
lemma l2_diff_sphericalDirichlet_smoothed_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in unitCube d,
          ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖ ^ 2 ≤
        C * R ^ (d - 1) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_bound_lattice_gaussian d hd
  refine ⟨((√2) ^ d) ^ 2 * M, by positivity, fun R hR => ?_⟩
  obtain ⟨hg_sum, hg_le⟩ := hM R hR
  set g : (Fin d → ℤ) → ℝ :=
    fun k => Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2)
  set a : (Fin d → ℤ) → ℝ := fun k => if ‖latticePoint k‖ ≤ R then 1 else 0
  set b : (Fin d → ℤ) → ℝ := fun k => smoothedBallIndicator d R 1 (latticePoint k)
  set c : (Fin d → ℤ) → ℝ := fun k => a k - b k
  have hc_le : ∀ k, |c k| ≤ (√2) ^ d * g k := fun k =>
    abs_indicator_sub_smoothedBallIndicator_le d hd (by linarith) (latticePoint k)
  have hc_abs_sum : Summable (fun k => |c k|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hc_le (hg_sum.mul_left _)
  have ha_abs_sum : Summable (fun k => |a k|) := by
    refine summable_of_ne_finset_zero (s := latticeBall d R) fun k hk => ?_
    rw [mem_latticeBall_iff] at hk
    simp [a, hk]
  have hb_abs_sum : Summable (fun k => |b k|) := by
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
      (ha_abs_sum.add hc_abs_sum)
    have : b k = a k - c k := by dsimp [c]; ring
    rw [this]
    exact abs_sub _ _
  have hdiff_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      sphericalDirichletKernel d R x - smoothedDirichletKernel d R x =
        ∑' k : Fin d → ℤ,
          (c k : ℂ) * (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) := by
    intro x
    have ha_sum : Summable (fun k : Fin d → ℤ =>
        (a k : ℂ) * (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) := by
      refine Summable.of_norm ?_
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using ha_abs_sum
    have hb_sum : Summable (fun k : Fin d → ℤ =>
        (b k : ℂ) * (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) := by
      refine Summable.of_norm ?_
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hb_abs_sum
    have hD_eq : sphericalDirichletKernel d R x =
        ∑' k : Fin d → ℤ,
          (a k : ℂ) * (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ) := by
      rw [tsum_eq_sum (s := latticeBall d R)]
      · unfold sphericalDirichletKernel
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mem_latticeBall_iff] at hk
        simp [a, hk]
      · intro k hk
        rw [mem_latticeBall_iff] at hk
        simp [a, hk]
    rw [hD_eq, smoothedDirichletKernel, ← ha_sum.tsum_sub hb_sum]
    congr 1 with k
    simp [c, sub_mul]
  simp_rw [hdiff_eq]
  rw [parseval_fourierSeries_unitCube d hc_abs_sum]
  have hcsq_le : ∀ k, (c k) ^ 2 ≤ ((√2) ^ d) ^ 2 * g k := by
    intro k
    have hg_le1 : g k ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (‖latticePoint k‖ - R) ^ 2 := sq_nonneg _
      nlinarith [Real.pi_pos])
    have hg_sq : g k ^ 2 ≤ g k := by
      have hg0 : 0 ≤ g k := (Real.exp_pos _).le
      nlinarith
    calc (c k) ^ 2 = |c k| ^ 2 := (sq_abs _).symm
      _ ≤ ((√2) ^ d * g k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc_le k) 2
      _ = ((√2) ^ d) ^ 2 * g k ^ 2 := by rw [mul_pow]
      _ ≤ ((√2) ^ d) ^ 2 * g k := mul_le_mul_of_nonneg_left hg_sq (by positivity)
  have hcsq_sum : Summable (fun k => (c k) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hcsq_le (hg_sum.mul_left _)
  calc ∑' k : Fin d → ℤ, (c k) ^ 2
      ≤ ∑' k : Fin d → ℤ, ((√2) ^ d) ^ 2 * g k :=
        hcsq_sum.tsum_le_tsum hcsq_le (hg_sum.mul_left _)
    _ = ((√2) ^ d) ^ 2 * ∑' k : Fin d → ℤ, g k := tsum_mul_left
    _ ≤ ((√2) ^ d) ^ 2 * (M * R ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
    _ = ((√2) ^ d) ^ 2 * M * R ^ (d - 1) := by ring


/-- Auxiliary helper declaration. -/
lemma summable_exp_neg_lattice_sq (d : ℕ) :
    Summable (fun k : Fin d → ℤ => Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2)) := by
  have hg_nat : Summable (fun n : ℕ => Real.exp (-(Real.pi / 4) * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(Real.pi / 4))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : (n : ℕ) ≤ n * n := Nat.le_mul_self n
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr h
    nlinarith [Real.pi_pos]
  have hg_int : Summable (fun n : ℤ => Real.exp (-(Real.pi / 4) * (n : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hg_nat, by simpa using hg_nat⟩
  have hterm : ∀ k : Fin d → ℤ,
      Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) =
        ∏ i : Fin d, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2) := by
    intro k
    have hnorm : ‖latticePoint k‖ ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
      simp [latticePoint, EuclideanSpace.norm_sq_eq]
    rw [hnorm, Finset.mul_sum, Real.exp_sum]
  simp_rw [hterm]
  refine summable_of_sum_le (c := (∑' n : ℤ, Real.exp (-(Real.pi / 4) * (n : ℝ) ^ 2)) ^ d)
    (fun k => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (fun u => ?_)
  let t : Finset ℤ := u.biUnion (fun k => Finset.univ.image k)
  have hu_sub : u ⊆ Fintype.piFinset (fun _ : Fin d => t) := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hle1 : ∑ k ∈ u, ∏ i : Fin d, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2) ≤
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d => t),
        ∏ i : Fin d, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hu_sub
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have heq : ∑ k ∈ Fintype.piFinset (fun _ : Fin d => t),
        ∏ i : Fin d, Real.exp (-(Real.pi / 4) * (k i : ℝ) ^ 2) =
      (∑ n ∈ t, Real.exp (-(Real.pi / 4) * (n : ℝ) ^ 2)) ^ d := by
    have h := Finset.prod_univ_sum (t := fun _ : Fin d => t)
      (f := fun (_ : Fin d) (n : ℤ) => Real.exp (-(Real.pi / 4) * (n : ℝ) ^ 2))
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm
  refine hle1.trans ?_
  rw [heq]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (hg_int.sum_le_tsum t fun _ _ => (Real.exp_pos _).le) d

private lemma continuous_sphericalDirichlet_sub_smoothed (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
      sphericalDirichletKernel d R x - smoothedDirichletKernel d R x) := by
  have hcont_char : ∀ k : Fin d → ℤ,
      Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        (Real.fourierChar (inner ℝ (latticePoint k) x) : ℂ)) := by
    intro k
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ (latticePoint k) x) :=
      continuous_const.inner continuous_id
    exact continuous_induced_dom.comp (Real.continuous_fourierChar.comp h1)
  have hcont_dir : Continuous (sphericalDirichletKernel d R) := by
    unfold sphericalDirichletKernel
    fun_prop
  have hsum : Summable (fun k : Fin d → ℤ => |smoothedBallIndicator d R 1 (latticePoint k)|) := by
    let C : ℝ := Real.exp ((Real.pi / 4) * R ^ 2) +
      (√2) ^ d * Real.exp ((Real.pi / 2) * R ^ 2)
    refine ((summable_exp_neg_lattice_sq d).mul_left C).of_nonneg_of_le
      (fun _ => abs_nonneg _) (fun k => ?_)
    have hdiff := abs_indicator_sub_smoothedBallIndicator_le d hd hR (latticePoint k)
    have htri : |smoothedBallIndicator d R 1 (latticePoint k)| ≤
        |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)| +
          |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0) -
            smoothedBallIndicator d R 1 (latticePoint k)| := by
      have := abs_sub_abs_le_abs_sub
        (smoothedBallIndicator d R 1 (latticePoint k))
        (if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)
      rw [abs_sub_comm] at this
      linarith
    have hind : |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)| ≤
        Real.exp ((Real.pi / 4) * R ^ 2) *
          Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
      split_ifs with hle
      · rw [abs_one, ← Real.exp_add]
        have hsq : ‖latticePoint k‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (latticePoint k)]
        exact Real.one_le_exp (by nlinarith [Real.pi_pos])
      · rw [abs_zero]
        positivity
    have hexp : Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) ≤
        Real.exp ((Real.pi / 2) * R ^ 2) *
          Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : ‖latticePoint k‖ ^ 2 / 2 - R ^ 2 ≤ (‖latticePoint k‖ - R) ^ 2 := by
        nlinarith [sq_nonneg (‖latticePoint k‖ - 2 * R)]
      nlinarith [Real.pi_pos]
    calc |smoothedBallIndicator d R 1 (latticePoint k)|
        ≤ |(if ‖latticePoint k‖ ≤ R then (1 : ℝ) else 0)| +
            (√2) ^ d * Real.exp (-(Real.pi / 2) * (‖latticePoint k‖ - R) ^ 2) := by linarith
      _ ≤ Real.exp ((Real.pi / 4) * R ^ 2) * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) +
            (√2) ^ d * (Real.exp ((Real.pi / 2) * R ^ 2) *
              Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2)) := by
          gcongr
      _ = C * Real.exp (-(Real.pi / 4) * ‖latticePoint k‖ ^ 2) := by
          dsimp [C]; ring
  have hcont_sm : Continuous (smoothedDirichletKernel d R) := by
    unfold smoothedDirichletKernel
    refine continuous_tsum (fun k => continuous_const.mul (hcont_char k)) hsum (fun k x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
  exact hcont_dir.sub hcont_sm

/-- Cauchy–Schwarz `L¹(S)` bound for the smoothing discrepancy on any measurable subset
`S ⊆ [-1/2, 1/2]^d`, showing the crucial `(volume S)^{1/2}` gain on small balls. -/
lemma l1_diff_on_subset_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S → S ⊆ unitCube d →
        ∫ x in S, ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖ ≤
          C * (volume S).toReal ^ ((1 : ℝ) / 2) * R ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := l2_diff_sphericalDirichlet_smoothed_le d hd
  refine ⟨√C₀, Real.sqrt_pos.mpr hC₀_pos, ?_⟩
  intro R hR S _hS_meas hS_sub
  have hvol_cube : volume (unitCube d) = 1 := volume_unitCube d
  have hvol_S_lt : volume S < ⊤ :=
    (measure_mono hS_sub).trans_lt (by rw [hvol_cube]; exact ENNReal.one_lt_top)
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hvol_S_lt⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ‖sphericalDirichletKernel d R x - smoothedDirichletKernel d R x‖
  have hf_cont : Continuous f :=
    (continuous_sphericalDirichlet_sub_smoothed d hd (by linarith)).norm
  have hcube_compact : IsCompact (unitCube d) := by
    have heq : unitCube d = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        Set.univ.pi (fun _ : Fin d => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      ext x
      constructor
      · intro hx
        refine ⟨EuclideanSpace.equiv (Fin d) ℝ x, fun i _ => hx i, ?_⟩
        simp
      · rintro ⟨y, hy, rfl⟩ i
        exact hy i (Set.mem_univ i)
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hf_int_sq : IntegrableOn (fun x => f x ^ 2) (unitCube d) :=
    (hf_cont.pow 2).continuousOn.integrableOn_compact hcube_compact
  have hf_memLp : MemLp f (ENNReal.ofReal 2) (volume.restrict S) := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2, memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable]
    exact hf_int_sq.mono_set hS_sub
  have h1_memLp : MemLp (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict S) := memLp_const 1
  have h22 : Real.HolderConjugate (2 : ℝ) 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => norm_nonneg _)
    h1_memLp hf_memLp
  have hcs' : ∫ x in S, f x ≤
      (volume S).toReal ^ ((1 : ℝ) / 2) * (∫ x in S, f x ^ 2) ^ ((1 : ℝ) / 2) := by
    simpa [Measure.real_def, Real.rpow_two] using hcs
  have hmono : ∫ x in S, f x ^ 2 ≤ ∫ x in unitCube d, f x ^ 2 :=
    setIntegral_mono_set hf_int_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
      (Filter.Eventually.of_forall fun x hx => hS_sub hx)
  have hl2 : ∫ x in S, f x ^ 2 ≤ C₀ * R ^ (d - 1) := hmono.trans (hC₀ R hR)
  have hrpow : (∫ x in S, f x ^ 2) ^ ((1 : ℝ) / 2) ≤ √C₀ * R ^ (((d : ℝ) - 1) / 2) := by
    calc (∫ x in S, f x ^ 2) ^ ((1 : ℝ) / 2)
        ≤ (C₀ * R ^ (d - 1)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg (f x)) hl2 (by positivity)
      _ = C₀ ^ ((1 : ℝ) / 2) * (R ^ (d - 1)) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow hC₀_pos.le (by positivity)
      _ = √C₀ * R ^ (((d : ℝ) - 1) / 2) := by
          rw [← Real.sqrt_eq_rpow, ← Real.rpow_natCast R (d - 1), ← Real.rpow_mul (by linarith),
            Nat.cast_sub hd, Nat.cast_one]
          ring_nf
  calc ∫ x in S, f x
      ≤ (volume S).toReal ^ ((1 : ℝ) / 2) * (∫ x in S, f x ^ 2) ^ ((1 : ℝ) / 2) := hcs'
    _ ≤ (volume S).toReal ^ ((1 : ℝ) / 2) * (√C₀ * R ^ (((d : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = √C₀ * (volume S).toReal ^ ((1 : ℝ) / 2) * R ^ (((d : ℝ) - 1) / 2) := by ring

/-! ### Section 3: Bessel Kernel Estimates, Smoothed Kernel Bound, and Poisson Tail -/

/-- Global uniform bound `|K_R(ξ)| ≤ ω_d R^d` for the Fourier transform of the closed `R`-ball. -/
lemma abs_ballFourierKernel_le_volume (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    |ballFourierKernel d R ξ| ≤ unitBallVol d * R ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  suffices h : ‖(ballFourierKernel d R ξ : ℂ)‖ ≤ unitBallVol d * R ^ d by
    simpa using h
  rw [← fourierIntegral_closedBall_eq_ballFourierKernel]
  all_goals try exact hd
  all_goals try exact hR
  refine (norm_integral_le_integral_norm _).trans ?_
  have hvol : 0 ≤ √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := (unitBallVol_pos d).le
  have hΓ : 0 ≤ Real.Gamma ((d : ℝ) / 2 + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  simp [Measure.real, EuclideanSpace.volume_closedBall, hR.le, hvol, unitBallVol, mul_comm]

/-- Large-argument decay bound `|K_R(ξ)| ≲ R^{(d-1)/2} ‖ξ‖^{-(d+1)/2}` for `2π R ‖ξ‖ ≥ 1`. -/
lemma abs_ballFourierKernel_le (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 1 ≤ 2 * Real.pi * R * ‖ξ‖) :
    |ballFourierKernel d R ξ| ≤
      (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) *
        R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hξ_pos : 0 < ‖ξ‖ := by
    by_contra h
    have h0 : ‖ξ‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg ξ)
    rw [h0, mul_zero] at hξ
    linarith
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  have hbes : |besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖)| ≤
      (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi * R * ‖ξ‖) := by
    have h := besselJ_abs_le_inv_sqrt (ν := (d : ℝ) / 2) (t := 2 * Real.pi * R * ‖ξ‖)
      (by linarith) hξ
    rwa [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at h
  have hsqrt : √(2 * Real.pi * R * ‖ξ‖) =
      √(2 * Real.pi) * R ^ ((1 : ℝ) / 2) * ‖ξ‖ ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow R, Real.sqrt_eq_rpow ‖ξ‖]
  have hR_pow : R ^ ((d : ℝ) / 2) / R ^ ((1 : ℝ) / 2) = R ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_sub hR]
    congr 1
    ring
  have hξ_pow : (‖ξ‖ ^ ((d : ℝ) / 2))⁻¹ * (‖ξ‖ ^ ((1 : ℝ) / 2))⁻¹ =
      ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
    rw [← mul_inv, ← Real.rpow_add hξ_pos, ← Real.rpow_neg hξ_pos.le]
    congr 1
    ring
  rw [ballFourierKernel]
  simp only [hξ_ne, ↓reduceIte]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg hR.le hξ_pos.le) _)]
  calc
    (R / ‖ξ‖) ^ ((d : ℝ) / 2) * |besselJ ((d : ℝ) / 2) (2 * Real.pi * R * ‖ξ‖)|
        ≤ (R / ‖ξ‖) ^ ((d : ℝ) / 2) *
          ((√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi * R * ‖ξ‖)) :=
      mul_le_mul_of_nonneg_left hbes (Real.rpow_nonneg (div_nonneg hR.le hξ_pos.le) _)
    _ = (R ^ ((d : ℝ) / 2) / ‖ξ‖ ^ ((d : ℝ) / 2)) *
          ((√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) /
            (√(2 * Real.pi) * R ^ ((1 : ℝ) / 2) * ‖ξ‖ ^ ((1 : ℝ) / 2))) := by
      rw [Real.div_rpow hR.le hξ_pos.le, hsqrt]
    _ = (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) *
          (R ^ ((d : ℝ) / 2) / R ^ ((1 : ℝ) / 2)) *
          ((‖ξ‖ ^ ((d : ℝ) / 2))⁻¹ * (‖ξ‖ ^ ((1 : ℝ) / 2))⁻¹) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = (√(2 / Real.pi) + hankelRemainderBound ((d : ℝ) / 2)) / √(2 * Real.pi) *
          R ^ (((d : ℝ) - 1) / 2) * ‖ξ‖ ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [hR_pow, hξ_pow]

end PaperLib.Analysis.HarmonicAnalysis.SphericalLebesgue.LatticePointL1
