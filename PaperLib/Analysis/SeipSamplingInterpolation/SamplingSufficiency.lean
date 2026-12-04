module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Topology.MetricSpace.Cover

import PaperLib.Analysis.SeipSamplingInterpolation.CarlesonMeasure
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Quantitative Supercritical Delone Sampling and Subcritical Separated Interpolation

Quantitative sufficiency theorems in `Complex.BargmannFockSpace α` (`α > 0`):
1. **Supercritical Delone sampling**: for any separation ratio `κ ≥ 1`, there is an explicit
   radius threshold `Complex.deloneSamplingRadius α κ > 0` below which every `(ε / κ)`-separated
   `ε`-cover `Λ ⊆ ℂ` is an `(A, B)`-sampling set for `BargmannFockSpace α`.
2. **Subcritical separated interpolation**: whenever `δ > 0` satisfies `18 ≤ α * δ ^ 2`, every
   `δ`-uniformly discrete subset `Λ ⊆ ℂ` has off-diagonal normalized kernel row sums bounded by
   `θ := Complex.fockSchurRatio α δ ∈ (0, 1)`, hence forms a `(1 - θ, 1 + θ)`-Riesz sequence of
   coherent states and a `(√(1 - θ))⁻¹`-interpolating set for `BargmannFockSpace α`.

## Main declarations

- Supercritical Delone sampling (`Complex`): `deloneSamplingRadius`, `deloneSamplingRadius_pos`,
  `isSamplingSet_bargmannFock_of_delone`, `isSamplingSet_bargmannFock_of_isCover`,
  `exists_radius_isSamplingSet_bargmannFock_of_delone`,
  `exists_radius_isSamplingSet_bargmannFock_of_isCover`.
- Subcritical separated interpolation (`Complex`): `fockSchurRatio`, `fockSchurRatio_pos`,
  `fockSchurRatio_lt_one`, `fockSchurRatio_mem_Ioo`,
  `summable_norm_inner_fockNormKernel_offDiag`, `tsum_norm_inner_fockNormKernel_offDiag_le`,
  `summable_and_tsum_norm_inner_fockNormKernel_offDiag_le`,
  `isRieszSequence_fockNormKernel_of_eighteen_le`,
  `isInterpolatingSet_bargmannFock_of_eighteen_le`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Quantitative Supercritical Delone Sampling -/

section DeloneSampling

/-- Explicit supercritical covering-radius threshold
`min (√α)⁻¹ (√(576 * exp 2 * κ ^ 2 * α))⁻¹` for Delone sampling in `BargmannFockSpace α`. -/
def deloneSamplingRadius (α κ : ℝ) : ℝ :=
  min (Real.sqrt α)⁻¹ (Real.sqrt (576 * Real.exp 2 * κ ^ 2 * α))⁻¹

/-- Definitional evaluation of `Complex.deloneSamplingRadius`. -/
@[simp, grind =] theorem deloneSamplingRadius_apply (α κ : ℝ) :
    deloneSamplingRadius α κ =
      min (Real.sqrt α)⁻¹ (Real.sqrt (576 * Real.exp 2 * κ ^ 2 * α))⁻¹ := by rfl

/-- Positivity of `deloneSamplingRadius α κ` for `α > 0` and `κ > 0`. -/
theorem deloneSamplingRadius_pos {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    0 < deloneSamplingRadius α κ :=
  lt_min (inv_pos.mpr (Real.sqrt_pos.mpr hα)) (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

private lemma countable_of_isUniformlyDiscreteWith {δ : ℝ} {Λ : Set ℂ}
    (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) : Λ.Countable := by
  have hun : Λ = ⋃ n : ℕ, (Λ ∩ closedBall (0 : ℂ) (n + 1)) := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_gt ‖z‖; ⟨n, hz, hn.le.trans (by linarith)⟩,
      fun ⟨_, hz, _⟩ ↦ hz⟩
  exact hun ▸ countable_iUnion fun n ↦ (hΛ.finite_inter_closedBall 0 (n + 1)).countable

private lemma ncard_inter_ball_two_mul_le {κ r ε : ℝ} {Λ : Set ℂ} (hκ : 1 ≤ κ) (hr : 0 < r)
    (hε : 0 < ε) (hεr : ε ≤ r) (hsep : Metric.IsUniformlyDiscreteWith (ε / κ) Λ) (ζ : ℂ) :
    ((Λ ∩ ball ζ (2 * r)).ncard : ℝ) ≤ 36 * κ ^ 2 * r ^ 2 / ε ^ 2 := by
  have h1 := hsep.ncard_inter_ball_le ζ (by positivity : 0 ≤ 2 * r)
  have hstep : 2 * (2 * r) / (ε / κ) + 1 ≤ 6 * κ * r / ε := by
    have hrew : 2 * (2 * r) / (ε / κ) = 4 * (κ * r / ε) := by field_simp [hε.ne']; ring
    have hone : 1 ≤ 2 * (κ * r / ε) := by
      rw [← mul_div_assoc, le_div_iff₀ hε]; nlinarith
    rw [hrew]
    linarith [show 4 * (κ * r / ε) + 2 * (κ * r / ε) = 6 * κ * r / ε by ring]
  calc ((Λ ∩ ball ζ (2 * r)).ncard : ℝ)
      ≤ (2 * (2 * r) / (ε / κ) + 1) ^ 2 := h1
    _ ≤ (6 * κ * r / ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (2 * r) / (ε / κ) + 1) hstep 2
    _ = 36 * κ ^ 2 * r ^ 2 / ε ^ 2 := by ring

private lemma setIntegral_closedBall_oscillation_le {α : ℝ} [hα : Fact (0 < α)]
    (f : BargmannFockSpace α) (w : ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hεr : ε ≤ r) :
    (∫ z in closedBall w ε, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) ≤
      (2 * α * ε ^ 2) * ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2 +
        ((8 * Real.exp (2 * α * r ^ 2) / r ^ 4) * ε ^ 4) *
          ∫ ζ in ball w (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
  have hpos : 0 < α := hα.out
  have hvol_cl : volume.real (closedBall w ε) = π * ε ^ 2 := by
    rw [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hε.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hint_lhs : IntegrableOn (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2)
      (closedBall w ε) volume := by
    have hfc := f.continuous
    exact (by fun_prop : Continuous (fun z : ℂ ↦
      ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall w ε)
  set K_w : ℝ := 2 * (‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) +
    (8 * Real.exp (2 * α * r ^ 2) / (α * r ^ 4)) * ε ^ 2 *
      ∫ ζ in ball w (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α
  have hpt : ∀ z ∈ closedBall w ε,
      ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2 ≤ (α / π) * K_w := fun z hz ↦ by
    have hosc := norm_sq_mul_exp_le_oscillation_ball hpos f.differentiable w hr hε hεr hz
    calc ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2
        = (α / π) * (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by ring
      _ ≤ (α / π) * K_w := mul_le_mul_of_nonneg_left hosc (by positivity)
  have heq_gauss : (∫ z in closedBall w ε, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) =
      ∫ z in closedBall w ε, ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2 := by
    rw [← integral_indicator measurableSet_closedBall, integral_gaussianPlanarMeasure hpos.le,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ closedBall w ε <;> simp [hz, smul_eq_mul]
  have hnorm_ker : ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2 = ‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2) := by
    rw [inner_fockNormKernel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1; congr 1; ring
  calc (∫ z in closedBall w ε, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α)
      = ∫ z in closedBall w ε, ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * ‖f z‖ ^ 2 := heq_gauss
    _ ≤ ∫ _ in closedBall w ε, (α / π) * K_w :=
        setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_closedBall_lt_top.ne))
          measurableSet_closedBall hpt
    _ = (π * ε ^ 2) * ((α / π) * K_w) := by rw [setIntegral_const, smul_eq_mul, hvol_cl]
    _ = (2 * α * ε ^ 2) * ‖⟪fockNormKernel α w, f⟫_ℂ‖ ^ 2 +
          ((8 * Real.exp (2 * α * r ^ 2) / r ^ 4) * ε ^ 4) *
            ∫ ζ in ball w (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
        rw [hnorm_ker]; dsimp only [K_w]
        field_simp [hpos.ne', hr.ne', Real.pi_pos.ne']

/-- **Quantitative supercritical Delone sampling** at explicit threshold `deloneSamplingRadius α κ`:
every `(ε / κ)`-uniformly discrete `ε`-cover `Λ ⊆ ℂ` with `0 < ε ≤ deloneSamplingRadius α κ`
(`κ ≥ 1`) is an `(A, B)`-sampling set for `BargmannFockSpace α`. -/
theorem isSamplingSet_bargmannFock_of_delone {α : ℝ} [hα : Fact (0 < α)] {κ : ℝ} (hκ : 1 ≤ κ)
    {Λ : Set ℂ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ deloneSamplingRadius α κ)
    (hsep : Metric.IsUniformlyDiscreteWith (ε / κ) Λ)
    (hcov : (Set.univ : Set ℂ) ⊆ ⋃ x ∈ Λ, Metric.closedBall x ε) :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B := by
  classical
  have hpos : 0 < α := hα.out
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have : Countable Λ := (countable_of_isUniformlyDiscreteWith hsep).to_subtype
  set r : ℝ := (Real.sqrt α)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hr_sq : r ^ 2 = α⁻¹ := by dsimp only [r]; rw [inv_pow, Real.sq_sqrt hpos.le]
  have hαr2 : α * r ^ 2 = 1 := by rw [hr_sq, mul_inv_cancel₀ hpos.ne']
  have hr4 : r ^ 4 = (α ^ 2)⁻¹ := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = α⁻¹ ^ 2 := by rw [hr_sq]
      _ = (α ^ 2)⁻¹ := inv_pow α 2
  have hεr : ε ≤ r := hε₀.trans (min_le_left _ _)
  have hε_small : 288 * Real.exp 2 * κ ^ 2 * α * ε ^ 2 ≤ 1 / 2 := by
    have hle : ε ≤ (Real.sqrt (576 * Real.exp 2 * κ ^ 2 * α))⁻¹ := hε₀.trans (min_le_right _ _)
    have hsq := pow_le_pow_left₀ hε.le hle 2
    rw [inv_pow, Real.sq_sqrt (by positivity)] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 576 * Real.exp 2 * κ ^ 2 * α)
    rw [mul_inv_cancel₀ (by positivity)] at hm
    linarith
  obtain ⟨B₀, hB₀⟩ := ((isBesselFamily_fockNormKernel_tfae (α := α) Λ).out 3 1).mp
    hsep.isUniformlyDiscrete.hasBoundedDiskCounts
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hB : InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel α x) B :=
    hB₀.mono (le_max_left B₀ 1)
  let A : ℝ := min B (4 * α * ε ^ 2)⁻¹
  have hA_pos : 0 < A := lt_min hB_pos (by positivity)
  refine ⟨A, B, ?_⟩
  have hker : ∀ z ∈ Λ, RKHS.scalarKer (BargmannFockSpace α) z ≠ 0 :=
    fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero α z
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel α x := funext fun x ↦ normKerFun_bargmannFockSpace α x
  rw [RKHS.isSamplingSet_iff_isHilbertFrame hker, hfun, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨hA_pos, min_le_left _ _, fun f ↦ ⟨hB.summable f, ?_, hB.tsum_le f⟩⟩
  suffices hlow : (4 * α * ε ^ 2)⁻¹ * ‖f‖ ^ 2 ≤
      ∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2 from
    (mul_le_mul_of_nonneg_right (min_le_right B _) (sq_nonneg ‖f‖)).trans hlow
  have huniv : (univ : Set ℂ) = ⋃ x : Λ, closedBall (x : ℂ) ε :=
    Subset.antisymm (fun z hz ↦ by
      rcases mem_iUnion₂.mp (hcov hz) with ⟨x, hx, hzx⟩
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩) (subset_univ _)
  set c₁ : ℝ := 2 * α * ε ^ 2
  set c₂ : ℝ := (8 * Real.exp (2 * α * r ^ 2) / r ^ 4) * ε ^ 4
  have hc₂_eq : c₂ = 8 * α ^ 2 * Real.exp 2 * ε ^ 4 := by
    dsimp only [c₂]
    have h2 : 2 * α * r ^ 2 = 2 := by linear_combination 2 * hαr2
    rw [h2, hr4]; field_simp [hpos.ne']
  let g : ℂ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (‖f ζ‖ ^ 2)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp (((f.continuous.norm).pow 2).measurable)
  have hg_int : (∫⁻ ζ, g ζ ∂gaussianPlanarMeasure α) = ENNReal.ofReal (‖f‖ ^ 2) := by
    dsimp only [g]
    rw [← ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _), f.norm_sq_eq_integral]
  have hcell : ∀ x : Λ, (∫⁻ z in closedBall (x : ℂ) ε, g z ∂gaussianPlanarMeasure α) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) +
        ENNReal.ofReal c₂ * ∫⁻ ζ, (ball (x : ℂ) (2 * r)).indicator g ζ ∂gaussianPlanarMeasure α :=
    fun x ↦ by
      have hint_cl : IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ 2) (closedBall (x : ℂ) ε)
          (gaussianPlanarMeasure α) :=
        (((f.continuous.norm).pow 2).continuousOn).integrableOn_compact
          (isCompact_closedBall (x : ℂ) ε)
      have hint_b := integrableOn_norm_sq_ball_gaussianPlanarMeasure hpos f.differentiable
        (x : ℂ) (2 * r)
      have hosc := setIntegral_closedBall_oscillation_le f (x : ℂ) hr hε hεr
      have hof := ENNReal.ofReal_le_ofReal hosc
      rw [ofReal_integral_eq_lintegral_ofReal hint_cl (ae_of_all _ fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_add (by positivity)
          (mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)),
        ENNReal.ofReal_mul (p := c₁) (by positivity),
        ENNReal.ofReal_mul (p := c₂) (by positivity),
        ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← lintegral_indicator measurableSet_ball] at hof
      exact hof
  set N_max : ℝ := 36 * κ ^ 2 * r ^ 2 / ε ^ 2
  have hcount_pt : ∀ ζ : ℂ,
      (∑' x : Λ, (ball (x : ℂ) (2 * r)).indicator g ζ) ≤ ENNReal.ofReal N_max * g ζ := fun ζ ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let p : Λ → Prop := fun x ↦ ζ ∈ ball (x : ℂ) (2 * r)
    let s₀ := s.filter p
    have hsum_eq : (∑ x ∈ s, (ball (x : ℂ) (2 * r)).indicator g ζ) = (s₀.card : ℝ≥0∞) * g ζ := by
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      have h1 : ∑ x ∈ s₀, (ball (x : ℂ) (2 * r)).indicator g ζ = ∑ _ ∈ s₀, g ζ :=
        Finset.sum_congr rfl fun x hx ↦ indicator_of_mem (Finset.mem_filter.mp hx).2 _
      have h2 : ∑ x ∈ s.filter (fun x ↦ ¬ p x), (ball (x : ℂ) (2 * r)).indicator g ζ = 0 :=
        Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem (Finset.mem_filter.mp hx).2 _
      rw [h1, h2, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (s₀.card : ℝ) ≤ N_max := by
      have hfin := hsep.finite_inter_ball ζ (2 * r)
      let s' : Finset ℂ := s₀.image Subtype.val
      have hs'_sub : s' ⊆ hfin.toFinset := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        exact hfin.mem_toFinset.mpr ⟨x.2,
          by simpa [p, mem_ball, dist_comm] using (Finset.mem_filter.mp hx).2⟩
      have hnat : s₀.card ≤ (Λ ∩ ball ζ (2 * r)).ncard := by
        rw [← Finset.card_image_of_injective s₀ Subtype.val_injective,
          Set.ncard_eq_toFinset_card _ hfin]
        exact Finset.card_le_card hs'_sub
      exact (Nat.cast_le.mpr hnat).trans (ncard_inter_ball_two_mul_le hκ hr hε hεr hsep ζ)
    rw [hsum_eq, ← ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcard_le) (by positivity)
  have hmain_ennr : ENNReal.ofReal (‖f‖ ^ 2) ≤
      ENNReal.ofReal (c₁ * (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) +
        (c₂ * N_max) * ‖f‖ ^ 2) := by
    calc ENNReal.ofReal (‖f‖ ^ 2)
        = ∫⁻ z in univ, g z ∂gaussianPlanarMeasure α := by rw [Measure.restrict_univ, hg_int]
      _ = ∫⁻ z in ⋃ x : Λ, closedBall (x : ℂ) ε, g z ∂gaussianPlanarMeasure α := by rw [huniv]
      _ ≤ ∑' x : Λ, ∫⁻ z in closedBall (x : ℂ) ε, g z ∂gaussianPlanarMeasure α :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' x : Λ, (ENNReal.ofReal c₁ * ENNReal.ofReal (‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) +
            ENNReal.ofReal c₂ *
              ∫⁻ ζ, (ball (x : ℂ) (2 * r)).indicator g ζ ∂gaussianPlanarMeasure α) :=
          tsum_le_tsum hcell
      _ = ENNReal.ofReal c₁ *
            (∑' x : Λ, ENNReal.ofReal (‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2)) +
          ENNReal.ofReal c₂ *
            (∑' x : Λ, ∫⁻ ζ, (ball (x : ℂ) (2 * r)).indicator g ζ ∂gaussianPlanarMeasure α) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal c₁ *
            ENNReal.ofReal (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) +
          ENNReal.ofReal c₂ *
            ∫⁻ ζ, (∑' x : Λ, (ball (x : ℂ) (2 * r)).indicator g ζ) ∂gaussianPlanarMeasure α := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hB.summable f),
            lintegral_tsum fun x ↦ (hg_meas.indicator measurableSet_ball).aemeasurable]
      _ ≤ ENNReal.ofReal c₁ *
            ENNReal.ofReal (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) +
          ENNReal.ofReal c₂ *
            ∫⁻ ζ, ENNReal.ofReal N_max * g ζ ∂gaussianPlanarMeasure α := by
          gcongr with ζ; exact hcount_pt ζ
      _ = ENNReal.ofReal (c₁ * (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) +
            (c₂ * N_max) * ‖f‖ ^ 2) := by
          have hS_nonneg : 0 ≤ ∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2 :=
            tsum_nonneg fun _ ↦ sq_nonneg _
          rw [lintegral_const_mul _ hg_meas, hg_int, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hS_nonneg : 0 ≤ ∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hmain : ‖f‖ ^ 2 ≤
      c₁ * (∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) + (c₂ * N_max) * ‖f‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain_ennr
  have hprod_le : c₂ * N_max ≤ 1 / 2 := by
    have hprod_eq : c₂ * N_max = 288 * Real.exp 2 * κ ^ 2 * α * ε ^ 2 := by
      rw [hc₂_eq]; dsimp only [N_max]
      rw [hr_sq]; field_simp [hpos.ne', hε.ne']; ring
    rwa [hprod_eq]
  have hhalf : (1 / 2) * ‖f‖ ^ 2 ≤ c₁ * ∑' x : Λ, ‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hprod_le (sq_nonneg ‖f‖)
    linarith
  have hc₁_pos : 0 < 4 * α * ε ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hc₁_pos]
  dsimp only [c₁] at hhalf
  linarith

/-- `Metric.IsCover` specialization of `isSamplingSet_bargmannFock_of_delone`. -/
theorem isSamplingSet_bargmannFock_of_isCover {α : ℝ} [Fact (0 < α)] {κ : ℝ} (hκ : 1 ≤ κ)
    {Λ : Set ℂ} {ε : ℝ} (hε : 0 < ε) (hε₀ : ε ≤ deloneSamplingRadius α κ)
    (hsep : Metric.IsUniformlyDiscreteWith (ε / κ) Λ)
    (hcov : Metric.IsCover (Real.toNNReal ε) Set.univ Λ) :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B := by
  have hsub := Metric.isCover_iff_subset_iUnion_closedBall.mp hcov
  rw [Real.coe_toNNReal ε hε.le] at hsub
  exact isSamplingSet_bargmannFock_of_delone hκ hε hε₀ hsep hsub

/-- **Existential supercritical Delone sampling theorem**: for every `κ ≥ 1`, there exists
`ε₀ > 0` such that every `(ε / κ)`-uniformly discrete `ε`-cover of `ℂ` with `0 < ε ≤ ε₀` is a
sampling set for `BargmannFockSpace α`. -/
theorem exists_radius_isSamplingSet_bargmannFock_of_delone {α : ℝ} [hα : Fact (0 < α)] {κ : ℝ}
    (hκ : 1 ≤ κ) :
    ∃ ε₀ > 0, ∀ (Λ : Set ℂ) {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      Metric.IsUniformlyDiscreteWith (ε / κ) Λ →
      (Set.univ : Set ℂ) ⊆ (⋃ x ∈ Λ, Metric.closedBall x ε) →
      ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B :=
  ⟨deloneSamplingRadius α κ, deloneSamplingRadius_pos hα.out (zero_lt_one.trans_le hκ),
    fun _ _ hε hε₀ hsep hcov ↦ isSamplingSet_bargmannFock_of_delone hκ hε hε₀ hsep hcov⟩

/-- `Metric.IsCover` corollary of `exists_radius_isSamplingSet_bargmannFock_of_delone`. -/
theorem exists_radius_isSamplingSet_bargmannFock_of_isCover {α : ℝ} [hα : Fact (0 < α)] {κ : ℝ}
    (hκ : 1 ≤ κ) :
    ∃ ε₀ > 0, ∀ (Λ : Set ℂ) {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      Metric.IsUniformlyDiscreteWith (ε / κ) Λ →
      Metric.IsCover (Real.toNNReal ε) Set.univ Λ →
      ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α) Λ A B :=
  ⟨deloneSamplingRadius α κ, deloneSamplingRadius_pos hα.out (zero_lt_one.trans_le hκ),
    fun _ _ hε hε₀ hsep hcov ↦ isSamplingSet_bargmannFock_of_isCover hκ hε hε₀ hsep hcov⟩

end DeloneSampling

/-! ### 2. Quantitative Subcritical Separated Interpolation -/

section SeparatedInterpolation

/-- Off-diagonal Schur row-sum bound `(18 / (α * δ ^ 2)) * exp (-(α * δ ^ 2) / 18)` for
`δ`-uniformly discrete normalized Bargmann–Fock kernels. -/
def fockSchurRatio (α δ : ℝ) : ℝ :=
  (18 / (α * δ ^ 2)) * Real.exp (-(α * δ ^ 2) / 18)

/-- Definitional evaluation of `Complex.fockSchurRatio`. -/
@[simp, grind =] theorem fockSchurRatio_apply (α δ : ℝ) :
    fockSchurRatio α δ = (18 / (α * δ ^ 2)) * Real.exp (-(α * δ ^ 2) / 18) := by rfl

/-- Positivity of `fockSchurRatio α δ` for `α > 0` and `δ > 0`. -/
theorem fockSchurRatio_pos {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) : 0 < fockSchurRatio α δ := by
  rw [fockSchurRatio_apply]; positivity

/-- Strict contraction bound `fockSchurRatio α δ < 1` whenever `α > 0`, `δ > 0`, and
`18 ≤ α * δ ^ 2`. -/
theorem fockSchurRatio_lt_one {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hαδ : 18 ≤ α * δ ^ 2) :
    fockSchurRatio α δ < 1 := by
  rw [fockSchurRatio_apply]
  have h1 : 18 / (α * δ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hαδ
  have h2 : Real.exp (-(α * δ ^ 2) / 18) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc (18 / (α * δ ^ 2)) * Real.exp (-(α * δ ^ 2) / 18)
      ≤ 1 * Real.exp (-(α * δ ^ 2) / 18) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ < 1 := by simpa using h2

/-- Combined interval membership `0 < fockSchurRatio α δ ∧ fockSchurRatio α δ < 1` when
`18 ≤ α * δ ^ 2`. -/
theorem fockSchurRatio_mem_Ioo {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hαδ : 18 ≤ α * δ ^ 2) :
    0 < fockSchurRatio α δ ∧ fockSchurRatio α δ < 1 :=
  ⟨fockSchurRatio_pos hα hδ, fockSchurRatio_lt_one hα hδ hαδ⟩

private lemma integral_exp_neg_mul_sq_exterior {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (w : ℂ) :
    (∫ ζ in {ζ : ℂ | a ≤ ‖ζ - w‖}, Real.exp (-β * ‖ζ - w‖ ^ 2)) =
      (π / β) * Real.exp (-β * a ^ 2) := by
  let S : Set ℂ := {z : ℂ | a ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hSw_meas : MeasurableSet {ζ : ℂ | a ≤ ‖ζ - w‖} :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right w))).measurableSet
  have htrans : (∫ ζ in {ζ : ℂ | a ≤ ‖ζ - w‖}, Real.exp (-β * ‖ζ - w‖ ^ 2)) =
      ∫ z in S, Real.exp (-β * ‖z‖ ^ 2) := by
    rw [← integral_indicator hSw_meas, ← integral_indicator hS_meas,
      ← integral_sub_right_eq_self (S.indicator fun z ↦ Real.exp (-β * ‖z‖ ^ 2)) w]
    exact integral_congr_ae (ae_of_all _ fun ζ ↦ by simp [S, indicator_apply])
  have hint_full : Integrable (fun z : ℂ ↦ Real.exp (-β * ‖z‖ ^ 2)) volume := by
    have h1 := (integrable_gaussianPlanarMeasure_iff (α := β) hβ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
    refine (h1.const_mul ((β / π)⁻¹)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)]
  have hint : Integrable (S.indicator fun z : ℂ ↦ Real.exp (-β * ‖z‖ ^ 2)) volume :=
    hint_full.indicator hS_meas
  rw [htrans, ← integral_indicator hS_meas, hint.integral_eq_integral_circleMap 0]
  have hslice : ∀ r > (0 : ℝ),
      r • (∫ θ in -π..π, S.indicator (fun z : ℂ ↦ Real.exp (-β * ‖z‖ ^ 2)) (circleMap 0 r θ)) =
        (Ici a).indicator (fun r : ℝ ↦ 2 * π * (r * Real.exp (-β * r ^ 2))) r := fun r hr ↦ by
    have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
    by_cases hra : a ≤ r
    · have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ S := fun θ ↦ by simp [S, hn θ, hra]
      simp_rw [indicator_of_mem (hmem _), hn, intervalIntegral.integral_const,
        show π - -π = 2 * π by ring, smul_eq_mul, indicator_of_mem (mem_Ici.mpr hra)]
      ring
    · have hnmem : ∀ θ : ℝ, circleMap 0 r θ ∉ S := fun θ ↦ by simp [S, hn θ, hra]
      have hra' : r ∉ Ici a := by simpa using hra
      simp [indicator_of_notMem (hnmem _), indicator_of_notMem hra']
  rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hslice r (mem_Ioi.mp hr),
    setIntegral_indicator measurableSet_Ici,
    show Ioi (0 : ℝ) ∩ Ici a = Ici a from inter_eq_right.mpr (Ici_subset_Ioi.mpr ha),
    integral_Ici_eq_integral_Ioi, integral_const_mul]
  let F : ℝ → ℝ := fun r ↦ -(1 / (2 * β)) * Real.exp (-β * r ^ 2)
  have hderiv : ∀ r ∈ Ici a, HasDerivAt F (r * Real.exp (-β * r ^ 2)) r := fun r _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -β * x ^ 2) (-β * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (-β)
    convert hd.exp.const_mul (-(1 / (2 * β))) using 1
    field_simp [hβ.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ β * r ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hβ (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun r : ℝ ↦ -β * r ^ 2) atTop atBot := by
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
    simpa [F] using (Real.tendsto_exp_atBot.comp h2).const_mul (-(1 / (2 * β)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg (ha.trans (mem_Ioi.mp hr)).le (Real.exp_pos _).le) htend]
  dsimp only [F]; ring

private lemma finset_sum_norm_inner_fockNormKernel_offDiag_le {α : ℝ} [hα : Fact (0 < α)]
    {δ : ℝ} {Λ : Set ℂ} (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) (x : Λ)
    (F : Finset {y : Λ // y ≠ x}) :
    (∑ y ∈ F, ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖) ≤ fockSchurRatio α δ := by
  classical
  have hpos : 0 < α := hα.out
  have hδ : 0 < δ := hΛ.pos
  set β : ℝ := 2 * α / 9
  have hβ : 0 < β := by positivity
  let g : ℂ → ℝ := fun ζ ↦ Real.exp (-β * ‖ζ - (x : ℂ)‖ ^ 2)
  let A : Set ℂ := {ζ : ℂ | δ / 2 ≤ ‖ζ - (x : ℂ)‖}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_sub_right (x : ℂ)))).measurableSet
  have hg_int : Integrable g volume := by
    have h1 := (integrable_gaussianPlanarMeasure_iff (α := β) hβ.le).mp
      (integrable_norm_pow_gaussianPlanarMeasure hβ 0)
    have h0 : Integrable (fun z : ℂ ↦ Real.exp (-β * ‖z‖ ^ 2)) volume := by
      refine (h1.const_mul ((β / π)⁻¹)).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)]
    exact h0.comp_sub_right (x : ℂ)
  have hterm : ∀ y ∈ F,
      (π * δ ^ 2 / 4) * ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖ ≤
        ∫ ζ, (ball (y : ℂ) (δ / 2)).indicator g ζ := fun y _ ↦ by
    have hyx_ne : (y : ℂ) ≠ (x : ℂ) := fun h ↦ y.2 (Subtype.ext h)
    have hyx_dist : δ ≤ ‖(y : ℂ) - (x : ℂ)‖ := by
      simpa [dist_eq_norm] using hΛ.le_dist y.1.2 x.2 hyx_ne
    have hvol : volume.real (ball (y : ℂ) (δ / 2)) = π * δ ^ 2 / 4 := by
      rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    have hpt : ∀ ζ ∈ ball (y : ℂ) (δ / 2),
        ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖ ≤ g ζ := fun ζ hζ ↦ by
      have hd : ‖ζ - (y : ℂ)‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hζ
      have htri : ‖ζ - (x : ℂ)‖ ≤ (3 / 2) * ‖(y : ℂ) - (x : ℂ)‖ := by
        calc ‖ζ - (x : ℂ)‖ = ‖(ζ - (y : ℂ)) + ((y : ℂ) - (x : ℂ))‖ := by ring_nf
          _ ≤ ‖ζ - (y : ℂ)‖ + ‖(y : ℂ) - (x : ℂ)‖ := norm_add_le _ _
          _ ≤ δ / 2 + ‖(y : ℂ) - (x : ℂ)‖ := by linarith
          _ ≤ (3 / 2) * ‖(y : ℂ) - (x : ℂ)‖ := by linarith
      have hsq : ‖ζ - (x : ℂ)‖ ^ 2 ≤ (9 / 4) * ‖(y : ℂ) - (x : ℂ)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith
      rw [norm_inner_fockNormKernel, norm_sub_rev (x : ℂ) (y : ℂ)]
      dsimp only [g, β]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc (π * δ ^ 2 / 4) * ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖
        = ∫ _ in ball (y : ℂ) (δ / 2),
            ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖ := by
          rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ ζ in ball (y : ℂ) (δ / 2), g ζ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
            hg_int.integrableOn measurableSet_ball hpt
      _ = ∫ ζ, (ball (y : ℂ) (δ / 2)).indicator g ζ :=
          (integral_indicator measurableSet_ball).symm
  have hcover : ∀ ζ : ℂ,
      (∑ y ∈ F, (ball (y : ℂ) (δ / 2)).indicator g ζ) ≤ A.indicator g ζ := fun ζ ↦ by
    let p : {y : Λ // y ≠ x} → Prop := fun y ↦ ζ ∈ ball (y : ℂ) (δ / 2)
    let Fζ := F.filter p
    have hsum_eq : (∑ y ∈ F, (ball (y : ℂ) (δ / 2)).indicator g ζ) = (Fζ.card : ℝ) * g ζ := by
      rw [← Finset.sum_filter_add_sum_filter_not F p]
      have h1 : ∑ y ∈ Fζ, (ball (y : ℂ) (δ / 2)).indicator g ζ = ∑ _ ∈ Fζ, g ζ :=
        Finset.sum_congr rfl fun y hy ↦ indicator_of_mem (Finset.mem_filter.mp hy).2 _
      have h2 : ∑ y ∈ F.filter (fun y ↦ ¬ p y), (ball (y : ℂ) (δ / 2)).indicator g ζ = 0 :=
        Finset.sum_eq_zero fun y hy ↦ indicator_of_notMem (Finset.mem_filter.mp hy).2 _
      rw [h1, h2, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : Fζ.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_
      by_contra hne
      have hneC : (y₁ : ℂ) ≠ (y₂ : ℂ) :=
        fun h ↦ hne (Subtype.ext (Subtype.ext h))
      have hd₁ : dist ζ (y₁ : ℂ) < δ / 2 := mem_ball.mp (Finset.mem_filter.mp hy₁).2
      have hd₂ : dist ζ (y₂ : ℂ) < δ / 2 := mem_ball.mp (Finset.mem_filter.mp hy₂).2
      have hsep := hΛ.le_dist y₁.1.2 y₂.1.2 hneC
      have htri := dist_triangle_left (y₁ : ℂ) (y₂ : ℂ) ζ
      linarith
    rcases Nat.eq_zero_or_pos Fζ.card with h0 | hpos_card
    · rw [hsum_eq, h0, Nat.cast_zero, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ζ
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos_card
      have hy₀_ball : ζ ∈ ball (y₀ : ℂ) (δ / 2) := (Finset.mem_filter.mp hy₀).2
      have hy₀x_ne : (y₀ : ℂ) ≠ (x : ℂ) := fun h ↦ y₀.2 (Subtype.ext h)
      have hy₀x_dist : δ ≤ ‖(y₀ : ℂ) - (x : ℂ)‖ := by
        simpa [dist_eq_norm] using hΛ.le_dist y₀.1.2 x.2 hy₀x_ne
      have hζA : ζ ∈ A := by
        have hd : ‖ζ - (y₀ : ℂ)‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hy₀_ball
        have htri : ‖(y₀ : ℂ) - (x : ℂ)‖ ≤ ‖ζ - (y₀ : ℂ)‖ + ‖ζ - (x : ℂ)‖ := by
          calc ‖(y₀ : ℂ) - (x : ℂ)‖ = ‖((y₀ : ℂ) - ζ) + (ζ - (x : ℂ))‖ := by ring_nf
            _ ≤ ‖(y₀ : ℂ) - ζ‖ + ‖ζ - (x : ℂ)‖ := norm_add_le _ _
            _ = ‖ζ - (y₀ : ℂ)‖ + ‖ζ - (x : ℂ)‖ := by rw [norm_sub_rev]
        change δ / 2 ≤ ‖ζ - (x : ℂ)‖
        linarith
      have hc1 : Fζ.card = 1 := le_antisymm hcard_le hpos_card
      rw [hsum_eq, hc1, Nat.cast_one, one_mul, indicator_of_mem hζA]
  have harea_pos : 0 < π * δ ^ 2 / 4 := by positivity
  have hmul : (π * δ ^ 2 / 4) *
      (∑ y ∈ F, ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖) ≤
      (π * δ ^ 2 / 4) * fockSchurRatio α δ := by
    calc (π * δ ^ 2 / 4) *
            (∑ y ∈ F, ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖)
        = ∑ y ∈ F, (π * δ ^ 2 / 4) *
            ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ y ∈ F, ∫ ζ, (ball (y : ℂ) (δ / 2)).indicator g ζ := Finset.sum_le_sum hterm
      _ = ∫ ζ, ∑ y ∈ F, (ball (y : ℂ) (δ / 2)).indicator g ζ :=
          (integral_finsetSum F fun y _ ↦ hg_int.indicator measurableSet_ball).symm
      _ ≤ ∫ ζ, A.indicator g ζ :=
          integral_mono (integrable_finsetSum F fun y _ ↦ hg_int.indicator measurableSet_ball)
            (hg_int.indicator hA_meas) hcover
      _ = (π / β) * Real.exp (-β * (δ / 2) ^ 2) := by
          rw [integral_indicator hA_meas]
          exact integral_exp_neg_mul_sq_exterior hβ (by positivity) (x : ℂ)
      _ = (π * δ ^ 2 / 4) * fockSchurRatio α δ := by
          rw [fockSchurRatio_apply]; dsimp only [β]
          have hexp : -(2 * α / 9) * (δ / 2) ^ 2 = -(α * δ ^ 2) / 18 := by ring
          rw [hexp]; field_simp [hpos.ne', hδ.ne', Real.pi_pos.ne']; ring
  exact le_of_mul_le_mul_left hmul harea_pos

/-- Off-diagonal inner-product rows of normalized Bargmann–Fock kernels over any `δ`-uniformly
discrete set `Λ ⊆ ℂ` are summable. -/
theorem summable_norm_inner_fockNormKernel_offDiag {α : ℝ} [Fact (0 < α)] {δ : ℝ} {Λ : Set ℂ}
    (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) (x : Λ) :
    Summable (fun y : {y : Λ // y ≠ x} ↦
      ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖) :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (finset_sum_norm_inner_fockNormKernel_offDiag_le hΛ x)

/-- Off-diagonal inner-product row sum bound `≤ fockSchurRatio α δ` for `δ`-uniformly discrete
normalized Bargmann–Fock kernels. -/
theorem tsum_norm_inner_fockNormKernel_offDiag_le {α : ℝ} [Fact (0 < α)] {δ : ℝ} {Λ : Set ℂ}
    (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) (x : Λ) :
    (∑' y : {y : Λ // y ≠ x}, ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖) ≤
      fockSchurRatio α δ :=
  (summable_norm_inner_fockNormKernel_offDiag hΛ x).tsum_le_of_sum_le
    (finset_sum_norm_inner_fockNormKernel_offDiag_le hΛ x)

/-- Combined off-diagonal summability and `fockSchurRatio α δ` bound ready for
`InnerProductSpace.isRieszSequence_of_schur`. -/
theorem summable_and_tsum_norm_inner_fockNormKernel_offDiag_le {α : ℝ} [Fact (0 < α)] {δ : ℝ}
    {Λ : Set ℂ} (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) (x : Λ) :
    Summable (fun y : {y : Λ // y ≠ x} ↦
      ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖) ∧
      (∑' y : {y : Λ // y ≠ x}, ‖⟪fockNormKernel α (x : ℂ), fockNormKernel α (y : ℂ)⟫_ℂ‖) ≤
        fockSchurRatio α δ :=
  ⟨summable_norm_inner_fockNormKernel_offDiag hΛ x,
    tsum_norm_inner_fockNormKernel_offDiag_le hΛ x⟩

/-- **Quantitative subcritical Riesz sequence**: if `18 ≤ α * δ ^ 2` and `Λ` is `δ`-uniformly
discrete, `(fockNormKernel α x)_{x ∈ Λ}` is a `(1 - θ, 1 + θ)`-Riesz sequence for
`θ = fockSchurRatio α δ`. -/
theorem isRieszSequence_fockNormKernel_of_eighteen_le {α : ℝ} [hα : Fact (0 < α)] {δ : ℝ}
    (hαδ : 18 ≤ α * δ ^ 2) {Λ : Set ℂ} (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) :
    InnerProductSpace.IsRieszSequence ℂ (fun x : Λ ↦ fockNormKernel α x)
      (1 - fockSchurRatio α δ) (1 + fockSchurRatio α δ) :=
  InnerProductSpace.isRieszSequence_of_schur (fun x ↦ norm_fockNormKernel x)
    (fockSchurRatio_pos hα.out hΛ.pos).le (fockSchurRatio_lt_one hα.out hΛ.pos hαδ)
    (summable_and_tsum_norm_inner_fockNormKernel_offDiag_le hΛ)

/-- **Quantitative subcritical separated interpolation**: if `18 ≤ α * δ ^ 2` and `Λ` is
`δ`-uniformly discrete, `Λ` is a `(√(1 - fockSchurRatio α δ))⁻¹`-interpolating set for
`BargmannFockSpace α`. -/
theorem isInterpolatingSet_bargmannFock_of_eighteen_le {α : ℝ} [hα : Fact (0 < α)] {δ : ℝ}
    (hαδ : 18 ≤ α * δ ^ 2) {Λ : Set ℂ} (hΛ : Metric.IsUniformlyDiscreteWith δ Λ) :
    RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ
      ((Real.sqrt (1 - fockSchurRatio α δ))⁻¹) := by
  have hθ₁ : fockSchurRatio α δ < 1 := fockSchurRatio_lt_one hα.out hΛ.pos hαδ
  have h1θ : 0 < 1 - fockSchurRatio α δ := sub_pos.mpr hθ₁
  have hθ₀ : 0 ≤ fockSchurRatio α δ := (fockSchurRatio_pos hα.out hΛ.pos).le
  have hr := isRieszSequence_fockNormKernel_of_eighteen_le (α := α) hαδ hΛ
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel α x := funext fun x ↦ normKerFun_bargmannFockSpace α x
  have hker : ∀ z ∈ Λ, RKHS.scalarKer (BargmannFockSpace α) z ≠ 0 :=
    fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero α z
  have hB : InnerProductSpace.IsBesselFamily ℂ
      (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) x) (1 + fockSchurRatio α δ) := by
    rw [hfun]; exact hr.isBesselFamily
  let M : ℝ := (Real.sqrt (1 - fockSchurRatio α δ))⁻¹
  have hM : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr h1θ)
  have hM_inv : M⁻¹ ^ 2 = 1 - fockSchurRatio α δ := by
    dsimp only [M]; rw [inv_inv, Real.sq_sqrt h1θ.le]
  have hr' : InnerProductSpace.IsRieszSequence ℂ
      (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) x) (M⁻¹ ^ 2) (1 + fockSchurRatio α δ) := by
    rwa [hfun, hM_inv]
  exact (RKHS.isInterpolatingSet_iff_isRieszSequence hker hB hM (by linarith)).mpr hr'

end SeparatedInterpolation

end Complex
