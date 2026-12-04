module

public import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.WavePacketPartition
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman

import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial
import PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.WavePacketLocalization
import PaperLib.Geometry.RealAlgebraic.MilnorThom
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import TauCeti.Topology.ConnectedComponents

/-!
# Guth Polynomial-Partitioning Wave-Packet Refinement and Parabolic Rescaling

This module develops core polynomial-partitioning wave-packet refinement and parabolic
Frostman rescaling on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Parabolic rescaling and Frostman measure scaling**: exact dilation identity for
   `PaperLib.DispersiveDivergence.fourierDispersiveOp (fun r ↦ r ^ 2)`
   (`fourierDispersiveOp_parabolicRescale_eq`), scale invariance of
   `MeasureTheory.IsFrostmanMeasure` under pushforward by `x ↦ R • x` multiplied by
   `ENNReal.ofReal (R ^ α)` (`isFrostmanMeasure_pushforward_smul`), and spacetime maximal
   integral rescaling (`lintegral_maximal_parabolicRescale_eq`).
2. **Line-polynomial incidence and Guth cellular wave-packet refinement**: core spacetime lines
   `schrodingerTubeLine`, Euclidean polynomial zero neighborhoods `polyZeroNbhd`, polynomial
   partitioning cells `polyPartitionCell`, the line-cell incidence bound `card_cells_meet_line_le`,
   segment non-crossing `schrodingerTubeLine_mem_cell_of_mem_tube_notMem_nbhd`, the cellular $L^2$
   overlap bound `schrodingerWavePacket_cellular_overlap_le`, and the off-cell tail localization
   bounds `schrodingerWavePacket_off_cell_tail_le` and
   `schrodingerWavePacket_off_cell_tail_l2_le`.

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerTubeLine`
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.polyZeroNbhd`
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.polyPartitionCell`
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore.schrodingerTubeLineMeetsCell`

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (rescaling):
  `fourierDispersiveOp_parabolicRescale_eq`, `isFrostmanMeasure_pushforward_smul`,
  `lintegral_maximal_parabolicRescale_eq`.
* `PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore` (cellular refinement):
  `schrodingerTubeLine_mem_tube`, `card_cells_meet_line_le`,
  `schrodingerTubeLine_mem_cell_of_mem_tube_notMem_nbhd`,
  `schrodingerWavePacket_cellular_overlap_le`, `schrodingerWavePacket_off_cell_tail_le`,
  `schrodingerWavePacket_off_cell_tail_l2_le`.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture*, Ann. of Math. (2)
  182 (2015), 351–389.
* L. Guth, *A restriction estimate using polynomial partitioning*, J. Amer. Math. Soc. 29 (2016),
  371–413.
* X. Du and R. Zhang, *Sharp $L^2$ estimates of the Schrödinger maximal function in higher
  dimensions*, Ann. of Math. (2) 189 (2019), 837–861.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace BigOperators
open scoped ContDiff SchwartzMap

namespace PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

open PaperLib.DispersiveDivergence

/-! ### Section 1: Parabolic Rescaling and Frostman Measure Scaling -/

section ParabolicFrostmanRescaling

private lemma integral_comp_pos_smul_euc {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) (F : EuclideanSpace ℝ (Fin n) → E) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), F ξ =
      (R ^ n : ℝ) • ∫ η : EuclideanSpace ℝ (Fin n), F (R • η) := by
  have h := MeasureTheory.Measure.integral_comp_smul
    (volume : Measure (EuclideanSpace ℝ (Fin n))) F R
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR n))] at h
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hR.ne'), one_smul]

/-- Exact parabolic rescaling identity for
`PaperLib.DispersiveDivergence.fourierDispersiveOp (fun r ↦ r ^ 2)` under positive scaling
`0 < R`. -/
theorem fourierDispersiveOp_parabolicRescale_eq {n : ℕ} {R : ℝ} (hR : 0 < R)
    (t : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    fourierDispersiveOp (fun r ↦ r ^ 2) t f x =
      (R ^ n : ℝ) • fourierDispersiveOp (fun r ↦ r ^ 2)
        (R ^ 2 * t) (fun η ↦ f (R • η)) (R • x) := by
  rw [fourierDispersiveOp_apply,
    fourierDispersiveOp_apply, smul_comm, integral_comp_pos_smul_euc hR]
  congr 2; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
  rw [show ⟪x, R • η⟫_ℝ + t * ‖R • η‖ ^ 2 = ⟪R • x, η⟫_ℝ + R ^ 2 * t * ‖η‖ ^ 2 by
    rw [real_inner_smul_right, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    ring]

private lemma ennreal_rpow_mul_div_cancel {a r : ℝ≥0∞} (ha0 : a ≠ 0) (ha_top : a ≠ ⊤)
    (α : ℝ) : a ^ α * (r / a) ^ α = r ^ α := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [ENNReal.zero_div]; rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · rw [ENNReal.zero_rpow_of_neg hlt,
        ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) ha_top).ne']
    · simp
    · rw [ENNReal.zero_rpow_of_pos hgt, mul_zero]
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · rw [ENNReal.top_div_of_ne_top ha_top]; rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · rw [ENNReal.top_rpow_of_neg hlt, mul_zero]
    · simp
    · rw [ENNReal.top_rpow_of_pos hgt,
        ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) ha_top).ne']
  lift a to ℝ≥0 using ha_top; lift r to ℝ≥0 using hr_top
  have ha_r : (0 : ℝ) < a := by exact_mod_cast pos_iff_ne_zero.mpr ha0
  have hr_r : (0 : ℝ) < r := by exact_mod_cast pos_iff_ne_zero.mpr hr0
  rw [div_eq_mul_inv, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_inv_of_pos ha_r, ← ENNReal.ofReal_mul hr_r.le,
    ENNReal.ofReal_rpow_of_pos ha_r, ENNReal.ofReal_rpow_of_pos (mul_pos hr_r (inv_pos.mpr ha_r)),
    ENNReal.ofReal_rpow_of_pos hr_r, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_r.le _),
    Real.mul_rpow hr_r.le (inv_pos.mpr ha_r).le, Real.inv_rpow ha_r.le,
    mul_left_comm ((a : ℝ) ^ α) ((r : ℝ) ^ α),
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ha_r α).ne', mul_one]

/-- Pushing forward a global `α`-Frostman measure `μ` under `x ↦ R • x` (`0 < R`) and scaling by
`ENNReal.ofReal (R ^ α)` preserves `MeasureTheory.IsFrostmanMeasure ... α C ⊤` with the exact
same Frostman constant `C`. -/
theorem isFrostmanMeasure_pushforward_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {α : ℝ} {C : ℝ≥0∞}
    (hμ : MeasureTheory.IsFrostmanMeasure μ α C ⊤) {R : ℝ} (hR : 0 < R) :
    MeasureTheory.IsFrostmanMeasure
      (ENNReal.ofReal (R ^ α) • μ.map (fun x : E ↦ R • x)) α C ⊤ := by
  refine ⟨ENNReal.zero_lt_top, hμ.const_ne_top, fun x r _ ↦ ?_⟩
  let a : ℝ≥0∞ := ENNReal.ofReal R
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hR).ne'
  have ha_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpre : (fun y : E ↦ R • y) ⁻¹' Metric.closedEBall x r =
      Metric.closedEBall (R⁻¹ • x) (r / a) := by
    ext y; simp only [Set.mem_preimage, Metric.mem_closedEBall]
    have hed : edist (R • y) x = a * edist y (R⁻¹ • x) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
        show R • y - x = R • (y - R⁻¹ • x) by rw [smul_sub, smul_inv_smul₀ hR.ne'],
        norm_smul, Real.norm_of_nonneg hR.le, ENNReal.ofReal_mul hR.le]
    rw [hed, mul_comm, ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl ha_top)]
  rw [smul_apply, smul_eq_mul, Measure.map_apply (continuous_const_smul R).measurable
    Metric.isClosed_closedEBall.measurableSet, hpre]
  calc ENNReal.ofReal (R ^ α) * μ (Metric.closedEBall (R⁻¹ • x) (r / a))
      ≤ ENNReal.ofReal (R ^ α) * (C * (r / a) ^ α) :=
        mul_le_mul_right (hμ.measure_closedEBall_le (R⁻¹ • x) le_top) _
    _ = C * (a ^ α * (r / a) ^ α) := by rw [ENNReal.ofReal_rpow_of_pos hR]; ring
    _ = C * r ^ α := by rw [ennreal_rpow_mul_div_cancel ha0 ha_top α]

/-- $L^2$ frequency-norm scaling under `η ↦ g (R • η)` for `0 < R`. -/
theorem integral_norm_sq_smul_euc {n : ℕ} {R : ℝ} (hR : 0 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫ η : EuclideanSpace ℝ (Fin n), ‖g (R • η)‖ ^ 2 =
      R ^ (-(n : ℝ)) * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
  have h := integral_comp_pos_smul_euc hR (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖g ξ‖ ^ 2)
  rw [smul_eq_mul] at h
  rw [Real.rpow_neg hR.le, Real.rpow_natCast, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n hR.ne')]
  exact h.symm

/-- Exact parabolic rescaling of the spacetime $L^2(\mu \llcorner B)$ maximal integral under
`x ↦ R • x` (`0 < R`) and Frostman measure `ν = ENNReal.ofReal (R ^ α) • μ.map (R • ·)`. -/
theorem lintegral_maximal_parabolicRescale_eq {n : ℕ} {R : ℝ} (hR : 0 < R) (α δ₀ : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫⁻ x in B, (⨆ t ∈ Set.Ioo (-δ₀) δ₀,
        ‖fourierDispersiveOp (fun r ↦ r ^ 2) t g x‖ₑ) ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (R ^ (2 * (n : ℝ) - α)) *
        ∫⁻ y in (fun x ↦ R • x) '' B,
          (⨆ τ ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀),
            ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
              (fun η ↦ g (R • η)) y‖ₑ) ^ (2 : ℝ)
          ∂(ENNReal.ofReal (R ^ α) • μ.map (fun x ↦ R • x)) := by
  let φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smulOfNeZero R hR.ne'
  have hmap_rest : (μ.map φ).restrict (φ '' B) = (μ.restrict B).map φ := by
    ext s hs; rw [Measure.restrict_apply hs, Measure.map_apply φ.continuous.measurable
      (hs.inter (φ.measurableEmbedding.measurableSet_image.mpr hB)),
      Measure.map_apply φ.continuous.measurable hs,
      Measure.restrict_apply (hs.preimage φ.continuous.measurable)]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
    exact ⟨fun ⟨hx, y, hy, hyx⟩ ↦ ⟨hx, φ.injective hyx ▸ hy⟩, fun ⟨hx, hxB⟩ ↦ ⟨hx, x, hxB, rfl⟩⟩
  have hsup : ∀ x : EuclideanSpace ℝ (Fin n),
      (⨆ t ∈ Set.Ioo (-δ₀) δ₀,
          ‖fourierDispersiveOp (fun r ↦ r ^ 2) t g x‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal (R ^ (2 * (n : ℝ))) *
          (⨆ τ ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀),
            ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
              (fun η ↦ g (R • η)) (φ x)‖ₑ) ^ (2 : ℝ) := fun x ↦ by
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have heq_sup : (⨆ t ∈ Set.Ioo (-δ₀) δ₀,
          ‖fourierDispersiveOp (fun r ↦ r ^ 2) t g x‖ₑ) =
        ENNReal.ofReal (R ^ n) *
          (⨆ τ ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀),
            ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
              (fun η ↦ g (R • η)) (φ x)‖ₑ) := by
      refine le_antisymm (iSup₂_le fun t ht ↦ ?_) ?_
      · have hτ : R ^ 2 * t ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀) := by
          rw [Set.mem_Ioo] at ht ⊢; exact ⟨by nlinarith, by nlinarith⟩
        rw [fourierDispersiveOp_parabolicRescale_eq hR t g x, Complex.real_smul,
          eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR.le n)]
        have hsup_le : ‖fourierDispersiveOp (fun r ↦ r ^ 2) (R ^ 2 * t)
            (fun η ↦ g (R • η)) (R • x)‖ₑ ≤ ⨆ τ ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀),
            ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
              (fun η ↦ g (R • η)) (φ x)‖ₑ :=
          le_iSup₂ (f := fun τ _ ↦ ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
            (fun η ↦ g (R • η)) (φ x)‖ₑ) (R ^ 2 * t) hτ
        exact mul_le_mul_of_nonneg_left hsup_le bot_le
      · simp only [ENNReal.mul_iSup]; refine iSup₂_le fun τ hτ ↦ ?_
        have ht : (R ^ 2)⁻¹ * τ ∈ Set.Ioo (-δ₀) δ₀ := by
          rw [Set.mem_Ioo] at hτ ⊢
          exact ⟨by rw [inv_mul_eq_div, lt_div_iff₀ hR2]; linarith [hτ.1],
            by rw [inv_mul_eq_div, div_lt_iff₀ hR2]; linarith [hτ.2]⟩
        refine le_iSup₂_of_le ((R ^ 2)⁻¹ * τ) ht ?_
        rw [fourierDispersiveOp_parabolicRescale_eq hR ((R ^ 2)⁻¹ * τ) g x,
          show R ^ 2 * ((R ^ 2)⁻¹ * τ) = τ by field_simp [hR2.ne'],
          Complex.real_smul, eNorm_mul]
        have h1 : ‖((R ^ n : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (R ^ n) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR.le n)]
        have hφx : φ x = R • x := rfl
        rw [h1, hφx]
    rw [heq_sup, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_pos (pow_pos hR n), ← Real.rpow_natCast R n,
      ← Real.rpow_mul hR.le, mul_comm (n : ℝ) 2]
  have hG_eq : ∫⁻ y in φ '' B, (⨆ τ ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀),
        ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
          (fun η ↦ g (R • η)) y‖ₑ) ^ (2 : ℝ) ∂(ENNReal.ofReal (R ^ α) • μ.map φ) =
      ENNReal.ofReal (R ^ α) * ∫⁻ x in B, (⨆ τ ∈ Set.Ioo (-(R ^ 2 * δ₀)) (R ^ 2 * δ₀),
        ‖fourierDispersiveOp (fun r ↦ r ^ 2) τ
          (fun η ↦ g (R • η)) (φ x)‖ₑ) ^ (2 : ℝ) ∂μ := by
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hmap_rest,
      φ.measurableEmbedding.lintegral_map]
  have hmap_eq : (ENNReal.ofReal (R ^ α) • μ.map (fun x ↦ R • x)) =
      (ENNReal.ofReal (R ^ α) • μ.map (⇑φ)) := rfl
  change ∫⁻ x in B, _ ∂μ = ENNReal.ofReal (R ^ (2 * (n : ℝ) - α)) * ∫⁻ y in φ '' B, _ ∂_
  rw [hmap_eq, hG_eq, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
    ← Real.rpow_add hR, show 2 * (n : ℝ) - α + α = 2 * (n : ℝ) by ring,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ hsup x

end ParabolicFrostmanRescaling

/-! ### Section 2: Line-Polynomial Incidence and Guth Cellular Wave-Packet Refinement -/

section CellularRefinement

/-- Core spacetime line `t ↦ (R^{1/2} v - 2 t c_θ, t)` of `schrodingerWaveTube n R δ θ v`. -/
def schrodingerTubeLine (n : ℕ) (R : ℝ) (θ v : Fin n → ℤ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (schrodingerSpatialCenter n R v - (2 * t) • schrodingerCapCenter n R θ, t)

/-- Definitional unfolding of `schrodingerTubeLine`. -/
theorem schrodingerTubeLine_def (n : ℕ) (R : ℝ) (θ v : Fin n → ℤ) :
    schrodingerTubeLine n R θ v = fun t ↦
      (schrodingerSpatialCenter n R v - (2 * t) • schrodingerCapCenter n R θ, t) := by rfl

/-- Evaluation formula for `schrodingerTubeLine`. -/
@[grind =]
theorem schrodingerTubeLine_apply (n : ℕ) (R : ℝ) (θ v : Fin n → ℤ) (t : ℝ) :
    schrodingerTubeLine n R θ v t =
      (schrodingerSpatialCenter n R v - (2 * t) • schrodingerCapCenter n R θ, t) := by rfl

/-- Affine parameterization `t ↦ a + t • b` of `schrodingerTubeLine`. -/
theorem schrodingerTubeLine_eq_add_smul (n : ℕ) (R : ℝ) (θ v : Fin n → ℤ) (t : ℝ) :
    schrodingerTubeLine n R θ v t =
      (schrodingerSpatialCenter n R v, (0 : ℝ)) +
        t • ((-2 : ℝ) • schrodingerCapCenter n R θ, (1 : ℝ)) := by
  ext i
  · simp [schrodingerTubeLine, sub_eq_add_neg]; ring
  · simp [schrodingerTubeLine]

/-- Every point on `schrodingerTubeLine` lies inside `schrodingerWaveTube n R δ θ v`. -/
theorem schrodingerTubeLine_mem_tube {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (δ : ℝ)
    (θ v : Fin n → ℤ) (t : ℝ) :
    schrodingerTubeLine n R θ v t ∈ schrodingerWaveTube n R δ θ v := by
  simp only [mem_schrodingerWaveTube_iff, schrodingerTubeLine_apply, sub_sub_cancel_left,
    neg_add_cancel, norm_zero]
  exact Real.rpow_nonneg hR _

/-- Closed Euclidean `r`-neighborhood of the zero locus `{z | MvPolynomial.eval z P = 0}` in
`EuclideanSpace ℝ (Fin m)`. -/
def polyZeroNbhd {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ z : EuclideanSpace ℝ (Fin m),
    MvPolynomial.eval (WithLp.equiv 2 (Fin m → ℝ) z) P = 0 ∧ dist x z ≤ r}

/-- Definitional unfolding of `polyZeroNbhd`. -/
theorem polyZeroNbhd_def {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (r : ℝ) :
    polyZeroNbhd P r = {x : EuclideanSpace ℝ (Fin m) | ∃ z : EuclideanSpace ℝ (Fin m),
      MvPolynomial.eval (WithLp.equiv 2 (Fin m → ℝ) z) P = 0 ∧ dist x z ≤ r} := by rfl

/-- Membership criterion for `polyZeroNbhd`. -/
@[grind =]
theorem mem_polyZeroNbhd_iff {m : ℕ} {P : MvPolynomial (Fin m) ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ polyZeroNbhd P r ↔ ∃ z : EuclideanSpace ℝ (Fin m),
      MvPolynomial.eval (WithLp.equiv 2 (Fin m → ℝ) z) P = 0 ∧ dist x z ≤ r := by rfl

/-- Connected component cell of `EuclideanSpace ℝ (Fin m) \ Z(P)` indexed by
`c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}`. -/
def polyPartitionCell {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ hy : MvPolynomial.eval (WithLp.equiv 2 (Fin m → ℝ) x) P ≠ 0,
    ConnectedComponents.mk ⟨WithLp.equiv 2 (Fin m → ℝ) x, hy⟩ = c}

/-- Definitional unfolding of `polyPartitionCell`. -/
theorem polyPartitionCell_def {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}) :
    polyPartitionCell P c =
      {x : EuclideanSpace ℝ (Fin m) |
        ∃ hy : MvPolynomial.eval (WithLp.equiv 2 (Fin m → ℝ) x) P ≠ 0,
          ConnectedComponents.mk ⟨WithLp.equiv 2 (Fin m → ℝ) x, hy⟩ = c} := by rfl

/-- Membership criterion for `polyPartitionCell`. -/
@[grind =]
theorem mem_polyPartitionCell_iff {m : ℕ} {P : MvPolynomial (Fin m) ℝ}
    {c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ polyPartitionCell P c ↔
      ∃ hy : MvPolynomial.eval (WithLp.equiv 2 (Fin m → ℝ) x) P ≠ 0,
        ConnectedComponents.mk ⟨WithLp.equiv 2 (Fin m → ℝ) x, hy⟩ = c := by rfl

/-- Every polynomial partitioning cell `polyPartitionCell P c` is Borel measurable. -/
theorem measurableSet_polyPartitionCell {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}) :
    MeasurableSet (polyPartitionCell P c) := by
  classical
  let U : Set (Fin m → ℝ) := {y | MvPolynomial.eval y P ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const
  rcases eq_or_ne (polyPartitionCell P c) ∅ with he | hne
  · rw [he]; exact MeasurableSet.empty
  obtain ⟨x₀, hx₀, hmk₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hEq : polyPartitionCell P c =
      (WithLp.equiv 2 (Fin m → ℝ)) ⁻¹'
        connectedComponentIn U (WithLp.equiv 2 (Fin m → ℝ) x₀) := by
    ext x; simp only [mem_polyPartitionCell_iff, Set.mem_preimage]
    refine ⟨fun ⟨hx, hmk⟩ ↦ ?_, fun hxK ↦ ?_⟩
    · rw [← (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx hx₀).mp
        (hmk.trans hmk₀.symm)]
      exact mem_connectedComponentIn hx
    · have hxU : WithLp.equiv 2 (Fin m → ℝ) x ∈ U := connectedComponentIn_subset U _ hxK
      exact ⟨hxU, hmk₀.symm ▸ (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        hxU hx₀).mpr (connectedComponentIn_eq hxK).symm⟩
  rw [hEq]
  exact hU_open.connectedComponentIn.measurableSet.preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable

/-- Predicate asserting that the core spacetime line `schrodingerTubeLine n R θ v` enters the
polynomial partitioning cell `polyPartitionCell P c`. -/
def schrodingerTubeLineMeetsCell (n : ℕ) (R : ℝ) (P : MvPolynomial (Fin (n + 1)) ℝ)
    (θ v : Fin n → ℤ)
    (c : ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0}) : Prop :=
  ∃ t : ℝ, MeasureTheory.euclidSnoc (d := n + 1) (schrodingerTubeLine n R θ v t).1
    (schrodingerTubeLine n R θ v t).2 ∈ polyPartitionCell P c

/-- Definitional unfolding of `schrodingerTubeLineMeetsCell`. -/
theorem schrodingerTubeLineMeetsCell_def (n : ℕ) (R : ℝ) (P : MvPolynomial (Fin (n + 1)) ℝ)
    (θ v : Fin n → ℤ)
    (c : ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0}) :
    schrodingerTubeLineMeetsCell n R P θ v c =
      (∃ t : ℝ, MeasureTheory.euclidSnoc (d := n + 1) (schrodingerTubeLine n R θ v t).1
        (schrodingerTubeLine n R θ v t).2 ∈ polyPartitionCell P c) := by rfl

private lemma natDegree_aeval_linear_le {m : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (a b : Fin m → ℝ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)
      P).natDegree ≤ P.totalDegree := by
  classical
  let f : Fin m → Polynomial ℝ := fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X
  have hf_deg : ∀ i : Fin m, (f i).natDegree ≤ 1 := fun i ↦ (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  conv_lhs => rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun (s : Fin m →₀ ℕ) hs ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_pow, MvPolynomial.aeval_X]
  refine (Polynomial.natDegree_C_mul_le (P.coeff s) _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i ∈ s.support, ((f i) ^ (s i)).natDegree
      ≤ ∑ i ∈ s.support, s i * (f i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ s.support, s i :=
        Finset.sum_le_sum fun i _ ↦ by simpa using Nat.mul_le_mul_left (s i) (hf_deg i)
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

private lemma eval_aeval_linear {m : ℕ} (P : MvPolynomial (Fin m) ℝ) (a b : Fin m → ℝ)
    (t : ℝ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)
      P).eval t = MvPolynomial.eval (a + t • b) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, hp, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm t (b i)]

/-- **Line-polynomial incidence bound**: for a nonzero polynomial `P : MvPolynomial (Fin m) ℝ`
of total degree at most `D`, any affine line `t ↦ a + t • b` intersects at most `D + 1`
connected components of `{y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}`. -/
theorem card_cells_meet_line_le {m D : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (_hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ D) (a b : Fin m → ℝ) :
    Nat.card {c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0} //
      ∃ t : ℝ, ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
        ConnectedComponents.mk ⟨a + t • b, hy⟩ = c} ≤ D + 1 := by
  classical
  let U : Set (Fin m → ℝ) := {y | MvPolynomial.eval y P ≠ 0}
  let Sub := {c : ConnectedComponents U // ∃ t : ℝ, ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
    ConnectedComponents.mk ⟨a + t • b, hy⟩ = c}
  by_cases hall : ∀ t : ℝ, MvPolynomial.eval (a + t • b) P = 0
  · have _ : IsEmpty Sub := ⟨fun ⟨_, t, hy, _⟩ ↦ hy (hall t)⟩; simp
  push Not at hall; obtain ⟨t₀, ht₀⟩ := hall
  let q : Polynomial ℝ :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) P
  have hq_ne : q ≠ 0 := fun hq0 ↦ ht₀ <| by
    have h0 : q.eval t₀ = 0 := by rw [hq0, Polynomial.eval_zero]
    rwa [eval_aeval_linear P a b t₀] at h0
  let S : Finset ℝ := q.roots.toFinset
  have hS_card : S.card ≤ D := (Multiset.toFinset_card_le q.roots).trans
    ((Polynomial.card_roots' q).trans ((natDegree_aeval_linear_le P a b).trans hP_deg))
  let toRank : Sub → Fin (D + 1) := fun c ↦
    ⟨(S.filter (· < Classical.choose c.2)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hS_card)⟩
  have h_inj : Function.Injective toRank := by
    intro c₁ c₂ h_eq
    let t₁ := Classical.choose c₁.2; let t₂ := Classical.choose c₂.2
    have hc₁ := Classical.choose_spec c₁.2; have hc₂ := Classical.choose_spec c₂.2
    have hcard_eq : (S.filter (· < t₁)).card = (S.filter (· < t₂)).card := by
      simpa [toRank, t₁, t₂] using congrArg Fin.val h_eq
    have hconn_of_le : ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ →
        (S.filter (· < u₁)).card = (S.filter (· < u₂)).card →
        q.eval u₁ ≠ 0 → q.eval u₂ ≠ 0 →
        ∀ u ∈ Set.Icc u₁ u₂, MvPolynomial.eval (a + u • b) P ≠ 0 := by
      intro u₁ u₂ hu₁₂ hce hq₁ hq₂ u hu
      have hfeq := Finset.eq_of_subset_of_card_le (fun r hr ↦ by
        rw [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, lt_of_lt_of_le hr.2 hu₁₂⟩) hce.symm.le
      rw [← eval_aeval_linear P a b u]; intro h0
      have huS : u ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0)
      rcases eq_or_lt_of_le hu.1 with rfl | _; · exact hq₁ h0
      rcases eq_or_lt_of_le hu.2 with rfl | hu₂_lt; · exact hq₂ h0
      have hu_mem : u ∈ S.filter (· < u₂) := Finset.mem_filter.mpr ⟨huS, hu₂_lt⟩
      rw [← hfeq, Finset.mem_filter] at hu_mem; linarith [hu_mem.2]
    have hq₁ : q.eval t₁ ≠ 0 := by rw [eval_aeval_linear P a b t₁]; exact hc₁.1
    have hq₂ : q.eval t₂ ≠ 0 := by rw [eval_aeval_linear P a b t₂]; exact hc₂.1
    have hmk_eq : ConnectedComponents.mk (⟨a + t₁ • b, hc₁.1⟩ : ↥U) =
        ConnectedComponents.mk (⟨a + t₂ • b, hc₂.1⟩ : ↥U) := by
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hc₁.1 hc₂.1]
      rcases le_total t₁ t₂ with hle | hle
      · have himg_sub : (fun u : ℝ ↦ a + u • b) '' Set.Icc t₁ t₂ ⊆ U := by
          rintro _ ⟨u, hu, rfl⟩; exact hconn_of_le hle hcard_eq hq₁ hq₂ u hu
        have himg_conn := (isConnected_Icc hle).isPreconnected.image (fun u : ℝ ↦ a + u • b)
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        exact connectedComponentIn_eq (himg_conn.subset_connectedComponentIn
          ⟨t₁, ⟨le_rfl, hle⟩, rfl⟩ himg_sub ⟨t₂, ⟨hle, le_rfl⟩, rfl⟩)
      · have himg_sub : (fun u : ℝ ↦ a + u • b) '' Set.Icc t₂ t₁ ⊆ U := by
          rintro _ ⟨u, hu, rfl⟩; exact hconn_of_le hle hcard_eq.symm hq₂ hq₁ u hu
        have himg_conn := (isConnected_Icc hle).isPreconnected.image (fun u : ℝ ↦ a + u • b)
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        exact (connectedComponentIn_eq (himg_conn.subset_connectedComponentIn
          ⟨t₂, ⟨le_rfl, hle⟩, rfl⟩ himg_sub ⟨t₁, ⟨hle, le_rfl⟩, rfl⟩)).symm
    exact Subtype.ext (hc₁.2.symm.trans (hmk_eq.trans hc₂.2))
  have _ : Finite Sub := Finite.of_injective toRank h_inj
  let _ : Fintype Sub := Fintype.ofFinite Sub
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective toRank h_inj).trans_eq (Fintype.card_fin (D + 1))

/-- `Finset.card` form of `card_cells_meet_line_le` for any `[Fintype]` instance on
`ConnectedComponents {y | MvPolynomial.eval y P ≠ 0}`. -/
theorem card_filter_cells_meet_line_le {m D : ℕ} {P : MvPolynomial (Fin m) ℝ}
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ D) (a b : Fin m → ℝ)
    [Fintype (ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0})]
    [DecidablePred fun c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0} ↦
      ∃ t : ℝ, ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
        ConnectedComponents.mk
          (⟨a + t • b, hy⟩ : {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}) = c] :
    (Finset.univ.filter fun c : ConnectedComponents {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0} ↦
      ∃ t : ℝ, ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
        ConnectedComponents.mk
          (⟨a + t • b, hy⟩ : {y : Fin m → ℝ | MvPolynomial.eval y P ≠ 0}) = c).card ≤ D + 1 := by
  classical
  have h := card_cells_meet_line_le hP_ne hP_deg a b
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h

private lemma dist_euclidSnoc_same_time {n : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    dist (MeasureTheory.euclidSnoc (d := n + 1) x₁ t)
      (MeasureTheory.euclidSnoc (d := n + 1) x₂ t) = dist x₁ x₂ := by
  have hsq : ‖MeasureTheory.euclidSnoc (d := n + 1) x₁ t -
      MeasureTheory.euclidSnoc (d := n + 1) x₂ t‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp_rw [show ∀ i : Fin n, ‖(MeasureTheory.euclidSnoc (d := n + 1) x₁ t -
        MeasureTheory.euclidSnoc (d := n + 1) x₂ t) (Fin.castSucc i)‖ ^ 2 = ‖(x₁ - x₂) i‖ ^ 2
      from fun i ↦ by simp [MeasureTheory.euclidSnoc_apply, i.isLt],
      show (MeasureTheory.euclidSnoc (d := n + 1) x₁ t -
        MeasureTheory.euclidSnoc (d := n + 1) x₂ t) (Fin.last n) = 0 by
        simp [MeasureTheory.euclidSnoc_apply], norm_zero, sq, mul_zero, add_zero]
  simpa only [dist_eq_norm] using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Straight-segment non-crossing lemma**: if `(x, t) ∈ schrodingerWaveTube n R δ θ v`,
`euclidSnoc x t ∉ polyZeroNbhd P (R ^ (1/2 + δ))`, and `euclidSnoc x t` lies in cell `c`, then the
tube core point `schrodingerTubeLine n R θ v t` also lies in cell `c`. -/
theorem schrodingerTubeLine_mem_cell_of_mem_tube_notMem_nbhd {n : ℕ} {R δ : ℝ}
    {P : MvPolynomial (Fin (n + 1)) ℝ}
    {c : ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0}}
    {θ v : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (htube : (x, t) ∈ schrodingerWaveTube n R δ θ v)
    (hnot : MeasureTheory.euclidSnoc (d := n + 1) x t ∉ polyZeroNbhd P (R ^ (1 / 2 + δ)))
    (hcell : MeasureTheory.euclidSnoc (d := n + 1) x t ∈ polyPartitionCell P c) :
    MeasureTheory.euclidSnoc (d := n + 1) (schrodingerTubeLine n R θ v t).1
      (schrodingerTubeLine n R θ v t).2 ∈ polyPartitionCell P c := by
  let p₀ : EuclideanSpace ℝ (Fin (n + 1)) := MeasureTheory.euclidSnoc (d := n + 1) x t
  let p₁ : EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasureTheory.euclidSnoc (d := n + 1) (schrodingerTubeLine n R θ v t).1
      (schrodingerTubeLine n R θ v t).2
  have hdist_le : dist p₀ p₁ ≤ R ^ (1 / 2 + δ) := by
    change dist (MeasureTheory.euclidSnoc (d := n + 1) x t)
      (MeasureTheory.euclidSnoc (d := n + 1) (schrodingerTubeLine n R θ v t).1
        (schrodingerTubeLine n R θ v t).2) ≤ R ^ (1 / 2 + δ)
    rw [schrodingerTubeLine_apply, dist_euclidSnoc_same_time, dist_eq_norm]
    rw [mem_schrodingerWaveTube_iff] at htube; dsimp only at htube
    refine le_of_eq_of_le (congrArg norm ?_) htube
    ext i; simp [sub_eq_add_neg]; ring
  have hseg_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      MvPolynomial.eval (WithLp.equiv 2 (Fin (n + 1) → ℝ) ((1 - s) • p₀ + s • p₁)) P ≠ 0 := by
    intro s hs hzero; apply hnot; refine ⟨(1 - s) • p₀ + s • p₁, hzero, ?_⟩
    have hdiff : p₀ - ((1 - s) • p₀ + s • p₁) = s • (p₀ - p₁) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs.1, ← dist_eq_norm]
    exact (mul_le_mul hs.2 hdist_le dist_nonneg zero_le_one).trans_eq (one_mul _)
  let U : Set (Fin (n + 1) → ℝ) := {y | MvPolynomial.eval y P ≠ 0}
  let γ : ℝ → Fin (n + 1) → ℝ := fun s ↦ WithLp.equiv 2 (Fin (n + 1) → ℝ) ((1 - s) • p₀ + s • p₁)
  have himg_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ U := by rintro _ ⟨s, hs, rfl⟩; exact hseg_ne s hs
  have himg_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).isPreconnected.image γ
      ((PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
  have hy₁ : WithLp.equiv 2 (Fin (n + 1) → ℝ) p₁ ∈ U := by
    rw [show WithLp.equiv 2 (Fin (n + 1) → ℝ) p₁ = γ 1 by simp [γ]]
    exact hseg_ne 1 ⟨zero_le_one, le_rfl⟩
  have hy₀_eq : γ 0 = WithLp.equiv 2 (Fin (n + 1) → ℝ) p₀ := by ext i; simp [γ]
  have hy₁_eq : γ 1 = WithLp.equiv 2 (Fin (n + 1) → ℝ) p₁ := by ext i; simp [γ]
  have hcc := connectedComponentIn_eq (himg_conn.subset_connectedComponentIn
    ⟨0, ⟨le_rfl, zero_le_one⟩, hy₀_eq⟩ himg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, hy₁_eq⟩)
  refine ⟨hy₁, ?_⟩
  rw [← hcell.2, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hy₁ hcell.1]
  exact hcc.symm

private lemma continuous_finset_prod_euc {ι E : Type*} [TopologicalSpace E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_schrodingerFreqPartition_euc {n : ℕ} (R : ℝ) (θ : Fin n → ℤ) :
    Continuous (schrodingerFreqPartition n R θ) := by
  rw [show schrodingerFreqPartition n R θ = fun ξ ↦ ∏ i : Fin n,
      schrodingerUnitBump1D ((ξ i - schrodingerCapCenter n R θ i) / schrodingerCapScale R)
    from funext (schrodingerFreqPartition_apply n R θ)]
  exact continuous_finset_prod_euc Finset.univ fun i _ ↦
    contDiff_schrodingerUnitBump1D.continuous.comp
    (((PiLp.continuous_apply 2 _ i).sub continuous_const).div_const _)

private lemma schrodingerWavePacket_coeff_sq_summable {n : ℕ} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) (θ : Fin n → ℤ) :
    Summable fun v : Fin n → ℤ ↦ ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 := by
  have hL : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR]
  let hχ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ (schrodingerFreqPartition n R θ ξ : ℂ) * g ξ
  by_cases hI : ∫ ξ : EuclideanSpace ℝ (Fin n), ‖hχ ξ‖ ^ 2 = 0
  · have hmem_χ : MemLp hχ 2 volume := hg.of_le_mul (c := 1)
      ((Complex.continuous_ofReal.comp
        (continuous_schrodingerFreqPartition_euc R θ)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by
          rw [one_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ)]
          exact mul_le_of_le_one_left (norm_nonneg _) (schrodingerFreqPartition_le_one θ ξ))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (by simpa using hmem_χ.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)).mp hI
    have hzero_coeff : ∀ v : Fin n → ℤ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 = 0 := fun v ↦ by
      have hint0 : ∫ ξ : EuclideanSpace ℝ (Fin n), hχ ξ * Complex.exp (Complex.I *
          (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun ξ hξ ↦ by
          have hχ0 : hχ ξ = 0 := by simpa using sq_eq_zero_iff.mp hξ
          simp [hχ0])
      rw [schrodingerWavePacketCoeff_def]
      change ‖(((2 * schrodingerCapScale R) ^ n : ℝ)⁻¹ : ℂ) * ∫ ξ, hχ ξ * _‖ ^ 2 = 0
      rw [hint0, mul_zero, norm_zero, sq, mul_zero]
    simp_rw [hzero_coeff]; exact summable_zero
  · have htsum_ne : ∑' v : Fin n → ℤ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 ≠ 0 := by
      rw [schrodingerWavePacket_cap_parseval hR θ hg]; exact mul_ne_zero (inv_ne_zero hL.ne') hI
    by_contra hns; exact htsum_ne (tsum_eq_zero_of_not_summable hns)

private lemma schrodingerWavePacket_l2_summable {n : ℕ} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) (θ : Fin n → ℤ) :
    Summable fun v : Fin n → ℤ ↦
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 := by
  have hpt : ∀ v : Fin n → ℤ, ∫ ξ, ‖schrodingerWavePacket R g θ v ξ‖ ^ 2 =
      ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 * ∫ ξ, (schrodingerEnlargedFreqCutoff n R θ ξ) ^ 2 :=
    fun v ↦ by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
      rw [schrodingerWavePacket_apply, norm_mul, norm_mul, show (-Complex.I *
          (⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℂ)) =
          ((-⟪schrodingerSpatialCenter n R v, ξ - schrodingerCapCenter n R θ⟫_ℝ : ℝ) : ℂ) *
            Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (schrodingerEnlargedFreqCutoff_nonneg θ ξ), mul_pow]
  simp_rw [hpt]; exact (schrodingerWavePacket_coeff_sq_summable hR hg θ).mul_right _

/-- **Guth cellular wave-packet $L^2$ overlap bound**: summing the $L^2$ energies of all
wave packets whose core spacetime line `schrodingerTubeLine n R θ v` enters cell `c`, across all
cells `c` of a nonzero degree-`≤ D` polynomial `P`, is at most `(D + 1) * ∫ ξ, ‖g ξ‖ ^ 2`. -/
theorem schrodingerWavePacket_cellular_overlap_le {n D : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ D)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : MemLp g 2 volume) :
    ∑' c : ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0},
      ∑ θ ∈ schrodingerCapGrid n R,
        ∑' v : {v : Fin n → ℤ // schrodingerTubeLineMeetsCell n R P θ v c},
          ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g θ v.1 ξ‖ ^ 2 ≤
      ((D + 1 : ℕ) : ℝ) * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
  classical
  have hR0 : 0 < R := by linarith
  have _ := PaperLib.MvPolynomial.finite_connectedComponents_eval_ne_zero P
  let _ := Fintype.ofFinite (ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0})
  let E : (Fin n → ℤ) → (Fin n → ℤ) → ℝ := fun θ v ↦
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g θ v ξ‖ ^ 2
  have hE_nn : ∀ θ v, 0 ≤ E θ v := fun θ v ↦ integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [show ∀ c θ, ∑' v : {v : Fin n → ℤ // schrodingerTubeLineMeetsCell n R P θ v c},
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖schrodingerWavePacket R g θ v.1 ξ‖ ^ 2 =
      ∑' v : Fin n → ℤ, if schrodingerTubeLineMeetsCell n R P θ v c then E θ v else 0 from
    fun c θ ↦ by
      change ∑' v : ↥{v : Fin n → ℤ | schrodingerTubeLineMeetsCell n R P θ v c}, E θ v.1 = _
      rw [tsum_subtype {v : Fin n → ℤ | schrodingerTubeLineMeetsCell n R P θ v c} (E θ)]
      exact tsum_congr fun v ↦ Set.indicator_apply _ (E θ) v]
  have hsumm : ∀ c θ, Summable fun v : Fin n → ℤ ↦
      if schrodingerTubeLineMeetsCell n R P θ v c then E θ v else 0 := fun c θ ↦
    Summable.of_nonneg_of_le (fun v ↦ by split_ifs <;> [exact hE_nn θ v; exact le_rfl])
      (fun v ↦ by split_ifs <;> [exact le_rfl; exact hE_nn θ v])
      (schrodingerWavePacket_l2_summable hR0 hg θ)
  have hcell_bd : ∀ θ v : Fin n → ℤ,
      ((Finset.univ : Finset
          (ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0})).filter
        fun c ↦ schrodingerTubeLineMeetsCell n R P θ v c).card ≤ D + 1 := by
    intro θ v
    let a := WithLp.equiv 2 (Fin (n + 1) → ℝ)
      (MeasureTheory.euclidSnoc (d := n + 1) (schrodingerSpatialCenter n R v) 0)
    let b := WithLp.equiv 2 (Fin (n + 1) → ℝ)
      (MeasureTheory.euclidSnoc (d := n + 1) ((-2 : ℝ) • schrodingerCapCenter n R θ) 1)
    have hline_eq : ∀ t : ℝ, WithLp.equiv 2 (Fin (n + 1) → ℝ)
        (MeasureTheory.euclidSnoc (d := n + 1) (schrodingerTubeLine n R θ v t).1
          (schrodingerTubeLine n R θ v t).2) = a + t • b := fun t ↦ by
      ext j; simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, schrodingerTubeLine_apply,
        WithLp.equiv_apply, MeasureTheory.euclidSnoc_apply]
      by_cases hj : j.1 < n <;> simp [hj, sub_eq_add_neg]; ring
    let _ : DecidablePred fun c : ConnectedComponents
        {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0} ↦
        ∃ t : ℝ, ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
          ConnectedComponents.mk
            (⟨a + t • b, hy⟩ : {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0}) = c :=
      Classical.decPred _
    refine (Finset.card_le_card (t := Finset.univ.filter fun c ↦ ∃ t : ℝ,
        ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
          ConnectedComponents.mk (⟨a + t • b, hy⟩ : _) = c) fun c hc ↦ ?_).trans
      (card_filter_cells_meet_line_le hP_ne hP_deg a b)
    rw [Finset.mem_filter] at hc ⊢
    rcases hc.2 with ⟨t, ht⟩; rw [mem_polyPartitionCell_iff, hline_eq t] at ht
    exact ⟨hc.1, ⟨t, ht⟩⟩
  rw [tsum_fintype, Finset.sum_comm]
  simp_rw [show ∀ θ : Fin n → ℤ, ∑ c, ∑' v : Fin n → ℤ,
        (if schrodingerTubeLineMeetsCell n R P θ v c then E θ v else 0) =
      ∑' v : Fin n → ℤ, ∑ c, (if schrodingerTubeLineMeetsCell n R P θ v c then E θ v else 0)
    from fun θ ↦ (Summable.tsum_finsetSum fun c _ ↦ hsumm c θ).symm]
  calc ∑ θ ∈ schrodingerCapGrid n R, ∑' v : Fin n → ℤ,
        ∑ c, (if schrodingerTubeLineMeetsCell n R P θ v c then E θ v else 0)
      ≤ ∑ θ ∈ schrodingerCapGrid n R, ∑' v : Fin n → ℤ, ((D + 1 : ℕ) : ℝ) * E θ v := by
        refine Finset.sum_le_sum fun θ _ ↦ Summable.tsum_le_tsum (fun v ↦ ?_)
          (summable_sum fun c _ ↦ hsumm c θ)
          ((schrodingerWavePacket_l2_summable hR0 hg θ).mul_left _)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcell_bd θ v) (hE_nn θ v)
    _ = ((D + 1 : ℕ) : ℝ) * ∑ θ ∈ schrodingerCapGrid n R, ∑' v : Fin n → ℤ, E θ v := by
        simp_rw [tsum_mul_left, ← Finset.mul_sum]
    _ ≤ ((D + 1 : ℕ) : ℝ) * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (schrodingerWavePacket_l2_bessel hR hg) (Nat.cast_nonneg _)

/-- **Off-cell wave-packet tail localization**: on `polyPartitionCell P c \ polyZeroNbhd P
(R ^ (1/2 + δ))` for `|t| ≤ R`, any finite sum of inactive wave packets
(`¬ schrodingerTubeLineMeetsCell n R P p.1 p.2 c`) decays faster than any negative power of
`R ^ δ`. -/
theorem schrodingerWavePacket_off_cell_tail_le (n N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (P : MvPolynomial (Fin (n + 1)) ℝ)
        (c : ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0})
        (g : EuclideanSpace ℝ (Fin n) → ℂ)
        (S_off : Finset ((Fin n → ℤ) × (Fin n → ℤ)))
        (_hS_off : ∀ p ∈ S_off, ¬ schrodingerTubeLineMeetsCell n R P p.1 p.2 c)
        (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        t ∈ Set.Icc (-R) R →
        MeasureTheory.euclidSnoc (d := n + 1) x t ∈ polyPartitionCell P c →
        MeasureTheory.euclidSnoc (d := n + 1) x t ∉ polyZeroNbhd P (R ^ (1 / 2 + δ)) →
        ‖∑ p ∈ S_off, fourierDispersiveOp (fun r ↦ r ^ 2) t
            (schrodingerWavePacket R g p.1 p.2) x‖ ≤
          C * R ^ (-((N : ℝ) * δ)) *
            ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ := by
  obtain ⟨C, hC_pos, hloc⟩ := schrodingerWavePacket_tube_localization n N hδ
  refine ⟨C, hC_pos, fun {R} hR P c g S_off hS_off t x ht hcell hnot ↦ ?_⟩
  calc ‖∑ p ∈ S_off, fourierDispersiveOp (fun r ↦ r ^ 2) t
          (schrodingerWavePacket R g p.1 p.2) x‖
      ≤ ∑ p ∈ S_off, ‖fourierDispersiveOp (fun r ↦ r ^ 2) t
          (schrodingerWavePacket R g p.1 p.2) x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ S_off, C * R ^ (-((N : ℝ) * δ)) * ‖schrodingerWavePacketCoeff R g p.1 p.2‖ := by
        refine Finset.sum_le_sum fun p hp ↦ hloc hR g p.1 p.2 t x ht fun htube ↦ ?_
        exact hS_off p hp ⟨t, schrodingerTubeLine_mem_cell_of_mem_tube_notMem_nbhd htube hnot hcell⟩
    _ = C * R ^ (-((N : ℝ) * δ)) * ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ :=
        (Finset.mul_sum _ _ _).symm

/-- $L^2$-energy form of `schrodingerWavePacket_off_cell_tail_le` via Cauchy–Schwarz and single-cap
Parseval (`schrodingerWavePacket_cap_parseval`). -/
theorem schrodingerWavePacket_off_cell_tail_l2_le (n N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ (P : MvPolynomial (Fin (n + 1)) ℝ)
        (c : ConnectedComponents {y : Fin (n + 1) → ℝ | MvPolynomial.eval y P ≠ 0})
        {g : EuclideanSpace ℝ (Fin n) → ℂ}, MemLp g 2 volume →
        ∀ (S_off : Finset ((Fin n → ℤ) × (Fin n → ℤ))),
        (∀ p ∈ S_off, ¬ schrodingerTubeLineMeetsCell n R P p.1 p.2 c) →
        (∀ p ∈ S_off, p.1 ∈ schrodingerCapGrid n R) →
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
        t ∈ Set.Icc (-R) R →
        MeasureTheory.euclidSnoc (d := n + 1) x t ∈ polyPartitionCell P c →
        MeasureTheory.euclidSnoc (d := n + 1) x t ∉ polyZeroNbhd P (R ^ (1 / 2 + δ)) →
        ‖∑ p ∈ S_off, fourierDispersiveOp (fun r ↦ r ^ 2) t
            (schrodingerWavePacket R g p.1 p.2) x‖ ≤
          C * Real.sqrt (S_off.card : ℝ) * R ^ ((n : ℝ) / 4 - (N : ℝ) * δ) *
            Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2) := by
  classical
  obtain ⟨C₀, hC₀_pos, htail⟩ := schrodingerWavePacket_off_cell_tail_le n N hδ
  refine ⟨C₀ * Real.sqrt ((2 * Real.pi) ^ (-(n : ℝ))), by positivity,
    fun {R} hR P c {g} hg S_off hS_off hS_grid t x ht hcell hnot ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hcs : (∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖) ^ 2 ≤
      (S_off.card : ℝ) * ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S_off (fun _ ↦ (1 : ℝ))
      (fun p ↦ ‖schrodingerWavePacketCoeff R g p.1 p.2‖)
  have hg_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖g ξ‖ ^ 2) volume := by
    simpa using hg.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hhint_g : ∀ θ : Fin n → ℤ,
      Integrable (fun ξ ↦ schrodingerFreqPartition n R θ ξ * ‖g ξ‖ ^ 2) volume := fun θ ↦
    hg_sq.bdd_mul (continuous_schrodingerFreqPartition_euc R θ).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ)]
        exact schrodingerFreqPartition_le_one θ ξ)
  have hL_pos : 0 < (2 * schrodingerCapScale R) ^ n := by positivity [schrodingerCapScale_pos hR0]
  let Sv : (Fin n → ℤ) → Finset (Fin n → ℤ) := fun θ ↦ (S_off.filter (·.1 = θ)).image Prod.snd
  have hsum_coeff : ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ ^ 2 ≤
      ((2 * schrodingerCapScale R) ^ n)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin n), ‖g ξ‖ ^ 2 := by
    have hsplit : ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ ^ 2 =
        ∑ θ ∈ S_off.image Prod.fst, ∑ v ∈ Sv θ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 := by
      refine Eq.trans (Finset.sum_fiberwise_of_maps_to (s := S_off) (t := S_off.image Prod.fst)
        (g := Prod.fst) (fun p hp ↦ Finset.mem_image_of_mem _ hp) _).symm
        (Finset.sum_congr rfl fun θ _ ↦ ?_)
      have hinj : ∀ p₁ ∈ S_off.filter (fun p ↦ p.1 = θ), ∀ p₂ ∈ S_off.filter (fun p ↦ p.1 = θ),
          p₁.2 = p₂.2 → p₁ = p₂ := fun p₁ h1 p₂ h2 hsnd ↦ by
        rw [Finset.mem_filter] at h1 h2; exact Prod.ext (h1.2.trans h2.2.symm) hsnd
      exact (Finset.sum_image (f := fun v ↦ ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2)
        hinj).trans (Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]) |>.symm
    calc ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ ^ 2
        = ∑ θ ∈ S_off.image Prod.fst, ∑ v ∈ Sv θ, ‖schrodingerWavePacketCoeff R g θ v‖ ^ 2 :=
          hsplit
      _ ≤ ∑ θ ∈ schrodingerCapGrid n R, ((2 * schrodingerCapScale R) ^ n)⁻¹ *
            ∫ ξ, schrodingerFreqPartition n R θ ξ * ‖g ξ‖ ^ 2 :=
          ((Finset.sum_le_sum fun θ _ ↦ by
            rw [← schrodingerWavePacket_cap_parseval hR0 θ hg]
            exact (schrodingerWavePacket_coeff_sq_summable hR0 hg θ).sum_le_tsum (Sv θ)
              fun _ _ ↦ sq_nonneg _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun θ hθ ↦ by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ; exact hS_grid p hp) fun _ _ _ ↦
            mul_nonneg (inv_nonneg.mpr hL_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _))).trans
          (Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hhint_g θ)
              (ae_of_all _ fun ξ ↦ by
                dsimp only; rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (schrodingerFreqPartition_nonneg θ ξ), mul_pow, sq]
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
                  (schrodingerFreqPartition_nonneg θ ξ) (schrodingerFreqPartition_le_one θ ξ))
                  (sq_nonneg _))) (inv_nonneg.mpr hL_pos.le))
      _ = ((2 * schrodingerCapScale R) ^ n)⁻¹ *
            ∑ θ ∈ schrodingerCapGrid n R, ∫ ξ, schrodingerFreqPartition n R θ ξ * ‖g ξ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * schrodingerCapScale R) ^ n)⁻¹ * ∫ ξ, ‖g ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by
            rw [← integral_finsetSum _ fun θ _ ↦ hhint_g θ]
            exact integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ Finset.sum_nonneg fun θ _ ↦
              mul_nonneg (schrodingerFreqPartition_nonneg θ ξ) (sq_nonneg _)) hg_sq
              (ae_of_all _ fun ξ ↦ by
                dsimp only; rw [← Finset.sum_mul]
                exact mul_le_of_le_one_left (sq_nonneg _)
                  (sum_schrodingerFreqPartition_le_one hR ξ))) (inv_nonneg.mpr hL_pos.le)
  have hscale_eq : ((2 * schrodingerCapScale R) ^ n)⁻¹ =
      (2 * Real.pi) ^ (-(n : ℝ)) * R ^ ((n : ℝ) / 2) := by
    rw [schrodingerCapScale_apply, ← mul_assoc, mul_pow, mul_inv,
      ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (R ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul hR0.le,
      ← Real.rpow_neg hR0.le]; congr 2; ring
  have hcs_sqrt : ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ ≤
      Real.sqrt (S_off.card : ℝ) * (Real.sqrt ((2 * Real.pi) ^ (-(n : ℝ))) *
        R ^ ((n : ℝ) / 4) * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2)) := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h2 := Real.sqrt_le_sqrt hsum_coeff
    rw [hscale_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow (R ^ ((n : ℝ) / 2)), ← Real.rpow_mul hR0.le,
      show (n : ℝ) / 2 * (1 / 2 : ℝ) = (n : ℝ) / 4 by ring] at h2; exact h2
  calc ‖∑ p ∈ S_off, fourierDispersiveOp (fun r ↦ r ^ 2) t
          (schrodingerWavePacket R g p.1 p.2) x‖
      ≤ C₀ * R ^ (-((N : ℝ) * δ)) * ∑ p ∈ S_off, ‖schrodingerWavePacketCoeff R g p.1 p.2‖ :=
        htail hR P c g S_off hS_off t x ht hcell hnot
    _ ≤ C₀ * R ^ (-((N : ℝ) * δ)) * (Real.sqrt (S_off.card : ℝ) *
          (Real.sqrt ((2 * Real.pi) ^ (-(n : ℝ))) * R ^ ((n : ℝ) / 4) *
            Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2))) := mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
    _ = C₀ * Real.sqrt ((2 * Real.pi) ^ (-(n : ℝ))) * Real.sqrt (S_off.card : ℝ) *
          R ^ ((n : ℝ) / 4 - (N : ℝ) * δ) * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2) := by
        rw [show C₀ * R ^ (-((N : ℝ) * δ)) * (Real.sqrt (S_off.card : ℝ) *
              (Real.sqrt ((2 * Real.pi) ^ (-(n : ℝ))) * R ^ ((n : ℝ) / 4) *
                Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2))) =
            C₀ * Real.sqrt ((2 * Real.pi) ^ (-(n : ℝ))) * Real.sqrt (S_off.card : ℝ) *
              (R ^ (-((N : ℝ) * δ)) * R ^ ((n : ℝ) / 4)) * Real.sqrt (∫ ξ, ‖g ξ‖ ^ 2) by ring,
          ← Real.rpow_add hR0, show -((N : ℝ) * δ) + (n : ℝ) / 4 =
            (n : ℝ) / 4 - (N : ℝ) * δ by ring]

end CellularRefinement


/-! ### Section 4: Non-Degenerate Witness -/

section Witness

/-- Non-degenerate witness exercising the polynomial line-incidence bound (`D = 2`, `m = 2`),
core tube membership, and Frostman pushforward scaling (`α = 1`, `R = 2`). -/
example :
    let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 - 1
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    (P ≠ 0 ∧ P.totalDegree ≤ 2 ∧
      Nat.card {c : ConnectedComponents {y : Fin 2 → ℝ | MvPolynomial.eval y P ≠ 0} //
        ∃ t : ℝ, ∃ hy : MvPolynomial.eval (a + t • b) P ≠ 0,
          ConnectedComponents.mk ⟨a + t • b, hy⟩ = c} ≤ 3) ∧
    (schrodingerTubeLine 1 4 0 0 1 ∈ schrodingerWaveTube 1 4 (1 / 4) 0 0) ∧
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ MeasureTheory.IsFrostmanMeasure
      (ENNReal.ofReal ((2 : ℝ) ^ (1 : ℝ)) •
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x : ℝ ↦ (2 : ℝ) • x)) 1 C ⊤ := by
  have hne : (MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℝ))) h0
    simp at hev
  have hdeg : (MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
    rw [show (MvPolynomial.X 0 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-1 : ℝ) by simp [sub_eq_add_neg]]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_pow _ _).trans (by simp))
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
  have _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C', hC'_top, hFrost'⟩ := MeasureTheory.isFrostmanMeasure_top_of_isFiniteMeasure
    (zero_le_one : (0 : ℝ) ≤ 1) MeasureTheory.isFrostmanMeasure_volume_restrict_Icc
  exact ⟨⟨hne, hdeg, card_cells_meet_line_le hne hdeg (fun _ ↦ 0)
    (fun i ↦ if i = 0 then 1 else 0)⟩,
    schrodingerTubeLine_mem_tube (by norm_num) (1 / 4) 0 0 1,
    ⟨C', hC'_top, isFrostmanMeasure_pushforward_smul hFrost' (by norm_num)⟩⟩

end Witness

end PaperLib.Analysis.HarmonicAnalysis.DecouplingOscillatoryCore

end
