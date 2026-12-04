module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Chae–Walker $L^1$–$W^{1,1}$–$W_1$ Density Interpolation and Total-Variation Bridges

This module establishes the Chae–Walker Gagliardo–Nirenberg-type density interpolation inequality
bounding the squared $L^1$ distance between two nonnegative continuously differentiable densities on
`EuclideanSpace ℝ (Fin d)` (for all dimensions `d : ℕ`, including `d = 0`) by the product of their
first-order Sobolev norm sum and the $1$-Wasserstein distance between their induced measures, along
with general measure-difference and total-variation bridges on arbitrary measurable spaces
(M. Chae and S. G. Walker, *Statistics & Probability Letters* 163 (2020), 108771):

1. **Eventwise and total-variation density bounds on arbitrary measurable spaces**:
   `MeasureTheory.abs_withDensity_real_sub_le_integral_abs_sub`,
   `MeasureTheory.iSup_abs_withDensity_real_sub_le_integral_abs_sub`, and
   `MeasureTheory.tvDist_withDensity_le_integral_abs_sub`.
2. **Radial tent mollifier and explicit dimensional constant**:
   `MeasureTheory.chaeWalkerConst` (`chaeWalkerConst_def`, `chaeWalkerConst_pos`), defined
   uniformly across all dimensions `d : ℕ` via the closed unit ball volume and the integral of the
   radial tent profile `u ↦ max (1 - ‖u‖) 0`.
3. **Chae–Walker $L^1$–$W^{1,1}$–$W_1$ density interpolation**:
   `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_mul_fderiv_wasserstein`,
   `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_mul_wasserstein`, the compactly supported
   probability specialization
   `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_of_hasCompactSupport`, and the eventwise
   squared measure-difference corollaries
   `MeasureTheory.abs_withDensity_real_sub_sq_le_chaeWalkerConst_mul_wasserstein` and
   `MeasureTheory.abs_withDensity_real_sub_sq_le_chaeWalkerConst_of_hasCompactSupport`.
4. **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)`**:
   `MeasureTheory.exists_contDiff_hasCompactSupport_density_chaeWalker_witness` (compactly supported
   $C^1$ spline probability densities with strictly positive $L^1$ distance and finite $W_1$) and
   `MeasureTheory.not_exists_l1_sq_le_mul_wasserstein_without_fderiv` (proving necessity of the
   first-order Fréchet derivative terms via rescaled disjoint-support spline densities).

## Main declarations

- `MeasureTheory.abs_withDensity_real_sub_le_integral_abs_sub`,
  `MeasureTheory.iSup_abs_withDensity_real_sub_le_integral_abs_sub`,
  `MeasureTheory.tvDist_withDensity_le_integral_abs_sub`.
- `MeasureTheory.chaeWalkerConst`, `MeasureTheory.chaeWalkerConst_def`,
  `MeasureTheory.chaeWalkerConst_pos`.
- `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_mul_fderiv_wasserstein`,
  `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_mul_wasserstein`,
  `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_of_hasCompactSupport`,
  `MeasureTheory.abs_withDensity_real_sub_sq_le_chaeWalkerConst_mul_wasserstein`,
  `MeasureTheory.abs_withDensity_real_sub_sq_le_chaeWalkerConst_of_hasCompactSupport`.
- `MeasureTheory.exists_contDiff_hasCompactSupport_density_chaeWalker_witness`,
  `MeasureTheory.not_exists_l1_sq_le_mul_wasserstein_without_fderiv`.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Measure-difference and total-variation bounds against $L^1$ density norms -/

section WithDensityBounds

variable {X : Type*} [MeasurableSpace X]

private lemma withDensity_ofReal_real_apply (μ : Measure X) {p : X → ℝ}
    (hp : 0 ≤ᵐ[μ] p) (hp_int : Integrable p μ) {A : Set X} (hA : MeasurableSet A) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (p x)).real A = ∫ x in A, p x ∂μ := by
  have hpA : 0 ≤ᵐ[μ.restrict A] p := ae_restrict_of_ae hp
  have hnonneg : 0 ≤ ∫ x in A, p x ∂μ := integral_nonneg_of_ae hpA
  rw [measureReal_def, withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn hpA,
    ENNReal.toReal_ofReal hnonneg]

/-- On any measurable space, the absolute difference of the real masses assigned to a measurable
event `A` by two measures with `μ`-almost everywhere nonnegative `μ`-integrable densities `p` and
`q` is at most the `L¹(μ)` distance `∫ x, |p x - q x| ∂μ`. -/
theorem abs_withDensity_real_sub_le_integral_abs_sub
    (μ : Measure X) {p q : X → ℝ} (hp : 0 ≤ᵐ[μ] p) (hq : 0 ≤ᵐ[μ] q)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) {A : Set X} (hA : MeasurableSet A) :
    |(μ.withDensity fun x ↦ ENNReal.ofReal (p x)).real A -
        (μ.withDensity fun x ↦ ENNReal.ofReal (q x)).real A| ≤
      ∫ x, |p x - q x| ∂μ := by
  rw [withDensity_ofReal_real_apply μ hp hp_int hA,
    withDensity_ofReal_real_apply μ hq hq_int hA,
    ← integral_sub hp_int.integrableOn hq_int.integrableOn]
  calc
    |∫ x in A, (p x - q x) ∂μ|
        ≤ ∫ x in A, |p x - q x| ∂μ :=
          (Real.norm_eq_abs _).symm.trans_le
            (norm_integral_le_integral_norm (μ := μ.restrict A) (fun x ↦ p x - q x))
    _ ≤ ∫ x, |p x - q x| ∂μ :=
          setIntegral_le_integral (hp_int.sub hq_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)

/-- On any measurable space, the supremum over all measurable events `A` of the absolute difference
of the real masses of `μ.withDensity (ENNReal.ofReal ∘ p)` and
`μ.withDensity (ENNReal.ofReal ∘ q)` is at most `∫ x, |p x - q x| ∂μ`. -/
theorem iSup_abs_withDensity_real_sub_le_integral_abs_sub
    (μ : Measure X) {p q : X → ℝ} (hp : 0 ≤ᵐ[μ] p) (hq : 0 ≤ᵐ[μ] q)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    (⨆ (A : Set X) (_ : MeasurableSet A),
      |(μ.withDensity fun x ↦ ENNReal.ofReal (p x)).real A -
          (μ.withDensity fun x ↦ ENNReal.ofReal (q x)).real A|) ≤
      ∫ x, |p x - q x| ∂μ := by
  have hnonneg : 0 ≤ ∫ x, |p x - q x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · have : Nonempty (MeasurableSet A) := ⟨hA⟩
    exact ciSup_le fun hA' ↦ abs_withDensity_real_sub_le_integral_abs_sub μ hp hq hp_int hq_int hA'
  · have : IsEmpty (MeasurableSet A) := ⟨hA⟩
    simpa [Real.iSup_of_isEmpty] using hnonneg

/-- On any measurable space, the real total-variation distance `tvDist` between the finite measures
`μ.withDensity (ENNReal.ofReal ∘ p)` and `μ.withDensity (ENNReal.ofReal ∘ q)` of two `μ`-almost
everywhere nonnegative `μ`-integrable densities is at most `∫ x, |p x - q x| ∂μ`. -/
theorem tvDist_withDensity_le_integral_abs_sub
    (μ : Measure X) {p q : X → ℝ} (hp : 0 ≤ᵐ[μ] p) (hq : 0 ≤ᵐ[μ] q)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) :
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) ≤
      ∫ x, |p x - q x| ∂μ := by
  let P := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  let Q := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hp_int.2
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hq_int.2
  have hpos_int : Integrable (fun x ↦ max (p x - q x) 0) μ :=
    ((hp_int.sub hq_int).sup (integrable_zero _ _ _)).congr (ae_of_all _ fun _ ↦ rfl)
  have hneg_int : Integrable (fun x ↦ max (q x - p x) 0) μ :=
    ((hq_int.sub hp_int).sup (integrable_zero _ _ _)).congr (ae_of_all _ fun _ ↦ rfl)
  have h1 : ∀ A, MeasurableSet A →
      P A ≤ Q A + ENNReal.ofReal (∫ x, max (p x - q x) 0 ∂μ) := by
    intro A hA
    have hle : P.real A ≤ Q.real A + ∫ x, max (p x - q x) 0 ∂μ := by
      rw [withDensity_ofReal_real_apply μ hp hp_int hA,
        withDensity_ofReal_real_apply μ hq hq_int hA, ← sub_le_iff_le_add',
        ← integral_sub hp_int.integrableOn hq_int.integrableOn]
      exact (integral_mono (hp_int.sub hq_int).integrableOn hpos_int.integrableOn
        fun x ↦ le_max_left _ _).trans
        (setIntegral_le_integral hpos_int (ae_of_all _ fun _ ↦ le_max_right _ _))
    calc
      P A = ENNReal.ofReal (P.real A) :=
            (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
      _ ≤ ENNReal.ofReal (Q.real A + ∫ x, max (p x - q x) 0 ∂μ) :=
            ENNReal.ofReal_le_ofReal hle
      _ = Q A + ENNReal.ofReal (∫ x, max (p x - q x) 0 ∂μ) := by
            rw [ENNReal.ofReal_add measureReal_nonneg
              (integral_nonneg fun x ↦ le_max_right (p x - q x) (0 : ℝ)),
              measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q A)]
  have h2 : ∀ A, MeasurableSet A →
      Q A ≤ P A + ENNReal.ofReal (∫ x, max (q x - p x) 0 ∂μ) := by
    intro A hA
    have hle : Q.real A ≤ P.real A + ∫ x, max (q x - p x) 0 ∂μ := by
      rw [withDensity_ofReal_real_apply μ hp hp_int hA,
        withDensity_ofReal_real_apply μ hq hq_int hA, ← sub_le_iff_le_add',
        ← integral_sub hq_int.integrableOn hp_int.integrableOn]
      exact (integral_mono (hq_int.sub hp_int).integrableOn hneg_int.integrableOn
        fun x ↦ le_max_left _ _).trans
        (setIntegral_le_integral hneg_int (ae_of_all _ fun _ ↦ le_max_right _ _))
    calc
      Q A = ENNReal.ofReal (Q.real A) :=
            (ENNReal.ofReal_toReal (measure_ne_top Q A)).symm
      _ ≤ ENNReal.ofReal (P.real A + ∫ x, max (q x - p x) 0 ∂μ) :=
            ENNReal.ofReal_le_ofReal hle
      _ = P A + ENNReal.ofReal (∫ x, max (q x - p x) 0 ∂μ) := by
            rw [ENNReal.ofReal_add measureReal_nonneg
              (integral_nonneg fun x ↦ le_max_right (q x - p x) (0 : ℝ)),
              measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P A)]
  have hetv : etvDist P Q ≤ ENNReal.ofReal (∫ x, |p x - q x| ∂μ) := by
    refine (etvDist_le_of_forall_le_add h1 h2).trans_eq ?_
    refine (ENNReal.ofReal_add (integral_nonneg fun x ↦ le_max_right (p x - q x) (0 : ℝ))
      (integral_nonneg fun x ↦ le_max_right (q x - p x) (0 : ℝ))).symm.trans ?_
    rw [← integral_add hpos_int hneg_int]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rcases le_total (q x) (p x) with hqp | hpq
    · rw [max_eq_left (sub_nonneg.mpr hqp), max_eq_right (sub_nonpos.mpr hqp),
        abs_of_nonneg (sub_nonneg.mpr hqp), add_zero]
    · rw [max_eq_right (sub_nonpos.mpr hpq), max_eq_left (sub_nonneg.mpr hpq),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq), zero_add]
  rw [tvDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _))

end WithDensityBounds

/-! ### 2. Radial tent mollifier and explicit Chae–Walker constant -/

section TentMollifier

private def tentProfile (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (1 - ‖u‖) 0

private lemma tentProfile_nonneg (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentProfile d u :=
  le_max_right _ _

private lemma tentProfile_continuous (d : ℕ) : Continuous (tentProfile d) :=
  (continuous_const.sub continuous_norm).max continuous_const

private lemma tentProfile_eq_zero_of_notMem_closedBall (d : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    tentProfile d u = 0 := by
  have hgt : 1 < ‖u‖ := by simpa [mem_closedBall, dist_zero_right] using hu
  exact max_eq_right (by linarith)

private lemma tentProfile_hasCompactSupport (d : ℕ) : HasCompactSupport (tentProfile d) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) fun u hu ↦ ?_
  by_contra hnot
  exact hu (tentProfile_eq_zero_of_notMem_closedBall d hnot)

private lemma tentProfile_integrable (d : ℕ) : Integrable (tentProfile d) :=
  (tentProfile_continuous d).integrable_of_hasCompactSupport (tentProfile_hasCompactSupport d)

private lemma tentProfile_lipschitz (d : ℕ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    |tentProfile d u₁ - tentProfile d u₂| ≤ ‖u₁ - u₂‖ := by
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := by
    intro a b
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
      exact sub_le_iff_le_add'.mpr (max_le (h1.trans (add_le_add_left (le_max_left b 0) _))
        (add_nonneg (le_max_right b 0) (abs_nonneg _)))
    · have h2 : b ≤ a + |a - b| := by linarith [neg_abs_le (a - b)]
      exact sub_le_iff_le_add'.mpr (max_le (h2.trans (add_le_add_left (le_max_left a 0) _))
        (add_nonneg (le_max_right a 0) (abs_nonneg _)))
  refine (hmax (1 - ‖u₁‖) (1 - ‖u₂‖)).trans ?_
  rw [show (1 - ‖u₁‖) - (1 - ‖u₂‖) = -(‖u₁‖ - ‖u₂‖) by ring, abs_neg]
  exact abs_norm_sub_norm_le u₁ u₂

private lemma unitClosedBall_volume_real_pos (d : ℕ) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
  have hle : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measure_mono ball_subset_closedBall
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top.ne
  exact ENNReal.toReal_pos (hpos.trans_le hle).ne' hfin

private lemma tentProfile_integral_pos (d : ℕ) :
    0 < ∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 (1 / 2)
  have hB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real B := by
    have h1 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B :=
      measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) (by positivity)
    exact ENNReal.toReal_pos h1.ne' measure_ball_lt_top.ne
  have hle_on : ∀ u ∈ B, (1 / 2 : ℝ) ≤ tentProfile d u := by
    intro u hu
    have hnorm : ‖u‖ < 1 / 2 := by simpa [B, mem_ball, dist_zero_right] using hu
    exact le_trans (by linarith) (le_max_left (1 - ‖u‖) 0)
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ)) B volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  calc
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real B * (1 / 2) := by positivity
    _ = ∫ _ in B, (1 / 2 : ℝ) := by simp [smul_eq_mul]
    _ ≤ ∫ u in B, tentProfile d u :=
          setIntegral_mono_on hconst_int (tentProfile_integrable d).integrableOn
            isOpen_ball.measurableSet hle_on
    _ ≤ ∫ u, tentProfile d u :=
          setIntegral_le_integral (tentProfile_integrable d)
            (ae_of_all _ (tentProfile_nonneg d))

/-- Explicit dimensional constant in the Chae–Walker $L^1$–$W^{1,1}$–$W_1$ density interpolation
inequality on `EuclideanSpace ℝ (Fin d)`, given for every `d : ℕ` (including `d = 0`) by eight
times the Lebesgue volume of the closed Euclidean unit ball divided by the integral of the radial
tent profile `u ↦ max (1 - ‖u‖) 0`. -/
@[expose] def chaeWalkerConst (d : ℕ) : ℝ :=
  8 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
    ∫ u : EuclideanSpace ℝ (Fin d), max (1 - ‖u‖) 0

/-- Definitional unfolding of `MeasureTheory.chaeWalkerConst`. -/
theorem chaeWalkerConst_def (d : ℕ) :
    chaeWalkerConst d =
      8 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        ∫ u : EuclideanSpace ℝ (Fin d), max (1 - ‖u‖) 0 := rfl

/-- The dimensional constant `MeasureTheory.chaeWalkerConst d` is strictly positive in every
dimension `d : ℕ`. -/
theorem chaeWalkerConst_pos (d : ℕ) : 0 < chaeWalkerConst d :=
  div_pos (mul_pos (by positivity) (unitClosedBall_volume_real_pos d)) (tentProfile_integral_pos d)

private def tentKernel (d : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε ^ d)⁻¹ * (∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u)⁻¹ * tentProfile d (ε⁻¹ • z)

private lemma tentKernel_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentKernel d ε z := by
  have hZ := (tentProfile_integral_pos d).le
  have h1 := tentProfile_nonneg d (ε⁻¹ • z)
  unfold tentKernel
  positivity

private lemma tentKernel_continuous (d : ℕ) (ε : ℝ) :
    Continuous (tentKernel d ε) :=
  continuous_const.mul ((tentProfile_continuous d).comp (continuous_const_smul ε⁻¹))

private lemma tentKernel_eq_zero_of_notMem_closedBall (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε) :
    tentKernel d ε z = 0 := by
  have hgt : ε < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
  have hu : ε⁻¹ • z ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      not_le]
    calc
      1 = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ < ε⁻¹ * ‖z‖ := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hε)
  simp [tentKernel, tentProfile_eq_zero_of_notMem_closedBall d hu]

private lemma tentKernel_integrable (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (tentKernel d ε) := by
  refine (tentKernel_continuous d ε).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε) fun z hz ↦ ?_
  by_contra hnot
  exact hz (tentKernel_eq_zero_of_notMem_closedBall d hε hnot)

private lemma tentKernel_integral_eq_one (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : EuclideanSpace ℝ (Fin d), tentKernel d ε z = 1 := by
  have hZ : (∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u) ≠ 0 :=
    (tentProfile_integral_pos d).ne'
  have hεd : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'
  unfold tentKernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (tentProfile d) hε.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

end TentMollifier

/-! ### 3. Mollified sign Lipschitz and Sobolev approximation lemmas -/

section MollifierEstimates

private lemma integral_norm_translate_sub_le (d : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (hg_int : Integrable g) (hdg_int : Integrable (fderiv ℝ g))
    (z : EuclideanSpace ℝ (Fin d)) :
    (∫ y : EuclideanSpace ℝ (Fin d), ‖g (y + z) - g y‖) ≤
      ‖z‖ * ∫ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ g u‖ := by
  have hdg_cont : Continuous (fderiv ℝ g) := hg_diff.continuous_fderiv one_ne_zero
  have hg_d : Differentiable ℝ g := hg_diff.differentiable one_ne_zero
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d), ‖g (y + z) - g y‖ ≤
      ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ g (y + t • z)‖ * ‖z‖ := by
    intro y
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ g (y + s • z)) (fderiv ℝ g (y + t • z) z) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ y + s • z) z t := by
        simpa using ((hasDerivAt_id t).smul_const z).const_add y
      exact (hg_d (y + t • z)).hasFDerivAt.comp_hasDerivAt t hlin
    have hcont_t : Continuous (fun s : ℝ ↦ fderiv ℝ g (y + s • z) z) :=
      (hdg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_t.intervalIntegrable 0 1)
    have hy1 : y + (1 : ℝ) • z = y + z := by simp
    have hy0 : y + (0 : ℝ) • z = y := by simp
    rw [hy1, hy0] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hnorm_cont : Continuous (fun s : ℝ ↦ ‖fderiv ℝ g (y + s • z)‖ * ‖z‖) :=
      (hdg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).norm.mul
        continuous_const
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hcont_t.norm.integrableOn_Icc hnorm_cont.integrableOn_Icc
        fun t ↦ ContinuousLinearMap.le_opNorm (fderiv ℝ g (y + t • z)) z)
  have hsub_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y + z) - g y) :=
    (hg_int.comp_add_right z).sub hg_int
  have hlin_lhs : ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d), ‖g (y + z) - g y‖) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ‖g (y + z) - g y‖ :=
    ofReal_integral_eq_lintegral_ofReal hsub_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
  have hmeas_joint : Measurable (Function.uncurry
      (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (‖fderiv ℝ g (y + t • z)‖ * ‖z‖))) := by
    have hcont_joint : Continuous
        (fun ty : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ g (ty.2 + ty.1 • z)‖ * ‖z‖) :=
      (hdg_cont.comp (continuous_snd.add (continuous_fst.smul continuous_const))).norm.mul
        continuous_const
    exact hcont_joint.measurable.ennreal_ofReal
  have hineq : ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d), ‖g (y + z) - g y‖) ≤
      ENNReal.ofReal (‖z‖ * ∫ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ g u‖) := by
    rw [hlin_lhs]
    calc
      (∫⁻ y : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ‖g (y + z) - g y‖)
          ≤ ∫⁻ y : EuclideanSpace ℝ (Fin d), ∫⁻ t in Icc (0 : ℝ) 1,
              ENNReal.ofReal (‖fderiv ℝ g (y + t • z)‖ * ‖z‖) := by
            refine lintegral_mono fun y ↦ ?_
            have hcont_y : Continuous (fun t : ℝ ↦ ‖fderiv ℝ g (y + t • z)‖ * ‖z‖) :=
              (hdg_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).norm.mul
                continuous_const
            rw [← ofReal_integral_eq_lintegral_ofReal hcont_y.integrableOn_Icc
              (ae_of_all _ fun _ ↦ by positivity)]
            exact ENNReal.ofReal_le_ofReal (hpt y)
      _ = ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (‖fderiv ℝ g (y + t • z)‖ * ‖z‖) :=
            (lintegral_lintegral_swap hmeas_joint.aemeasurable).symm
      _ = ∫⁻ _ in Icc (0 : ℝ) 1,
            ENNReal.ofReal (‖z‖ * ∫ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ g u‖) := by
            refine lintegral_congr fun t ↦ ?_
            rw [lintegral_add_right_eq_self
              (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖fderiv ℝ g u‖ * ‖z‖)) (t • z),
              ← ofReal_integral_eq_lintegral_ofReal
                (hdg_int.norm.mul_const ‖z‖) (ae_of_all _ fun _ ↦ by positivity),
              integral_mul_const, mul_comm]
      _ = ENNReal.ofReal (‖z‖ * ∫ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ g u‖) := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
            simp
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg z) (integral_nonneg fun _ ↦ norm_nonneg _))).mp hineq

private def mollifiedSign (d : ℕ) (ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d), tentKernel d ε (x - y) * ψ y

private lemma mollifiedSign_kernel_integrable (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_abs : ∀ y, |ψ y| = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ tentKernel d ε (x - y) * ψ y) := by
  refine ((tentKernel_integrable d hε).comp_sub_left x).mono'
    ((((tentKernel_continuous d ε).comp (continuous_const.sub continuous_id)).measurable.mul
      hψ_meas).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, hψ_abs y, mul_one, abs_of_nonneg (tentKernel_nonneg d hε _)]

private lemma mollifiedSign_abs_le_one (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_abs : ∀ y, |ψ y| = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |mollifiedSign d ε ψ x| ≤ 1 := by
  unfold mollifiedSign
  calc
    |∫ y : EuclideanSpace ℝ (Fin d), tentKernel d ε (x - y) * ψ y|
        ≤ ∫ y : EuclideanSpace ℝ (Fin d), ‖tentKernel d ε (x - y) * ψ y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ = ∫ y : EuclideanSpace ℝ (Fin d), tentKernel d ε (x - y) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, hψ_abs y, mul_one,
            abs_of_nonneg (tentKernel_nonneg d hε _)]
    _ = ∫ z : EuclideanSpace ℝ (Fin d), tentKernel d ε z :=
          integral_sub_left_eq_self (tentKernel d ε) volume x
    _ = 1 := tentKernel_integral_eq_one d hε

private lemma mollifiedSign_lipschitz_raw (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_meas : Measurable ψ) (hψ_abs : ∀ y, |ψ y| = 1)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    |mollifiedSign d ε ψ x₁ - mollifiedSign d ε ψ x₂| ≤
      (2 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
          (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
        (∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u) / ε) * dist x₁ x₂ := by
  let V_d : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let Z_d : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u
  have hZ_pos : 0 < Z_d := tentProfile_integral_pos d
  let S : Set (EuclideanSpace ℝ (Fin d)) := closedBall x₁ ε ∪ closedBall x₂ ε
  have hS_meas : MeasurableSet S := (isClosed_closedBall.union isClosed_closedBall).measurableSet
  have hS_lt_top : volume S < ⊤ :=
    ((isCompact_closedBall x₁ ε).union (isCompact_closedBall x₂ ε)).measure_lt_top
  have hdiff_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      tentKernel d ε (x₁ - y) * ψ y - tentKernel d ε (x₂ - y) * ψ y) :=
    (mollifiedSign_kernel_integrable d hε hψ_meas hψ_abs x₁).sub
      (mollifiedSign_kernel_integrable d hε hψ_meas hψ_abs x₂)
  have hvanish : ∀ y ∉ S,
      tentKernel d ε (x₁ - y) * ψ y - tentKernel d ε (x₂ - y) * ψ y = 0 := by
    intro y hy
    have hy1 : x₁ - y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
      intro h1; apply hy; left
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      simpa [mem_closedBall, dist_zero_right] using h1
    have hy2 : x₂ - y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε := by
      intro h2; apply hy; right
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      simpa [mem_closedBall, dist_zero_right] using h2
    rw [tentKernel_eq_zero_of_notMem_closedBall d hε hy1,
      tentKernel_eq_zero_of_notMem_closedBall d hε hy2, zero_mul, sub_self]
  let B_diff : ℝ := (ε ^ d)⁻¹ * Z_d⁻¹ * (ε⁻¹ * dist x₁ x₂)
  have hpt_S : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖tentKernel d ε (x₁ - y) * ψ y - tentKernel d ε (x₂ - y) * ψ y‖ ≤ B_diff := by
    intro y
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, hψ_abs y, mul_one]
    dsimp only [tentKernel, B_diff, Z_d]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε ^ d)⁻¹ * Z_d⁻¹)]
    gcongr
    refine (tentProfile_lipschitz d _ _).trans ?_
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hε.le), dist_eq_norm]
  have hvol_S : (volume : Measure (EuclideanSpace ℝ (Fin d))).real S ≤ 2 * ε ^ d * V_d := by
    have h1 := Measure.addHaar_real_closedBall'
      (volume : Measure (EuclideanSpace ℝ (Fin d))) x₁ hε.le
    have h2 := Measure.addHaar_real_closedBall'
      (volume : Measure (EuclideanSpace ℝ (Fin d))) x₂ hε.le
    rw [finrank_euclideanSpace_fin] at h1 h2
    have hunion := measureReal_union_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (closedBall x₁ ε) (closedBall x₂ ε)
    dsimp only [S, V_d] at hunion ⊢
    linarith
  have heq_set : mollifiedSign d ε ψ x₁ - mollifiedSign d ε ψ x₂ =
      ∫ y in S, (tentKernel d ε (x₁ - y) * ψ y - tentKernel d ε (x₂ - y) * ψ y) := by
    unfold mollifiedSign
    rw [← integral_sub (mollifiedSign_kernel_integrable d hε hψ_meas hψ_abs x₁)
      (mollifiedSign_kernel_integrable d hε hψ_meas hψ_abs x₂),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
  rw [heq_set]
  calc
    |∫ y in S, (tentKernel d ε (x₁ - y) * ψ y - tentKernel d ε (x₂ - y) * ψ y)|
        ≤ ∫ y in S, ‖tentKernel d ε (x₁ - y) * ψ y - tentKernel d ε (x₂ - y) * ψ y‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ _ in S, B_diff :=
          integral_mono hdiff_int.norm.integrableOn
            (integrableOn_const (hs := hS_lt_top.ne)) hpt_S
    _ = (volume : Measure (EuclideanSpace ℝ (Fin d))).real S * B_diff := by simp [smul_eq_mul]
    _ ≤ (2 * ε ^ d * V_d) * B_diff := mul_le_mul_of_nonneg_right hvol_S (by positivity)
    _ = (2 * V_d / Z_d / ε) * dist x₁ x₂ := by
          dsimp only [B_diff]
          have hεd : ε ^ d ≠ 0 := pow_ne_zero d hε.ne'
          field_simp [hε.ne', hZ_pos.ne', hεd]

private lemma mollifiedSign_approx_le (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {g ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hg_diff : ContDiff ℝ 1 g)
    (hg_int : Integrable g) (hdg_int : Integrable (fderiv ℝ g))
    (hψ_meas : Measurable ψ) (hψ_abs : ∀ y, |ψ y| = 1) (hψ_mul : ∀ y, ψ y * g y = |g y|)
    (hψε_g_int : Integrable (fun x ↦ mollifiedSign d ε ψ x * g x)) :
    (∫ x, |g x|) - (∫ x, mollifiedSign d ε ψ x * g x) ≤
      ε * ∫ u, ‖fderiv ℝ g u‖ := by
  have hK_nn : ∀ z, 0 ≤ tentKernel d ε z := tentKernel_nonneg d hε
  have hK_int : Integrable (tentKernel d ε) := tentKernel_integrable d hε
  have hK_one : ∫ z, tentKernel d ε z = 1 := tentKernel_integral_eq_one d hε
  have hψε_conv : ∀ x, mollifiedSign d ε ψ x = ∫ z, tentKernel d ε z * ψ (x - z) := by
    intro x
    have := integral_sub_left_eq_self (fun z ↦ tentKernel d ε z * ψ (x - z)) volume x
    simpa [mollifiedSign, sub_sub_cancel] using this
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun zx ↦ tentKernel d ε zx.1 * (|g zx.2| - ψ (zx.2 - zx.1) * g zx.2)
  have hF_meas : Measurable F :=
    ((tentKernel_continuous d ε).measurable.comp measurable_fst).mul
      ((hg_diff.continuous.abs.measurable.comp measurable_snd).sub
        ((hψ_meas.comp (measurable_snd.sub measurable_fst)).mul
          (hg_diff.continuous.measurable.comp measurable_snd)))
  have hF_nn : ∀ zx, 0 ≤ F zx := by
    intro zx
    refine mul_nonneg (hK_nn zx.1) (sub_nonneg.mpr ?_)
    calc
      ψ (zx.2 - zx.1) * g zx.2 ≤ |ψ (zx.2 - zx.1) * g zx.2| := le_abs_self _
      _ = |g zx.2| := by rw [abs_mul, hψ_abs, one_mul]
  have hF_int : Integrable F (volume.prod volume) := by
    refine (hK_int.mul_prod (hg_int.abs.const_mul 2)).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun zx ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn zx)]
    dsimp only [F]
    refine mul_le_mul_of_nonneg_left ?_ (hK_nn zx.1)
    have hle1 : -|g zx.2| ≤ ψ (zx.2 - zx.1) * g zx.2 := by
      have := neg_abs_le (ψ (zx.2 - zx.1) * g zx.2)
      simpa [abs_mul, hψ_abs] using this
    linarith
  have hF_lhs : (∫ x, ∫ z, F (z, x)) =
      (∫ x, |g x|) - ∫ x, mollifiedSign d ε ψ x * g x := by
    rw [← integral_sub hg_int.abs hψε_g_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hz1 : Integrable (fun z ↦ tentKernel d ε z * |g x|) := hK_int.mul_const |g x|
    have hz2 : Integrable (fun z ↦ tentKernel d ε z * ψ (x - z) * g x) := by
      have hpres : Integrable (fun z ↦ tentKernel d ε z * ψ (x - z)) := by
        have := (mollifiedSign_kernel_integrable d hε hψ_meas hψ_abs x).comp_sub_left x
        simpa [sub_sub_cancel] using this
      exact hpres.mul_const (g x)
    have heq : (fun z ↦ F (z, x)) =
        fun z ↦ tentKernel d ε z * |g x| - tentKernel d ε z * ψ (x - z) * g x := by
      ext z; dsimp only [F]; ring
    rw [heq, integral_sub hz1 hz2, integral_mul_const, hK_one, one_mul,
      integral_mul_const, ← hψε_conv x]
  have hslice_le : ∀ z, (∫ x, F (z, x)) ≤
      tentKernel d ε z * (ε * ∫ u, ‖fderiv ℝ g u‖) := by
    intro z
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ε
    · have hz_norm : ‖z‖ ≤ ε := by simpa [mem_closedBall, dist_zero_right] using hz
      have hshift_int : Integrable (fun x ↦ ψ (x - z) * g x) :=
        hg_int.mono
          ((hψ_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable.mul
            hg_int.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_mul, hψ_abs, one_mul, Real.norm_eq_abs])
      have hshift_eq : (∫ x, ψ (x - z) * g x) = ∫ y, ψ y * g (y + z) := by
        have := integral_add_right_eq_self
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (fun x ↦ ψ (x - z) * g x) z
        simpa [add_sub_cancel_right] using this.symm
      have hinner : (∫ x, (|g x| - ψ (x - z) * g x)) ≤ ‖z‖ * ∫ u, ‖fderiv ℝ g u‖ := by
        rw [integral_sub hg_int.abs hshift_int, hshift_eq]
        have hg_abs_eq : (∫ y, |g y|) = ∫ y, ψ y * g y :=
          integral_congr_ae (ae_of_all _ fun y ↦ (hψ_mul y).symm)
        have hgy_int : Integrable (fun y ↦ ψ y * g y) := by
          simpa [hψ_mul] using hg_int.abs
        have hgyz_int : Integrable (fun y ↦ ψ y * g (y + z)) :=
          (hg_int.comp_add_right z).mono
            (hψ_meas.aestronglyMeasurable.mul (hg_int.comp_add_right z).aestronglyMeasurable)
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_mul, hψ_abs, one_mul, Real.norm_eq_abs])
        rw [hg_abs_eq, ← integral_sub hgy_int hgyz_int]
        refine (integral_mono (hgy_int.sub hgyz_int)
          ((hg_int.comp_add_right z).sub hg_int).norm fun y ↦ ?_).trans
          (integral_norm_translate_sub_le d hg_diff hg_int hdg_int z)
        dsimp only [Pi.sub_apply]
        calc
          ψ y * g y - ψ y * g (y + z) = ψ y * (g y - g (y + z)) := by ring
          _ ≤ |ψ y * (g y - g (y + z))| := le_abs_self _
          _ = ‖g (y + z) - g y‖ := by
                rw [abs_mul, hψ_abs y, one_mul, abs_sub_comm, Real.norm_eq_abs]
      dsimp only [F]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (hinner.trans (mul_le_mul_of_nonneg_right hz_norm (integral_nonneg fun _ ↦ norm_nonneg _)))
        (hK_nn z)
    · simp [F, tentKernel_eq_zero_of_notMem_closedBall d hε hz]
  rw [← hF_lhs, (integral_integral_swap hF_int).symm]
  calc
    (∫ z, ∫ x, F (z, x))
        ≤ ∫ z, tentKernel d ε z * (ε * ∫ u, ‖fderiv ℝ g u‖) :=
          integral_mono hF_int.integral_prod_left (hK_int.mul_const _) hslice_le
    _ = (∫ z, tentKernel d ε z) * (ε * ∫ u, ‖fderiv ℝ g u‖) := integral_mul_const _ _
    _ = ε * ∫ u, ‖fderiv ℝ g u‖ := by rw [hK_one, one_mul]

private lemma mollifiedSign_pairing_le (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {p q ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hψ_meas : Measurable ψ) (hψ_abs : ∀ y, |ψ y| = 1)
    (hw : TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ≠ ⊤) :
    Integrable (fun x ↦ mollifiedSign d ε ψ x * (p x - q x)) ∧
      (∫ x, mollifiedSign d ε ψ x * (p x - q x)) ≤
        (2 * (volume : Measure (EuclideanSpace ℝ (Fin d))).real
            (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
          (∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u) *
          (TauCeti.wassersteinEDist 1
            (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal) / ε := by
  let P : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  let Q : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hp_int.2
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hq_int.2
  let V_d : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let Z_d : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u
  have hL_pos : 0 < 2 * V_d / Z_d :=
    div_pos (mul_pos zero_lt_two (unitClosedBall_volume_real_pos d)) (tentProfile_integral_pos d)
  let c_ε : ℝ := ε / (2 * V_d / Z_d)
  have hc_pos : 0 < c_ε := div_pos hε hL_pos
  let f_ε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c_ε * mollifiedSign d ε ψ x
  have hf_lip : LipschitzWith 1 f_ε := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    calc
      c_ε * |mollifiedSign d ε ψ x₁ - mollifiedSign d ε ψ x₂|
          ≤ c_ε * ((2 * V_d / Z_d / ε) * dist x₁ x₂) :=
            mul_le_mul_of_nonneg_left
              (mollifiedSign_lipschitz_raw d hε hψ_meas hψ_abs x₁ x₂) hc_pos.le
      _ = dist x₁ x₂ := by
            have hV_ne : V_d ≠ 0 := (unitClosedBall_volume_real_pos d).ne'
            have hZ_ne : Z_d ≠ 0 := (tentProfile_integral_pos d).ne'
            dsimp only [c_ε]
            field_simp [hε.ne', hV_ne, hZ_ne]
  have hψε_cont : Continuous (mollifiedSign d ε ψ) := by
    have : mollifiedSign d ε ψ = fun x ↦ c_ε⁻¹ * f_ε x := by
      ext x; dsimp only [f_ε]; field_simp [hc_pos.ne']
    rw [this]; exact continuous_const.mul hf_lip.continuous
  have hf_bdd : ∀ x, ‖f_ε x‖ ≤ c_ε := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
    exact mul_le_of_le_one_right hc_pos.le (mollifiedSign_abs_le_one d hε hψ_abs x)
  have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf_lip
    (Integrable.of_bound (μ := P) hf_lip.continuous.aestronglyMeasurable c_ε (ae_of_all _ hf_bdd))
    (Integrable.of_bound (μ := Q) hf_lip.continuous.aestronglyMeasurable c_ε (ae_of_all _ hf_bdd))
  have hkr_real : (∫ x, f_ε x ∂P) - (∫ x, f_ε x ∂Q) ≤ (TauCeti.wassersteinEDist 1 P Q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hw).mp hkr
  have hP_eq : (∫ x, f_ε x ∂P) = c_ε * ∫ x, mollifiedSign d ε ψ x * p x := by
    rw [integral_withDensity_eq_integral_toReal_smul (hp_meas.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have : (fun x ↦ (ENNReal.ofReal (p x)).toReal • f_ε x) =
        fun x ↦ c_ε * (mollifiedSign d ε ψ x * p x) := by
      ext x; rw [ENNReal.toReal_ofReal (hp_nonneg x), smul_eq_mul]; dsimp only [f_ε]; ring
    rw [this, integral_const_mul]
  have hQ_eq : (∫ x, f_ε x ∂Q) = c_ε * ∫ x, mollifiedSign d ε ψ x * q x := by
    rw [integral_withDensity_eq_integral_toReal_smul (hq_meas.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have : (fun x ↦ (ENNReal.ofReal (q x)).toReal • f_ε x) =
        fun x ↦ c_ε * (mollifiedSign d ε ψ x * q x) := by
      ext x; rw [ENNReal.toReal_ofReal (hq_nonneg x), smul_eq_mul]; dsimp only [f_ε]; ring
    rw [this, integral_const_mul]
  have hψε_p_int : Integrable (fun x ↦ mollifiedSign d ε ψ x * p x) :=
    hp_int.mono (hψε_cont.aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (mollifiedSign_abs_le_one d hε hψ_abs x))
  have hψε_q_int : Integrable (fun x ↦ mollifiedSign d ε ψ x * q x) :=
    hq_int.mono (hψε_cont.aestronglyMeasurable.mul hq_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (mollifiedSign_abs_le_one d hε hψ_abs x))
  have hψε_g_int : Integrable (fun x ↦ mollifiedSign d ε ψ x * (p x - q x)) :=
    (hψε_p_int.sub hψε_q_int).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  refine ⟨hψε_g_int, ?_⟩
  rw [hP_eq, hQ_eq, ← mul_sub, ← integral_sub hψε_p_int hψε_q_int] at hkr_real
  have hsub_eq : (∫ x, (mollifiedSign d ε ψ x * p x - mollifiedSign d ε ψ x * q x)) =
      ∫ x, mollifiedSign d ε ψ x * (p x - q x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hsub_eq] at hkr_real
  refine ((le_div_iff₀' hc_pos).mpr hkr_real).trans_eq ?_
  have hZ_ne : Z_d ≠ 0 := (tentProfile_integral_pos d).ne'
  dsimp only [c_ε, P, Q, V_d, Z_d] at hZ_ne ⊢
  field_simp [hε.ne', hZ_ne]

private lemma sq_le_four_mul_of_forall_pos_le {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → A ≤ ε * B + C / ε) :
    A ^ 2 ≤ 4 * B * C := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · rw [sq, zero_mul]
    positivity
  rcases hB.eq_or_lt with rfl | hB_pos
  · exfalso
    have hε : 0 < (2 * C + 1) / A := div_pos (by positivity) hA_pos
    have h1 := h ((2 * C + 1) / A) hε
    rw [mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : A * (2 * C + 1) ≤ C * A :=
      (le_div_iff₀ (by positivity : 0 < 2 * C + 1)).mp h1
    nlinarith
  rcases hC.eq_or_lt with rfl | hC_pos
  · exfalso
    have hε : 0 < A / (2 * B) := div_pos hA_pos (by positivity)
    have h1 := h (A / (2 * B)) hε
    have h2 : A / (2 * B) * B = A / 2 := by field_simp [hB_pos.ne']
    rw [zero_div, add_zero, h2] at h1
    linarith
  · let ε := Real.sqrt (C / B)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hC_pos hB_pos)
    have hε_sq : ε ^ 2 = C / B := Real.sq_sqrt (div_nonneg hC hB)
    have h1 := h ε hε_pos
    have h2 : ε * B + C / ε = 2 * ε * B := by
      have hC_eq : C = ε ^ 2 * B := by rw [hε_sq, div_mul_cancel₀ C hB_pos.ne']
      rw [hC_eq]
      field_simp [hε_pos.ne']
      ring
    rw [h2] at h1
    calc
      A ^ 2 ≤ (2 * ε * B) ^ 2 := pow_le_pow_left₀ hA h1 2
      _ = 4 * B * (ε ^ 2 * B) := by ring
      _ = 4 * B * C := by rw [hε_sq, div_mul_cancel₀ C hB_pos.ne']

end MollifierEstimates

/-! ### 4. Chae–Walker $L^1$–$W^{1,1}$–$W_1$ density interpolation theorems -/

section ChaeWalker

/-- **Homogeneous Chae–Walker gradient interpolation inequality.** For every dimension `d : ℕ`
(including `d = 0`) and nonnegative `C¹` integrable functions `p, q` on `EuclideanSpace ℝ (Fin d)`
with integrable Fréchet derivatives whose induced finite measures have finite `1`-Wasserstein
distance, the squared `L¹` distance `(∫ x, |p x - q x|)²` is bounded by `chaeWalkerConst d` times
the sum of `L¹` gradient norms times `W₁(P, Q)`. -/
theorem integral_abs_sub_sq_le_chaeWalkerConst_mul_fderiv_wasserstein (d : ℕ)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hp_diff : ContDiff ℝ 1 p) (hq_diff : ContDiff ℝ 1 q)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hdp_int : Integrable (fderiv ℝ p)) (hdq_int : Integrable (fderiv ℝ q))
    (hw : TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ≠ ⊤) :
    (∫ x, |p x - q x|) ^ 2 ≤
      chaeWalkerConst d *
        ((∫ x, ‖fderiv ℝ p x‖) + (∫ x, ‖fderiv ℝ q x‖)) *
        (TauCeti.wassersteinEDist 1
          (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  classical
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p x - q x
  have hg_diff : ContDiff ℝ 1 g := hp_diff.sub hq_diff
  have hg_int : Integrable g := hp_int.sub hq_int
  have hfg_eq : fderiv ℝ g = fun x ↦ fderiv ℝ p x - fderiv ℝ q x := by
    ext x v
    change (fderiv ℝ (p - q) x) v = (fderiv ℝ p x - fderiv ℝ q x) v
    rw [fderiv_sub ((hp_diff.differentiable one_ne_zero) x)
      ((hq_diff.differentiable one_ne_zero) x)]
  have hdg_int : Integrable (fderiv ℝ g) := by
    rw [hfg_eq]; exact hdp_int.sub hdq_int
  have hdg_le : (∫ y, ‖fderiv ℝ g y‖) ≤ (∫ y, ‖fderiv ℝ p y‖) + (∫ y, ‖fderiv ℝ q y‖) := by
    rw [← integral_add hdp_int.norm hdq_int.norm]
    refine integral_mono hdg_int.norm (hdp_int.norm.add hdq_int.norm) fun y ↦ ?_
    rw [hfg_eq]; exact norm_sub_le _ _
  let V_d : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).real
    (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  let Z_d : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), tentProfile d u
  have hL_pos : 0 < 2 * V_d / Z_d :=
    div_pos (mul_pos zero_lt_two (unitClosedBall_volume_real_pos d)) (tentProfile_integral_pos d)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ if 0 ≤ g y then 1 else -1
  have hψ_meas : Measurable ψ :=
    Measurable.ite (isClosed_Ici.preimage hg_diff.continuous).measurableSet
      measurable_const measurable_const
  have hψ_abs : ∀ y, |ψ y| = 1 := by intro y; dsimp only [ψ]; split_ifs <;> simp
  have hψ_mul : ∀ y, ψ y * g y = |g y| := by
    intro y; dsimp only [ψ]
    split_ifs with hy
    · simp [abs_of_nonneg hy]
    · push Not at hy; simp [abs_of_neg hy]
  let W : ℝ := (TauCeti.wassersteinEDist 1
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal
  have hmain : ∀ ε : ℝ, 0 < ε →
      (∫ x, |g x|) ≤ ε * ((∫ x, ‖fderiv ℝ p x‖) + (∫ x, ‖fderiv ℝ q x‖)) +
        ((2 * V_d / Z_d) * W) / ε := by
    intro ε hε
    obtain ⟨hψε_g_int, hkr_pair⟩ := mollifiedSign_pairing_le d hε hp_nonneg hq_nonneg
      hp_diff.continuous.measurable hq_diff.continuous.measurable hp_int hq_int
      hψ_meas hψ_abs hw
    have happrox := (mollifiedSign_approx_le d hε hg_diff hg_int hdg_int hψ_meas hψ_abs hψ_mul
      hψε_g_int).trans (mul_le_mul_of_nonneg_left hdg_le hε.le)
    dsimp only [V_d, Z_d, W, g] at hkr_pair happrox ⊢
    linarith
  have hsq := sq_le_four_mul_of_forall_pos_le
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
    (mul_nonneg hL_pos.le ENNReal.toReal_nonneg) hmain
  refine hsq.trans_eq ?_
  dsimp only [chaeWalkerConst, tentProfile, V_d, Z_d, W]
  ring

/-- **Chae–Walker $L^1$–$W^{1,1}$–$W_1$ density interpolation inequality.** For every dimension
`d : ℕ` (including `d = 0`) and nonnegative continuously differentiable integrable functions `p, q`
on `EuclideanSpace ℝ (Fin d)` with integrable Fréchet derivatives whose induced finite measures have
finite `1`-Wasserstein distance, the squared `L¹` distance `(∫ x, |p x - q x|)²` is bounded by
`chaeWalkerConst d` times the sum of their `W^{1,1}` norms times `W₁(P, Q)`. -/
theorem integral_abs_sub_sq_le_chaeWalkerConst_mul_wasserstein (d : ℕ)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hp_diff : ContDiff ℝ 1 p) (hq_diff : ContDiff ℝ 1 q)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hdp_int : Integrable (fderiv ℝ p)) (hdq_int : Integrable (fderiv ℝ q))
    (hw : TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ≠ ⊤) :
    (∫ x, |p x - q x|) ^ 2 ≤
      chaeWalkerConst d *
        ((∫ x, |p x|) + (∫ x, ‖fderiv ℝ p x‖) + (∫ x, |q x|) + (∫ x, ‖fderiv ℝ q x‖)) *
        (TauCeti.wassersteinEDist 1
          (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  refine (integral_abs_sub_sq_le_chaeWalkerConst_mul_fderiv_wasserstein d
    hp_nonneg hq_nonneg hp_diff hq_diff hp_int hq_int hdp_int hdq_int hw).trans ?_
  have hp_abs_nn : 0 ≤ ∫ x, |p x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hq_abs_nn : 0 ≤ ∫ x, |q x| := integral_nonneg fun _ ↦ abs_nonneg _
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (chaeWalkerConst_pos d).le) ENNReal.toReal_nonneg

private lemma hasFiniteMoment_one_withDensity_of_hasCompactSupport (d : ℕ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_supp : HasCompactSupport p)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))] :
    TauCeti.HasFiniteMoment 1 (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  let P := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  have hae : ∀ᵐ x ∂P, x ∈ tsupport p := by
    rw [ae_iff, show {x | x ∉ tsupport p} = (tsupport p)ᶜ from rfl,
      withDensity_apply _ (isClosed_tsupport p).measurableSet.compl,
      ← lintegral_indicator (isClosed_tsupport p).measurableSet.compl]
    have hzero : (tsupport p)ᶜ.indicator (fun x ↦ ENNReal.ofReal (p x)) = 0 := by
      ext x
      by_cases hx : x ∈ (tsupport p)ᶜ
      · rw [indicator_of_mem hx, image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero]
        rfl
      · simp [indicator_of_notMem hx]
    simp [hzero]
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin d))
    hp_supp.isBounded hae

/-- **Compact-support specialization of the Chae–Walker density interpolation inequality.** When
`p, q : EuclideanSpace ℝ (Fin d) → ℝ` are nonnegative compactly supported `C¹` densities of
probability measures, integrability of `p, q, fderiv ℝ p, fderiv ℝ q` and finiteness of `W₁(P, Q)`
follow automatically. -/
theorem integral_abs_sub_sq_le_chaeWalkerConst_of_hasCompactSupport (d : ℕ)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hp_diff : ContDiff ℝ 1 p) (hq_diff : ContDiff ℝ 1 q)
    (hp_supp : HasCompactSupport p) (hq_supp : HasCompactSupport q)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x))] :
    (∫ x, |p x - q x|) ^ 2 ≤
      chaeWalkerConst d *
        ((∫ x, |p x|) + (∫ x, ‖fderiv ℝ p x‖) + (∫ x, |q x|) + (∫ x, ‖fderiv ℝ q x‖)) *
        (TauCeti.wassersteinEDist 1
          (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  have hp_int : Integrable p := hp_diff.continuous.integrable_of_hasCompactSupport hp_supp
  have hq_int : Integrable q := hq_diff.continuous.integrable_of_hasCompactSupport hq_supp
  have hdp_int : Integrable (fderiv ℝ p) :=
    (hp_diff.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hp_supp.fderiv ℝ)
  have hdq_int : Integrable (fderiv ℝ q) :=
    (hq_diff.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hq_supp.fderiv ℝ)
  have hP_mom : TauCeti.HasFiniteMoment 1 (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    hasFiniteMoment_one_withDensity_of_hasCompactSupport d hp_supp
  have hQ_mom : TauCeti.HasFiniteMoment 1 (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    hasFiniteMoment_one_withDensity_of_hasCompactSupport d hq_supp
  have hw : TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hP_mom).mp hQ_mom
  exact integral_abs_sub_sq_le_chaeWalkerConst_mul_wasserstein d
    hp_nonneg hq_nonneg hp_diff hq_diff hp_int hq_int hdp_int hdq_int hw

/-- **Eventwise squared discrepancy bound from the Chae–Walker interpolation inequality.** Under the
hypotheses of `MeasureTheory.integral_abs_sub_sq_le_chaeWalkerConst_mul_wasserstein`, for every
measurable set `A ⊆ EuclideanSpace ℝ (Fin d)` the squared difference `|P.real A - Q.real A|²` is
bounded by `chaeWalkerConst d` times the `W^{1,1}` norm sum times `W₁(P, Q)`. -/
theorem abs_withDensity_real_sub_sq_le_chaeWalkerConst_mul_wasserstein (d : ℕ)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hp_diff : ContDiff ℝ 1 p) (hq_diff : ContDiff ℝ 1 q)
    (hp_int : Integrable p) (hq_int : Integrable q)
    (hdp_int : Integrable (fderiv ℝ p)) (hdq_int : Integrable (fderiv ℝ q))
    (hw : TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ≠ ⊤)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    |(volume.withDensity fun x ↦ ENNReal.ofReal (p x)).real A -
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).real A| ^ 2 ≤
      chaeWalkerConst d *
        ((∫ x, |p x|) + (∫ x, ‖fderiv ℝ p x‖) + (∫ x, |q x|) + (∫ x, ‖fderiv ℝ q x‖)) *
        (TauCeti.wassersteinEDist 1
          (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  have htv := abs_withDensity_real_sub_le_integral_abs_sub volume
    (ae_of_all _ hp_nonneg) (ae_of_all _ hq_nonneg) hp_int hq_int hA
  exact (pow_le_pow_left₀ (abs_nonneg _) htv 2).trans
    (integral_abs_sub_sq_le_chaeWalkerConst_mul_wasserstein d
      hp_nonneg hq_nonneg hp_diff hq_diff hp_int hq_int hdp_int hdq_int hw)

/-- **Compact-support eventwise squared discrepancy bound.** For nonnegative compactly supported
`C¹` probability densities `p, q` on `EuclideanSpace ℝ (Fin d)` and any measurable set `A`,
`|P.real A - Q.real A|²` is bounded by `chaeWalkerConst d` times the `W^{1,1}` norm sum times
`W₁(P, Q)`. -/
theorem abs_withDensity_real_sub_sq_le_chaeWalkerConst_of_hasCompactSupport (d : ℕ)
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nonneg : ∀ x, 0 ≤ p x)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hp_diff : ContDiff ℝ 1 p) (hq_diff : ContDiff ℝ 1 q)
    (hp_supp : HasCompactSupport p) (hq_supp : HasCompactSupport q)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x))]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    |(volume.withDensity fun x ↦ ENNReal.ofReal (p x)).real A -
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).real A| ^ 2 ≤
      chaeWalkerConst d *
        ((∫ x, |p x|) + (∫ x, ‖fderiv ℝ p x‖) + (∫ x, |q x|) + (∫ x, ‖fderiv ℝ q x‖)) *
        (TauCeti.wassersteinEDist 1
          (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  have hp_int : Integrable p := hp_diff.continuous.integrable_of_hasCompactSupport hp_supp
  have hq_int : Integrable q := hq_diff.continuous.integrable_of_hasCompactSupport hq_supp
  have htv := abs_withDensity_real_sub_le_integral_abs_sub volume
    (ae_of_all _ hp_nonneg) (ae_of_all _ hq_nonneg) hp_int hq_int hA
  exact (pow_le_pow_left₀ (abs_nonneg _) htv 2).trans
    (integral_abs_sub_sq_le_chaeWalkerConst_of_hasCompactSupport d
      hp_nonneg hq_nonneg hp_diff hq_diff hp_supp hq_supp)

end ChaeWalker

/-! ### 5. Concrete non-vacuity and derivative-necessity sharpness witnesses -/

section Witnesses

private def posSq (r : ℝ) : ℝ :=
  max r 0 ^ 2

private lemma hasDerivAt_posSq (r : ℝ) : HasDerivAt posSq (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : posSq =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [posSq, max_eq_right hs.le]
    rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • (posSq (0 + t) - posSq 0)) = fun t : ℝ ↦ max t 0 := by
      ext t
      simp only [zero_add, posSq, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_eq_mul]
      rcases le_or_gt t 0 with ht | ht
      · simp [max_eq_right ht]
      · rw [max_eq_left ht.le]
        field_simp [ht.ne']
    rw [hsl]
    exact (((continuous_id.max continuous_const).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds).trans_eq (by simp)
  · have hev : posSq =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [posSq, max_eq_left hs.le]
    rw [max_eq_left hr.le]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posSq : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_posSq r).differentiableAt, ?_⟩
  have hderiv : deriv posSq = fun r : ℝ ↦ 2 * max r 0 :=
    funext fun r ↦ (hasDerivAt_posSq r).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private def bumpSpline (u : ℝ) : ℝ :=
  30 * posSq (u * (1 - u))

private lemma bumpSpline_nonneg (u : ℝ) : 0 ≤ bumpSpline u := by
  unfold bumpSpline posSq; positivity

private lemma bumpSpline_contDiff : ContDiff ℝ 1 bumpSpline :=
  (contDiff_const (c := (30 : ℝ))).mul
    (contDiff_posSq.comp (contDiff_id.mul ((contDiff_const (c := (1 : ℝ))).sub contDiff_id)))

private lemma bumpSpline_eq_zero_of_notMem_Icc {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) :
    bumpSpline u = 0 := by
  have hneg : u * (1 - u) ≤ 0 := by
    rw [mem_Icc, not_and_or] at hu
    rcases hu with h1 | h2
    · push Not at h1
      exact mul_nonpos_of_nonpos_of_nonneg h1.le (by linarith)
    · push Not at h2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  simp [bumpSpline, posSq, max_eq_right hneg]

private lemma bumpSpline_eq_zero_of_le_zero {u : ℝ} (hu : u ≤ 0) : bumpSpline u = 0 := by
  have hneg : u * (1 - u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu (by linarith)
  simp [bumpSpline, posSq, max_eq_right hneg]

private lemma bumpSpline_integral_eq_one : ∫ u : ℝ, bumpSpline u = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
    bumpSpline_eq_zero_of_notMem_Icc hu, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have heq : EqOn bumpSpline (fun u : ℝ ↦ 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) (uIcc 0 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
    dsimp only [bumpSpline, posSq]
    rw [max_eq_left hprod]
    ring
  rw [intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun u ↦ 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) u := by
    intro u _
    dsimp only [F]
    have h3 : HasDerivAt (fun x : ℝ ↦ 10 * x ^ 3) (30 * u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).const_mul 10 using 1; ring
    have h4 : HasDerivAt (fun x : ℝ ↦ 15 * x ^ 4) (60 * u ^ 3) u := by
      convert (hasDerivAt_pow 4 u).const_mul 15 using 1; ring
    have h5 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 5) (30 * u ^ 4) u := by
      convert (hasDerivAt_pow 5 u).const_mul 6 using 1; ring
    exact (h3.sub h4).add h5
  have hint : IntervalIntegrable (fun u : ℝ ↦ 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4)
      volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4
      ).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  norm_num

private def scaledBump1D (k c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  k * bumpSpline (k * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x - c)

private lemma scaledBump1D_nonneg {k : ℝ} (hk : 0 < k) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ scaledBump1D k c x :=
  mul_nonneg hk.le (bumpSpline_nonneg _)

private lemma scaledBump1D_contDiff (k c : ℝ) : ContDiff ℝ 1 (scaledBump1D k c) :=
  (contDiff_const (c := k)).mul (bumpSpline_contDiff.comp
    (((contDiff_const (c := k)).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).sub
      (contDiff_const (c := c))))

private lemma scaledBump1D_hasCompactSupport {k : ℝ} (hk : 0 < k) (c : ℝ) :
    HasCompactSupport (scaledBump1D k c) := by
  let R : ℝ := max |(c : ℝ) / k| |(c + 1) / k|
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) fun x hx ↦ ?_
  have hmem : k * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x - c ∈ Icc (0 : ℝ) 1 := by
    by_contra hnot
    apply hx
    rw [scaledBump1D, bumpSpline_eq_zero_of_notMem_Icc hnot, mul_zero]
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x = x 0 := rfl
  have hx0_lo : c / k ≤ x 0 := by
    rw [div_le_iff₀' hk]
    have h1 := hmem.1
    rw [hproj] at h1
    linarith
  have hx0_hi : x 0 ≤ (c + 1) / k := by
    rw [le_div_iff₀' hk]
    have h2 := hmem.2
    rw [hproj] at h2
    linarith
  have hnorm_eq : ‖x‖ = |x 0| := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  rw [mem_closedBall, dist_zero_right, hnorm_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have : -|(c : ℝ) / k| ≤ c / k := neg_abs_le _
    have hR : |(c : ℝ) / k| ≤ R := le_max_left _ _
    linarith
  · have : (c + 1) / k ≤ |(c + 1) / k| := le_abs_self _
    have hR : |(c + 1) / k| ≤ R := le_max_right _ _
    linarith

private lemma scaledBump1D_integral_eq_one {k : ℝ} (hk : 0 < k) (c : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), scaledBump1D k c x = 1 := by
  have hmp := TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)
  have hemb := TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)
  have hcomp := hmp.integral_comp hemb (fun t : ℝ ↦ k * bumpSpline (k * t - c))
  calc
    (∫ x : EuclideanSpace ℝ (Fin 1), scaledBump1D k c x)
        = ∫ t : ℝ, k * bumpSpline (k * t - c) := hcomp
    _ = k * ∫ t : ℝ, bumpSpline (k * (t - c / k)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          have hlin : k * t - c = k * (t - c / k) := by field_simp [hk.ne']
          dsimp only
          rw [hlin]
    _ = k * ∫ t : ℝ, bumpSpline (k • t) := by
          congr 1
          simpa [smul_eq_mul] using
            integral_sub_right_eq_self (fun t : ℝ ↦ bumpSpline (k * t)) (c / k)
    _ = 1 := by
          rw [Measure.integral_comp_smul_of_nonneg volume bumpSpline k (hR := hk.le),
            Module.finrank_self, pow_one, smul_eq_mul, bumpSpline_integral_eq_one, mul_one,
            mul_inv_cancel₀ hk.ne']

private lemma scaledBump1D_isProbabilityMeasure {k : ℝ} (hk : 0 < k) (c : ℝ) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (scaledBump1D k c x)) := by
  refine ⟨?_⟩
  have hint : Integrable (scaledBump1D k c) :=
    (scaledBump1D_contDiff k c).continuous.integrable_of_hasCompactSupport
      (scaledBump1D_hasCompactSupport hk c)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (scaledBump1D_nonneg hk c)),
    scaledBump1D_integral_eq_one hk c, ENNReal.ofReal_one]

private lemma scaledBump1D_integral_abs_sub {k c : ℝ} (hk : 0 < k) (hc : 1 ≤ c) :
    ∫ x : EuclideanSpace ℝ (Fin 1), |scaledBump1D k 0 x - scaledBump1D k c x| = 2 := by
  have hp_int : Integrable (scaledBump1D k 0) :=
    (scaledBump1D_contDiff k 0).continuous.integrable_of_hasCompactSupport
      (scaledBump1D_hasCompactSupport hk 0)
  have hq_int : Integrable (scaledBump1D k c) :=
    (scaledBump1D_contDiff k c).continuous.integrable_of_hasCompactSupport
      (scaledBump1D_hasCompactSupport hk c)
  have hdisj : ∀ x : EuclideanSpace ℝ (Fin 1),
      |scaledBump1D k 0 x - scaledBump1D k c x| = scaledBump1D k 0 x + scaledBump1D k c x := by
    intro x
    have hp0 := scaledBump1D_nonneg hk 0 x
    have hq0 := scaledBump1D_nonneg hk c x
    by_cases hle : k * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x ≤ 1
    · have hq_zero : scaledBump1D k c x = 0 := by
        rw [scaledBump1D, bumpSpline_eq_zero_of_le_zero (by linarith), mul_zero]
      rw [hq_zero, sub_zero, add_zero, abs_of_nonneg hp0]
    · push Not at hle
      have hnot : k * EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x - 0 ∉ Icc (0 : ℝ) 1 := by
        rw [sub_zero, mem_Icc]; intro h; linarith [h.2]
      have hp_zero : scaledBump1D k 0 x = 0 := by
        rw [scaledBump1D, bumpSpline_eq_zero_of_notMem_Icc hnot, mul_zero]
      rw [hp_zero, zero_sub, zero_add, abs_neg, abs_of_nonneg hq0]
  simp_rw [hdisj]
  rw [integral_add hp_int hq_int, scaledBump1D_integral_eq_one hk 0,
    scaledBump1D_integral_eq_one hk c]
  norm_num

private lemma scaledBump1D_wassersteinEDist_eq {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) :
    TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaledBump1D k 0 x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaledBump1D k c x)) =
      ENNReal.ofReal (c / k) := by
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (scaledBump1D k 0 x)
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (scaledBump1D k c x)
  have : IsProbabilityMeasure P := scaledBump1D_isProbabilityMeasure hk 0
  let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ c / k)
  have hshift_fn : ∀ x : EuclideanSpace ℝ (Fin 1),
      scaledBump1D k 0 (x - a) = scaledBump1D k c x := by
    intro x
    dsimp only [scaledBump1D, a]
    congr 2
    have hproj : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
        (x - WithLp.toLp 2 (fun _ : Fin 1 ↦ c / k)) = x 0 - c / k := rfl
    have hproj0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x = x 0 := rfl
    rw [hproj, hproj0]
    field_simp [hk.ne']
    ring
  have hQ_map : Q = P.map (· + a) := by
    ext B hB
    rw [Measure.map_apply (measurable_add_const a) hB,
      withDensity_apply _ (hB.preimage (measurable_add_const a)),
      withDensity_apply _ hB,
      ← lintegral_indicator (hB.preimage (measurable_add_const a)),
      ← lintegral_indicator hB]
    have htrans := lintegral_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (fun x ↦ B.indicator (fun x ↦ ENNReal.ofReal (scaledBump1D k c x)) x) a
    rw [← htrans]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y + a ∈ B
    · have hy' : y ∈ (· + a) ⁻¹' B := hy
      rw [indicator_of_mem hy, indicator_of_mem hy', ← hshift_fn (y + a), add_sub_cancel_right]
    · have hy' : y ∉ (· + a) ⁻¹' B := hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  change TauCeti.wassersteinEDist 1 P Q = ENNReal.ofReal (c / k)
  rw [hQ_map, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist le_rfl P a]
  have hnorm_a : ‖a‖ = c / k := by
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, a, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (div_nonneg hc hk.le)
  rw [← ofReal_norm, hnorm_a]

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`.** There exist two nonnegative, compactly
supported `C¹` probability densities `p, q` on `EuclideanSpace ℝ (Fin 1)` with strictly positive
`L¹` distance `0 < ∫ x, |p x - q x|` and finite `1`-Wasserstein distance satisfying the Chae–Walker
interpolation inequality. -/
theorem exists_contDiff_hasCompactSupport_density_chaeWalker_witness :
    ∃ p q : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      ContDiff ℝ 1 p ∧ ContDiff ℝ 1 q ∧
      HasCompactSupport p ∧ HasCompactSupport q ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ∧
      0 < ∫ x, |p x - q x| ∧
      TauCeti.wassersteinEDist 1
        (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) ≠ ⊤ ∧
      (∫ x, |p x - q x|) ^ 2 ≤
        chaeWalkerConst 1 *
          ((∫ x, |p x|) + (∫ x, ‖fderiv ℝ p x‖) + (∫ x, |q x|) + (∫ x, ‖fderiv ℝ q x‖)) *
          (TauCeti.wassersteinEDist 1
            (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  let p := scaledBump1D 1 0
  let q := scaledBump1D 1 1
  have hp_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) :=
    scaledBump1D_isProbabilityMeasure zero_lt_one 0
  have hq_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    scaledBump1D_isProbabilityMeasure zero_lt_one 1
  refine ⟨p, q, scaledBump1D_nonneg zero_lt_one 0, scaledBump1D_nonneg zero_lt_one 1,
    scaledBump1D_contDiff 1 0, scaledBump1D_contDiff 1 1,
    scaledBump1D_hasCompactSupport zero_lt_one 0, scaledBump1D_hasCompactSupport zero_lt_one 1,
    hp_prob, hq_prob, ?_, ?_, ?_⟩
  · rw [scaledBump1D_integral_abs_sub zero_lt_one le_rfl]
    norm_num
  · rw [scaledBump1D_wassersteinEDist_eq zero_lt_one zero_le_one]
    exact ENNReal.ofReal_ne_top
  · exact integral_abs_sub_sq_le_chaeWalkerConst_of_hasCompactSupport 1
      (scaledBump1D_nonneg zero_lt_one 0) (scaledBump1D_nonneg zero_lt_one 1)
      (scaledBump1D_contDiff 1 0) (scaledBump1D_contDiff 1 1)
      (scaledBump1D_hasCompactSupport zero_lt_one 0)
      (scaledBump1D_hasCompactSupport zero_lt_one 1)

/-- **Necessity of first-order derivative control in Chae–Walker interpolation.** Even among
nonnegative, compactly supported `C¹` probability densities on `EuclideanSpace ℝ (Fin 1)`, no
constant `c : ℝ` can bound `(∫ x, |p x - q x|)²` by `c * (∫ x, |p x| + ∫ x, |q x|) * W₁(P, Q)`
without the first-order Fréchet derivative norms. -/
theorem not_exists_l1_sq_le_mul_wasserstein_without_fderiv :
    ¬ ∃ c : ℝ, ∀ p q : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
      ContDiff ℝ 1 p → ContDiff ℝ 1 q →
      HasCompactSupport p → HasCompactSupport q →
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) →
      IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (q x)) →
      (∫ x, |p x - q x|) ^ 2 ≤
        c * ((∫ x, |p x|) + (∫ x, |q x|)) *
          (TauCeti.wassersteinEDist 1
            (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal := by
  rintro ⟨c, hc⟩
  let N : ℕ := Nat.ceil (max c 0) + 1
  let k : ℝ := (N : ℝ)
  have hk : 0 < k := by dsimp only [k, N]; positivity
  have hc_lt_k : c < k := by
    have h1 : c ≤ max c 0 := le_max_left _ _
    have h2 : max c 0 ≤ (Nat.ceil (max c 0) : ℝ) := Nat.le_ceil _
    dsimp only [k, N]
    push_cast
    linarith
  let p := scaledBump1D k 0
  let q := scaledBump1D k 2
  have hbound := hc p q
    (scaledBump1D_nonneg hk 0) (scaledBump1D_nonneg hk 2)
    (scaledBump1D_contDiff k 0) (scaledBump1D_contDiff k 2)
    (scaledBump1D_hasCompactSupport hk 0) (scaledBump1D_hasCompactSupport hk 2)
    (scaledBump1D_isProbabilityMeasure hk 0) (scaledBump1D_isProbabilityMeasure hk 2)
  have hp_abs : (∫ x, |p x|) = 1 := by
    have heq : (fun x ↦ |p x|) = p :=
      funext fun x ↦ abs_of_nonneg (scaledBump1D_nonneg hk 0 x)
    rw [heq]
    exact scaledBump1D_integral_eq_one hk 0
  have hq_abs : (∫ x, |q x|) = 1 := by
    have heq : (fun x ↦ |q x|) = q :=
      funext fun x ↦ abs_of_nonneg (scaledBump1D_nonneg hk 2 x)
    rw [heq]
    exact scaledBump1D_integral_eq_one hk 2
  have hl1 : (∫ x, |p x - q x|) = 2 :=
    scaledBump1D_integral_abs_sub hk (by norm_num : (1 : ℝ) ≤ 2)
  have hw1 : (TauCeti.wassersteinEDist 1
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal = 2 / k := by
    rw [scaledBump1D_wassersteinEDist_eq hk (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.toReal_ofReal (div_nonneg zero_le_two hk.le)]
  rw [hl1, hp_abs, hq_abs, hw1] at hbound
  have hmul : (2 : ℝ) ^ 2 * k ≤ c * (1 + 1) * 2 := by
    have := mul_le_mul_of_nonneg_right hbound hk.le
    calc
      (2 : ℝ) ^ 2 * k ≤ c * (1 + 1) * (2 / k) * k := this
      _ = c * (1 + 1) * 2 := by field_simp [hk.ne']
  linarith

end Witnesses

end MeasureTheory
