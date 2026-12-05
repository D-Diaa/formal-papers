module

public import PaperLib.Geometry.Euclidean.PeriodicTorus
public import PaperLib.Probability.RandomWalk.IntermittentSearch
public import PaperLib.Probability.RandomWalk.LevyWalk
public import PaperLib.Probability.RandomWalk.WalkExitBounds

import PaperLib.Probability.RandomWalk.LevyWalkAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ball-Exit Step and Travel-Time Lower Bounds for Diffusive 3D Lévy Walks

This module establishes diffusive ball-exit step and travel-time lower bounds for
three-dimensional isotropic truncated Lévy walks with power-law tail exponent $\mu \in (2, 3]$
on `EuclideanSpace ℝ (Fin 3)` and their quotient projections onto `PeriodicTorus (Fin 3) M`
under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.truncVec`: norm-ball truncation `if ‖v‖ ≤ d then v else 0` of step vectors.
* `ProbabilityTheory.memLp_coord_truncVec_levyStepVectorMeasure`,
  `ProbabilityTheory.integral_coord_truncVec_levyStepVectorMeasure`,
  `ProbabilityTheory.integral_coord_sq_truncVec_le_of_two_lt_lt_three`,
  `ProbabilityTheory.integral_coord_sq_truncVec_le_of_eq_three`: zero mean and explicit truncated
  coordinate second-moment bounds `O(d ^ (3 - μ))` for `2 < μ < 3` and `O(1 + Real.log d)` for
  `μ = 3`, uniform in the truncation cutoff `lmax`.
* `ProbabilityTheory.prob_exitBallStep_le_of_trunc`: truncation coupling tail bound for
  `exitBallStep` via `PaperLib.ProbabilityTheory.prob_maxDisp_ge_le_of_pos` and
  `LevyWalkAsymptotics.levyStepLenMeasure_Ioi_le`.
* `ProbabilityTheory.meanExitBallStep_levy_ge_of_two_lt_lt_three`,
  `ProbabilityTheory.meanExitBallStep_levy_torus_ge_of_two_lt_lt_three`,
  `ProbabilityTheory.meanExitBallTime_levy_ge_of_two_lt_lt_three`,
  `ProbabilityTheory.meanExitBallTime_levy_torus_ge_of_two_lt_lt_three`: uniform `Ω(d ^ (μ - 1))`
  ball-exit step and travel-time lower bounds for `2 < μ < 3` on `ℝ³` and `PeriodicTorus`.
* `ProbabilityTheory.meanExitBallStep_levy_ge_of_eq_three`,
  `ProbabilityTheory.meanExitBallStep_levy_torus_ge_of_eq_three`,
  `ProbabilityTheory.meanExitBallTime_levy_ge_of_eq_three`,
  `ProbabilityTheory.meanExitBallTime_levy_torus_ge_of_eq_three`, and `_of_two_le` corollaries:
  uniform `Ω(d ^ 2 / (1 + Real.log d))` (and `Ω(d ^ 2 / Real.log d)` for `d ≥ 2`) lower bounds
  at the critical exponent `μ = 3`.
* `ProbabilityTheory.exists_levyExitBounds_witness`: concrete non-vacuity witness under
  standard Lean axioms.
-/

public section

noncomputable section

open EuclideanGeometry MeasureTheory Metric ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

private lemma toENNReal_withTop_top : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top

private lemma toENNReal_withTop_coe (n : ℕ) : ENat.toENNReal (n : WithTop ℕ) = n :=
  ENat.toENNReal_coe n

/-! ### 1. Ball Truncation of Step Vectors -/

section Truncation

/-- Radial norm truncation of a vector at scale `d`: returns `v` if `‖v‖ ≤ d` and `0`
otherwise. -/
def truncVec {E : Type*} [NormedAddCommGroup E] (d : ℝ) (v : E) : E :=
  if ‖v‖ ≤ d then v else 0

/-- Definitional unfolding of `ProbabilityTheory.truncVec`. -/
theorem truncVec_def {E : Type*} [NormedAddCommGroup E] (d : ℝ) :
    truncVec d = fun v : E ↦ if ‖v‖ ≤ d then v else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.truncVec`. -/
@[simp]
theorem truncVec_apply {E : Type*} [NormedAddCommGroup E] (d : ℝ) (v : E) :
    truncVec d v = if ‖v‖ ≤ d then v else 0 := by rfl

/-- Measurability of `truncVec d`. -/
@[fun_prop]
theorem measurable_truncVec {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (d : ℝ) : Measurable (truncVec (E := E) d) := by
  simp only [truncVec_def]
  exact Measurable.ite (continuous_norm.measurable measurableSet_Iic) measurable_id measurable_const

/-- For `0 ≤ d`, `‖truncVec d v‖ ≤ d`. -/
theorem norm_truncVec_le {E : Type*} [NormedAddCommGroup E] {d : ℝ} (hd : 0 ≤ d) (v : E) :
    ‖truncVec d v‖ ≤ d := by
  rw [truncVec_apply]; split_ifs with h
  · exact h
  · simpa using hd

/-- Negation equivariance of `truncVec`. -/
theorem truncVec_neg {E : Type*} [NormedAddCommGroup E] (d : ℝ) (v : E) :
    truncVec d (-v) = -truncVec d v := by
  simp only [truncVec_apply, norm_neg]; split_ifs <;> simp

/-- Linear isometry equivariance of `truncVec`. -/
theorem truncVec_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (d : ℝ) (v : E) :
    truncVec d (e v) = e (truncVec d v) := by
  simp only [truncVec_apply, e.norm_map]; split_ifs <;> simp

end Truncation

/-! ### 2. Moments of Truncated 3D Isotropic Lévy Increments -/

section TruncatedMoments

/-- Every coordinate of a truncated 3D Lévy step vector lies in `L^2` whenever `1 < μ` and
`0 ≤ d`. -/
theorem memLp_coord_truncVec_levyStepVectorMeasure {μ d : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞)
    (hd : 0 ≤ d) (i : Fin 3) :
    MemLp (fun v : EuclideanSpace ℝ (Fin 3) ↦ truncVec d v i) 2
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) := by
  have : IsProbabilityMeasure (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) :=
    isProbabilityMeasure_levyStepVectorMeasure hμ lmax
  refine MemLp.of_bound
    ((EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_truncVec d)).aestronglyMeasurable d
    (Filter.Eventually.of_forall fun v ↦
      (PiLp.norm_apply_le (truncVec d v) i).trans (norm_truncVec_le hd v))

/-- By negation symmetry of `levyStepVectorMeasure`, every coordinate of `truncVec d v` has
zero mean. -/
theorem integral_coord_truncVec_levyStepVectorMeasure (μ : ℝ) (lmax : ℝ≥0∞) (d : ℝ)
    (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), truncVec d v i
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) = 0 := by
  let ν := levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax
  have hmp : MeasurePreserving (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 3))) ν ν :=
    ⟨(MeasurableEquiv.neg _).measurable, map_neg_levyStepVectorMeasure _ μ lmax⟩
  have hsym : (∫ v : EuclideanSpace ℝ (Fin 3), truncVec d v i ∂ν) =
      -(∫ v : EuclideanSpace ℝ (Fin 3), truncVec d v i ∂ν) := by
    calc ∫ v, truncVec d v i ∂ν
        = ∫ v, truncVec d (-v) i ∂ν :=
          (hmp.integral_comp' (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ truncVec d v i)).symm
      _ = ∫ v, -(truncVec d v i) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
            dsimp only; rw [truncVec_neg]; simp)
      _ = -(∫ v, truncVec d v i ∂ν) := integral_neg _
  linarith

private lemma three_mul_integral_coord_sq_truncVec {μ d : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞)
    (hd : 0 ≤ d) (i : Fin 3) :
    3 * ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) =
      ∫ ℓ : ℝ, (if ℓ ≤ d then ℓ ^ 2 else 0) ∂(levyStepLenMeasure μ lmax) := by
  let ν := levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax
  have heq_coord : ∀ j : Fin 3, ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v j) ^ 2 ∂ν =
      ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2 ∂ν := fun j ↦ by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv ν ν :=
      ⟨e.continuous.measurable, map_levyStepVectorMeasure_linearIsometryEquiv e μ lmax⟩
    calc ∫ v, (truncVec d v j) ^ 2 ∂ν
        = ∫ v, (truncVec d (e v) j) ^ 2 ∂ν :=
          (hmp.integral_comp' (g := fun v : EuclideanSpace ℝ (Fin 3) ↦ (truncVec d v j) ^ 2)).symm
      _ = ∫ v, (truncVec d v i) ^ 2 ∂ν := integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
          dsimp only; rw [truncVec_linearIsometryEquiv]
          simp [e, LinearIsometryEquiv.piLpCongrLeft_apply])
  have hint : ∀ j : Fin 3,
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ (truncVec d v j) ^ 2) ν :=
    fun j ↦ (memLp_coord_truncVec_levyStepVectorMeasure hμ lmax hd j).integrable_sq
  have h01 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (truncVec d v 0) ^ 2 + (truncVec d v 1) ^ 2) ν := (hint 0).add (hint 1)
  have hnorm_sq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖truncVec d v‖ ^ 2) =
      fun v : EuclideanSpace ℝ (Fin 3) ↦
        (truncVec d v 0) ^ 2 + (truncVec d v 1) ^ 2 + (truncVec d v 2) ^ 2 := by
    ext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hsum : (∫ v, (truncVec d v 0) ^ 2 ∂ν) + (∫ v, (truncVec d v 1) ^ 2 ∂ν) +
        (∫ v, (truncVec d v 2) ^ 2 ∂ν) = ∫ v, ‖truncVec d v‖ ^ 2 ∂ν := by
    rw [← integral_add (hint 0) (hint 1), ← integral_add h01 (hint 2), ← hnorm_sq]
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖truncVec d v‖ ^ 2 = (fun ℓ : ℝ ↦ if ℓ ≤ d then ℓ ^ 2 else 0) ‖v‖ := fun v ↦ by
    by_cases h : ‖v‖ ≤ d <;> simp [truncVec_apply, h]
  have hg_meas : Measurable (fun ℓ : ℝ ↦ if ℓ ≤ d then ℓ ^ 2 else 0) :=
    Measurable.ite measurableSet_Iic (measurable_id.pow_const 2) measurable_const
  rw [heq_coord 0, heq_coord 1, heq_coord 2] at hsum
  have h3 : 3 * ∫ v, (truncVec d v i) ^ 2 ∂ν = ∫ v, ‖truncVec d v‖ ^ 2 ∂ν := by linarith
  rw [h3]; simp_rw [hcomp]
  rw [← map_norm_levyStepVectorMeasure (E := EuclideanSpace ℝ (Fin 3)) μ lmax]
  exact (integral_map continuous_norm.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm

private lemma lintegral_trunc_sq_levyStepLenMeasure_le {μ d : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞)
    (hd : 1 ≤ d) :
    ENNReal.ofReal (∫ ℓ : ℝ, (if ℓ ≤ d then ℓ ^ 2 else 0) ∂(levyStepLenMeasure μ lmax)) ≤
      ENNReal.ofReal (1 / 3 : ℝ) + ∫⁻ ℓ in Set.Ioc 1 d, ENNReal.ofReal (ℓ ^ (2 - μ)) := by
  let g : ℝ → ℝ := fun ℓ ↦ if ℓ ≤ d then ℓ ^ 2 else 0
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iic (measurable_id.pow_const 2) measurable_const
  have hg_nn : 0 ≤ᵐ[levyStepLenMeasure μ lmax] g :=
    Filter.Eventually.of_forall fun ℓ ↦ by dsimp only [g]; split_ifs <;> positivity
  have : IsProbabilityMeasure (levyStepLenMeasure μ lmax) :=
    isProbabilityMeasure_levyStepLenMeasure hμ lmax
  have hg_int : Integrable g (levyStepLenMeasure μ lmax) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (d ^ 2) ?_
    filter_upwards [ae_pos_levyStepLenMeasure μ lmax] with ℓ hℓ
    dsimp only [g]; split_ifs with hle
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ hℓ.le hle 2
    · simp only [norm_zero]; exact sq_nonneg d
  rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, levyStepLenMeasure_def]
  have hdens_meas : Measurable (fun ℓ ↦ ENNReal.ofReal (levyNormConst μ lmax) *
      levyStepRawDensity μ lmax ℓ) := measurable_const.mul (measurable_levyStepRawDensity μ lmax)
  change (∫⁻ ℓ, (ENNReal.ofReal ∘ g) ℓ ∂(volume.withDensity
      fun ℓ ↦ ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul volume hdens_meas
    (ENNReal.measurable_ofReal.comp hg_meas)]
  simp only [Pi.mul_apply, Function.comp_def]
  have hIoc_eq : ∫⁻ ℓ, (ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ) *
        ENNReal.ofReal (g ℓ) =
      ∫⁻ ℓ in Set.Ioc 0 d, (ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ) *
        ENNReal.ofReal (g ℓ) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun ℓ ↦ ?_
    by_cases hmem : ℓ ∈ Set.Ioc 0 d
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
      rcases hmem with h0 | hgt
      · rw [levyStepRawDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h h0), mul_zero,
          zero_mul]
      · dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hgt h),
          ENNReal.ofReal_zero, mul_zero]
  have hC_le : ENNReal.ofReal (levyNormConst μ lmax) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (levyNormConst_le_one hμ lmax)
  have hIoc01 : ∫⁻ ℓ in Set.Ioc (0 : ℝ) 1,
        (ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ) *
          ENNReal.ofReal (g ℓ) ≤ ENNReal.ofReal (1 / 3 : ℝ) := by
    calc ∫⁻ ℓ in Set.Ioc (0 : ℝ) 1,
            (ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ) *
              ENNReal.ofReal (g ℓ)
        ≤ ∫⁻ ℓ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (ℓ ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun ℓ hℓ ↦ ?_
          have hraw : levyStepRawDensity μ lmax ℓ = 1 := by
            rw [levyStepRawDensity_apply,
              ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h hℓ.2)]
          rw [hraw, mul_one]; dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hℓ.2.trans hd))]
          exact mul_le_of_le_one_left bot_le hC_le
      _ = ENNReal.ofReal (∫ ℓ in (0 : ℝ)..1, ℓ ^ 2) := by
          have hint : IntegrableOn (fun ℓ : ℝ ↦ ℓ ^ 2) (Set.Ioc 0 1) :=
            (continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
            ← intervalIntegral.integral_of_le zero_le_one]
      _ = ENNReal.ofReal (1 / 3 : ℝ) := by rw [integral_pow]; norm_num
  have hIoc1d : ∫⁻ ℓ in Set.Ioc 1 d,
        (ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ) *
          ENNReal.ofReal (g ℓ) ≤ ∫⁻ ℓ in Set.Ioc 1 d, ENNReal.ofReal (ℓ ^ (2 - μ)) := by
    refine setLIntegral_mono' measurableSet_Ioc fun ℓ hℓ ↦ ?_
    have hℓ0 : 0 < ℓ := lt_trans zero_lt_one hℓ.1
    have hraw : levyStepRawDensity μ lmax ℓ ≤ ENNReal.ofReal (ℓ ^ (-μ)) := by
      rw [levyStepRawDensity_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [hℓ.1]),
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hℓ.1 h)]
      split_ifs <;> [exact le_rfl; exact bot_le]
    have hprod_le : ENNReal.ofReal (levyNormConst μ lmax) * levyStepRawDensity μ lmax ℓ ≤
        ENNReal.ofReal (ℓ ^ (-μ)) := by simpa [one_mul] using mul_le_mul' hC_le hraw
    refine (mul_le_mul_of_nonneg_right hprod_le bot_le).trans (le_of_eq ?_)
    dsimp only [g]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hℓ.2),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hℓ0.le (-μ))]
    congr 1; rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_add hℓ0, neg_add_eq_sub, Nat.cast_ofNat]
  rw [hIoc_eq, ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hd,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  exact add_le_add hIoc01 hIoc1d

/-- Explicit `O(d ^ (3 - μ))` coordinate second-moment bound for truncated 3D Lévy step vectors
when `2 < μ < 3` and `1 ≤ d`. -/
theorem integral_coord_sq_truncVec_le_of_two_lt_lt_three {μ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ < 3)
    (lmax : ℝ≥0∞) {d : ℝ} (hd : 1 ≤ d) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) ≤
      (1 / 3 : ℝ) * (1 / 3 + 1 / (3 - μ)) * d ^ (3 - μ) := by
  have hμ1 : 1 < μ := by linarith
  have hIoc1d : ∫⁻ ℓ in Set.Ioc 1 d, ENNReal.ofReal (ℓ ^ (2 - μ)) ≤
      ENNReal.ofReal (d ^ (3 - μ) / (3 - μ)) := by
    have hint : IntegrableOn (fun ℓ : ℝ ↦ ℓ ^ (2 - μ)) (Set.Ioc 1 d) :=
      (ContinuousOn.rpow_const continuousOn_id fun ℓ hℓ ↦
        Or.inl (by dsimp; linarith [hℓ.1])).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 1 d)] fun ℓ : ℝ ↦ ℓ ^ (2 - μ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
      exact Real.rpow_nonneg (by linarith [hℓ.1]) _
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 d := by
      rw [Set.uIcc_of_le hd]; intro hmem; linarith [hmem.1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hd,
      integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow, show 2 - μ + 1 = 3 - μ by ring]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hlint := (lintegral_trunc_sq_levyStepLenMeasure_le hμ1 lmax hd).trans
    (add_le_add_right hIoc1d _)
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity)] at hlint
  have hnn_int : 0 ≤ ∫ ℓ : ℝ, (if ℓ ≤ d then ℓ ^ 2 else 0) ∂(levyStepLenMeasure μ lmax) :=
    integral_nonneg fun ℓ ↦ by split_ifs <;> positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  have hpow1 : 1 ≤ d ^ (3 - μ) := Real.one_le_rpow hd (by linarith)
  have h3_le : 3 * ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) ≤
      (1 / 3 + 1 / (3 - μ)) * d ^ (3 - μ) := by
    calc 3 * ∫ v, (truncVec d v i) ^ 2
          ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax)
        = ∫ ℓ : ℝ, (if ℓ ≤ d then ℓ ^ 2 else 0) ∂(levyStepLenMeasure μ lmax) :=
          three_mul_integral_coord_sq_truncVec hμ1 lmax (by linarith) i
      _ ≤ 1 / 3 + d ^ (3 - μ) / (3 - μ) := hreal
      _ ≤ (1 / 3) * d ^ (3 - μ) + d ^ (3 - μ) / (3 - μ) := by nlinarith
      _ = (1 / 3 + 1 / (3 - μ)) * d ^ (3 - μ) := by ring
  linarith

/-- Explicit `O(1 + Real.log d)` coordinate second-moment bound for truncated 3D Lévy step
vectors at the critical exponent `μ = 3` for `1 ≤ d`. -/
theorem integral_coord_sq_truncVec_le_of_eq_three (lmax : ℝ≥0∞) {d : ℝ} (hd : 1 ≤ d) (i : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 lmax) ≤
      (1 / 3 : ℝ) * (1 / 3 + Real.log d) := by
  have hμ1 : (1 : ℝ) < 3 := by norm_num
  have hIoc1d : ∫⁻ ℓ in Set.Ioc 1 d, ENNReal.ofReal (ℓ ^ ((2 : ℝ) - 3)) =
      ENNReal.ofReal (Real.log d) := by
    have hint : IntegrableOn (fun ℓ : ℝ ↦ ℓ ^ ((2 : ℝ) - 3)) (Set.Ioc 1 d) :=
      (ContinuousOn.rpow_const continuousOn_id fun ℓ hℓ ↦
        Or.inl (by dsimp; linarith [hℓ.1])).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 1 d)] fun ℓ : ℝ ↦ ℓ ^ ((2 : ℝ) - 3) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ℓ hℓ
      exact Real.rpow_nonneg (by linarith [hℓ.1]) _
    have hfun : (fun ℓ : ℝ ↦ ℓ ^ ((2 : ℝ) - 3)) = fun ℓ ↦ ℓ⁻¹ := by
      ext ℓ; rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hd,
      hfun, integral_inv_of_pos zero_lt_one (by linarith), div_one]
  have hlint := (lintegral_trunc_sq_levyStepLenMeasure_le hμ1 lmax hd).trans
    (le_of_eq (by rw [hIoc1d, ← ENNReal.ofReal_add (by norm_num) (Real.log_nonneg hd)]))
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by
    have := Real.log_nonneg hd; positivity)).mp hlint
  have h3_le : 3 * ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 lmax) ≤ 1 / 3 + Real.log d := by
    rw [three_mul_integral_coord_sq_truncVec hμ1 lmax (by linarith) i]; exact hreal
  linarith

end TruncatedMoments

/-! ### 3. Truncation Coupling Tail Bound for Ball Exit Steps -/

section Coupling

/-- Truncation coupling tail bound for `exitBallStep`: up to step `m`, exiting `B(x₀, d)` is
controlled by the probability of a single jump exceeding `d` plus the truncated-walk Kolmogorov
maximal tail bound. -/
theorem prob_exitBallStep_le_of_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {μ : ℝ} (hμ : 1 < μ) (lmax : ℝ≥0∞)
    (hV : ∀ s, Measurable (V s)) (hindep : iIndepFun V P)
    (hlaw : ∀ s, HasLaw (V s) (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) P)
    {d : ℝ} (hd : 1 ≤ d) {σ : ℝ}
    (hvar : ∀ i : Fin 3, ∫ v : EuclideanSpace ℝ (Fin 3), (truncVec d v i) ^ 2
      ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) ≤ σ ^ 2)
    (m : ℕ) :
    P {ω | exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d ω ≤
        (m : WithTop ℕ)} ≤
      ENNReal.ofReal ((m : ℝ) * (1 / (μ - 1) * d ^ (1 - μ) + 9 * σ ^ 2 / d ^ 2)) := by
  let Vtr : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun s ω ↦ truncVec d (V s ω)
  have hd0 : 0 ≤ d := by linarith
  have hd_pos : 0 < d := by linarith
  have hsub : {ω | exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d ω ≤
        (m : WithTop ℕ)} ⊆
      (⋃ s ∈ Finset.range m, {ω | d < ‖V s ω‖}) ∪
        {ω | d ≤ maxDisp (fun s ↦ Vtr s ω) m} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, exitBallStep_le_iff] at hω
    obtain ⟨j, hj, hdist⟩ := hω
    by_cases hbig : ∃ s ∈ Finset.range m, d < ‖V s ω‖
    · exact Or.inl (Set.mem_biUnion (Exists.choose_spec hbig).1 (Exists.choose_spec hbig).2)
    · push Not at hbig
      refine Or.inr ?_
      rw [Set.mem_ofPred_eq]
      have hsum_eq : additivePath (0 : EuclideanSpace ℝ (Fin 3)) (fun s ↦ V s ω) j =
          additivePath (0 : EuclideanSpace ℝ (Fin 3)) (fun s ↦ Vtr s ω) j := by
        simp only [additivePath_def, zero_add]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsm := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hs) hj)
        simp [Vtr, truncVec_apply, hbig s hsm]
      have hnorm : d ≤ ‖additivePath (0 : EuclideanSpace ℝ (Fin 3)) (fun s ↦ Vtr s ω) j‖ := by
        rw [← hsum_eq]; simpa [additivePath_zero, dist_add_left, dist_zero_right] using hdist
      exact hnorm.trans (le_maxDisp_of_le (fun s ↦ Vtr s ω) hj)
  have hjump : ∀ s, P {ω | d < ‖V s ω‖} ≤ ENNReal.ofReal (1 / (μ - 1) * d ^ (1 - μ)) := fun s ↦ by
    have hlaw_n : P.map (norm ∘ V s) = levyStepLenMeasure μ lmax := by
      rw [← Measure.map_map continuous_norm.measurable (hV s), (hlaw s).map_eq,
        map_norm_levyStepVectorMeasure]
    have heq : P {ω | d < ‖V s ω‖} = levyStepLenMeasure μ lmax (Set.Ioi d) := by
      rw [← hlaw_n, Measure.map_apply (continuous_norm.measurable.comp (hV s)) measurableSet_Ioi]
      rfl
    have : IsProbabilityMeasure (levyStepLenMeasure μ lmax) :=
      isProbabilityMeasure_levyStepLenMeasure hμ lmax
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((levyStepLenMeasure_Ioi_le hμ lmax hd).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (levyNormConst_le_one hμ lmax) (by linarith))
        (Real.rpow_nonneg hd0 _)))
  have hVtr_meas : ∀ s, Measurable (Vtr s) := fun s ↦ (measurable_truncVec d).comp (hV s)
  have hVtr_indep : iIndepFun Vtr P :=
    hindep.comp (fun _ ↦ truncVec d) (fun _ ↦ measurable_truncVec d)
  have hVtr_L2 : ∀ s i, MemLp (fun ω ↦ Vtr s ω i) 2 P := fun s i ↦ MemLp.of_bound
    ((EuclideanSpace.proj i).continuous.measurable.comp (hVtr_meas s)).aestronglyMeasurable d
    (Filter.Eventually.of_forall fun ω ↦
      (PiLp.norm_apply_le (Vtr s ω) i).trans (norm_truncVec_le hd0 _))
  have hVtr_mean : ∀ s i, ∫ ω, Vtr s ω i ∂P = 0 := fun s i ↦ by
    have hcomp : ∫ ω, Vtr s ω i ∂P = ∫ v, truncVec d v i
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) :=
      (hlaw s).integral_comp ((EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_truncVec d)).aestronglyMeasurable
    rw [hcomp, integral_coord_truncVec_levyStepVectorMeasure]
  have hVtr_var : ∀ s i, ∫ ω, (Vtr s ω i) ^ 2 ∂P ≤ σ ^ 2 := fun s i ↦ by
    have hcomp : ∫ ω, (Vtr s ω i) ^ 2 ∂P = ∫ v, (truncVec d v i) ^ 2
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ lmax) :=
      (hlaw s).integral_comp (((EuclideanSpace.proj i).continuous.pow 2).measurable.comp
        (measurable_truncVec d)).aestronglyMeasurable
    rw [hcomp]; exact hvar i
  have hkolm := prob_maxDisp_ge_le_of_pos hVtr_meas hVtr_indep hVtr_L2 hVtr_mean hVtr_var hd_pos m
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hkolm
  have hUnion : P (⋃ s ∈ Finset.range m, {ω | d < ‖V s ω‖}) ≤
      ENNReal.ofReal ((m : ℝ) * (1 / (μ - 1) * d ^ (1 - μ))) := by
    calc P (⋃ s ∈ Finset.range m, {ω | d < ‖V s ω‖})
        ≤ ∑ s ∈ Finset.range m, P {ω | d < ‖V s ω‖} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _s ∈ Finset.range m, ENNReal.ofReal (1 / (μ - 1) * d ^ (1 - μ)) :=
          Finset.sum_le_sum fun s _ ↦ hjump s
      _ = ENNReal.ofReal ((m : ℝ) * (1 / (μ - 1) * d ^ (1 - μ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hUnion hkolm).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private lemma meanExitBallStep_ge_of_trunc_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hV : ∀ s, Measurable (V s))
    {d K A : ℝ} (hK : 0 < K) (hA : 0 < A)
    (htail : ∀ m : ℕ,
      P {ω | exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d ω ≤
          (m : WithTop ℕ)} ≤ ENNReal.ofReal ((m : ℝ) * K / A)) :
    ENNReal.ofReal (A / (4 * K)) ≤
      meanExitBallTime P (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d := by
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin 3) :=
    fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k
  let Z₀ : ℕ → Ω → EuclideanSpace ℝ (Fin 3) := fun k ω ↦ additivePath 0 (fun s ↦ V s ω) k
  have hZ_eq : exitBallStep Z d = exitBallStep Z₀ d := by
    ext ω; simp only [exitBallStep_apply, Z, Z₀]; congr 1; ext k ω'; rw [dist_add_left]
  change ENNReal.ofReal (A / (4 * K)) ≤ meanExitBallTime P Z d
  rw [meanExitBallTime_def, hZ_eq]
  have hZ₀_meas : ∀ k, Measurable (Z₀ k) := fun k ↦ by
    simp_rw [Z₀, additivePath_def, zero_add]
    exact Finset.measurable_sum (Finset.range k) fun s _ ↦ hV s
  have hτ_meas : Measurable (exitBallStep Z₀ d) := measurable_exitBallStep hZ₀_meas d
  let m : ℕ := Nat.floor (A / (2 * K))
  have hm_le : (m : ℝ) ≤ A / (2 * K) := Nat.floor_le (by positivity)
  have hlt_m1 : A / (2 * K) < (m : ℝ) + 1 := Nat.lt_floor_add_one (A / (2 * K))
  have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hle_half : P {ω | exitBallStep Z₀ d ω ≤ (m : WithTop ℕ)} ≤ 2⁻¹ := by
    rw [← hZ_eq]; refine (htail m).trans ?_; rw [hhalf_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have hmul : (m : ℝ) * K ≤ A / 2 := by
      calc (m : ℝ) * K ≤ A / (2 * K) * K := mul_le_mul_of_nonneg_right hm_le hK.le
        _ = A / 2 := by field_simp [hK.ne']
    exact (div_le_iff₀ hA).mpr (by linarith)
  have hge_half : (2⁻¹ : ℝ≥0∞) ≤
      P {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} := by
    let S : Set Ω := {ω | exitBallStep Z₀ d ω ≤ (m : WithTop ℕ)}
    have hS_meas : MeasurableSet S := hτ_meas measurableSet_Iic
    have hcompl_eq : Sᶜ = {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} := by
      ext ω; rw [Set.mem_compl_iff]
      change ¬ exitBallStep Z₀ d ω ≤ (m : WithTop ℕ) ↔
        ((m + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω
      rw [not_le]
      rcases eq_or_ne (exitBallStep Z₀ d ω) ⊤ with htop | hne
      · rw [htop]; simp
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hk, ENat.some_eq_natCast, Nat.cast_lt, Nat.cast_le]; omega
    rw [← hcompl_eq]
    have hadd := measure_add_measure_compl (μ := P) hS_meas
    rw [measure_univ] at hadd
    have hsum_le : P S + 2⁻¹ ≤ 1 := by
      calc P S + (2⁻¹ : ℝ≥0∞) ≤ 2⁻¹ + 2⁻¹ := add_le_add_left hle_half _
        _ = 1 := by simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
    rw [← hadd] at hsum_le
    exact ENNReal.le_of_add_le_add_left (measure_ne_top P S) hsum_le
  have hmarkov : ((m + 1 : ℕ) : ℝ≥0∞) *
      P {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} ≤
      ∫⁻ ω, ENat.toENNReal (exitBallStep Z₀ d ω) ∂P := by
    have hset : {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} =
        {ω | ((m + 1 : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal (exitBallStep Z₀ d ω)} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      rcases eq_or_ne (exitBallStep Z₀ d ω) ⊤ with htop | hne
      · rw [htop, toENNReal_withTop_top]; simp
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← hk, ENat.some_eq_natCast, toENNReal_withTop_coe, Nat.cast_le, Nat.cast_le]
    rw [hset]
    exact mul_meas_ge_le_lintegral₀
      ((measurable_of_countable fun t : WithTop ℕ ↦ ENat.toENNReal t).comp hτ_meas).aemeasurable
      ((m + 1 : ℕ) : ℝ≥0∞)
  calc ENNReal.ofReal (A / (4 * K))
      = ENNReal.ofReal (A / (2 * K)) * 2⁻¹ := by
        rw [hhalf_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ bot_le
        rw [← ENNReal.ofReal_natCast (m + 1), Nat.cast_add, Nat.cast_one]
        exact ENNReal.ofReal_le_ofReal hlt_m1.le
    _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * P {ω | ((m + 1 : ℕ) : WithTop ℕ) ≤ exitBallStep Z₀ d ω} :=
        mul_le_mul_of_nonneg_left hge_half bot_le
    _ ≤ ∫⁻ ω, ENat.toENNReal (exitBallStep Z₀ d ω) ∂P := hmarkov

private lemma lintegral_norm_levyStepVectorMeasure_eq {μ L : ℝ} (hμ : 2 < μ) (hL : 1 < L) :
    ∫⁻ v : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal ‖v‖
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) =
      ENNReal.ofReal (levyMoment μ (ENNReal.ofReal L) 1) := by
  have : IsProbabilityMeasure (levyStepLenMeasure μ (ENNReal.ofReal L)) :=
    isProbabilityMeasure_levyStepLenMeasure (by linarith) (ENNReal.ofReal L)
  have h1L : (1 : ℝ≥0∞) < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hL
  have hint : Integrable (fun ℓ : ℝ ↦ ℓ) (levyStepLenMeasure μ (ENNReal.ofReal L)) := by
    refine Integrable.of_bound aestronglyMeasurable_id L ?_
    filter_upwards [ae_pos_levyStepLenMeasure μ (ENNReal.ofReal L),
      ae_ofReal_lt_levyStepLenMeasure μ h1L] with ℓ h0 hlt
    rw [Real.norm_of_nonneg h0.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt).le
  have hnn : 0 ≤ᵐ[levyStepLenMeasure μ (ENNReal.ofReal L)] fun ℓ : ℝ ↦ ℓ :=
    (ae_pos_levyStepLenMeasure μ (ENNReal.ofReal L)).mono fun _ h ↦ h.le
  have hmap : ∫⁻ v : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal ‖v‖
        ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) =
      ∫⁻ ℓ : ℝ, ENNReal.ofReal ℓ ∂(levyStepLenMeasure μ (ENNReal.ofReal L)) := by
    rw [← map_norm_levyStepVectorMeasure (E := EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L),
      lintegral_map ENNReal.measurable_ofReal continuous_norm.measurable]
  rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hint hnn, levyMoment_def]; simp

private lemma meanExitBallTime_levy_of_step {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [AddCommMonoid α] [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] [MeasurableAdd₂ α]
    {μ L d c₀ A : ℝ} (hμ2 : 2 < μ) (hL : 1 < L) (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A)
    {x₀ : Ω → α} {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → α} (hx₀ : Measurable x₀) (hV : ∀ s, Measurable (V s))
    (hf : Measurable f) (hindep : iIndepFun V P) (hindep₀ : IndepFun x₀ (fun ω k ↦ V k ω) P)
    (hlaw : ∀ s, HasLaw (V s)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) P)
    (hstep : ENNReal.ofReal (c₀ * A) ≤
      meanExitBallTime P (fun k ω ↦ x₀ ω + f (additivePath 0 (fun s ↦ V s ω) k)) d) :
    ENNReal.ofReal ((c₀ * ((μ - 1) / (2 * μ))) * A) ≤
      meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
        (exitBallStep (fun k ω ↦ x₀ ω + f (additivePath 0 (fun s ↦ V s ω) k)) d) := by
  have hm_pos : 0 < (μ - 1) / (2 * μ) := div_pos (by linarith) (by linarith)
  have hmom_le : (μ - 1) / (2 * μ) ≤ levyMoment μ (ENNReal.ofReal L) 1 :=
    (levyFirstMoment_bounds_of_two_lt hμ2 hL).1
  have hcost_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal ‖v‖) :=
    ENNReal.measurable_ofReal.comp continuous_norm.measurable
  have hcost_pos : 0 < ∫⁻ v : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal ‖v‖
      ∂(levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) := by
    rw [lintegral_norm_levyStepVectorMeasure_eq hμ2 hL]
    exact ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hm_pos hmom_le)
  rw [meanExitBallTime_additivePath_eq_mul d hx₀ hV hf hindep hindep₀ hlaw hcost_meas hcost_pos,
    lintegral_norm_levyStepVectorMeasure_eq hμ2 hL]
  calc ENNReal.ofReal ((c₀ * ((μ - 1) / (2 * μ))) * A)
      = ENNReal.ofReal (c₀ * A) * ENNReal.ofReal ((μ - 1) / (2 * μ)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hc₀ hA)]; congr 1; ring
    _ ≤ meanExitBallTime P (fun k ω ↦ x₀ ω + f (additivePath 0 (fun s ↦ V s ω) k)) d *
          ENNReal.ofReal (levyMoment μ (ENNReal.ofReal L) 1) :=
        mul_le_mul' hstep (ENNReal.ofReal_le_ofReal hmom_le)

end Coupling

/-! ### 4. Diffusive Ball-Exit Step and Travel-Time Lower Bounds (`2 < μ ≤ 3`) -/

section DiffusiveBounds

private lemma meanExitBallStep_levy_explicit_of_two_lt_lt_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
    {μ L d : ℝ} (hμ2 : 2 < μ) (hμ3 : μ < 3) (_hL : 1 < L) (hd : 1 ≤ d)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hV : ∀ s, Measurable (V s))
    (hindep : iIndepFun V P)
    (hlaw : ∀ s, HasLaw (V s)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L))
      P) :
    ENNReal.ofReal ((1 / (4 * (1 / (μ - 1) + 1 + 3 / (3 - μ)))) * d ^ (μ - 1)) ≤
      meanExitBallTime P (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d := by
  have hμ1 : 1 < μ := by linarith
  have hd_pos : 0 < d := by linarith
  let Cμ : ℝ := (1 / 3 : ℝ) * (1 / 3 + 1 / (3 - μ))
  let σ : ℝ := Real.sqrt (Cμ * d ^ (3 - μ))
  have hCμ_pos : 0 < Cμ := by have : 0 < 3 - μ := sub_pos.mpr hμ3; positivity
  have hσ_sq : σ ^ 2 = Cμ * d ^ (3 - μ) := Real.sq_sqrt (by positivity)
  let K : ℝ := 1 / (μ - 1) + 1 + 3 / (3 - μ)
  have hK_pos : 0 < K := by
    have : 0 < μ - 1 := sub_pos.mpr hμ1; have : 0 < 3 - μ := sub_pos.mpr hμ3; positivity
  have hA_pos : 0 < d ^ (μ - 1) := Real.rpow_pos_of_pos hd_pos _
  have htail : ∀ m : ℕ,
      P {ω | exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d ω ≤
          (m : WithTop ℕ)} ≤ ENNReal.ofReal ((m : ℝ) * K / d ^ (μ - 1)) := by
    intro m
    refine (prob_exitBallStep_le_of_trunc x₀ hμ1 (ENNReal.ofReal L) hV hindep hlaw hd (fun i ↦ by
      rw [hσ_sq]
      exact integral_coord_sq_truncVec_le_of_two_lt_lt_three hμ2 hμ3 (ENNReal.ofReal L) hd i)
      m).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    have hpow_div : d ^ (3 - μ) / d ^ 2 = d ^ (1 - μ) := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_sub hd_pos]; congr 1; ring
    have hpow_inv : d ^ (1 - μ) = (d ^ (μ - 1))⁻¹ := by
      rw [← Real.rpow_neg hd_pos.le]; congr 1; ring
    have h9C : 9 * Cμ = 1 + 3 / (3 - μ) := by dsimp only [Cμ]; ring
    have h_inner : 1 / (μ - 1) * d ^ (1 - μ) + 9 * σ ^ 2 / d ^ 2 = K / d ^ (μ - 1) := by
      rw [hσ_sq, mul_div_assoc, mul_div_assoc, hpow_div, ← mul_assoc, h9C, hpow_inv]
      dsimp only [K]; ring
    rw [h_inner, mul_div_assoc]
  have hstep := meanExitBallStep_ge_of_trunc_tail x₀ hV hK_pos hA_pos htail
  rwa [show d ^ (μ - 1) / (4 * K) = (1 / (4 * K)) * d ^ (μ - 1) by ring] at hstep

/-- Uniform `Ω(d ^ (μ - 1))` lower bound on the expected ball-exit step in `ℝ³` for
`2 < μ < 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallStep_levy_ge_of_two_lt_lt_three {μ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ < 3) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}, (∀ s, Measurable (V s)) →
        iIndepFun V P → (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ (μ - 1)) ≤
          meanExitBallTime P (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d := by
  refine ⟨1 / (4 * (1 / (μ - 1) + 1 + 3 / (3 - μ))), ?_, fun {_} _ {_} _ {_} hL x₀ {_} hV
      hindep hlaw {_} hd ↦
      meanExitBallStep_levy_explicit_of_two_lt_lt_three x₀ hμ2 hμ3 hL hd hV hindep hlaw⟩
  exact div_pos one_pos (mul_pos (by norm_num)
    (add_pos (add_pos (one_div_pos.mpr (by linarith)) zero_lt_one)
      (div_pos (by norm_num) (by linarith))))

/-- Uniform `Ω(d ^ (μ - 1))` lower bound on the expected ball-exit step on
`PeriodicTorus (Fin 3) M` for `2 < μ < 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallStep_levy_torus_ge_of_two_lt_lt_three {μ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ < 3) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (M : ℝ) (x₀ : Ω → PeriodicTorus (Fin 3) M)
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}, (∀ s, Measurable (V s)) →
        iIndepFun V P → (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ (μ - 1)) ≤
          meanExitBallTime P
            (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d := by
  obtain ⟨c, hc, hstep⟩ := meanExitBallStep_levy_ge_of_two_lt_lt_three hμ2 hμ3
  refine ⟨c, hc, fun {_} _ {_} _ {_} hL M x₀ {V} hV hindep hlaw {d} hd ↦
    (hstep hL (fun _ ↦ 0) hV hindep hlaw hd).trans ?_⟩
  rw [meanExitBallTime_def, meanExitBallTime_def]
  exact lintegral_mono fun ω ↦
    ENat.toENNReal_mono (exitBallStep_torus_ge_euclidean M x₀ (fun _ ↦ 0) V d ω)

/-- Uniform `Ω(d ^ (μ - 1))` lower bound on the expected unit-speed ball-exit travel time in
`ℝ³` for `2 < μ < 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallTime_levy_ge_of_two_lt_lt_three {μ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ < 3) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ {x₀ : Ω → EuclideanSpace ℝ (Fin 3)}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
        Measurable x₀ → (∀ s, Measurable (V s)) →
        iIndepFun V P → IndepFun x₀ (fun ω k ↦ V k ω) P →
        (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ (μ - 1)) ≤
          meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
            (exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d) := by
  obtain ⟨c₀, hc₀, hstep⟩ := meanExitBallStep_levy_ge_of_two_lt_lt_three hμ2 hμ3
  refine ⟨c₀ * ((μ - 1) / (2 * μ)), mul_pos hc₀ (div_pos (by linarith) (by linarith)), ?_⟩
  intro Ω _ P _ L hL x₀ V hx₀ hV hindep hindep₀ hlaw d hd
  simpa only [id_eq] using meanExitBallTime_levy_of_step (f := id) hμ2 hL hc₀.le
    (Real.rpow_nonneg (by linarith) _) hx₀ hV measurable_id hindep hindep₀ hlaw
    (hstep hL x₀ hV hindep hlaw hd)

/-- Uniform `Ω(d ^ (μ - 1))` lower bound on the expected unit-speed ball-exit travel time on
`PeriodicTorus (Fin 3) M` for `2 < μ < 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallTime_levy_torus_ge_of_two_lt_lt_three {μ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ < 3) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (M : ℝ) {x₀ : Ω → PeriodicTorus (Fin 3) M}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
        Measurable x₀ → (∀ s, Measurable (V s)) →
        iIndepFun V P → IndepFun x₀ (fun ω k ↦ V k ω) P →
        (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ (μ - 1)) ≤
          meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
            (exitBallStep
              (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d) := by
  obtain ⟨c₀, hc₀, hstep⟩ := meanExitBallStep_levy_torus_ge_of_two_lt_lt_three hμ2 hμ3
  refine ⟨c₀ * ((μ - 1) / (2 * μ)), mul_pos hc₀ (div_pos (by linarith) (by linarith)), ?_⟩
  intro Ω _ P _ L hL M x₀ V hx₀ hV hindep hindep₀ hlaw d hd
  exact meanExitBallTime_levy_of_step hμ2 hL hc₀.le (Real.rpow_nonneg (by linarith) _) hx₀ hV
    (measurable_periodicTorusMk M) hindep hindep₀ hlaw (hstep hL M x₀ hV hindep hlaw hd)

private lemma meanExitBallStep_levy_explicit_of_eq_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
    {L d : ℝ} (_hL : 1 < L) (hd : 1 ≤ d)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hV : ∀ s, Measurable (V s))
    (hindep : iIndepFun V P)
    (hlaw : ∀ s, HasLaw (V s)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) :
    ENNReal.ofReal ((1 / 12 : ℝ) * d ^ 2 / (1 + Real.log d)) ≤
      meanExitBallTime P (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d := by
  have hd_pos : 0 < d := by linarith
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg hd
  let σ : ℝ := Real.sqrt ((1 / 3 : ℝ) * (1 / 3 + Real.log d))
  have hσ_sq : σ ^ 2 = (1 / 3 : ℝ) * (1 / 3 + Real.log d) := Real.sq_sqrt (by positivity)
  let A : ℝ := d ^ 2 / (1 + Real.log d)
  have hA_pos : 0 < A := by positivity
  have htail : ∀ m : ℕ,
      P {ω | exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d ω ≤
          (m : WithTop ℕ)} ≤ ENNReal.ofReal ((m : ℝ) * 3 / A) := fun m ↦ by
    refine (prob_exitBallStep_le_of_trunc x₀ (by norm_num : (1 : ℝ) < 3) (ENNReal.ofReal L)
      hV hindep hlaw hd (fun i ↦ by
        rw [hσ_sq]
        exact integral_coord_sq_truncVec_le_of_eq_three (ENNReal.ofReal L) hd i) m).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hpow : d ^ ((1 : ℝ) - 3) = (d ^ 2)⁻¹ := by
      rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
        Real.rpow_natCast]
    have hle : 1 / ((3 : ℝ) - 1) * d ^ ((1 : ℝ) - 3) + 9 * σ ^ 2 / d ^ 2 ≤ 3 / A := by
      rw [hσ_sq, hpow]; dsimp only [A]
      rw [show 1 / ((3 : ℝ) - 1) * (d ^ 2)⁻¹ = (1 / 2) / d ^ 2 by ring,
        show 9 * ((1 / 3 : ℝ) * (1 / 3 + Real.log d)) / d ^ 2 = (1 + 3 * Real.log d) / d ^ 2
          by ring, ← add_div, div_div_eq_mul_div,
            div_le_div_iff_of_pos_right (sq_pos_of_pos hd_pos)]
      linarith
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m)
  have hstep := meanExitBallStep_ge_of_trunc_tail x₀ hV (by norm_num : (0 : ℝ) < 3) hA_pos htail
  rwa [show A / (4 * 3) = (1 / 12 : ℝ) * d ^ 2 / (1 + Real.log d) by dsimp only [A]; ring] at hstep

/-- Uniform `Ω(d ^ 2 / (1 + Real.log d))` lower bound on the expected ball-exit step in `ℝ³`
at `μ = 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallStep_levy_ge_of_eq_three :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}, (∀ s, Measurable (V s)) →
        iIndepFun V P → (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / (1 + Real.log d)) ≤
          meanExitBallTime P (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d :=
  ⟨1 / 12, by norm_num, fun {_} _ {_} _ {_} hL x₀ {_} hV hindep hlaw {_} hd ↦
    meanExitBallStep_levy_explicit_of_eq_three x₀ hL hd hV hindep hlaw⟩

/-- Uniform `Ω(d ^ 2 / (1 + Real.log d))` lower bound on the expected ball-exit step on
`PeriodicTorus (Fin 3) M` at `μ = 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallStep_levy_torus_ge_of_eq_three :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (M : ℝ) (x₀ : Ω → PeriodicTorus (Fin 3) M)
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}, (∀ s, Measurable (V s)) →
        iIndepFun V P → (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / (1 + Real.log d)) ≤
          meanExitBallTime P
            (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d := by
  obtain ⟨c, hc, hstep⟩ := meanExitBallStep_levy_ge_of_eq_three
  refine ⟨c, hc, fun {_} _ {_} _ {_} hL M x₀ {V} hV hindep hlaw {d} hd ↦
    (hstep hL (fun _ ↦ 0) hV hindep hlaw hd).trans ?_⟩
  rw [meanExitBallTime_def, meanExitBallTime_def]
  exact lintegral_mono fun ω ↦
    ENat.toENNReal_mono (exitBallStep_torus_ge_euclidean M x₀ (fun _ ↦ 0) V d ω)

/-- Uniform `Ω(d ^ 2 / (1 + Real.log d))` lower bound on the expected unit-speed ball-exit
travel time in `ℝ³` at `μ = 3`, valid for all cutoffs `L > 1` and radii `d ≥ 1`. -/
theorem meanExitBallTime_levy_ge_of_eq_three :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ {x₀ : Ω → EuclideanSpace ℝ (Fin 3)}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
        Measurable x₀ → (∀ s, Measurable (V s)) →
        iIndepFun V P → IndepFun x₀ (fun ω k ↦ V k ω) P →
        (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / (1 + Real.log d)) ≤
          meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
            (exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d) := by
  obtain ⟨c₀, hc₀, hstep⟩ := meanExitBallStep_levy_ge_of_eq_three
  refine ⟨c₀ * ((3 - 1) / (2 * 3)), by positivity, ?_⟩
  intro Ω _ P _ L hL x₀ V hx₀ hV hindep hindep₀ hlaw d hd
  have hstep' : ENNReal.ofReal (c₀ * (d ^ 2 / (1 + Real.log d))) ≤
      meanExitBallTime P (fun k ω ↦ x₀ ω + id (additivePath 0 (fun s ↦ V s ω) k)) d := by
    simpa only [id_eq, mul_div_assoc'] using hstep hL x₀ hV hindep hlaw hd
  simpa only [id_eq, mul_div_assoc'] using
    meanExitBallTime_levy_of_step (f := id) (by norm_num : (2 : ℝ) < 3) hL hc₀.le
      (div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (Real.log_nonneg hd)))
      hx₀ hV measurable_id hindep hindep₀ hlaw hstep'

/-- Uniform `Ω(d ^ 2 / (1 + Real.log d))` lower bound on the expected unit-speed ball-exit
travel time on `PeriodicTorus (Fin 3) M` at `μ = 3`, valid for all `L > 1` and `d ≥ 1`. -/
theorem meanExitBallTime_levy_torus_ge_of_eq_three :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (M : ℝ) {x₀ : Ω → PeriodicTorus (Fin 3) M}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
        Measurable x₀ → (∀ s, Measurable (V s)) →
        iIndepFun V P → IndepFun x₀ (fun ω k ↦ V k ω) P →
        (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 1 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / (1 + Real.log d)) ≤
          meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
            (exitBallStep
              (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d) := by
  obtain ⟨c₀, hc₀, hstep⟩ := meanExitBallStep_levy_torus_ge_of_eq_three
  refine ⟨c₀ * ((3 - 1) / (2 * 3)), by positivity, ?_⟩
  intro Ω _ P _ L hL M x₀ V hx₀ hV hindep hindep₀ hlaw d hd
  have hstep' : ENNReal.ofReal (c₀ * (d ^ 2 / (1 + Real.log d))) ≤
      meanExitBallTime P
        (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d := by
    simpa only [mul_div_assoc'] using hstep hL M x₀ hV hindep hlaw hd
  simpa only [mul_div_assoc'] using
    meanExitBallTime_levy_of_step (by norm_num : (2 : ℝ) < 3) hL hc₀.le
      (div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (Real.log_nonneg hd)))
      hx₀ hV (measurable_periodicTorusMk M) hindep hindep₀ hlaw hstep'

private lemma div_log_le_div_one_add_log {c d : ℝ} (hc : 0 < c) (hd : 2 ≤ d) :
    (c / (1 / Real.log 2 + 1)) * d ^ 2 / Real.log d ≤ c * d ^ 2 / (1 + Real.log d) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log zero_lt_two hd
  have hlogd_pos : 0 < Real.log d := lt_of_lt_of_le hlog2 hlogd
  have hden : 1 + Real.log d ≤ (1 / Real.log 2 + 1) * Real.log d := by
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log d := by
      rw [one_div_mul_eq_div, le_div_iff₀ hlog2]; linarith
    linarith
  have hK : 0 < 1 / Real.log 2 + 1 := by positivity
  refine (div_le_div_iff₀ hlogd_pos (by positivity)).mpr ?_
  calc c / (1 / Real.log 2 + 1) * d ^ 2 * (1 + Real.log d)
      ≤ c / (1 / Real.log 2 + 1) * d ^ 2 * ((1 / Real.log 2 + 1) * Real.log d) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = c * d ^ 2 * Real.log d := by field_simp [hK.ne']

/-- Uniform `Ω(d ^ 2 / Real.log d)` corollary for expected ball-exit step in `ℝ³` at `μ = 3`
when `d ≥ 2`. -/
theorem meanExitBallStep_levy_ge_of_eq_three_of_two_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (x₀ : Ω → EuclideanSpace ℝ (Fin 3))
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}, (∀ s, Measurable (V s)) →
        iIndepFun V P → (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 2 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / Real.log d) ≤
          meanExitBallTime P (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d := by
  obtain ⟨c, hc, hstep⟩ := meanExitBallStep_levy_ge_of_eq_three
  have hlog2 := Real.log_pos one_lt_two
  exact ⟨c / (1 / Real.log 2 + 1), by positivity,
    fun {_} _ {_} _ {_} hL x₀ {_} hV hindep hlaw {_} hd ↦
      (ENNReal.ofReal_le_ofReal (div_log_le_div_one_add_log hc hd)).trans
        (hstep hL x₀ hV hindep hlaw (by linarith))⟩

/-- Uniform `Ω(d ^ 2 / Real.log d)` corollary for expected ball-exit step on
`PeriodicTorus (Fin 3) M` at `μ = 3` when `d ≥ 2`. -/
theorem meanExitBallStep_levy_torus_ge_of_eq_three_of_two_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (M : ℝ) (x₀ : Ω → PeriodicTorus (Fin 3) M)
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}, (∀ s, Measurable (V s)) →
        iIndepFun V P → (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 2 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / Real.log d) ≤
          meanExitBallTime P
            (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d := by
  obtain ⟨c, hc, hstep⟩ := meanExitBallStep_levy_torus_ge_of_eq_three
  have hlog2 := Real.log_pos one_lt_two
  exact ⟨c / (1 / Real.log 2 + 1), by positivity,
    fun {_} _ {_} _ {_} hL M x₀ {_} hV hindep hlaw {_} hd ↦
      (ENNReal.ofReal_le_ofReal (div_log_le_div_one_add_log hc hd)).trans
        (hstep hL M x₀ hV hindep hlaw (by linarith))⟩

/-- Uniform `Ω(d ^ 2 / Real.log d)` corollary for expected unit-speed ball-exit travel time
in `ℝ³` at `μ = 3` when `d ≥ 2`. -/
theorem meanExitBallTime_levy_ge_of_eq_three_of_two_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ {x₀ : Ω → EuclideanSpace ℝ (Fin 3)}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
        Measurable x₀ → (∀ s, Measurable (V s)) →
        iIndepFun V P → IndepFun x₀ (fun ω k ↦ V k ω) P →
        (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 2 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / Real.log d) ≤
          meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
            (exitBallStep (fun k ω ↦ x₀ ω + additivePath 0 (fun s ↦ V s ω) k) d) := by
  obtain ⟨c, hc, htime⟩ := meanExitBallTime_levy_ge_of_eq_three
  have hlog2 := Real.log_pos one_lt_two
  exact ⟨c / (1 / Real.log 2 + 1), by positivity,
    fun {_} _ {_} _ {_} hL {_} {_} hx₀ hV hindep hindep₀ hlaw {_} hd ↦
      (ENNReal.ofReal_le_ofReal (div_log_le_div_one_add_log hc hd)).trans
        (htime hL hx₀ hV hindep hindep₀ hlaw (by linarith))⟩

/-- Uniform `Ω(d ^ 2 / Real.log d)` corollary for expected unit-speed ball-exit travel time on
`PeriodicTorus (Fin 3) M` at `μ = 3` when `d ≥ 2`. -/
theorem meanExitBallTime_levy_torus_ge_of_eq_three_of_two_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {L : ℝ}, 1 < L → ∀ (M : ℝ) {x₀ : Ω → PeriodicTorus (Fin 3) M}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)},
        Measurable x₀ → (∀ s, Measurable (V s)) →
        iIndepFun V P → IndepFun x₀ (fun ω k ↦ V k ω) P →
        (∀ s, HasLaw (V s)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal L)) P) →
        ∀ {d : ℝ}, 2 ≤ d →
        ENNReal.ofReal (c * d ^ 2 / Real.log d) ≤
          meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
            (exitBallStep
              (fun k ω ↦ x₀ ω + periodicTorusMk M (additivePath 0 (fun s ↦ V s ω) k)) d) := by
  obtain ⟨c, hc, htime⟩ := meanExitBallTime_levy_torus_ge_of_eq_three
  have hlog2 := Real.log_pos one_lt_two
  exact ⟨c / (1 / Real.log 2 + 1), by positivity,
    fun {_} _ {_} _ {_} hL M {_} {_} hx₀ hV hindep hindep₀ hlaw {_} hd ↦
      (ENNReal.ofReal_le_ofReal (div_log_le_div_one_add_log hc hd)).trans
        (htime hL M hx₀ hV hindep hindep₀ hlaw (by linarith))⟩

end DiffusiveBounds

/-! ### 5. Non-Vacuity Witness -/

section Witnesses

private lemma map_eval_infinitePi_levy {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)] (s : ℕ) :
    (Measure.infinitePi μ).map (fun ω ↦ ω s) = μ s := by
  refine Measure.ext fun t ht ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply s) ht,
    show (fun ω : ℕ → X ↦ ω s) ⁻¹' t = Set.pi (({s} : Finset ℕ) : Set ℕ) (fun _ ↦ t) by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_singleton,
        forall_eq],
    Measure.infinitePi_pi (μ := μ) (s := ({s} : Finset ℕ)) (fun _ _ ↦ ht),
    Finset.prod_singleton]

private lemma infinitePi_levy_witness_setup {μ L : ℝ} (hμ : 1 < μ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)),
      (∀ s, Measurable (V s)) ∧ iIndepFun V P ∧
      (∀ s, HasLaw (V s)
        (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)) P) := by
  let ν := levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) μ (ENNReal.ofReal L)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_levyStepVectorMeasure hμ (ENNReal.ofReal L)
  exact ⟨ℕ → EuclideanSpace ℝ (Fin 3), inferInstance, Measure.infinitePi (fun _ : ℕ ↦ ν),
    inferInstance, fun s ω ↦ ω s, fun s ↦ measurable_pi_apply s,
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν),
    fun s ↦ ⟨(measurable_pi_apply s).aemeasurable,
      map_eval_infinitePi_levy (fun _ : ℕ ↦ ν) s⟩⟩

/-- Concrete non-vacuity witness for diffusive 3D Lévy-walk ball-exit lower bounds: on the
canonical infinite product space for `levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) (5 / 2)
(ENNReal.ofReal 4)` and `μ = 3`, the hypotheses of both `2 < μ < 3` and `μ = 3` torus
travel-time bounds are jointly inhabited. -/
theorem exists_levyExitBounds_witness :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      0 < c ∧ (∀ s, Measurable (V s)) ∧ iIndepFun V P ∧
      (∀ s, HasLaw (V s)
        (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) (5 / 2) (ENNReal.ofReal 4)) P) ∧
      ENNReal.ofReal (c * (2 : ℝ) ^ ((5 / 2 : ℝ) - 1)) ≤
        meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
          (exitBallStep
            (fun k ω ↦ (0 : PeriodicTorus (Fin 3) 4) +
              periodicTorusMk 4 (additivePath 0 (fun s ↦ V s ω) k)) 2)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      0 < c ∧ (∀ s, Measurable (V s)) ∧ iIndepFun V P ∧
      (∀ s, HasLaw (V s)
        (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 3 (ENNReal.ofReal 4)) P) ∧
      ENNReal.ofReal (c * (2 : ℝ) ^ 2 / Real.log 2) ≤
        meanDetectionTime P (fun s ω ↦ ENNReal.ofReal ‖V s ω‖)
          (exitBallStep
            (fun k ω ↦ (0 : PeriodicTorus (Fin 3) 4) +
              periodicTorusMk 4 (additivePath 0 (fun s ↦ V s ω) k)) 2)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hbound⟩ :=
      meanExitBallTime_levy_torus_ge_of_two_lt_lt_three (by norm_num : (2 : ℝ) < 5 / 2)
        (by norm_num : (5 / 2 : ℝ) < 3)
    obtain ⟨Ω, _, P, _, V, hV, hind, hlaw⟩ := infinitePi_levy_witness_setup (μ := 5 / 2) (L := 4)
      (by norm_num)
    exact ⟨Ω, inferInstance, P, inferInstance, V, c, hc, hV, hind, hlaw,
      hbound (by norm_num : (1 : ℝ) < 4) 4 measurable_const hV hind (indepFun_const_left _ _) hlaw
        (by norm_num : (1 : ℝ) ≤ 2)⟩
  · obtain ⟨c, hc, hbound⟩ := meanExitBallTime_levy_torus_ge_of_eq_three_of_two_le
    obtain ⟨Ω, _, P, _, V, hV, hind, hlaw⟩ := infinitePi_levy_witness_setup (μ := 3) (L := 4)
      (by norm_num)
    exact ⟨Ω, inferInstance, P, inferInstance, V, c, hc, hV, hind, hlaw,
      hbound (by norm_num : (1 : ℝ) < 4) 4 measurable_const hV hind (indepFun_const_left _ _) hlaw
        (by norm_num : (2 : ℝ) ≤ 2)⟩

end Witnesses

end ProbabilityTheory

end
