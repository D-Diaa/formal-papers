module

public import PaperLib.Statistics.KernelDiscrepancy.GaussianKernel
public import PaperLib.Probability.EmpiricalProcess.PinnedBridge

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Multivariate Integration-by-Parts Kernel Representation on the Unit Hypercube

This module develops the continuous embedding `ProbabilityTheory.toEuclideanCube` of `Cube01 d`
into `EuclideanSpace ℝ (Fin d)` and the pointwise multivariate integration-by-parts (IBP) kernel
representation `ProbabilityTheory.ibpGaussianEval`:

1. **Hypercube Euclidean embedding** (`ProbabilityTheory.toEuclideanCube`,
   `ProbabilityTheory.gaussianKernel_toEuclideanCube`): closed measurable embedding matching the
   separable Gaussian product kernel on `Cube01 d`.
2. **Pointwise multivariate IBP operator** (`ProbabilityTheory.ibpGaussianEval`,
   `ProbabilityTheory.ibpGaussianEval_cubeCdf_eq`): shows that for any finite Borel measure `ν` on
   `Cube01 d` and any `w : EuclideanSpace ℝ (Fin d)`, `ibpGaussianEval d σ w (cubeCdf ν)` equals
   the Gaussian kernel mean `∫ a, RKHS.gaussianKernel σ (toEuclideanCube d a) w ∂ν`.

## Main declarations

- `ProbabilityTheory.toEuclideanCube`, `ProbabilityTheory.toEuclideanCube_def`,
  `ProbabilityTheory.toEuclideanCube_apply`, `ProbabilityTheory.toEuclideanCube_injective`,
  `ProbabilityTheory.continuous_toEuclideanCube`, `ProbabilityTheory.measurable_toEuclideanCube`,
  `ProbabilityTheory.measurableEmbedding_toEuclideanCube`,
  `ProbabilityTheory.gaussianKernel_toEuclideanCube`
- `ProbabilityTheory.ibpGaussianEval`, `ProbabilityTheory.ibpGaussianEval_def`,
  `ProbabilityTheory.ibpGaussianEval_congr`, `ProbabilityTheory.measurable_cubeCdf`,
  `ProbabilityTheory.ibpGaussianEval_cubeCdf_eq`, `ProbabilityTheory.ibpGaussianEval_sub`,
  `ProbabilityTheory.abs_cubeCdf_sub_le_one`
-/

public section

noncomputable section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Hypercube Euclidean Embedding -/

section EuclideanCubeBridge

/-- Canonical continuous embedding of the unit hypercube `Cube01 d` into
`EuclideanSpace ℝ (Fin d)`. -/
def toEuclideanCube (d : ℕ) (u : Cube01 d) : EuclideanSpace ℝ (Fin d) :=
  toEuclidean d (fun r ↦ (u r : ℝ))

theorem toEuclideanCube_def (d : ℕ) (u : Cube01 d) :
    toEuclideanCube d u = toEuclidean d (fun r ↦ (u r : ℝ)) := by
  rfl

@[simp, grind =]
theorem toEuclideanCube_apply (d : ℕ) (u : Cube01 d) (r : Fin d) :
    toEuclideanCube d u r = (u r : ℝ) := by
  rw [toEuclideanCube, ProbabilityTheory.toEuclidean_apply]

theorem toEuclideanCube_injective (d : ℕ) : Function.Injective (toEuclideanCube d) := by
  intro u v huv
  ext r
  have hr : toEuclideanCube d u r = toEuclideanCube d v r := by rw [huv]
  simpa only [toEuclideanCube_apply] using hr

@[continuity, fun_prop]
theorem continuous_toEuclideanCube (d : ℕ) : Continuous (toEuclideanCube d) := by
  refine (continuous_toEuclidean d).comp ?_
  exact continuous_pi fun r ↦ continuous_subtype_val.comp (continuous_apply r)

@[fun_prop]
theorem measurable_toEuclideanCube (d : ℕ) : Measurable (toEuclideanCube d) :=
  (continuous_toEuclideanCube d).measurable

theorem measurableEmbedding_toEuclideanCube (d : ℕ) :
    MeasurableEmbedding (toEuclideanCube d) :=
  (continuous_toEuclideanCube d).isClosedEmbedding (toEuclideanCube_injective d)
    |>.measurableEmbedding

theorem gaussianKernel_toEuclideanCube (σ : ℝ) {d : ℕ} (a : Cube01 d)
    (w : EuclideanSpace ℝ (Fin d)) :
    RKHS.gaussianKernel σ (toEuclideanCube d a) w =
      ∏ r : Fin d, Real.exp (-((a r : ℝ) - w r) ^ 2 / σ ^ 2) := by
  rw [RKHS.gaussianKernel_def, EuclideanSpace.norm_sq_eq]
  have hsum : -(1 / σ ^ 2) * ∑ r : Fin d, ‖(toEuclideanCube d a - w) r‖ ^ 2 =
      ∑ r : Fin d, -((a r : ℝ) - w r) ^ 2 / σ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, toEuclideanCube_apply]
    ring
  rw [hsum, Real.exp_sum]

end EuclideanCubeBridge

/-! ### 2. Pointwise Multivariate Integration-by-Parts Embedding -/

section IbpGaussianEvalSection

/-- Pointwise multivariate integration-by-parts Gaussian embedding evaluated at `w` on `D`. -/
def ibpGaussianEval (d : ℕ) (σ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (D : Cube01 d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
    ∫ u : Cube01 d,
      (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
        Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) *
      D (fun r ↦ if r ∈ S then u r else 1)

theorem ibpGaussianEval_def (d : ℕ) (σ : ℝ) (w : EuclideanSpace ℝ (Fin d)) (D : Cube01 d → ℝ) :
    ibpGaussianEval d σ w D =
      ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
        (∏ r ∈ Sᶜ, Real.exp (-(1 - w r) ^ 2 / σ ^ 2)) *
        ∫ u : Cube01 d,
          (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
            Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) *
          D (fun r ↦ if r ∈ S then u r else 1) := by
  rfl

theorem ibpGaussianEval_congr {d : ℕ} (σ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    {D₁ D₂ : Cube01 d → ℝ} (h : ∀ u, D₁ u = D₂ u) :
    ibpGaussianEval d σ w D₁ = ibpGaussianEval d σ w D₂ := by
  have hfun : D₁ = D₂ := funext h
  rw [hfun]

private lemma measurable_cubeQuadrantIndicator_uncurry (d : ℕ) :
    Measurable (fun p : Cube01 d × Cube01 d ↦ cubeQuadrantIndicator p.1 p.2) := by
  let Q : Set (Cube01 d × Cube01 d) := {p | p.2 ∈ cubeQuadrant p.1}
  have hclosed : IsClosed Q := by
    have hset : Q = ⋂ r : Fin d, {p : Cube01 d × Cube01 d | (p.2 r : ℝ) ≤ (p.1 r : ℝ)} := by
      ext p
      simp [Q, mem_cubeQuadrant, Subtype.coe_le_coe]
    rw [hset]
    refine isClosed_iInter fun r ↦ isClosed_le ?_ ?_
    · exact continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd)
    · exact continuous_subtype_val.comp ((continuous_apply r).comp continuous_fst)
  have heq : (fun p : Cube01 d × Cube01 d ↦ cubeQuadrantIndicator p.1 p.2) =
      Q.indicator (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : p ∈ Q
    · have hp' : p.2 ∈ cubeQuadrant p.1 := by simpa only [Q, Set.mem_ofPred_eq] using hp
      rw [cubeQuadrantIndicator_of_mem hp', Set.indicator_of_mem hp]
    · have hp' : p.2 ∉ cubeQuadrant p.1 := by simpa only [Q, Set.mem_ofPred_eq] using hp
      rw [cubeQuadrantIndicator_of_notMem hp', Set.indicator_of_notMem hp]
  rw [heq]
  exact measurable_const.indicator hclosed.measurableSet

/-- Measurability of `cubeCdf ν` for any finite Borel measure `ν` on `Cube01 d`. -/
theorem measurable_cubeCdf {d : ℕ} (ν : Measure (Cube01 d)) [IsFiniteMeasure ν] :
    Measurable (cubeCdf ν) := by
  have heq : cubeCdf ν = fun x : Cube01 d ↦ ∫ a : Cube01 d, cubeQuadrantIndicator x a ∂ν := by
    ext x
    exact (integral_cubeQuadrantIndicator ν x).symm
  rw [heq]
  exact (measurable_cubeQuadrantIndicator_uncurry d).stronglyMeasurable.integral_prod_right
    |>.measurable

private lemma ibp_1d_ftc {σ : ℝ} (c : ℝ) (a : unitInterval) :
    Real.exp (-((a : ℝ) - c) ^ 2 / σ ^ 2) =
      Real.exp (-(1 - c) ^ 2 / σ ^ 2) -
        ∫ t : unitInterval, (if a ≤ t then (-2 * ((t : ℝ) - c) / σ ^ 2) *
          Real.exp (-((t : ℝ) - c) ^ 2 / σ ^ 2) else 0) := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(t - c) ^ 2 / σ ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ (-2 * (t - c) / σ ^ 2) * Real.exp (-(t - c) ^ 2 / σ ^ 2)
  have hderiv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have h0 : HasDerivAt (fun x : ℝ ↦ x - c) 1 t := (hasDerivAt_id t).sub_const c
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x - c) ^ 2 / σ ^ 2) (-2 * (t - c) / σ ^ 2) t := by
      have hsq := (h0.pow 2).neg.div_const (σ ^ 2)
      refine hsq.congr_deriv ?_
      ring
    simpa [φ, φ', mul_comm] using h1.exp
  have hcont_φ' : Continuous φ' := by
    change Continuous fun t ↦ (-2 * (t - c) / σ ^ 2) * Real.exp (-(t - c) ^ 2 / σ ^ 2)
    fun_prop
  have hint_a1 : IntervalIntegrable φ' volume (a : ℝ) 1 := hcont_φ'.intervalIntegrable _ _
  have hftc : ∫ t in (a : ℝ)..1, φ' t = φ 1 - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_a1
  have hI_eq : ∫ t : unitInterval, (if a ≤ t then φ' (t : ℝ) else 0) =
      ∫ t in (0 : ℝ)..1, (Set.Ici (a : ℝ)).indicator φ' t := by
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change (if a ≤ t then φ' (t : ℝ) else 0) = (Set.Ici (a : ℝ)).indicator φ' (t : ℝ)
    by_cases ht : a ≤ t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        Set.indicator_of_mem (Set.mem_Ici.mpr (Subtype.coe_le_coe.mpr ht))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        Set.indicator_of_notMem (fun h ↦ ht (Subtype.coe_le_coe.mp (Set.mem_Ici.mp h)))]
  have hsplit : ∫ t in (0 : ℝ)..1, (Set.Ici (a : ℝ)).indicator φ' t =
      (∫ t in (0 : ℝ)..(a : ℝ), (Set.Ici (a : ℝ)).indicator φ' t) +
        ∫ t in (a : ℝ)..1, (Set.Ici (a : ℝ)).indicator φ' t := by
    have h_int : IntegrableOn ((Set.Ici (a : ℝ)).indicator φ') (Set.Icc (0 : ℝ) 1) :=
      hcont_φ'.continuousOn.integrableOn_Icc.indicator measurableSet_Ici
    have hi0a : IntervalIntegrable ((Set.Ici (a : ℝ)).indicator φ') volume 0 (a : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le a.2.1).mpr
        (h_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl a.2.2)))
    have hia1 : IntervalIntegrable ((Set.Ici (a : ℝ)).indicator φ') volume (a : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le a.2.2).mpr
        (h_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc a.2.1 le_rfl)))
    exact (intervalIntegral.integral_add_adjacent_intervals hi0a hia1).symm
  have hzero_left : ∫ t in (0 : ℝ)..(a : ℝ), (Set.Ici (a : ℝ)).indicator φ' t = 0 := by
    rw [intervalIntegral.integral_of_le a.2.1,
      setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc).symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot : t ∉ Set.Ici (a : ℝ) := not_le.mpr (Set.mem_Ioo.mp ht).2
    rw [Set.indicator_of_notMem hnot]
  have hright_eq :
      ∫ t in (a : ℝ)..1, (Set.Ici (a : ℝ)).indicator φ' t = ∫ t in (a : ℝ)..1, φ' t := by
    rw [intervalIntegral.integral_of_le a.2.2, intervalIntegral.integral_of_le a.2.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact Set.indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioc.mp ht).1.le) φ'
  rw [hI_eq, hsplit, hzero_left, zero_add, hright_eq, hftc]
  simp only [φ]
  ring

private lemma cubeQuadrantIndicator_update_ite {d : ℕ} (S : Finset (Fin d)) (u a : Cube01 d) :
    cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a =
      ∏ r ∈ S, (if a r ≤ u r then (1 : ℝ) else 0) := by
  have hmem : a ∈ cubeQuadrant (fun r ↦ if r ∈ S then u r else 1) ↔ ∀ r ∈ S, a r ≤ u r := by
    rw [mem_cubeQuadrant]
    constructor
    · intro h r hr
      simpa [hr] using h r
    · intro h r
      by_cases hr : r ∈ S
      · simpa [hr] using h r hr
      · simpa [hr] using Subtype.coe_le_coe.mp (a r).2.2
  by_cases ha : ∀ r ∈ S, a r ≤ u r
  · rw [cubeQuadrantIndicator_of_mem (hmem.mpr ha)]
    exact (Finset.prod_eq_one fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd (ha r hr) h).symm
  · rw [cubeQuadrantIndicator_of_notMem (mt hmem.mp ha)]
    push Not at ha
    obtain ⟨r₀, hr₀, hlt⟩ := ha
    exact (Finset.prod_eq_zero hr₀
      (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt))).symm

private lemma integral_cube01_prod_finset {d : ℕ} (S : Finset (Fin d))
    (g : Fin d → unitInterval → ℝ) :
    ∫ u : Cube01 d, (∏ r ∈ S, g r (u r)) = ∏ r ∈ S, ∫ t : unitInterval, g r t := by
  let h : Fin d → unitInterval → ℝ := fun r t ↦ if r ∈ S then g r t else 1
  have h1 : (fun u : Cube01 d ↦ ∏ r ∈ S, g r (u r)) = fun u ↦ ∏ r : Fin d, h r (u r) := by
    ext u
    simp only [h, Finset.prod_ite_mem, Finset.univ_inter]
  change ∫ u : Cube01 d, (∏ r ∈ S, g r (u r))
      ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval)) = _
  rw [h1, integral_fintype_prod_eq_prod (E := fun _ : Fin d ↦ unitInterval) (fun r t ↦ h r t)]
  have hsplit : ∀ r : Fin d,
      (∫ t : unitInterval, h r t) = if r ∈ S then ∫ t : unitInterval, g r t else 1 := by
    intro r
    by_cases hr : r ∈ S
    · simp [h, hr]
    · simp [h, hr, integral_const, probReal_univ]
  simp_rw [hsplit, Finset.prod_ite_mem, Finset.univ_inter]

/-- **Exactness of `ibpGaussianEval` on `cubeCdf ν`**: for every finite Borel measure `ν` on
`Cube01 d` and every `w ∈ EuclideanSpace ℝ (Fin d)`, `ibpGaussianEval d σ w (cubeCdf ν)` equals
`∫ a, RKHS.gaussianKernel σ (toEuclideanCube d a) w ∂ν`. -/
theorem ibpGaussianEval_cubeCdf_eq (d : ℕ) (σ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    (ν : Measure (Cube01 d)) [IsFiniteMeasure ν] :
    ibpGaussianEval d σ w (cubeCdf ν) =
      ∫ a : Cube01 d, RKHS.gaussianKernel σ (toEuclideanCube d a) w ∂ν := by
  let A : Fin d → ℝ := fun r ↦ Real.exp (-(1 - w r) ^ 2 / σ ^ 2)
  let φ' : Fin d → ℝ → ℝ := fun r t ↦ (-2 * (t - w r) / σ ^ 2) * Real.exp (-(t - w r) ^ 2 / σ ^ 2)
  let B : Cube01 d → Fin d → ℝ :=
    fun a r ↦ ∫ t : unitInterval, if a r ≤ t then φ' r (t : ℝ) else 0
  have hkern (a : Cube01 d) :
      RKHS.gaussianKernel σ (toEuclideanCube d a) w =
        ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) * ∏ r ∈ S, B a r := by
    rw [gaussianKernel_toEuclideanCube]
    have hcoord (r : Fin d) : Real.exp (-((a r : ℝ) - w r) ^ 2 / σ ^ 2) = -B a r + A r := by
      linarith [ibp_1d_ftc (σ := σ) (w r) (a r)]
    simp_rw [hcoord, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_neg, Finset.compl_eq_univ_sdiff]
    ring
  have hprod_B (S : Finset (Fin d)) (a : Cube01 d) :
      ∏ r ∈ S, B a r =
        ∫ u : Cube01 d, (∏ r ∈ S, φ' r (u r : ℝ)) *
          cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a := by
    have hfactor :
        (fun u : Cube01 d ↦ (∏ r ∈ S, φ' r (u r : ℝ)) *
          cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a) =
          fun u ↦ ∏ r ∈ S, (if a r ≤ u r then φ' r (u r : ℝ) else 0) := by
      ext u
      rw [cubeQuadrantIndicator_update_ite, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases har : a r ≤ u r <;> simp [har]
    rw [hfactor]
    exact (integral_cube01_prod_finset S fun r t ↦ if a r ≤ t then φ' r (t : ℝ) else 0).symm
  have hcφ (r : Fin d) : Continuous (φ' r) := by
    change Continuous fun t ↦ (-2 * (t - w r) / σ ^ 2) * Real.exp (-(t - w r) ^ 2 / σ ^ 2)
    fun_prop
  have hmeas_prod (S : Finset (Fin d)) :
      Measurable (fun p : Cube01 d × Cube01 d ↦
        (∏ r ∈ S, φ' r (p.2 r : ℝ)) *
          cubeQuadrantIndicator (fun r ↦ if r ∈ S then p.2 r else 1) p.1) := by
    have hm1 : Measurable (fun p : Cube01 d × Cube01 d ↦ ∏ r ∈ S, φ' r (p.2 r : ℝ)) :=
      (by fun_prop : Continuous fun p : Cube01 d × Cube01 d ↦ ∏ r ∈ S, φ' r (p.2 r : ℝ)).measurable
    have hm2 : Measurable (fun p : Cube01 d × Cube01 d ↦
        cubeQuadrantIndicator (fun r ↦ if r ∈ S then p.2 r else 1) p.1) := by
      change Measurable ((fun p : Cube01 d × Cube01 d ↦ cubeQuadrantIndicator p.1 p.2) ∘
        fun p : Cube01 d × Cube01 d ↦ ((fun r ↦ if r ∈ S then p.2 r else 1), p.1))
      refine (measurable_cubeQuadrantIndicator_uncurry d).comp ?_
      refine Continuous.measurable (Continuous.prodMk ?_ continuous_fst)
      refine continuous_pi fun r ↦ ?_
      by_cases hr : r ∈ S
      · simp only [hr, ↓reduceIte]; exact (continuous_apply r).comp continuous_snd
      · simp only [hr, ↓reduceIte]; exact continuous_const
    exact hm1.mul hm2
  have hint_prod (S : Finset (Fin d)) :
      Integrable (fun p : Cube01 d × Cube01 d ↦
        (∏ r ∈ S, φ' r (p.2 r : ℝ)) *
          cubeQuadrantIndicator (fun r ↦ if r ∈ S then p.2 r else 1) p.1)
        (ν.prod (volume : Measure (Cube01 d))) := by
    have hcont_u : Continuous (fun u : Cube01 d ↦ ∏ r ∈ S, φ' r (u r : ℝ)) := by fun_prop
    obtain ⟨M, hM⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (Cube01 d))).exists_bound_of_continuousOn
        hcont_u.continuousOn
    refine Integrable.of_bound (hmeas_prod S).aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |cubeQuadrantIndicator (fun r ↦ if r ∈ S then p.2 r else 1) p.1| ≤ 1 := by
      rw [abs_of_nonneg (cubeQuadrantIndicator_nonneg _ _)]
      exact cubeQuadrantIndicator_le_one _ _
    have h2 : |∏ r ∈ S, φ' r (p.2 r : ℝ)| ≤ max M 0 := by
      have hu := hM p.2 (Set.mem_univ p.2)
      rw [Real.norm_eq_abs] at hu
      exact hu.trans (le_max_left M 0)
    simpa only [mul_one] using mul_le_mul h2 h1 (abs_nonneg _) (le_max_right M 0)
  have hint_outer (S : Finset (Fin d)) :
      Integrable (fun a : Cube01 d ↦ (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) * ∏ r ∈ S, B a r) ν := by
    have heq : (fun a : Cube01 d ↦ (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) * ∏ r ∈ S, B a r) =
        fun a ↦ (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) *
          ∫ u : Cube01 d, (∏ r ∈ S, φ' r (u r : ℝ)) *
            cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a :=
      funext fun a ↦ by rw [hprod_B]
    rw [heq]
    exact (hint_prod S).integral_prod_left.const_mul _
  calc ibpGaussianEval d σ w (cubeCdf ν)
      = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) *
          ∫ u : Cube01 d, (∏ r ∈ S, φ' r (u r : ℝ)) *
            (∫ a : Cube01 d, cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a ∂ν) := by
        simp only [ibpGaussianEval, A, φ']
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [integral_cubeQuadrantIndicator]
    _ = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) *
          ∫ u : Cube01 d, (∫ a : Cube01 d, (∏ r ∈ S, φ' r (u r : ℝ)) *
            cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a ∂ν) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [integral_const_mul]
    _ = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) *
          ∫ a : Cube01 d, (∫ u : Cube01 d, (∏ r ∈ S, φ' r (u r : ℝ)) *
            cubeQuadrantIndicator (fun r ↦ if r ∈ S then u r else 1) a) ∂ν := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        congr 1
        exact (integral_integral_swap (hint_prod S)).symm
    _ = ∑ S : Finset (Fin d),
          ∫ a : Cube01 d, (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) * ∏ r ∈ S, B a r ∂ν := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
        dsimp only
        rw [hprod_B]
    _ = ∫ a : Cube01 d, (∑ S : Finset (Fin d),
          (-1 : ℝ) ^ S.card * (∏ r ∈ Sᶜ, A r) * ∏ r ∈ S, B a r) ∂ν :=
        (integral_finsetSum Finset.univ fun S _ ↦ hint_outer S).symm
    _ = ∫ a : Cube01 d, RKHS.gaussianKernel σ (toEuclideanCube d a) w ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall fun a ↦ (hkern a).symm)

private lemma integrable_cube_slice_mul_aux {d : ℕ} {S : Finset (Fin d)}
    {K : Cube01 d → ℝ} (hK : Continuous K) {D : Cube01 d → ℝ}
    (hD : AEStronglyMeasurable (fun u : Cube01 d ↦ D (fun r ↦ if r ∈ S then u r else 1)) volume)
    {B : ℝ} (hB : ∀ x, |D x| ≤ B) :
    Integrable (fun u : Cube01 d ↦ K u * D (fun r ↦ if r ∈ S then u r else 1)) volume := by
  obtain ⟨M, hM⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Cube01 d))).exists_bound_of_continuousOn
      hK.continuousOn
  refine Integrable.of_bound (hK.aestronglyMeasurable.mul hD) (max M 0 * max B 0)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hu := hM u (Set.mem_univ u)
  rw [Real.norm_eq_abs] at hu
  exact mul_le_mul (hu.trans (le_max_left M 0)) ((hB _).trans (le_max_left B 0))
    (abs_nonneg _) (le_max_right M 0)

/-- Linearity of `ibpGaussianEval` under subtraction of bounded slice-measurable functions. -/
lemma ibpGaussianEval_sub {d : ℕ} (σ : ℝ) (w : EuclideanSpace ℝ (Fin d))
    {D₁ D₂ : Cube01 d → ℝ}
    (h₁ : ∀ S : Finset (Fin d),
      AEStronglyMeasurable (fun u : Cube01 d ↦ D₁ (fun r ↦ if r ∈ S then u r else 1)) volume)
    (h₂ : ∀ S : Finset (Fin d),
      AEStronglyMeasurable (fun u : Cube01 d ↦ D₂ (fun r ↦ if r ∈ S then u r else 1)) volume)
    (hb₁ : ∃ B, ∀ x, |D₁ x| ≤ B) (hb₂ : ∃ B, ∀ x, |D₂ x| ≤ B) :
    ibpGaussianEval d σ w (fun u ↦ D₁ u - D₂ u) =
      ibpGaussianEval d σ w D₁ - ibpGaussianEval d σ w D₂ := by
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₂, hB₂⟩ := hb₂
  simp only [ibpGaussianEval]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc1 (r : Fin d) : Continuous (fun t : ℝ ↦
      (-2 * (t - w r) / σ ^ 2) * Real.exp (-(t - w r) ^ 2 / σ ^ 2)) := by fun_prop
  have hc : Continuous (fun u : Cube01 d ↦
      ∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
        Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) := by fun_prop
  have h1 := integrable_cube_slice_mul_aux hc (h₁ S) hB₁
  have h2 := integrable_cube_slice_mul_aux hc (h₂ S) hB₂
  have heq : (fun u : Cube01 d ↦
      (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
        Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) *
        (D₁ (fun r ↦ if r ∈ S then u r else 1) - D₂ (fun r ↦ if r ∈ S then u r else 1))) =
      fun u ↦
        (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
          Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) *
          D₁ (fun r ↦ if r ∈ S then u r else 1) -
        (∏ r ∈ S, (-2 * ((u r : ℝ) - w r) / σ ^ 2) *
          Real.exp (-((u r : ℝ) - w r) ^ 2 / σ ^ 2)) *
          D₂ (fun r ↦ if r ∈ S then u r else 1) := by
    ext u; ring
  rw [heq, integral_sub h1 h2]
  ring

theorem abs_cubeCdf_sub_le_one {d : ℕ} (ν₁ ν₂ : Measure (Cube01 d))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (u : Cube01 d) :
    |cubeCdf ν₁ u - cubeCdf ν₂ u| ≤ 1 := by
  have h10 := cubeCdf_nonneg ν₁ u
  have h11 := cubeCdf_le_one ν₁ u
  have h20 := cubeCdf_nonneg ν₂ u
  have h21 := cubeCdf_le_one ν₂ u
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end IbpGaussianEvalSection

end ProbabilityTheory
