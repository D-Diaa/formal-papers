module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Martingale.Basic

/-!
# Multidimensional Brownian Motion, Euclidean Bessel Processes, and Radial Martingales

This module develops finite-dimensional families of mutually independent real Brownian motions,
their rotational invariance under Euclidean linear isometries, the marginal distributions and
moments of Euclidean Bessel and squared Bessel processes, compensated squared-Bessel and
cross-product martingales, and the dimension-dependent Euclidean Laplacian of radial power and
logarithmic potentials on $\ell^2(\iota) \setminus \{0\}$.

## Main declarations

* `ProbabilityTheory.IsIndepPreBrownian`, `ProbabilityTheory.IsIndepBrownian`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian`: multidimensional independent and filtered
  pre-Brownian and Brownian predicates on $\iota \to \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$.
* `ProbabilityTheory.directionalBrownianProj`,
  `ProbabilityTheory.IsIndepPreBrownian.isPreBrownianReal_directionalBrownianProj`,
  `ProbabilityTheory.IsIndepBrownian.isBrownianReal_directionalBrownianProj`: unit-vector
  projections into one-dimensional Brownian motions.
* `ProbabilityTheory.orthRotatedProcess`,
  `ProbabilityTheory.IsIndepPreBrownian.orthRotatedProcess`,
  `ProbabilityTheory.IsIndepBrownian.orthRotatedProcess`: invariance under orthogonal linear
  isometries of `EuclideanSpace ℝ ι`.
* `ProbabilityTheory.euclideanDisplacedProcess`, `ProbabilityTheory.squaredBesselProcess`,
  `ProbabilityTheory.besselProcess`,
  `ProbabilityTheory.IsIndepPreBrownian.hasLaw_div_squaredBesselProcess`,
  `ProbabilityTheory.IsIndepPreBrownian.hasLaw_div_squaredBesselProcess_zero`,
  `ProbabilityTheory.IsIndepPreBrownian.hasLaw_besselProcess_zero`,
  `ProbabilityTheory.IsIndepPreBrownian.memLp_squaredBesselProcess`,
  `ProbabilityTheory.IsIndepPreBrownian.integrable_squaredBesselProcess`,
  `ProbabilityTheory.IsIndepPreBrownian.integral_squaredBesselProcess`,
  `ProbabilityTheory.IsIndepPreBrownian.variance_squaredBesselProcess`: Bessel and squared-Bessel
  marginal laws, finite-$L^p$ moments, expectations, and variances.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_mul_of_ne`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_squaredBesselProcess_sub`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.submartingale_squaredBesselProcess`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.submartingale_besselProcess`: cross-variation zero,
  compensated squared-Bessel martingales, and radial submartingales.
* `EuclideanSpace.coordUpdateSlice`,
  `EuclideanSpace.laplacian_eq_sum_deriv_deriv_coordUpdateSlice`,
  `EuclideanSpace.half_laplacian_norm_rpow`,
  `EuclideanSpace.half_sum_deriv_deriv_coordUpdateSlice_norm_rpow`,
  `EuclideanSpace.laplacian_norm_rpow_eq_zero_iff`,
  `EuclideanSpace.harmonicAt_newtonian_potential`,
  `EuclideanSpace.laplacian_newtonian_potential`,
  `EuclideanSpace.laplacian_log_norm`,
  `EuclideanSpace.sum_deriv_deriv_coordUpdateSlice_log_norm`,
  `EuclideanSpace.laplacian_log_norm_eq_zero_iff`: Euclidean coordinate-slice bridge to `Δ` and
  dimension-dependent radial power and logarithmic potentials.
* `ProbabilityTheory.piGluedWienerMeasure`, `ProbabilityTheory.piGluedWienerProcess`,
  `ProbabilityTheory.isIndepPreBrownian_piGluedWienerProcess`,
  `ProbabilityTheory.isIndepBrownian_piGluedWienerProcess`,
  `ProbabilityTheory.isFilteredIndepPreBrownian_piGluedWienerProcess`,
  `ProbabilityTheory.not_isIndepPreBrownian_diag_gluedWienerProcess`,
  `ProbabilityTheory.not_isIndepBrownian_diag_gluedWienerProcess`,
  `ProbabilityTheory.not_isFilteredIndepPreBrownian_diag_gluedWienerProcess`,
  `ProbabilityTheory.exists_nontrivial_indepBrownian_and_neg_witness`: active `[Nontrivial]`
  positive and negative witnesses.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Multidimensional independent and filtered pre-Brownian motions -/

section MultidimensionalBrownianDefs

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsIndepPreBrownian W P` states that `P` is a probability measure on `Ω`, each coordinate `W i`
is a pre-Brownian motion under `P`, and the coordinate processes are mutually independent. -/
def IsIndepPreBrownian (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, IsPreBrownianReal (W i) P) ∧ iIndepFun (fun i ω t ↦ W i t ω) P

/-- Unfolding equivalence for `IsIndepPreBrownian W P`. -/
@[simp low, grind =]
theorem isIndepPreBrownian_iff {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsIndepPreBrownian W P ↔
      IsProbabilityMeasure P ∧ (∀ i, IsPreBrownianReal (W i) P) ∧
        iIndepFun (fun i ω t ↦ W i t ω) P := Iff.rfl

/-- `IsIndepBrownian W P` states that `W` is an `ι`-indexed independent pre-Brownian motion under
`P` with `P`-almost surely continuous coordinate sample paths. -/
def IsIndepBrownian (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  IsIndepPreBrownian W P ∧ ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω)

/-- Unfolding equivalence for `IsIndepBrownian W P`. -/
@[simp low, grind =]
theorem isIndepBrownian_iff {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsIndepBrownian W P ↔ IsIndepPreBrownian W P ∧ ∀ i, ∀ᵐ ω ∂P, Continuous (W i · ω) := Iff.rfl

/-- `IsFilteredIndepPreBrownian ℱ W P` states that `P` is a probability measure, each coordinate
`W i` is a pre-Brownian motion adapted to `ℱ`, and for `s ≤ t` the increment vector
`ω ↦ (i ↦ W i t ω - W i s ω)` has independent coordinates and is independent of `ℱ s`. -/
def IsFilteredIndepPreBrownian (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, IsPreBrownianReal (W i) P) ∧ (∀ i, Adapted ℱ (W i)) ∧
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun i ω ↦ W i t ω - W i s ω) P ∧
        Indep (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance) (ℱ s) P

/-- Unfolding equivalence for `IsFilteredIndepPreBrownian ℱ W P`. -/
@[simp low, grind =]
theorem isFilteredIndepPreBrownian_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} :
    IsFilteredIndepPreBrownian ℱ W P ↔
      IsProbabilityMeasure P ∧ (∀ i, IsPreBrownianReal (W i) P) ∧ (∀ i, Adapted ℱ (W i)) ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
          iIndepFun (fun i ω ↦ W i t ω - W i s ω) P ∧
            Indep (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance)
              (ℱ s) P := Iff.rfl

end MultidimensionalBrownianDefs

section BasicProjectionsAndJointGaussian

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}

/-- Probability-measure projection from `IsIndepPreBrownian W P`. -/
protected theorem IsIndepPreBrownian.isProbabilityMeasure (hW : IsIndepPreBrownian W P) :
    IsProbabilityMeasure P := hW.1

/-- Each coordinate of `IsIndepPreBrownian W P` is a one-dimensional pre-Brownian motion. -/
theorem IsIndepPreBrownian.coord (hW : IsIndepPreBrownian W P) (i : ι) :
    IsPreBrownianReal (W i) P := hW.2.1 i

/-- Mutual independence of the coordinate processes under `IsIndepPreBrownian W P`. -/
protected theorem IsIndepPreBrownian.iIndepFun (hW : IsIndepPreBrownian W P) :
    iIndepFun (fun i ω t ↦ W i t ω) P := hW.2.2

/-- Fixed-time coordinate evaluations `ω ↦ W i t ω` are mutually independent under `P`. -/
theorem IsIndepPreBrownian.iIndepFun_eval (hW : IsIndepPreBrownian W P) (t : ℝ≥0) :
    iIndepFun (fun i ω ↦ W i t ω) P :=
  hW.iIndepFun.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)

/-- Coordinate increments `W i t - W i s` are mutually independent under `P`. -/
theorem IsIndepPreBrownian.iIndepFun_sub (hW : IsIndepPreBrownian W P) (s t : ℝ≥0) :
    iIndepFun (fun i ω ↦ W i t ω - W i s ω) P :=
  hW.iIndepFun.comp (fun _ f ↦ f t - f s)
    (fun _ ↦ (measurable_pi_apply t).sub (measurable_pi_apply s))

/-- Underlying `IsIndepPreBrownian` projection of an `IsIndepBrownian` family. -/
theorem IsIndepBrownian.toIsIndepPreBrownian (hW : IsIndepBrownian W P) :
    IsIndepPreBrownian W P := hW.1

/-- Almost-sure path continuity of each coordinate of `IsIndepBrownian W P`. -/
theorem IsIndepBrownian.ae_continuous (hW : IsIndepBrownian W P) (i : ι) :
    ∀ᵐ ω ∂P, Continuous (W i · ω) := hW.2 i

/-- Each coordinate of `IsIndepBrownian W P` is a one-dimensional Brownian motion. -/
theorem IsIndepBrownian.coord_isBrownianReal (hW : IsIndepBrownian W P) (i : ι) :
    IsBrownianReal (W i) P := ⟨hW.1.coord i, hW.2 i⟩

/-- Under `IsIndepPreBrownian W P`, the uncurried space-time family `(i, t) ↦ W i t` is a joint
Gaussian process under `P`. -/
theorem IsIndepPreBrownian.isGaussianProcess_uncurry (hW : IsIndepPreBrownian W P) :
    IsGaussianProcess (fun (p : ι × ℝ≥0) ω ↦ W p.1 p.2 ω) P where
  hasGaussianLaw J := by
    have := hW.isProbabilityMeasure
    classical
    let I : Finset ι := J.image Prod.fst
    let T : Finset ℝ≥0 := J.image Prod.snd
    have hcomp : ∀ i : I, HasGaussianLaw (fun ω (t : T) ↦ W i.1 t.1 ω) P :=
      fun i ↦ (hW.coord i.1).isGaussianProcess.hasGaussianLaw T
    have hindI : iIndepFun (fun (i : I) ω (t : T) ↦ W i.1 t.1 ω) P :=
      (hW.iIndepFun.precomp Subtype.val_injective).comp
        (fun _ f (t : T) ↦ f t.1) (fun _ ↦ by fun_prop)
    let L : ((i : I) → T → ℝ) →L[ℝ] (J → ℝ) :=
      { toFun f p := f ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩
          ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    exact (hindI.hasGaussianLaw hcomp).map L

/-- Cross-covariance of distinct coordinates vanishes at all times under `IsIndepPreBrownian`. -/
theorem IsIndepPreBrownian.covariance_eval_of_ne (hW : IsIndepPreBrownian W P)
    {i j : ι} (hij : i ≠ j) (s t : ℝ≥0) : cov[W i s, W j t; P] = 0 := by
  have := hW.isProbabilityMeasure
  exact ((hW.iIndepFun.indepFun hij).comp (measurable_pi_apply s)
    (measurable_pi_apply t)).covariance_eq_zero
    ((hW.coord i).memLp_eval s (by simp)) ((hW.coord j).memLp_eval t (by simp))

/-- Probability-measure projection from `IsFilteredIndepPreBrownian`. -/
protected theorem IsFilteredIndepPreBrownian.isProbabilityMeasure {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) : IsProbabilityMeasure P := hW.1

/-- Each coordinate of an `IsFilteredIndepPreBrownian ℱ W P` family is a one-dimensional
`IsFilteredPreBrownianReal ℱ (W i) P`. -/
theorem IsFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (i : ι) : IsFilteredPreBrownianReal ℱ (W i) P where
  toIsPreBrownianReal := hW.2.1 i
  adapted := hW.2.2.1 i
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.2.2.2 hst).2 ?_
    rw [show W i t - W i s = (Function.eval i) ∘ (fun ω k ↦ W k t ω - W k s ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le

/-- An `ι`-indexed independent pre-Brownian motion on a countable index type `ι` with strongly
measurable evaluations is filtered independent pre-Brownian on its joint natural filtration. -/
theorem IsIndepPreBrownian.isFilteredIndepPreBrownian_natural [Countable ι]
    (hW : IsIndepPreBrownian W P) (hmeas : ∀ t, StronglyMeasurable (fun ω i ↦ W i t ω)) :
    IsFilteredIndepPreBrownian (Filtration.natural (fun u ω i ↦ W i u ω) hmeas) W P := by
  have := hW.isProbabilityMeasure
  refine ⟨this, hW.coord,
    fun i t ↦ (measurable_pi_apply i).comp (Filtration.stronglyAdapted_natural hmeas t).measurable,
    fun s t hst ↦ ⟨hW.iIndepFun_sub s t, ?_⟩⟩
  rw [Filtration.natural_eq_comap]
  refine (IndepFun_iff_Indep _ _ P).mp ?_
  have hind : IndepFun (fun ω i ↦ W i t ω - W i s ω)
      (fun ω (q : ι × Set.Iic s) ↦ W q.1 q.2.1 ω) P := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · refine hW.isGaussianProcess_uncurry.of_isGaussianProcess (Sum.rec (fun i ↦ ?_) fun q ↦ ?_)
      · classical
        exact ⟨{(i, t), (i, s)},
          { toFun x := x ⟨(i, t), by simp⟩ - x ⟨(i, s), by simp⟩
            map_add' _ _ := by simp; abel
            map_smul' _ _ := by simp; ring }, fun _ ↦ by simp⟩
      · exact ⟨{(q.1, q.2.1)},
          { toFun x := x ⟨(q.1, q.2.1), by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp }, fun _ ↦ by simp⟩
    · exact fun i ↦ (((measurable_pi_apply i).comp (hmeas t).measurable).sub
        ((measurable_pi_apply i).comp (hmeas s).measurable)).aemeasurable
    · exact fun q ↦ ((measurable_pi_apply q.1).comp (hmeas q.2.1).measurable).aemeasurable
    · intro i q
      rw [covariance_fun_sub_left ((hW.coord i).memLp_eval t (by simp))
        ((hW.coord i).memLp_eval s (by simp)) ((hW.coord q.1).memLp_eval q.2.1 (by simp))]
      by_cases hij : i = q.1
      · have hqs : q.2.1 ≤ s := q.2.2
        rw [hij, (hW.coord q.1).covariance_eval, (hW.coord q.1).covariance_eval,
          min_eq_right (hqs.trans hst), min_eq_right hqs, sub_self]
      · rw [hW.covariance_eval_of_ne hij, hW.covariance_eval_of_ne hij, sub_self]
  exact hind.comp measurable_id
    (Measurable.of_eval fun u ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (j, u))

/-- **Cross-product martingale (zero cross-variation)**: for distinct coordinates `i ≠ j` of a
filtered independent pre-Brownian motion `W`, `t ↦ W i t ω * W j t ω` is an `ℱ`-martingale. -/
theorem IsFilteredIndepPreBrownian.martingale_mul_of_ne {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {i j : ι} (hij : i ≠ j) :
    Martingale (fun t ω ↦ W i t ω * W j t ω) ℱ P := by
  have := hW.isProbabilityMeasure
  have hi := hW.coord_isFilteredPreBrownianReal i
  have hj := hW.coord_isFilteredPreBrownianReal j
  refine ⟨fun t ↦ ((hi.adapted t).mul (hj.adapted t)).stronglyMeasurable, fun s t hst ↦ ?_⟩
  let Di : Ω → ℝ := W i t - W i s
  let Dj : Ω → ℝ := W j t - W j s
  have hWi2 : MemLp (W i s) 2 P := hi.memLp_eval s (by simp)
  have hWj2 : MemLp (W j s) 2 P := hj.memLp_eval s (by simp)
  have hDi2 : MemLp Di 2 P := (hi.hasLaw_sub_of_le hst).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hDj2 : MemLp Dj 2 P := (hj.hasLaw_sub_of_le hst).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hInt_ss : Integrable (W i s * W j s) P := hWi2.integrable_mul hWj2
  have hInt_sd : Integrable (W i s * Dj) P := hWi2.integrable_mul hDj2
  have hInt_ds : Integrable (W j s * Di) P := hWj2.integrable_mul hDi2
  have hInt_dd : Integrable (Di * Dj) P := hDi2.integrable_mul hDj2
  let g : (ι → ℝ) → ℝ := fun v ↦ v i * v j
  have hm_prod : Measurable[MeasurableSpace.comap (fun ω k ↦ W k t ω - W k s ω) inferInstance]
      (Di * Dj) :=
    ((measurable_pi_apply i).mul (measurable_pi_apply j) : Measurable g).comp
      (comap_measurable (fun ω k ↦ W k t ω - W k s ω))
  have hm_vec : Measurable (fun ω k ↦ W k t ω - W k s ω) :=
    Measurable.of_eval fun k ↦
      ((hW.2.2.1 k t).mono (ℱ.le t) le_rfl).sub ((hW.2.2.1 k s).mono (ℱ.le s) le_rfl)
  have hcond_dd : P[Di * Dj | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, (Di * Dj) ω ∂P :=
    condExp_indep_eq hm_vec.comap_le (ℱ.le s) hm_prod.stronglyMeasurable (hW.2.2.2 hst).2
  have hint_dd : ∫ ω, Di ω * Dj ω ∂P = 0 := by
    have hind_ij : IndepFun Di Dj P := (hW.2.2.2 hst).1.indepFun hij
    rw [hind_ij.integral_fun_mul_eq_mul_integral
      (hDi2.integrable (by norm_num)).aestronglyMeasurable
      (hDj2.integrable (by norm_num)).aestronglyMeasurable]
    have hmi : ∫ ω, Di ω ∂P = 0 := by
      simp only [Di, Pi.sub_apply]
      rw [integral_sub (hi.integrable_eval t) (hi.integrable_eval s),
        hi.integral_eval, hi.integral_eval, sub_self]
    rw [hmi, zero_mul]
  have hdecomp : (fun ω ↦ W i t ω * W j t ω) =
      (W i s * W j s + W i s * Dj) + (W j s * Di + Di * Dj) := by
    ext ω; simp only [Di, Dj, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  dsimp only; rw [hdecomp]
  have hself := condExp_of_stronglyMeasurable (ℱ.le s)
    ((hi.adapted s).mul (hj.adapted s)).stronglyMeasurable hInt_ss
  filter_upwards [condExp_add (m := ℱ s) (hInt_ss.add hInt_sd) (hInt_ds.add hInt_dd),
    condExp_add (m := ℱ s) hInt_ss hInt_sd, condExp_add (m := ℱ s) hInt_ds hInt_dd,
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hi.adapted s).stronglyMeasurable hInt_sd
      (hDj2.integrable (by norm_num)),
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hj.adapted s).stronglyMeasurable hInt_ds
      (hDi2.integrable (by norm_num)),
    hj.condExp_sub hst, hi.condExp_sub hst, hcond_dd] with ω h1 h2 h3 hp1 hp2 hz_j hz_i hdd
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 h3 hp1 hp2 hdd ⊢
  rw [h1, h2, h3, hself, hp1, hp2, hz_j, hz_i, hdd, hint_dd]
  simp only [Pi.mul_apply]; ring

end BasicProjectionsAndJointGaussian

/-! ### Directional projections and orthogonal rotational invariance -/

section ProjectionsAndRotations

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- Scalar projection process $W^u_t(\omega) = \sum_{i \in \iota} u_i W_{i, t}(\omega)$ along
`u : EuclideanSpace ℝ ι`. -/
noncomputable def directionalBrownianProj (u : EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := ∑ i : ι, u i * W i t ω

/-- Definitional unfolding of `directionalBrownianProj`. -/
theorem directionalBrownianProj_def (u : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) :
    directionalBrownianProj u W = fun t ω ↦ ∑ i : ι, u i * W i t ω := rfl

/-- Pointwise evaluation `directionalBrownianProj u W t ω = ∑ i : ι, u i * W i t ω`. -/
@[simp, grind =]
theorem directionalBrownianProj_apply (u : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : directionalBrownianProj u W t ω = ∑ i : ι, u i * W i t ω := rfl

/-- Projection along the zero vector vanishes identically. -/
theorem directionalBrownianProj_zero (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    directionalBrownianProj (0 : EuclideanSpace ℝ ι) W t ω = 0 := by
  simp [directionalBrownianProj_apply]

/-- `directionalBrownianProj u W` is a Gaussian process under `P` whenever `IsIndepPreBrownian`. -/
theorem IsIndepPreBrownian.isGaussianProcess_directionalBrownianProj
    (hW : IsIndepPreBrownian W P) (u : EuclideanSpace ℝ ι) :
    IsGaussianProcess (directionalBrownianProj u W) P := by
  classical
  refine hW.isGaussianProcess_uncurry.of_isGaussianProcess fun t ↦ ⟨Finset.univ.product {t},
    { toFun x := ∑ i : ι, u i * x ⟨(i, t), by simp⟩
      map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring },
    fun _ ↦ by simp [directionalBrownianProj_apply]⟩

/-- Covariance of two directional projections equals `⟪u, v⟫ * min s t`. -/
theorem IsIndepPreBrownian.covariance_directionalBrownianProj
    (hW : IsIndepPreBrownian W P) (u v : EuclideanSpace ℝ ι) (s t : ℝ≥0) :
    cov[directionalBrownianProj u W s, directionalBrownianProj v W t; P] =
      ⟪u, v⟫ * min (s : ℝ) (t : ℝ) := by
  have := hW.isProbabilityMeasure
  have heq_u : directionalBrownianProj u W s = ∑ i ∈ Finset.univ, fun ω ↦ u i * W i s ω := by
    ext ω; simp [directionalBrownianProj_apply]
  have heq_v : directionalBrownianProj v W t = ∑ j ∈ Finset.univ, fun ω ↦ v j * W j t ω := by
    ext ω; simp [directionalBrownianProj_apply]
  rw [heq_u, heq_v, covariance_sum_sum
    (fun i ↦ ((hW.coord i).memLp_eval s (by simp)).const_mul (u i))
    (fun j ↦ ((hW.coord j).memLp_eval t (by simp)).const_mul (v j))]
  calc
    (∑ i : ι, ∑ j : ι, cov[fun ω ↦ u i * W i s ω, fun ω ↦ v j * W j t ω; P])
        = ∑ i : ι, u i * v i * min (s : ℝ) (t : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single i]
            · rw [covariance_const_mul_left, covariance_const_mul_right,
                (hW.coord i).covariance_eval, NNReal.coe_min]; ring
            · intro j _ hji
              rw [covariance_const_mul_left, covariance_const_mul_right,
                hW.covariance_eval_of_ne hji.symm]; simp
            · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    _ = ⟪u, v⟫ * min (s : ℝ) (t : ℝ) := by
          rw [← Finset.sum_mul, PiLp.inner_apply]
          exact congrArg (· * min (s : ℝ) (t : ℝ))
            (Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm])

/-- **Unit-vector projection theorem**: for every unit vector `u : EuclideanSpace ℝ ι` (`‖u‖ = 1`),
`directionalBrownianProj u W` is a one-dimensional pre-Brownian motion under `P`. -/
theorem IsIndepPreBrownian.isPreBrownianReal_directionalBrownianProj
    (hW : IsIndepPreBrownian W P) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    IsPreBrownianReal (directionalBrownianProj u W) P := by
  have := hW.isProbabilityMeasure
  refine (hW.isGaussianProcess_directionalBrownianProj u).isPreBrownianReal_of_covariance
    (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · simp_rw [directionalBrownianProj_apply]
    rw [integral_finsetSum _ (fun i _ ↦ ((hW.coord i).integrable_eval t).const_mul _)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, (hW.coord i).integral_eval, mul_zero]
  · rw [hW.covariance_directionalBrownianProj u u s t, real_inner_self_eq_norm_sq, hu, one_pow,
      one_mul, min_eq_left (by exact_mod_cast hst)]

/-- For every unit vector `u : EuclideanSpace ℝ ι` (`‖u‖ = 1`), `directionalBrownianProj u W` is a
one-dimensional Brownian motion whenever `IsIndepBrownian W P`. -/
theorem IsIndepBrownian.isBrownianReal_directionalBrownianProj
    (hW : IsIndepBrownian W P) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    IsBrownianReal (directionalBrownianProj u W) P where
  toIsPreBrownianReal := hW.toIsIndepPreBrownian.isPreBrownianReal_directionalBrownianProj hu
  cont := by
    filter_upwards [ae_all_iff.mpr hW.ae_continuous] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hω i)

/-- Coordinate family `(U W)_{i, t}(ω) = (U (W_t(ω)))_i` obtained by applying an orthogonal linear
isometry `U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι` at each time `t`. -/
noncomputable def orthRotatedProcess (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  U (WithLp.toLp 2 (fun k ↦ W k t ω)) i

/-- Definitional unfolding of `orthRotatedProcess`. -/
theorem orthRotatedProcess_def (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) :
    orthRotatedProcess U W = fun i t ω ↦ U (WithLp.toLp 2 (fun k ↦ W k t ω)) i := rfl

/-- Pointwise evaluation of `orthRotatedProcess U W` at coordinate `i`, time `t`, and `ω`. -/
@[simp, grind =]
theorem orthRotatedProcess_apply (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) :
    orthRotatedProcess U W i t ω = U (WithLp.toLp 2 (fun k ↦ W k t ω)) i := rfl

/-- Rotating by the identity linear isometry leaves `W` unchanged. -/
@[simp]
theorem orthRotatedProcess_id (W : ι → ℝ≥0 → Ω → ℝ) :
    orthRotatedProcess LinearIsometry.id W = W := rfl

/-- Rotating by a composition `U.comp V` agrees with applying `V` followed by `U`. -/
@[simp]
theorem orthRotatedProcess_comp (U V : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) :
    orthRotatedProcess (U.comp V) W = orthRotatedProcess U (orthRotatedProcess V W) := rfl

private lemma orthRotatedProcess_eq_directionalBrownianProj [DecidableEq ι]
    (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (i : ι) :
    orthRotatedProcess U W i =
      directionalBrownianProj
        ((U.toLinearIsometryEquiv rfl).symm (EuclideanSpace.single i 1)) W := by
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := U.toLinearIsometryEquiv rfl
  ext t ω
  let ei : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k ↦ W k t ω)
  have h1 : e v i = ⟪ei, e v⟫ := by rw [EuclideanSpace.inner_single_left]; simp
  have h2 : ⟪ei, e v⟫ = ⟪e.symm ei, v⟫ := by
    rw [← e.inner_map_map (e.symm ei) v, e.apply_symm_apply]
  change e v i = directionalBrownianProj (e.symm ei) W t ω
  rw [directionalBrownianProj_apply, h1, h2, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [ei, v, mul_comm]

/-- **Orthogonal rotational invariance of independent pre-Brownian motion**: any linear isometry
`U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι` preserves `IsIndepPreBrownian`. -/
protected theorem IsIndepPreBrownian.orthRotatedProcess (hW : IsIndepPreBrownian W P)
    (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    IsIndepPreBrownian (orthRotatedProcess U W) P := by
  classical
  have := hW.isProbabilityMeasure
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := U.toLinearIsometryEquiv rfl
  have hnorm : ∀ i : ι, ‖e.symm (EuclideanSpace.single i (1 : ℝ))‖ = 1 := fun i ↦ by
    rw [e.symm.norm_map, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i]
  have hcoord : ∀ i : ι, IsPreBrownianReal (orthRotatedProcess U W i) P := fun i ↦ by
    rw [orthRotatedProcess_eq_directionalBrownianProj]
    exact hW.isPreBrownianReal_directionalBrownianProj (hnorm i)
  have hjoint : IsGaussianProcess
      (fun (p : (i : ι) × ℝ≥0) ω ↦ orthRotatedProcess U W p.1 p.2 ω) P :=
    hW.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦ ⟨Finset.univ.product {p.2},
      { toFun x := ∑ k : ι, e.symm (EuclideanSpace.single p.1 1) k * x ⟨(k, p.2), by simp⟩
        map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
        map_smul' _ _ := by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }, fun _ ↦ by
      rw [orthRotatedProcess_eq_directionalBrownianProj]; simp [e, directionalBrownianProj_apply]⟩
  refine ⟨this, hcoord,
    hjoint.iIndepFun_of_covariance_eq_zero (fun i t ↦ (hcoord i).aemeasurable t)
      fun i j hij s t ↦ ?_⟩
  rw [orthRotatedProcess_eq_directionalBrownianProj,
    orthRotatedProcess_eq_directionalBrownianProj, hW.covariance_directionalBrownianProj,
    e.symm.inner_map_map, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).2 hij, zero_mul]

/-- Any orthogonal linear isometry `U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι` preserves
`IsIndepBrownian`. -/
protected theorem IsIndepBrownian.orthRotatedProcess (hW : IsIndepBrownian W P)
    (U : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    IsIndepBrownian (orthRotatedProcess U W) P := by
  classical
  refine ⟨hW.toIsIndepPreBrownian.orthRotatedProcess U, fun i ↦ ?_⟩
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := U.toLinearIsometryEquiv rfl
  have hnorm : ‖e.symm (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
    rw [e.symm.norm_map, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i]
  rw [orthRotatedProcess_eq_directionalBrownianProj]
  exact (hW.isBrownianReal_directionalBrownianProj hnorm).cont

end ProjectionsAndRotations

/-! ### Euclidean Bessel and squared Bessel processes, marginal laws, and martingales -/

section DisplacedProcess

variable {ι Ω : Type*}

/-- Euclidean displaced vector process $t \mapsto x + W_t(\omega) \in \ell^2(\iota)$. -/
noncomputable def euclideanDisplacedProcess (x : EuclideanSpace ℝ ι)
    (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ x i + W i t ω)

/-- Definitional unfolding of `euclideanDisplacedProcess`. -/
theorem euclideanDisplacedProcess_def (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) :
    euclideanDisplacedProcess x W = fun t ω ↦ WithLp.toLp 2 (fun i ↦ x i + W i t ω) := rfl

/-- Coordinate evaluation `euclideanDisplacedProcess x W t ω i = x i + W i t ω`. -/
@[simp, grind =]
theorem euclideanDisplacedProcess_apply (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (i : ι) : euclideanDisplacedProcess x W t ω i = x i + W i t ω := rfl

end DisplacedProcess

section BesselProcessesAndMartingales

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {W : ι → ℝ≥0 → Ω → ℝ}

/-- Euclidean squared Bessel process
$Q^x(W)_t(\omega) = \sum_{i \in \iota} (x_i + W_{i, t}(\omega))^2$. -/
def squaredBesselProcess (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : ι, (x i + W i t ω) ^ 2

/-- Definitional unfolding of `squaredBesselProcess`. -/
theorem squaredBesselProcess_def (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) :
    squaredBesselProcess x W = fun t ω ↦ ∑ i : ι, (x i + W i t ω) ^ 2 := rfl

/-- Pointwise evaluation `squaredBesselProcess x W t ω = ∑ i : ι, (x i + W i t ω) ^ 2`. -/
@[simp, grind =]
theorem squaredBesselProcess_apply (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : squaredBesselProcess x W t ω = ∑ i : ι, (x i + W i t ω) ^ 2 := rfl

/-- Euclidean Bessel process
$R^x(W)_t(\omega) = \sqrt{Q^x(W)_t(\omega)} = \lVert x + W_t(\omega)\rVert_2$. -/
noncomputable def besselProcess (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := Real.sqrt (squaredBesselProcess x W t ω)

/-- Definitional unfolding of `besselProcess`. -/
theorem besselProcess_def (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) :
    besselProcess x W = fun t ω ↦ Real.sqrt (squaredBesselProcess x W t ω) := rfl

/-- Pointwise evaluation `besselProcess x W t ω = Real.sqrt (squaredBesselProcess x W t ω)`. -/
@[simp, grind =]
theorem besselProcess_apply (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    besselProcess x W t ω = Real.sqrt (squaredBesselProcess x W t ω) := rfl

/-- `squaredBesselProcess` is everywhere nonnegative. -/
theorem squaredBesselProcess_nonneg (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ squaredBesselProcess x W t ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `besselProcess` is everywhere nonnegative. -/
theorem besselProcess_nonneg (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : 0 ≤ besselProcess x W t ω := Real.sqrt_nonneg _

/-- `squaredBesselProcess` equals the squared Euclidean norm of `euclideanDisplacedProcess`. -/
theorem norm_sq_euclideanDisplacedProcess (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    ‖euclideanDisplacedProcess x W t ω‖ ^ 2 = squaredBesselProcess x W t ω := by
  rw [EuclideanSpace.norm_sq_eq]; simp [squaredBesselProcess_apply]

/-- `besselProcess` equals the Euclidean norm of `euclideanDisplacedProcess`. -/
theorem norm_euclideanDisplacedProcess (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ‖euclideanDisplacedProcess x W t ω‖ = besselProcess x W t ω := by
  rw [besselProcess_apply, ← norm_sq_euclideanDisplacedProcess, Real.sqrt_sq (norm_nonneg _)]

/-- Squaring `besselProcess` recovers `squaredBesselProcess`. -/
theorem sq_besselProcess (x : EuclideanSpace ℝ ι) (W : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    besselProcess x W t ω ^ 2 = squaredBesselProcess x W t ω :=
  Real.sq_sqrt (squaredBesselProcess_nonneg x W t ω)

/-- For `t > 0`, `Q^x(W)_t / t` has the noncentral chi-squared distribution with `Fintype.card ι`
degrees of freedom and noncentrality `‖x‖₊ ^ 2 / t`. -/
theorem IsIndepPreBrownian.hasLaw_div_squaredBesselProcess (hW : IsIndepPreBrownian W P)
    (x : EuclideanSpace ℝ ι) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (fun ω ↦ squaredBesselProcess x W t ω / (t : ℝ))
      (noncentralChiSquaredMeasure (Fintype.card ι) (‖x‖₊ ^ 2 / t)) P := by
  have := hW.isProbabilityMeasure
  have hrt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  let Z : ι → Ω → ℝ := fun i ω ↦ (x i + W i t ω) / Real.sqrt (t : ℝ)
  have hindZ : iIndepFun Z P :=
    (hW.iIndepFun_eval t).comp (fun i y ↦ (x i + y) / Real.sqrt (t : ℝ)) (fun _ ↦ by fun_prop)
  have hlawZ : ∀ i : ι, HasLaw (Z i) (gaussianReal (x i / Real.sqrt (t : ℝ)) 1) P := fun i ↦ by
    have hadd : HasLaw (fun ω ↦ x i + W i t ω) (gaussianReal (x i) t) P := by
      simpa [zero_add] using gaussianReal_const_add ((hW.coord i).hasLaw_eval t) (x i)
    have hdiv := gaussianReal_div_const hadd (Real.sqrt (t : ℝ))
    have hvar : t / NNReal.mk (Real.sqrt (t : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      ext; simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
      rw [Real.sq_sqrt (NNReal.coe_nonneg t), div_self (by exact_mod_cast ht.ne')]
    rwa [hvar] at hdiv
  have hsum := hindZ.hasLaw_sum_sq_gaussianReal_noncentral hlawZ
  have hnonc : (∑ i : ι, ‖x i / Real.sqrt (t : ℝ)‖₊ ^ 2) = ‖x‖₊ ^ 2 / t := by
    ext; simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      abs_div, abs_of_pos hrt, div_pow, Real.sq_sqrt (NNReal.coe_nonneg t), ← Finset.sum_div,
      sq_abs, EuclideanSpace.norm_sq_eq]
  rw [hnonc] at hsum
  exact hsum.congr (Eventually.of_forall fun ω ↦ by
    simp only [Z, squaredBesselProcess_apply, div_pow, Real.sq_sqrt (NNReal.coe_nonneg t),
      Finset.sum_div])

/-- For `t > 0`, `Q^0(W)_t / t` has the central chi-squared law `chiSquaredMeasure d`. -/
theorem IsIndepPreBrownian.hasLaw_div_squaredBesselProcess_zero (hW : IsIndepPreBrownian W P)
    {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (fun ω ↦ squaredBesselProcess 0 W t ω / (t : ℝ))
      (chiSquaredMeasure (Fintype.card ι)) P := by
  simpa using hW.hasLaw_div_squaredBesselProcess 0 ht

/-- For `t > 0`, `R^0(W)_t` has the scaled chi distribution `chiMeasure (Fintype.card ι) √t`. -/
theorem IsIndepPreBrownian.hasLaw_besselProcess_zero (hW : IsIndepPreBrownian W P)
    {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (besselProcess 0 W t) (chiMeasure (Fintype.card ι) (Real.sqrt (t : ℝ))) P := by
  have := hW.isProbabilityMeasure
  refine ((hW.iIndepFun_eval t).hasLaw_norm_gaussianReal ht.ne'
    fun i ↦ (hW.coord i).hasLaw_eval t).congr (Eventually.of_forall fun ω ↦ ?_)
  rw [← norm_euclideanDisplacedProcess]; congr 1; ext i; simp

/-- `squaredBesselProcess x W t` belongs to `L^p(P)` for every finite `p ≠ ∞` and `t ≥ 0`. -/
theorem IsIndepPreBrownian.memLp_squaredBesselProcess (hW : IsIndepPreBrownian W P)
    (x : EuclideanSpace ℝ ι) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (squaredBesselProcess x W t) p P := by
  have := hW.isProbabilityMeasure
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  have hm : MemLp (fun ω ↦ x i + W i t ω) (p * 2) P :=
    (memLp_const (x i)).add ((hW.coord i).memLp_eval t (by finiteness))
  simpa [ENNReal.mul_div_cancel_right, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    hm.norm_rpow_div 2

/-- `squaredBesselProcess x W t` is integrable at every time `t : ℝ≥0`. -/
theorem IsIndepPreBrownian.integrable_squaredBesselProcess (hW : IsIndepPreBrownian W P)
    (x : EuclideanSpace ℝ ι) (t : ℝ≥0) : Integrable (squaredBesselProcess x W t) P :=
  memLp_one_iff_integrable.mp (hW.memLp_squaredBesselProcess x t (by simp))

private lemma IsIndepPreBrownian.squaredBesselProcess_zero_ae_eq (hW : IsIndepPreBrownian W P)
    (x : EuclideanSpace ℝ ι) : squaredBesselProcess x W 0 =ᵐ[P] fun _ ↦ ‖x‖ ^ 2 := by
  filter_upwards [ae_all_iff.mpr fun i ↦ (hW.coord i).eval_zero_ae_eq_zero] with ω hω
  simp [squaredBesselProcess_apply, hω, EuclideanSpace.norm_sq_eq]

/-- Exact expectation `𝔼[Q^x(W)_t] = ‖x‖^2 + d * t` for all `x` and `t ≥ 0`. -/
theorem IsIndepPreBrownian.integral_squaredBesselProcess (hW : IsIndepPreBrownian W P)
    (x : EuclideanSpace ℝ ι) (t : ℝ≥0) :
    ∫ ω, squaredBesselProcess x W t ω ∂P = ‖x‖ ^ 2 + (Fintype.card ι : ℝ) * (t : ℝ) := by
  have := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · rw [integral_congr_ae (hW.squaredBesselProcess_zero_ae_eq x), integral_const]; simp
  · have hm := integral_of_hasLaw_noncentralChiSquaredMeasure (by positivity)
      (hW.hasLaw_div_squaredBesselProcess x ht)
    have hmul : squaredBesselProcess x W t =
        fun ω ↦ (t : ℝ) * (squaredBesselProcess x W t ω / (t : ℝ)) := by
      ext ω; exact (mul_div_cancel₀ _ (by exact_mod_cast ht.ne')).symm
    rw [hmul, integral_const_mul, hm]
    simp only [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm]
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']; ring

/-- Exact variance `Var(Q^x(W)_t) = 2 * d * t^2 + 4 * t * ‖x‖^2` for all `x` and `t ≥ 0`. -/
theorem IsIndepPreBrownian.variance_squaredBesselProcess (hW : IsIndepPreBrownian W P)
    (x : EuclideanSpace ℝ ι) (t : ℝ≥0) :
    variance (squaredBesselProcess x W t) P =
      2 * (Fintype.card ι : ℝ) * (t : ℝ) ^ 2 + 4 * (t : ℝ) * ‖x‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · rw [variance_congr (hW.squaredBesselProcess_zero_ae_eq x),
      variance_eq_integral aemeasurable_const]; simp
  · have hv := variance_of_hasLaw_noncentralChiSquaredMeasure (by positivity)
      (hW.hasLaw_div_squaredBesselProcess x ht)
    have hmul : squaredBesselProcess x W t =
        ((t : ℝ) • fun ω ↦ squaredBesselProcess x W t ω / (t : ℝ)) := by
      ext ω; simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_div_cancel₀ _ (by exact_mod_cast ht.ne')).symm
    rw [hmul, variance_smul, hv]
    simp only [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm]
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']; ring

private lemma martingale_finsetSum {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℝ≥0 mΩ} (s : Finset κ) {f : κ → ℝ≥0 → Ω → E}
    (hf : ∀ i ∈ s, Martingale (f i) ℱ P) : Martingale (∑ i ∈ s, f i) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using martingale_zero E ℱ P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Compensated squared Bessel martingale**: for any `x : EuclideanSpace ℝ ι`,
`t ↦ Q^x(W)_t - d * t` is an `ℱ`-martingale under `P`. -/
theorem IsFilteredIndepPreBrownian.martingale_squaredBesselProcess_sub {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x : EuclideanSpace ℝ ι) :
    Martingale (fun t ω ↦ squaredBesselProcess x W t ω - (Fintype.card ι : ℝ) * (t : ℝ)) ℱ P := by
  have := hW.isProbabilityMeasure
  have hcoord : ∀ i : ι, Martingale (fun t ω ↦ (x i + W i t ω) ^ 2 - (t : ℝ)) ℱ P := fun i ↦ by
    have hi := hW.coord_isFilteredPreBrownianReal i
    refine (((martingale_const ℱ P (x i ^ 2)).add (hi.martingale.smul (2 * x i))).add
      hi.martingale_sq_sub).congr
      (fun t ↦ (((hi.adapted t).const_add (x i)).pow_const 2 |>.sub
        measurable_const).stronglyMeasurable)
      fun _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hadp : StronglyAdapted ℱ
      (fun t ω ↦ squaredBesselProcess x W t ω - (Fintype.card ι : ℝ) * (t : ℝ)) := fun t ↦ by
    have heq : (fun ω ↦ squaredBesselProcess x W t ω - (Fintype.card ι : ℝ) * (t : ℝ)) =
        ∑ i ∈ Finset.univ, fun ω ↦ (x i + W i t ω) ^ 2 - (t : ℝ) := by
      ext ω; simp [squaredBesselProcess_apply, Finset.sum_sub_distrib]
    dsimp only; rw [heq]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ (hcoord i).stronglyAdapted t
  refine (martingale_finsetSum Finset.univ fun i _ ↦ hcoord i).congr hadp
    fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  simp [squaredBesselProcess_apply, Finset.sum_sub_distrib]

/-- Under `IsFilteredIndepPreBrownian ℱ W P`, `Q^x(W)` is a nonnegative `ℱ`-submartingale. -/
theorem IsFilteredIndepPreBrownian.submartingale_squaredBesselProcess {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x : EuclideanSpace ℝ ι) :
    Submartingale (squaredBesselProcess x W) ℱ P := by
  have := hW.isProbabilityMeasure
  have hm := (hW.martingale_squaredBesselProcess_sub x).submartingale
  have hd : Submartingale (fun (t : ℝ≥0) (_ : Ω) ↦ (Fintype.card ι : ℝ) * (t : ℝ)) ℱ P :=
    ⟨fun _ ↦ stronglyMeasurable_const, fun s _ hst ↦ by
      rw [condExp_const (ℱ.le s)]
      exact Eventually.of_forall fun _ ↦
        mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (Nat.cast_nonneg _),
      fun _ ↦ integrable_const _⟩
  have hadp : StronglyAdapted ℱ (squaredBesselProcess x W) := fun t ↦ by
    have heq : squaredBesselProcess x W t =
        (fun ω ↦ squaredBesselProcess x W t ω - (Fintype.card ι : ℝ) * (t : ℝ)) +
          fun _ ↦ (Fintype.card ι : ℝ) * (t : ℝ) := by ext ω; simp
    rw [heq]; exact (hm.add hd).stronglyAdapted t
  exact (hm.add hd).congr hadp fun _ ↦ Eventually.of_forall fun _ ↦ by simp

/-- Under `IsFilteredIndepPreBrownian ℱ W P`, `euclideanDisplacedProcess x W` is an
`EuclideanSpace ℝ ι`-valued `ℱ`-martingale under `P`. -/
theorem IsFilteredIndepPreBrownian.martingale_euclideanDisplacedProcess {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x : EuclideanSpace ℝ ι) :
    Martingale (euclideanDisplacedProcess x W) ℱ P := by
  classical
  have := hW.isProbabilityMeasure
  have hterm : ∀ i : ι,
      Martingale (fun t ω ↦ (x i + W i t ω) • EuclideanSpace.single i (1 : ℝ)) ℱ P := fun i ↦ by
    have hXi : Martingale (fun t ω ↦ x i + W i t ω) ℱ P :=
      (martingale_const ℱ P (x i)).add (hW.coord_isFilteredPreBrownianReal i).martingale
    let L : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))
    refine ⟨fun t ↦ (hXi.stronglyAdapted t).smul_const _, fun s t hst ↦ ?_⟩
    change P[fun ω ↦ L (x i + W i t ω) | ℱ s] =ᵐ[P] fun ω ↦ L (x i + W i s ω)
    refine (L.comp_condExp_comm (hXi.integrable t)).symm.trans ?_
    filter_upwards [hXi.condExp_ae_eq hst] with ω hω; simp [L, hω]
  have hsum_eq : ∀ t : ℝ≥0,
      (∑ i ∈ Finset.univ, fun t' ω ↦ (x i + W i t' ω) • EuclideanSpace.single i (1 : ℝ)) t =
        euclideanDisplacedProcess x W t := fun t ↦ by
    ext ω j; simp [euclideanDisplacedProcess_apply, Finset.sum_apply, Pi.single_apply]
  have hsum := martingale_finsetSum Finset.univ fun i _ ↦ hterm i
  exact hsum.congr (fun t ↦ hsum_eq t ▸ hsum.stronglyAdapted t)
    fun t ↦ Eventually.of_forall (congrFun (hsum_eq t))

/-- **Euclidean Bessel submartingale**: under `IsFilteredIndepPreBrownian ℱ W P`, `besselProcess`
(`t ↦ ‖x + W_t‖_2`) is an `ℱ`-submartingale under `P`. -/
theorem IsFilteredIndepPreBrownian.submartingale_besselProcess {ℱ : Filtration ℝ≥0 mΩ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x : EuclideanSpace ℝ ι) :
    Submartingale (besselProcess x W) ℱ P := by
  have := hW.isProbabilityMeasure
  have hnorm := (hW.martingale_euclideanDisplacedProcess x).norm
  have heq : (fun t ω ↦ ‖euclideanDisplacedProcess x W t ω‖) = besselProcess x W := by
    ext t ω; exact norm_euclideanDisplacedProcess x W t ω
  rwa [heq] at hnorm

end BesselProcessesAndMartingales

end ProbabilityTheory

/-! ### Dimension-dependent Euclidean Laplacian of radial potentials -/

namespace EuclideanSpace

open InnerProductSpace Laplacian Topology
open scoped ContDiff

section CoordUpdateSlice

variable {ι : Type*}

/-- One-dimensional coordinate slice `r ↦ f (y[i ↦ r])` along `i : ι` in `EuclideanSpace ℝ ι`. -/
noncomputable def coordUpdateSlice (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι)
    (i : ι) (r : ℝ) : ℝ := by
  classical exact f (WithLp.toLp 2 (Function.update y.ofLp i r))

/-- Definitional unfolding of `coordUpdateSlice`. -/
theorem coordUpdateSlice_def (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι)
    (i : ι) (r : ℝ) :
    coordUpdateSlice f y i r =
      f (WithLp.toLp 2 (by classical exact Function.update y.ofLp i r)) := rfl

/-- Evaluating `coordUpdateSlice f y i` at the base coordinate `y i` recovers `f y`. -/
@[simp, grind =]
theorem coordUpdateSlice_self (f : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    coordUpdateSlice f y i (y i) = f y := by
  classical simp [coordUpdateSlice_def]

end CoordUpdateSlice

section RadialLaplacian

variable {ι : Type*} [Fintype ι]

private lemma toLp_update_eq_add_smul [DecidableEq ι]
    (y : EuclideanSpace ℝ ι) (i : ι) (r : ℝ) :
    WithLp.toLp 2 (Function.update y.ofLp i r) =
      y + (r - y i) • EuclideanSpace.basisFun ι ℝ i := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.basisFun_apply, Function.update_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- **Coordinate-partial bridge for the Euclidean Laplacian**: for any `f : EuclideanSpace ℝ ι → ℝ`
that is `C²` at `y`, Mathlib's basis-free Laplacian `Δ f y` coincides with the coordinate-slice sum
`∑ i : ι, ∂_{ii} f(y)`. -/
theorem laplacian_eq_sum_deriv_deriv_coordUpdateSlice
    {f : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f y) :
    Δ f y = ∑ i : ι, deriv (deriv (coordUpdateSlice f y i)) (y i) := by
  classical
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun ι ℝ) hf2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e := EuclideanSpace.basisFun ι ℝ i
  let γ : ℝ → EuclideanSpace ℝ ι := fun r ↦ y + (r - y i) • e
  have hγ_eq : coordUpdateSlice f y i = f ∘ γ := by
    ext r
    simp only [coordUpdateSlice, Function.comp_apply, γ, e]
    congr 1
    exact toLp_update_eq_add_smul y i r
  have hγ_self : γ (y i) = y := by simp [γ]
  have hγ_deriv : ∀ r, HasDerivAt γ e r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - y i) • e) ((1 : ℝ) • e) r :=
      ((hasDerivAt_id r).sub_const (y i)).smul_const e
    simpa only [one_smul] using h1.const_add y
  have hd1 : deriv (coordUpdateSlice f y i) =ᶠ[𝓝 (y i)] fun r ↦ fderiv ℝ f (γ r) e := by
    have hcont : ContinuousAt γ (y i) := (hγ_deriv (y i)).continuousAt
    have hev : ∀ᶠ r in 𝓝 (y i), DifferentiableAt ℝ f (γ r) :=
      hcont.eventually (hγ_self.symm ▸ hfd)
    filter_upwards [hev] with r hr
    rw [hγ_eq]
    exact (hr.hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)).deriv
  have hd2 : HasDerivAt (fun r ↦ fderiv ℝ f (γ r) e)
      (fderiv ℝ (fun z ↦ fderiv ℝ f z e) y e) (y i) := by
    have hclm : DifferentiableAt ℝ (fun z ↦ fderiv ℝ f z e) (γ (y i)) := by
      rw [hγ_self]
      exact hf2.clm_apply (differentiableAt_const e)
    simpa [Function.comp_def, hγ_self] using
      hclm.hasFDerivAt.comp_hasDerivAt (y i) (hγ_deriv (y i))
  rw [hd1.deriv_eq, hd2.deriv]

/-- **Brownian generator of radial powers**: on `EuclideanSpace ℝ ι \ {0}`, for every `α : ℝ`,
`(1 / 2) * Δ(‖z‖^α)(y) = (α * (α + d - 2) / 2) * ‖y‖^(α - 2)`. -/
theorem half_laplacian_norm_rpow (α : ℝ) {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    (1 / 2 : ℝ) * Δ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ α) y =
      (α * (α + (Fintype.card ι : ℝ) - 2) / 2) * ‖y‖ ^ (α - 2) := by
  rw [TauCeti.laplacian_norm_rpow_of_ne α hy, finrank_euclideanSpace]
  ring

/-- Coordinate-partial form `(1 / 2) * ∑ i, ∂_{ii}(‖y‖^α) = (α * (α + d - 2) / 2) * ‖y‖^(α - 2)`
away from the origin. -/
theorem half_sum_deriv_deriv_coordUpdateSlice_norm_rpow (α : ℝ)
    {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    (1 / 2 : ℝ) *
        ∑ i : ι, deriv (deriv (coordUpdateSlice (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ α) y i))
          (y i) =
      (α * (α + (Fintype.card ι : ℝ) - 2) / 2) * ‖y‖ ^ (α - 2) := by
  have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ α) y :=
    (contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)
  rw [← laplacian_eq_sum_deriv_deriv_coordUpdateSlice hcd, half_laplacian_norm_rpow α hy]

/-- On `EuclideanSpace ℝ ι \ {0}`, `Δ(‖z‖^α)(y) = 0` holds if and only if `α = 0` or
`α = 2 - d`. -/
theorem laplacian_norm_rpow_eq_zero_iff (α : ℝ) {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    Δ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ α) y = 0 ↔
      α = 0 ∨ α = 2 - (Fintype.card ι : ℝ) := by
  rw [TauCeti.laplacian_norm_rpow_of_ne α hy, finrank_euclideanSpace]
  have hpos : 0 < ‖y‖ ^ (α - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _
  rw [mul_eq_zero, or_iff_left hpos.ne', mul_eq_zero]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Newtonian radial potential harmonicity**: `z ↦ ‖z‖^(2 - d)` is `HarmonicAt` every `y ≠ 0`. -/
theorem harmonicAt_newtonian_potential {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    HarmonicAt (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ (2 - (Fintype.card ι : ℝ))) y := by
  simpa only [finrank_euclideanSpace] using
    (TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := EuclideanSpace ℝ ι) hy)

/-- Pointwise vanishing of `Δ(‖z‖^(2 - d))` away from the origin. -/
theorem laplacian_newtonian_potential {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    Δ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ (2 - (Fintype.card ι : ℝ))) y = 0 :=
  (laplacian_norm_rpow_eq_zero_iff _ hy).mpr (Or.inr rfl)

/-- **Logarithmic radial potential Laplacian**: for every `y ≠ 0` in `EuclideanSpace ℝ ι`,
`Δ(log ‖z‖)(y) = (d - 2) / ‖y‖^2`. -/
theorem laplacian_log_norm {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    Δ (fun z : EuclideanSpace ℝ ι ↦ Real.log ‖z‖) y =
      ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2 := by
  rw [TauCeti.laplacian_log_norm_of_ne hy, finrank_euclideanSpace]

/-- Coordinate-partial form `∑ i, ∂_{ii}(log ‖y‖) = (d - 2) / ‖y‖^2` away from the origin. -/
theorem sum_deriv_deriv_coordUpdateSlice_log_norm {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    (∑ i : ι, deriv (deriv (coordUpdateSlice (fun z : EuclideanSpace ℝ ι ↦ Real.log ‖z‖) y i))
        (y i)) =
      ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ Real.log ‖z‖) y :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hy)).comp y (contDiffAt_norm ℝ hy)
  rw [← laplacian_eq_sum_deriv_deriv_coordUpdateSlice hcd, laplacian_log_norm hy]

/-- On `EuclideanSpace ℝ ι \ {0}`, `z ↦ log ‖z‖` has vanishing Laplacian iff
`Fintype.card ι = 2`. -/
theorem laplacian_log_norm_eq_zero_iff {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    Δ (fun z : EuclideanSpace ℝ ι ↦ Real.log ‖z‖) y = 0 ↔ Fintype.card ι = 2 := by
  have hq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  rw [laplacian_log_norm hy, div_eq_zero_iff, or_iff_left hq_pos.ne', sub_eq_zero]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by rw [h]; norm_num⟩

end RadialLaplacian

end EuclideanSpace

namespace ProbabilityTheory

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Product measure of `stdWienerInfinitePi` across coordinates `i : ι` on
`ι → ℕ → C(unitInterval, ℝ)`. -/
noncomputable def piGluedWienerMeasure (ι : Type*) [Fintype ι] :
    Measure (ι → ℕ → C(unitInterval, ℝ)) := Measure.pi fun _ : ι ↦ stdWienerInfinitePi

/-- Definitional unfolding of `piGluedWienerMeasure`. -/
theorem piGluedWienerMeasure_def (ι : Type*) [Fintype ι] :
    piGluedWienerMeasure ι = Measure.pi fun _ : ι ↦ stdWienerInfinitePi := rfl

/-- `piGluedWienerMeasure ι` is a probability measure on `ι → ℕ → C(unitInterval, ℝ)`. -/
instance instIsProbabilityMeasurePiGluedWienerMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (piGluedWienerMeasure ι) := by
  rw [piGluedWienerMeasure_def]; infer_instance

/-- Canonical `ι`-dimensional coordinate Brownian motion on `ι → ℕ → C(unitInterval, ℝ)`. -/
noncomputable def piGluedWienerProcess (ι : Type*) (i : ι) (t : ℝ≥0)
    (ω : ι → ℕ → C(unitInterval, ℝ)) : ℝ := gluedWienerProcess t (ω i)

/-- Definitional unfolding of `piGluedWienerProcess`. -/
theorem piGluedWienerProcess_def (ι : Type*) :
    piGluedWienerProcess ι = fun i t ω ↦ gluedWienerProcess t (ω i) := rfl

/-- Pointwise evaluation `piGluedWienerProcess ι i t ω = gluedWienerProcess t (ω i)`. -/
@[simp, grind =]
theorem piGluedWienerProcess_apply (ι : Type*) (i : ι) (t : ℝ≥0)
    (ω : ι → ℕ → C(unitInterval, ℝ)) : piGluedWienerProcess ι i t ω = gluedWienerProcess t (ω i) :=
  rfl

/-- Positive witness: `piGluedWienerProcess ι` is an `ι`-dimensional independent Brownian motion
under `piGluedWienerMeasure ι` on `[Nontrivial]` path space (when `Nonempty ι`). -/
theorem isIndepBrownian_piGluedWienerProcess (ι : Type*) [Fintype ι] :
    IsIndepBrownian (piGluedWienerProcess ι) (piGluedWienerMeasure ι) := by
  refine ⟨⟨inferInstance, fun i ↦ ?_, ?_⟩,
    fun i ↦ Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)⟩
  · have hmp : MeasurePreserving (Function.eval i)
        (piGluedWienerMeasure ι) stdWienerInfinitePi := by
      rw [piGluedWienerMeasure_def]; exact measurePreserving_eval _ i
    exact ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw⟩
  · rw [piGluedWienerMeasure_def]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
      (fun _ path t ↦ gluedWienerProcess t path)
      (fun _ ↦ Measurable.of_eval fun t ↦ measurable_gluedWienerProcess t)

/-- Positive pre-Brownian witness: `piGluedWienerProcess ι` is an `ι`-dimensional independent
pre-Brownian motion under `piGluedWienerMeasure ι`. -/
theorem isIndepPreBrownian_piGluedWienerProcess (ι : Type*) [Fintype ι] :
    IsIndepPreBrownian (piGluedWienerProcess ι) (piGluedWienerMeasure ι) :=
  (isIndepBrownian_piGluedWienerProcess ι).toIsIndepPreBrownian

/-- Positive filtered witness: `piGluedWienerProcess ι` is filtered independent pre-Brownian
relative to its joint natural filtration under `piGluedWienerMeasure ι`. -/
theorem isFilteredIndepPreBrownian_piGluedWienerProcess (ι : Type*) [Fintype ι] :
    IsFilteredIndepPreBrownian
      (Filtration.natural (fun u ω (i : ι) ↦ piGluedWienerProcess ι i u ω) fun u ↦
        (Measurable.of_eval fun i ↦
          (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable)
      (piGluedWienerProcess ι) (piGluedWienerMeasure ι) :=
  (isIndepPreBrownian_piGluedWienerProcess ι).isFilteredIndepPreBrownian_natural _

/-- Negative witness on a `[Nontrivial]` space: duplicating `gluedWienerProcess` across `Fin 2`
fails `IsIndepPreBrownian` under `stdWienerInfinitePi`. -/
theorem not_isIndepPreBrownian_diag_gluedWienerProcess :
    ¬ IsIndepPreBrownian (fun (_ : Fin 2) ↦ gluedWienerProcess) stdWienerInfinitePi := by
  intro h
  have hcov0 := h.covariance_eval_of_ne (show (0 : Fin 2) ≠ 1 by decide) 1 1
  have hcov1 := isPreBrownianReal_gluedWienerProcess.covariance_eval 1 1
  rw [min_self, NNReal.coe_one] at hcov1
  exact one_ne_zero (hcov1.symm.trans hcov0)

/-- Negative witness for `IsIndepBrownian` on `ℕ → C(unitInterval, ℝ)`. -/
theorem not_isIndepBrownian_diag_gluedWienerProcess :
    ¬ IsIndepBrownian (fun (_ : Fin 2) ↦ gluedWienerProcess) stdWienerInfinitePi :=
  fun h ↦ not_isIndepPreBrownian_diag_gluedWienerProcess h.toIsIndepPreBrownian

/-- Negative witness for `IsFilteredIndepPreBrownian` on `ℕ → C(unitInterval, ℝ)`. -/
theorem not_isFilteredIndepPreBrownian_diag_gluedWienerProcess
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ)))) :
    ¬ IsFilteredIndepPreBrownian ℱ (fun (_ : Fin 2) ↦ gluedWienerProcess)
      stdWienerInfinitePi := by
  intro h
  have h01 : (0 : ℝ≥0) ≤ 1 := zero_le_one
  have hind : IndepFun (gluedWienerProcess 1 - gluedWienerProcess 0)
      (gluedWienerProcess 1 - gluedWienerProcess 0) stdWienerInfinitePi :=
    (h.2.2.2 h01).1.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hlaw := isPreBrownianReal_gluedWienerProcess.hasLaw_sub_of_le h01
  have hL2 : MemLp (gluedWienerProcess 1 - gluedWienerProcess 0) 2 stdWienerInfinitePi :=
    hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hcov0 := hind.covariance_eq_zero hL2 hL2
  rw [covariance_self hL2.aemeasurable, hlaw.variance_eq, variance_id_gaussianReal] at hcov0
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using hcov0.symm)

/-- Combined domain-authentic `[Nontrivial]` positive and negative witness for `IsIndepPreBrownian`,
`IsIndepBrownian`, and `IsFilteredIndepPreBrownian` on `Fin 2`-indexed canonical Wiener path
spaces. -/
theorem exists_nontrivial_indepBrownian_and_neg_witness :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      IsIndepPreBrownian (piGluedWienerProcess (Fin 2)) (piGluedWienerMeasure (Fin 2)) ∧
      IsIndepBrownian (piGluedWienerProcess (Fin 2)) (piGluedWienerMeasure (Fin 2)) ∧
      (∃ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))),
        IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2))
          (piGluedWienerMeasure (Fin 2))) ∧
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ¬ IsIndepPreBrownian (fun (_ : Fin 2) ↦ gluedWienerProcess) stdWienerInfinitePi ∧
      ¬ IsIndepBrownian (fun (_ : Fin 2) ↦ gluedWienerProcess) stdWienerInfinitePi ∧
      ∀ ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))),
        ¬ IsFilteredIndepPreBrownian ℱ (fun (_ : Fin 2) ↦ gluedWienerProcess)
          stdWienerInfinitePi :=
  ⟨inferInstance, isIndepPreBrownian_piGluedWienerProcess (Fin 2),
    isIndepBrownian_piGluedWienerProcess (Fin 2),
    ⟨_, isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)⟩, inferInstance,
    not_isIndepPreBrownian_diag_gluedWienerProcess,
    not_isIndepBrownian_diag_gluedWienerProcess,
    not_isFilteredIndepPreBrownian_diag_gluedWienerProcess⟩

end Witnesses

end ProbabilityTheory
