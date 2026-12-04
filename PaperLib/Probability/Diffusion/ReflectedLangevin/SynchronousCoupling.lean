module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Strong
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Convex Normal Cones, Constrained Gibbs Laws, and Local-Time Synchronous Coupling

This module develops the normal-cone closure, gradient monotonicity, constrained Boltzmann–Gibbs
normalization, integral Grönwall inequality, and local-time synchronous-coupling Wasserstein
contraction theory for reflected overdamped Langevin diffusions on convex domains:

1. **Normal-cone closure and gradient monotonicity**
   (`PaperLib.Optimization.normalCone_subset_closure`,
   `PaperLib.Optimization.inner_sub_nonneg_of_mem_normalCone_closure`,
   `PaperLib.StrongConvexOn.inner_gradient_sub_ge`): closure persistence of
   `Optimization.normalCone` and $\rho$-monotonicity of Fréchet gradients of `StrongConvexOn`
   potentials on convex sets.
2. **Constrained Boltzmann–Gibbs probability laws**
   (`PaperLib.ProbabilityTheory.constrainedPartitionFun`,
   `PaperLib.ProbabilityTheory.constrainedGibbsMeasure`,
   `PaperLib.ProbabilityTheory.integrableOn_exp_neg_of_strongConvexOn`,
   `PaperLib.ProbabilityTheory.constrainedPartitionFun_pos_of_strongConvexOn`,
   `PaperLib.ProbabilityTheory.isProbabilityMeasure_constrainedGibbsMeasure`,
   `PaperLib.ProbabilityTheory.constrainedGibbsMeasure_compl_eq_zero`,
   `PaperLib.ProbabilityTheory.constrainedGibbsMeasure_closure_compl_eq_zero`): Gaussian-dominated
   integrability, strict positivity of the partition function, probability normalization, and
   support concentration on `S` and `closure S`.
3. **Euclidean $L^p$ Kantorovich–Wasserstein functional and `TauCeti.wassersteinEDist` bridge**
   (`PaperLib.ProbabilityTheory.IsEuclideanCoupling`,
   `PaperLib.ProbabilityTheory.euclideanWassersteinDist`,
   `PaperLib.ProbabilityTheory.euclideanWassersteinDist_eq_wassersteinEDist`).
4. **Integral Grönwall inequality and local-time synchronous coupling contraction**
   (`PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_sub_le`,
   `PaperLib.ProbabilityTheory.IsLocalTimeSynchronousCoupling`,
   `PaperLib.ProbabilityTheory.synchronousCoupling_norm_le_of_localTime`,
   `PaperLib.ProbabilityTheory.euclideanWassersteinDist_map_pair_le_of_synchronousCoupling`,
   `PaperLib.ProbabilityTheory.euclideanWassersteinDist_comp_le_of_synchronousCoupling`):
   pathwise contraction $\|X_t - Y_t\| \le e^{-\rho t}\|X_0 - Y_0\|$ under boundary local-time
   normal reflection and global $W_p$ contraction for Markov kernel families extended outside
   `closure S` via `Optimization.metricProj (closure S)`.

## Main definitions

- `PaperLib.ProbabilityTheory.constrainedPartitionFun`,
  `PaperLib.ProbabilityTheory.constrainedGibbsMeasure`.
- `PaperLib.ProbabilityTheory.IsEuclideanCoupling`,
  `PaperLib.ProbabilityTheory.euclideanWassersteinDist`.
- `PaperLib.ProbabilityTheory.IsLocalTimeSynchronousCoupling`.

## Main results

- `PaperLib.Optimization.normalCone_subset_closure`,
  `PaperLib.Optimization.inner_sub_nonneg_of_mem_normalCone_closure`,
  `PaperLib.StrongConvexOn.inner_gradient_sub_ge`.
- `PaperLib.ProbabilityTheory.integrableOn_exp_neg_of_strongConvexOn`,
  `PaperLib.ProbabilityTheory.constrainedPartitionFun_pos_of_strongConvexOn`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_constrainedGibbsMeasure`,
  `PaperLib.ProbabilityTheory.constrainedGibbsMeasure_compl_eq_zero`,
  `PaperLib.ProbabilityTheory.constrainedGibbsMeasure_closure_compl_eq_zero`.
- `PaperLib.ProbabilityTheory.euclideanWassersteinDist_eq_wassersteinEDist`.
- `PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_sub_le`,
  `PaperLib.ProbabilityTheory.synchronousCoupling_norm_le_of_localTime`,
  `PaperLib.ProbabilityTheory.euclideanWassersteinDist_map_pair_le_of_synchronousCoupling`,
  `PaperLib.ProbabilityTheory.euclideanWassersteinDist_comp_le_of_synchronousCoupling`.

## References

- H. Tanaka, *Stochastic differential equations with reflecting boundary condition in convex
  regions*, Hiroshima Math. J. **9** (1979), 163–177, DOI `10.32917/hmj/1206135203`.
- P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*, Comm. Pure Appl. Math. **37** (1984), 511–537, DOI `10.1002/cpa.3160370408`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
- C. Villani, *Optimal Transport: Old and New*, Springer, 2009,
  DOI `10.1007/978-3-540-71050-9`.
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
  DOI `10.1007/978-3-662-06400-9`.
-/

public section

noncomputable section

open Filter MeasureTheory Optimization ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib

/-! ### Part 1: Normal-cone closure and gradient monotonicity of strongly convex functions -/

namespace Optimization

section NormalConeClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every outer normal vector to `S` at `x` is also an outer normal vector to `closure S` at `x`:
`N_S(x) ⊆ N_{closure S}(x)`. -/
theorem normalCone_subset_closure (S : Set H) (x : H) :
    normalCone S x ⊆ normalCone (closure S) x := fun v hv ↦ by
  refine ⟨subset_closure hv.1, fun y hy ↦ ?_⟩
  have hclosed : IsClosed {z : H | ⟪v, z - x⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  exact closure_minimal (fun z hz ↦ hv.2 z hz) hclosed hy

/-- If `v ∈ normalCone (closure S) x` and `y ∈ closure S`, then `0 ≤ ⟪x - y, v⟫_ℝ`. -/
theorem inner_sub_nonneg_of_mem_normalCone {S : Set H} {x y v : H}
    (hv : v ∈ normalCone S x) (hy : y ∈ S) :
    0 ≤ ⟪x - y, v⟫_ℝ := by
  have h := hv.2 y hy
  rw [real_inner_comm, show x - y = -(y - x) by abel, inner_neg_right]
  linarith

/-- If `v ∈ normalCone S x` and `y ∈ closure S`, then `0 ≤ ⟪x - y, v⟫_ℝ`. -/
theorem inner_sub_nonneg_of_mem_normalCone_closure {S : Set H} {x y v : H}
    (hv : v ∈ normalCone S x) (hy : y ∈ closure S) :
    0 ≤ ⟪x - y, v⟫_ℝ :=
  inner_sub_nonneg_of_mem_normalCone (normalCone_subset_closure S x hv) hy

end NormalConeClosure

end Optimization

section GradientMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **First-order tangent-paraboloid inequality for `StrongConvexOn` via Riesz `gradient`**:
if `U : E → ℝ` is `ρ`-strongly convex on `S`, `x, y ∈ S`, and `U` is Fréchet differentiable at `x`,
then `U x + ⟪gradient U x, y - x⟫_ℝ + ρ / 2 * ‖y - x‖ ^ 2 ≤ U y`. -/
theorem StrongConvexOn.add_inner_gradient_le {S : Set E} {ρ : ℝ} {U : E → ℝ}
    (hU : StrongConvexOn S ρ U) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hdx : DifferentiableAt ℝ U x) :
    U x + ⟪gradient U x, y - x⟫_ℝ + ρ / 2 * ‖y - x‖ ^ 2 ≤ U y := by
  simpa only [inner_gradient_left] using
    hU.add_add_le_of_hasFDerivWithinAt hx hy hdx.hasFDerivAt.hasFDerivWithinAt

/-- **Gradient `ρ`-monotonicity for `StrongConvexOn` potentials**:
if `U : E → ℝ` is `ρ`-strongly convex on `S`, `x, y ∈ S`, and `U` is Fréchet differentiable at both
`x` and `y`, then `ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, gradient U x - gradient U y⟫_ℝ`. -/
theorem StrongConvexOn.inner_gradient_sub_ge {S : Set E} {ρ : ℝ} {U : E → ℝ}
    (hU : StrongConvexOn S ρ U) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hdx : DifferentiableAt ℝ U x) (hdy : DifferentiableAt ℝ U y) :
    ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, gradient U x - gradient U y⟫_ℝ := by
  have h1 := StrongConvexOn.add_inner_gradient_le hU hx hy hdx
  have h2 := StrongConvexOn.add_inner_gradient_le hU hy hx hdy
  rw [norm_sub_rev y x] at h1
  have hsum : ⟪gradient U x - gradient U y, x - y⟫_ℝ =
      -⟪gradient U x, y - x⟫_ℝ - ⟪gradient U y, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring
  rw [real_inner_comm]
  linarith

end GradientMonotonicity

namespace ProbabilityTheory

open PaperLib.Optimization

/-! ### Part 2: Constrained Boltzmann–Gibbs laws on open convex Euclidean domains -/

section ConstrainedGibbsMeasure

variable {d : ℕ}

/-- Partition function `Z_{S, U} = ∫ x in S, exp (-U x)` of a potential `U` on a domain
`S ⊆ EuclideanSpace ℝ (Fin d)` against Lebesgue `volume`. -/
def constrainedPartitionFun (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in S, Real.exp (-U x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.constrainedPartitionFun`. -/
theorem constrainedPartitionFun_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    constrainedPartitionFun S U = ∫ x in S, Real.exp (-U x) := by rfl

/-- Constrained Boltzmann–Gibbs measure
`μ_{S, U}(dx) = Z_{S, U}⁻¹ exp(-U(x)) 1_S(x) dx = (volume.restrict S).tilted (-U)` on
`EuclideanSpace ℝ (Fin d)`. -/
def constrainedGibbsMeasure (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict S).tilted (fun x ↦ -U x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.constrainedGibbsMeasure`. -/
theorem constrainedGibbsMeasure_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    constrainedGibbsMeasure S U = (volume.restrict S).tilted (fun x ↦ -U x) := by rfl

/-- Explicit `withDensity` representation of
`PaperLib.ProbabilityTheory.constrainedGibbsMeasure`. -/
theorem constrainedGibbsMeasure_eq_withDensity (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    constrainedGibbsMeasure S U =
      (volume.restrict S).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-U x) / constrainedPartitionFun S U)) := by rfl

/-- On an open convex set `S ⊆ EuclideanSpace ℝ (Fin d)` with `S.Nonempty`, if `U` is `C¹` on `S`
and `ρ`-strongly convex on `S` with `0 < ρ`, then `x ↦ exp (-U x)` is Lebesgue-integrable on `S`. -/
theorem integrableOn_exp_neg_of_strongConvexOn {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_ne : S.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU_c1 : ContDiffOn ℝ 1 U S)
    (hU_sc : StrongConvexOn S ρ U) :
    IntegrableOn (fun x ↦ Real.exp (-U x)) S volume := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hdx₀ : DifferentiableAt ℝ U x₀ :=
    ((hU_c1 x₀ hx₀).differentiableWithinAt one_ne_zero).differentiableAt (hS_open.mem_nhds hx₀)
  let g₀ : EuclideanSpace ℝ (Fin d) := gradient U x₀
  let C : ℝ := |U x₀| + ‖x₀‖ + (‖g₀‖ + 1) ^ 2 / (2 * ρ)
  have hlow : ∀ x ∈ S, ‖x‖ - C ≤ U x := fun x hx ↦ by
    have htan := StrongConvexOn.add_inner_gradient_le hU_sc hx₀ hx hdx₀
    have hcs : -(‖g₀‖ * ‖x - x₀‖) ≤ ⟪g₀, x - x₀⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm g₀ _)
    have htri : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
    have hsq : 0 ≤ (ρ / 2) * (‖x - x₀‖ - (‖g₀‖ + 1) / ρ) ^ 2 := by positivity
    have heq : (ρ / 2) * (‖x - x₀‖ - (‖g₀‖ + 1) / ρ) ^ 2 =
        (ρ / 2) * ‖x - x₀‖ ^ 2 - ‖g₀‖ * ‖x - x₀‖ - ‖x - x₀‖ + (‖g₀‖ + 1) ^ 2 / (2 * ρ) := by
      field_simp [hρ.ne']; ring
    have h2 : -|U x₀| ≤ U x₀ := neg_abs_le (U x₀)
    have hg₀_eq : ⟪gradient U x₀, x - x₀⟫_ℝ = ⟪g₀, x - x₀⟫_ℝ := rfl
    rw [hg₀_eq] at htan
    rw [heq] at hsq
    dsimp only [C]
    linarith
  have hmeas_exp : AEStronglyMeasurable (fun x ↦ Real.exp (-U x)) (volume.restrict S) :=
    (Real.continuous_exp.comp_continuousOn hU_c1.continuousOn.neg).aestronglyMeasurable
      hS_open.measurableSet
  refine ((TauCeti.integrable_exp_neg_mul_norm
      (volume : Measure (EuclideanSpace ℝ (Fin d))) one_pos).restrict.const_mul
      (Real.exp C)).mono' hmeas_exp ?_
  filter_upwards [ae_restrict_mem hS_open.measurableSet] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlow x hx])

/-- Under the hypotheses of `integrableOn_exp_neg_of_strongConvexOn`, the partition function
`constrainedPartitionFun S U` is strictly positive (`0 < Z_{S, U}`). -/
theorem constrainedPartitionFun_pos_of_strongConvexOn {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_ne : S.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU_c1 : ContDiffOn ℝ 1 U S)
    (hU_sc : StrongConvexOn S ρ U) :
    0 < constrainedPartitionFun S U := by
  have hint := integrableOn_exp_neg_of_strongConvexOn hS_open hS_ne hρ hU_c1 hU_sc
  have hpos_meas : 0 < (volume.restrict S) Set.univ := by
    rw [Measure.restrict_apply_univ]
    exact hS_open.measure_pos volume hS_ne
  have : NeZero (volume.restrict S) :=
    ⟨fun h0 ↦ hpos_meas.ne' (by simp [h0])⟩
  rw [constrainedPartitionFun_def]
  exact (integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) hint).mpr <| by
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-U x)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (Real.exp_pos _).ne'
    rw [hsupp, Measure.restrict_apply_univ]
    exact hS_open.measure_pos volume hS_ne

/-- Under the hypotheses of `integrableOn_exp_neg_of_strongConvexOn`,
`constrainedGibbsMeasure S U` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_constrainedGibbsMeasure {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_ne : S.Nonempty) {ρ : ℝ} (hρ : 0 < ρ)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU_c1 : ContDiffOn ℝ 1 U S)
    (hU_sc : StrongConvexOn S ρ U) :
    IsProbabilityMeasure (constrainedGibbsMeasure S U) := by
  have hpos : 0 < (volume.restrict S) Set.univ := by
    rw [Measure.restrict_apply_univ]; exact hS_open.measure_pos volume hS_ne
  have : NeZero (volume.restrict S) := ⟨fun h0 ↦ hpos.ne' (by simp [h0])⟩
  exact isProbabilityMeasure_tilted
    (integrableOn_exp_neg_of_strongConvexOn hS_open hS_ne hρ hU_c1 hU_sc)

/-- `constrainedGibbsMeasure S U` assigns measure zero to `Sᶜ` whenever `S` is measurable. -/
theorem constrainedGibbsMeasure_compl_eq_zero {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    constrainedGibbsMeasure S U Sᶜ = 0 := by
  rw [constrainedGibbsMeasure_eq_withDensity, withDensity_apply _ hS.compl,
    Measure.restrict_restrict hS.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- `constrainedGibbsMeasure S U` assigns measure zero to `(closure S)ᶜ`. -/
theorem constrainedGibbsMeasure_closure_compl_eq_zero {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    constrainedGibbsMeasure S U (closure S)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr subset_closure)
    (constrainedGibbsMeasure_compl_eq_zero hS U)

end ConstrainedGibbsMeasure

/-! ### Part 3: Euclidean $L^p$ Kantorovich–Wasserstein functional and `TauCeti` bridge -/

section EuclideanWasserstein

variable {d : ℕ}

/-- A Borel probability measure `π` on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)` is a
Euclidean coupling of `(ν, μ)` when `(fst)_# π = ν` and `(snd)_# π = μ`. -/
def IsEuclideanCoupling (ν μ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsEuclideanCoupling`. -/
theorem isEuclideanCoupling_def (ν μ : Measure (EuclideanSpace ℝ (Fin d)))
    (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsEuclideanCoupling ν μ π =
      (IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = μ) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsEuclideanCoupling`. -/
theorem isEuclideanCoupling_iff {ν μ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsEuclideanCoupling ν μ π ↔
      IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = μ := Iff.rfl

/-- Equivalence between `PaperLib.ProbabilityTheory.IsEuclideanCoupling ν μ π` and
`TauCeti.IsCoupling π ν μ` when `ν` is a probability measure. -/
theorem isEuclideanCoupling_iff_isCoupling {ν μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν]
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsEuclideanCoupling ν μ π ↔ TauCeti.IsCoupling π ν μ := by
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨⟨?_⟩, h.1, h.2⟩⟩
  have h1 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ m Set.univ) h.1
  change (π.map Prod.fst) Set.univ = ν Set.univ at h1
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
    IsProbabilityMeasure.measure_univ (μ := ν)] at h1

/-- Dirac coupling `δ_{(x, y)}` of `δ_x` and `δ_y`. -/
theorem isEuclideanCoupling_dirac (x y : EuclideanSpace ℝ (Fin d)) :
    IsEuclideanCoupling (Measure.dirac x) (Measure.dirac y) (Measure.dirac (x, y)) :=
  ⟨inferInstance, Measure.map_dirac' measurable_fst (x, y),
    Measure.map_dirac' measurable_snd (x, y)⟩

/-- Independent product coupling `ν.prod μ` of two probability measures. -/
theorem isEuclideanCoupling_prod (ν μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsEuclideanCoupling ν μ (ν.prod μ) :=
  ⟨inferInstance, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩

/-- Diagonal coupling `(x ↦ (x, x))_# μ` of a probability measure with itself. -/
theorem isEuclideanCoupling_diag (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    IsEuclideanCoupling μ μ (μ.map fun x ↦ (x, x)) :=
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x, x)) :=
    measurable_id.prodMk measurable_id
  ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    by rw [Measure.map_map measurable_fst hm]; exact Measure.map_id,
    by rw [Measure.map_map measurable_snd hm]; exact Measure.map_id⟩

/-- Coordinate swap of a Euclidean coupling. -/
theorem IsEuclideanCoupling.swap {ν μ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsEuclideanCoupling ν μ π) :
    IsEuclideanCoupling μ ν (π.map Prod.swap) :=
  have hprob : IsProbabilityMeasure π := hπ.1
  ⟨⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ,
      hprob.measure_univ]⟩,
    by rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2.2,
    by rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.2.1⟩

/-- Pushforward of a Euclidean coupling along `Prod.map f g` for measurable maps `f, g`. -/
theorem IsEuclideanCoupling.map {ν μ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsEuclideanCoupling ν μ π)
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hg : Measurable g) :
    IsEuclideanCoupling (ν.map f) (μ.map g) (π.map (Prod.map f g)) := by
  have hprob : IsProbabilityMeasure π := hπ.1
  have hfg : Measurable (Prod.map f g) := hf.prodMap hg
  refine ⟨⟨by rw [Measure.map_apply hfg MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ]⟩,
    ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hfg, show Prod.fst ∘ Prod.map f g = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, hπ.2.1]
  · rw [Measure.map_map measurable_snd hfg, show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd from rfl,
      ← Measure.map_map hg measurable_snd, hπ.2.2]

/-- Extended-real $L^p$ Kantorovich–Wasserstein distance functional in `[0, ∞]` on
`EuclideanSpace ℝ (Fin d)`:
`W_p(ν, μ) = ⨅ π ∈ Π(ν, μ), (∫⁻ q, ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ p⁻¹`. -/
def euclideanWassersteinDist (p : ℝ)
    (ν μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (_ : IsEuclideanCoupling ν μ π),
    (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ p⁻¹

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.euclideanWassersteinDist`. -/
theorem euclideanWassersteinDist_def (p : ℝ)
    (ν μ : Measure (EuclideanSpace ℝ (Fin d))) :
    euclideanWassersteinDist p ν μ =
      ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (_ : IsEuclideanCoupling ν μ π),
        (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ p⁻¹ := by rfl

/-- Upper bound on `euclideanWassersteinDist` from any explicit Euclidean coupling `π`. -/
theorem euclideanWassersteinDist_le_of_coupling {p : ℝ}
    {ν μ : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : IsEuclideanCoupling ν μ π) :
    euclideanWassersteinDist p ν μ ≤ (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ p⁻¹ :=
  iInf₂_le π hπ

/-- Exact bridge between `PaperLib.ProbabilityTheory.euclideanWassersteinDist` (`0 < p`) and
`TauCeti.wassersteinEDist (ENNReal.ofReal p)` for probability measures. -/
theorem euclideanWassersteinDist_eq_wassersteinEDist {p : ℝ} (hp : 0 < p)
    (ν μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    euclideanWassersteinDist p ν μ = TauCeti.wassersteinEDist (ENNReal.ofReal p) ν μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_wassersteinEDist fun π hC ↦ ?_
    have hπ : IsEuclideanCoupling ν μ π := isEuclideanCoupling_iff_isCoupling.mpr hC
    refine (euclideanWassersteinDist_le_of_coupling hπ).trans_eq ?_
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
      hp0 hptop (by fun_prop), htoReal, one_div]
    congr 1
    refine lintegral_congr fun q ↦ ?_
    rw [eNorm_eq_self, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  · refine le_iInf₂ fun π hπ ↦ ?_
    have hC : TauCeti.IsCoupling π ν μ := isEuclideanCoupling_iff_isCoupling.mp hπ
    refine (TauCeti.wassersteinEDist_le hC _).trans_eq ?_
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
      hp0 hptop (by fun_prop), htoReal, one_div]
    congr 1
    refine lintegral_congr fun q ↦ ?_
    rw [eNorm_eq_self, edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- Vanishing of `euclideanWassersteinDist` on the diagonal (`0 < p`). -/
@[simp]
theorem euclideanWassersteinDist_self {p : ℝ} (hp : 0 < p)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    euclideanWassersteinDist p μ μ = 0 := by
  refine le_antisymm
    ((euclideanWassersteinDist_le_of_coupling (isEuclideanCoupling_diag μ)).trans ?_) zero_le
  rw [lintegral_map (by fun_prop)
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (x, x))]
  simp [Real.zero_rpow hp.ne', ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]

/-- Symmetry of `euclideanWassersteinDist`. -/
theorem euclideanWassersteinDist_comm (p : ℝ)
    (ν μ : Measure (EuclideanSpace ℝ (Fin d))) :
    euclideanWassersteinDist p ν μ = euclideanWassersteinDist p μ ν := by
  have hle : ∀ ν' μ' : Measure (EuclideanSpace ℝ (Fin d)),
      euclideanWassersteinDist p ν' μ' ≤ euclideanWassersteinDist p μ' ν' := fun ν' μ' ↦
    le_iInf₂ fun π hπ ↦ (euclideanWassersteinDist_le_of_coupling hπ.swap).trans <| by
      rw [lintegral_map (by fun_prop) measurable_swap]
      exact le_of_eq (congrArg (fun x : ℝ≥0∞ ↦ x ^ p⁻¹)
        (lintegral_congr fun q ↦ by simp [norm_sub_rev]))
  exact le_antisymm (hle ν μ) (hle μ ν)

/-- Evaluation of `euclideanWassersteinDist` on two Dirac point masses (`0 < p`). -/
@[simp]
theorem euclideanWassersteinDist_dirac {p : ℝ} (hp : 0 < p)
    (x y : EuclideanSpace ℝ (Fin d)) :
    euclideanWassersteinDist p (Measure.dirac x) (Measure.dirac y) = ENNReal.ofReal ‖x - y‖ := by
  have hpow : (ENNReal.ofReal (‖x - y‖ ^ p)) ^ p⁻¹ = ENNReal.ofReal ‖x - y‖ := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  refine le_antisymm
    ((euclideanWassersteinDist_le_of_coupling (isEuclideanCoupling_dirac x y)).trans
      (by rw [lintegral_dirac' _ (by fun_prop), hpow]))
    (le_iInf₂ fun π hπ ↦ ?_)
  have hprob : IsProbabilityMeasure π := hπ.1
  have hfst : ∀ᵐ q ∂π, q.1 = x := by
    rw [ae_iff, show {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬ q.1 = x} =
        Prod.fst ⁻¹' ({x}ᶜ) from rfl,
      ← Measure.map_apply measurable_fst (measurableSet_singleton x).compl, hπ.2.1]; simp
  have hsnd : ∀ᵐ q ∂π, q.2 = y := by
    rw [ae_iff, show {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬ q.2 = y} =
        Prod.snd ⁻¹' ({y}ᶜ) from rfl,
      ← Measure.map_apply measurable_snd (measurableSet_singleton y).compl, hπ.2.2]; simp
  have hae : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖q.1 - q.2‖ ^ p)) =ᵐ[π] fun _ ↦ ENNReal.ofReal (‖x - y‖ ^ p) := by
    filter_upwards [hfst, hsnd] with q hq1 hq2; rw [hq1, hq2]
  rw [lintegral_congr_ae hae, lintegral_const, hprob.measure_univ, mul_one, hpow]

end EuclideanWasserstein

/-! ### Part 4: Integral Grönwall inequality and local-time synchronous coupling contraction -/

section SynchronousCoupling

universe u

variable {d : ℕ}

private lemma le_mul_exp_of_continuousOn_integral_sub_le_of_nonneg {D : ℝ → ℝ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hD0 : 0 ≤ D 0) (hD_cont : ContinuousOn D (Set.Icc 0 t))
    (hineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → D b - D a ≤ -c * ∫ s in a..b, D s) :
    D t ≤ Real.exp (-c * t) * D 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hD_cont) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (t / δ) (c * t))
  have hN_pos : (0 : ℝ) < N :=
    lt_of_le_of_lt (le_trans (div_nonneg ht_pos.le hδ.le) (le_max_left _ _)) hN
  set h : ℝ := t / N
  have hh_pos : 0 < h := div_pos ht_pos hN_pos
  have hh_lt_δ : h < δ := (div_lt_iff₀ hN_pos).mpr <|
    ((div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hN)).trans_eq (mul_comm _ _)
  have hch_lt1 : c * h < 1 := by
    rw [show c * h = (c * t) / N by simp [h, mul_div_assoc]]
    exact (div_lt_one hN_pos).mpr ((le_max_right _ _).trans_lt hN)
  set a : ℝ := 1 - c * h
  have hstep : ∀ k : ℕ, k ≤ N → D (k * h) ≤ a ^ k * D 0 + ε := fun k ↦ by
    induction k with
    | zero => intro _; simp; linarith
    | succ k ih =>
      intro hk
      set s0 : ℝ := k * h
      set s1 : ℝ := (k + 1 : ℕ) * h
      have hs0_nn : 0 ≤ s0 := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      have hs10 : s1 - s0 = h := by dsimp only [s0, s1]; push_cast; ring
      have hs01 : s0 ≤ s1 := by linarith
      have hs1_le : s1 ≤ t := by
        dsimp only [s1, h]; rw [mul_div_assoc', div_le_iff₀ hN_pos, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) ht_pos.le
      have hsub_int : IntervalIntegrable D volume s0 s1 :=
        (hD_cont.mono (by
          rw [Set.uIcc_of_le hs01]; exact Set.Icc_subset_Icc hs0_nn hs1_le)).intervalIntegrable
      have hint_low : h * (D s0 - ε) ≤ ∫ u in s0..s1, D u := by
        rw [← show ∫ _ in s0..s1, (D s0 - ε) = h * (D s0 - ε) by
          rw [intervalIntegral.integral_const, smul_eq_mul, hs10]]
        refine intervalIntegral.integral_mono_on hs01 intervalIntegrable_const hsub_int fun u hu ↦
          ?_
        have hDu := hδ_uc u ⟨hs0_nn.trans hu.1, hu.2.trans hs1_le⟩ s0 ⟨hs0_nn, hs01.trans hs1_le⟩
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
        rw [Real.dist_eq] at hDu; linarith [(abs_lt.mp hDu).1]
      have hdiff := hineq s0 s1 hs0_nn hs01 hs1_le
      have hrec : D s1 ≤ a * D s0 + (1 - a) * ε := by dsimp only [a]; nlinarith
      have hih := ih (Nat.le_of_succ_le hk)
      have hrec2 : D s1 ≤ a * (a ^ k * D 0 + ε) + (1 - a) * ε := hrec.trans (by nlinarith)
      simpa [s1, pow_succ'] using hrec2.trans_eq (by ring)
  have hN_eq : (N : ℝ) * h = t := mul_div_cancel₀ t hN_pos.ne'
  have hfinal := hstep N le_rfl; rw [hN_eq] at hfinal
  have hpow_exp : a ^ N ≤ Real.exp (-c * t) := by
    calc a ^ N ≤ (Real.exp (-c * h)) ^ N := pow_le_pow_left₀ (by linarith)
          (by dsimp only [a]; linarith [Real.add_one_le_exp (-c * h)]) N
      _ = Real.exp ((N : ℝ) * (-c * h)) := (Real.exp_nat_mul (-c * h) N).symm
      _ = Real.exp (-c * t) := by
          congr 1; rw [show (N : ℝ) * (-c * h) = -c * ((N : ℝ) * h) by ring, hN_eq]
  linarith [mul_le_mul_of_nonneg_right hpow_exp hD0]

/-- **Integral Grönwall inequality**: if `D` is continuous on `[0, t]` (`t ≥ 0`), `c ≥ 0`, and
`D b - D a ≤ -c * ∫ s in a..b, D s` for all `0 ≤ a ≤ b ≤ t`, then `D t ≤ exp (-c * t) * D 0`. -/
theorem le_mul_exp_of_continuousOn_integral_sub_le {D : ℝ → ℝ} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hD_cont : ContinuousOn D (Set.Icc 0 t))
    (hineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → D b - D a ≤ -c * ∫ s in a..b, D s) :
    D t ≤ Real.exp (-c * t) * D 0 := by
  let M : ℝ := max (-D 0) 0
  let E : ℝ → ℝ := fun s ↦ D s + M * Real.exp (-c * s)
  have hE0 : 0 ≤ E 0 := by
    simp only [E, M, mul_zero, Real.exp_zero, mul_one]; linarith [le_max_left (-D 0) 0]
  have hE_ineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → E b - E a ≤ -c * ∫ s in a..b, E s := by
    intro a b ha hab hb
    have hD_int : IntervalIntegrable D volume a b :=
      (hD_cont.mono (by
        rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
    have hftc : ∫ s in a..b, (-c * Real.exp (-c * s)) = Real.exp (-c * b) - Real.exp (-c * a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ ((hasDerivAt_id s).const_mul (-c)).exp.congr_deriv (by simp; ring))
        ((by fun_prop : Continuous (fun s ↦ -c * Real.exp (-c * s))).intervalIntegrable a b)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hadd : ∫ s in a..b, E s = (∫ s in a..b, D s) + M * ∫ s in a..b, Real.exp (-c * s) := by
      rw [intervalIntegral.integral_add hD_int
          ((by fun_prop : Continuous (fun s ↦ M * Real.exp (-c * s))).intervalIntegrable a b),
        intervalIntegral.integral_const_mul]
    have hDb := hineq a b ha hab hb
    have hM_eq : M * (Real.exp (-c * b) - Real.exp (-c * a)) =
        -c * (M * ∫ s in a..b, Real.exp (-c * s)) := by
      rw [← hftc]; ring
    dsimp only [E]; rw [hadd]; linarith
  have hEt := le_mul_exp_of_continuousOn_integral_sub_le_of_nonneg hc ht hE0
    (hD_cont.add (by fun_prop : Continuous (fun s ↦ M * Real.exp (-c * s))).continuousOn) hE_ineq
  dsimp only [E] at hEt; simp only [mul_zero, Real.exp_zero, mul_one] at hEt; linarith

/-- **Local-time reflected synchronous coupling** for `(S, U)` on `[0, t]`:
continuous trajectories `X, Y : ℝ → EuclideanSpace ℝ (Fin d)` stay in `closure S`, spend
Lebesgue-a.e. time in `S` where `U` is Fréchet differentiable with interval-integrable drift inner
product, reflect along outer normals `nX, nY` in `Optimization.normalCone (closure S)` under
local-time measures `LX, LY`, and satisfy the exact Itô–Tanaka squared-distance cancellation
identity on every subinterval `[a, b] ⊆ [0, t]`. -/
def IsLocalTimeSynchronousCoupling (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (X Y nX nY : ℝ → EuclideanSpace ℝ (Fin d)) (LX LY : Measure ℝ) : Prop :=
  ContinuousOn X (Set.Icc 0 t) ∧ ContinuousOn Y (Set.Icc 0 t) ∧
  (∀ s ∈ Set.Icc (0 : ℝ) t, X s ∈ closure S ∧ Y s ∈ closure S) ∧
  (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
    X s ∈ S ∧ Y s ∈ S ∧ DifferentiableAt ℝ U (X s) ∧ DifferentiableAt ℝ U (Y s)) ∧
  IntervalIntegrable
    (fun s ↦ ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ) volume 0 t ∧
  (∀ᵐ s ∂(LX.restrict (Set.Ioc (0 : ℝ) t)), nX s ∈ normalCone (closure S) (X s)) ∧
  (∀ᵐ s ∂(LY.restrict (Set.Ioc (0 : ℝ) t)), nY s ∈ normalCone (closure S) (Y s)) ∧
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
    ‖X b - Y b‖ ^ 2 - ‖X a - Y a‖ ^ 2 =
      -2 * (∫ s in a..b, ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ) -
      2 * (∫ s in Set.Ioc a b, ⟪X s - Y s, nX s⟫_ℝ ∂LX) -
      2 * (∫ s in Set.Ioc a b, ⟪Y s - X s, nY s⟫_ℝ ∂LY)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsLocalTimeSynchronousCoupling`. -/
theorem isLocalTimeSynchronousCoupling_def (S : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (X Y nX nY : ℝ → EuclideanSpace ℝ (Fin d)) (LX LY : Measure ℝ) :
    IsLocalTimeSynchronousCoupling S U t X Y nX nY LX LY =
      (ContinuousOn X (Set.Icc 0 t) ∧ ContinuousOn Y (Set.Icc 0 t) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) t, X s ∈ closure S ∧ Y s ∈ closure S) ∧
        (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
          X s ∈ S ∧ Y s ∈ S ∧ DifferentiableAt ℝ U (X s) ∧ DifferentiableAt ℝ U (Y s)) ∧
        IntervalIntegrable
          (fun s ↦ ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ) volume 0 t ∧
        (∀ᵐ s ∂(LX.restrict (Set.Ioc (0 : ℝ) t)), nX s ∈ normalCone (closure S) (X s)) ∧
        (∀ᵐ s ∂(LY.restrict (Set.Ioc (0 : ℝ) t)), nY s ∈ normalCone (closure S) (Y s)) ∧
        ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
          ‖X b - Y b‖ ^ 2 - ‖X a - Y a‖ ^ 2 =
            -2 * (∫ s in a..b, ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ) -
            2 * (∫ s in Set.Ioc a b, ⟪X s - Y s, nX s⟫_ℝ ∂LX) -
            2 * (∫ s in Set.Ioc a b, ⟪Y s - X s, nY s⟫_ℝ ∂LY)) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsLocalTimeSynchronousCoupling`. -/
theorem isLocalTimeSynchronousCoupling_iff {S : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    {X Y nX nY : ℝ → EuclideanSpace ℝ (Fin d)} {LX LY : Measure ℝ} :
    IsLocalTimeSynchronousCoupling S U t X Y nX nY LX LY ↔
      ContinuousOn X (Set.Icc 0 t) ∧ ContinuousOn Y (Set.Icc 0 t) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) t, X s ∈ closure S ∧ Y s ∈ closure S) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
        X s ∈ S ∧ Y s ∈ S ∧ DifferentiableAt ℝ U (X s) ∧ DifferentiableAt ℝ U (Y s)) ∧
      IntervalIntegrable
        (fun s ↦ ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ) volume 0 t ∧
      (∀ᵐ s ∂(LX.restrict (Set.Ioc (0 : ℝ) t)), nX s ∈ normalCone (closure S) (X s)) ∧
      (∀ᵐ s ∂(LY.restrict (Set.Ioc (0 : ℝ) t)), nY s ∈ normalCone (closure S) (Y s)) ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ t →
        ‖X b - Y b‖ ^ 2 - ‖X a - Y a‖ ^ 2 =
          -2 * (∫ s in a..b, ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ) -
          2 * (∫ s in Set.Ioc a b, ⟪X s - Y s, nX s⟫_ℝ ∂LX) -
          2 * (∫ s in Set.Ioc a b, ⟪Y s - X s, nY s⟫_ℝ ∂LY) := Iff.rfl

/-- **Pathwise synchronous coupling contraction with boundary local-time reflection**:
if `U` is `ρ`-strongly convex on `S` (`0 ≤ ρ`) and `(X, Y, nX, nY, LX, LY)` is a local-time
synchronous coupling on `[0, t]` (`0 ≤ t`), then `‖X t - Y t‖ ≤ exp (-ρ * t) * ‖X 0 - Y 0‖`. -/
theorem synchronousCoupling_norm_le_of_localTime {S : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {ρ t : ℝ}
    (hU : StrongConvexOn S ρ U) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    {X Y nX nY : ℝ → EuclideanSpace ℝ (Fin d)} {LX LY : Measure ℝ}
    (hc : IsLocalTimeSynchronousCoupling S U t X Y nX nY LX LY) :
    ‖X t - Y t‖ ≤ Real.exp (-ρ * t) * ‖X 0 - Y 0‖ := by
  obtain ⟨hXc, hYc, hcl, hdrift, hgrad_int, hnX, hnY, hident⟩ := hc
  let D : ℝ → ℝ := fun s ↦ ‖X s - Y s‖ ^ 2
  have hD_cont : ContinuousOn D (Set.Icc 0 t) := ((hXc.sub hYc).norm).pow 2
  have hineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → D b - D a ≤ -(2 * ρ) * ∫ s in a..b, D s := by
    intro a b ha hab hb
    have hsub_cc : Set.Icc a b ⊆ Set.Icc 0 t := Set.Icc_subset_Icc ha hb
    have hLX_nn : 0 ≤ ∫ s in Set.Ioc a b, ⟪X s - Y s, nX s⟫_ℝ ∂LX := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc ha hb) hnX,
        ae_restrict_mem measurableSet_Ioc] with s hns hs
      exact inner_sub_nonneg_of_mem_normalCone hns (hcl s (hsub_cc (Set.Ioc_subset_Icc_self hs))).2
    have hLY_nn : 0 ≤ ∫ s in Set.Ioc a b, ⟪Y s - X s, nY s⟫_ℝ ∂LY := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc ha hb) hnY,
        ae_restrict_mem measurableSet_Ioc] with s hns hs
      exact inner_sub_nonneg_of_mem_normalCone hns (hcl s (hsub_cc (Set.Ioc_subset_Icc_self hs))).1
    have hdrift_int : ρ * ∫ s in a..b, D s ≤
        ∫ s in a..b, ⟪X s - Y s, gradient U (X s) - gradient U (Y s)⟫_ℝ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hab
        (continuousOn_const.mul (hD_cont.mono (by rw [Set.uIcc_of_le hab]; exact hsub_cc))
          ).intervalIntegrable
        (hgrad_int.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le ht]; exact hsub_cc)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_cc hdrift] with s hs
      exact StrongConvexOn.inner_gradient_sub_ge hU hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    have hid := hident a b ha hab hb
    dsimp only [D] at hid ⊢; linarith
  have hsq := le_mul_exp_of_continuousOn_integral_sub_le (by linarith : 0 ≤ 2 * ρ) ht hD_cont hineq
  have hrhs_sq : Real.exp (-(2 * ρ) * t) * ‖X 0 - Y 0‖ ^ 2 =
      (Real.exp (-ρ * t) * ‖X 0 - Y 0‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  dsimp only [D] at hsq; rw [hrhs_sq] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- **Coupled-law $W_p$ contraction via local-time synchronous coupling**:
if on a probability space `(Ω, P)` two processes `(X, Y)` satisfy
`IsLocalTimeSynchronousCoupling S U t` `P`-a.e. under a `ρ`-strongly convex potential `U` on `S`
(`0 ≤ ρ`, `1 ≤ p`, `0 ≤ t`), then
`W_p(Law(X_t), Law(Y_t)) ≤ ofReal (exp (-ρ * t)) * (∫⁻ w, ofReal (‖X_0 - Y_0‖ ^ p) ∂P) ^ p⁻¹`. -/
theorem euclideanWassersteinDist_map_pair_le_of_synchronousCoupling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} {U : EuclideanSpace ℝ (Fin d) → ℝ} {ρ p t : ℝ}
    (hU : StrongConvexOn S ρ U) (hρ : 0 ≤ ρ) (hp : 1 ≤ p) (ht : 0 ≤ t)
    {X Y nX nY : Ω → ℝ → EuclideanSpace ℝ (Fin d)} {LX LY : Ω → Measure ℝ}
    (hXt_meas : Measurable (fun w ↦ X w t)) (hYt_meas : Measurable (fun w ↦ Y w t))
    (hflow : ∀ᵐ w ∂P,
      IsLocalTimeSynchronousCoupling S U t (X w) (Y w) (nX w) (nY w) (LX w) (LY w)) :
    euclideanWassersteinDist p (P.map (fun w ↦ X w t)) (P.map (fun w ↦ Y w t)) ≤
      ENNReal.ofReal (Real.exp (-ρ * t)) *
        (∫⁻ w, ENNReal.ofReal (‖X w 0 - Y w 0‖ ^ p) ∂P) ^ p⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set c : ℝ := Real.exp (-ρ * t)
  have hc_pos : 0 < c := Real.exp_pos _
  have hpair_meas : Measurable (fun w ↦ (X w t, Y w t)) := hXt_meas.prodMk hYt_meas
  have hπt : IsEuclideanCoupling (P.map (fun w ↦ X w t)) (P.map (fun w ↦ Y w t))
      (P.map (fun w ↦ (X w t, Y w t))) :=
    ⟨⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
      by rw [Measure.map_map measurable_fst hpair_meas]; rfl,
      by rw [Measure.map_map measurable_snd hpair_meas]; rfl⟩
  refine (euclideanWassersteinDist_le_of_coupling hπt).trans ?_
  rw [lintegral_map (by fun_prop) hpair_meas]
  have hle : ∫⁻ w, ENNReal.ofReal (‖X w t - Y w t‖ ^ p) ∂P ≤
      ENNReal.ofReal (c ^ p) * ∫⁻ w, ENNReal.ofReal (‖X w 0 - Y w 0‖ ^ p) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hflow.mono fun w hw ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le p),
      ← Real.mul_rpow hc_pos.le (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
      (synchronousCoupling_norm_le_of_localTime hU hρ ht hw) hp_pos.le)
  refine (ENNReal.rpow_le_rpow hle (inv_nonneg.mpr hp_pos.le)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le),
    ← ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp_pos.le, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]

/-- **Global Markov-kernel $W_p$ contraction from `closure S` local-time synchronous coupling and
metric-projection extension**:
if `S` is nonempty, `U` is `ρ`-strongly convex on `S` (`0 ≤ ρ`), `P : ℝ → Kernel ℝ^d ℝ^d` satisfies
`P 0 = Kernel.id`, `P t (metricProj (closure S) x) = P t x` for `t > 0`, and realizes local-time
synchronous couplings on `[0, t]` (`t > 0`) for couplings of laws carried by `closure S`, then for
all measures `ν₀, ν₁` on `EuclideanSpace ℝ (Fin d)`, all `1 ≤ p`, and all `0 ≤ t`,
`W_p(P t ∘ₘ ν₀, P t ∘ₘ ν₁) ≤ ofReal (exp (-ρ * t)) * W_p(ν₀, ν₁)`. -/
theorem euclideanWassersteinDist_comp_le_of_synchronousCoupling
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_ne : S.Nonempty)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {ρ p t : ℝ}
    (hU : StrongConvexOn S ρ U) (hρ : 0 ≤ ρ) (hp : 1 ≤ p) (ht : 0 ≤ t)
    {P : ℝ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hP0 : P 0 = Kernel.id)
    (hproj : ∀ s > 0, ∀ x, P s (metricProj (closure S) x) = P s x)
    (hcoup : ∀ s > 0, ∀ {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))},
      μ₀ (closure S)ᶜ = 0 → μ₁ (closure S)ᶜ = 0 →
      ∀ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        IsEuclideanCoupling μ₀ μ₁ π →
        ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (PΩ : @Measure Ω mΩ)
          (X Y nX nY : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (LX LY : Ω → Measure ℝ),
          @IsProbabilityMeasure Ω mΩ PΩ ∧
          @Measurable Ω _ mΩ _ (fun w ↦ X w 0) ∧ @Measurable Ω _ mΩ _ (fun w ↦ Y w 0) ∧
          @Measurable Ω _ mΩ _ (fun w ↦ X w s) ∧ @Measurable Ω _ mΩ _ (fun w ↦ Y w s) ∧
          @Measure.map Ω _ mΩ _ (fun w ↦ (X w 0, Y w 0)) PΩ = π ∧
          @Measure.map Ω _ mΩ _ (fun w ↦ X w s) PΩ = P s ∘ₘ μ₀ ∧
          @Measure.map Ω _ mΩ _ (fun w ↦ Y w s) PΩ = P s ∘ₘ μ₁ ∧
          ∀ᵐ w ∂PΩ,
            IsLocalTimeSynchronousCoupling S U s (X w) (Y w) (nX w) (nY w) (LX w) (LY w))
    (ν₀ ν₁ : Measure (EuclideanSpace ℝ (Fin d))) :
    euclideanWassersteinDist p (P t ∘ₘ ν₀) (P t ∘ₘ ν₁) ≤
      ENNReal.ofReal (Real.exp (-ρ * t)) * euclideanWassersteinDist p ν₀ ν₁ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hP0]
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hc_ne0 : ENNReal.ofReal (Real.exp (-ρ * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  set pr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := metricProj (closure S)
  have hpr_lip : LipschitzWith 1 pr := lipschitzWith_one_metricProj (closure S)
  have hpr_meas : Measurable pr := hpr_lip.continuous.measurable
  have hpr_mem : ∀ x, pr x ∈ closure S :=
    metricProj_mem hS_ne.closure isClosed_closure hU.1.closure
  have hbind_pr : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), P t ∘ₘ (ν.map pr) = P t ∘ₘ ν :=
    fun ν ↦ by
      rw [Measure.bind_map hpr_meas.aemeasurable (Kernel.aemeasurable (P t))]
      exact Measure.bind_congr_right (Eventually.of_forall fun x ↦ hproj t ht_pos x)
  conv_rhs => rw [euclideanWassersteinDist_def]
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine le_iInf fun π ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hπ ↦ ?_
  have hμ₀_supp : (ν₀.map pr) (closure S)ᶜ = 0 := by
    rw [Measure.map_apply hpr_meas isClosed_closure.measurableSet.compl]
    convert measure_empty (μ := ν₀)
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hpr_mem x)
  have hμ₁_supp : (ν₁.map pr) (closure S)ᶜ = 0 := by
    rw [Measure.map_apply hpr_meas isClosed_closure.measurableSet.compl]
    convert measure_empty (μ := ν₁)
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hpr_mem x)
  have hπ_pr : IsEuclideanCoupling (ν₀.map pr) (ν₁.map pr) (π.map (Prod.map pr pr)) :=
    hπ.map hpr_meas hpr_meas
  obtain ⟨Ω, mΩ, PΩ, X, Y, nX, nY, LX, LY, hPΩ, hX0m, hY0m, hXtm, hYtm, h0π, hXt_law, hYt_law,
    hflow⟩ := hcoup t ht_pos hμ₀_supp hμ₁_supp (π.map (Prod.map pr pr)) hπ_pr
  let _ : MeasurableSpace Ω := mΩ
  have _ : IsProbabilityMeasure PΩ := hPΩ
  have hstep := euclideanWassersteinDist_map_pair_le_of_synchronousCoupling
    hU hρ hp ht_pos.le hXtm hYtm hflow
  rw [hXt_law, hYt_law, hbind_pr ν₀, hbind_pr ν₁] at hstep
  refine hstep.trans ?_
  gcongr
  have hinit : ∫⁻ w, ENNReal.ofReal (‖X w 0 - Y w 0‖ ^ p) ∂PΩ =
      ∫⁻ q, ENNReal.ofReal (‖pr q.1 - pr q.2‖ ^ p) ∂π := by
    rw [← lintegral_map (f := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖q.1 - q.2‖ ^ p)) (by fun_prop) (hX0m.prodMk hY0m),
      h0π, lintegral_map (by fun_prop) (hpr_meas.prodMap hpr_meas)]
    rfl
  rw [hinit]
  refine lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le)
  simpa [dist_eq_norm] using hpr_lip.dist_le_mul q.1 q.2

end SynchronousCoupling

end ProbabilityTheory

end PaperLib
