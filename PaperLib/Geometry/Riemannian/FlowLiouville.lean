/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.Calculus.FDeriv.Integral
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Liouville Theorem for Time-Dependent Flows on Closed Riemannian Manifolds

Let `(M, g)` be a closed smooth (`C^∞`) Hausdorff second-countable Riemannian manifold without
boundary, with Riemannian volume measure `riemannianVolume I M`, and let `X : ℝ → Π x, T_x M`
be a jointly `C²` time-dependent vector field on `M`. Because `M` is compact, the suspension of `X`
is complete (`isCompleteVectorField_timeDependentSuspensionField_of_compact`), so the maximal
time-dependent flow `Φ_{s, t} := timeDependentFlowOf X s t` is globally defined as a `C²`
diffeomorphism for every pair of times `(s, t)`.

Defining the Liouville Jacobian weight
`flowJacobian I X s t y := Real.exp (-∫ τ in s..t, divergence I (X τ) (Φ_{t, τ} y))`,
this module establishes the finite-time change-of-variables and weighted pushforward formulas for
Riemannian volume on `M`:
1. **Smooth test uniqueness**: finite Borel measures on `M` with equal integrals on all `C^∞` test
   functions agree (`eq_of_forall_contMDiff_integral_eq`).
2. **Eulerian transport identity & Liouville theorem**: for all `s, t : ℝ`,
   `(riemannianVolume I M).map (Φ_{s, t}) =`
   `(riemannianVolume I M).withDensity (ENNReal.ofReal ∘ flowJacobian I X s t)`
   and its backward counterpart.
3. **Integral & `L²` unitary invariance**: change-of-variables identities for `lintegral`,
   Bochner `integral`, divergence-free `MeasurePreserving` flows, and preservation of the
   `L²(riemannianVolume I M)` norm and inner product by the unitary Koopman evolution
   `f ↦ √(flowJacobian I X s t) * (f ∘ Φ_{t, s})`.
4. **Non-vacuity & sharpness witnesses**: on the round unit circle `S¹ ⊂ ℝ²`, the unit rotation
   field is divergence-free and generates a measure-preserving flow, whereas the coordinate height
   gradient field has nonvanishing divergence, non-constant `flowJacobian`, and fails to preserve
   `riemannianVolume` at `t = 1`.

## Main declarations

* `MeasureTheory.eq_of_forall_contMDiff_integral_eq`: equality of finite Borel measures on a compact
  smooth manifold with equal integrals on all smooth functions.
* `MeasureTheory.isCompleteVectorField_timeDependentSuspensionField_of_compact`: completeness of
  the suspension of any `C¹` time-dependent vector field on a compact manifold.
* `MeasureTheory.flowJacobian`, `MeasureTheory.flowJacobian_def`, `MeasureTheory.flowJacobian_self`,
  `MeasureTheory.flowJacobian_pos`, `MeasureTheory.flowJacobian_ne_zero`,
  `MeasureTheory.flowJacobian_eq_one_of_divergence_eq_zero`,
  `MeasureTheory.contMDiff_divergence_prod`, `MeasureTheory.contMDiff_flowJacobian`,
  `MeasureTheory.continuous_flowJacobian`, `MeasureTheory.flowJacobian_trans`,
  `MeasureTheory.flowJacobian_symm`: the Liouville Jacobian weight, its regularity, and its cocycle
  API.
* `MeasureTheory.map_timeDependentFlowOf_withDensity_flowJacobian`,
  `MeasureTheory.map_timeDependentFlowOf_riemannianVolume`,
  `MeasureTheory.measurePreserving_timeDependentFlowOf_of_divergence_eq_zero`: measure-level
  Liouville theorem.
* `MeasureTheory.lintegral_timeDependentFlowOf_mul_flowJacobian`,
  `MeasureTheory.integral_timeDependentFlowOf_mul_flowJacobian`,
  `MeasureTheory.integral_comp_timeDependentFlowOf`,
  `MeasureTheory.eLpNorm_two_comp_timeDependentFlowOf_mul_sqrt_flowJacobian`,
  `MeasureTheory.integral_mul_comp_timeDependentFlowOf_mul_flowJacobian`: integral and `L²`
  unitary change-of-variables laws.
* `MeasureTheory.circleFlowLiouville_divergence_zero_witness`,
  `MeasureTheory.circleFlowLiouville_nonDivFree_sharpness_witness`: positive and negative/sharpness
  witnesses on the round unit circle `S¹ ⊂ ℝ²`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set
open TauCeti TauCeti.Manifold
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Smooth test uniqueness & completeness on compact manifolds -/

section SmoothExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Two finite Borel measures on a compact smooth Hausdorff manifold agree if they assign equal
integrals to all `C^∞` scalar functions. -/
theorem eq_of_forall_contMDiff_integral_eq {μ ν : Measure M}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  let instMetrizable : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hex : ∀ k : ℕ, ∃ g : C^((⊤ : ℕ∞))⟮I, M; 𝓘(ℝ), ℝ⟯,
      ∀ x, dist (g x) (f x) < (1 : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨g, hg, -⟩ := f.continuous.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const
      (fun _ ↦ by positivity : ∀ _ : M, (0 : ℝ) < 1 / ((k : ℝ) + 1))
    exact ⟨g, hg⟩
  choose g hg using hex
  have htend (ρ : Measure M) [IsFiniteMeasure ρ] :
      Tendsto (fun k : ℕ ↦ ∫ x, g k x ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖ + 1)
      (fun k ↦ (g k).contMDiff.continuous.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      have hdist : ‖g k x - f x‖ ≤ 1 :=
        (Real.dist_eq (g k x) (f x) ▸ (hg k x).le).trans hk1
      calc ‖g k x‖ = ‖(g k x - f x) + f x‖ := by ring_nf
        _ ≤ ‖g k x - f x‖ + ‖f x‖ := norm_add_le _ _
        _ ≤ 1 + ‖f‖ := add_le_add hdist (f.norm_coe_le_norm x)
        _ = ‖f‖ + 1 := add_comm _ _
    · exact tendsto_iff_dist_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hg k x).le)
          tendsto_one_div_add_atTop_nhds_zero_nat
  have heq_seq : (fun k : ℕ ↦ ∫ x, g k x ∂μ) = (fun k : ℕ ↦ ∫ x, g k x ∂ν) :=
    funext fun k ↦ h (g k) (by simpa using (g k).contMDiff)
  have hμ := htend μ
  rw [heq_seq] at hμ
  exact tendsto_nhds_unique hμ (htend ν)

end SmoothExt

section SuspensionCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- Every jointly `C¹` time-dependent vector field on a compact boundaryless manifold has a
complete suspension. -/
theorem isCompleteVectorField_timeDependentSuspensionField_of_compact
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    IsCompleteVectorField (timeDependentSuspensionField X) :=
  isCompleteVectorField_timeDependentSuspensionField hX isCompact_univ
    fun _ _ hy ↦ False.elim (hy (mem_univ _))

end SuspensionCompleteness

/-! ### Section 2: Joint regularity of divergence and the Liouville Jacobian -/

section FlowJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The **Liouville Jacobian weight** of a time-dependent vector field `X` between times `s` and
`t`: `J_{s, t}(y) = exp (-∫ τ in s..t, div X_τ (Φ_{t, τ}(y)))`. -/
def flowJacobian (X : ℝ → (x : M) → TangentSpace I x) (s t : ℝ) (y : M) : ℝ :=
  Real.exp (-∫ τ in s..t, divergence I (X τ) (timeDependentFlowOf (I := I) X t τ y))

/-- Definitional unfolding of `flowJacobian`. -/
theorem flowJacobian_def (X : ℝ → (x : M) → TangentSpace I x) (s t : ℝ) (y : M) :
    flowJacobian I X s t y =
      Real.exp (-∫ τ in s..t, divergence I (X τ) (timeDependentFlowOf (I := I) X t τ y)) := by
  rfl

@[simp]
theorem flowJacobian_self (X : ℝ → (x : M) → TangentSpace I x) (s : ℝ) (y : M) :
    flowJacobian I X s s y = 1 := by
  simp [flowJacobian]

theorem flowJacobian_pos (X : ℝ → (x : M) → TangentSpace I x) (s t : ℝ) (y : M) :
    0 < flowJacobian I X s t y :=
  Real.exp_pos _

theorem flowJacobian_ne_zero (X : ℝ → (x : M) → TangentSpace I x) (s t : ℝ) (y : M) :
    flowJacobian I X s t y ≠ 0 :=
  (flowJacobian_pos X s t y).ne'

theorem flowJacobian_eq_one_of_divergence_eq_zero (X : ℝ → (x : M) → TangentSpace I x)
    (hdiv : ∀ τ x, divergence I (X τ) x = 0) (s t : ℝ) (y : M) :
    flowJacobian I X s t y = 1 := by
  simp [flowJacobian, hdiv]

/-! #### Joint `C¹` regularity of `(τ, x) ↦ divergence I (X τ) x` and `flowJacobian` -/

section RegularityHelpers

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma continuous_timeDependentFlowOf_slice [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (a b : ℝ) :
    Continuous (timeDependentFlowOf (I := I) X a b) := by
  have _ : IsManifold I ((1 : ℕ∞) : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  exact (contMDiff_timeDependentFlowOf hcomp (le_rfl) hX1).continuous.comp
    ((continuous_const (y := (a, b))).prodMk continuous_id)

/-- Joint `C¹` regularity of `(τ, x) ↦ divergence I (X τ) x` for a jointly `C²` time-dependent
vector field `X` on a `C³` manifold with a `C²` Riemannian metric. -/
theorem contMDiff_divergence_prod [IsManifold I 3 M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
      (fun p : ℝ × M ↦ divergence I (X p.1) p.2) := by
  intro ⟨τ₀, α⟩
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  let W : Set (ℝ × M) := univ ×ˢ e.baseSet
  have hW : IsOpen W := isOpen_univ.prod e.open_baseSet
  have hpW : (τ₀, α) ∈ W := ⟨mem_univ _, mem_baseSet_trivializationAt E (TangentSpace I) α⟩
  have _ : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have _ : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have _ : IsManifold I ((2 : ℕ∞ω) + 1) M := by norm_num; infer_instance
  have _ : IsContMDiffRiemannianBundle I (1 + 1) E (fun x : M ↦ TangentSpace I x) := by
    norm_num; infer_instance
  let _ : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hsec : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) 2
      (fun q : ℝ × M ↦ (e ⟨q.2, X q.1 q.2⟩).2) W := by
    intro q hq
    have hmem : (⟨q.2, X q.1 q.2⟩ : TangentBundle I M) ∈ e.source := by
      rw [e.mem_source]; exact hq.2
    have hcomp := ((e.contMDiffOn (n := 2) _ hmem).contMDiffAt
      (e.open_source.mem_nhds hmem)).comp q (hX q)
    exact (((contMDiffAt_prod_iff _).1 hcomp).2).contMDiffWithinAt
  have hcoeff (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2
        (fun q : ℝ × M ↦ e.localFrameCoeff I b i q.2 (X q.1 q.2)) W := by
    let l : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
    have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2
        (fun q : ℝ × M ↦ l (e ⟨q.2, X q.1 q.2⟩).2) W :=
      l.contDiff.contMDiff.comp_contMDiffOn hsec
    refine hl.congr fun q hq ↦ ?_
    rw [e.localFrameCoeff_eq_coeff (s := X q.1) hq.2]
    rfl
  have hframe (k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 2
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (chartLocalFrame (I := I) α k q.2)) W :=
    (contMDiffOn_chartLocalFrame (I := I) (n := 2) α k).comp contMDiffOn_snd fun _ hq ↦ hq.2
  have hterm1 (k : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
        (fun q : ℝ × M ↦ mvfderiv I (fun z ↦ e.localFrameCoeff I b k z (X q.1 z)) q.2
          (chartLocalFrame (I := I) α k q.2)) W :=
    (hcoeff k).contMDiffOn_mvfderiv_snd_apply hW ((hframe k).of_le (by norm_num)) (by norm_num)
  have hchris (k j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
        (fun q : ℝ × M ↦ christoffelSymbol I b e
          (CovariantDerivative.leviCivitaConnection I M) k j k q.2) W :=
    (CovariantDerivative.contMDiffOn_christoffelSymbol_leviCivitaConnection
      (I := I) (M := M) b (e := e) (n := 1) (m := 3) (k := 2)
      (by norm_num) (by norm_num) k j k).comp contMDiffOn_snd fun _ hq ↦ hq.2
  have hsum : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
      (fun q : ℝ × M ↦ ∑ k,
        (mvfderiv I (fun z ↦ e.localFrameCoeff I b k z (X q.1 z)) q.2
            (chartLocalFrame (I := I) α k q.2) +
          ∑ j, e.localFrameCoeff I b j q.2 (X q.1 q.2) *
            christoffelSymbol I b e
              (CovariantDerivative.leviCivitaConnection I M) k j k q.2)) W :=
    contMDiffOn_finsetSum fun k _ ↦ (hterm1 k).add <| contMDiffOn_finsetSum fun j _ ↦
      ((hcoeff j).of_le (by norm_num)).mul (hchris k j)
  refine (hsum.congr fun q hq ↦ ?_).contMDiffAt (hW.mem_nhds hpW)
  have hXq : MDiffAt (T% (X q.1)) q.2 :=
    ((hX.comp (contMDiff_const.prodMk contMDiff_id)) q.2).mdifferentiableAt (by norm_num)
  exact divergence_eq_sum_christoffelSymbol (I := I) α hq.2 hXq

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma isOpen_extChartAt_target_of_bm [BoundarylessManifold I M] [IsManifold I ∞ M]
    (p : M) : IsOpen (extChartAt I p).target :=
  isOpen_iff_mem_nhds.mpr fun z hz ↦ by
    have hy : (extChartAt I p).symm z ∈ (chartAt H p).source := by
      simpa only [extChartAt_source] using (extChartAt I p).map_target hz
    rw [← (extChartAt I p).right_inv hz]
    exact mem_interior_iff_mem_nhds.mp <|
      (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas H p) hy).mp BoundarylessManifold.isInteriorPoint

/-- Joint `C¹` regularity of `(t, y) ↦ flowJacobian I X s t y` for a jointly `C²` time-dependent
vector field `X` on a closed smooth Riemannian manifold. -/
theorem contMDiff_flowJacobian [BoundarylessManifold I M] [T2Space M]
    [IsManifold I ∞ M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
      (fun q : ℝ × M ↦ flowJacobian I X s q.1 q.2) := by
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  have hflow : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I 2
      (fun p : (ℝ × ℝ) × M ↦ timeDependentFlowOf (I := I) X p.1.1 p.1.2 p.2) :=
    contMDiff_timeDependentFlowOf hcomp (by norm_num) hX
  have hdiv : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
      (fun p : ℝ × M ↦ divergence I (X p.1) p.2) := contMDiff_divergence_prod hX
  intro ⟨t₀, y₀⟩
  let e := extChartAt I y₀
  let K : Set ℝ := Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  let Φ_fun : (ℝ × M) × ℝ → ℝ := fun ⟨⟨t, y⟩, u⟩ ↦
    (t - s) * divergence I (X (s + (t - s) * u))
      (timeDependentFlowOf (I := I) X t (s + (t - s) * u) y)
  have hΦ : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 Φ_fun := by
    have hτ2 : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
        (fun p : (ℝ × M) × ℝ ↦ s + (p.1.1 - s) * p.2) :=
      contMDiff_const.add (((contMDiff_fst.comp contMDiff_fst).sub contMDiff_const).mul
        contMDiff_snd)
    have hpt : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) I 2
        (fun p : (ℝ × M) × ℝ ↦
          timeDependentFlowOf (I := I) X p.1.1 (s + (p.1.1 - s) * p.2) p.1.2) :=
      hflow.comp (((contMDiff_fst.comp contMDiff_fst).prodMk hτ2).prodMk
        (contMDiff_snd.comp contMDiff_fst))
    have hsub : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1
        (fun p : (ℝ × M) × ℝ ↦
          divergence I (X (s + (p.1.1 - s) * p.2))
            (timeDependentFlowOf (I := I) X p.1.1 (s + (p.1.1 - s) * p.2) p.1.2)) :=
      hdiv.comp ((hτ2.of_le (by norm_num)).prodMk (hpt.of_le (by norm_num)))
    exact (((contMDiff_fst.comp contMDiff_fst).sub contMDiff_const).mul hsub)
  let U : Set (ℝ × E) := univ ×ˢ e.target
  have hU : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target_of_bm (I := I) y₀)
  let F_chart : ℝ × E → ℝ → ℝ := fun q u ↦ Φ_fun ((q.1, e.symm q.2), u)
  have hF_chart : ContDiffOn ℝ 1 F_chart.uncurry (U ×ˢ K) := by
    have hmap : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ))
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 1
        (fun p : (ℝ × E) × ℝ ↦ ((p.1.1, e.symm p.1.2), p.2)) (U ×ˢ K) := by
      have he_symm : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target :=
        (contMDiffOn_extChartAt_symm (n := 1) y₀).mono subset_rfl
      have hfst : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
          (fun p : (ℝ × E) × ℝ ↦ p.1.1) (U ×ˢ K) :=
        contMDiff_fst.comp_contMDiffOn contMDiffOn_fst
      have hsnd : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)) I 1
          (fun p : (ℝ × E) × ℝ ↦ e.symm p.1.2) (U ×ˢ K) :=
        he_symm.comp (contMDiff_snd.comp_contMDiffOn contMDiffOn_fst)
          (fun _ hp ↦ hp.1.2)
      exact (hfst.prodMk hsnd).prodMk contMDiffOn_snd
    have hcmd : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ) 1 F_chart.uncurry (U ×ˢ K) := by
      rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod,
        ← chartedSpaceSelf_prod, ← chartedSpaceSelf_prod]
      exact hΦ.comp_contMDiffOn hmap
    exact contMDiffOn_iff_contDiffOn.1 hcmd
  have hI_chart : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ ∫ u in Ioc (0 : ℝ) 1, F_chart q u) U :=
    hF_chart.parametric_integral hU hK Ioc_subset_Icc_self (by simp)
  have hI_mfd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
      (fun q : ℝ × M ↦ ∫ u in Ioc (0 : ℝ) 1, F_chart (q.1, e q.2) u) (univ ×ˢ e.source) := by
    have he_on : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1
        (fun q : ℝ × M ↦ (q.1, e q.2)) (univ ×ˢ e.source) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt (I := I) (x := y₀) (n := 1)).comp
        contMDiffOn_snd fun _ hq ↦ by simpa [e, extChartAt_source] using hq.2)
    have hmaps : MapsTo (fun q : ℝ × M ↦ (q.1, e q.2)) (univ ×ˢ e.source) U := fun q hq ↦
      ⟨mem_univ _, e.map_source hq.2⟩
    have hI_m : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1
        (fun q : ℝ × E ↦ ∫ u in Ioc (0 : ℝ) 1, F_chart q u) U := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contMDiffOn_iff_contDiffOn.2 hI_chart
    exact hI_m.comp he_on hmaps
  have hopen_src : IsOpen (univ ×ˢ e.source : Set (ℝ × M)) :=
    isOpen_univ.prod (isOpen_extChartAt_source y₀)
  have heq : Set.EqOn (fun q : ℝ × M ↦ flowJacobian I X s q.1 q.2)
      (fun q : ℝ × M ↦ Real.exp (-∫ u in Ioc (0 : ℝ) 1, F_chart (q.1, e q.2) u))
      (univ ×ˢ e.source) := by
    intro ⟨t, y⟩ hy
    have hy_src : e.symm (e y) = y := e.left_inv hy.2
    have hsub : (∫ u in Ioc (0 : ℝ) 1, F_chart (t, e y) u) =
        ∫ τ in s..t, divergence I (X τ) (timeDependentFlowOf (I := I) X t τ y) := by
      simp only [F_chart, Φ_fun, hy_src]
      rw [← intervalIntegral.integral_of_le (zero_le_one' ℝ), intervalIntegral.integral_const_mul,
        ← smul_eq_mul, show (fun u : ℝ ↦ divergence I (X (s + (t - s) * u))
          (timeDependentFlowOf (I := I) X t (s + (t - s) * u) y)) =
          fun u : ℝ ↦ divergence I (X ((t - s) * u + s))
            (timeDependentFlowOf (I := I) X t ((t - s) * u + s) y) from
          funext fun u ↦ by simp [add_comm s],
        intervalIntegral.smul_integral_comp_mul_add (fun τ ↦
          divergence I (X τ) (timeDependentFlowOf (I := I) X t τ y)) (t - s) s]
      simp
    dsimp only [flowJacobian]
    rw [hsub]
  have hexp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1
      (fun q : ℝ × M ↦ Real.exp (-∫ u in Ioc (0 : ℝ) 1, F_chart (q.1, e q.2) u))
      (univ ×ˢ e.source) :=
    (Real.contDiff_exp.comp contDiff_neg).contMDiff.comp_contMDiffOn hI_mfd
  exact (hexp.congr fun q hq ↦ heq hq).contMDiffAt
    (hopen_src.mem_nhds ⟨mem_univ _, mem_extChartAt_source y₀⟩)

private theorem hasDerivAt_integral_divergence_flow [BoundarylessManifold I M] [T2Space M]
    [IsManifold I ∞ M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) (x : M) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ τ in s..u, divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x))
      (divergence I (X t) (timeDependentFlowOf (I := I) X s t x)) t := by
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  have hcont : Continuous
      (fun τ : ℝ ↦ divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x)) :=
    (contMDiff_divergence_prod hX).continuous.comp
      (continuous_id.prodMk ((contMDiff_timeDependentFlowOf hcomp (by norm_num) hX).continuous.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  exact (intervalIntegral.integral_hasStrictDerivAt_right
    (hcont.intervalIntegrable s t) (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt).hasDerivAt

end RegularityHelpers

section JacobianCocycle

variable [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- Multiplicative cocycle law for `flowJacobian`:
`J_{r, t}(z) = J_{r, s}(Φ_{t, s}(z)) * J_{s, t}(z)`. -/
theorem flowJacobian_trans {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (r s t : ℝ) (z : M) :
    flowJacobian I X r t z =
      flowJacobian I X r s (timeDependentFlowOf (I := I) X t s z) * flowJacobian I X s t z := by
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  have hflow_eq : ∀ τ : ℝ,
      timeDependentFlowOf (I := I) X s τ (timeDependentFlowOf (I := I) X t s z) =
        timeDependentFlowOf (I := I) X t τ z := fun τ ↦
    timeDependentFlowOf_trans hcomp hX1 t s τ z
  have hcont : Continuous
      (fun τ : ℝ ↦ divergence I (X τ) (timeDependentFlowOf (I := I) X t τ z)) :=
    (contMDiff_divergence_prod hX).continuous.comp
      (continuous_id.prodMk ((contMDiff_timeDependentFlowOf hcomp (by norm_num) hX).continuous.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) r s) (hcont.intervalIntegrable (μ := volume) s t)
  simp only [flowJacobian, hflow_eq, ← Real.exp_add]
  congr 1
  linarith

/-- Inversion law for `flowJacobian`:
`J_{s, t}(Φ_{s, t}(x)) * J_{t, s}(x) = 1`. -/
theorem flowJacobian_symm {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) (x : M) :
    flowJacobian I X s t (timeDependentFlowOf (I := I) X s t x) * flowJacobian I X t s x = 1 := by
  have h := flowJacobian_trans hX s t s x
  rw [flowJacobian_self] at h
  exact h.symm

end JacobianCocycle

end FlowJacobian

/-! ### Section 3: Eulerian transport PDE and the Liouville theorem -/

section LiouvilleTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- Spatial continuity of `y ↦ flowJacobian I X s t y` for fixed times `s, t`. -/
theorem continuous_flowJacobian {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) :
    Continuous (fun y ↦ flowJacobian I X s t y) :=
  (contMDiff_flowJacobian hX s).continuous.comp (continuous_const.prodMk continuous_id)

private theorem eulerian_transport_pde {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {ψ₀ : M → ℝ} (hψ₀ : ContMDiff I 𝓘(ℝ) ∞ ψ₀) (s t : ℝ) (y : M) :
    let ρ : ℝ → M → ℝ := fun u z ↦
      ψ₀ (timeDependentFlowOf (I := I) X u s z) * flowJacobian I X s u z
    deriv (fun u ↦ ρ u y) t + mvfderiv I (ρ t) y (X t y) +
      divergence I (X t) y * ρ t y = 0 := by
  intro ρ
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  have hflow_c1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1
      (fun q : ℝ × M ↦ timeDependentFlowOf (I := I) X q.1 s q.2) :=
    (contMDiff_timeDependentFlowOf hcomp (by norm_num) hX1).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hρ_c1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ρ) :=
    ((hψ₀.of_le (by simp)).comp hflow_c1).mul (contMDiff_flowJacobian hX s)
  obtain ⟨x, rfl⟩ : ∃ x : M, timeDependentFlowOf (I := I) X s t x = y :=
    ⟨timeDependentFlowOf (I := I) X t s y, by
      rw [timeDependentFlowOf_trans hcomp hX1 t s t y, timeDependentFlowOf_self]⟩
  let y' : M := timeDependentFlowOf (I := I) X s t x
  have hcurve_eq : ∀ u : ℝ,
      ρ u (timeDependentFlowOf (I := I) X s u x) =
        ψ₀ x * Real.exp (-∫ τ in s..u,
          divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x)) := fun u ↦ by
    dsimp only [ρ]
    have hback : timeDependentFlowOf (I := I) X u s (timeDependentFlowOf (I := I) X s u x) = x := by
      rw [timeDependentFlowOf_trans hcomp hX1 s u s x, timeDependentFlowOf_self]
    have hback' (τ : ℝ) :
        timeDependentFlowOf (I := I) X u τ (timeDependentFlowOf (I := I) X s u x) =
          timeDependentFlowOf (I := I) X s τ x :=
      timeDependentFlowOf_trans hcomp hX1 s u τ x
    simp_rw [hback, flowJacobian, hback']
  have hderiv_rhs : HasDerivAt
      (fun u : ℝ ↦ ψ₀ x * Real.exp (-∫ τ in s..u,
        divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x)))
      (-(divergence I (X t) y' * ρ t y')) t := by
    have hi := hasDerivAt_integral_divergence_flow hX s t x
    have hexp := hi.neg.exp.const_mul (ψ₀ x)
    refine hexp.congr_deriv ?_
    have hρ_val : ρ t y' = ψ₀ x * Real.exp (-∫ τ in s..t,
        divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x)) := hcurve_eq t
    dsimp only [Pi.neg_apply]
    rw [hρ_val]
    change ψ₀ x * (Real.exp (-∫ τ in s..t,
        divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x)) *
      -divergence I (X t) y') = _
    ring
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I)
      (fun u : ℝ ↦ (u, timeDependentFlowOf (I := I) X s u x)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), X t y')) := by
    have hid : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) := by
      refine (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_
      change r = r * 1
      ring
    have hfl := hasMFDerivAt_timeDependentFlowOf (s := s) (t := t) (x := x) hX1
      (by rw [timeDependentFlowDomain_eq_univ hcomp]; exact mem_univ ((s, t), x))
    refine (hid.prodMk hfl).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    exact Prod.ext rfl rfl
  have hρ_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (Function.uncurry ρ) (t, y') :=
    (hρ_c1 (t, y')).mdifferentiableAt (by norm_num)
  have hderiv_lhs : HasDerivAt (fun u : ℝ ↦ ρ u (timeDependentFlowOf (I := I) X s u x))
      (deriv (fun u ↦ ρ u y') t + mvfderiv I (ρ t) y' (X t y')) t := by
    have hcomp_d := hasDerivAt_comp_curve (g := Function.uncurry ρ)
      (γ := fun u : ℝ ↦ (u, timeDependentFlowOf (I := I) X s u x)) hρ_md hγ
    simp only [Function.comp_def, Function.uncurry_apply_pair] at hcomp_d
    refine hcomp_d.congr_deriv ?_
    let v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, y') := ((1 : ℝ), X t y')
    let v1 : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, y') := ((1 : ℝ), (0 : TangentSpace I y'))
    let v2 : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, y') := ((0 : ℝ), X t y')
    have hv : v = v1 + v2 := Prod.ext
      (show (1 : ℝ) = (1 : ℝ) + 0 by simp)
      (show X t y' = (0 : TangentSpace I y') + X t y' by simp)
    have hsplit : mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (t, y') v =
        mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (t, y') v1 +
          mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (t, y') v2 := by
      rw [hv, map_add]
    change mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (t, y') v = _
    rw [hsplit]
    have ht_part : mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (t, y') v1 =
        deriv (fun u ↦ ρ u y') t := by
      have hslice : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u ↦ (u, y')) t :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have h1 := mvfderiv_comp_apply_of_eq (g := Function.uncurry ρ) t hρ_md hslice rfl
        ((NormedSpace.fromTangentSpace t).symm 1)
      have h1' : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u ↦ (u, y')) t
          ((NormedSpace.fromTangentSpace t).symm 1) = v1 := by
        rw [mfderiv_prod_left]
        rfl
      rw [h1', show (Function.uncurry ρ ∘ fun u ↦ (u, y')) = fun u ↦ ρ u y' from rfl,
        mvfderiv_eq_fderiv] at h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_eq_smul_deriv, one_smul] at h1
      exact h1.symm
    have hy_part : mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (t, y') v2 =
        mvfderiv I (ρ t) y' (X t y') := by
      have h := congrArg (· (X t y')) (TauCeti.mvfderiv_curry_right t y' hρ_md)
      exact h.symm
    rw [ht_part, hy_part]
  have heq_funs : (fun u : ℝ ↦ ρ u (timeDependentFlowOf (I := I) X s u x)) =
      fun u : ℝ ↦ ψ₀ x * Real.exp (-∫ τ in s..u,
        divergence I (X τ) (timeDependentFlowOf (I := I) X s τ x)) :=
    funext hcurve_eq
  rw [heq_funs] at hderiv_lhs
  have huniq := hderiv_lhs.unique hderiv_rhs
  linarith

variable [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem integral_divergence_eq_zero_of_bm {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiff I I.tangent 1 (T% Y)) :
    ∫ x, divergence I Y x ∂riemannianVolume I M = 0 := by
  classical
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  have _ : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hchart (α : M) {Z : (x : M) → TangentSpace I x} (hZ : ContMDiff I I.tangent 1 (T% Z))
      (hZs : tsupport (α := E) Z ⊆ (chartAt H α).source) :
      ∫ x, divergence I Z x ∂riemannianVolume I M = 0 := by
    have hK : IsCompact (tsupport (α := E) Z) := (isClosed_tsupport _).isCompact
    have hKs' : tsupport (α := E) Z ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
    have hKc := hK.image_of_continuousOn ((continuousOn_extChartAt α).mono hKs')
    have himage := ((extChartAt I α).mapsTo.mono_left hKs').image_subset
    have hopen : IsOpen (extChartAt I α).target := isOpen_extChartAt_target_of_bm (I := I) α
    let flux (k : Fin (Module.finrank ℝ E)) : E → ℝ := (extChartAt I α).target.indicator fun z ↦
      chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
        (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k
          ((extChartAt I α).symm z) (Z ((extChartAt I α).symm z))
    have hcoeff (k : Fin (Module.finrank ℝ E)) : ContMDiffOn I 𝓘(ℝ) 1
        (fun y ↦ chartVolumeDensity (I := I) α y *
          (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
            (Z y)) (chartAt H α).source := by
      have hs : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source := by simp
      have h1 := contMDiffOn_chartVolumeDensity (I := I) (n := 1) α
      have h2 := contMDiffOn_baseSet_localFrameCoeff (I := I)
        (e := trivializationAt E (TangentSpace I) α) (Module.finBasis ℝ E) (k := 1)
        hZ.contMDiffOn k
      rw [hs] at h1 h2
      exact h1.mul h2
    have hflux0 (k : Fin (Module.finrank ℝ E)) {z : E}
        (hz : z ∉ extChartAt I α '' tsupport (α := E) Z) : flux k z = 0 := by
      by_cases ht : z ∈ (extChartAt I α).target
      · have hZ0 : Z ((extChartAt I α).symm z) = 0 :=
          image_eq_zero_of_notMem_tsupport (α := E) fun h ↦
            hz ⟨_, h, (extChartAt I α).right_inv ht⟩
        simp only [flux, indicator_of_mem ht, hZ0, map_zero, mul_zero]
      · exact indicator_of_notMem ht _
    have hflux_ev (k : Fin (Module.finrank ℝ E)) {z : E}
        (hz : z ∉ extChartAt I α '' tsupport (α := E) Z) : flux k =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hz) fun _ h ↦ hflux0 k h
    have hflux (k : Fin (Module.finrank ℝ E)) : ContDiff ℝ 1 (flux k) := by
      have hon : ContDiffOn ℝ 1 (flux k) (extChartAt I α).target := by
        have h := (hcoeff k).comp (contMDiffOn_extChartAt_symm (n := 1) α) fun z hz ↦ by
          rw [mem_preimage, ← extChartAt_source (I := I)]; exact (extChartAt I α).map_target hz
        exact (contMDiffOn_iff_contDiffOn.1 h).congr fun z hz ↦ indicator_of_mem hz _
      refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
      by_cases hz : z ∈ (extChartAt I α).target
      · exact hon.contDiffAt (hopen.mem_nhds hz)
      · exact contDiffAt_const.congr_of_eventuallyEq (hflux_ev k fun h ↦ hz (himage h))
    have hfluxc (k : Fin (Module.finrank ℝ E)) : HasCompactSupport (flux k) :=
      HasCompactSupport.intro hKc fun _ hz ↦ hflux0 k hz
    have hsum_fd {z : E} (hz : z ∈ (extChartAt I α).target) :
        ∑ k, fderiv ℝ (flux k) z (Module.finBasis ℝ E k) =
          chartVolumeDensity (I := I) α ((extChartAt I α).symm z) *
            divergence I Z ((extChartAt I α).symm z) := by
      have hy : (extChartAt I α).symm z ∈ (chartAt H α).source := by
        rw [← extChartAt_source (I := I)]; exact (extChartAt I α).map_target hz
      rw [chartVolumeDensity_mul_divergence α (by simpa using hy)
        ((hZ _).mdifferentiableAt one_ne_zero)]
      have hsub := extChartAt_target_subset_range (I := I) α
      have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm z :=
        (mdifferentiableWithinAt_extChartAt_symm (I := I) hz).mdifferentiableAt
          (Filter.mem_of_superset (hopen.mem_nhds hz) hsub)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcf := ((hcoeff k).contMDiffAt
        ((chartAt H α).open_source.mem_nhds hy)).mdifferentiableAt one_ne_zero
      have hcomp := mvfderiv_comp_apply_of_eq (g := _) z hcf hsymm rfl (Module.finBasis ℝ E k)
      rw [mvfderiv_eq_fderiv] at hcomp
      have h : flux k =ᶠ[𝓝 z]
          (fun y ↦ chartVolumeDensity (I := I) α y *
            (trivializationAt E (TangentSpace I) α).localFrameCoeff I (Module.finBasis ℝ E) k y
              (Z y)) ∘ (extChartAt I α).symm :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) fun z' hz' ↦ indicator_of_mem hz' _
      rw [h.fderiv_eq, chartLocalFrame_eq_symmL, TangentBundle.symmL_trivializationAt hy,
        (extChartAt I α).right_inv hz,
        mfderivWithin_eq_mfderiv ((hopen.uniqueMDiffOn z hz).mono hsub) hsymm]
      exact hcomp
    have hint (k : Fin (Module.finrank ℝ E)) :
        Integrable (fun z ↦ fderiv ℝ (flux k) z (Module.finBasis ℝ E k))
          (Module.finBasis ℝ E).addHaar :=
      ((hflux k).continuous_fderiv one_ne_zero).clm_apply continuous_const
        |>.integrable_of_hasCompactSupport ((hfluxc k).fderiv_apply ℝ _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (chartAt H α).source) fun x hx ↦
        divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hZs h),
      setIntegral_riemannianVolume_of_subset subset_rfl (chartAt H α).open_source.measurableSet,
      ← extChartAt_source (I := I), (extChartAt I α).image_source_eq_target]
    simp_rw [smul_eq_mul]
    rw [setIntegral_congr_fun hopen.measurableSet fun z hz ↦ (hsum_fd hz).symm,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [(hflux_ev k fun h ↦ hz (himage h)).fderiv_eq]; simp,
      integral_finsetSum _ fun k _ ↦ hint k]
    exact Finset.sum_eq_zero fun k _ ↦ integral_apply_eq_zero_of_hasFDerivAt_off_countable
      countable_empty (hflux k).continuous (hfluxc k)
      (fun z _ ↦ ((hflux k).differentiable one_ne_zero z).hasFDerivAt) _
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  have hc : IsCompact (tsupport (α := E) Y) := (isClosed_tsupport _).isCompact
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hc
  set s := hfin.toFinset
  have hsum (x : M) : Y x = ∑ i ∈ s, ρ i x • Y x := by
    by_cases hx : Y x = 0
    · simp [hx]
    · have hs : ρ.finsupport x ⊆ s := fun i hi ↦
        hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i)
          (by simpa only [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support] using hi),
          subset_tsupport (α := E) Y hx⟩
      rw [← Finset.sum_smul, ρ.sum_finsupport' x (mem_univ x) hs, one_smul]
  have hYi (i : M) : ContMDiff I I.tangent 1 (T% (fun x ↦ ρ i x • Y x)) :=
    ((ρ i).contMDiff.of_le (by simp)).smul_section hY
  have hdiv (x : M) : divergence I Y x = ∑ i ∈ s, divergence I (fun x ↦ ρ i x • Y x) x := by
    rw [← divergence_finsetSum I s _ x fun i _ ↦ (hYi i x).mdifferentiableAt one_ne_zero]
    exact congrArg (divergence I · x) (funext hsum)
  rw [integral_congr_ae (Filter.Eventually.of_forall hdiv),
    integral_finsetSum _ fun i _ ↦ integrable_divergence (hYi i)
      ((isClosed_tsupport _).isCompact)]
  exact Finset.sum_eq_zero fun i _ ↦
    hchart i (hYi i) ((tsupport_smul_subset_left _ _).trans (hρ i))

private theorem integral_mul_divergence_of_bm {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Y : (x : M) → TangentSpace I x} (hY : ContMDiff I I.tangent 1 (T% Y)) :
    ∫ x, f x * divergence I Y x ∂riemannianVolume I M =
      -∫ x, mvfderiv I f x (Y x) ∂riemannianVolume I M := by
  have hfY : ContMDiff I I.tangent 1 (T% (fun x ↦ f x • Y x)) := hf.smul_section hY
  have hpt (x : M) : divergence I (fun x ↦ f x • Y x) x =
      f x * divergence I Y x + mvfderiv I f x (Y x) :=
    divergence_smul_function I f Y x ((hf x).mdifferentiableAt one_ne_zero)
      ((hY x).mdifferentiableAt one_ne_zero)
  have hint : Integrable (fun x ↦ f x * divergence I Y x) (riemannianVolume I M) :=
    (hf.continuous.mul (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
      (by norm_num) (by simpa using hY)).continuous).integrable_of_compactSpace
  have hint' : Integrable (fun x ↦ mvfderiv I f x (Y x)) (riemannianVolume I M) :=
    ((integrable_divergence hfY (isClosed_tsupport _).isCompact).sub hint).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt]; ring)
  have h := integral_divergence_eq_zero_of_bm hfY
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hint hint'] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem integral_eulerian_density_const {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {ψ₀ : M → ℝ} (hψ₀ : ContMDiff I 𝓘(ℝ) ∞ ψ₀) (s t : ℝ) :
    ∫ y, ψ₀ (timeDependentFlowOf (I := I) X t s y) * flowJacobian I X s t y
        ∂riemannianVolume I M =
      ∫ y, ψ₀ y ∂riemannianVolume I M := by
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  let ρ : ℝ → M → ℝ := fun u z ↦
    ψ₀ (timeDependentFlowOf (I := I) X u s z) * flowJacobian I X s u z
  have hflow_c1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1
      (fun q : ℝ × M ↦ timeDependentFlowOf (I := I) X q.1 s q.2) :=
    (contMDiff_timeDependentFlowOf hcomp (by norm_num) hX1).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hρ_c1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry ρ) :=
    ((hψ₀.of_le (by simp)).comp hflow_c1).mul (contMDiff_flowJacobian hX s)
  have hF_deriv (u : ℝ) (y : M) :
      HasDerivAt (fun r ↦ ρ r y)
        (mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) (u, y) ((1 : ℝ), (0 : TangentSpace I y)))
        u := by
    have hρ_md : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (Function.uncurry ρ) (u, y) :=
      (hρ_c1 (u, y)).mdifferentiableAt (by norm_num)
    have hslice : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (r, y)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (0 : TangentSpace I y))) := by
      have hid := hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) u
      have hc := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) y u
      refine (hid.prodMk hc).congr_mfderiv (ContinuousLinearMap.ext fun (r : ℝ) ↦ ?_)
      refine Prod.ext ?_ ?_
      · change r = r * 1; ring
      · change (0 : TangentSpace I y) = r • (0 : TangentSpace I y); simp
    simpa [Function.comp_def] using hasDerivAt_comp_curve hρ_md hslice
  let G : ℝ × M → ℝ := fun p ↦
    mvfderiv (𝓘(ℝ, ℝ).prod I) (Function.uncurry ρ) p ((1 : ℝ), (0 : TangentSpace I p.2))
  have hG_cont : Continuous G := by
    have hvf : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 0
        (fun p : ℝ × M ↦
          (⟨p, ((1 : ℝ), (0 : TangentSpace I p.2))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
      (contMDiff_const_prod_field (I := I) (X := 0) 1
        ((contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_snd))
    exact (contMDiffOn_univ.1 <| hρ_c1.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
      hvf.contMDiffOn (by norm_num)).continuous
  let I_fun : ℝ → ℝ := fun u ↦ ∫ y, ρ u y ∂riemannianVolume I M
  have hI_deriv (u₀ : ℝ) : HasDerivAt I_fun 0 u₀ := by
    let K : Set (ℝ × M) := Icc (u₀ - 1) (u₀ + 1) ×ˢ univ
    have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG_cont.continuousOn
    have hbound : ∀ u ∈ ball u₀ 1, ∀ y : M, ‖G (u, y)‖ ≤ C := fun u hu y ↦ by
      have huIcc : u ∈ Icc (u₀ - 1) (u₀ + 1) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
        exact ⟨by linarith, by linarith⟩
      exact hC (u, y) ⟨huIcc, mem_univ _⟩
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := riemannianVolume I M)
      (F := ρ) (F' := fun u y ↦ G (u, y)) (bound := fun _ ↦ C)
      (Metric.ball_mem_nhds u₀ zero_lt_one)
      (Filter.Eventually.of_forall fun u ↦
        (hρ_c1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hρ_c1.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_compactSpace)
      (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y u hu ↦ hbound u hu y)
      (integrable_const C)
      (Filter.Eventually.of_forall fun y u _ ↦ hF_deriv u y)
    have hG_eq : ∀ y : M, G (u₀, y) = -(mvfderiv I (ρ u₀) y (X u₀ y) +
        divergence I (X u₀) y * ρ u₀ y) := fun y ↦ by
      have hpde := eulerian_transport_pde hX hψ₀ s u₀ y
      have hderiv_eq : deriv (fun r ↦ ρ r y) u₀ = G (u₀, y) := (hF_deriv u₀ y).deriv
      linarith
    have hρ_u0 : ContMDiff I 𝓘(ℝ) 1 (ρ u₀) :=
      (hρ_c1.of_le le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
    have hX_u0 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X u₀ y⟩ : TangentBundle I M)) :=
      hX1.comp (contMDiff_const.prodMk contMDiff_id)
    have hibp := integral_mul_divergence_of_bm (I := I) hρ_u0 hX_u0
    have hint_div : Integrable (fun y ↦ divergence I (X u₀) y * ρ u₀ y)
        (riemannianVolume I M) :=
      (((contMDiff_divergence_prod hX).continuous.comp
        (continuous_const.prodMk continuous_id)).mul
        hρ_u0.continuous).integrable_of_compactSpace
    have hint_der : Integrable (fun y ↦ mvfderiv I (ρ u₀) y (X u₀ y))
        (riemannianVolume I M) := by
      have hm : ContMDiff I 𝓘(ℝ) 0 (fun y ↦ mvfderiv I (ρ u₀) y (X u₀ y)) :=
        contMDiffOn_univ.1 <| hρ_u0.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ
          (hX_u0.of_le (by norm_num)).contMDiffOn (by norm_num)
      exact hm.continuous.integrable_of_compactSpace
    have hzero : ∫ y, G (u₀, y) ∂riemannianVolume I M = 0 := by
      simp_rw [hG_eq]
      rw [integral_neg, integral_add hint_der hint_div]
      simp_rw [mul_comm (divergence I (X u₀) _)]
      rw [hibp]
      ring
    rw [hzero] at hd
    exact hd.2
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hI_deriv u).differentiableAt)
    (fun u ↦ (hI_deriv u).deriv) t s
  simpa [I_fun, ρ] using hconst

private lemma integral_withDensity_flowJacobian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) (g : M → F) :
    ∫ y, g y ∂((riemannianVolume I M).withDensity
        (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))) =
      ∫ y, flowJacobian I X s t y • g y ∂riemannianVolume I M := by
  have hJ : Continuous (fun y ↦ flowJacobian I X s t y) := continuous_flowJacobian hX s t
  let w : M → ℝ≥0 := fun y ↦ Real.toNNReal (flowJacobian I X s t y)
  have hw : (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y)) = fun y ↦ (w y : ℝ≥0∞) := by
    funext y
    dsimp only [w]
    rw [ENNReal.ofReal_eq_coe_nnreal (flowJacobian_pos X s t y).le,
      Real.toNNReal_of_nonneg (flowJacobian_pos X s t y).le]
  rw [hw, integral_withDensity_eq_integral_smul hJ.measurable.real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (flowJacobian_pos X s t y).le]

/-- **Liouville theorem (backward weighted pushforward).** For a jointly `C²` time-dependent vector
field `X` on a closed Riemannian manifold `M`, weighting `riemannianVolume I M` by
`flowJacobian I X s t` and pushing forward along the backward flow `Φ_{t, s}` recovers
`riemannianVolume I M`. -/
theorem map_timeDependentFlowOf_withDensity_flowJacobian
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) :
    ((riemannianVolume I M).withDensity
        (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))).map
      (timeDependentFlowOf (I := I) X t s) = riemannianVolume I M := by
  have hJ_cont : Continuous (fun y ↦ flowJacobian I X s t y) := continuous_flowJacobian hX s t
  have hflow_cont : Continuous (timeDependentFlowOf (I := I) X t s) :=
    continuous_timeDependentFlowOf_slice hX t s
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hJ_cont.continuousOn
  have hfin_wd : IsFiniteMeasure ((riemannianVolume I M).withDensity
      (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (hB y (mem_univ _)))) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have _ : IsFiniteMeasure (((riemannianVolume I M).withDensity
      (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))).map
      (timeDependentFlowOf (I := I) X t s)) :=
    Measure.isFiniteMeasure_map _ _
  refine eq_of_forall_contMDiff_integral_eq (I := I) fun φ hφ ↦ ?_
  rw [integral_map hflow_cont.aemeasurable hφ.continuous.aestronglyMeasurable,
    integral_withDensity_flowJacobian hX s t]
  simp_rw [smul_eq_mul, mul_comm (flowJacobian I X s t _)]
  exact integral_eulerian_density_const hX hφ s t

/-- **Liouville theorem (forward pushforward).** Pushing `riemannianVolume I M` forward along the
time-dependent flow `Φ_{s, t}` produces `riemannianVolume I M` weighted by
`flowJacobian I X s t`. -/
theorem map_timeDependentFlowOf_riemannianVolume
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) :
    (riemannianVolume I M).map (timeDependentFlowOf (I := I) X s t) =
      (riemannianVolume I M).withDensity
        (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y)) := by
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) := hX.of_le (by norm_num)
  have hcomp := isCompleteVectorField_timeDependentSuspensionField_of_compact hX1
  have hst : Continuous (timeDependentFlowOf (I := I) X s t) :=
    continuous_timeDependentFlowOf_slice hX s t
  have hts : Continuous (timeDependentFlowOf (I := I) X t s) :=
    continuous_timeDependentFlowOf_slice hX t s
  have hback := map_timeDependentFlowOf_withDensity_flowJacobian hX s t
  have hmap := congrArg (Measure.map (timeDependentFlowOf (I := I) X s t)) hback
  rw [Measure.map_map hst.measurable hts.measurable] at hmap
  have hid : timeDependentFlowOf (I := I) X s t ∘ timeDependentFlowOf (I := I) X t s = id := by
    funext y
    exact (timeDependentFlowOf_trans hcomp hX1 t s t y).trans (timeDependentFlowOf_self X t y)
  rw [hid, Measure.map_id] at hmap
  exact hmap.symm

/-- **Divergence-free Liouville theorem.** If `divergence I (X τ) x = 0` for all `τ` and `x`, then
every time map `Φ_{s, t}` preserves `riemannianVolume I M`. -/
theorem measurePreserving_timeDependentFlowOf_of_divergence_eq_zero
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hdiv : ∀ τ x, divergence I (X τ) x = 0) (s t : ℝ) :
    MeasurePreserving (timeDependentFlowOf (I := I) X s t)
      (riemannianVolume I M) (riemannianVolume I M) := by
  have hst : Continuous (timeDependentFlowOf (I := I) X s t) :=
    continuous_timeDependentFlowOf_slice hX s t
  refine ⟨hst.measurable, ?_⟩
  rw [map_timeDependentFlowOf_riemannianVolume hX s t]
  simp [flowJacobian_eq_one_of_divergence_eq_zero X hdiv]

end LiouvilleTheorem

/-! ### Section 4: Change-of-variables integrals and weighted `L²` unitarity -/

section IntegralsAndL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Change of variables in `lintegral` along the time-dependent flow of `X`. -/
theorem lintegral_timeDependentFlowOf_mul_flowJacobian
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (timeDependentFlowOf (I := I) X t s x) * ENNReal.ofReal (flowJacobian I X s t x)
        ∂riemannianVolume I M =
      ∫⁻ y, f y ∂riemannianVolume I M := by
  have hts : Continuous (timeDependentFlowOf (I := I) X t s) :=
    continuous_timeDependentFlowOf_slice hX t s
  have hJ : Continuous (fun x ↦ flowJacobian I X s t x) := continuous_flowJacobian hX s t
  have hmap := map_timeDependentFlowOf_withDensity_flowJacobian hX s t
  calc ∫⁻ x, f (timeDependentFlowOf (I := I) X t s x) *
          ENNReal.ofReal (flowJacobian I X s t x) ∂riemannianVolume I M
      = ∫⁻ x, ENNReal.ofReal (flowJacobian I X s t x) *
          f (timeDependentFlowOf (I := I) X t s x) ∂riemannianVolume I M := by
        refine lintegral_congr fun _ ↦ mul_comm _ _
    _ = ∫⁻ x, f (timeDependentFlowOf (I := I) X t s x)
          ∂((riemannianVolume I M).withDensity
            (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))) :=
        (lintegral_withDensity_eq_lintegral_mul (riemannianVolume I M)
          hJ.measurable.ennreal_ofReal (hf.comp hts.measurable)).symm
    _ = ∫⁻ y, f y ∂(((riemannianVolume I M).withDensity
          (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))).map
            (timeDependentFlowOf (I := I) X t s)) :=
        (lintegral_map hf hts.measurable).symm
    _ = ∫⁻ y, f y ∂riemannianVolume I M := by rw [hmap]

/-- Change of variables in the Bochner integral along the backward flow `Φ_{t, s}` with the
Liouville Jacobian weight `flowJacobian I X s t`. -/
theorem integral_timeDependentFlowOf_mul_flowJacobian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) {f : M → F} (hf : AEStronglyMeasurable f (riemannianVolume I M)) :
    ∫ x, flowJacobian I X s t x • f (timeDependentFlowOf (I := I) X t s x)
        ∂riemannianVolume I M =
      ∫ y, f y ∂riemannianVolume I M := by
  have hts : Continuous (timeDependentFlowOf (I := I) X t s) :=
    continuous_timeDependentFlowOf_slice hX t s
  have hmap := map_timeDependentFlowOf_withDensity_flowJacobian hX s t
  have hf_map : AEStronglyMeasurable f
      (((riemannianVolume I M).withDensity
        (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))).map
          (timeDependentFlowOf (I := I) X t s)) := by
    rw [hmap]; exact hf
  have h1 := integral_map hts.aemeasurable hf_map
  rw [hmap] at h1
  rw [← integral_withDensity_flowJacobian hX s t, ← h1]

/-- Change of variables for integrating `g ∘ Φ_{s, t}` against `riemannianVolume I M`. -/
theorem integral_comp_timeDependentFlowOf
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) {g : M → F} (hg : AEStronglyMeasurable g (riemannianVolume I M)) :
    ∫ x, g (timeDependentFlowOf (I := I) X s t x) ∂riemannianVolume I M =
      ∫ y, flowJacobian I X s t y • g y ∂riemannianVolume I M := by
  have hst : Continuous (timeDependentFlowOf (I := I) X s t) :=
    continuous_timeDependentFlowOf_slice hX s t
  have hmap := map_timeDependentFlowOf_riemannianVolume hX s t
  have hg_map : AEStronglyMeasurable g
      ((riemannianVolume I M).map (timeDependentFlowOf (I := I) X s t)) := by
    rw [hmap]; exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 := integral_map hst.aemeasurable hg_map
  rw [hmap] at h1
  rw [← h1, integral_withDensity_flowJacobian hX s t]

/-- **Weighted `L²` Koopman isometry for time-dependent flows.** Multiplying `f ∘ Φ_{t, s}` by
`√(flowJacobian I X s t)` preserves the `L²(riemannianVolume I M)` seminorm. -/
theorem eLpNorm_two_comp_timeDependentFlowOf_mul_sqrt_flowJacobian
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) {f : M → F} (hf : AEStronglyMeasurable f (riemannianVolume I M)) :
    eLpNorm (fun x ↦ √(flowJacobian I X s t x) • f (timeDependentFlowOf (I := I) X t s x))
        2 (riemannianVolume I M) =
      eLpNorm f 2 (riemannianVolume I M) := by
  have hts : Continuous (timeDependentFlowOf (I := I) X t s) :=
    continuous_timeDependentFlowOf_slice hX t s
  have hJ : Continuous (fun y ↦ flowJacobian I X s t y) := continuous_flowJacobian hX s t
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ f (timeDependentFlowOf (I := I) X t s x))
      (riemannianVolume I M) :=
    hf.comp_quasiMeasurePreserving
      ⟨hts.aemeasurable, by
        have hmap := map_timeDependentFlowOf_riemannianVolume hX t s
        have hac := withDensity_absolutelyContinuous (riemannianVolume I M)
          (fun y ↦ ENNReal.ofReal (flowJacobian I X t s y))
        rw [← hmap] at hac
        exact hac⟩
  have hmap := map_timeDependentFlowOf_withDensity_flowJacobian hX s t
  have hf_map : AEStronglyMeasurable f
      (((riemannianVolume I M).withDensity
        (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))).map
          (timeDependentFlowOf (I := I) X t s)) := by
    rw [hmap]; exact hf
  calc eLpNorm (fun x ↦ √(flowJacobian I X s t x) • f (timeDependentFlowOf (I := I) X t s x))
        2 (riemannianVolume I M)
      = eLpNorm (fun x ↦ f (timeDependentFlowOf (I := I) X t s x)) 2
          ((riemannianVolume I M).withDensity
            (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))) :=
        TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (riemannianVolume I M)
          (fun y ↦ flowJacobian I X s t y) hJ.aemeasurable hcomp_meas
    _ = eLpNorm f 2 (((riemannianVolume I M).withDensity
          (fun y ↦ ENNReal.ofReal (flowJacobian I X s t y))).map
            (timeDependentFlowOf (I := I) X t s)) :=
        (eLpNorm_map_measure hf_map hts.aemeasurable).symm
    _ = eLpNorm f 2 (riemannianVolume I M) := by rw [hmap]

/-- **Weighted `L²` inner-product preservation for time-dependent flows.** -/
theorem integral_mul_comp_timeDependentFlowOf_mul_flowJacobian
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (s t : ℝ) {f g : M → ℝ}
    (hf : AEStronglyMeasurable f (riemannianVolume I M))
    (hg : AEStronglyMeasurable g (riemannianVolume I M)) :
    ∫ x, (√(flowJacobian I X s t x) * f (timeDependentFlowOf (I := I) X t s x)) *
        (√(flowJacobian I X s t x) * g (timeDependentFlowOf (I := I) X t s x))
        ∂riemannianVolume I M =
      ∫ y, f y * g y ∂riemannianVolume I M := by
  have hfg : (fun x ↦ (√(flowJacobian I X s t x) * f (timeDependentFlowOf (I := I) X t s x)) *
        (√(flowJacobian I X s t x) * g (timeDependentFlowOf (I := I) X t s x))) =
      fun x ↦ flowJacobian I X s t x •
        ((fun y ↦ f y * g y) (timeDependentFlowOf (I := I) X t s x)) := by
    funext x
    rw [smul_eq_mul, mul_mul_mul_comm, Real.mul_self_sqrt (flowJacobian_pos X s t x).le]
  rw [hfg]
  exact integral_timeDependentFlowOf_mul_flowJacobian hX s t (hf.mul hg)

end IntegralsAndL2

/-! ### Section 5: Non-vacuity and sharpness witnesses on the round unit circle -/

section Witnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma contMDiff_circleHeight (a : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ a (q : EuclideanSpace ℝ (Fin 2))) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 1))).of_le le_top

private lemma laplaceBeltrami_circleHeight (a : EuclideanSpace ℝ (Fin 2))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    laplaceBeltrami (𝓡 1)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          inner ℝ a (q : EuclideanSpace ℝ (Fin 2))) p =
      -inner ℝ a (p : EuclideanSpace ℝ (Fin 2)) := by
  simpa using PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere (d := 1) a p

/-- **Witness 1 (divergence-free conservative flow on `S¹`).** The unit rotation field
`X τ p = ⟨e₀, p⟩ ∇h₁(p) - ⟨e₁, p⟩ ∇h₀(p)` on `S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`
has zero divergence everywhere, unit `flowJacobian`, and generates a `MeasurePreserving` flow for
`riemannianVolume` at all times. -/
theorem circleFlowLiouville_divergence_zero_witness (s t : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let X : ℝ → (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → TangentSpace (𝓡 1) p :=
      fun _ p ↦
        inner ℝ e₀ (p : EuclideanSpace ℝ (Fin 2)) •
            Manifold.mgradient (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
              inner ℝ e₁ (q : EuclideanSpace ℝ (Fin 2))) p -
          inner ℝ e₁ (p : EuclideanSpace ℝ (Fin 2)) •
            Manifold.mgradient (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
              inner ℝ e₀ (q : EuclideanSpace ℝ (Fin 2))) p
    (∀ τ p, divergence (𝓡 1) (X τ) p = 0) ∧
      (∀ p, flowJacobian (𝓡 1) X s t p = 1) ∧
      MeasurePreserving (timeDependentFlowOf (I := 𝓡 1) X s t)
        (riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let h₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun q ↦ inner ℝ e₀ (q : EuclideanSpace ℝ (Fin 2))
  let h₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun q ↦ inner ℝ e₁ (q : EuclideanSpace ℝ (Fin 2))
  let rot : (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → TangentSpace (𝓡 1) p :=
    fun p ↦ h₀ p • mgradient (𝓡 1) h₁ p - h₁ p • mgradient (𝓡 1) h₀ p
  let X : ℝ → (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → TangentSpace (𝓡 1) p :=
    fun _ ↦ rot
  have hh₀ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ h₀ := contMDiff_circleHeight e₀
  have hh₁ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ h₁ := contMDiff_circleHeight e₁
  have hrot_sm : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨p, rot p⟩ : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    (hh₀.smul_section (Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞)
        (by simpa using hh₁))).sub_section
      (hh₁.smul_section (Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞)
        (by simpa using hh₀)))
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1).tangent 2
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨p.2, X p.1 p.2⟩ : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    (hrot_sm.of_le (by norm_num)).comp contMDiff_snd
  have hdiv : ∀ τ p, divergence (𝓡 1) (X τ) p = 0 := fun _ p ↦ by
    have hG₀ : MDifferentiableAt (𝓡 1) (𝓡 1).tangent
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (⟨q, mgradient (𝓡 1) h₀ q⟩ :
          TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) p :=
      (Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞) (by simpa using hh₀) p).mdifferentiableAt
        (by simp)
    have hG₁ : MDifferentiableAt (𝓡 1) (𝓡 1).tangent
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (⟨q, mgradient (𝓡 1) h₁ q⟩ :
          TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) p :=
      (Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞) (by simpa using hh₁) p).mdifferentiableAt
        (by simp)
    have h0d : MDifferentiableAt (𝓡 1) 𝓘(ℝ) h₀ p := (hh₀ p).mdifferentiableAt (by simp)
    have h1d : MDifferentiableAt (𝓡 1) 𝓘(ℝ) h₁ p := (hh₁ p).mdifferentiableAt (by simp)
    have h1s : MDifferentiableAt (𝓡 1) (𝓡 1).tangent
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (⟨q, (h₀ • mgradient (𝓡 1) h₁) q⟩ :
            TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) p :=
      h0d.smul_section hG₁
    have h2s : MDifferentiableAt (𝓡 1) (𝓡 1).tangent
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          (⟨q, (-(h₁ • mgradient (𝓡 1) h₀)) q⟩ :
            TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) p :=
      (h1d.neg.smul_section hG₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp)
    have hsplit : rot = (h₀ • mgradient (𝓡 1) h₁) + (-(h₁ • mgradient (𝓡 1) h₀)) := by
      funext q; simp [rot, sub_eq_add_neg]
    change divergence (𝓡 1) rot p = 0
    rw [hsplit, divergence_add _ _ _ p h1s h2s, divergence_smul_function _ h₀ _ p h0d hG₁]
    have hneg : divergence (𝓡 1) (-(h₁ • mgradient (𝓡 1) h₀)) p =
        -divergence (𝓡 1) (h₁ • mgradient (𝓡 1) h₀) p := by
      have heq : (-(h₁ • mgradient (𝓡 1) h₀)) = (-1 : ℝ) • (h₁ • mgradient (𝓡 1) h₀) := by
        funext q; simp
      rw [heq, divergence_smul _ (-1 : ℝ) _ p (h1d.smul_section hG₀), neg_one_mul]
    rw [hneg, divergence_smul_function _ h₁ _ p h1d hG₀, ← laplaceBeltrami_def,
      ← laplaceBeltrami_def, ← inner_mgradient, ← inner_mgradient, real_inner_comm,
      laplaceBeltrami_circleHeight e₁ p, laplaceBeltrami_circleHeight e₀ p]
    ring
  exact ⟨hdiv, fun p ↦ flowJacobian_eq_one_of_divergence_eq_zero X hdiv s t p,
    measurePreserving_timeDependentFlowOf_of_divergence_eq_zero hX hdiv s t⟩

/-- **Witness 2 (non-divergence-free sharpness witness on `S¹`).** For the height-gradient field
`X τ p := ∇ h₀(p)` with `h₀(p) = ⟨e₀, p⟩` on `S¹`, at the fixed pole `p₀ = e₀` one has
`divergence (𝓡 1) (X 0) p₀ = -1` and `flowJacobian (𝓡 1) X 0 1 p₀ = Real.exp 1 ≠ 1`, so the
time-`1` flow map is NOT `MeasurePreserving` for `riemannianVolume`. -/
theorem circleFlowLiouville_nonDivFree_sharpness_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₀, by simp [e₀]⟩
    let X : ℝ → (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → TangentSpace (𝓡 1) p :=
      fun _ q ↦ Manifold.mgradient (𝓡 1) (fun r : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        inner ℝ e₀ (r : EuclideanSpace ℝ (Fin 2))) q
    divergence (𝓡 1) (X 0) p₀ = -1 ∧
      flowJacobian (𝓡 1) X 0 1 p₀ = Real.exp 1 ∧
      1 < flowJacobian (𝓡 1) X 0 1 p₀ ∧
      ¬ MeasurePreserving (timeDependentFlowOf (I := 𝓡 1) X 0 1)
        (riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        (riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let p₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₀, by simp [e₀]⟩
  let h₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ :=
    fun r ↦ inner ℝ e₀ (r : EuclideanSpace ℝ (Fin 2))
  let X : ℝ → (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → TangentSpace (𝓡 1) p :=
    fun _ q ↦ Manifold.mgradient (𝓡 1) h₀ q
  have hh₀ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ h₀ := contMDiff_circleHeight e₀
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1).tangent 2
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨p.2, X p.1 p.2⟩ : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    ((Manifold.contMDiff_mgradient (I := 𝓡 1) (n := ∞)
      (by simpa using hh₀)).of_le (by norm_num)).comp contMDiff_snd
  have hX1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1).tangent 1
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (⟨p.2, X p.1 p.2⟩ : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
    hX.of_le (by norm_num)
  have hdiv0 : divergence (𝓡 1) (X 0) p₀ = -1 := by
    change divergence (𝓡 1) (mgradient (𝓡 1) h₀) p₀ = -1
    rw [← laplaceBeltrami_def, laplaceBeltrami_circleHeight e₀ p₀]
    simp [p₀, e₀]
  have hp₀_zero : ∀ u : ℝ, X u p₀ = 0 := fun u ↦ by
    apply injective_mvfderiv_subtypeVal_sphere p₀
    rw [map_zero]
    change mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) p₀ (mgradient (𝓡 1) h₀ p₀) = 0
    rw [mvfderiv_coe_mgradient_inner_coe_sphere e₀ p₀]
    have hinner : inner ℝ e₀ (p₀ : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [p₀, e₀]
    rw [hinner, one_smul, sub_self]
  have hfix : ∀ τ : ℝ, timeDependentFlowOf (I := 𝓡 1) X 1 τ p₀ = p₀ := fun τ ↦
    timeDependentFlowOf_eq_self_of_forall_eq_zero hX1 hp₀_zero 1 τ
  have hJ_val : flowJacobian (𝓡 1) X 0 1 p₀ = Real.exp 1 := by
    rw [flowJacobian]
    have heq : (fun τ : ℝ ↦ divergence (𝓡 1) (X τ) (timeDependentFlowOf (I := 𝓡 1) X 1 τ p₀)) =
        fun _ ↦ (-1 : ℝ) := funext fun τ ↦ by rw [hfix τ]; exact hdiv0
    rw [heq, intervalIntegral.integral_const]
    simp
  have hJ_gt : 1 < flowJacobian (𝓡 1) X 0 1 p₀ := by
    rw [hJ_val]
    exact Real.one_lt_exp_iff.mpr one_pos
  have hnot_mp : ¬ MeasurePreserving (timeDependentFlowOf (I := 𝓡 1) X 0 1)
      (riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    intro hmp
    let μ := riemannianVolume (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have hmap_eq : μ.map (timeDependentFlowOf (I := 𝓡 1) X 0 1) = μ := hmp.map_eq
    rw [map_timeDependentFlowOf_riemannianVolume hX 0 1] at hmap_eq
    have hwd : μ.withDensity (fun y ↦ ENNReal.ofReal (flowJacobian (𝓡 1) X 0 1 y)) =
        μ.withDensity (fun _ ↦ ENNReal.ofReal 1) := by
      simpa using hmap_eq
    have hJ_cont : Continuous (fun y ↦ flowJacobian (𝓡 1) X 0 1 y) :=
      continuous_flowJacobian hX 0 1
    have hfun_eq := continuous_eq_of_withDensity_ofReal_eq hJ_cont continuous_const
      (fun y ↦ (flowJacobian_pos X 0 1 y).le) (fun _ ↦ zero_le_one) hwd
    have h1 := congrFun hfun_eq p₀
    linarith
  exact ⟨hdiv0, hJ_val, hJ_gt, hnot_mp⟩

end Witnesses

end MeasureTheory

