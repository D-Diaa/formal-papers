module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal

import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Newtonian Dynamics and Conformal Covariant Acceleration

Foundational theory for the Riemannian Jacobi–Maupertuis principle: Newtonian conservative
curves `D_t γ' = -grad V`, total mechanical energy conservation on preconnected intervals,
local-isometry transport of Newtonian curves and energy, and the conformal transformation law
for covariant acceleration along `C²` curves and `C²` time reparametrizations.

## Main declarations

* `TauCeti.Manifold.accelerationWithin_subset`: invariance of covariant acceleration under
  restriction to a subset with unique derivatives.
* `TauCeti.Manifold.IsNewtonianCurveOn`, `TauCeti.Manifold.IsNewtonianCurve`: curves solving
  Newton's equation `D_t γ' = -grad V`.
* `TauCeti.Manifold.newtonianEnergy`, `TauCeti.Manifold.newtonianEnergy_eq_of_isNewtonianCurveOn`:
  the total mechanical energy `½ ‖γ'‖² + V(γ)` and its conservation along Newtonian curves.
* `TauCeti.IsLocalRiemannianIsometry.newtonianEnergy_comp`,
  `TauCeti.IsLocalRiemannianIsometry.isNewtonianCurveOn_comp_iff`: transport of mechanical
  energy and Newtonian curves under local Riemannian isometries.
* `TauCeti.Manifold.alongCurveWithin_eq_add_of_covariantDerivative_eq`,
  `TauCeti.Manifold.accelerationWithin_eq_add_of_covariantDerivative_eq`: covariant derivative
  comparison along curves.
* `TauCeti.Manifold.mfderiv_ofWithMetric_accelerationWithin_rescale`,
  `TauCeti.Manifold.mfderiv_ofWithMetric_accelerationWithin_rescale_comp`: conformal
  transformation law for covariant acceleration along curves and under `C²` time-change.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Newtonian dynamics and conservation of mechanical energy -/

section AccelerationSubset

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {γ : ℝ → M} {s u : Set ℝ} {t : ℝ}

/-- Restricting the parameter set of a `C²` curve preserves its covariant acceleration when both
sets have unique derivatives. -/
theorem accelerationWithin_subset
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hs : UniqueDiffOn ℝ s) (hu : UniqueDiffOn ℝ u) (hus : u ⊆ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ u) :
    accelerationWithin cov γ u t = accelerationWithin cov γ s t := by
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn two_ne_zero
  have hcongr : curveVelocityWithin I γ u =ᶠ[𝓝[u] t] curveVelocityWithin I γ s :=
    eventually_mem_nhdsWithin.mono fun r hr ↦ curveVelocityWithin_subset hus (hu r hr)
      (hγd r (hus hr))
  have hcongr_t : curveVelocityWithin I γ u t = curveVelocityWithin I γ s t :=
    curveVelocityWithin_subset hus (hu t ht) (hγd t (hus ht))
  have hcoord : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ (hus ht)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hchart : DifferentiableWithinAt ℝ (extChartAt I (γ t) ∘ γ) s t :=
    (hasDerivWithinAt_extChartAt_comp_curve
      (hasMFDerivWithinAt_curveVelocityWithin (hγd t (hus ht)))).differentiableWithinAt
  rw [accelerationWithin_def, accelerationWithin_def,
    alongCurveWithin_congr cov γ _ hcongr hcongr_t,
    alongCurveWithin_subset cov γ _ hus (hu t ht) hcoord hchart]

end AccelerationSubset

section NewtonianDynamics

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {V : M → ℝ} {γ : ℝ → M} {s u : Set ℝ} {t : ℝ}

variable (I V γ s) in
/-- A **Newtonian curve on a parameter set** for the potential `V : M → ℝ`: a `C²` curve whose
Levi-Civita covariant acceleration within `s` satisfies Newton's second law `D_t γ' = -grad V`. -/
structure IsNewtonianCurveOn : Prop where
  /-- The parameter set has unique derivatives. -/
  uniqueDiffOn : UniqueDiffOn ℝ s
  /-- The curve is `C²` on its parameter set. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s
  /-- **Newton's equation**: `D_t γ' = -grad V` at every parameter of `s`. -/
  accelerationWithin_eq_neg_mgradient :
    ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r = -mgradient I V (γ r)

/-- Defining characterization of `IsNewtonianCurveOn`. -/
theorem isNewtonianCurveOn_def (V : M → ℝ) (γ : ℝ → M) (s : Set ℝ) :
    IsNewtonianCurveOn I V γ s ↔
      UniqueDiffOn ℝ s ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
        ∀ r ∈ s, accelerationWithin (leviCivitaConnection I M) γ s r = -mgradient I V (γ r) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨hu, hc, ha⟩ ↦ ⟨hu, hc, ha⟩⟩

/-- A Newtonian curve is differentiable on its parameter set. -/
theorem IsNewtonianCurveOn.mdifferentiableOn (h : IsNewtonianCurveOn I V γ s) :
    MDifferentiableOn 𝓘(ℝ, ℝ) I γ s :=
  h.contMDiffOn.mdifferentiableOn two_ne_zero

/-- A Newtonian curve is continuous on its parameter set. -/
theorem IsNewtonianCurveOn.continuousOn (h : IsNewtonianCurveOn I V γ s) : ContinuousOn γ s :=
  h.contMDiffOn.continuousOn

/-- Being a Newtonian curve depends only on the values of the curve on the parameter set. -/
theorem IsNewtonianCurveOn.congr {γ' : ℝ → M} (h : IsNewtonianCurveOn I V γ s)
    (hγ : EqOn γ' γ s) : IsNewtonianCurveOn I V γ' s := by
  refine ⟨h.uniqueDiffOn, h.contMDiffOn.congr hγ, fun r hr ↦ ?_⟩
  have heq : γ' r = γ r := hγ hr
  have hmem' : γ' r ∈ (trivializationAt E (TangentSpace I) (γ' r)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ' r)
  have hfirst : EqOn (derivWithin (extChartAt I (γ r) ∘ γ') s)
      (derivWithin (extChartAt I (γ r) ∘ γ) s) s := fun w hw ↦
    derivWithin_congr (fun z hz ↦ congrArg _ (hγ hz)) (congrArg _ (hγ hw))
  have hcast : ∀ (y : M) (hy : γ r = y) (v : E),
      (trivializationAt E (TangentSpace I) (γ r)).symmL ℝ y v =
        tangentSpaceCast I (γ r) y
          ((trivializationAt E (TangentSpace I) (γ r)).symmL ℝ (γ r) v) := by
    rintro _ rfl _; rfl
  have hacc : accelerationWithin (leviCivitaConnection I M) γ' s r =
      tangentSpaceCast I (γ r) (γ' r)
        (accelerationWithin (leviCivitaConnection I M) γ s r) := by
    rw [accelerationWithin_eq_symmL _ _ h.uniqueDiffOn (h.contMDiffOn.congr hγ) hr hmem',
      accelerationWithin_eq_symmL _ _ h.uniqueDiffOn h.contMDiffOn hr (heq ▸ hmem')]
    simp only [heq]
    rw [hcast (γ' r) heq.symm, derivWithin_congr hfirst (hfirst hr), hfirst hr]
  rw [hacc, h.accelerationWithin_eq_neg_mgradient r hr, heq]
  rfl

/-- Restricting a Newtonian curve to a smaller parameter set with unique derivatives yields a
Newtonian curve on the smaller set. -/
theorem IsNewtonianCurveOn.mono (h : IsNewtonianCurveOn I V γ s) (hu : UniqueDiffOn ℝ u)
    (hus : u ⊆ s) : IsNewtonianCurveOn I V γ u where
  uniqueDiffOn := hu
  contMDiffOn := h.contMDiffOn.mono hus
  accelerationWithin_eq_neg_mgradient r hr := by
    rw [accelerationWithin_subset (leviCivitaConnection I M)
      h.uniqueDiffOn hu hus h.contMDiffOn hr]
    exact h.accelerationWithin_eq_neg_mgradient r (hus hr)

variable (I V γ) in
/-- An **all-time Newtonian curve** for the potential `V`: the `s = Set.univ` case of
`IsNewtonianCurveOn`. -/
@[expose] def IsNewtonianCurve : Prop := IsNewtonianCurveOn I V γ univ

/-- Asserting the Newtonian equation on `Set.univ` gives the all-time predicate. -/
@[simp]
theorem isNewtonianCurveOn_univ (V : M → ℝ) (γ : ℝ → M) :
    IsNewtonianCurveOn I V γ univ ↔ IsNewtonianCurve I V γ :=
  Iff.rfl

/-- The all-time Newtonian equation, stated with unrestricted acceleration. -/
theorem isNewtonianCurve_iff (V : M → ℝ) (γ : ℝ → M) :
    IsNewtonianCurve I V γ ↔ ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧
      ∀ t : ℝ, acceleration (leviCivitaConnection I M) γ t = -mgradient I V (γ t) := by
  rw [← isNewtonianCurveOn_univ, isNewtonianCurveOn_def, contMDiffOn_univ]
  simp only [uniqueDiffOn_univ, mem_univ, forall_const, accelerationWithin_univ, true_and]

/-- On an open parameter set, `IsNewtonianCurveOn` reduces to the unrestricted acceleration
equation. -/
theorem isNewtonianCurveOn_iff_of_isOpen {V : M → ℝ} {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) :
    IsNewtonianCurveOn I V γ s ↔ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s ∧
      ∀ r ∈ s, acceleration (leviCivitaConnection I M) γ r = -mgradient I V (γ r) := by
  rw [isNewtonianCurveOn_def]
  refine ⟨fun ⟨_, hc, ha⟩ ↦ ⟨hc, fun r hr ↦ ?_⟩,
    fun ⟨hc, ha⟩ ↦ ⟨hs.uniqueDiffOn, hc, fun r hr ↦ ?_⟩⟩
  · rw [← accelerationWithin_of_mem_nhds (leviCivitaConnection I M) γ (hs.mem_nhds hr)]
    exact ha r hr
  · rw [accelerationWithin_of_mem_nhds (leviCivitaConnection I M) γ (hs.mem_nhds hr)]
    exact ha r hr

/-- A constant curve at a critical point of `V` is a Newtonian curve. -/
theorem isNewtonianCurveOn_const {x : M} (hs : UniqueDiffOn ℝ s) (hx : mgradient I V x = 0) :
    IsNewtonianCurveOn I V (fun _ : ℝ ↦ x) s where
  uniqueDiffOn := hs
  contMDiffOn := contMDiffOn_const
  accelerationWithin_eq_neg_mgradient _ _ := by
    rw [accelerationWithin_const, hx, neg_zero]

variable (I V γ s) in
/-- The **total mechanical energy** of a curve `γ` at parameter `t` within `s` for potential `V`:
`E(t) = ½ ‖γ'(t)‖² + V(γ(t))`. -/
def newtonianEnergy (t : ℝ) : ℝ :=
  ‖curveVelocityWithin I γ s t‖ ^ 2 / 2 + V (γ t)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Defining formula for `newtonianEnergy`. -/
theorem newtonianEnergy_def (V : M → ℝ) (γ : ℝ → M) (s : Set ℝ) (t : ℝ) :
    newtonianEnergy I V γ s t = ‖curveVelocityWithin I γ s t‖ ^ 2 / 2 + V (γ t) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The total mechanical energy of a constant curve reduces to its potential energy. -/
@[simp]
theorem newtonianEnergy_const (V : M → ℝ) (x : M) (s : Set ℝ) (t : ℝ) :
    newtonianEnergy I V (fun _ : ℝ ↦ x) s t = V x := by
  rw [newtonianEnergy_def, curveVelocityWithin_const, norm_zero, sq, mul_zero, zero_div, zero_add]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- Restricting the parameter set preserves `newtonianEnergy` where the curve is differentiable
and the smaller set has a unique derivative. -/
theorem newtonianEnergy_subset {u : Set ℝ} (hus : u ⊆ s) (hu : UniqueDiffWithinAt ℝ u t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    newtonianEnergy I V γ u t = newtonianEnergy I V γ s t := by
  rw [newtonianEnergy_def, newtonianEnergy_def, curveVelocityWithin_subset hus hu hγ]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- On a neighbourhood of `t`, `newtonianEnergy` agrees with its unrestricted `Set.univ` value. -/
theorem newtonianEnergy_of_mem_nhds (hs : s ∈ 𝓝 t) :
    newtonianEnergy I V γ s t = newtonianEnergy I V γ univ t := by
  rw [newtonianEnergy_def, newtonianEnergy_def, curveVelocityWithin_of_mem_nhds hs,
    curveVelocityWithin_univ]

/-- Along a Newtonian curve, the time derivative of the total mechanical energy vanishes wherever
`V` is differentiable at `γ t`. -/
theorem hasDerivWithinAt_newtonianEnergy_of_isNewtonianCurveOn
    (h : IsNewtonianCurveOn I V γ s) (ht : t ∈ s) (hV : MDifferentiableAt I 𝓘(ℝ) V (γ t)) :
    HasDerivWithinAt (newtonianEnergy I V γ s) 0 s t := by
  have hmetric := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn
    h.contMDiffOn ht (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hkin : HasDerivWithinAt (fun r ↦ ‖curveVelocityWithin I γ s r‖ ^ 2 / 2)
      (inner ℝ (accelerationWithin (leviCivitaConnection I M) γ s t)
        (curveVelocityWithin I γ s t)) s t := by
    have hinner := hmetric.hasDerivWithinAt_inner_alongCurveWithin
      (h.mdifferentiableOn t ht) hcoord hcoord
    have hinner' : HasDerivWithinAt (fun r ↦ ‖curveVelocityWithin I γ s r‖ ^ 2)
        (2 * inner ℝ (accelerationWithin (leviCivitaConnection I M) γ s t)
          (curveVelocityWithin I γ s t)) s t := by
      refine (hinner.congr (fun r _ ↦ (real_inner_self_eq_norm_sq _).symm)
        (real_inner_self_eq_norm_sq _).symm).congr_deriv ?_
      rw [← accelerationWithin_def, real_inner_comm (curveVelocityWithin I γ s t)]
      ring
    exact (hinner'.div_const 2).congr_deriv (by ring)
  have hpot : HasDerivWithinAt (fun r ↦ V (γ r))
      (inner ℝ (mgradient I V (γ t)) (curveVelocityWithin I γ s t)) s t := by
    rw [inner_mgradient]
    exact hasDerivWithinAt_comp_curve hV
      (hasMFDerivWithinAt_curveVelocityWithin (h.mdifferentiableOn t ht))
  have hsum := hkin.add hpot
  rw [h.accelerationWithin_eq_neg_mgradient t ht, inner_neg_left, neg_add_cancel] at hsum
  exact hsum

/-- **Conservation of mechanical energy.** Along a Newtonian curve on a preconnected parameter set
`s` where `V` is differentiable along the image, `newtonianEnergy` is constant on `s`. -/
theorem newtonianEnergy_eq_of_isNewtonianCurveOn
    (h : IsNewtonianCurveOn I V γ s) (hconn : IsPreconnected s)
    (hV : ∀ r ∈ s, MDifferentiableAt I 𝓘(ℝ) V (γ r)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    newtonianEnergy I V γ s a = newtonianEnergy I V γ s b :=
  IsPreconnected.eq_of_hasDerivWithinAt_zero hconn
    (fun r hr ↦ hasDerivWithinAt_newtonianEnergy_of_isNewtonianCurveOn h hr (hV r hr)) ha hb

/-- **Conservation of mechanical energy** for a `C¹` potential `V`. -/
theorem newtonianEnergy_eq_of_isNewtonianCurveOn_contMDiff
    (h : IsNewtonianCurveOn I V γ s) (hconn : IsPreconnected s)
    (hV : ContMDiff I 𝓘(ℝ) 1 V) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    newtonianEnergy I V γ s a = newtonianEnergy I V γ s b :=
  newtonianEnergy_eq_of_isNewtonianCurveOn h hconn
    (fun _ _ ↦ hV.mdifferentiableAt one_ne_zero) ha hb

end NewtonianDynamics

end TauCeti.Manifold

namespace TauCeti.IsLocalRiemannianIsometry

section IsometryNewtonian

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- A local Riemannian isometry preserves `newtonianEnergy` of a curve and pulled-back potential. -/
theorem newtonianEnergy_comp
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {V : N → ℝ} {γ : ℝ → M}
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    newtonianEnergy J V (f ∘ γ) s t = newtonianEnergy I (V ∘ f) γ s t := by
  rw [newtonianEnergy_def, newtonianEnergy_def,
    curveVelocityWithin_map (hf.mdifferentiableAt (γ t)) hs hγ]
  have hnorm : ‖mfderiv I J f (γ t) (curveVelocityWithin I γ s t)‖ =
      ‖curveVelocityWithin I γ s t‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hf.inner_mfderiv]
  rw [hnorm]
  rfl

/-- A `C²` curve in `M` is Newtonian for `V ∘ f` iff its image under a local Riemannian isometry
`f` is Newtonian for `V`. -/
theorem isNewtonianCurveOn_comp_iff
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {V : N → ℝ} {γ : ℝ → M}
    {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hV : ∀ t ∈ s, MDifferentiableAt J 𝓘(ℝ) V (f (γ t))) :
    IsNewtonianCurveOn J V (f ∘ γ) s ↔ IsNewtonianCurveOn I (V ∘ f) γ s := by
  constructor
  · intro h
    refine ⟨h.uniqueDiffOn, hγ, fun r hr ↦ ?_⟩
    apply hf.mfderiv_injective (γ r)
    rw [hf.mfderiv_accelerationWithin h.uniqueDiffOn hγ hr,
      h.accelerationWithin_eq_neg_mgradient r hr, map_neg,
      hf.mfderiv_mgradient_comp (hV r hr)]
    rfl
  · intro h
    refine ⟨h.uniqueDiffOn, (hf.contMDiff.of_le (by norm_num)).comp_contMDiffOn hγ, fun r hr ↦ ?_⟩
    rw [← hf.mfderiv_accelerationWithin h.uniqueDiffOn hγ hr,
      h.accelerationWithin_eq_neg_mgradient r hr, map_neg,
      hf.mfderiv_mgradient_comp (hV r hr)]
    rfl

end IsometryNewtonian

end TauCeti.IsLocalRiemannianIsometry

namespace TauCeti.Manifold

/-! ### 2. Conformal along-curve covariant acceleration formula -/

section ConnectionComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- If two covariant derivatives on `TM` agree at `γ t` up to a bilinear endomorphism-valued
one-form `A (γ t)`, then their along-curve derivatives at `t` differ by `A (γ t) (V t) (γ' t)`. -/
theorem alongCurveWithin_eq_add_of_covariantDerivative_eq
    (cov₁ cov₂ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    {γ : ℝ → M} (V : ∀ r, TangentSpace I (γ r)) {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hcov : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) (γ t) →
      ∀ v : TangentSpace I (γ t), cov₂ Y (γ t) v = cov₁ Y (γ t) v + A (γ t) (Y (γ t)) v) :
    alongCurveWithin cov₂ γ V s t =
      alongCurveWithin cov₁ γ V s t + A (γ t) (V t) (curveVelocityWithin I γ s t) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := by simpa using ‹IsManifold I 2 M›
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hmem : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hvel : derivWithin (extChartAt I (γ t) ∘ γ) s t = curveVelocityWithin I γ s t :=
    (hasDerivWithinAt_extChartAt_comp_curve (hasMFDerivWithinAt_curveVelocityWithin hγ)).derivWithin
      hs
  have hcoord : sectionCoord ℝ (F := E) γ V (γ t) t = V t := by
    rw [sectionCoord_apply]
    exact continuousLinearMapAt_trivializationAt_self (γ t) (V t)
  have hΓ (w v : TangentSpace I (γ t)) :
      christoffelMap (Module.finBasis ℝ E)
          (cov₂.isCovariantDerivativeOn (s := e.baseSet)) (γ t) w v =
        christoffelMap (Module.finBasis ℝ E)
            (cov₁.isCovariantDerivativeOn (s := e.baseSet)) (γ t) w v +
          e.continuousLinearMapAt ℝ (γ t) (A (γ t) w v) := by
    rw [← covariantDerivative_extend_eq_christoffelMap (I := I) (cov := cov₂)
        (Module.finBasis ℝ E) v w,
      ← covariantDerivative_extend_eq_christoffelMap (I := I) (cov := cov₁)
        (Module.finBasis ℝ E) v w,
      hcov (FiberBundle.mdifferentiableAt_extend I E w) v, FiberBundle.extend_apply_self,
      continuousLinearMapAt_trivializationAt_self (γ t)]
    change ((cov₁ (FiberBundle.extend E w) (γ t) v + A (γ t) w v : TangentSpace I (γ t)) : E) =
      (cov₁ (FiberBundle.extend E w) (γ t) v : E) + (A (γ t) w v : E)
    rfl
  rw [alongCurveWithin_apply, alongCurveWithin_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, hcoord, hvel, hΓ, ← add_assoc, map_add]
  congr 1
  exact e.symmL_continuousLinearMapAt hmem (A (γ t) (V t) (curveVelocityWithin I γ s t))

/-- If two covariant derivatives on `TM` agree at `γ t` up to `A (γ t)`, then the covariant
accelerations of a curve differentiable within `s` at `t` differ by `A (γ t) (γ' t) (γ' t)`. -/
theorem accelerationWithin_eq_add_of_covariantDerivative_eq
    (cov₁ cov₂ : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hcov : ∀ ⦃Y : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) (γ t) →
      ∀ v : TangentSpace I (γ t), cov₂ Y (γ t) v = cov₁ Y (γ t) v + A (γ t) (Y (γ t)) v) :
    accelerationWithin cov₂ γ s t =
      accelerationWithin cov₁ γ s t +
        A (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
  rw [accelerationWithin_def, accelerationWithin_def]
  exact alongCurveWithin_eq_add_of_covariantDerivative_eq cov₁ cov₂ A (curveVelocityWithin I γ s)
    hs hγ hcov

end ConnectionComparison

section ConformalAcceleration

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ∞ω}

private lemma isLocalRiemannianIsometry_ofWithMetric
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
    IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g → M) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  refine ⟨WithMetric.contMDiff_ofWithMetric, fun x ↦ ?_, fun x v w ↦ ?_⟩
  · rw [WithMetric.mfderiv_ofWithMetric]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · exact (WithMetric.inner_def x v w).symm

/-- Velocity of `WithMetric.toWithMetric g ∘ γ` has the same squared norm in `WithMetric g` as
the `g`-quadratic form on `curveVelocityWithin I γ s t`. -/
theorem norm_sq_curveVelocityWithin_toWithMetric
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (s : Set ℝ) (t : ℝ) (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    ‖curveVelocityWithin I (WithMetric.toWithMetric g ∘ γ) s t‖ ^ 2 =
      g.inner (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
  have hcomp : curveVelocityWithin I (WithMetric.toWithMetric g ∘ γ) s t =
      mfderiv I I (WithMetric.toWithMetric g) (γ t) (curveVelocityWithin I γ s t) :=
    curveVelocityWithin_map
      ((WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).mdifferentiableAt one_ne_zero) hs hγ
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, hcomp]
  dsimp only [Function.comp_apply]
  rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

/-- Transporting the Riemannian gradient of `u ∘ ofWithMetric` from `WithMetric g` back to `M`
gives the gradient of `u` for `g`. -/
theorem mfderiv_ofWithMetric_mgradient
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (u : M → ℝ) (x : M) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
    mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
        (mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x)) =
      mgradient I u x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro v
  have hof := isLocalRiemannianIsometry_ofWithMetric g
  have hsurj : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
      (mfderiv I I (WithMetric.toWithMetric g) x v) = v :=
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v
  calc
    inner ℝ (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
        (mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x))) v
      = inner ℝ (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
          (mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x)))
          (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g x)
            (mfderiv I I (WithMetric.toWithMetric g) x v)) := by rw [hsurj]
    _ = inner ℝ (mgradient I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x))
          (mfderiv I I (WithMetric.toWithMetric g) x v) :=
        hof.inner_mfderiv _ _ _
    _ = mvfderiv I (u ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g x)
          (mfderiv I I (WithMetric.toWithMetric g) x v) :=
        inner_mgradient _
    _ = mvfderiv I u x v := by
        rw [WithMetric.mvfderiv_comp_ofWithMetric_apply,
          WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    _ = inner ℝ (mgradient I u x) v := (inner_mgradient _).symm

/-- **Conformal covariant acceleration formula** in terms of `conformalConnectionTensor`. -/
theorem mfderiv_ofWithMetric_accelerationWithin_rescale_eq_conformalConnectionTensor
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (hf_pos : ∀ x, 0 < f x)
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    let ĝ := g.rescale f hf hf_pos
    mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric ĝ (γ t))
        (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric ĝ ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
         accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
           (WithMetric.toWithMetric ĝ ∘ γ) s t) =
      mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g (γ t))
          (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
            IsContMDiffRiemannianBundle.of_le hn;
           accelerationWithin (leviCivitaConnection I (WithMetric g))
             (WithMetric.toWithMetric g ∘ γ) s t) +
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
         conformalConnectionTensor I f (γ t)
           (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)) := by
  intro ĝ
  have hγ_g : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (WithMetric.toWithMetric g ∘ γ) s :=
    (WithMetric.contMDiff_toWithMetric (g := g)).comp_contMDiffOn hγ
  have hγ_ĝ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (WithMetric.toWithMetric ĝ ∘ γ) s :=
    (WithMetric.contMDiff_toWithMetric (g := ĝ)).comp_contMDiffOn hγ
  have h1 : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g (γ t))
        (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
         accelerationWithin (leviCivitaConnection I (WithMetric g))
           (WithMetric.toWithMetric g ∘ γ) s t) =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
       let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
         IsContMDiffRiemannianBundle.of_le hn;
       accelerationWithin (leviCivitaConnection I M) γ s t) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    have h := (isLocalRiemannianIsometry_ofWithMetric g).mfderiv_accelerationWithin hs hγ_g ht
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using h
  have h2 : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric ĝ (γ t))
        (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric ĝ ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
         accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
           (WithMetric.toWithMetric ĝ ∘ γ) s t) =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨ĝ.toRiemannianMetric⟩;
       let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
         IsContMDiffRiemannianBundle.of_le hn;
       accelerationWithin (leviCivitaConnection I M) γ s t) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨ĝ.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric ĝ ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    have h := (isLocalRiemannianIsometry_ofWithMetric ĝ).mfderiv_accelerationWithin hs hγ_ĝ ht
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using h
  rw [h1, h2]
  exact accelerationWithin_eq_add_of_covariantDerivative_eq
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
     let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
       IsContMDiffRiemannianBundle.of_le hn;
     leviCivitaConnection I M)
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨ĝ.toRiemannianMetric⟩;
     let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
       IsContMDiffRiemannianBundle.of_le hn;
     leviCivitaConnection I M)
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
     conformalConnectionTensor I f)
    (hs t ht) (hγ.mdifferentiableOn two_ne_zero t ht)
    (fun Y hY v ↦ g.leviCivitaConnection_rescale_apply hn hf hf_pos hY v)

/-- **Conformal covariant acceleration formula (expanded form).** Along any `C²` curve `γ` on
`s`, the covariant acceleration for `ĝ = f g` pushed back to `M` equals that for `g` plus
`f⁻¹ df(γ') γ' - (2 f)⁻¹ ‖γ'‖_g² grad_g f`. -/
theorem mfderiv_ofWithMetric_accelerationWithin_rescale
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (hf_pos : ∀ x, 0 < f x)
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (ht : t ∈ s) :
    let ĝ := g.rescale f hf hf_pos
    mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric ĝ (γ t))
        (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric ĝ ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
         accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
           (WithMetric.toWithMetric ĝ ∘ γ) s t) =
      mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g (γ t))
          (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
            IsContMDiffRiemannianBundle.of_le hn;
           accelerationWithin (leviCivitaConnection I (WithMetric g))
             (WithMetric.toWithMetric g ∘ γ) s t) +
        (f (γ t))⁻¹ • (mvfderiv I f (γ t) (curveVelocityWithin I γ s t) •
          curveVelocityWithin I γ s t) -
        ((2 * f (γ t))⁻¹ *
            ‖curveVelocityWithin I (WithMetric.toWithMetric g ∘ γ) s t‖ ^ 2) •
          mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g (γ t))
            (mgradient I (f ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g (γ t))) := by
  intro ĝ
  rw [mfderiv_ofWithMetric_accelerationWithin_rescale_eq_conformalConnectionTensor
      g hn hf hf_pos hs hγ ht,
    norm_sq_curveVelocityWithin_toWithMetric g γ s t (hs t ht)
      (hγ.mdifferentiableOn two_ne_zero t ht)]
  dsimp only
  rw [mfderiv_ofWithMetric_mgradient g f (γ t)]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [conformalConnectionTensor_apply, Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle]
  have h2 : (2 * f (γ t))⁻¹ * 2 = (f (γ t))⁻¹ := by
    have hpos : f (γ t) ≠ 0 := (hf_pos (γ t)).ne'
    field_simp
  have hsum :
      ((2 * f (γ t))⁻¹ * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
            curveVelocityWithin I γ s t +
          ((2 * f (γ t))⁻¹ * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
            curveVelocityWithin I γ s t =
        ((f (γ t))⁻¹ * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
          curveVelocityWithin I γ s t := by
    calc
      ((2 * f (γ t))⁻¹ * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
            curveVelocityWithin I γ s t +
          ((2 * f (γ t))⁻¹ * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
            curveVelocityWithin I γ s t
        = ((2 * f (γ t))⁻¹ * 2 * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
            curveVelocityWithin I γ s t := by module
      _ = ((f (γ t))⁻¹ * mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
            curveVelocityWithin I γ s t := by rw [h2]
  simp only [smul_sub, smul_add, smul_smul]
  rw [hsum, ← add_sub_assoc]

/-- **Reparametrized conformal covariant acceleration formula.** For a `C²` curve `γ` on `s` and
a `C²` time reparametrization `φ` mapping `u` into `s`, the acceleration of `γ ∘ φ` in `ĝ = f g`
decomposes into its tangential `γ'` component and its `φ'²`-scaled normal/gradient component. -/
theorem mfderiv_ofWithMetric_accelerationWithin_rescale_comp
    (g : Bundle.ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) (hf_pos : ∀ x, 0 < f x)
    {γ : ℝ → M} {s u : Set ℝ} {φ : ℝ → ℝ} {τ : ℝ}
    (hs : UniqueDiffOn ℝ s) (hu : UniqueDiffOn ℝ u)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (hφ : ContDiffOn ℝ 2 φ u)
    (hmaps : MapsTo φ u s) (hτ : τ ∈ u) :
    let ĝ := g.rescale f hf hf_pos
    let t := φ τ
    mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric ĝ (γ t))
        (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric ĝ ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
         accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
           (WithMetric.toWithMetric ĝ ∘ (γ ∘ φ)) u τ) =
      (derivWithin (derivWithin φ u) u τ +
        derivWithin φ u τ ^ 2 * (f (γ t))⁻¹ *
          mvfderiv I f (γ t) (curveVelocityWithin I γ s t)) •
          curveVelocityWithin I γ s t +
      derivWithin φ u τ ^ 2 •
        (mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g (γ t))
            (let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g ↦ TangentSpace I x) :=
              IsContMDiffRiemannianBundle.of_le hn;
             accelerationWithin (leviCivitaConnection I (WithMetric g))
               (WithMetric.toWithMetric g ∘ γ) s t) -
          ((2 * f (γ t))⁻¹ *
              ‖curveVelocityWithin I (WithMetric.toWithMetric g ∘ γ) s t‖ ^ 2) •
            mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g (γ t))
              (mgradient I (f ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g (γ t)))) := by
  intro ĝ t
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric ĝ ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have hγ_ĝ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (WithMetric.toWithMetric ĝ ∘ γ) s :=
    (WithMetric.contMDiff_toWithMetric (g := ĝ)).comp_contMDiffOn hγ
  have hφd : DifferentiableOn ℝ φ u := hφ.differentiableOn two_ne_zero
  have hφ' : DifferentiableWithinAt ℝ (derivWithin φ u) u τ :=
    (hφ.derivWithin hu (m := 1) (by norm_num)).differentiableOn one_ne_zero τ hτ
  have hV : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) (WithMetric.toWithMetric ĝ ∘ γ)
        (curveVelocityWithin I (WithMetric.toWithMetric ĝ ∘ γ) s)
        ((WithMetric.toWithMetric ĝ ∘ γ) t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin (WithMetric.toWithMetric ĝ ∘ γ) hs
      hγ_ĝ (hmaps hτ) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hcomp : accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
        (WithMetric.toWithMetric ĝ ∘ (γ ∘ φ)) u τ =
      derivWithin (derivWithin φ u) u τ •
          curveVelocityWithin I (WithMetric.toWithMetric ĝ ∘ γ) s t +
        derivWithin φ u τ ^ 2 •
          accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
            (WithMetric.toWithMetric ĝ ∘ γ) s t := by
    change accelerationWithin (leviCivitaConnection I (WithMetric ĝ))
        ((WithMetric.toWithMetric ĝ ∘ γ) ∘ φ) u τ = _
    exact accelerationWithin_comp (leviCivitaConnection I (WithMetric ĝ))
      (WithMetric.toWithMetric ĝ ∘ γ) hu hτ hφd hφ' hmaps
      (hγ_ĝ.mdifferentiableOn two_ne_zero) hV
  have hvel : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric ĝ (γ t))
        (curveVelocityWithin I (WithMetric.toWithMetric ĝ ∘ γ) s t) =
      curveVelocityWithin I γ s t := by
    have hv := curveVelocityWithin_map
      ((WithMetric.contMDiff_toWithMetric (g := ĝ) (k := 1)).mdifferentiableAt one_ne_zero)
      (hs t (hmaps hτ)) (hγ.mdifferentiableOn two_ne_zero t (hmaps hτ))
    rw [hv, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  rw [hcomp, map_add, map_smul, map_smul, hvel,
    mfderiv_ofWithMetric_accelerationWithin_rescale g hn hf hf_pos hs hγ (hmaps hτ)]
  module

end ConformalAcceleration

end TauCeti.Manifold
