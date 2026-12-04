module

public import PaperLib.Geometry.Riemannian.DistributionProjector
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Projector-Perturbed Connections, Geodesic Invariance, and Feedback Control

Projector-perturbed affine connections `∇̃_v Y := ∇_v Y + (∇_v P)(Y)`, Grönwall kernel invariance
along curves, Lewis's geodesic-invariance criterion for distributions, and the canonical smooth
feedback control law rendering a distribution geodesically invariant.

## Main definitions

* `PaperLib.Riemannian.projectorPerturbedConnection`: affine connection obtained by
  perturbing `∇` by the covariant derivative of a fibrewise endomorphism field `P`.
* `PaperLib.Riemannian.feedbackControlLaw`: canonical smooth feedback control law on `TM`
  enforcing geodesic invariance of `D` along a complement frame.

## Main results

* `PaperLib.Riemannian.contMDiffCovariantDerivative_projectorPerturbedConnection`:
  smoothness of projector-perturbed connections.
* `PaperLib.Riemannian.projectorPerturbedConnection_apply_of_mem_ker`,
  `PaperLib.Riemannian.projectorPerturbedConnection_torsion_apply_of_mem_ker`:
  restriction and torsion identities on `ker P`.
* `PaperLib.Riemannian.accelerationWithin_projectorPerturbedConnection` and
`PaperLib.Riemannian.mem_ker_curveVelocityWithin_of_accelerationWithin_projectorPerturbedConnection`
  (covariant acceleration and Grönwall kernel invariance along curves).
* `PaperLib.Riemannian.covariantDerivative_mem_iff_orthogonalComplementProj_deriv_zero`,
  `PaperLib.Riemannian.geodesic_invariance_iff_orthogonalComplementProj_deriv_zero`,
  `PaperLib.Riemannian.geodesic_invariance_iff_covariantDerivative_mem`,
  `PaperLib.Riemannian.geodesic_invariance_leviCivita_iff`: Lewis's geodesic-invariance
  criterion.
* `PaperLib.Riemannian.contMDiff_feedbackControlLaw`,
  `PaperLib.Riemannian.feedbackControlLaw_spec`,
  `PaperLib.Riemannian.existsUnique_feedbackControl_covariant`,
  `PaperLib.Riemannian.mem_distribution_of_controlled_accelerationWithin`: smoothness,
  uniqueness, and closed-loop invariance of the canonical feedback control law.

## References

* A. D. Lewis, *Affine connections and distributions with applications to nonholonomic mechanics*,
  Reports on Mathematical Physics **42** (1998), no. 1–2, 135–164.
* F. Bullo and A. D. Lewis, *Geometric Control of Mechanical Systems*, Springer, 2005, Chapter 4.
-/

public section

open Bundle CovariantDerivative Filter Function InnerProductSpace Module Set TauCeti
  TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Riemannian

section PerturbedConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

local instance instIsNormableSpaceTangentSpaceCov (x : M) :
    IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

/-- The affine connection `∇̃_v Y := ∇_v Y + (∇_v P)(Y)` obtained by perturbing `cov` by the
covariant derivative of a fibrewise endomorphism field `P`. -/
@[expose] def projectorPerturbedConnection
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    _root_.CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (fun x ↦ (cov.hom cov P x).flip)

@[simp]
theorem projectorPerturbedConnection_apply
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    projectorPerturbedConnection cov P Y x v =
      cov Y x v + cov.hom cov P x v (Y x) := rfl

theorem projectorPerturbedConnection_apply_of_mdifferentiableAt
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    projectorPerturbedConnection cov P Y x v =
      cov Y x v + (cov (fun y ↦ P y (Y y)) x v - P x (cov Y x v)) := by
  rw [projectorPerturbedConnection_apply, hom_apply cov cov hP hY v]

/-- Perturbing a smooth connection by the covariant derivative of a smooth endomorphism field
yields a smooth connection. -/
theorem contMDiffCovariantDerivative_projectorPerturbedConnection
    [T2Space M] [IsManifold I ∞ M]
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x))) :
    ContMDiffCovariantDerivative (projectorPerturbedConnection cov P) ∞ where
  contMDiff.contMDiff {Y} hY := by
    have hflip : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
          (cov.hom cov P x).flip) := fun x ↦ (contMDiff_hom cov cov hP x).clm_bundle_flip
    refine ((contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hY)).add_section
      (hflip.clm_bundle_apply (by simpa using contMDiffOn_univ.mp hY))).contMDiffOn.congr
      fun x _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E) x)
        (ContinuousLinearMap.ext fun v ↦ (projectorPerturbedConnection_apply cov P Y x v).symm)

/-- On sections taking values in `ker P`, the projector-perturbed connection acts by
`∇̃_v Y = ∇_v Y - P(∇_v Y)`. -/
theorem projectorPerturbedConnection_apply_of_mem_ker
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x)
    (hY : MDiffAt (T% Y) x)
    (hker : ∀ y, P y (Y y) = 0)
    (v : TangentSpace I x) :
    projectorPerturbedConnection cov P Y x v = cov Y x v - P x (cov Y x v) := by
  rw [projectorPerturbedConnection_apply_of_mdifferentiableAt cov hP hY v,
    show (fun y ↦ P y (Y y)) = (0 : Π y : M, TangentSpace I y) from funext hker,
    cov.zero, Pi.zero_apply, _root_.zero_apply, zero_sub, ← sub_eq_add_neg]

/-- Torsion identity for `projectorPerturbedConnection` on differentiable vector fields in `ker P`:
for a torsion-free connection `cov`, the commutator difference equals `(I - P)([X, Y])`. -/
theorem projectorPerturbedConnection_torsion_apply_of_mem_ker
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (ht : cov.IsTorsionFree)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hkerX : ∀ y, P y (X y) = 0) (hkerY : ∀ y, P y (Y y) = 0) :
    projectorPerturbedConnection cov P Y x (X x) -
        projectorPerturbedConnection cov P X x (Y x) =
      (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x) (mlieBracket I X Y x) := by
  rw [projectorPerturbedConnection_apply_of_mem_ker cov hP hY hkerY (X x),
    projectorPerturbedConnection_apply_of_mem_ker cov hP hX hkerX (Y x),
    sub_sub_sub_comm, ← map_sub, (isTorsionFree_iff cov).mp ht hX hY,
    sub_apply, ContinuousLinearMap.id_apply]

/-- Universal derivative identity for an idempotent endomorphism field `P`:
`(∇_v P)(w) - P((∇_v P)(w)) = (∇_v P)(P w)`. -/
theorem hom_proj_sub_proj_hom_proj
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {x : M}
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x)
    (hP_idem : ∀ y, (P y).comp (P y) = P y)
    (v w : TangentSpace I x) :
    cov.hom cov P x v w - P x (cov.hom cov P x v w) = cov.hom cov P x v (P x w) := by
  let Z : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hZ : MDiffAt (T% Z) x := FiberBundle.mdifferentiableAt_extend I E w
  have hZx : Z x = w := FiberBundle.extend_apply_self E w
  have h1 := hom_apply cov cov hP (hP.clm_bundle_apply hZ) v
  have h2 := hom_apply cov cov hP hZ v
  rw [hZx] at h2
  have h1' : cov.hom cov P x v (P x w) =
      cov (fun y ↦ P y (Z y)) x v - P x (cov (fun y ↦ P y (Z y)) x v) := by
    simpa only [hZx, show (fun y ↦ P y (P y (Z y))) = (fun y ↦ P y (Z y)) from
      funext fun y ↦ DFunLike.congr_fun (hP_idem y) (Z y)] using h1
  rw [h2, h1', map_sub, show P x (P x (cov Z x v)) = P x (cov Z x v) from
    DFunLike.congr_fun (hP_idem x) (cov Z x v)]
  abel

/-- Along a differentiable curve, adding an endomorphism-valued one-form `A` adds
`A (γ t) (V t) (γ'(t))` to the along-curve covariant derivative. -/
theorem alongCurveWithin_addOneForm
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    alongCurveWithin (cov.addOneForm A) γ V s t =
      alongCurveWithin cov γ V s t + A (γ t) (V t) (curveVelocityWithin I γ s t) := by
  by_cases hu : UniqueDiffWithinAt ℝ s t
  · have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
    rw [alongCurveWithin_apply, alongCurveWithin_apply,
      alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      map_add, map_add, christoffelMap_apply _ _, christoffelMap_apply _ _]
    simp only [sectionCoord_apply,
      derivWithin_extChartAt_comp γ hx hu (hasMFDerivWithinAt_curveVelocityWithin hγ),
      (trivializationAt E (TangentSpace I) (γ t)).symmL_continuousLinearMapAt (R := ℝ) hx]
    rw [show christoffelForm (Module.finBasis ℝ E) ((cov.addOneForm A).isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) (γ t)).baseSet)) (γ t) (V t) =
        christoffelForm (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn
          (s := (trivializationAt E (TangentSpace I) (γ t)).baseSet)) (γ t) (V t) +
          A (γ t) (V t) by
      rw [christoffelForm_apply _ _ hx, christoffelForm_apply _ _ hx]
      simp only [addOneForm_apply, smul_add, Finset.sum_add_distrib]
      congr 1; ext u
      have hexp := ((trivializationAt E (TangentSpace I) (γ t)).eq_sum_localFrameCoeff_smul
        (I := I) (b := Module.finBasis ℝ E) (s := fun _ ↦ V t) hx).symm
      simp only [← map_smul, ← map_sum]; rw [hexp], _root_.add_apply]; abel
  · rw [alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ hu,
      alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ hu,
      curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hu, map_zero, add_zero]

/-- Covariant acceleration of a differentiable curve with respect to the projector-perturbed
connection `projectorPerturbedConnection cov P`. -/
theorem accelerationWithin_projectorPerturbedConnection
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (γ : ℝ → M) {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t) :
    accelerationWithin (projectorPerturbedConnection cov P) γ s t =
      accelerationWithin cov γ s t +
        cov.hom cov P (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
  rw [accelerationWithin_def, accelerationWithin_def, projectorPerturbedConnection,
    alongCurveWithin_addOneForm cov _ γ (curveVelocityWithin I γ s) hγ]
  rfl

section GeodesicKernelInvariance

variable [T2Space M] [IsManifold I ∞ M]

/-- Grönwall uniqueness along a curve: if a differentiable section `W` along a `C²` curve `γ` on a
preconnected unique-differentiability domain `s` solves `D_t W(t) = B(t)(W(t))` for a continuous
family of operators `B` along `γ` and vanishes at `t₀ ∈ s`, then `W` vanishes identically on `s`. -/
private theorem eq_zero_of_alongCurveWithin_eq_clm
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {s : Set ℝ} (hs_conn : IsPreconnected s) (_hs_diff : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    {W : ∀ t, TangentSpace I (γ t)}
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s)
    {B : ∀ t, TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t)}
    (hB : ContinuousOn (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (γ r) (B r)) s)
    (hODE : ∀ t ∈ s, alongCurveWithin cov γ W s t = B t (W t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : W t₀ = 0) :
    ∀ t ∈ s, W t = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (le_refl (∞ : ℕ∞ω))
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := ∞)
  have hγ_mdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s := hγ.mdifferentiableOn (by norm_num)
  have hsymm_w : ∀ (x₀ : M) (r : ℝ), γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet →
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ r)
        (sectionCoord ℝ (F := E) γ W x₀ r) = W r := fun x₀ r hr ↦ by
    simp only [sectionCoord_apply]
    exact (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt (R := ℝ) hr (W r)
  have hlocal_zero : ∀ t₁ ∈ s, ∃ δ > 0, ∀ r ∈ s, dist r t₁ < δ → W t₁ = 0 → W r = 0 := by
    intro t₁ ht₁
    let e := trivializationAt E (TangentSpace I) (γ t₁); let b := Module.finBasis ℝ E
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn t₁ ht₁).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t₁))))
    refine ⟨δ / 2, half_pos hδ_pos, fun r hr hdist ht₁_zero ↦ ?_⟩
    by_cases hrt₁ : r = t₁
    · rwa [hrt₁]
    let a' := min t₁ r; let b' := max t₁ r
    have hab' : a' < b' := min_lt_max.mpr (Ne.symm hrt₁)
    have hIcc_sub : Icc a' b' ⊆ s := hs_conn.ordConnected.uIcc_subset ht₁ hr
    have hIcc_base : ∀ u ∈ Icc a' b', γ u ∈ e.baseSet := fun u hu ↦
      hδ_sub ⟨(convex_ball t₁ δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ_pos)
        (Metric.mem_ball.mpr (hdist.trans (half_lt_self hδ_pos))) hu, hIcc_sub hu⟩
    let w : ℝ → E := sectionCoord ℝ (F := E) γ W (γ t₁)
    have hw_diff_s : ∀ u ∈ Icc a' b', DifferentiableWithinAt ℝ w s u :=
      fun u hu ↦ differentiableWithinAt_sectionCoord γ W (hW u (hIcc_sub hu)) (hIcc_base u hu)
    have hchart_src : ∀ u ∈ Icc a' b', γ u ∈ (chartAt H (γ t₁)).source := fun u hu ↦ by
      rw [← TangentBundle.trivializationAt_baseSet (I := I) (γ t₁)]; exact hIcc_base u hu
    have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
      contMDiffCovariantDerivativeOn_of_isOpen cov e.open_baseSet
    let A : ℝ → E →L[ℝ] E := fun u ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I)
      E (TangentSpace I) (γ t₁) (γ u) (γ t₁) (γ u) (B u) -
      (christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) (γ u)).flip
        (derivWithin (extChartAt I (γ t₁) ∘ γ) (Icc a' b') u)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_snd.comp ((e.continuousLinearMap (RingHom.id ℝ) e).continuousOn.comp
          (hB.mono hIcc_sub) fun x hx ↦
            (e.continuousLinearMap (RingHom.id ℝ) e).mem_source.mpr
              ⟨hIcc_base x hx, hIcc_base x hx⟩) (mapsTo_univ _ _)).sub
        (((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn
          (((contMDiffOn_christoffelMap (I := I) (e := e) (n := ∞) b
            (cov.isCovariantDerivativeOn (s := e.baseSet))).continuousOn).comp
            (hγ.continuousOn.mono hIcc_sub) hIcc_base)).clm_apply
          ((((contMDiffOn_extChartAt (I := I) (x := γ t₁) (n := 2)).comp (hγ.mono hIcc_sub)
            hchart_src).contDiffOn).derivWithin (uniqueDiffOn_Icc hab') (m := 1)
            (by norm_num)).continuousOn))
    rw [← hsymm_w (γ t₁) r (hIcc_base r ⟨min_le_right _ _, le_max_right _ _⟩),
      show sectionCoord ℝ (F := E) γ W (γ t₁) r = w r from rfl,
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
        (fun u hu ↦ ((hw_diff_s u hu).mono hIcc_sub).hasDerivWithinAt) (fun u hu ↦ by
          have hu_s := hIcc_sub hu
          have hread := congrArg (e.continuousLinearMapAt ℝ (γ u))
            (symmL_alongCurveInChartWithin cov γ W (hIcc_base u hu)
              (hγ_mdiff u hu_s) (differentiableWithinAt_sectionCoord γ W (hW u hu_s)
                (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ u))))
          rw [e.continuousLinearMapAt_symmL (R := ℝ) (hIcc_base u hu), hODE u hu_s,
            alongCurveInChartWithin_apply] at hread
          rw [show derivWithin w (Icc a' b') u = A u (w u) by
            dsimp only [A, w]
            rw [derivWithin_subset hIcc_sub (uniqueDiffOn_Icc hab' u hu) (hw_diff_s u hu),
              eq_sub_of_add_eq hread, show e.continuousLinearMapAt ℝ (γ u) (B u (W u)) =
                ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
                  (γ t₁) (γ u) (γ t₁) (γ u) (B u) (sectionCoord ℝ (F := E) γ W (γ t₁) u) by
                simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
                  sectionCoord_apply]
                rw [e.symmL_continuousLinearMapAt (R := ℝ) (hIcc_base u hu)],
              derivWithin_subset hIcc_sub (uniqueDiffOn_Icc hab' u hu)
                ((mdifferentiableAt_extChartAt (I := I) (hchart_src u hu))
                  |>.comp_mdifferentiableWithinAt u (hγ_mdiff u hu_s)).differentiableWithinAt]; rfl]
          exact (ContinuousLinearMap.le_opNorm (A u) (w u)).trans
            (mul_le_mul_of_nonneg_right (hK u hu) (norm_nonneg _)))
        ⟨min_le_left _ _, le_max_left _ _⟩
        (by simp only [w, sectionCoord_apply, ht₁_zero, map_zero])
        r ⟨min_le_right _ _, le_max_right _ _⟩, map_zero]
  let _ : ConnectedSpace s := Subtype.connectedSpace ⟨⟨t₀, ht₀⟩, hs_conn⟩
  let A_set : Set s := {x : s | W x.1 = 0}
  have hclopen : IsClopen A_set :=
    ⟨closure_subset_iff_isClosed.mp fun x hx ↦ by
        have hx_base := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ x.1)
        have : (𝓝[A_set] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
        have hw0 : sectionCoord ℝ (F := E) γ W (γ x.1) x.1 = 0 := tendsto_nhds_unique
          (((differentiableWithinAt_sectionCoord γ W (hW x.1 x.2) hx_base).continuousWithinAt.comp
            continuous_subtype_val.continuousWithinAt (fun y _ ↦ y.2)).tendsto)
          ((tendsto_const_nhds (x := (0 : E))).congr' (Filter.eventually_of_mem
            (self_mem_nhdsWithin (s := A_set))
            fun y (hy : W y.1 = 0) ↦ by simp [sectionCoord_apply, hy]))
        change W x.1 = 0; rw [← hsymm_w (γ x.1) x.1 hx_base, hw0, map_zero],
      isOpen_iff_mem_nhds.mpr fun x hx ↦ by
        obtain ⟨δ, hδ_pos, hδ_zero⟩ := hlocal_zero x.1 x.2
        exact Filter.mem_of_superset (Metric.ball_mem_nhds x hδ_pos) fun y hy ↦
          hδ_zero y.1 y.2 (by simpa [Subtype.dist_eq] using hy) hx⟩
  exact fun t ht ↦ by
    have hmem : (⟨t, ht⟩ : s) ∈ A_set := (hclopen.eq_univ ⟨⟨t₀, ht₀⟩, h₀⟩) ▸ Set.mem_univ _
    exact hmem

/-- Shared invariance lemma: if `P` is a smooth idempotent endomorphism field and `γ` is a `C²`
curve on a preconnected unique-differentiability domain `s` satisfying
`P (γ t) (accelerationWithin cov γ s t) = - P (γ t) (cov.hom cov P (γ t) (γ'(t)) (γ'(t)))`
and `P (γ t₀) (γ'(t₀)) = 0`, then `P (γ t) (γ'(t)) = 0` throughout `s`. -/
private theorem mem_ker_curveVelocityWithin_of_proj_accelerationWithin
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x)))
    (hP_idem : ∀ x, (P x).comp (P x) = P x)
    {γ : ℝ → M} {s : Set ℝ} (hs_conn : IsPreconnected s) (hs_diff : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hacc : ∀ t ∈ s, P (γ t) (accelerationWithin cov γ s t) =
      - P (γ t) (cov.hom cov P (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : P (γ t₀) (curveVelocityWithin I γ s t₀) = 0) :
    ∀ t ∈ s, P (γ t) (curveVelocityWithin I γ s t) = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  let V : ∀ r, TangentSpace I (γ r) := curveVelocityWithin I γ s
  have hV_1 : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) 1
      (fun r ↦ TotalSpace.mk' E (E := TangentSpace I) (γ r) (V r)) s := by
    simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ s)] using
      hγ.contMDiffOn_curveVelocityLiftWithin (m := 1) le_rfl hs_diff.uniqueMDiffOn
  exact eq_zero_of_alongCurveWithin_eq_clm cov hs_conn hs_diff hγ
    ((((hP.of_le (m := 1) (by norm_num)).comp_contMDiffOn
      (hγ.of_le one_le_two)).mdifferentiableOn one_ne_zero).clm_bundle_apply
      (hV_1.mdifferentiableOn one_ne_zero))
    ((((contMDiff_hom cov cov hP).of_le (m := 1) (by norm_num)).comp_contMDiffOn
      (hγ.of_le one_le_two)).clm_bundle_apply hV_1).continuousOn (fun t ht ↦ by
      rw [alongCurveWithin_clm_apply cov γ V P (hs_diff t ht)
        ((hP (γ t)).mdifferentiableAt (by simp)) (hV_1.mdifferentiableOn one_ne_zero t ht),
        ← accelerationWithin_def, hacc t ht, ← sub_eq_add_neg,
        hom_proj_sub_proj_hom_proj cov ((hP (γ t)).mdifferentiableAt (by simp)) hP_idem]) ht₀ h₀

/-- **Geodesic kernel invariance for projector-perturbed connections.** If `P` is a smooth
projection (`P ∘ P = P`), any `C²` geodesic `γ` of `projectorPerturbedConnection cov P` on a
preconnected unique-differentiability domain `s` whose velocity lies in `ker P` at `t₀ ∈ s` has its
velocity in `ker P` at all times `t ∈ s`. -/
theorem mem_ker_curveVelocityWithin_of_accelerationWithin_projectorPerturbedConnection
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (P x)))
    (hP_idem : ∀ x, (P x).comp (P x) = P x)
    {γ : ℝ → M} {s : Set ℝ} (hs_conn : IsPreconnected s) (hs_diff : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s)
    (hgeod : ∀ t ∈ s, accelerationWithin (projectorPerturbedConnection cov P) γ s t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : P (γ t₀) (curveVelocityWithin I γ s t₀) = 0) :
    ∀ t ∈ s, P (γ t) (curveVelocityWithin I γ s t) = 0 :=
  mem_ker_curveVelocityWithin_of_proj_accelerationWithin cov hP hP_idem hs_conn hs_diff hγ
    (fun t ht ↦ by
      have h := hgeod t ht
      rw [accelerationWithin_projectorPerturbedConnection cov P γ
        (hγ.mdifferentiableOn (by norm_num) t ht)] at h
      rw [eq_neg_of_add_eq_zero_left h, map_neg]) ht₀ h₀

end GeodesicKernelInvariance

end PerturbedConnection

section LewisGeodesicInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local instance instIsNormableSpaceTangentSpaceLewis (x : M) :
    IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

/-- Local geodesic existence for an arbitrary smooth affine connection `cov` on a smooth
boundaryless Hausdorff manifold. -/
private theorem exists_local_geodesic_covariantDerivative
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (x₀ : M) (v₀ : TangentSpace I x₀) :
    ∃ a b : ℝ, a < b ∧ (0 : ℝ) ∈ Set.Ioo a b ∧ ∃ γ : ℝ → M,
      γ 0 = x₀ ∧ curveVelocityWithin I γ (Set.Ioo a b) 0 = v₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.Ioo a b) ∧
      ∀ t ∈ Set.Ioo a b, accelerationWithin cov γ (Set.Ioo a b) t = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (le_refl (∞ : ℕ∞ω))
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle (n := ∞)
  let e := trivializationAt E (TangentSpace I) x₀; let b := Module.finBasis ℝ E
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let W : Set E := interior (extChartAt I x₀).target
  let Γ_E : E → E →L[ℝ] E →L[ℝ] E := fun z ↦
    christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) ((extChartAt I x₀).symm z)
  have hΓ_cont : ContDiffOn ℝ ∞ Γ_E W := by
    have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
      contMDiffCovariantDerivativeOn_of_isOpen cov e.open_baseSet
    exact ((contMDiffOn_christoffelMap (I := I) (e := e) (n := ∞) b
      (cov.isCovariantDerivativeOn (s := e.baseSet))).comp
      ((contMDiffOn_extChartAt_symm (I := I) x₀).mono interior_subset) fun z hz ↦ by
        rw [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I) (x := x₀)]
        exact (extChartAt I x₀).map_target (interior_subset hz)).contDiffOn
  let F : E × E → E × E := fun p ↦ (p.2, - Γ_E p.1 p.2 p.2)
  have hF : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) F (W ×ˢ Set.univ) := contDiff_snd.contDiffOn.prodMk
    (((hΓ_cont.comp contDiff_fst.contDiffOn (fun _ hp ↦ (Set.mem_prod.mp hp).1)).clm_apply
      contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg
  let w₀ : E := e.continuousLinearMapAt ℝ x₀ v₀; let p₀ : E × E := (extChartAt I x₀ x₀, w₀)
  have hint : extChartAt I x₀ x₀ ∈ W :=
    I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I))
  obtain ⟨ψ, hψ, hψ0, _, hψderiv⟩ := ODE.exists_contDiffAt_localFlow (n := (⊤ : ℕ∞))
    F hF (a := p₀) ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨hint, mem_univ _⟩)
  have hψ_at : ContDiffAt ℝ ∞ (ψ p₀) 0 :=
    (by simpa using hψ : ContDiffAt ℝ ∞ (fun q : (E × E) × ℝ ↦ ψ q.1 q.2) (p₀, 0)).comp
      0 (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨u₀, hu₀, hψ_on⟩ := hψ_at.contDiffOn (m := 2) (by norm_num) (by simp)
  have hderiv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (ψ p₀) (F (ψ p₀ t)) t := by
    rw [nhds_prod_eq, eventually_prod_iff] at hψderiv
    obtain ⟨u₁, hu₁, _, ht₁, hderiv⟩ := hψderiv
    filter_upwards [ht₁] with t ht
    exact hderiv (mem_of_mem_nhds hu₁) ht
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu₀
    (Filter.inter_mem hderiv_ev
      ((hψ_at.continuousAt.fst).eventually
        (isOpen_interior.mem_nhds (by simpa only [hψ0 p₀, p₀] using hint)))))
  let s : Set ℝ := Set.Ioo (-ε) ε
  have hs_ball : s ⊆ Metric.ball 0 ε := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
  have h0s : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have hfst : ∀ r ∈ s, HasDerivAt (fun u ↦ (ψ p₀ u).1) (ψ p₀ r).2 r := fun r hr ↦
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r (hε (hs_ball hr)).2.1
  have hψ_W : ∀ t ∈ s, (ψ p₀ t).1 ∈ W := fun t ht ↦ (hε (hs_ball ht)).2.2
  let γ : ℝ → M := fun t ↦ (extChartAt I x₀).symm ((ψ p₀ t).1)
  have hγ_cont : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s :=
    ((contMDiffOn_extChartAt_symm (I := I) x₀).mono interior_subset).comp
      (contDiff_fst.contDiffOn.comp
        (fun t ht ↦ (hψ_on.contDiffWithinAt (hε (hs_ball ht)).1).mono
          (fun r hr ↦ (hε (hs_ball hr)).1)) (fun _ _ ↦ mem_univ _)).contMDiffOn hψ_W
  have hφγ : ∀ t ∈ s, extChartAt I x₀ (γ t) = (ψ p₀ t).1 :=
    fun t ht ↦ (extChartAt I x₀).right_inv (interior_subset (hψ_W t ht))
  have hγ0 : γ 0 = x₀ := by simp only [γ, hψ0 p₀, p₀]; exact (extChartAt I x₀).left_inv (by simp)
  refine ⟨-ε, ε, by linarith, h0s, γ, hγ0, ?_, hγ_cont, fun t ht ↦ ?_⟩
  · have h1 := derivWithin_extChartAt_comp γ
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ 0))
      (uniqueDiffOn_Ioo (-ε) ε 0 h0s)
      (hasMFDerivWithinAt_curveVelocityWithin (hγ_cont.mdifferentiableOn (by norm_num) 0 h0s))
    have hpt : (extChartAt I (γ 0) ∘ γ) 0 = (ψ p₀ 0).1 := by
      simp only [Function.comp_apply]; have h0 := hφγ 0 h0s
      generalize hy : γ 0 = y at h0 ⊢; cases hγ0.symm.trans hy; exact h0
    have hderiv0 : derivWithin (extChartAt I (γ 0) ∘ γ) s 0 = w₀ := by
      rw [Filter.EventuallyEq.derivWithin_eq (Filter.eventually_of_mem self_mem_nhdsWithin
          fun t ht ↦ by simp only [Function.comp_apply, hγ0]; exact hφγ t ht) hpt,
        derivWithin_of_mem_nhds (Ioo_mem_nhds h0s.1 h0s.2), (hfst 0 h0s).deriv, hψ0 p₀]
    have hheq : HEq (curveVelocityWithin I γ s 0) v₀ :=
      ((fun (y : M) (w : TangentSpace I y) (hy : y = x₀)
          (hw : (trivializationAt E (TangentSpace I) y).continuousLinearMapAt ℝ y w = w₀) ↦ by
        subst hy
        have hsymm := congrArg (e.symmL ℝ y) hw
        rw [e.symmL_continuousLinearMapAt (R := ℝ) hx₀e,
          e.symmL_continuousLinearMapAt (R := ℝ) hx₀e] at hsymm
        exact heq_of_eq hsymm) :
        ∀ (y : M) (w : TangentSpace I y), y = x₀ →
          (trivializationAt E (TangentSpace I) y).continuousLinearMapAt ℝ y w = w₀ →
          HEq w v₀)
        (γ 0) (curveVelocityWithin I γ s 0) hγ0 (h1.symm.trans hderiv0)
    exact eq_of_heq hheq
  · rw [accelerationWithin_eq_symmL cov γ (uniqueDiffOn_Ioo (-ε) ε) hγ_cont ht (by
      rw [TangentBundle.trivializationAt_baseSet (I := I), ← extChartAt_source (I := I) (x := x₀)]
      exact (extChartAt I x₀).map_target (interior_subset (hψ_W t ht)))]
    have hcongr_s : ∀ r ∈ s, derivWithin (extChartAt I x₀ ∘ γ) s r = (ψ p₀ r).2 := fun r hr ↦ by
      have hJr : s ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
      rw [derivWithin_of_mem_nhds hJr]
      change deriv (fun u ↦ extChartAt I x₀ (γ u)) r = (ψ p₀ r).2
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hJr fun u hu ↦ hφγ u hu),
        (hfst r hr).deriv]
    change e.symmL ℝ (γ t) (derivWithin (derivWithin (extChartAt I x₀ ∘ γ) s) s t +
      christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) (γ t)
        (derivWithin (extChartAt I x₀ ∘ γ) s t) (derivWithin (extChartAt I x₀ ∘ γ) s t)) = 0
    rw [hcongr_s t ht, derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2),
      Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ hcongr_s r hr),
      show deriv (fun r ↦ (ψ p₀ r).2) t = - Γ_E (ψ p₀ t).1 (ψ p₀ t).2 (ψ p₀ t).2 from
        ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hε (hs_ball ht)).2.1).deriv,
      show Γ_E (ψ p₀ t).1 =
        christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) (γ t) by simp [Γ_E, γ],
      neg_add_cancel, map_zero]

section WithMetric

variable [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Tangency of `cov Y x (Y x)` for all smooth sections `Y` of `D` is equivalent to the vanishing
of `(∇_v (orthogonalComplementProj D))(v)` on `D`. -/
theorem covariantDerivative_mem_iff_orthogonalComplementProj_deriv_zero
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (∀ Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → (∀ x, Y x ∈ D x) →
        ∀ x, cov Y x (Y x) ∈ D x) ↔
      ∀ (x : M) (v : D x), cov.hom cov (orthogonalComplementProj D) x v v = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hP := contMDiff_orthogonalComplementProj hD
  refine ⟨fun htan x v ↦ ?_, fun hhom Y hY hYD x ↦ ?_⟩
  · obtain ⟨U, hU, hx, V, hV, hVD, hVx⟩ := hD.exists_contMDiffOn_apply_eq v
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
      (hU.mem_nhds hx)
    let Y : Π y : M, TangentSpace I y := (ρ : M → ℝ) • V
    have hYD : ∀ y, Y y ∈ D y := fun y ↦ by
      by_cases hy : y ∈ U
      · exact (D y).smul_mem (ρ y) (hVD y hy)
      · simp [Y, image_eq_zero_of_notMem_tsupport (f := (ρ : M → ℝ)) fun h ↦ hy (hρ h)]
    have hhom := hom_apply cov cov ((hP x).mdifferentiableAt (by simp))
      (((ρ.contMDiff.of_le ENat.LEInfty.out).contMDiffOn.smul_section_of_tsupport
        hU hρ hV x).mdifferentiableAt (by simp)) v
    change cov.hom cov (orthogonalComplementProj D) x v (Y x) =
      cov (fun y ↦ orthogonalComplementProj D y (Y y)) x v -
        orthogonalComplementProj D x (cov Y x v) at hhom
    rw [show Y x = v by simp [Y, hVx], show (fun y ↦ orthogonalComplementProj D y (Y y)) =
      (0 : Π y : M, TangentSpace I y) from funext fun y ↦
        (orthogonalComplementProj_eq_zero_iff D y (Y y)).mpr (hYD y), cov.zero] at hhom
    simpa [(orthogonalComplementProj_eq_zero_iff D x (cov Y x v)).mpr (by
      simpa only [show Y x = v by simp [Y, hVx]] using htan Y
        ((ρ.contMDiff.of_le ENat.LEInfty.out).contMDiffOn.smul_section_of_tsupport hU hρ hV)
        hYD x)] using hhom
  · have h1 := hom_apply cov cov
      ((hP x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) (Y x)
    rw [hhom x ⟨Y x, hYD x⟩, show (fun y ↦ orthogonalComplementProj D y (Y y)) =
      (0 : Π y : M, TangentSpace I y) from funext fun y ↦
        (orthogonalComplementProj_eq_zero_iff D y (Y y)).mpr (hYD y), cov.zero] at h1
    exact (orthogonalComplementProj_eq_zero_iff D x (cov Y x (Y x))).mp (by simpa using h1.symm)

/-- **Lewis's geodesic-invariance criterion (projector form).** On a smooth boundaryless
Riemannian manifold, a smooth distribution `D` is geodesically invariant with respect to a smooth
connection `cov` if and only if `(∇_v (orthogonalComplementProj D))(v) = 0` for all `v ∈ D`. -/
theorem geodesic_invariance_iff_orthogonalComplementProj_deriv_zero
    [I.Boundaryless]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    (∀ (a b : ℝ) (γ : ℝ → M), a < b → (0 : ℝ) ∈ Set.Ioo a b →
        ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.Ioo a b) →
        (∀ t ∈ Set.Ioo a b, accelerationWithin cov γ (Set.Ioo a b) t = 0) →
        curveVelocityWithin I γ (Set.Ioo a b) 0 ∈ D (γ 0) →
        ∀ t ∈ Set.Ioo a b, curveVelocityWithin I γ (Set.Ioo a b) t ∈ D (γ t)) ↔
      ∀ (x : M) (v : D x), cov.hom cov (orthogonalComplementProj D) x v v = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hP := contMDiff_orthogonalComplementProj hD
  refine ⟨fun hgeod x v ↦ ?_, fun hhom a b γ hab h0 hγ_cont hacc hvel0 t ht ↦ ?_⟩
  · obtain ⟨a, b, hab, h0, γ, hγ0, hvel0, hγ_cont, hacc⟩ :=
      exists_local_geodesic_covariantDerivative cov x v.1
    have hinv := hgeod a b γ hab h0 hγ_cont hacc (by rw [hγ0, hvel0]; exact v.2)
    let V : ∀ t, TangentSpace I (γ t) := curveVelocityWithin I γ (Set.Ioo a b)
    let W : ∀ t, TangentSpace I (γ t) := fun t ↦ orthogonalComplementProj D (γ t) (V t)
    have hV_mdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
        (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Set.Ioo a b) := by
      simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ (Set.Ioo a b))] using
        (hγ_cont.contMDiffOn_curveVelocityLiftWithin (m := 1) le_rfl
          (uniqueDiffOn_Ioo a b).uniqueMDiffOn).mdifferentiableOn one_ne_zero
    have hW_deriv : alongCurveWithin cov γ W (Set.Ioo a b) 0 = 0 := by
      rw [alongCurveWithin_congr cov γ W (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
            (orthogonalComplementProj_eq_zero_iff D (γ r) (V r)).mpr (hinv r hr))
          ((orthogonalComplementProj_eq_zero_iff D (γ 0) (V 0)).mpr (hinv 0 h0)),
        alongCurveWithin_zero]
    rw [alongCurveWithin_clm_apply cov γ V (orthogonalComplementProj D) (uniqueDiffOn_Ioo a b 0 h0)
      ((hP (γ 0)).mdifferentiableAt (by simp)) (hV_mdiff 0 h0),
      ← accelerationWithin_def, hacc 0 h0, map_zero, add_zero] at hW_deriv
    exact (fun (y : M) (w : TangentSpace I y) (hy : y = x) (hw : HEq w v.1)
        (h : cov.hom cov (orthogonalComplementProj D) y w w = 0) ↦ by
      subst hy; cases eq_of_heq hw; exact h)
      (γ 0) (curveVelocityWithin I γ (Set.Ioo a b) 0) hγ0 (heq_of_eq hvel0) hW_deriv
  · let V : ∀ r, TangentSpace I (γ r) := curveVelocityWithin I γ (Set.Ioo a b)
    let W : ∀ r, TangentSpace I (γ r) := fun r ↦ orthogonalComplementProj D (γ r) (V r)
    let u : ∀ r, TangentSpace I (γ r) := fun r ↦ orthogonalProj D (γ r) (V r)
    have hV_1 : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) 1
        (fun r ↦ TotalSpace.mk' E (E := TangentSpace I) (γ r) (V r)) (Set.Ioo a b) := by
      simpa only [funext (curveVelocityLiftWithin_apply (I := I) γ (Set.Ioo a b))] using
        hγ_cont.contMDiffOn_curveVelocityLiftWithin (m := 1) le_rfl
          (uniqueDiffOn_Ioo a b).uniqueMDiffOn
    have hV_mdiff := hV_1.mdifferentiableOn one_ne_zero
    have hhom_γ : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
        (fun r ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
          (γ r) (cov.hom cov (orthogonalComplementProj D) (γ r))) (Set.Ioo a b) :=
      ((contMDiff_hom cov cov hP).of_le (m := 1) (by norm_num)).comp_contMDiffOn
        (hγ_cont.of_le one_le_two)
    have hODE : ∀ r ∈ Set.Ioo a b, alongCurveWithin cov γ W (Set.Ioo a b) r =
        (cov.hom cov (orthogonalComplementProj D) (γ r) (u r) +
          (cov.hom cov (orthogonalComplementProj D) (γ r)).flip (V r)) (W r) := fun r hr ↦ by
      rw [alongCurveWithin_clm_apply cov γ V (orthogonalComplementProj D)
        (uniqueDiffOn_Ioo a b r hr) ((hP (γ r)).mdifferentiableAt (by simp)) (hV_mdiff r hr),
        ← accelerationWithin_def, hacc r hr, map_zero, add_zero]
      have hsplit : V r = u r + W r := (orthogonalProj_add_complement D (γ r) (V r)).symm
      calc cov.hom cov (orthogonalComplementProj D) (γ r) (V r) (V r)
          = cov.hom cov (orthogonalComplementProj D) (γ r) (u r + W r) (u r + W r) := by
            rw [← hsplit]
        _ = cov.hom cov (orthogonalComplementProj D) (γ r) (u r) (u r) +
              cov.hom cov (orthogonalComplementProj D) (γ r) (u r) (W r) +
              cov.hom cov (orthogonalComplementProj D) (γ r) (W r) (u r + W r) := by
            simp only [map_add, _root_.add_apply]; abel
        _ = _ := by
            rw [hhom (γ r) ⟨u r, orthogonalProj_mem D (γ r) (V r)⟩, zero_add, ← hsplit]; rfl
    have hflip_γ : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
        (fun r ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
          (γ r) (cov.hom cov (orthogonalComplementProj D) (γ r)).flip) (Set.Ioo a b) :=
      fun r hr ↦ (hhom_γ r hr).clm_bundle_flip
    have hB_sum : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun r ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) (γ r)
          (cov.hom cov (orthogonalComplementProj D) (γ r) (u r) +
            (cov.hom cov (orthogonalComplementProj D) (γ r)).flip (V r))) (Set.Ioo a b) :=
      (hhom_γ.clm_bundle_apply
        ((((contMDiff_orthogonalProj hD).of_le (m := 1) (by norm_num)).comp_contMDiffOn
          (hγ_cont.of_le one_le_two)).clm_bundle_apply hV_1)).add_sectionAlong
        (hflip_γ.clm_bundle_apply hV_1)
    exact (orthogonalComplementProj_eq_zero_iff D (γ t) (V t)).mp
      (eq_zero_of_alongCurveWithin_eq_clm cov isPreconnected_Ioo (uniqueDiffOn_Ioo a b) hγ_cont
        ((((hP.of_le (m := 1) (by norm_num)).comp_contMDiffOn
          (hγ_cont.of_le one_le_two)).mdifferentiableOn one_ne_zero).clm_bundle_apply hV_mdiff)
        hB_sum.continuousOn hODE h0
        ((orthogonalComplementProj_eq_zero_iff D (γ 0) (V 0)).mpr hvel0) t ht)

/-- **Lewis's geodesic-invariance criterion.** On a smooth boundaryless Riemannian manifold, a
smooth distribution `D` is geodesically invariant with respect to a smooth connection `cov` if and
only if `cov Y x (Y x) ∈ D x` for every smooth vector field `Y` tangent to `D`. -/
theorem geodesic_invariance_iff_covariantDerivative_mem
    [I.Boundaryless]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    (∀ (a b : ℝ) (γ : ℝ → M), a < b → (0 : ℝ) ∈ Set.Ioo a b →
        ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Set.Ioo a b) →
        (∀ t ∈ Set.Ioo a b, accelerationWithin cov γ (Set.Ioo a b) t = 0) →
        curveVelocityWithin I γ (Set.Ioo a b) 0 ∈ D (γ 0) →
        ∀ t ∈ Set.Ioo a b, curveVelocityWithin I γ (Set.Ioo a b) t ∈ D (γ t)) ↔
      ∀ Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → (∀ x, Y x ∈ D x) →
        ∀ x, cov Y x (Y x) ∈ D x :=
  (geodesic_invariance_iff_orthogonalComplementProj_deriv_zero hD cov).trans
    (covariantDerivative_mem_iff_orthogonalComplementProj_deriv_zero hD cov).symm

/-- **Lewis's geodesic-invariance criterion for Riemannian geodesics.** A smooth distribution `D`
on a smooth boundaryless Riemannian manifold is geodesically invariant for the Levi-Civita
connection if and only if `∇_Y Y` is tangent to `D` for every smooth vector field `Y` in `D`. -/
theorem geodesic_invariance_leviCivita_iff
    [I.Boundaryless] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D) :
    (∀ (a b : ℝ) (γ : ℝ → M), a < b → (0 : ℝ) ∈ Set.Ioo a b →
        IsGeodesicCurveOn I γ (Set.Ioo a b) →
        curveVelocityWithin I γ (Set.Ioo a b) 0 ∈ D (γ 0) →
        ∀ t ∈ Set.Ioo a b, curveVelocityWithin I γ (Set.Ioo a b) t ∈ D (γ t)) ↔
      ∀ Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% Y) → (∀ x, Y x ∈ D x) →
        ∀ x, leviCivitaConnection I M Y x (Y x) ∈ D x := by
  rw [← geodesic_invariance_iff_covariantDerivative_mem hD (leviCivitaConnection I M)]
  exact ⟨fun h a b γ hab h0 hγ_cont hacc hvel0 t ht ↦
      h a b γ hab h0 ⟨uniqueDiffOn_Ioo a b, hγ_cont, hacc⟩ hvel0 t ht,
    fun h a b γ hab h0 hγ hvel0 t ht ↦
      h a b γ hab h0 hγ.contMDiffOn (fun r hr ↦ hγ.accelerationWithin_eq_zero r hr) hvel0 t ht⟩

end WithMetric

section FeedbackControl

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- Canonical smooth feedback control law on the tangent bundle associated with a connection
`cov`, complementary distributions `D` and `F`, and a local frame `Y` of `F` on `U`. -/
@[expose] def feedbackControlLaw {n : ℕ∞ω} {m : ℕ}
    {D F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hCompl : ∀ x, IsCompl (D x) (F x))
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U)
    (z : TangentBundle I M) : Fin m → ℝ :=
  fun a ↦ - frameProjectionCoords hCompl hY z.proj
    (cov.hom cov (complementaryProjRight hCompl) z.proj z.2 z.2) a

@[simp]
theorem feedbackControlLaw_apply {n : ℕ∞ω} {m : ℕ}
    {D F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hCompl : ∀ x, IsCompl (D x) (F x))
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I n F Y U)
    (z : TangentBundle I M) (a : Fin m) :
    feedbackControlLaw cov hCompl hY z a =
      - frameProjectionCoords hCompl hY z.proj
        (cov.hom cov (complementaryProjRight hCompl) z.proj z.2 z.2) a := rfl

/-- The canonical feedback control law is smooth on the inverse image `proj ⁻¹' U` of the
complement frame domain in the tangent bundle. -/
theorem contMDiff_feedbackControlLaw [T2Space M] [IsManifold I ∞ M] {k m : ℕ}
    {D F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (hF : TauCeti.IsContMDiffDistribution I ∞ m F)
    (hCompl : ∀ x, IsCompl (D x) (F x))
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U) :
    ContMDiffOn I.tangent 𝓘(ℝ, Fin m → ℝ) ∞
      (feedbackControlLaw cov hCompl hY) (Bundle.TotalSpace.proj ⁻¹' U) := by
  have hproj : ContMDiff I.tangent I ∞ (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    Bundle.contMDiff_proj _
  have hpos : ContMDiffOn I.tangent 𝓘(ℝ, Fin m → ℝ) ∞
      (fun z : TangentBundle I M ↦ frameProjectionCoords hCompl hY z.proj
        (cov.hom cov (complementaryProjRight hCompl) z.proj z.2 z.2))
      (Bundle.TotalSpace.proj ⁻¹' U) := fun z₀ hz₀ ↦ by
    let e := trivializationAt E (TangentSpace I) z₀.proj
    have hz₀e : z₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z₀.proj
    have hid : ContMDiff I.tangent (I.prod 𝓘(ℝ, E)) ∞
        (fun z : TangentBundle I M ↦ (z : TotalSpace E (TangentSpace I))) := contMDiff_id
    have hvec : ContMDiff I.tangent (I.prod 𝓘(ℝ, E)) ∞
        (fun z : TangentBundle I M ↦ TotalSpace.mk' E (E := TangentSpace I) z.proj
          (cov.hom cov (complementaryProjRight hCompl) z.proj z.2 z.2)) :=
      (((contMDiff_hom cov cov (contMDiff_complementaryProjRight hD hF hCompl)).comp
        hproj).clm_bundle_apply hid).clm_bundle_apply hid
    have hpt : ∀ z : TangentBundle I M, z.proj ∈ e.baseSet →
        (ContinuousLinearMap.inCoordinates E (TangentSpace I) (Fin m → ℝ)
          (Bundle.Trivial M (Fin m → ℝ)) z₀.proj z.proj z₀.proj z.proj
          (frameProjectionCoords hCompl hY z.proj)) ((e ⟨z.proj,
            cov.hom cov (complementaryProjRight hCompl) z.proj z.2 z.2⟩).2) =
        frameProjectionCoords hCompl hY z.proj
          (cov.hom cov (complementaryProjRight hCompl) z.proj z.2 z.2) := fun z hz ↦ by
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        Bundle.Trivial.fiberBundle_trivializationAt']
      rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
        ← e.continuousLinearMapAt_apply_of_mem ℝ hz, e.symmL_continuousLinearMapAt (R := ℝ) hz]
      rfl
    exact (((contMDiffWithinAt_hom_bundle _).mp
        (contMDiffOn_frameProjectionCoords hD hCompl hU hY z₀.proj hz₀)).2.comp z₀
        hproj.contMDiffAt.contMDiffWithinAt (fun _ hz ↦ hz) |>.clm_apply
      (contMDiffWithinAt_totalSpace_iff.mp (hvec.contMDiffOn z₀ hz₀)).2).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (hproj.continuous.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hz₀e))] with z hz; exact (hpt z hz).symm) (hpt z₀ hz₀e).symm
  exact hpos.neg

/-- **Feedback control law specification.** On the complement frame domain `U`:
1. For any `x ∈ U` and `v ∈ D x`, `u = feedbackControlLaw cov hCompl hY ⟨x, v⟩` annihilates
   `(∇_v P_F)(v) + ∑ a, u a • Y a x = 0`.
2. For any differentiable section `V` of `D` near `x ∈ U`, `cov V x (V x) - ∑ a, u a • Y a x ∈ D x`
   holds if and only if `u = feedbackControlLaw cov hCompl hY ⟨x, V x⟩`. -/
theorem feedbackControlLaw_spec {m : ℕ}
    {D F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hCompl : ∀ x, IsCompl (D x) (F x))
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U)
    {x : M} (hx : x ∈ U) :
    (∀ v ∈ D x,
      cov.hom cov (complementaryProjRight hCompl) x v v +
        ∑ a, feedbackControlLaw cov hCompl hY (TotalSpace.mk' E x v) a • Y a x = 0) ∧
    (∀ (V : Π y : M, TangentSpace I y),
      MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        (complementaryProjRight hCompl y)) x →
      MDiffAt (T% V) x → (∀ y, V y ∈ D y) → ∀ u : Fin m → ℝ,
        cov V x (V x) - ∑ a, u a • Y a x ∈ D x ↔
          u = feedbackControlLaw cov hCompl hY (TotalSpace.mk' E x (V x))) := by
  have hP_idem := complementaryProjRight_idempotent hCompl
  refine ⟨fun v hv ↦ ?_, fun V hP hV hVD u ↦ ?_⟩
  · have hhom_mem : cov.hom cov (complementaryProjRight hCompl) x v v ∈ F x := by
      by_cases hP_mdiff : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
          (complementaryProjRight hCompl y)) x
      · have hproj := hom_proj_sub_proj_hom_proj cov hP_mdiff hP_idem v v
        rw [(complementaryProjRight_eq_zero_iff hCompl x v).mpr hv, map_zero, sub_eq_zero] at hproj
        exact (complementaryProjRight_eq_self_iff hCompl x _).mp hproj.symm
      · rw [hom_eq_zero_of_not_mdifferentiableAt cov cov hP_mdiff]; simp
    simp only [feedbackControlLaw_apply, neg_smul, Finset.sum_neg_distrib,
      sum_frameProjectionCoords_smul hCompl hY hx,
      (complementaryProjRight_eq_self_iff hCompl x _).mpr hhom_mem, add_neg_cancel]
  · have hhom := hom_apply cov cov hP hV (V x)
    rw [show (fun y ↦ complementaryProjRight hCompl y (V y)) =
      (0 : Π y : M, TangentSpace I y) from funext fun y ↦
        (complementaryProjRight_eq_zero_iff hCompl y (V y)).mpr (hVD y), cov.zero] at hhom
    have hP_cov : complementaryProjRight hCompl x (cov V x (V x)) =
        - cov.hom cov (complementaryProjRight hCompl) x (V x) (V x) :=
      neg_eq_iff_eq_neg.mp (by simpa using hhom.symm)
    rw [← complementaryProjRight_eq_zero_iff hCompl x, map_sub,
      show complementaryProjRight hCompl x (∑ a, u a • Y a x) = ∑ a, u a • Y a x by
        rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
          rw [map_smul, (complementaryProjRight_eq_self_iff hCompl x (Y a x)).mpr
            (hY.isSubbundleFrameOn.apply_mem a hx)], hP_cov, sub_eq_zero]
    refine ⟨fun heq ↦ funext fun a ↦ ?_, fun hu ↦ ?_⟩
    · have harg := congrArg (fun w ↦ frameProjectionCoords hCompl hY x w a) heq
      simpa only [map_neg, Pi.neg_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, frameProjectionCoords_apply_frame hCompl hY hx, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, feedbackControlLaw_apply] using harg.symm
    · subst hu
      have hproj := hom_proj_sub_proj_hom_proj cov hP hP_idem (V x) (V x)
      rw [(complementaryProjRight_eq_zero_iff hCompl x (V x)).mpr (hVD x),
        map_zero, sub_eq_zero] at hproj
      simp only [feedbackControlLaw_apply, neg_smul, Finset.sum_neg_distrib,
        sum_frameProjectionCoords_smul hCompl hY hx, hproj.symm]

/-- **Existence and uniqueness of the covariant feedback control.** On the complement frame domain
`U`, for any differentiable section `V` of `D`, there is a unique control vector `u : Fin m → ℝ`
such that `cov V x (V x) - ∑ a, u a • Y a x ∈ D x`, given by `feedbackControlLaw`. -/
theorem existsUnique_feedbackControl_covariant {m : ℕ}
    {D F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hCompl : ∀ x, IsCompl (D x) (F x))
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U)
    {x : M} (hx : x ∈ U)
    (V : Π y : M, TangentSpace I y)
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (complementaryProjRight hCompl y)) x)
    (hV : MDiffAt (T% V) x) (hVD : ∀ y, V y ∈ D y) :
    ∃! u : Fin m → ℝ, cov V x (V x) - ∑ a, u a • Y a x ∈ D x :=
  ⟨feedbackControlLaw cov hCompl hY (TotalSpace.mk' E x (V x)),
    ((feedbackControlLaw_spec hCompl cov hY hx).2 V hP hV hVD _).mpr rfl,
    fun u hu ↦ ((feedbackControlLaw_spec hCompl cov hY hx).2 V hP hV hVD u).mp hu⟩

/-- **Closed-loop distribution invariance.** Along any `C²` curve `γ` in the complement frame
domain `U` driven by `feedbackControlLaw`, if the initial velocity lies in `D`, then the velocity
remains in `D` for all times in the interval. -/
theorem mem_distribution_of_controlled_accelerationWithin [T2Space M] [IsManifold I ∞ M]
    {k m : ℕ} {D F : (x : M) → Submodule ℝ (TangentSpace I x)}
    (hD : TauCeti.IsContMDiffDistribution I ∞ k D)
    (hF : TauCeti.IsContMDiffDistribution I ∞ m F)
    (hCompl : ∀ x, IsCompl (D x) (F x))
    (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {Y : Fin m → Π x : M, TangentSpace I x} {U : Set M}
    (hY : TauCeti.IsDistributionFrameOn I ∞ F Y U)
    {γ : ℝ → M} {s : Set ℝ} (hs_conn : IsPreconnected s) (hs_diff : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ s) (hγU : MapsTo γ s U)
    (hctrl : ∀ t ∈ s, accelerationWithin cov γ s t =
      ∑ a, feedbackControlLaw cov hCompl hY (curveVelocityLiftWithin I γ s t) a • Y a (γ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : curveVelocityWithin I γ s t₀ ∈ D (γ t₀)) :
    ∀ t ∈ s, curveVelocityWithin I γ s t ∈ D (γ t) :=
  fun t ht ↦ (complementaryProjRight_eq_zero_iff hCompl (γ t) _).mp
    (mem_ker_curveVelocityWithin_of_proj_accelerationWithin cov
      (contMDiff_complementaryProjRight hD hF hCompl) (complementaryProjRight_idempotent hCompl)
      hs_conn hs_diff hγ (fun r hr ↦ by
        simp only [hctrl r hr, curveVelocityLiftWithin_apply, feedbackControlLaw_apply, neg_smul,
          Finset.sum_neg_distrib, sum_frameProjectionCoords_smul hCompl hY (hγU hr), map_neg,
          complementaryProjRight_apply_right])
      ht₀ ((complementaryProjRight_eq_zero_iff hCompl (γ t₀) _).mpr h₀) t ht)

end FeedbackControl

end LewisGeodesicInvariance

end PaperLib.Riemannian
