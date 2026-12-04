module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.Finsler.Isoparametric
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Homothetic Flows, Local Riemannian Homotheties, and Mean-Curvature Scaling

Manifold-level differential-geometric infrastructure for homothetic vector fields, local Riemannian
homotheties, Levi-Civita connection and divergence invariance under constant metric scaling,
slice-intrinsic mean-curvature invariance on regular level sets, and localized mean-curvature
scaling laws along homothetic flows.

## Main declarations

- **Homothetic flow scaling**:
  `TauCeti.Manifold.IsHomotheticFieldWith.hasDerivAt_exp_mul_inner_variationField_self`,
  `TauCeti.Manifold.IsHomotheticFieldWith.norm_variationField_eq`,
  `TauCeti.Manifold.IsHomotheticFieldWith.norm_mfderiv_flowOf`,
  `TauCeti.Manifold.IsHomotheticFieldWith.inner_mfderiv_flowOf`.
- **Local Riemannian homotheties & divergence/mean-curvature scaling**:
  `TauCeti.Manifold.IsLocalRiemannianHomothety`,
  `TauCeti.Manifold.IsLocalRiemannianHomothety.mfderiv_leviCivitaConnection_mpullback`,
  `TauCeti.Manifold.IsLocalRiemannianHomothety.divergence_apply`,
  `TauCeti.Manifold.IsLocalRiemannianHomothety.riemannianMeanCurvature_of_mpullback_eq`,
  `TauCeti.Manifold.leviCivitaConnection_eq_of_eqOn_regularLevel`,
  `TauCeti.Manifold.riemannianMeanCurvature_eq_of_eqOn_regularLevel`,
  `TauCeti.Manifold.IsHomotheticFieldWith.isLocalRiemannianHomothety_flowOf_open`,
  `TauCeti.Manifold.IsHomotheticFieldWith.isLocalRiemannianHomothety_flowOf`,
  `TauCeti.Manifold.IsHomotheticFieldWith.riemannianMeanCurvature_flowOf_on_regularLevel`,
  `TauCeti.Manifold.IsHomotheticFieldWith.riemannianMeanCurvature_flowOf`.
- **Witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `TauCeti.Manifold.isLocalRiemannianHomothety_smul_euclideanTwo`,
  `TauCeti.Manifold.not_isLocalRiemannianHomothety_anisotropic_euclideanTwo`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Set VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Homothetic Flows and Metric Scaling -/

section HomotheticFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {c : ℝ} {W : Π x : M, TangentSpace I x} {F : ℝ → ℝ → M} {t : ℝ}

/-- In a `C²` family of integral curves of a homothetic field with constant `c`, the rescaled
squared norm `e^{-2 c r} ‖V(r)‖²` has zero time derivative. -/
theorem IsHomotheticFieldWith.hasDerivAt_exp_mul_inner_variationField_self
    (h : IsHomotheticFieldWith I c W)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hcurve : ∀ᶠ q in 𝓝 0, curveVelocity I (F q) t = W (F q t)) :
    HasDerivAt
      (fun r ↦ Real.exp (-2 * c * r) * inner ℝ (variationField I F r) (variationField I F r))
      0 t := by
  have hcompat := isMetricCompatible_leviCivitaConnection (M := M) I
  have htor : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have hself : inner ℝ (leviCivitaConnection I M W (F 0 t) (variationField I F t))
      (variationField I F t) =
      c * inner ℝ (variationField I F t) (variationField I F t) := by
    simpa only [real_inner_self_eq_norm_sq] using
      h.isConformalKillingFieldWith.inner_covariantDerivative_self hcompat
        (torsion_leviCivitaConnection_eq_zero I) (F 0 t) (variationField I F t)
  have hp := hcompat.hasDerivAt_inner_curveVelocity_self_of_integralCurve htor hF
    (h.contMDiff.mdifferentiableAt (by simp)) hcurve
  simp only [← variationField_apply, hself] at hp
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * c * r))
      (Real.exp (-2 * c * t) * (-2 * c)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -2 * c * r) (-2 * c) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2 * c)
    exact hlin.exp
  have hmul : HasDerivAt
      (fun r ↦ Real.exp (-2 * c * r) * inner ℝ (variationField I F r) (variationField I F r))
      (Real.exp (-2 * c * t) * (-2 * c) *
          inner ℝ (variationField I F t) (variationField I F t) +
        Real.exp (-2 * c * t) *
          (2 * (c * inner ℝ (variationField I F t) (variationField I F t)))) t :=
    hexp.mul hp
  convert hmul using 1; ring

/-- Along a `C²` family of integral curves of a homothetic field with constant `c`, transverse
norms satisfy `‖V(a)‖ = exp(c * (a - b)) * ‖V(b)‖`. -/
theorem IsHomotheticFieldWith.norm_variationField_eq (h : IsHomotheticFieldWith I c W)
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hF : ∀ r ∈ s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r))
    (hcurve : ∀ r ∈ s, ∀ᶠ q in 𝓝 0, curveVelocity I (F q) r = W (F q r))
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖variationField I F a‖ = Real.exp (c * (a - b)) * ‖variationField I F b‖ := by
  have hd (r : ℝ) (hr : r ∈ s) :=
    h.hasDerivAt_exp_mul_inner_variationField_self (hF r hr) (hcurve r hr)
  have heq := hs.is_const_of_deriv_eq_zero hconn
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd r hr).deriv) ha hb
  simp only [real_inner_self_eq_norm_sq] at heq
  have hsq : ‖variationField I F a‖ ^ 2 =
      (Real.exp (c * (a - b)) * ‖variationField I F b‖) ^ 2 := by
    have hmul : ‖variationField I F a‖ ^ 2 =
        Real.exp (2 * c * a) * (Real.exp (-2 * c * a) * ‖variationField I F a‖ ^ 2) := by
      rw [← mul_assoc, ← Real.exp_add, show 2 * c * a + -2 * c * a = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hmul, heq, ← mul_assoc, ← Real.exp_add, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    at hsqrt

section FlowScaling

variable [I.Boundaryless]

private theorem IsHomotheticFieldWith.norm_variationField_flowOf (h : IsHomotheticFieldWith I c W)
    {c₀ : ℝ → M} (hc : ContMDiffAt 𝓘(ℝ) I 2 c₀ 0) (ht : (t, c₀ 0) ∈ flowDomain W) :
    ‖variationField I (fun q r ↦ flowOf W r (c₀ q)) t‖ =
      Real.exp (c * t) * ‖curveVelocity I c₀ 0‖ := by
  have hW : CMDiff 1 (T% W) := h.contMDiff.of_le (by simp)
  let F (q r : ℝ) := flowOf W r (c₀ q)
  have hF (r : ℝ) (hr : r ∈ maximalIntegralCurveInterval W (c₀ 0)) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r) :=
    contMDiffAt_flowOf_comp (by norm_num) (h.contMDiff.of_le (by simp))
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
      (hc.comp (0, r) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt)
      (mem_flowDomain.mpr hr)
  have hcurve (r : ℝ) (hr : r ∈ maximalIntegralCurveInterval W (c₀ 0)) :
      ∀ᶠ q in 𝓝 0, curveVelocity I (F q) r = W (F q r) := by
    have hdom : ∀ᶠ q in 𝓝 0, (r, c₀ q) ∈ flowDomain W :=
      (continuousAt_const.prodMk hc.continuousAt).preimage_mem_nhds
        ((isOpen_flowDomain hW).mem_nhds (mem_flowDomain.mpr hr))
    filter_upwards [hdom] with q hq
    have htime : {s | (s, c₀ q) ∈ flowDomain W} ∈ 𝓝 r := by
      simpa only [mem_flowDomain, ofPred_mem_eq] using
        isOpen_maximalIntegralCurveInterval.mem_nhds (mem_flowDomain.mp hq)
    have hic := (isMIntegralCurveOn_flowOf hW (c₀ q)).isMIntegralCurveAt htime
    simpa only [curveVelocityWithin_univ, F] using
      curveVelocityWithin_eq_of_hasMFDerivWithinAt hic.hasMFDerivAt.hasMFDerivWithinAt
        uniqueDiffWithinAt_univ
  have heq := h.norm_variationField_eq isOpen_maximalIntegralCurveInterval
    isPreconnected_maximalIntegralCurveInterval hF hcurve (mem_flowDomain.mp ht)
    (mem_flowDomain.mp (mem_flowDomain_zero hW (c₀ 0)))
  simp only [variationField_apply, sub_zero] at heq
  rw [show (fun q ↦ F q 0) = c₀ from funext fun q ↦ flowOf_zero _ (c₀ q),
    show F 0 0 = c₀ 0 from flowOf_zero _ (c₀ 0)] at heq
  simpa only [variationField_apply, F] using heq

/-- **Norm scaling along the maximal flow of a homothetic field**:
`‖d(flowOf W τ)_p v‖ = exp(c τ) ‖v‖` wherever `(τ, p) ∈ flowDomain W`. -/
theorem IsHomotheticFieldWith.norm_mfderiv_flowOf (h : IsHomotheticFieldWith I c W) {p : M}
    (ht : (t, p) ∈ flowDomain W) (v : TangentSpace I p) :
    ‖mfderiv I I (flowOf W t) p v‖ = Real.exp (c * t) * ‖v‖ := by
  obtain ⟨s, hs, c₀, hgeo⟩ := exists_geodesicCurveOnFrom p v
  have hc0 := hgeo.base_eq
  have hc := hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs
  have hvel : curveVelocity I c₀ 0 = v := by
    simpa only [curveVelocityWithin_univ] using curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hgeo.hasMFDerivAt_zero hs).hasMFDerivWithinAt uniqueDiffWithinAt_univ
  have hflow : MDifferentiableAt I I (flowOf W t) p :=
    (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
      ht).mdifferentiableAt (by simp)
  have heq := h.norm_variationField_flowOf hc (by simpa only [hc0] using ht)
  have hmap : curveVelocity I ((flowOf W t) ∘ c₀) 0 =
      mfderiv I I (flowOf W t) (c₀ 0) (curveVelocity I c₀ 0) := by
    simpa only [curveVelocityWithin_univ] using
      curveVelocityWithin_map (by simpa only [hc0] using hflow) uniqueDiffWithinAt_univ
        (hc.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt
  rw [variationField_apply, ← Function.comp_def, hmap, hc0, hvel] at heq
  exact heq

/-- **Metric scaling along the maximal flow of a homothetic field**:
`⟪d(flowOf W τ)_p u, d(flowOf W τ)_p v⟫ = exp(2 c τ) ⟪u, v⟫` wherever `(τ, p) ∈ flowDomain W`. -/
theorem IsHomotheticFieldWith.inner_mfderiv_flowOf (h : IsHomotheticFieldWith I c W) {p : M}
    (ht : (t, p) ∈ flowDomain W) (u v : TangentSpace I p) :
    inner ℝ (mfderiv I I (flowOf W t) p u) (mfderiv I I (flowOf W t) p v) =
      Real.exp (2 * c * t) * inner ℝ u v := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, h.norm_mfderiv_flowOf ht]
  have hexp : Real.exp (c * t) * Real.exp (c * t) = Real.exp (2 * c * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (Real.exp (c * t) * ‖u + v‖ * (Real.exp (c * t) * ‖u + v‖) -
        Real.exp (c * t) * ‖u‖ * (Real.exp (c * t) * ‖u‖) -
        Real.exp (c * t) * ‖v‖ * (Real.exp (c * t) * ‖v‖)) / 2
      = (Real.exp (c * t) * Real.exp (c * t)) *
          ((‖u + v‖ * ‖u + v‖ - ‖u‖ * ‖u‖ - ‖v‖ * ‖v‖) / 2) := by ring
    _ = Real.exp (2 * c * t) *
          ((‖u + v‖ * ‖u + v‖ - ‖u‖ * ‖u‖ - ‖v‖ * ‖v‖) / 2) := by rw [hexp]

end FlowScaling

end HomotheticFlow

/-! ### 5. Local Riemannian Homotheties and Mean-Curvature Scaling Law -/

section LocalHomothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

variable (I J) in
/-- A smooth map `f : M → N` between Riemannian manifolds is a **local Riemannian homothety**
with constant `c > 0` if `df_x` is everywhere invertible and `⟪df_x u, df_x v⟫ = c² ⟪u, v⟫`. -/
structure IsLocalRiemannianHomothety (c : ℝ) (f : M → N) : Prop where
  /-- The homothety scaling constant is positive. -/
  pos : 0 < c
  /-- A local Riemannian homothety is smooth. -/
  contMDiff : ContMDiff I J ∞ f
  /-- The differential of a local Riemannian homothety is invertible at every point. -/
  isInvertible_mfderiv (x : M) : (mfderiv I J f x).IsInvertible
  /-- The differential scales tangent inner products by `c²`. -/
  inner_mfderiv (x : M) (u v : TangentSpace I x) :
    inner ℝ (mfderiv I J f x u) (mfderiv I J f x v) = c ^ 2 * inner ℝ u v

@[grind =]
theorem isLocalRiemannianHomothety_iff {c : ℝ} {f : M → N} :
    IsLocalRiemannianHomothety I J c f ↔
      0 < c ∧ ContMDiff I J ∞ f ∧ (∀ x : M, (mfderiv I J f x).IsInvertible) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          inner ℝ (mfderiv I J f x u) (mfderiv I J f x v) = c ^ 2 * inner ℝ u v :=
  ⟨fun h ↦ ⟨h.pos, h.contMDiff, h.isInvertible_mfderiv, h.inner_mfderiv⟩,
    fun ⟨hc, hsm, hinv, hmet⟩ ↦ ⟨hc, hsm, hinv, hmet⟩⟩

@[simp, grind =]
theorem isLocalRiemannianHomothety_one_iff {f : M → N} :
    IsLocalRiemannianHomothety I J 1 f ↔ TauCeti.IsLocalRiemannianIsometry I J f := by
  refine ⟨fun h ↦ ⟨h.contMDiff, h.isInvertible_mfderiv, fun x u v ↦ ?_⟩,
    fun h ↦ ⟨one_pos, h.contMDiff, h.isInvertible_mfderiv, fun x u v ↦ ?_⟩⟩
  · simpa using h.inner_mfderiv x u v
  · simpa using h.inner_mfderiv x u v

/-- A local Riemannian homothety scales tangent norms by `c`. -/
theorem IsLocalRiemannianHomothety.norm_mfderiv {c : ℝ} {f : M → N}
    (hf : IsLocalRiemannianHomothety I J c f) (x : M) (v : TangentSpace I x) :
    ‖mfderiv I J f x v‖ = c * ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hf.inner_mfderiv x v v,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hf.pos.le]

theorem IsLocalRiemannianHomothety.mfderiv_apply_mpullback {c : ℝ} {f : M → N}
    (hf : IsLocalRiemannianHomothety I J c f) (Y : Π y : N, TangentSpace J y) (x : M) :
    mfderiv I J f x (mpullback I J f Y x) = Y (f x) :=
  (hf.isInvertible_mfderiv x).self_apply_inverse _

theorem IsLocalRiemannianHomothety.mpullback_eq_iff {c : ℝ} {f : M → N}
    (hf : IsLocalRiemannianHomothety I J c f)
    {Y : Π y : N, TangentSpace J y} {X : Π x : M, TangentSpace I x} :
    mpullback I J f Y = X ↔ ∀ x, Y (f x) = mfderiv I J f x (X x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ funext fun x ↦ ?_⟩
  · rw [← h, hf.mfderiv_apply_mpullback]
  · exact (hf.isInvertible_mfderiv x).bijective.1 (by rw [hf.mfderiv_apply_mpullback, h x])

end LocalHomothety

section HomothetyDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Naturality of the Levi-Civita connection under local Riemannian homotheties**:
`df_x (∇ᴹ_v (f^* Y)) = ∇ᴺ_{df_x v} Y` for every `Y` differentiable at `f x`. -/
theorem IsLocalRiemannianHomothety.mfderiv_leviCivitaConnection_mpullback {c : ℝ} {f : M → N}
    (hf : IsLocalRiemannianHomothety I J c f) {Y : Π y : N, TangentSpace J y} {x : M}
    (hY : MDiffAt (T% Y) (f x)) (v : TangentSpace I x) :
    mfderiv I J f x (leviCivitaConnection I M (mpullback I J f Y) x v) =
      leviCivitaConnection J N Y (f x) (mfderiv I J f x v) := by
  let X : Π y : N, TangentSpace J y := FiberBundle.extend F (mfderiv I J f x v)
  have hX : MDiffAt (T% X) (f x) := FiberBundle.mdifferentiableAt_extend J F _
  have hXv : X (f x) = mfderiv I J f x v := FiberBundle.extend_apply_self F _
  have hXx : mpullback I J f X x = v :=
    (hf.isInvertible_mfderiv x).bijective.1 (by rw [hf.mfderiv_apply_mpullback, hXv])
  have hpull {V : Π y : N, TangentSpace J y} (hV : MDiffAt (T% V) (f x)) :
      MDiffAt (T% (mpullback I J f V)) x :=
    hV.mpullback_vectorField hf.contMDiff.contMDiffAt (hf.isInvertible_mfderiv x) (by simp)
  refine injective_inner_mdifferentiableAt_section J F (TangentSpace J) (f x) ?_
  ext Z hZ
  dsimp only
  have hkos := koszulBilinear_mpullback
    (b := fun _ ↦ (c ^ 2 : ℝ) • innerSL ℝ) (b' := fun _ ↦ innerSL ℝ)
    (hf.contMDiff.contMDiffAt.of_le (by simp)) hf.isInvertible_mfderiv
    (fun y a b ↦ by simp only [smul_apply, innerSL_apply_apply ℝ, smul_eq_mul, hf.inner_mfderiv])
    (fun _ _ hV hW ↦ by simpa only [innerSL_apply_apply ℝ] using mdifferentiableAt_inner hV hW)
    hX hY hZ
  have hkos_scale :
      koszulBilinear I (fun _ ↦ (c ^ 2 : ℝ) • innerSL ℝ)
        (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x =
      c ^ 2 * koszul I (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x := by
    have hsmul (U V : Π y : M, TangentSpace I y) (w : TangentSpace I x) :
        mvfderiv I (fun y ↦ c ^ 2 * inner ℝ (U y) (V y)) x w =
          c ^ 2 * mvfderiv I (fun y ↦ inner ℝ (U y) (V y)) x w := by
      rw [show (fun y ↦ c ^ 2 * inner ℝ (U y) (V y)) =
        (c ^ 2 : ℝ) • fun y ↦ inner ℝ (U y) (V y) from rfl,
        mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    simp only [koszulBilinear_apply, koszul_apply, smul_apply, innerSL_apply_apply ℝ, smul_eq_mul,
      hsmul]
    ring
  have hMk := (isLeviCivitaConnection_leviCivitaConnection I (M := M)).two_inner_eq_koszul
    (hpull hX) (hpull hY) (hpull hZ)
  have hNk := (isLeviCivitaConnection_leviCivitaConnection J (M := N)).two_inner_eq_koszul
    hX hY hZ
  rw [hXx] at hMk
  rw [hXv] at hNk
  have hinner : inner ℝ (mfderiv I J f x (leviCivitaConnection I M (mpullback I J f Y) x v))
      (Z (f x)) =
      c ^ 2 * inner ℝ (leviCivitaConnection I M (mpullback I J f Y) x v)
        (mpullback I J f Z x) := by
    rw [← hf.mfderiv_apply_mpullback Z x, hf.inner_mfderiv x]
  have hkosN : koszulBilinear J (fun _ ↦ innerSL ℝ) X Y Z (f x) = koszul J X Y Z (f x) := by
    simp only [koszulBilinear_apply, koszul_apply, innerSL_apply_apply ℝ]
  rw [hkos_scale, hkosN] at hkos
  linarith [congrArg (c ^ 2 * ·) hMk]

/-- **Invariance of divergence under pullback along a local Riemannian homothety**:
`div_N Y (f x) = div_M (f^* Y) x` for any `Y` differentiable at `f x`. -/
theorem IsLocalRiemannianHomothety.divergence_apply {c : ℝ} {f : M → N}
    (hf : IsLocalRiemannianHomothety I J c f) {Y : Π y : N, TangentSpace J y} {x : M}
    (hY : MDiffAt (T% Y) (f x)) :
    divergence J Y (f x) = divergence I (mpullback I J f Y) x := by
  obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv x
  have hconj :
      (leviCivitaConnection J N Y (f x)).toLinearMap =
        A.toLinearEquiv.conj (leviCivitaConnection I M (mpullback I J f Y) x).toLinearMap := by
    ext w
    rw [LinearEquiv.conj_apply_apply]
    have hAw : ∀ u, A u = mfderiv I J f x u := fun u ↦ by rw [← hA, ContinuousLinearEquiv.coe_coe]
    have hnat := hf.mfderiv_leviCivitaConnection_mpullback hY (A.symm w)
    rw [show mfderiv I J f x (A.symm w) = w by rw [← hAw, A.apply_symm_apply]] at hnat
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv, hAw] using hnat.symm
  rw [divergence_def, divergence_def, hconj, LinearMap.trace_conj']

/-- **Mean-curvature scaling law under a local Riemannian homothety**: if `f : M → N` is a local
homothety with constant `c > 0` and `nBar' (f y) = c⁻¹ • df_y (nBar y)`, then
`H_N(nBar')(f x) = c⁻¹ * H_M(nBar)(x)`. -/
theorem IsLocalRiemannianHomothety.riemannianMeanCurvature_of_mpullback_eq {c : ℝ} {f : M → N}
    (hf : IsLocalRiemannianHomothety I J c f)
    {nBar : Π x : M, TangentSpace I x} {nBar' : Π y : N, TangentSpace J y} {x : M}
    (hn : MDiffAt (T% nBar) x) (hn' : MDiffAt (T% nBar') (f x))
    (hpush : ∀ y, nBar' (f y) = c⁻¹ • mfderiv I J f y (nBar y)) :
    riemannianMeanCurvature J nBar' (f x) = c⁻¹ * riemannianMeanCurvature I nBar x := by
  have hpull : mpullback I J f nBar' = c⁻¹ • nBar :=
    hf.mpullback_eq_iff.2 fun y ↦ by rw [hpush y, Pi.smul_apply, map_smul]
  rw [riemannianMeanCurvature_apply, riemannianMeanCurvature_apply, hf.divergence_apply hn',
    hpull, divergence_smul I c⁻¹ nBar x hn, mul_neg]

end HomothetyDivergence

section RegularLevelInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Two differentiable vector fields agreeing along a regular level set `{y ∈ U | f y = c}` of a
`C¹` scalar function `f` have the same Levi-Civita covariant derivative along every tangent vector
`v ∈ ker(df_x)`. -/
theorem leviCivitaConnection_eq_of_eqOn_regularLevel [I.Boundaryless]
    {U : Set M} {f : M → ℝ} {c : ℝ} {n₁ n₂ : Π x : M, TangentSpace I x} {x : M}
    (hU : IsOpen U) (hxU : x ∈ U) (hfx : f x = c)
    (hf : ContMDiffOn I 𝓘(ℝ) 1 f U) (hreg : ∀ y ∈ U, mvfderiv I f y ≠ 0)
    (hn₁ : MDiffAt (T% n₁) x) (hn₂ : MDiffAt (T% n₂) x)
    (heq : ∀ y ∈ U, f y = c → n₁ y = n₂ y)
    {v : TangentSpace I x} (hv : mvfderiv I f x v = 0) :
    leviCivitaConnection I M n₁ x v = leviCivitaConnection I M n₂ x v := by
  let Uo : TopologicalSpace.Opens M := ⟨U, hU⟩
  let fU : Uo → ℝ := fun y ↦ f y.1
  have hfU : ∀ y : Uo, fU y = c → ContMDiffAt I 𝓘(ℝ) 1 fU y := fun y _ ↦
    (hf.contMDiffAt (hU.mem_nhds y.2)).comp y (contMDiff_subtype_val.contMDiffAt)
  have hcomp_fU (y : Uo) (w : TangentSpace I (y : M)) :
      mvfderiv I fU y ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w) =
        mvfderiv I f y.1 w := by
    change (mfderiv I 𝓘(ℝ) (f ∘ (Subtype.val : Uo → M)) y) _ = _
    rw [mfderiv_comp_apply y ((hf.contMDiffAt (hU.mem_nhds y.2)).mdifferentiableAt one_ne_zero)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hregU : IsRegularValue I 𝓘(ℝ) fU c := by
    rw [isRegularValue_iff]
    intro y _
    refine isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ hreg y.1 y.2 ?_
    ext w
    have hw := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦
      L ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm w)) h0
    simpa only [hcomp_fU y w, zero_apply] using hw
  let nDim := Module.finrank ℝ E - Module.finrank ℝ ℝ
  let _ : ChartedSpace (Fin nDim → ℝ) {y : Uo // fU y = c} :=
    regularLevelChartedSpace (n := nDim) hfU hregU rfl
  let _ : IsManifold 𝓘(ℝ, Fin nDim → ℝ) 1 {y : Uo // fU y = c} :=
    isManifold_regularLevel le_rfl hfU hregU rfl
  let x₀ : {y : Uo // fU y = c} := ⟨⟨x, hxU⟩, hfx⟩
  have hmem_range : ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I)
      (⟨x, hxU⟩ : Uo)).symm v) ∈
      (mfderiv 𝓘(ℝ, Fin nDim → ℝ) I (Subtype.val : {y : Uo // fU y = c} → Uo) x₀).range := by
    rw [range_mfderiv_coe_regularLevel hfU hregU rfl x₀]
    refine LinearMap.mem_ker.2 ?_
    change mvfderiv I fU ⟨x, hxU⟩ _ = 0
    rw [hcomp_fU ⟨x, hxU⟩ v]; exact hv
  obtain ⟨u, hu⟩ := hmem_range
  let ψ := extChartAt 𝓘(ℝ, Fin nDim → ℝ) x₀
  let uModel : Fin nDim → ℝ := u
  let γL : ℝ → {y : Uo // fU y = c} := fun t ↦ ψ.symm (ψ x₀ + t • uModel)
  let γ : ℝ → M := fun t ↦ ((γL t).1 : M)
  have hγL0 : γL 0 = x₀ := by
    change ψ.symm (ψ x₀ + (0 : ℝ) • uModel) = x₀
    rw [zero_smul, add_zero]; exact extChartAt_to_inv x₀
  have hγ0 : γ 0 = x := by
    change ((γL 0).1 : M) = x; rw [hγL0]
  have hγL_has : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin nDim → ℝ) γL 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight uModel) := by
    have hline : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin nDim → ℝ) (fun t : ℝ ↦ ψ x₀ + t • uModel) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight uModel) := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ ψ x₀ + t • uModel)
          ((1 : ℝ →L[ℝ] ℝ).smulRight uModel) 0 := by
        have hd : HasDerivAt (fun t : ℝ ↦ ψ x₀ + t • uModel) uModel 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const uModel).const_add (ψ x₀)
        exact hd.hasFDerivAt
      exact h1.hasMFDerivAt
    have hsymm : HasMFDerivAt 𝓘(ℝ, Fin nDim → ℝ) 𝓘(ℝ, Fin nDim → ℝ) ψ.symm
        (ψ x₀) (ContinuousLinearMap.id ℝ _) := by
      have hrange : Set.range (𝓘(ℝ, Fin nDim → ℝ) :
          (Fin nDim → ℝ) → Fin nDim → ℝ) = Set.univ := by
        rw [modelWithCornersSelf_coe, Set.range_id]
      have hmd : MDifferentiableAt 𝓘(ℝ, Fin nDim → ℝ) 𝓘(ℝ, Fin nDim → ℝ) ψ.symm (ψ x₀) := by
        have hw := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, Fin nDim → ℝ)) (x := x₀)
          (mem_extChartAt_target x₀)
        rwa [hrange, mdifferentiableWithinAt_univ] at hw
      have hmf : mfderiv 𝓘(ℝ, Fin nDim → ℝ) 𝓘(ℝ, Fin nDim → ℝ) ψ.symm (ψ x₀) =
          ContinuousLinearMap.id ℝ _ := by
        have hw := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, Fin nDim → ℝ)) (x := x₀)
        rwa [hrange, mfderivWithin_univ] at hw
      exact hmf ▸ hmd.hasMFDerivAt
    have h0 : ψ x₀ + (0 : ℝ) • uModel = ψ x₀ := by rw [zero_smul, add_zero]
    have hsymm0 : HasMFDerivAt 𝓘(ℝ, Fin nDim → ℝ) 𝓘(ℝ, Fin nDim → ℝ) ψ.symm
        (ψ x₀ + (0 : ℝ) • uModel) (ContinuousLinearMap.id ℝ _) := h0.symm ▸ hsymm
    have hline' : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Fin nDim → ℝ) (fun t : ℝ ↦ ψ x₀ + t • uModel) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight uModel) := hline
    have hcomp := HasMFDerivAt.comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Fin nDim → ℝ))
      (I'' := 𝓘(ℝ, Fin nDim → ℝ)) (g := ψ.symm) (f := fun t : ℝ ↦ ψ x₀ + t • uModel)
      0 hsymm0 hline'
    exact hcomp.congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hγ_has : HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    have hval1 : MDifferentiableAt 𝓘(ℝ, Fin nDim → ℝ) I
        (Subtype.val : {y : Uo // fU y = c} → Uo) (γL 0) := by
      rw [hγL0]
      exact ((isSmoothEmbedding_coe_regularLevel le_rfl hfU hregU rfl).isImmersion.contMDiff
        x₀).mdifferentiableAt one_ne_zero
    have hval2 : MDifferentiableAt I I (Subtype.val : Uo → M) (γL 0).1 :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have h1 := hval1.hasMFDerivAt.comp 0 hγL_has
    have h2 := hval2.hasMFDerivAt.comp 0 h1
    refine h2.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro (r : ℝ)
    have hcast : ∀ (y : {y : Uo // fU y = c}) (hy : y = x₀),
        mfderiv I I (Subtype.val : Uo → M) y.1
          (mfderiv 𝓘(ℝ, Fin nDim → ℝ) I (Subtype.val : {y : Uo // fU y = c} → Uo) y
            (((1 : ℝ →L[ℝ] ℝ).smulRight uModel) r)) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight v) r := by
      rintro y rfl
      change mfderiv I I (Subtype.val : Uo → M) ⟨x, hxU⟩
        (mfderiv 𝓘(ℝ, Fin nDim → ℝ) I (Subtype.val : {y : Uo // fU y = c} → Uo) x₀ (r • u)) =
        r • v
      rw [map_smul, map_smul]
      have hu' : mfderiv 𝓘(ℝ, Fin nDim → ℝ) I (Subtype.val : {y : Uo // fU y = c} → Uo) x₀ u =
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, hxU⟩).symm v := hu
      rw [hu', TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    exact hcast (γL 0) hγL0
  have hfun : (fun r ↦ n₁ (γ r)) = (fun r ↦ n₂ (γ r)) :=
    funext fun r ↦ heq (γ r) (γL r).1.2 (γL r).2
  have h12 : CovariantDerivative.alongCurve (leviCivitaConnection I M) γ (fun r ↦ n₁ (γ r)) 0 =
      CovariantDerivative.alongCurve (leviCivitaConnection I M) γ (fun r ↦ n₂ (γ r)) 0 := by
    rw [hfun]
  have hgoal : ∀ {y : M} (hy : y = γ 0) (w : TangentSpace I y),
      HEq w v →
      HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCast I y (γ 0) w)) →
      leviCivitaConnection I M n₁ y w = leviCivitaConnection I M n₂ y w := by
    rintro y rfl w hw hγw
    have hwv : w = v := eq_of_heq hw
    subst hwv
    have h1 := CovariantDerivative.alongCurve_pullback (leviCivitaConnection I M) γ n₁
      hγw (by rw [← hγ0] at hn₁; exact hn₁)
    have h2 := CovariantDerivative.alongCurve_pullback (leviCivitaConnection I M) γ n₂
      hγw (by rw [← hγ0] at hn₂; exact hn₂)
    rw [h1, h2] at h12
    exact h12
  exact hgoal hγ0.symm v HEq.rfl
    (by
      have hcast_id : tangentSpaceCast I x (γ 0) v = v := by
        have h : ∀ {y : M} (hy : x = y) (w : TangentSpace I x),
            tangentSpaceCast I x y w = tangentSpaceCast I x y w := fun _ _ ↦ rfl
        have : ∀ {y : M} (hy : x = y), HEq (tangentSpaceCast I x y v) v := by
          rintro y rfl; rfl
        exact eq_of_heq (this hγ0.symm)
      rw [hcast_id]
      exact hγ_has)

/-- **Slice-intrinsic mean-curvature equality**: two differentiable unit normal fields `n₁, n₂`
that agree along a single regular level set `{y ∈ U | f y = c}` of a `C¹` function `f` (with
`n₁ x ⊥ ker(df_x)`) have the same Riemannian mean curvature at `x`. -/
theorem riemannianMeanCurvature_eq_of_eqOn_regularLevel [I.Boundaryless]
    {U : Set M} {f : M → ℝ} {c : ℝ} {n₁ n₂ : Π x : M, TangentSpace I x} {x : M}
    (hU : IsOpen U) (hxU : x ∈ U) (hfx : f x = c)
    (hf : ContMDiffOn I 𝓘(ℝ) 1 f U) (hreg : ∀ y ∈ U, mvfderiv I f y ≠ 0)
    (hn₁ : MDiffAt (T% n₁) x) (hn₂ : MDiffAt (T% n₂) x)
    (hu₁ : ∀ᶠ y in 𝓝 x, ‖n₁ y‖ = 1) (hu₂ : ∀ᶠ y in 𝓝 x, ‖n₂ y‖ = 1)
    (heq : ∀ y ∈ U, f y = c → n₁ y = n₂ y)
    (horth : ∀ v : TangentSpace I x, inner ℝ v (n₁ x) = 0 → mvfderiv I f x v = 0) :
    riemannianMeanCurvature I n₁ x = riemannianMeanCurvature I n₂ x :=
  riemannianMeanCurvature_eq_of_eq_on_orth hn₁ hn₂ hu₁ hu₂ (heq x hxU hfx) fun v hv ↦
    leviCivitaConnection_eq_of_eqOn_regularLevel hU hxU hfx hf hreg hn₁ hn₂ heq (horth v hv)

end RegularLevelInvariance

section HomotheticFlowMeanCurvature

open scoped TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On any open set `V : TopologicalSpace.Opens M` where `flowOf W τ` is defined, the restriction
`(flowOf W τ) ∘ Subtype.val : V → M` is a local Riemannian homothety with scaling constant
`exp(c τ)`. No global flow completeness is required. -/
theorem IsHomotheticFieldWith.isLocalRiemannianHomothety_flowOf_open {c τ : ℝ}
    {W : Π x : M, TangentSpace I x} (h : IsHomotheticFieldWith I c W)
    (V : TopologicalSpace.Opens M) (hdom : ∀ p : V, (τ, (p : M)) ∈ flowDomain W) :
    let _ := TauCeti.Manifold.instRiemannianBundleOpen (I := I) V
    IsLocalRiemannianHomothety I I (Real.exp (c * τ))
      (fun p : V ↦ flowOf W τ (p : M)) :=
  let _ := TauCeti.Manifold.instRiemannianBundleOpen (I := I) V
  { pos := Real.exp_pos (c * τ)
    contMDiff := fun p ↦
      (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
        (hdom p)).comp p contMDiff_subtype_val.contMDiffAt
    isInvertible_mfderiv := fun p ↦ by
      have hmd1 : MDifferentiableAt I I (flowOf W τ) (p : M) :=
        (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
          (hdom p)).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt I I (Subtype.val : V → M) p :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have hcomp : mfderiv I I (fun q : V ↦ flowOf W τ (q : M)) p =
          (mfderiv I I (flowOf W τ) (p : M)).comp (mfderiv I I (Subtype.val : V → M) p) :=
        mfderiv_comp p hmd1 hmd2
      have hinj : Function.Injective (mfderiv I I (fun q : V ↦ flowOf W τ (q : M)) p) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        rw [hcomp, ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
          ContinuousLinearEquiv.coe_coe] at hv
        have hnorm := h.norm_mfderiv_flowOf (hdom p)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p v)
        rw [hv, norm_zero] at hnorm
        have h0 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p v = 0 :=
          norm_eq_zero.1 ((mul_eq_zero.1 hnorm.symm).resolve_left (Real.exp_pos _).ne')
        exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p).injective
          (h0.trans (map_zero _).symm)
      have hfin : Module.finrank ℝ (TangentSpace I p) =
          Module.finrank ℝ (TangentSpace I (flowOf W τ (p : M))) := by
        rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
      exact ⟨(LinearEquiv.ofBijective (mfderiv I I (fun q : V ↦ flowOf W τ (q : M)) p).toLinearMap
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
        ).toContinuousLinearEquiv, rfl⟩
    inner_mfderiv := fun p u v ↦ by
      have hcomp (w : TangentSpace I p) :
          mfderiv I I (fun q : V ↦ flowOf W τ (q : M)) p w =
            mfderiv I I (flowOf W τ) (p : M)
              (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p w) := by
        have hmd1 : MDifferentiableAt I I (flowOf W τ) (p : M) :=
          (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
            (hdom p)).mdifferentiableAt (by simp)
        have hmd2 : MDifferentiableAt I I (Subtype.val : V → M) p :=
          (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
        change mfderiv I I (flowOf W τ ∘ (Subtype.val : V → M)) p w = _
        rw [mfderiv_comp_apply p hmd1 hmd2,
          TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      rw [hcomp u, hcomp v, h.inner_mfderiv_flowOf (hdom p), ← Real.exp_nat_mul]
      have hinner : inner ℝ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p u)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p v) = inner ℝ u v :=
        (TauCeti.Manifold.inner_tangentSpace_open V p u v).symm
      rw [hinner]; congr 2; ring }

/-- **Localized mean-curvature scaling along a homothetic flow on a single regular slice**:
let `W` be homothetic with constant `c` (`ℒ_W g = 2 c g`), `(τ, x) ∈ flowDomain W`, and suppose
`nBar'` is a differentiable unit normal near `y₀ = flowOf W τ x` whose values **along the single
regular level set** `{y ∈ U_F | d_F y = τ}` (orthogonal to `ker(d d_F(y₀))`) equal the
pushed-forward unit normal `exp(-(c τ)) • d(flowOf W τ)(nBar)`. Then
`H(nBar')(flowOf W τ x) = exp(-(c τ)) * H(nBar)(x)`.
Neither global completeness of `flowOf W` nor global equality of `nBar'` off the single slice is
assumed. -/
theorem IsHomotheticFieldWith.riemannianMeanCurvature_flowOf_on_regularLevel {c τ : ℝ}
    {W nBar nBar' : Π x : M, TangentSpace I x} {U_F : Set M} {d_F : M → ℝ} {x : M}
    (h : IsHomotheticFieldWith I c W) (hdom_x : (τ, x) ∈ flowDomain W)
    (hUF : IsOpen U_F) (hy₀ : flowOf W τ x ∈ U_F) (hdFy₀ : d_F (flowOf W τ x) = τ)
    (hdF : ContMDiffOn I 𝓘(ℝ) 1 d_F U_F) (hregF : ∀ y ∈ U_F, mvfderiv I d_F y ≠ 0)
    (hn : MDiffAt (T% nBar) x) (hn' : MDiffAt (T% nBar') (flowOf W τ x))
    (hu : ∀ᶠ z in 𝓝 x, ‖nBar z‖ = 1) (hu' : ∀ᶠ y in 𝓝 (flowOf W τ x), ‖nBar' y‖ = 1)
    (horth : ∀ v : TangentSpace I (flowOf W τ x),
      inner ℝ v (nBar' (flowOf W τ x)) = 0 → mvfderiv I d_F (flowOf W τ x) v = 0)
    (hpush : ∀ y ∈ U_F, d_F y = τ → (-τ, y) ∈ flowDomain W ∧
      nBar' y = Real.exp (-(c * τ)) •
        mfderiv I I (flowOf W τ) (flowOf W (-τ) y) (nBar (flowOf W (-τ) y))) :
    riemannianMeanCurvature I nBar' (flowOf W τ x) =
      Real.exp (-(c * τ)) * riemannianMeanCurvature I nBar x := by
  have hW1 : CMDiff 1 (T% W) := h.contMDiff.of_le (by simp)
  have hneg_y₀ : (-τ, flowOf W τ x) ∈ flowDomain W := neg_mem_flowDomain_flowOf hW1 hdom_x
  let V : TopologicalSpace.Opens M :=
    ⟨{p : M | (τ, p) ∈ flowDomain W},
      (isOpen_flowDomain hW1).preimage (continuous_const.prodMk continuous_id)⟩
  let V' : TopologicalSpace.Opens M :=
    ⟨{q : M | (-τ, q) ∈ flowDomain W},
      (isOpen_flowDomain hW1).preimage (continuous_const.prodMk continuous_id)⟩
  have hxV : x ∈ V := hdom_x
  have hy₀V' : flowOf W τ x ∈ V' := hneg_y₀
  let nPush : Π y : M, TangentSpace I y :=
    Real.exp (-(c * τ)) • mpullback I I (flowOf W (-τ)) nBar
  have hhomV := h.isLocalRiemannianHomothety_flowOf_open V (fun p ↦ p.2)
  have hinclV : IsLocalRiemannianHomothety I I 1 (Subtype.val : V → M) :=
    { pos := one_pos
      contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun p ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) p,
          (TauCeti.Manifold.mfderiv_subtype_val p).symm⟩
      inner_mfderiv := fun p u v ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, one_pow, one_mul]
        exact (TauCeti.Manifold.inner_tangentSpace_open V p u v).symm }
  have hback_x : flowOf W (-τ) (flowOf W τ x) = x := flowOf_neg_flowOf hW1 hdom_x
  have hinv_neg : ∀ q ∈ V', (mfderiv I I (flowOf W (-τ)) q).IsInvertible := fun q hq ↦ by
    have hinj : Function.Injective (mfderiv I I (flowOf W (-τ)) q) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hn0 := h.norm_mfderiv_flowOf hq v
      rw [hv, norm_zero] at hn0
      exact norm_eq_zero.1 ((mul_eq_zero.1 hn0.symm).resolve_left (Real.exp_pos _).ne')
    have hfin : Module.finrank ℝ (TangentSpace I q) =
        Module.finrank ℝ (TangentSpace I (flowOf W (-τ) q)) := by
      rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    exact ⟨(LinearEquiv.ofBijective (mfderiv I I (flowOf W (-τ)) q).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
      ).toContinuousLinearEquiv, rfl⟩
  have hpull_eq_push : ∀ q ∈ V', ∀ z : M, z = flowOf W (-τ) q → (τ, z) ∈ flowDomain W →
      flowOf W τ z = q →
      mpullback I I (flowOf W (-τ)) nBar q = mfderiv I I (flowOf W τ) z (nBar z) := by
    intro q hq z hz hzτ hqz
    have hcomp_id : flowOf W (-τ) ∘ flowOf W τ =ᶠ[𝓝 z] id := by
      filter_upwards [V.2.mem_nhds hzτ] with p hp
      exact flowOf_neg_flowOf hW1 hp
    have hmd_τ : MDifferentiableAt I I (flowOf W τ) z :=
      (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
        hzτ).mdifferentiableAt (by simp)
    have hmd_neg : MDifferentiableAt I I (flowOf W (-τ)) (flowOf W τ z) := by
      rw [hqz]
      exact (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
        hq).mdifferentiableAt (by simp)
    have hcomp_has : HasMFDerivAt I I (flowOf W (-τ) ∘ flowOf W τ) z
        (ContinuousLinearMap.id ℝ _) :=
      (hasMFDerivAt_id (I := I) z).congr_of_eventuallyEq hcomp_id
    have htr : ∀ {y : M} (hy : y = q) (u : TangentSpace I y),
        mfderiv I I (flowOf W (-τ)) y u = nBar (flowOf W (-τ) q) →
        HEq u (mpullback I I (flowOf W (-τ)) nBar q) := by
      rintro y rfl u hu_eq
      have hl : mfderiv I I (flowOf W (-τ)) y (mpullback I I (flowOf W (-τ)) nBar y) =
          nBar (flowOf W (-τ) y) := (hinv_neg y hq).self_apply_inverse (nBar (flowOf W (-τ) y))
      have hinj : Function.Injective (mfderiv I I (flowOf W (-τ)) y) :=
        let ⟨e, he⟩ := hinv_neg y hq; he ▸ e.injective
      exact heq_of_eq (hinj (hu_eq.trans hl.symm))
    have hpt' : mfderiv I I (flowOf W (-τ)) (flowOf W τ z) (mfderiv I I (flowOf W τ) z (nBar z)) =
        nBar (flowOf W (-τ) q) := by
      have h1 : mfderiv I I (flowOf W (-τ) ∘ flowOf W τ) z (nBar z) = nBar z := by
        rw [hcomp_has.mfderiv]; rfl
      have h2 : mfderiv I I (flowOf W (-τ) ∘ flowOf W τ) z (nBar z) =
          mfderiv I I (flowOf W (-τ)) (flowOf W τ z) (mfderiv I I (flowOf W τ) z (nBar z)) :=
        mfderiv_comp_apply z hmd_neg hmd_τ (nBar z)
      have h3 : mfderiv I I (flowOf W (-τ)) (flowOf W τ z) (mfderiv I I (flowOf W τ) z (nBar z)) =
          nBar z := h2.symm.trans h1
      have h4 : HEq (nBar z) (nBar (flowOf W (-τ) q)) := by cases hz; rfl
      exact eq_of_heq ((heq_of_eq h3).trans h4)
    exact eq_of_heq (htr hqz (mfderiv I I (flowOf W τ) z (nBar z)) hpt').symm
  have hnPush_md : MDiffAt (T% nPush) (flowOf W τ x) := by
    have hneg_sm : ContMDiffAt I I 2 (flowOf W (-τ)) (flowOf W τ x) :=
      contMDiffAt_flowOf_comp (by simp) (h.contMDiff.of_le (by simp)) contMDiffAt_const
        contMDiffAt_id hneg_y₀
    have hpull_md : MDiffAt (T% (mpullback I I (flowOf W (-τ)) nBar)) (flowOf W τ x) :=
      (hback_x.symm ▸ hn).mpullback_vectorField hneg_sm (hinv_neg _ hy₀V') (by simp)
    exact mdifferentiableAt_const.smul_section hpull_md
  have huPush : ∀ᶠ y in 𝓝 (flowOf W τ x), ‖nPush y‖ = 1 := by
    have hcont : ContinuousAt (flowOf W (-τ)) (flowOf W τ x) :=
      (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
        hneg_y₀).continuousAt
    have hdom_ev : ∀ᶠ y in 𝓝 (flowOf W τ x), (-τ, y) ∈ flowDomain W :=
      V'.2.mem_nhds hy₀V'
    have hu_ev : ∀ᶠ y in 𝓝 (flowOf W τ x), ‖nBar (flowOf W (-τ) y)‖ = 1 :=
      hcont.eventually (by rwa [hback_x])
    filter_upwards [hdom_ev, hu_ev] with y hy_neg hyu
    have hnorm_pull : Real.exp (c * (-τ)) * ‖mpullback I I (flowOf W (-τ)) nBar y‖ = 1 := by
      have h1 := h.norm_mfderiv_flowOf hy_neg (mpullback I I (flowOf W (-τ)) nBar y)
      have h2 : mfderiv I I (flowOf W (-τ)) y (mpullback I I (flowOf W (-τ)) nBar y) =
          nBar (flowOf W (-τ) y) := (hinv_neg y hy_neg).self_apply_inverse (nBar (flowOf W (-τ) y))
      rw [h2, hyu] at h1
      exact h1.symm
    change ‖Real.exp (-(c * τ)) • mpullback I I (flowOf W (-τ)) nBar y‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmul : Real.exp (c * (-τ)) = Real.exp (-(c * τ)) := by congr 1; ring
    rwa [hmul] at hnorm_pull
  have hslice_eq : riemannianMeanCurvature I nBar' (flowOf W τ x) =
      riemannianMeanCurvature I nPush (flowOf W τ x) := by
    refine riemannianMeanCurvature_eq_of_eqOn_regularLevel hUF hy₀ hdFy₀ hdF hregF hn' hnPush_md
      hu' huPush (fun y hyU hdy ↦ ?_) horth
    obtain ⟨hy_neg, hny⟩ := hpush y hyU hdy
    have hy_pos : (τ, flowOf W (-τ) y) ∈ flowDomain W := by
      simpa only [neg_neg] using neg_mem_flowDomain_flowOf hW1 hy_neg
    have hback_y : flowOf W τ (flowOf W (-τ) y) = y := by
      simpa only [neg_neg] using flowOf_neg_flowOf hW1 hy_neg
    have hp := hpull_eq_push y hy_neg (flowOf W (-τ) y) rfl hy_pos hback_y
    change nBar' y = Real.exp (-(c * τ)) • mpullback I I (flowOf W (-τ)) nBar y
    rw [hny, hp]; rfl
  let nBarV : Π p : V, TangentSpace I p := mpullback I I (Subtype.val : V → M) nBar
  have hnBarV_md : MDiffAt (T% nBarV) ⟨x, hxV⟩ :=
    hn.mpullback_vectorField hinclV.contMDiff.contMDiffAt (hinclV.isInvertible_mfderiv ⟨x, hxV⟩)
      (by simp)
  have hH_V : riemannianMeanCurvature I nBar x = riemannianMeanCurvature I nBarV ⟨x, hxV⟩ := by
    have h1 := hinclV.riemannianMeanCurvature_of_mpullback_eq (nBar := nBarV) (nBar' := nBar)
      (x := ⟨x, hxV⟩) hnBarV_md hn fun p ↦ by
        rw [inv_one, one_smul, hinclV.mfderiv_apply_mpullback]
    simpa only [inv_one, one_mul] using h1
  have hH_push : riemannianMeanCurvature I nPush (flowOf W τ x) =
      Real.exp (-(c * τ)) * riemannianMeanCurvature I nBarV ⟨x, hxV⟩ := by
    have hinv : (Real.exp (c * τ))⁻¹ = Real.exp (-(c * τ)) := (Real.exp_neg (c * τ)).symm
    rw [← hinv]
    refine hhomV.riemannianMeanCurvature_of_mpullback_eq (nBar := nBarV) (nBar' := nPush)
      (x := ⟨x, hxV⟩) hnBarV_md hnPush_md fun p ↦ ?_
    have hneg_p : (-τ, flowOf W τ (p : M)) ∈ flowDomain W := neg_mem_flowDomain_flowOf hW1 p.2
    have hback_p : flowOf W (-τ) (flowOf W τ (p : M)) = (p : M) := flowOf_neg_flowOf hW1 p.2
    have hcomp_p : mfderiv I I (fun q : V ↦ flowOf W τ (q : M)) p (nBarV p) =
        mfderiv I I (flowOf W τ) (p : M) (nBar (p : M)) := by
      change mfderiv I I (flowOf W τ ∘ (Subtype.val : V → M)) p (nBarV p) = _
      have hmd_p : MDifferentiableAt I I (flowOf W τ) (p : M) :=
        (contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const contMDiffAt_id
          p.2).mdifferentiableAt (by simp)
      rw [mfderiv_comp_apply p hmd_p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt
        one_ne_zero), hinclV.mfderiv_apply_mpullback]
    have hp := hpull_eq_push (flowOf W τ (p : M)) hneg_p (p : M) hback_p.symm p.2 rfl
    change Real.exp (-(c * τ)) • mpullback I I (flowOf W (-τ)) nBar (flowOf W τ (p : M)) =
      (Real.exp (c * τ))⁻¹ • mfderiv I I (fun q : V ↦ flowOf W τ (q : M)) p (nBarV p)
    rw [hp, hinv, hcomp_p]
  rw [hslice_eq, hH_push, hH_V]

/-- If a homothetic vector field `W` with constant `c` is defined at time `τ` everywhere on `M`,
then `flowOf W τ` is a local Riemannian homothety with scaling factor `exp(c τ)`. -/
theorem IsHomotheticFieldWith.isLocalRiemannianHomothety_flowOf {c τ : ℝ}
    {W : Π x : M, TangentSpace I x} (h : IsHomotheticFieldWith I c W)
    (hdom : ∀ p : M, (τ, p) ∈ flowDomain W) :
    IsLocalRiemannianHomothety I I (Real.exp (c * τ)) (flowOf W τ) where
  pos := Real.exp_pos (c * τ)
  contMDiff p := contMDiffAt_flowOf_comp (by simp) h.contMDiff contMDiffAt_const
    contMDiffAt_id (hdom p)
  isInvertible_mfderiv p := by
    have hinj : Function.Injective (mfderiv I I (flowOf W τ) p) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hnorm := h.norm_mfderiv_flowOf (hdom p) v
      rw [hv, norm_zero] at hnorm
      exact norm_eq_zero.1 ((mul_eq_zero.1 hnorm.symm).resolve_left (Real.exp_pos _).ne')
    have hfin : Module.finrank ℝ (TangentSpace I p) =
        Module.finrank ℝ (TangentSpace I (flowOf W τ p)) := by
      rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
    exact ⟨(LinearEquiv.ofBijective (mfderiv I I (flowOf W τ) p).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
      ).toContinuousLinearEquiv, rfl⟩
  inner_mfderiv p u v := by
    rw [h.inner_mfderiv_flowOf (hdom p) u v, ← Real.exp_nat_mul]; congr 2; ring

/-- **Mean-curvature scaling along a homothetic flow**: for `W` homothetic with constant `c`
(`ℒ_W g = 2 c g`, e.g. `c = -2 k₀` in a Randers space form) and `nBar' (flowOf W τ y) =
exp(-(c τ)) • d(flowOf W τ)_y (nBar y)`, `H(nBar')(flowOf W τ x) = exp(-(c τ)) * H(nBar)(x)`. -/
theorem IsHomotheticFieldWith.riemannianMeanCurvature_flowOf {c τ : ℝ}
    {W nBar nBar' : Π x : M, TangentSpace I x} {x : M}
    (h : IsHomotheticFieldWith I c W) (hdom : ∀ p : M, (τ, p) ∈ flowDomain W)
    (hn : MDiffAt (T% nBar) x) (hn' : MDiffAt (T% nBar') (flowOf W τ x))
    (hpush : ∀ y, nBar' (flowOf W τ y) =
      Real.exp (-(c * τ)) • mfderiv I I (flowOf W τ) y (nBar y)) :
    riemannianMeanCurvature I nBar' (flowOf W τ x) =
      Real.exp (-(c * τ)) * riemannianMeanCurvature I nBar x := by
  have hinv : (Real.exp (c * τ))⁻¹ = Real.exp (-(c * τ)) := (Real.exp_neg (c * τ)).symm
  rw [← hinv]
  exact (h.isLocalRiemannianHomothety_flowOf hdom).riemannianMeanCurvature_of_mpullback_eq
    hn hn' (fun y ↦ by rw [hinv, hpush y])

end HomotheticFlowMeanCurvature

/-! ### 3. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

local notation3 "E2" => EuclideanSpace ℝ (Fin 2)
local notation3 "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- **Positive local-homothety witness**: dilation `x ↦ 2 • x` on `EuclideanSpace ℝ (Fin 2)` is a
local Riemannian homothety with scaling constant `2`. -/
theorem isLocalRiemannianHomothety_smul_euclideanTwo :
    IsLocalRiemannianHomothety I2 I2 2 (fun x : E2 ↦ (2 : ℝ) • x) := by
  let L : E2 ≃L[ℝ] E2 :=
    { toFun := fun x ↦ (2 : ℝ) • x, invFun := fun x ↦ (2 : ℝ)⁻¹ • x
      map_add' := fun _ _ ↦ smul_add _ _ _, map_smul' := fun _ _ ↦ smul_comm _ _ _
      left_inv := fun x ↦ by simp [smul_smul], right_inv := fun x ↦ by simp [smul_smul]
      continuous_toFun := continuous_const_smul _, continuous_invFun := continuous_const_smul _ }
  have hL : (fun y : E2 ↦ (2 : ℝ) • y) = ⇑L.toContinuousLinearMap := rfl
  have hmf (x : E2) : mfderiv I2 I2 (fun y : E2 ↦ (2 : ℝ) • y) x = L.toContinuousLinearMap := by
    rw [hL]; ext v
    simp only [mfderiv_eq_fderiv, L.toContinuousLinearMap.hasFDerivAt.fderiv,
      NormedSpace.fromTangentSpace]; rfl
  refine ⟨two_pos, contMDiff_iff_contDiff.2 L.toContinuousLinearMap.contDiff,
    fun x ↦ ⟨L, (hmf x).symm⟩, fun x u v ↦ ?_⟩
  rw [hmf x]; change inner ℝ ((2 : ℝ) • u) ((2 : ℝ) • v) = 2 ^ 2 * inner ℝ u v
  rw [real_inner_smul_left, real_inner_smul_right]; ring

/-- **Negative local-homothety witness**: `(x₀, x₁) ↦ (x₀, 2 x₁)` on `EuclideanSpace ℝ (Fin 2)`
is not a local Riemannian homothety for any scaling constant `c`. -/
theorem not_isLocalRiemannianHomothety_anisotropic_euclideanTwo :
    ¬ ∃ c : ℝ, IsLocalRiemannianHomothety I2 I2 c
      (fun x : E2 ↦ (x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rintro ⟨c, hc⟩
  let e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let A : E2 →L[ℝ] E2 := (EuclideanSpace.proj (0 : Fin 2)).smulRight e0 +
    ((2 : ℝ) • EuclideanSpace.proj (1 : Fin 2)).smulRight e1
  have hA : (fun x : E2 ↦ (x 0) • e0 + (2 * x 1) • e1) = ⇑A := funext fun x ↦ by simp [A, e0, e1]
  have hmf : mfderiv I2 I2 A 0 = A := by
    ext v; simp only [mfderiv_eq_fderiv, A.hasFDerivAt.fderiv, NormedSpace.fromTangentSpace]; rfl
  have h0 := hc.inner_mfderiv 0 e0 e0; have h1 := hc.inner_mfderiv 0 e1 e1
  change inner ℝ (mfderiv I2 I2 (fun x : E2 ↦ (x 0) • e0 + (2 * x 1) • e1) 0 e0) _ = _ at h0
  change inner ℝ (mfderiv I2 I2 (fun x : E2 ↦ (x 0) • e0 + (2 * x 1) • e1) 0 e1) _ = _ at h1
  rw [hA, hmf] at h0 h1
  have hAe0 : A e0 = e0 := by simp [A, e0, e1]
  have hAe1 : A e1 = (2 : ℝ) • e1 := by simp [A, e0, e1]
  change inner ℝ (A e0) (A e0) = c ^ 2 * inner ℝ e0 e0 at h0
  change inner ℝ (A e1) (A e1) = c ^ 2 * inner ℝ e1 e1 at h1
  rw [hAe0, real_inner_self_eq_norm_sq, show ‖e0‖ = 1 by simp [e0]] at h0
  rw [hAe1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖e1‖ = 1 by simp [e1]] at h1
  linarith

end Witnesses
end TauCeti.Manifold
