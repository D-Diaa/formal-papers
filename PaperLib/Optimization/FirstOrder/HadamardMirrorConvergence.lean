/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.HadamardMirror
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Hadamard Mirror Flow, Mirror Descent, and Relative Smoothness

This module formalizes continuous- and discrete-time mirror algorithms on Cartan–Hadamard
manifolds for holonomy-invariant convex objectives `Q`:

1. **Busemann gap and Hadamard mirror flow**: `Optimization.busemannGap`,
   `Optimization.IsHadamardMirrorFlow`, maximal existence and uniqueness
   (`Optimization.exists_isHadamardMirrorFlow`, `Optimization.IsHadamardMirrorFlow.eqOn`),
   monotonicity `Optimization.antitoneOn_holonomyObjective_of_mirrorFlow`, Busemann gap derivative
   estimate `Optimization.hasDerivWithinAt_busemannGap_le_of_mirrorFlow`, `O(1 / t)` suboptimality
   bound `Optimization.mirrorFlow_sub_le`, and global convergence `Optimization.tendsto_mirrorFlow`.
2. **Hadamard mirror descent, relative smoothness, and dual smoothness**:
   `Optimization.riemannianBregmanDiv`, `Optimization.hadamardMirrorDescentSeq`,
   `Optimization.SatisfiesMirrorStepSize`, monotonicity and gap estimates, `O(1 / (η * N))` bound
   `Optimization.mirrorDescent_sub_le`, global convergence `Optimization.tendsto_mirrorDescent`,
   relative smoothness `Optimization.IsRelativelySmoothPair`, dual smoothness
   `Optimization.IsDualSmoothFun`, and the quadratic dual-norm specialization
   `Optimization.halfNormSqObjective`.
3. **Concrete Euclidean witnesses and sharpness**: joint positive witness on
   `EuclideanSpace ℝ (Fin 2)` inhabiting `IsDualSmoothFun`, `IsRelativelySmoothPair`,
   `SatisfiesMirrorStepSize`, `IsHadamardMirrorFlow` (`Tmax = ⊤`), `mirrorFlow_sub_le`, and
   `mirrorDescent_sub_le`, plus sharpness witnesses for `halfNormSqObjective.IsSmooth` and
   `SatisfiesMirrorStepSize`.

## Main declarations

* **Continuous mirror flow**: `Optimization.busemannGap`, `Optimization.IsHadamardMirrorFlow`,
  `Optimization.exists_isHadamardMirrorFlow`, `Optimization.IsHadamardMirrorFlow.eqOn`,
  `Optimization.antitoneOn_holonomyObjective_of_mirrorFlow`, `Optimization.mirrorFlow_sub_le`,
  `Optimization.tendsto_mirrorFlow`, `Optimization.tendsto_mirrorFlow_real`.
* **Discrete descent & smoothness**: `Optimization.riemannianBregmanDiv`,
  `Optimization.hadamardMirrorDescentSeq`, `Optimization.SatisfiesMirrorStepSize`,
  `Optimization.antitone_holonomyObjective_of_stepSize`, `Optimization.mirrorDescent_sub_le`,
  `Optimization.tendsto_mirrorDescent`, `Optimization.IsRelativelySmoothPair`,
  `Optimization.satisfiesMirrorStepSize_iff_extBregmanDiv`, `Optimization.IsDualSmoothFun`,
  `Optimization.isRelativelySmoothPair_of_isDualSmoothFun`, `Optimization.halfNormSqObjective`,
  `Optimization.isSmooth_halfNormSqObjective`, `Optimization.qGradient_halfNormSqObjective`.
* **Euclidean witnesses**: `Optimization.euclideanSpace_fin_two_mirrorConvergence_witness`,
  `Optimization.not_isSmooth_halfNormSqObjective_of_lt_one`,
  `Optimization.not_isSmooth_halfNormSqObjective_half`,
  `Optimization.not_satisfiesMirrorStepSize_halfNormSq_of_one_lt`,
  `Optimization.not_satisfiesMirrorStepSize_halfNormSq_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Optimization

section ERealLimitHelpers

private lemma tendsto_ereal_iInf_of_eventually_le {ι α : Type*} [Nonempty α] {l : Filter ι}
    {g : ι → ℝ} {v : α → ℝ} (hle : ∀ᶠ i in l, ⨅ a : α, (v a : EReal) ≤ (g i : EReal))
    (hub : ∀ a : α, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, g i ≤ v a + δ) :
    Tendsto (fun i ↦ (g i : EReal)) l (𝓝 (⨅ a : α, (v a : EReal))) := by
  let L : EReal := ⨅ a : α, (v a : EReal)
  change Tendsto (fun i ↦ (g i : EReal)) l (𝓝 L)
  have hL_top : L ≠ ⊤ := ((iInf_le (fun a ↦ (v a : EReal))
    (Classical.arbitrary α)).trans_lt (EReal.coe_lt_top _)).ne
  by_cases hL_bot : L = ⊥
  · rw [hL_bot, EReal.tendsto_nhds_bot_iff_real]; intro R
    obtain ⟨a, ha⟩ := iInf_lt_iff.mp (hL_bot.symm ▸ EReal.bot_lt_coe (R - 1))
    rw [EReal.coe_lt_coe_iff] at ha
    filter_upwards [hub a 1 zero_lt_one] with i hi; rw [EReal.coe_lt_coe_iff]; linarith
  · lift L to ℝ using ⟨hL_top, hL_bot⟩ with m hm
    rw [EReal.tendsto_coe, Metric.tendsto_nhds]; intro ε hε
    have hm_le : ∀ᶠ i in l, m ≤ g i := by
      filter_upwards [hle] with i hi; rw [← EReal.coe_le_coe_iff, hm]; exact hi
    obtain ⟨a, ha⟩ :=
      iInf_lt_iff.mp (hm.symm ▸ EReal.coe_lt_coe_iff.mpr (by linarith : m < m + ε / 2))
    rw [EReal.coe_lt_coe_iff] at ha
    filter_upwards [hm_le, hub a (ε / 2) (half_pos hε)] with i hi_lo hi_hi
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma coe_csInf_range_eq_iInf_ereal {α : Type*} [Nonempty α] {v : α → ℝ}
    (hbdd : BddBelow (Set.range v)) :
    ((⨅ a : α, v a : ℝ) : EReal) = ⨅ a : α, (v a : EReal) := by
  refine le_antisymm (le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd a)) ?_
  have htop : (⨅ a : α, (v a : EReal)) ≠ ⊤ := ((iInf_le (fun a ↦ (v a : EReal))
    (Classical.arbitrary α)).trans_lt (EReal.coe_lt_top _)).ne
  have hbot : (⨅ a : α, (v a : EReal)) ≠ ⊥ := by
    obtain ⟨c, hc⟩ := hbdd
    exact (EReal.bot_lt_coe c |>.trans_le (le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr
      (hc ⟨a, rfl⟩))).ne'
  lift (⨅ a : α, (v a : EReal)) to ℝ using ⟨htop, hbot⟩ with m hm
  rw [EReal.coe_le_coe_iff]
  exact le_ciInf fun a ↦ by rw [← EReal.coe_le_coe_iff, hm]; exact iInf_le _ a

end ERealLimitHelpers

/-! ### 1. Busemann gap and Hadamard mirror flow -/

section HadamardMirrorFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section CoreFlowDefs

variable (I) in
/-- **Busemann gap** `f^r(x) := f(x) + b^r(x)` associated with a geodesic ray `r`. -/
def busemannGap (f : M → ℝ) (r : RayPoint I M) (x : M) : ℝ := f x + unnormBusemann I r x

variable (I) in
/-- Definitional unfolding of `busemannGap`. -/
theorem busemannGap_def (f : M → ℝ) (r : RayPoint I M) :
    busemannGap I f r = fun x ↦ f x + unnormBusemann I r x := by funext x; rw [busemannGap]

variable (I) in
/-- Evaluating `busemannGap` at a point `x : M`. -/
@[simp]
theorem busemannGap_apply (f : M → ℝ) (r : RayPoint I M) (x : M) :
    busemannGap I f r x = f x + unnormBusemann I r x := by rw [busemannGap]

variable (I) in
/-- Forward **Hadamard mirror flow** on `[0, Tmax)`: a curve `x : ℝ → M` solving
`x'(t) = -(∇^Q f)(x t)` within `Ici 0` for all `0 ≤ t < Tmax` with `0 < Tmax`. -/
@[expose] def IsHadamardMirrorFlow (Q : HolonomyConvexObjective I M) (f : M → ℝ) (x : ℝ → M)
    (Tmax : WithTop ℝ) : Prop :=
  0 < Tmax ∧ ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax →
    HasMFDerivWithinAt 𝓘(ℝ) I x (Ici 0) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-qGradient I Q f (x t)))

variable (I) in
/-- Definitional unfolding of `IsHadamardMirrorFlow`. -/
theorem isHadamardMirrorFlow_def (Q : HolonomyConvexObjective I M) (f : M → ℝ) (x : ℝ → M)
    (Tmax : WithTop ℝ) :
    IsHadamardMirrorFlow I Q f x Tmax ↔
      0 < Tmax ∧ ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax →
        HasMFDerivWithinAt 𝓘(ℝ) I x (Ici 0) t
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-qGradient I Q f (x t))) := Iff.rfl

end CoreFlowDefs

variable [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]

private lemma mvfderiv_busemannGap (f : M → ℝ) (r : RayPoint I M) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mvfderiv I (busemannGap I f r) x = mvfderiv I f x + mvfderiv I (unnormBusemann I r) x := by
  rw [busemannGap_def]
  exact mvfderiv_add hf (hasMFDerivAt_unnormBusemann_along_ray I r x).mdifferentiableAt

private lemma mdifferentiableAt_busemannGap (f : M → ℝ) (r : RayPoint I M) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    MDifferentiableAt I 𝓘(ℝ) (busemannGap I f r) x := by
  rw [busemannGap_def]
  exact hf.add (hasMFDerivAt_unnormBusemann_along_ray I r x).mdifferentiableAt

private lemma neg_mvfderiv_unnormBusemann_eq_riesz (r : RayPoint I M) (x : M) :
    -mvfderiv I (unnormBusemann I r) x = (Riemannian.Tensor.rieszDual (I := I) x).symm
      (rayBoundaryEquivTangentSpace I x (⟦r⟧ : GeodesicRayBoundary I M)) := by
  ext v; rw [neg_apply, ← inner_mgradient, mgradient_unnormBusemann_along_ray I r x,
    inner_neg_left, neg_neg, ← Riemannian.Tensor.inner_rieszDual,
    LinearIsometryEquiv.apply_symm_apply]

/-- Geodesic convexity of `busemannGap` whenever `f` is geodesically convex. -/
theorem IsGeodesicallyConvex.busemannGap {f : M → ℝ}
    (hf : IsGeodesicallyConvex I f) (r : RayPoint I M) :
    IsGeodesicallyConvex I (busemannGap I f r) := by
  rw [isGeodesicallyConvex_def] at hf ⊢; intro p v
  convert (hf p v).add (convexOn_unnormBusemann_geodesic I r p v) using 2 with t
  exact busemannGap_apply I f r _

variable (I) in
/-- **Global minimality of `busemannGap` along the gradient ray**: for a differentiable
geodesically convex `f`, the ray `r := ⟨y, mgradient I f y⟩` achieves the global minimum of
`busemannGap I f r` at `y`. -/
theorem busemannGap_ge_self_of_ray {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f) (y z : M) :
    busemannGap I f ⟨y, mgradient I f y⟩ y ≤ busemannGap I f ⟨y, mgradient I f y⟩ z := by
  let r : RayPoint I M := ⟨y, mgradient I f y⟩
  have hfirst := IsGeodesicallyConvex.first_order_le I (hf_conv.busemannGap r)
    (fun w ↦ mdifferentiableAt_busemannGap f r w (hf_diff w)) z y
  have hderiv0 : mvfderiv I (busemannGap I f r) y = 0 := by
    rw [mvfderiv_busemannGap f r y (hf_diff y)]; ext v
    have h1 := congrArg (fun L : StrongDual ℝ (TangentSpace I y) ↦ L v)
      (neg_mvfderiv_unnormBusemann_eq_riesz r y)
    rw [neg_apply, rayBoundaryEquivTangentSpace_mk, mgradient_def,
      LinearIsometryEquiv.symm_apply_apply] at h1
    rw [add_apply, neg_eq_iff_eq_neg.mp h1, add_neg_cancel, zero_apply]
  rw [hderiv0, zero_apply, add_zero] at hfirst; exact hfirst

private lemma contMDiff_neg_qGradient (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hdom : ∀ x : M, mvfderiv I f x ∈ interior (effDom (Q x)))
    {p₀ : M} (hQ2 : ContDiffOn ℝ 2 (fun α ↦ extVal (Q p₀ α)) (interior (effDom (Q p₀)))) :
    ContMDiff I I.tangent 1 (fun x : M ↦
      (TotalSpace.mk' E x (-qGradient I Q f x) : TangentBundle I M)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  exact (contMDiff_qGradient I Q hf hdom hQ2).neg_section

variable (I) in
/-- **Maximal existence of the Hadamard mirror flow**: if `f` is `C^2`, `df` remains in
`interior (effDom (Q ·))`, and `Q p₀` is `C^2` on its interior domain, then for every `x₀ : M`
there exists a maximal forward Hadamard mirror flow `(x, Tmax)` starting at `x₀` which either is
global (`Tmax = ⊤`) or exits every compact set as `t → b⁻` when `Tmax = b < ⊤`. -/
theorem exists_isHadamardMirrorFlow (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hdom : ∀ x : M, mvfderiv I f x ∈ interior (effDom (Q x)))
    {p₀ : M} (hQ2 : ContDiffOn ℝ 2 (fun α ↦ extVal (Q p₀ α)) (interior (effDom (Q p₀))))
    (x₀ : M) :
    ∃ (x : ℝ → M) (Tmax : WithTop ℝ),
      x 0 = x₀ ∧ IsHadamardMirrorFlow I Q f x Tmax ∧
        (Tmax = ⊤ ∨ ∃ b : ℝ, 0 < b ∧ Tmax = (b : WithTop ℝ) ∧
          ∀ K : Set M, IsCompact K → ∀ᶠ t in 𝓝[<] b, x t ∉ K) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : BoundarylessManifold I M :=
    { isInteriorPoint' := fun _ ↦ BoundarylessManifold.isInteriorPoint }
  let v : (z : M) → TangentSpace I z := fun z ↦ -qGradient I Q f z
  have hv : CMDiff 1 (fun z : M ↦ (⟨z, v z⟩ : TangentBundle I M)) :=
    contMDiff_neg_qGradient Q hf hdom hQ2
  let x : ℝ → M := maximalIntegralCurve v x₀; let J : Set ℝ := maximalIntegralCurveInterval v x₀
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv x₀)
  have hcurve := isMIntegralCurveOn_maximalIntegralCurve (I := I) (x := x₀) hv
  by_cases hbdd : BddAbove J
  · let b : ℝ := sSup J
    obtain ⟨a, ha0, hb0, hab⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB (isLUB_csSup ⟨0, h0⟩ hbdd)
    refine ⟨x, (b : WithTop ℝ), maximalIntegralCurve_zero, ⟨WithTop.coe_lt_coe.mpr hb0,
      fun t ht0 htT ↦ ?_⟩, Or.inr ⟨b, hb0, rfl, fun K hK ↦
        eventually_notMem_nhdsLT_maximalIntegralCurve hv (isLUB_csSup ⟨0, h0⟩ hbdd) hK⟩⟩
    have htJ : t ∈ J := hab ⟨lt_of_lt_of_le ha0 ht0, WithTop.coe_lt_coe.mp htT⟩
    exact ((hcurve t htJ).hasMFDerivAt (isOpen_maximalIntegralCurveInterval.mem_nhds
      htJ)).hasMFDerivWithinAt
  · refine ⟨x, ⊤, maximalIntegralCurve_zero, ⟨WithTop.coe_lt_top 0, fun t ht0 _ ↦ ?_⟩, Or.inl rfl⟩
    obtain ⟨b, hbJ, htb⟩ := not_bddAbove_iff.mp hbdd t
    have htJ : t ∈ J := ordConnected_maximalIntegralCurveInterval.out h0 hbJ ⟨ht0, htb.le⟩
    exact ((hcurve t htJ).hasMFDerivAt (isOpen_maximalIntegralCurveInterval.mem_nhds
      htJ)).hasMFDerivWithinAt

/-- **Uniqueness of the Hadamard mirror flow**: any two forward mirror flows `x` and `y` starting
at `x 0 = y 0` agree on `{t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tx ∧ (t : WithTop ℝ) < Ty}`. -/
theorem IsHadamardMirrorFlow.eqOn {Q : HolonomyConvexObjective I M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hdom : ∀ z : M, mvfderiv I f z ∈ interior (effDom (Q z)))
    {p₀ : M} (hQ2 : ContDiffOn ℝ 2 (fun α ↦ extVal (Q p₀ α)) (interior (effDom (Q p₀))))
    {x y : ℝ → M} {Tx Ty : WithTop ℝ}
    (hx : IsHadamardMirrorFlow I Q f x Tx) (hy : IsHadamardMirrorFlow I Q f y Ty)
    (h0 : x 0 = y 0) :
    EqOn x y {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tx ∧ (t : WithTop ℝ) < Ty} := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : BoundarylessManifold I M :=
    { isInteriorPoint' := fun _ ↦ BoundarylessManifold.isInteriorPoint }
  let v : (z : M) → TangentSpace I z := fun z ↦ -qGradient I Q f z
  have hv : CMDiff 1 (fun z : M ↦ (⟨z, v z⟩ : TangentBundle I M)) :=
    contMDiff_neg_qGradient Q hf hdom hQ2
  intro t ⟨ht0, htx, hty⟩
  rcases eq_or_lt_of_le ht0 with rfl | _
  · exact h0
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | EqOn x y (Icc 0 s)}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht0⟩, fun r hr ↦ by
    have : r = 0 := le_antisymm hr.2 hr.1; subst this; exact h0⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩; let s₀ : ℝ := sSup S
  have hs₀_nonneg : 0 ≤ s₀ := le_csSup hSbdd hS0
  have hs₀_le : s₀ ≤ t := csSup_le ⟨0, hS0⟩ fun _ hs ↦ hs.1.2
  have hx_cont : ContinuousOn x (Icc 0 t) := fun r hr ↦
    ((hx.2 r hr.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr.2) htx)).continuousWithinAt).mono
      fun _ h ↦ h.1
  have hy_cont : ContinuousOn y (Icc 0 t) := fun r hr ↦
    ((hy.2 r hr.1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hr.2) hty)).continuousWithinAt).mono
      fun _ h ↦ h.1
  have hs₀_mem : s₀ ∈ S := by
    refine ⟨⟨hs₀_nonneg, hs₀_le⟩, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
    · rcases eq_or_lt_of_le hs₀_nonneg with hs0 | hs_pos
      · rw [← hs0]; exact h0
      · have heq_Ico : EqOn x y (Ico 0 s₀) := fun u hu ↦ by
          obtain ⟨s, hsS, hus⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hu.2; exact hsS.2 ⟨hu.1, hus.le⟩
        have hne : (𝓝[Ico 0 s₀] s₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico hs_pos.ne]; exact ⟨hs_pos.le, le_rfl⟩)
        exact tendsto_nhds_unique' hne ((hx_cont s₀ ⟨hs_pos.le, hs₀_le⟩).tendsto.mono_left
            (nhdsWithin_mono s₀ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hs₀_le))))
          (((hy_cont s₀ ⟨hs_pos.le, hs₀_le⟩).tendsto.mono_left (nhdsWithin_mono s₀
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hs₀_le)))).congr'
              (eventually_nhdsWithin_of_forall fun u hu ↦ (heq_Ico hu).symm))
    · obtain ⟨s, hsS, hrs⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ hr_lt; exact hsS.2 ⟨hr.1, hrs.le⟩
  by_contra hneq
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_le fun heq ↦ hneq (hs₀_mem.2 ⟨ht0, heq.symm.le⟩)
  let p : M := x s₀; have hyp : y s₀ = p := (hs₀_mem.2 ⟨hs₀_nonneg, le_rfl⟩).symm
  let φ := extChartAt I p
  let w : E → E := fun z ↦ tangentCoordChange I (φ.symm z) p (φ.symm z) (v (φ.symm z))
  have hvat : ContDiffAt ℝ 1 w (φ p) := by
    have hcmd := hv p; rw [contMDiffAt_iff] at hcmd
    exact (hcmd.2.contDiffAt (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)).snd
  obtain ⟨K, u, hu_nhds, hlip⟩ := hvat.exists_lipschitzOnWith
  have hnhds_x : ∀ᶠ r in 𝓝[Icc 0 t] s₀, x r ∈ φ.source ∧ φ (x r) ∈ u := by
    have hcont : ContinuousWithinAt x (Icc 0 t) s₀ := hx_cont s₀ ⟨hs₀_nonneg, hs₀_le⟩
    exact (hcont.eventually_mem ((isOpen_extChartAt_source p).mem_nhds
      (mem_extChartAt_source p))).and (((continuousAt_extChartAt'
        (mem_extChartAt_source p)).comp_continuousWithinAt hcont).eventually hu_nhds)
  have hnhds_y : ∀ᶠ r in 𝓝[Icc 0 t] s₀, y r ∈ φ.source ∧ φ (y r) ∈ u := by
    have hcont : ContinuousWithinAt y (Icc 0 t) s₀ := hy_cont s₀ ⟨hs₀_nonneg, hs₀_le⟩
    have hysrc : y s₀ ∈ φ.source := hyp ▸ mem_extChartAt_source p
    exact (hcont.eventually_mem ((isOpen_extChartAt_source p).mem_nhds hysrc)).and
      (((continuousAt_extChartAt' hysrc).comp_continuousWithinAt hcont).eventually
        (by simpa [φ, p, hyp] using hu_nhds))
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hnhds_x.and hnhds_y)
  let δ : ℝ := min (ε / 2) (t - s₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (sub_pos.mpr hs₀_lt)
  have hδ_sub : Icc s₀ (s₀ + δ) ⊆ Icc 0 t := fun r hr ↦
    ⟨hs₀_nonneg.trans hr.1, hr.2.trans (by linarith [min_le_right (ε / 2) (t - s₀)])⟩
  have hr_ball : ∀ r ∈ Icc s₀ (s₀ + δ), r ∈ Metric.ball s₀ ε := fun r hr ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith [hr.2, min_le_left (ε / 2) (t - s₀)]
  have hx_curve : IsMIntegralCurveOn x v (Icc s₀ (s₀ + δ)) := fun r hr ↦
    (hx.2 r (hδ_sub hr).1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hδ_sub hr).2) htx)).mono
      fun _ hs ↦ (hδ_sub hs).1
  have hy_curve : IsMIntegralCurveOn y v (Icc s₀ (s₀ + δ)) := fun r hr ↦
    (hy.2 r (hδ_sub hr).1 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hδ_sub hr).2) hty)).mono
      fun _ hs ↦ (hδ_sub hs).1
  have hnhds_sub : ∀ r ∈ Ico s₀ (s₀ + δ), Icc s₀ (s₀ + δ) ∈ 𝓝[Ici r] r := fun r hr ↦
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (s₀ + δ), Iio_mem_nhds hr.2, fun z ⟨hz1, hz2⟩ ↦ ⟨hr.1.trans hz2, hz1.le⟩⟩
  have hderiv_x : ∀ r ∈ Ico s₀ (s₀ + δ),
      HasDerivWithinAt (φ ∘ x) (w ((φ ∘ x) r)) (Ici r) r := fun r hr ↦ by
    have hx_src := (hε ⟨hr_ball r (Ico_subset_Icc_self hr), hδ_sub (Ico_subset_Icc_self hr)⟩).1.1
    have hd := (hx_curve.hasDerivWithinAt (t₀ := s₀) (Ico_subset_Icc_self hr)
      hx_src).mono_of_mem_nhdsWithin (hnhds_sub r hr)
    dsimp only [w, Function.comp_apply]; rwa [φ.left_inv hx_src]
  have hderiv_y : ∀ r ∈ Ico s₀ (s₀ + δ),
      HasDerivWithinAt (φ ∘ y) (w ((φ ∘ y) r)) (Ici r) r := fun r hr ↦ by
    have hy_src := (hε ⟨hr_ball r (Ico_subset_Icc_self hr), hδ_sub (Ico_subset_Icc_self hr)⟩).2.1
    have hd := (hy_curve.hasDerivWithinAt (t₀ := s₀) (Ico_subset_Icc_self hr)
      (by simpa [φ, p, hyp] using hy_src)).mono_of_mem_nhdsWithin (hnhds_sub r hr)
    rw [hyp] at hd; dsimp only [w, Function.comp_apply]; rwa [φ.left_inv hy_src]
  have heq_chart : EqOn (φ ∘ x) (φ ∘ y) (Icc s₀ (s₀ + δ)) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ w) (s := fun _ ↦ u) (fun _ _ ↦ hlip)
      (fun r hr ↦ (continuousAt_extChartAt' (hε ⟨hr_ball r hr, hδ_sub hr⟩).1.1
        ).comp_continuousWithinAt ((hx_cont.mono hδ_sub) r hr)) hderiv_x
      (fun r hr ↦ (hε ⟨hr_ball r (Ico_subset_Icc_self hr),
        hδ_sub (Ico_subset_Icc_self hr)⟩).1.2)
      (fun r hr ↦ (continuousAt_extChartAt' (hε ⟨hr_ball r hr, hδ_sub hr⟩).2.1
        ).comp_continuousWithinAt ((hy_cont.mono hδ_sub) r hr)) hderiv_y
      (fun r hr ↦ (hε ⟨hr_ball r (Ico_subset_Icc_self hr),
        hδ_sub (Ico_subset_Icc_self hr)⟩).2.2) (by simp [Function.comp_apply, p, hyp])
  have hmem_new : s₀ + δ ∈ S := ⟨⟨by linarith, by linarith [min_le_right (ε / 2) (t - s₀)]⟩,
    fun r hr ↦ by
      rcases le_or_gt r s₀ with hrs | hsr
      · exact hs₀_mem.2 ⟨hr.1, hrs⟩
      · exact φ.injOn (hε ⟨hr_ball r ⟨hsr.le, hr.2⟩, hδ_sub ⟨hsr.le, hr.2⟩⟩).1.1
          (hε ⟨hr_ball r ⟨hsr.le, hr.2⟩, hδ_sub ⟨hsr.le, hr.2⟩⟩).2.1 (heq_chart ⟨hsr.le, hr.2⟩)⟩
  linarith [le_csSup hSbdd hmem_new]

variable (I) in
/-- **Monotonicity along the Hadamard mirror flow (`lem:descentHirai`)**: when `f` is `C^2` and
geodesically convex and `df(x t)` stays in `interior (effDom (Q (x t)))` for `0 ≤ t < Tmax`, the
function `t ↦ extVal (Q (x t) (df(x t)))` is antitone on `[0, Tmax)`. -/
theorem antitoneOn_holonomyObjective_of_mirrorFlow (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_c2 : ContMDiff I 𝓘(ℝ) 2 f) (hf_conv : IsGeodesicallyConvex I f) {x : ℝ → M}
    {Tmax : WithTop ℝ} (hx : IsHadamardMirrorFlow I Q f x Tmax)
    (hdom : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax →
      mvfderiv I f (x t) ∈ interior (effDom (Q (x t)))) :
    AntitoneOn (fun t : ℝ ↦ extVal (Q (x t) (mvfderiv I f (x t))))
      {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tmax} := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let D : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tmax}
  have hD_conv : Convex ℝ D := fun s hs t ht a b ha hb hab ↦ by
    refine ⟨add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hb ht.1), ?_⟩
    cases Tmax using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top _
    | coe T =>
      have hsT : s < T := WithTop.coe_lt_coe.mp hs.2
      have htT : t < T := WithTop.coe_lt_coe.mp ht.2
      rw [WithTop.coe_lt_coe, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_mul, zero_add]; rw [zero_add] at hab; rwa [hab, one_mul]
      · have hT : a * T + b * T = T := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_lt_mul_of_pos_left hsT ha_pos, mul_le_mul_of_nonneg_left htT.le hb, hT]
  have hD_unique : ∀ t ∈ D, UniqueDiffWithinAt ℝ D t := fun t ht ↦ by
    cases Tmax using WithTop.recTopCoe with
    | top => exact ((uniqueDiffOn_Ici 0) t ht.1).mono fun s hs ↦ ⟨hs, WithTop.coe_lt_top _⟩
    | coe T =>
      refine (uniqueDiffWithinAt_Ici t).mono_nhds (nhdsWithin_le_iff.mpr <|
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio T, Iio_mem_nhds
          (WithTop.coe_lt_coe.mp ht.2), fun s ⟨hs1, hs2⟩ ↦
            ⟨ht.1.trans hs2, WithTop.coe_lt_coe.mpr hs1⟩⟩)
  have hderiv : ∀ t ∈ D, HasDerivWithinAt (fun s : ℝ ↦ extVal (Q (x s) (mvfderiv I f (x s))))
      (-TauCeti.Manifold.hessian I f (x t) (qGradient I Q f (x t)) (qGradient I Q f (x t)))
      D t := fun t ht ↦ by
    have hchain := hasDerivWithinAt_holonomyObjective_mvfderiv I Q hf_c2 (hD_unique t ht)
      ((hx.2 t ht.1 ht.2).mono fun s hs ↦ hs.1) (hdom t ht.1 ht.2)
    rwa [show TauCeti.Manifold.hessian I f (x t) (-qGradient I Q f (x t))
          (qGradient I Q f (x t)) = -TauCeti.Manifold.hessian I f (x t)
            (qGradient I Q f (x t)) (qGradient I Q f (x t)) by
        rw [← neg_one_smul ℝ (qGradient I Q f (x t)), TauCeti.Manifold.hessian_smul_left,
          neg_one_mul]] at hchain
  exact antitoneOn_of_hasDerivWithinAt_nonpos hD_conv
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
    fun t _ ↦ neg_nonpos.mpr (IsGeodesicallyConvex.hessian_nonneg I hf_conv
      (hf_c2.contMDiffAt.of_le (by simp)) (qGradient I Q f (x t)))

variable (I) in
/-- Derivative formula for `busemannGap I f r ∘ x` along a Hadamard mirror flow. -/
theorem hasDerivWithinAt_busemannGap_of_mirrorFlow (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_diff : MDifferentiable I 𝓘(ℝ) f) {x : ℝ → M} {Tmax : WithTop ℝ}
    (hx : IsHadamardMirrorFlow I Q f x Tmax) (r : RayPoint I M) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : (t : WithTop ℝ) < Tmax) :
    HasDerivWithinAt (fun s : ℝ ↦ busemannGap I f r (x s))
      (mvfderiv I (busemannGap I f r) (x t) (-qGradient I Q f (x t))) (Ici 0) t :=
  TauCeti.Manifold.hasDerivWithinAt_comp_curve (mdifferentiableAt_busemannGap f r (x t)
    (hf_diff (x t))) (hx.2 t ht0 htT)

variable (I) in
/-- **Busemann gap derivative estimate (`lem:continuous-smallf`)**: along a Hadamard mirror flow,
for any geodesic ray `r` and `0 ≤ t < Tmax` with `df(x t) ∈ interior (effDom (Q (x t)))`, the
right/within derivative `d` of `busemannGap I f r ∘ x` satisfies
`((d + extVal (Q (x t) (df(x t))) : ℝ) : WithTop ℝ) ≤ qObjectiveRay I Q ⟦r⟧`. -/
theorem hasDerivWithinAt_busemannGap_le_of_mirrorFlow (Q : HolonomyConvexObjective I M)
    {f : M → ℝ} (hf_diff : MDifferentiable I 𝓘(ℝ) f) {x : ℝ → M} {Tmax : WithTop ℝ}
    (hx : IsHadamardMirrorFlow I Q f x Tmax) (r : RayPoint I M) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : (t : WithTop ℝ) < Tmax)
    (hdom : mvfderiv I f (x t) ∈ interior (effDom (Q (x t)))) :
    ∃ d : ℝ, HasDerivWithinAt (fun s : ℝ ↦ busemannGap I f r (x s)) d (Ici 0) t ∧
      ((d + extVal (Q (x t) (mvfderiv I f (x t))) : ℝ) : WithTop ℝ) ≤
        qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) := by
  let d := mvfderiv I (busemannGap I f r) (x t) (-qGradient I Q f (x t))
  refine ⟨d, hasDerivWithinAt_busemannGap_of_mirrorFlow I Q hf_diff hx r ht0 htT, ?_⟩
  let β : StrongDual ℝ (TangentSpace I (x t)) := -mvfderiv I (unnormBusemann I r) (x t)
  have hd_eq : d = fderiv ℝ (fun γ ↦ extVal (Q (x t) γ)) (mvfderiv I f (x t))
      (β - mvfderiv I f (x t)) := by
    rw [← apply_qGradient I Q f (x t), sub_apply]; dsimp only [d, β]
    rw [mvfderiv_busemannGap f r (x t) (hf_diff (x t)), map_neg, add_apply, neg_apply]; ring
  have hsub := subgradient_le_of_epigraph_convex (Q.q1_convex (x t)) hdom
    (Q.q3_diff (x t) _ hdom) β
  rw [add_comm (extVal _), ← hd_eq] at hsub
  rwa [qObjectiveRay_eq_neg_mvfderiv_unnormBusemann I Q r (x t)]

variable (I) in
/-- Finite-valued specialization of `hasDerivWithinAt_busemannGap_le_of_mirrorFlow` when
`qObjectiveRay I Q ⟦r⟧ ≠ ⊤`. -/
theorem hasDerivWithinAt_busemannGap_le_sub_of_mirrorFlow (Q : HolonomyConvexObjective I M)
    {f : M → ℝ} (hf_diff : MDifferentiable I 𝓘(ℝ) f) {x : ℝ → M} {Tmax : WithTop ℝ}
    (hx : IsHadamardMirrorFlow I Q f x Tmax) (r : RayPoint I M) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : (t : WithTop ℝ) < Tmax)
    (hdom : mvfderiv I f (x t) ∈ interior (effDom (Q (x t))))
    (hr_fin : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) ≠ ⊤) :
    ∃ d : ℝ, HasDerivWithinAt (fun s : ℝ ↦ busemannGap I f r (x s)) d (Ici 0) t ∧
      d ≤ extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M)) -
        extVal (Q (x t) (mvfderiv I f (x t))) := by
  obtain ⟨d, hd, hle⟩ := hasDerivWithinAt_busemannGap_le_of_mirrorFlow I Q hf_diff hx r ht0 htT hdom
  lift qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) to ℝ using hr_fin with q hq
  rw [WithTop.coe_le_coe] at hle; exact ⟨d, hd, by simp; linarith⟩

variable (I) in
/-- **`O(1 / t)` convergence rate for the Hadamard mirror flow (`thm:main-continuous`)**:
for any geodesic ray `r` with finite ray objective `qObjectiveRay I Q ⟦r⟧ ≠ ⊤` and bounded-below
`busemannGap I f r`, along a mirror flow on `[0, Tmax)` where `df` stays in
`interior (effDom (Q ·))`,
`extVal (Q (x t) (df(x t))) - extVal (qObjectiveRay I Q ⟦r⟧) ≤
  (busemannGap I f r (x 0) - ⨅ y, busemannGap I f r y) / t` for every `0 < t < Tmax`. -/
theorem mirrorFlow_sub_le (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_c2 : ContMDiff I 𝓘(ℝ) 2 f) (hf_conv : IsGeodesicallyConvex I f) {x : ℝ → M}
    {Tmax : WithTop ℝ} (hx : IsHadamardMirrorFlow I Q f x Tmax)
    (hdom : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < Tmax →
      mvfderiv I f (x t) ∈ interior (effDom (Q (x t))))
    (r : RayPoint I M) (hr_fin : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) ≠ ⊤)
    (hbdd : BddBelow (Set.range (busemannGap I f r))) {t : ℝ} (ht0 : 0 < t)
    (htT : (t : WithTop ℝ) < Tmax) :
    extVal (Q (x t) (mvfderiv I f (x t))) -
        extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M)) ≤
      (busemannGap I f r (x 0) - ⨅ y : M, busemannGap I f r y) / t := by
  have hf_diff : MDifferentiable I 𝓘(ℝ) f := hf_c2.mdifferentiable (by norm_num)
  let g : ℝ → ℝ := fun s ↦ busemannGap I f r (x s)
  let d : ℝ → ℝ := fun s ↦ mvfderiv I (busemannGap I f r) (x s) (-qGradient I Q f (x s))
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (d s) s := fun s hs ↦
    (hasDerivWithinAt_busemannGap_of_mirrorFlow I Q hf_diff hx r hs.1.le
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2.le) htT)).hasDerivAt (Ici_mem_nhds hs.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g d ht0
    (fun s hs ↦ ((hasDerivWithinAt_busemannGap_of_mirrorFlow I Q hf_diff hx r hs.1
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) htT)).continuousWithinAt).mono fun _ h ↦ h.1)
    hg_deriv
  have hcT : (c : WithTop ℝ) < Tmax := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hc.2.le) htT
  obtain ⟨dc, hdc_deriv, hdc_le⟩ := hasDerivWithinAt_busemannGap_le_sub_of_mirrorFlow I Q hf_diff
    hx r hc.1.le hcT (hdom c hc.1.le hcT) hr_fin
  have hdc_eq : d c = dc := (hg_deriv c hc).unique (hdc_deriv.hasDerivAt (Ici_mem_nhds hc.1))
  have hmono := antitoneOn_holonomyObjective_of_mirrorFlow I Q hf_c2 hf_conv hx hdom
    ⟨hc.1.le, hcT⟩ ⟨ht0.le, htT⟩ hc.2.le
  rw [sub_zero] at hslope
  calc extVal (Q (x t) (mvfderiv I f (x t))) -
        extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M))
      ≤ -dc := by linarith
    _ = (g 0 - g t) / t := by rw [← hdc_eq, hslope]; ring
    _ ≤ (g 0 - ⨅ y : M, busemannGap I f r y) / t :=
        div_le_div_of_nonneg_right (sub_le_sub_left (ciInf_le hbdd (x t)) _) ht0.le

variable (I) in
/-- **Global `EReal` convergence of the Hadamard mirror flow over the interior domain**:
if `x` is a global mirror flow (`Tmax = ⊤`) whose iterates keep `df(x t)` in
`interior (effDom (Q (x t)))`, then `(extVal (Q (x t) (df(x t))) : EReal)` converges as
`t → ∞` to the infimum over `{y : M // mvfderiv I f y ∈ interior (effDom (Q y))}`. -/
theorem tendsto_mirrorFlow_interior (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_c2 : ContMDiff I 𝓘(ℝ) 2 f) (hf_conv : IsGeodesicallyConvex I f) {x : ℝ → M}
    (hx : IsHadamardMirrorFlow I Q f x ⊤)
    (hdom : ∀ t : ℝ, 0 ≤ t → mvfderiv I f (x t) ∈ interior (effDom (Q (x t)))) :
    Tendsto (fun t : ℝ ↦ (extVal (Q (x t) (mvfderiv I f (x t))) : EReal)) atTop
      (𝓝 (⨅ y : {y : M // mvfderiv I f y ∈ interior (effDom (Q y))},
        (extVal (Q y.1 (mvfderiv I f y.1)) : EReal))) := by
  have : Nonempty {y : M // mvfderiv I f y ∈ interior (effDom (Q y))} := ⟨⟨x 0, hdom 0 le_rfl⟩⟩
  have hf_diff : MDifferentiable I 𝓘(ℝ) f := hf_c2.mdifferentiable (by norm_num)
  refine tendsto_ereal_iInf_of_eventually_le ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact iInf_le (fun y : {y : M // mvfderiv I f y ∈ interior (effDom (Q y))} ↦
      (extVal (Q y.1 (mvfderiv I f y.1)) : EReal)) ⟨x t, hdom t ht⟩
  · intro y δ hδ; let r : RayPoint I M := ⟨y.1, mgradient I f y.1⟩
    have hr_eq : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) = Q y.1 (mvfderiv I f y.1) := by
      rw [qObjectiveRay_mk]; dsimp only [r]; congr 1
      rw [mgradient_def, LinearIsometryEquiv.symm_apply_apply]
    have hr_fin : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) ≠ ⊤ := by
      rw [hr_eq]; exact (mem_effDom_iff _ _).mp (interior_subset y.2)
    let C : ℝ := busemannGap I f r (x 0) - ⨅ z : M, busemannGap I f r z
    filter_upwards [eventually_gt_atTop (max 1 (C / δ))] with t ht
    have ht_pos : 0 < t := lt_of_le_of_lt (le_trans zero_le_one (le_max_left 1 (C / δ))) ht
    have hsub := mirrorFlow_sub_le I Q hf_c2 hf_conv hx (fun s hs _ ↦ hdom s hs) r hr_fin
      ⟨busemannGap I f r y.1, fun _ ⟨z, hz⟩ ↦
        hz ▸ busemannGap_ge_self_of_ray I hf_conv hf_diff y.1 z⟩ ht_pos (WithTop.coe_lt_top t)
    rw [hr_eq] at hsub
    have hCt : C / t ≤ δ := (div_le_iff₀ ht_pos).mpr
      (by linarith [(div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right 1 (C / δ)) ht)])
    linarith

variable (I) in
/-- **Global `EReal` convergence of the Hadamard mirror flow (`thm:main-continuous`)**:
if `x` is a global mirror flow (`Tmax = ⊤`) and `df y ∈ interior (effDom (Q y))` for all `y : M`,
then `(extVal (Q (x t) (df(x t))) : EReal) → ⨅ y : M, (extVal (Q y (df y)) : EReal)` as
`t → ∞`. -/
theorem tendsto_mirrorFlow (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_c2 : ContMDiff I 𝓘(ℝ) 2 f) (hf_conv : IsGeodesicallyConvex I f) {x : ℝ → M}
    (hx : IsHadamardMirrorFlow I Q f x ⊤)
    (hdom : ∀ y : M, mvfderiv I f y ∈ interior (effDom (Q y))) :
    Tendsto (fun t : ℝ ↦ (extVal (Q (x t) (mvfderiv I f (x t))) : EReal)) atTop
      (𝓝 (⨅ y : M, (extVal (Q y (mvfderiv I f y)) : EReal))) := by
  have htend := tendsto_mirrorFlow_interior I Q hf_c2 hf_conv hx fun t _ ↦ hdom (x t)
  rwa [← Equiv.iInf_comp (g := fun y : M ↦ (extVal (Q y (mvfderiv I f y)) : EReal))
    (Equiv.subtypeUnivEquiv hdom)]

variable (I) in
/-- **Global `ℝ` convergence of the Hadamard mirror flow**: when `Q (·, df(·))` is bounded below
on `M` and `df y ∈ interior (effDom (Q y))` everywhere, `extVal (Q (x t) (df(x t)))` converges
in `ℝ` to `⨅ y : M, extVal (Q y (df y))` as `t → ∞`. -/
theorem tendsto_mirrorFlow_real (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_c2 : ContMDiff I 𝓘(ℝ) 2 f) (hf_conv : IsGeodesicallyConvex I f) {x : ℝ → M}
    (hx : IsHadamardMirrorFlow I Q f x ⊤)
    (hdom : ∀ y : M, mvfderiv I f y ∈ interior (effDom (Q y)))
    (hbdd : BddBelow (Set.range (fun y : M ↦ extVal (Q y (mvfderiv I f y))))) :
    Tendsto (fun t : ℝ ↦ extVal (Q (x t) (mvfderiv I f (x t)))) atTop
      (𝓝 (⨅ y : M, extVal (Q y (mvfderiv I f y)))) := by
  have : Nonempty M := ⟨x 0⟩; rw [← EReal.tendsto_coe, coe_csInf_range_eq_iInf_ereal hbdd]
  exact tendsto_mirrorFlow I Q hf_c2 hf_conv hx hdom
end HadamardMirrorFlow
/-! ### 2. Hadamard mirror descent, relative smoothness, and dual smoothness -/
section HadamardMirrorDescent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]
section CoreDescentDefs
variable (I) in
/-- **Riemannian Bregman divergence** `D_f(x, y) := f(x) - (f(y) + df_y(log_y x))` on a
Hadamard manifold. -/
def riemannianBregmanDiv (f : M → ℝ) (x y : M) : ℝ :=
  f x - (f y + mvfderiv I f y (hadamardLog I y x))

variable (I) in
/-- Definitional unfolding of `riemannianBregmanDiv`. -/
theorem riemannianBregmanDiv_def (f : M → ℝ) (x y : M) :
    riemannianBregmanDiv I f x y = f x - (f y + mvfderiv I f y (hadamardLog I y x)) := by
  rw [riemannianBregmanDiv]

variable (I) in
/-- **Hadamard mirror descent sequence** `x_{k+1} = exp_{x_k}(-η · (∇^Q f)(x_k))`. -/
def hadamardMirrorDescentSeq (Q : HolonomyConvexObjective I M) (f : M → ℝ) (η : ℝ) (x₀ : M) :
    ℕ → M := Nat.rec x₀ fun _ xk ↦ riemannianExp I M xk ((-η) • qGradient I Q f xk)

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
variable (I) in
/-- Definitional unfolding of `hadamardMirrorDescentSeq`. -/
theorem hadamardMirrorDescentSeq_def (Q : HolonomyConvexObjective I M) (f : M → ℝ) (η : ℝ)
    (x₀ : M) :
    hadamardMirrorDescentSeq I Q f η x₀ =
      Nat.rec x₀ fun _ xk ↦ riemannianExp I M xk ((-η) • qGradient I Q f xk) := by
  funext k; unfold hadamardMirrorDescentSeq; rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
variable (I) in
/-- Initial iterate of `hadamardMirrorDescentSeq`. -/
@[simp]
theorem hadamardMirrorDescentSeq_zero (Q : HolonomyConvexObjective I M) (f : M → ℝ) (η : ℝ)
    (x₀ : M) : hadamardMirrorDescentSeq I Q f η x₀ 0 = x₀ := by
      rw [hadamardMirrorDescentSeq_def]; rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
variable (I) in
/-- Recurrence step of `hadamardMirrorDescentSeq`. -/
@[simp]
theorem hadamardMirrorDescentSeq_succ (Q : HolonomyConvexObjective I M) (f : M → ℝ) (η : ℝ)
    (x₀ : M) (k : ℕ) :
    hadamardMirrorDescentSeq I Q f η x₀ (k + 1) =
      riemannianExp I M (hadamardMirrorDescentSeq I Q f η x₀ k)
        ((-η) • qGradient I Q f (hadamardMirrorDescentSeq I Q f η x₀ k)) := by
  rw [hadamardMirrorDescentSeq_def]

variable (I) in
/-- **Mirror step-size descent condition** along a sequence `x : ℕ → M`:
`0 < η` and `D_f(x_{k+1}, x_k) / η + Q(x_{k+1}, df(x_{k+1})) ≤ Q(x_k, df(x_k))` in `WithTop ℝ`. -/
@[expose] def SatisfiesMirrorStepSize (Q : HolonomyConvexObjective I M) (f : M → ℝ) (η : ℝ)
    (x : ℕ → M) : Prop :=
  0 < η ∧ ∀ k : ℕ, ((riemannianBregmanDiv I f (x (k + 1)) (x k) / η : ℝ) : WithTop ℝ) +
    Q (x (k + 1)) (mvfderiv I f (x (k + 1))) ≤ Q (x k) (mvfderiv I f (x k))

variable (I) in
/-- Definitional unfolding of `SatisfiesMirrorStepSize`. -/
theorem satisfiesMirrorStepSize_def (Q : HolonomyConvexObjective I M) (f : M → ℝ) (η : ℝ)
    (x : ℕ → M) :
    SatisfiesMirrorStepSize I Q f η x ↔
      0 < η ∧ ∀ k : ℕ, ((riemannianBregmanDiv I f (x (k + 1)) (x k) / η : ℝ) : WithTop ℝ) +
        Q (x (k + 1)) (mvfderiv I f (x (k + 1))) ≤ Q (x k) (mvfderiv I f (x k)) := Iff.rfl

variable (I) in
/-- **Relative smoothness** of `(Q, f)` with constant `L`: for all `x, y : M`,
`D_{Q_y}(τ_{y → x}^* df(x) ‖ df(y)) ≤ L * D_f(y, x)` in `WithTop ℝ`. -/
def IsRelativelySmoothPair (Q : HolonomyConvexObjective I M) (f : M → ℝ) (L : ℝ) : Prop :=
  ∀ x y : M, extBregmanDiv (Q y) (hadamardDualParallelTransport I y x (mvfderiv I f x))
    (mvfderiv I f y) ≤ ((L * riemannianBregmanDiv I f y x : ℝ) : WithTop ℝ)

variable (I) in
/-- Definitional unfolding of `IsRelativelySmoothPair`. -/
theorem isRelativelySmoothPair_def (Q : HolonomyConvexObjective I M) (f : M → ℝ) (L : ℝ) :
    IsRelativelySmoothPair I Q f L ↔
      ∀ x y : M, extBregmanDiv (Q y) (hadamardDualParallelTransport I y x (mvfderiv I f x))
        (mvfderiv I f y) ≤ ((L * riemannianBregmanDiv I f y x : ℝ) : WithTop ℝ) := Iff.rfl

variable (I) in
/-- **Dual `L`-smoothness** of `f : M → ℝ`: `0 ≤ L`, `f` is differentiable, and
`‖τ_{y → x}^* df(x) - df(y)‖^2 ≤ 2 * L * D_f(y, x)` for all `x, y : M`. -/
def IsDualSmoothFun (f : M → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ MDifferentiable I 𝓘(ℝ) f ∧ ∀ x y : M,
    ‖hadamardDualParallelTransport I y x (mvfderiv I f x) - mvfderiv I f y‖ ^ 2 ≤
      2 * L * riemannianBregmanDiv I f y x

variable (I) in
/-- Definitional unfolding of `IsDualSmoothFun`. -/
theorem isDualSmoothFun_def (f : M → ℝ) (L : ℝ) :
    IsDualSmoothFun I f L ↔
      0 ≤ L ∧ MDifferentiable I 𝓘(ℝ) f ∧ ∀ x y : M,
        ‖hadamardDualParallelTransport I y x (mvfderiv I f x) - mvfderiv I f y‖ ^ 2 ≤
          2 * L * riemannianBregmanDiv I f y x := Iff.rfl

end CoreDescentDefs

variable (I) in
/-- Diagonal vanishing of `riemannianBregmanDiv`. -/
@[simp]
theorem riemannianBregmanDiv_self (f : M → ℝ) (x : M) : riemannianBregmanDiv I f x x = 0 := by
  rw [riemannianBregmanDiv_def, hadamardLog_self, map_zero]; ring

variable (I) in
/-- Nonnegativity of `riemannianBregmanDiv` for differentiable geodesically convex functions. -/
theorem riemannianBregmanDiv_nonneg {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f) (x y : M) :
    0 ≤ riemannianBregmanDiv I f x y := by
  rw [riemannianBregmanDiv_def]
  linarith [IsGeodesicallyConvex.first_order_le I hf_conv hf_diff x y]

variable (I) in
/-- **Monotonicity of `Q(x_k, df(x_k))` in `WithTop ℝ` (`lem:rel-largeF`)**:
under `SatisfiesMirrorStepSize`, `k ↦ Q (x k) (df(x k))` is antitone. -/
theorem antitone_holonomyObjective_of_stepSize (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} {x : ℕ → M} (hstep : SatisfiesMirrorStepSize I Q f η x) :
    Antitone (fun k : ℕ ↦ Q (x k) (mvfderiv I f (x k))) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hnonneg : (0 : WithTop ℝ) ≤ ((riemannianBregmanDiv I f (x (k + 1)) (x k) / η : ℝ) :
      WithTop ℝ) :=
    WithTop.coe_le_coe.mpr (div_nonneg (riemannianBregmanDiv_nonneg I hf_conv hf_diff _ _)
      hstep.1.le)
  exact (zero_add _).symm.trans_le ((add_le_add hnonneg le_rfl).trans (hstep.2 k))

variable (I) in
/-- **Finite-valued monotonicity of `extVal (Q(x_k, df(x_k)))` (`lem:rel-largeF`)**:
when `Q (x 0) (df(x 0)) ≠ ⊤`, every iterate stays finite and `k ↦ extVal (Q (x k) (df(x k)))`
is antitone. -/
theorem antitone_extVal_holonomyObjective_of_stepSize (Q : HolonomyConvexObjective I M)
    {f : M → ℝ} (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} {x : ℕ → M} (hstep : SatisfiesMirrorStepSize I Q f η x)
    (hx0 : Q (x 0) (mvfderiv I f (x 0)) ≠ ⊤) :
    (∀ k : ℕ, Q (x k) (mvfderiv I f (x k)) ≠ ⊤) ∧
      Antitone (fun k : ℕ ↦ extVal (Q (x k) (mvfderiv I f (x k)))) := by
  have hanti := antitone_holonomyObjective_of_stepSize I Q hf_conv hf_diff hstep
  have hfin : ∀ k : ℕ, Q (x k) (mvfderiv I f (x k)) ≠ ⊤ := fun k ↦
    ((hanti (Nat.zero_le k)).trans_lt (WithTop.lt_top_iff_ne_top.mpr hx0)).ne
  refine ⟨hfin, fun j k hjk ↦ ?_⟩
  have hle := hanti hjk
  lift Q (x j) (mvfderiv I f (x j)) to ℝ using hfin j with aj haj
  lift Q (x k) (mvfderiv I f (x k)) to ℝ using hfin k with ak hak
  simpa using WithTop.coe_le_coe.mp hle

private lemma busemannGap_step_ineq (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (_hf_diff : MDifferentiable I 𝓘(ℝ) f) {η : ℝ} (hη : 0 < η) {xk : M} (r : RayPoint I M) :
    let xnext := riemannianExp I M xk ((-η) • qGradient I Q f xk)
    let β := hadamardDualParallelTransport I xk xnext (-mvfderiv I (unnormBusemann I r) xnext)
    (busemannGap I f r xnext - busemannGap I f r xk) / η ≤
      riemannianBregmanDiv I f xnext xk / η +
        fderiv ℝ (fun γ ↦ extVal (Q xk γ)) (mvfderiv I f xk) (β - mvfderiv I f xk) := by
  intro xnext β
  have hlog_fwd : hadamardLog I xk xnext = (-η) • qGradient I Q f xk :=
    hadamardLog_riemannianExp I xk _
  have hlog_bwd : hadamardLog I xnext xk =
      η • hadamardGeodesicParallelTransport I xk xnext (qGradient I Q f xk) := by
    have hpt := hadamardGeodesicParallelTransport_hadamardLog I xk xnext
    rw [hlog_fwd, map_smul, neg_smul, neg_eq_iff_eq_neg, neg_neg] at hpt; exact hpt.symm
  have hb_first := IsGeodesicallyConvex.first_order_le I
    ((isGeodesicallyConvex_def I _).mpr fun p v ↦ convexOn_unnormBusemann_geodesic I r p v)
    (fun w ↦ (hasMFDerivAt_unnormBusemann_along_ray I r w).mdifferentiableAt) xk xnext
  have hb_bound : unnormBusemann I r xnext - unnormBusemann I r xk ≤
      η * β (qGradient I Q f xk) := by
    have h1 : -mvfderiv I (unnormBusemann I r) xnext (hadamardLog I xnext xk) =
        η * β (qGradient I Q f xk) := by
      rw [hlog_bwd, map_smul, smul_eq_mul]; dsimp only [β]
      rw [hadamardDualParallelTransport_apply, neg_apply]; ring
    linarith
  have hf_eq : f xnext - f xk =
      -(η * mvfderiv I f xk (qGradient I Q f xk)) + riemannianBregmanDiv I f xnext xk := by
    rw [riemannianBregmanDiv_def, hlog_fwd, map_smul, neg_smul, smul_eq_mul]; ring
  rw [div_le_iff₀ hη, ← apply_qGradient I Q f xk, sub_apply]
  have hgap : busemannGap I f r xnext - busemannGap I f r xk ≤
      η * (β (qGradient I Q f xk) - mvfderiv I f xk (qGradient I Q f xk)) +
        riemannianBregmanDiv I f xnext xk := by simp only [busemannGap_apply]; linarith
  calc busemannGap I f r xnext - busemannGap I f r xk
      ≤ _ := hgap
    _ = (riemannianBregmanDiv I f xnext xk / η +
          (β (qGradient I Q f xk) - mvfderiv I f xk (qGradient I Q f xk))) * η := by
        field_simp [hη.ne']; ring

variable (I) in
/-- **Discrete Busemann gap step estimate (`lem:rel-smallf`)**: along `hadamardMirrorDescentSeq`
satisfying `SatisfiesMirrorStepSize`, if `df(x_k) ∈ interior (effDom (Q(x_k)))`, then
`((busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η : WithTop ℝ) +
  Q (x (k + 1)) (df(x (k + 1))) ≤ qObjectiveRay I Q ⟦r⟧`. -/
theorem busemannGap_step_le_of_stepSize (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_diff : MDifferentiable I 𝓘(ℝ) f) {η : ℝ} {x₀ : M}
    (hstep : SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀)) {k : ℕ}
    (hdom : mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k) ∈
      interior (effDom (Q (hadamardMirrorDescentSeq I Q f η x₀ k)))) (r : RayPoint I M) :
    (((busemannGap I f r (hadamardMirrorDescentSeq I Q f η x₀ (k + 1)) -
        busemannGap I f r (hadamardMirrorDescentSeq I Q f η x₀ k)) / η : ℝ) : WithTop ℝ) +
        Q (hadamardMirrorDescentSeq I Q f η x₀ (k + 1))
          (mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ (k + 1))) ≤
      qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) := by
  let x := hadamardMirrorDescentSeq I Q f η x₀
  change (((busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η : ℝ) : WithTop ℝ) +
      Q (x (k + 1)) (mvfderiv I f (x (k + 1))) ≤
    qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M)
  have hxk_fin : Q (x k) (mvfderiv I f (x k)) ≠ ⊤ := (mem_effDom_iff _ _).mp (interior_subset hdom)
  have hstep_k := hstep.2 k
  have hxnext_fin : Q (x (k + 1)) (mvfderiv I f (x (k + 1))) ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.add_top] at hstep_k; exact hxk_fin (top_le_iff.mp hstep_k)
  lift Q (x k) (mvfderiv I f (x k)) to ℝ using hxk_fin with qk hqk
  lift Q (x (k + 1)) (mvfderiv I f (x (k + 1))) to ℝ using hxnext_fin with qn hqn
  have hstep_real : riemannianBregmanDiv I f (x (k + 1)) (x k) / η + qn ≤ qk := by
    rwa [← hqk, ← hqn, ← WithTop.coe_add, WithTop.coe_le_coe] at hstep_k
  let β := hadamardDualParallelTransport I (x k) (x (k + 1))
    (-mvfderiv I (unnormBusemann I r) (x (k + 1)))
  have hgap := busemannGap_step_ineq Q hf_diff hstep.1 r (xk := x k)
  change (busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η ≤
      riemannianBregmanDiv I f (x (k + 1)) (x k) / η +
        fderiv ℝ (fun γ ↦ extVal (Q (x k) γ)) (mvfderiv I f (x k)) (β - mvfderiv I f (x k))
    at hgap
  have hsub := subgradient_le_of_epigraph_convex (Q.q1_convex (x k)) hdom
    (Q.q3_diff (x k) _ hdom) β
  rw [← hqk, extVal_coe] at hsub
  rw [show Q (x k) β = qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) by
    dsimp only [β]
    rw [← Q.map_hadamardDualParallelTransport (x k) (x (k + 1)),
      qObjectiveRay_eq_neg_mvfderiv_unnormBusemann]] at hsub
  calc (((busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η : ℝ) : WithTop ℝ) +
        (qn : WithTop ℝ)
      = (((busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η + qn : ℝ) :
          WithTop ℝ) := by norm_cast
    _ ≤ ((qk + fderiv ℝ (fun γ ↦ extVal (Q (x k) γ)) (mvfderiv I f (x k))
          (β - mvfderiv I f (x k)) : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr (by linarith)
    _ ≤ qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) := hsub

variable (I) in
/-- Finite-valued specialization of `busemannGap_step_le_of_stepSize` when
`qObjectiveRay I Q ⟦r⟧ ≠ ⊤`. -/
theorem busemannGap_step_le_sub_of_stepSize (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_diff : MDifferentiable I 𝓘(ℝ) f) {η : ℝ} {x₀ : M}
    (hstep : SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀)) {k : ℕ}
    (hdom : mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k) ∈
      interior (effDom (Q (hadamardMirrorDescentSeq I Q f η x₀ k))))
    (r : RayPoint I M) (hr_fin : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) ≠ ⊤) :
    (busemannGap I f r (hadamardMirrorDescentSeq I Q f η x₀ (k + 1)) -
        busemannGap I f r (hadamardMirrorDescentSeq I Q f η x₀ k)) / η +
      extVal (Q (hadamardMirrorDescentSeq I Q f η x₀ (k + 1))
        (mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ (k + 1)))) ≤
      extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M)) := by
  let x := hadamardMirrorDescentSeq I Q f η x₀
  have hle := busemannGap_step_le_of_stepSize I Q hf_diff hstep hdom r
  have hxk_fin : Q (x k) (mvfderiv I f (x k)) ≠ ⊤ := (mem_effDom_iff _ _).mp (interior_subset hdom)
  have hxnext_fin : Q (x (k + 1)) (mvfderiv I f (x (k + 1))) ≠ ⊤ := fun htop ↦ by
    have hstep_k := hstep.2 k; rw [htop, WithTop.add_top] at hstep_k
    exact hxk_fin (top_le_iff.mp hstep_k)
  lift Q (x (k + 1)) (mvfderiv I f (x (k + 1))) to ℝ using hxnext_fin with qn hqn
  lift qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) to ℝ using hr_fin with qr hqr
  have hle' : ((busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η : WithTop ℝ) +
      (qn : WithTop ℝ) ≤ (qr : WithTop ℝ) := by simpa only [x, hqn, hqr] using hle
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at hle'
  have hqn_val : extVal (Q (x (k + 1)) (mvfderiv I f (x (k + 1)))) = qn := by rw [← hqn, extVal_coe]
  dsimp only [x] at hqn_val; rw [hqn_val, extVal_coe]; simpa [x] using hle'

variable (I) in
/-- **`O(1 / (η * N))` suboptimality bound for Hadamard mirror descent (`thm:main-discrete`)**:
assuming `0 < N`, `SatisfiesMirrorStepSize`, iterate-only interior domain `∀ k < N`, finite ray
objective `qObjectiveRay I Q ⟦r⟧ ≠ ⊤`, and `BddBelow (Set.range (busemannGap I f r))`,
`extVal (Q (x N) (df(x N))) - extVal (qObjectiveRay I Q ⟦r⟧) ≤
  (busemannGap I f r x₀ - ⨅ y, busemannGap I f r y) / (η * N)`. -/
theorem mirrorDescent_sub_le (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} {x₀ : M}
    (hstep : SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀))
    {N : ℕ} (hN : 0 < N)
    (hdom : ∀ k < N, mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k) ∈
      interior (effDom (Q (hadamardMirrorDescentSeq I Q f η x₀ k))))
    (r : RayPoint I M) (hr_fin : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) ≠ ⊤)
    (hbdd : BddBelow (Set.range (busemannGap I f r))) :
    let x := hadamardMirrorDescentSeq I Q f η x₀
    extVal (Q (x N) (mvfderiv I f (x N))) -
        extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M)) ≤
      (busemannGap I f r x₀ - ⨅ y : M, busemannGap I f r y) / (η * N) := by
  intro x
  obtain ⟨_, hanti⟩ := antitone_extVal_holonomyObjective_of_stepSize I Q hf_conv hf_diff hstep
    ((mem_effDom_iff _ _).mp (interior_subset (hdom 0 hN)))
  have hsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range N) ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hstep_b := busemannGap_step_le_sub_of_stepSize I Q hf_diff hstep (hdom k hkN) r hr_fin
    have hmono := hanti hkN
    calc extVal (Q (x N) (mvfderiv I f (x N))) -
          extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M))
        ≤ -((busemannGap I f r (x (k + 1)) - busemannGap I f r (x k)) / η) := by linarith
      _ = (busemannGap I f r (x k) - busemannGap I f r (x (k + 1))) / η := by ring
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
    Finset.sum_range_sub' (fun k ↦ busemannGap I f r (x k)) N] at hsum
  have hinf := ciInf_le hbdd (x N)
  rw [le_div_iff₀ (mul_pos hstep.1 (Nat.cast_pos.mpr hN))]
  calc (extVal (Q (x N) (mvfderiv I f (x N))) -
          extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M))) * (η * N)
      = η * ((N : ℝ) * (extVal (Q (x N) (mvfderiv I f (x N))) -
          extVal (qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M)))) := by ring
    _ ≤ η * ((busemannGap I f r (x 0) - busemannGap I f r (x N)) / η) :=
        mul_le_mul_of_nonneg_left hsum hstep.1.le
    _ ≤ busemannGap I f r x₀ - ⨅ y : M, busemannGap I f r y := by
        have hx0 : x 0 = x₀ := hadamardMirrorDescentSeq_zero I Q f η x₀
        rw [hx0, mul_div_cancel₀ _ hstep.1.ne']; linarith

variable (I) in
/-- **Global `EReal` convergence of Hadamard mirror descent over the interior domain**:
if `hadamardMirrorDescentSeq` satisfies `SatisfiesMirrorStepSize` and keeps all iterates
`df(x_k) ∈ interior (effDom (Q(x_k)))`, then `(extVal (Q (x_k) (df(x_k))) : EReal)` converges
to the infimum over `{y : M // mvfderiv I f y ∈ interior (effDom (Q y))}`. -/
theorem tendsto_mirrorDescent_interior (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} {x₀ : M}
    (hstep : SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀))
    (hdom : ∀ k : ℕ, mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k) ∈
      interior (effDom (Q (hadamardMirrorDescentSeq I Q f η x₀ k)))) :
    Tendsto (fun k : ℕ ↦
        (extVal (Q (hadamardMirrorDescentSeq I Q f η x₀ k)
          (mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k))) : EReal)) atTop
      (𝓝 (⨅ y : {y : M // mvfderiv I f y ∈ interior (effDom (Q y))},
        (extVal (Q y.1 (mvfderiv I f y.1)) : EReal))) := by
  let x := hadamardMirrorDescentSeq I Q f η x₀
  have : Nonempty {y : M // mvfderiv I f y ∈ interior (effDom (Q y))} := ⟨⟨x 0, hdom 0⟩⟩
  refine tendsto_ereal_iInf_of_eventually_le (Eventually.of_forall fun k ↦ iInf_le (fun y :
      {y : M // mvfderiv I f y ∈ interior (effDom (Q y))} ↦
    (extVal (Q y.1 (mvfderiv I f y.1)) : EReal)) ⟨x k, hdom k⟩) fun y δ hδ ↦ ?_
  let r : RayPoint I M := ⟨y.1, mgradient I f y.1⟩
  have hr_eq : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) = Q y.1 (mvfderiv I f y.1) := by
    rw [qObjectiveRay_mk]; dsimp only [r]; congr 1
    rw [mgradient_def, LinearIsometryEquiv.symm_apply_apply]
  have hr_fin : qObjectiveRay I Q (⟦r⟧ : GeodesicRayBoundary I M) ≠ ⊤ := by
    rw [hr_eq]; exact (mem_effDom_iff _ _).mp (interior_subset y.2)
  let C : ℝ := busemannGap I f r x₀ - ⨅ z : M, busemannGap I f r z
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / (η * δ))
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with N hN
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_left 1 N₀) hN)
  have hsub := mirrorDescent_sub_le I Q hf_conv hf_diff hstep hN_pos (fun k _ ↦ hdom k) r hr_fin
    ⟨busemannGap I f r y.1, fun _ ⟨z, hz⟩ ↦ hz ▸ busemannGap_ge_self_of_ray I hf_conv hf_diff y.1 z⟩
  rw [hr_eq] at hsub
  have hN_gt : C / (η * δ) < N :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_right 1 N₀) hN))
  have hCN : C / (η * N) ≤ δ := (div_le_iff₀ (mul_pos hstep.1 (Nat.cast_pos.mpr hN_pos))).mpr
    (by linarith [(div_lt_iff₀ (mul_pos hstep.1 hδ)).mp hN_gt])
  linarith

variable (I) in
/-- **Global `EReal` convergence of Hadamard mirror descent (`thm:main-discrete`)**:
when `df y ∈ interior (effDom (Q y))` for all `y : M` and `SatisfiesMirrorStepSize` holds,
`(extVal (Q (x_k) (df(x_k))) : EReal) → ⨅ y : M, (extVal (Q y (df y)) : EReal)`. -/
theorem tendsto_mirrorDescent (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} {x₀ : M}
    (hstep : SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀))
    (hdom : ∀ y : M, mvfderiv I f y ∈ interior (effDom (Q y))) :
    Tendsto (fun k : ℕ ↦
        (extVal (Q (hadamardMirrorDescentSeq I Q f η x₀ k)
          (mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k))) : EReal)) atTop
      (𝓝 (⨅ y : M, (extVal (Q y (mvfderiv I f y)) : EReal))) := by
  have htend := tendsto_mirrorDescent_interior I Q hf_conv hf_diff hstep fun k ↦ hdom _
  rwa [← Equiv.iInf_comp (g := fun y : M ↦ (extVal (Q y (mvfderiv I f y)) : EReal))
    (Equiv.subtypeUnivEquiv hdom)]

variable (I) in
/-- **Global `ℝ` convergence of Hadamard mirror descent**: when `Q (·, df(·))` is bounded below
on `M` and `df y ∈ interior (effDom (Q y))` everywhere, `extVal (Q (x_k) (df(x_k)))` converges
in `ℝ` to `⨅ y : M, extVal (Q y (df y))`. -/
theorem tendsto_mirrorDescent_real (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} {x₀ : M}
    (hstep : SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀))
    (hdom : ∀ y : M, mvfderiv I f y ∈ interior (effDom (Q y)))
    (hbdd : BddBelow (Set.range (fun y : M ↦ extVal (Q y (mvfderiv I f y))))) :
    Tendsto (fun k : ℕ ↦
        extVal (Q (hadamardMirrorDescentSeq I Q f η x₀ k)
          (mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k)))) atTop
      (𝓝 (⨅ y : M, extVal (Q y (mvfderiv I f y)))) := by
  have : Nonempty M := ⟨x₀⟩; rw [← EReal.tendsto_coe, coe_csInf_range_eq_iInf_ereal hbdd]
  exact tendsto_mirrorDescent I Q hf_conv hf_diff hstep hdom

variable (I) in
/-- **Equivalence between step-size descent and dual Bregman inequality (`lem:relsmooth` (a))**:
along `x := hadamardMirrorDescentSeq I Q f η x₀` with `η > 0` and
`df(x_k) ∈ interior (effDom (Q(x_k)))`, `SatisfiesMirrorStepSize` holds if and only if
`extBregmanDiv (Q (x k)) (hadamardDualParallelTransport I (x k) (x (k + 1)) (df(x (k + 1))))
  (df(x k)) ≤ D_f(x k, x (k + 1)) / η`. -/
theorem satisfiesMirrorStepSize_iff_extBregmanDiv (Q : HolonomyConvexObjective I M) (f : M → ℝ)
    {η : ℝ} (hη : 0 < η) (x₀ : M)
    (hdom : ∀ k : ℕ, mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k) ∈
      interior (effDom (Q (hadamardMirrorDescentSeq I Q f η x₀ k)))) :
    let x := hadamardMirrorDescentSeq I Q f η x₀
    SatisfiesMirrorStepSize I Q f η x ↔ ∀ k : ℕ, extBregmanDiv (Q (x k))
        (hadamardDualParallelTransport I (x k) (x (k + 1)) (mvfderiv I f (x (k + 1))))
        (mvfderiv I f (x k)) ≤ ((riemannianBregmanDiv I f (x k) (x (k + 1)) / η : ℝ) :
          WithTop ℝ) := by
  intro x
  have hstep_iff : ∀ k : ℕ,
      (((riemannianBregmanDiv I f (x (k + 1)) (x k) / η : ℝ) : WithTop ℝ) +
          Q (x (k + 1)) (mvfderiv I f (x (k + 1))) ≤ Q (x k) (mvfderiv I f (x k))) ↔
      (extBregmanDiv (Q (x k)) (hadamardDualParallelTransport I (x k) (x (k + 1))
          (mvfderiv I f (x (k + 1)))) (mvfderiv I f (x k)) ≤
        ((riemannianBregmanDiv I f (x k) (x (k + 1)) / η : ℝ) : WithTop ℝ)) := fun k ↦ by
    let α := mvfderiv I f (x k)
    let β := hadamardDualParallelTransport I (x k) (x (k + 1)) (mvfderiv I f (x (k + 1)))
    have hα_fin : Q (x k) α ≠ ⊤ := (mem_effDom_iff _ _).mp (interior_subset (hdom k))
    have hQβ : Q (x k) β = Q (x (k + 1)) (mvfderiv I f (x (k + 1))) :=
      (Q.map_hadamardDualParallelTransport (x k) (x (k + 1)) (mvfderiv I f (x (k + 1)))).symm
    cases hqn : Q (x (k + 1)) (mvfderiv I f (x (k + 1))) using WithTop.recTopCoe with
    | top =>
      have hβ_not : β ∉ effDom (Q (x k)) := by simp [mem_effDom_iff, hQβ, hqn]
      dsimp only [α, β] at hα_fin hβ_not; simp [extBregmanDiv_def, hα_fin, hβ_not]
    | coe qn =>
      have hβ_mem : β ∈ effDom (Q (x k)) := by simp [mem_effDom_iff, hQβ, hqn]
      lift Q (x k) α to ℝ using hα_fin with qk hqk
      rw [extBregmanDiv_of_mem hβ_mem (hdom k), realBregmanDiv_def, hQβ, hqn, extVal_coe,
        ← hqk, extVal_coe, WithTop.coe_le_coe, ← WithTop.coe_add, WithTop.coe_le_coe]
      have hlog_fwd : hadamardLog I (x k) (x (k + 1)) = (-η) • qGradient I Q f (x k) :=
        hadamardLog_riemannianExp I (x k) _
      have hlog_bwd : hadamardLog I (x (k + 1)) (x k) =
          η • hadamardGeodesicParallelTransport I (x k) (x (k + 1)) (qGradient I Q f (x k)) := by
        have hpt := hadamardGeodesicParallelTransport_hadamardLog I (x k) (x (k + 1))
        rw [hlog_fwd, map_smul, neg_smul, neg_eq_iff_eq_neg, neg_neg] at hpt; exact hpt.symm
      have hfd_eq : fderiv ℝ (fun γ ↦ extVal (Q (x k) γ)) α (β - α) =
          (mvfderiv I f (x (k + 1)) (hadamardLog I (x (k + 1)) (x k)) +
            α (hadamardLog I (x k) (x (k + 1)))) / η := by
        rw [← apply_qGradient I Q f (x k), sub_apply]
        have hβ_app : β (qGradient I Q f (x k)) =
            mvfderiv I f (x (k + 1)) (hadamardLog I (x (k + 1)) (x k)) / η := by
          dsimp only [β]; rw [hadamardDualParallelTransport_apply]
          have h1 : mvfderiv I f (x (k + 1)) (hadamardLog I (x (k + 1)) (x k)) = η * mvfderiv I f
              (x (k + 1)) (hadamardGeodesicParallelTransport I (x k) (x (k + 1))
              (qGradient I Q f (x k))) := by rw [hlog_bwd, map_smul, smul_eq_mul]
          rw [h1]; field_simp [hη.ne']
        have hα_app : α (qGradient I Q f (x k)) = -α (hadamardLog I (x k) (x (k + 1))) / η := by
          have h1 : α (hadamardLog I (x k) (x (k + 1))) = -η * α (qGradient I Q f (x k)) := by
            rw [hlog_fwd, map_smul, smul_eq_mul]
          rw [h1]; field_simp [hη.ne']
        rw [hβ_app, hα_app]; ring
      have hsum_div : riemannianBregmanDiv I f (x (k + 1)) (x k) +
          riemannianBregmanDiv I f (x k) (x (k + 1)) =
          -α (hadamardLog I (x k) (x (k + 1))) -
            mvfderiv I f (x (k + 1)) (hadamardLog I (x (k + 1)) (x k)) := by
        simp only [riemannianBregmanDiv_def, α]; ring
      rw [hfd_eq]
      have hsplit : riemannianBregmanDiv I f (x (k + 1)) (x k) / η +
          riemannianBregmanDiv I f (x k) (x (k + 1)) / η =
          -((mvfderiv I f (x (k + 1)) (hadamardLog I (x (k + 1)) (x k)) +
            α (hadamardLog I (x k) (x (k + 1)))) / η) := by rw [← add_div, hsum_div]; ring
      constructor <;> intro h <;> linarith
  exact ⟨fun ⟨_, hk⟩ k ↦ (hstep_iff k).mp (hk k), fun hk ↦ ⟨hη, fun k ↦ (hstep_iff k).mpr (hk k)⟩⟩

/-- **Relative smoothness yields valid mirror step sizes (`lem:relsmooth` (b))**: if `(Q, f)` is
`L`-relatively smooth, `f` is geodesically convex and differentiable, `0 < η`, `L * η ≤ 1`, and
`df(x_k) ∈ interior (effDom (Q(x_k)))` along the iterates, then `SatisfiesMirrorStepSize` holds. -/
theorem IsRelativelySmoothPair.satisfiesMirrorStepSize {Q : HolonomyConvexObjective I M}
    {f : M → ℝ} {L : ℝ} (hrel : IsRelativelySmoothPair I Q f L)
    (hf_conv : IsGeodesicallyConvex I f) (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    {η : ℝ} (hη : 0 < η) (hLη : L * η ≤ 1) (x₀ : M)
    (hdom : ∀ k : ℕ, mvfderiv I f (hadamardMirrorDescentSeq I Q f η x₀ k) ∈
      interior (effDom (Q (hadamardMirrorDescentSeq I Q f η x₀ k)))) :
    SatisfiesMirrorStepSize I Q f η (hadamardMirrorDescentSeq I Q f η x₀) := by
  refine (satisfiesMirrorStepSize_iff_extBregmanDiv I Q f hη x₀ hdom).mpr fun k ↦ ?_
  let x := hadamardMirrorDescentSeq I Q f η x₀
  refine (hrel (x (k + 1)) (x k)).trans (WithTop.coe_le_coe.mpr ?_)
  calc L * riemannianBregmanDiv I f (x k) (x (k + 1))
      ≤ (1 / η) * riemannianBregmanDiv I f (x k) (x (k + 1)) := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hη).mpr hLη) (riemannianBregmanDiv_nonneg I hf_conv hf_diff _ _)
    _ = riemannianBregmanDiv I f (x k) (x (k + 1)) / η := by ring

/-- **Dual `L`-smoothness implies `L`-Lipschitz gradient transport**:
`‖τ_{x → y}^* df(y) - df(x)‖ ≤ L * dist x y`. -/
theorem IsDualSmoothFun.norm_dualParallel_sub_le {f : M → ℝ} {L : ℝ}
    (hf : IsDualSmoothFun I f L) (x y : M) :
    ‖hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x‖ ≤ L * dist x y := by
  let N := ‖hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x‖
  have hN_symm : ‖hadamardDualParallelTransport I y x (mvfderiv I f x) - mvfderiv I f y‖ = N := by
    have hmap := (hadamardDualParallelTransport I x y).norm_map
      (hadamardDualParallelTransport I y x (mvfderiv I f x) - mvfderiv I f y)
    rw [map_sub, ← hadamardDualParallelTransport_symm I y x,
      LinearIsometryEquiv.symm_apply_apply, norm_sub_rev,
      hadamardDualParallelTransport_symm I y x] at hmap; exact hmap.symm
  have h1 : N ^ 2 ≤ 2 * L * riemannianBregmanDiv I f x y := hf.2.2 y x
  have h2 : N ^ 2 ≤ 2 * L * riemannianBregmanDiv I f y x := by
    simpa only [hN_symm] using hf.2.2 x y
  have hsum : riemannianBregmanDiv I f x y + riemannianBregmanDiv I f y x =
      (hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x)
        (hadamardLog I x y) := by
    rw [riemannianBregmanDiv_def, riemannianBregmanDiv_def, sub_apply,
      hadamardDualParallelTransport_apply, hadamardGeodesicParallelTransport_hadamardLog,
      map_neg]; ring
  have h2N : 2 * N ^ 2 ≤ 2 * L * (N * dist x y) := by
    calc 2 * N ^ 2 ≤ 2 * L * (riemannianBregmanDiv I f x y + riemannianBregmanDiv I f y x) := by
          linarith
      _ = 2 * L * ((hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x)
            (hadamardLog I x y)) := by rw [hsum]
      _ ≤ 2 * L * (N * dist x y) := mul_le_mul_of_nonneg_left (by
          calc (hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x)
                (hadamardLog I x y)
              ≤ ‖(hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x)
                  (hadamardLog I x y)‖ := Real.le_norm_self _
            _ ≤ N * ‖hadamardLog I x y‖ := ContinuousLinearMap.le_opNorm _ _
            _ = N * dist x y := by rw [norm_hadamardLog]) (by linarith [hf.1])
  rcases eq_or_lt_of_le (norm_nonneg
      (hadamardDualParallelTransport I x y (mvfderiv I f y) - mvfderiv I f x)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hf.1 dist_nonneg
  · have hN_pos : 0 < N := hpos; nlinarith

variable (I) in
/-- **Dual smoothness of `f` + Euclidean smoothness of `Q` implies relative smoothness
(`prop:dual-to-relative`)**: if `IsDualSmoothFun I f Lf`, `Q.IsSmooth LQ`, and `0 ≤ LQ`, then
`IsRelativelySmoothPair I Q f (Lf * LQ)`. -/
theorem isRelativelySmoothPair_of_isDualSmoothFun (Q : HolonomyConvexObjective I M) {f : M → ℝ}
    {Lf LQ : ℝ} (hf : IsDualSmoothFun I f Lf) (hQ : Q.IsSmooth LQ) (hLQ : 0 ≤ LQ) :
    IsRelativelySmoothPair I Q f (Lf * LQ) := by
  intro x y
  refine (extBregmanDiv_le_of_isExtSmooth ((HolonomyConvexObjective.isSmooth_def Q LQ).mp hQ y)
    (hadamardDualParallelTransport I y x (mvfderiv I f x)) (mvfderiv I f y)).trans ?_
  rw [WithTop.coe_le_coe]
  calc (LQ / 2) * ‖hadamardDualParallelTransport I y x (mvfderiv I f x) - mvfderiv I f y‖ ^ 2
      ≤ (LQ / 2) * (2 * Lf * riemannianBregmanDiv I f y x) :=
        mul_le_mul_of_nonneg_left (hf.2.2 x y) (div_nonneg hLQ zero_le_two)
    _ = (Lf * LQ) * riemannianBregmanDiv I f y x := by ring

end HadamardMirrorDescent

/-! ### 3. Concrete example: squared dual-norm objective (`Q(α) = 1/2 ‖α‖^2`) -/
section HalfNormSq
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
private lemma norm_sq_convex_comb_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : V) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm v u, show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma hasFDerivAt_halfNormSq (x : M) (α : StrongDual ℝ (TangentSpace I x)) :
    HasFDerivAt (fun γ : StrongDual ℝ (TangentSpace I x) ↦ (1 / 2 : ℝ) * ‖γ‖ ^ 2)
      (ContinuousLinearMap.apply ℝ ℝ (Riemannian.Tensor.rieszDual (I := I) x α)) α := by
  let R := Riemannian.Tensor.rieszDual (I := I) x
  have hnorm_sq : ∀ γ : StrongDual ℝ (TangentSpace I x), ‖γ‖ ^ 2 = ⟪R γ, R γ⟫_ℝ := fun γ ↦ by
    rw [← R.norm_map γ, real_inner_self_eq_norm_sq]
  have hR_inner : ∀ γ δ : StrongDual ℝ (TangentSpace I x), ⟪R γ, R δ⟫_ℝ = δ (R γ) := fun γ δ ↦
    (real_inner_comm _ _).trans (Riemannian.Tensor.inner_rieszDual δ _)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : StrongDual ℝ (TangentSpace I x))
    (show (0 : ℝ) < 2 * ε by linarith)] with h hh
  have hh_norm : ‖h‖ < 2 * ε := by simpa [Metric.mem_ball] using hh
  have hexp : (1 / 2 : ℝ) * ‖α + h‖ ^ 2 - (1 / 2 : ℝ) * ‖α‖ ^ 2 - h (R α) =
      (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    have hcross : ⟪R h, R α⟫_ℝ = h (R α) :=
      (real_inner_comm (R α) (R h)).trans (hR_inner α h)
    rw [hnorm_sq (α + h), hnorm_sq α, hnorm_sq h, map_add, inner_add_left, inner_add_right,
      inner_add_right, hR_inner α h, hcross]; ring
  rw [ContinuousLinearMap.apply_apply, hexp, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg _), sq]
  calc (1 / 2 : ℝ) * (‖h‖ * ‖h‖) ≤ (1 / 2 : ℝ) * ((2 * ε) * ‖h‖) := by gcongr
    _ = ε * ‖h‖ := by ring

variable (I M) in
/-- **Quadratic dual-norm objective** `Q(x, α) := 1/2 ‖α‖^2`, recovering Riemannian gradient flow
and Riemannian gradient descent. -/
def halfNormSqObjective : HolonomyConvexObjective I M where
  toFun _ α := (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) : WithTop ℝ)
  q1_lsc x := (lowerSemicontinuous_withTop_iff _).mpr fun c ↦ by
    have heq : {α : StrongDual ℝ (TangentSpace I x) |
        (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) : WithTop ℝ) ≤ c} =
        {α : StrongDual ℝ (TangentSpace I x) | (1 / 2 : ℝ) * ‖α‖ ^ 2 ≤ c} := by
      ext α; exact WithTop.coe_le_coe
    rw [heq]
    exact isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  q1_convex x p hp q hq a b ha hb hab := by
    let R := Riemannian.Tensor.rieszDual (I := I) x
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    rw [← R.norm_map, map_add, map_smul, map_smul]; rw [← R.norm_map p.1] at hp
    rw [← R.norm_map q.1] at hq
    linarith [norm_sq_convex_comb_le ha hb hab (R p.1) (R q.1),
      mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
  q2_holonomy c α := by rw [(piecewiseDualParallelTransport I c).norm_map]
  q3_dom_nonempty x := by
    rw [show effDom (fun α : StrongDual ℝ (TangentSpace I x) ↦ (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) :
        WithTop ℝ)) = Set.univ from Set.eq_univ_of_forall fun _ ↦ by
      rw [mem_effDom_iff]; exact WithTop.coe_ne_top, interior_univ]
    exact ⟨0, trivial⟩
  q3_diff x α _ := by
    rw [show (fun β : StrongDual ℝ (TangentSpace I x) ↦
        extVal (((1 / 2 : ℝ) * ‖β‖ ^ 2 : ℝ) : WithTop ℝ)) = fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2 from
      funext fun β ↦ extVal_coe _]
    exact (hasFDerivAt_halfNormSq x α).differentiableAt

variable (I M) in
/-- Unfolding identity for `halfNormSqObjective`. -/
theorem halfNormSqObjective_def :
    (halfNormSqObjective I M : (x : M) → StrongDual ℝ (TangentSpace I x) → WithTop ℝ) =
      fun _ α ↦ (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) : WithTop ℝ) := by funext x α; rw [halfNormSqObjective]

variable (I M) in
/-- Evaluating `halfNormSqObjective` at a basepoint `x` and covector `α`. -/
@[simp] theorem halfNormSqObjective_apply (x : M) (α : StrongDual ℝ (TangentSpace I x)) :
    halfNormSqObjective I M x α = (((1 / 2 : ℝ) * ‖α‖ ^ 2 : ℝ) : WithTop ℝ) := by
  rw [halfNormSqObjective]

variable (I M) in
/-- `halfNormSqObjective` is globally `1`-smooth. -/
theorem isSmooth_halfNormSqObjective : (halfNormSqObjective I M).IsSmooth 1 := by
  rw [HolonomyConvexObjective.isSmooth_def]; intro x; rw [isExtSmooth_def]
  refine ⟨fun α ↦ by rw [halfNormSqObjective_apply]; exact WithTop.coe_ne_top, ?_⟩
  rw [show (fun α : StrongDual ℝ (TangentSpace I x) ↦ extVal (halfNormSqObjective I M x α)) =
      fun α ↦ (1 / 2 : ℝ) * ‖α‖ ^ 2 from
    funext fun α ↦ by rw [halfNormSqObjective_apply, extVal_coe], isRealSmooth_def]
  refine ⟨fun α ↦ (hasFDerivAt_halfNormSq x α).differentiableAt, fun α β ↦ ?_⟩
  rw [(hasFDerivAt_halfNormSq x α).fderiv, (hasFDerivAt_halfNormSq x β).fderiv, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun γ ↦ ?_
  rw [sub_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
  calc ‖γ (Riemannian.Tensor.rieszDual (I := I) x α) -
          γ (Riemannian.Tensor.rieszDual (I := I) x β)‖
      = ‖γ (Riemannian.Tensor.rieszDual (I := I) x (α - β))‖ := by simp only [map_sub]
    _ ≤ ‖γ‖ * ‖Riemannian.Tensor.rieszDual (I := I) x (α - β)‖ := γ.le_opNorm _
    _ = ‖α - β‖ * ‖γ‖ := by rw [(Riemannian.Tensor.rieszDual (I := I) x).norm_map, mul_comm]

variable (I) in
/-- The `Q`-gradient of `f` for `halfNormSqObjective` equals the Riemannian gradient
`mgradient I f`. -/
theorem qGradient_halfNormSqObjective (f : M → ℝ) (x : M) :
    qGradient I (halfNormSqObjective I M) f x = mgradient I f x := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]; intro β
  rw [apply_qGradient, show (fun γ : StrongDual ℝ (TangentSpace I x) ↦
      extVal (halfNormSqObjective I M x γ)) = fun γ ↦ (1 / 2 : ℝ) * ‖γ‖ ^ 2 from
    funext fun γ ↦ by rw [halfNormSqObjective_apply, extVal_coe],
    (hasFDerivAt_halfNormSq x (mvfderiv I f x)).fderiv, ContinuousLinearMap.apply_apply,
    mgradient_def]
end HalfNormSq
/-! ### 4. Concrete Euclidean witnesses and sharpness -/
section Witnesses
open CovariantDerivative in
private lemma hadamardGeodesicParallelTransport_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x y : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    hadamardGeodesicParallelTransport 𝓘(ℝ, F) x y v =
      (NormedSpace.fromTangentSpace y).symm (NormedSpace.fromTangentSpace x v) := by
  let w : F := NormedSpace.fromTangentSpace x v; let v₀ := hadamardLog 𝓘(ℝ, F) x y
  let γ : ℝ → F := fun t ↦ riemannianExp 𝓘(ℝ, F) F x (t • v₀)
  have hγ : IsGeodesicCurveOn 𝓘(ℝ, F) γ (Icc 0 1) :=
    ((funext fun t ↦ (riemannianExp_smul x v₀ t).symm : maximalGeodesic 𝓘(ℝ, F) F x v₀ = γ) ▸
      (isGeodesicCurveOnFrom_maximalGeodesic_univ (I := 𝓘(ℝ, F)) x v₀).isGeodesicCurveOn).mono
      (uniqueDiffOn_Icc zero_lt_one) (Set.subset_univ _)
  let W : ∀ t : ℝ, TangentSpace 𝓘(ℝ, F) (γ t) := fun _ ↦ (w : F)
  have hsc : ∀ t : ℝ, sectionCoord ℝ (F := F) γ W (γ t) = fun _ ↦ w := fun t ↦ funext fun r ↦ by
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl
  have hW_coord : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := F) γ W (γ t)) (Icc 0 1) t := fun t _ ↦ by
    rw [hsc t]; exact differentiableWithinAt_const _
  have hW_par : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection 𝓘(ℝ, F) F) γ W (Icc 0 1) t = 0 := fun t _ ↦ by
    rw [alongCurveWithin_apply, alongCurveInChartWithin_apply, hsc t, derivWithin_fun_const,
      christoffelMap_leviCivita_model_space]
    change (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (γ t)).symmL ℝ (γ t) (0 + 0) = 0
    rw [add_zero, map_zero]
  have hγ0 : γ 0 = x := by dsimp [γ]; rw [zero_smul, riemannianExp_zero]
  have hW0 : W 0 = tangentSpaceCast 𝓘(ℝ, F) x (γ 0) v := by
    generalize hq : γ 0 = q at *; cases hγ0; rfl
  have heq := eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hγ zero_le_one
    hW_coord hW_par hW0 ⟨zero_le_one, le_rfl⟩
  rw [hadamardGeodesicParallelTransport_eq_geodesicParallelTransport 𝓘(ℝ, F) x y hγ v,
    geodesicParallelTransport_apply, ← heq]
  have hγ1 : γ 1 = y := by dsimp [γ]; rw [one_smul, riemannianExp_hadamardLog]
  generalize hq : γ 1 = q at *; cases hγ1; rfl

private lemma hadamardLog_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x y : F) :
    NormedSpace.fromTangentSpace x (hadamardLog 𝓘(ℝ, F) x y) = y - x :=
  eq_sub_of_add_eq' ((TauCeti.Manifold.riemannianExp_model_space x
    (hadamardLog 𝓘(ℝ, F) x y)).symm.trans (riemannianExp_hadamardLog 𝓘(ℝ, F) x y))

private lemma hasFDerivAt_halfNormSq_real' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) :
    HasFDerivAt (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
  convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)) using 1
  ext v; simp [smul_eq_mul]

private lemma mgradient_halfNormSq_model {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) :
    mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  rw [mgradient_eq_gradient_of_eq rfl]
  change (InnerProductSpace.toDual ℝ F).symm (fderiv ℝ _ x) = x
  rw [(hasFDerivAt_halfNormSq_real' x).fderiv, (InnerProductSpace.toDual ℝ F).symm_apply_eq]
  ext y; simp [InnerProductSpace.toDual_apply_apply]

private lemma mvfderiv_halfNormSq_model_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) (u : TangentSpace 𝓘(ℝ, F) x) :
    mvfderiv 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x u =
      ⟪x, NormedSpace.fromTangentSpace x u⟫_ℝ := by
  rw [← inner_mgradient, inner_tangentSpace_vectorSpace]
  exact congrArg (⟪·, NormedSpace.fromTangentSpace x u⟫_ℝ) (mgradient_halfNormSq_model x)

private lemma norm_mvfderiv_halfNormSq_model {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (z : F) :
    ‖mvfderiv 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z‖ = ‖z‖ := by
  have h : Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, F)) z
      (mvfderiv 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z) =
      mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z :=
    ext_inner_right ℝ fun v ↦ by rw [Riemannian.Tensor.inner_rieszDual, inner_mgradient]
  rw [← (Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, F)) z).norm_map, h]
  have hsq : ‖mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace, mgradient_halfNormSq_model]
    exact real_inner_self_eq_norm_sq z
  nlinarith [sq_nonneg (‖mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z‖ - ‖z‖),
    norm_nonneg (mgradient 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) z), norm_nonneg z]

private lemma riemannianBregmanDiv_halfNormSq_model {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (y x : F) :
    riemannianBregmanDiv 𝓘(ℝ, F) (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y x =
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [riemannianBregmanDiv_def, mvfderiv_halfNormSq_model_apply, hadamardLog_model_space,
    norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq, inner_sub_right, real_inner_comm y x]; ring

private lemma isDualSmoothFun_halfNormSq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    IsDualSmoothFun 𝓘(ℝ, F) (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) 1 := by
  refine ⟨zero_le_one,
    (Differentiable.const_mul (fun y : F ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt)
      _).mdifferentiable, fun x y ↦ ?_⟩
  have hbound : ‖hadamardDualParallelTransport 𝓘(ℝ, F) y x
      (mvfderiv 𝓘(ℝ, F) (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x) -
      mvfderiv 𝓘(ℝ, F) (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y‖ ≤ ‖y - x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    rw [sub_apply, hadamardDualParallelTransport_apply,
      hadamardGeodesicParallelTransport_model_space, mvfderiv_halfNormSq_model_apply,
      mvfderiv_halfNormSq_model_apply, ContinuousLinearEquiv.apply_symm_apply, ← inner_sub_left]
    let φ : StrongDual ℝ F := InnerProductSpace.toDual ℝ F (x - y)
    have hnu : ‖NormedSpace.fromTangentSpace y u‖ = ‖u‖ := by
      have hsq : ‖NormedSpace.fromTangentSpace y u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq u,
          inner_tangentSpace_vectorSpace]
      nlinarith [sq_nonneg (‖NormedSpace.fromTangentSpace y u‖ - ‖u‖),
        norm_nonneg (NormedSpace.fromTangentSpace y u), norm_nonneg u]
    have h1 : ‖⟪x - y, NormedSpace.fromTangentSpace y u⟫_ℝ‖ =
        ‖φ (NormedSpace.fromTangentSpace y u)‖ := by rw [InnerProductSpace.toDual_apply_apply]
    calc ‖⟪x - y, NormedSpace.fromTangentSpace y u⟫_ℝ‖ = ‖φ (NormedSpace.fromTangentSpace y u)‖ :=
        h1
      _ ≤ ‖φ‖ * ‖NormedSpace.fromTangentSpace y u‖ := φ.le_opNorm _
      _ = ‖y - x‖ * ‖u‖ := by
          rw [(InnerProductSpace.toDual ℝ F).norm_map (x - y), norm_sub_rev, hnu]
  calc ‖hadamardDualParallelTransport 𝓘(ℝ, F) y x
        (mvfderiv 𝓘(ℝ, F) (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x) -
        mvfderiv 𝓘(ℝ, F) (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y‖ ^ 2
      ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = 2 * 1 * riemannianBregmanDiv 𝓘(ℝ, F) (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y x := by
        rw [riemannianBregmanDiv_halfNormSq_model]; ring

private lemma hadamardMirrorDescentSeq_halfNormSq_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (η : ℝ) (x₀ : F) (k : ℕ) :
    hadamardMirrorDescentSeq 𝓘(ℝ, F) (halfNormSqObjective 𝓘(ℝ, F) F)
      (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) η x₀ k = ((1 - η) ^ k : ℝ) • x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hadamardMirrorDescentSeq_succ, ih, qGradient_halfNormSqObjective,
      TauCeti.Manifold.riemannianExp_model_space, NormedSpace.fromTangentSpace_apply,
      mgradient_halfNormSq_model, pow_succ]
    change ((1 - η) ^ k : ℝ) • x₀ + -η • ((1 - η) ^ k : ℝ) • x₀ =
      (((1 - η) ^ k * (1 - η) : ℝ)) • x₀; module

/-- Non-degenerate positive witness on `EuclideanSpace ℝ (Fin 2)`: joint satisfiability of
`IsDualSmoothFun`, `IsRelativelySmoothPair`, `SatisfiesMirrorStepSize`, `IsHadamardMirrorFlow`
with `Tmax = ⊤`, closed-form trajectories `t ↦ Real.exp (-t) • x₀` and `k ↦ (1 - η)^k • x₀`,
and concrete instantiations of `mirrorFlow_sub_le` and `mirrorDescent_sub_le`. -/
theorem euclideanSpace_fin_two_mirrorConvergence_witness :
    let E := EuclideanSpace ℝ (Fin 2); let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let Q := halfNormSqObjective 𝓘(ℝ, E) E; let x₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let η : ℝ := 1 / 2; let xflow : ℝ → E := fun t ↦ Real.exp (-t) • x₀
    let r : RayPoint 𝓘(ℝ, E) E := ⟨0, 0⟩
    IsDualSmoothFun 𝓘(ℝ, E) f 1 ∧ IsRelativelySmoothPair 𝓘(ℝ, E) Q f 1 ∧
      SatisfiesMirrorStepSize 𝓘(ℝ, E) Q f η (hadamardMirrorDescentSeq 𝓘(ℝ, E) Q f η x₀) ∧
      (∀ k : ℕ, hadamardMirrorDescentSeq 𝓘(ℝ, E) Q f η x₀ k = ((1 - η) ^ k : ℝ) • x₀) ∧
      IsHadamardMirrorFlow 𝓘(ℝ, E) Q f xflow ⊤ ∧
      extVal (Q (xflow 1) (mvfderiv 𝓘(ℝ, E) f (xflow 1))) -
          extVal (qObjectiveRay 𝓘(ℝ, E) Q ⟦r⟧) ≤
        (busemannGap 𝓘(ℝ, E) f r x₀ - ⨅ y : E, busemannGap 𝓘(ℝ, E) f r y) / 1 ∧
      extVal (Q (hadamardMirrorDescentSeq 𝓘(ℝ, E) Q f η x₀ 2)
          (mvfderiv 𝓘(ℝ, E) f (hadamardMirrorDescentSeq 𝓘(ℝ, E) Q f η x₀ 2))) -
          extVal (qObjectiveRay 𝓘(ℝ, E) Q ⟦r⟧) ≤
        (busemannGap 𝓘(ℝ, E) f r x₀ - ⨅ y : E, busemannGap 𝓘(ℝ, E) f r y) / (η * 2) := by
  intro E f Q x₀ η xflow r
  have hf_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ))).of_le le_top
  have hf_conv : IsGeodesicallyConvex 𝓘(ℝ, E) f := by
    rw [isGeodesicallyConvex_def]; intro p v
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    dsimp only; rw [smul_eq_mul, smul_eq_mul,
      show riemannianExp 𝓘(ℝ, E) E p ((a * s + b * t) • v) =
        a • riemannianExp 𝓘(ℝ, E) E p (s • v) + b • riemannianExp 𝓘(ℝ, E) E p (t • v) by
      simp only [TauCeti.Manifold.riemannianExp_model_space, map_smul, smul_add, smul_smul]
      rw [show a • p + (a * s) • NormedSpace.fromTangentSpace p v + (b • p + (b * t) •
          NormedSpace.fromTangentSpace p v) = (a + b) • p + (a * s + b * t) •
          NormedSpace.fromTangentSpace p v by module, hab, one_smul]]
    simp only [f, smul_eq_mul]
    linarith [norm_sq_convex_comb_le ha hb hab (riemannianExp 𝓘(ℝ, E) E p (s • v))
      (riemannianExp 𝓘(ℝ, E) E p (t • v))]
  have hf_dual : IsDualSmoothFun 𝓘(ℝ, E) f 1 := isDualSmoothFun_halfNormSq
  have hrel : IsRelativelySmoothPair 𝓘(ℝ, E) Q f 1 := by
    simpa only [mul_one] using isRelativelySmoothPair_of_isDualSmoothFun 𝓘(ℝ, E) Q hf_dual
      (isSmooth_halfNormSqObjective 𝓘(ℝ, E) E) zero_le_one
  have hdom : ∀ y : E, mvfderiv 𝓘(ℝ, E) f y ∈ interior (effDom (Q y)) := fun y ↦ by
    rw [show effDom (Q y) = Set.univ from Set.eq_univ_of_forall fun α ↦ by
      rw [mem_effDom_iff, halfNormSqObjective_apply]; exact WithTop.coe_ne_top, interior_univ]
    trivial
  have hstep := hrel.satisfiesMirrorStepSize hf_conv hf_dual.2.1 (by norm_num : (0 : ℝ) < η)
    (by norm_num : 1 * η ≤ 1) x₀ fun k ↦ hdom _
  have hflow : IsHadamardMirrorFlow 𝓘(ℝ, E) Q f xflow ⊤ := ⟨WithTop.coe_lt_top 0, fun t _ _ ↦ by
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hd : HasDerivAt xflow (-(Real.exp (-t) • x₀)) t := by
      simpa only [xflow, neg_smul] using hexp_neg.smul_const x₀
    refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (hd.hasDerivWithinAt.hasFDerivWithinAt.congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun s ↦ ?_
    change s • (-(Real.exp (-t) • x₀)) =
      s • -((NormedSpace.fromTangentSpace (xflow t)) (qGradient 𝓘(ℝ, E) Q f (xflow t)))
    rw [qGradient_halfNormSqObjective, NormedSpace.fromTangentSpace_apply,
      mgradient_halfNormSq_model]⟩
  have hray_fin : qObjectiveRay 𝓘(ℝ, E) Q (⟦r⟧ : GeodesicRayBoundary 𝓘(ℝ, E) E) ≠ ⊤ := by
    rw [qObjectiveRay_mk, halfNormSqObjective_apply]; exact WithTop.coe_ne_top
  have hbdd : BddBelow (Set.range (busemannGap 𝓘(ℝ, E) f r)) := ⟨0, fun _ ⟨y, hy⟩ ↦ by
    rw [← hy, busemannGap_apply, unnormBusemann_of_dir_eq_zero (I := 𝓘(ℝ, E)) rfl, add_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)⟩
  have hflow_le := mirrorFlow_sub_le 𝓘(ℝ, E) Q hf_c2 hf_conv hflow (fun _ _ _ ↦ hdom _) r
    hray_fin hbdd zero_lt_one (WithTop.coe_lt_top 1)
  rw [show xflow 0 = x₀ by simp [xflow]] at hflow_le
  exact ⟨hf_dual, hrel, hstep, hadamardMirrorDescentSeq_halfNormSq_apply η x₀, hflow, hflow_le,
    mirrorDescent_sub_le 𝓘(ℝ, E) Q hf_conv hf_dual.2.1 hstep zero_lt_two (fun k _ ↦ hdom _) r
      hray_fin hbdd⟩

/-- Sharpness of `L = 1` for `halfNormSqObjective.IsSmooth` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isSmooth_halfNormSqObjective_of_lt_one {L : ℝ} (hL : L < 1) :
    ¬ (halfNormSqObjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).IsSmooth
        L := by
  intro h; let E := EuclideanSpace ℝ (Fin 2); let Q := halfNormSqObjective 𝓘(ℝ, E) E
  have hreal := ((isExtSmooth_def _ _).mp ((HolonomyConvexObjective.isSmooth_def Q L).mp h 0)).2
  rw [show (fun α : StrongDual ℝ (TangentSpace 𝓘(ℝ, E) (0 : E)) ↦ extVal (Q (0 : E) α)) =
      fun α ↦ (1 / 2 : ℝ) * ‖α‖ ^ 2 from funext fun α ↦ by
    rw [halfNormSqObjective_apply, extVal_coe], isRealSmooth_def] at hreal
  let e₀ : TangentSpace 𝓘(ℝ, E) (0 : E) :=
    (NormedSpace.fromTangentSpace (0 : E)).symm (EuclideanSpace.single 0 (1 : ℝ))
  let R := Riemannian.Tensor.rieszDual (I := 𝓘(ℝ, E)) (0 : E); let α := R.symm e₀
  have hα : ‖α‖ = 1 := by
    have hnorm : ‖α‖ = ‖e₀‖ := R.symm.norm_map e₀
    have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0, one_pow]
    nlinarith [sq_nonneg (‖α‖ - 1), norm_nonneg α]
  have hbound := hreal.2 α 0
  rw [(hasFDerivAt_halfNormSq (0 : E) α).fderiv, (hasFDerivAt_halfNormSq (0 : E) 0).fderiv,
    map_zero] at hbound
  have hbound' : ‖ContinuousLinearMap.apply ℝ ℝ (R α)‖ ≤ L * 1 := by simpa [hα] using hbound
  have h1 : (1 : ℝ) ≤ ‖ContinuousLinearMap.apply ℝ ℝ (R α)‖ := by
    have hα_sq : (1 : ℝ) = ‖α (R α)‖ := by
      rw [← Riemannian.Tensor.norm_sq_eq_apply_rieszDual α, hα]; norm_num
    have hop := (ContinuousLinearMap.apply ℝ ℝ (R α)).le_opNorm α
    rw [ContinuousLinearMap.apply_apply, ← hα_sq, hα, mul_one] at hop; exact hop
  linarith

/-- Concrete non-smoothness witness at `L = 1/2` for `halfNormSqObjective`. -/
theorem not_isSmooth_halfNormSqObjective_half :
    ¬ (halfNormSqObjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).IsSmooth
        (1 / 2) := not_isSmooth_halfNormSqObjective_of_lt_one (by norm_num)

/-- Sharpness of `η ≤ 1` for `SatisfiesMirrorStepSize` on `EuclideanSpace ℝ (Fin 2)` with
`f x = (1 / 2) * ‖x‖^2` and `halfNormSqObjective`: step size `η > 1` fails at step `k = 0`. -/
theorem not_satisfiesMirrorStepSize_halfNormSq_of_one_lt {η : ℝ} (hη : 1 < η) :
    ¬ SatisfiesMirrorStepSize 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (halfNormSqObjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) η
        (hadamardMirrorDescentSeq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (halfNormSqObjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) η (EuclideanSpace.single 0 (1 : ℝ))) := by
  intro hstep; let E := EuclideanSpace ℝ (Fin 2); let x₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have hx₀ : ‖x₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hk0 := hstep.2 0
  rw [hadamardMirrorDescentSeq_halfNormSq_apply, hadamardMirrorDescentSeq_halfNormSq_apply,
    pow_zero, one_smul, pow_one, halfNormSqObjective_apply, halfNormSqObjective_apply,
    ← WithTop.coe_add, WithTop.coe_le_coe, riemannianBregmanDiv_halfNormSq_model,
    norm_mvfderiv_halfNormSq_model, norm_mvfderiv_halfNormSq_model,
    show (1 - η) • x₀ - x₀ = (-η) • x₀ by module, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, hx₀, mul_one, mul_one, abs_neg, sq_abs] at hk0
  have h1 : (1 / 2 : ℝ) * η ^ 2 / η + (1 / 2 : ℝ) * |1 - η| ^ 2 =
      η / 2 + (1 / 2 : ℝ) * (1 - η) ^ 2 := by rw [sq_abs]; field_simp [(by linarith : η ≠ 0)]
  nlinarith

/-- Concrete step-size failure witness at `η = 2 > 1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_satisfiesMirrorStepSize_halfNormSq_two :
    ¬ SatisfiesMirrorStepSize 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (halfNormSqObjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 2
        (hadamardMirrorDescentSeq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (halfNormSqObjective 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 2 (EuclideanSpace.single 0 (1 : ℝ))) :=
  not_satisfiesMirrorStepSize_halfNormSq_of_one_lt one_lt_two
end Witnesses
end Optimization
