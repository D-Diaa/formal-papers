module

public import PaperLib.Analysis.MetricGraph.NoncompactSobolev
public import PaperLib.Analysis.MetricGraph.SchrodingerDomain

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak Core Schrödinger Equations, Ray Exponential Tails, and Kirchhoff Regularity

This module develops elliptic regularity and boundary conditions for weak Schrödinger equations
`-u'' + (q + λ) u = f` on noncompact metric multigraphs `G : MetricGraph V BEdge Ray` whose
potential `q` and source `f` live on the bounded core `G.boundedCore` (vanishing on all rays):

1. **Weak core Schrödinger formulation & outward normal derivatives**:
   `MetricGraph.IsWeakCoreSchrodingerSolution`, `MetricGraph.rayCountAt`, and
   `MetricGraph.noncompactNormalDeriv`.
2. **Ray exponential tails ($\lambda \ge 0$)**:
   `MetricGraph.rayRep_eq_vertexVal_mul_exp`, `MetricGraph.rayRep_eq_zero_of_lam_eq_zero`, and
   `MetricGraph.hasDerivWithinAt_rayRep`.
3. **Core $W^{2,2}$ operator-domain lifting and full Kirchhoff vertex law**:
   `MetricGraph.existsUnique_coreOperatorDomain_of_isWeakCoreSchrodingerSolution` and
   `MetricGraph.sum_noncompactNormalDeriv_eq_zero`.
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace Interval

section CoreSchrodinger

variable {V BEdge Ray : Type*}

/-- Weak formulation of the Schrödinger equation `-u'' + (q + lam) u = f` on `G` where the
potential `q` and source `f` live on the bounded core `G.boundedCore` (vanishing on all rays). -/
def IsWeakCoreSchrodingerSolution [Fintype BEdge] [Fintype Ray] (G : MetricGraph V BEdge Ray)
    (q f : G.boundedCore.GraphL2) (lam : ℝ) (u : G.NoncompactGraphH1) : Prop :=
  ∀ w : G.NoncompactGraphH1,
    ⟪NoncompactGraphH1.toDerivL2 u, NoncompactGraphH1.toDerivL2 w⟫_ℝ +
      lam * ⟪NoncompactGraphH1.toL2 u, NoncompactGraphH1.toL2 w⟫_ℝ +
      (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * NoncompactGraphH1.edgeRep u e x * NoncompactGraphH1.edgeRep w e x) =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * NoncompactGraphH1.edgeRep w e x

/-- Definitional unfolding of `MetricGraph.IsWeakCoreSchrodingerSolution`. -/
theorem isWeakCoreSchrodingerSolution_def [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (q f : G.boundedCore.GraphL2) (lam : ℝ)
    (u : G.NoncompactGraphH1) :
    G.IsWeakCoreSchrodingerSolution q f lam u =
      (∀ w : G.NoncompactGraphH1,
        ⟪NoncompactGraphH1.toDerivL2 u, NoncompactGraphH1.toDerivL2 w⟫_ℝ +
          lam * ⟪NoncompactGraphH1.toL2 u, NoncompactGraphH1.toL2 w⟫_ℝ +
          (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
            q e x * NoncompactGraphH1.edgeRep u e x * NoncompactGraphH1.edgeRep w e x) =
          ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * NoncompactGraphH1.edgeRep w e x) := by
  unfold IsWeakCoreSchrodingerSolution; rfl

/-- Characterization of `MetricGraph.IsWeakCoreSchrodingerSolution`. -/
@[grind =]
theorem isWeakCoreSchrodingerSolution_iff [Fintype BEdge] [Fintype Ray]
    {G : MetricGraph V BEdge Ray} {q f : G.boundedCore.GraphL2} {lam : ℝ}
    {u : G.NoncompactGraphH1} :
    G.IsWeakCoreSchrodingerSolution q f lam u ↔
      ∀ w : G.NoncompactGraphH1,
        ⟪NoncompactGraphH1.toDerivL2 u, NoncompactGraphH1.toDerivL2 w⟫_ℝ +
          lam * ⟪NoncompactGraphH1.toL2 u, NoncompactGraphH1.toL2 w⟫_ℝ +
          (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
            q e x * NoncompactGraphH1.edgeRep u e x * NoncompactGraphH1.edgeRep w e x) =
          ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * NoncompactGraphH1.edgeRep w e x := by
  unfold IsWeakCoreSchrodingerSolution; exact Iff.rfl

/-- Number of unbounded rays attached at vertex `v` (`0` if infinitely many). -/
noncomputable def rayCountAt (G : MetricGraph V BEdge Ray) (v : V) : ℕ :=
  Nat.card {r : Ray // G.rayOrigin r = v}

/-- Definitional unfolding of `MetricGraph.rayCountAt`. -/
lemma rayCountAt_def (G : MetricGraph V BEdge Ray) (v : V) :
    G.rayCountAt v = Nat.card {r : Ray // G.rayOrigin r = v} := by
  unfold rayCountAt; rfl

/-- Outward normal derivative on `G.IncidHalfEdge v` combining core $H^2$ half-edge derivatives
with the exponential ray slope `-√lam * u(v)` on attached rays. -/
noncomputable def noncompactNormalDeriv {G : MetricGraph V BEdge Ray} [Fintype BEdge]
    {α : V → ℝ} (U : G.boundedCore.OperatorDomain ∅ α) (u : G.NoncompactGraphH1) (lam : ℝ)
    {v : V} : G.IncidHalfEdge v → ℝ
  | .outEdge e _ => edgeH2Deriv U.1 e 0
  | .inEdge e _ => -edgeH2Deriv U.1 e (G.edgeLen e)
  | .ray _ _ => -Real.sqrt lam * NoncompactGraphH1.vertexVal u v

@[simp, grind =]
lemma noncompactNormalDeriv_outEdge {G : MetricGraph V BEdge Ray} [Fintype BEdge]
    {α : V → ℝ} (U : G.boundedCore.OperatorDomain ∅ α) (u : G.NoncompactGraphH1) (lam : ℝ)
    {v : V} (e : BEdge) (he : G.src e = v) :
    noncompactNormalDeriv U u lam (.outEdge e he) = edgeH2Deriv U.1 e 0 := by
  unfold noncompactNormalDeriv; rfl

@[simp, grind =]
lemma noncompactNormalDeriv_inEdge {G : MetricGraph V BEdge Ray} [Fintype BEdge]
    {α : V → ℝ} (U : G.boundedCore.OperatorDomain ∅ α) (u : G.NoncompactGraphH1) (lam : ℝ)
    {v : V} (e : BEdge) (he : G.tgt e = v) :
    noncompactNormalDeriv U u lam (.inEdge e he) = -edgeH2Deriv U.1 e (G.edgeLen e) := by
  unfold noncompactNormalDeriv; rfl

@[simp, grind =]
lemma noncompactNormalDeriv_ray {G : MetricGraph V BEdge Ray} [Fintype BEdge]
    {α : V → ℝ} (U : G.boundedCore.OperatorDomain ∅ α) (u : G.NoncompactGraphH1) (lam : ℝ)
    {v : V} (r : Ray) (hr : G.rayOrigin r = v) :
    noncompactNormalDeriv U u lam (.ray r hr) =
      -Real.sqrt lam * NoncompactGraphH1.vertexVal u v := by
  unfold noncompactNormalDeriv; rfl

private lemma is_const_on_Ici_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]; ext; simp)
    ht le_rfl

private noncomputable def extendTestFunHalfLine {R : ℝ}
    (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) : 𝓓(TauCeti.W1p.halfLineOpens, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ hx ↦ (φ.tsupport_subset hx).1⟩

private noncomputable def singleRayTestH1 {G : MetricGraph V BEdge Ray} {R : ℝ}
    (r : Ray) (φ : 𝓓((⟨Ioo 0 R, isOpen_Ioo⟩ : Opens ℝ), ℝ)) : G.NoncompactGraphH1 := by
  classical
  let φH : 𝓓(TauCeti.W1p.halfLineOpens, ℝ) := extendTestFunHalfLine φ
  let wR : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2 :=
    TauCeti.W1p.ofTestFunctionₗ volume TauCeti.W1p.halfLineOpens 2 φH
  have htr0 : TauCeti.W1p.halfLineEval wR 0 = 0 := by
    have h0 : (φH : ℝ → ℝ) 0 = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      (lt_irrefl (0 : ℝ)) (φH.tsupport_subset hmem)
    rw [TauCeti.W1p.halfLineEval_eq_of_continuousOn_ae_eq wR φH.contDiff.continuous.continuousOn
      (TauCeti.W1p.value_ofTestFunctionₗ_ae φH) le_rfl, h0]
  refine ⟨PiLp.single 2 (.inr r) wR, (mem_noncompactH1Submodule_iff).mpr fun v h₁ h₂ ↦ ?_⟩
  have htr : ∀ (h : G.IncidHalfEdge v),
      G.noncompactHalfEdgeTraceL h (PiLp.single 2 (.inr r) wR) = 0 := by
    rintro (⟨e, _⟩ | ⟨e, _⟩ | ⟨r', _⟩)
    · rw [noncompactHalfEdgeTraceL_outEdge]; simp
    · rw [noncompactHalfEdgeTraceL_inEdge]; simp
    · rw [noncompactHalfEdgeTraceL_ray]
      by_cases hr' : r' = r
      · subst hr'; simpa [PiLp.single_eq_same] using htr0
      · have hne : (Sum.inr r' : BEdge ⊕ Ray) ≠ Sum.inr r := fun h ↦ hr' (Sum.inr.inj h)
        rw [PiLp.single_eq_of_ne 2 hne, TauCeti.W1p.halfLineEval_zero]
  rw [htr h₁, htr h₂]

private lemma ray_exists_H2_on_Ioo [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u) (r : Ray) {R : ℝ} (hR : 0 < R) :
    ∃ y : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 R, isOpen_Ioo⟩ 2 2,
      (TauCeti.Wkp.intervalVal hR y =ᵐ[volume.restrict (Ioo 0 R)]
        NoncompactGraphH1.rayRep u r) ∧
      (TauCeti.Wkp.intervalDeriv hR y =ᵐ[volume.restrict (Ioo 0 R)]
        (NoncompactGraphH1.toDerivL2 u (.inr r) : ℝ → ℝ)) ∧
      (fun x ↦ TauCeti.Wkp.secondDeriv R y x) =ᵐ[volume.restrict (Ioo 0 R)]
        fun x ↦ lam * NoncompactGraphH1.rayRep u r x := by
  let Ω : Opens ℝ := ⟨Ioo 0 R, isOpen_Ioo⟩
  have hle : Ω ≤ TauCeti.W1p.halfLineOpens := fun _ hx ↦ hx.1
  let uR : TauCeti.W1p (volume : Measure ℝ) Ω 2 := TauCeti.W1p.restrictL hle (u.1 (.inr r))
  have hval_ae : (TauCeti.W1p.value uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 R)]
      NoncompactGraphH1.rayRep u r :=
    (TauCeti.W1p.value_restrictL_ae hle (u.1 (.inr r))).trans
      (ae_restrict_of_ae_restrict_of_subset hle (TauCeti.W1p.value_ae_eq_halfLineEval _))
  have hgrad_ae : (TauCeti.W1p.gradient uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 R)]
      (NoncompactGraphH1.toDerivL2 u (.inr r) : ℝ → ℝ) := by
    rw [NoncompactGraphH1.toDerivL2_apply_ray]
    exact TauCeti.W1p.gradient_restrictL_ae hle (u.1 (.inr r))
  let rhs : ℝ → ℝ := fun x ↦ lam * NoncompactGraphH1.rayRep u r x
  have hrhs_lp : MemLp rhs 2 (volume.restrict (Ioo 0 R)) :=
    ((Lp.memLp (TauCeti.W1p.value uR)).ae_eq hval_ae).const_mul lam
  have hd₁ : TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.W1p.value uR)
      (TauCeti.W1p.gradient uR) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn uR).hasWeakLineDerivOn 1
  have hd₂ : TauCeti.HasWeakLineDerivOn volume Ω (TauCeti.W1p.gradient uR) rhs 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have : IsFiniteMeasure (volume.restrict (Ioo 0 R)) := Real.isFiniteMeasure_restrict_Ioo 0 R
    have hloc1 : IntegrableOn (TauCeti.W1p.gradient uR : ℝ → ℝ) (Ioo 0 R) volume :=
      (Lp.memLp (TauCeti.W1p.gradient uR)).integrable one_le_two
    have hloc2 : IntegrableOn rhs (Ioo 0 R) volume := hrhs_lp.integrable one_le_two
    refine ⟨inferInstance, hloc1.locallyIntegrableOn, hloc2.locallyIntegrableOn, fun φ ↦ ?_⟩
    let w : G.NoncompactGraphH1 := singleRayTestH1 r φ
    have htest := hu w
    rw [NoncompactGraphH1.inner_toDerivL2_eq_sum, NoncompactGraphH1.inner_toL2_eq_sum] at htest
    have hw_edge : ∀ e : BEdge, w.1 (.inl e) = 0 := fun e ↦ by
      classical
      dsimp only [w, singleRayTestH1]
      exact PiLp.single_eq_of_ne 2 (fun h ↦ Sum.inl_ne_inr h) _
    have hw_other : ∀ r' ≠ r, w.1 (.inr r') = 0 := fun r' hne ↦ by
      classical
      dsimp only [w, singleRayTestH1]
      exact PiLp.single_eq_of_ne 2 (fun h ↦ hne (Sum.inr.inj h)) _
    have hw_r : w.1 (.inr r) =
        TauCeti.W1p.ofTestFunctionₗ volume TauCeti.W1p.halfLineOpens 2
          (extendTestFunHalfLine φ) := by
      classical
      dsimp only [w, singleRayTestH1]
      exact PiLp.single_eq_same 2 (Sum.inr r : BEdge ⊕ Ray) _
    have hzero_int : ∀ {S : Set ℝ} (g : ℝ → ℝ) (z : Lp ℝ 2 (volume.restrict S)),
        z = 0 → ∫ x in S, g x * z x = 0 := fun {S} g z hz ↦ by
      subst hz
      rw [MeasureTheory.integral_congr_ae
        ((Lp.coeFn_zero ℝ 2 (volume.restrict S)).mono fun x hx ↦ by
          rw [hx, Pi.zero_apply, mul_zero]),
        MeasureTheory.integral_zero]
    have hE_d : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        NoncompactGraphH1.toDerivL2 u (.inl e) x *
          NoncompactGraphH1.toDerivL2 w (.inl e) x) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ hzero_int _ _
        (by rw [NoncompactGraphH1.toDerivL2_apply_edge, hw_edge e, ← TauCeti.W1p.gradientL_apply,
          map_zero])
    have hE_l : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        NoncompactGraphH1.toL2 u (.inl e) x * NoncompactGraphH1.toL2 w (.inl e) x) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ hzero_int _ _
        (by rw [NoncompactGraphH1.toL2_apply_edge, hw_edge e, ← TauCeti.W1p.valueL_apply,
          map_zero])
    have hE_rep : ∀ e : BEdge, ∀ x, NoncompactGraphH1.edgeRep w e x = 0 := fun e x ↦ by
      rw [NoncompactGraphH1.edgeRep_def, NoncompactGraphH1.edgeRepMap_apply, hw_edge e, map_zero,
        ContinuousMap.zero_apply]
    have hR_d : (∑ r' : Ray, ∫ x in Ioi (0 : ℝ),
        NoncompactGraphH1.toDerivL2 u (.inr r') x * NoncompactGraphH1.toDerivL2 w (.inr r') x) =
        ∫ x in Ioi (0 : ℝ),
          NoncompactGraphH1.toDerivL2 u (.inr r) x * NoncompactGraphH1.toDerivL2 w (.inr r) x :=
      Finset.sum_eq_single r (fun r' _ hne ↦ hzero_int _ _ (by
        rw [NoncompactGraphH1.toDerivL2_apply_ray, hw_other r' hne, ← TauCeti.W1p.gradientL_apply,
          map_zero]; rfl)) (fun h ↦ (h (Finset.mem_univ r)).elim)
    have hR_l : (∑ r' : Ray, ∫ x in Ioi (0 : ℝ),
        NoncompactGraphH1.toL2 u (.inr r') x * NoncompactGraphH1.toL2 w (.inr r') x) =
        ∫ x in Ioi (0 : ℝ),
          NoncompactGraphH1.toL2 u (.inr r) x * NoncompactGraphH1.toL2 w (.inr r) x :=
      Finset.sum_eq_single r (fun r' _ hne ↦ hzero_int _ _ (by
        rw [NoncompactGraphH1.toL2_apply_ray, hw_other r' hne, ← TauCeti.W1p.valueL_apply,
          map_zero]; rfl)) (fun h ↦ (h (Finset.mem_univ r)).elim)
    simp only [hE_d, hE_l, hE_rep, mul_zero, MeasureTheory.integral_zero, Finset.sum_const_zero,
      zero_add, add_zero, hR_d, hR_l] at htest
    have hw_val_ae : (NoncompactGraphH1.toL2 w (.inr r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (φ : ℝ → ℝ) := by
      rw [NoncompactGraphH1.toL2_apply_ray, hw_r]
      exact TauCeti.W1p.value_ofTestFunctionₗ_ae (extendTestFunHalfLine φ)
    have hw_grad_ae : (NoncompactGraphH1.toDerivL2 w (.inr r) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
      rw [NoncompactGraphH1.toDerivL2_apply_ray, hw_r, TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2
        (extendTestFunHalfLine φ)] with x hx
      have hφ_eq : (extendTestFunHalfLine φ : ℝ → ℝ) = φ := rfl
      rw [hx, hφ_eq, ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv,
        ← toDual_gradient, InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, one_mul]
      rfl
    have h_int_d : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (TauCeti.W1p.gradient uR : ℝ → ℝ) x =
        ∫ x in Ioi (0 : ℝ),
          NoncompactGraphH1.toDerivL2 u (.inr r) x * NoncompactGraphH1.toDerivL2 w (.inr r) x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ 1]
      have hsub : ∫ x in Ioo 0 R, lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            (TauCeti.W1p.gradient uR : ℝ → ℝ) x =
          ∫ x in Ioo 0 R, NoncompactGraphH1.toDerivL2 u (.inr r) x *
            NoncompactGraphH1.toDerivL2 w (.inr r) x := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hgrad_ae, ae_restrict_of_ae_restrict_of_subset hle hw_grad_ae] with x h1 h2
        rw [h1, h2, smul_eq_mul, mul_comm]
      change ∫ x in Ioo 0 R, _ = _
      rw [hsub, ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw_grad_ae] with x hx
      by_cases hIoo : x ∈ Ioo 0 R
      · rw [Set.indicator_of_mem hIoo, Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hIoo.1)]
      · by_cases hIoi : x ∈ Ioi (0 : ℝ)
        · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ hIoo (φ.tsupport_subset hm)
          have hd0 : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = 0 := by
            have hev : (φ : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
              notMem_tsupport_iff_eventuallyEq.mp hnot
            exact ((hev.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) x)).hasLineDerivAt
              1).lineDeriv
          rw [Set.indicator_of_notMem hIoo, Set.indicator_of_mem hIoi, hx hIoi, hd0, mul_zero]
        · rw [Set.indicator_of_notMem hIoo, Set.indicator_of_notMem hIoi]
    have h_int_v : ∫ x, (φ : ℝ → ℝ) x • rhs x =
        lam * ∫ x in Ioi (0 : ℝ),
          NoncompactGraphH1.toL2 u (.inr r) x * NoncompactGraphH1.toL2 w (.inr r) x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul φ, ← MeasureTheory.integral_const_mul]
      have hsub : ∫ x in Ioo 0 R, (φ : ℝ → ℝ) x • rhs x =
          ∫ x in Ioo 0 R, lam * (NoncompactGraphH1.toL2 u (.inr r) x *
            NoncompactGraphH1.toL2 w (.inr r) x) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hle
            (NoncompactGraphH1.toL2_ray_ae_eq u r),
          ae_restrict_of_ae_restrict_of_subset hle hw_val_ae] with x h1 h2
        dsimp only [rhs]; rw [h1, h2, smul_eq_mul]; ring
      change ∫ x in Ioo 0 R, _ = _
      rw [hsub, ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw_val_ae] with x hx
      by_cases hIoo : x ∈ Ioo 0 R
      · rw [Set.indicator_of_mem hIoo, Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hIoo.1)]
      · by_cases hIoi : x ∈ Ioi (0 : ℝ)
        · have h0 : (φ : ℝ → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hIoo (φ.tsupport_subset hm)
          rw [Set.indicator_of_notMem hIoo, Set.indicator_of_mem hIoi, hx hIoi, h0, mul_zero,
            mul_zero]
        · rw [Set.indicator_of_notMem hIoo, Set.indicator_of_notMem hIoi]
    linarith
  obtain ⟨y, hy0, -, hy2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (Lp.memLp (TauCeti.W1p.value uR)) (Lp.memLp (TauCeti.W1p.gradient uR)) hrhs_lp hd₁ hd₂
  refine ⟨y, (TauCeti.Wkp.value_ae_eq_intervalVal hR y).symm.trans (hy0.trans hval_ae), ?_, hy2⟩
  have hlo : TauCeti.Wkp.lowerOrder 1 y = uR := TauCeti.W1p.ext_value <| by
    rw [TauCeti.Wkp.value_lowerOrder_one]; exact Lp.ext hy0
  exact (TauCeti.Wkp.gradient_ae_eq_intervalDeriv hR y).symm.trans (hlo ▸ hgrad_ae)

private lemma ray_exists_global_c1_ode [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u) (r : Ray) :
    ∃ d : ℝ → ℝ,
      (∀ x ≥ 0, HasDerivWithinAt (NoncompactGraphH1.rayRep u r) (d x) (Ici 0) x) ∧
      (∀ x ≥ 0, HasDerivWithinAt d (lam * NoncompactGraphH1.rayRep u r x) (Ici 0) x) ∧
      (d =ᵐ[volume.restrict (Ioi (0 : ℝ))] (NoncompactGraphH1.toDerivL2 u (.inr r) : ℝ → ℝ)) := by
  have hy : ∀ n : ℕ, ∃ y : TauCeti.Wkp (volume : Measure ℝ)
      ⟨Ioo 0 ((n : ℝ) + 1), isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 ((n : ℝ) + 1),
        TauCeti.Wkp.intervalVal (by positivity) y x = NoncompactGraphH1.rayRep u r x) ∧
      (TauCeti.Wkp.intervalDeriv (by positivity) y =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))]
        (NoncompactGraphH1.toDerivL2 u (.inr r) : ℝ → ℝ)) ∧
      (∀ s ∈ Icc 0 ((n : ℝ) + 1), ∀ t ∈ Icc 0 ((n : ℝ) + 1),
        TauCeti.Wkp.intervalDeriv (by positivity) y t -
          TauCeti.Wkp.intervalDeriv (by positivity) y s =
          ∫ τ in s..t, lam * NoncompactGraphH1.rayRep u r τ) := fun n ↦ by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨y, hv, hd, hs⟩ := ray_exists_H2_on_Ioo hu r hR
    refine ⟨y, fun x hx ↦ ?_, hd, fun s hsm t htm ↦ ?_⟩
    · rw [restrict_Ioo_eq_restrict_Icc] at hv
      exact Measure.eqOn_Icc_of_ae_eq volume hR.ne hv
        (TauCeti.Wkp.continuous_intervalVal hR y).continuousOn
        ((NoncompactGraphH1.continuousOn_rayRep u r).mono Icc_subset_Ici_self) hx
    · rw [← TauCeti.Wkp.integral_secondDeriv_eq_intervalDeriv_sub hR y hsm htm]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hs, volume.ae_ne 0,
        volume.ae_ne ((n : ℝ) + 1)] with τ hτ h0 h1 hmem
      have hτIcc : τ ∈ Icc 0 ((n : ℝ) + 1) := uIoc_subset_uIcc.trans (uIcc_subset_Icc hsm htm) hmem
      exact hτ ⟨lt_of_le_of_ne hτIcc.1 (Ne.symm h0), lt_of_le_of_ne hτIcc.2 h1⟩
  choose y hy_val hy_der hy_ftc using hy
  have hcompat : ∀ (m n : ℕ) {x : ℝ}, x ∈ Icc 0 (((min m n : ℕ) : ℝ) + 1) →
      TauCeti.Wkp.intervalDeriv (by positivity) (y m) x =
        TauCeti.Wkp.intervalDeriv (by positivity) (y n) x := fun m n x hx ↦ by
    have hm : ((min m n : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by gcongr; exact Nat.min_le_left m n
    have hn : ((min m n : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr; exact Nat.min_le_right m n
    have hR : (0 : ℝ) < ((min m n : ℕ) : ℝ) + 1 := by positivity
    have hae : TauCeti.Wkp.intervalDeriv (by positivity) (y m) =ᵐ[
        volume.restrict (Icc 0 (((min m n : ℕ) : ℝ) + 1))]
        TauCeti.Wkp.intervalDeriv (by positivity) (y n) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact Filter.EventuallyEq.trans
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hm) (hy_der m))
        (Filter.EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hn) (hy_der n)))
    exact Measure.eqOn_Icc_of_ae_eq volume hR.ne hae
      (TauCeti.Wkp.continuous_intervalDeriv _ (y m)).continuousOn
      (TauCeti.Wkp.continuous_intervalDeriv _ (y n)).continuousOn hx
  let d : ℝ → ℝ := fun x ↦ TauCeti.Wkp.intervalDeriv (by positivity) (y (Nat.floor (max x 0))) x
  have hd_eq : ∀ (n : ℕ) {x : ℝ}, x ∈ Icc 0 ((n : ℝ) + 1) →
      d x = TauCeti.Wkp.intervalDeriv (by positivity) (y n) x := fun n x hx ↦ by
    have hfl : x < ((Nat.floor (max x 0) : ℕ) : ℝ) + 1 := by
      rw [max_eq_left hx.1]; exact Nat.lt_floor_add_one x
    have hle : x ≤ ((min (Nat.floor (max x 0)) n : ℕ) : ℝ) + 1 := by
      rcases le_total (Nat.floor (max x 0)) n with h | h
      · rw [min_eq_left h]; exact hfl.le
      · rw [min_eq_right h]; exact hx.2
    exact hcompat (Nat.floor (max x 0)) n ⟨hx.1, hle⟩
  refine ⟨d, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt x
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hIcc : x ∈ Icc 0 ((n : ℝ) + 1) := ⟨hx, by linarith⟩
    have hsub := TauCeti.Wkp.hasDerivWithinAt_intervalVal hR (y n) hIcc
    have hnhds : 𝓝[Icc 0 ((n : ℝ) + 1)] x = 𝓝[Ici (0 : ℝ)] x := by
      rw [← Set.Ici_inter_Iic, Set.inter_comm]
      exact nhdsWithin_inter_of_mem
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : x < (n : ℝ) + 1)))
    have hsub' : HasDerivWithinAt (TauCeti.Wkp.intervalVal hR (y n)) (d x) (Ici 0) x := by
      rw [hd_eq n hIcc]; unfold HasDerivWithinAt at hsub ⊢; rwa [hnhds] at hsub
    refine hsub'.congr_of_eventuallyEq ?_ (hy_val n x hIcc).symm
    filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by linarith : x < n + 1))]
      with t ht
    exact (hy_val n t ⟨ht.1, ht.2.le⟩).symm
  · obtain ⟨n, hn⟩ := exists_nat_gt x
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hIcc : x ∈ Icc 0 ((n : ℝ) + 1) := ⟨hx, by linarith⟩
    have hc : ContinuousOn (fun τ ↦ lam * NoncompactGraphH1.rayRep u r τ)
        (Icc 0 ((n : ℝ) + 1)) :=
      ((NoncompactGraphH1.continuousOn_rayRep u r).mono Icc_subset_Ici_self).const_mul lam
    have : Fact (x ∈ Icc 0 ((n : ℝ) + 1)) := ⟨hIcc⟩
    have hint : IntervalIntegrable (fun τ ↦ lam * NoncompactGraphH1.rayRep u r τ) volume 0 x :=
      (hc.mono (Icc_subset_Icc_right hIcc.2)).intervalIntegrable_of_Icc hx
    have hprim : HasDerivWithinAt
        (fun t ↦ d 0 + ∫ τ in (0 : ℝ)..t, lam * NoncompactGraphH1.rayRep u r τ)
        (lam * NoncompactGraphH1.rayRep u r x) (Icc 0 ((n : ℝ) + 1)) x := by
      simpa using (intervalIntegral.integral_hasDerivWithinAt_right hint
        (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hIcc)).const_add (d 0)
    have hnhds : 𝓝[Icc 0 ((n : ℝ) + 1)] x = 𝓝[Ici (0 : ℝ)] x := by
      rw [← Set.Ici_inter_Iic, Set.inter_comm]
      exact nhdsWithin_inter_of_mem
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : x < (n : ℝ) + 1)))
    have hprim' : HasDerivWithinAt
        (fun t ↦ d 0 + ∫ τ in (0 : ℝ)..t, lam * NoncompactGraphH1.rayRep u r τ)
        (lam * NoncompactGraphH1.rayRep u r x) (Ici 0) x := by
      unfold HasDerivWithinAt at hprim ⊢; rwa [hnhds] at hprim
    refine hprim'.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (by linarith : x < n + 1))]
      with t ht
    have hftc := hy_ftc n 0 (left_mem_Icc.mpr hR.le) t ⟨ht.1, ht.2.le⟩
    rw [← hd_eq n (left_mem_Icc.mpr hR.le), ← hd_eq n ⟨ht.1, ht.2.le⟩] at hftc
    linarith
  · rw [show Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) ((n : ℝ) + 1) by
      ext x; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, hn.trans (lt_add_one _)⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩]
    refine (ae_restrict_iUnion_iff (fun n : ℕ ↦ Ioo (0 : ℝ) ((n : ℝ) + 1)) _).2 fun n ↦ ?_
    filter_upwards [hy_der n, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hd_eq n (Ioo_subset_Icc_self hmem), hx]

/-- **Ray exponential tail law (`0 ≤ lam`)**: every weak core Schrödinger solution satisfies
`rayRep u r x = vertexVal u (G.rayOrigin r) * Real.exp (-Real.sqrt lam * x)` for all `x ≥ 0`. -/
theorem rayRep_eq_vertexVal_mul_exp [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} (hlam : 0 ≤ lam) {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u) (r : Ray) {x : ℝ} (hx : 0 ≤ x) :
    NoncompactGraphH1.rayRep u r x =
      NoncompactGraphH1.vertexVal u (G.rayOrigin r) * Real.exp (-Real.sqrt lam * x) := by
  obtain ⟨d, hu_deriv, hd_deriv, -⟩ := ray_exists_global_c1_ode hu r
  have h0_val : NoncompactGraphH1.rayRep u r 0 = NoncompactGraphH1.vertexVal u (G.rayOrigin r) :=
    NoncompactGraphH1.rayRep_at_zero u r
  have hlim : Tendsto (NoncompactGraphH1.rayRep u r) atTop (𝓝 0) :=
    TauCeti.W1p.tendsto_halfLineEval_atTop (u.1 (.inr r))
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hd_const : ∀ t ≥ 0, d t = d 0 := fun t ht ↦
      is_const_on_Ici_of_hasDerivWithinAt_zero
        (fun s hs ↦ by simpa [zero_mul] using hd_deriv s hs) ht
    have hlin : ∀ t ≥ 0, NoncompactGraphH1.rayRep u r t =
        NoncompactGraphH1.rayRep u r 0 + d 0 * t := fun t ht ↦ by
      have hc := is_const_on_Ici_of_hasDerivWithinAt_zero (f := fun z ↦
          NoncompactGraphH1.rayRep u r z - d 0 * z)
        (fun s hs ↦ ((hu_deriv s hs).sub
          (((hasDerivAt_id s).const_mul (d 0)).hasDerivWithinAt)).congr_deriv (by
            rw [hd_const s hs]; ring)) ht
      simp only [mul_zero, sub_zero] at hc; linarith
    have hd0 : d 0 = 0 := by
      by_contra hne
      have hdiv : Tendsto (fun t : ℝ ↦ NoncompactGraphH1.rayRep u r t / t) atTop (𝓝 0) := by
        simpa using hlim.div_atTop tendsto_id
      have hdiv2 : Tendsto (fun t : ℝ ↦ NoncompactGraphH1.rayRep u r t / t) atTop (𝓝 (d 0)) := by
        have hlim' : Tendsto (fun t : ℝ ↦ NoncompactGraphH1.rayRep u r 0 / t + d 0)
            atTop (𝓝 (0 + d 0)) :=
          (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
        rw [zero_add] at hlim'
        refine hlim'.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [hlin t ht.le]; field_simp [ht.ne']
      exact hne (tendsto_nhds_unique hdiv2 hdiv)
    have hr0 : NoncompactGraphH1.rayRep u r 0 = 0 := by
      have hconst : Tendsto (NoncompactGraphH1.rayRep u r) atTop
          (𝓝 (NoncompactGraphH1.rayRep u r 0)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [hlin t ht, hd0, zero_mul, add_zero])
      exact tendsto_nhds_unique hconst hlim
    rw [hlin x hx, hd0, hr0, ← h0_val, hr0]; simp
  · set ω := Real.sqrt lam
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
    have hω_sq : ω * ω = lam := Real.mul_self_sqrt hlam_pos.le
    let F : ℝ → ℝ := fun t ↦ Real.exp (-ω * t) * (d t + ω * NoncompactGraphH1.rayRep u r t)
    have hF_const : ∀ t ≥ 0, F t = F 0 := fun t ht ↦
      is_const_on_Ici_of_hasDerivWithinAt_zero (fun s hs ↦ by
        have hexp : HasDerivWithinAt (fun z ↦ Real.exp (-ω * z))
            (-ω * Real.exp (-ω * s)) (Ici 0) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-ω)).exp).hasDerivWithinAt
        have hsum : HasDerivWithinAt (fun z ↦ d z + ω * NoncompactGraphH1.rayRep u r z)
            (lam * NoncompactGraphH1.rayRep u r s + ω * d s) (Ici 0) s :=
          (hd_deriv s hs).add ((hu_deriv s hs).const_mul ω)
        exact (hexp.mul hsum).congr_deriv (by rw [← hω_sq]; ring)) ht
    set C := d 0 + ω * NoncompactGraphH1.rayRep u r 0
    have hsum_eq : ∀ t ≥ 0, d t + ω * NoncompactGraphH1.rayRep u r t = C * Real.exp (ω * t) := by
      intro t ht
      have h1 : Real.exp (-ω * t) * (d t + ω * NoncompactGraphH1.rayRep u r t) = C := by
        simpa [F, C] using hF_const t ht
      have h2 := congrArg (Real.exp (ω * t) * ·) h1
      rw [← mul_assoc, ← Real.exp_add, show ω * t + -ω * t = 0 by ring, Real.exp_zero,
        one_mul] at h2
      rw [h2]; ring
    let H : ℝ → ℝ := fun t ↦ Real.exp (ω * t) * NoncompactGraphH1.rayRep u r t -
      C / (2 * ω) * Real.exp (2 * ω * t)
    have hH_const : ∀ t ≥ 0, H t = H 0 := fun t ht ↦
      is_const_on_Ici_of_hasDerivWithinAt_zero (fun s hs ↦ by
        have h1 : HasDerivWithinAt (fun z ↦ Real.exp (ω * z)) (ω * Real.exp (ω * s)) (Ici 0) s := by
          simpa [mul_comm] using (((hasDerivAt_id s).const_mul ω).exp).hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun z ↦ C / (2 * ω) * Real.exp (2 * ω * z))
            (C * Real.exp (2 * ω * s)) (Ici 0) s := by
          have ha : HasDerivAt (fun z ↦ Real.exp (2 * ω * z)) (2 * ω * Real.exp (2 * ω * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * ω)).exp
          exact (ha.const_mul (C / (2 * ω))).hasDerivWithinAt.congr_deriv
            (by field_simp [hω_pos.ne'])
        refine ((h1.mul (hu_deriv s hs)).sub h2).congr_deriv ?_
        have hmul : Real.exp (ω * s) * (d s + ω * NoncompactGraphH1.rayRep u r s) =
            C * Real.exp (2 * ω * s) := by
          rw [hsum_eq s hs, show Real.exp (ω * s) * (C * Real.exp (ω * s)) =
            C * (Real.exp (ω * s) * Real.exp (ω * s)) by ring, ← Real.exp_add,
            show ω * s + ω * s = 2 * ω * s by ring]
        linarith) ht
    have hform : ∀ t ≥ 0, NoncompactGraphH1.rayRep u r t =
        (NoncompactGraphH1.rayRep u r 0 - C / (2 * ω)) * Real.exp (-ω * t) +
          C / (2 * ω) * Real.exp (ω * t) := fun t ht ↦ by
      have h1 : Real.exp (ω * t) * NoncompactGraphH1.rayRep u r t -
          C / (2 * ω) * Real.exp (2 * ω * t) = NoncompactGraphH1.rayRep u r 0 - C / (2 * ω) := by
        simpa [H] using hH_const t ht
      have h2 : Real.exp (ω * t) * NoncompactGraphH1.rayRep u r t =
          (NoncompactGraphH1.rayRep u r 0 - C / (2 * ω)) + C / (2 * ω) * Real.exp (2 * ω * t) := by
        linarith
      have h3 := congrArg (Real.exp (-ω * t) * ·) h2
      rw [← mul_assoc, ← Real.exp_add, show -ω * t + ω * t = 0 by ring, Real.exp_zero, one_mul,
        mul_add, show Real.exp (-ω * t) * (C / (2 * ω) * Real.exp (2 * ω * t)) =
          C / (2 * ω) * (Real.exp (-ω * t) * Real.exp (2 * ω * t)) by ring,
        ← Real.exp_add, show -ω * t + 2 * ω * t = ω * t by ring] at h3
      rw [h3]; ring
    have hC0 : C = 0 := by
      by_contra hCne
      have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (ω * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hω_pos)
      have hdiv0 : Tendsto (fun t : ℝ ↦ NoncompactGraphH1.rayRep u r t / Real.exp (ω * t))
          atTop (𝓝 0) := hlim.div_atTop hexp_top
      have hdivC : Tendsto (fun t : ℝ ↦ NoncompactGraphH1.rayRep u r t / Real.exp (ω * t))
          atTop (𝓝 (C / (2 * ω))) := by
        have hneg0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * ω * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
        refine (show Tendsto (fun t : ℝ ↦ (NoncompactGraphH1.rayRep u r 0 - C / (2 * ω)) *
            Real.exp (-2 * ω * t) + C / (2 * ω)) atTop (𝓝 (C / (2 * ω))) by
          simpa using (hneg0.const_mul _).add tendsto_const_nhds).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [hform t ht]
        have hexp : ∀ a b : ℝ,
            (a * Real.exp (-ω * t) + b * Real.exp (ω * t)) / Real.exp (ω * t) =
              a * Real.exp (-2 * ω * t) + b := fun a b ↦ by
          rw [add_div, mul_div_assoc, mul_div_assoc, div_self (Real.exp_ne_zero _), mul_one,
            ← Real.exp_sub, show -ω * t - ω * t = -2 * ω * t by ring]
        exact (hexp _ _).symm
      have heq0 : C / (2 * ω) = 0 := tendsto_nhds_unique hdivC hdiv0
      exact hCne ((div_eq_zero_iff.mp heq0).resolve_right (by positivity))
    rw [hform x hx, hC0, zero_div, sub_zero, zero_mul, add_zero, h0_val]

/-- At $\lambda = 0$, every weak core Schrödinger solution vanishes identically on every ray. -/
theorem rayRep_eq_zero_of_lam_eq_zero [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f 0 u) (r : Ray) {x : ℝ} (hx : 0 ≤ x) :
    NoncompactGraphH1.rayRep u r x = 0 := by
  have hconst : ∀ t ≥ 0, NoncompactGraphH1.rayRep u r t =
      NoncompactGraphH1.vertexVal u (G.rayOrigin r) := fun t ht ↦ by
    simpa [Real.sqrt_zero] using rayRep_eq_vertexVal_mul_exp le_rfl hu r ht
  have hv0 : NoncompactGraphH1.vertexVal u (G.rayOrigin r) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                                     exact (hconst t ht).symm))
      (TauCeti.W1p.tendsto_halfLineEval_atTop (u.1 (.inr r)))
  rw [hconst x hx, hv0]

/-- Classical differentiability of `rayRep u r` within `[0, ∞)` with explicit exponential slope
`-√lam * u(orig r) * exp (-√lam * x)` for `lam ≥ 0`. -/
theorem hasDerivWithinAt_rayRep [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} (hlam : 0 ≤ lam) {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u) (r : Ray) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (NoncompactGraphH1.rayRep u r)
      (-Real.sqrt lam * NoncompactGraphH1.vertexVal u (G.rayOrigin r) *
        Real.exp (-Real.sqrt lam * x)) (Ici 0) x := by
  have hd : HasDerivAt
      (fun t ↦ NoncompactGraphH1.vertexVal u (G.rayOrigin r) * Real.exp (-Real.sqrt lam * t))
      (-Real.sqrt lam * NoncompactGraphH1.vertexVal u (G.rayOrigin r) *
        Real.exp (-Real.sqrt lam * x)) x := by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-Real.sqrt lam * t))
        (-Real.sqrt lam * Real.exp (-Real.sqrt lam * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-Real.sqrt lam)).exp
    exact (h1.const_mul (NoncompactGraphH1.vertexVal u (G.rayOrigin r))).congr_deriv (by ring)
  exact hd.hasDerivWithinAt.congr (fun t ht ↦ rayRep_eq_vertexVal_mul_exp hlam hu r ht)
    (rayRep_eq_vertexVal_mul_exp hlam hu r hx)

private lemma ray_energy_eq_boundary [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} (hlam : 0 ≤ lam) {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u) (r : Ray) (w : G.NoncompactGraphH1) :
    (∫ x in Ioi (0 : ℝ),
        NoncompactGraphH1.toDerivL2 u (.inr r) x * NoncompactGraphH1.toDerivL2 w (.inr r) x) +
      lam * (∫ x in Ioi (0 : ℝ),
        NoncompactGraphH1.toL2 u (.inr r) x * NoncompactGraphH1.toL2 w (.inr r) x) =
      Real.sqrt lam * NoncompactGraphH1.vertexVal u (G.rayOrigin r) *
        NoncompactGraphH1.vertexVal w (G.rayOrigin r) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hu0 : u.1 (.inr r) = 0 := TauCeti.W1p.halfLineEval_injective (funext fun x ↦ by
      rw [TauCeti.W1p.halfLineEval_zero]
      by_cases hx : 0 ≤ x
      · exact rayRep_eq_zero_of_lam_eq_zero hu r hx
      · exact TauCeti.W1p.halfLineEval_of_neg (u.1 (.inr r)) (not_le.mp hx))
    have hd0 : NoncompactGraphH1.toDerivL2 u (.inr r) = 0 := by
      rw [NoncompactGraphH1.toDerivL2_apply_ray, hu0, ← TauCeti.W1p.gradientL_apply, map_zero]
    rw [hd0, zero_mul, add_zero, Real.sqrt_zero, zero_mul, zero_mul]
    rw [MeasureTheory.integral_congr_ae
      ((Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ)))).mono fun x hx ↦ by
        change (0 : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) x * _ = (0 : ℝ)
        rw [hx, Pi.zero_apply, zero_mul]),
      MeasureTheory.integral_zero]
  · set ω := Real.sqrt lam
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hlam_pos
    have hω_sq : ω * ω = lam := Real.mul_self_sqrt hlam_pos.le
    set c := NoncompactGraphH1.vertexVal u (G.rayOrigin r)
    let g : ℝ → ℝ := fun x ↦ -ω * c * Real.exp (-ω * x)
    let g' : ℝ → ℝ := fun x ↦ lam * c * Real.exp (-ω * x)
    have hexp_lp : MemLp (fun x ↦ Real.exp (-ω * x)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      have hsq : (fun x : ℝ ↦ (Real.exp (-ω * x)) ^ 2) = fun x ↦ Real.exp (-(2 * ω) * x) := by
        ext x; rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]; exact integrableOn_exp_mul_Ioi (by linarith) 0
    have hg_ftc : ∀ a b, 0 ≤ a → a ≤ b → g b - g a = ∫ t in a..b, g' t := fun a b _ _ ↦ by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun t _ ↦ ?_)
        ((by fun_prop : Continuous g').intervalIntegrable a b)
      have h1 : HasDerivAt (fun z ↦ Real.exp (-ω * z)) (-ω * Real.exp (-ω * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-ω)).exp
      exact (h1.const_mul (-ω * c)).congr_deriv (by dsimp only [g']; rw [← hω_sq]; ring)
    have hibp := TauCeti.W1p.integral_mul_gradient_of_halfLineFTC
      (by fun_prop : Continuous g).continuousOn (hexp_lp.const_mul (-ω * c))
      (hexp_lp.const_mul (lam * c)) hg_ftc (w.1 (.inr r))
    have hgrad_ae : (NoncompactGraphH1.toDerivL2 u (.inr r) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioi (0 : ℝ))] g := by
      obtain ⟨d, hu_deriv, -, hd_ae⟩ := ray_exists_global_c1_ode hu r
      refine hd_ae.symm.trans ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
      have h1 := (hu_deriv x hx.le).derivWithin (uniqueDiffOn_Ici 0 x hx.le)
      have h2 := (hasDerivWithinAt_rayRep hlam hu r hx.le).derivWithin (uniqueDiffOn_Ici 0 x hx.le)
      exact h1.symm.trans h2
    have h1 : (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u (.inr r) x *
        NoncompactGraphH1.toDerivL2 w (.inr r) x) =
        ∫ x in Ioi (0 : ℝ), g x * (TauCeti.W1p.gradient (w.1 (.inr r)) : ℝ → ℝ) x :=
      MeasureTheory.integral_congr_ae (hgrad_ae.mono fun x hx ↦ by
        dsimp only; rw [hx, NoncompactGraphH1.toDerivL2_apply_ray])
    have h2 : lam * (∫ x in Ioi (0 : ℝ),
        NoncompactGraphH1.toL2 u (.inr r) x * NoncompactGraphH1.toL2 w (.inr r) x) =
        ∫ x in Ioi (0 : ℝ), g' x * TauCeti.W1p.halfLineEval (w.1 (.inr r)) x := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [NoncompactGraphH1.toL2_ray_ae_eq u r, NoncompactGraphH1.toL2_ray_ae_eq w r,
        ae_restrict_mem measurableSet_Ioi] with x hux hwx hx
      rw [hux, hwx, rayRep_eq_vertexVal_mul_exp hlam hu r hx.le, NoncompactGraphH1.rayRep_def]
      dsimp only [g', c, ω]; ring
    rw [h1, hibp, h2]
    have hg0 : g 0 = -ω * c := by simp [g]
    have hw0 : TauCeti.W1p.halfLineEval (w.1 (.inr r)) 0 =
        NoncompactGraphH1.vertexVal w (G.rayOrigin r) := NoncompactGraphH1.rayRep_at_zero w r
    rw [hg0, hw0]; ring

private noncomputable def extendCoreFormToNoncompact {G : MetricGraph V BEdge Ray}
    (w₀ : G.boundedCore.FormDomain ∅) : G.NoncompactGraphH1 :=
  ⟨WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
    | .inl e => w₀.1 e
    | .inr r => FormDomain.vertexVal w₀ (G.rayOrigin r) • TauCeti.W1p.halfLineExp, by
    rw [mem_noncompactH1Submodule_iff]; intro v h₁ h₂
    have htr : ∀ (h : G.IncidHalfEdge v), G.noncompactHalfEdgeTraceL h
        (WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
          | .inl e => w₀.1 e
          | .inr r => FormDomain.vertexVal w₀ (G.rayOrigin r) • TauCeti.W1p.halfLineExp) =
        FormDomain.vertexVal w₀ v := by
      rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨r, hr⟩)
      · have he' : G.boundedCore.src e = v := he
        rw [noncompactHalfEdgeTraceL_outEdge,
          FormDomain.vertexVal_eq_halfEdgeTraceL w₀ (.outEdge e he'),
          halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        exact (congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f _) <|
          (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
            TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (w₀.1 e)).symm
      · have he' : G.boundedCore.tgt e = v := he
        rw [noncompactHalfEdgeTraceL_inEdge,
          FormDomain.vertexVal_eq_halfEdgeTraceL w₀ (.inEdge e he'),
          halfEdgeTraceL_inEdge, edgeH1RepMap_def]
        exact (congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f _) <|
          (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
            TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (w₀.1 e)).symm
      · rw [noncompactHalfEdgeTraceL_ray]
        change TauCeti.W1p.halfLineEval
          (FormDomain.vertexVal w₀ (G.rayOrigin r) • TauCeti.W1p.halfLineExp) 0 = _
        rw [TauCeti.W1p.halfLineEval_smul, TauCeti.W1p.halfLineEval_halfLineExp_zero, mul_one, hr]
    rw [htr h₁, htr h₂]⟩

private lemma vertexVal_extendCoreFormToNoncompact {G : MetricGraph V BEdge Ray}
    (w₀ : G.boundedCore.FormDomain ∅) (r : Ray) :
    NoncompactGraphH1.vertexVal (extendCoreFormToNoncompact w₀) (G.rayOrigin r) =
      FormDomain.vertexVal w₀ (G.rayOrigin r) := by
  rw [NoncompactGraphH1.vertexVal_eq_noncompactHalfEdgeTraceL _ (.ray r rfl),
    noncompactHalfEdgeTraceL_ray]
  change TauCeti.W1p.halfLineEval
    (FormDomain.vertexVal w₀ (G.rayOrigin r) • TauCeti.W1p.halfLineExp) 0 = _
  rw [TauCeti.W1p.halfLineEval_smul, TauCeti.W1p.halfLineEval_halfLineExp_zero, mul_one]

private lemma edgeRep_extendCoreFormToNoncompact {G : MetricGraph V BEdge Ray}
    (w₀ : G.boundedCore.FormDomain ∅) (e : BEdge) (x : ℝ) :
    NoncompactGraphH1.edgeRep (extendCoreFormToNoncompact w₀) e x = FormDomain.edgeRep w₀ e x := by
  rw [NoncompactGraphH1.edgeRep_def, NoncompactGraphH1.edgeRepMap_apply,
    FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
  exact (congrArg (fun g : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ g _) <|
    (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (w₀.1 e)).symm

private lemma core_qLam_sum_eq
    [Fintype BEdge] {G : MetricGraph V BEdge Ray}
    (q : G.boundedCore.GraphL2) (lam : ℝ) (u : G.NoncompactGraphH1)
    (w₀ : G.boundedCore.FormDomain ∅) :
    let c1 : G.boundedCore.GraphL2 :=
      G.boundedCore.graphL2OfContinuousOn (f := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ continuousOn_const)
    let qLam : G.boundedCore.GraphL2 := q + lam • c1
    let w : G.NoncompactGraphH1 := extendCoreFormToNoncompact w₀
    (∑ e : BEdge, ∫ x in Ioo 0 (G.boundedCore.edgeLen e),
        qLam e x * FormDomain.edgeRep (NoncompactGraphH1.toCoreFormDomain u) e x *
          FormDomain.edgeRep w₀ e x) =
      lam * (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        NoncompactGraphH1.toL2 u (.inl e) x * NoncompactGraphH1.toL2 w (.inl e) x) +
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        q e x * NoncompactGraphH1.edgeRep u e x * NoncompactGraphH1.edgeRep w e x := by
  intro c1 qLam w
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hi1 : IntegrableOn (fun x ↦ lam * (NoncompactGraphH1.toL2 u (.inl e) x *
      NoncompactGraphH1.toL2 w (.inl e) x)) (Ioo 0 (G.edgeLen e)) volume :=
    ((Lp.memLp (NoncompactGraphH1.toL2 u (.inl e))).integrable_mul
      (Lp.memLp (NoncompactGraphH1.toL2 w (.inl e)))).const_mul lam
  have hi2 : IntegrableOn (fun x ↦ q e x * NoncompactGraphH1.edgeRep u e x *
      NoncompactGraphH1.edgeRep w e x) (Ioo 0 (G.edgeLen e)) volume := by
    have hbase := integrableOn_mul_edgeRep_mul_edgeRep q (NoncompactGraphH1.toCoreFormDomain u)
      w₀ e
    have hcongr : (fun x ↦ q e x * FormDomain.edgeRep (NoncompactGraphH1.toCoreFormDomain u) e x *
        FormDomain.edgeRep w₀ e x) =
        fun x ↦ q e x * NoncompactGraphH1.edgeRep u e x * NoncompactGraphH1.edgeRep w e x :=
      funext fun x ↦ by
        rw [NoncompactGraphH1.edgeRep_toCoreFormDomain, edgeRep_extendCoreFormToNoncompact]
    rw [hcongr] at hbase
    rw [← G.boundedCore_edgeLen e]
    exact hbase
  rw [← MeasureTheory.integral_const_mul, ← integral_add hi1 hi2]
  refine MeasureTheory.integral_congr_ae ?_
  have hqae : (qLam e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      fun x ↦ q e x + lam := by
    filter_upwards [Lp.coeFn_add (q e) (lam • c1 e), Lp.coeFn_smul lam (c1 e),
      G.boundedCore.graphL2OfContinuousOn_ae_eq (f := fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ continuousOn_const) e] with x hadd hsmul h1
    dsimp only [qLam]
    rw [PiLp.add_apply, PiLp.smul_apply, hadd, Pi.add_apply,
      hsmul, Pi.smul_apply, smul_eq_mul, h1, mul_one]
  filter_upwards [hqae, NoncompactGraphH1.toL2_edge_ae_eq u e,
    NoncompactGraphH1.toL2_edge_ae_eq w e] with x hqx hux hwx
  rw [hqx, hux, hwx, NoncompactGraphH1.edgeRep_toCoreFormDomain,
    edgeRep_extendCoreFormToNoncompact]; ring

private lemma core_schrodingerForm_eq_inner_of_isWeakCoreSchrodingerSolution
    [Finite V] [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} (hlam : 0 ≤ lam) {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u)
    (w₀ : G.boundedCore.FormDomain ∅) :
    let α : V → ℝ := fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam
    let qLam : G.boundedCore.GraphL2 :=
      q + lam • G.boundedCore.graphL2OfContinuousOn (f := fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ continuousOn_const)
    G.boundedCore.schrodingerForm ∅ α qLam (NoncompactGraphH1.toCoreFormDomain u) w₀ =
      ⟪f, FormDomain.toL2 w₀⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite V
  let α : V → ℝ := fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam
  let c1 : G.boundedCore.GraphL2 :=
    G.boundedCore.graphL2OfContinuousOn (f := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ continuousOn_const)
  let qLam : G.boundedCore.GraphL2 := q + lam • c1
  let w : G.NoncompactGraphH1 := extendCoreFormToNoncompact w₀
  have htest := hu w
  rw [NoncompactGraphH1.inner_toDerivL2_eq_sum, NoncompactGraphH1.inner_toL2_eq_sum] at htest
  have hray_sum :
      (∑ r : Ray, ∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u (.inr r) x *
          NoncompactGraphH1.toDerivL2 w (.inr r) x) +
      lam * (∑ r : Ray, ∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toL2 u (.inr r) x *
          NoncompactGraphH1.toL2 w (.inr r) x) =
      ∑ v : V, α v * FormDomain.vertexVal (NoncompactGraphH1.toCoreFormDomain u) v *
        FormDomain.vertexVal w₀ v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ r : Ray,
        (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u (.inr r) x *
            NoncompactGraphH1.toDerivL2 w (.inr r) x) +
          lam * (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toL2 u (.inr r) x *
            NoncompactGraphH1.toL2 w (.inr r) x) =
        Real.sqrt lam * FormDomain.vertexVal (NoncompactGraphH1.toCoreFormDomain u)
          (G.rayOrigin r) * FormDomain.vertexVal w₀ (G.rayOrigin r) := fun r ↦ by
      rw [ray_energy_eq_boundary hlam hu r w, vertexVal_extendCoreFormToNoncompact w₀ r]
      by_cases hne : Nonempty (G.boundedCore.IncidHalfEdge (G.rayOrigin r))
      · rw [NoncompactGraphH1.vertexVal_toCoreFormDomain_of_nonempty u hne]
      · have hw0_zero : FormDomain.vertexVal w₀ (G.rayOrigin r) = 0 := by
          rw [FormDomain.vertexVal_def]
          exact congrArg (fun L : G.boundedCore.FormDomain ∅ →L[ℝ] ℝ ↦ L w₀)
            (dite_eq_right_of_eq_false (eq_false hne))
        simp [hw0_zero]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := G.rayOrigin) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2],
      Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun r : Ray ↦ G.rayOrigin r = v).card = G.rayCountAt v := by
      rw [rayCountAt_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard]; dsimp only [α]; ring
  have hderiv_core : ⟪FormDomain.toDerivL2 (NoncompactGraphH1.toCoreFormDomain u),
      FormDomain.toDerivL2 w₀⟫_ℝ =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), NoncompactGraphH1.toDerivL2 u (.inl e) x *
        NoncompactGraphH1.toDerivL2 w (.inl e) x := by
    rw [G.boundedCore.inner_graphL2_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ MeasureTheory.integral_congr_ae (Eventually.of_forall
      fun _ ↦ by rw [NoncompactGraphH1.toDerivL2_toCoreFormDomain]; rfl)
  have hf_rhs : ⟪f, FormDomain.toL2 w₀⟫_ℝ =
      ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f e x * NoncompactGraphH1.edgeRep w e x := by
    rw [G.boundedCore.inner_graphL2_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ MeasureTheory.integral_congr_ae ?_
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep w₀ e] with x hx
    rw [hx, edgeRep_extendCoreFormToNoncompact]
  have hfilt : (Finset.univ.filter fun v : V ↦ v ∉ (∅ : Set V)) = Finset.univ := by
    ext v; simp
  change G.boundedCore.schrodingerForm ∅ α qLam (NoncompactGraphH1.toCoreFormDomain u) w₀ =
    ⟪f, FormDomain.toL2 w₀⟫_ℝ
  rw [G.boundedCore.schrodingerForm_apply ∅ α qLam,
    Finset.sum_congr hfilt (fun _ _ ↦ rfl),
    hderiv_core, core_qLam_sum_eq q lam u w₀, hf_rhs, ← hray_sum]
  rw [show ∀ a b c d e : ℝ, (a + (lam * c + e)) + (b + lam * d) = (a + b) + lam * (c + d) + e
    from fun _ _ _ _ _ ↦ by ring]
  exact htest

/-- **Core $W^{2,2}$ elliptic regularity for noncompact weak Schrödinger solutions (`lam ≥ 0`)**:
every weak solution `u : G.NoncompactGraphH1` lifts uniquely to a core operator-domain element
`U : G.boundedCore.OperatorDomain ∅ (fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam)` solving
`-U_e'' + (q_e + lam) U_e = f_e` a.e. on every bounded edge `e`. -/
theorem existsUnique_coreOperatorDomain_of_isWeakCoreSchrodingerSolution
    [Finite V] [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    {q f : G.boundedCore.GraphL2} {lam : ℝ} (hlam : 0 ≤ lam) {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution q f lam u) :
    let α : V → ℝ := fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam
    let qLam : G.boundedCore.GraphL2 :=
      q + lam • G.boundedCore.graphL2OfContinuousOn (f := fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ continuousOn_const)
    ∃! U : G.boundedCore.OperatorDomain ∅ α,
      OperatorDomain.toFormDomain U = NoncompactGraphH1.toCoreFormDomain u ∧
      OperatorDomain.schrodingerAction qLam U = f ∧
      ∀ e : BEdge,
        (fun x ↦ -edgeH2SecondDeriv U.1 e x + (q e x + lam) * NoncompactGraphH1.edgeRep u e x) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen e))] f e := by
  let α : V → ℝ := fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam
  let c1 : G.boundedCore.GraphL2 :=
    G.boundedCore.graphL2OfContinuousOn (f := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ continuousOn_const)
  let qLam : G.boundedCore.GraphL2 := q + lam • c1
  obtain ⟨U, ⟨hUf, hUa⟩, huniq⟩ :=
    G.boundedCore.existsUnique_operatorDomain_of_schrodingerForm_eq_inner ∅ α qLam f
      (core_schrodingerForm_eq_inner_of_isWeakCoreSchrodingerSolution hlam hu)
  refine ⟨U, ⟨hUf, hUa, fun e ↦ ?_⟩, fun U' ⟨hU'f, hU'a, _⟩ ↦ huniq U' ⟨hU'f, hU'a⟩⟩
  have h1 := OperatorDomain.schrodingerAction_ae_eq qLam U e
  rw [hUa] at h1
  filter_upwards [h1.symm, Lp.coeFn_add (q e) (lam • c1 e), Lp.coeFn_smul lam (c1 e),
    G.boundedCore.graphL2OfContinuousOn_ae_eq (f := fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ continuousOn_const) e] with x hact hadd hsmul hc1
  rw [← hact, OperatorDomain.edgeH2Val_eq_edgeRep, hUf,
    NoncompactGraphH1.edgeRep_toCoreFormDomain]
  have hqe : qLam e x = q e x + lam := by
    dsimp only [qLam]
    rw [PiLp.add_apply, PiLp.smul_apply, hadd, Pi.add_apply,
      hsmul, Pi.smul_apply, smul_eq_mul, hc1, mul_one]
  rw [hqe]

/-- **Full noncompact Kirchhoff vertex law**: at every vertex `v : V` (including vertices with no
incident bounded edges), the sum of outward normal derivatives across all bounded half-edges and
attached rays vanishes identically. -/
theorem sum_noncompactNormalDeriv_eq_zero [Fintype BEdge] [Fintype Ray]
    {G : MetricGraph V BEdge Ray} {q f : G.boundedCore.GraphL2} {lam : ℝ} (hlam : 0 ≤ lam)
    {u : G.NoncompactGraphH1} (hu : G.IsWeakCoreSchrodingerSolution q f lam u)
    {U : G.boundedCore.OperatorDomain ∅ (fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam)}
    (hU : OperatorDomain.toFormDomain U = NoncompactGraphH1.toCoreFormDomain u)
    (v : V) [Fintype (G.IncidHalfEdge v)] :
    ∑ h : G.IncidHalfEdge v, noncompactNormalDeriv U u lam h = 0 := by
  classical
  let _ : Fintype (G.boundedCore.IncidHalfEdge v) := Fintype.ofFinite _
  have hsplit : (∑ h : G.IncidHalfEdge v, noncompactNormalDeriv U u lam h) =
      (∑ h : G.boundedCore.IncidHalfEdge v, G.boundedCore.halfEdgeNormalDerivL h U.1) -
        (G.rayCountAt v : ℝ) * Real.sqrt lam * NoncompactGraphH1.vertexVal u v := by
    rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm, Fintype.sum_sum_type,
      Fintype.sum_sum_type, ← Equiv.sum_comp (G.boundedCore.incidHalfEdgeEquivSum v).symm,
      Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun x : {r : Empty // G.boundedCore.rayOrigin r = v} ↦ fun _ ↦ x.1.elim,
      add_zero]
    have h1 : (∑ x : {e : BEdge // G.src e = v},
        noncompactNormalDeriv U u lam ((G.incidHalfEdgeEquivSum v).symm (.inl x))) =
        ∑ x : {e : BEdge // G.boundedCore.src e = v},
          G.boundedCore.halfEdgeNormalDerivL
            ((G.boundedCore.incidHalfEdgeEquivSum v).symm (.inl x)) U.1 := by
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun e ↦ by simp only [boundedCore_src]) _ _ fun x ↦ ?_
      rw [incidHalfEdgeEquivSum_symm_inl, incidHalfEdgeEquivSum_symm_inl,
        noncompactNormalDeriv_outEdge, halfEdgeNormalDerivL_outEdge]; rfl
    have h2 : (∑ x : {e : BEdge // G.tgt e = v},
        noncompactNormalDeriv U u lam ((G.incidHalfEdgeEquivSum v).symm (.inr (.inl x)))) =
        ∑ x : {e : BEdge // G.boundedCore.tgt e = v},
          G.boundedCore.halfEdgeNormalDerivL
            ((G.boundedCore.incidHalfEdgeEquivSum v).symm (.inr (.inl x))) U.1 := by
      refine Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun e ↦ by simp only [boundedCore_tgt]) _ _ fun x ↦ ?_
      rw [incidHalfEdgeEquivSum_symm_inr_inl, incidHalfEdgeEquivSum_symm_inr_inl,
        noncompactNormalDeriv_inEdge, halfEdgeNormalDerivL_inEdge]; rfl
    have h3 : (∑ x : {r : Ray // G.rayOrigin r = v},
        noncompactNormalDeriv U u lam ((G.incidHalfEdgeEquivSum v).symm (.inr (.inr x)))) =
        -((G.rayCountAt v : ℝ) * Real.sqrt lam * NoncompactGraphH1.vertexVal u v) := by
      simp only [incidHalfEdgeEquivSum_symm_inr_inr, noncompactNormalDeriv_ray,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rayCountAt_def,
        Nat.card_eq_fintype_card]; ring
    rw [h1, h2, h3]; ring
  rw [hsplit, OperatorDomain.sum_halfEdgeNormalDerivL_eq U (notMem_empty v), hU]
  by_cases hne : Nonempty (G.boundedCore.IncidHalfEdge v)
  · rw [NoncompactGraphH1.vertexVal_toCoreFormDomain_of_nonempty u hne]; ring
  · have hcore0 : FormDomain.vertexVal (NoncompactGraphH1.toCoreFormDomain u) v = 0 := by
      rw [FormDomain.vertexVal_def]
      exact congrArg (fun L : G.boundedCore.FormDomain ∅ →L[ℝ] ℝ ↦
          L (NoncompactGraphH1.toCoreFormDomain u))
        (dite_eq_right_of_eq_false (eq_false hne))
    rw [hcore0, mul_zero, zero_sub, neg_eq_zero]
    let w : G.NoncompactGraphH1 :=
      ⟨WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
        | .inl _ => 0
        | .inr r => if G.rayOrigin r = v then TauCeti.W1p.halfLineExp else 0, by
        rw [mem_noncompactH1Submodule_iff]; intro v' h₁ h₂
        have htr : ∀ (h : G.IncidHalfEdge v'), G.noncompactHalfEdgeTraceL h
            (WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
              | .inl _ => 0
              | .inr r => if G.rayOrigin r = v then TauCeti.W1p.halfLineExp else 0) =
            if v' = v then 1 else 0 := by
          rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨r, hr⟩)
          · have hv'ne : v' ≠ v := fun hEq ↦ hne ⟨.outEdge e (he.trans hEq)⟩
            rw [noncompactHalfEdgeTraceL_outEdge]; simp [hv'ne]
          · have hv'ne : v' ≠ v := fun hEq ↦ hne ⟨.inEdge e (he.trans hEq)⟩
            rw [noncompactHalfEdgeTraceL_inEdge]; simp [hv'ne]
          · rw [noncompactHalfEdgeTraceL_ray]
            by_cases hv' : v' = v
            · subst hv'; simp [hr]
            · have hr' : G.rayOrigin r ≠ v := hr.symm ▸ hv'
              simp [hv', hr']
        rw [htr h₁, htr h₂]⟩
    have htest := hu w
    rw [NoncompactGraphH1.inner_toDerivL2_eq_sum, NoncompactGraphH1.inner_toL2_eq_sum] at htest
    have hw_edge : ∀ e : BEdge, w.1 (.inl e) = 0 := fun _ ↦ rfl
    have hE_d : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        NoncompactGraphH1.toDerivL2 u (.inl e) x *
          NoncompactGraphH1.toDerivL2 w (.inl e) x) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        have h0 : NoncompactGraphH1.toDerivL2 w (.inl e) = 0 := by
          rw [NoncompactGraphH1.toDerivL2_apply_edge, hw_edge e, ← TauCeti.W1p.gradientL_apply,
            map_zero]
        rw [h0, MeasureTheory.integral_congr_ae
          ((Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))).mono fun x hx ↦ by
            change _ * (0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) x = (0 : ℝ)
            rw [hx, Pi.zero_apply, mul_zero]),
          MeasureTheory.integral_zero]
    have hE_l : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        NoncompactGraphH1.toL2 u (.inl e) x * NoncompactGraphH1.toL2 w (.inl e) x) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        have h0 : NoncompactGraphH1.toL2 w (.inl e) = 0 := by
          rw [NoncompactGraphH1.toL2_apply_edge, hw_edge e, ← TauCeti.W1p.valueL_apply, map_zero]
        rw [h0, MeasureTheory.integral_congr_ae
          ((Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))).mono fun x hx ↦ by
            change _ * (0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) x = (0 : ℝ)
            rw [hx, Pi.zero_apply, mul_zero]),
          MeasureTheory.integral_zero]
    have hE_rep : ∀ e : BEdge, ∀ x, NoncompactGraphH1.edgeRep w e x = 0 := fun e x ↦ by
      rw [NoncompactGraphH1.edgeRep_def, NoncompactGraphH1.edgeRepMap_apply, hw_edge e, map_zero,
        ContinuousMap.zero_apply]
    simp only [hE_d, hE_l, hE_rep, mul_zero, MeasureTheory.integral_zero, Finset.sum_const_zero,
      zero_add, add_zero] at htest
    rw [Finset.mul_sum, ← Finset.sum_add_distrib] at htest
    have hsum : (∑ r : Ray, ((∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u (.inr r) x *
          NoncompactGraphH1.toDerivL2 w (.inr r) x) +
        lam * (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toL2 u (.inr r) x *
          NoncompactGraphH1.toL2 w (.inr r) x))) =
        (G.rayCountAt v : ℝ) * Real.sqrt lam * NoncompactGraphH1.vertexVal u v := by
      have hterm : ∀ r : Ray,
          (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u (.inr r) x *
              NoncompactGraphH1.toDerivL2 w (.inr r) x) +
            lam * (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toL2 u (.inr r) x *
              NoncompactGraphH1.toL2 w (.inr r) x) =
          if G.rayOrigin r = v then Real.sqrt lam * NoncompactGraphH1.vertexVal u v else 0 :=
        fun r ↦ by
          rw [ray_energy_eq_boundary hlam hu r w,
            NoncompactGraphH1.vertexVal_eq_noncompactHalfEdgeTraceL w (.ray r rfl),
            noncompactHalfEdgeTraceL_ray]
          by_cases hr : G.rayOrigin r = v
          · simp [w, hr]
          · simp [w, hr]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun r : Ray ↦ G.rayOrigin r = v).card = G.rayCountAt v := by
        rw [rayCountAt_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard]; ring
    linarith

end CoreSchrodinger

end MetricGraph
