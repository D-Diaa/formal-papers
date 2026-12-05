module

public import PaperLib.Analysis.MetricGraph.NoncompactSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.LocallyFinite
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Gagliardo--Nirenberg Inequalities and Weak Compactness on Noncompact Metric Multigraphs

Global Sobolev embeddings, sharp Agmon and Gagliardo--Nirenberg $L^p$ inequalities ($p \ge 2$,
constant $2^{(p-2)/2}$; Adami--Serra--Tilli, *J. Funct. Anal.* 271 (2016), 201--223), and weak
compactness on `G : MetricGraph V BEdge Ray` over `NoncompactGraphL2` and `NoncompactGraphH1`.
-/
public section
namespace MetricGraph
open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace
/-! ### 1. Contractions, Single-Edge/Ray Extensions, and Infinite-Dimensionality -/
/-- `G.NoncompactGraphL2` is infinite-dimensional whenever `BEdge ⊕ Ray` is nonempty. -/
theorem not_finiteDimensional_noncompactGraphL2 {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Nonempty (BEdge ⊕ Ray)] :
    ¬ FiniteDimensional ℝ G.NoncompactGraphL2 := by
  obtain ⟨x₀⟩ := ‹Nonempty (BEdge ⊕ Ray)›; intro hfin
  let proj : G.NoncompactGraphL2 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (G.noncompactDomainOpen x₀ : Set ℝ)) := PiLp.projₗ 2 _ x₀
  have hfinLp := proj.finiteDimensional_of_surjective (LinearMap.range_eq_top.mpr fun y ↦ by
    classical
    exact ⟨PiLp.single 2 x₀ y, by simp [proj]⟩)
  rcases x₀ with e₀ | _
  exacts [L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure ℝ) isOpen_Ioo
    (nonempty_Ioo.mpr (G.edgeLen_pos e₀)) hfinLp,
    L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure ℝ) isOpen_Ioi
      nonempty_Ioi hfinLp]
namespace NoncompactGraphH1
section Contractions
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
/-- Operator-norm contraction bound `‖toL2‖ ≤ 1` on `G.NoncompactGraphH1`. -/
theorem norm_toL2_opNorm_le_one : ‖toL2 (G := G)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simpa using norm_toL2_le u

/-- Operator-norm contraction bound `‖toDerivL2‖ ≤ 1` on `G.NoncompactGraphH1`. -/
theorem norm_toDerivL2_opNorm_le_one : ‖toDerivL2 (G := G)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simpa using norm_toDerivL2_le u
end Contractions
section SingleExtensions
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
private lemma norm_sq_l2_eq_single [Fintype BEdge] [Fintype Ray] (f : G.NoncompactGraphL2)
    (x₀ : BEdge ⊕ Ray) (h0 : ∀ x ≠ x₀, f x = 0) : ‖f‖ ^ 2 = ‖f x₀‖ ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_eq_single x₀]; intro x hx
  rw [h0 x hx, norm_zero, zero_pow two_ne_zero]

private lemma trace_single_edge_eq_zero [DecidableEq (BEdge ⊕ Ray)] (e : BEdge)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) {v : V}
    (h : G.IncidHalfEdge v) : G.noncompactHalfEdgeTraceL h
      (PiLp.single 2 (.inl e) (w : G.NoncompactEdgeH1 (.inl e))) = 0 := by
  have h0 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule (G.edgeLen_pos e) w.2
  rw [TauCeti.W1p.intervalTraceL_apply] at h0; cases h with
  | outEdge e' _ =>
      rw [noncompactHalfEdgeTraceL_outEdge]; rcases eq_or_ne e' e with rfl | hne
      exacts [by simpa using congrArg Prod.fst h0, by simp [hne]]
  | inEdge e' _ =>
      rw [noncompactHalfEdgeTraceL_inEdge]; rcases eq_or_ne e' e with rfl | hne
      exacts [by simpa using congrArg Prod.snd h0, by simp [hne]]
  | ray _ _ => rw [noncompactHalfEdgeTraceL_ray]; simp [TauCeti.W1p.halfLineEval_zero]

/-- Extend `w ∈ W^{1,2}_0(0, G.edgeLen e)` by `0` outside bounded edge `e`. -/
noncomputable def ofEdgeW1p0 (e : BEdge)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    G.NoncompactGraphH1 := by
  classical
  exact ⟨PiLp.single 2 (.inl e) (w : G.NoncompactEdgeH1 (.inl e)),
    mem_noncompactH1Submodule_iff.mpr fun _ h₁ h₂ ↦
      (trace_single_edge_eq_zero e w h₁).trans (trace_single_edge_eq_zero e w h₂).symm⟩

@[simp, grind =] lemma ofEdgeW1p0_apply_edge_ne {e e' : BEdge} (hne : e' ≠ e)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) :
    (ofEdgeW1p0 (G := G) e w).1 (.inl e') = 0 := by
  simp [ofEdgeW1p0, show (Sum.inl e' : BEdge ⊕ Ray) ≠ .inl e from hne ∘ Sum.inl.inj]

/-- Continuous representative of `ofEdgeW1p0 e w` vanishes on every bounded edge `e' ≠ e`. -/
@[simp, grind =] theorem edgeRep_ofEdgeW1p0_ne {e e' : BEdge} (hne : e' ≠ e)
    (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2) (x : ℝ) :
    edgeRep (ofEdgeW1p0 (G := G) e w) e' x = 0 := by
  rw [edgeRep_def, edgeRepMap_apply, ofEdgeW1p0_apply_edge_ne hne, map_zero]; rfl
section EdgeExt
variable (e : BEdge) (w : TauCeti.W1p0 (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2)
lemma ofEdgeW1p0_def [DecidableEq BEdge] [DecidableEq Ray] :
    (ofEdgeW1p0 (G := G) e w).1 = PiLp.single 2 (.inl e) (w : G.NoncompactEdgeH1 (.inl e)) := by
  apply PiLp.ext; intro x; by_cases hx : x = .inl e <;> [subst hx; skip] <;> simp [ofEdgeW1p0, *]

@[simp, grind =] lemma ofEdgeW1p0_apply_edge_same :
    (ofEdgeW1p0 (G := G) e w).1 (.inl e) = (w : G.NoncompactEdgeH1 (.inl e)) := by simp [ofEdgeW1p0]

@[simp, grind =] lemma ofEdgeW1p0_apply_ray (r : Ray) :
    (ofEdgeW1p0 (G := G) e w).1 (.inr r) = 0 := by simp [ofEdgeW1p0]

/-- `ofEdgeW1p0 e w` vanishes at every vertex of `G`. -/
@[simp, grind =] theorem vertexVal_ofEdgeW1p0 (v : V) :
    vertexVal (ofEdgeW1p0 (G := G) e w) v = 0 := by
  classical
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne; rw [vertexVal_eq_noncompactHalfEdgeTraceL _ h, ofEdgeW1p0_def]
    exact trace_single_edge_eq_zero e w h
  · exact vertexVal_eq_zero_of_isEmpty _ hne

/-- Continuous representative of `ofEdgeW1p0 e w` on edge `e`. -/
@[simp, grind =] theorem edgeRep_ofEdgeW1p0_same (x : ℝ) :
    edgeRep (ofEdgeW1p0 (G := G) e w) e x = TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)
      (w : G.NoncompactEdgeH1 (.inl e)) (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x) := by
  rw [edgeRep_def, edgeRepMap_apply, ofEdgeW1p0_apply_edge_same]

/-- Continuous ray representative of `ofEdgeW1p0 e w` vanishes on every ray `r`. -/
@[simp, grind =] theorem rayRep_ofEdgeW1p0 (r : Ray) (x : ℝ) :
    rayRep (ofEdgeW1p0 (G := G) e w) r x = 0 := by
  rw [rayRep_def, ofEdgeW1p0_apply_ray, TauCeti.W1p.halfLineEval_zero]

/-- Squared $L^2$ norm of `ofEdgeW1p0 e w` equals `‖TauCeti.W1p.value w‖ ^ 2`. -/
theorem norm_sq_toL2_ofEdgeW1p0 [Fintype BEdge] [Fintype Ray] :
    ‖toL2 (ofEdgeW1p0 (G := G) e w)‖ ^ 2 =
      ‖TauCeti.W1p.value (w : G.NoncompactEdgeH1 (.inl e))‖ ^ 2 := by
  refine (norm_sq_l2_eq_single _ (.inl e) ?_).trans
    (by rw [toL2_apply_edge, ofEdgeW1p0_apply_edge_same]); rintro (e' | r) hne
  exacts [by rw [toL2_apply_edge, ofEdgeW1p0_apply_edge_ne (hne ∘ congrArg Sum.inl),
    ← TauCeti.W1p.valueL_apply, map_zero],
    by rw [toL2_apply_ray, ofEdgeW1p0_apply_ray, ← TauCeti.W1p.valueL_apply, map_zero]]

/-- Squared derivative $L^2$ norm of `ofEdgeW1p0 e w` equals `‖TauCeti.W1p.gradient w‖ ^ 2`. -/
theorem norm_sq_toDerivL2_ofEdgeW1p0 [Fintype BEdge] [Fintype Ray] :
    ‖toDerivL2 (ofEdgeW1p0 (G := G) e w)‖ ^ 2 =
      ‖TauCeti.W1p.gradient (w : G.NoncompactEdgeH1 (.inl e))‖ ^ 2 := by
  refine (norm_sq_l2_eq_single _ (.inl e) ?_).trans
    (by rw [toDerivL2_apply_edge, ofEdgeW1p0_apply_edge_same]); rintro (e' | r) hne
  exacts [by rw [toDerivL2_apply_edge, ofEdgeW1p0_apply_edge_ne (hne ∘ congrArg Sum.inl),
    ← TauCeti.W1p.gradientL_apply, map_zero],
    by rw [toDerivL2_apply_ray, ofEdgeW1p0_apply_ray, ← TauCeti.W1p.gradientL_apply, map_zero]]
end EdgeExt
private lemma trace_single_ray_eq_zero [DecidableEq (BEdge ⊕ Ray)] (r : Ray)
    (w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2)
    (hw0 : TauCeti.W1p.halfLineEval w 0 = 0) {v : V} (h : G.IncidHalfEdge v) :
    G.noncompactHalfEdgeTraceL h (PiLp.single 2 (.inr r) w) = 0 := by
  cases h with
  | outEdge _ _ => rw [noncompactHalfEdgeTraceL_outEdge]; simp
  | inEdge _ _ => rw [noncompactHalfEdgeTraceL_inEdge]; simp
  | ray r' _ =>
      rw [noncompactHalfEdgeTraceL_ray]; rcases eq_or_ne r' r with rfl | hne
      exacts [by simpa using hw0, by simp [hne, TauCeti.W1p.halfLineEval_zero]]

/-- Extend `w ∈ H^1(0, ∞)` with `halfLineEval w 0 = 0` along ray `r` by `0` elsewhere. -/
noncomputable def ofRayW1p0 (r : Ray)
    (w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2)
    (hw0 : TauCeti.W1p.halfLineEval w 0 = 0) : G.NoncompactGraphH1 := by
  classical
  exact ⟨PiLp.single 2 (.inr r) w, mem_noncompactH1Submodule_iff.mpr fun _ h₁ h₂ ↦
    (trace_single_ray_eq_zero r w hw0 h₁).trans (trace_single_ray_eq_zero r w hw0 h₂).symm⟩

@[simp, grind =] lemma ofRayW1p0_apply_ray_ne {r r' : Ray} (hne : r' ≠ r)
    (w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2)
    (hw0 : TauCeti.W1p.halfLineEval w 0 = 0) :
    (ofRayW1p0 (G := G) r w hw0).1 (.inr r') = 0 := by
  simp [ofRayW1p0, show (Sum.inr r' : BEdge ⊕ Ray) ≠ .inr r from hne ∘ Sum.inr.inj]

/-- Continuous ray representative of `ofRayW1p0 r w hw0` vanishes on every ray `r' ≠ r`. -/
@[simp, grind =] theorem rayRep_ofRayW1p0_ne {r r' : Ray} (hne : r' ≠ r)
    (w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2)
    (hw0 : TauCeti.W1p.halfLineEval w 0 = 0) (x : ℝ) :
    rayRep (ofRayW1p0 (G := G) r w hw0) r' x = 0 := by
  rw [rayRep_def, ofRayW1p0_apply_ray_ne hne, TauCeti.W1p.halfLineEval_zero]
section RayExt
variable (r : Ray) (w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2)
  (hw0 : TauCeti.W1p.halfLineEval w 0 = 0)
lemma ofRayW1p0_def [DecidableEq BEdge] [DecidableEq Ray] :
    (ofRayW1p0 (G := G) r w hw0).1 = PiLp.single 2 (.inr r) w := by
  apply PiLp.ext; intro x; by_cases hx : x = .inr r <;> [subst hx; skip] <;> simp [ofRayW1p0, *]

@[simp, grind =] lemma ofRayW1p0_apply_edge (e : BEdge) :
    (ofRayW1p0 (G := G) r w hw0).1 (.inl e) = 0 := by simp [ofRayW1p0]

@[simp, grind =] lemma ofRayW1p0_apply_ray_same :
    (ofRayW1p0 (G := G) r w hw0).1 (.inr r) = w := by simp [ofRayW1p0]

/-- `ofRayW1p0 r w hw0` vanishes at every vertex of `G`. -/
@[simp, grind =] theorem vertexVal_ofRayW1p0 (v : V) :
    vertexVal (ofRayW1p0 (G := G) r w hw0) v = 0 := by
  classical
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne; rw [vertexVal_eq_noncompactHalfEdgeTraceL _ h, ofRayW1p0_def]
    exact trace_single_ray_eq_zero r w hw0 h
  · exact vertexVal_eq_zero_of_isEmpty _ hne

/-- Continuous bounded-edge representative of `ofRayW1p0 r w hw0` vanishes on every edge `e`. -/
@[simp, grind =] theorem edgeRep_ofRayW1p0 (e : BEdge) (x : ℝ) :
    edgeRep (ofRayW1p0 (G := G) r w hw0) e x = 0 := by
  rw [edgeRep_def, edgeRepMap_apply, ofRayW1p0_apply_edge, map_zero]; rfl

/-- Continuous ray representative of `ofRayW1p0 r w hw0` on ray `r` equals `halfLineEval w`. -/
@[simp, grind =] theorem rayRep_ofRayW1p0_same (x : ℝ) :
    rayRep (ofRayW1p0 (G := G) r w hw0) r x = TauCeti.W1p.halfLineEval w x := by
  rw [rayRep_def, ofRayW1p0_apply_ray_same]

/-- Squared $L^2$ norm of `ofRayW1p0 r w hw0` equals `‖TauCeti.W1p.value w‖ ^ 2`. -/
theorem norm_sq_toL2_ofRayW1p0 [Fintype BEdge] [Fintype Ray] :
    ‖toL2 (ofRayW1p0 (G := G) r w hw0)‖ ^ 2 = ‖TauCeti.W1p.value w‖ ^ 2 := by
  refine (norm_sq_l2_eq_single _ (.inr r) ?_).trans
    (by rw [toL2_apply_ray, ofRayW1p0_apply_ray_same]); rintro (e | r') hne
  exacts [by rw [toL2_apply_edge, ofRayW1p0_apply_edge, ← TauCeti.W1p.valueL_apply, map_zero],
    by rw [toL2_apply_ray, ofRayW1p0_apply_ray_ne (hne ∘ congrArg Sum.inr),
      ← TauCeti.W1p.valueL_apply, map_zero]]

/-- Squared derivative $L^2$ norm of `ofRayW1p0 r w hw0` equals `‖TauCeti.W1p.gradient w‖ ^ 2`. -/
theorem norm_sq_toDerivL2_ofRayW1p0 [Fintype BEdge] [Fintype Ray] :
    ‖toDerivL2 (ofRayW1p0 (G := G) r w hw0)‖ ^ 2 = ‖TauCeti.W1p.gradient w‖ ^ 2 := by
  refine (norm_sq_l2_eq_single _ (.inr r) ?_).trans
    (by rw [toDerivL2_apply_ray, ofRayW1p0_apply_ray_same]); rintro (e | r') hne
  exacts [by rw [toDerivL2_apply_edge, ofRayW1p0_apply_edge, ← TauCeti.W1p.gradientL_apply,
    map_zero], by rw [toDerivL2_apply_ray, ofRayW1p0_apply_ray_ne (hne ∘ congrArg Sum.inr),
      ← TauCeti.W1p.gradientL_apply, map_zero]]
end RayExt
private lemma halfLineEval_zero_of_mem_w1p0
    (w : TauCeti.W1p0 (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2) :
    TauCeti.W1p.halfLineEval w.1 0 = 0 :=
  TauCeti.w1p0Submodule_subset_of_isClosed (mu := (volume : Measure ℝ))
    (Omega := TauCeti.W1p.halfLineOpens) (p := 2)
    (TauCeti.W1p.halfLineEvalCLM 0 le_rfl).isClosed_ker (fun φ ↦ by
      change TauCeti.W1p.halfLineEval (TauCeti.W1p.ofTestFunctionₗ _ _ _ φ) 0 = 0
      rw [TauCeti.W1p.halfLineEval_eq_of_continuousOn_ae_eq _ φ.contDiff.continuous.continuousOn
        (TauCeti.W1p.value_ofTestFunctionₗ_ae φ) le_rfl]
      exact image_eq_zero_of_notMem_tsupport fun h0 ↦ lt_irrefl (0 : ℝ) (φ.tsupport_subset h0)) w.2

/-- `G.NoncompactGraphH1` is infinite-dimensional whenever `BEdge ⊕ Ray` is nonempty. -/
theorem not_finiteDimensional [Nonempty (BEdge ⊕ Ray)] :
    ¬ FiniteDimensional ℝ G.NoncompactGraphH1 := by
  obtain ⟨x₀⟩ := ‹Nonempty (BEdge ⊕ Ray)›; intro hfin; let Ω := G.noncompactDomainOpen x₀
  have hopen_ne : (Ω : Set ℝ).Nonempty := by
    rcases x₀ with e₀ | _; exacts [nonempty_Ioo.mpr (G.edgeLen_pos e₀), nonempty_Ioi]
  let P : G.NoncompactGraphH1 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    TauCeti.W1p.valueL.toLinearMap.comp ((PiLp.projₗ 2 G.NoncompactEdgeH1 x₀).comp
      G.noncompactH1Submodule.subtype)
  let valL := TauCeti.W1p0.valueL (mu := (volume : Measure ℝ)) (Omega := Ω) (p := 2)
  have hsub : Set.range valL ⊆ (LinearMap.range P : Set _) := by
    rintro _ ⟨w, rfl⟩; rcases x₀ with e₀ | r₀
    exacts [⟨ofEdgeW1p0 e₀ w, by simp [P, valL, TauCeti.W1p0.valueL_apply]⟩,
      ⟨ofRayW1p0 r₀ w.1 (halfLineEval_zero_of_mem_w1p0 w),
        by simp [P, valL, TauCeti.W1p0.valueL_apply]⟩]
  have : FiniteDimensional ℝ (LinearMap.range P) := LinearMap.finiteDimensional_range P
  have htop : LinearMap.range P = ⊤ := eq_top_iff.mpr fun f _ ↦
    (LinearMap.range P).isClosed_of_finiteDimensional.closure_subset_iff.mpr hsub
      (TauCeti.W1p0.denseRange_valueL_two f)
  exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure ℝ) Ω.isOpen
    hopen_ne (P.finiteDimensional_of_surjective htop)
end SingleExtensions
/-! ### 2. Morrey Bounds, Global Continuity, Sharp Agmon, and Gagliardo--Nirenberg -/
section MorreyAndContinuity
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
/-- Morrey $1/2$-Hölder bound along bounded edge `e`. -/
theorem abs_edgeRep_sub_le (u : G.NoncompactGraphH1) (e : BEdge) {x y : ℝ}
    (hx : x ∈ Icc 0 (G.edgeLen e)) (hy : y ∈ Icc 0 (G.edgeLen e)) :
    |edgeRep u e x - edgeRep u e y| ≤ Real.sqrt |x - y| * ‖toDerivL2 u (.inl e)‖ := by
  rw [← edgeRep_toCoreFormDomain u e x, ← edgeRep_toCoreFormDomain u e y,
    ← toDerivL2_toCoreFormDomain u e]
  exact FormDomain.abs_edgeRep_sub_le (toCoreFormDomain u) e hx hy

/-- Morrey $1/2$-Hölder bound along ray `r`. -/
theorem abs_rayRep_sub_le (u : G.NoncompactGraphH1) (r : Ray) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |rayRep u r x - rayRep u r y| ≤ Real.sqrt |x - y| * ‖toDerivL2 u (.inr r)‖ := by
  rw [rayRep_def, rayRep_def, toDerivL2_apply_ray]
  exact TauCeti.W1p.abs_halfLineEval_sub_le (u.1 (.inr r)) hy hx

/-- Decay at infinity along ray `r`: `rayRep u r x → 0` as `x → ∞`. -/
theorem tendsto_rayRep_atTop (u : G.NoncompactGraphH1) (r : Ray) :
    Tendsto (rayRep u r) atTop (𝓝 0) := TauCeti.W1p.tendsto_halfLineEval_atTop (u.1 (.inr r))

/-- Global continuity of `toPointFun u : G.Point → ℝ` on finite walk-preconnected graphs. -/
theorem continuous_toPointFun [Fact G.IsPreconnected] [Finite BEdge] [Finite Ray]
    (u : G.NoncompactGraphH1) : Continuous (toPointFun u) := by
  by_cases hne : Nonempty (BEdge ⊕ Ray)
  · let cover : BEdge ⊕ Ray → Set G.Point := Sum.elim G.closedEdgeSet G.closedRaySet
    have huniv : ⋃ i : BEdge ⊕ Ray, cover i = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
      have hx : x ∈ G.compactCore ∪ ⋃ r : Ray, G.closedRaySet r := by
        rw [← G.univ_eq_compactCore_union Fact.out hne]; trivial
      rcases hx with hx | hx
      · obtain ⟨e, he⟩ := G.mem_compactCore_iff.mp hx; exact mem_iUnion.mpr ⟨.inl e, he⟩
      · obtain ⟨r, hr⟩ := mem_iUnion.mp hx; exact mem_iUnion.mpr ⟨.inr r, hr⟩
    have hcont : ∀ i : BEdge ⊕ Ray, ContinuousOn (toPointFun u) (cover i) := by
      rintro (e | r)
      · dsimp only [cover, Sum.elim_inl]; rw [continuousOn_iff_continuous_domRestrict]
        let q : Icc (0 : ℝ) (G.edgeLen e) → G.closedEdgeSet e :=
          fun t ↦ ⟨G.edgeMap e t.1, t.1, t.2, rfl⟩
        have hq : Continuous q := Continuous.subtype_mk
          ((G.continuous_edgeMap e).comp continuous_subtype_val) fun t ↦ ⟨t.1, t.2, rfl⟩
        rw [(hq.isClosedMap.isQuotientMap hq fun ⟨_, t, ht, rfl⟩ ↦ ⟨⟨t, ht⟩, rfl⟩).continuous_iff,
          show (G.closedEdgeSet e).domRestrict (toPointFun u) ∘ q =
            fun t : Icc (0 : ℝ) (G.edgeLen e) ↦ edgeRep u e t.1 from
            funext fun t ↦ toPointFun_edgeMap u e t.2]
        exact (continuous_edgeRep u e).comp continuous_subtype_val
      · dsimp only [cover, Sum.elim_inr]
        rw [← (Set.ext fun _ ↦ by simp :
            Set.range (fun t : Ici (0 : ℝ) ↦ G.rayMap r t.1) = G.closedRaySet r),
          continuousOn_iff_continuous_domRestrict]
        let h := (G.isometry_rayMap_Ici r).isEmbedding.toHomeomorph
        rw [h.isQuotientMap.continuous_iff,
          show (Set.range fun t : Ici (0 : ℝ) ↦ G.rayMap r t.1).domRestrict (toPointFun u) ∘ h =
            fun t : Ici (0 : ℝ) ↦ rayRep u r t.1 from funext fun t ↦ toPointFun_rayMap u r t.2]
        exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_rayRep u r)
    have : Finite (BEdge ⊕ Ray) := inferInstance; rw [← continuousOn_univ, ← huniv]
    refine (locallyFinite_of_finite cover).continuousOn_iUnion (fun i ↦ ?_) hcont
    rcases i with e | r; exacts [G.isClosed_closedEdgeSet e, G.isClosed_closedRaySet r]
  · have hzero : toPointFun u = fun _ ↦ 0 := funext fun x ↦ by
      rcases x with v | ⟨e, _⟩ | ⟨r, _⟩
      · refine vertexVal_eq_zero_of_isEmpty u fun ⟨h⟩ ↦ hne ?_
        rcases h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨r, _⟩; exacts [⟨.inl e⟩, ⟨.inl e⟩, ⟨.inr r⟩]
      all_goals first | exact (hne ⟨.inl e⟩).elim | exact (hne ⟨.inr r⟩).elim
    rw [hzero]; exact continuous_const

/-- For `p ≥ 0` and bounded edge `e`, `|edgeRep u e ·| ^ p` is integrable on `(0, G.edgeLen e)`. -/
theorem integrableOn_edgeRep_abs_rpow (u : G.NoncompactGraphH1) (e : BEdge) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun x ↦ |edgeRep u e x| ^ p) (Ioo 0 (G.edgeLen e)) volume :=
  (((continuousOn_edgeRep u e).abs.rpow_const fun _ _ ↦ Or.inr hp).integrableOn_compact
    isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- For `p ≥ 2` and ray `r`, `|rayRep u r ·| ^ p` is integrable on `(0, ∞)`. -/
theorem integrableOn_rayRep_abs_rpow (u : G.NoncompactGraphH1) (r : Ray) {p : ℝ} (hp : 2 ≤ p) :
    IntegrableOn (fun x ↦ |rayRep u r x| ^ p) (Ioi 0) volume := by
  have hsq : IntegrableOn (fun x ↦ (rayRep u r x) ^ 2) (Ioi 0) volume := by
    let f : ℝ → ℝ := toL2 u (.inr r)
    have h0 : MemLp f 2 (volume.restrict (TauCeti.W1p.halfLineOpens : Set ℝ)) :=
      Lp.memLp (toL2 u (.inr r)); rw [TauCeti.W1p.coe_halfLineOpens] at h0
    have hval : IntegrableOn (fun x ↦ (f x) ^ 2) (Ioi 0) volume := by
      simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm h0.aestronglyMeasurable).mp h0
    exact hval.congr_fun_ae ((toL2_ray_ae_eq u r).mono fun _ h ↦ congrArg (· ^ 2) h)
  refine (hsq.const_mul (‖u.1 (.inr r)‖ ^ (p - 2))).mono'
    ((((continuousOn_rayRep u r).abs.rpow_const fun _ _ ↦ Or.inr (by linarith)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx0
  have hpow : |rayRep u r x| ^ p = |rayRep u r x| ^ (p - 2) * (rayRep u r x) ^ 2 := by
    rw [← sq_abs, ← Real.rpow_two,
      ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_two, sub_add_cancel]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), hpow]
  refine mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) (sq_nonneg _)
  rw [rayRep_def]; exact TauCeti.W1p.abs_halfLineEval_le_norm (u.1 (.inr r)) (mem_Ioi.mp hx0).le
end MorreyAndContinuity
section AgmonAndGN
variable {V BEdge Ray : Type*}
private def walkSteps {G : MetricGraph V BEdge Ray} : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .consFwd _ _ _ p | _, _, .consBwd _ _ _ p => walkSteps p + 1

private lemma abs_edgeRep_sq_sub_le {G : MetricGraph V BEdge Ray} (u : G.NoncompactGraphH1)
    (e : BEdge) {s t : ℝ} (hs : s ∈ Icc 0 (G.edgeLen e)) (ht : t ∈ Icc 0 (G.edgeLen e)) :
    |(edgeRep u e t) ^ 2 - (edgeRep u e s) ^ 2| ≤
      2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖ := by
  have hlen : 0 < G.edgeLen e := G.edgeLen_pos e
  have hdiff : (edgeRep u e t) ^ 2 - (edgeRep u e s) ^ 2 =
      2 * ∫ y in s..t, edgeRep u e y * (toDerivL2 u (.inl e)) y := by
    have hac : AbsolutelyContinuousOnInterval (edgeRep u e) s t :=
      (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hlen
        (u.1 (.inl e))).mono (uIcc_subset_uIcc (by rwa [uIcc_of_le hlen.le])
        (by rwa [uIcc_of_le hlen.le]))
    have hderiv : ∀ᵐ y, y ∈ uIoc s t → HasDerivAt (edgeRep u e) ((toDerivL2 u (.inl e)) y) y := by
      have hsub : uIoc s t ⊆ uIoc 0 (G.edgeLen e) := by
        rw [uIoc, uIoc_of_le hlen.le]; exact Ioc_subset_Ioc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
      filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hlen (u.1 (.inl e))]
        with y hy hymem; rw [toDerivL2_apply_edge]; exact hy (hsub hymem)
    have hmul := hac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac hderiv hderiv
    rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm ((toDerivL2 u (.inl e)) _) _] at hmul
    linarith [sq (edgeRep u e t), sq (edgeRep u e s)]
  have hcs : ∫ y in Ioo 0 (G.edgeLen e), |edgeRep u e y * (toDerivL2 u (.inl e)) y| ≤
      ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖ := by
    have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      ((Lp.memLp (toL2 u (.inl e))).ae_eq (toL2_edge_ae_eq u e)).norm
      (Lp.memLp (toDerivL2 u (.inl e))).norm; simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hu_eq : ∫ y in Ioo 0 (G.edgeLen e), (edgeRep u e y) ^ 2 = ‖toL2 u (.inl e)‖ ^ 2 :=
      (integral_congr_ae ((toL2_edge_ae_eq u e).symm.mono fun _ h ↦ by
        simp only [h, Real.norm_eq_abs, sq_abs])).trans (Lp.integral_norm_sq_eq_norm_sq _)
    have hd_eq : ∫ y in Ioo 0 (G.edgeLen e), ((toDerivL2 u (.inl e)) y) ^ 2 =
        ‖toDerivL2 u (.inl e)‖ ^ 2 := (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [Real.norm_eq_abs, sq_abs])).trans (Lp.integral_norm_sq_eq_norm_sq _)
    rw [hu_eq, hd_eq, ← mul_pow, sq_le_sq, abs_of_nonneg (integral_nonneg fun _ ↦
      mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsq
    simpa only [abs_mul] using hsq
  have hni : |∫ y in s..t, edgeRep u e y * (toDerivL2 u (.inl e)) y| ≤
      ∫ y in Ioo 0 (G.edgeLen e), |edgeRep u e y * (toDerivL2 u (.inl e)) y| :=
    (by rw [uIoo, ← integral_Ioc_eq_integral_Ioo, ← uIoc]
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := fun y ↦ edgeRep u e y * (toDerivL2 u (.inl e)) y) :
      _ ≤ ∫ y in uIoo s t, |edgeRep u e y * (toDerivL2 u (.inl e)) y|).trans (setIntegral_mono_set
        ((((Lp.memLp (toL2 u (.inl e))).ae_eq (toL2_edge_ae_eq u e)).integrable_mul
          (Lp.memLp (toDerivL2 u (.inl e)))).abs) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo (le_min hs.1 ht.1) (max_le hs.2 ht.2))))
  rw [hdiff, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hni.trans hcs) zero_le_two

private lemma ray_add_finset_sum_le [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    (u : G.NoncompactGraphH1) (r₀ : Ray) (S : Finset BEdge) :
    2 * ‖toL2 u (.inr r₀)‖ * ‖toDerivL2 u (.inr r₀)‖ +
      ∑ e ∈ S, 2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖ ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by
  have hS := Finset.sum_le_univ_sum_of_nonneg (s := S)
    (f := fun e ↦ 2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖) fun _ ↦ by positivity
  have hr₀ := Finset.single_le_sum
    (f := fun r : Ray ↦ 2 * ‖toL2 u (.inr r)‖ * ‖toDerivL2 u (.inr r)‖)
    (fun _ _ ↦ by positivity) (Finset.mem_univ r₀)
  calc 2 * ‖toL2 u (.inr r₀)‖ * ‖toDerivL2 u (.inr r₀)‖ +
        ∑ e ∈ S, 2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖
      ≤ (∑ e : BEdge, 2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖) +
          ∑ r : Ray, 2 * ‖toL2 u (.inr r)‖ * ‖toDerivL2 u (.inr r)‖ := by linarith
    _ = 2 * ∑ z : BEdge ⊕ Ray, ‖toL2 u z‖ * ‖toDerivL2 u z‖ := by
        rw [← Fintype.sum_sum_type (f := fun z : BEdge ⊕ Ray ↦ 2 * ‖toL2 u z‖ * ‖toDerivL2 u z‖),
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * (Real.sqrt (∑ z : BEdge ⊕ Ray, ‖toL2 u z‖ ^ 2) *
          Real.sqrt (∑ z : BEdge ⊕ Ray, ‖toDerivL2 u z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _) zero_le_two
    _ = 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2,
        Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- Sharp global Agmon inequality along any ray `r` on a finite metric multigraph. -/
theorem rayRep_sq_le [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
    (u : G.NoncompactGraphH1) (r : Ray) {x : ℝ} (hx : 0 ≤ x) :
    (rayRep u r x) ^ 2 ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by
  have h2 := ray_add_finset_sum_le u r ∅; rw [Finset.sum_empty, add_zero] at h2
  refine (?_ : _ ≤ 2 * ‖toL2 u (.inr r)‖ * ‖toDerivL2 u (.inr r)‖).trans h2
  rw [rayRep_def, toL2_apply_ray, toDerivL2_apply_ray]
  exact TauCeti.W1p.halfLineEval_sq_le (u.1 (.inr r)) hx

private lemma exists_agmon_edge_finset {G : MetricGraph V BEdge Ray} [Fact G.IsConnected]
    [Nonempty Ray] (u : G.NoncompactGraphH1) :
    ∃ (r₀ : Ray) (d : V → ℕ), ∀ v : V, ∃ F : Finset BEdge,
      (∀ e ∈ F, max (d (G.src e)) (d (G.tgt e)) ≤ d v ∧ min (d (G.src e)) (d (G.tgt e)) < d v) ∧
      (vertexVal u v) ^ 2 ≤ 2 * ‖toL2 u (.inr r₀)‖ * ‖toDerivL2 u (.inr r₀)‖ +
        ∑ e ∈ F, 2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖ := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty Ray›; have hpre := (Fact.out : G.IsConnected).isPreconnected
  let v₀ := G.rayOrigin r₀
  have hex : ∀ v : V, ∃ n : ℕ, Nonempty {p : G.Walk v v₀ // walkSteps p = n} := fun v ↦
    let ⟨p⟩ := hpre v v₀; ⟨walkSteps p, ⟨⟨p, rfl⟩⟩⟩
  let d : V → ℕ := fun v ↦ Nat.find (hex v); refine ⟨r₀, d, fun v ↦ ?_⟩
  suffices hmain : ∀ n : ℕ, ∀ w : V, d w = n → ∃ F : Finset BEdge,
      (∀ e ∈ F, max (d (G.src e)) (d (G.tgt e)) ≤ d w ∧ min (d (G.src e)) (d (G.tgt e)) < d w) ∧
      (vertexVal u w) ^ 2 ≤ 2 * ‖toL2 u (.inr r₀)‖ * ‖toDerivL2 u (.inr r₀)‖ +
        ∑ e ∈ F, 2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖ from hmain (d v) v rfl
  intro n; refine Nat.strong_induction_on n fun k ih w hdw ↦ ?_
  have hstep_z (z : V) (e : BEdge) (hdz : d z < k) (hmax_eq : max (d (G.src e)) (d (G.tgt e)) = k)
      (hmin_lt : min (d (G.src e)) (d (G.tgt e)) < k)
      (hdiff : (vertexVal u w) ^ 2 - (vertexVal u z) ^ 2 ≤
        2 * ‖toL2 u (.inl e)‖ * ‖toDerivL2 u (.inl e)‖) :
      ∃ F : Finset BEdge, (∀ e' ∈ F, max (d (G.src e')) (d (G.tgt e')) ≤ d w ∧
          min (d (G.src e')) (d (G.tgt e')) < d w) ∧
        (vertexVal u w) ^ 2 ≤ 2 * ‖toL2 u (.inr r₀)‖ * ‖toDerivL2 u (.inr r₀)‖ +
          ∑ e' ∈ F, 2 * ‖toL2 u (.inl e')‖ * ‖toDerivL2 u (.inl e')‖ := by
    obtain ⟨Fz, hFz_deg, hFz_est⟩ := ih (d z) hdz z rfl
    have he : e ∉ Fz := fun h ↦ not_lt_of_ge (hmax_eq ▸ (hFz_deg e h).1) hdz
    refine ⟨insert e Fz, fun e' he' ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp he' with rfl | he'
      · exact ⟨hdw ▸ hmax_eq.le, hdw ▸ hmin_lt⟩
      · exact ⟨(hFz_deg e' he').1.trans (hdw ▸ hdz.le), (hFz_deg e' he').2.trans (hdw ▸ hdz)⟩
    · rw [Finset.sum_insert he]; linarith
  obtain ⟨⟨p, hp⟩⟩ := Nat.find_spec (hex w); have hp' : walkSteps p = k := hp.trans hdw
  cases p with
  | nil _ =>
      refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
      rw [Finset.sum_empty, add_zero, ← rayRep_at_zero u r₀, rayRep_def, toL2_apply_ray,
        toDerivL2_apply_ray]
      exact TauCeti.W1p.halfLineEval_sq_le (u.1 (.inr r₀)) le_rfl
  | @consFwd _ z _ e hs ht q =>
      have hle : d z ≤ walkSteps q := Nat.find_min' (hex z) ⟨⟨q, rfl⟩⟩
      have hdz : d z < k := by change walkSteps q + 1 = k at hp'; omega
      have h0 := abs_edgeRep_sq_sub_le u e (left_mem_Icc.mpr (G.edgeLen_nonneg e))
        (right_mem_Icc.mpr (G.edgeLen_nonneg e))
      rw [edgeRep_at_zero, edgeRep_at_edgeLen, hs, ht, abs_sub_comm] at h0
      exact hstep_z z e hdz (by rw [hs, ht, hdw]; exact max_eq_left (a := k) (b := d z) hdz.le)
        (by rw [hs, ht]; exact (min_le_right _ _).trans_lt hdz) ((le_abs_self _).trans h0)
  | @consBwd _ z _ e ht hs q =>
      have hle : d z ≤ walkSteps q := Nat.find_min' (hex z) ⟨⟨q, rfl⟩⟩
      have hdz : d z < k := by change walkSteps q + 1 = k at hp'; omega
      have h0 := abs_edgeRep_sq_sub_le u e (left_mem_Icc.mpr (G.edgeLen_nonneg e))
        (right_mem_Icc.mpr (G.edgeLen_nonneg e))
      rw [edgeRep_at_zero, edgeRep_at_edgeLen, hs, ht] at h0
      exact hstep_z z e hdz (by rw [hs, ht, hdw]; exact max_eq_right (a := d z) (b := k) hdz.le)
        (by rw [hs, ht]; exact (min_le_left _ _).trans_lt hdz) ((le_abs_self _).trans h0)

/-- Sharp global Agmon inequality at vertices of connected finite graphs with at least one ray. -/
theorem vertexVal_sq_le {G : MetricGraph V BEdge Ray} [Fact G.IsConnected] [Fintype BEdge]
    [Fintype Ray] [Nonempty Ray] (u : G.NoncompactGraphH1) (v : V) :
    (vertexVal u v) ^ 2 ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by
  obtain ⟨r₀, _, hF⟩ := exists_agmon_edge_finset u; obtain ⟨F, _, hF_est⟩ := hF v
  exact hF_est.trans (ray_add_finset_sum_le u r₀ F)

/-- Sharp global Agmon inequality on bounded edges of connected finite graphs with a ray. -/
theorem edgeRep_sq_le {G : MetricGraph V BEdge Ray} [Fact G.IsConnected] [Fintype BEdge]
    [Fintype Ray] [Nonempty Ray] (u : G.NoncompactGraphH1) (e : BEdge) {x : ℝ}
    (hx : x ∈ Icc 0 (G.edgeLen e)) : (edgeRep u e x) ^ 2 ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by
  classical
  obtain ⟨r₀, d, hF⟩ := exists_agmon_edge_finset u
  have hfrom (v : V) (s : ℝ) (hs : s ∈ Icc 0 (G.edgeLen e)) (hvs : edgeRep u e s = vertexVal u v)
      (hmin : min (d (G.src e)) (d (G.tgt e)) = d v) :
      (edgeRep u e x) ^ 2 ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by
    obtain ⟨Fv, hFv_deg, hFv_est⟩ := hF v
    have he : e ∉ Fv := fun h ↦ lt_irrefl _ (hmin ▸ (hFv_deg e h).2)
    have hstep := hvs ▸ abs_edgeRep_sq_sub_le u e hs hx
    refine (?_ : (edgeRep u e x) ^ 2 ≤ 2 * ‖toL2 u (.inr r₀)‖ * ‖toDerivL2 u (.inr r₀)‖ +
        ∑ e' ∈ insert e Fv, 2 * ‖toL2 u (.inl e')‖ * ‖toDerivL2 u (.inl e')‖).trans
      (ray_add_finset_sum_le u r₀ (insert e Fv))
    rw [Finset.sum_insert he]; linarith [le_abs_self ((edgeRep u e x) ^ 2 - (vertexVal u v) ^ 2)]
  rcases le_or_gt (d (G.src e)) (d (G.tgt e)) with hle | hlt
  · exact hfrom (G.src e) 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e)) (edgeRep_at_zero u e)
      (min_eq_left hle)
  · exact hfrom (G.tgt e) (G.edgeLen e) (right_mem_Icc.mpr (G.edgeLen_nonneg e))
      (edgeRep_at_edgeLen u e) (min_eq_right hlt.le)

/-- Sharp global Agmon inequality everywhere on `G.Point`. -/
theorem toPointFun_sq_le {G : MetricGraph V BEdge Ray} [Fact G.IsConnected] [Fintype BEdge]
    [Fintype Ray] [Nonempty Ray] (u : G.NoncompactGraphH1) (x : G.Point) :
    (toPointFun u x) ^ 2 ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖ := by
  rcases x with v | ⟨e, t⟩ | ⟨r, t⟩
  · exact vertexVal_sq_le u v
  · rw [← G.edgeMap_coe_Ioo e t, toPointFun_edgeMap u e (Ioo_subset_Icc_self t.2)]
    exact edgeRep_sq_le u e (Ioo_subset_Icc_self t.2)
  · rw [← G.rayMap_coe_Ioi r t, toPointFun_rayMap u r t.2.le]; exact rayRep_sq_le u r t.2.le

/-- Sharp uniform $L^\infty$ Sobolev bound `|toPointFun u x| ≤ ‖u‖` everywhere on `G.Point`. -/
theorem abs_toPointFun_le_norm {G : MetricGraph V BEdge Ray} [Fact G.IsConnected] [Fintype BEdge]
    [Fintype Ray] [Nonempty Ray] (u : G.NoncompactGraphH1) (x : G.Point) :
    |toPointFun u x| ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [sq_abs, norm_sq_eq_add]; linarith [toPointFun_sq_le u x, sq_nonneg (‖toL2 u‖ - ‖toDerivL2 u‖)]

/-- Full-graph Gagliardo--Nirenberg $L^p$ inequality ($p \ge 2$) with constant $2^{(p-2)/2}$. -/
theorem sum_integral_abs_rpow_le {G : MetricGraph V BEdge Ray} [Fact G.IsConnected]
    [Fintype BEdge] [Fintype Ray] [Nonempty Ray] (u : G.NoncompactGraphH1) {p : ℝ} (hp : 2 ≤ p) :
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u e x| ^ p) +
        (∑ r : Ray, ∫ x in Ioi 0, |rayRep u r x| ^ p) ≤
      (2 : ℝ) ^ ((p - 2) / 2) * ‖toL2 u‖ ^ (p / 2 + 1) * ‖toDerivL2 u‖ ^ (p / 2 - 1) := by
  let M := (2 * ‖toL2 u‖ * ‖toDerivL2 u‖) ^ ((p - 2) / 2)
  have hpt {y : ℝ} (hy : y ^ 2 ≤ 2 * ‖toL2 u‖ * ‖toDerivL2 u‖) : |y| ^ p ≤ M * y ^ 2 := by
    have h1 : |y| ^ (p - 2) = (y ^ 2) ^ ((p - 2) / 2) := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg y),
        show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring]
    rw [show p = (p - 2) + 2 by ring,
      Real.rpow_add_of_nonneg (abs_nonneg y) (by linarith) zero_le_two, Real.rpow_two, sq_abs, h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg y) hy (by linarith))
      (sq_nonneg y)
  calc (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u e x| ^ p) +
          (∑ r : Ray, ∫ x in Ioi 0, |rayRep u r x| ^ p)
      ≤ (∑ e : BEdge, M * ∫ x in Ioo 0 (G.edgeLen e), (toL2 u (.inl e) x) ^ 2) +
          ∑ r : Ray, M * ∫ x in Ioi 0, (toL2 u (.inr r) x) ^ 2 :=
        add_le_add (Finset.sum_le_sum fun e _ ↦ by
          rw [← integral_congr_ae ((toL2_edge_ae_eq u e).symm.mono fun _ h ↦ congrArg (· ^ 2) h),
            ← integral_const_mul]
          exact integral_mono_ae (integrableOn_edgeRep_abs_rpow u e (by linarith))
            ((integrableOn_edgeRep_abs_rpow u e zero_le_two).congr_fun
              (fun _ _ ↦ by rw [Real.rpow_two, sq_abs]) measurableSet_Ioo |>.const_mul M)
            ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦
              hpt (edgeRep_sq_le u e (Ioo_subset_Icc_self hx))))
          (Finset.sum_le_sum fun r _ ↦ by
            rw [← integral_congr_ae ((toL2_ray_ae_eq u r).symm.mono fun _ h ↦ congrArg (· ^ 2) h),
              ← integral_const_mul]
            exact integral_mono_ae (integrableOn_rayRep_abs_rpow u r hp)
              ((integrableOn_rayRep_abs_rpow u r le_rfl).congr_fun
                (fun _ _ ↦ by rw [Real.rpow_two, sq_abs]) measurableSet_Ioi |>.const_mul M)
              ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
                hpt (rayRep_sq_le u r (mem_Ioi.mp hx).le)))
    _ = M * ‖toL2 u‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← norm_sq_toL2_eq_sum]
    _ = (2 : ℝ) ^ ((p - 2) / 2) * ‖toL2 u‖ ^ (p / 2 + 1) * ‖toDerivL2 u‖ ^ (p / 2 - 1) := by
        have hexp : (p - 2) / 2 = p / 2 - 1 := by ring
        dsimp only [M]; rw [Real.mul_rpow (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _),
          Real.mul_rpow zero_le_two (norm_nonneg _), hexp, ← Real.rpow_two ‖toL2 u‖,
          show (2 : ℝ) ^ (p / 2 - 1) * ‖toL2 u‖ ^ (p / 2 - 1) * ‖toDerivL2 u‖ ^ (p / 2 - 1) *
              ‖toL2 u‖ ^ (2 : ℝ) =
            (2 : ℝ) ^ (p / 2 - 1) * (‖toL2 u‖ ^ (p / 2 - 1) * ‖toL2 u‖ ^ (2 : ℝ)) *
              ‖toDerivL2 u‖ ^ (p / 2 - 1) by ring,
          ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) zero_le_two,
          show p / 2 - 1 + 2 = p / 2 + 1 by ring]

/-- Bounded-core Gagliardo--Nirenberg $L^p$ inequality ($p \ge 2$) with constant $2^{(p-2)/2}$. -/
theorem sum_integral_edgeRep_abs_rpow_le {G : MetricGraph V BEdge Ray} [Fact G.IsConnected]
    [Fintype BEdge] [Fintype Ray] [Nonempty Ray] (u : G.NoncompactGraphH1) {p : ℝ} (hp : 2 ≤ p) :
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u e x| ^ p) ≤
      (2 : ℝ) ^ ((p - 2) / 2) * ‖toL2 u‖ ^ (p / 2 + 1) * ‖toDerivL2 u‖ ^ (p / 2 - 1) := by
  have hnn : 0 ≤ ∑ r : Ray, ∫ x in Ioi 0, |rayRep u r x| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  linarith [sum_integral_abs_rpow_le u hp]
end AgmonAndGN
/-! ### 3. Weak Compactness, Local Uniform & Core $L^r$ Convergence, and Weak L.S.C. -/
section WeakConvergencePointwise
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
  {u : ℕ → G.NoncompactGraphH1} {u₀ : G.NoncompactGraphH1}
/-- Weak convergence in `G.NoncompactGraphH1` implies uniform convergence of `edgeRep`. -/
theorem tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) (e : BEdge) :
    TendstoUniformlyOn (fun n ↦ edgeRep (u n) e) (edgeRep u₀ e) atTop (Icc 0 (G.edgeLen e)) := by
  let projE : G.NoncompactGraphH1 →L[ℝ] G.NoncompactEdgeH1 (.inl e) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e)).comp
      G.noncompactH1Submodule.subtypeL
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (f.comp projE))
      |>.isBounded_range_of_toWeakSpace (𝕜 := ℝ))
  let C : ℝ := max C₀ ‖projE u₀‖ + 1; have hC_pos : 0 < C := by positivity
  have hnorm_sub (n : ℕ) : ‖toDerivL2 (u n - u₀) (.inl e)‖ ≤ 2 * C := by
    have h1 := ((toDerivL2_apply_edge (u n - u₀) e).symm ▸
      TauCeti.W1p.norm_gradient_le ((u n).1 (.inl e) - u₀.1 (.inl e))).trans
      (norm_sub_le (projE (u n)) (projE u₀))
    have hn_le : ‖projE (u n)‖ ≤ C₀ := hC₀ (projE (u n)) ⟨n, rfl⟩
    dsimp only [C]; linarith [h1, hn_le, le_max_left C₀ ‖projE u₀‖, le_max_right C₀ ‖projE u₀‖]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; let δ : ℝ := (ε / (4 * C)) ^ 2
  obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := G.edgeLen e)).elim_nhds_subcover
    (fun y ↦ ball y δ) (fun y _ ↦ ball_mem_nhds y (by positivity))
  have hpt (y : ℝ) (hy : y ∈ Icc 0 (G.edgeLen e)) :
      Tendsto (fun n ↦ edgeRep (u n) e y) atTop (𝓝 (edgeRep u₀ e y)) := by
    simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) hy, ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
        ((ContinuousMap.evalCLM ℝ (⟨y, hy⟩ : Icc 0 (G.edgeLen e))).comp (edgeRepMap e))
  have hfin : ∀ᶠ n in atTop, ∀ y ∈ s, |edgeRep (u n) e y - edgeRep u₀ e y| < ε / 2 := by
    rw [Finset.eventually_all]; intro y hy
    filter_upwards [(hpt y (hs_sub y hy)).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
      with n hn; simpa only [mem_ball, Real.dist_eq] using hn
  filter_upwards [hfin] with n hn x hx; obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hxy_abs : |x - y| < δ := by simpa only [mem_ball, Real.dist_eq] using hxy
  have hosc : |edgeRep (u n - u₀) e x - edgeRep (u n - u₀) e y| < ε / 2 :=
    calc |edgeRep (u n - u₀) e x - edgeRep (u n - u₀) e y|
        ≤ Real.sqrt |x - y| * (2 * C) := (abs_edgeRep_sub_le (u n - u₀) e hx (hs_sub y hy)).trans
          (mul_le_mul_of_nonneg_left (hnorm_sub n) (Real.sqrt_nonneg _))
      _ < Real.sqrt δ * (2 * C) := by gcongr
      _ = ε / 2 := by dsimp only [δ]; rw [Real.sqrt_sq (by positivity)]; field_simp; ring
  rw [Real.dist_eq, show edgeRep u₀ e x - edgeRep (u n) e x =
      -(edgeRep (u n - u₀) e x - edgeRep (u n - u₀) e y) -
        (edgeRep (u n) e y - edgeRep u₀ e y) by simp only [edgeRep_sub]; ring]
  have habs := abs_sub (-(edgeRep (u n - u₀) e x - edgeRep (u n - u₀) e y))
    (edgeRep (u n) e y - edgeRep u₀ e y)
  rw [_root_.abs_neg] at habs; linarith [hn y hy]

/-- Weak convergence implies uniform convergence of `rayRep` on `[0, a]`. -/
theorem tendstoUniformlyOn_rayRep_of_tendsto_toWeakSpace
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) (r : Ray) (a : ℝ) :
    TendstoUniformlyOn (fun n ↦ rayRep (u n) r) (rayRep u₀ r) atTop (Icc 0 a) := by
  let projR : G.NoncompactGraphH1 →L[ℝ]
      TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inr r)).comp
      G.noncompactH1Submodule.subtypeL
  exact TauCeti.W1p.tendstoUniformlyOn_halfLineEval_of_tendsto_toWeakSpace
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (f.comp projR)) a

/-- Weak convergence in `G.NoncompactGraphH1` implies pointwise convergence of `toPointFun`. -/
theorem tendsto_toPointFun_of_tendsto_toWeakSpace
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) (x : G.Point) :
    Tendsto (fun n ↦ toPointFun (u n) x) atTop (𝓝 (toPointFun u₀ x)) := by
  rcases x with v | ⟨e, t⟩ | ⟨r, t⟩
  · exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (vertexValL v)
  · exact (tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace hu e).tendsto_at
      (Ioo_subset_Icc_self t.2)
  · exact (tendstoUniformlyOn_rayRep_of_tendsto_toWeakSpace hu r t.1).tendsto_at ⟨t.2.le, le_rfl⟩
end WeakConvergencePointwise
section WeakConvergenceCore
variable {V BEdge Ray : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Ray}
  {u : ℕ → G.NoncompactGraphH1} {u₀ : G.NoncompactGraphH1}
private lemma tendsto_sum_univ {f : BEdge → ℕ → ℝ} {g : BEdge → ℝ}
    (h : ∀ e, Tendsto (f e) atTop (𝓝 (g e))) :
    Tendsto (fun n ↦ ∑ e : BEdge, f e n) atTop (𝓝 (∑ e : BEdge, g e)) := by
  classical
  refine Finset.univ.induction_on (by simp) fun e s he ih ↦ ?_
  simpa only [Finset.sum_insert he] using (h e).add ih

/-- Weak convergence implies strong $L^r$ (`r ≥ 1`) convergence on the bounded core. -/
theorem tendsto_sum_core_abs_sub_rpow_of_tendsto_toWeakSpace
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n ↦ ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      |edgeRep (u n) e x - edgeRep u₀ e x| ^ r) atTop (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  suffices hedge : ∀ e : BEdge, Tendsto (fun n ↦ ∫ x in Ioo 0 (G.edgeLen e),
      |edgeRep (u n) e x - edgeRep u₀ e x| ^ r) atTop (𝓝 0) by
    simpa only [Finset.sum_const_zero] using tendsto_sum_univ hedge
  intro e; have hlen : 0 < G.edgeLen e := G.edgeLen_pos e; rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := (ε / (2 * G.edgeLen e)) ^ (1 / r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace hu e) η
    (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ∫ x in Ioo 0 (G.edgeLen e), |edgeRep (u n) e x - edgeRep u₀ e x| ^ r ≤ ε / 2 :=
    calc ∫ x in Ioo 0 (G.edgeLen e), |edgeRep (u n) e x - edgeRep u₀ e x| ^ r
        ≤ ∫ _ in Ioo 0 (G.edgeLen e), η ^ r := setIntegral_mono_on
          (by simpa only [edgeRep_sub] using integrableOn_edgeRep_abs_rpow (u n - u₀) e hr0.le)
          (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioo fun x hx ↦ by
            have hlt := hN n hn x (Ioo_subset_Icc_self hx); rw [Real.dist_eq, abs_sub_comm] at hlt
            exact Real.rpow_le_rpow (abs_nonneg _) hlt.le hr0.le
      _ = ε / 2 := by
          have hηr : η ^ r = ε / (2 * G.edgeLen e) := by dsimp only [η]; rw [← Real.rpow_mul
            (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
          rw [hηr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero,
            max_eq_left hlen.le]; field_simp
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]; linarith

/-- Weak convergence passes to the limit in the bounded-core power nonlinearity pairing. -/
theorem tendsto_sum_core_rpow_mul_of_tendsto_toWeakSpace
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) {p : ℝ} (hp : 2 ≤ p)
    (w : G.NoncompactGraphH1) :
    Tendsto (fun n ↦ ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        |edgeRep (u n) e x| ^ (p - 2) * edgeRep (u n) e x * edgeRep w e x) atTop
      (𝓝 (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        |edgeRep u₀ e x| ^ (p - 2) * edgeRep u₀ e x * edgeRep w e x)) := by
  refine tendsto_sum_univ fun e ↦ ?_; let μ := volume.restrict (Ioo 0 (G.edgeLen e))
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  let ϕ : ℝ → ℝ := fun t ↦ |t| ^ (p - 2) * t; have hϕ : Continuous ϕ :=
    (continuous_id.abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp)).mul continuous_id
  let M₀ : ℝ := ‖edgeRepMap e u₀‖ + 1; let B : ℝ := M₀ ^ (p - 2) * M₀ * ‖edgeRepMap e w‖
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ B)
    (Eventually.of_forall fun n ↦
      ((hϕ.comp (continuous_edgeRep (u n) e)).mul (continuous_edgeRep w e)).aestronglyMeasurable)
    ?_ (integrable_const B) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace hu e) 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc := Ioo_subset_Icc_self hx
    have hmap (v : G.NoncompactGraphH1) : |edgeRep v e x| ≤ ‖edgeRepMap e v‖ := by
      simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) hxIcc, Real.norm_eq_abs] using
        (edgeRepMap e v).norm_coe_le_norm ⟨x, hxIcc⟩
    have hun_le : |edgeRep (u n) e x| ≤ M₀ := by
      have hdist := hn x hxIcc; rw [Real.dist_eq, abs_sub_comm] at hdist; dsimp only [M₀]
      linarith [hmap u₀, abs_sub_abs_le_abs_sub (edgeRep (u n) e x) (edgeRep u₀ e x)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (p - 2))]
    exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hun_le (sub_nonneg.mpr hp))
      hun_le (abs_nonneg _) (Real.rpow_nonneg hM₀_nn _)) (hmap w) (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hM₀_nn _) hM₀_nn)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ((hϕ.tendsto _).comp ((tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace hu e).tendsto_at
      (Ioo_subset_Icc_self hx))).mul_const (edgeRep w e x)
end WeakConvergenceCore
section WeakCompactnessAndLSC
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}
private lemma norm_map_sq_le_liminf_of_tendsto_toWeakSpace {u : ℕ → G.NoncompactGraphH1}
    {u₀ : G.NoncompactGraphH1} (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n))
      atTop (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀)))
    (T : G.NoncompactGraphH1 →L[ℝ] G.NoncompactGraphL2) :
    ‖T u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖T (u n)‖ ^ 2) atTop := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hu.isBounded_range_of_toWeakSpace (𝕜 := ℝ))
  have hinner : Tendsto (fun n ↦ ⟪T u₀, T (u n)⟫_ℝ) atTop (𝓝 (‖T u₀‖ ^ 2)) := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
      using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu ((innerSL ℝ (T u₀)).comp T)
  have hlhs : Tendsto (fun n ↦ 2 * ⟪T u₀, T (u n)⟫_ℝ - ‖T u₀‖ ^ 2) atTop (𝓝 (‖T u₀‖ ^ 2)) := by
    convert (hinner.const_mul 2).sub_const (‖T u₀‖ ^ 2) using 1; congr 1; ring
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖T (u n)‖ ^ 2) :=
    ⟨(‖T‖ * max C 0) ^ 2, eventually_map.mpr (Eventually.of_forall fun n ↦
      pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left
        ((hC _ (mem_range_self n)).trans (le_max_left C 0)) (norm_nonneg T))) 2)⟩
  rw [← hlhs.liminf_eq]; refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    hlhs.isBoundedUnder_ge hbdd.isCoboundedUnder_ge
  have hsq := norm_sub_sq_real (T (u n)) (T u₀)
  rw [real_inner_comm] at hsq; linarith [sq_nonneg ‖T (u n) - T u₀‖]

/-- Weak lower semicontinuity of `‖toDerivL2 ·‖ ^ 2` on `G.NoncompactGraphH1`. -/
theorem norm_toDerivL2_sq_le_liminf_of_tendsto_toWeakSpace {u : ℕ → G.NoncompactGraphH1}
    {u₀ : G.NoncompactGraphH1} (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n))
      atTop (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) :
    ‖toDerivL2 u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖toDerivL2 (u n)‖ ^ 2) atTop :=
  norm_map_sq_le_liminf_of_tendsto_toWeakSpace hu toDerivL2

/-- Weak lower semicontinuity of `‖toL2 ·‖ ^ 2` on `G.NoncompactGraphH1`. -/
theorem norm_toL2_sq_le_liminf_of_tendsto_toWeakSpace {u : ℕ → G.NoncompactGraphH1}
    {u₀ : G.NoncompactGraphH1} (hu : Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n))
      atTop (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀))) :
    ‖toL2 u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖toL2 (u n)‖ ^ 2) atTop :=
  norm_map_sq_le_liminf_of_tendsto_toWeakSpace hu toL2

/-- Every norm-bounded sequence in `G.NoncompactGraphH1` admits a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace {u : ℕ → G.NoncompactGraphH1} {R : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ R) : ∃ (φ : ℕ → ℕ) (u₀ : G.NoncompactGraphH1), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ G.NoncompactGraphH1 u₀)) := by
  have hrefl := TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    (𝕜 := ℝ) (E := G.NoncompactGraphH1)
  obtain ⟨-, ⟨u₀, -, rfl⟩, φ, hφ_mono, hφ_weak⟩ := (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R))
      (x := fun n ↦ toWeakSpace ℝ G.NoncompactGraphH1 (u n))
      fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu n))
  exact ⟨φ, u₀, hφ_mono, hφ_weak⟩
end WeakCompactnessAndLSC
end NoncompactGraphH1
/-! ### 4. Connectedness of `starRayGraph` and Sharp Agmon Witness -/
/-- `starRayGraph Ray` is connected for any ray index type `Ray`. -/
theorem isConnected_starRayGraph (Ray : Type*) : (starRayGraph Ray).IsConnected :=
  ⟨⟨()⟩, isPreconnected_starRayGraph Ray⟩

/-- `Fact` instance witnessing connectedness of `starRayGraph Ray`. -/
instance instFactIsConnectedStarRayGraph (Ray : Type*) :
    Fact (starRayGraph Ray).IsConnected := ⟨isConnected_starRayGraph Ray⟩

/-- Sharpness witness on `starRayGraph PUnit.{1}` attaining equality in the global Agmon bounds. -/
theorem exists_starRayGraph_agmon_sharp_witness : let G := starRayGraph PUnit.{1}
    ∃ u : G.NoncompactGraphH1, u ≠ 0 ∧ ‖u‖ = 1 ∧ NoncompactGraphH1.toPointFun u (.vertex ()) = 1 ∧
      (NoncompactGraphH1.toPointFun u (.vertex ())) ^ 2 =
        2 * ‖NoncompactGraphH1.toL2 u‖ * ‖NoncompactGraphH1.toDerivL2 u‖ ∧
      |NoncompactGraphH1.toPointFun u (.vertex ())| = ‖u‖ := by
  let G := starRayGraph PUnit.{1}
  let uRaw : G.NoncompactRawH1 := WithLp.toLp 2 fun x : Empty ⊕ PUnit.{1} ↦ match x with
    | .inl e => e.elim | .inr _ => TauCeti.W1p.halfLineExp
  have huMem : uRaw ∈ G.noncompactH1Submodule := by
    rw [mem_noncompactH1Submodule_iff]
    rintro ⟨⟩ (⟨e, _⟩ | ⟨e, _⟩ | ⟨⟨⟩, _⟩) (⟨e, _⟩ | ⟨e, _⟩ | ⟨⟨⟩, _⟩)
    all_goals first | exact e.elim | rfl
  let u : G.NoncompactGraphH1 := ⟨uRaw, huMem⟩
  have hu_norm : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp ?_; change ‖uRaw‖ ^ 2 = 1 ^ 2
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_empty, zero_add,
      Fintype.sum_unique]
    change ‖TauCeti.W1p.halfLineExp‖ ^ 2 = 1 ^ 2; rw [TauCeti.W1p.norm_halfLineExp]
  have hu_v0 : NoncompactGraphH1.toPointFun u (.vertex ()) = 1 := by
    rw [NoncompactGraphH1.toPointFun_vertex,
      NoncompactGraphH1.vertexVal_eq_noncompactHalfEdgeTraceL u (.ray ⟨⟩ rfl),
      noncompactHalfEdgeTraceL_ray]; exact TauCeti.W1p.halfLineEval_halfLineExp_zero
  have hu_agmon : (NoncompactGraphH1.toPointFun u (.vertex ())) ^ 2 =
      2 * ‖NoncompactGraphH1.toL2 u‖ * ‖NoncompactGraphH1.toDerivL2 u‖ := by
    apply le_antisymm (NoncompactGraphH1.toPointFun_sq_le u (.vertex ()))
    have hnorm := NoncompactGraphH1.norm_sq_eq_add u
    rw [hu_norm, one_pow] at hnorm; rw [hu_v0, one_pow]
    linarith [sq_nonneg (‖NoncompactGraphH1.toL2 u‖ - ‖NoncompactGraphH1.toDerivL2 u‖)]
  exact ⟨u, fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm,
    hu_norm, hu_v0, hu_agmon, by rw [hu_v0, hu_norm, abs_one]⟩
end MetricGraph
