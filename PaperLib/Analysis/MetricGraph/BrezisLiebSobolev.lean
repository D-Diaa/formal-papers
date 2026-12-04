module

public import PaperLib.Analysis.MetricGraph.Sobolev
public import PaperLib.Analysis.Sobolev.HalfLine

import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Real $L^2$ and $H^1$ Spaces, Brezis--Lieb Splitting, and Ray Cutoffs on Metric Multigraphs

This module develops real $L^2(\mathcal{G}; \mathbb{R})$ and continuous first-order Sobolev
$H^1(\mathcal{G}; \mathbb{R})$ spaces on general metric multigraphs
`G : _root_.MetricGraph V BEdge Ray` carrying bounded edges and unbounded half-line rays,
under standard Lean axioms. It provides the rayless core skeleton, edge-and-ray $\ell^2$ direct
sum, vertex-continuity trace conditions, Morrey $1/2$-Hölder and global $L^\infty$ bounds,
Stampacchia modulus contraction, $L^p$ energy and Brezis--Lieb weak-convergence splitting, and
linear origin cutoffs for half-line profiles.

## Main definitions

- `PaperLib.MetricGraph.raylessCore`, `PaperLib.MetricGraph.GenGraphL2`,
  `PaperLib.MetricGraph.GenGraphL2.edgePart`, `PaperLib.MetricGraph.GenGraphL2.rayPart`
- `PaperLib.MetricGraph.GenRayH1`, `PaperLib.MetricGraph.AmbientGraphH1`,
  `PaperLib.MetricGraph.genHalfEdgeTraceL`, `PaperLib.MetricGraph.genGraphH1Submodule`,
  `PaperLib.MetricGraph.GenGraphH1`
- `PaperLib.MetricGraph.GenGraphH1.toL2`, `PaperLib.MetricGraph.GenGraphH1.toDerivL2`,
  `PaperLib.MetricGraph.GenGraphH1.edgeRepMap`, `PaperLib.MetricGraph.GenGraphH1.edgeRep`,
  `PaperLib.MetricGraph.GenGraphH1.rayRep`, `PaperLib.MetricGraph.GenGraphH1.vertexValL`,
  `PaperLib.MetricGraph.GenGraphH1.vertexVal`, `PaperLib.MetricGraph.GenGraphH1.toPointFun`,
  `PaperLib.MetricGraph.GenGraphH1.supNorm`, `PaperLib.MetricGraph.GenGraphH1.abs`,
  `PaperLib.MetricGraph.GenGraphH1.lpEnergy`
- `PaperLib.MetricGraph.rayCutoffLinear`, `PaperLib.MetricGraph.GenGraphH1.ofRayZeroOrigin`

## Main results

- `PaperLib.MetricGraph.inner_genGraphL2_eq_sum`,
  `PaperLib.MetricGraph.norm_sq_genGraphL2_eq_sum`,
  `PaperLib.MetricGraph.not_finiteDimensional_genGraphL2`
- `PaperLib.MetricGraph.mem_genGraphH1Submodule_iff`,
  `PaperLib.MetricGraph.isClosed_genGraphH1Submodule`
- `PaperLib.MetricGraph.GenGraphH1.norm_sq_eq_add`,
  `PaperLib.MetricGraph.GenGraphH1.inner_eq_add`,
  `PaperLib.MetricGraph.GenGraphH1.injective_toL2`,
  `PaperLib.MetricGraph.GenGraphH1.abs_edgeRep_sub_le`,
  `PaperLib.MetricGraph.GenGraphH1.abs_rayRep_sub_le`,
  `PaperLib.MetricGraph.GenGraphH1.supNorm_le_mul_norm`,
  `PaperLib.MetricGraph.GenGraphH1.norm_abs`
- `PaperLib.MetricGraph.GenGraphH1.tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace`,
  `PaperLib.MetricGraph.GenGraphH1.tendstoUniformlyOn_rayRep_of_tendsto_toWeakSpace`,
  `PaperLib.MetricGraph.GenGraphH1.norm_toL2_sq_le_liminf_of_tendsto_toWeakSpace`,
  `PaperLib.MetricGraph.GenGraphH1.norm_toDerivL2_sq_le_liminf_of_tendsto_toWeakSpace`,
  `PaperLib.MetricGraph.GenGraphH1.tendsto_norm_toL2_sq_sub_of_tendsto_toWeakSpace`,
  `PaperLib.MetricGraph.GenGraphH1.tendsto_norm_toDerivL2_sq_sub_of_tendsto_toWeakSpace`,
  `PaperLib.MetricGraph.GenGraphH1.tendsto_lpEnergy_sub_of_tendsto_toWeakSpace`
- `PaperLib.MetricGraph.halfLineEval_rayCutoffLinear_zero`,
  `PaperLib.MetricGraph.norm_value_rayCutoffLinear_le`,
  `PaperLib.MetricGraph.setIntegral_gradient_sq_rayCutoffLinear_Ioo_le`,
  `PaperLib.MetricGraph.GenGraphH1.ofRayZeroOrigin_eq`

## References

- G. Berkolaiko and P. Kuchment, *Introduction to Quantum Graphs*, Math. Surveys Monogr. **186**,
  AMS, 2012, DOI `10.1090/surv/186`.
- R. Adami, E. Serra, and P. Tilli, *NLS ground states on graphs*, Calc. Var. Partial
  Differential Equations **54** (2015), 743--761 (online 2014),
  DOI `10.1007/s00526-014-0804-z`.
- R. Adami, E. Serra, and P. Tilli, *Threshold phenomena and existence results for NLS ground
  states on metric graphs*, J. Funct. Anal. **271** (2016), 201--223,
  DOI `10.1016/j.jfa.2016.04.004`.
- T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Math. **10**, AMS,
  2003, DOI `10.1090/cln/010`.
-/

public section

namespace PaperLib.MetricGraph

open _root_.MetricGraph
open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval

/-! ### 1. Rayless core and general-graph $L^2(\mathcal{G}; \mathbb{R})$ -/

section GenGraphL2Basic
variable {V BEdge Ray : Type*}
/-- Rayless compact-core skeleton of `G`, keeping vertices and bounded edges while dropping rays. -/
@[expose] def raylessCore (G : _root_.MetricGraph V BEdge Ray) : _root_.MetricGraph V BEdge Empty :=
  ⟨G.src, G.tgt, G.edgeLenPos, Empty.elim⟩
lemma raylessCore_def (G : _root_.MetricGraph V BEdge Ray) :
    raylessCore G = ⟨G.src, G.tgt, G.edgeLenPos, Empty.elim⟩ := rfl
@[simp, grind =] lemma raylessCore_src (G : _root_.MetricGraph V BEdge Ray) :
    (raylessCore G).src = G.src := rfl
@[simp, grind =] lemma raylessCore_tgt (G : _root_.MetricGraph V BEdge Ray) :
    (raylessCore G).tgt = G.tgt := rfl
@[simp, grind =] lemma raylessCore_edgeLen (G : _root_.MetricGraph V BEdge Ray) (e : BEdge) :
    (raylessCore G).edgeLen e = G.edgeLen e := rfl
/-- Real $L^2(\mathcal{G}; \mathbb{R})$ on `G` as the $\ell^2$ direct sum of bounded-edge
$L^2(0, \ell_e)$ and ray $L^2(0, \infty)$ spaces. -/
@[expose] def GenGraphL2 (G : _root_.MetricGraph V BEdge Ray) : Type _ :=
  WithLp 2 ((PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
    (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))
noncomputable instance instAddCommGroupGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    AddCommGroup (GenGraphL2 G) := inferInstanceAs (AddCommGroup (WithLp 2 ((PiLp 2 fun e : BEdge ↦
  Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
  (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))
noncomputable instance instModuleGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    Module ℝ (GenGraphL2 G) := inferInstanceAs (Module ℝ (WithLp 2 ((PiLp 2 fun e : BEdge ↦
  Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
  (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))
noncomputable instance instTopologicalSpaceGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    TopologicalSpace (GenGraphL2 G) := inferInstanceAs (TopologicalSpace (WithLp 2
  ((PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
    (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))
noncomputable instance instUniformSpaceGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    UniformSpace (GenGraphL2 G) := inferInstanceAs (UniformSpace (WithLp 2
  ((PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
    (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))
instance instCompleteSpaceGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    CompleteSpace (GenGraphL2 G) := inferInstanceAs (CompleteSpace (WithLp 2
  ((PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
    (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))

namespace GenGraphL2
/-- Continuous linear projection onto the bounded-edge $L^2$ component of `GenGraphL2 G`. -/
@[expose] noncomputable def edgePart {G : _root_.MetricGraph V BEdge Ray} :
    GenGraphL2 G →L[ℝ] PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e))) :=
  WithLp.fstL 2 ℝ _ _
lemma edgePart_def {G : _root_.MetricGraph V BEdge Ray} : (edgePart (G :=
    G)) = WithLp.fstL 2 ℝ _ _ := rfl
lemma edgePart_eq_fst {G : _root_.MetricGraph V BEdge Ray} (f : GenGraphL2 G) : edgePart f =
    f.fst := rfl
@[simp, grind =] lemma edgePart_toLp {G : _root_.MetricGraph V BEdge Ray}
    (fe : PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e))))
    (fr : PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    edgePart (G := G) (WithLp.toLp 2 (fe, fr)) = fe := rfl
/-- Continuous linear projection onto the ray $L^2$ component of `GenGraphL2 G`. -/
@[expose] noncomputable def rayPart {G : _root_.MetricGraph V BEdge Ray} :
    GenGraphL2 G →L[ℝ] PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  WithLp.sndL 2 ℝ _ _
lemma rayPart_def {G : _root_.MetricGraph V BEdge Ray} : (rayPart (G := G)) = WithLp.sndL 2 ℝ _ _ :=
    rfl
lemma rayPart_eq_snd {G : _root_.MetricGraph V BEdge Ray} (f : GenGraphL2 G) : rayPart f = f.snd :=
    rfl
@[simp, grind =] lemma rayPart_toLp {G : _root_.MetricGraph V BEdge Ray}
    (fe : PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e))))
    (fr : PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    rayPart (G := G) (WithLp.toLp 2 (fe, fr)) = fr := rfl
/-- Two elements of `GenGraphL2 G` are equal iff all bounded-edge and ray components coincide. -/
@[ext] theorem ext {G : _root_.MetricGraph V BEdge Ray} {f g : GenGraphL2 G}
    (he : ∀ e, edgePart f e = edgePart g e) (hr : ∀ r, rayPart f r = rayPart g r) : f = g :=
  WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext he) (PiLp.ext hr))
end GenGraphL2

/-- On any metric multigraph with at least one bounded edge or ray, `GenGraphL2 G` is
infinite-dimensional. -/
theorem not_finiteDimensional_genGraphL2 (G : _root_.MetricGraph V BEdge Ray)
    [Nonempty (BEdge ⊕ Ray)] : ¬ FiniteDimensional ℝ (GenGraphL2 G) := by
  obtain ⟨e₀ | r₀⟩ := ‹Nonempty (BEdge ⊕ Ray)›
  · have : Nonempty BEdge := ⟨e₀⟩; intro hfin
    let proj : GenGraphL2 G →ₗ[ℝ] (raylessCore G).GraphL2 := WithLp.fstₗ 2 ℝ _ _
    exact (raylessCore G).not_finiteDimensional_graphL2 (proj.finiteDimensional_of_surjective
      (LinearMap.range_eq_top.mpr fun y ↦ ⟨WithLp.toLp 2 (y, 0), rfl⟩))
  · intro hfin
    let proj : GenGraphL2 G →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
      (PiLp.projₗ 2 (fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) r₀).comp
        (WithLp.sndₗ 2 ℝ _ _)
    exact L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure ℝ) isOpen_Ioi
      ⟨1, zero_lt_one⟩ (proj.finiteDimensional_of_surjective (LinearMap.range_eq_top.mpr fun y ↦ by
        classical
        let fr : PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :=
          PiLp.single 2 r₀ y
        let w : GenGraphL2 G := WithLp.toLp 2 (0, fr)
        exact ⟨w, by change fr r₀ = y; simp [fr]⟩))
end GenGraphL2Basic

section GenGraphL2Fintype
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray]
noncomputable instance instNormedAddCommGroupGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    NormedAddCommGroup (GenGraphL2 G) := inferInstanceAs (NormedAddCommGroup (WithLp 2
  ((PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
    (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))
noncomputable instance instInnerProductSpaceGenGraphL2 (G : _root_.MetricGraph V BEdge Ray) :
    InnerProductSpace ℝ (GenGraphL2 G) := inferInstanceAs (InnerProductSpace ℝ (WithLp 2
  ((PiLp 2 fun e : BEdge ↦ Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) ×
    (PiLp 2 fun _ : Ray ↦ Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))))))
/-- Inner-product sum formula on `GenGraphL2 G` for finite-edge, finite-ray metric multigraphs. -/
theorem inner_genGraphL2_eq_sum {G : _root_.MetricGraph V BEdge Ray} (f g : GenGraphL2 G) :
    ⟪f, g⟫_ℝ = (∑ e : BEdge,
        ∫ x in Ioo 0 (G.edgeLen e), GenGraphL2.edgePart f e x * GenGraphL2.edgePart g e x) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), GenGraphL2.rayPart f r x * GenGraphL2.rayPart g r x := by
  erw [WithLp.prod_inner_apply]; congr 1
  · exact inner_graphL2_eq_sum (G := raylessCore G) f.fst g.fst
  · rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [L2.inner_def]; refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change ⟪f.snd r x, g.snd r x⟫_ℝ = _
    rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
/-- Squared-norm sum formula on `GenGraphL2 G` for finite-edge, finite-ray metric multigraphs. -/
theorem norm_sq_genGraphL2_eq_sum {G : _root_.MetricGraph V BEdge Ray} (f : GenGraphL2 G) :
    ‖f‖ ^ 2 = (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), (GenGraphL2.edgePart f e x) ^ 2) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), (GenGraphL2.rayPart f r x) ^ 2 := by
  erw [WithLp.prod_norm_sq_eq_of_L2]; congr 1
  · exact norm_sq_graphL2_eq_sum (G := raylessCore G) f.fst
  · rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (f.snd r), ← GenGraphL2.rayPart_eq_snd]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq_abs])
end GenGraphL2Fintype

/-! ### 2. Ambient $H^1$ direct sum, half-edge traces, and continuous Sobolev space -/

/-- First-order real Hilbert Sobolev space $H^1(0, \infty) = W^{1,2}(0, \infty)$ on a ray. -/
abbrev GenRayH1 : Type := TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2

section GenGraphH1Defs
variable {V BEdge Ray : Type*}
/-- Ambient decoupled $H^1$ direct sum on `G`, reusing `_root_.MetricGraph.EdgeH1` on
`raylessCore G`. -/
@[expose] def AmbientGraphH1 (G : _root_.MetricGraph V BEdge Ray) : Type _ :=
  WithLp 2 ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))
noncomputable instance instAddCommGroupAmbientGraphH1 (G : _root_.MetricGraph V BEdge Ray) :
    AddCommGroup (AmbientGraphH1 G) := inferInstanceAs (AddCommGroup
  (WithLp 2 ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
noncomputable instance instModuleAmbientGraphH1 (G : _root_.MetricGraph V BEdge Ray) :
    Module ℝ (AmbientGraphH1 G) := inferInstanceAs (Module ℝ
  (WithLp 2 ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
noncomputable instance instTopologicalSpaceAmbientGraphH1 (G : _root_.MetricGraph V BEdge Ray) :
    TopologicalSpace (AmbientGraphH1 G) := inferInstanceAs (TopologicalSpace
  (WithLp 2 ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
noncomputable instance instUniformSpaceAmbientGraphH1 (G : _root_.MetricGraph V BEdge Ray) :
    UniformSpace (AmbientGraphH1 G) := inferInstanceAs (UniformSpace
  (WithLp 2 ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
instance instCompleteSpaceAmbientGraphH1 (G : _root_.MetricGraph V BEdge Ray) :
    CompleteSpace (AmbientGraphH1 G) := inferInstanceAs (CompleteSpace
  (WithLp 2 ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
noncomputable instance instNormedAddCommGroupAmbientGraphH1 [Fintype BEdge] [Fintype Ray]
    (G : _root_.MetricGraph V BEdge Ray) : NormedAddCommGroup (AmbientGraphH1 G) := inferInstanceAs
  (NormedAddCommGroup (WithLp 2
    ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
noncomputable instance instInnerProductSpaceAmbientGraphH1 [Fintype BEdge] [Fintype Ray]
    (G : _root_.MetricGraph V BEdge Ray) : InnerProductSpace ℝ (AmbientGraphH1 G) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2
    ((PiLp 2 (raylessCore G).EdgeH1) × (PiLp 2 fun _ : Ray ↦ GenRayH1))))
/-- Continuous linear evaluation along an incident half-edge at vertex `v` (`0` for outgoing
bounded edges and rays, `G.edgeLen e` for incoming bounded edges). -/
@[expose] noncomputable def genHalfEdgeTraceL (G : _root_.MetricGraph V BEdge Ray) {v : V} :
    G.IncidHalfEdge v → (AmbientGraphH1 G →L[ℝ] ℝ)
  | .outEdge e _ => (ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩).comp
      (((raylessCore G).edgeH1RepMap e).comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := (raylessCore G).EdgeH1) e).comp (WithLp.fstL 2 ℝ _ _)))
  | .inEdge e _ => (ContinuousMap.evalCLM ℝ ⟨G.edgeLen e, right_mem_Icc.mpr
      (G.edgeLen_nonneg e)⟩).comp (((raylessCore G).edgeH1RepMap e).comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := (raylessCore G).EdgeH1) e).comp (WithLp.fstL 2 ℝ _ _)))
  | .ray r _ => (TauCeti.W1p.halfLineEvalCLM 0 le_rfl).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Ray ↦ GenRayH1) r).comp (WithLp.sndL 2 ℝ _ _))
@[simp, grind =] lemma genHalfEdgeTraceL_outEdge {G : _root_.MetricGraph V BEdge Ray} {v : V}
  (e : BEdge)
    (he : G.src e = v) (u : AmbientGraphH1 G) : genHalfEdgeTraceL G (.outEdge e he) u =
      (raylessCore G).edgeH1RepMap e (u.fst e) ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ := rfl
@[simp, grind =] lemma genHalfEdgeTraceL_inEdge {G : _root_.MetricGraph V BEdge Ray} {v : V}
  (e : BEdge)
    (he : G.tgt e = v) (u : AmbientGraphH1 G) : genHalfEdgeTraceL G (.inEdge e he) u =
      (raylessCore G).edgeH1RepMap e (u.fst e)
        ⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ := rfl
@[simp, grind =] lemma genHalfEdgeTraceL_ray {G : _root_.MetricGraph V BEdge Ray} {v : V} (r : Ray)
    (hr : G.rayOrigin r = v) (u : AmbientGraphH1 G) :
    genHalfEdgeTraceL G (.ray r hr) u = TauCeti.W1p.halfLineEval (u.snd r) 0 := rfl
/-- Closed Hilbert submodule $H^1(\mathcal{G}; \mathbb{R}) \le \mathrm{AmbientGraphH1}(G)$ cut
out by agreement of all incident half-edge traces at every vertex `v : V`. -/
@[expose] noncomputable def genGraphH1Submodule (G : _root_.MetricGraph V BEdge Ray) :
    Submodule ℝ (AmbientGraphH1 G) :=
  ⨅ (v : V) (h₁ : G.IncidHalfEdge v) (h₂ : G.IncidHalfEdge v),
    LinearMap.ker (genHalfEdgeTraceL G h₁ - genHalfEdgeTraceL G h₂).toLinearMap
lemma genGraphH1Submodule_def (G : _root_.MetricGraph V BEdge Ray) : genGraphH1Submodule G =
    ⨅ (v : V) (h₁ : G.IncidHalfEdge v) (h₂ : G.IncidHalfEdge v),
      LinearMap.ker (genHalfEdgeTraceL G h₁ - genHalfEdgeTraceL G h₂).toLinearMap := rfl
@[grind =] theorem mem_genGraphH1Submodule_iff {G : _root_.MetricGraph V BEdge Ray}
    {u : AmbientGraphH1 G} : u ∈ genGraphH1Submodule G ↔
      ∀ (v : V) (h₁ h₂ : G.IncidHalfEdge v), genHalfEdgeTraceL G h₁ u = genHalfEdgeTraceL G h₂ u :=
  by simp [genGraphH1Submodule_def, sub_eq_zero]
/-- The vertex-continuity submodule `genGraphH1Submodule G` is closed in `AmbientGraphH1 G`. -/
theorem isClosed_genGraphH1Submodule (G : _root_.MetricGraph V BEdge Ray) :
    IsClosed (genGraphH1Submodule G : Set (AmbientGraphH1 G)) := by
  rw [genGraphH1Submodule_def]; simp_rw [Submodule.coe_iInf]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun h₁ ↦ isClosed_iInter fun h₂ ↦
    (genHalfEdgeTraceL G h₁ - genHalfEdgeTraceL G h₂).isClosed_ker
/-- Continuous first-order real Sobolev space $H^1(\mathcal{G}; \mathbb{R})$ on `G`. -/
abbrev GenGraphH1 (G : _root_.MetricGraph V BEdge Ray) : Type _ := genGraphH1Submodule G
/-- `GenGraphH1 G` is complete as a closed submodule of the complete space `AmbientGraphH1 G`. -/
instance instCompleteSpaceGenGraphH1 (G : _root_.MetricGraph V BEdge Ray)
    : CompleteSpace (GenGraphH1 G) :=
  (isClosed_genGraphH1Submodule G).completeSpace_coe
end GenGraphH1Defs

/-! ### 3. Continuous representatives, vertex traces, Morrey bounds, and supremum norm -/

namespace GenGraphH1

section BasicAPI
variable {V BEdge Ray : Type*} {G : _root_.MetricGraph V BEdge Ray}
private noncomputable def edgeProjL (e : BEdge) : GenGraphH1 G →L[ℝ] (raylessCore G).EdgeH1 e :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := (raylessCore G).EdgeH1) e).comp
    ((WithLp.fstL 2 ℝ _ _).comp (genGraphH1Submodule G).subtypeL)
private noncomputable def rayProjL (r : Ray) : GenGraphH1 G →L[ℝ] GenRayH1 :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Ray ↦ GenRayH1) r).comp
    ((WithLp.sndL 2 ℝ _ _).comp (genGraphH1Submodule G).subtypeL)
private noncomputable def mapToGenGraphL2
    (F₁ : PiLp 2 (raylessCore G).EdgeH1 →L[ℝ] (raylessCore G).GraphL2)
    (F₂ : GenRayH1 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    GenGraphH1 G →L[ℝ] GenGraphL2 G :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((F₁.comp (WithLp.fstL 2 ℝ _ _)).prod
      (((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦ F₂.comp (PiLp.proj (p := 2) (𝕜 := ℝ) _ r))).comp
          (WithLp.sndL 2 ℝ _ _)))).comp (genGraphH1Submodule G).subtypeL
/-- Continuous linear value inclusion
$H^1(\mathcal{G}; \mathbb{R}) \to L^2(\mathcal{G}; \mathbb{R})$. -/
noncomputable def toL2 : GenGraphH1 G →L[ℝ] GenGraphL2 G :=
  mapToGenGraphL2 (raylessCore G).graphH1ToL2 TauCeti.W1p.valueL
@[simp, grind =] lemma edgePart_toL2 (u : GenGraphH1 G) (e : BEdge) :
    GenGraphL2.edgePart (toL2 u) e = TauCeti.W1p.value (u.1.fst e) :=
  (raylessCore G).graphH1ToL2_apply u.1.fst e
@[simp, grind =] lemma rayPart_toL2 (u : GenGraphH1 G) (r : Ray) :
    GenGraphL2.rayPart (toL2 u) r = TauCeti.W1p.value (u.1.snd r) :=
  TauCeti.W1p.valueL_apply (u.1.snd r)
lemma toL2_def (u : GenGraphH1 G) : toL2 u = WithLp.toLp 2 ((raylessCore G).graphH1ToL2 u.1.fst,
    WithLp.toLp 2 fun r ↦ TauCeti.W1p.value (u.1.snd r)) := GenGraphL2.ext
  (fun e ↦ (edgePart_toL2 u e).trans ((raylessCore G).graphH1ToL2_apply _ e).symm) (rayPart_toL2 u)
/-- Continuous linear weak-derivative map
$H^1(\mathcal{G}; \mathbb{R}) \to L^2(\mathcal{G}; \mathbb{R})$. -/
noncomputable def toDerivL2 : GenGraphH1 G →L[ℝ] GenGraphL2 G :=
  mapToGenGraphL2 (raylessCore G).graphH1ToDerivL2 TauCeti.W1p.gradientL
@[simp, grind =] lemma edgePart_toDerivL2 (u : GenGraphH1 G) (e : BEdge) :
    GenGraphL2.edgePart (toDerivL2 u) e = TauCeti.W1p.gradient (u.1.fst e) :=
  (raylessCore G).graphH1ToDerivL2_apply u.1.fst e
@[simp, grind =] lemma rayPart_toDerivL2 (u : GenGraphH1 G) (r : Ray) :
    GenGraphL2.rayPart (toDerivL2 u) r = TauCeti.W1p.gradient (u.1.snd r) :=
  TauCeti.W1p.gradientL_apply (u.1.snd r)
lemma toDerivL2_def (u : GenGraphH1 G) : toDerivL2 u = WithLp.toLp 2
    ((raylessCore G).graphH1ToDerivL2 u.1.fst, WithLp.toLp 2 fun r ↦
      TauCeti.W1p.gradient (u.1.snd r)) := GenGraphL2.ext (fun e ↦ (edgePart_toDerivL2 u e).trans
  ((raylessCore G).graphH1ToDerivL2_apply _ e).symm) (rayPart_toDerivL2 u)
/-- `GenGraphH1.toL2` is injective: equal $L^2$ images imply equality in `GenGraphH1 G`. -/
theorem injective_toL2 : Function.Injective (toL2 (G := G)) := fun _ _ h ↦ Subtype.ext <|
  WithLp.ofLp_injective 2 <| Prod.ext
    (PiLp.ext fun e ↦ TauCeti.W1p.ext_value <| by
      have he := congrArg (fun f : GenGraphL2 G ↦ GenGraphL2.edgePart f e) h
      rwa [edgePart_toL2, edgePart_toL2] at he)
    (PiLp.ext fun r ↦ TauCeti.W1p.ext_value <| by
      have hr := congrArg (fun f : GenGraphL2 G ↦ GenGraphL2.rayPart f r) h
      rwa [rayPart_toL2, rayPart_toL2] at hr)
private def liftRaylessHalfEdge {v : V} : (raylessCore G).IncidHalfEdge v → G.IncidHalfEdge v
  | .outEdge e he => .outEdge e he | .inEdge e he => .inEdge e he | .ray r _ => r.elim
private noncomputable def toRaylessFormDomainL : GenGraphH1 G →L[ℝ] (raylessCore G).FormDomain ∅ :=
  ((WithLp.fstL 2 ℝ _ _).comp (genGraphH1Submodule G).subtypeL).codRestrict _ fun u ↦
    mem_formDomainSubmodule_iff.mpr ⟨fun v h₁ h₂ ↦ by
      have heq := (mem_genGraphH1Submodule_iff.mp u.2) v
        (liftRaylessHalfEdge h₁) (liftRaylessHalfEdge h₂)
      rcases h₁ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨r, _⟩ <;> [skip; skip; exact r.elim] <;>
        (rcases h₂ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨r, _⟩ <;> [exact heq; exact heq; exact r.elim]),
      fun _ hv ↦ hv.elim⟩
/-- Continuous linear map `(GenGraphH1 G) →L[ℝ] C([0, G.edgeLen e], ℝ)` on bounded edge `e`. -/
@[expose] noncomputable def edgeRepMap (e : BEdge) :
    GenGraphH1 G →L[ℝ] C(Icc 0 (G.edgeLen e), ℝ) := ((raylessCore G).edgeH1RepMap e).comp
  ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := (raylessCore G).EdgeH1) e).comp
    ((WithLp.fstL 2 ℝ _ _).comp (genGraphH1Submodule G).subtypeL))
lemma edgeRepMap_def (e : BEdge) : edgeRepMap (G := G) e = ((raylessCore G).edgeH1RepMap e).comp
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := (raylessCore G).EdgeH1) e).comp
      ((WithLp.fstL 2 ℝ _ _).comp (genGraphH1Submodule G).subtypeL)) := rfl
lemma edgeRepMap_apply (u : GenGraphH1 G) (e : BEdge) :
    edgeRepMap e u = (raylessCore G).edgeH1RepMap e (u.1.fst e) := rfl
/-- Continuous representative on `ℝ` (clamped outside `[0, G.edgeLen e]`) along bounded edge `e`. -/
@[expose] noncomputable def edgeRep (u : GenGraphH1 G) (e : BEdge) (x : ℝ) : ℝ :=
  edgeRepMap e u (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x)
lemma edgeRep_def (u : GenGraphH1 G) (e : BEdge) (x : ℝ) :
    edgeRep u e x = edgeRepMap e u (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x) := rfl
/-- `edgeRep u e` is continuous on `ℝ`. -/
theorem continuous_edgeRep (u : GenGraphH1 G) (e : BEdge) : Continuous (edgeRep u e) :=
  (edgeRepMap e u).continuous.comp continuous_projIcc
lemma continuousOn_edgeRep (u : GenGraphH1 G) (e : BEdge) :
    ContinuousOn (edgeRep u e) (Icc 0 (G.edgeLen e)) := (continuous_edgeRep u e).continuousOn
@[simp, grind =] lemma edgeRep_zero (e : BEdge) (x : ℝ) : edgeRep (0 : GenGraphH1 G) e x = 0 := by
  rw [edgeRep_def, (edgeRepMap e).map_zero, ContinuousMap.zero_apply]
@[simp, grind =] lemma edgeRep_add (u w : GenGraphH1 G) (e : BEdge) (x : ℝ) :
    edgeRep (u + w) e x = edgeRep u e x + edgeRep w e x := by
  rw [edgeRep_def, (edgeRepMap e).map_add, ContinuousMap.add_apply]; rfl
@[simp, grind =] lemma edgeRep_sub (u w : GenGraphH1 G) (e : BEdge) (x : ℝ) :
    edgeRep (u - w) e x = edgeRep u e x - edgeRep w e x := by
  rw [edgeRep_def, (edgeRepMap e).map_sub, ContinuousMap.sub_apply]; rfl
@[simp, grind =] lemma edgeRep_neg (u : GenGraphH1 G) (e : BEdge) (x : ℝ) :
    edgeRep (-u) e x = -edgeRep u e x := by
  rw [edgeRep_def, (edgeRepMap e).map_neg, ContinuousMap.neg_apply]; rfl
@[simp, grind =] lemma edgeRep_smul (c : ℝ) (u : GenGraphH1 G) (e : BEdge) (x : ℝ) :
    edgeRep (c • u) e x = c * edgeRep u e x := by
  rw [edgeRep_def, (edgeRepMap e).map_smul, ContinuousMap.smul_apply, smul_eq_mul]; rfl
/-- `GenGraphL2.edgePart (toL2 u) e` agrees a.e. on `(0, G.edgeLen e)` with `edgeRep u e`. -/
theorem edgePart_toL2_ae_eq_edgeRep (u : GenGraphH1 G) (e : BEdge) :
    (GenGraphL2.edgePart (toL2 u) e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      edgeRep u e := by
  rw [edgePart_toL2]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1.fst e)
/-- Continuous representative on `[0, ∞)` (extended by `0` on `(-∞, 0)`) along ray `r`. -/
@[expose] noncomputable def rayRep (u : GenGraphH1 G) (r : Ray) (x : ℝ) : ℝ :=
  TauCeti.W1p.halfLineEval (u.1.snd r) x
lemma rayRep_def (u : GenGraphH1 G) (r : Ray) (x : ℝ) :
    rayRep u r x = TauCeti.W1p.halfLineEval (u.1.snd r) x := rfl
/-- `rayRep u r` is continuous on `[0, ∞)`. -/
theorem continuousOn_rayRep (u : GenGraphH1 G) (r : Ray) : ContinuousOn (rayRep u r) (Ici 0) :=
  TauCeti.W1p.continuousOn_halfLineEval (u.1.snd r)
@[simp, grind =] lemma rayRep_zero (r : Ray) (x : ℝ) :
    rayRep (0 : GenGraphH1 G) r x = 0 := by
  change TauCeti.W1p.halfLineEval (0 : GenRayH1) x = 0; simp
@[simp, grind =] lemma rayRep_add (u w : GenGraphH1 G) (r : Ray) (x : ℝ) :
    rayRep (u + w) r x = rayRep u r x + rayRep w r x := by
  change TauCeti.W1p.halfLineEval (u.1.snd r + w.1.snd r) x = _; simp [rayRep_def]
@[simp, grind =] lemma rayRep_sub (u w : GenGraphH1 G) (r : Ray) (x : ℝ) :
    rayRep (u - w) r x = rayRep u r x - rayRep w r x := by
  change TauCeti.W1p.halfLineEval (u.1.snd r - w.1.snd r) x = _; simp [rayRep_def]
@[simp, grind =] lemma rayRep_neg (u : GenGraphH1 G) (r : Ray) (x : ℝ) :
    rayRep (-u) r x = -rayRep u r x := by
  change TauCeti.W1p.halfLineEval (-u.1.snd r) x = _; simp [rayRep_def]
@[simp, grind =] lemma rayRep_smul (c : ℝ) (u : GenGraphH1 G) (r : Ray) (x : ℝ) :
    rayRep (c • u) r x = c * rayRep u r x := by
  change TauCeti.W1p.halfLineEval (c • u.1.snd r) x = _; simp [rayRep_def]
/-- `GenGraphL2.rayPart (toL2 u) r` agrees almost everywhere on `(0, ∞)` with `rayRep u r`. -/
theorem rayPart_toL2_ae_eq_rayRep (u : GenGraphH1 G) (r : Ray) :
    (GenGraphL2.rayPart (toL2 u) r : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] rayRep u r := by
  rw [rayPart_toL2]; exact TauCeti.W1p.value_ae_eq_halfLineEval (u.1.snd r)
/-- Every `u : GenGraphH1 G` decays to `0` at `+∞` along every ray `r`. -/
theorem tendsto_rayRep_atTop (u : GenGraphH1 G) (r : Ray) : Tendsto (rayRep u r) atTop (𝓝 0) :=
  TauCeti.W1p.tendsto_halfLineEval_atTop (u.1.snd r)
/-- Continuous linear vertex-evaluation functional on `GenGraphH1 G` at `v` (`0` if isolated). -/
@[expose] noncomputable def vertexValL (v : V) : GenGraphH1 G →L[ℝ] ℝ :=
  @dite _ (Nonempty (G.IncidHalfEdge v)) (Classical.dec _)
    (fun h ↦ (genHalfEdgeTraceL G (Classical.choice h)).comp (genGraphH1Submodule G).subtypeL)
    (fun _ ↦ 0)
/-- Continuous vertex evaluation $u(v)$ for `u : GenGraphH1 G` (`0` on isolated vertices). -/
@[expose] noncomputable def vertexVal (u : GenGraphH1 G) (v : V) : ℝ := vertexValL v u
lemma vertexVal_def (u : GenGraphH1 G) (v : V) : vertexVal u v = vertexValL v u := rfl
@[simp, grind =] lemma vertexValL_apply (v : V) (u : GenGraphH1 G) :
    vertexValL v u = vertexVal u v := rfl
@[simp, grind =] lemma vertexVal_zero (v : V) : vertexVal (0 : GenGraphH1 G) v = 0 :=
  (vertexValL v).map_zero
@[simp, grind =] lemma vertexVal_add (u w : GenGraphH1 G) (v : V) :
    vertexVal (u + w) v = vertexVal u v + vertexVal w v := (vertexValL v).map_add u w
@[simp, grind =] lemma vertexVal_sub (u w : GenGraphH1 G) (v : V) :
    vertexVal (u - w) v = vertexVal u v - vertexVal w v := (vertexValL v).map_sub u w
@[simp, grind =] lemma vertexVal_neg (u : GenGraphH1 G) (v : V) :
    vertexVal (-u) v = -vertexVal u v := (vertexValL v).map_neg u
@[simp, grind =] lemma vertexVal_smul (c : ℝ) (u : GenGraphH1 G) (v : V) :
    vertexVal (c • u) v = c * vertexVal u v := (vertexValL v).map_smul c u
/-- Along any incident half-edge `h : G.IncidHalfEdge v`, `vertexVal u v` equals its trace. -/
theorem vertexVal_eq_genHalfEdgeTraceL (u : GenGraphH1 G) {v : V} (h : G.IncidHalfEdge v) :
    vertexVal u v = genHalfEdgeTraceL G h u.1 := by
  have hne : Nonempty (G.IncidHalfEdge v) := ⟨h⟩
  rw [vertexVal_def, vertexValL, dite_eq_left_of_eq_true (eq_true hne)]
  exact (mem_genGraphH1Submodule_iff.mp u.2) v (Classical.choice hne) h
/-- At coordinate `0` of bounded edge `e`, `edgeRep u e 0 = vertexVal u (G.src e)`. -/
@[simp, grind =] theorem edgeRep_at_zero (u : GenGraphH1 G) (e : BEdge) :
    edgeRep u e 0 = vertexVal u (G.src e) := by
  rw [vertexVal_eq_genHalfEdgeTraceL u (.outEdge e rfl), genHalfEdgeTraceL_outEdge, edgeRep_def,
    edgeRepMap_apply, projIcc_of_mem (G.edgeLen_nonneg e) (left_mem_Icc.mpr (G.edgeLen_nonneg e))]
  rfl
/-- At coordinate `G.edgeLen e`, `edgeRep u e (G.edgeLen e) = vertexVal u (G.tgt e)`. -/
@[simp, grind =] theorem edgeRep_at_edgeLen (u : GenGraphH1 G) (e : BEdge) :
    edgeRep u e (G.edgeLen e) = vertexVal u (G.tgt e) := by
  rw [vertexVal_eq_genHalfEdgeTraceL u (.inEdge e rfl), genHalfEdgeTraceL_inEdge, edgeRep_def,
    edgeRepMap_apply, projIcc_of_mem (G.edgeLen_nonneg e) (right_mem_Icc.mpr (G.edgeLen_nonneg e))]
  rfl
/-- At coordinate `0` of ray `r`, `rayRep u r 0 = vertexVal u (G.rayOrigin r)`. -/
@[simp, grind =] theorem rayRep_at_zero (u : GenGraphH1 G) (r : Ray) :
    rayRep u r 0 = vertexVal u (G.rayOrigin r) := by
  rw [vertexVal_eq_genHalfEdgeTraceL u (.ray r rfl), genHalfEdgeTraceL_ray, rayRep_def]
/-- **Morrey $1/2$-Hölder bound on bounded edges** for `x, y ∈ [0, G.edgeLen e]`. -/
theorem abs_edgeRep_sub_le (u : GenGraphH1 G) (e : BEdge) {x y : ℝ}
    (hx : x ∈ Icc 0 (G.edgeLen e)) (hy : y ∈ Icc 0 (G.edgeLen e)) :
    |edgeRep u e x - edgeRep u e y| ≤
      Real.sqrt |x - y| * ‖GenGraphL2.edgePart (toDerivL2 u) e‖ := by
  have h := FormDomain.abs_edgeRep_sub_le (toRaylessFormDomainL u) e hx hy
  rw [FormDomain.toDerivL2_apply] at h; rw [edgePart_toDerivL2]; exact h
/-- **Morrey $1/2$-Hölder bound on rays** for `x, y ≥ 0`. -/
theorem abs_rayRep_sub_le (u : GenGraphH1 G) (r : Ray) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |rayRep u r x - rayRep u r y| ≤ Real.sqrt |x - y| * ‖GenGraphL2.rayPart (toDerivL2 u) r‖ := by
  rw [rayRep_def, rayRep_def, rayPart_toDerivL2]
  exact TauCeti.W1p.abs_halfLineEval_sub_le (u.1.snd r) hy hx
/-- Global point-carrier representative $u : G.\mathrm{Point} \to \mathbb{R}$. -/
@[expose] noncomputable def toPointFun (u : GenGraphH1 G) : G.Point → ℝ :=
  G.mkFun (vertexVal u) (edgeRep u) (rayRep u)
lemma toPointFun_def (u : GenGraphH1 G) :
    toPointFun u = G.mkFun (vertexVal u) (edgeRep u) (rayRep u) := rfl
@[simp, grind =] lemma toPointFun_vertex (u : GenGraphH1 G) (v : V) :
    toPointFun u (.vertex v) = vertexVal u v := rfl
@[simp, grind =] lemma toPointFun_edge (u : GenGraphH1 G) (e : BEdge)
    (t : Ioo (0 : ℝ) (G.edgeLen e)) : toPointFun u (.edge e t) = edgeRep u e t.1 := rfl
@[simp, grind =] lemma toPointFun_ray (u : GenGraphH1 G) (r : Ray) (t : Ioi (0 : ℝ)) :
    toPointFun u (.ray r t) = rayRep u r t.1 := rfl
@[simp, grind =] lemma toPointFun_edgeMap (u : GenGraphH1 G) (e : BEdge) {t : ℝ}
    (ht : t ∈ Icc 0 (G.edgeLen e)) : toPointFun u (G.edgeMap e t) = edgeRep u e t :=
  G.mkFun_edgeMap (vertexVal u) (edgeRep u) (rayRep u) e (edgeRep_at_zero u e)
    (edgeRep_at_edgeLen u e) ht
@[simp, grind =] lemma toPointFun_rayMap (u : GenGraphH1 G) (r : Ray) {t : ℝ} (ht : 0 ≤ t) :
    toPointFun u (G.rayMap r t) = rayRep u r t :=
  G.mkFun_rayMap (vertexVal u) (edgeRep u) (rayRep u) r (rayRep_at_zero u r) ht
@[simp, grind =] lemma toPointFun_zero (x : G.Point) :
    toPointFun (0 : GenGraphH1 G) x = 0 := by cases x <;> simp
@[simp, grind =] lemma toPointFun_add (u w : GenGraphH1 G) (x : G.Point) :
    toPointFun (u + w) x = toPointFun u x + toPointFun w x := by cases x <;> simp
@[simp, grind =] lemma toPointFun_sub (u w : GenGraphH1 G) (x : G.Point) :
    toPointFun (u - w) x = toPointFun u x - toPointFun w x := by cases x <;> simp
@[simp, grind =] lemma toPointFun_neg (u : GenGraphH1 G) (x : G.Point) :
    toPointFun (-u) x = -toPointFun u x := by cases x <;> simp
@[simp, grind =] lemma toPointFun_smul (c : ℝ) (u : GenGraphH1 G) (x : G.Point) :
    toPointFun (c • u) x = c * toPointFun u x := by cases x <;> simp
/-- Along every bounded edge `e`, `t ↦ toPointFun u (G.edgeMap e t)` is continuous on
`[0, G.edgeLen e]`. -/
theorem continuousOn_toPointFun_edgeMap (u : GenGraphH1 G) (e : BEdge) :
    ContinuousOn (fun t ↦ toPointFun u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) :=
  (continuousOn_edgeRep u e).congr fun _ ht ↦ toPointFun_edgeMap u e ht
/-- Along every unbounded ray `r`, `t ↦ toPointFun u (G.rayMap r t)` is continuous on `[0, ∞)`. -/
theorem continuousOn_toPointFun_rayMap (u : GenGraphH1 G) (r : Ray) :
    ContinuousOn (fun t ↦ toPointFun u (G.rayMap r t)) (Ici 0) :=
  (continuousOn_rayRep u r).congr fun _ ht ↦ toPointFun_rayMap u r ht
/-- Global uniform supremum norm $\|u\|_{L^\infty(\mathcal{G})} = \sup_{x \in \mathcal{G}} |u(x)|$
on `GenGraphH1 G`. -/
@[expose] noncomputable def supNorm (u : GenGraphH1 G) : ℝ :=
  sSup (Set.range fun x : G.Point ↦ |toPointFun u x|)
lemma supNorm_def (u : GenGraphH1 G) :
    supNorm u = sSup (Set.range fun x : G.Point ↦ |toPointFun u x|) := rfl
lemma supNorm_nonneg (u : GenGraphH1 G) : 0 ≤ supNorm u :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
/-- Least-upper-bound property for `supNorm`. -/
theorem supNorm_le_of_forall {u : GenGraphH1 G} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : G.Point, |toPointFun u x| ≤ C) : supNorm u ≤ C :=
  Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact h x) hC
@[simp, grind =] lemma supNorm_zero : supNorm (0 : GenGraphH1 G) = 0 :=
  le_antisymm (supNorm_le_of_forall le_rfl fun _ ↦ by simp) (supNorm_nonneg _)
end BasicAPI

section FintypeNorm
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : _root_.MetricGraph V BEdge Ray}
/-- Exact Hilbert norm decomposition: `‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2`. -/
theorem norm_sq_eq_add (u : GenGraphH1 G) : ‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = _
  erw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [PiLp.norm_sq_eq_of_L2, ← GenGraphL2.edgePart_eq_fst,
    ← GenGraphL2.rayPart_eq_snd, edgePart_toL2, edgePart_toDerivL2, rayPart_toL2, rayPart_toDerivL2,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _
/-- Exact Hilbert inner-product decomposition:
`⟪u, w⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ`. -/
theorem inner_eq_add (u w : GenGraphH1 G) :
    ⟪u, w⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ := by
  have h1 := norm_sq_eq_add (u + w); have h2 := norm_sq_eq_add u; have h3 := norm_sq_eq_add w
  rw [toL2.map_add, toDerivL2.map_add, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1
  linarith
lemma norm_toL2_le (u : GenGraphH1 G) : ‖toL2 u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq_add]; linarith [sq_nonneg ‖toDerivL2 u‖]) (norm_nonneg u)
lemma norm_toDerivL2_le (u : GenGraphH1 G) : ‖toDerivL2 u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq_add]; linarith [sq_nonneg ‖toL2 u‖]) (norm_nonneg u)
private lemma abs_toPointFun_le_mul_norm_pointwise (u : GenGraphH1 G) (x : G.Point) :
    |toPointFun u x| ≤ Real.sqrt ((raylessCore G).maxInvEdgeLen + 1) * ‖u‖ := by
  have hfst : ‖u.1.fst‖ ≤ ‖u‖ := le_of_sq_le_sq (le_trans (le_add_of_nonneg_right
    (sq_nonneg ‖u.1.snd‖)) (WithLp.prod_norm_sq_eq_of_L2 u.1).symm.le) (norm_nonneg u)
  have hsnd : ‖u.1.snd‖ ≤ ‖u‖ := le_of_sq_le_sq (le_trans (le_add_of_nonneg_left
    (sq_nonneg ‖u.1.fst‖)) (WithLp.prod_norm_sq_eq_of_L2 u.1).symm.le) (norm_nonneg u)
  have h1 : 1 ≤ Real.sqrt ((raylessCore G).maxInvEdgeLen + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [(raylessCore G).maxInvEdgeLen_nonneg])
  have hedge (e) {t} (ht : t ∈ Icc 0 (G.edgeLen e)) : |edgeRep u e t| ≤
      Real.sqrt ((raylessCore G).maxInvEdgeLen + 1) * ‖u‖ :=
    (FormDomain.abs_edgeRep_le_supNorm (toRaylessFormDomainL u) e ht).trans
      ((FormDomain.supNorm_le_mul_norm (toRaylessFormDomainL u)).trans
        (mul_le_mul_of_nonneg_left hfst (Real.sqrt_nonneg _)))
  have hray (r) {t} (ht : 0 ≤ t) : |rayRep u r t| ≤
      Real.sqrt ((raylessCore G).maxInvEdgeLen + 1) * ‖u‖ := ((TauCeti.W1p.abs_halfLineEval_le_norm
    (u.1.snd r) ht).trans ((PiLp.norm_apply_le u.1.snd r).trans hsnd)).trans
    (le_mul_of_one_le_left (norm_nonneg u) h1)
  cases x with
  | vertex v =>
      rw [toPointFun_vertex]; by_cases hne : Nonempty (G.IncidHalfEdge v)
      · rcases Classical.choice hne with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r, hr⟩
        · simpa only [← he, edgeRep_at_zero] using hedge e (left_mem_Icc.mpr (G.edgeLen_nonneg e))
        · simpa only [← he, edgeRep_at_edgeLen] using
            hedge e (right_mem_Icc.mpr (G.edgeLen_nonneg e))
        · simpa only [← hr, rayRep_at_zero] using hray r le_rfl
      · rw [show vertexVal u v = 0 by
          rw [vertexVal_def, vertexValL, dite_eq_right_of_eq_false (eq_false hne)]; rfl, abs_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)
  | edge e t => exact hedge e (Ioo_subset_Icc_self t.2)
  | ray r t => exact hray r t.2.le
/-- **Global Sobolev $L^\infty$ embedding**:
`supNorm u ≤ √((raylessCore G).maxInvEdgeLen + 1) * ‖u‖`. -/
theorem supNorm_le_mul_norm (u : GenGraphH1 G) : supNorm u ≤
    Real.sqrt ((raylessCore G).maxInvEdgeLen + 1) * ‖u‖ := supNorm_le_of_forall
  (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) (abs_toPointFun_le_mul_norm_pointwise u)
end FintypeNorm

section FiniteSupNorm
variable {V BEdge Ray : Type*} [Finite BEdge] [Finite Ray] {G : _root_.MetricGraph V BEdge Ray}
/-- The range of `x ↦ |toPointFun u x|` on `G.Point` is bounded above on finite-edge graphs. -/
theorem bddAbove_range_abs_toPointFun (u : GenGraphH1 G) :
    BddAbove (Set.range fun x : G.Point ↦ |toPointFun u x|) := by
  cases nonempty_fintype BEdge; cases nonempty_fintype Ray
  exact ⟨Real.sqrt ((raylessCore G).maxInvEdgeLen + 1) * ‖u‖, by
    rintro _ ⟨x, rfl⟩; exact abs_toPointFun_le_mul_norm_pointwise u x⟩
/-- Pointwise bound `|toPointFun u x| ≤ supNorm u` for every `x : G.Point`. -/
theorem abs_toPointFun_le_supNorm (u : GenGraphH1 G) (x : G.Point) :
    |toPointFun u x| ≤ supNorm u := le_csSup (bddAbove_range_abs_toPointFun u) ⟨x, rfl⟩
lemma abs_edgeRep_le_supNorm (u : GenGraphH1 G) (e : BEdge)
    {x : ℝ} (hx : x ∈ Icc 0 (G.edgeLen e)) : |edgeRep u e x| ≤ supNorm u := by
  simpa only [toPointFun_edgeMap u e hx] using abs_toPointFun_le_supNorm u (G.edgeMap e x)
lemma abs_rayRep_le_supNorm (u : GenGraphH1 G) (r : Ray) {x : ℝ} (hx : 0 ≤ x) :
    |rayRep u r x| ≤ supNorm u := by
  simpa only [toPointFun_rayMap u r hx] using abs_toPointFun_le_supNorm u (G.rayMap r x)
lemma supNorm_add_le (u w : GenGraphH1 G) : supNorm (u + w) ≤ supNorm u + supNorm w :=
  supNorm_le_of_forall (add_nonneg (supNorm_nonneg u) (supNorm_nonneg w)) fun x ↦ by
    rw [toPointFun_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_toPointFun_le_supNorm u x)
      (abs_toPointFun_le_supNorm w x))
/-- Positive homogeneity of `supNorm` under scalar multiplication. -/
@[simp, grind =] theorem supNorm_smul (c : ℝ) (u : GenGraphH1 G) :
    supNorm (c • u) = |c| * supNorm u := by
  refine le_antisymm (supNorm_le_of_forall (mul_nonneg (abs_nonneg c) (supNorm_nonneg u))
    (fun x ↦ by
      rw [toPointFun_smul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_toPointFun_le_supNorm u x) (abs_nonneg c))) ?_
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
  · rw [← hc0, zero_mul]; exact supNorm_nonneg _
  · rw [← le_div_iff₀' hcpos]
    refine supNorm_le_of_forall (div_nonneg (supNorm_nonneg _) hcpos.le) fun x ↦ ?_
    rw [le_div_iff₀' hcpos, ← abs_mul, ← toPointFun_smul]; exact abs_toPointFun_le_supNorm (c • u) x
end FiniteSupNorm

/-! ### 4. Stampacchia modulus `GenGraphH1.abs` -/

section StampacchiaAbs
variable {V BEdge Ray : Type*} {G : _root_.MetricGraph V BEdge Ray}
private lemma intervalRepresentativeL_abs_eq {L : ℝ} (hL : 0 < L)
    (w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2) (t : Icc 0 L) :
    TauCeti.W1p.intervalRepresentativeL hL (TauCeti.W1p.abs ENNReal.ofNat_ne_top w) t =
      |TauCeti.W1p.intervalRepresentativeL hL w t| :=
  congrArg (fun f : C(Icc 0 L, ℝ) ↦ f t) <| (TauCeti.W1p.intervalRepresentativeL_eq_iff hL _
    ⟨fun s ↦ |TauCeti.W1p.intervalRepresentativeL hL w s|,
      continuous_abs.comp (TauCeti.W1p.intervalRepresentativeL hL w).continuous⟩).2 <| by
    filter_upwards [TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top w,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL w] with x habs hrep; rw [habs, hrep]; rfl
private noncomputable def ambientAbs (u : AmbientGraphH1 G) : AmbientGraphH1 G := WithLp.toLp 2
  (WithLp.toLp 2 (fun e ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.fst e)),
    WithLp.toLp 2 (fun r ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.snd r)))
private lemma genHalfEdgeTraceL_ambientAbs {v : V} (h : G.IncidHalfEdge v) (u : AmbientGraphH1 G) :
    genHalfEdgeTraceL G h (ambientAbs u) = |genHalfEdgeTraceL G h u| := by
  cases h with
  | outEdge e _ => exact intervalRepresentativeL_abs_eq (G.edgeLen_pos e) (u.fst e) _
  | inEdge e _ => exact intervalRepresentativeL_abs_eq (G.edgeLen_pos e) (u.fst e) _
  | ray r _ => exact TauCeti.W1p.halfLineEval_abs (u.snd r) 0
/-- Stampacchia modulus $|u| \in H^1(\mathcal{G}; \mathbb{R})$ built edgewise and raywise via
`TauCeti.W1p.abs ENNReal.ofNat_ne_top`. -/
noncomputable def abs (u : GenGraphH1 G) : GenGraphH1 G :=
  ⟨ambientAbs u.1, mem_genGraphH1Submodule_iff.mpr fun v h₁ h₂ ↦ by
    rw [genHalfEdgeTraceL_ambientAbs, genHalfEdgeTraceL_ambientAbs,
      (mem_genGraphH1Submodule_iff.mp u.2) v h₁ h₂]⟩
lemma abs_def (u : GenGraphH1 G) : (abs u).1 = WithLp.toLp 2
    (WithLp.toLp 2 (fun e ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1.fst e)),
      WithLp.toLp 2 (fun r ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1.snd r))) := by rfl
@[simp, grind =] theorem edgeRep_abs (u : GenGraphH1 G) (e : BEdge) (x : ℝ) :
    edgeRep (abs u) e x = |edgeRep u e x| := by
  simp only [edgeRep_def, edgeRepMap_apply, edgeH1RepMap_def, abs_def, WithLp.toLp_fst]
  exact intervalRepresentativeL_abs_eq (G.edgeLen_pos e) (u.1.fst e) _
@[simp, grind =] theorem rayRep_abs (u : GenGraphH1 G) (r : Ray) (x : ℝ) :
    rayRep (abs u) r x = |rayRep u r x| := TauCeti.W1p.halfLineEval_abs (u.1.snd r) x
@[simp, grind =] theorem vertexVal_abs (u : GenGraphH1 G) (v : V) :
    vertexVal (abs u) v = |vertexVal u v| := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne
    rw [vertexVal_eq_genHalfEdgeTraceL (abs u) h, vertexVal_eq_genHalfEdgeTraceL u h]
    exact genHalfEdgeTraceL_ambientAbs h u.1
  · simp [vertexVal_def, vertexValL, hne]
@[simp, grind =] theorem toPointFun_abs (u : GenGraphH1 G) (x : G.Point) :
    toPointFun (abs u) x = |toPointFun u x| := by cases x <;> simp
end StampacchiaAbs

section StampacchiaAbsNorm
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : _root_.MetricGraph V BEdge Ray}
private lemma norm_value_w1p_abs {Ω : Opens ℝ} (w : TauCeti.W1p (volume : Measure ℝ) Ω 2) :
    ‖TauCeti.W1p.value (TauCeti.W1p.abs ENNReal.ofNat_ne_top w)‖ = ‖TauCeti.W1p.value w‖ := by
  have hae : ∀ᵐ x ∂volume.restrict Ω,
      ‖TauCeti.W1p.value (TauCeti.W1p.abs ENNReal.ofNat_ne_top w) x‖ = ‖TauCeti.W1p.value w x‖ :=
    (TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top w).mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))
private lemma norm_gradient_w1p_abs {Ω : Opens ℝ} (w : TauCeti.W1p (volume : Measure ℝ) Ω 2) :
    ‖TauCeti.W1p.gradient (TauCeti.W1p.abs ENNReal.ofNat_ne_top w)‖ = ‖TauCeti.W1p.gradient w‖ :=
  let hae := TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top w
  le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
    (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))
private lemma norm_genGraphL2_eq_of_component {f g : GenGraphL2 G}
    (he : ∀ e, ‖GenGraphL2.edgePart f e‖ = ‖GenGraphL2.edgePart g e‖)
    (hr : ∀ r, ‖GenGraphL2.rayPart f r‖ = ‖GenGraphL2.rayPart g r‖) : ‖f‖ = ‖g‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    erw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    congr 1 <;> rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] <;>
      refine Finset.sum_congr rfl fun i _ ↦ ?_
    · exact congrArg (· ^ 2) (he i)
    · exact congrArg (· ^ 2) (hr i)
/-- `GenGraphH1.abs` preserves the $L^2$ norm `‖toL2 u‖`. -/
@[simp, grind =] theorem norm_toL2_abs (u : GenGraphH1 G) : ‖toL2 (abs u)‖ = ‖toL2 u‖ :=
  norm_genGraphL2_eq_of_component
    (fun e ↦ by rw [edgePart_toL2, edgePart_toL2]; exact norm_value_w1p_abs (u.1.fst e))
    (fun r ↦ by rw [rayPart_toL2, rayPart_toL2]; exact norm_value_w1p_abs (u.1.snd r))
/-- `GenGraphH1.abs` preserves the derivative $L^2$ norm `‖toDerivL2 u‖`. -/
@[simp, grind =] theorem norm_toDerivL2_abs (u : GenGraphH1 G) : ‖toDerivL2 (abs u)‖ =
    ‖toDerivL2 u‖ := norm_genGraphL2_eq_of_component
  (fun e ↦ by rw [edgePart_toDerivL2, edgePart_toDerivL2]; exact norm_gradient_w1p_abs (u.1.fst e))
  (fun r ↦ by rw [rayPart_toDerivL2, rayPart_toDerivL2]; exact norm_gradient_w1p_abs (u.1.snd r))
/-- `GenGraphH1.abs` preserves the $H^1(\mathcal{G})$ norm `‖u‖`. -/
@[grind =] theorem norm_abs (u : GenGraphH1 G) : ‖abs u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_add, norm_sq_eq_add, norm_toL2_abs, norm_toDerivL2_abs]
end StampacchiaAbsNorm

/-! ### 5. $L^p$ integrability and global $L^p$ energy `GenGraphH1.lpEnergy` -/

section LpEnergy
private lemma rpow_le_rpow_sub_two_mul_sq {t M p : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hp : 2 ≤ p) :
    t ^ p ≤ M ^ (p - 2) * t ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · calc t ^ p = t ^ (p - 2) * t ^ (2 : ℝ) := by rw [← Real.rpow_add hpos, sub_add_cancel]
      _ ≤ M ^ (p - 2) * t ^ 2 := by
          rw [Real.rpow_two]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le htM (sub_nonneg.mpr hp)) (sq_nonneg t)
private lemma integrableOn_halfLineEval_sq (w : GenRayH1) :
    IntegrableOn (fun x ↦ (TauCeti.W1p.halfLineEval w x) ^ 2) (Ioi 0) volume :=
  (show IntegrableOn (fun x ↦ (TauCeti.W1p.value w x) ^ 2) (Ioi 0) volume by
    simpa only [IntegrableOn, TauCeti.W1p.coe_halfLineOpens, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (TauCeti.W1p.value w)).aestronglyMeasurable).mp
        (Lp.memLp (TauCeti.W1p.value w))).congr_fun_ae
    ((TauCeti.W1p.value_ae_eq_halfLineEval w).mono fun _ ↦ congrArg (· ^ 2))
private lemma integrableOn_halfLineEval_rpow {p : ℝ} (hp : 2 ≤ p) (w : GenRayH1) :
    IntegrableOn (fun x ↦ |TauCeti.W1p.halfLineEval w x| ^ p) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun x ↦ |TauCeti.W1p.halfLineEval w x| ^ p) (Ici 0) :=
    (continuous_abs.comp_continuousOn (TauCeti.W1p.continuousOn_halfLineEval w)).rpow_const
      fun _ _ ↦ Or.inr (by linarith)
  refine ((integrableOn_halfLineEval_sq w).const_mul (‖w‖ ^ (p - 2))).mono'
    ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), ← sq_abs]
  exact rpow_le_rpow_sub_two_mul_sq (abs_nonneg _)
    (TauCeti.W1p.abs_halfLineEval_le_norm w (mem_Ioi.mp hx).le) hp

section Integrability
variable {V BEdge Ray : Type*} {G : _root_.MetricGraph V BEdge Ray}
/-- For `2 ≤ p`, `x ↦ |edgeRep u e x| ^ p` is integrable on `(0, G.edgeLen e)`. -/
theorem integrableOn_edgeRep_rpow {p : ℝ} (hp : 2 ≤ p) (u : GenGraphH1 G) (e : BEdge) :
    IntegrableOn (fun x ↦ |edgeRep u e x| ^ p) (Ioo 0 (G.edgeLen e)) volume :=
  (((continuous_edgeRep u e).abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
/-- For `2 ≤ p`, `x ↦ |rayRep u r x| ^ p` is integrable on `(0, ∞)`. -/
theorem integrableOn_rayRep_rpow {p : ℝ} (hp : 2 ≤ p) (u : GenGraphH1 G) (r : Ray) :
    IntegrableOn (fun x ↦ |rayRep u r x| ^ p) (Ioi 0) volume :=
  integrableOn_halfLineEval_rpow hp (u.1.snd r)
end Integrability

section LpEnergyFintype
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : _root_.MetricGraph V BEdge Ray}
/-- Global $L^p$ integral $\int_{\mathcal{G}} |u|^p \, dx$ on `GenGraphH1 G`. -/
@[expose] noncomputable def lpEnergy (p : ℝ) (u : GenGraphH1 G) : ℝ :=
  (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u e x| ^ p) +
    ∑ r : Ray, ∫ x in Ioi (0 : ℝ), |rayRep u r x| ^ p
lemma lpEnergy_def (p : ℝ) (u : GenGraphH1 G) : lpEnergy p u =
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u e x| ^ p) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), |rayRep u r x| ^ p := rfl
/-- Nonnegativity `0 ≤ lpEnergy p u` for every exponent `p : ℝ`. -/
theorem lpEnergy_nonneg (p : ℝ) (u : GenGraphH1 G) : 0 ≤ lpEnergy p u := add_nonneg
  (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
@[simp, grind =] lemma lpEnergy_zero {p : ℝ} (hp : 0 < p) :
    lpEnergy p (0 : GenGraphH1 G) = 0 := by simp [lpEnergy_def, Real.zero_rpow hp.ne']
/-- Scaling identity `lpEnergy p (c • u) = |c| ^ p * lpEnergy p u`. -/
@[simp, grind =] theorem lpEnergy_smul (p c : ℝ) (u : GenGraphH1 G) :
    lpEnergy p (c • u) = |c| ^ p * lpEnergy p u := by simp only [lpEnergy_def, edgeRep_smul,
  rayRep_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _),
  MeasureTheory.integral_const_mul, ← Finset.mul_sum, mul_add]
/-- Invariance of `lpEnergy` under Stampacchia modulus `GenGraphH1.abs`. -/
@[simp, grind =] theorem lpEnergy_abs (p : ℝ) (u : GenGraphH1 G) :
    lpEnergy p (abs u) = lpEnergy p u := by simp [lpEnergy_def]
/-- At exponent `p = 2`, `lpEnergy 2 u` equals `‖toL2 u‖ ^ 2`. -/
@[simp, grind =] theorem lpEnergy_two (u : GenGraphH1 G) : lpEnergy 2 u = ‖toL2 u‖ ^ 2 := by
  rw [lpEnergy_def, norm_sq_genGraphL2_eq_sum]; congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · exact (MeasureTheory.integral_congr_ae
      ((edgePart_toL2_ae_eq_edgeRep u i).mono fun _ h ↦ by rw [h, Real.rpow_two, sq_abs])).symm
  · exact (MeasureTheory.integral_congr_ae
      ((rayPart_toL2_ae_eq_rayRep u i).mono fun _ h ↦ by rw [h, Real.rpow_two, sq_abs])).symm
end LpEnergyFintype
end LpEnergy

/-! ### 6. Weak convergence, Hilbert & Brezis--Lieb splittings -/

section WeakConvergenceGeneral
variable {V BEdge Ray : Type*} {G : _root_.MetricGraph V BEdge Ray}
private lemma map_tendsto_toWeakSpace {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {u : ℕ → E} {u₀ : E} (T : E →L[ℝ] F)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (T (u n))) atTop (𝓝 (toWeakSpace ℝ F (T u₀))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (φ.comp T)
private lemma exists_bound_map_of_tendsto_toWeakSpace {E F : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℕ → E} {u₀ : E} (T : E →L[ℝ] F)
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    ∃ C : ℝ, 0 < C ∧ ‖T u₀‖ ≤ C ∧ ∀ n, ‖T (u n)‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.mp
    ((map_tendsto_toWeakSpace T hu).isBounded_range_of_toWeakSpace (𝕜 := ℝ))
  exact ⟨max C₀ ‖T u₀‖ + 1, by positivity, by linarith [le_max_right C₀ ‖T u₀‖], fun n ↦
    (hC₀ _ (mem_range_self n)).trans (by linarith [le_max_left C₀ ‖T u₀‖])⟩
/-- **Uniform convergence on bounded edges from weak $H^1$ convergence**: if `u n ⇀ u₀` weakly in
`GenGraphH1 G`, then `edgeRep (u n) e → edgeRep u₀ e` uniformly on `[0, G.edgeLen e]`. -/
theorem tendstoUniformlyOn_edgeRep_of_tendsto_toWeakSpace {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) (e : BEdge) :
    TendstoUniformlyOn (fun n ↦ edgeRep (u n) e) (edgeRep u₀ e) atTop (Icc 0 (G.edgeLen e)) := by
  obtain ⟨C, hC_pos, hCu0, hCn⟩ := exists_bound_map_of_tendsto_toWeakSpace (edgeProjL e) hu
  have hnorm_sub (n : ℕ) : ‖GenGraphL2.edgePart (toDerivL2 (u n - u₀)) e‖ ≤ 2 * C := by
    rw [edgePart_toDerivL2]
    have h1 : ‖TauCeti.W1p.gradient (edgeProjL e (u n - u₀))‖ ≤
        ‖edgeProjL e (u n)‖ + ‖edgeProjL e u₀‖ := (TauCeti.W1p.norm_gradient_le _).trans
      (by rw [ContinuousLinearMap.map_sub]; exact norm_sub_le _ _)
    change ‖TauCeti.W1p.gradient (edgeProjL e (u n - u₀))‖ ≤ 2 * C; linarith [hCn n, hCu0]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; let δ : ℝ := (ε / (4 * C)) ^ 2
  obtain ⟨s, hs_sub, hs_cov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := G.edgeLen e)).elim_nhds_subcover
    (fun y ↦ Metric.ball y δ) (fun y _ ↦ Metric.ball_mem_nhds y (by positivity))
  have hfin : ∀ᶠ n in atTop, ∀ y ∈ s, |edgeRep (u n) e y - edgeRep u₀ e y| < ε / 2 := by
    rw [Finset.eventually_all]; intro y hy
    have hpt : Tendsto (fun n ↦ edgeRep (u n) e y) atTop (𝓝 (edgeRep u₀ e y)) := by
      simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) (hs_sub y hy),
        ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
          ((ContinuousMap.evalCLM ℝ ⟨y, hs_sub y hy⟩).comp (edgeRepMap e))
    exact (hpt.eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono fun _ hn ↦
      by simpa only [Metric.mem_ball, Real.dist_eq] using hn
  filter_upwards [hfin] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs_cov hx)
  rw [Real.dist_eq, abs_sub_comm]
  calc |edgeRep (u n) e x - edgeRep u₀ e x|
      = |(edgeRep (u n - u₀) e x - edgeRep (u n - u₀) e y) +
          (edgeRep (u n) e y - edgeRep u₀ e y)| := by simp only [edgeRep_sub]; ring_nf
    _ ≤ Real.sqrt |x - y| * ‖GenGraphL2.edgePart (toDerivL2 (u n - u₀)) e‖ +
          |edgeRep (u n) e y - edgeRep u₀ e y| := (abs_add_le _ _).trans <| by
        gcongr; exact abs_edgeRep_sub_le (u n - u₀) e hx (hs_sub y hy)
    _ ≤ Real.sqrt |x - y| * (2 * C) + |edgeRep (u n) e y - edgeRep u₀ e y| := by
        gcongr; exact hnorm_sub n
    _ < Real.sqrt δ * (2 * C) + ε / 2 := by
        have hxy' : |x - y| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hxy
        exact add_lt_add (by gcongr) (hn y hy)
    _ = ε := by dsimp only [δ]; rw [Real.sqrt_sq (by positivity)]; field_simp; ring
/-- **Local uniform convergence on rays from weak $H^1$ convergence**: `rayRep (u n) r` converges
uniformly to `rayRep u₀ r` on `[0, a]` for every `a : ℝ`. -/
theorem tendstoUniformlyOn_rayRep_of_tendsto_toWeakSpace {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) (r : Ray) (a : ℝ) :
    TendstoUniformlyOn (fun n ↦ rayRep (u n) r) (rayRep u₀ r) atTop (Icc 0 a) :=
  TauCeti.W1p.tendstoUniformlyOn_halfLineEval_of_tendsto_toWeakSpace
    (map_tendsto_toWeakSpace (rayProjL r) hu) a
private lemma memLp_and_eLpNorm_le_of_two_of_le {μ : Measure ℝ} {p S C : ℝ} (hp : 2 ≤ p)
    (hS : 0 ≤ S) {f : ℝ → ℝ} (hmeas : AEStronglyMeasurable f μ)
    (hf2 : eLpNorm f 2 μ ≤ ENNReal.ofReal C) (hf_le : ∀ᵐ x ∂μ, |f x| ≤ S) :
    MemLp f (ENNReal.ofReal p) μ ∧ eLpNorm f (ENNReal.ofReal p) μ ≤
      (ENNReal.ofReal (S ^ (p - 2)) * ENNReal.ofReal C ^ (2 : ℝ)) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hlin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (S ^ (p - 2)) * ENNReal.ofReal C ^ (2 : ℝ) :=
    calc ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ ∫⁻ x, ENNReal.ofReal (S ^ (p - 2)) * ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_mono_ae <| hf_le.mono fun x hx ↦ by
            rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              hp_pos.le, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hS _)]
            exact ENNReal.ofReal_le_ofReal
              ((rpow_le_rpow_sub_two_mul_sq (abs_nonneg _) hx hp).trans_eq (by rw [Real.rpow_two]))
      _ = ENNReal.ofReal (S ^ (p - 2)) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (S ^ (p - 2)) * eLpNorm f 2 μ ^ (2 : ℝ) := by
          have he2 : eLpNorm f 2 μ = eLpNorm' f 2 μ := by
            simpa using eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) hmeas
          rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2), ← he2]
      _ ≤ ENNReal.ofReal (S ^ (p - 2)) * ENNReal.ofReal C ^ (2 : ℝ) := by gcongr
  have hel : eLpNorm f (ENNReal.ofReal p) μ ≤
      (ENNReal.ofReal (S ^ (p - 2)) * ENNReal.ofReal C ^ (2 : ℝ)) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp_pos.le]
    exact ENNReal.rpow_le_rpow hlin (by positivity)
  exact ⟨hel.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top))), hel⟩
private lemma tendsto_setIntegral_rpow_sub_of_bounds {μ : Measure ℝ} {p S C : ℝ} (hp : 2 ≤ p)
    (hS : 0 ≤ S) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2 : ∀ n, eLpNorm (f n) 2 μ ≤ ENNReal.ofReal C) (hg2 : eLpNorm g 2 μ ≤ ENNReal.ofReal C)
    (hf_le : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ S) (hg_le : ∀ᵐ x ∂μ, |g x| ≤ S)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : Tendsto (fun n ↦
      (∫ x, |f n x| ^ p ∂μ) - (∫ x, |f n x - g x| ^ p ∂μ) - ∫ x, |g x| ^ p ∂μ) atTop (𝓝 0) := by
  let M : ℝ≥0∞ := (ENNReal.ofReal (S ^ (p - 2)) * ENNReal.ofReal C ^ (2 : ℝ)) ^ (1 / p)
  have hM_lt : M < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top))
  simpa only [sub_self, Real.norm_eq_abs] using (MeasureTheory.tendsto_integral_norm_rpow_sub_ofReal
    (by linarith : 0 < p) hf_meas (memLp_and_eLpNorm_le_of_two_of_le hp hS hg_meas hg2 hg_le).1
    hae ⟨M, hM_lt, Eventually.of_forall fun n ↦ (memLp_and_eLpNorm_le_of_two_of_le hp hS
      (hf_meas n) (hf2 n) (hf_le n)).2⟩).sub_const (∫ x, ‖g x‖ ^ p ∂μ)
private lemma eLpNorm_two_le_of_ae_eq {s : Set ℝ} {Ω : Opens ℝ}
    (w : TauCeti.W1p (volume : Measure ℝ) Ω 2) {f : ℝ → ℝ} (v : Lp ℝ 2 (volume.restrict s))
    (hnorm : ‖v‖ = ‖TauCeti.W1p.value w‖) (hf : (v : ℝ → ℝ) =ᵐ[volume.restrict s] f) :
    eLpNorm f 2 (volume.restrict s) ≤ ENNReal.ofReal ‖w‖ := by
  rw [eLpNorm_congr_ae hf.symm, ← Lp.eNorm_def v, ← ofReal_norm v, hnorm]
  exact ENNReal.ofReal_le_ofReal (TauCeti.W1p.norm_value_le w)
private lemma tendsto_edge_lp_sub_of_tendsto_toWeakSpace {p : ℝ} (hp : 2 ≤ p)
    {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) (e : BEdge) :
    Tendsto (fun n ↦ (∫ x in Ioo 0 (G.edgeLen e), |edgeRep (u n) e x| ^ p) -
        (∫ x in Ioo 0 (G.edgeLen e), |edgeRep (u n - u₀) e x| ^ p) -
        ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u₀ e x| ^ p) atTop (𝓝 0) := by
  obtain ⟨C, _, hCu0, hCn⟩ := exists_bound_map_of_tendsto_toWeakSpace (edgeProjL e) hu
  let B : ℝ := ‖(raylessCore G).edgeH1RepMap e‖ + 1
  have hrep_le (w : GenGraphH1 G) {x : ℝ} (hx : x ∈ Ioo 0 (G.edgeLen e)) :
      |edgeRep w e x| ≤ B * ‖edgeProjL e w‖ := by
    have h := (((raylessCore G).edgeH1RepMap e (edgeProjL e w)).norm_coe_le_norm
      ⟨x, Ioo_subset_Icc_self hx⟩).trans (((raylessCore G).edgeH1RepMap e).le_opNorm _)
    simp only [edgeRep_def, edgeRepMap_apply, projIcc_of_mem (G.edgeLen_nonneg e)
      (Ioo_subset_Icc_self hx), Real.norm_eq_abs] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [norm_nonneg ((raylessCore G).edgeH1RepMap e)]) (norm_nonneg _))
  have hel2 (w : GenGraphH1 G) := eLpNorm_two_le_of_ae_eq (edgeProjL e w) (GenGraphL2.edgePart
    (toL2 w) e) (congrArg norm (edgePart_toL2 w e)) (edgePart_toL2_ae_eq_edgeRep w e)
  exact (tendsto_setIntegral_rpow_sub_of_bounds (μ := volume.restrict (Ioo 0 (G.edgeLen e)))
    hp (by positivity) (fun n ↦ (continuous_edgeRep (u n) e).aestronglyMeasurable)
    (continuous_edgeRep u₀ e).aestronglyMeasurable (fun n ↦ (hel2 (u n)).trans
      (ENNReal.ofReal_le_ofReal (hCn n))) ((hel2 u₀).trans (ENNReal.ofReal_le_ofReal hCu0))
    (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (hrep_le (u n) hx).trans
      (mul_le_mul_of_nonneg_left (hCn n) (by positivity)))
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ (hrep_le u₀ hx).trans
      (mul_le_mul_of_nonneg_left hCu0 (by positivity)))
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      simpa only [edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) (Ioo_subset_Icc_self hx),
        ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
          ((ContinuousMap.evalCLM ℝ ⟨x, Ioo_subset_Icc_self hx⟩).comp (edgeRepMap e)))).congr
    fun n ↦ by simp only [edgeRep_sub]
private lemma tendsto_ray_lp_sub_of_tendsto_toWeakSpace {p : ℝ} (hp : 2 ≤ p)
    {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) (r : Ray) :
    Tendsto (fun n ↦ (∫ x in Ioi (0 : ℝ), |rayRep (u n) r x| ^ p) -
        (∫ x in Ioi (0 : ℝ), |rayRep (u n - u₀) r x| ^ p) -
        ∫ x in Ioi (0 : ℝ), |rayRep u₀ r x| ^ p) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hCu0, hCn⟩ := exists_bound_map_of_tendsto_toWeakSpace (rayProjL r) hu
  have hel2 (w : GenGraphH1 G) := eLpNorm_two_le_of_ae_eq (rayProjL r w)
    (GenGraphL2.rayPart (toL2 w) r) (congrArg norm (rayPart_toL2 w r))
    (rayPart_toL2_ae_eq_rayRep w r)
  exact (tendsto_setIntegral_rpow_sub_of_bounds (μ := volume.restrict (Ioi 0)) hp hC_pos.le
    (fun n ↦ ((continuousOn_rayRep (u n) r).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi)
    (((continuousOn_rayRep u₀ r).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (fun n ↦ (hel2 (u n)).trans (ENNReal.ofReal_le_ofReal (hCn n)))
    ((hel2 u₀).trans (ENNReal.ofReal_le_ofReal hCu0)) (fun n ↦ (ae_restrict_mem
      measurableSet_Ioi).mono fun _ hx ↦ (TauCeti.W1p.abs_halfLineEval_le_norm _
        (mem_Ioi.mp hx).le).trans (hCn n)) ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
          (TauCeti.W1p.abs_halfLineEval_le_norm _ (mem_Ioi.mp hx).le).trans hCu0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
        ((TauCeti.W1p.halfLineEvalCLM x (mem_Ioi.mp hx).le).comp (rayProjL r)))).congr
    fun n ↦ by simp only [rayRep_sub]
end WeakConvergenceGeneral

section WeakConvergenceFintype
private lemma tendsto_inner_map_of_tendsto_toWeakSpace {E H : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → E} {u₀ : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (T : E →L[ℝ] H) : Tendsto (fun n ↦ ⟪T u₀, T (u n)⟫_ℝ) atTop (𝓝 (‖T u₀‖ ^ 2)) := by
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu ((innerSL ℝ (T u₀)).comp T)
private lemma norm_map_sq_le_liminf_of_tendsto_toWeakSpace {E H : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → E} {u₀ : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (T : E →L[ℝ] H) : ‖T u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦ ‖T (u n)‖ ^ 2) atTop := by
  obtain ⟨C, _, _, hCn⟩ := exists_bound_map_of_tendsto_toWeakSpace T hu
  have hlhs : Tendsto (fun n ↦ 2 * ⟪T u₀, T (u n)⟫_ℝ - ‖T u₀‖ ^ 2) atTop (𝓝 (‖T u₀‖ ^ 2)) := by
    convert ((tendsto_inner_map_of_tendsto_toWeakSpace hu T).const_mul 2).sub_const
      (‖T u₀‖ ^ 2) using 1; congr 1; ring
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖T (u n)‖ ^ 2) := ⟨C ^ 2, eventually_map.mpr
    (Eventually.of_forall fun n ↦ pow_le_pow_left₀ (norm_nonneg _) (hCn n) 2)⟩
  rw [← hlhs.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_) hlhs.isBoundedUnder_ge
    hbdd.isCoboundedUnder_ge
  have hsq := norm_sub_sq_real (T (u n)) (T u₀); rw [real_inner_comm] at hsq
  linarith [sq_nonneg ‖T (u n) - T u₀‖]
private lemma tendsto_norm_map_sq_sub_of_tendsto_toWeakSpace {E H : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → E} {u₀ : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (T : E →L[ℝ] H) :
    Tendsto (fun n ↦ ‖T (u n)‖ ^ 2 - ‖T (u n - u₀)‖ ^ 2 - ‖T u₀‖ ^ 2) atTop (𝓝 0) := by
  refine ((show (2 : ℝ) * (‖T u₀‖ ^ 2 - ‖T u₀‖ ^ 2) = 0 by ring) ▸
      ((tendsto_inner_map_of_tendsto_toWeakSpace hu T).sub_const
        (‖T u₀‖ ^ 2)).const_mul 2).congr fun n ↦ ?_
  rw [T.map_sub]; have hsq := norm_sub_sq_real (T (u n)) (T u₀); rw [real_inner_comm] at hsq
  linarith
private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : _root_.MetricGraph V BEdge Ray}
/-- **Weak lower semicontinuity of the $L^2$ norm** on `GenGraphH1 G`. -/
theorem norm_toL2_sq_le_liminf_of_tendsto_toWeakSpace {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) : ‖toL2 u₀‖ ^ 2 ≤
    Filter.liminf (fun n ↦ ‖toL2 (u n)‖ ^ 2) atTop := norm_map_sq_le_liminf_of_tendsto_toWeakSpace
  hu toL2
/-- **Weak lower semicontinuity of the Dirichlet energy** on `GenGraphH1 G`. -/
theorem norm_toDerivL2_sq_le_liminf_of_tendsto_toWeakSpace {u : ℕ → GenGraphH1 G}
    {u₀ : GenGraphH1 G} (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) : ‖toDerivL2 u₀‖ ^ 2 ≤ Filter.liminf (fun n ↦
    ‖toDerivL2 (u n)‖ ^ 2) atTop := norm_map_sq_le_liminf_of_tendsto_toWeakSpace hu toDerivL2
/-- **Hilbert $L^2$ mass splitting**:
`‖toL2 (u n)‖^2 - ‖toL2 (u n - u₀)‖^2 - ‖toL2 u₀‖^2 → 0`. -/
theorem tendsto_norm_toL2_sq_sub_of_tendsto_toWeakSpace {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) : Tendsto (fun n ↦ ‖toL2 (u n)‖ ^ 2 -
    ‖toL2 (u n - u₀)‖ ^ 2 - ‖toL2 u₀‖ ^ 2) atTop (𝓝 0) :=
  tendsto_norm_map_sq_sub_of_tendsto_toWeakSpace hu toL2
/-- **Hilbert Dirichlet-energy splitting**:
`‖toDerivL2 (u n)‖^2 - ‖toDerivL2 (u n - u₀)‖^2 - ‖toDerivL2 u₀‖^2 → 0`. -/
theorem tendsto_norm_toDerivL2_sq_sub_of_tendsto_toWeakSpace {u : ℕ → GenGraphH1 G}
    {u₀ : GenGraphH1 G} (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) : Tendsto (fun n ↦ ‖toDerivL2 (u n)‖ ^ 2 -
      ‖toDerivL2 (u n - u₀)‖ ^ 2 - ‖toDerivL2 u₀‖ ^ 2) atTop (𝓝 0) :=
  tendsto_norm_map_sq_sub_of_tendsto_toWeakSpace hu toDerivL2
/-- **Brezis--Lieb $L^p$ splitting on `GenGraphH1 G`**: for `2 ≤ p`, if `u n ⇀ u₀` weakly in
`GenGraphH1 G`, then `lpEnergy p (u n) - lpEnergy p (u n - u₀) - lpEnergy p u₀ → 0`. -/
theorem tendsto_lpEnergy_sub_of_tendsto_toWeakSpace {p : ℝ} (hp : 2 ≤ p)
    {u : ℕ → GenGraphH1 G} {u₀ : GenGraphH1 G}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (GenGraphH1 G) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (GenGraphH1 G) u₀))) :
    Tendsto (fun n ↦ lpEnergy p (u n) - lpEnergy p (u n - u₀) - lpEnergy p u₀) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n ↦
      (∑ e : BEdge, ((∫ x in Ioo 0 (G.edgeLen e), |edgeRep (u n) e x| ^ p) -
        (∫ x in Ioo 0 (G.edgeLen e), |edgeRep (u n - u₀) e x| ^ p) -
        ∫ x in Ioo 0 (G.edgeLen e), |edgeRep u₀ e x| ^ p)) +
      ∑ r : Ray, ((∫ x in Ioi (0 : ℝ), |rayRep (u n) r x| ^ p) -
        (∫ x in Ioi (0 : ℝ), |rayRep (u n - u₀) r x| ^ p) -
        ∫ x in Ioi (0 : ℝ), |rayRep u₀ r x| ^ p)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_sum_zero (Finset.univ : Finset BEdge) fun e _ ↦
        tendsto_edge_lp_sub_of_tendsto_toWeakSpace hp hu e).add
      (tendsto_sum_zero Finset.univ fun r _ ↦ tendsto_ray_lp_sub_of_tendsto_toWeakSpace hp hu r)
  refine hsum.congr fun n ↦ ?_; simp only [lpEnergy_def, Finset.sum_sub_distrib]; ring
end WeakConvergenceFintype

end GenGraphH1

/-! ### 7. Linear ray cutoff `rayCutoffLinear` and ray extension into `GenGraphH1` -/

section RayCutoff
private lemma memLp_exp_shift_Ioi : MemLp (fun x : ℝ ↦ Real.exp (-(x - 1))) 2
    (volume.restrict (Ioi 1)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), show (fun x : ℝ ↦ Real.exp (-(x - 1)) ^ 2) =
    fun x ↦ Real.exp 2 * Real.exp (-2 * x) from funext fun x ↦ by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 1).const_mul _
private noncomputable def linearRampH1 : GenRayH1 :=
  TauCeti.W1p.glueAtPoint (x₀ := 1) zero_lt_one (f₁ := fun x ↦ x) (g₁ := fun _ ↦ 1)
    (f₂ := fun x ↦ Real.exp (-(x - 1))) (g₂ := fun x ↦ -Real.exp (-(x - 1)))
    continuous_id.continuousOn (by fun_prop) (by simp)
    (memLp_const 1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 1))) memLp_exp_shift_Ioi
    memLp_exp_shift_Ioi.neg (fun a b _ _ _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul,
      mul_one]) (fun a b _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.exp (-(x - 1))) (f' := fun x : ℝ ↦ -Real.exp (-(x - 1)))
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).sub_const 1).neg.exp)
      (Continuous.intervalIntegrable (by fun_prop) a b)).symm)
private lemma rayCutoff_ftc_le_one (w : GenRayH1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) : b * TauCeti.W1p.halfLineEval w b - a * TauCeti.W1p.halfLineEval w a =
      ∫ t in a..b, (TauCeti.W1p.halfLineEval w t + t * (TauCeti.W1p.gradient w : ℝ → ℝ) t) := by
  have hev : ∀ x ∈ Icc (0 : ℝ) 1, TauCeti.W1p.halfLineEval linearRampH1 x = x := fun _ hx ↦ by
    unfold linearRampH1; exact TauCeti.W1p.halfLineEval_glueAtPoint_of_le _ _ _ _ _ _ _ _ _ hx
  have hgrad_ramp : (TauCeti.W1p.gradient linearRampH1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun _ ↦ (1 : ℝ) := by
    unfold linearRampH1; exact TauCeti.W1p.gradient_glueAtPoint_Ioo_ae _ _ _ _ _ _ _ _ _
  have hmul := TauCeti.W1p.halfLineEval_sub_eq_integral_gradient
    (TauCeti.W1p.halfLineMul linearRampH1 w) ha (ha.trans hab)
  simp only [TauCeti.W1p.halfLineEval_halfLineMul, hev b ⟨ha.trans hab, hb1⟩,
    hev a ⟨ha, hab.trans hb1⟩] at hmul
  rw [hmul]; refine intervalIntegral.integral_congr_ae ?_
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans_le hb1⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset
      (fun _ ht ↦ ha.trans_lt ht.1) (TauCeti.W1p.gradient_halfLineMul_ae linearRampH1 w)),
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_restrict_of_ae_restrict_of_subset hsub hgrad_ramp),
    volume.ae_ne b] with t hgm hgr htb hmem
  rw [uIoc_of_le hab] at hmem; have ht : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
  rw [hgm ht, hgr ht, one_mul, hev t (Ioo_subset_Icc_self (hsub ht))]
private lemma rayCutoff_grad_Ioo_memLp (w : GenRayH1) : MemLp (fun t ↦
    TauCeti.W1p.halfLineEval w t + t * (TauCeti.W1p.gradient w : ℝ → ℝ) t)
    2 (volume.restrict (Ioo 0 1)) := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hg := (Lp.memLp (TauCeti.W1p.gradient w)).mono_measure (Measure.restrict_mono hsub le_rfl)
  refine (((Lp.memLp (TauCeti.W1p.value w)).ae_eq
    (TauCeti.W1p.value_ae_eq_halfLineEval w)).mono_measure (Measure.restrict_mono hsub
      le_rfl)).add (hg.of_le (measurable_id.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le]
  exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)).trans_eq (one_mul _)
/-- Linear origin cutoff in `GenRayH1` multiplying `w ∈ H^1(0, ∞)` by `t ↦ min t 1` on `[0, ∞)`
via `TauCeti.W1p.glueAtPoint` (internally `ofHalfLineFTC`). It vanishes at `0` and agrees
identically with `w` on `[1, ∞)`. -/
noncomputable def rayCutoffLinear (w : GenRayH1) : GenRayH1 := TauCeti.W1p.glueAtPoint (x₀ := 1)
  zero_lt_one (f₁ := fun t ↦ t * TauCeti.W1p.halfLineEval w t)
  (g₁ := fun t ↦ TauCeti.W1p.halfLineEval w t + t * (TauCeti.W1p.gradient w : ℝ → ℝ) t)
  (f₂ := TauCeti.W1p.halfLineEval w) (g₂ := TauCeti.W1p.gradient w)
  (continuous_id.continuousOn.mul ((TauCeti.W1p.continuousOn_halfLineEval w).mono fun _ h ↦ h.1))
  ((TauCeti.W1p.continuousOn_halfLineEval w).mono (Ici_subset_Ici.mpr zero_le_one)) (one_mul _)
  (rayCutoff_grad_Ioo_memLp w) (((Lp.memLp (TauCeti.W1p.value w)).ae_eq
    (TauCeti.W1p.value_ae_eq_halfLineEval w)).mono_measure (Measure.restrict_mono
      (Ioi_subset_Ioi zero_le_one) le_rfl)) ((Lp.memLp (TauCeti.W1p.gradient w)).mono_measure
    (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
  (fun _ _ ha hab hb1 ↦ rayCutoff_ftc_le_one w ha hab hb1) (fun _ _ h1a hab ↦
    TauCeti.W1p.halfLineEval_sub_eq_integral_gradient w (zero_le_one.trans h1a)
      (zero_le_one.trans (h1a.trans hab)))
lemma rayCutoffLinear_def (w : GenRayH1) (x : ℝ) : TauCeti.W1p.halfLineEval (rayCutoffLinear w) x =
    min x 1 * TauCeti.W1p.halfLineEval w x := by
  rcases lt_or_ge x 0 with hx | hx
  · simp [hx]
  · unfold rayCutoffLinear; rcases le_or_gt x 1 with hx1 | h1x
    · rw [min_eq_left hx1]
      exact TauCeti.W1p.halfLineEval_glueAtPoint_of_le _ _ _ _ _ _ _ _ _ ⟨hx, hx1⟩
    · rw [min_eq_right h1x.le, one_mul]
      exact TauCeti.W1p.halfLineEval_glueAtPoint_of_ge _ _ _ _ _ _ _ _ _ h1x.le
@[simp, grind =] theorem halfLineEval_rayCutoffLinear (w : GenRayH1) (x : ℝ) :
    TauCeti.W1p.halfLineEval (rayCutoffLinear w) x = min x 1 * TauCeti.W1p.halfLineEval w x :=
  rayCutoffLinear_def w x
/-- `rayCutoffLinear w` vanishes at the ray origin `0`. -/
@[grind =] theorem halfLineEval_rayCutoffLinear_zero (w : GenRayH1) :
    TauCeti.W1p.halfLineEval (rayCutoffLinear w) 0 = 0 := by simp
/-- On `[1, ∞)`, `rayCutoffLinear w` agrees identically with `w`. -/
theorem halfLineEval_rayCutoffLinear_of_ge_one (w : GenRayH1) {x : ℝ} (hx : 1 ≤ x) :
    TauCeti.W1p.halfLineEval (rayCutoffLinear w) x = TauCeti.W1p.halfLineEval w x := by
  rw [halfLineEval_rayCutoffLinear, min_eq_right hx, one_mul]
/-- Pointwise modulus contraction `|(rayCutoffLinear w)(x)| ≤ |w(x)|` for all `x : ℝ`. -/
theorem abs_halfLineEval_rayCutoffLinear_le (w : GenRayH1) (x : ℝ) :
    |TauCeti.W1p.halfLineEval (rayCutoffLinear w) x| ≤ |TauCeti.W1p.halfLineEval w x| := by
  rcases lt_or_ge x 0 with hx | hx
  · simp [hx]
  · rw [halfLineEval_rayCutoffLinear, abs_mul, abs_of_nonneg (le_min hx zero_le_one)]
    exact (mul_le_mul_of_nonneg_right (min_le_right x 1) (abs_nonneg _)).trans_eq (one_mul _)
/-- On `(0, 1)`, the weak gradient of `rayCutoffLinear w` equals `w(t) + t w'(t)` a.e. -/
theorem gradient_rayCutoffLinear_Ioo_ae (w : GenRayH1) :
    (TauCeti.W1p.gradient (rayCutoffLinear w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t ↦ TauCeti.W1p.halfLineEval w t + t * (TauCeti.W1p.gradient w : ℝ → ℝ) t := by
  unfold rayCutoffLinear; exact TauCeti.W1p.gradient_glueAtPoint_Ioo_ae _ _ _ _ _ _ _ _ _
/-- On `(1, ∞)`, the weak gradient of `rayCutoffLinear w` agrees a.e. with `gradient w`. -/
theorem gradient_rayCutoffLinear_Ioi_ae (w : GenRayH1) :
    (TauCeti.W1p.gradient (rayCutoffLinear w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 1)]
      TauCeti.W1p.gradient w := by
  unfold rayCutoffLinear; exact TauCeti.W1p.gradient_glueAtPoint_Ioi_ae _ _ _ _ _ _ _ _ _
/-- Exact $L^p$ identity on `(1, ∞)` for `rayCutoffLinear w`. -/
theorem setIntegral_rpow_rayCutoffLinear_Ioi_one (p : ℝ) (w : GenRayH1) :
    ∫ t in Ioi (1 : ℝ), |TauCeti.W1p.halfLineEval (rayCutoffLinear w) t| ^ p = ∫ t in Ioi (1 : ℝ),
      |TauCeti.W1p.halfLineEval w t| ^ p := setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
  congrArg (fun z : ℝ ↦ |z| ^ p) (halfLineEval_rayCutoffLinear_of_ge_one w (mem_Ioi.mp ht).le)
/-- $L^p$ contraction bound on `(0, 1)` for `rayCutoffLinear w` (`2 ≤ p`). -/
theorem setIntegral_rpow_rayCutoffLinear_Ioo_le {p : ℝ} (hp : 2 ≤ p) (w : GenRayH1) :
    ∫ t in Ioo (0 : ℝ) 1, |TauCeti.W1p.halfLineEval (rayCutoffLinear w) t| ^ p ≤
      ∫ t in Ioo (0 : ℝ) 1, |TauCeti.W1p.halfLineEval w t| ^ p := setIntegral_mono_on
  ((GenGraphH1.integrableOn_halfLineEval_rpow hp (rayCutoffLinear w)).mono_set (fun _ ht ↦ ht.1))
  ((GenGraphH1.integrableOn_halfLineEval_rpow hp w).mono_set (fun _ ht ↦ ht.1)) measurableSet_Ioo
  fun t _ ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_halfLineEval_rayCutoffLinear_le w t) (by linarith)
/-- Exact $L^2$ identity on `(1, ∞)` for `rayCutoffLinear w`. -/
theorem setIntegral_sq_rayCutoffLinear_Ioi_one (w : GenRayH1) :
    ∫ t in Ioi (1 : ℝ), (TauCeti.W1p.halfLineEval (rayCutoffLinear w) t) ^ 2 = ∫ t in Ioi (1 : ℝ),
      (TauCeti.W1p.halfLineEval w t) ^ 2 := by
  simpa only [Real.rpow_two, sq_abs] using setIntegral_rpow_rayCutoffLinear_Ioi_one 2 w
/-- $L^2$ contraction bound on `(0, 1)` for `rayCutoffLinear w`. -/
theorem setIntegral_sq_rayCutoffLinear_Ioo_le (w : GenRayH1) :
    ∫ t in Ioo (0 : ℝ) 1, (TauCeti.W1p.halfLineEval (rayCutoffLinear w) t) ^ 2 ≤ ∫ t in Ioo (0 : ℝ)
      1, (TauCeti.W1p.halfLineEval w t) ^ 2 := by
  simpa only [Real.rpow_two, sq_abs] using setIntegral_rpow_rayCutoffLinear_Ioo_le le_rfl w
/-- Global $L^2$ norm contraction `‖value (rayCutoffLinear w)‖ ≤ ‖value w‖`. -/
theorem norm_value_rayCutoffLinear_le (w : GenRayH1) :
    ‖TauCeti.W1p.value (rayCutoffLinear w)‖ ≤ ‖TauCeti.W1p.value w‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_halfLineEval (rayCutoffLinear w),
    TauCeti.W1p.value_ae_eq_halfLineEval w] with t h1 h2
  rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_halfLineEval_rayCutoffLinear_le w t
/-- Exact gradient-$L^2$ identity on `(1, ∞)` for `rayCutoffLinear w`. -/
theorem setIntegral_gradient_sq_rayCutoffLinear_Ioi_one (w : GenRayH1) :
    ∫ t in Ioi (1 : ℝ), (TauCeti.W1p.gradient (rayCutoffLinear w) t) ^ 2 = ∫ t in Ioi (1 : ℝ),
      (TauCeti.W1p.gradient w t) ^ 2 := MeasureTheory.integral_congr_ae
  ((gradient_rayCutoffLinear_Ioi_ae w).mono fun _ h ↦ congrArg (· ^ 2) h)
/-- Gradient-$L^2$ bound on `(0, 1)` for `rayCutoffLinear w`:
`∫_{Ioo 0 1} |(rayCutoffLinear w)'|^2 ≤ 2 ∫_{Ioo 0 1} |w|^2 + 2 ∫_{Ioo 0 1} |w'|^2`. -/
theorem setIntegral_gradient_sq_rayCutoffLinear_Ioo_le (w : GenRayH1) :
    ∫ t in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient (rayCutoffLinear w) t) ^ 2 ≤
      2 * (∫ t in Ioo (0 : ℝ) 1, (TauCeti.W1p.halfLineEval w t) ^ 2) +
        2 * ∫ t in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient w t) ^ 2 := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hg_sq (u : GenRayH1) : IntegrableOn (fun t ↦ (TauCeti.W1p.gradient u t) ^ 2) (Ioo 0 1)
      volume := by
    simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq.mono_measure
        (Measure.restrict_mono hsub le_rfl)
  have hw_sq := (GenGraphH1.integrableOn_halfLineEval_sq w).mono_set hsub
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← integral_add (hw_sq.const_mul 2) ((hg_sq w).const_mul 2)]
  refine integral_mono_ae (hg_sq (rayCutoffLinear w))
    ((hw_sq.const_mul 2).add ((hg_sq w).const_mul 2)) ?_
  filter_upwards [gradient_rayCutoffLinear_Ioo_ae w, ae_restrict_mem measurableSet_Ioo]
    with t ht hmem
  rw [ht]; have ht2 : t ^ 2 ≤ 1 := by nlinarith [hmem.1, hmem.2]
  nlinarith [sq_nonneg (TauCeti.W1p.halfLineEval w t - t * (TauCeti.W1p.gradient w : ℝ → ℝ) t),
    mul_le_mul_of_nonneg_right ht2 (sq_nonneg ((TauCeti.W1p.gradient w : ℝ → ℝ) t))]
/-- Embed `w : GenRayH1` vanishing at `0` (such as `rayCutoffLinear v`) into `GenGraphH1 G` along
ray `r`, extending by `0` on all bounded edges and all other rays. -/
noncomputable def GenGraphH1.ofRayZeroOrigin {V BEdge Ray : Type*}
    {G : _root_.MetricGraph V BEdge Ray} (r : Ray) (w : GenRayH1)
    (hw : TauCeti.W1p.halfLineEval w 0 = 0) : GenGraphH1 G := by
  classical
  let fr : PiLp 2 fun _ : Ray ↦ GenRayH1 := PiLp.single 2 r w
  let u₀ : AmbientGraphH1 G := WithLp.toLp 2 (0, fr)
  refine ⟨u₀, mem_genGraphH1Submodule_iff.mpr fun v h₁ h₂ ↦ ?_⟩
  have htr : ∀ h : G.IncidHalfEdge v, genHalfEdgeTraceL G h u₀ = 0 := fun h ↦ by
    cases h with
    | outEdge e _ | inEdge e _ =>
        change ((raylessCore G).edgeH1RepMap e 0) _ = 0
        rw [((raylessCore G).edgeH1RepMap e).map_zero, ContinuousMap.zero_apply]
    | ray r' _ =>
        rw [genHalfEdgeTraceL_ray]; change TauCeti.W1p.halfLineEval (fr r') 0 = 0
        by_cases hrr : r' = r
        · subst hrr; simpa [fr] using hw
        · simp [fr, hrr]
  exact (htr h₁).trans (htr h₂).symm
/-- Componentwise characterization of `(GenGraphH1.ofRayZeroOrigin r w hw).1` in
`AmbientGraphH1 G`: zero on all bounded edges, `w` on ray `r`, and `0` on every other ray. -/
lemma GenGraphH1.ofRayZeroOrigin_eq {V BEdge Ray : Type*} {G : _root_.MetricGraph V BEdge Ray}
    (r : Ray) (w : GenRayH1) (hw : TauCeti.W1p.halfLineEval w 0 = 0) :
    (GenGraphH1.ofRayZeroOrigin (G := G) r w hw).1.fst = 0 ∧
      (GenGraphH1.ofRayZeroOrigin (G := G) r w hw).1.snd r = w ∧
      ∀ r' ≠ r, (GenGraphH1.ofRayZeroOrigin (G := G) r w hw).1.snd r' = 0 := by
  classical
  refine ⟨rfl, ?_, fun r' hr' ↦ ?_⟩
  · change (PiLp.single 2 r w : PiLp 2 fun _ : Ray ↦ GenRayH1) r = w; simp
  · change (PiLp.single 2 r w : PiLp 2 fun _ : Ray ↦ GenRayH1) r' = 0; simp [hr']
@[simp, grind =] lemma GenGraphH1.edgeRep_ofRayZeroOrigin {V BEdge Ray : Type*}
    {G : _root_.MetricGraph V BEdge Ray} (r : Ray) (w : GenRayH1)
      (hw : TauCeti.W1p.halfLineEval w 0 = 0)
    (e : BEdge) (x : ℝ) : GenGraphH1.edgeRep (GenGraphH1.ofRayZeroOrigin (G := G) r w hw) e x =
      0 := by
  change ((raylessCore G).edgeH1RepMap e 0) (projIcc 0 ((raylessCore G).edgeLen e) _ x) = 0
  rw [((raylessCore G).edgeH1RepMap e).map_zero, ContinuousMap.zero_apply]
@[simp, grind =] lemma GenGraphH1.rayRep_ofRayZeroOrigin_self {V BEdge Ray : Type*}
    {G : _root_.MetricGraph V BEdge Ray} (r : Ray) (w : GenRayH1)
      (hw : TauCeti.W1p.halfLineEval w 0 = 0)
    (x : ℝ) : GenGraphH1.rayRep (GenGraphH1.ofRayZeroOrigin (G := G) r w hw) r x =
      TauCeti.W1p.halfLineEval w x := by
  classical
  change TauCeti.W1p.halfLineEval ((PiLp.single 2 r w : PiLp 2 fun _ : Ray ↦ GenRayH1) r) x = _
  simp
@[simp, grind =] lemma GenGraphH1.rayRep_ofRayZeroOrigin_of_ne {V BEdge Ray : Type*}
    {G : _root_.MetricGraph V BEdge Ray} {r r' : Ray} (hne : r' ≠ r) (w : GenRayH1)
    (hw : TauCeti.W1p.halfLineEval w 0 = 0) (x : ℝ) :
    GenGraphH1.rayRep (GenGraphH1.ofRayZeroOrigin (G := G) r w hw) r' x = 0 := by
  classical
  change TauCeti.W1p.halfLineEval ((PiLp.single 2 r w : PiLp 2 fun _ : Ray ↦ GenRayH1) r') x = 0
  simp [hne]
end RayCutoff

/-! ### 8. Non-vacuity and sharpness witnesses on the unit tadpole graph -/

/-- Concrete positive and negative witnesses on the 1-loop, 1-ray tadpole graph
`_root_.MetricGraph Unit Unit Unit` with loop length `1`:
1. Constant `1` on the loop with `TauCeti.W1p.halfLineExp` on the ray yields `u : GenGraphH1 G`
   with `GenGraphH1.vertexVal u () = 1` and `GenGraphH1.toL2 u ≠ 0`.
2. Zero on the loop with `TauCeti.W1p.halfLineExp` on the ray yields `w : AmbientGraphH1 G`
   outside `genGraphH1Submodule G`. -/
private theorem exists_tadpole_genGraphH1_witnesses :
    let G : _root_.MetricGraph Unit Unit Unit :=
      ofEdgeLen (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ ())
    (∃ u : GenGraphH1 G, GenGraphH1.vertexVal u () = 1 ∧ GenGraphH1.toL2 u ≠ 0) ∧
      (∃ w : AmbientGraphH1 G, w ∉ genGraphH1Submodule G) := by
  let G : _root_.MetricGraph Unit Unit Unit :=
    ofEdgeLen (fun _ ↦ ()) (fun _ ↦ ()) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ ())
  have hlen : (0 : ℝ) < G.edgeLen () := G.edgeLen_pos ()
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen ())
  let cLoop : (raylessCore G).EdgeH1 () := TauCeti.W1p.const (mu := (volume : Measure ℝ))
    (Omega := ⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩) (p := 2) 1
  have hcLoop_rep : ∀ t : Icc 0 (G.edgeLen ()), TauCeti.W1p.intervalRepresentativeL (p := 2) hlen
      cLoop t = 1 := fun t ↦ by
    change TauCeti.W1p.intervalRepresentativeL (p := 2) hlen (TauCeti.W1p.const 1) t = 1
    rw [TauCeti.W1p.intervalRepresentativeL_const (p := 2) hlen 1]; rfl
  let u₀ : AmbientGraphH1 G := WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ cLoop),
    WithLp.toLp 2 (fun _ ↦ TauCeti.W1p.halfLineExp))
  have hu₀_tr : ∀ (v : Unit) (h : G.IncidHalfEdge v), genHalfEdgeTraceL G h u₀ = 1 := fun _ h ↦ by
    cases h with
    | outEdge e _ => cases e; rw [genHalfEdgeTraceL_outEdge, edgeH1RepMap_def]; exact hcLoop_rep _
    | inEdge e _ => cases e; rw [genHalfEdgeTraceL_inEdge, edgeH1RepMap_def]; exact hcLoop_rep _
    | ray r _ =>
        cases r; rw [genHalfEdgeTraceL_ray]; exact TauCeti.W1p.halfLineEval_halfLineExp_zero
  let u : GenGraphH1 G :=
    ⟨u₀, mem_genGraphH1Submodule_iff.mpr fun v h₁ h₂ ↦ (hu₀_tr v h₁).trans (hu₀_tr v h₂).symm⟩
  have hu_val : GenGraphH1.vertexVal u () = 1 := by
    rw [GenGraphH1.vertexVal_eq_genHalfEdgeTraceL u (.ray () rfl)]; exact hu₀_tr () (.ray () rfl)
  let w₀ : AmbientGraphH1 G := WithLp.toLp 2 (0, WithLp.toLp 2 (fun _ ↦ TauCeti.W1p.halfLineExp))
  refine ⟨⟨u, hu_val, fun h0 ↦ by
    have h2 : GenGraphH1.vertexVal u () = 0 := by
      rw [GenGraphH1.injective_toL2 (h0.trans GenGraphH1.toL2.map_zero.symm),
        GenGraphH1.vertexVal_zero]
    linarith⟩, ⟨w₀, fun hmem ↦ by
    have heq := (mem_genGraphH1Submodule_iff.mp hmem) () (.outEdge () rfl) (.ray () rfl)
    have hout : genHalfEdgeTraceL G (.outEdge () rfl) w₀ = 0 := by
      rw [genHalfEdgeTraceL_outEdge, WithLp.toLp_fst, PiLp.zero_apply,
        ((raylessCore G).edgeH1RepMap ()).map_zero, ContinuousMap.zero_apply]
    have hray : genHalfEdgeTraceL G (.ray () rfl) w₀ = 1 := by
      rw [genHalfEdgeTraceL_ray]; exact TauCeti.W1p.halfLineEval_halfLineExp_zero
    linarith⟩⟩

end PaperLib.MetricGraph
