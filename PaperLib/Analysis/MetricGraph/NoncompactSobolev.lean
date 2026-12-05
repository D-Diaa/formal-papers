module

public import PaperLib.Analysis.MetricGraph.Sobolev
public import PaperLib.Analysis.MetricGraph.TruncatedGreen
public import PaperLib.Analysis.Sobolev.HalfLine
public import Mathlib.Analysis.InnerProductSpace.Subspace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev and $L^2$ Spaces on Noncompact Metric Multigraphs

Canonical real $L^2$ and $H^1$ Hilbert spaces (`MetricGraph.NoncompactGraphL2`,
`MetricGraph.NoncompactGraphH1`) on `G : MetricGraph V BEdge Ray` (having both bounded edges
`BEdge` and unbounded rays `Ray`), continuous edge/ray/vertex representatives, `boundedCore`
restriction/extension bridges (`toCoreFormDomain`, `ofCoreFormDomain`), the Stampacchia modulus
(`NoncompactGraphH1.abs`), and non-vacuity witnesses.
-/

@[expose] public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Noncompact $L^2(\mathcal{G}; \mathbb{R})$ Space -/

section NoncompactL2Basic
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)

/-- Open coordinate domain on `ℝ` indexed by `BEdge ⊕ Ray`: `(0, G.edgeLen e)` on bounded edges
and `(0, ∞)` (`TauCeti.W1p.halfLineOpens`) on rays. -/
abbrev noncompactDomainOpen : BEdge ⊕ Ray → Opens ℝ
  | .inl e => ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩
  | .inr _ => TauCeti.W1p.halfLineOpens

/-- Canonical real $L^2$ Hilbert space on `G` with bounded edges `BEdge` and rays `Ray`. -/
abbrev NoncompactGraphL2 : Type _ :=
  PiLp 2 fun x : BEdge ⊕ Ray ↦ Lp ℝ 2 (volume.restrict (G.noncompactDomainOpen x : Set ℝ))

/-- Every bounded-edge component `f (.inl e)` is integrable on `(0, G.edgeLen e)`. -/
theorem integrableOn_noncompactGraphL2_edge {G : MetricGraph V BEdge Ray}
    (f : G.NoncompactGraphL2) (e : BEdge) :
    IntegrableOn (f (.inl e)) (Ioo 0 (G.edgeLen e)) volume :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen e)
  (Lp.memLp (f (.inl e))).integrable one_le_two

/-- Embedding into `G.NoncompactGraphL2` of continuous edge profiles and $L^2$ ray profiles. -/
noncomputable def noncompactGraphL2OfContinuousOn {fE : BEdge → ℝ → ℝ} {fR : Ray → ℝ → ℝ}
    (hfE : ∀ e, ContinuousOn (fE e) (Icc 0 (G.edgeLen e)))
    (hfR : ∀ r, MemLp (fR r) 2 (volume.restrict (Ioi (0 : ℝ)))) : G.NoncompactGraphL2 :=
  WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with
    | .inl e => ((hfE e).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).toLp (fE e)
    | .inr r => (hfR r).toLp (fR r)

/-- A.e. agreement of `noncompactGraphL2OfContinuousOn` with `fE e` on `(0, G.edgeLen e)`. -/
theorem noncompactGraphL2OfContinuousOn_edge_ae_eq {G : MetricGraph V BEdge Ray}
    {fE : BEdge → ℝ → ℝ} {fR : Ray → ℝ → ℝ}
    (hfE : ∀ e, ContinuousOn (fE e) (Icc 0 (G.edgeLen e)))
    (hfR : ∀ r, MemLp (fR r) 2 (volume.restrict (Ioi (0 : ℝ)))) (e : BEdge) :
    (G.noncompactGraphL2OfContinuousOn hfE hfR (.inl e) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] fE e :=
  ((hfE e).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2).coeFn_toLp

/-- A.e. agreement of `noncompactGraphL2OfContinuousOn` with `fR r` on `(0, ∞)`. -/
theorem noncompactGraphL2OfContinuousOn_ray_ae_eq {G : MetricGraph V BEdge Ray}
    {fE : BEdge → ℝ → ℝ} {fR : Ray → ℝ → ℝ}
    (hfE : ∀ e, ContinuousOn (fE e) (Icc 0 (G.edgeLen e)))
    (hfR : ∀ r, MemLp (fR r) 2 (volume.restrict (Ioi (0 : ℝ)))) (r : Ray) :
    (G.noncompactGraphL2OfContinuousOn hfE hfR (.inr r) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fR r := (hfR r).coeFn_toLp

/-- Assemble an element of `G.NoncompactGraphL2` from `fC : G.boundedCore.GraphL2` and `fR`. -/
noncomputable def noncompactGraphL2OfCoreAndRay (fC : G.boundedCore.GraphL2)
    (fR : Ray → Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) : G.NoncompactGraphL2 :=
  WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with | .inl e => fC e | .inr r => fR r

lemma noncompactGraphL2OfCoreAndRay_def (fC : G.boundedCore.GraphL2)
    (fR : Ray → Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) : G.noncompactGraphL2OfCoreAndRay fC fR =
    WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ match x with | .inl e => fC e | .inr r => fR r := rfl

@[simp, grind =] lemma noncompactGraphL2OfCoreAndRay_edge (fC : G.boundedCore.GraphL2)
    (fR : Ray → Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) (e : BEdge) :
    G.noncompactGraphL2OfCoreAndRay fC fR (.inl e) = fC e := rfl

@[simp, grind =] lemma noncompactGraphL2OfCoreAndRay_ray (fC : G.boundedCore.GraphL2)
    (fR : Ray → Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ)))) (r : Ray) :
    G.noncompactGraphL2OfCoreAndRay fC fR (.inr r) = fR r := rfl
end NoncompactL2Basic

section NoncompactL2Fintype
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray]

/-- Inner product sum formula on `G.NoncompactGraphL2` splitting into bounded edges and rays. -/
theorem inner_noncompactGraphL2_eq_sum {G : MetricGraph V BEdge Ray} (f g : G.NoncompactGraphL2) :
    ⟪f, g⟫_ℝ = (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), f (.inl e) x * g (.inl e) x) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), f (.inr r) x * g (.inr r) x := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    · rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Squared norm sum formula on `G.NoncompactGraphL2` splitting into bounded edges and rays. -/
theorem norm_sq_noncompactGraphL2_eq_sum {G : MetricGraph V BEdge Ray} (f : G.NoncompactGraphL2) :
    ‖f‖ ^ 2 = (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), (f (.inl e) x) ^ 2) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), (f (.inr r) x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
    · rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
end NoncompactL2Fintype

/-! ### 2. Noncompact $H^1(\mathcal{G})$ Hilbert Space -/

section NoncompactH1Basic
variable {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)

/-- Componentwise first-order real Sobolev Hilbert space $H^1$ on edge or ray `x`. -/
abbrev NoncompactEdgeH1 (x : BEdge ⊕ Ray) : Type :=
  TauCeti.W1p (volume : Measure ℝ) (G.noncompactDomainOpen x) 2

/-- Ambient disconnected edgewise and raywise $H^1$ direct sum on `G`. -/
abbrev NoncompactRawH1 : Type _ := PiLp 2 G.NoncompactEdgeH1

/-- Continuous linear evaluation trace along an incident half-edge or ray at vertex `v`. -/
noncomputable def noncompactHalfEdgeTraceL {v : V} :
    G.IncidHalfEdge v → (G.NoncompactRawH1 →L[ℝ] ℝ)
  | .outEdge e _ => (ContinuousMap.evalCLM ℝ (⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ :
      Icc 0 (G.edgeLen e))).comp ((TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)).comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e)))
  | .inEdge e _ => (ContinuousMap.evalCLM ℝ (⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ :
      Icc 0 (G.edgeLen e))).comp ((TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)).comp
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e)))
  | .ray r _ => (TauCeti.W1p.halfLineEvalCLM 0 le_rfl).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inr r))

@[simp, grind =] lemma noncompactHalfEdgeTraceL_outEdge {G : MetricGraph V BEdge Ray} {v : V}
    (e : BEdge) (he : G.src e = v) (u : G.NoncompactRawH1) :
    G.noncompactHalfEdgeTraceL (.outEdge e he) u =
      TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) (u (.inl e))
        ⟨0, left_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ := rfl

@[simp, grind =] lemma noncompactHalfEdgeTraceL_inEdge {G : MetricGraph V BEdge Ray} {v : V}
    (e : BEdge) (he : G.tgt e = v) (u : G.NoncompactRawH1) :
    G.noncompactHalfEdgeTraceL (.inEdge e he) u =
      TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) (u (.inl e))
        ⟨G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e)⟩ := rfl

@[simp, grind =] lemma noncompactHalfEdgeTraceL_ray {G : MetricGraph V BEdge Ray} {v : V}
    (r : Ray) (hr : G.rayOrigin r = v) (u : G.NoncompactRawH1) :
    G.noncompactHalfEdgeTraceL (.ray r hr) u = TauCeti.W1p.halfLineEval (u (.inr r)) 0 := rfl

/-- Closed Hilbert submodule $H^1(\mathcal{G}) \le \mathrm{NoncompactRawH1}$ cut out by vertex
continuity across all pairs of incident half-edges and rays at every vertex `v`. -/
noncomputable def noncompactH1Submodule : Submodule ℝ G.NoncompactRawH1 :=
  ⨅ (v : V) (h₁ : G.IncidHalfEdge v) (h₂ : G.IncidHalfEdge v),
    LinearMap.ker (G.noncompactHalfEdgeTraceL h₁ - G.noncompactHalfEdgeTraceL h₂).toLinearMap

lemma noncompactH1Submodule_def : G.noncompactH1Submodule =
    ⨅ (v : V) (h₁ : G.IncidHalfEdge v) (h₂ : G.IncidHalfEdge v),
      LinearMap.ker
        (G.noncompactHalfEdgeTraceL h₁ - G.noncompactHalfEdgeTraceL h₂).toLinearMap := rfl

/-- Membership in `G.noncompactH1Submodule` is equality of traces at every vertex. -/
@[simp, grind =] theorem mem_noncompactH1Submodule_iff {G : MetricGraph V BEdge Ray}
    {u : G.NoncompactRawH1} : u ∈ G.noncompactH1Submodule ↔
      ∀ (v : V) (h₁ h₂ : G.IncidHalfEdge v),
        G.noncompactHalfEdgeTraceL h₁ u = G.noncompactHalfEdgeTraceL h₂ u := by
  simp [noncompactH1Submodule_def, sub_eq_zero]

/-- `G.noncompactH1Submodule` is closed in `G.NoncompactRawH1`. -/
theorem isClosed_noncompactH1Submodule :
    IsClosed (G.noncompactH1Submodule : Set G.NoncompactRawH1) := by
  rw [noncompactH1Submodule_def]; simp_rw [Submodule.coe_iInf]
  exact isClosed_iInter fun v ↦ isClosed_iInter fun h₁ ↦ isClosed_iInter fun h₂ ↦
    (G.noncompactHalfEdgeTraceL h₁ - G.noncompactHalfEdgeTraceL h₂).isClosed_ker

/-- Canonical first-order real Sobolev Hilbert space $H^1(\mathcal{G})$ on `G`. -/
abbrev NoncompactGraphH1 : Type _ := G.noncompactH1Submodule

/-- `G.NoncompactGraphH1` is complete as a closed submodule of `G.NoncompactRawH1`. -/
instance instCompleteSpaceNoncompactGraphH1 : CompleteSpace G.NoncompactGraphH1 :=
  G.isClosed_noncompactH1Submodule.completeSpace_coe

/-- Induced inner-product space structure on `G.NoncompactGraphH1` for finite graphs. -/
noncomputable instance instInnerProductSpaceNoncompactGraphH1 [Fintype BEdge] [Fintype Ray] :
    InnerProductSpace ℝ G.NoncompactGraphH1 :=
  @Submodule.innerProductSpace ℝ G.NoncompactRawH1 _
    (PiLp.seminormedAddCommGroup 2 G.NoncompactEdgeH1)
    (PiLp.innerProductSpace G.NoncompactEdgeH1) G.noncompactH1Submodule
end NoncompactH1Basic

namespace NoncompactGraphH1

section BasicAPI
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Continuous linear inclusion $J : H^1(\mathcal{G}) \to L^2(\mathcal{G}; \mathbb{R})$. -/
noncomputable def toL2 : G.NoncompactGraphH1 →L[ℝ] G.NoncompactGraphL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun x ↦ TauCeti.W1p.valueL.comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) x).comp
        G.noncompactH1Submodule.subtypeL))

lemma toL2_def : (toL2 (G := G)) =
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun x ↦ TauCeti.W1p.valueL.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) x).comp
          G.noncompactH1Submodule.subtypeL)) := rfl

@[simp, grind =] lemma toL2_apply_edge (u : G.NoncompactGraphH1) (e : BEdge) :
    toL2 u (.inl e) = TauCeti.W1p.value (u.1 (.inl e)) := TauCeti.W1p.valueL_apply _

@[simp, grind =] lemma toL2_apply_ray (u : G.NoncompactGraphH1) (r : Ray) :
    toL2 u (.inr r) = TauCeti.W1p.value (u.1 (.inr r)) := TauCeti.W1p.valueL_apply _

/-- Continuous linear weak-derivative map $\partial : H^1(\mathcal{G}) \to
L^2(\mathcal{G}; \mathbb{R})$. -/
noncomputable def toDerivL2 : G.NoncompactGraphH1 →L[ℝ] G.NoncompactGraphL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun x ↦ TauCeti.W1p.gradientL.comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) x).comp
        G.noncompactH1Submodule.subtypeL))

lemma toDerivL2_def : (toDerivL2 (G := G)) =
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun x ↦ TauCeti.W1p.gradientL.comp
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) x).comp
          G.noncompactH1Submodule.subtypeL)) := rfl

@[simp, grind =] lemma toDerivL2_apply_edge (u : G.NoncompactGraphH1) (e : BEdge) :
    toDerivL2 u (.inl e) = TauCeti.W1p.gradient (u.1 (.inl e)) := TauCeti.W1p.gradientL_apply _

@[simp, grind =] lemma toDerivL2_apply_ray (u : G.NoncompactGraphH1) (r : Ray) :
    toDerivL2 u (.inr r) = TauCeti.W1p.gradient (u.1 (.inr r)) := TauCeti.W1p.gradientL_apply _

/-- `NoncompactGraphH1.toL2` is injective on `G.NoncompactGraphH1`. -/
theorem injective_toL2 : Function.Injective (toL2 (G := G)) := by
  intro u w h; apply Subtype.ext; apply PiLp.ext; rintro (e | r) <;> apply TauCeti.W1p.ext_value
  · simpa only [toL2_apply_edge] using congrArg (fun f : G.NoncompactGraphL2 ↦ f (.inl e)) h
  · simpa only [toL2_apply_ray] using congrArg (fun f : G.NoncompactGraphL2 ↦ f (.inr r)) h
end BasicAPI

section FintypeAPI
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}

/-- Exact Hilbert norm identity `‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2`. -/
theorem norm_sq_eq_add (u : G.NoncompactGraphH1) :
    ‖u‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; cases x with
  | inl e => rw [toL2_apply_edge, toDerivL2_apply_edge]
             exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  | inr r => rw [toL2_apply_ray, toDerivL2_apply_ray]
             exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _

/-- Exact Hilbert inner-product identity
`⟪u, w⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ`. -/
theorem inner_eq_add (u w : G.NoncompactGraphH1) :
    ⟪u, w⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ := by
  have h1 := norm_sq_eq_add (u + w); have h2 := norm_sq_eq_add u; have h3 := norm_sq_eq_add w
  change ‖u.1 + w.1‖ ^ 2 = ‖toL2 (u + w)‖ ^ 2 + ‖toDerivL2 (u + w)‖ ^ 2 at h1
  change ‖u.1‖ ^ 2 = ‖toL2 u‖ ^ 2 + ‖toDerivL2 u‖ ^ 2 at h2
  change ‖w.1‖ ^ 2 = ‖toL2 w‖ ^ 2 + ‖toDerivL2 w‖ ^ 2 at h3
  change ⟪u.1, w.1⟫_ℝ = ⟪toL2 u, toL2 w⟫_ℝ + ⟪toDerivL2 u, toDerivL2 w⟫_ℝ
  rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at h1; linarith

/-- Contraction bound `‖toL2 u‖ ≤ ‖u‖` on `G.NoncompactGraphH1`. -/
lemma norm_toL2_le (u : G.NoncompactGraphH1) : ‖toL2 u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq_add]; linarith [sq_nonneg ‖toDerivL2 u‖]) (norm_nonneg u)

/-- Contraction bound `‖toDerivL2 u‖ ≤ ‖u‖` on `G.NoncompactGraphH1`. -/
lemma norm_toDerivL2_le (u : G.NoncompactGraphH1) : ‖toDerivL2 u‖ ≤ ‖u‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq_add]; linarith [sq_nonneg ‖toL2 u‖]) (norm_nonneg u)

/-- Integral sum expansion of `⟪toL2 u, toL2 w⟫_ℝ` over bounded edges and rays. -/
theorem inner_toL2_eq_sum (u w : G.NoncompactGraphH1) : ⟪toL2 u, toL2 w⟫_ℝ =
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), toL2 u (.inl e) x * toL2 w (.inl e) x) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), toL2 u (.inr r) x * toL2 w (.inr r) x :=
  inner_noncompactGraphL2_eq_sum (toL2 u) (toL2 w)

/-- Integral sum expansion of `‖toL2 u‖ ^ 2` over bounded edges and rays. -/
theorem norm_sq_toL2_eq_sum (u : G.NoncompactGraphH1) : ‖toL2 u‖ ^ 2 =
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), (toL2 u (.inl e) x) ^ 2) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), (toL2 u (.inr r) x) ^ 2 :=
  norm_sq_noncompactGraphL2_eq_sum (toL2 u)

/-- Integral sum expansion of `⟪toDerivL2 u, toDerivL2 w⟫_ℝ` over bounded edges and rays. -/
theorem inner_toDerivL2_eq_sum (u w : G.NoncompactGraphH1) : ⟪toDerivL2 u, toDerivL2 w⟫_ℝ =
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), toDerivL2 u (.inl e) x * toDerivL2 w (.inl e) x) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), toDerivL2 u (.inr r) x * toDerivL2 w (.inr r) x :=
  inner_noncompactGraphL2_eq_sum (toDerivL2 u) (toDerivL2 w)

/-- Integral sum expansion of `‖toDerivL2 u‖ ^ 2` over bounded edges and rays. -/
theorem norm_sq_toDerivL2_eq_sum (u : G.NoncompactGraphH1) : ‖toDerivL2 u‖ ^ 2 =
    (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e), (toDerivL2 u (.inl e) x) ^ 2) +
      ∑ r : Ray, ∫ x in Ioi (0 : ℝ), (toDerivL2 u (.inr r) x) ^ 2 :=
  norm_sq_noncompactGraphL2_eq_sum (toDerivL2 u)
end FintypeAPI

/-! ### 3. Continuous Representatives, Vertex Values, and `boundedCore` Bridges -/

section Representatives
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

/-- Continuous linear map from `G.NoncompactGraphH1` to `C([0, G.edgeLen e], ℝ)`. -/
noncomputable def edgeRepMap (e : BEdge) :
    G.NoncompactGraphH1 →L[ℝ] C(Icc 0 (G.edgeLen e), ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)).comp
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e)).comp
      G.noncompactH1Submodule.subtypeL)

lemma edgeRepMap_def (e : BEdge) : edgeRepMap (G := G) e =
    (TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)).comp
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e)).comp
        G.noncompactH1Submodule.subtypeL) := rfl

@[simp, grind =] lemma edgeRepMap_apply (u : G.NoncompactGraphH1) (e : BEdge) :
    edgeRepMap e u = TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e)) := rfl

/-- Continuous edge representative on `ℝ` (clamped outside `[0, G.edgeLen e]`). -/
noncomputable def edgeRep (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) : ℝ :=
  edgeRepMap e u (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x)

lemma edgeRep_def (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep u e x = edgeRepMap e u (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) x) := rfl

/-- `edgeRep u e` is continuous on all of `ℝ`. -/
theorem continuous_edgeRep (u : G.NoncompactGraphH1) (e : BEdge) : Continuous (edgeRep u e) :=
  (edgeRepMap e u).continuous.comp continuous_projIcc

/-- `edgeRep u e` is continuous on `[0, G.edgeLen e]`. -/
lemma continuousOn_edgeRep (u : G.NoncompactGraphH1) (e : BEdge) :
    ContinuousOn (edgeRep u e) (Icc 0 (G.edgeLen e)) := (continuous_edgeRep u e).continuousOn

@[simp, grind =] lemma edgeRep_zero (e : BEdge) (x : ℝ) :
    edgeRep (0 : G.NoncompactGraphH1) e x = 0 := by simp [edgeRep_def]

@[simp, grind =] lemma edgeRep_add (u w : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep (u + w) e x = edgeRep u e x + edgeRep w e x := by simp [edgeRep_def]

@[simp, grind =] lemma edgeRep_sub (u w : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep (u - w) e x = edgeRep u e x - edgeRep w e x := by simp [edgeRep_def]

@[simp, grind =] lemma edgeRep_neg (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep (-u) e x = -edgeRep u e x := by simp [edgeRep_def]

@[simp, grind =] lemma edgeRep_smul (c : ℝ) (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep (c • u) e x = c * edgeRep u e x := by simp [edgeRep_def]

/-- Continuous ray representative on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
noncomputable def rayRep (u : G.NoncompactGraphH1) (r : Ray) (x : ℝ) : ℝ :=
  TauCeti.W1p.halfLineEval (u.1 (.inr r)) x

lemma rayRep_def (u : G.NoncompactGraphH1) (r : Ray) (x : ℝ) :
    rayRep u r x = TauCeti.W1p.halfLineEval (u.1 (.inr r)) x := rfl

/-- `rayRep u r` is continuous on `[0, ∞)`. -/
theorem continuousOn_rayRep (u : G.NoncompactGraphH1) (r : Ray) :
    ContinuousOn (rayRep u r) (Ici 0) := TauCeti.W1p.continuousOn_halfLineEval (u.1 (.inr r))

@[simp, grind =] lemma rayRep_zero (r : Ray) (x : ℝ) :
    rayRep (0 : G.NoncompactGraphH1) r x = 0 := by simp [rayRep_def]

@[simp, grind =] lemma rayRep_add (u w : G.NoncompactGraphH1) (r : Ray) (x : ℝ) :
    rayRep (u + w) r x = rayRep u r x + rayRep w r x := by simp [rayRep_def]

@[simp, grind =] lemma rayRep_sub (u w : G.NoncompactGraphH1) (r : Ray) (x : ℝ) :
    rayRep (u - w) r x = rayRep u r x - rayRep w r x := by simp [rayRep_def]

@[simp, grind =] lemma rayRep_neg (u : G.NoncompactGraphH1) (r : Ray) (x : ℝ) :
    rayRep (-u) r x = -rayRep u r x := by simp [rayRep_def]

@[simp, grind =] lemma rayRep_smul (c : ℝ) (u : G.NoncompactGraphH1) (r : Ray) (x : ℝ) :
    rayRep (c • u) r x = c * rayRep u r x := by simp [rayRep_def]

/-- `toL2 u (.inl e)` agrees almost everywhere on `(0, G.edgeLen e)` with `edgeRep u e`. -/
theorem toL2_edge_ae_eq (u : G.NoncompactGraphH1) (e : BEdge) :
    (toL2 u (.inl e) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] edgeRep u e := by
  rw [toL2_apply_edge]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e))

/-- `toL2 u (.inr r)` agrees almost everywhere on `(0, ∞)` with `rayRep u r`. -/
theorem toL2_ray_ae_eq (u : G.NoncompactGraphH1) (r : Ray) :
    (toL2 u (.inr r) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] rayRep u r := by
  rw [toL2_apply_ray]; exact TauCeti.W1p.value_ae_eq_halfLineEval (u.1 (.inr r))

/-- Continuous linear vertex-evaluation functional on `G.NoncompactGraphH1` (`0` if isolated). -/
noncomputable def vertexValL (v : V) : G.NoncompactGraphH1 →L[ℝ] ℝ :=
  @dite _ (Nonempty (G.IncidHalfEdge v)) (Classical.dec _)
    (fun h ↦ (G.noncompactHalfEdgeTraceL (Classical.choice h)).comp
      G.noncompactH1Submodule.subtypeL) (fun _ ↦ 0)

/-- Continuous vertex evaluation $u(v)$ for `u : G.NoncompactGraphH1` (`0` on isolated vertices). -/
noncomputable def vertexVal (u : G.NoncompactGraphH1) (v : V) : ℝ := vertexValL v u

lemma vertexVal_def (u : G.NoncompactGraphH1) (v : V) : vertexVal u v = vertexValL v u := rfl

@[simp, grind =] lemma vertexValL_apply (v : V) (u : G.NoncompactGraphH1) :
    vertexValL v u = vertexVal u v := rfl

/-- Along any `h : G.IncidHalfEdge v`, `vertexVal u v = G.noncompactHalfEdgeTraceL h u.1`. -/
theorem vertexVal_eq_noncompactHalfEdgeTraceL (u : G.NoncompactGraphH1) {v : V}
    (h : G.IncidHalfEdge v) : vertexVal u v = G.noncompactHalfEdgeTraceL h u.1 := by
  have hne : Nonempty (G.IncidHalfEdge v) := ⟨h⟩
  rw [vertexVal_def, vertexValL, dite_eq_left_of_eq_true (eq_true hne)]
  exact (mem_noncompactH1Submodule_iff.mp u.2) v (Classical.choice hne) h

/-- On an isolated vertex with no incident half-edges or rays, `vertexVal u v = 0`. -/
lemma vertexVal_eq_zero_of_isEmpty (u : G.NoncompactGraphH1) {v : V}
    (hv : ¬ Nonempty (G.IncidHalfEdge v)) : vertexVal u v = 0 := by
  have hclm : vertexValL (G := G) v = 0 := dite_eq_right_of_eq_false (eq_false hv)
  rw [vertexVal_def, hclm]; rfl

@[simp, grind =] lemma vertexVal_zero (v : V) : vertexVal (0 : G.NoncompactGraphH1) v = 0 :=
  (vertexValL (G := G) v).map_zero

@[simp, grind =] lemma vertexVal_add (u w : G.NoncompactGraphH1) (v : V) :
    vertexVal (u + w) v = vertexVal u v + vertexVal w v := (vertexValL (G := G) v).map_add u w

@[simp, grind =] lemma vertexVal_sub (u w : G.NoncompactGraphH1) (v : V) :
    vertexVal (u - w) v = vertexVal u v - vertexVal w v := (vertexValL (G := G) v).map_sub u w

@[simp, grind =] lemma vertexVal_neg (u : G.NoncompactGraphH1) (v : V) :
    vertexVal (-u) v = -vertexVal u v := (vertexValL (G := G) v).map_neg u

@[simp, grind =] lemma vertexVal_smul (c : ℝ) (u : G.NoncompactGraphH1) (v : V) :
    vertexVal (c • u) v = c * vertexVal u v := (vertexValL (G := G) v).map_smul c u

/-- At the source endpoint of bounded edge `e`, `edgeRep u e 0 = vertexVal u (G.src e)`. -/
@[simp, grind =] theorem edgeRep_at_zero (u : G.NoncompactGraphH1) (e : BEdge) :
    edgeRep u e 0 = vertexVal u (G.src e) := by
  rw [vertexVal_eq_noncompactHalfEdgeTraceL u (.outEdge e rfl), noncompactHalfEdgeTraceL_outEdge]
  simp [edgeRep_def, projIcc_left]

/-- At the target endpoint of edge `e`, `edgeRep u e (G.edgeLen e) = vertexVal u (G.tgt e)`. -/
@[simp, grind =] theorem edgeRep_at_edgeLen (u : G.NoncompactGraphH1) (e : BEdge) :
    edgeRep u e (G.edgeLen e) = vertexVal u (G.tgt e) := by
  rw [vertexVal_eq_noncompactHalfEdgeTraceL u (.inEdge e rfl), noncompactHalfEdgeTraceL_inEdge]
  simp [edgeRep_def, projIcc_right]

/-- At the origin of unbounded ray `r`, `rayRep u r 0 = vertexVal u (G.rayOrigin r)`. -/
@[simp, grind =] theorem rayRep_at_zero (u : G.NoncompactGraphH1) (r : Ray) :
    rayRep u r 0 = vertexVal u (G.rayOrigin r) := by
  rw [vertexVal_eq_noncompactHalfEdgeTraceL u (.ray r rfl), noncompactHalfEdgeTraceL_ray,
    rayRep_def]

/-- Global point-carrier representative $u : G.\mathrm{Point} \to \mathbb{R}$. -/
noncomputable def toPointFun (u : G.NoncompactGraphH1) : G.Point → ℝ :=
  G.mkFun (vertexVal u) (edgeRep u) (rayRep u)

lemma toPointFun_def (u : G.NoncompactGraphH1) :
    toPointFun u = G.mkFun (vertexVal u) (edgeRep u) (rayRep u) := rfl

@[simp, grind =] lemma toPointFun_vertex (u : G.NoncompactGraphH1) (v : V) :
    toPointFun u (.vertex v) = vertexVal u v := rfl

@[simp, grind =] lemma toPointFun_edgeMap (u : G.NoncompactGraphH1) (e : BEdge) {t : ℝ}
    (ht : t ∈ Icc 0 (G.edgeLen e)) : toPointFun u (G.edgeMap e t) = edgeRep u e t :=
  G.mkFun_edgeMap (vertexVal u) (edgeRep u) (rayRep u) e
    (edgeRep_at_zero u e) (edgeRep_at_edgeLen u e) ht

@[simp, grind =] lemma toPointFun_rayMap (u : G.NoncompactGraphH1) (r : Ray) {t : ℝ} (ht : 0 ≤ t) :
    toPointFun u (G.rayMap r t) = rayRep u r t :=
  G.mkFun_rayMap (vertexVal u) (edgeRep u) (rayRep u) r (rayRep_at_zero u r) ht
end Representatives

section CoreBridges
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

private lemma intervalRepresentativeL_core_eq (e : BEdge)
    (w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2)
    (t : Icc 0 (G.boundedCore.edgeLen e)) :
    TauCeti.W1p.intervalRepresentativeL (G.boundedCore.edgeLen_pos e) w t =
      TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) w ⟨t.1, t.2⟩ :=
  congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f t) <|
    (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) w _).mpr <|
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) w

/-- Continuous linear restriction map `G.NoncompactGraphH1 →L[ℝ] G.boundedCore.FormDomain ∅`. -/
noncomputable def toCoreFormDomain : G.NoncompactGraphH1 →L[ℝ] G.boundedCore.FormDomain ∅ :=
  (((PiLp.continuousLinearEquiv 2 ℝ G.boundedCore.EdgeH1).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e : BEdge ↦
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e))).comp
    G.noncompactH1Submodule.subtypeL).codRestrict (G.boundedCore.formDomainSubmodule ∅) fun u ↦ by
      rw [mem_formDomainSubmodule_iff]
      refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
      have htr : ∀ (h : G.boundedCore.IncidHalfEdge v), G.boundedCore.halfEdgeTraceL h
          ((PiLp.continuousLinearEquiv 2 ℝ G.boundedCore.EdgeH1).symm (ContinuousLinearMap.pi
            (fun e : BEdge ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.NoncompactEdgeH1) (.inl e))
            u.1)) = vertexVal u v := by
        rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨r, _⟩)
        · have he' : G.src e = v := he
          rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def,
            vertexVal_eq_noncompactHalfEdgeTraceL u (.outEdge e he'),
            noncompactHalfEdgeTraceL_outEdge]
          exact congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f _) <|
            (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
              TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e))
        · have he' : G.tgt e = v := he
          rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def,
            vertexVal_eq_noncompactHalfEdgeTraceL u (.inEdge e he'),
            noncompactHalfEdgeTraceL_inEdge]
          exact congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f _) <|
            (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
              TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e))
        · exact r.elim
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Submodule.subtypeL_apply]; exact (htr h₁).trans (htr h₂).symm

@[simp, grind =] lemma toCoreFormDomain_apply_edge (u : G.NoncompactGraphH1) (e : BEdge) :
    (toCoreFormDomain u).1 e = u.1 (.inl e) := rfl

@[grind =] lemma toL2_toCoreFormDomain (u : G.NoncompactGraphH1) (e : BEdge) :
    FormDomain.toL2 (toCoreFormDomain u) e = toL2 u (.inl e) := by
  rw [FormDomain.toL2_apply, toCoreFormDomain_apply_edge, toL2_apply_edge]; rfl

@[grind =] lemma toDerivL2_toCoreFormDomain (u : G.NoncompactGraphH1) (e : BEdge) :
    FormDomain.toDerivL2 (toCoreFormDomain u) e = toDerivL2 u (.inl e) := by
  rw [FormDomain.toDerivL2_apply, toCoreFormDomain_apply_edge, toDerivL2_apply_edge]; rfl

@[simp, grind =] lemma edgeRep_toCoreFormDomain (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    FormDomain.edgeRep (toCoreFormDomain u) e x = edgeRep u e x := by
  rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def,
    edgeRep_def, edgeRepMap_apply, toCoreFormDomain_apply_edge]
  exact intervalRepresentativeL_core_eq e (u.1 (.inl e))
    (projIcc 0 (G.boundedCore.edgeLen e) (G.boundedCore.edgeLen_nonneg e) x)

/-- On any vertex with at least one incident bounded edge, `FormDomain.vertexVal` of
`toCoreFormDomain u` agrees with `vertexVal u`. -/
theorem vertexVal_toCoreFormDomain_of_nonempty (u : G.NoncompactGraphH1) {v : V}
    (hv : Nonempty (G.boundedCore.IncidHalfEdge v)) :
    FormDomain.vertexVal (toCoreFormDomain u) v = vertexVal u v := by
  obtain ⟨h⟩ := hv; rw [FormDomain.vertexVal_eq_halfEdgeTraceL _ h]; cases h with
  | outEdge e he =>
      have he' : G.src e = v := he
      rw [halfEdgeTraceL_outEdge, vertexVal_eq_noncompactHalfEdgeTraceL u (.outEdge e he'),
        noncompactHalfEdgeTraceL_outEdge, edgeH1RepMap_def, toCoreFormDomain_apply_edge]
      exact intervalRepresentativeL_core_eq e (u.1 (.inl e))
        ⟨0, left_mem_Icc.mpr (G.boundedCore.edgeLen_nonneg e)⟩
  | inEdge e he =>
      have he' : G.tgt e = v := he
      rw [halfEdgeTraceL_inEdge, vertexVal_eq_noncompactHalfEdgeTraceL u (.inEdge e he'),
        noncompactHalfEdgeTraceL_inEdge, edgeH1RepMap_def, toCoreFormDomain_apply_edge]
      exact intervalRepresentativeL_core_eq e (u.1 (.inl e))
        ⟨G.boundedCore.edgeLen e, right_mem_Icc.mpr (G.boundedCore.edgeLen_nonneg e)⟩
  | ray r _ => exact r.elim

/-- Continuous linear extension map `G.boundedCore.FormDomain D →L[ℝ] G.NoncompactGraphH1`
extending a core function by `0` on every ray when `∀ r, G.rayOrigin r ∈ D`. -/
noncomputable def ofCoreFormDomain {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D) :
    G.boundedCore.FormDomain D →L[ℝ] G.NoncompactGraphH1 :=
  (((PiLp.continuousLinearEquiv 2 ℝ G.NoncompactEdgeH1).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun x : BEdge ⊕ Ray ↦ match x with
      | .inl e => PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.boundedCore.EdgeH1) e
      | .inr _ => 0)).comp
    (G.boundedCore.formDomainSubmodule D).subtypeL).codRestrict G.noncompactH1Submodule fun u ↦ by
      rw [mem_noncompactH1Submodule_iff]; intro v h₁ h₂
      have htr : ∀ (h : G.IncidHalfEdge v), G.noncompactHalfEdgeTraceL h
          ((PiLp.continuousLinearEquiv 2 ℝ G.NoncompactEdgeH1).symm (ContinuousLinearMap.pi
            (fun x : BEdge ⊕ Ray ↦ match x with
              | .inl e => PiLp.proj (p := 2) (𝕜 := ℝ) (β := G.boundedCore.EdgeH1) e
              | .inr _ => 0) u.1)) = FormDomain.vertexVal u v := by
        rintro (⟨e, he⟩ | ⟨e, he⟩ | ⟨r, hr⟩)
        · have he' : G.boundedCore.src e = v := he
          rw [noncompactHalfEdgeTraceL_outEdge,
            FormDomain.vertexVal_eq_halfEdgeTraceL u (.outEdge e he'), halfEdgeTraceL_outEdge,
            edgeH1RepMap_def]
          exact (congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f _) <|
            (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
              TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1 e)).symm
        · have he' : G.boundedCore.tgt e = v := he
          rw [noncompactHalfEdgeTraceL_inEdge,
            FormDomain.vertexVal_eq_halfEdgeTraceL u (.inEdge e he'), halfEdgeTraceL_inEdge,
            edgeH1RepMap_def]
          exact (congrArg (fun f : C(Icc 0 (G.boundedCore.edgeLen e), ℝ) ↦ f _) <|
            (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.boundedCore.edgeLen_pos e) _ _).mpr <|
              TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1 e)).symm
        · rw [noncompactHalfEdgeTraceL_ray, FormDomain.vertexVal_eq_zero_of_mem u (hr ▸ hD r)]
          exact TauCeti.W1p.halfLineEval_zero 0
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Submodule.subtypeL_apply, htr]

@[simp, grind =] lemma ofCoreFormDomain_apply_edge {D : Set V}
    (hD : ∀ r : Ray, G.rayOrigin r ∈ D) (u : G.boundedCore.FormDomain D) (e : BEdge) :
    (ofCoreFormDomain hD u).1 (.inl e) = u.1 e := rfl

@[simp, grind =] lemma ofCoreFormDomain_apply_ray {D : Set V}
    (hD : ∀ r : Ray, G.rayOrigin r ∈ D) (u : G.boundedCore.FormDomain D) (r : Ray) :
    (ofCoreFormDomain hD u).1 (.inr r) = 0 := rfl

@[grind =] lemma toL2_ofCoreFormDomain_edge {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D)
    (u : G.boundedCore.FormDomain D) (e : BEdge) :
    toL2 (ofCoreFormDomain hD u) (.inl e) = FormDomain.toL2 u e := by
  rw [toL2_apply_edge, ofCoreFormDomain_apply_edge, FormDomain.toL2_apply]; rfl

@[grind =] lemma toL2_ofCoreFormDomain_ray {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D)
    (u : G.boundedCore.FormDomain D) (r : Ray) :
    toL2 (ofCoreFormDomain hD u) (.inr r) = 0 := by
  rw [toL2_apply_ray, ofCoreFormDomain_apply_ray, ← TauCeti.W1p.valueL_apply]
  exact (TauCeti.W1p.valueL (mu := (volume : Measure ℝ))
    (Omega := G.noncompactDomainOpen (.inr r)) (p := 2)).map_zero

@[grind =] lemma toDerivL2_ofCoreFormDomain_edge {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D)
    (u : G.boundedCore.FormDomain D) (e : BEdge) :
    toDerivL2 (ofCoreFormDomain hD u) (.inl e) = FormDomain.toDerivL2 u e := by
  rw [toDerivL2_apply_edge, ofCoreFormDomain_apply_edge, FormDomain.toDerivL2_apply]; rfl

@[grind =] lemma toDerivL2_ofCoreFormDomain_ray {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D)
    (u : G.boundedCore.FormDomain D) (r : Ray) :
    toDerivL2 (ofCoreFormDomain hD u) (.inr r) = 0 := by
  rw [toDerivL2_apply_ray, ofCoreFormDomain_apply_ray, ← TauCeti.W1p.gradientL_apply]
  exact (TauCeti.W1p.gradientL (mu := (volume : Measure ℝ))
    (Omega := G.noncompactDomainOpen (.inr r)) (p := 2)).map_zero

@[simp, grind =] lemma edgeRep_ofCoreFormDomain {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D)
    (u : G.boundedCore.FormDomain D) (e : BEdge) (x : ℝ) :
    edgeRep (ofCoreFormDomain hD u) e x = FormDomain.edgeRep u e x := by
  rw [edgeRep_def, edgeRepMap_apply, ofCoreFormDomain_apply_edge, FormDomain.edgeRep_def,
    FormDomain.edgeRepMap_apply, edgeH1RepMap_def]
  exact (intervalRepresentativeL_core_eq e (u.1 e)
    (projIcc 0 (G.boundedCore.edgeLen e) (G.boundedCore.edgeLen_nonneg e) x)).symm

@[simp, grind =] lemma rayRep_ofCoreFormDomain {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D)
    (u : G.boundedCore.FormDomain D) (r : Ray) (x : ℝ) :
    rayRep (ofCoreFormDomain hD u) r x = 0 := by
  rw [rayRep_def, ofCoreFormDomain_apply_ray, TauCeti.W1p.halfLineEval_zero]

@[simp, grind =] theorem vertexVal_ofCoreFormDomain {D : Set V}
    (hD : ∀ r : Ray, G.rayOrigin r ∈ D) (u : G.boundedCore.FormDomain D) (v : V) :
    vertexVal (ofCoreFormDomain hD u) v = FormDomain.vertexVal u v := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne; rw [vertexVal_eq_noncompactHalfEdgeTraceL _ h]; cases h with
    | outEdge e he =>
        have he' : G.boundedCore.src e = v := he
        rw [noncompactHalfEdgeTraceL_outEdge, ofCoreFormDomain_apply_edge,
          FormDomain.vertexVal_eq_halfEdgeTraceL u (.outEdge e he'), halfEdgeTraceL_outEdge,
          edgeH1RepMap_def]
        exact (intervalRepresentativeL_core_eq e (u.1 e)
          ⟨0, left_mem_Icc.mpr (G.boundedCore.edgeLen_nonneg e)⟩).symm
    | inEdge e he =>
        have he' : G.boundedCore.tgt e = v := he
        rw [noncompactHalfEdgeTraceL_inEdge, ofCoreFormDomain_apply_edge,
          FormDomain.vertexVal_eq_halfEdgeTraceL u (.inEdge e he'), halfEdgeTraceL_inEdge,
          edgeH1RepMap_def]
        exact (intervalRepresentativeL_core_eq e (u.1 e)
          ⟨G.boundedCore.edgeLen e, right_mem_Icc.mpr (G.boundedCore.edgeLen_nonneg e)⟩).symm
    | ray r hr =>
        rw [noncompactHalfEdgeTraceL_ray, ofCoreFormDomain_apply_ray,
          TauCeti.W1p.halfLineEval_zero, FormDomain.vertexVal_eq_zero_of_mem u (hr ▸ hD r)]
  · have hcore : ¬ Nonempty (G.boundedCore.IncidHalfEdge v) := fun ⟨h⟩ ↦ by
      cases h with
      | outEdge e he => exact hne ⟨.outEdge e he⟩
      | inEdge e he => exact hne ⟨.inEdge e he⟩
      | ray r _ => exact r.elim
    have hclm : FormDomain.vertexValL (G := G.boundedCore) (D := D) v = 0 :=
      dite_eq_right_of_eq_false (eq_false hcore)
    rw [vertexVal_eq_zero_of_isEmpty _ hne, FormDomain.vertexVal_def, hclm]; rfl

@[simp, grind =] theorem toPointFun_ofCoreFormDomain_boundedCoreIncl {D : Set V}
    (hD : ∀ r : Ray, G.rayOrigin r ∈ D) (u : G.boundedCore.FormDomain D)
    (x : G.boundedCore.Point) :
    toPointFun (ofCoreFormDomain hD u) (G.boundedCoreIncl x) = FormDomain.toPointFun u x := by
  cases x with
  | vertex v => simp
  | edge e t =>
      have ht' : (t : ℝ) ∈ Icc 0 (G.boundedCore.edgeLen e) := Ioo_subset_Icc_self t.2
      have ht : (t : ℝ) ∈ Icc 0 (G.edgeLen e) := ht'
      rw [← G.boundedCore.edgeMap_coe_Ioo e t, boundedCoreIncl_edgeMap,
        toPointFun_edgeMap _ _ ht, edgeRep_ofCoreFormDomain, FormDomain.toPointFun_edgeMap _ _ ht']
  | ray r _ => exact r.elim

/-- `ofCoreFormDomain` is injective. -/
theorem ofCoreFormDomain_injective {D : Set V} (hD : ∀ r : Ray, G.rayOrigin r ∈ D) :
    Function.Injective (ofCoreFormDomain (G := G) hD) := fun _ _ h ↦ by
  apply Subtype.ext; apply PiLp.ext; intro e
  exact congrArg (fun z : G.NoncompactGraphH1 ↦ z.1 (.inl e)) h

/-- `ofCoreFormDomain` is isometric when `BEdge` and `Ray` are finite. -/
@[simp↓] theorem norm_ofCoreFormDomain [Fintype BEdge] [Fintype Ray] {D : Set V}
    (hD : ∀ r : Ray, G.rayOrigin r ∈ D) (u : G.boundedCore.FormDomain D) :
    ‖ofCoreFormDomain hD u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(ofCoreFormDomain hD u).1‖ ^ 2 = ‖u.1‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp only [ofCoreFormDomain_apply_edge, ofCoreFormDomain_apply_ray, norm_zero,
    zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl
end CoreBridges

/-! ### 4. Stampacchia Modulus `NoncompactGraphH1.abs` -/

section StampacchiaAbs
variable {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}

private lemma intervalRepresentativeL_abs {a b : ℝ} (hab : a < b)
    (w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : Icc a b) :
    TauCeti.W1p.intervalRepresentativeL hab (TauCeti.W1p.abs ENNReal.ofNat_ne_top w) t =
      |TauCeti.W1p.intervalRepresentativeL hab w t| := by
  let g : C(Icc a b, ℝ) := ⟨fun s ↦ |TauCeti.W1p.intervalRepresentativeL hab w s|,
    (TauCeti.W1p.intervalRepresentativeL hab w).continuous.abs⟩
  exact congrArg (fun f : C(Icc a b, ℝ) ↦ f t) <|
    (TauCeti.W1p.intervalRepresentativeL_eq_iff hab _ g).mpr <| by
      filter_upwards [TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top w,
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab w] with s hs hval
      rw [hs, hval]; rfl

/-- Componentwise Stampacchia modulus `|u|` on `G.NoncompactGraphH1`. -/
noncomputable def abs (u : G.NoncompactGraphH1) : G.NoncompactGraphH1 :=
  ⟨WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 x), by
    rw [mem_noncompactH1Submodule_iff]; intro v h₁ h₂
    have hrep : ∀ (e : BEdge) (t : Icc 0 (G.edgeLen e)),
        TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)
          (TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 (.inl e))) t =
          |TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e)) t| := fun e t ↦
      congrArg (fun f : C(Icc 0 (G.edgeLen e), ℝ) ↦ f t) <|
        (TauCeti.W1p.intervalRepresentativeL_eq_iff (G.edgeLen_pos e) _ ⟨fun s ↦
          |TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e)) s|,
          (TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e)
            (u.1 (.inl e))).continuous.abs⟩).mpr <| by
              filter_upwards [TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top (u.1 (.inl e)),
                TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) (u.1 (.inl e))]
                with s hs hval
              rw [hs, hval]; rfl
    have htr : ∀ (h : G.IncidHalfEdge v), G.noncompactHalfEdgeTraceL h
        (WithLp.toLp 2 fun x : BEdge ⊕ Ray ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 x)) =
        |G.noncompactHalfEdgeTraceL h u.1| := by
      rintro (⟨e, _⟩ | ⟨e, _⟩ | ⟨r, _⟩)
      · rw [noncompactHalfEdgeTraceL_outEdge, noncompactHalfEdgeTraceL_outEdge]; exact hrep e _
      · rw [noncompactHalfEdgeTraceL_inEdge, noncompactHalfEdgeTraceL_inEdge]; exact hrep e _
      · rw [noncompactHalfEdgeTraceL_ray, noncompactHalfEdgeTraceL_ray]
        exact TauCeti.W1p.halfLineEval_abs (u.1 (.inr r)) 0
    rw [htr h₁, htr h₂, (mem_noncompactH1Submodule_iff.mp u.2) v h₁ h₂]⟩

lemma abs_def (u : G.NoncompactGraphH1) : (abs u).1 =
    WithLp.toLp 2 (fun x : BEdge ⊕ Ray ↦ TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 x)) := rfl

@[simp, grind =] lemma abs_apply_edge (u : G.NoncompactGraphH1) (e : BEdge) :
    (abs u).1 (.inl e) = TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 (.inl e)) := rfl

@[simp, grind =] lemma abs_apply_ray (u : G.NoncompactGraphH1) (r : Ray) :
    (abs u).1 (.inr r) = TauCeti.W1p.abs ENNReal.ofNat_ne_top (u.1 (.inr r)) := rfl

@[simp, grind =] lemma abs_zero : abs (0 : G.NoncompactGraphH1) = 0 := by
  apply Subtype.ext; apply PiLp.ext; intro x
  exact TauCeti.W1p.abs_zero (Omega := G.noncompactDomainOpen x) ENNReal.ofNat_ne_top

@[simp, grind =] lemma abs_neg (u : G.NoncompactGraphH1) : abs (-u) = abs u := by
  apply Subtype.ext; apply PiLp.ext; intro x
  exact TauCeti.W1p.abs_neg ENNReal.ofNat_ne_top (u.1 x)

/-- On every bounded edge `e`, `edgeRep (abs u) e x = |edgeRep u e x|`. -/
@[simp, grind =] theorem edgeRep_abs (u : G.NoncompactGraphH1) (e : BEdge) (x : ℝ) :
    edgeRep (abs u) e x = |edgeRep u e x| := by
  rw [edgeRep_def, edgeRepMap_apply, abs_apply_edge]
  exact intervalRepresentativeL_abs (G.edgeLen_pos e) (u.1 (.inl e)) _

/-- On every ray `r`, `rayRep (abs u) r x = |rayRep u r x|`. -/
@[simp, grind =] theorem rayRep_abs (u : G.NoncompactGraphH1) (r : Ray) (x : ℝ) :
    rayRep (abs u) r x = |rayRep u r x| := by
  rw [rayRep_def, abs_apply_ray, TauCeti.W1p.halfLineEval_abs]; rfl

/-- At every vertex `v`, `vertexVal (abs u) v = |vertexVal u v|`. -/
@[simp, grind =] theorem vertexVal_abs (u : G.NoncompactGraphH1) (v : V) :
    vertexVal (abs u) v = |vertexVal u v| := by
  by_cases hne : Nonempty (G.IncidHalfEdge v)
  · obtain ⟨h⟩ := hne
    rw [vertexVal_eq_noncompactHalfEdgeTraceL _ h, vertexVal_eq_noncompactHalfEdgeTraceL u h]
    cases h with
    | outEdge e _ => rw [noncompactHalfEdgeTraceL_outEdge, noncompactHalfEdgeTraceL_outEdge,
        abs_apply_edge]; exact intervalRepresentativeL_abs (G.edgeLen_pos e) (u.1 (.inl e)) _
    | inEdge e _ => rw [noncompactHalfEdgeTraceL_inEdge, noncompactHalfEdgeTraceL_inEdge,
        abs_apply_edge]; exact intervalRepresentativeL_abs (G.edgeLen_pos e) (u.1 (.inl e)) _
    | ray r _ => rw [noncompactHalfEdgeTraceL_ray, noncompactHalfEdgeTraceL_ray, abs_apply_ray]
                 exact TauCeti.W1p.halfLineEval_abs (u.1 (.inr r)) 0
  · rw [vertexVal_eq_zero_of_isEmpty _ hne, vertexVal_eq_zero_of_isEmpty _ hne, _root_.abs_zero]

/-- Everywhere on `G.Point`, `toPointFun (abs u) x = |toPointFun u x|`. -/
@[simp, grind =] theorem toPointFun_abs (u : G.NoncompactGraphH1) (x : G.Point) :
    toPointFun (abs u) x = |toPointFun u x| := by
  cases x with
  | vertex v => simp
  | edge e t =>
      have ht : (t : ℝ) ∈ Icc 0 (G.edgeLen e) := Ioo_subset_Icc_self t.2
      rw [← G.edgeMap_coe_Ioo e t, toPointFun_edgeMap _ _ ht, toPointFun_edgeMap _ _ ht,
        edgeRep_abs]
  | ray r t =>
      have ht : 0 ≤ (t : ℝ) := t.2.le
      rw [← G.rayMap_coe_Ioi r t, toPointFun_rayMap _ _ ht, toPointFun_rayMap _ _ ht, rayRep_abs]

/-- `NoncompactGraphH1.abs` is norm-continuous on `G.NoncompactGraphH1`. -/
theorem continuous_abs : Continuous (abs (G := G)) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ ?_)) _
  exact (TauCeti.W1p.continuous_abs (Omega := G.noncompactDomainOpen x) (p := (2 : ENNReal))
    ENNReal.ofNat_ne_top).comp ((PiLp.continuous_apply 2 _ x).comp continuous_subtype_val)
end StampacchiaAbs

section StampacchiaAbsFintype
variable {V BEdge Ray : Type*} [Fintype BEdge] [Fintype Ray] {G : MetricGraph V BEdge Ray}

private lemma norm_piLp_l2_eq_of_ae {ι : Type*} [Fintype ι] {Ω : ι → Opens ℝ}
    (f g : PiLp 2 fun x ↦ Lp ℝ 2 (volume.restrict (Ω x : Set ℝ)))
    (h : ∀ x, ∀ᵐ t ∂volume.restrict (Ω x : Set ℝ), ‖f x t‖ = ‖g x t‖) : ‖f‖ = ‖g‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((h x).mono fun _ hx ↦ congrArg (· ^ 2) hx)

/-- Taking the Stampacchia modulus preserves `‖toL2 (abs u)‖ = ‖toL2 u‖`. -/
@[simp] theorem norm_toL2_abs (u : G.NoncompactGraphH1) : ‖toL2 (abs u)‖ = ‖toL2 u‖ := by
  refine norm_piLp_l2_eq_of_ae (Ω := G.noncompactDomainOpen) (toL2 (abs u)) (toL2 u) fun x ↦ ?_
  cases x with
  | inl e =>
      rw [toL2_apply_edge, toL2_apply_edge, abs_apply_edge]
      exact (TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top (u.1 (.inl e))).mono fun _ ht ↦ by
        dsimp; rw [ht]; exact abs_abs _
  | inr r =>
      rw [toL2_apply_ray, toL2_apply_ray, abs_apply_ray]
      exact (TauCeti.W1p.value_abs_ae ENNReal.ofNat_ne_top (u.1 (.inr r))).mono fun _ ht ↦ by
        dsimp; rw [ht]; exact abs_abs _

/-- Taking the Stampacchia modulus preserves `‖toDerivL2 (abs u)‖ = ‖toDerivL2 u‖`. -/
@[simp] theorem norm_toDerivL2_abs (u : G.NoncompactGraphH1) :
    ‖toDerivL2 (abs u)‖ = ‖toDerivL2 u‖ := by
  refine norm_piLp_l2_eq_of_ae (Ω := G.noncompactDomainOpen)
    (toDerivL2 (abs u)) (toDerivL2 u) fun x ↦ ?_
  cases x with
  | inl e => rw [toDerivL2_apply_edge, toDerivL2_apply_edge, abs_apply_edge]
             exact TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top (u.1 (.inl e))
  | inr r => rw [toDerivL2_apply_ray, toDerivL2_apply_ray, abs_apply_ray]
             exact TauCeti.W1p.norm_gradient_abs_ae ENNReal.ofNat_ne_top (u.1 (.inr r))

/-- Taking the Stampacchia modulus is norm-preserving on `G.NoncompactGraphH1`. -/
@[simp↓] theorem norm_abs (u : G.NoncompactGraphH1) : ‖abs u‖ = ‖u‖ := by
  have h1 := norm_sq_eq_add (abs u); have h2 := norm_sq_eq_add u
  rw [norm_toL2_abs, norm_toDerivL2_abs, ← h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
end StampacchiaAbsFintype

end NoncompactGraphH1

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Explicit non-vacuity and sign-changing Stampacchia modulus witnesses on `starRayGraph Bool`. -/
theorem exists_starRayGraph_noncompactSobolev_witnesses :
    let G := starRayGraph Bool
    Nontrivial G.NoncompactGraphH1 ∧ Nontrivial G.NoncompactGraphL2 ∧
      (∃ u : G.NoncompactGraphH1, NoncompactGraphH1.toL2 u ≠ 0 ∧
        NoncompactGraphH1.abs u ≠ u ∧ NoncompactGraphH1.abs u ≠ -u ∧
        ‖NoncompactGraphH1.abs u‖ = ‖u‖ ∧
        ∀ x : G.Point, NoncompactGraphH1.toPointFun (NoncompactGraphH1.abs u) x =
          |NoncompactGraphH1.toPointFun u x|) ∧
      (∃ w : G.NoncompactRawH1, w ∉ G.noncompactH1Submodule) := by
  let G := starRayGraph Bool
  let w : TauCeti.W1p (volume : Measure ℝ) TauCeti.W1p.halfLineOpens 2 :=
    TauCeti.W1p.halfLineExp - TauCeti.W1p.halfLineCube TauCeti.W1p.halfLineExp
  have hw0 : TauCeti.W1p.halfLineEval w 0 = 0 := by simp [w]
  have hw1 : 0 < TauCeti.W1p.halfLineEval w 1 := by
    have hlt : Real.exp (-3 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    have hcube : (Real.exp (-1 : ℝ)) ^ 3 = Real.exp (-3 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    simp only [w, TauCeti.W1p.halfLineEval_sub, TauCeti.W1p.halfLineEval_halfLineCube,
      TauCeti.W1p.halfLineEval_halfLineExp zero_le_one]; linarith
  let uRaw : G.NoncompactRawH1 := WithLp.toLp 2 fun x : Empty ⊕ Bool ↦ match x with
    | .inl e => e.elim | .inr false => w | .inr true => -w
  have huMem : uRaw ∈ G.noncompactH1Submodule := by
    rw [mem_noncompactH1Submodule_iff]
    rintro ⟨⟩ (⟨e, _⟩ | ⟨e, _⟩ | ⟨r₁, _⟩) (⟨e, _⟩ | ⟨e, _⟩ | ⟨r₂, _⟩)
    all_goals first | exact e.elim | cases r₁ <;> cases r₂ <;> simp [uRaw, hw0]
  let u : G.NoncompactGraphH1 := ⟨uRaw, huMem⟩
  have huL2 : NoncompactGraphH1.toL2 u ≠ 0 := fun h0 ↦ by
    have hzero := NoncompactGraphH1.injective_toL2
      (h0.trans (NoncompactGraphH1.toL2 (G := G)).map_zero.symm)
    have hval : NoncompactGraphH1.rayRep u false 1 = 0 := by
      rw [hzero, NoncompactGraphH1.rayRep_zero]
    have hpos : 0 < NoncompactGraphH1.rayRep u false 1 := by
      simpa [NoncompactGraphH1.rayRep_def, u, uRaw] using hw1
    linarith
  have hAbsNe : NoncompactGraphH1.abs u ≠ u := fun hEq ↦ by
    have h1 := congrArg (fun z ↦ NoncompactGraphH1.rayRep z true 1) hEq
    rw [NoncompactGraphH1.rayRep_abs] at h1
    have hneg : NoncompactGraphH1.rayRep u true 1 < 0 := by
      simpa [NoncompactGraphH1.rayRep_def, u, uRaw] using neg_lt_zero.mpr hw1
    linarith [abs_nonneg (NoncompactGraphH1.rayRep u true 1)]
  have hAbsNeNeg : NoncompactGraphH1.abs u ≠ -u := fun hEq ↦ by
    have h1 := congrArg (fun z ↦ NoncompactGraphH1.rayRep z false 1) hEq
    rw [NoncompactGraphH1.rayRep_abs, NoncompactGraphH1.rayRep_neg] at h1
    have hpos : 0 < NoncompactGraphH1.rayRep u false 1 := by
      simpa [NoncompactGraphH1.rayRep_def, u, uRaw] using hw1
    linarith [abs_nonneg (NoncompactGraphH1.rayRep u false 1)]
  let wBad : G.NoncompactRawH1 := WithLp.toLp 2 fun x : Empty ⊕ Bool ↦ match x with
    | .inl e => e.elim
    | .inr false => TauCeti.W1p.halfLineExp
    | .inr true => -TauCeti.W1p.halfLineExp
  have hwBad : wBad ∉ G.noncompactH1Submodule := fun hmem ↦ by
    have h := (mem_noncompactH1Submodule_iff.mp hmem) () (.ray false rfl) (.ray true rfl)
    simp [wBad] at h; norm_num at h
  exact ⟨⟨⟨u, 0, fun h0 ↦ huL2 (by rw [h0, (NoncompactGraphH1.toL2 (G := G)).map_zero])⟩⟩,
    ⟨⟨NoncompactGraphH1.toL2 u, 0, huL2⟩⟩,
    ⟨u, huL2, hAbsNe, hAbsNeNeg, NoncompactGraphH1.norm_abs u, NoncompactGraphH1.toPointFun_abs u⟩,
    ⟨wBad, hwBad⟩⟩

/-- Concrete non-vacuity witness for the `boundedCore` bridges on a one-edge-one-ray graph
with `D = {false}`. -/
theorem exists_oneEdgeOneRay_noncompactSobolev_witnesses :
    let G : MetricGraph Bool PUnit.{1} PUnit.{1} :=
      ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false)
    let D : Set Bool := {false}
    have hD : ∀ r : PUnit.{1}, G.rayOrigin r ∈ D := fun _ ↦ mem_singleton false
    ∃ u₀ : G.boundedCore.FormDomain D,
      let u := NoncompactGraphH1.ofCoreFormDomain hD u₀
      NoncompactGraphH1.vertexVal u false = 0 ∧ NoncompactGraphH1.vertexVal u true = 1 ∧
        NoncompactGraphH1.rayRep u ⟨⟩ 1 = 0 ∧ NoncompactGraphH1.toL2 u ≠ 0 ∧
        (∀ e : PUnit.{1}, (NoncompactGraphH1.toCoreFormDomain u).1 e = u₀.1 e) := by
  let G : MetricGraph Bool PUnit.{1} PUnit.{1} :=
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false)
  let D : Set Bool := {false}
  let hD : ∀ r : PUnit.{1}, G.rayOrigin r ∈ D := fun _ ↦ mem_singleton false
  let h1 : (0 : ℝ) < G.boundedCore.edgeLen ⟨⟩ := G.boundedCore.edgeLen_pos ⟨⟩
  have huniq : ∀ (v : Bool) (h₁ h₂ : G.boundedCore.IncidHalfEdge v), h₁ = h₂ := by
    rintro v (⟨⟨⟩, he₁⟩ | ⟨⟨⟩, he₁⟩ | ⟨r, _⟩) (⟨⟨⟩, he₂⟩ | ⟨⟨⟩, he₂⟩ | ⟨r, _⟩)
    all_goals first | exact r.elim | rfl | exact absurd (he₁.trans he₂.symm) (by decide)
  let rawCore : G.boundedCore.GraphH1 := WithLp.toLp 2 fun _ ↦
    TauCeti.W1p.intervalCoord (a := 0) (b := G.boundedCore.edgeLen ⟨⟩) (p := 2)
  have hmem : rawCore ∈ G.boundedCore.formDomainSubmodule D := by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v h₁ h₂ ↦ by rw [huniq v h₁ h₂], fun v hv h ↦ ?_⟩
    rw [mem_singleton_iff] at hv; subst hv
    cases h with
    | outEdge e _ =>
        cases e; rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        exact TauCeti.W1p.intervalRepresentativeL_intervalCoord h1 ⟨0, left_mem_Icc.mpr h1.le⟩
    | inEdge e he => cases e; exact absurd he (by decide)
    | ray r _ => exact r.elim
  let u₀ : G.boundedCore.FormDomain D := ⟨rawCore, hmem⟩
  let u := NoncompactGraphH1.ofCoreFormDomain hD u₀
  have hvFalse : NoncompactGraphH1.vertexVal u false = 0 := by
    rw [NoncompactGraphH1.vertexVal_ofCoreFormDomain]
    exact FormDomain.vertexVal_eq_zero_of_mem u₀ (mem_singleton false)
  have hvTrue : NoncompactGraphH1.vertexVal u true = 1 := by
    have htrue : G.boundedCore.tgt ⟨⟩ = true := rfl
    rw [NoncompactGraphH1.vertexVal_ofCoreFormDomain,
      FormDomain.vertexVal_eq_halfEdgeTraceL u₀ (.inEdge ⟨⟩ htrue),
      halfEdgeTraceL_inEdge, edgeH1RepMap_def]
    exact TauCeti.W1p.intervalRepresentativeL_intervalCoord h1 ⟨1, right_mem_Icc.mpr h1.le⟩
  have huL2 : NoncompactGraphH1.toL2 u ≠ 0 := fun h0 ↦ by
    have hzero := NoncompactGraphH1.injective_toL2
      (h0.trans (NoncompactGraphH1.toL2 (G := G)).map_zero.symm)
    have hval : NoncompactGraphH1.vertexVal u true = 0 := by
      rw [hzero, NoncompactGraphH1.vertexVal_zero]
    linarith
  exact ⟨u₀, hvFalse, hvTrue, NoncompactGraphH1.rayRep_ofCoreFormDomain hD u₀ ⟨⟩ 1, huL2,
    fun e ↦ (NoncompactGraphH1.toCoreFormDomain_apply_edge _ e).trans
      (NoncompactGraphH1.ofCoreFormDomain_apply_edge _ u₀ e)⟩

end MetricGraph
