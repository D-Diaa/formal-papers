/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalEvolution.RealFracPower
public import PaperLib.Analysis.FractionalEvolution.SemilinearBlowUp
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Graph-Norm Hilbert Space and Classical/Strong Semilinear PDE Solution Predicates

Constructs the closed graph submodule `graphSubmodule B`, the graph-norm Hilbert space `GraphDom B`,
and the restricted contraction semigroup `graphSemigroup B` for a nonnegative self-adjoint unbounded
operator `B : H →ₗ.[ℝ] H`, together with finite-interval classical, strong, and inhomogeneous PDE
solution predicates and their mild Duhamel uniqueness bridges.

## Main declarations

* `FractionalEvolution.graphSubmodule`, `GraphDom`, `graphSemigroup`: graph-norm Hilbert space.
* `FractionalEvolution.IsInhomogeneousClassicalSolutionOn`, `IsClassicalSemilinearSolution`,
  `IsStrongSemilinearSolution`: classical and strong PDE solution predicates and Duhamel bridge.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace LinearPMap NNReal Topology

namespace FractionalEvolution

/-! ### 1. Graph-norm Hilbert space `GraphDom B` and restricted contraction semigroup -/

section GraphDomSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Graph of `B : H →ₗ.[ℝ] H` embedded as a submodule of `WithLp 2 (H × H)`. -/
def graphSubmodule (B : H →ₗ.[ℝ] H) : Submodule ℝ (WithLp 2 (H × H)) :=
  B.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toLinearEquiv.toLinearMap

theorem graphSubmodule_def (B : H →ₗ.[ℝ] H) : graphSubmodule B =
    B.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toLinearEquiv.toLinearMap := by
  rw [graphSubmodule]

@[simp, grind =]
theorem mem_graphSubmodule_iff {B : H →ₗ.[ℝ] H} {p : WithLp 2 (H × H)} :
    p ∈ graphSubmodule B ↔ ∃ hp : p.fst ∈ B.domain, B ⟨p.fst, hp⟩ = p.snd := by
  change (WithLp.ofLp p) ∈ B.graph ↔ _; rw [LinearPMap.mem_graph_iff]
  refine ⟨fun ⟨x, hx1, hx2⟩ ↦ ?_, fun ⟨hp, hB⟩ ↦ ⟨⟨p.fst, hp⟩, rfl, hB⟩⟩
  have hx1' : (x : H) = p.fst := hx1
  exact ⟨hx1' ▸ x.2, (congrArg B (Subtype.ext hx1'.symm)).trans hx2⟩

theorem isClosed_graphSubmodule [CompleteSpace H] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B) :
    IsClosed (graphSubmodule B : Set (WithLp 2 (H × H))) :=
  hB.isClosed.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ H H).continuous

theorem completeSpace_graphSubmodule [CompleteSpace H] (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) : CompleteSpace (graphSubmodule B) :=
  (isClosed_graphSubmodule B hB).completeSpace_coe

/-- Graph-norm Hilbert space on `B.domain`, with `‖u‖² = ‖(u : H)‖² + ‖B u‖²`. -/
structure GraphDom (B : H →ₗ.[ℝ] H) where
  /-- Construct an element of `GraphDom B` from an element of `graphSubmodule B`. -/
  ofGraphSubmodule ::
  /-- Underlying pair `(u, B u)` in `graphSubmodule B`. -/
  toGraphSubmodule : graphSubmodule B

namespace GraphDom

instance instNormedAddCommGroup (B : H →ₗ.[ℝ] H) : NormedAddCommGroup (GraphDom B) where
  add u v := ⟨u.1 + v.1⟩; zero := ⟨0⟩; neg u := ⟨-u.1⟩; sub u v := ⟨u.1 - v.1⟩
  nsmul n u := ⟨n • u.1⟩; zsmul n u := ⟨n • u.1⟩; norm u := ‖u.1‖; dist u v := dist u.1 v.1
  add_assoc _ _ _ := congrArg ofGraphSubmodule (add_assoc _ _ _)
  zero_add _ := congrArg ofGraphSubmodule (zero_add _)
  add_zero _ := congrArg ofGraphSubmodule (add_zero _)
  nsmul_zero _ := congrArg ofGraphSubmodule (zero_nsmul _)
  nsmul_succ _ _ := congrArg ofGraphSubmodule (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofGraphSubmodule (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofGraphSubmodule (zero_zsmul _)
  zsmul_succ' n u := congrArg ofGraphSubmodule (by
    change (n.succ : ℤ) • u.1 = (n : ℤ) • u.1 + u.1
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n u := congrArg ofGraphSubmodule (by
    change Int.negSucc n • u.1 = -((n.succ : ℤ) • u.1)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel _ := congrArg ofGraphSubmodule (neg_add_cancel _)
  add_comm _ _ := congrArg ofGraphSubmodule (add_comm _ _)
  dist_self u := dist_self u.1; dist_comm u v := dist_comm u.1 v.1
  dist_triangle u v w := dist_triangle u.1 v.1 w.1; edist_dist u v := edist_dist u.1 v.1
  eq_of_dist_eq_zero {u v} h := by cases u; cases v; exact congrArg _ (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.1 v.1 = ‖-u.1 + v.1‖; rw [neg_add_eq_sub, dist_comm, dist_eq_norm]

instance instInner (B : H →ₗ.[ℝ] H) : Inner ℝ (GraphDom B) :=
  ⟨fun u v ↦ ⟪u.toGraphSubmodule, v.toGraphSubmodule⟫_ℝ⟩

instance instInnerProductSpace (B : H →ₗ.[ℝ] H) : InnerProductSpace ℝ (GraphDom B) where
  smul c u := ⟨c • u.1⟩
  one_smul _ := congrArg ofGraphSubmodule (one_smul _ _)
  mul_smul _ _ _ := congrArg ofGraphSubmodule (mul_smul _ _ _)
  smul_zero c := congrArg ofGraphSubmodule (smul_zero c)
  smul_add _ _ _ := congrArg ofGraphSubmodule (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofGraphSubmodule (add_smul _ _ _)
  zero_smul _ := congrArg ofGraphSubmodule (zero_smul _ _)
  norm_smul_le c u := norm_smul_le c u.1
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.1
  conj_inner_symm u v := inner_conj_symm u.1 v.1
  add_left u v w := inner_add_left u.1 v.1 w.1
  smul_left u v r := inner_smul_left u.1 v.1 r

instance instCoeOut (B : H →ₗ.[ℝ] H) : CoeOut (GraphDom B) H := ⟨fun u ↦ u.toGraphSubmodule.1.fst⟩

/-- Construct an element of `GraphDom B` from `x ∈ B.domain`. -/
def mk {B : H →ₗ.[ℝ] H} (x : H) (hx : x ∈ B.domain) : GraphDom B :=
  ⟨⟨WithLp.toLp 2 (x, B ⟨x, hx⟩), mem_graphSubmodule_iff.mpr ⟨hx, rfl⟩⟩⟩

theorem mem_domain {B : H →ₗ.[ℝ] H} (u : GraphDom B) : (u : H) ∈ B.domain :=
  (mem_graphSubmodule_iff.mp u.toGraphSubmodule.2).1

@[ext] theorem ext {B : H →ₗ.[ℝ] H} {u v : GraphDom B} (h : (u : H) = (v : H)) : u = v := by
  rcases u with ⟨⟨u_lp, hu⟩⟩; rcases v with ⟨⟨v_lp, hv⟩⟩
  obtain ⟨hu1, hu2⟩ := mem_graphSubmodule_iff.mp hu
  obtain ⟨hv1, hv2⟩ := mem_graphSubmodule_iff.mp hv
  have h2 : u_lp.snd = v_lp.snd :=
    (hu2.symm.trans (congrArg B (Subtype.ext h : (⟨_, hu1⟩ : B.domain) = ⟨_, hv1⟩))).trans hv2
  exact congrArg ofGraphSubmodule (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h h2)))

/-- Bounded linear inclusion `GraphDom B →L[ℝ] H`. -/
def val (B : H →ₗ.[ℝ] H) : GraphDom B →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u : H), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
    rw [one_mul]; change ‖u.1.1.fst‖ ≤ ‖(u.1 : WithLp 2 (H × H))‖
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- Bounded graph operator `u ↦ B u` as a continuous linear map `GraphDom B →L[ℝ] H`. -/
def apply (B : H →ₗ.[ℝ] H) : GraphDom B →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.1.1.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
    rw [one_mul]; change ‖u.1.1.snd‖ ≤ ‖(u.1 : WithLp 2 (H × H))‖
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

@[simp, grind =] theorem val_apply {B : H →ₗ.[ℝ] H} (u : GraphDom B) : val B u = (u : H) := by rfl

@[simp, grind =] theorem apply_eq {B : H →ₗ.[ℝ] H} (u : GraphDom B) :
    apply B u = B ⟨(u : H), u.mem_domain⟩ :=
  (mem_graphSubmodule_iff.mp u.toGraphSubmodule.2).2.symm

@[simp, grind =] theorem mk_coe {B : H →ₗ.[ℝ] H} (x : H) (hx : x ∈ B.domain) :
    ((mk x hx : GraphDom B) : H) = x := by rfl

@[grind =] theorem apply_mk {B : H →ₗ.[ℝ] H} (x : H) (hx : x ∈ B.domain) :
    apply B (mk x hx) = B ⟨x, hx⟩ := by rfl

@[simp] theorem coe_zero {B : H →ₗ.[ℝ] H} : ((0 : GraphDom B) : H) = 0 := rfl

@[simp] theorem coe_add {B : H →ₗ.[ℝ] H} (u v : GraphDom B) :
    ((u + v : GraphDom B) : H) = (u : H) + (v : H) := rfl

@[simp] theorem coe_sub {B : H →ₗ.[ℝ] H} (u v : GraphDom B) :
    ((u - v : GraphDom B) : H) = (u : H) - (v : H) := rfl

@[simp] theorem coe_neg {B : H →ₗ.[ℝ] H} (u : GraphDom B) :
    ((-u : GraphDom B) : H) = -(u : H) := rfl

@[simp] theorem coe_smul {B : H →ₗ.[ℝ] H} (c : ℝ) (u : GraphDom B) :
    ((c • u : GraphDom B) : H) = c • (u : H) := rfl

theorem norm_sq_eq {B : H →ₗ.[ℝ] H} (u : GraphDom B) :
    ‖u‖ ^ 2 = ‖(u : H)‖ ^ 2 + ‖B ⟨(u : H), u.mem_domain⟩‖ ^ 2 := by
  rw [← apply_eq u]; change ‖(u.1 : WithLp 2 (H × H))‖ ^ 2 = _
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]; rfl

theorem inner_eq {B : H →ₗ.[ℝ] H} (u v : GraphDom B) : ⟪u, v⟫_ℝ = ⟪(u : H), (v : H)⟫_ℝ +
    ⟪B ⟨(u : H), u.mem_domain⟩, B ⟨(v : H), v.mem_domain⟩⟫_ℝ := by
  rw [← apply_eq u, ← apply_eq v]
  change ⟪(u.1 : WithLp 2 (H × H)), (v.1 : WithLp 2 (H × H))⟫_ℝ = _
  rw [WithLp.prod_inner_apply]; rfl

/-- Linear isometry equivalence between `GraphDom B` and `graphSubmodule B`. -/
def toGraphSubmoduleEquiv (B : H →ₗ.[ℝ] H) : GraphDom B ≃ₗᵢ[ℝ] graphSubmodule B where
  toFun := toGraphSubmodule; invFun := ofGraphSubmodule; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

theorem completeSpace [CompleteSpace H] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B) :
    CompleteSpace (GraphDom B) := by
  have : CompleteSpace (graphSubmodule B) := completeSpace_graphSubmodule B hB
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦
    Metric.cauchySeq_iff.mp hu ε hε : CauchySeq fun n ↦ (u n).1)
  exact ⟨⟨y⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hy ε hε⟩

theorem continuousOn_of_continuousOn {B : H →ₗ.[ℝ] H} {s : Set ℝ} {u Bu : ℝ → H}
    {g : ℝ → GraphDom B} (hg_coe : ∀ t ∈ s, (g t : H) = u t)
    (hBu_eq : ∀ t ∈ s, apply B (g t) = Bu t) (hu : ContinuousOn u s) (hBu : ContinuousOn Bu s) :
    ContinuousOn g s := fun t ht ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hu t ht).tendsto
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (hBu t ht).tendsto
  refine (by simpa using ((h1.pow 2).add (h2.pow 2)).sqrt : Tendsto (fun r ↦
    Real.sqrt (‖u r - u t‖ ^ 2 + ‖Bu r - Bu t‖ ^ 2)) (𝓝[s] t) (𝓝 0)).congr'
    (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  have hg_sub : ((g r - g t : GraphDom B) : H) = u r - u t := by
    rw [coe_sub, hg_coe r hr, hg_coe t ht]
  have hB_sub : B ⟨(g r - g t : GraphDom B), (g r - g t).mem_domain⟩ = Bu r - Bu t := by
    rw [← apply_eq, map_sub, hBu_eq r hr, hBu_eq t ht]
  dsimp only; rw [← Real.sqrt_sq (norm_nonneg (g r - g t)), norm_sq_eq, hB_sub, hg_sub]

end GraphDom

private def graphSemigroupOp [CompleteSpace H] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ≥0) : GraphDom B →L[ℝ] GraphDom B :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ GraphDom.mk (realSelfAdjointSemigroup B hB hB_nn t (u : H))
        (realSelfAdjointSemigroup_mem_domain B hB hB_nn t u.mem_domain)
      map_add' := fun _ _ ↦ GraphDom.ext (by simp)
      map_smul' := fun _ _ ↦ GraphDom.ext (by simp) } 1 fun u ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), GraphDom.norm_sq_eq,
      GraphDom.norm_sq_eq, ← GraphDom.apply_eq, GraphDom.apply_mk, GraphDom.mk_coe,
      realSelfAdjointSemigroup_comm_apply B hB hB_nn t u.mem_domain]
    have hS : ∀ z : H, ‖realSelfAdjointSemigroup B hB hB_nn t z‖ ≤ ‖z‖ := fun z ↦
      ((realSelfAdjointSemigroup B hB hB_nn t).le_opNorm z).trans
        (mul_le_of_le_one_left (norm_nonneg z)
          ((realSelfAdjointSemigroup B hB hB_nn).contracting t))
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hS _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hS _) 2)

private lemma graphSemigroupOp_coe [CompleteSpace H] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ≥0) (u : GraphDom B) :
    (graphSemigroupOp B hB hB_nn t u : H) = realSelfAdjointSemigroup B hB hB_nn t (u : H) := rfl

/-- Contraction semigroup on `GraphDom B` restricting `realSelfAdjointSemigroup B hB hB_nn`. -/
def graphSemigroup [CompleteSpace H] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) : ContractionSemigroup (GraphDom B) where
  toFun := graphSemigroupOp B hB hB_nn
  map_zero' := ContinuousLinearMap.ext fun u ↦ GraphDom.ext (by
    rw [graphSemigroupOp_coe]
    exact (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.map_zero_apply _)
  map_add' s t := ContinuousLinearMap.ext fun u ↦ GraphDom.ext (by
    change (graphSemigroupOp B hB hB_nn (s + t) u : H) =
      (graphSemigroupOp B hB hB_nn s (graphSemigroupOp B hB hB_nn t u) : H)
    simp only [graphSemigroupOp_coe]
    exact (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.map_add_apply s t _)
  continuousAt_zero' u := by
    let S := realSelfAdjointSemigroup B hB hB_nn
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
      (S.toStronglyContinuousSemigroup.continuousAt_zero (u : H))
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
      (S.toStronglyContinuousSemigroup.continuousAt_zero (B ⟨(u : H), u.mem_domain⟩))
    refine (by simpa using ((h1.pow 2).add (h2.pow 2)).sqrt : Tendsto (fun t : ℝ≥0 ↦
      Real.sqrt (‖S t (u : H) - (u : H)‖ ^ 2 +
        ‖S t (B ⟨(u : H), u.mem_domain⟩) - B ⟨(u : H), u.mem_domain⟩‖ ^ 2)) (𝓝 0) (𝓝 0)).congr
      fun t ↦ ?_
    have h0 : graphSemigroupOp B hB hB_nn 0 u = u := GraphDom.ext (by
      rw [graphSemigroupOp_coe]
      exact (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.map_zero_apply _)
    have hsub : ((graphSemigroupOp B hB hB_nn t u - u : GraphDom B) : H) =
        S t (u : H) - (u : H) := by rw [GraphDom.coe_sub, graphSemigroupOp_coe]
    have hBsub : B ⟨(graphSemigroupOp B hB hB_nn t u - u : GraphDom B),
          (graphSemigroupOp B hB hB_nn t u - u).mem_domain⟩ =
        S t (B ⟨(u : H), u.mem_domain⟩) - B ⟨(u : H), u.mem_domain⟩ := by
      have hdom : S t (u : H) ∈ B.domain :=
        realSelfAdjointSemigroup_mem_domain B hB hB_nn t u.mem_domain
      rw [show (⟨(graphSemigroupOp B hB hB_nn t u - u : GraphDom B),
            (graphSemigroupOp B hB hB_nn t u - u).mem_domain⟩ : B.domain) =
          ⟨S t (u : H), hdom⟩ - ⟨(u : H), u.mem_domain⟩ from Subtype.ext hsub,
        B.map_sub, realSelfAdjointSemigroup_comm_apply B hB hB_nn t u.mem_domain]
    rw [h0]; refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (norm_nonneg _))
    rw [GraphDom.norm_sq_eq, hBsub, hsub]
  contracting t := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem graphSemigroup_def [CompleteSpace H] (B : H →ₗ.[ℝ] H) (hB : IsSelfAdjoint B)
    (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) (t : ℝ≥0) (u : GraphDom B) :
    (graphSemigroup B hB hB_nn t u : H) = realSelfAdjointSemigroup B hB hB_nn t (u : H) := by rfl

@[simp, grind =] theorem graphSemigroup_coe [CompleteSpace H] (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    (t : ℝ≥0) (u : GraphDom B) :
    (graphSemigroup B hB hB_nn t u : H) = realSelfAdjointSemigroup B hB hB_nn t (u : H) := by rfl

@[simp, grind =] theorem graphSemigroup_realOperator_coe [CompleteSpace H] (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    (t : ℝ) (u : GraphDom B) :
    ((graphSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator t u : H) =
      (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup.realOperator t
        (u : H) := by
  simp only [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, graphSemigroup_coe]

@[grind =] theorem graphSemigroup_apply_coe [CompleteSpace H] (B : H →ₗ.[ℝ] H)
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    (t : ℝ≥0) (u : GraphDom B) :
    GraphDom.apply B (graphSemigroup B hB hB_nn t u) =
      realSelfAdjointSemigroup B hB hB_nn t (GraphDom.apply B u) := by
  rw [GraphDom.apply_eq]
  simpa only [graphSemigroup_coe, GraphDom.apply_eq] using
    realSelfAdjointSemigroup_comm_apply B hB hB_nn t u.mem_domain

end GraphDomSection

/-! ### 2. Classical, strong, and inhomogeneous PDE solution predicates -/

section SolutionPredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Classical solution on `[0, T]` (`0 < T`) of `u'(t) = -B u(t) + f(t)`, `u(0) = u₀`. -/
def IsInhomogeneousClassicalSolutionOn (B : H →ₗ.[ℝ] H) (f : ℝ → H) (u₀ : H) (T : ℝ)
    (u : ℝ → H) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ ∃ Bu : ℝ → H, ContinuousOn Bu (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ B.domain,
      Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + f t) (Icc 0 T) t

/-- Classical solution on `[0, T]` (`0 < T`) of `u'(t) = -B u(t) + F(u(t))`, `u(0) = u₀`. -/
def IsClassicalSemilinearSolution (B : H →ₗ.[ℝ] H) (F : H → H) (u₀ : H) (T : ℝ)
    (u : ℝ → H) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧ ∃ Bu : ℝ → H, ContinuousOn Bu (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ B.domain,
      Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + F (u t)) (Icc 0 T) t

/-- Strong solution on `[0, T]` (`0 < T`) of `u'(t) = -B u(t) + F(u(t))`, `u(0) = u₀`. -/
def IsStrongSemilinearSolution (B : H →ₗ.[ℝ] H) (F : H → H) (u₀ : H) (T : ℝ)
    (u : ℝ → H) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧ ∃ Bu : ℝ → H, ContinuousOn Bu (Ioc 0 T) ∧
    ∀ t ∈ Ioc 0 T, ∃ hut : u t ∈ B.domain,
      Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + F (u t)) (Ioc 0 T) t

section SolApi
variable (B : H →ₗ.[ℝ] H) (f : ℝ → H) (F : H → H) (u₀ : H) (T : ℝ) (u : ℝ → H)

theorem isInhomogeneousClassicalSolutionOn_def :
    IsInhomogeneousClassicalSolutionOn B f u₀ T u = (0 < T ∧ u 0 = u₀ ∧
      ∃ Bu : ℝ → H, ContinuousOn Bu (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ B.domain,
        Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + f t) (Icc 0 T) t) := by rfl

theorem isClassicalSemilinearSolution_def :
    IsClassicalSemilinearSolution B F u₀ T u = (0 < T ∧ u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧
      ∃ Bu : ℝ → H, ContinuousOn Bu (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ B.domain,
        Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + F (u t)) (Icc 0 T) t) := by rfl

theorem isStrongSemilinearSolution_def :
    IsStrongSemilinearSolution B F u₀ T u = (0 < T ∧ u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧
      ∃ Bu : ℝ → H, ContinuousOn Bu (Ioc 0 T) ∧ ∀ t ∈ Ioc 0 T, ∃ hut : u t ∈ B.domain,
        Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + F (u t)) (Ioc 0 T) t) := by rfl

end SolApi

section SolProps
variable {B : H →ₗ.[ℝ] H} {f : ℝ → H} {F : H → H} {u₀ : H} {T : ℝ} {u : ℝ → H}

@[simp, grind =] theorem isInhomogeneousClassicalSolutionOn_iff :
    IsInhomogeneousClassicalSolutionOn B f u₀ T u ↔ 0 < T ∧ u 0 = u₀ ∧
      ∃ Bu : ℝ → H, ContinuousOn Bu (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ B.domain,
        Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + f t) (Icc 0 T) t := Iff.rfl

theorem IsInhomogeneousClassicalSolutionOn.apply_zero
    (hu : IsInhomogeneousClassicalSolutionOn B f u₀ T u) : u 0 = u₀ := hu.2.1

theorem IsInhomogeneousClassicalSolutionOn.mem_domain
    (hu : IsInhomogeneousClassicalSolutionOn B f u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ∈ B.domain := (hu.2.2.choose_spec.2 t ht).choose

theorem IsInhomogeneousClassicalSolutionOn.hasDerivWithinAt
    (hu : IsInhomogeneousClassicalSolutionOn B f u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt u (-B ⟨u t, hu.mem_domain ht⟩ + f t) (Icc 0 T) t := by
  obtain ⟨hBu, hder⟩ := (hu.2.2.choose_spec.2 t ht).choose_spec; rwa [← hBu]

theorem IsInhomogeneousClassicalSolutionOn.continuousOn
    (hu : IsInhomogeneousClassicalSolutionOn B f u₀ T u) : ContinuousOn u (Icc 0 T) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

theorem IsInhomogeneousClassicalSolutionOn.hasDerivAt_Ioo
    (hu : IsInhomogeneousClassicalSolutionOn B f u₀ T u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt u (-B ⟨u t, hu.mem_domain (Ioo_subset_Icc_self ht)⟩ + f t) t :=
  (hu.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem IsInhomogeneousClassicalSolutionOn.congr {f₁ f₂ u₁ u₂ : ℝ → H}
    (hu : IsInhomogeneousClassicalSolutionOn B f₁ u₀ T u₁)
    (hf : EqOn f₁ f₂ (Icc 0 T)) (hu_eq : EqOn u₁ u₂ (Icc 0 T)) :
    IsInhomogeneousClassicalSolutionOn B f₂ u₀ T u₂ := by
  obtain ⟨hT, h0, Bu, hBu_c, hBu⟩ := hu
  refine ⟨hT, (hu_eq (left_mem_Icc.mpr hT.le)).symm.trans h0, Bu, hBu_c, fun t ht ↦ ?_⟩
  obtain ⟨hut, hBeq, hd⟩ := hBu t ht
  exact ⟨hu_eq ht ▸ hut, hBeq.trans (congrArg B (Subtype.ext (hu_eq ht))),
    (hf ht ▸ hd).congr (fun s hs ↦ (hu_eq hs).symm) (hu_eq ht).symm⟩

@[simp, grind =] theorem isClassicalSemilinearSolution_iff :
    IsClassicalSemilinearSolution B F u₀ T u ↔ 0 < T ∧ u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧
      ∃ Bu : ℝ → H, ContinuousOn Bu (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∃ hut : u t ∈ B.domain,
        Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + F (u t)) (Icc 0 T) t := Iff.rfl

theorem IsClassicalSemilinearSolution.apply_zero
    (hu : IsClassicalSemilinearSolution B F u₀ T u) : u 0 = u₀ := hu.2.1

theorem IsClassicalSemilinearSolution.continuousOn
    (hu : IsClassicalSemilinearSolution B F u₀ T u) : ContinuousOn u (Icc 0 T) := hu.2.2.1

theorem IsClassicalSemilinearSolution.mem_domain
    (hu : IsClassicalSemilinearSolution B F u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ∈ B.domain := (hu.2.2.2.choose_spec.2 t ht).choose

theorem IsClassicalSemilinearSolution.hasDerivWithinAt
    (hu : IsClassicalSemilinearSolution B F u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt u (-B ⟨u t, hu.mem_domain ht⟩ + F (u t)) (Icc 0 T) t := by
  obtain ⟨hBu, hder⟩ := (hu.2.2.2.choose_spec.2 t ht).choose_spec; rwa [← hBu]

theorem IsClassicalSemilinearSolution.hasDerivAt_Ioo
    (hu : IsClassicalSemilinearSolution B F u₀ T u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt u (-B ⟨u t, hu.mem_domain (Ioo_subset_Icc_self ht)⟩ + F (u t)) t :=
  (hu.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem IsInhomogeneousClassicalSolutionOn.toSemilinear
    (hu : IsInhomogeneousClassicalSolutionOn B (fun t ↦ F (u t)) u₀ T u) :
    IsClassicalSemilinearSolution B F u₀ T u := ⟨hu.1, hu.apply_zero, hu.continuousOn, hu.2.2⟩

theorem IsClassicalSemilinearSolution.congr {u₁ u₂ : ℝ → H}
    (hu : IsClassicalSemilinearSolution B F u₀ T u₁) (hu_eq : EqOn u₁ u₂ (Icc 0 T)) :
    IsClassicalSemilinearSolution B F u₀ T u₂ :=
  (IsInhomogeneousClassicalSolutionOn.congr ⟨hu.1, hu.2.1, hu.2.2.2⟩
    (fun _ ht ↦ congrArg F (hu_eq ht)) hu_eq).toSemilinear

@[simp, grind =] theorem isStrongSemilinearSolution_iff :
    IsStrongSemilinearSolution B F u₀ T u ↔ 0 < T ∧ u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧
      ∃ Bu : ℝ → H, ContinuousOn Bu (Ioc 0 T) ∧ ∀ t ∈ Ioc 0 T, ∃ hut : u t ∈ B.domain,
        Bu t = B ⟨u t, hut⟩ ∧ HasDerivWithinAt u (-Bu t + F (u t)) (Ioc 0 T) t := Iff.rfl

theorem IsStrongSemilinearSolution.apply_zero
    (hu : IsStrongSemilinearSolution B F u₀ T u) : u 0 = u₀ := hu.2.1

theorem IsStrongSemilinearSolution.continuousOn
    (hu : IsStrongSemilinearSolution B F u₀ T u) : ContinuousOn u (Icc 0 T) := hu.2.2.1

theorem IsStrongSemilinearSolution.mem_domain
    (hu : IsStrongSemilinearSolution B F u₀ T u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    u t ∈ B.domain := (hu.2.2.2.choose_spec.2 t ht).choose

theorem IsStrongSemilinearSolution.hasDerivWithinAt
    (hu : IsStrongSemilinearSolution B F u₀ T u) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    HasDerivWithinAt u (-B ⟨u t, hu.mem_domain ht⟩ + F (u t)) (Ioc 0 T) t := by
  obtain ⟨hBu, hder⟩ := (hu.2.2.2.choose_spec.2 t ht).choose_spec; rwa [← hBu]

theorem IsStrongSemilinearSolution.hasDerivAt_Ioo
    (hu : IsStrongSemilinearSolution B F u₀ T u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt u (-B ⟨u t, hu.mem_domain (Ioo_subset_Ioc_self ht)⟩ + F (u t)) t :=
  (hu.hasDerivWithinAt (Ioo_subset_Ioc_self ht)).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)

theorem IsClassicalSemilinearSolution.isStrong
    (hu : IsClassicalSemilinearSolution B F u₀ T u) : IsStrongSemilinearSolution B F u₀ T u := by
  obtain ⟨hT, h0, hu_c, Bu, hBu_c, hBu⟩ := hu
  refine ⟨hT, h0, hu_c, Bu, hBu_c.mono Ioc_subset_Icc_self, fun t ht ↦ ?_⟩
  obtain ⟨hut, hBeq, hd⟩ := hBu t (Ioc_subset_Icc_self ht)
  exact ⟨hut, hBeq, hd.mono Ioc_subset_Icc_self⟩

theorem IsStrongSemilinearSolution.congr {u₁ u₂ : ℝ → H}
    (hu : IsStrongSemilinearSolution B F u₀ T u₁) (hu_eq : EqOn u₁ u₂ (Icc 0 T)) :
    IsStrongSemilinearSolution B F u₀ T u₂ := by
  obtain ⟨hT, h0, hu_c, Bu, hBu_c, hBu⟩ := hu
  refine ⟨hT, (hu_eq (left_mem_Icc.mpr hT.le)).symm.trans h0, hu_c.congr hu_eq.symm,
    Bu, hBu_c, fun t ht ↦ ?_⟩
  obtain ⟨hut, hBeq, hd⟩ := hBu t ht; have hcc := Ioc_subset_Icc_self ht
  exact ⟨hu_eq hcc ▸ hut, hBeq.trans (congrArg B (Subtype.ext (hu_eq hcc))),
    (hu_eq hcc ▸ hd).congr (fun s hs ↦ (hu_eq (Ioc_subset_Icc_self hs)).symm) (hu_eq hcc).symm⟩

end SolProps

/-- Bridge from strong PDE solutions to mild Duhamel solutions when `t ↦ F (u t)` is continuous. -/
theorem IsStrongSemilinearSolution.isSemilinearMildSolutionOn [CompleteSpace H]
    {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ)
    {F : H → H} {u₀ : H} {T : ℝ} {u : ℝ → H} (hu : IsStrongSemilinearSolution B F u₀ T u)
    (hFu : ContinuousOn (fun t ↦ F (u t)) (Icc 0 T)) :
    IsSemilinearMildSolutionOn (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
      F u₀ T u := by
  let S := (realSelfAdjointSemigroup B hB hB_nn).toStronglyContinuousSemigroup
  have hgen : S.generator = -B := generator_realSelfAdjointSemigroup B hB hB_nn
  rw [isSemilinearMildSolutionOn_iff]; refine ⟨hu.continuousOn, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hu.apply_zero]
  · have heps : ∀ ε ∈ Ioo 0 t, u t - S.realOperator (t - ε) (u ε) =
        ∫ s in ε..t, S.realOperator (t - s) (F (u s)) := fun ε hε ↦ by
      let g : ℝ → H := fun s ↦ S.realOperator (t - s) (u s)
      have hg_c : ContinuousOn g (Icc ε t) := S.continuousOn_realOperator_apply
        (continuous_const.sub continuous_id).continuousOn (hu.continuousOn.mono
          (Icc_subset_Icc hε.1.le ht.2))
      have hg_d : ∀ s ∈ Ioo ε t, HasDerivAt g (S.realOperator (t - s) (F (u s))) s :=
        fun s hs ↦ by
          have hs_Ioc : s ∈ Ioc 0 T := ⟨hε.1.trans hs.1, hs.2.le.trans ht.2⟩
          have hdom_u : u s ∈ S.domain := by
            rw [← S.generator_domain, hgen, LinearPMap.neg_domain]; exact hu.mem_domain hs_Ioc
          have hS_back : HasDerivAt (fun r ↦ S.realOperator (t - r) (u s))
              (S.realOperator (t - s) (B ⟨u s, hu.mem_domain hs_Ioc⟩)) s := by
            have hd := ((S.realOperator_hasDerivWithinAt_Ici ⟨u s, hdom_u⟩
              (sub_pos.mpr hs.2).le).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hs.2))).comp_const_sub
              t s
            have hge : S.generator ⟨u s, S.generator_domain.symm ▸ hdom_u⟩ =
                -B ⟨u s, hu.mem_domain hs_Ioc⟩ := by
              rw [LinearPMap.congr_fun hgen _ (hu.mem_domain hs_Ioc), LinearPMap.neg_apply]
            rwa [S.realOperator_generator_map (s := t - s) ⟨u s, hdom_u⟩, hge, map_neg, neg_neg]
              at hd
          have hsum := (S.tendsto_realOperator_apply
            (((continuous_sub_left t).tendsto s).mono_left nhdsWithin_le_nhds)
            (hasDerivAt_iff_tendsto_slope.mp
              (hu.hasDerivAt_Ioo ⟨hε.1.trans hs.1, hs.2.trans_le ht.2⟩))).add
            (hasDerivAt_iff_tendsto_slope.mp hS_back)
          rw [map_add, map_neg, add_right_comm, neg_add_cancel, zero_add] at hsum
          exact hasDerivAt_iff_tendsto_slope.mpr (hsum.congr fun r ↦ by
            simp only [g, slope_def_module, map_smul, map_sub, smul_sub]; abel)
      have hiiv : IntervalIntegrable (fun s ↦ S.realOperator (t - s) (F (u s))) volume ε t :=
        (uIcc_of_le hε.2.le ▸ S.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn
          (hFu.mono (Icc_subset_Icc hε.1.le ht.2))).intervalIntegrable
      simpa only [g, sub_self, S.realOperator_zero_apply] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hg_c hg_d hiiv).symm
    have hint : IntegrableOn (fun s ↦ S.realOperator (t - s) (F (u s))) (uIcc 0 t) volume :=
      (uIcc_of_le ht.1 ▸ S.continuousOn_realOperator_apply
        (continuous_const.sub continuous_id).continuousOn
        (hFu.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc
    have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 u₀) := by
      rw [← hu.apply_zero]; exact (hu.continuousOn 0 (left_mem_Icc.mpr hu.1.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hu.1) Ioo_subset_Icc_self))
    have ht_lim : Tendsto (fun x : ℝ ↦ t - x) (𝓝[>] 0) (𝓝 t) := by
      simpa only [sub_zero] using ((continuous_sub_left t).tendsto 0).mono_left nhdsWithin_le_nhds
    have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
    rw [uIcc_of_le ht.1] at hprim
    exact eq_add_of_sub_eq' (tendsto_nhds_unique
      ((tendsto_const_nhds (x := u t)).sub (S.tendsto_realOperator_apply ht_lim hu_lim))
      (((hprim 0 (left_mem_Icc.mpr ht.1)).mono_left (nhdsWithin_le_of_mem (mem_of_superset
        (Ioo_mem_nhdsGT ht_pos) Ioo_subset_Icc_self))).congr' (by
          filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε; exact (heps ε hε).symm)))

private lemma continuousOn_comp_lipschitz_ball {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {F : X → Y} {r L : ℝ} (_hL : 0 ≤ L)
    (hFlip : ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {s : Set ℝ} {u : ℝ → X} (hu : ContinuousOn u s) (hbd : ∀ t ∈ s, ‖u t‖ ≤ r) :
    ContinuousOn (fun t ↦ F (u t)) s := fun t₀ ht₀ ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦ hFlip _ _ (hbd t ht) (hbd t₀ ht₀)) ?_
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp (hu t₀ ht₀).tendsto).const_mul L

/-- Uniqueness of strong semilinear solutions on `[0, T]` when `F` is locally Lipschitz on
closed balls of `H`. -/
theorem IsStrongSemilinearSolution.unique [CompleteSpace H] {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {F : H → H}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : H, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {u₀ : H} {T : ℝ} {u v : ℝ → H}
    (hu : IsStrongSemilinearSolution B F u₀ T u)
    (hv : IsStrongSemilinearSolution B F u₀ T v) : EqOn u v (Icc 0 T) := by
  obtain ⟨ru, hru⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨rv, hrv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨L, hL, hFlip⟩ := hF (max (max ru rv) 0) (le_max_right _ _)
  exact unique_semilinear_mild_solution hu.1.le hF
    (hu.isSemilinearMildSolutionOn hB hB_nn (continuousOn_comp_lipschitz_ball hL hFlip
      hu.continuousOn fun t ht ↦ (hru t ht).trans ((le_max_left ru rv).trans (le_max_left _ _))))
    (hv.isSemilinearMildSolutionOn hB hB_nn (continuousOn_comp_lipschitz_ball hL hFlip
      hv.continuousOn fun t ht ↦ (hrv t ht).trans ((le_max_right ru rv).trans (le_max_left _ _))))

/-- Uniqueness of classical semilinear solutions on `[0, T]` when `F` is locally Lipschitz on
closed balls of `H`. -/
theorem IsClassicalSemilinearSolution.unique [CompleteSpace H] {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) (hB_nn : ∀ u : B.domain, 0 ≤ ⟪B u, (u : H)⟫_ℝ) {F : H → H}
    (hF : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : H, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {u₀ : H} {T : ℝ} {u v : ℝ → H}
    (hu : IsClassicalSemilinearSolution B F u₀ T u)
    (hv : IsClassicalSemilinearSolution B F u₀ T v) : EqOn u v (Icc 0 T) :=
  IsStrongSemilinearSolution.unique hB hB_nn hF hu.isStrong hv.isStrong

end SolutionPredicates


end FractionalEvolution
end
end
