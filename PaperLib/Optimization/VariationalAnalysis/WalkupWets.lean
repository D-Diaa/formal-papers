/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralMultifunction

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Walkup–Wets Global Lipschitz Theorem for Convex Polyhedral Graphs

Global Pompeiu–Hausdorff Lipschitz continuity for multifunctions whose graph is a single convex
polyhedron in finite-dimensional real inner product spaces (Walkup–Wets 1969; Rockafellar–Wets,
*Variational Analysis*, Example 9.35), proved from a uniform-constant Hoffman error bound across
all nonempty affine slices `{z ∈ P | A z = y}`.

## Main declarations

- `VariationalAnalysis.isSetLipschitzWithOn_of_isConvexPolyhedron_graph`: quantitative Walkup–Wets
  Lipschitz bound with a strictly positive constant `κ > 0`.
- `VariationalAnalysis.isSetLipschitzOn_of_isConvexPolyhedron_graph`: qualitative Walkup–Wets
  theorem.
- `VariationalAnalysis.exists_isSetLipschitzOn_halfspace_witness`: nontrivial multi-valued positive
  witness `x ↦ {y : ℝ | x ≤ y}`.
- `VariationalAnalysis.not_isSetLipschitzOn_stepMultifunction`: sharpness counterexample showing a
  two-polyhedron union graph failing graph convexity need not be Lipschitz continuous.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace VariationalAnalysis

section WalkupWets

/-- Uniform-constant Hoffman bound over all nonempty affine slices `{z ∈ P | A z = y}`: the
constant `c > 0` depends only on the polyhedron `P` and linear map `A`, not on `y`. -/
private theorem exists_uniform_hoffman_bound_inter_affine
    {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set Z} (hP : TauCeti.IsConvexPolyhedron P) (A : Z →L[ℝ] E) :
    ∃ c > 0, ∀ y : E, ∀ hne : ({z ∈ P | A z = y}).Nonempty, ∀ z ∈ P,
      ‖z - GameTheory.hilbertProjection {z ∈ P | A z = y} hne
        (TauCeti.isConvexPolyhedron_inter_affine hP A y).isClosed.isComplete
        (TauCeti.isConvexPolyhedron_inter_affine hP A y).convex z‖ ≤ c * ‖A z - y‖ := by
  classical
  obtain ⟨m, a, b, hP_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hP
  let e := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  let a' : Fin m ⊕ Fin d ⊕ Fin d → Z :=
    Sum.elim a (Sum.elim (fun k ↦ A.adjoint (e k)) (fun k ↦ -A.adjoint (e k)))
  have hnorm_sum (J : Finset (Fin m ⊕ Fin d ⊕ Fin d)) : ∃ cJ > 0,
      LinearIndependent ℝ (fun j : J ↦ a' j.1) →
        ∀ μ : Fin m ⊕ Fin d ⊕ Fin d → ℝ,
          Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a' j‖ := by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a' j.1)
    · by_cases hJne : J.Nonempty
      · have : Nonempty J := hJne.to_subtype
        let T : EuclideanSpace ℝ J →L[ℝ] Z := LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ ∑ j : J, w j • a' j.1
            map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by
              simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
                Finset.smul_sum] }
        have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
          ext j
          exact (Fintype.linearIndependent_iff.mp hJ) (fun j ↦ w j)
            (by simpa [T, Fintype.linearCombination_apply] using hw) j
        obtain ⟨j₀, hj₀⟩ := hJne
        obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
          (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
            ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
            (continuous_norm.comp T.continuous).continuousOn
        have hδ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
          have hw0 : w₀ = 0 := hT_inj w₀ h0
          rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem
          norm_num at hw₀_mem
        refine ⟨‖T w₀‖⁻¹, inv_pos.mpr hδ_pos, fun _ μ ↦ ?_⟩
        let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.1
        have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
          rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
          exact congrArg Real.sqrt <|
            Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
        have hTw : T w = ∑ j ∈ J, μ j • a' j := Finset.sum_coe_sort J fun j ↦ μ j • a' j
        rw [← hw_norm, ← hTw]
        by_cases hw0 : w = 0
        · simp [hw0]
        · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hwn_pos.ne']
          have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
            simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
          have hmul : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
            have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
            rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
          calc ‖w‖ = ‖T w₀‖⁻¹ * (‖T w₀‖ * ‖w‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
            _ ≤ ‖T w₀‖⁻¹ * ‖T w‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
      · rw [Finset.not_nonempty_iff_eq_empty] at hJne
        exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [hJne]⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ_pos hcJ using hnorm_sum
  let C : ℝ := 1 + ∑ J : Finset (Fin m ⊕ Fin d ⊕ Fin d), cJ J
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ_pos J).le)
  have hcJ_le (J : Finset (Fin m ⊕ Fin d ⊕ Fin d)) : cJ J ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcJ_pos K).le) (Finset.mem_univ J)
    linarith
  refine ⟨C, hC_pos, fun y hne z hzP ↦ ?_⟩
  let b' : Fin m ⊕ Fin d ⊕ Fin d → ℝ :=
    Sum.elim b (Sum.elim (fun k ↦ ⟪e k, y⟫) (fun k ↦ -⟪e k, y⟫))
  let S : Set Z := {z ∈ P | A z = y}
  have hS_eq : {w : Z | ∀ idx, ⟪a' idx, w⟫ ≤ b' idx} = S := by
    ext w
    simp only [Set.mem_ofPred_eq, Sum.forall, a', b', Sum.elim_inl, Sum.elim_inr,
      ContinuousLinearMap.adjoint_inner_left, inner_neg_left, neg_le_neg_iff, S, hP_eq]
    refine ⟨fun ⟨hwP, h₁, h₂⟩ ↦ ⟨hwP, e.repr.injective (by
      ext k; simp only [OrthonormalBasis.repr_apply_apply]; exact le_antisymm (h₁ k) (h₂ k))⟩,
      fun ⟨hwP, hAw⟩ ↦ ⟨hwP, fun k ↦ by rw [hAw], fun k ↦ by rw [hAw]⟩⟩
  have hS_poly := TauCeti.isConvexPolyhedron_inter_affine hP A y
  let p := GameTheory.hilbertProjection S hne hS_poly.isClosed.isComplete hS_poly.convex z
  have hp : p ∈ S :=
    GameTheory.hilbertProjection_mem S hne hS_poly.isClosed.isComplete hS_poly.convex z
  have hp' : ∀ idx, ⟪a' idx, p⟫ ≤ b' idx := by
    change p ∈ {w : Z | ∀ idx, ⟪a' idx, w⟫ ≤ b' idx}
    rw [hS_eq]; exact hp
  have hv_norm (w : Z) (hw : ∀ idx, ⟪a' idx, w⟫ ≤ b' idx) : ⟪z - p, w - p⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hS_poly.isClosed.isComplete hS_poly.convex z
      (show w ∈ S by rw [← hS_eq]; exact hw)
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a' b' hp' hv_norm
  obtain ⟨J, μ, hJli, hμ_nonneg, _hμJ, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hμ_active (idx : Fin m ⊕ Fin d ⊕ Fin d) : μ idx * (⟪a' idx, p⟫ - b' idx) = 0 := by
    rcases (hp' idx).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp idx (hc₀_inact idx hlt)]
  have hzP_ineq : ∀ i : Fin m, ⟪a i, z⟫ ≤ b i := by rwa [hP_eq] at hzP
  have hsum_eq : ∑ idx : Fin m ⊕ Fin d ⊕ Fin d, (max 0 (⟪a' idx, z⟫ - b' idx)) ^ 2 =
      ‖A z - y‖ ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hzero : ∑ i : Fin m, (max 0 (⟪a i, z⟫ - b i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [max_eq_left (sub_nonpos.mpr (hzP_ineq i))]
    have hpair (k : Fin d) :
        (max 0 (⟪e k, A z⟫ - ⟪e k, y⟫)) ^ 2 +
          (max 0 (-⟪e k, A z⟫ - -⟪e k, y⟫)) ^ 2 = ⟪e k, A z - y⟫ ^ 2 := by
      rw [inner_sub_right, show -⟪e k, A z⟫ - -⟪e k, y⟫ = -(⟪e k, A z⟫ - ⟪e k, y⟫) by ring]
      rcases le_total 0 (⟪e k, A z⟫ - ⟪e k, y⟫) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]; ring
    simp only [a', b', Sum.elim_inl, Sum.elim_inr, hzero, zero_add,
      ContinuousLinearMap.adjoint_inner_left, inner_neg_left, ← Finset.sum_add_distrib]
    calc ∑ k : Fin d, ((max 0 (⟪e k, A z⟫ - ⟪e k, y⟫)) ^ 2 +
            (max 0 (-⟪e k, A z⟫ - -⟪e k, y⟫)) ^ 2)
        = ∑ k : Fin d, ⟪e k, A z - y⟫ ^ 2 := Finset.sum_congr rfl fun k _ ↦ hpair k
      _ = ‖A z - y‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right (A z - y)
  have hsq : ‖z - p‖ ^ 2 ≤ C * ‖z - p‖ * ‖A z - y‖ := by
    have hinner : ‖z - p‖ ^ 2 = ∑ idx ∈ J, μ idx * (⟪a' idx, z⟫ - b' idx) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪z - p, z - p⟫ = ⟪∑ idx ∈ J, μ idx • a' idx, z - p⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active idx]
    have hmu_bound : Real.sqrt (∑ idx ∈ J, (μ idx) ^ 2) ≤ C * ‖z - p‖ :=
      (hcJ J hJli μ).trans <| by
        rw [← hvμ]; exact mul_le_mul_of_nonneg_right (hcJ_le J) (norm_nonneg _)
    calc ‖z - p‖ ^ 2 = ∑ idx ∈ J, μ idx * (⟪a' idx, z⟫ - b' idx) := hinner
      _ ≤ ∑ idx ∈ J, μ idx * max 0 (⟪a' idx, z⟫ - b' idx) :=
          Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg idx)
      _ ≤ Real.sqrt (∑ idx ∈ J, (μ idx) ^ 2) *
            Real.sqrt (∑ idx ∈ J, (max 0 (⟪a' idx, z⟫ - b' idx)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ (fun idx ↦ max 0 (⟪a' idx, z⟫ - b' idx))
      _ ≤ (C * ‖z - p‖) * Real.sqrt (∑ idx, (max 0 (⟪a' idx, z⟫ - b' idx)) ^ 2) :=
          mul_le_mul hmu_bound (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            sq_nonneg _)) (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
      _ = C * ‖z - p‖ * ‖A z - y‖ := by rw [hsum_eq, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : ‖z - p‖ = 0
  · rw [h0]; exact mul_nonneg hC_pos.le (norm_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Walkup–Wets / Rockafellar–Wets Example 9.35: if `MonotoneOperator.graph G` of a
multifunction `G : E → Set F` between finite-dimensional real inner product spaces is a convex
polyhedron, then there exists `κ > 0` such that `G` is Lipschitz continuous on
`MonotoneOperator.effectiveDomain G` with constant `κ`. -/
theorem isSetLipschitzWithOn_of_isConvexPolyhedron_graph
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → Set F} (hG : TauCeti.IsConvexPolyhedron (MonotoneOperator.graph G)) :
    ∃ κ > 0, IsSetLipschitzWithOn G (MonotoneOperator.effectiveDomain G) κ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  let P₂ : Set (WithLp 2 (E × F)) :=
    e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' MonotoneOperator.graph G
  have hP₂ : TauCeti.IsConvexPolyhedron P₂ :=
    hG.preimage e.toContinuousLinearMap.toContinuousAffineMap
  let π₁ : WithLp 2 (E × F) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E F).comp e.toContinuousLinearMap
  obtain ⟨c, hc_pos, hc⟩ := exists_uniform_hoffman_bound_inter_affine hP₂ π₁
  refine ⟨c, hc_pos, ?_⟩
  rw [isSetLipschitzWithOn_iff]
  refine ⟨hc_pos.le, fun x hx ↦ ⟨MonotoneOperator.mem_effectiveDomain_iff.mp hx, ?_⟩,
    fun x' _ x hx y' hy' ↦ ?_⟩
  · let inj : F →ᴬ[ℝ] E × F :=
      (ContinuousLinearMap.inr ℝ E F).toContinuousAffineMap + ContinuousAffineMap.const ℝ F (x, 0)
    have hpre : G x = inj ⁻¹' MonotoneOperator.graph G := by
      ext y; simp [inj]
    rw [hpre]
    exact (hG.preimage inj).isClosed
  · obtain ⟨y₀, hy₀⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp hx
    have hne : ({z ∈ P₂ | π₁ z = x}).Nonempty := ⟨WithLp.toLp 2 (x, y₀), hy₀, rfl⟩
    let hpoly := TauCeti.isConvexPolyhedron_inter_affine hP₂ π₁ x
    let z := GameTheory.hilbertProjection {z ∈ P₂ | π₁ z = x} hne
      hpoly.isClosed.isComplete hpoly.convex (WithLp.toLp 2 (x', y'))
    have hz := GameTheory.hilbertProjection_mem {z ∈ P₂ | π₁ z = x} hne
      hpoly.isClosed.isComplete hpoly.convex (WithLp.toLp 2 (x', y'))
    have hzx : z.ofLp.1 = x := hz.2
    have hzy : z.ofLp.2 ∈ G x := by
      have hzP : (z.ofLp.1, z.ofLp.2) ∈ MonotoneOperator.graph G := hz.1
      rw [MonotoneOperator.mem_graph_iff] at hzP
      rwa [hzx] at hzP
    refine ⟨z.ofLp.2, hzy, ?_⟩
    have hnorm : ‖y' - z.ofLp.2‖ ≤ ‖WithLp.toLp 2 (x', y') - z‖ := by
      have hsq : ‖y' - z.ofLp.2‖ ^ 2 ≤ ‖WithLp.toLp 2 (x', y') - z‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hsnd : (WithLp.toLp 2 (x', y') - z).snd = y' - z.ofLp.2 := rfl
        rw [hsnd]
        linarith [sq_nonneg ‖(WithLp.toLp 2 (x', y') - z).fst‖]
      nlinarith [norm_nonneg (y' - z.ofLp.2), norm_nonneg (WithLp.toLp 2 (x', y') - z)]
    have hbound := hc x hne (WithLp.toLp 2 (x', y')) hy'
    simpa [z, π₁, e] using hnorm.trans hbound

/-- Qualitative Walkup–Wets theorem: any multifunction between finite-dimensional real inner
product spaces whose graph is a convex polyhedron is Lipschitz continuous on its effective
domain. -/
theorem isSetLipschitzOn_of_isConvexPolyhedron_graph
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {G : E → Set F} (hG : TauCeti.IsConvexPolyhedron (MonotoneOperator.graph G)) :
    IsSetLipschitzOn G (MonotoneOperator.effectiveDomain G) := by
  obtain ⟨_, _, hlip⟩ := isSetLipschitzWithOn_of_isConvexPolyhedron_graph hG
  exact hlip.isSetLipschitzOn

/-- Positive non-vacuity witness: the unbounded half-line multifunction `x ↦ {y : ℝ | x ≤ y}` has
a single convex polyhedral graph, hence is Lipschitz continuous on `ℝ`. -/
theorem exists_isSetLipschitzOn_halfspace_witness :
    IsSetLipschitzOn (fun x : ℝ ↦ {y : ℝ | x ≤ y})
      (MonotoneOperator.effectiveDomain fun x : ℝ ↦ {y : ℝ | x ≤ y}) := by
  let g : ℝ × ℝ →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let P : Set (ℝ × ℝ) := {p | g p ≤ 0}
  have hP : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_setOf_le g
  have hgr : MonotoneOperator.graph (fun x : ℝ ↦ {y : ℝ | x ≤ y}) = P := by
    ext ⟨x, y⟩; simp [P, g]
  exact isSetLipschitzOn_of_isConvexPolyhedron_graph (hgr ▸ hP)

/-- Sharpness witness: the two-branch step multifunction
`x ↦ {y | (x ≤ 0 ∧ y = 0) ∨ (0 ≤ x ∧ y = 1)}` has convex domain `ℝ` and graph equal to a union of
two convex polyhedra, yet fails graph convexity and is not Lipschitz continuous on `ℝ`. -/
theorem not_isSetLipschitzOn_stepMultifunction :
    let G : ℝ → Set ℝ := fun x ↦ {y : ℝ | (x ≤ 0 ∧ y = 0) ∨ (0 ≤ x ∧ y = 1)}
    Convex ℝ (MonotoneOperator.effectiveDomain G) ∧
      ¬ IsSetLipschitzOn G (MonotoneOperator.effectiveDomain G) := by
  intro G
  have hdom : MonotoneOperator.effectiveDomain G = Set.univ := by
    ext x
    simp only [MonotoneOperator.mem_effectiveDomain_iff, Set.mem_univ, iff_true]
    rcases le_total x 0 with hx | hx
    · exact ⟨0, Or.inl ⟨hx, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨hx, rfl⟩⟩
  refine ⟨hdom ▸ convex_univ, fun h ↦ ?_⟩
  rw [isSetLipschitzOn_iff] at h
  obtain ⟨κ, hκ⟩ := h
  rw [isSetLipschitzWithOn_iff] at hκ
  obtain ⟨hκ_nn, _, hlip⟩ := hκ
  let δ : ℝ := (2 * (κ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨y, hy, hle⟩ := hlip δ (hdom ▸ Set.mem_univ _) (-δ) (hdom ▸ Set.mem_univ _) 1
    (Or.inr ⟨hδ_pos.le, rfl⟩)
  rcases hy with ⟨_, rfl⟩ | ⟨hneg, _⟩
  · have hnorm1 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
    have hnorm2 : ‖δ - -δ‖ = 2 * δ := by
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]
    rw [hnorm1, hnorm2] at hle
    have hmul : κ * (2 * δ) = κ / (κ + 1) := by dsimp [δ]; field_simp
    rw [hmul] at hle
    have hlt1 : κ / (κ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  · linarith

end WalkupWets

end VariationalAnalysis
