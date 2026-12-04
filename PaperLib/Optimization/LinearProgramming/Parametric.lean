module

public import PaperLib.Geometry.Convex.PolyhedralProjection
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multi-Parametric Linear Programming: Optimal-Solution Graph and Critical Regions

Structural polyhedral theory for right-hand-side multi-parametric standard-form linear programs
$\min \{c^\top x \mid A x = b(\theta),\; x \ge 0\}$ parameterized by $\theta \in \mathbb{R}^m$
through a continuous affine map $b : \mathbb{R}^m \to \mathbb{R}^p$ (Borrelli, Bemporad, and
Morari, 2017, Chapter 6):

1. **Lifted primal optimal-solution graph (`LinearProgramming.isPrimalOptimalGraph`)**: the set
   of primal-parameter pairs `(x, θ) ∈ (Fin q → ℝ) × (Fin m → ℝ)` such that `x` is primal
   optimal for `(A, bMap θ, c)`.
2. **Finite polyhedral union decomposition of the optimal graph
   (`LinearProgramming.exists_finiteUnion_isConvexPolyhedron_isPrimalOptimalGraph`)**: partitioning
   by active zero sets `J ⊆ Fin q` via Karush--Kuhn--Tucker strong-duality optimality conditions
   and eliminating the dual multipliers `λ ∈ ℝ^p` by Fourier--Motzkin projection expresses the
   lifted optimal-solution graph as a finite union of `TauCeti.IsConvexPolyhedron` sets.
3. **Critical regions and piecewise-affine optimal selection
   (`LinearProgramming.exists_finset_criticalRegions_isPrimalOptimal`)**: restricting to active
   sets `J` whose complementary columns are linearly independent and reducing arbitrary primal
   optimal solutions to basic optimal solutions via null-space support elimination yields a finite
   collection of convex polyhedral critical regions `K i ⊆ Fin m → ℝ` together with continuous
   affine optimal policies `xAffine i : (Fin m → ℝ) →ᴬ[ℝ] (Fin q → ℝ)` covering the entire
   feasible parameter set.
4. **Concrete non-vacuity witnesses (`LinearProgramming.exists_parametricLP_criticalRegions_witness`
   and `LinearProgramming.exists_parametricLP_twoRegion_witness`)**: explicit single-region and
   two-region multi-parametric linear programs on `p = 1, q = 2, m = 1`.

## Main declarations

* `LinearProgramming.isPrimalOptimalGraph`: lifted primal optimal-solution graph of a
  multi-parametric standard-form linear program.
* `LinearProgramming.isPrimalOptimalGraph_def`,
  `LinearProgramming.mem_isPrimalOptimalGraph_iff`: definitional and membership API.
* `LinearProgramming.exists_finiteUnion_isConvexPolyhedron_isPrimalOptimalGraph`: finite convex
  polyhedral union decomposition of `isPrimalOptimalGraph A c bMap`.
* `LinearProgramming.exists_finset_criticalRegions_isPrimalOptimal`: finite polyhedral critical
  region decomposition with continuous affine optimal selectors on the feasible parameter set.
* `LinearProgramming.exists_parametricLP_criticalRegions_witness`: concrete `1 × 2` witness with
  a half-line critical region and infeasible parameter.
* `LinearProgramming.exists_parametricLP_twoRegion_witness`: concrete `1 × 2` witness splitting
  `Fin 1 → ℝ` into two overlapping polyhedral critical regions.
-/

public section

open Matrix Set TauCeti
open scoped BigOperators

namespace LinearProgramming

/-! ### Lifted primal optimal-solution graph -/

section OptimalGraph

/-- The lifted primal optimal-solution graph
`{(x, b) ∈ (Fin q → ℝ) × (Fin m → ℝ) | IsPrimalOptimal A (bMap b) c x}` of a multi-parametric
standard-form linear program with continuous affine right-hand-side map `bMap`. -/
@[expose] def isPrimalOptimalGraph {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (c : Fin q → ℝ)
    (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) : Set ((Fin q → ℝ) × (Fin m → ℝ)) :=
  {xb | IsPrimalOptimal A (bMap xb.2) c xb.1}

/-- Definitional unfolding of `isPrimalOptimalGraph`. -/
theorem isPrimalOptimalGraph_def {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (c : Fin q → ℝ)
    (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) :
    isPrimalOptimalGraph A c bMap = {xb | IsPrimalOptimal A (bMap xb.2) c xb.1} := rfl

@[simp, grind =]
theorem mem_isPrimalOptimalGraph_iff {p q m : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    {c : Fin q → ℝ} {bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)}
    {xb : (Fin q → ℝ) × (Fin m → ℝ)} :
    xb ∈ isPrimalOptimalGraph A c bMap ↔ IsPrimalOptimal A (bMap xb.2) c xb.1 := .rfl

end OptimalGraph

/-! ### Joint KKT polyhedron and finite polyhedral decomposition of the optimal graph -/

section KKTDecomposition

/-- Joint primal-parameter-dual Karush--Kuhn--Tucker polyhedron associated with an active zero-set
`J ⊆ Fin q`: triples `((x, b), lam)` satisfying primal feasibility `A *ᵥ x = bMap b`, `x ≥ 0`,
dual feasibility `Aᵀ *ᵥ lam ≤ c`, active primal zeros `∀ j ∈ J, x j = 0`, and complementary dual
tightness `∀ j ∉ J, (Aᵀ *ᵥ lam) j - c j = 0`. -/
private def kktPolyhedron {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (c : Fin q → ℝ)
    (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) (J : Finset (Fin q)) :
    Set (((Fin q → ℝ) × (Fin m → ℝ)) × (Fin p → ℝ)) :=
  {z |
    (∀ r : Fin p, (A *ᵥ z.1.1) r - bMap z.1.2 r = 0) ∧
    (∀ j : Fin q, -z.1.1 j ≤ 0) ∧
    (∀ j : Fin q, (Aᵀ *ᵥ z.2) j - c j ≤ 0) ∧
    (∀ j ∈ J, z.1.1 j = 0) ∧
    (∀ j ∉ J, (Aᵀ *ᵥ z.2) j - c j = 0)}

private lemma mem_kktPolyhedron_iff {p q m : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    {c : Fin q → ℝ} {bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)} {J : Finset (Fin q)}
    {z : ((Fin q → ℝ) × (Fin m → ℝ)) × (Fin p → ℝ)} :
    z ∈ kktPolyhedron A c bMap J ↔
      (∀ r : Fin p, (A *ᵥ z.1.1) r - bMap z.1.2 r = 0) ∧
      (∀ j : Fin q, -z.1.1 j ≤ 0) ∧
      (∀ j : Fin q, (Aᵀ *ᵥ z.2) j - c j ≤ 0) ∧
      (∀ j ∈ J, z.1.1 j = 0) ∧
      (∀ j ∉ J, (Aᵀ *ᵥ z.2) j - c j = 0) := .rfl

/-- For every active index set `J : Finset (Fin q)`, `kktPolyhedron A c bMap J` is a convex
polyhedron in `((Fin q → ℝ) × (Fin m → ℝ)) × (Fin p → ℝ)`. -/
private lemma isConvexPolyhedron_kktPolyhedron {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (c : Fin q → ℝ) (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) (J : Finset (Fin q)) :
    IsConvexPolyhedron (kktPolyhedron A c bMap J) := by
  let E := ((Fin q → ℝ) × (Fin m → ℝ)) × (Fin p → ℝ)
  let fstOuter : E →L[ℝ] (Fin q → ℝ) × (Fin m → ℝ) :=
    ContinuousLinearMap.fst ℝ ((Fin q → ℝ) × (Fin m → ℝ)) (Fin p → ℝ)
  let projX : E →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (Fin m → ℝ)).comp fstOuter
  let projB : E →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (Fin m → ℝ)).comp fstOuter
  let projLam : E →L[ℝ] (Fin p → ℝ) :=
    ContinuousLinearMap.snd ℝ ((Fin q → ℝ) × (Fin m → ℝ)) (Fin p → ℝ)
  let gRow : Fin p → (E →ᴬ[ℝ] ℝ) := fun r ↦
    (∑ j : Fin q, A r j • ((ContinuousLinearMap.proj j).comp projX)).toContinuousAffineMap -
      ((ContinuousLinearMap.proj r).toContinuousAffineMap.comp bMap).comp
        projB.toContinuousAffineMap
  let gNegX : Fin q → (E →ᴬ[ℝ] ℝ) := fun j ↦
    -((ContinuousLinearMap.proj j).comp projX).toContinuousAffineMap
  let gDual : Fin q → (E →ᴬ[ℝ] ℝ) := fun j ↦
    (∑ r : Fin p, A r j • ((ContinuousLinearMap.proj r).comp projLam)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (c j)
  have h1 : IsConvexPolyhedron {z : E | ∀ r : Fin p, (A *ᵥ z.1.1) r - bMap z.1.2 r = 0} := by
    have hset : {z : E | ∀ r : Fin p, (A *ᵥ z.1.1) r - bMap z.1.2 r = 0} =
        {z : E | ∀ r : Fin p, gRow r z = 0} := by
      ext z
      simp only [mem_ofPred_eq, gRow, mulVec, dotProduct, projX, projB, fstOuter,
        ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, ContinuousAffineMap.comp_apply]
      rfl
    rw [hset]
    exact Convex.isConvexPolyhedron_setOf_forall_eq gRow
  have h2 : IsConvexPolyhedron {z : E | ∀ j : Fin q, -z.1.1 j ≤ 0} := by
    have hset : {z : E | ∀ j : Fin q, -z.1.1 j ≤ 0} =
        {z : E | ∀ j : Fin q, gNegX j z ≤ 0} := by
      ext z
      simp only [mem_ofPred_eq, gNegX, projX, fstOuter, ContinuousAffineMap.neg_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      rfl
    rw [hset]
    exact isConvexPolyhedron_setOf_forall gNegX
  have h3 : IsConvexPolyhedron {z : E | ∀ j : Fin q, (Aᵀ *ᵥ z.2) j - c j ≤ 0} := by
    have hset : {z : E | ∀ j : Fin q, (Aᵀ *ᵥ z.2) j - c j ≤ 0} =
        {z : E | ∀ j : Fin q, gDual j z ≤ 0} := by
      ext z
      simp only [mem_ofPred_eq, gDual, mulVec, dotProduct, transpose_apply, projLam,
        ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      rfl
    rw [hset]
    exact isConvexPolyhedron_setOf_forall gDual
  have h4 : IsConvexPolyhedron {z : E | ∀ j ∈ J, z.1.1 j = 0} := by
    have hset : {z : E | ∀ j ∈ J, z.1.1 j = 0} =
        {z : E | ∀ j : J, (-gNegX j.1) z = 0} := by
      ext z
      simp only [mem_ofPred_eq, gNegX, projX, fstOuter, neg_neg,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Subtype.forall]
      rfl
    rw [hset]
    exact Convex.isConvexPolyhedron_setOf_forall_eq fun j : J ↦ -gNegX j.1
  have h5 : IsConvexPolyhedron {z : E | ∀ j ∉ J, (Aᵀ *ᵥ z.2) j - c j = 0} := by
    have hset : {z : E | ∀ j ∉ J, (Aᵀ *ᵥ z.2) j - c j = 0} =
        {z : E | ∀ j : {j : Fin q // j ∉ J}, gDual j.1 z = 0} := by
      ext z
      simp only [mem_ofPred_eq, gDual, mulVec, dotProduct, transpose_apply, projLam,
        ContinuousAffineMap.sub_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Subtype.forall]
      rfl
    rw [hset]
    exact Convex.isConvexPolyhedron_setOf_forall_eq fun j : {j : Fin q // j ∉ J} ↦ gDual j.1
  have hAll : kktPolyhedron A c bMap J =
      {z : E | ∀ r : Fin p, (A *ᵥ z.1.1) r - bMap z.1.2 r = 0} ∩
      ({z : E | ∀ j : Fin q, -z.1.1 j ≤ 0} ∩
        ({z : E | ∀ j : Fin q, (Aᵀ *ᵥ z.2) j - c j ≤ 0} ∩
          ({z : E | ∀ j ∈ J, z.1.1 j = 0} ∩
            {z : E | ∀ j ∉ J, (Aᵀ *ᵥ z.2) j - c j = 0}))) := rfl
  rw [hAll]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Any `((x, b), lam) ∈ kktPolyhedron A c bMap J` certifies primal optimality of `x` at `b`. -/
private lemma isPrimalOptimal_of_mem_kktPolyhedron {p q m : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    {c : Fin q → ℝ} {bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)} {J : Finset (Fin q)}
    {x : Fin q → ℝ} {b : Fin m → ℝ} {lam : Fin p → ℝ}
    (hz : ((x, b), lam) ∈ kktPolyhedron A c bMap J) :
    IsPrimalOptimal A (bMap b) c x := by
  classical
  obtain ⟨hAx, hx0, hlam, hJ, hJc⟩ := mem_kktPolyhedron_iff.mp hz
  have hP : IsPrimalFeasible A (bMap b) x :=
    ⟨funext fun r ↦ sub_eq_zero.mp (hAx r), fun j ↦ neg_nonpos.mp (hx0 j)⟩
  have hD : IsDualFeasible A c lam := fun j ↦ sub_nonpos.mp (hlam j)
  refine isPrimalOptimal_of_complementary_slackness hP hD fun j ↦ ?_
  by_cases hj : j ∈ J
  · have hxj : x j = 0 := hJ j hj
    simp [hxj]
  · have hEq : (Aᵀ *ᵥ lam) j = c j := sub_eq_zero.mp (hJc j hj)
    simp [dualSlack_apply, hEq]

/-- Every primal optimal `(x, b)` lifts to `((x, b), lam) ∈ kktPolyhedron A c bMap J` for the
active zero set `J = {j | x j = 0}` and a strong-duality multiplier `lam`. -/
private lemma exists_mem_kktPolyhedron_of_isPrimalOptimal {p q m : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {c : Fin q → ℝ} {bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)}
    {x : Fin q → ℝ} {b : Fin m → ℝ} (hx : IsPrimalOptimal A (bMap b) c x) :
    ∃ (J : Finset (Fin q)) (lam : Fin p → ℝ), ((x, b), lam) ∈ kktPolyhedron A c bMap J := by
  classical
  obtain ⟨lam, hlam, hgap⟩ := exists_isDualFeasible_of_isPrimalOptimal hx
  have hcs := (complementary_slackness_iff hx.isPrimalFeasible hlam).mp hgap.symm
  let J : Finset (Fin q) := Finset.univ.filter fun j ↦ x j = 0
  refine ⟨J, lam, mem_kktPolyhedron_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r
    exact sub_eq_zero.mpr (congrFun hx.isPrimalFeasible.mulVec_eq r)
  · intro j
    exact neg_nonpos.mpr (hx.isPrimalFeasible.nonneg j)
  · intro j
    exact sub_nonpos.mpr (hlam.le j)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j hj
    have hxj : x j ≠ 0 := by
      intro h0
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
    have hmul := hcs j
    rw [dualSlack_apply, mul_eq_zero] at hmul
    rcases hmul with hslack | h0
    · exact sub_eq_zero.mpr (sub_eq_zero.mp hslack).symm
    · exact False.elim (hxj h0)

/-- **Finite polyhedral union decomposition of the lifted optimal-solution graph** (Borrelli,
Bemporad, and Morari, 2017, Chapter 6): for any matrix `A : Matrix (Fin p) (Fin q) ℝ`, cost
`c : Fin q → ℝ`, and continuous affine right-hand-side map `bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)`,
the lifted optimal-solution graph `isPrimalOptimalGraph A c bMap` is a finite union of convex
polyhedra in `(Fin q → ℝ) × (Fin m → ℝ)`. -/
theorem exists_finiteUnion_isConvexPolyhedron_isPrimalOptimalGraph {p q m : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (c : Fin q → ℝ)
    (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) :
    ∃ (k : ℕ) (S : Fin k → Set ((Fin q → ℝ) × (Fin m → ℝ))),
      (∀ i, IsConvexPolyhedron (S i)) ∧
      isPrimalOptimalGraph A c bMap = ⋃ i, S i := by
  classical
  let e := Fintype.equivFin (Finset (Fin q))
  let S : Fin (Fintype.card (Finset (Fin q))) → Set ((Fin q → ℝ) × (Fin m → ℝ)) := fun i ↦
    {xb | ∃ lam : Fin p → ℝ, (xb, lam) ∈ kktPolyhedron A c bMap (e.symm i)}
  refine ⟨Fintype.card (Finset (Fin q)), S, ?_, ?_⟩
  · intro i
    exact (isConvexPolyhedron_kktPolyhedron A c bMap (e.symm i)).exists_pi_right
  · ext ⟨x, b⟩
    simp only [mem_isPrimalOptimalGraph_iff, mem_iUnion, S, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨J, lam, hz⟩ := exists_mem_kktPolyhedron_of_isPrimalOptimal hx
      refine ⟨e J, lam, ?_⟩
      simpa using hz
    · rintro ⟨i, lam, hz⟩
      exact isPrimalOptimal_of_mem_kktPolyhedron hz

end KKTDecomposition

/-! ### Critical regions and piecewise-affine optimal selection -/

section CriticalRegions

/-- Column-submatrix injectivity on the complement of `J`: no nonzero vector supported outside `J`
lies in the null space of `A`. -/
private def IsIndependentComplement {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (J : Finset (Fin q)) : Prop :=
  ∀ v : Fin q → ℝ, (∀ j ∈ J, v j = 0) → A *ᵥ v = 0 → v = 0

/-- Linear left inverse to `v ↦ A *ᵥ v` on `{v : Fin q → ℝ | ∀ j ∈ J, v j = 0}` when
`IsIndependentComplement A J` holds, and `0` otherwise. -/
private noncomputable def leftInvOnComplement {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (J : Finset (Fin q)) : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ) := by
  classical
  by_cases hJ : IsIndependentComplement A J
  · let V : Submodule ℝ (Fin q → ℝ) :=
      { carrier := {v | ∀ j ∈ J, v j = 0}
        add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
        zero_mem' := fun j _ ↦ rfl
        smul_mem' := fun r _ ha j hj ↦ by simp [ha j hj] }
    let T : V →ₗ[ℝ] (Fin p → ℝ) :=
      { toFun := fun v ↦ A *ᵥ v.1
        map_add' := fun u v ↦ Matrix.mulVec_add A u.1 v.1
        map_smul' := fun r v ↦ Matrix.mulVec_smul A r v.1 }
    have hker : LinearMap.ker T = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      exact Subtype.ext (hJ v.1 v.2 hv)
    exact V.subtype.comp (Classical.choose (LinearMap.exists_leftInverse_of_injective T hker))
  · exact 0

private lemma leftInvOnComplement_mulVec {p q : ℕ} {A : Matrix (Fin p) (Fin q) ℝ}
    {J : Finset (Fin q)} (hJ : IsIndependentComplement A J) {v : Fin q → ℝ}
    (hv : ∀ j ∈ J, v j = 0) :
    leftInvOnComplement A J (A *ᵥ v) = v := by
  classical
  simp only [leftInvOnComplement, hJ, ↓reduceDIte]
  let V : Submodule ℝ (Fin q → ℝ) :=
    { carrier := {w | ∀ j ∈ J, w j = 0}
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      zero_mem' := fun j _ ↦ rfl
      smul_mem' := fun r _ ha j hj ↦ by simp [ha j hj] }
  let T : V →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun w ↦ A *ᵥ w.1
      map_add' := fun u w ↦ Matrix.mulVec_add A u.1 w.1
      map_smul' := fun r w ↦ Matrix.mulVec_smul A r w.1 }
  have hker : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    exact Subtype.ext (hJ w.1 w.2 hw)
  have hspec := Classical.choose_spec (LinearMap.exists_leftInverse_of_injective T hker)
  have hval := LinearMap.congr_fun hspec ⟨v, hv⟩
  exact congrArg Subtype.val hval

/-- Candidate continuous affine optimal policy associated with active zero-set `J`. -/
private noncomputable def xAffineOfSet {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) (J : Finset (Fin q)) :
    (Fin m → ℝ) →ᴬ[ℝ] (Fin q → ℝ) :=
  (leftInvOnComplement A J).toContinuousLinearMap.toContinuousAffineMap.comp bMap

/-- Critical region in parameter space `Fin m → ℝ` associated with active zero-set `J`. -/
private noncomputable def criticalRegionOfSet {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (c : Fin q → ℝ) (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) (J : Finset (Fin q)) :
    Set (Fin m → ℝ) :=
  {b | ∃ lam : Fin p → ℝ, ((xAffineOfSet A bMap J b, b), lam) ∈ kktPolyhedron A c bMap J}

private lemma isConvexPolyhedron_criticalRegionOfSet {p q m : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (c : Fin q → ℝ) (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) (J : Finset (Fin q)) :
    IsConvexPolyhedron (criticalRegionOfSet A c bMap J) := by
  let fstB : ((Fin m → ℝ) × (Fin p → ℝ)) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin p → ℝ)
  let sndLam : ((Fin m → ℝ) × (Fin p → ℝ)) →L[ℝ] (Fin p → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin p → ℝ)
  let xComp : ((Fin m → ℝ) × (Fin p → ℝ)) →ᴬ[ℝ] (Fin q → ℝ) :=
    (xAffineOfSet A bMap J).comp fstB.toContinuousAffineMap
  let xbMap : ((Fin m → ℝ) × (Fin p → ℝ)) →ᴬ[ℝ] ((Fin q → ℝ) × (Fin m → ℝ)) :=
    xComp.prod fstB.toContinuousAffineMap
  let liftMap : ((Fin m → ℝ) × (Fin p → ℝ)) →ᴬ[ℝ]
      (((Fin q → ℝ) × (Fin m → ℝ)) × (Fin p → ℝ)) :=
    xbMap.prod sndLam.toContinuousAffineMap
  have hset : criticalRegionOfSet A c bMap J =
      {b | ∃ lam : Fin p → ℝ, (b, lam) ∈ liftMap ⁻¹' kktPolyhedron A c bMap J} := by
    ext b
    simp [criticalRegionOfSet, liftMap, xbMap, xComp, fstB, sndLam]
  rw [hset]
  exact ((isConvexPolyhedron_kktPolyhedron A c bMap J).preimage liftMap).exists_pi_right

private lemma isPrimalOptimal_xAffineOfSet_of_mem_criticalRegionOfSet {p q m : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {c : Fin q → ℝ} {bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)}
    {J : Finset (Fin q)} {b : Fin m → ℝ} (hb : b ∈ criticalRegionOfSet A c bMap J) :
    IsPrimalOptimal A (bMap b) c (xAffineOfSet A bMap J b) := by
  obtain ⟨lam, hz⟩ := hb
  exact isPrimalOptimal_of_mem_kktPolyhedron hz

/-- Support-reduction existence of a basic primal optimal solution: whenever
`IsPrimalOptimal A b c x`, there exist an active zero-set `J` with linearly independent
complementary columns, a primal feasible vector `x'`, and a dual feasible multiplier `lam`
satisfying complementary slackness. -/
private lemma exists_basic_optimal_of_isPrimalOptimal {p q : ℕ}
    {A : Matrix (Fin p) (Fin q) ℝ} {b : Fin p → ℝ} {c x : Fin q → ℝ}
    (hx : IsPrimalOptimal A b c x) :
    ∃ (J : Finset (Fin q)) (x' : Fin q → ℝ) (lam : Fin p → ℝ),
      IsIndependentComplement A J ∧
      IsPrimalFeasible A b x' ∧
      IsDualFeasible A c lam ∧
      (∀ j ∈ J, x' j = 0) ∧
      (∀ j ∉ J, (Aᵀ *ᵥ lam) j - c j = 0) := by
  classical
  obtain ⟨lam, hlam, hgap⟩ := exists_isDualFeasible_of_isPrimalOptimal hx
  have hcs := (complementary_slackness_iff hx.isPrimalFeasible hlam).mp hgap.symm
  have hsupp_slack : ∀ j : Fin q, x j ≠ 0 → dualSlack A c lam j = 0 := by
    intro j hxj
    have hmul := hcs j
    rw [mul_eq_zero] at hmul
    exact hmul.resolve_right hxj
  suffices hInd : ∀ (n : ℕ) (y : Fin q → ℝ),
      (Finset.univ.filter fun j ↦ y j ≠ 0).card = n →
      IsPrimalFeasible A b y →
      (∀ j : Fin q, y j ≠ 0 → dualSlack A c lam j = 0) →
      ∃ (J : Finset (Fin q)) (x' : Fin q → ℝ),
        IsIndependentComplement A J ∧
        IsPrimalFeasible A b x' ∧
        (∀ j ∈ J, x' j = 0) ∧
        (∀ j ∉ J, (Aᵀ *ᵥ lam) j - c j = 0) by
    obtain ⟨J, x', hJ, hx', hzero, htight⟩ :=
      hInd (Finset.univ.filter fun j ↦ x j ≠ 0).card x rfl hx.isPrimalFeasible hsupp_slack
    exact ⟨J, x', lam, hJ, hx', hlam, hzero, htight⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hcard hy hslack
    let J₀ : Finset (Fin q) := Finset.univ.filter fun j ↦ y j = 0
    by_cases hJ₀ : IsIndependentComplement A J₀
    · refine ⟨J₀, y, hJ₀, hy, ?_, ?_⟩
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · intro j hj
        have hyj : y j ≠ 0 := by
          intro h0
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
        exact sub_eq_zero.mpr (sub_eq_zero.mp (hslack j hyj)).symm
    · have hexv₀ : ∃ v₀ : Fin q → ℝ, (∀ j ∈ J₀, v₀ j = 0) ∧ A *ᵥ v₀ = 0 ∧ v₀ ≠ 0 := by
        unfold IsIndependentComplement at hJ₀
        push Not at hJ₀
        exact hJ₀
      obtain ⟨v₀, hv₀J, hv₀A, hv₀ne⟩ := hexv₀
      have hexj₀ : ∃ j₀ : Fin q, v₀ j₀ ≠ 0 := Function.ne_iff.mp hv₀ne
      obtain ⟨j₀, hj₀⟩ := hexj₀
      have hexv : ∃ v : Fin q → ℝ,
          (∀ j ∈ J₀, v j = 0) ∧ A *ᵥ v = 0 ∧ ∃ j₁ : Fin q, v j₁ < 0 := by
        rcases lt_or_gt_of_ne hj₀ with hlt | hgt
        · exact ⟨v₀, hv₀J, hv₀A, j₀, hlt⟩
        · refine ⟨-v₀, ?_, ?_, j₀, neg_lt_zero.mpr hgt⟩
          · intro j hj
            simp [hv₀J j hj]
          · rw [Matrix.mulVec_neg, hv₀A, neg_zero]
      obtain ⟨v, hvJ, hvA, j₁, hj₁⟩ := hexv
      let negSet : Finset (Fin q) := Finset.univ.filter fun j ↦ v j < 0
      have hNegNe : negSet.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
      let ratios : Finset ℝ := negSet.image fun j ↦ y j / (-v j)
      have hRatNe : ratios.Nonempty := hNegNe.image _
      let t : ℝ := ratios.min' hRatNe
      have ht_pos : 0 < t := by
        rw [Finset.lt_min'_iff]
        rintro r hr
        rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
        have hvj : v j < 0 := (Finset.mem_filter.mp hj).2
        have hyj_ne : y j ≠ 0 := by
          intro h0
          have hv0 := hvJ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
          linarith
        have hyj_pos : 0 < y j := lt_of_le_of_ne (hy.nonneg j) (Ne.symm hyj_ne)
        exact div_pos hyj_pos (neg_pos.mpr hvj)
      let y' : Fin q → ℝ := y + t • v
      have hy'_feas : IsPrimalFeasible A b y' := by
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy.mulVec_eq, hvA, smul_zero, add_zero]
        · intro j
          simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hvj : v j < 0
          · have hmem : y j / (-v j) ∈ ratios :=
              Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩, rfl⟩
            have hle : t ≤ y j / (-v j) := Finset.min'_le ratios _ hmem
            have hmul : t * (-v j) ≤ y j := (le_div_iff₀ (neg_pos.mpr hvj)).mp hle
            linarith
          · push Not at hvj
            have hmul : 0 ≤ t * v j := mul_nonneg ht_pos.le hvj
            linarith [hy.nonneg j]
      have hy'_zero_of : ∀ j : Fin q, y j = 0 → y' j = 0 := by
        intro j hyj
        have hvj : v j = 0 := hvJ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩)
        simp [y', hyj, hvj]
      have hy'_slack : ∀ j : Fin q, y' j ≠ 0 → dualSlack A c lam j = 0 := by
        intro j hy'j
        apply hslack j
        intro hyj
        exact hy'j (hy'_zero_of j hyj)
      have hsub : (Finset.univ.filter fun j ↦ y' j ≠ 0) ⊂
          (Finset.univ.filter fun j ↦ y j ≠ 0) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro j hj
          have hy'j : y' j ≠ 0 := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hyj ↦ hy'j (hy'_zero_of j hyj)⟩
        · have ht_mem : t ∈ ratios := Finset.min'_mem ratios hRatNe
          rcases Finset.mem_image.mp ht_mem with ⟨j₂, hj₂, htj₂⟩
          have hvj₂ : v j₂ < 0 := (Finset.mem_filter.mp hj₂).2
          have hyj₂_ne : y j₂ ≠ 0 := by
            intro h0
            have hv0 := hvJ j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, h0⟩)
            linarith
          have hy'j₂ : y' j₂ = 0 := by
            simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hdiv : y j₂ = t * (-v j₂) := (div_eq_iff (neg_pos.mpr hvj₂).ne').mp htj₂
            linarith
          intro heq
          have hmem : j₂ ∈ Finset.univ.filter fun j ↦ y' j ≠ 0 := by
            rw [heq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hyj₂_ne⟩
          exact (Finset.mem_filter.mp hmem).2 hy'j₂
      have hlt_card : (Finset.univ.filter fun j ↦ y' j ≠ 0).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      exact ih (Finset.univ.filter fun j ↦ y' j ≠ 0).card hlt_card y' rfl hy'_feas hy'_slack

/-- **Critical regions and piecewise-affine optimal selection** (Borrelli, Bemporad, and Morari,
2017, Theorems 6.2 and 6.5): for any multi-parametric standard-form linear program
`min {c ⬝ᵥ x | A *ᵥ x = bMap b, x ≥ 0}`, there exist finitely many convex polyhedral critical
regions `K : Fin k → Set (Fin m → ℝ)` and continuous affine optimal policies
`xAffine : Fin k → (Fin m → ℝ) →ᴬ[ℝ] (Fin q → ℝ)` such that every `K i` is a
`TauCeti.IsConvexPolyhedron`, `xAffine i b` is primal optimal at `b` for every `b ∈ K i`, and the
union `⋃ i, K i` equals the entire optimal-solvable parameter set
`{b : Fin m → ℝ | ∃ x, IsPrimalOptimal A (bMap b) c x}`. -/
theorem exists_finset_criticalRegions_isPrimalOptimal {p q m : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (c : Fin q → ℝ)
    (bMap : (Fin m → ℝ) →ᴬ[ℝ] (Fin p → ℝ)) :
    ∃ (k : ℕ) (K : Fin k → Set (Fin m → ℝ))
      (xAffine : Fin k → (Fin m → ℝ) →ᴬ[ℝ] (Fin q → ℝ)),
      (∀ i, IsConvexPolyhedron (K i)) ∧
      (∀ i, ∀ b ∈ K i, IsPrimalOptimal A (bMap b) c (xAffine i b)) ∧
      {b : Fin m → ℝ | ∃ x, IsPrimalOptimal A (bMap b) c x} = ⋃ i, K i := by
  classical
  let e := Fintype.equivFin (Finset (Fin q))
  let K : Fin (Fintype.card (Finset (Fin q))) → Set (Fin m → ℝ) := fun i ↦
    criticalRegionOfSet A c bMap (e.symm i)
  let xAffine : Fin (Fintype.card (Finset (Fin q))) → (Fin m → ℝ) →ᴬ[ℝ] (Fin q → ℝ) := fun i ↦
    xAffineOfSet A bMap (e.symm i)
  refine ⟨Fintype.card (Finset (Fin q)), K, xAffine, ?_, ?_, ?_⟩
  · intro i
    exact isConvexPolyhedron_criticalRegionOfSet A c bMap (e.symm i)
  · intro i b hb
    exact isPrimalOptimal_xAffineOfSet_of_mem_criticalRegionOfSet hb
  · ext b
    simp only [mem_ofPred_eq, mem_iUnion, K]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨J, x', lam, hJ, hx', hlam, hzero, htight⟩ :=
        exists_basic_optimal_of_isPrimalOptimal hx
      have hx'_eq : xAffineOfSet A bMap J b = x' := by
        change leftInvOnComplement A J (bMap b) = x'
        rw [← hx'.mulVec_eq]
        exact leftInvOnComplement_mulVec hJ hzero
      refine ⟨e J, lam, ?_⟩
      simp only [Equiv.symm_apply_apply, hx'_eq]
      refine mem_kktPolyhedron_iff.mpr ⟨?_, ?_, ?_, hzero, htight⟩
      · intro r
        exact sub_eq_zero.mpr (congrFun hx'.mulVec_eq r)
      · intro j
        exact neg_nonpos.mpr (hx'.nonneg j)
      · intro j
        exact sub_nonpos.mpr (hlam.le j)
    · rintro ⟨i, hb⟩
      exact ⟨xAffine i b, isPrimalOptimal_xAffineOfSet_of_mem_criticalRegionOfSet hb⟩

end CriticalRegions

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for multi-parametric linear programming on `p = 1`, `q = 2`,
`m = 1`: minimizing `x 0 + 2 * x 1` subject to `x 0 + x 1 = b 0` and `x ≥ 0` has polyhedral
critical region `K = {b : Fin 1 → ℝ | 0 ≤ b 0}` with optimal affine policy `b ↦ ![b 0, 0]`,
attaining optimality at `![3]` while being infeasible at `![-1]`. -/
theorem exists_parametricLP_criticalRegions_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (c : Fin 2 → ℝ)
      (bMap : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ))
      (K : Set (Fin 1 → ℝ)) (xOpt : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ)),
      IsConvexPolyhedron K ∧
      (∀ b ∈ K, IsPrimalOptimal A (bMap b) c (xOpt b)) ∧
      {b : Fin 1 → ℝ | ∃ x, IsPrimalOptimal A (bMap b) c x} = K ∧
      (![3] : Fin 1 → ℝ) ∈ K ∧
      (![-1] : Fin 1 → ℝ) ∉ K := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let c : Fin 2 → ℝ := ![1, 2]
  let bMap : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).toContinuousAffineMap
  let K : Set (Fin 1 → ℝ) := {b : Fin 1 → ℝ | 0 ≤ b 0}
  let xOptLin : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0]
  let xOpt : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) := xOptLin.toContinuousAffineMap
  have hK : IsConvexPolyhedron K := by
    have hset : K = {b : Fin 1 → ℝ | (![-1] : Fin 1 → ℝ) ⬝ᵥ b ≤ 0} := by
      ext b
      simp [K, dotProduct]
    rw [hset]
    exact Convex.isConvexPolyhedron_setOf_dotProduct_le (![-1]) 0
  have hOpt : ∀ b ∈ K, IsPrimalOptimal A (bMap b) c (xOpt b) := by
    intro b hb
    have hb0 : 0 ≤ b 0 := hb
    have hxOpt : xOpt b = ![b 0, 0] := by
      ext j
      fin_cases j <;> simp [xOpt, xOptLin]
    rw [hxOpt]
    refine ⟨⟨funext fun r ↦ ?_, fun j ↦ ?_⟩, fun x' hx' ↦ ?_⟩
    · fin_cases r
      simp [A, bMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp [hb0]
    · have hsum : x' 0 + x' 1 = b 0 := by
        have hr := congrFun hx'.mulVec_eq 0
        simpa [A, bMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr
      have hx1 : 0 ≤ x' 1 := hx'.nonneg 1
      simp only [c, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hEq : {b : Fin 1 → ℝ | ∃ x, IsPrimalOptimal A (bMap b) c x} = K := by
    ext b
    simp only [mem_ofPred_eq]
    refine ⟨?_, fun hb ↦ ⟨xOpt b, hOpt b hb⟩⟩
    rintro ⟨x, hx⟩
    have hsum : x 0 + x 1 = b 0 := by
      have hr := congrFun hx.isPrimalFeasible.mulVec_eq 0
      simpa [A, bMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr
    have hx0 := hx.isPrimalFeasible.nonneg 0
    have hx1 := hx.isPrimalFeasible.nonneg 1
    change 0 ≤ b 0
    linarith
  refine ⟨A, c, bMap, K, xOpt, hK, hOpt, hEq, ?_, ?_⟩
  · change (0 : ℝ) ≤ (![3] : Fin 1 → ℝ) 0
    norm_num
  · change ¬ (0 : ℝ) ≤ (![-1] : Fin 1 → ℝ) 0
    norm_num

/-- Concrete two-region witness for multi-parametric linear programming on `p = 1`, `q = 2`,
`m = 1`: minimizing `x 0` subject to `x 0 - x 1 = b 0` and `x ≥ 0` decomposes `Fin 1 → ℝ`
into two overlapping polyhedral critical regions `K₁ = {b | 0 ≤ b 0}` (policy `b ↦ ![b 0, 0]`)
and `K₂ = {b | b 0 ≤ 0}` (policy `b ↦ ![0, -b 0]`). -/
theorem exists_parametricLP_twoRegion_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (c : Fin 2 → ℝ)
      (bMap : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ))
      (K₁ K₂ : Set (Fin 1 → ℝ)) (xOpt₁ xOpt₂ : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ)),
      IsConvexPolyhedron K₁ ∧
      IsConvexPolyhedron K₂ ∧
      (∀ b ∈ K₁, IsPrimalOptimal A (bMap b) c (xOpt₁ b)) ∧
      (∀ b ∈ K₂, IsPrimalOptimal A (bMap b) c (xOpt₂ b)) ∧
      K₁ ∪ K₂ = Set.univ ∧
      (![2] : Fin 1 → ℝ) ∈ K₁ ∧
      (![-2] : Fin 1 → ℝ) ∈ K₂ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let c : Fin 2 → ℝ := ![1, 0]
  let bMap : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)).toContinuousAffineMap
  let K₁ : Set (Fin 1 → ℝ) := {b : Fin 1 → ℝ | 0 ≤ b 0}
  let K₂ : Set (Fin 1 → ℝ) := {b : Fin 1 → ℝ | b 0 ≤ 0}
  let xOpt₁ : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0]).toContinuousAffineMap
  let xOpt₂ : (Fin 1 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi ![0, -ContinuousLinearMap.proj 0]).toContinuousAffineMap
  have hK₁ : IsConvexPolyhedron K₁ := by
    have hset : K₁ = {b : Fin 1 → ℝ | (![-1] : Fin 1 → ℝ) ⬝ᵥ b ≤ 0} := by
      ext b; simp [K₁, dotProduct]
    rw [hset]
    exact Convex.isConvexPolyhedron_setOf_dotProduct_le (![-1]) 0
  have hK₂ : IsConvexPolyhedron K₂ := by
    have hset : K₂ = {b : Fin 1 → ℝ | (![1] : Fin 1 → ℝ) ⬝ᵥ b ≤ 0} := by
      ext b; simp [K₂, dotProduct]
    rw [hset]
    exact Convex.isConvexPolyhedron_setOf_dotProduct_le (![1]) 0
  have hOpt₁ : ∀ b ∈ K₁, IsPrimalOptimal A (bMap b) c (xOpt₁ b) := by
    intro b hb
    have hb0 : 0 ≤ b 0 := hb
    have hx : xOpt₁ b = ![b 0, 0] := by
      ext j; fin_cases j <;> simp [xOpt₁]
    rw [hx]
    refine ⟨⟨funext fun r ↦ ?_, fun j ↦ ?_⟩, fun x' hx' ↦ ?_⟩
    · fin_cases r
      simp [A, bMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp [hb0]
    · have hsub : x' 0 - x' 1 = b 0 := by
        have hr := congrFun hx'.mulVec_eq 0
        simpa [A, bMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hr
      have hx1 : 0 ≤ x' 1 := hx'.nonneg 1
      simp only [c, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hOpt₂ : ∀ b ∈ K₂, IsPrimalOptimal A (bMap b) c (xOpt₂ b) := by
    intro b hb
    have hb0 : b 0 ≤ 0 := hb
    have hx : xOpt₂ b = ![0, -b 0] := by
      ext j; fin_cases j <;> simp [xOpt₂]
    rw [hx]
    refine ⟨⟨funext fun r ↦ ?_, fun j ↦ ?_⟩, fun x' hx' ↦ ?_⟩
    · fin_cases r
      simp [A, bMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp [hb0]
    · have hx0 : 0 ≤ x' 0 := hx'.nonneg 0
      simp only [c, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hUnion : K₁ ∪ K₂ = Set.univ := by
    ext b
    simp only [mem_union, K₁, K₂, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 (b 0)
  refine ⟨A, c, bMap, K₁, K₂, xOpt₁, xOpt₂, hK₁, hK₂, hOpt₁, hOpt₂, hUnion, ?_, ?_⟩
  · change (0 : ℝ) ≤ (![2] : Fin 1 → ℝ) 0
    norm_num
  · change (![-2] : Fin 1 → ℝ) 0 ≤ (0 : ℝ)
    norm_num

end Witnesses

end LinearProgramming
