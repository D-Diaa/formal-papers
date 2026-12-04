module

public import PaperLib.NumericalAnalysis.FiniteElement.FreudenthalMesh.NodalPatch

import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vertex-Star Support Localization, Unconditional Spanning, and Overlap Energy Bounds

Establishes the ceiling vertex assignment `freudenthalCeilVertex` mapping each degree-$k$
Freudenthal nodal grid point to a simplex vertex containing it, proves vertex-star support
localization for global Lagrange nodal basis functions `freudenthalNodalBasisFun`, defines scalar
and vector vertex-star submodules (`freudenthalScalarCGVertexStarSubmodule`,
`freudenthalScalarCG0VertexStarSubmodule`, `freudenthalCGVecVertexStarSubmodule`, and
`freudenthalCG0VecVertexStarSubmodule`), proves unconditional vertex-star spanning for all
$d \ge 0$, $N \ge 1$, $k \ge 1$, proves almost-everywhere weak derivative localization and
$(d + 1)$-overlap upper energy bounds for Jacobian gradient, symmetric strain, divergence, and
isotropic Hooke--Lamé / augmented grad-div forms, and provides $N = 2, k = 1, d = 2$
non-tautology strictness witnesses.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace FiniteElement

open MeasureTheory MvPolynomial Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Ceiling Vertex Assignment and Vertex-Star Support Localization -/

section CeilingVertex

/-- Coordinatewise ceiling integer vertex index $r \mapsto \lceil z(r) / k \rceil$. -/
def freudenthalCeilVertexIndex {d : ℕ} (k : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun r ↦ ⌈(z r : ℝ) / (k : ℝ)⌉

theorem freudenthalCeilVertexIndex_def {d : ℕ} (k : ℕ) (z : Fin d → ℤ) :
    freudenthalCeilVertexIndex k z = fun r ↦ ⌈(z r : ℝ) / (k : ℝ)⌉ := by rfl

@[simp, grind =] theorem freudenthalCeilVertexIndex_apply {d : ℕ} (k : ℕ) (z : Fin d → ℤ)
    (r : Fin d) : freudenthalCeilVertexIndex k z r = ⌈(z r : ℝ) / (k : ℝ)⌉ := by rfl

/-- Canonical mesh vertex `freudenthalGridPoint d N (freudenthalCeilVertexIndex k z)`. -/
def freudenthalCeilVertex (d N k : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  freudenthalGridPoint d N (freudenthalCeilVertexIndex k z)

theorem freudenthalCeilVertex_def (d N k : ℕ) (z : Fin d → ℤ) :
    freudenthalCeilVertex d N k z =
      freudenthalGridPoint d N (freudenthalCeilVertexIndex k z) := by rfl

@[simp, grind =] theorem freudenthalCeilVertex_apply (d N k : ℕ) (z : Fin d → ℤ) (r : Fin d) :
    freudenthalCeilVertex d N k z r = (⌈(z r : ℝ) / (k : ℝ)⌉ : ℝ) / (N : ℝ) := by
  rw [freudenthalCeilVertex_def, freudenthalGridPoint_apply, freudenthalCeilVertexIndex_apply]

theorem freudenthalCeilVertexIndex_mem_cubeGridFinset {d N k : ℕ} (hk : 1 ≤ k) {z : Fin d → ℤ}
    (hz : z ∈ cubeGridFinset d (k * N)) :
    freudenthalCeilVertexIndex k z ∈ cubeGridFinset d N := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mem_cubeGridFinset_iff] at hz ⊢
  intro r; obtain ⟨h0, hle⟩ := hz r; rw [freudenthalCeilVertexIndex_apply]
  refine ⟨Int.ceil_nonneg (div_nonneg (by exact_mod_cast h0) hkpos.le), Int.ceil_le.mpr ?_⟩
  rw [div_le_iff₀ hkpos]
  exact_mod_cast (by push_cast at hle; linarith : (z r : ℤ) ≤ (N : ℤ) * (k : ℤ))

theorem freudenthalCeilVertex_mem_vertices {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k)
    {z : Fin d → ℤ} (hz : z ∈ cubeGridFinset d (k * N)) :
    freudenthalCeilVertex d N k z ∈ (freudenthalSimplicialComplex d N hN).vertices := by
  rw [vertices_freudenthalSimplicialComplex, freudenthalCeilVertex_def]
  exact ⟨freudenthalCeilVertexIndex k z,
    Finset.mem_coe.mpr (freudenthalCeilVertexIndex_mem_cubeGridFinset hk hz), rfl⟩

/-- **Ceiling-vertex cell membership**: whenever `freudenthalGridPoint d (k * N) z` lies in
`(freudenthalSimplex d N hN b π).closedInterior` (`1 ≤ k`), `freudenthalCeilVertex d N k z` is a
vertex of `(b, π)`. -/
theorem freudenthalCeilVertex_mem_range_freudenthalVertex {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} {z : Fin d → ℤ}
    (hz : freudenthalGridPoint d (k * N) z ∈ (freudenthalSimplex d N hN b π).closedInterior) :
    freudenthalCeilVertex d N k z ∈ Set.range (freudenthalVertex d N b π) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨α, hα⟩ := (mem_closedInterior_freudenthalSimplex_grid_iff hN hk b π z).mp hz
  let s : Fin d → ℤ := fun r ↦ z r - (k : ℤ) * b r
  have hs_anti : Antitone (fun i : Fin d ↦ s (π i)) := fun i j hij ↦ by
    have hzi := congrFun hα (π i); have hzj := congrFun hα (π j)
    rw [freudenthalCellLatticeGrid_apply, Equiv.symm_apply_apply] at hzi hzj
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ : Fin d ↦ (α.1 ℓ : ℤ))
      (s := Finset.univ.filter fun ℓ : Fin d ↦ (j : ℕ) < (ℓ : ℕ))
      (t := Finset.univ.filter fun ℓ : Fin d ↦ (i : ℕ) < (ℓ : ℕ))
      (fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) (Finset.mem_filter.mp hℓ).2⟩)
      (fun _ _ _ ↦ Int.natCast_nonneg _)
    dsimp only [s]; linarith
  have hs0k : ∀ r : Fin d, 0 ≤ s r ∧ s r ≤ (k : ℤ) := fun r ↦ by
    have hzr := congrFun hα r; rw [freudenthalCellLatticeGrid_apply] at hzr
    have htot : (∑ ℓ : Fin d, (α.1 ℓ : ℤ)) + (MvPolynomial.barycentricSlack α : ℤ) =
        (k : ℤ) := by exact_mod_cast MvPolynomial.sum_add_barycentricSlack α
    have hsub : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ (π.symm r : ℕ) < (ℓ : ℕ)),
        (α.1 ℓ : ℤ)) ≤ ∑ ℓ : Fin d, (α.1 ℓ : ℤ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Int.natCast_nonneg _
    have hnonneg : 0 ≤ (MvPolynomial.barycentricSlack α : ℤ) +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d ↦ (π.symm r : ℕ) < (ℓ : ℕ)), (α.1 ℓ : ℤ) :=
      add_nonneg (Int.natCast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _)
    dsimp only [s]; omega
  let m_set : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < s (π i)
  let m : Fin (d + 1) := ⟨m_set.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ m_set)⟩
  refine ⟨m, ?_⟩
  rw [freudenthalVertex_def, freudenthalCeilVertex_def]; congr 1; ext r
  rw [kuhnVertex_apply, freudenthalCeilVertexIndex_apply]
  have hceil : ⌈(z r : ℝ) / (k : ℝ)⌉ = b r + ⌈(s r : ℝ) / (k : ℝ)⌉ := by
    have hz_eq : (z r : ℝ) / (k : ℝ) = (s r : ℝ) / (k : ℝ) + (b r : ℝ) := by
      simp only [s]; push_cast; field_simp [hkpos.ne']; ring
    rw [hz_eq, Int.ceil_add_intCast, add_comm]
  rw [hceil]; congr 1
  have h_down : ∀ i : Fin d, i ∈ m_set ↔ (i : ℕ) < m_set.card := fun i ↦ by
    have hsub : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < (i : ℕ)).card = (i : ℕ) := by
      let e : {j : Fin d // (j : ℕ) < (i : ℕ)} ≃ Fin (i : ℕ) :=
        { toFun := fun j ↦ ⟨j.1.1, j.2⟩
          invFun := fun a ↦ ⟨⟨a.1, lt_trans a.2 i.isLt⟩, a.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      simpa [Fintype.card_subtype] using Fintype.card_congr e
    constructor
    · intro hi
      have hsub_set : Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < (i : ℕ)) ⊆ m_set :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le
          (Finset.mem_filter.mp hi).2 (hs_anti (Fin.le_of_lt (Finset.mem_filter.mp hj).2))⟩
      have hlt := (Finset.ssubset_iff_of_subset hsub_set).mpr ⟨i, hi, by simp⟩
      have hlt_card := Finset.card_lt_card hlt; rwa [hsub] at hlt_card
    · intro hi_lt; by_contra hi_not
      have hm_sub : m_set ⊆ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < (i : ℕ)) := by
        intro j hj; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra! hij
        have hle := hs_anti (Fin.le_iff_val_le_val.mpr hij)
        dsimp only at hle
        have hji := (Finset.mem_filter.mp hj).2
        have hi0 : ¬ 0 < s (π i) :=
          fun hpos ↦ hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
        omega
      have hcard := Finset.card_le_card hm_sub; rw [hsub] at hcard; omega
  have hiff : 0 < s r ↔ (π.symm r : ℕ) < (m : ℕ) := by
    simpa [m_set, m, Equiv.apply_symm_apply] using h_down (π.symm r)
  by_cases hspos : 0 < s r
  · split_ifs with h
    · symm; rw [Int.ceil_eq_iff]; push_cast
      exact ⟨by linarith [div_pos (Int.cast_pos.mpr hspos) hkpos],
        (div_le_one hkpos).mpr (by exact_mod_cast (hs0k r).2)⟩
    · exact False.elim (h (hiff.mp hspos))
  · have hs0 : s r = 0 := le_antisymm (not_lt.mp hspos) (hs0k r).1
    split_ifs with h
    · exact False.elim (hspos (hiff.mpr h))
    · rw [hs0, Int.cast_zero, zero_div, Int.ceil_zero]

/-- **Vertex-star support localization**: for `x ∈ unitCubeClosed d`, if
`x ∉ (freudenthalSimplicialComplex d N hN).vertexStar (freudenthalCeilVertex d N k z)`, then
`freudenthalNodalBasisFun d N hN hk z x = 0`. -/
theorem freudenthalNodalBasisFun_eq_zero_of_not_mem_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) (z : Fin d → ℤ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCubeClosed d)
    (hnot : x ∉ (freudenthalSimplicialComplex d N hN).vertexStar
      (freudenthalCeilVertex d N k z)) :
    freudenthalNodalBasisFun d N hN hk z x = 0 := by
  have hxc := hx; rw [← iUnion_closedInterior_freudenthalSimplex d N hN] at hxc
  obtain ⟨b, hb, hxc⟩ := mem_iUnion₂.mp hxc; obtain ⟨π, hx_cell⟩ := mem_iUnion.mp hxc
  have hz_not : freudenthalGridPoint d (k * N) z ∉
      (freudenthalSimplex d N hN b π).closedInterior := fun hmem ↦ by
    have hν := freudenthalCeilVertex_mem_range_freudenthalVertex hN hk hmem
    rw [vertexStar_freudenthalSimplicialComplex_eq_biUnion_closedInterior] at hnot
    exact hnot (mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr ⟨π, hν, hx_cell⟩⟩)
  exact freudenthalNodalBasisFun_eq_zero_of_notMem_cell hN hk hb π z hx_cell hz_not

end CeilingVertex

/-! ### 2. Vertex-Star Submodules and Unconditional Spanning ($k \ge 1$) -/

section VertexStarSubmodules

/-- Continuous representative map `freudenthalScalarCG0Submodule →ₗ[ℝ] C(unitCubeClosed d, ℝ)`. -/
def freudenthalScalarCG0Rep (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ↥(freudenthalScalarCG0Submodule d N hN k) →ₗ[ℝ] C(unitCubeClosed d, ℝ) :=
  (freudenthalScalarCGRep d N hN k).comp (freudenthalScalarCG0ToCG d N hN k)

@[grind =] theorem freudenthalScalarCG0Rep_apply (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (u : ↥(freudenthalScalarCG0Submodule d N hN k)) (x : unitCubeClosed d) :
    freudenthalScalarCG0Rep d N hN k u x =
      freudenthalScalarCGRep d N hN k ⟨(u.1 : W1p volume (unitCubeOpens d) 2),
        coe_mem_freudenthalScalarCGSubmodule u.2⟩ x := by
  have heq : freudenthalScalarCG0ToCG d N hN k u =
      ⟨(u.1 : W1p volume (unitCubeOpens d) 2), coe_mem_freudenthalScalarCGSubmodule u.2⟩ :=
    Subtype.ext (freudenthalScalarCG0ToCG_apply d N hN k u)
  exact congrArg (fun w ↦ freudenthalScalarCGRep d N hN k w x) heq

private def vecCG0ToCG (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ↥(freudenthalCG0VecSubmodule d N hN k) →ₗ[ℝ] ↥(freudenthalCGVecSubmodule d N hN k) where
  toFun u := ⟨sobolevH10VecInclL u.1, sobolevH10VecInclL_mem_freudenthalCGVecSubmodule u.2⟩
  map_add' u₁ u₂ := Subtype.ext (map_add sobolevH10VecInclL u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (map_smul sobolevH10VecInclL c u.1)

/-- Continuous representative map `freudenthalCG0VecSubmodule →ₗ[ℝ] C(unitCubeClosed d, ℝ^d)`. -/
def freudenthalCG0VecRep (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    ↥(freudenthalCG0VecSubmodule d N hN k) →ₗ[ℝ]
      C(unitCubeClosed d, EuclideanSpace ℝ (Fin d)) :=
  (freudenthalCGVecRep d N hN k).comp (vecCG0ToCG d N hN k)

@[simp, grind =] theorem freudenthalCG0VecRep_apply (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (u : ↥(freudenthalCG0VecSubmodule d N hN k)) (x : unitCubeClosed d) :
    freudenthalCG0VecRep d N hN k u x =
      freudenthalCGVecRep d N hN k ⟨sobolevH10VecInclL u.1,
        sobolevH10VecInclL_mem_freudenthalCGVecSubmodule u.2⟩ x := by rfl

/-- Scalar $CG_k$ vertex-star submodule of functions supported in `vertexStar ν`. -/
def freudenthalScalarCGVertexStarSubmodule (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (ν : EuclideanSpace ℝ (Fin d)) : Submodule ℝ ↥(freudenthalScalarCGSubmodule d N hN k) where
  carrier := {u | ∀ x : unitCubeClosed d,
    x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
      freudenthalScalarCGRep d N hN k u x = 0}
  zero_mem' x _ := by rw [map_zero, ContinuousMap.zero_apply]
  add_mem' hu hv x hx := by rw [map_add, ContinuousMap.add_apply, hu x hx, hv x hx, add_zero]
  smul_mem' c u hu x hx := by rw [map_smul, ContinuousMap.smul_apply, hu x hx, smul_zero]

@[simp, grind =] theorem mem_freudenthalScalarCGVertexStarSubmodule_iff {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalScalarCGSubmodule d N hN k)} :
    u ∈ freudenthalScalarCGVertexStarSubmodule d N hN k ν ↔
      ∀ x : unitCubeClosed d, x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
        freudenthalScalarCGRep d N hN k u x = 0 := by rfl

/-- Scalar $CG_{k,0}$ vertex-star submodule of functions supported in `vertexStar ν`. -/
def freudenthalScalarCG0VertexStarSubmodule (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (ν : EuclideanSpace ℝ (Fin d)) : Submodule ℝ ↥(freudenthalScalarCG0Submodule d N hN k) where
  carrier := {u | ∀ x : unitCubeClosed d,
    x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
      freudenthalScalarCG0Rep d N hN k u x = 0}
  zero_mem' x _ :=
    (ContinuousMap.congr_fun (map_zero (freudenthalScalarCG0Rep d N hN k)) x).trans
      (ContinuousMap.zero_apply x)
  add_mem' {u v} hu hv x hx :=
    (ContinuousMap.congr_fun ((freudenthalScalarCG0Rep d N hN k).map_add u v) x).trans
      ((ContinuousMap.add_apply _ _ x).trans
        ((congrArg₂ (· + ·) (hu x hx) (hv x hx)).trans (add_zero 0)))
  smul_mem' c {u} hu x hx :=
    (ContinuousMap.congr_fun ((freudenthalScalarCG0Rep d N hN k).map_smul c u) x).trans
      ((ContinuousMap.smul_apply _ _ x).trans
        ((congrArg (c • ·) (hu x hx)).trans (smul_zero c)))

@[simp, grind =] theorem mem_freudenthalScalarCG0VertexStarSubmodule_iff {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalScalarCG0Submodule d N hN k)} :
    u ∈ freudenthalScalarCG0VertexStarSubmodule d N hN k ν ↔
      ∀ x : unitCubeClosed d, x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
        freudenthalScalarCG0Rep d N hN k u x = 0 := by rfl

/-- Vector $[CG_k]^d$ vertex-star submodule of fields supported in `vertexStar ν`. -/
def freudenthalCGVecVertexStarSubmodule (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (ν : EuclideanSpace ℝ (Fin d)) : Submodule ℝ ↥(freudenthalCGVecSubmodule d N hN k) where
  carrier := {u | ∀ x : unitCubeClosed d,
    x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
      freudenthalCGVecRep d N hN k u x = 0}
  zero_mem' x _ := by rw [map_zero, ContinuousMap.zero_apply]
  add_mem' hu hv x hx := by rw [map_add, ContinuousMap.add_apply, hu x hx, hv x hx, add_zero]
  smul_mem' c u hu x hx := by rw [map_smul, ContinuousMap.smul_apply, hu x hx, smul_zero]

@[simp, grind =] theorem mem_freudenthalCGVecVertexStarSubmodule_iff {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalCGVecSubmodule d N hN k)} :
    u ∈ freudenthalCGVecVertexStarSubmodule d N hN k ν ↔
      ∀ x : unitCubeClosed d, x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
        freudenthalCGVecRep d N hN k u x = 0 := by rfl

theorem mem_freudenthalCGVecVertexStarSubmodule_iff_forall {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalCGVecSubmodule d N hN k)} :
    u ∈ freudenthalCGVecVertexStarSubmodule d N hN k ν ↔
      ∀ r : Fin d, (⟨u.1 r, mem_freudenthalCGVecSubmodule_iff.mp u.2 r⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k)) ∈
        freudenthalScalarCGVertexStarSubmodule d N hN k ν := by
  simp only [mem_freudenthalCGVecVertexStarSubmodule_iff,
    mem_freudenthalScalarCGVertexStarSubmodule_iff]
  exact ⟨fun h r x hx ↦ by
      simpa [freudenthalCGVecRep_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (h x hx),
    fun h x hx ↦ PiLp.ext fun r ↦ by simpa [freudenthalCGVecRep_apply] using h r x hx⟩

/-- Vector $[CG_{k,0}]^d$ vertex-star submodule of fields supported in `vertexStar ν`. -/
def freudenthalCG0VecVertexStarSubmodule (d N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (ν : EuclideanSpace ℝ (Fin d)) : Submodule ℝ ↥(freudenthalCG0VecSubmodule d N hN k) where
  carrier := {u | ∀ x : unitCubeClosed d,
    x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
      freudenthalCG0VecRep d N hN k u x = 0}
  zero_mem' x _ :=
    (ContinuousMap.congr_fun (map_zero (freudenthalCG0VecRep d N hN k)) x).trans
      (ContinuousMap.zero_apply x)
  add_mem' {u v} hu hv x hx :=
    (ContinuousMap.congr_fun ((freudenthalCG0VecRep d N hN k).map_add u v) x).trans
      ((ContinuousMap.add_apply _ _ x).trans
        ((congrArg₂ (· + ·) (hu x hx) (hv x hx)).trans (add_zero 0)))
  smul_mem' c {u} hu x hx :=
    (ContinuousMap.congr_fun ((freudenthalCG0VecRep d N hN k).map_smul c u) x).trans
      ((ContinuousMap.smul_apply _ _ x).trans
        ((congrArg (c • ·) (hu x hx)).trans (smul_zero c)))

@[simp, grind =] theorem mem_freudenthalCG0VecVertexStarSubmodule_iff {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalCG0VecSubmodule d N hN k)} :
    u ∈ freudenthalCG0VecVertexStarSubmodule d N hN k ν ↔
      ∀ x : unitCubeClosed d, x.1 ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
        freudenthalCG0VecRep d N hN k u x = 0 := by rfl

theorem mem_freudenthalCG0VecVertexStarSubmodule_iff_forall {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalCG0VecSubmodule d N hN k)} :
    u ∈ freudenthalCG0VecVertexStarSubmodule d N hN k ν ↔
      ∀ r : Fin d, (⟨u.1 r, mem_freudenthalCG0VecSubmodule_iff.mp u.2 r⟩ :
        ↥(freudenthalScalarCG0Submodule d N hN k)) ∈
        freudenthalScalarCG0VertexStarSubmodule d N hN k ν := by
  have hcomp : ∀ r : Fin d,
      (⟨sobolevH10VecInclL u.1 r, mem_freudenthalCGVecSubmodule_iff.mp
        (sobolevH10VecInclL_mem_freudenthalCGVecSubmodule u.2) r⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k)) =
      ⟨(u.1 r : W1p volume (unitCubeOpens d) 2),
        coe_mem_freudenthalScalarCGSubmodule (mem_freudenthalCG0VecSubmodule_iff.mp u.2 r)⟩ :=
    fun r ↦ Subtype.ext (sobolevH10VecInclL_apply u.1 r)
  have hcoord : ∀ (x : unitCubeClosed d) (r : Fin d),
      freudenthalCG0VecRep d N hN k u x r =
        freudenthalScalarCG0Rep d N hN k
          ⟨u.1 r, mem_freudenthalCG0VecSubmodule_iff.mp u.2 r⟩ x := fun x r ↦
    (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r)
      (freudenthalCG0VecRep_apply d N hN k u x)).trans
      ((freudenthalCGVecRep_apply d N hN k _ x r).trans
        ((congrArg (fun w ↦ freudenthalScalarCGRep d N hN k w x) (hcomp r)).trans
          (freudenthalScalarCG0Rep_apply d N hN k
            ⟨u.1 r, mem_freudenthalCG0VecSubmodule_iff.mp u.2 r⟩ x).symm))
  refine ⟨fun h r x hx ↦ ?_, fun h x hx ↦ PiLp.ext fun r ↦ ?_⟩
  · have hz : (0 : EuclideanSpace ℝ (Fin d)) r = 0 := by simp
    exact (hcoord x r).symm.trans
      ((congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (h x hx)).trans hz)
  · have hz : (0 : EuclideanSpace ℝ (Fin d)) r = 0 := by simp
    exact (hcoord x r).trans ((h r x hx).trans hz.symm)

theorem freudenthalNodalBasisW1p_mem_vertexStarSubmodule (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) (z : Fin d → ℤ) :
    (⟨freudenthalNodalBasisW1p d N hN hk z, freudenthalNodalBasisW1p_mem d N hN hk z⟩ :
      ↥(freudenthalScalarCGSubmodule d N hN k)) ∈
      freudenthalScalarCGVertexStarSubmodule d N hN k (freudenthalCeilVertex d N k z) := by
  intro ⟨x, hx⟩ hnot; rw [freudenthalScalarCGRep_freudenthalNodalBasisW1p]
  exact freudenthalNodalBasisFun_eq_zero_of_not_mem_vertexStar hN hk z hx hnot

theorem freudenthalNodalBasisW1p0_mem_vertexStarSubmodule (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) {z : Fin d → ℤ} (hz : z ∈ cubeInteriorGridFinset d (k * N)) :
    (⟨freudenthalNodalBasisW1p0 d N hN hk hz, freudenthalNodalBasisW1p0_mem d N hN hk hz⟩ :
      ↥(freudenthalScalarCG0Submodule d N hN k)) ∈
      freudenthalScalarCG0VertexStarSubmodule d N hN k (freudenthalCeilVertex d N k z) := by
  intro ⟨x, hx⟩ hnot
  have heq : freudenthalScalarCG0Rep d N hN k
      ⟨freudenthalNodalBasisW1p0 d N hN hk hz, freudenthalNodalBasisW1p0_mem d N hN hk hz⟩
      ⟨x, hx⟩ = freudenthalNodalBasisFun d N hN hk z x :=
    (freudenthalScalarCG0Rep_apply d N hN k _ ⟨x, hx⟩).trans <|
      (congrArg (fun w ↦ freudenthalScalarCGRep d N hN k w ⟨x, hx⟩)
        (Subtype.ext (coe_freudenthalNodalBasisW1p0 d N hN hk hz))).trans
        (freudenthalScalarCGRep_freudenthalNodalBasisW1p d N hN hk z ⟨x, hx⟩)
  exact heq.trans (freudenthalNodalBasisFun_eq_zero_of_not_mem_vertexStar hN hk z hx hnot)

/-- **Unconditional scalar $CG_k$ vertex-star spanning** for all `d`, `1 ≤ N`, `1 ≤ k`. -/
theorem iSup_freudenthalScalarCGVertexStarSubmodule_eq_top (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) :
    ⨆ ν ∈ cubeGridFinset d N,
      freudenthalScalarCGVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hsum : u = ∑ z : ↥(cubeGridFinset d (k * N)),
      freudenthalScalarCGRep d N hN k u
        ⟨freudenthalGridPoint d (k * N) z.1,
          (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
            (mem_cubeGridFinset_iff.mp z.2)⟩ •
        ⟨freudenthalNodalBasisW1p d N hN hk z.1, freudenthalNodalBasisW1p_mem d N hN hk z.1⟩ :=
    Subtype.ext (by
      rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul]
      exact eq_sum_freudenthalNodalBasisW1p hN hk u)
  rw [hsum]; refine Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (freudenthalCeilVertexIndex k z.1)
    (Submodule.mem_iSup_of_mem (freudenthalCeilVertexIndex_mem_cubeGridFinset hk z.2)
      (freudenthalNodalBasisW1p_mem_vertexStarSubmodule d N hN hk z.1))

/-- **Unconditional scalar $CG_{k,0}$ vertex-star spanning** for all `d`, `1 ≤ N`, `1 ≤ k`. -/
theorem iSup_freudenthalScalarCG0VertexStarSubmodule_eq_top (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) :
    ⨆ ν ∈ cubeGridFinset d N,
      freudenthalScalarCG0VertexStarSubmodule d N hN k (freudenthalGridPoint d N ν) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hsum : u = ∑ z : ↥(cubeInteriorGridFinset d (k * N)),
      freudenthalScalarCGRep d N hN k
        ⟨(u.1 : W1p volume (unitCubeOpens d) 2), coe_mem_freudenthalScalarCGSubmodule u.2⟩
        ⟨freudenthalGridPoint d (k * N) z.1,
          (freudenthalGridPoint_mem_unitCubeClosed_iff (Nat.mul_pos hk hN)).mpr
            (mem_cubeGridFinset_iff.mp
              (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2))⟩ •
        ⟨freudenthalNodalBasisW1p0 d N hN hk z.2, freudenthalNodalBasisW1p0_mem d N hN hk z.2⟩ :=
    Subtype.ext (by
      rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul]
      exact eq_sum_freudenthalNodalBasisW1p0 hN hk u)
  rw [hsum]; refine Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (freudenthalCeilVertexIndex k z.1)
    (Submodule.mem_iSup_of_mem (freudenthalCeilVertexIndex_mem_cubeGridFinset hk
        (cubeInteriorGridFinset_subset_cubeGridFinset d (k * N) z.2))
      (freudenthalNodalBasisW1p0_mem_vertexStarSubmodule d N hN hk z.2))

private def scalarCGToVecSingle (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (r : Fin d) :
    ↥(freudenthalScalarCGSubmodule d N hN k) →ₗ[ℝ] ↥(freudenthalCGVecSubmodule d N hN k) where
  toFun u := ⟨WithLp.toLp 2 (fun s ↦ if s = r then u.1 else 0),
    mem_freudenthalCGVecSubmodule_iff.mpr fun s ↦ by
      change (if s = r then u.1 else 0) ∈ _; split_ifs; exacts [u.2, Submodule.zero_mem _]⟩
  map_add' _ _ := Subtype.ext <| PiLp.ext fun s ↦ by by_cases h : s = r <;> simp [h]
  map_smul' _ _ := Subtype.ext <| PiLp.ext fun s ↦ by by_cases h : s = r <;> simp [h]

private def scalarCG0ToVecSingle (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (r : Fin d) :
    ↥(freudenthalScalarCG0Submodule d N hN k) →ₗ[ℝ] ↥(freudenthalCG0VecSubmodule d N hN k) where
  toFun u := ⟨WithLp.toLp 2 (fun s ↦ if s = r then u.1 else 0),
    mem_freudenthalCG0VecSubmodule_iff.mpr fun s ↦ by
      change (if s = r then u.1 else 0) ∈ _; split_ifs; exacts [u.2, Submodule.zero_mem _]⟩
  map_add' _ _ := Subtype.ext <| PiLp.ext fun s ↦ by by_cases h : s = r <;> simp [h]
  map_smul' _ _ := Subtype.ext <| PiLp.ext fun s ↦ by by_cases h : s = r <;> simp [h]

private def cg0VecCoordEval (d N : ℕ) (hN : 1 ≤ N) (k : ℕ) (s : Fin d) :
    ↥(freudenthalCG0VecSubmodule d N hN k) →ₗ[ℝ] W1p0 volume (unitCubeOpens d) 2 where
  toFun v := v.1 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma scalarCGToVecSingle_mem_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} (r : Fin d) {w : ↥(freudenthalScalarCGSubmodule d N hN k)}
    (hw : w ∈ freudenthalScalarCGVertexStarSubmodule d N hN k ν) :
    scalarCGToVecSingle d N hN k r w ∈ freudenthalCGVecVertexStarSubmodule d N hN k ν := by
  rw [mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN]
  intro s x hx; by_cases hsr : s = r
  · subst hsr
    have hcomp : (⟨(scalarCGToVecSingle d N hN k s w).1 s,
        mem_freudenthalCGVecSubmodule_iff.mp (scalarCGToVecSingle d N hN k s w).2 s⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k)) = w := by
      apply Subtype.ext; dsimp only [scalarCGToVecSingle, LinearMap.coe_mk, AddHom.coe_mk]; simp
    rw [hcomp]; exact hw x hx
  · have hcomp : (⟨(scalarCGToVecSingle d N hN k r w).1 s,
        mem_freudenthalCGVecSubmodule_iff.mp (scalarCGToVecSingle d N hN k r w).2 s⟩ :
        ↥(freudenthalScalarCGSubmodule d N hN k)) = 0 := by
      apply Subtype.ext; dsimp only [scalarCGToVecSingle, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hsr]
    rw [hcomp, map_zero, ContinuousMap.zero_apply]

private lemma scalarCG0ToVecSingle_mem_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} (r : Fin d) {w : ↥(freudenthalScalarCG0Submodule d N hN k)}
    (hw : w ∈ freudenthalScalarCG0VertexStarSubmodule d N hN k ν) :
    scalarCG0ToVecSingle d N hN k r w ∈ freudenthalCG0VecVertexStarSubmodule d N hN k ν := by
  rw [mem_freudenthalCG0VecVertexStarSubmodule_iff_forall hN]
  intro s x hx; by_cases hsr : s = r
  · subst hsr
    have hcomp : (⟨(scalarCG0ToVecSingle d N hN k s w).1 s,
        mem_freudenthalCG0VecSubmodule_iff.mp (scalarCG0ToVecSingle d N hN k s w).2 s⟩ :
        ↥(freudenthalScalarCG0Submodule d N hN k)) = w := by
      apply Subtype.ext; dsimp only [scalarCG0ToVecSingle, LinearMap.coe_mk, AddHom.coe_mk]; simp
    rw [hcomp]; exact hw x hx
  · have hcomp : (⟨(scalarCG0ToVecSingle d N hN k r w).1 s,
        mem_freudenthalCG0VecSubmodule_iff.mp (scalarCG0ToVecSingle d N hN k r w).2 s⟩ :
        ↥(freudenthalScalarCG0Submodule d N hN k)) = 0 := by
      apply Subtype.ext; dsimp only [scalarCG0ToVecSingle, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hsr]
    rw [hcomp, map_zero, ContinuousMap.zero_apply]

/-- **Unconditional vector $[CG_k]^d$ vertex-star spanning** for all `d`, `1 ≤ N`, `1 ≤ k`. -/
theorem iSup_freudenthalCGVecVertexStarSubmodule_eq_top (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) :
    ⨆ ν ∈ cubeGridFinset d N,
      freudenthalCGVecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hu_sum : u = ∑ r : Fin d, scalarCGToVecSingle d N hN k r
      ⟨u.1 r, mem_freudenthalCGVecSubmodule_iff.mp u.2 r⟩ := Subtype.ext <| PiLp.ext fun s ↦ by
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp [scalarCGToVecSingle]
  rw [hu_sum]; refine Submodule.sum_mem _ fun r _ ↦ ?_
  have hle : (⨆ ν ∈ cubeGridFinset d N,
      freudenthalScalarCGVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν)) ≤
      Submodule.comap (scalarCGToVecSingle d N hN k r) (⨆ ν ∈ cubeGridFinset d N,
        freudenthalCGVecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν)) :=
    iSup₂_le fun ν hν w hw ↦ Submodule.mem_iSup_of_mem ν
      (Submodule.mem_iSup_of_mem hν (scalarCGToVecSingle_mem_vertexStar hN r hw))
  exact hle (by rw [iSup_freudenthalScalarCGVertexStarSubmodule_eq_top d N hN hk]; trivial)

/-- **Unconditional vector $[CG_{k,0}]^d$ vertex-star spanning** for all `d`, `1 ≤ N`, `1 ≤ k`. -/
theorem iSup_freudenthalCG0VecVertexStarSubmodule_eq_top (d N : ℕ) (hN : 1 ≤ N) {k : ℕ}
    (hk : 1 ≤ k) :
    ⨆ ν ∈ cubeGridFinset d N,
      freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν) = ⊤ := by
  refine eq_top_iff.mpr fun u _ ↦ ?_
  have hu_sum : u = ∑ r : Fin d, scalarCG0ToVecSingle d N hN k r
      ⟨u.1 r, mem_freudenthalCG0VecSubmodule_iff.mp u.2 r⟩ := by
    refine Subtype.ext (PiLp.ext fun s ↦ ?_)
    have hmap := map_sum (cg0VecCoordEval d N hN k s)
      (fun r : Fin d ↦ scalarCG0ToVecSingle d N hN k r
        ⟨u.1 r, mem_freudenthalCG0VecSubmodule_iff.mp u.2 r⟩) Finset.univ
    have hsum : (∑ r : Fin d, cg0VecCoordEval d N hN k s (scalarCG0ToVecSingle d N hN k r
        ⟨u.1 r, mem_freudenthalCG0VecSubmodule_iff.mp u.2 r⟩)) = u.1 s := by
      refine (Finset.sum_eq_single s (fun r _ hr ↦ ?_) (fun h ↦ (h (Finset.mem_univ s)).elim)).trans
        (by change (if s = s then u.1 s else 0) = u.1 s; simp)
      change (if s = r then u.1 r else 0) = 0
      simp [hr.symm]
    exact (hmap.trans hsum).symm
  rw [hu_sum]; refine Submodule.sum_mem _ fun r _ ↦ ?_
  have hle : (⨆ ν ∈ cubeGridFinset d N,
      freudenthalScalarCG0VertexStarSubmodule d N hN k (freudenthalGridPoint d N ν)) ≤
      Submodule.comap (scalarCG0ToVecSingle d N hN k r) (⨆ ν ∈ cubeGridFinset d N,
        freudenthalCG0VecVertexStarSubmodule d N hN k (freudenthalGridPoint d N ν)) :=
    iSup₂_le fun ν hν w hw ↦ Submodule.mem_iSup_of_mem ν
      (Submodule.mem_iSup_of_mem hν (scalarCG0ToVecSingle_mem_vertexStar hN r hw))
  exact hle ((Submodule.eq_top_iff'.mp
    (iSup_freudenthalScalarCG0VertexStarSubmodule_eq_top d N hN hk)) _)

end VertexStarSubmodules

/-! ### 3. Almost-Everywhere Derivative Localization, $(d + 1)$-Overlap Bounds, and Witnesses -/

section OverlapEnergyBounds

theorem ae_value_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalScalarCGSubmodule d N hN k)}
    (hu : u ∈ freudenthalScalarCGVertexStarSubmodule d N hN k ν) :
    ∀ᵐ x ∂volume.restrict (unitCubeOpen d),
      x ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν → W1p.value u.1 x = 0 := by
  obtain ⟨f, hf1, hf2⟩ := mem_freudenthalScalarCGSubmodule_iff.mp u.2
  filter_upwards [hf2, ae_restrict_mem (isOpen_unitCubeOpen d).measurableSet]
    with x hfx hx_open hnot
  have hrep := freudenthalScalarCGRep_apply_of_ae_eq u hf1.continuousOn hf2
    ⟨x, unitCubeOpen_subset_unitCubeClosed d hx_open⟩
  rw [hfx, ← hrep]
  exact (mem_freudenthalScalarCGVertexStarSubmodule_iff hN).mp hu _ hnot

theorem ae_gradient_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule {d N : ℕ} (hN : 1 ≤ N)
    {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)} {u : ↥(freudenthalScalarCGSubmodule d N hN k)}
    (hu : u ∈ freudenthalScalarCGVertexStarSubmodule d N hN k ν) :
    ∀ᵐ x ∂volume.restrict (unitCubeOpen d),
      x ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν → W1p.gradient u.1 x = 0 :=
  TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed
    (isClosed_vertexStar_freudenthalSimplicialComplex d N hN ν)
    (ae_value_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN hu)

theorem ae_w1pPartialDerivL_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule {d N : ℕ}
    (hN : 1 ≤ N) {k : ℕ} {ν : EuclideanSpace ℝ (Fin d)}
    {u : ↥(freudenthalScalarCGSubmodule d N hN k)}
    (hu : u ∈ freudenthalScalarCGVertexStarSubmodule d N hN k ν) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (unitCubeOpen d),
      x ∉ (freudenthalSimplicialComplex d N hN).vertexStar ν →
        w1pPartialDerivL i u.1 x = 0 := by
  filter_upwards [w1pPartialDerivL_apply_ae i u.1,
    ae_gradient_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN hu] with x hdx hgx hnot
  rw [hdx, hgx hnot, inner_zero_left]

/-- **General $L^2((0, 1)^d)$ $(d + 1)$-overlap stability**. -/
theorem norm_sum_lp_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (q : ι → Lp ℝ 2 (volume.restrict (unitCubeOpen d)))
    (hsupp : ∀ i, ∀ᵐ x ∂volume.restrict (unitCubeOpen d),
      x ∉ (freudenthalSimplicialComplex d N hN).vertexStar (v i) → q i x = 0) :
    ‖∑ i, q i‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * ∑ i, ‖q i‖ ^ 2 := by
  let S := unitCubeOpen d
  have hS : MeasurableSet S := (isOpen_unitCubeOpen d).measurableSet
  let T : ι → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ S ∩ (freudenthalSimplicialComplex d N hN).vertexStar (v i)
  have hT : ∀ i, MeasurableSet (T i) := fun i ↦
    hS.inter (isClosed_vertexStar_freudenthalSimplicialComplex d N hN (v i)).measurableSet
  let g : ι → EuclideanSpace ℝ (Fin d) → ℝ := fun i ↦ (T i).indicator (q i)
  have hg : ∀ i, MemLp (g i) 2 volume := fun i ↦ by
    refine (memLp_indicator_iff_restrict (hT i).nullMeasurableSet).mpr ?_
    rw [show volume.restrict (T i) = (volume.restrict S).restrict (T i) by
      rw [Measure.restrict_restrict (hT i), Set.inter_eq_left.mpr Set.inter_subset_left]]
    exact (Lp.memLp (q i)).restrict (T i)
  have hgsupp : ∀ i x, x ∉ (freudenthalSimplicialComplex d N hN).vertexStar (v i) → g i x = 0 :=
    fun i x hnot ↦ Set.indicator_of_notMem (s := T i) (fun hx ↦ hnot hx.2) _
  have hbound := integral_norm_sum_sq_le_of_support_subset_vertexStar hN hvinj hv g hg hgsupp
  have hnorm_i : ∀ i, ∫ x, ‖g i x‖ ^ 2 = ‖q i‖ ^ 2 := fun i ↦ by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp only [g, Set.indicator_of_notMem (s := T i) (fun hxt ↦ hx hxt.1), norm_zero, sq,
        mul_zero],
      ← Lp.integral_norm_sq_eq_norm_sq (q i)]
    refine integral_congr_ae ?_
    filter_upwards [hsupp i, ae_restrict_mem hS] with x hqx hxS
    by_cases hxv : x ∈ (freudenthalSimplicialComplex d N hN).vertexStar (v i)
    · simp only [g, Set.indicator_of_mem (s := T i) (a := x) ⟨hxS, hxv⟩]
    · simp only [g, Set.indicator_of_notMem (s := T i) (fun hxt ↦ hxv hxt.2), hqx hxv]
  have hnorm_sum : ‖∑ i, q i‖ ^ 2 = ∫ x, ‖∑ i, g i x‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp only [g]; rw [Finset.sum_eq_zero fun i _ ↦
        Set.indicator_of_notMem (s := T i) (fun hxt ↦ hx hxt.1) _, norm_zero, sq, mul_zero],
      ← Lp.integral_norm_sq_eq_norm_sq (∑ i, q i)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_finsetSum Finset.univ q, ae_all_iff.mpr hsupp,
      ae_restrict_mem hS] with x hxsum hqx hxS
    rw [hxsum, Finset.sum_apply]; congr 1
    refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_)
    by_cases hxv : x ∈ (freudenthalSimplicialComplex d N hN).vertexStar (v i)
    · dsimp only [g]; rw [Set.indicator_of_mem (s := T i) (a := x) ⟨hxS, hxv⟩]
    · dsimp only [g]; rw [Set.indicator_of_notMem (s := T i) (fun hxt ↦ hxv hxt.2), hqx i hxv]
  simp_rw [hnorm_i] at hbound; exact hnorm_sum.trans_le hbound

private lemma norm_sum_piLp2_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {ι : Type*} [Fintype ι]
    {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (A : ι → PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (unitCubeOpen d)))))
    (hsupp : ∀ i r s, ∀ᵐ x ∂volume.restrict (unitCubeOpen d),
      x ∉ (freudenthalSimplicialComplex d N hN).vertexStar (v i) → A i r s x = 0) :
    ‖∑ i, A i‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * ∑ i, ‖A i‖ ^ 2 := by
  have hsum_lhs : ‖∑ i, A i‖ ^ 2 = ∑ r : Fin d, ∑ s : Fin d, ‖∑ i, A i r s‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.norm_sq_eq_of_L2]
  have hsum_rhs : ∑ i, ‖A i‖ ^ 2 = ∑ r : Fin d, ∑ s : Fin d, ∑ i, ‖A i r s‖ ^ 2 := by
    simp_rw [PiLp.norm_sq_eq_of_L2]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
  rw [hsum_lhs, hsum_rhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦
    norm_sum_lp_sq_le_of_vertexStar hN hvinj hv (fun i ↦ A i r s) fun i ↦ hsupp i r s

/-- **$(d + 1)$-overlap bound for `sobolevGradL` on $[CG_k]^d$**. -/
theorem norm_sum_sobolevGradL_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (u : ι → ↥(freudenthalCGVecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCGVecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevGradL (u i).1‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * ∑ i, ‖sobolevGradL (u i).1‖ ^ 2 := by
  refine norm_sum_piLp2_sq_le_of_vertexStar hN hvinj hv (fun i ↦ sobolevGradL (u i).1)
    fun i r s ↦ ?_
  rw [sobolevGradL_apply]
  exact ae_w1pPartialDerivL_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN
    ((mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN).mp (hu i) r) s

/-- **$(d + 1)$-overlap bound for `sobolevGradL` on $[CG_{k,0}]^d$**. -/
theorem norm_sum_sobolevGradL_incl_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (u : ι → ↥(freudenthalCG0VecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevGradL (sobolevH10VecInclL (u i).1)‖ ^ 2 ≤
      ((d + 1 : ℕ) : ℝ) * ∑ i, ‖sobolevGradL (sobolevH10VecInclL (u i).1)‖ ^ 2 :=
  norm_sum_sobolevGradL_sq_le_of_vertexStar hN hvinj hv
    (fun i ↦ ⟨sobolevH10VecInclL (u i).1, sobolevH10VecInclL_mem_freudenthalCGVecSubmodule (u i).2⟩)
    (fun i x hx ↦ (mem_freudenthalCG0VecVertexStarSubmodule_iff hN).mp (hu i) x hx)

/-- **$(d + 1)$-overlap bound for symmetric strain `sobolevSymmStrainL` on $[CG_k]^d$**. -/
theorem norm_sum_sobolevSymmStrainL_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (u : ι → ↥(freudenthalCGVecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCGVecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevSymmStrainL (u i).1‖ ^ 2 ≤
      ((d + 1 : ℕ) : ℝ) * ∑ i, ‖sobolevSymmStrainL (u i).1‖ ^ 2 := by
  refine norm_sum_piLp2_sq_le_of_vertexStar hN hvinj hv (fun i ↦ sobolevSymmStrainL (u i).1)
    fun i r s ↦ ?_
  have hr := ae_w1pPartialDerivL_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN
    ((mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN).mp (hu i) r) s
  have hs := ae_w1pPartialDerivL_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN
    ((mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN).mp (hu i) s) r
  have hsm := Lp.coeFn_smul (1 / 2 : ℝ)
    (w1pPartialDerivL s ((u i).1 r) + w1pPartialDerivL r ((u i).1 s))
  have hadd := Lp.coeFn_add (w1pPartialDerivL s ((u i).1 r)) (w1pPartialDerivL r ((u i).1 s))
  filter_upwards [hr, hs, hsm, hadd] with x hrx hsx hxsm hxadd hnot
  rw [sobolevSymmStrainL_apply, hxsm, Pi.smul_apply, hxadd, Pi.add_apply, hrx hnot, hsx hnot,
    add_zero, smul_zero]

/-- **$(d + 1)$-overlap bound for `sobolevSymmStrainL` on $[CG_{k,0}]^d$**. -/
theorem norm_sum_sobolevSymmStrainL_incl_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ}
    {ι : Type*} [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (u : ι → ↥(freudenthalCG0VecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevSymmStrainL (sobolevH10VecInclL (u i).1)‖ ^ 2 ≤
      ((d + 1 : ℕ) : ℝ) * ∑ i, ‖sobolevSymmStrainL (sobolevH10VecInclL (u i).1)‖ ^ 2 :=
  norm_sum_sobolevSymmStrainL_sq_le_of_vertexStar hN hvinj hv
    (fun i ↦ ⟨sobolevH10VecInclL (u i).1, sobolevH10VecInclL_mem_freudenthalCGVecSubmodule (u i).2⟩)
    (fun i x hx ↦ (mem_freudenthalCG0VecVertexStarSubmodule_iff hN).mp (hu i) x hx)

/-- **$(d + 1)$-overlap bound for divergence `sobolevDivL` on $[CG_k]^d$**. -/
theorem norm_sum_sobolevDivL_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (u : ι → ↥(freudenthalCGVecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCGVecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevDivL (u i).1‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * ∑ i, ‖sobolevDivL (u i).1‖ ^ 2 := by
  refine norm_sum_lp_sq_le_of_vertexStar hN hvinj hv _ fun i ↦ ?_
  have hcomp : ∀ r : Fin d, ∀ᵐ x ∂volume.restrict (unitCubeOpen d),
      x ∉ (freudenthalSimplicialComplex d N hN).vertexStar (v i) →
        w1pPartialDerivL r ((u i).1 r) x = 0 := fun r ↦
    ae_w1pPartialDerivL_eq_zero_of_mem_freudenthalScalarCGVertexStarSubmodule hN
      ((mem_freudenthalCGVecVertexStarSubmodule_iff_forall hN).mp (hu i) r) r
  filter_upwards [ae_all_iff.mpr hcomp,
    Lp.coeFn_finsetSum Finset.univ (fun r : Fin d ↦ w1pPartialDerivL r ((u i).1 r))]
    with x hx hsum hnot
  rw [sobolevDivL_apply, hsum, Finset.sum_apply]; exact Finset.sum_eq_zero fun r _ ↦ hx r hnot

/-- **$(d + 1)$-overlap bound for `sobolevDivH10L` on $[CG_{k,0}]^d$**. -/
theorem norm_sum_sobolevDivH10L_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    (u : ι → ↥(freudenthalCG0VecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevDivH10L (u i).1‖ ^ 2 ≤
      ((d + 1 : ℕ) : ℝ) * ∑ i, ‖sobolevDivH10L (u i).1‖ ^ 2 := by
  simpa only [sobolevDivH10L_apply] using
    norm_sum_sobolevDivL_sq_le_of_vertexStar hN hvinj hv
      (fun i ↦ ⟨sobolevH10VecInclL (u i).1,
        sobolevH10VecInclL_mem_freudenthalCGVecSubmodule (u i).2⟩)
      (fun i x hx ↦ (mem_freudenthalCG0VecVertexStarSubmodule_iff hN).mp (hu i) x hx)

private lemma isotropicElasticBilin_self_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (μ lam : ℝ) (v : SobolevH10Vec Ω) :
    isotropicElasticBilin μ lam (sobolevH10VecInclL v) (sobolevH10VecInclL v) =
      2 * μ * ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ^ 2 + lam * ‖sobolevDivH10L v‖ ^ 2 := by
  simp only [isotropicElasticBilin_apply, real_inner_self_eq_norm_sq, sobolevDivH10L_apply]

private lemma isotropicElasticBilin_sum_incl_self {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} [Fintype ι] (μ lam : ℝ) (f : ι → SobolevH10Vec Ω) :
    isotropicElasticBilin μ lam (∑ i, sobolevH10VecInclL (f i)) (∑ i, sobolevH10VecInclL (f i)) =
      2 * μ * ‖∑ i, sobolevSymmStrainL (sobolevH10VecInclL (f i))‖ ^ 2 +
        lam * ‖∑ i, sobolevDivH10L (f i)‖ ^ 2 := by
  simp only [isotropicElasticBilin_apply, real_inner_self_eq_norm_sq]
  simp only [map_sum, sobolevDivH10L_apply]

/-- **$(d + 1)$-overlap energy bound for `isotropicElasticBilin`** (`0 ≤ μ`, `0 ≤ lam`). -/
theorem isotropicElasticBilin_sum_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices)
    {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (u : ι → ↥(freudenthalCG0VecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (v i)) :
    isotropicElasticBilin μ lam (∑ i, sobolevH10VecInclL (u i).1)
        (∑ i, sobolevH10VecInclL (u i).1) ≤
      ((d + 1 : ℕ) : ℝ) * ∑ i, isotropicElasticBilin μ lam
        (sobolevH10VecInclL (u i).1) (sobolevH10VecInclL (u i).1) := by
  simp only [isotropicElasticBilin_sum_incl_self, isotropicElasticBilin_self_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left
    (norm_sum_sobolevSymmStrainL_incl_sq_le_of_vertexStar hN hvinj hv u hu)
    (mul_nonneg zero_le_two hμ)
  have h2 := mul_le_mul_of_nonneg_left
    (norm_sum_sobolevDivH10L_sq_le_of_vertexStar hN hvinj hv u hu) hlam
  linarith

/-- **$(d + 1)$-overlap bound for the augmented grad-div energy `‖∇u‖² + γ ‖div u‖²`** (`0 ≤ γ`). -/
theorem grad_add_mul_div_sum_sq_le_of_vertexStar {d N : ℕ} (hN : 1 ≤ N) {k : ℕ} {ι : Type*}
    [Fintype ι] {v : ι → EuclideanSpace ℝ (Fin d)} (hvinj : Function.Injective v)
    (hv : ∀ i, v i ∈ (freudenthalSimplicialComplex d N hN).vertices) {γ : ℝ} (hγ : 0 ≤ γ)
    (u : ι → ↥(freudenthalCG0VecSubmodule d N hN k))
    (hu : ∀ i, u i ∈ freudenthalCG0VecVertexStarSubmodule d N hN k (v i)) :
    ‖∑ i, sobolevGradL (sobolevH10VecInclL (u i).1)‖ ^ 2 + γ * ‖∑ i, sobolevDivH10L (u i).1‖ ^ 2 ≤
      ((d + 1 : ℕ) : ℝ) * ∑ i, (‖sobolevGradL (sobolevH10VecInclL (u i).1)‖ ^ 2 +
        γ * ‖sobolevDivH10L (u i).1‖ ^ 2) := by
  have h1 := norm_sum_sobolevGradL_incl_sq_le_of_vertexStar hN hvinj hv u hu
  have h2 := mul_le_mul_of_nonneg_left
    (norm_sum_sobolevDivH10L_sq_le_of_vertexStar hN hvinj hv u hu) hγ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

/-- **Non-vacuity / strictness witness ($N = 2, k = 1, d = 2$)**: `vertexStar 0` is a proper
submodule of `freudenthalScalarCGSubmodule 2 2 (Nat.le_succ 1) 1`. -/
theorem freudenthalScalarCGVertexStarSubmodule_two_two_one_zero_lt_top :
    freudenthalScalarCGVertexStarSubmodule 2 2 (Nat.le_succ 1) 1 0 < ⊤ := by
  rw [lt_top_iff_ne_top]; intro heq
  let u1 : W1p volume (unitCubeOpens 2) 2 := constW1p (volume_unitCubeOpens_lt_top 2) 1
  have hu1_mem : u1 ∈ freudenthalScalarCGSubmodule 2 2 (Nat.le_succ 1) 1 :=
    mem_freudenthalScalarCGSubmodule_iff.mpr
      ⟨fun _ ↦ 1, isFreudenthalCGFun_const 2 2 (Nat.le_succ 1) 1 1, value_constW1p_ae _ 1⟩
  have hin : (⟨u1, hu1_mem⟩ : ↥(freudenthalScalarCGSubmodule 2 2 (Nat.le_succ 1) 1)) ∈
      freudenthalScalarCGVertexStarSubmodule 2 2 (Nat.le_succ 1) 1 0 := by rw [heq]; trivial
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx₁_closed : x₁ ∈ unitCubeClosed 2 :=
    mem_unitCubeClosed_iff.mpr fun r ↦ by fin_cases r <;> simp [x₁]
  have hx₁_not : x₁ ∉ (freudenthalSimplicialComplex 2 2 (Nat.le_succ 1)).vertexStar 0 :=
    fun hmem ↦ by
      have hbd := abs_sub_le_one_div_of_mem_vertexStar_freudenthalSimplicialComplex
        (Nat.le_succ 1) hmem 0
      norm_num [x₁] at hbd
  have h0 := (mem_freudenthalScalarCGVertexStarSubmodule_iff (Nat.le_succ 1)).mp
    hin ⟨x₁, hx₁_closed⟩ hx₁_not
  have h1 := freudenthalScalarCGRep_apply_of_ae_eq ⟨u1, hu1_mem⟩ continuousOn_const
    (value_constW1p_ae _ 1) ⟨x₁, hx₁_closed⟩
  linarith

/-- **Non-vacuity / strictness witness ($N = 2, k = 1, d = 2$)**: `vertexStar 0` is a proper
submodule of `freudenthalCG0VecSubmodule 2 2 (Nat.le_succ 1) 1`. -/
theorem freudenthalCG0VecVertexStarSubmodule_two_two_one_zero_lt_top :
    freudenthalCG0VecVertexStarSubmodule 2 2 (Nat.le_succ 1) 1 0 < ⊤ := by
  rw [lt_top_iff_ne_top]; intro heq
  let z : Fin 2 → ℤ := fun _ ↦ 1
  have hz : z ∈ cubeInteriorGridFinset 2 (1 * 2) := by
    rw [mem_cubeInteriorGridFinset_iff]; intro r; simp [z]
  let w0 : ↥(freudenthalScalarCG0Submodule 2 2 (Nat.le_succ 1) 1) :=
    ⟨freudenthalNodalBasisW1p0 2 2 (Nat.le_succ 1) le_rfl hz,
      freudenthalNodalBasisW1p0_mem 2 2 (Nat.le_succ 1) le_rfl hz⟩
  let u := scalarCG0ToVecSingle 2 2 (Nat.le_succ 1) 1 0 w0
  have hin : u ∈ freudenthalCG0VecVertexStarSubmodule 2 2 (Nat.le_succ 1) 1 0 :=
    (Submodule.eq_top_iff'.mp heq) u
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 5 / 8]
  have hx_closed : x ∈ unitCubeClosed 2 :=
    mem_unitCubeClosed_iff.mpr fun r ↦ by fin_cases r <;> norm_num [x]
  have hx_not : x ∉ (freudenthalSimplicialComplex 2 2 (Nat.le_succ 1)).vertexStar 0 :=
    fun hmem ↦ by
      have hbd := abs_sub_le_one_div_of_mem_vertexStar_freudenthalSimplicialComplex
        (Nat.le_succ 1) hmem 0
      norm_num [x] at hbd
  have hzero0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    ((mem_freudenthalCG0VecVertexStarSubmodule_iff (Nat.le_succ 1)).mp hin ⟨x, hx_closed⟩ hx_not)
  have hu0_val : (u.1 0 : W1p volume (unitCubeOpens 2) 2) =
      freudenthalNodalBasisW1p 2 2 (Nat.le_succ 1) le_rfl z :=
    (congrArg Subtype.val (ite_eq_left rfl)).trans
      (coe_freudenthalNodalBasisW1p0 2 2 (Nat.le_succ 1) le_rfl hz)
  have hcomp0 : (⟨sobolevH10VecInclL u.1 0, mem_freudenthalCGVecSubmodule_iff.mp
      (sobolevH10VecInclL_mem_freudenthalCGVecSubmodule u.2) 0⟩ :
      ↥(freudenthalScalarCGSubmodule 2 2 (Nat.le_succ 1) 1)) =
    ⟨freudenthalNodalBasisW1p 2 2 (Nat.le_succ 1) le_rfl z,
      freudenthalNodalBasisW1p_mem 2 2 (Nat.le_succ 1) le_rfl z⟩ :=
    Subtype.ext ((sobolevH10VecInclL_apply u.1 0).trans hu0_val)
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
  have hzero : freudenthalNodalBasisFun 2 2 (Nat.le_succ 1) le_rfl z x = 0 :=
    (freudenthalScalarCGRep_freudenthalNodalBasisW1p
        2 2 (Nat.le_succ 1) le_rfl z ⟨x, hx_closed⟩).symm.trans
      ((congrArg (fun w ↦ freudenthalScalarCGRep 2 2 (Nat.le_succ 1) 1 w ⟨x, hx_closed⟩)
          hcomp0.symm).trans
        ((freudenthalCGVecRep_apply 2 2 (Nat.le_succ 1) 1 _ ⟨x, hx_closed⟩ 0).symm.trans
          ((congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
              (freudenthalCG0VecRep_apply 2 2 (Nat.le_succ 1) 1 u ⟨x, hx_closed⟩).symm).trans
            (hzero0.trans h00))))
  let b : Fin 2 → ℤ := fun _ ↦ 1
  have hb : b ∈ cubeBaseFinset 2 2 := by
    rw [mem_cubeBaseFinset_iff, isCubeBaseIndex_iff]; intro r; simp [b]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  let S := freudenthalSimplex 2 2 (Nat.le_succ 1) b π
  have hx_cell : x ∈ S.closedInterior := by
    rw [mem_closedInterior_freudenthalSimplex_iff]
    refine ⟨fun r ↦ by fin_cases r <;> norm_num [x, b], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · simp [π]
    · norm_num [x, b, π]
    · simp at hij
    · simp [π]
  let α : MvPolynomial.PrincipalLattice 2 1 := ⟨![1, 0], by decide⟩
  have hα_grid : freudenthalCellLatticeGrid 2 2 1 b π α = z := by
    ext r; fin_cases r <;> simp [freudenthalCellLatticeGrid_apply,
      MvPolynomial.barycentricSlack_def, Finset.sum_filter, Fin.sum_univ_two, α, b, z, π]
  rw [freudenthalNodalBasisFun_eq_eval_simplicialRefLagrange (Nat.le_succ 1) le_rfl hb π
    hα_grid hx_cell] at hzero
  let u₀ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have hu₀ : S.refAffineEquiv finrank_euclideanSpace_fin u₀ = x := by
    ext r
    rw [S.refAffineEquiv_apply_eq_barycentric finrank_euclideanSpace_fin, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases r <;>
      simp [S, freudenthalSimplex_points, freudenthalVertex_apply, u₀, x, b, π] <;> norm_num
  rw [(S.refAffineEquiv finrank_euclideanSpace_fin).symm_apply_eq.mpr hu₀.symm] at hzero
  rw [MvPolynomial.eval_simplicialRefLagrange, MvPolynomial.simplicialNewtonLagrange_def,
    map_mul, map_prod, Fin.prod_univ_two] at hzero
  have hb0 : MvPolynomial.barycentricSlack α = 0 := by
    simp [MvPolynomial.barycentricSlack_def, α]
  have hα0 : α.1 0 = 1 := rfl
  have hα1 : α.1 1 = 0 := rfl
  simp only [hb0, hα0, hα1, Finset.range_zero, Finset.prod_empty, mul_one, Finset.range_one,
    Finset.prod_singleton, Nat.cast_one, Nat.cast_zero, sub_zero, inv_one, one_mul, map_sub,
    map_one, MvPolynomial.eval_X, u₀] at hzero
  norm_num at hzero

end OverlapEnergyBounds

end FiniteElement

end
