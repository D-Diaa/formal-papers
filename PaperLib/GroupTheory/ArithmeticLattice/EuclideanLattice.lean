/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.Isometry.Group

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Euclidean Lattices, Geometric Invariants, and Uniform Word-Length Bounds

For a Euclidean lattice $L \le \mathbb{R}^k$ (`Submodule ℤ (EuclideanSpace ℝ (Fin k))` with
`[DiscreteTopology L] [IsZLattice ℝ L]`), and more generally for additive subgroups `A` of a
normed additive commutative group `E`, this module develops the isometric translation embedding
into `E ≃ᵢ E` equipped with the pointwise/compact-open topology, cocompactness and uniform
lattice inheritance in `E ≃ᵢ E`, the metric invariants of Euclidean lattices and their `ℤ`-bases
(shortest vector, basis radius, shortest generating radius, codiameter bound, and basis word
length), and a sequential compactness and Dirichlet pigeonhole proof under standard Lean axioms of
the uniform basis word-length estimate across families of Euclidean lattices with uniformly bounded
basis radius and uniformly positive shortest vector.

## Main declarations

* **Translation action and subgroup**:
  `PaperLib.AddSubgroup.isUniformLattice_toAddSubgroup_of_isZLattice`,
  `PaperLib.EuclideanLattice.isClosedEmbedding_addLeft`,
  `PaperLib.EuclideanLattice.translationSubgroup`,
  `PaperLib.EuclideanLattice.translationSubgroupHomeomorph`,
  `PaperLib.EuclideanLattice.isClosed_translationSubgroup`,
  `PaperLib.EuclideanLattice.discreteTopology_translationSubgroup`,
  `PaperLib.EuclideanLattice.isCocompact_translationSubgroup`,
  `PaperLib.EuclideanLattice.isUniformLattice_translationSubgroup`,
  `PaperLib.EuclideanLattice.isUniformLattice_translationSubgroup_of_isZLattice`.
* **Euclidean lattice invariants, basis word length, and codiameter**:
  `PaperLib.EuclideanLattice.shortestVector`, `PaperLib.EuclideanLattice.shortestVector_pos`,
  `PaperLib.EuclideanLattice.le_shortestVector_iff`,
  `PaperLib.EuclideanLattice.shortestVector_zero_dim`,
  `PaperLib.EuclideanLattice.basisRadius`, `PaperLib.EuclideanLattice.basisRadius_le_iff`,
  `PaperLib.EuclideanLattice.shortestGenRadius`,
  `PaperLib.EuclideanLattice.shortestGenRadius_le_basisRadius`,
  `PaperLib.EuclideanLattice.shortestVector_le_shortestGenRadius`,
  `PaperLib.EuclideanLattice.shortestGenRadius_pos`,
  `PaperLib.EuclideanLattice.basisWordLength`,
  `PaperLib.EuclideanLattice.norm_le_basisWordLength_mul_basisRadius`,
  `PaperLib.EuclideanLattice.exists_dist_add_le_sqrt_mul_basisRadius`,
  `PaperLib.EuclideanLattice.exists_dist_translationSubgroup_le_sqrt_mul_basisRadius`.
* **Uniform basis word-length bound**: `PaperLib.EuclideanLattice.exists_basisWordLength_le`,
  `PaperLib.EuclideanLattice.exists_basisWordLength_le_of_shortestVector`.
* **Concrete witnesses**: `PaperLib.EuclideanLattice.stdIntLattice`,
  `PaperLib.EuclideanLattice.stdIntBasis`, `PaperLib.EuclideanLattice.shortestVector_stdIntLattice`,
  `PaperLib.EuclideanLattice.basisRadius_stdIntBasis`,
  `PaperLib.EuclideanLattice.shortestGenRadius_stdIntLattice`,
  `PaperLib.EuclideanLattice.unitCodiameterLattice`,
  `PaperLib.EuclideanLattice.exists_dist_add_le_one_unitCodiameterLattice`,
  `PaperLib.EuclideanLattice.exists_nontrivial_euclideanLattice_fin_two`.

## References

* John W. S. Cassels, *An Introduction to the Geometry of Numbers*, Grundlehren der
  mathematischen Wissenschaften 99, Springer-Verlag, Berlin, 1959,
  DOI `10.1007/978-3-642-62035-5`.
* Madabusi S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer-Verlag, Berlin, 1972,
  DOI `10.1007/978-3-642-86426-1`.
-/

public section
noncomputable section

namespace PaperLib

open Filter Function Metric Module Set Submodule Topology
open scoped Pointwise NNReal ENNReal

/-- Every full-rank discrete `ℤ`-lattice `L` in a finite-dimensional real normed space `E` is an
additive uniform lattice (`AddSubgroup.IsUniformLattice`). -/
instance AddSubgroup.isUniformLattice_toAddSubgroup_of_isZLattice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : L.toAddSubgroup.IsUniformLattice := by
  have : Free ℤ L := ZLattice.module_free ℝ L
  let b := Free.chooseBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  have hcov : (L.toAddSubgroup : Set E) + parallelepiped bR = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    have hspan : span ℤ (Set.range bR) ≤ L := (b.ofZLatticeBasis_span ℝ).le
    refine Set.mem_add.mpr ⟨(ZSpan.floor bR x : E), hspan (ZSpan.floor bR x).2, ZSpan.fract bR x,
      ZSpan.fundamentalDomain_subset_parallelepiped bR (ZSpan.fract_mem_fundamentalDomain bR x), ?_⟩
    simp [ZSpan.fract_apply]
  exact { toIsCocompact := .of_isCompact_coe_add_eq_univ bR.parallelepiped.isCompact hcov
          discreteTopology := ‹DiscreteTopology L› }

namespace EuclideanLattice

/-! ### Isometric translation action and subgroup -/

section TranslationAction

section Basic

variable {E : Type*} [NormedAddCommGroup E]

private theorem continuous_addLeft : Continuous (IsometryEquiv.addLeft : E → E ≃ᵢ E) :=
  IsometryEquiv.continuous_iff.mpr fun _ ↦ continuous_id.add continuous_const

/-- `IsometryEquiv.addLeft` is a closed topological embedding of `E` into `E ≃ᵢ E`. -/
theorem isClosedEmbedding_addLeft : IsClosedEmbedding (IsometryEquiv.addLeft : E → E ≃ᵢ E) := by
  let ev0 : (E ≃ᵢ E) → E := fun e ↦ e 0
  have heval : Continuous ev0 := continuous_id.eval continuous_const
  have hcomp : ev0 ∘ (IsometryEquiv.addLeft : E → E ≃ᵢ E) = id := funext fun v ↦ by simp [ev0]
  have hinj : Injective (IsometryEquiv.addLeft : E → E ≃ᵢ E) :=
    fun _ _ h ↦ by simpa using congr($h 0)
  have hind : IsInducing (IsometryEquiv.addLeft : E → E ≃ᵢ E) :=
    isInducing_iff_nhds.mpr fun v ↦ le_antisymm (continuous_addLeft.tendsto v).le_comap <|
      calc
        comap (IsometryEquiv.addLeft : E → E ≃ᵢ E) (𝓝 (IsometryEquiv.addLeft v))
          ≤ comap (IsometryEquiv.addLeft : E → E ≃ᵢ E)
              (comap ev0 (𝓝 (ev0 (IsometryEquiv.addLeft v)))) :=
            comap_mono (heval.tendsto (IsometryEquiv.addLeft v)).le_comap
        _ = comap (ev0 ∘ (IsometryEquiv.addLeft : E → E ≃ᵢ E))
              (𝓝 (ev0 (IsometryEquiv.addLeft v))) :=
            Filter.comap_comap
        _ = 𝓝 v := by rw [hcomp, Filter.comap_id]; simp [ev0]
  have hrange : range (IsometryEquiv.addLeft : E → E ≃ᵢ E) =
      {e : E ≃ᵢ E | ∀ x, e x = e 0 + x} := by
    ext e
    exact ⟨by rintro ⟨v, rfl⟩ x; simp, fun he ↦ ⟨e 0, IsometryEquiv.ext fun x ↦ (he x).symm⟩⟩
  refine ⟨⟨hind, hinj⟩, ?_⟩
  rw [hrange]; simp only [ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_eq
    (continuous_id.eval continuous_const)
    ((continuous_id.eval continuous_const).add continuous_const)

/-- The subgroup of isometric translations of `E` corresponding to an additive subgroup `A`. -/
@[expose]
def translationSubgroup (A : AddSubgroup E) : Subgroup (E ≃ᵢ E) where
  carrier := IsometryEquiv.addLeft '' (A : Set E)
  one_mem' := ⟨0, A.zero_mem, IsometryEquiv.ext fun x ↦ zero_add x⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, A.add_mem hu hv, IsometryEquiv.ext fun x ↦ add_assoc u v x⟩
  inv_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-v, A.neg_mem hv, (IsometryEquiv.addLeft_symm v).symm⟩

/-- Definitional carrier of `PaperLib.EuclideanLattice.translationSubgroup`. -/
theorem translationSubgroup_def (A : AddSubgroup E) :
    (translationSubgroup A : Set (E ≃ᵢ E)) = IsometryEquiv.addLeft '' (A : Set E) := rfl

/-- Membership characterization for `PaperLib.EuclideanLattice.translationSubgroup`. -/
@[grind =]
theorem mem_translationSubgroup_iff {A : AddSubgroup E} {g : E ≃ᵢ E} :
    g ∈ translationSubgroup A ↔ ∃ v ∈ A, IsometryEquiv.addLeft v = g := Iff.rfl

/-- `IsometryEquiv.addLeft v` lies in `translationSubgroup A` iff `v ∈ A`. -/
@[simp]
theorem addLeft_mem_translationSubgroup_iff {A : AddSubgroup E} {v : E} :
    IsometryEquiv.addLeft v ∈ translationSubgroup A ↔ v ∈ A :=
  ⟨fun ⟨_, hu, huv⟩ ↦ isClosedEmbedding_addLeft.injective huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- If `g ∈ translationSubgroup A`, then `g 0 ∈ A`. -/
theorem eval_zero_mem_of_mem_translationSubgroup {A : AddSubgroup E} {g : E ≃ᵢ E}
    (hg : g ∈ translationSubgroup A) : g 0 ∈ A := by
  obtain ⟨v, hv, rfl⟩ := hg; simpa using hv

/-- Every element `g ∈ translationSubgroup A` is left translation by `g 0`. -/
theorem addLeft_eval_zero_of_mem_translationSubgroup {A : AddSubgroup E} {g : E ≃ᵢ E}
    (hg : g ∈ translationSubgroup A) : IsometryEquiv.addLeft (g 0) = g := by
  obtain ⟨v, _, rfl⟩ := hg; ext x; simp

/-- Canonical homeomorphism between `A` and `translationSubgroup A`. -/
@[expose]
def translationSubgroupHomeomorph (A : AddSubgroup E) : A ≃ₜ translationSubgroup A where
  toFun v := ⟨IsometryEquiv.addLeft v.val, ⟨v.val, v.property, rfl⟩⟩
  invFun g := ⟨g.val 0, eval_zero_mem_of_mem_translationSubgroup g.property⟩
  left_inv v := Subtype.ext (by simp)
  right_inv g := Subtype.ext (addLeft_eval_zero_of_mem_translationSubgroup g.property)
  continuous_toFun :=
    (IsometryEquiv.continuous_iff.mpr fun _ ↦
      continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.eval continuous_const).subtype_mk _

@[simp]
theorem coe_translationSubgroupHomeomorph_apply (A : AddSubgroup E) (v : A) :
    ((translationSubgroupHomeomorph A v : translationSubgroup A) : E ≃ᵢ E) =
      IsometryEquiv.addLeft (v : E) := rfl

@[simp]
theorem coe_translationSubgroupHomeomorph_symm_apply (A : AddSubgroup E)
    (g : translationSubgroup A) :
    ((translationSubgroupHomeomorph A).symm g : E) = (g : E ≃ᵢ E) 0 := rfl

/-- If `A` is discrete in `E`, then `translationSubgroup A` is closed in the isometry group
`E ≃ᵢ E`. -/
theorem isClosed_translationSubgroup (A : AddSubgroup E) [DiscreteTopology A] :
    IsClosed (translationSubgroup A : Set (E ≃ᵢ E)) :=
  isClosedEmbedding_addLeft.isClosedMap _ (AddSubgroup.isClosed_of_discreteTopology (U := A))

/-- If `A` is discrete in `E`, then `translationSubgroup A` carries the discrete subspace
topology. -/
instance discreteTopology_translationSubgroup (A : AddSubgroup E) [DiscreteTopology A] :
    DiscreteTopology (translationSubgroup A) :=
  (translationSubgroupHomeomorph A).symm.discreteTopology_iff.mpr inferInstance

end Basic

private theorem isCompact_closedBallStab_zero {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (r : ℝ) : IsCompact {g : E ≃ᵢ E | dist (0 : E) (g 0) ≤ r} := by
  let P : Type _ := ∀ y : E, closedBall (0 : E) (r + dist (0 : E) y)
  have _hBallCompact : ∀ y : E, CompactSpace (closedBall (0 : E) (r + dist (0 : E) y)) :=
    fun y ↦ isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (r + dist (0 : E) y))
  have _hPCompact : CompactSpace P := Pi.compactSpace
  let graph : Set (P × P) :=
    {p | (∀ x y : E, dist (p.1 x : E) (p.1 y : E) = dist x y) ∧
      (∀ x y : E, dist (p.1 y : E) x = dist y (p.2 x : E)) ∧
      dist (0 : E) (p.1 0 : E) ≤ r}
  have hgraph_closed : IsClosed graph := by
    have hc1 : ∀ x y : E, Continuous fun p : P × P ↦ dist (p.1 x : E) (p.1 y : E) := fun x y ↦
      (continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)).dist
        (continuous_subtype_val.comp ((continuous_apply y).comp continuous_fst))
    have hc2 : ∀ x y : E, Continuous fun p : P × P ↦ dist (p.1 y : E) x := fun x y ↦
      (continuous_subtype_val.comp ((continuous_apply y).comp continuous_fst)).dist continuous_const
    have hc3 : ∀ x y : E, Continuous fun p : P × P ↦ dist y (p.2 x : E) := fun x y ↦
      continuous_const.dist (continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd))
    have hset : graph =
        (⋂ x : E, ⋂ y : E, {p : P × P | dist (p.1 x : E) (p.1 y : E) = dist x y}) ∩
        (⋂ x : E, ⋂ y : E, {p : P × P | dist (p.1 y : E) x = dist y (p.2 x : E)}) ∩
        {p : P × P | dist (0 : E) (p.1 0 : E) ≤ r} := by
      ext p
      simp only [graph, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact and_assoc.symm
    rw [hset]
    refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (hc1 x y) continuous_const) (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (hc2 x y) (hc3 x y))) ?_
    exact isClosed_le
      (continuous_const.dist
        (continuous_subtype_val.comp ((continuous_apply (0 : E)).comp continuous_fst)))
      continuous_const
  have hgraph_comp : IsCompact graph := hgraph_closed.isCompact
  have _hgraph_cs : CompactSpace graph := isCompact_iff_compactSpace.mp hgraph_comp
  let toIsom : graph → E ≃ᵢ E := fun q ↦
    { toFun := fun x ↦ (q.1.1 x : E)
      invFun := fun x ↦ (q.1.2 x : E)
      left_inv := fun y ↦ by
        have h := q.2.2.1 (q.1.1 y : E) y
        have hself : dist (q.1.1 y : E) (q.1.1 y : E) = 0 := dist_self _
        rw [hself] at h
        exact (dist_eq_zero.mp h.symm).symm
      right_inv := fun x ↦ by
        have h := q.2.2.1 x (q.1.2 x : E)
        rw [dist_self] at h
        exact dist_eq_zero.mp h
      isometry_toFun := isometry_iff_dist_eq.mpr q.2.1 }
  have hcont : Continuous toIsom := IsometryEquiv.continuous_iff.mpr fun x ↦
    continuous_subtype_val.comp
      ((continuous_apply x).comp (continuous_fst.comp continuous_subtype_val))
  have hrange : Set.range toIsom = {g : E ≃ᵢ E | dist (0 : E) (g 0) ≤ r} := by
    ext g
    refine ⟨?_, ?_⟩
    · rintro ⟨q, rfl⟩
      exact q.2.2.2
    · intro hg
      have hf_mem : ∀ y : E, g y ∈ closedBall (0 : E) (r + dist (0 : E) y) := fun y ↦ by
        rw [mem_closedBall, dist_comm]
        calc
          dist (0 : E) (g y) ≤ dist (0 : E) (g 0) + dist (g 0) (g y) := dist_triangle _ _ _
          _ = dist (0 : E) (g 0) + dist (0 : E) y := by rw [g.dist_eq]
          _ ≤ r + dist (0 : E) y := add_le_add hg le_rfl
      have hsymm0 : dist (0 : E) (g.symm 0) ≤ r := by
        calc
          dist (0 : E) (g.symm 0) = dist (g 0) (g (g.symm 0)) := (g.dist_eq _ _).symm
          _ = dist (g 0) 0 := by simp
          _ = dist 0 (g 0) := dist_comm _ _
          _ ≤ r := hg
      have hg_mem : ∀ y : E, g.symm y ∈ closedBall (0 : E) (r + dist (0 : E) y) := fun y ↦ by
        rw [mem_closedBall, dist_comm]
        calc
          dist (0 : E) (g.symm y) ≤ dist (0 : E) (g.symm 0) + dist (g.symm 0) (g.symm y) :=
            dist_triangle _ _ _
          _ = dist (0 : E) (g.symm 0) + dist (0 : E) y := by rw [g.symm.dist_eq]
          _ ≤ r + dist (0 : E) y := add_le_add hsymm0 le_rfl
      let p : P × P := (fun y ↦ ⟨g y, hf_mem y⟩, fun y ↦ ⟨g.symm y, hg_mem y⟩)
      have hp : p ∈ graph := ⟨fun x y ↦ g.dist_eq x y, fun x y ↦ by
        calc
          dist (g y) x = dist (g y) (g (g.symm x)) := by simp
          _ = dist y (g.symm x) := g.dist_eq y (g.symm x), hg⟩
      exact ⟨⟨p, hp⟩, IsometryEquiv.ext fun _ ↦ rfl⟩
  rw [← hrange]
  exact isCompact_range hcont

/-- If `A` is cocompact in a proper normed additive group `E`, then `translationSubgroup A` is
cocompact in `E ≃ᵢ E`. -/
instance isCocompact_translationSubgroup {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (A : AddSubgroup E) [A.IsCocompact] : (translationSubgroup A).IsCocompact := by
  obtain ⟨K, hK_comp, hK_cov⟩ := AddSubgroup.IsCocompact.exists_isCompact_add_eq_univ A
  obtain ⟨r, hr⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
  let S : Set (E ≃ᵢ E) := {g : E ≃ᵢ E | dist (0 : E) (g 0) ≤ r}
  have hS_comp : IsCompact S := isCompact_closedBallStab_zero r
  have hcov : (translationSubgroup A : Set (E ≃ᵢ E)) * S = Set.univ := by
    refine eq_univ_iff_forall.mpr fun g ↦ ?_
    have hg0 : g 0 ∈ K + (A : Set E) := hK_cov.symm ▸ mem_univ (g 0)
    obtain ⟨k, hkK, v, hvA, hkv⟩ := Set.mem_add.mp hg0
    refine Set.mem_mul.mpr ⟨IsometryEquiv.addLeft v, ⟨v, hvA, rfl⟩,
      IsometryEquiv.addLeft (-v) * g, ?_, ?_⟩
    · change dist (0 : E) ((IsometryEquiv.addLeft (-v) * g) 0) ≤ r
      have hs0 : (IsometryEquiv.addLeft (-v) * g) 0 = k := by
        change -v + g 0 = k
        rw [← hkv]
        abel
      rw [hs0, dist_comm]
      exact mem_closedBall.mp (hr hkK)
    · ext x
      change v + (-v + g x) = g x
      abel
  exact Subgroup.IsCocompact.of_isCompact_coe_mul_eq_univ hS_comp hcov

/-- If `A` is a uniform lattice in a proper normed additive group `E`, then `translationSubgroup A`
is a uniform lattice in `E ≃ᵢ E`. -/
instance isUniformLattice_translationSubgroup {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (A : AddSubgroup E) [A.IsUniformLattice] : (translationSubgroup A).IsUniformLattice where
  toIsCocompact := isCocompact_translationSubgroup A
  discreteTopology := discreteTopology_translationSubgroup A

/-- Every full-rank discrete `ℤ`-lattice `L` in a finite-dimensional real normed space `E` embeds
as a uniform lattice `translationSubgroup L.toAddSubgroup` in `E ≃ᵢ E`. -/
theorem isUniformLattice_translationSubgroup_of_isZLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : (translationSubgroup L.toAddSubgroup).IsUniformLattice := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : L.toAddSubgroup.IsUniformLattice :=
    AddSubgroup.isUniformLattice_toAddSubgroup_of_isZLattice L
  exact isUniformLattice_translationSubgroup L.toAddSubgroup

end TranslationAction

/-! ### Euclidean lattice invariants, basis word length, and codiameter -/

section Invariants

variable {k : ℕ}

/-- The length $\tau(L) = \inf \{ \lVert v \rVert : v \in L \setminus \{0\} \}$ of a shortest
nonzero vector in a `ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin k)` (with Mathlib's `sInf ∅ = 0`
in dimension `0` or for `⊥`, guarded explicitly by `0 < k` and `[IsZLattice ℝ L]`). -/
def shortestVector (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}

/-- Definitional unfolding of `PaperLib.EuclideanLattice.shortestVector`. -/
theorem shortestVector_def (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :
    shortestVector L = sInf {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖} := by rfl

private theorem bddBelow_shortestVectorSet (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :
    BddBelow {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

private theorem nonempty_shortestVectorSet {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    [DiscreteTopology L] [IsZLattice ℝ L] (hk : 0 < k) :
    {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}.Nonempty := by
  have : Free ℤ L := ZLattice.module_free ℝ L
  let b := Free.chooseBasis ℤ L
  have hcard : 0 < Fintype.card (Free.ChooseBasisIndex ℤ L) := by
    rwa [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  exact ⟨‖(b i : EuclideanSpace ℝ (Fin k))‖, (b i : EuclideanSpace ℝ (Fin k)), (b i).2,
    fun h ↦ b.ne_zero i (Subtype.ext h), rfl⟩

/-- `shortestVector L` is always nonnegative. -/
theorem shortestVector_nonneg (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :
    0 ≤ shortestVector L :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- In dimension `0`, `shortestVector L = 0` since `EuclideanSpace ℝ (Fin 0)` has no nonzero
vectors. -/
@[simp]
theorem shortestVector_zero_dim (L : Submodule ℤ (EuclideanSpace ℝ (Fin 0))) :
    shortestVector L = 0 := by
  have hemp : {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖} = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨v, _, hv, _⟩ ↦ hv (Subsingleton.elim v 0)
  rw [shortestVector_def, hemp, Real.sInf_empty]

/-- Every nonzero vector `v ∈ L` has norm at least `shortestVector L`. -/
theorem shortestVector_le_norm {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    {v : EuclideanSpace ℝ (Fin k)} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    shortestVector L ≤ ‖v‖ :=
  csInf_le (bddBelow_shortestVectorSet L) ⟨v, hvL, hv0, rfl⟩

/-- For a full-rank Euclidean lattice `L` in positive dimension `0 < k`, `shortestVector L` is
attained by a nonzero vector of `L`. -/
theorem exists_mem_ne_zero_norm_eq_shortestVector (L : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hk : 0 < k) :
    ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = shortestVector L := by
  obtain ⟨r₀, v₀, hv₀L, hv₀0, rfl⟩ := nonempty_shortestVectorSet (L := L) hk
  let S : Set (EuclideanSpace ℝ (Fin k)) :=
    closedBall 0 ‖v₀‖ ∩ ((L : Set (EuclideanSpace ℝ (Fin k))) \ {0})
  have hS_fin : S.Finite := by
    have : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    exact (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
      (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))).subset
      fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  obtain ⟨v_min, hv_minS, hv_min_le⟩ := hS_fin.exists_minimalFor (‖·‖) S
    ⟨v₀, mem_closedBall_zero_iff.mpr le_rfl, hv₀L, hv₀0⟩
  refine ⟨v_min, hv_minS.2.1, hv_minS.2.2, le_antisymm ?_
    (shortestVector_le_norm hv_minS.2.1 hv_minS.2.2)⟩
  refine le_csInf (nonempty_shortestVectorSet (L := L) hk) fun _ ⟨v, hvL, hv0, hr⟩ ↦ hr ▸ ?_
  by_cases hvB : ‖v‖ ≤ ‖v₀‖
  · by_contra! hlt
    exact hlt.not_ge (hv_min_le ⟨mem_closedBall_zero_iff.mpr hvB, hvL, hv0⟩ hlt.le)
  · exact (mem_closedBall_zero_iff.mp hv_minS.1).trans (lt_of_not_ge hvB).le

/-- In positive dimension `0 < k`, every Euclidean lattice has `0 < shortestVector L`. -/
theorem shortestVector_pos (L : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hk : 0 < k) : 0 < shortestVector L := by
  obtain ⟨v, _, hv0, hnorm⟩ := exists_mem_ne_zero_norm_eq_shortestVector L hk
  exact hnorm ▸ norm_pos_iff.mpr hv0

/-- In positive dimension `0 < k`, `c ≤ shortestVector L` iff `c ≤ ‖v‖` for all nonzero `v ∈ L`. -/
theorem le_shortestVector_iff {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    [DiscreteTopology L] [IsZLattice ℝ L] (hk : 0 < k) {c : ℝ} :
    c ≤ shortestVector L ↔ ∀ v ∈ L, v ≠ 0 → c ≤ ‖v‖ :=
  ⟨fun hc _ hvL hv0 ↦ hc.trans (shortestVector_le_norm hvL hv0),
    fun h ↦ le_csInf (nonempty_shortestVectorSet (L := L) hk)
      fun _ ⟨v, hvL, hv0, hr⟩ ↦ hr ▸ h v hvL hv0⟩

/-- The basis radius $\lambda(b) = \max_{i} \lVert b_i \rVert$ of a `ℤ`-basis `b` of `L` (defined
via `Finset.univ.sup` in `ℝ≥0` so that `basisRadius b = 0` cleanly when `k = 0`). -/
@[expose]
def basisRadius {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))} (b : Basis (Fin k) ℤ L) : ℝ :=
  ((Finset.univ.sup fun i : Fin k ↦ ‖(b i : EuclideanSpace ℝ (Fin k))‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `PaperLib.EuclideanLattice.basisRadius`. -/
theorem basisRadius_def {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))} (b : Basis (Fin k) ℤ L) :
    basisRadius b =
      ((Finset.univ.sup fun i : Fin k ↦ ‖(b i : EuclideanSpace ℝ (Fin k))‖₊ : ℝ≥0) : ℝ) := rfl

/-- `basisRadius b` is always nonnegative. -/
theorem basisRadius_nonneg {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))} (b : Basis (Fin k) ℤ L) :
    0 ≤ basisRadius b := NNReal.coe_nonneg _

@[simp]
theorem basisRadius_zero_dim {L : Submodule ℤ (EuclideanSpace ℝ (Fin 0))}
    (b : Basis (Fin 0) ℤ L) : basisRadius b = 0 := by simp [basisRadius]

/-- Every vector in the basis `b` has norm at most `basisRadius b`. -/
theorem norm_le_basisRadius {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (i : Fin k) :
    ‖(b i : EuclideanSpace ℝ (Fin k))‖ ≤ basisRadius b := by
  exact_mod_cast Finset.le_sup (f := fun j : Fin k ↦ ‖(b j : EuclideanSpace ℝ (Fin k))‖₊)
    (Finset.mem_univ i)

/-- For `0 ≤ r`, `basisRadius b ≤ r` iff every basis vector has norm at most `r`. -/
theorem basisRadius_le_iff {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) {r : ℝ} (hr : 0 ≤ r) :
    basisRadius b ≤ r ↔ ∀ i : Fin k, ‖(b i : EuclideanSpace ℝ (Fin k))‖ ≤ r := by
  lift r to ℝ≥0 using hr
  rw [basisRadius_def]; norm_cast
  exact Finset.sup_le_iff.trans ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- In positive dimension `0 < k`, every `Fin k`-indexed `ℤ`-basis has `0 < basisRadius b`. -/
theorem basisRadius_pos {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (hk : 0 < k) : 0 < basisRadius b :=
  (norm_pos_iff.mpr fun h ↦ b.ne_zero ⟨0, hk⟩ (Subtype.ext h)).trans_le
    (norm_le_basisRadius b ⟨0, hk⟩)

/-- The shortest generating radius $\lambda(L)$ of a `ℤ`-submodule `L` in
`EuclideanSpace ℝ (Fin k)`: the infimum of `basisRadius b` over all `Fin k`-indexed `ℤ`-bases
`b` of `L` (with Mathlib's `sInf ∅ = 0` when `L` admits no `Fin k`-indexed `ℤ`-basis). -/
def shortestGenRadius (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) : ℝ :=
  sInf {r : ℝ | ∃ b : Basis (Fin k) ℤ L, basisRadius b = r}

/-- Definitional unfolding of `PaperLib.EuclideanLattice.shortestGenRadius`. -/
theorem shortestGenRadius_def (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :
    shortestGenRadius L = sInf {r : ℝ | ∃ b : Basis (Fin k) ℤ L, basisRadius b = r} := by rfl

/-- `shortestGenRadius L` is always nonnegative. -/
theorem shortestGenRadius_nonneg (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) :
    0 ≤ shortestGenRadius L :=
  Real.sInf_nonneg fun _ ⟨b, hb⟩ ↦ hb ▸ basisRadius_nonneg b

/-- For every `Fin k`-indexed `ℤ`-basis `b` of `L`, `shortestGenRadius L ≤ basisRadius b`. -/
theorem shortestGenRadius_le_basisRadius {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) : shortestGenRadius L ≤ basisRadius b :=
  csInf_le ⟨0, fun _ ⟨b', hb'⟩ ↦ hb' ▸ basisRadius_nonneg b'⟩ ⟨b, rfl⟩

/-- In positive dimension `0 < k`, every full-rank discrete Euclidean lattice `L` satisfies
`shortestVector L ≤ shortestGenRadius L`. -/
theorem shortestVector_le_shortestGenRadius (L : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hk : 0 < k) :
    shortestVector L ≤ shortestGenRadius L := by
  have : Free ℤ L := ZLattice.module_free ℝ L
  let b₀ : Basis (Free.ChooseBasisIndex ℤ L) ℤ L := Free.chooseBasis ℤ L
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = k := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  let b_ref : Basis (Fin k) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  refine le_csInf ⟨basisRadius b_ref, b_ref, rfl⟩ ?_
  rintro _ ⟨b, rfl⟩
  have hne : (b ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k)) ≠ 0 :=
    fun h ↦ b.ne_zero ⟨0, hk⟩ (Subtype.ext h)
  exact (shortestVector_le_norm (b ⟨0, hk⟩).2 hne).trans (norm_le_basisRadius b ⟨0, hk⟩)

/-- In positive dimension `0 < k`, every full-rank discrete Euclidean lattice `L` satisfies
`0 < shortestGenRadius L`. -/
theorem shortestGenRadius_pos (L : Submodule ℤ (EuclideanSpace ℝ (Fin k)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hk : 0 < k) :
    0 < shortestGenRadius L :=
  (shortestVector_pos L hk).trans_le (shortestVector_le_shortestGenRadius L hk)

/-- The `ℓ¹` word length $\ell_b(v) = \sum_{i=0}^{k-1} |(b.\mathrm{repr}\,v)_i|$ of `v : L` with
respect to a `ℤ`-basis `b` of `L`. -/
@[expose]
def basisWordLength {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (v : L) : ℕ :=
  ∑ i : Fin k, (b.repr v i).natAbs

/-- Definitional unfolding of `PaperLib.EuclideanLattice.basisWordLength`. -/
theorem basisWordLength_def {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (v : L) :
    basisWordLength b v = ∑ i : Fin k, (b.repr v i).natAbs := rfl

@[simp]
theorem basisWordLength_zero {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) : basisWordLength b 0 = 0 := by simp [basisWordLength]

@[simp]
theorem basisWordLength_neg {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (v : L) : basisWordLength b (-v) = basisWordLength b v := by
  simp [basisWordLength]

/-- Triangle inequality for `basisWordLength`. -/
theorem basisWordLength_add_le {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (u v : L) :
    basisWordLength b (u + v) ≤ basisWordLength b u + basisWordLength b v := by
  rw [basisWordLength_def, basisWordLength_def, basisWordLength_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [map_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _

@[simp]
theorem basisWordLength_basis {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (i : Fin k) : basisWordLength b (b i) = 1 := by
  classical
  have hsum : ∑ j : Fin k, (b.repr (b i) j).natAbs = ∑ j : Fin k, if i = j then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Basis.repr_self, Finsupp.single_apply]; split_ifs <;> rfl
  rw [basisWordLength_def, hsum, Finset.sum_ite_eq Finset.univ i]; simp

/-- Norm bound `‖v‖ ≤ basisWordLength b v * basisRadius b` for any `v : L`. -/
theorem norm_le_basisWordLength_mul_basisRadius {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    (b : Basis (Fin k) ℤ L) (v : L) :
    ‖(v : EuclideanSpace ℝ (Fin k))‖ ≤ (basisWordLength b v : ℝ) * basisRadius b := by
  have hv : (v : EuclideanSpace ℝ (Fin k)) =
      ∑ i : Fin k, (b.repr v i : ℝ) • (b i : EuclideanSpace ℝ (Fin k)) := by
    have h1 := congrArg L.subtype (b.sum_repr v)
    simp only [map_sum, LinearMap.map_smul_of_tower, coe_subtype] at h1
    simpa [Int.cast_smul_eq_zsmul] using h1.symm
  calc
    ‖(v : EuclideanSpace ℝ (Fin k))‖
      ≤ ∑ i : Fin k, ‖(b.repr v i : ℝ) • (b i : EuclideanSpace ℝ (Fin k))‖ :=
        hv ▸ norm_sum_le _ _
    _ = ∑ i : Fin k, ((b.repr v i).natAbs : ℝ) * ‖(b i : EuclideanSpace ℝ (Fin k))‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    _ ≤ ∑ i : Fin k, ((b.repr v i).natAbs : ℝ) * basisRadius b :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_basisRadius b i) (Nat.cast_nonneg _)
    _ = (basisWordLength b v : ℝ) * basisRadius b := by
        rw [← Finset.sum_mul, basisWordLength_def, Nat.cast_sum]

/-- **Babai–Gram–Schmidt codiameter bound**: for any Euclidean lattice `L` in `ℝ^k` with `ℤ`-basis
`b` and any `x, y ∈ ℝ^k`, there exists `v ∈ L` with `dist (x + v) y ≤ √k * basisRadius b`. -/
theorem exists_dist_add_le_sqrt_mul_basisRadius {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))}
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin k) ℤ L)
    (x y : EuclideanSpace ℝ (Fin k)) :
    ∃ v ∈ L, dist (x + v) y ≤ Real.sqrt k * basisRadius b := by
  let bR : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := b.ofZLatticeBasis ℝ L
  suffices hround : ∀ (m : ℕ), m ≤ k → ∀ z ∈ span ℝ (bR '' {i : Fin k | i.1 < m}),
      ∃ v ∈ span ℤ (bR '' {i : Fin k | i.1 < m}), ‖z - v‖ ^ 2 ≤ m * basisRadius b ^ 2 by
    have htop : y - x ∈ span ℝ (bR '' {i : Fin k | i.1 < k}) := by
      have himg : bR '' {i : Fin k | i.1 < k} = Set.range bR := by ext w; simp [Fin.is_lt]
      rw [himg, bR.span_eq]; trivial
    obtain ⟨w, hw, hnorm⟩ := hround k le_rfl (y - x) htop
    have hwL : w ∈ L := (b.ofZLatticeBasis_span ℝ) ▸ span_mono (image_subset_range _ _) hw
    refine ⟨w, hwL, ?_⟩
    have hdist_eq : dist (x + w) y = ‖(y - x) - w‖ := by
      rw [dist_comm, dist_eq_norm]; exact congrArg norm (by abel)
    rw [hdist_eq, ← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (basisRadius_nonneg b)),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    exact hnorm
  intro m
  induction m with
  | zero =>
    intro _ z hz
    exact ⟨0, zero_mem _, by simp [show z = 0 by simpa using hz]⟩
  | succ m ih =>
    intro hm z hz
    let im : Fin k := ⟨m, hm⟩
    let Sm : Set (EuclideanSpace ℝ (Fin k)) := bR '' {i : Fin k | i.1 < m}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := span ℝ Sm
    have hsplit : {i : Fin k | i.1 < m + 1} = insert im {i : Fin k | i.1 < m} := by
      ext i; simp only [mem_ofPred_eq, mem_insert_iff, Fin.ext_iff]
      change i.1 < m + 1 ↔ i.1 = m ∨ i.1 < m; omega
    rw [hsplit, image_insert_eq, span_insert, Submodule.mem_sup] at hz
    obtain ⟨u_im, hu_im, w₀, hw₀, rfl⟩ := hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu_im
    let n : ℤ := ⌊c⌋
    have hcn_abs : |c - n| ≤ 1 := abs_le.mpr
      ⟨by linarith [Int.floor_le c], by linarith [Int.lt_floor_add_one c]⟩
    let u_rem : EuclideanSpace ℝ (Fin k) := (c - n) • bR im
    let pW : EuclideanSpace ℝ (Fin k) := W.starProjection u_rem
    let pOrth : EuclideanSpace ℝ (Fin k) := Wᗮ.starProjection u_rem
    have hp_sum : pW + pOrth = u_rem := W.starProjection_add_starProjection_orthogonal u_rem
    have hpW_mem : pW ∈ W := W.starProjection_apply_mem u_rem
    obtain ⟨v₀, hv₀, hv₀_norm⟩ := ih (Nat.le_of_succ_le hm) (w₀ + pW) (W.add_mem hw₀ hpW_mem)
    refine ⟨n • bR im + v₀, ?_, ?_⟩
    · rw [hsplit, image_insert_eq]
      exact add_mem (zsmul_mem (subset_span (mem_insert _ _)) n)
        (span_mono (subset_insert _ _) hv₀)
    · have hdiff : (c • bR im + w₀) - (n • bR im + v₀) = ((w₀ + pW) - v₀) + pOrth := by
        have hsub : c • bR im - n • bR im = u_rem := by
          change c • bR im - n • bR im = (c - n) • bR im; rw [sub_smul, Int.cast_smul_eq_zsmul]
        calc
          (c • bR im + w₀) - (n • bR im + v₀) = (c • bR im - n • bR im) + (w₀ - v₀) := by abel
          _ = (pW + pOrth) + (w₀ - v₀) := by rw [hsub, ← hp_sum]
          _ = ((w₀ + pW) - v₀) + pOrth := by abel
      have h_in_W : (w₀ + pW) - v₀ ∈ W :=
        W.sub_mem (W.add_mem hw₀ hpW_mem) (span_subset_span ℤ ℝ Sm hv₀)
      have horth : inner ℝ ((w₀ + pW) - v₀) pOrth = 0 := by
        rw [real_inner_comm]
        exact (W.mem_orthogonal' pOrth).mp (Wᗮ.starProjection_apply_mem u_rem) _ h_in_W
      have hpOrth_le : ‖pOrth‖ ≤ basisRadius b := by
        calc
          ‖pOrth‖ ≤ ‖u_rem‖ := Wᗮ.norm_starProjection_apply_le u_rem
          _ = |c - n| * ‖(b im : EuclideanSpace ℝ (Fin k))‖ := by
              change ‖(c - n) • bR im‖ = _
              rw [norm_smul, Real.norm_eq_abs, Basis.ofZLatticeBasis_apply]
          _ ≤ 1 * basisRadius b := mul_le_mul hcn_abs
              (norm_le_basisRadius b im) (norm_nonneg _) zero_le_one
          _ = basisRadius b := one_mul _
      have hpOrth_sq : ‖pOrth‖ ^ 2 ≤ basisRadius b ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (basisRadius_nonneg b)).mpr hpOrth_le
      rw [hdiff, norm_add_sq_real, horth, mul_zero, add_zero, Nat.cast_succ, add_mul, one_mul]
      linarith

/-- Translation-subgroup form of the codiameter bound: every pair `x, y ∈ ℝ^k` has a
`translationSubgroup L.toAddSubgroup`-orbit representative of `x` within `√k * basisRadius b` of
`y`. -/
theorem exists_dist_translationSubgroup_le_sqrt_mul_basisRadius
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin k))} [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin k) ℤ L) (x y : EuclideanSpace ℝ (Fin k)) :
    ∃ g ∈ translationSubgroup L.toAddSubgroup, dist (g x) y ≤ Real.sqrt k * basisRadius b := by
  obtain ⟨v, hvL, hdist⟩ := exists_dist_add_le_sqrt_mul_basisRadius b x y
  exact ⟨IsometryEquiv.addLeft v, ⟨v, hvL, rfl⟩, by simpa [add_comm] using hdist⟩

end Invariants

/-! ### Uniform basis word-length estimate -/

section UniformWordLength

/-- **Dirichlet simultaneous approximation on $[0, 1)^k$**: for any `c : Fin k → ℝ` and integer
`Q ≥ 1`, there exist `q : ℕ` (`1 ≤ q ≤ Q ^ k`) and `m : Fin k → ℤ` such that
`|(q : ℝ) * c i - m i| ≤ 1 / Q` for every `i : Fin k`. -/
private theorem exists_simultaneous_dirichlet {k Q : ℕ} (hQ : 0 < Q) (c : Fin k → ℝ) :
    ∃ (q : ℕ) (m : Fin k → ℤ), 1 ≤ q ∧ q ≤ Q ^ k ∧
      ∀ i : Fin k, |(q : ℝ) * c i - m i| ≤ (1 : ℝ) / Q := by
  have hQ_real : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let cell : (Fin k → ℝ) → (Fin k → Fin Q) := fun x i ↦
    ⟨⌊Int.fract (x i) * Q⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hQ_real.le)).mpr
      (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (x i)) hQ_real)⟩
  obtain ⟨a, b, hab, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Q ^ k + 1) ↦ cell fun i ↦ (t.1 : ℝ) * c i) (by simp)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hcell.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
  have hlt_val : a.1 < b.1 := hlt
  let q : ℕ := b.1 - a.1
  have hq_le : q ≤ Q ^ k := by have := Nat.lt_succ_iff.mp b.2; omega
  refine ⟨q, fun i ↦ ⌊(b.1 : ℝ) * c i⌋ - ⌊(a.1 : ℝ) * c i⌋, by omega, hq_le, fun i ↦ ?_⟩
  have hci := congrArg (fun f : Fin k → Fin Q ↦ (f i).1) hcell
  dsimp only [cell] at hci
  let fb : ℝ := Int.fract ((b.1 : ℝ) * c i)
  let fa : ℝ := Int.fract ((a.1 : ℝ) * c i)
  have hfb_lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((b.1 : ℝ) * c i)) hQ_real.le)
  have hfb_hi := Nat.lt_floor_add_one (fb * Q)
  have hfa_lo := Nat.floor_le (mul_nonneg (Int.fract_nonneg ((a.1 : ℝ) * c i)) hQ_real.le)
  have hfa_hi := Nat.lt_floor_add_one (fa * Q)
  change ⌊fa * Q⌋₊ = ⌊fb * Q⌋₊ at hci
  rw [← hci] at hfb_lo hfb_hi
  have habs_fract : |fb - fa| ≤ (1 : ℝ) / Q := by
    rw [le_div_iff₀ hQ_real, ← abs_of_pos hQ_real, ← abs_mul, abs_le]
    constructor <;> linarith
  have hident : (q : ℝ) * c i - ((⌊(b.1 : ℝ) * c i⌋ - ⌊(a.1 : ℝ) * c i⌋ : ℤ) : ℝ) = fb - fa := by
    dsimp only [fb, fa, Int.fract]; rw [Nat.cast_sub hlt_val.le]; push_cast; ring
  rwa [hident]

/-- If a sequence of Euclidean lattices `L_j` with `ℤ`-bases `b_j` has shortest vector at least
`τ > 0` and `(b_j i)` converges to `b_inf i` in `EuclideanSpace ℝ (Fin k)` for each `i`, then
`b_inf` is `ℝ`-linearly independent. -/
private theorem linearIndependent_limit_of_shortestVector {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {L : ℕ → Submodule ℤ (EuclideanSpace ℝ (Fin k))} (b : ∀ j, Basis (Fin k) ℤ (L j))
    (hshort : ∀ j, ∀ w ∈ L j, w ≠ 0 → τ ≤ ‖w‖) {b_inf : Fin k → EuclideanSpace ℝ (Fin k)}
    (hlim : ∀ i : Fin k, Tendsto (fun j ↦ (b j i : EuclideanSpace ℝ (Fin k))) atTop (𝓝 (b_inf i))) :
    LinearIndependent ℝ b_inf := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! hg_ne
  obtain ⟨i₀, hi₀⟩ := hg_ne
  let M : ℝ := ∑ i : Fin k, ‖b_inf i‖
  obtain ⟨Q, hQ_gt⟩ := exists_nat_gt (2 * M / τ + 1)
  have hQ_gt1 : (1 : ℝ) < Q := by
    have : 0 ≤ 2 * M / τ :=
      div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hτ.le
    linarith
  have hQ_pos : 0 < Q := by exact_mod_cast (zero_lt_one.trans hQ_gt1)
  have hQ_real : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  let c : Fin k → ℝ := fun i ↦ g i / g i₀
  obtain ⟨q, m, hq1, _, hdir⟩ := exists_simultaneous_dirichlet hQ_pos c
  have hm_i0 : m i₀ = q := by
    have hd0 := hdir i₀; rw [show c i₀ = 1 from div_self hi₀, mul_one] at hd0
    have hint : |(q : ℤ) - m i₀| < 1 := by
      exact_mod_cast hd0.trans_lt ((div_lt_one hQ_real).mpr hQ_gt1)
    exact (sub_eq_zero.mp (Int.abs_lt_one_iff.mp hint)).symm
  let w : ℕ → EuclideanSpace ℝ (Fin k) :=
    fun j ↦ ∑ i : Fin k, m i • (b j i : EuclideanSpace ℝ (Fin k))
  let w_inf : EuclideanSpace ℝ (Fin k) := ∑ i : Fin k, (m i : ℝ) • b_inf i
  have hw_tendsto : Tendsto w atTop (𝓝 w_inf) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ by
      simpa [Int.cast_smul_eq_zsmul] using (hlim i).const_smul (m i : ℝ)
  have hc_sum : ∑ i : Fin k, c i • b_inf i = 0 := by
    have h1 : (g i₀)⁻¹ • ∑ i : Fin k, g i • b_inf i = 0 := by rw [hg, smul_zero]
    rw [Finset.smul_sum] at h1; simpa [c, div_eq_inv_mul, smul_smul] using h1
  have hw_inf_eq : w_inf = ∑ i : Fin k, ((m i : ℝ) - (q : ℝ) * c i) • b_inf i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    have hq_sum : ∑ i : Fin k, ((q : ℝ) * c i) • b_inf i = 0 := by
      simp_rw [mul_smul, ← Finset.smul_sum, hc_sum, smul_zero]
    rw [hq_sum, sub_zero]
  have hw_inf_norm : ‖w_inf‖ < τ := by
    calc
      ‖w_inf‖ ≤ ∑ i : Fin k, ‖((m i : ℝ) - (q : ℝ) * c i) • b_inf i‖ :=
          hw_inf_eq ▸ norm_sum_le _ _
      _ = ∑ i : Fin k, |(q : ℝ) * c i - m i| * ‖b_inf i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ∑ i : Fin k, ((1 : ℝ) / Q) * ‖b_inf i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdir i) (norm_nonneg _)
      _ = M / Q := by rw [← Finset.mul_sum, one_div_mul_eq_div]
      _ < τ := by
          rw [div_lt_iff₀ hQ_real]
          have := (div_lt_iff₀ hτ).mp (show 2 * M / τ < Q by linarith)
          have : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          linarith
  have hw_ge : ∀ j, τ ≤ ‖w j‖ := fun j ↦ by
    let u_j : L j := ∑ i : Fin k, m i • b j i
    have hu_ne : (u_j : EuclideanSpace ℝ (Fin k)) ≠ 0 := fun h0 ↦ by
      have hrepr := congrArg (fun x : L j ↦ (b j).repr x i₀)
        (Subtype.val_injective (h0.trans (L j).coe_zero.symm))
      have hsum_repr : (b j).repr u_j i₀ = m i₀ := by
        classical simp [u_j, map_sum, Basis.repr_self, Finsupp.single_apply]
      rw [hsum_repr, map_zero, Finsupp.zero_apply] at hrepr; omega
    simpa [u_j, w] using hshort j _ u_j.2 hu_ne
  exact hw_inf_norm.not_ge (ge_of_tendsto hw_tendsto.norm (Eventually.of_forall hw_ge))

private theorem exists_basisWordLength_le_aux (k : ℕ) {τ : ℝ} (hτ : 0 < τ) (lam R : ℝ≥0) :
    ∃ C : ℕ, ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology L]
      [IsZLattice ℝ L] (b : Basis (Fin k) ℤ L),
      (∀ w ∈ L, w ≠ 0 → τ ≤ ‖w‖) → basisRadius b ≤ (lam : ℝ) →
      ∀ v : L, ‖(v : EuclideanSpace ℝ (Fin k))‖ ≤ (R : ℝ) → basisWordLength b v ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun _ _ _ b _ _ v _ ↦ by simp [basisWordLength]⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  by_contra! hcontra
  choose L instDisc instZLat b hshort hrad v hv_norm hword_gt using hcontra
  let Kset : Set ((Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k)) :=
    (Set.pi Set.univ fun _ : Fin k ↦ closedBall (0 : EuclideanSpace ℝ (Fin k)) (lam : ℝ)) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin k)) (R : ℝ)
  have hK_comp : IsCompact Kset :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (lam : ℝ)).prod
      (isCompact_closedBall 0 (R : ℝ))
  have hseq_mem : ∀ n,
      ((fun i ↦ (b n i : EuclideanSpace ℝ (Fin k)), (v n : EuclideanSpace ℝ (Fin k))) :
        (Fin k → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k)) ∈ Kset := fun n ↦
    ⟨fun i _ ↦ mem_closedBall_zero_iff.mpr ((norm_le_basisRadius (b n) i).trans (hrad n)),
      mem_closedBall_zero_iff.mpr (hv_norm n)⟩
  obtain ⟨⟨b_inf, v_inf⟩, -, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hseq_mem
  have hb_lim : ∀ i : Fin k,
      Tendsto (fun m ↦ (b (φ m) i : EuclideanSpace ℝ (Fin k))) atTop (𝓝 (b_inf i)) := fun i ↦
    ((continuous_apply i).tendsto _).comp hφ_lim.fst_nhds
  have hb_indep : LinearIndependent ℝ b_inf :=
    linearIndependent_limit_of_shortestVector hτ (fun m ↦ b (φ m)) (fun m ↦ hshort (φ m)) hb_lim
  let bR_inf : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    basisOfLinearIndependentOfCardEqFinrank hb_indep (by simp)
  have hbR_inf_apply : ∀ i : Fin k, bR_inf i = b_inf i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hb_indep _)
  let e_lin : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    bR_inf.equivFun.symm.toContinuousLinearEquiv
  let Nop : ℝ := ‖(e_lin.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))‖
  have hdiff_lim : Tendsto (fun m ↦ ∑ i : Fin k,
      ‖(b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i‖) atTop (𝓝 0) := by
    have hsum0 : (∑ i : Fin k, ‖b_inf i - b_inf i‖) = 0 := by simp
    exact hsum0 ▸ tendsto_finsetSum Finset.univ fun i _ ↦
      ((hb_lim i).sub (tendsto_const_nhds (x := b_inf i))).norm
  have hev_small : ∀ᶠ m in atTop,
      ∑ i : Fin k, ‖(b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i‖ ≤ (2 * (Nop + 1))⁻¹ :=
    hdiff_lim.eventually (ge_mem_nhds (inv_pos.mpr (by positivity)))
  have hv_bdd_ev : ∀ᶠ m in atTop,
      ‖(v (φ m) : EuclideanSpace ℝ (Fin k))‖ ≤ ‖v_inf‖ + 1 :=
    hφ_lim.snd_nhds.norm.eventually (ge_mem_nhds (lt_add_one ‖v_inf‖))
  obtain ⟨M₀, hM₀⟩ := (hev_small.and hv_bdd_ev).exists_forall_of_atTop
  have hcoord_bdd : ∀ m ≥ M₀,
      ‖(fun i : Fin k ↦ ((b (φ m)).repr (v (φ m)) i : ℝ))‖ ≤ 2 * (Nop + 1) * (‖v_inf‖ + 1) := by
    intro m hm
    let α : Fin k → ℝ := fun i ↦ ((b (φ m)).repr (v (φ m)) i : ℝ)
    have hv_expand : (v (φ m) : EuclideanSpace ℝ (Fin k)) =
        ∑ i : Fin k, α i • (b (φ m) i : EuclideanSpace ℝ (Fin k)) := by
      have h1 := congrArg (L (φ m)).subtype ((b (φ m)).sum_repr (v (φ m)))
      simp only [map_sum, LinearMap.map_smul_of_tower, coe_subtype] at h1
      simpa [α, Int.cast_smul_eq_zsmul] using h1.symm
    have he_lin_α : e_lin α = ∑ i : Fin k, α i • b_inf i := by
      change bR_inf.equivFun.symm α = _; rw [Basis.equivFun_symm_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hbR_inf_apply]
    have hsplit_vec : e_lin α = (v (φ m) : EuclideanSpace ℝ (Fin k)) -
        ∑ i : Fin k, α i • ((b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i) := by
      rw [he_lin_α, hv_expand]; simp only [smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
    have hrem_norm : ‖∑ i : Fin k, α i • ((b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i)‖ ≤
        ‖α‖ * (2 * (Nop + 1))⁻¹ := by
      calc
        ‖∑ i : Fin k, α i • ((b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i)‖
          ≤ ∑ i : Fin k, ‖α i‖ * ‖(b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_smul _ _)
        _ ≤ ∑ i : Fin k, ‖α‖ * ‖(b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (norm_le_pi_norm α i) (norm_nonneg _)
        _ ≤ ‖α‖ * (2 * (Nop + 1))⁻¹ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hM₀ m hm).1 (norm_nonneg α)
    have hNop_nonneg : 0 ≤ Nop := norm_nonneg _
    have hα_le : ‖α‖ ≤ (Nop + 1) * ((‖v_inf‖ + 1) + ‖α‖ * (2 * (Nop + 1))⁻¹) := by
      calc
        ‖α‖ = ‖e_lin.symm (e_lin α)‖ := congrArg norm (e_lin.symm_apply_apply α).symm
        _ ≤ Nop * ‖e_lin α‖ :=
            (e_lin.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ)).le_opNorm (e_lin α)
        _ ≤ (Nop + 1) * ‖e_lin α‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (Nop + 1) * (‖(v (φ m) : EuclideanSpace ℝ (Fin k))‖ +
              ‖∑ i : Fin k, α i • ((b (φ m) i : EuclideanSpace ℝ (Fin k)) - b_inf i)‖) :=
            mul_le_mul_of_nonneg_left (hsplit_vec ▸ norm_sub_le _ _) (by positivity)
        _ ≤ (Nop + 1) * ((‖v_inf‖ + 1) + ‖α‖ * (2 * (Nop + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add (hM₀ m hm).2 hrem_norm) (by positivity)
    have hpos : 0 < Nop + 1 := by positivity
    have hsimp : (Nop + 1) * (‖α‖ * (2 * (Nop + 1))⁻¹) = ‖α‖ / 2 := by field_simp [hpos.ne']
    linarith
  obtain ⟨B_nat, hB_nat⟩ := exists_nat_gt ((k : ℝ) * (2 * (Nop + 1) * (‖v_inf‖ + 1)))
  let m₁ : ℕ := max M₀ B_nat
  have hwl_le : (basisWordLength (b (φ m₁)) (v (φ m₁)) : ℝ) ≤
      (k : ℝ) * (2 * (Nop + 1) * (‖v_inf‖ + 1)) := by
    rw [basisWordLength_def, Nat.cast_sum]
    calc
      ∑ i : Fin k, (((b (φ m₁)).repr (v (φ m₁)) i).natAbs : ℝ)
        = ∑ i : Fin k, ‖((b (φ m₁)).repr (v (φ m₁)) i : ℝ)‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      _ ≤ ∑ _i : Fin k, ‖(fun j : Fin k ↦ (((b (φ m₁)).repr (v (φ m₁)) j : ℝ)))‖ :=
            Finset.sum_le_sum fun i _ ↦
              norm_le_pi_norm (fun j : Fin k ↦ (((b (φ m₁)).repr (v (φ m₁)) j : ℝ))) i
      _ ≤ ∑ _i : Fin k, (2 * (Nop + 1) * (‖v_inf‖ + 1)) :=
            Finset.sum_le_sum fun _ _ ↦ hcoord_bdd m₁ (le_max_left _ _)
      _ = (k : ℝ) * (2 * (Nop + 1) * (‖v_inf‖ + 1)) := by simp
  have hm₁_B : B_nat ≤ φ m₁ := (le_max_right M₀ B_nat).trans (hφ_mono.id_le m₁)
  exact (hwl_le.trans_lt (hB_nat.trans_le (Nat.cast_le.mpr hm₁_B))).not_gt
    (Nat.cast_lt.mpr (hword_gt (φ m₁)))

/-- **Uniform basis word-length estimate**: for any dimension `k : ℕ`, shortest-vector lower bound
`0 < τ`, basis-radius upper bound `0 ≤ lam`, and norm bound `0 ≤ R`, there exists `C : ℕ` depending
only on `(k, τ, lam, R)` such that for every Euclidean lattice `L` in `EuclideanSpace ℝ (Fin k)`
with `ℤ`-basis `b` satisfying `(∀ w ∈ L, w ≠ 0 → τ ≤ ‖w‖)` and `basisRadius b ≤ lam`, every
`v : L` with `‖v‖ ≤ R` satisfies `basisWordLength b v ≤ C`. -/
theorem exists_basisWordLength_le (k : ℕ) {τ lam R : ℝ}
    (hτ : 0 < τ) (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∃ C : ℕ, ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology L]
      [IsZLattice ℝ L] (b : Basis (Fin k) ℤ L), (∀ w ∈ L, w ≠ 0 → τ ≤ ‖w‖) →
      basisRadius b ≤ lam → ∀ v : L, ‖(v : EuclideanSpace ℝ (Fin k))‖ ≤ R →
      basisWordLength b v ≤ C := by
  lift lam to ℝ≥0 using hlam
  lift R to ℝ≥0 using hR
  exact exists_basisWordLength_le_aux k hτ lam R

/-- Specialization of `PaperLib.EuclideanLattice.exists_basisWordLength_le` in positive dimension
`0 < k` phrased directly in terms of `τ ≤ shortestVector L`. -/
theorem exists_basisWordLength_le_of_shortestVector {k : ℕ} (hk : 0 < k) {τ lam R : ℝ}
    (hτ : 0 < τ) (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    ∃ C : ℕ, ∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin k))) [DiscreteTopology L]
      [IsZLattice ℝ L] (b : Basis (Fin k) ℤ L), τ ≤ shortestVector L →
      basisRadius b ≤ lam → ∀ v : L, ‖(v : EuclideanSpace ℝ (Fin k))‖ ≤ R →
      basisWordLength b v ≤ C := by
  obtain ⟨C, hC⟩ := exists_basisWordLength_le k hτ hlam hR
  exact ⟨C, fun L _ _ b hτL hrad v hv ↦ hC L b ((le_shortestVector_iff hk).mp hτL) hrad v hv⟩

end UniformWordLength

/-! ### Concrete Euclidean lattice witnesses -/

section Witnesses

/-- The standard integer lattice `ℤ^k` in `EuclideanSpace ℝ (Fin k)`. -/
@[expose]
def stdIntLattice (k : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
  span ℤ (Set.range (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)

/-- Definitional unfolding of `PaperLib.EuclideanLattice.stdIntLattice`. -/
theorem stdIntLattice_def (k : ℕ) :
    stdIntLattice k = span ℤ (Set.range (EuclideanSpace.basisFun (Fin k) ℝ).toBasis) := rfl

/-- `stdIntLattice k` carries the discrete subspace topology. -/
instance instDiscreteTopologyStdIntLattice (k : ℕ) : DiscreteTopology (stdIntLattice k) := by
  rw [stdIntLattice_def]; infer_instance

/-- `stdIntLattice k` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin k)`. -/
instance instIsZLatticeStdIntLattice (k : ℕ) : IsZLattice ℝ (stdIntLattice k) where
  span_top := by rw [stdIntLattice_def]; exact ZSpan.span_top _

/-- Membership characterization for `stdIntLattice k`: `x ∈ stdIntLattice k` iff every coordinate
`x i` is an integer. -/
@[grind =]
theorem mem_stdIntLattice_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ stdIntLattice k ↔ ∀ i : Fin k, ∃ m : ℤ, x i = m := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  rw [stdIntLattice_def, b.mem_span_iff_repr_mem ℤ]
  exact forall_congr' fun i ↦ ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simpa [b] using hm.symm⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by simpa [b] using hm.symm⟩⟩

/-- Canonical `ℤ`-basis of `stdIntLattice k`. -/
@[expose]
def stdIntBasis (k : ℕ) : Basis (Fin k) ℤ (stdIntLattice k) :=
  (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.restrictScalars ℤ

@[simp]
theorem coe_stdIntBasis_apply (k : ℕ) (i : Fin k) :
    (stdIntBasis k i : EuclideanSpace ℝ (Fin k)) = EuclideanSpace.single i 1 :=
  (((EuclideanSpace.basisFun (Fin k) ℝ).toBasis).restrictScalars_apply ℤ i).trans <| by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- For `0 < k`, `stdIntBasis k` has `basisRadius = 1`. -/
@[simp]
theorem basisRadius_stdIntBasis {k : ℕ} (hk : 0 < k) : basisRadius (stdIntBasis k) = 1 := by
  refine le_antisymm ((basisRadius_le_iff (stdIntBasis k) zero_le_one).mpr fun i ↦ ?_) ?_
  · rw [coe_stdIntBasis_apply, PiLp.norm_single, norm_one]
  · have h := norm_le_basisRadius (stdIntBasis k) ⟨0, hk⟩
    rwa [coe_stdIntBasis_apply, PiLp.norm_single, norm_one] at h

/-- For `0 < k`, `stdIntLattice k` has `shortestVector = 1`. -/
@[simp]
theorem shortestVector_stdIntLattice {k : ℕ} (hk : 0 < k) :
    shortestVector (stdIntLattice k) = 1 := by
  refine le_antisymm ?_ ((le_shortestVector_iff hk).mpr fun v hvL hv0 ↦ ?_)
  · have hi0 : (stdIntBasis k ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k)) ∈ stdIntLattice k :=
      (stdIntBasis k ⟨0, hk⟩).2
    have hnorm : ‖(stdIntBasis k ⟨0, hk⟩ : EuclideanSpace ℝ (Fin k))‖ = 1 := by
      rw [coe_stdIntBasis_apply, PiLp.norm_single, norm_one]
    exact (shortestVector_le_norm hi0 (by rw [← norm_pos_iff, hnorm]; exact zero_lt_one)).trans_eq
      hnorm
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, v i ≠ 0 := by
      by_contra! hall; exact hv0 (by ext i; exact hall i)
    obtain ⟨m, hm⟩ := (mem_stdIntLattice_iff.mp hvL) i₀
    have hm0 : m ≠ 0 := fun h ↦ hi₀ (by simp [hm, h])
    have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hm0, sq_abs m] : (1 : ℤ) ≤ m ^ 2)
    have hv_sq : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact hm_sq.trans ((by rw [hm] : (m : ℝ) ^ 2 = (v i₀) ^ 2).trans_le
        (Finset.single_le_sum (f := fun i : Fin k ↦ (v i) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)))
    nlinarith [norm_nonneg v]

/-- For `0 < k`, `stdIntLattice k` has `shortestGenRadius = 1`. -/
@[simp]
theorem shortestGenRadius_stdIntLattice {k : ℕ} (hk : 0 < k) :
    shortestGenRadius (stdIntLattice k) = 1 :=
  le_antisymm
    ((shortestGenRadius_le_basisRadius (stdIntBasis k)).trans_eq (basisRadius_stdIntBasis hk))
    ((shortestVector_stdIntLattice hk).symm.trans_le
      (shortestVector_le_shortestGenRadius (stdIntLattice k) hk))

/-- Scaled integer lattice `(k + 1)⁻¹ • ℤ^k` in `EuclideanSpace ℝ (Fin k)` whose codiameter is at
most `1` in every dimension `k : ℕ`. -/
@[expose]
def unitCodiameterLattice (k : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
  span ℤ (Set.range fun i : Fin k ↦ ((k : ℝ) + 1)⁻¹ • EuclideanSpace.basisFun (Fin k) ℝ i)

/-- Definitional unfolding of `PaperLib.EuclideanLattice.unitCodiameterLattice`. -/
theorem unitCodiameterLattice_def (k : ℕ) :
    unitCodiameterLattice k =
      span ℤ (Set.range fun i : Fin k ↦ ((k : ℝ) + 1)⁻¹ • EuclideanSpace.basisFun (Fin k) ℝ i) :=
  rfl

private def unitCodiameterRealBasis (k : ℕ) : Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
  ((EuclideanSpace.basisFun (Fin k) ℝ).toBasis).unitsSMul
    fun _ ↦ Units.mk0 (((k : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity))

private theorem unitCodiameterLattice_eq_span_basis (k : ℕ) :
    unitCodiameterLattice k = span ℤ (Set.range (unitCodiameterRealBasis k)) := by
  rw [unitCodiameterLattice_def]; congr 1; ext x
  simp [unitCodiameterRealBasis, Basis.unitsSMul_apply]

/-- `unitCodiameterLattice k` carries the discrete subspace topology. -/
instance instDiscreteTopologyUnitCodiameterLattice (k : ℕ) :
    DiscreteTopology (unitCodiameterLattice k) := by
  rw [unitCodiameterLattice_eq_span_basis]; infer_instance

/-- `unitCodiameterLattice k` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin k)`. -/
instance instIsZLatticeUnitCodiameterLattice (k : ℕ) :
    IsZLattice ℝ (unitCodiameterLattice k) where
  span_top := by rw [unitCodiameterLattice_eq_span_basis]; exact ZSpan.span_top _

/-- Every pair `x, y ∈ EuclideanSpace ℝ (Fin k)` admits a translate by
`v ∈ unitCodiameterLattice k` within Euclidean distance `≤ 1` of `y`. -/
theorem exists_dist_add_le_one_unitCodiameterLattice (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin k)) :
    ∃ v ∈ unitCodiameterLattice k, dist (x + v) y ≤ 1 := by
  let e : unitCodiameterLattice k ≃ₗ[ℤ] span ℤ (Set.range (unitCodiameterRealBasis k)) :=
    LinearEquiv.ofEq _ _ (unitCodiameterLattice_eq_span_basis k)
  let b : Basis (Fin k) ℤ (unitCodiameterLattice k) :=
    ((unitCodiameterRealBasis k).restrictScalars ℤ).map e.symm
  have hrad : basisRadius b ≤ ((k : ℝ) + 1)⁻¹ := by
    refine (basisRadius_le_iff b (by positivity)).mpr fun i ↦ ?_
    have hbi : (b i : EuclideanSpace ℝ (Fin k)) =
        ((k : ℝ) + 1)⁻¹ • EuclideanSpace.single i 1 := by
      rw [Basis.map_apply, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
        Basis.restrictScalars_apply, unitCodiameterRealBasis, Basis.unitsSMul_apply,
        Units.smul_def, Units.val_mk0, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [hbi, norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  obtain ⟨v, hvL, hdist⟩ := exists_dist_add_le_sqrt_mul_basisRadius b x y
  refine ⟨v, hvL, hdist.trans ?_⟩
  have hsqrt_le : Real.sqrt k ≤ (k : ℝ) + 1 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      (by rw [Real.sq_sqrt hk0]; nlinarith)
  exact (mul_le_mul hsqrt_le hrad (basisRadius_nonneg b) (by positivity)).trans_eq
    (mul_inv_cancel₀ (by positivity))

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `stdIntLattice 2` is a nontrivial Euclidean
lattice with `shortestVector = 1`, `basisRadius = 1`, `shortestGenRadius = 1`, and uniform-lattice
translation subgroup in `(EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))`, whereas
`(⊥ : Submodule ℤ _)` is not a full-rank `ℤ`-lattice. -/
theorem exists_nontrivial_euclideanLattice_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ shortestVector (stdIntLattice 2) = 1 ∧
      basisRadius (stdIntBasis 2) = 1 ∧ shortestGenRadius (stdIntLattice 2) = 1 ∧
      (translationSubgroup (stdIntLattice 2).toAddSubgroup).IsUniformLattice ∧
      ¬ IsZLattice ℝ (⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨inferInstance, shortestVector_stdIntLattice two_pos, basisRadius_stdIntBasis two_pos,
    shortestGenRadius_stdIntLattice two_pos,
    isUniformLattice_translationSubgroup_of_isZLattice (stdIntLattice 2),
    fun h ↦ (bot_ne_top : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
      (by simpa [Submodule.bot_coe] using h.span_top)⟩

end Witnesses
end EuclideanLattice
end PaperLib
end
end
