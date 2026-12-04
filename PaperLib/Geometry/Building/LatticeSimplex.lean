module

public import PaperLib.Geometry.Building.LatticeBuilding
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

/-!
# Bruhat–Tits Lattice Buildings: Simplices, Adapted Bases, and Ultrametric Norm Classes

Extending `PaperLib.Geometry.Building.LatticeBuilding`, this module develops the simplicial
structure of the Bruhat–Tits building of `PGL_n(K)` and the Goldman–Iwahori space of ultrametric
norms modulo homothety:

1. **Pointed `k`-simplices** (`BruhatTits.PointedSimplex`): strictly increasing cyclic lattice
   chains `π • M_k < M_0 < ⋯ < M_k`, vertex maps and vertex finsets, vertex injectivity under
   `[FaithfulSMul 𝒪 K]` and `Irreducible π`, `GL (Fin n) K`-action, and pairwise `π`-adjacency.
2. **Unpointed simplices, faces, and subcomplexes** (`BruhatTits.IsLatticeSimplex`,
   `BruhatTits.LatticeSimplex`, `BruhatTits.SimplicialSubcomplex`): dimension, vertices, maximal
   simplices, face partial order, downward closure, `GL (Fin n) K`-action, and connectedness.
3. **Standard simplices, adapted bases, and simplex types** (`BruhatTits.stdPointedVertex`,
   `BruhatTits.diagMatrix`, `BruhatTits.diagLattice`, `BruhatTits.stdMaximalSimplex`,
   `BruhatTits.stdTwoStepEdge`, `BruhatTits.IsAdaptedBasis`, `BruhatTits.simplexType`).
4. **Ultrametric norms modulo homothety** (`BruhatTits.UltrametricNorm`,
   `BruhatTits.UltrametricNorm.supNorm`, `BruhatTits.NormHomothetic`, `BruhatTits.NormClass`).
5. **Positive and negative witnesses** over `(ℤ, ℚ)` at `n = 2, π = 2` and over `ℚ_[p]`.

## Main declarations

* `BruhatTits.PointedSimplex`, `BruhatTits.PointedSimplex.vertices`,
  `BruhatTits.PointedSimplex.vertexSet`, `BruhatTits.PointedSimplex.vertices_injective`,
  `BruhatTits.instMulActionGLPointedSimplex`, `BruhatTits.PointedSimplex.isAdjacent_of_ne_vertices`,
  `BruhatTits.PointedSimplex.isAdjacent_of_ne`.
* `BruhatTits.IsLatticeSimplex`, `BruhatTits.isLatticeSimplex_of_subset`,
  `BruhatTits.LatticeSimplex`, `BruhatTits.LatticeSimplex.dim`,
  `BruhatTits.LatticeSimplex.IsVertex`, `BruhatTits.LatticeSimplex.IsMaximal`,
  `BruhatTits.LatticeSimplex.IsFace`, `BruhatTits.instMulActionGLLatticeSimplex`,
  `BruhatTits.SimplicialSubcomplex`, `BruhatTits.SimplicialSubcomplex.IsConnected`.
* `BruhatTits.stdPointedVertex`, `BruhatTits.diagMatrix`, `BruhatTits.diagLattice`,
  `BruhatTits.stdMaximalSimplex`, `BruhatTits.stdTwoStepEdge`, `BruhatTits.IsAdaptedBasis`,
  `BruhatTits.simplexType`, `BruhatTits.sum_simplexType`.
* `BruhatTits.UltrametricNorm`, `BruhatTits.UltrametricNorm.supNorm`,
  `BruhatTits.instMulActionGLUltrametricNorm`, `BruhatTits.NormHomothetic`,
  `BruhatTits.normHomotheticSetoid`, `BruhatTits.NormClass`, `BruhatTits.NormClass.mk`,
  `BruhatTits.instMulActionGLNormClass`.
* `BruhatTits.stdMaximalSimplexIntRatTwo`, `BruhatTits.stdTwoStepEdgeIntRatTwo`,
  `BruhatTits.padicSupNorm`, `BruhatTits.not_isLatticeSimplex_two_nonAdjacent`,
  `BruhatTits.not_exists_ultrametricNorm_firstCoord`.
-/

public section

open Matrix
open scoped Pointwise

namespace BruhatTits

/-! ### 1. Pointed `k`-simplices -/

section PointedSimplex

variable (𝒪 K : Type*) [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] (π : 𝒪) (n k : ℕ)

/-- A **pointed `k`-simplex** in the Bruhat–Tits lattice building of `PGL_n(K)` for parameter
`π : 𝒪`: a strictly increasing chain `M_0 < ⋯ < M_k` with `π • M_k < M_0`. -/
structure PointedSimplex : Type _ where
  /-- Strictly increasing chain of `k + 1` full-rank `𝒪`-lattices. -/
  lattices : Fin (k + 1) → FullRankLattice 𝒪 K n
  /-- Strict monotonicity `M_0 < M_1 < ⋯ < M_k`. -/
  strictMono : StrictMono lattices
  /-- Strict periodicity inclusion `π • M_k < M_0`. -/
  periodic_lt : π • (lattices (Fin.last k)).toSubmodule < (lattices 0).toSubmodule

variable {𝒪 K π n k}

/-- Two pointed `k`-simplices are equal iff their lattice chains coincide. -/
@[ext]
theorem PointedSimplex.ext {σ₁ σ₂ : PointedSimplex 𝒪 K π n k}
    (h : σ₁.lattices = σ₂.lattices) : σ₁ = σ₂ := by cases σ₁; cases σ₂; cases h; rfl

/-- Ordered tuple of homothety vertices of a pointed `k`-simplex. -/
def PointedSimplex.vertices (σ : PointedSimplex 𝒪 K π n k) : Fin (k + 1) → LatticeVertex 𝒪 K n :=
  fun i ↦ LatticeVertex.mk (σ.lattices i)

/-- Unfolding equality for `PointedSimplex.vertices`. -/
theorem PointedSimplex.vertices_def (σ : PointedSimplex 𝒪 K π n k) :
    σ.vertices = fun i ↦ LatticeVertex.mk (σ.lattices i) := by rfl

/-- Evaluation formula for `PointedSimplex.vertices`. -/
@[simp, grind =]
theorem PointedSimplex.vertices_apply (σ : PointedSimplex 𝒪 K π n k) (i : Fin (k + 1)) :
    σ.vertices i = LatticeVertex.mk (σ.lattices i) := by rfl

/-- Underlying finite set of Bruhat–Tits vertices of a pointed `k`-simplex. -/
noncomputable def PointedSimplex.vertexSet (σ : PointedSimplex 𝒪 K π n k) :
    Finset (LatticeVertex 𝒪 K n) := (Set.finite_range σ.vertices).toFinset

/-- Unfolding equality for `PointedSimplex.vertexSet`. -/
theorem PointedSimplex.vertexSet_def (σ : PointedSimplex 𝒪 K π n k) :
    σ.vertexSet = (Set.finite_range σ.vertices).toFinset := by rfl

/-- Membership characterization of `PointedSimplex.vertexSet`. -/
@[simp, grind =]
theorem PointedSimplex.mem_vertexSet_iff (σ : PointedSimplex 𝒪 K π n k)
    {v : LatticeVertex 𝒪 K n} : v ∈ σ.vertexSet ↔ ∃ i : Fin (k + 1), σ.vertices i = v := by
  rw [PointedSimplex.vertexSet_def, Set.Finite.mem_toFinset, Set.mem_range]

/-- The vertex set of any pointed `k`-simplex is nonempty. -/
theorem PointedSimplex.vertexSet_nonempty (σ : PointedSimplex 𝒪 K π n k) :
    σ.vertexSet.Nonempty := ⟨σ.vertices 0, (PointedSimplex.mem_vertexSet_iff σ).2 ⟨0, rfl⟩⟩

/-- When `σ.vertices` is injective, `σ.vertexSet` has cardinality `k + 1`. -/
theorem PointedSimplex.vertexSet_card_eq (σ : PointedSimplex 𝒪 K π n k)
    (hinj : Function.Injective σ.vertices) : σ.vertexSet.card = k + 1 := by
  classical
  have hEq : σ.vertexSet = Finset.univ.image σ.vertices := by ext v; simp
  rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private theorem pointwise_smul_mono {M₁ M₂ : Submodule 𝒪 (Fin n → K)} (h : M₁ ≤ M₂) (r : 𝒪) :
    r • M₁ ≤ r • M₂ := by
  intro v hv; rw [Submodule.mem_smul_pointwise_iff_exists] at hv ⊢
  rcases hv with ⟨u, hu, rfl⟩; exact ⟨u, h hu, rfl⟩

/-- Every pair of indices in a pointed `k`-simplex satisfies `π • M_j < M_i`. -/
theorem PointedSimplex.smul_lt_of_lt (σ : PointedSimplex 𝒪 K π n k) {i j : Fin (k + 1)} :
    π • (σ.lattices j).toSubmodule < (σ.lattices i).toSubmodule :=
  lt_of_le_of_lt (pointwise_smul_mono (σ.strictMono.monotone (Fin.le_last j)) π)
    (lt_of_lt_of_le σ.periodic_lt (σ.strictMono.monotone (Fin.zero_le i)))

private theorem map_mulVecLin_lt_iff (g : GL (Fin n) K) {M₁ M₂ : Submodule 𝒪 (Fin n → K)} :
    M₁.map ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) <
      M₂.map ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) ↔ M₁ < M₂ := by
  let fg := (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪
  let fg' := (Matrix.mulVecLin ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪
  have hcomp : ∀ A : Submodule 𝒪 (Fin n → K), (A.map fg).map fg' = A := by
    intro A; rw [← Submodule.map_comp]
    have hid : fg'.comp fg = LinearMap.id :=
      LinearMap.ext fun v ↦ by ext i; simp [fg, fg', Matrix.mulVec_mulVec]
    rw [hid, Submodule.map_id]
  have hiff : ∀ A B : Submodule 𝒪 (Fin n → K), A.map fg ≤ B.map fg ↔ A ≤ B :=
    fun A B ↦ ⟨fun hAB ↦ by simpa [hcomp] using Submodule.map_mono (f := fg') hAB,
      Submodule.map_mono⟩
  exact lt_iff_lt_of_le_iff_le' (hiff M₂ M₁) (hiff M₁ M₂)

/-- When `algebraMap 𝒪 K` is injective and `π : 𝒪` is irreducible, the `k + 1` vertices of a
pointed `k`-simplex are pairwise distinct. -/
theorem PointedSimplex.vertices_injective [FaithfulSMul 𝒪 K] (hπ : Irreducible π)
    (σ : PointedSimplex 𝒪 K π n k) : Function.Injective σ.vertices := by
  have hlt_ne : ∀ {i j : Fin (k + 1)}, i < j → σ.vertices i ≠ σ.vertices j := by
    intro i j hij hEq
    have hlt_ij : (σ.lattices i).toSubmodule < (σ.lattices j).toSubmodule := σ.strictMono hij
    have hn : 0 < n := by
      by_contra h0; have hne0 : n = 0 := Nat.eq_zero_of_not_pos h0; subst hne0
      refine hlt_ij.ne (Submodule.ext fun v ↦ ?_)
      rw [Subsingleton.elim v 0]; exact ⟨fun _ ↦ zero_mem _, fun _ ↦ zero_mem _⟩
    let i₀ : Fin n := ⟨0, hn⟩
    rcases LatticeVertex.mk_eq_mk_iff.1 hEq.symm with ⟨c, hc⟩
    rcases exists_smul_stdLattice (σ.lattices j) with ⟨g, hg⟩
    have hci : g • (GeneralLinearGroup.scalar (Fin n) c • stdLattice 𝒪 K n) = σ.lattices i := by
      rw [← mul_smul, ← GeneralLinearGroup.scalar_commute, mul_smul, hg, hc]
    have hlt1 : (GeneralLinearGroup.scalar (Fin n) c • stdLattice 𝒪 K n).toSubmodule <
        stdSubmodule 𝒪 K n := by
      rw [← toSubmodule_stdLattice, FullRankLattice.toSubmodule_lt_iff,
        ← smul_fullRankLattice_lt_iff g, hci, hg]; exact hlt_ij
    have hlt2 : π • stdSubmodule 𝒪 K n <
        (GeneralLinearGroup.scalar (Fin n) c • stdLattice 𝒪 K n).toSubmodule := by
      rw [← toSubmodule_stdLattice, ← map_mulVecLin_lt_iff g, ← smul_toSubmodule_eq,
        ← toSubmodule_smul_fullRankLattice, hg, hci]; exact σ.smul_lt_of_lt
    have hce : (c : K) • Pi.single i₀ (1 : K) ∈ stdSubmodule 𝒪 K n := hlt1.le <| by
      rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff,
        smul_smul, Units.inv_mul, one_smul]; exact single_one_mem_stdSubmodule i₀
    rcases hce i₀ with ⟨a, ha⟩
    have hsc : (GeneralLinearGroup.scalar (Fin n) c • stdLattice 𝒪 K n).toSubmodule =
        a • stdSubmodule 𝒪 K n :=
      toSubmodule_scalar_smul_eq_smul a c (by simpa using ha.symm) (stdLattice 𝒪 K n)
    rw [hsc] at hlt1 hlt2
    have hπe := hlt2.le (Submodule.smul_mem_pointwise_smul _ π _ (single_one_mem_stdSubmodule i₀))
    rw [Submodule.mem_smul_pointwise_iff_exists] at hπe
    rcases hπe with ⟨u, hu, huEq⟩; rcases hu i₀ with ⟨b, hb⟩
    have hfac : π = a * b := FaithfulSMul.algebraMap_injective 𝒪 K <| by
      rw [map_mul, hb]; simpa [Algebra.smul_def] using (congrFun huEq i₀).symm
    rcases hπ.isUnit_or_isUnit hfac with ⟨ua, rfl⟩ | ⟨ub, rfl⟩
    · refine hlt1.not_ge fun v hv ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
        ⟨(↑ua⁻¹ : 𝒪) • v, Submodule.smul_mem _ _ hv, by rw [smul_smul]; simp⟩
    · refine hlt2.not_ge fun v hv ↦ ?_
      rw [Submodule.mem_smul_pointwise_iff_exists] at hv ⊢; rcases hv with ⟨w, hw, rfl⟩
      exact ⟨(↑ub⁻¹ : 𝒪) • w, Submodule.smul_mem _ _ hw, by rw [smul_smul, hfac, mul_assoc]; simp⟩
  intro i j hEq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd hEq (hlt_ne hij)
  · rfl
  · exact absurd hEq.symm (hlt_ne hji)

/-- Canonical left action of `GL (Fin n) K` on pointed `k`-simplices. -/
instance instMulActionGLPointedSimplex : MulAction (GL (Fin n) K) (PointedSimplex 𝒪 K π n k) where
  smul g σ :=
    { lattices := fun i ↦ g • σ.lattices i
      strictMono := fun _ _ h ↦ (smul_fullRankLattice_lt_iff g).2 (σ.strictMono h)
      periodic_lt := by
        rw [smul_toSubmodule_eq, toSubmodule_smul_fullRankLattice, map_mulVecLin_lt_iff]
        exact σ.periodic_lt }
  one_smul σ := by ext i : 2; exact one_smul _ _
  mul_smul g₁ g₂ σ := by ext i : 2; exact mul_smul g₁ g₂ _

/-- Coordinatewise action of `GL (Fin n) K` on the lattices of a pointed simplex. -/
@[simp, grind =]
theorem PointedSimplex.smul_lattices (g : GL (Fin n) K) (σ : PointedSimplex 𝒪 K π n k)
    (i : Fin (k + 1)) : (g • σ).lattices i = g • σ.lattices i := by rfl

/-- Equivariance of `PointedSimplex.vertices` under `GL (Fin n) K`. -/
@[grind =]
theorem PointedSimplex.vertices_smul (g : GL (Fin n) K) (σ : PointedSimplex 𝒪 K π n k)
    (i : Fin (k + 1)) : (g • σ).vertices i = g • σ.vertices i := by rfl

/-- Equivariance of `PointedSimplex.vertexSet` under `GL (Fin n) K`. -/
@[simp]
theorem PointedSimplex.vertexSet_smul (g : GL (Fin n) K) (σ : PointedSimplex 𝒪 K π n k) :
    (g • σ).vertexSet = σ.vertexSet.map ⟨(g • ·), MulAction.injective g⟩ := by
  ext v; simp only [PointedSimplex.mem_vertexSet_iff, PointedSimplex.vertices_smul,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.vertices i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Distinct vertices of a pointed `k`-simplex are `π`-adjacent when `algebraMap 𝒪 K π` is a
unit. -/
theorem PointedSimplex.isAdjacent_of_ne_vertices (hπ : IsUnit (algebraMap 𝒪 K π))
    (σ : PointedSimplex 𝒪 K π n k) {i j : Fin (k + 1)} (hne : σ.vertices i ≠ σ.vertices j) :
    IsAdjacent π (σ.vertices i) (σ.vertices j) := by
  have hgt : ∀ {a b : Fin (k + 1)}, a < b → σ.vertices b ≠ σ.vertices a →
      IsAdjacent π (σ.vertices b) (σ.vertices a) := fun hab hba ↦
    ⟨hba, σ.lattices _, σ.lattices _, rfl, rfl, σ.smul_lt_of_lt.le, (σ.strictMono hab).le⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hgt hij hne.symm).symm hπ
  · exact absurd rfl hne
  · exact hgt hji hne

/-- Under `[FaithfulSMul 𝒪 K]`, `IsUnit (algebraMap 𝒪 K π)`, and `Irreducible π`, distinct indices
of a pointed `k`-simplex yield `π`-adjacent vertices. -/
theorem PointedSimplex.isAdjacent_of_ne [FaithfulSMul 𝒪 K] (hπ_unit : IsUnit (algebraMap 𝒪 K π))
    (hπ_irr : Irreducible π) (σ : PointedSimplex 𝒪 K π n k) {i j : Fin (k + 1)} (hij : i ≠ j) :
    IsAdjacent π (σ.vertices i) (σ.vertices j) :=
  σ.isAdjacent_of_ne_vertices hπ_unit fun h ↦ hij (σ.vertices_injective hπ_irr h)

end PointedSimplex

/-! ### 2. Unpointed simplices, face relation, and simplicial subcomplexes -/

section LatticeSimplex

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ}

/-- A finite set `S` of Bruhat–Tits vertices is a **`π`-lattice simplex** if it is nonempty and
equals the vertex set of some pointed `k`-simplex. -/
def IsLatticeSimplex (π : 𝒪) (S : Finset (LatticeVertex 𝒪 K n)) : Prop :=
  S.Nonempty ∧ ∃ (k : ℕ) (σ : PointedSimplex 𝒪 K π n k), σ.vertexSet = S

/-- Unfolding equality for `IsLatticeSimplex`. -/
theorem isLatticeSimplex_def (π : 𝒪) (S : Finset (LatticeVertex 𝒪 K n)) :
    IsLatticeSimplex π S =
      (S.Nonempty ∧ ∃ (k : ℕ) (σ : PointedSimplex 𝒪 K π n k), σ.vertexSet = S) := by rfl

/-- Characterization of `IsLatticeSimplex`. -/
@[simp]
theorem isLatticeSimplex_iff (π : 𝒪) (S : Finset (LatticeVertex 𝒪 K n)) :
    IsLatticeSimplex π S ↔
      S.Nonempty ∧ ∃ (k : ℕ) (σ : PointedSimplex 𝒪 K π n k), σ.vertexSet = S := Iff.rfl

/-- Every nonempty subset of a lattice simplex is again a lattice simplex. -/
theorem isLatticeSimplex_of_subset {π : 𝒪} {S₁ S₂ : Finset (LatticeVertex 𝒪 K n)}
    (hS₂ : IsLatticeSimplex π S₂) (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty) :
    IsLatticeSimplex π S₁ := by
  classical
  rcases hS₂ with ⟨-, k, σ, rfl⟩
  let I : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ σ.vertices i ∈ S₁
  have hI_ne : I.Nonempty := by
    rcases hne with ⟨v, hv⟩
    rcases (PointedSimplex.mem_vertexSet_iff σ).1 (hsub hv) with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hI_ne)
  let e : Fin (m + 1) ≃o I := I.orderIsoOfFin hm
  let τ : PointedSimplex 𝒪 K π n m :=
    ⟨fun j ↦ σ.lattices (e j).1, fun _ _ hab ↦ σ.strictMono (e.strictMono hab), σ.smul_lt_of_lt⟩
  refine (isLatticeSimplex_iff π S₁).2 ⟨hne, m, τ, ?_⟩
  ext v; rw [PointedSimplex.mem_vertexSet_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (Finset.mem_filter.1 (e j).2).2, fun hv ↦ ?_⟩
  rcases (PointedSimplex.mem_vertexSet_iff σ).1 (hsub hv) with ⟨i, rfl⟩
  exact ⟨e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, by simp [τ]⟩

/-- `GL (Fin n) K`-invariance of `IsLatticeSimplex`. -/
theorem isLatticeSimplex_map_smul_iff (π : 𝒪) (g : GL (Fin n) K)
    (S : Finset (LatticeVertex 𝒪 K n)) :
    IsLatticeSimplex π (S.map ⟨(g • ·), MulAction.injective g⟩) ↔ IsLatticeSimplex π S := by
  have fwd : ∀ (h : GL (Fin n) K) (T : Finset (LatticeVertex 𝒪 K n)),
      IsLatticeSimplex π T → IsLatticeSimplex π (T.map ⟨(h • ·), MulAction.injective h⟩) := by
    rintro h T ⟨hne, k, σ, rfl⟩
    exact ⟨hne.map, k, h • σ, PointedSimplex.vertexSet_smul h σ⟩
  refine ⟨fun h ↦ ?_, fwd g S⟩
  have hEq : (S.map ⟨(g • ·), MulAction.injective g⟩).map
      ⟨(g⁻¹ • ·), MulAction.injective g⁻¹⟩ = S := by ext v; simp
  simpa [hEq] using fwd g⁻¹ _ h

variable (𝒪 K) in
/-- An **unpointed lattice simplex** of the Bruhat–Tits building of `PGL_n(K)`. -/
structure LatticeSimplex (π : 𝒪) (n : ℕ) : Type _ where
  /-- The underlying nonempty finite set of Bruhat–Tits vertices. -/
  vertices : Finset (LatticeVertex 𝒪 K n)
  /-- Witness that `vertices` is a `π`-lattice simplex. -/
  isLatticeSimplex : IsLatticeSimplex π vertices

/-- Two unpointed lattice simplices are equal iff they have the same vertex finset. -/
@[ext]
theorem LatticeSimplex.ext {π : 𝒪} {S₁ S₂ : LatticeSimplex 𝒪 K π n}
    (h : S₁.vertices = S₂.vertices) : S₁ = S₂ := by cases S₁; cases S₂; cases h; rfl

/-- Underlying unpointed simplex of a pointed `k`-simplex. -/
noncomputable def PointedSimplex.toLatticeSimplex {π : 𝒪} {k : ℕ}
    (σ : PointedSimplex 𝒪 K π n k) : LatticeSimplex 𝒪 K π n :=
  ⟨σ.vertexSet, (isLatticeSimplex_iff π σ.vertexSet).2 ⟨σ.vertexSet_nonempty, k, σ, rfl⟩⟩

/-- Unfolding equality for `PointedSimplex.toLatticeSimplex`. -/
theorem PointedSimplex.toLatticeSimplex_def {π : 𝒪} {k : ℕ} (σ : PointedSimplex 𝒪 K π n k) :
    σ.toLatticeSimplex =
      ⟨σ.vertexSet, (isLatticeSimplex_iff π σ.vertexSet).2 ⟨σ.vertexSet_nonempty, k, σ, rfl⟩⟩ := by
  rfl

/-- Vertex finset of `σ.toLatticeSimplex`. -/
@[simp, grind =]
theorem PointedSimplex.toLatticeSimplex_vertices {π : 𝒪} {k : ℕ}
    (σ : PointedSimplex 𝒪 K π n k) : σ.toLatticeSimplex.vertices = σ.vertexSet := by rfl

/-- Every unpointed lattice simplex has a nonempty vertex set. -/
theorem LatticeSimplex.nonempty {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) : S.vertices.Nonempty :=
  S.isLatticeSimplex.1

/-- Simplicial dimension `|S| - 1` of a lattice simplex. -/
def LatticeSimplex.dim {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) : ℕ := S.vertices.card - 1

/-- Unfolding equality for `LatticeSimplex.dim`. -/
theorem LatticeSimplex.dim_def {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) :
    S.dim = S.vertices.card - 1 := by rfl

/-- Simp normal form for `LatticeSimplex.dim`. -/
@[simp, grind =]
theorem LatticeSimplex.dim_eq {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) :
    S.dim = S.vertices.card - 1 := by rfl

/-- Predicate expressing that a lattice simplex is a `0`-simplex (`card = 1`). -/
def LatticeSimplex.IsVertex {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) : Prop := S.vertices.card = 1

/-- Unfolding equality for `LatticeSimplex.IsVertex`. -/
theorem LatticeSimplex.isVertex_def {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) :
    S.IsVertex = (S.vertices.card = 1) := by rfl

/-- Characterization of `LatticeSimplex.IsVertex`. -/
@[simp, grind =]
theorem LatticeSimplex.isVertex_iff {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) :
    S.IsVertex ↔ S.vertices.card = 1 := Iff.rfl

/-- Predicate expressing that a lattice simplex is maximal (an alcove of `n` vertices). -/
def LatticeSimplex.IsMaximal {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) : Prop := S.vertices.card = n

/-- Unfolding equality for `LatticeSimplex.IsMaximal`. -/
theorem LatticeSimplex.isMaximal_def {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) :
    S.IsMaximal = (S.vertices.card = n) := by rfl

/-- Characterization of `LatticeSimplex.IsMaximal`. -/
@[simp, grind =]
theorem LatticeSimplex.isMaximal_iff {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) :
    S.IsMaximal ↔ S.vertices.card = n := Iff.rfl

/-- Face inclusion relation `S₁ ⊆ S₂` on lattice simplices. -/
def LatticeSimplex.IsFace {π : 𝒪} (S₁ S₂ : LatticeSimplex 𝒪 K π n) : Prop :=
  S₁.vertices ⊆ S₂.vertices

/-- Unfolding equality for `LatticeSimplex.IsFace`. -/
theorem LatticeSimplex.isFace_def {π : 𝒪} (S₁ S₂ : LatticeSimplex 𝒪 K π n) :
    S₁.IsFace S₂ = (S₁.vertices ⊆ S₂.vertices) := by rfl

/-- Characterization of `LatticeSimplex.IsFace`. -/
@[simp, grind =]
theorem LatticeSimplex.isFace_iff {π : 𝒪} (S₁ S₂ : LatticeSimplex 𝒪 K π n) :
    S₁.IsFace S₂ ↔ S₁.vertices ⊆ S₂.vertices := Iff.rfl

/-- Reflexivity of `LatticeSimplex.IsFace`. -/
theorem LatticeSimplex.IsFace.refl {π : 𝒪} (S : LatticeSimplex 𝒪 K π n) : S.IsFace S :=
  Finset.Subset.refl _

/-- Transitivity of `LatticeSimplex.IsFace`. -/
theorem LatticeSimplex.IsFace.trans {π : 𝒪} {S₁ S₂ S₃ : LatticeSimplex 𝒪 K π n}
    (h₁₂ : S₁.IsFace S₂) (h₂₃ : S₂.IsFace S₃) : S₁.IsFace S₃ := Finset.Subset.trans h₁₂ h₂₃

/-- Antisymmetry of `LatticeSimplex.IsFace`. -/
theorem LatticeSimplex.IsFace.antisymm {π : 𝒪} {S₁ S₂ : LatticeSimplex 𝒪 K π n}
    (h₁₂ : S₁.IsFace S₂) (h₂₁ : S₂.IsFace S₁) : S₁ = S₂ :=
  LatticeSimplex.ext (Finset.Subset.antisymm h₁₂ h₂₁)

/-- Canonical left `GL (Fin n) K`-action on unpointed lattice simplices. -/
instance instMulActionGLLatticeSimplex {π : 𝒪} :
    MulAction (GL (Fin n) K) (LatticeSimplex 𝒪 K π n) where
  smul g S :=
    ⟨S.vertices.map ⟨(g • ·), MulAction.injective g⟩,
      (isLatticeSimplex_map_smul_iff π g S.vertices).2 S.isLatticeSimplex⟩
  one_smul S := by
    ext v
    change v ∈ S.vertices.map ⟨((1 : GL (Fin n) K) • ·), MulAction.injective _⟩ ↔ v ∈ S.vertices
    simp
  mul_smul g₁ g₂ S := by
    ext v
    change v ∈ S.vertices.map ⟨((g₁ * g₂) • ·), MulAction.injective _⟩ ↔
      v ∈ (S.vertices.map ⟨(g₂ • ·), MulAction.injective _⟩).map
        ⟨(g₁ • ·), MulAction.injective _⟩
    simp [mul_smul]

/-- Vertex finset of a `GL (Fin n) K`-translated lattice simplex. -/
@[simp, grind =]
theorem LatticeSimplex.vertices_smul {π : 𝒪} (g : GL (Fin n) K) (S : LatticeSimplex 𝒪 K π n) :
    (g • S).vertices = S.vertices.map ⟨(g • ·), MulAction.injective g⟩ := by rfl

/-- Equivariance of `PointedSimplex.toLatticeSimplex` under `GL (Fin n) K`. -/
theorem PointedSimplex.toLatticeSimplex_smul {π : 𝒪} {k : ℕ} (g : GL (Fin n) K)
    (σ : PointedSimplex 𝒪 K π n k) : (g • σ).toLatticeSimplex = g • σ.toLatticeSimplex := by
  ext v; simp

/-- `GL (Fin n) K` preserves simplicial dimension. -/
theorem LatticeSimplex.dim_smul {π : 𝒪} (g : GL (Fin n) K) (S : LatticeSimplex 𝒪 K π n) :
    (g • S).dim = S.dim := by simp

/-- `GL (Fin n) K` preserves `0`-simplices. -/
theorem LatticeSimplex.isVertex_smul_iff {π : 𝒪} (g : GL (Fin n) K) (S : LatticeSimplex 𝒪 K π n) :
    (g • S).IsVertex ↔ S.IsVertex := by simp

/-- `GL (Fin n) K` preserves maximal lattice simplices. -/
theorem LatticeSimplex.isMaximal_smul_iff {π : 𝒪} (g : GL (Fin n) K)
    (S : LatticeSimplex 𝒪 K π n) : (g • S).IsMaximal ↔ S.IsMaximal := by simp

/-- `GL (Fin n) K` preserves the face relation. -/
theorem LatticeSimplex.isFace_smul_iff {π : 𝒪} (g : GL (Fin n) K)
    (S₁ S₂ : LatticeSimplex 𝒪 K π n) : (g • S₁).IsFace (g • S₂) ↔ S₁.IsFace S₂ := by
  simp only [LatticeSimplex.isFace_iff, LatticeSimplex.vertices_smul, Finset.subset_iff,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun h v hv ↦ by rcases h ⟨v, hv, rfl⟩ with ⟨w, hw, hEq⟩; rwa [← MulAction.injective g hEq],
    fun h _ hx ↦ by rcases hx with ⟨v, hv, rfl⟩; exact ⟨v, h hv, rfl⟩⟩

variable (𝒪 K) in
/-- A **simplicial subcomplex** of the Bruhat–Tits lattice building is a downward-closed set of
lattice simplices. -/
structure SimplicialSubcomplex (π : 𝒪) (n : ℕ) : Type _ where
  /-- The set of simplices belonging to the subcomplex. -/
  simplices : Set (LatticeSimplex 𝒪 K π n)
  /-- Downward closure under the face relation. -/
  down_closed : ∀ ⦃S₁ S₂ : LatticeSimplex 𝒪 K π n⦄,
    S₂ ∈ simplices → S₁.IsFace S₂ → S₁ ∈ simplices

/-- The vertex set of a simplicial subcomplex. -/
def SimplicialSubcomplex.vertices {π : 𝒪} (T : SimplicialSubcomplex 𝒪 K π n) :
    Set (LatticeVertex 𝒪 K n) := {v | ∃ S ∈ T.simplices, v ∈ S.vertices}

/-- Unfolding equality for `SimplicialSubcomplex.vertices`. -/
theorem SimplicialSubcomplex.vertices_def {π : 𝒪} (T : SimplicialSubcomplex 𝒪 K π n) :
    T.vertices = {v | ∃ S ∈ T.simplices, v ∈ S.vertices} := by rfl

/-- Membership characterization of `SimplicialSubcomplex.vertices`. -/
@[simp, grind =]
theorem SimplicialSubcomplex.mem_vertices_iff {π : 𝒪} (T : SimplicialSubcomplex 𝒪 K π n)
    {v : LatticeVertex 𝒪 K n} : v ∈ T.vertices ↔ ∃ S ∈ T.simplices, v ∈ S.vertices := Iff.rfl

/-- Connectedness of a simplicial subcomplex via the induced subgraph on `T.vertices`. -/
def SimplicialSubcomplex.IsConnected {π : 𝒪} (T : SimplicialSubcomplex 𝒪 K π n)
    (hπ : IsUnit (algebraMap 𝒪 K π)) : Prop := ((vertexGraph π hπ).induce T.vertices).Connected

/-- Unfolding equality for `SimplicialSubcomplex.IsConnected`. -/
theorem SimplicialSubcomplex.isConnected_def {π : 𝒪} (T : SimplicialSubcomplex 𝒪 K π n)
    (hπ : IsUnit (algebraMap 𝒪 K π)) :
    T.IsConnected hπ = ((vertexGraph π hπ).induce T.vertices).Connected := by rfl

/-- Characterization of `SimplicialSubcomplex.IsConnected`. -/
@[simp]
theorem SimplicialSubcomplex.isConnected_iff {π : 𝒪} (T : SimplicialSubcomplex 𝒪 K π n)
    (hπ : IsUnit (algebraMap 𝒪 K π)) :
    T.IsConnected hπ ↔ ((vertexGraph π hπ).induce T.vertices).Connected := Iff.rfl

end LatticeSimplex

/-! ### 3. Standard simplices, diagonal lattices, adapted bases, and simplex types -/

section StandardSimplices

variable (𝒪 K : Type*) [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] (π : 𝒪)

/-- The standard pointed `0`-simplex `[𝒪^n]`, given `π • 𝒪^n < 𝒪^n`. -/
def stdPointedVertex (n : ℕ)
    (hπ : π • (stdLattice 𝒪 K n).toSubmodule < (stdLattice 𝒪 K n).toSubmodule) :
    PointedSimplex 𝒪 K π n 0 where
  lattices := fun _ ↦ stdLattice 𝒪 K n
  strictMono := fun a b h ↦ absurd (Fin.ext (by omega)) h.ne
  periodic_lt := hπ

/-- Unfolding equality for `stdPointedVertex`. -/
theorem stdPointedVertex_def (n : ℕ)
    (hπ : π • (stdLattice 𝒪 K n).toSubmodule < (stdLattice 𝒪 K n).toSubmodule) :
    stdPointedVertex 𝒪 K π n hπ =
      ⟨fun _ ↦ stdLattice 𝒪 K n, fun a b h ↦ absurd (Fin.ext (by omega)) h.ne, hπ⟩ := by rfl

/-- The unique lattice of `stdPointedVertex` is `stdLattice 𝒪 K n`. -/
@[simp, grind =]
theorem stdPointedVertex_lattices (n : ℕ)
    (hπ : π • (stdLattice 𝒪 K n).toSubmodule < (stdLattice 𝒪 K n).toSubmodule) (i : Fin 1) :
    (stdPointedVertex 𝒪 K π n hπ).lattices i = stdLattice 𝒪 K n := by rfl

/-- Diagonal matrix in `GL (Fin n) K` with `1` on coordinates `< m` and `π` on coordinates `≥ m`. -/
noncomputable def diagMatrix (hπ : IsUnit (algebraMap 𝒪 K π)) (n m : ℕ) : GL (Fin n) K :=
  ⟨Matrix.diagonal fun i : Fin n ↦ if i.1 < m then (1 : K) else algebraMap 𝒪 K π,
   Matrix.diagonal fun i : Fin n ↦ if i.1 < m then (1 : K) else (↑hπ.unit⁻¹ : K), by
    have hmul : algebraMap 𝒪 K π * (↑hπ.unit⁻¹ : K) = 1 := Units.mul_inv hπ.unit
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; by_cases hm : i.1 < m <;> simp [hm, hmul]
    · simp [hij], by
    have hmul : (↑hπ.unit⁻¹ : K) * algebraMap 𝒪 K π = 1 := Units.inv_mul hπ.unit
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; by_cases hm : i.1 < m <;> simp [hm, hmul]
    · simp [hij]⟩

/-- Underlying matrix of `diagMatrix`. -/
theorem diagMatrix_def (hπ : IsUnit (algebraMap 𝒪 K π)) (n m : ℕ) :
    (diagMatrix 𝒪 K π hπ n m : Matrix (Fin n) (Fin n) K) =
      Matrix.diagonal fun i : Fin n ↦ if i.1 < m then (1 : K) else algebraMap 𝒪 K π := by rfl

/-- Underlying inverse matrix of `diagMatrix`. -/
theorem diagMatrix_inv_val (hπ : IsUnit (algebraMap 𝒪 K π)) (n m : ℕ) :
    ((diagMatrix 𝒪 K π hπ n m)⁻¹ : GL (Fin n) K).1 =
      Matrix.diagonal fun i : Fin n ↦ if i.1 < m then (1 : K) else (↑hπ.unit⁻¹ : K) := by rfl

/-- The diagonal full-rank `𝒪`-lattice generated by `e_0, …, e_{m-1}, π e_m, …, π e_{n-1}`. -/
noncomputable def diagLattice (hπ : IsUnit (algebraMap 𝒪 K π)) (n m : ℕ) : FullRankLattice 𝒪 K n :=
  diagMatrix 𝒪 K π hπ n m • stdLattice 𝒪 K n

/-- Unfolding equality for `diagLattice`. -/
theorem diagLattice_def (hπ : IsUnit (algebraMap 𝒪 K π)) (n m : ℕ) :
    diagLattice 𝒪 K π hπ n m = diagMatrix 𝒪 K π hπ n m • stdLattice 𝒪 K n := by rfl

variable {𝒪 K π}

/-- Coordinate characterization of membership in `diagLattice`. -/
theorem mem_diagLattice_iff {hπ : IsUnit (algebraMap 𝒪 K π)} {n m : ℕ} {v : Fin n → K} :
    v ∈ diagLattice 𝒪 K π hπ n m ↔
      ∀ i : Fin n, (i.1 < m → v i ∈ Set.range (algebraMap 𝒪 K)) ∧
        (m ≤ i.1 → ∃ a : 𝒪, algebraMap 𝒪 K (π * a) = v i) := by
  rw [diagLattice_def, mem_smul_fullRankLattice_iff, mem_stdLattice_iff, diagMatrix_inv_val]
  refine ⟨fun hv i ↦ ?_, fun hv i ↦ ?_⟩
  · have hi := hv i; rw [Matrix.mulVec_diagonal] at hi
    refine ⟨fun hlt ↦ by simpa [hlt] using hi, fun hle ↦ ?_⟩
    have hnot : ¬ i.1 < m := Nat.not_lt.2 hle; simp only [hnot, ↓reduceIte] at hi
    rcases hi with ⟨a, ha⟩
    have hmul : algebraMap 𝒪 K π * (↑hπ.unit⁻¹ : K) = 1 := Units.mul_inv hπ.unit
    exact ⟨a, by rw [map_mul, ha, ← mul_assoc, hmul, one_mul]⟩
  · rw [Matrix.mulVec_diagonal]
    by_cases hlt : i.1 < m
    · simpa [hlt] using (hv i).1 hlt
    · simp only [hlt, ↓reduceIte]
      rcases (hv i).2 (Nat.le_of_not_lt hlt) with ⟨a, ha⟩
      have hmul : (↑hπ.unit⁻¹ : K) * algebraMap 𝒪 K π = 1 := Units.inv_mul hπ.unit
      exact ⟨a, by rw [← ha, map_mul, ← mul_assoc, hmul, one_mul]⟩

/-- Span identity `diagLattice 𝒪 K π hπ n m = span_𝒪 {e_0, …, e_{m-1}, π e_m, …, π e_{n-1}}`. -/
theorem diagLattice_eq_span {hπ : IsUnit (algebraMap 𝒪 K π)} (n m : ℕ) :
    (diagLattice 𝒪 K π hπ n m).toSubmodule =
      Submodule.span 𝒪 (Set.range fun j : Fin n ↦
        if j.1 < m then Pi.single j (1 : K) else π • Pi.single j (1 : K)) := by
  rw [diagLattice_def, toSubmodule_smul_fullRankLattice, toSubmodule_stdLattice,
    stdSubmodule_eq_span, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun j ↦ ?_
  have hmv :
      ((Matrix.mulVecLin (diagMatrix 𝒪 K π hπ n m : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪)
        (Pi.single j (1 : K)) =
      if j.1 < m then Pi.single j (1 : K) else π • Pi.single j (1 : K) := by
    ext i; rw [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply, diagMatrix_def,
      Matrix.mulVec_diagonal]
    by_cases hij : i = j
    · subst hij; by_cases hlt : i.1 < m <;> simp [hlt, Algebra.smul_def]
    · by_cases hlt : j.1 < m <;> simp [hlt, Pi.single_eq_of_ne hij]
  rw [hmv]

/-- At `m = n`, `diagLattice` equals the standard lattice. -/
@[simp]
theorem diagLattice_eq_stdLattice {hπ : IsUnit (algebraMap 𝒪 K π)} (n : ℕ) :
    diagLattice 𝒪 K π hπ n n = stdLattice 𝒪 K n := by
  ext v; rw [mem_diagLattice_iff, mem_stdLattice_iff]
  exact ⟨fun h i ↦ (h i).1 i.2, fun h i ↦ ⟨fun _ ↦ h i, fun hle ↦ absurd i.2 (Nat.not_lt.2 hle)⟩⟩

/-- At `m = 0`, `diagLattice` has underlying submodule `π • 𝒪^n`. -/
theorem diagLattice_zero_toSubmodule {hπ : IsUnit (algebraMap 𝒪 K π)} (n : ℕ) :
    (diagLattice 𝒪 K π hπ n 0).toSubmodule = π • (stdLattice 𝒪 K n).toSubmodule := by
  have hEq : diagMatrix 𝒪 K π hπ n 0 = GeneralLinearGroup.scalar (Fin n) hπ.unit := by
    apply Units.ext; rw [diagMatrix_def, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    ext i j; simp
  rw [diagLattice_def, hEq]; exact toSubmodule_scalar_smul_eq_smul π hπ.unit rfl (stdLattice 𝒪 K n)

/-- Monotonicity of `diagLattice` in the step parameter `m`. -/
theorem diagLattice_mono {hπ : IsUnit (algebraMap 𝒪 K π)} {n m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    diagLattice 𝒪 K π hπ n m₁ ≤ diagLattice 𝒪 K π hπ n m₂ := by
  intro v hv; rw [FullRankLattice.mem_toSubmodule_iff, mem_diagLattice_iff] at hv ⊢
  intro i; refine ⟨fun _ ↦ ?_, fun hle ↦ (hv i).2 (le_trans h hle)⟩
  by_cases hlt₁ : i.1 < m₁
  · exact (hv i).1 hlt₁
  · rcases (hv i).2 (Nat.le_of_not_lt hlt₁) with ⟨a, ha⟩; exact ⟨π * a, ha⟩

/-- Strict monotonicity of `diagLattice` for `m₁ < m₂ ≤ n` when `π` is not a unit. -/
theorem diagLattice_strictMono_of_not_isUnit [FaithfulSMul 𝒪 K]
    {hπ : IsUnit (algebraMap 𝒪 K π)} (hπ_nu : ¬ IsUnit π) {n m₁ m₂ : ℕ}
    (hlt : m₁ < m₂) (hm₂ : m₂ ≤ n) :
    diagLattice 𝒪 K π hπ n m₁ < diagLattice 𝒪 K π hπ n m₂ := by
  refine lt_of_le_of_ne (diagLattice_mono hlt.le) fun hEq ↦ ?_
  let i₀ : Fin n := ⟨m₁, lt_of_lt_of_le hlt hm₂⟩
  have hmem : Pi.single i₀ (1 : K) ∈ diagLattice 𝒪 K π hπ n m₂ := by
    rw [mem_diagLattice_iff]
    refine fun i ↦ ⟨fun _ ↦ single_one_mem_stdSubmodule i₀ i, fun hle ↦ ?_⟩
    have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.not_lt.2 hle hlt
    exact ⟨0, by simp [Pi.single_eq_of_ne hne]⟩
  rw [← hEq, mem_diagLattice_iff] at hmem
  rcases (hmem i₀).2 le_rfl with ⟨a, ha⟩
  have hmul : π * a = 1 := FaithfulSMul.algebraMap_injective 𝒪 K (by simpa [i₀] using ha)
  exact hπ_nu ⟨⟨π, a, hmul, mul_comm π a ▸ hmul⟩, rfl⟩

variable (𝒪 K π) in
/-- The standard maximal pointed `d`-simplex in dimension `d + 1`, with lattices
`M_i = ⟨e_0, …, e_i, π e_{i+1}, …, π e_d⟩`. -/
noncomputable def stdMaximalSimplex [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) : PointedSimplex 𝒪 K π (d + 1) d where
  lattices := fun i ↦ diagLattice 𝒪 K π hπ (d + 1) (i.1 + 1)
  strictMono := fun _ _ h ↦
    diagLattice_strictMono_of_not_isUnit hπ_nu (Nat.add_lt_add_right h 1)
      (Nat.succ_le_of_lt (by omega))
  periodic_lt := by
    have hlast : diagLattice 𝒪 K π hπ (d + 1) ((Fin.last d).1 + 1) = stdLattice 𝒪 K (d + 1) :=
      diagLattice_eq_stdLattice (d + 1)
    rw [hlast, ← diagLattice_zero_toSubmodule (hπ := hπ)]
    exact diagLattice_strictMono_of_not_isUnit hπ_nu Nat.zero_lt_one
      (Nat.succ_le_succ (Nat.zero_le d))

/-- Unfolding equality for the lattice chain of `stdMaximalSimplex`. -/
theorem stdMaximalSimplex_def [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) :
    (stdMaximalSimplex 𝒪 K π hπ hπ_nu d).lattices =
      fun i ↦ diagLattice 𝒪 K π hπ (d + 1) (i.1 + 1) := by rfl

/-- Evaluation formula for the `i`-th lattice of `stdMaximalSimplex`. -/
@[simp, grind =]
theorem stdMaximalSimplex_lattices [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) (i : Fin (d + 1)) :
    (stdMaximalSimplex 𝒪 K π hπ hπ_nu d).lattices i =
      diagLattice 𝒪 K π hπ (d + 1) (i.1 + 1) := by rfl

/-- For irreducible `π`, `stdMaximalSimplex` defines a maximal lattice simplex of `d + 1`
vertices. -/
theorem stdMaximalSimplex_isMaximal [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_irr : Irreducible π) (d : ℕ) :
    (stdMaximalSimplex 𝒪 K π hπ hπ_irr.not_isUnit d).toLatticeSimplex.IsMaximal := by
  rw [LatticeSimplex.isMaximal_iff, PointedSimplex.toLatticeSimplex_vertices]
  exact PointedSimplex.vertexSet_card_eq _ (PointedSimplex.vertices_injective hπ_irr _)

variable (𝒪 K π) in
/-- The standard `(1, d + 1)`-edge in dimension `d + 2`, with
`M_0 = ⟨e_0, π e_1, …, π e_{d+1}⟩ < M_1 = stdLattice 𝒪 K (d + 2)`. -/
noncomputable def stdTwoStepEdge [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) : PointedSimplex 𝒪 K π (d + 2) 1 where
  lattices := fun i ↦ if i.1 = 0 then diagLattice 𝒪 K π hπ (d + 2) 1 else stdLattice 𝒪 K (d + 2)
  strictMono := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; have hab' : a < b := hab
    have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    subst ha0; subst hb1; simp only [↓reduceIte, one_ne_zero]
    rw [← diagLattice_eq_stdLattice (hπ := hπ) (d + 2)]
    exact diagLattice_strictMono_of_not_isUnit hπ_nu (by omega) le_rfl
  periodic_lt := by
    simp only [Fin.last, one_ne_zero, ↓reduceIte, Fin.val_zero]
    rw [← diagLattice_zero_toSubmodule (hπ := hπ)]
    exact diagLattice_strictMono_of_not_isUnit hπ_nu Nat.zero_lt_one (by omega)

/-- Unfolding equality for the lattice chain of `stdTwoStepEdge`. -/
theorem stdTwoStepEdge_def [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) :
    (stdTwoStepEdge 𝒪 K π hπ hπ_nu d).lattices =
      fun i ↦ if i.1 = 0 then diagLattice 𝒪 K π hπ (d + 2) 1 else stdLattice 𝒪 K (d + 2) := by rfl

/-- The `0`-th lattice of `stdTwoStepEdge` is `diagLattice 𝒪 K π hπ (d + 2) 1`. -/
@[simp]
theorem stdTwoStepEdge_lattices_zero [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) :
    (stdTwoStepEdge 𝒪 K π hπ hπ_nu d).lattices 0 = diagLattice 𝒪 K π hπ (d + 2) 1 := by rfl

/-- The `1`-st lattice of `stdTwoStepEdge` is `stdLattice 𝒪 K (d + 2)`. -/
@[simp]
theorem stdTwoStepEdge_lattices_one [FaithfulSMul 𝒪 K] (hπ : IsUnit (algebraMap 𝒪 K π))
    (hπ_nu : ¬ IsUnit π) (d : ℕ) :
    (stdTwoStepEdge 𝒪 K π hπ hπ_nu d).lattices 1 = stdLattice 𝒪 K (d + 2) := by rfl

/-- A `K`-basis `f : Fin n → (Fin n → K)` is **adapted** to a pointed `k`-simplex `σ` if there exist
strictly increasing jump indices `d : Fin (k + 1) → Fin n` with `(d (Fin.last k)).1 + 1 = n` such
that `M_i = span_𝒪 {f_0, …, f_{d_i}, π f_{d_i+1}, …, π f_{n-1}}` for every `i`. -/
def IsAdaptedBasis {n k : ℕ} (π : 𝒪) (σ : PointedSimplex 𝒪 K π n k)
    (f : Fin n → (Fin n → K)) : Prop :=
  LinearIndependent K f ∧ Submodule.span K (Set.range f) = ⊤ ∧
    ∃ d : Fin (k + 1) → Fin n, StrictMono d ∧ (d (Fin.last k)).1 + 1 = n ∧
      ∀ i : Fin (k + 1), (σ.lattices i).toSubmodule =
        Submodule.span 𝒪 (Set.range fun j : Fin n ↦ if j ≤ d i then f j else π • f j)

/-- Unfolding equality for `IsAdaptedBasis`. -/
theorem isAdaptedBasis_def {n k : ℕ} (π : 𝒪) (σ : PointedSimplex 𝒪 K π n k)
    (f : Fin n → (Fin n → K)) :
    IsAdaptedBasis π σ f = (LinearIndependent K f ∧ Submodule.span K (Set.range f) = ⊤ ∧
      ∃ d : Fin (k + 1) → Fin n, StrictMono d ∧ (d (Fin.last k)).1 + 1 = n ∧
        ∀ i : Fin (k + 1), (σ.lattices i).toSubmodule =
          Submodule.span 𝒪 (Set.range fun j : Fin n ↦ if j ≤ d i then f j else π • f j)) := by rfl

/-- Characterization of `IsAdaptedBasis`. -/
@[simp]
theorem isAdaptedBasis_iff {n k : ℕ} (π : 𝒪) (σ : PointedSimplex 𝒪 K π n k)
    (f : Fin n → (Fin n → K)) :
    IsAdaptedBasis π σ f ↔ LinearIndependent K f ∧ Submodule.span K (Set.range f) = ⊤ ∧
      ∃ d : Fin (k + 1) → Fin n, StrictMono d ∧ (d (Fin.last k)).1 + 1 = n ∧
        ∀ i : Fin (k + 1), (σ.lattices i).toSubmodule =
          Submodule.span 𝒪 (Set.range fun j : Fin n ↦ if j ≤ d i then f j else π • f j) := Iff.rfl

private theorem stdBasis_eq_basisFun (n : ℕ) :
    (Pi.basisFun K (Fin n) : Fin n → Fin n → K) = fun j ↦ Pi.single j (1 : K) := by
  ext j i; simp [Pi.basisFun_apply]

/-- The standard coordinate basis is adapted to `stdMaximalSimplex`. -/
theorem isAdaptedBasis_stdMaximalSimplex [FaithfulSMul 𝒪 K]
    (hπ : IsUnit (algebraMap 𝒪 K π)) (hπ_nu : ¬ IsUnit π) (d : ℕ) :
    IsAdaptedBasis π (stdMaximalSimplex 𝒪 K π hπ hπ_nu d)
      (fun j : Fin (d + 1) ↦ Pi.single j (1 : K)) := by
  refine ⟨stdBasis_eq_basisFun (K := K) (d + 1) ▸ (Pi.basisFun K (Fin (d + 1))).linearIndependent,
    stdBasis_eq_basisFun (K := K) (d + 1) ▸ (Pi.basisFun K (Fin (d + 1))).span_eq,
    id, strictMono_id, rfl, fun i ↦ ?_⟩
  rw [stdMaximalSimplex_lattices, diagLattice_eq_span]
  congr 1; ext v; simp only [Set.mem_range, id_eq]; exact exists_congr fun j ↦ by simp

/-- The standard coordinate basis is adapted to `stdTwoStepEdge`. -/
theorem isAdaptedBasis_stdTwoStepEdge [FaithfulSMul 𝒪 K]
    (hπ : IsUnit (algebraMap 𝒪 K π)) (hπ_nu : ¬ IsUnit π) (d : ℕ) :
    IsAdaptedBasis π (stdTwoStepEdge 𝒪 K π hπ hπ_nu d)
      (fun j : Fin (d + 2) ↦ Pi.single j (1 : K)) := by
  let jmp : Fin 2 → Fin (d + 2) := fun i ↦ if i.1 = 0 then 0 else Fin.last (d + 1)
  refine ⟨stdBasis_eq_basisFun (K := K) (d + 2) ▸ (Pi.basisFun K (Fin (d + 2))).linearIndependent,
    stdBasis_eq_basisFun (K := K) (d + 2) ▸ (Pi.basisFun K (Fin (d + 2))).span_eq, jmp, ?_, rfl,
    ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; have hab' : a < b := hab
    have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    subst ha0; subst hb1; simp only [jmp, ↓reduceIte, one_ne_zero]
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]; exact Nat.succ_pos d
  · rintro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0; have h0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      rw [h0, stdTwoStepEdge_lattices_zero, diagLattice_eq_span]
      congr 1; ext v; simp only [Set.mem_range, jmp, Fin.val_zero, ↓reduceIte]
      refine exists_congr fun j ↦ ?_
      have hiff : j.1 < 1 ↔ j ≤ (0 : Fin (d + 2)) := by change j.1 < 1 ↔ j.1 ≤ 0; omega
      simp [hiff]
    · have hi1 : i = 1 := by omega
      subst hi1; have h1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
      rw [h1, stdTwoStepEdge_lattices_one, toSubmodule_stdLattice, stdSubmodule_eq_span]
      congr 1; ext v; simp only [Set.mem_range, jmp, Fin.val_one, one_ne_zero, ↓reduceIte,
        Fin.le_last]

/-- Left translation by `g : GL (Fin n) K` preserves adapted bases. -/
theorem IsAdaptedBasis.smul {n k : ℕ} {σ : PointedSimplex 𝒪 K π n k} {f : Fin n → (Fin n → K)}
    (hf : IsAdaptedBasis π σ f) (g : GL (Fin n) K) :
    IsAdaptedBasis π (g • σ) (fun j ↦ (g : Matrix (Fin n) (Fin n) K) *ᵥ f j) := by
  rcases hf with ⟨hli, hsp, d, hd_mono, hd_last, hlat⟩
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap
      (Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K))
      (Matrix.mulVecLin ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
      (LinearMap.ext fun v ↦ by ext i; simp [Matrix.mulVec_mulVec])
      (LinearMap.ext fun v ↦ by ext i; simp [Matrix.mulVec_mulVec])
  refine ⟨hli.map' e.toLinearMap e.ker, ?_, d, hd_mono, hd_last, fun i ↦ ?_⟩
  · have hEq : Set.range (fun j ↦ (g : Matrix (Fin n) (Fin n) K) *ᵥ f j) =
        e.toLinearMap '' Set.range f := by ext v; simp [e]
    rw [hEq, ← Submodule.map_span, hsp, Submodule.map_top, LinearEquiv.range]
  · rw [PointedSimplex.smul_lattices, toSubmodule_smul_fullRankLattice, hlat i, Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun j ↦ ?_
    by_cases hjd : j ≤ d i
    · simp [hjd]
    · simp only [hjd, ↓reduceIte, LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply]
      have hsm : (g : Matrix (Fin n) (Fin n) K) *ᵥ (π • f j) =
          π • ((g : Matrix (Fin n) (Fin n) K) *ᵥ f j) := by
        ext r; simp [Algebra.smul_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hsm]

/-- The **simplex type** (step-size tuple `e_i = d_i - d_{i-1}`, with `e_0 = d_0 + 1`) determined
by strictly increasing jump indices `d : Fin (k + 1) → Fin n`. -/
def simplexType {n k : ℕ} (d : Fin (k + 1) → Fin n) (i : Fin (k + 1)) : ℕ :=
  if h : i.1 = 0 then (d i).1 + 1 else (d i).1 - (d ⟨i.1 - 1, by omega⟩).1

/-- Unfolding equality for `simplexType`. -/
theorem simplexType_def {n k : ℕ} (d : Fin (k + 1) → Fin n) :
    simplexType d = fun i ↦
      if h : i.1 = 0 then (d i).1 + 1 else (d i).1 - (d ⟨i.1 - 1, by omega⟩).1 := by rfl

/-- Initial step size `simplexType d 0 = (d 0).1 + 1`. -/
@[simp]
theorem simplexType_zero {n k : ℕ} (d : Fin (k + 1) → Fin n) :
    simplexType d 0 = (d 0).1 + 1 := by rfl

/-- Successor step size `simplexType d j.succ = (d j.succ).1 - (d j.castSucc).1`. -/
@[simp]
theorem simplexType_succ {n k : ℕ} (d : Fin (k + 1) → Fin n) (j : Fin k) :
    simplexType d j.succ = (d j.succ).1 - (d j.castSucc).1 := by simp [simplexType]; rfl

/-- Every step size of a strictly increasing jump sequence is strictly positive. -/
theorem simplexType_pos {n k : ℕ} {d : Fin (k + 1) → Fin n} (hd : StrictMono d)
    (i : Fin (k + 1)) : 0 < simplexType d i := by
  by_cases h0 : i.1 = 0
  · simp [simplexType, h0]
  · simp only [simplexType, h0, ↓reduceDIte]
    have hdl : (d ⟨i.1 - 1, by omega⟩).1 < (d i).1 := hd (Fin.mk_lt_mk.2 (by omega))
    omega

/-- The step sizes of a jump sequence `d` with `(d (Fin.last k)).1 + 1 = n` sum to `n`. -/
theorem sum_simplexType {n k : ℕ} {d : Fin (k + 1) → Fin n} (hd : StrictMono d)
    (hlast : (d (Fin.last k)).1 + 1 = n) : ∑ i : Fin (k + 1), simplexType d i = n := by
  have haux : ∀ (m : ℕ) (f : Fin (m + 1) → Fin n), StrictMono f →
      ∑ i : Fin (m + 1), simplexType f i = (f (Fin.last m)).1 + 1 := by
    intro m; induction m with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf; rw [Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin (m + 1),
          simplexType f j.castSucc = simplexType (fun r ↦ f r.castSucc) j :=
        fun j ↦ by by_cases hj : j.1 = 0 <;> simp [simplexType, hj]
      simp_rw [hcast]
      rw [ih (fun r ↦ f r.castSucc) (fun _ _ h ↦ hf (Fin.castSucc_lt_castSucc_iff.2 h))]
      have hlast_eq : (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ := rfl
      rw [hlast_eq, simplexType_succ]
      have hlt : (f (Fin.last m).castSucc).1 < (f (Fin.last m).succ).1 :=
        hf (Fin.castSucc_lt_succ (i := Fin.last m))
      omega
  rw [haux k d hd, hlast]

end StandardSimplices

/-! ### 4. Ultrametric norms modulo homothety (`NormClass K n`) -/

section UltrametricNorm

variable (K : Type*) [NormedField K] (n : ℕ)

/-- An **ultrametric (non-archimedean) norm** on `K^n` compatible with the norm on `K`. -/
structure UltrametricNorm : Type _ where
  /-- The underlying real-valued norm function. -/
  toFun : (Fin n → K) → ℝ
  /-- The zero vector has norm `0`. -/
  map_zero' : toFun 0 = 0
  /-- Definiteness: `ν v = 0 ↔ v = 0`. -/
  eq_zero_iff' : ∀ v, toFun v = 0 ↔ v = 0
  /-- Homogeneity: `ν (c • v) = ‖c‖ * ν v`. -/
  map_smul' : ∀ (c : K) (v : Fin n → K), toFun (c • v) = ‖c‖ * toFun v
  /-- Strong triangle inequality: `ν (u + v) ≤ max (ν u) (ν v)`. -/
  map_add_le_max' : ∀ u v, toFun (u + v) ≤ max (toFun u) (toFun v)

variable {K n}

/-- `FunLike` coercion of `UltrametricNorm K n` to functions `(Fin n → K) → ℝ`. -/
instance instFunLikeUltrametricNorm : FunLike (UltrametricNorm K n) (Fin n → K) ℝ where
  coe := UltrametricNorm.toFun
  coe_injective ν₁ ν₂ h := by cases ν₁; cases ν₂; cases h; rfl

/-- Two ultrametric norms are equal iff they agree on every vector. -/
@[ext]
theorem UltrametricNorm.ext {ν₁ ν₂ : UltrametricNorm K n} (h : ∀ v, ν₁ v = ν₂ v) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

/-- Every ultrametric norm maps `0` to `0`. -/
@[simp, grind =]
theorem UltrametricNorm.map_zero (ν : UltrametricNorm K n) : ν 0 = 0 := ν.map_zero'

/-- Definiteness of an ultrametric norm. -/
@[simp, grind =]
theorem UltrametricNorm.eq_zero_iff (ν : UltrametricNorm K n) {v : Fin n → K} :
    ν v = 0 ↔ v = 0 := ν.eq_zero_iff' v

/-- Homogeneity of an ultrametric norm. -/
@[simp, grind =]
theorem UltrametricNorm.map_smul (ν : UltrametricNorm K n) (c : K) (v : Fin n → K) :
    ν (c • v) = ‖c‖ * ν v := ν.map_smul' c v

/-- Strong triangle inequality for an ultrametric norm. -/
theorem UltrametricNorm.map_add_le_max (ν : UltrametricNorm K n) (u v : Fin n → K) :
    ν (u + v) ≤ max (ν u) (ν v) := ν.map_add_le_max' u v

/-- Symmetry `ν (-v) = ν v` of an ultrametric norm. -/
@[simp]
theorem UltrametricNorm.map_neg (ν : UltrametricNorm K n) (v : Fin n → K) : ν (-v) = ν v := by
  have h : -v = (-1 : K) • v := by simp
  rw [h, ν.map_smul, norm_neg, norm_one, one_mul]

/-- Nonnegativity of an ultrametric norm. -/
theorem UltrametricNorm.nonneg (ν : UltrametricNorm K n) (v : Fin n → K) : 0 ≤ ν v := by
  have h := ν.map_add_le_max v (-v)
  rwa [add_neg_cancel, ν.map_zero, ν.map_neg, max_self] at h

/-- Strict positivity of an ultrametric norm on nonzero vectors. -/
theorem UltrametricNorm.pos_of_ne_zero (ν : UltrametricNorm K n) {v : Fin n → K} (hv : v ≠ 0) :
    0 < ν v := lt_of_le_of_ne (ν.nonneg v) (Ne.symm fun h ↦ hv (ν.eq_zero_iff.1 h))

variable (K n) in
/-- The standard coordinate sup norm on `K^n` over an ultrametric normed field `K`. -/
def UltrametricNorm.supNorm [IsUltrametricDist K] : UltrametricNorm K n where
  toFun v := ‖v‖
  map_zero' := norm_zero
  eq_zero_iff' _ := norm_eq_zero
  map_smul' := norm_smul
  map_add_le_max' u v := by
    rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg u))]
    exact fun i ↦ le_trans (IsUltrametricDist.norm_add_le_max (u i) (v i))
      (max_le_max (norm_le_pi_norm u i) (norm_le_pi_norm v i))

/-- Unfolding equality for `UltrametricNorm.supNorm`. -/
theorem UltrametricNorm.supNorm_def [IsUltrametricDist K] :
    (UltrametricNorm.supNorm K n : (Fin n → K) → ℝ) = fun v ↦ ‖v‖ := by rfl

/-- Evaluation formula for `UltrametricNorm.supNorm`. -/
@[simp, grind =]
theorem UltrametricNorm.supNorm_apply [IsUltrametricDist K] (v : Fin n → K) :
    UltrametricNorm.supNorm K n v = ‖v‖ := by rfl

/-- Left `GL (Fin n) K`-action on ultrametric norms via `(g • ν) v = ν (g⁻¹ *ᵥ v)`. -/
instance instMulActionGLUltrametricNorm : MulAction (GL (Fin n) K) (UltrametricNorm K n) where
  smul g ν :=
    { toFun := fun v ↦ ν ((g⁻¹ : GL (Fin n) K).1 *ᵥ v)
      map_zero' := by simp
      eq_zero_iff' := fun v ↦ by
        rw [ν.eq_zero_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
        simpa [Matrix.mulVec_mulVec] using congrArg ((g : Matrix (Fin n) (Fin n) K) *ᵥ ·) h
      map_smul' := fun c v ↦ by rw [Matrix.mulVec_smul, ν.map_smul]
      map_add_le_max' := fun u v ↦ by rw [Matrix.mulVec_add]; exact ν.map_add_le_max _ _ }
  one_smul ν := by ext v; change ν ((1 : GL (Fin n) K)⁻¹.1 *ᵥ v) = ν v; simp
  mul_smul g₁ g₂ ν := by
    ext v; change ν (((g₁ * g₂)⁻¹ : GL (Fin n) K).1 *ᵥ v) =
      ν ((g₂⁻¹ : GL (Fin n) K).1 *ᵥ ((g₁⁻¹ : GL (Fin n) K).1 *ᵥ v))
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mulVec_mulVec]

/-- Evaluation formula for the `GL (Fin n) K`-action on ultrametric norms. -/
@[simp, grind =]
theorem UltrametricNorm.smul_apply (g : GL (Fin n) K) (ν : UltrametricNorm K n) (v : Fin n → K) :
    (g • ν) v = ν ((g⁻¹ : GL (Fin n) K).1 *ᵥ v) := by rfl

/-- Two ultrametric norms are **homothetic** if one is a positive real scalar multiple of the
other. -/
def NormHomothetic (ν₁ ν₂ : UltrametricNorm K n) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ v, ν₂ v = r * ν₁ v

/-- Unfolding equality for `NormHomothetic`. -/
theorem normHomothetic_def (ν₁ ν₂ : UltrametricNorm K n) :
    NormHomothetic ν₁ ν₂ = ∃ r : ℝ, 0 < r ∧ ∀ v, ν₂ v = r * ν₁ v := by rfl

/-- Characterization of `NormHomothetic`. -/
theorem normHomothetic_iff (ν₁ ν₂ : UltrametricNorm K n) :
    NormHomothetic ν₁ ν₂ ↔ ∃ r : ℝ, 0 < r ∧ ∀ v, ν₂ v = r * ν₁ v := Iff.rfl

/-- Reflexivity of `NormHomothetic`. -/
theorem NormHomothetic.refl (ν : UltrametricNorm K n) : NormHomothetic ν ν :=
  ⟨1, one_pos, fun _ ↦ (one_mul _).symm⟩

/-- Symmetry of `NormHomothetic`. -/
theorem NormHomothetic.symm {ν₁ ν₂ : UltrametricNorm K n} (h : NormHomothetic ν₁ ν₂) :
    NormHomothetic ν₂ ν₁ := by
  rcases h with ⟨r, hr, hEq⟩
  exact ⟨r⁻¹, inv_pos.2 hr, fun v ↦ by rw [hEq v, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]⟩

/-- Transitivity of `NormHomothetic`. -/
theorem NormHomothetic.trans {ν₁ ν₂ ν₃ : UltrametricNorm K n}
    (h₁₂ : NormHomothetic ν₁ ν₂) (h₂₃ : NormHomothetic ν₂ ν₃) : NormHomothetic ν₁ ν₃ := by
  rcases h₁₂ with ⟨r₁, hr₁, hEq₁⟩; rcases h₂₃ with ⟨r₂, hr₂, hEq₂⟩
  exact ⟨r₂ * r₁, mul_pos hr₂ hr₁, fun v ↦ by rw [hEq₂ v, hEq₁ v, mul_assoc]⟩

/-- `NormHomothetic` is an equivalence relation on `UltrametricNorm K n`. -/
theorem normHomothetic_equivalence : Equivalence (NormHomothetic (K := K) (n := n)) :=
  ⟨NormHomothetic.refl, NormHomothetic.symm, NormHomothetic.trans⟩

/-- `GL (Fin n) K`-invariance of `NormHomothetic`. -/
@[simp]
theorem normHomothetic_smul_iff (g : GL (Fin n) K) {ν₁ ν₂ : UltrametricNorm K n} :
    NormHomothetic (g • ν₁) (g • ν₂) ↔ NormHomothetic ν₁ ν₂ := by
  refine ⟨fun ⟨r, hr, hEq⟩ ↦ ⟨r, hr, fun v ↦ ?_⟩,
    fun ⟨r, hr, hEq⟩ ↦ ⟨r, hr, fun v ↦ hEq ((g⁻¹ : GL (Fin n) K).1 *ᵥ v)⟩⟩
  simpa [Matrix.mulVec_mulVec] using hEq ((g : Matrix (Fin n) (Fin n) K) *ᵥ v)

variable (K n) in
/-- The positive-scalar homothety `Setoid` on `UltrametricNorm K n`. -/
@[expose] def normHomotheticSetoid : Setoid (UltrametricNorm K n) where
  r := NormHomothetic
  iseqv := normHomothetic_equivalence

/-- Relation characterization of `normHomotheticSetoid`. -/
@[simp, grind =]
theorem normHomotheticSetoid_rel_iff {ν₁ ν₂ : UltrametricNorm K n} :
    normHomotheticSetoid K n ν₁ ν₂ ↔ NormHomothetic ν₁ ν₂ := Iff.rfl

variable (K n) in
/-- The **Goldman–Iwahori space of ultrametric norms modulo homothety** on `K^n`. -/
abbrev NormClass : Type _ := Quotient (normHomotheticSetoid K n)

/-- Quotient projection sending an ultrametric norm to its homothety class. -/
def NormClass.mk (ν : UltrametricNorm K n) : NormClass K n :=
  Quotient.mk (normHomotheticSetoid K n) ν

/-- Unfolding equality for `NormClass.mk`. -/
theorem NormClass.mk_def (ν : UltrametricNorm K n) :
    NormClass.mk ν = Quotient.mk (normHomotheticSetoid K n) ν := by rfl

/-- Surjectivity of `NormClass.mk`. -/
theorem NormClass.mk_surjective :
    Function.Surjective (NormClass.mk : UltrametricNorm K n → NormClass K n) :=
  Quotient.mk_surjective

/-- Equality criterion for `NormClass.mk`. -/
@[simp, grind =]
theorem NormClass.mk_eq_mk_iff {ν₁ ν₂ : UltrametricNorm K n} :
    NormClass.mk ν₁ = NormClass.mk ν₂ ↔ NormHomothetic ν₁ ν₂ := Quotient.eq

/-- Descended left `GL (Fin n) K`-action on `NormClass K n`. -/
instance instMulActionGLNormClass : MulAction (GL (Fin n) K) (NormClass K n) where
  smul g := Quotient.map' (g • ·) fun _ _ h ↦ (normHomothetic_smul_iff g).2 h
  one_smul x := Quotient.inductionOn' x fun _ ↦ Quotient.sound (by dsimp only; rw [one_smul])
  mul_smul _ _ x := Quotient.inductionOn' x fun _ ↦ Quotient.sound (by dsimp only; rw [mul_smul])

/-- Compatibility of the `GL (Fin n) K`-action with `NormClass.mk`. -/
@[simp, grind =]
theorem NormClass.smul_mk (g : GL (Fin n) K) (ν : UltrametricNorm K n) :
    g • NormClass.mk ν = NormClass.mk (g • ν) := by rfl

end UltrametricNorm

/-! ### 5. Positive and negative witnesses -/

section Witnesses

private theorem isUnit_algebraMap_int_rat_two : IsUnit (algebraMap ℤ ℚ (2 : ℤ)) :=
  Ne.isUnit (by norm_num)

private theorem irreducible_int_two : Irreducible (2 : ℤ) := Int.prime_two.irreducible

/-- Positive witness: the standard maximal `1`-simplex over `(ℤ, ℚ)` at `n = 2, π = 2`. -/
noncomputable def stdMaximalSimplexIntRatTwo : PointedSimplex ℤ ℚ 2 2 1 :=
  stdMaximalSimplex ℤ ℚ 2 isUnit_algebraMap_int_rat_two irreducible_int_two.not_isUnit 1

/-- Unfolding equality for `stdMaximalSimplexIntRatTwo`. -/
theorem stdMaximalSimplexIntRatTwo_def :
    stdMaximalSimplexIntRatTwo =
      stdMaximalSimplex ℤ ℚ 2 (Ne.isUnit (by norm_num))
        Int.prime_two.irreducible.not_isUnit 1 := by rfl

/-- `stdMaximalSimplexIntRatTwo` yields a maximal unpointed simplex of cardinality `2`. -/
theorem stdMaximalSimplexIntRatTwo_isMaximal :
    stdMaximalSimplexIntRatTwo.toLatticeSimplex.IsMaximal :=
  stdMaximalSimplex_isMaximal isUnit_algebraMap_int_rat_two irreducible_int_two 1

/-- Positive witness: the standard `(1, 1)`-edge over `(ℤ, ℚ)` at `n = 2, π = 2`. -/
noncomputable def stdTwoStepEdgeIntRatTwo : PointedSimplex ℤ ℚ 2 2 1 :=
  stdTwoStepEdge ℤ ℚ 2 isUnit_algebraMap_int_rat_two irreducible_int_two.not_isUnit 0

/-- Unfolding equality for `stdTwoStepEdgeIntRatTwo`. -/
theorem stdTwoStepEdgeIntRatTwo_def :
    stdTwoStepEdgeIntRatTwo =
      stdTwoStepEdge ℤ ℚ 2 (Ne.isUnit (by norm_num))
        Int.prime_two.irreducible.not_isUnit 0 := by rfl

/-- Positive witness: the explicit sup norm on `ℚ_[p]^2` as an `UltrametricNorm ℚ_[p] 2`. -/
noncomputable def padicSupNorm (p : ℕ) [Fact p.Prime] : UltrametricNorm ℚ_[p] 2 :=
  UltrametricNorm.supNorm ℚ_[p] 2

/-- Unfolding equality for `padicSupNorm`. -/
theorem padicSupNorm_def (p : ℕ) [Fact p.Prime] :
    padicSupNorm p = UltrametricNorm.supNorm ℚ_[p] 2 := by rfl

/-- Evaluation formula for `padicSupNorm`. -/
theorem padicSupNorm_apply (p : ℕ) [Fact p.Prime] (v : Fin 2 → ℚ_[p]) :
    padicSupNorm p v = ‖v‖ := by rfl

/-- Negative witness: a `2`-element set of non-adjacent vertices in `LatticeVertex ℤ ℚ 2` fails
`IsLatticeSimplex 2`. -/
theorem not_isLatticeSimplex_two_nonAdjacent :
    ∃ S : Finset (LatticeVertex ℤ ℚ 2), S.card = 2 ∧ ¬ IsLatticeSimplex (2 : ℤ) S := by
  classical
  rcases not_isAdjacent_two_stdLattice_diagFourOne with ⟨v₁, v₂, hne, hnadj⟩
  refine ⟨{v₁, v₂}, Finset.card_pair hne, ?_⟩
  rintro ⟨-, k, σ, hEq⟩
  rcases (PointedSimplex.mem_vertexSet_iff σ).1 (hEq.symm ▸ Finset.mem_insert_self v₁ {v₂}) with
    ⟨i, hi⟩
  rcases (PointedSimplex.mem_vertexSet_iff σ).1
    (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)) with ⟨j, hj⟩
  have hadj := σ.isAdjacent_of_ne_vertices isUnit_algebraMap_int_rat_two (i := i) (j := j)
    (by rw [hi, hj]; exact hne)
  rw [hi, hj] at hadj; exact hnadj hadj

/-- Negative witness: the first-coordinate seminorm `v ↦ ‖v 0‖` on `K^2` vanishes on a nonzero
vector and therefore does not define an `UltrametricNorm K 2`. -/
theorem not_exists_ultrametricNorm_firstCoord {K : Type*} [NormedField K] :
    ¬ ∃ ν : UltrametricNorm K 2, ∀ v : Fin 2 → K, ν v = ‖v 0‖ := by
  rintro ⟨ν, hν⟩
  have hv0 : (![(0 : K), 1] : Fin 2 → K) = 0 := by rw [← ν.eq_zero_iff, hν]; simp
  exact one_ne_zero (congrFun hv0 1)

end Witnesses

end BruhatTits
