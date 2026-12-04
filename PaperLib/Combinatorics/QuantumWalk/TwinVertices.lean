/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QuantumWalk.RealWeightedGraph

/-!
# Twin Vertices, Spectral Twin Characterizations, and Eigenvalue-Support Bounds

Twin vertices (`RealWeightedGraph.AreTwins`, `AreTrueTwins`, `AreFalseTwins`), twin sets
(`RealWeightedGraph.IsTwinSet`), the transposition involution characterization, degree equality
and cospectrality of twins, Monterde's eigenvector characterizations for adjacency and Laplacian
matrices, non-parallelism and strong-cospectrality obstructions for twin sets of size `≥ 3`, the
eigenvalue-support lower bound `|σ_u(M)| ≥ 3` on connected graphs on `≥ 3` vertices, and concrete
`[Nontrivial]` witnesses.

## Main declarations

- **Twin relations & sets**: `RealWeightedGraph.AreTwins`, `RealWeightedGraph.AreTrueTwins`,
  `RealWeightedGraph.AreFalseTwins`, `RealWeightedGraph.IsTwinSet`,
  `RealWeightedGraph.toRealWeightedGraph_areTwins_iff`, `RealWeightedGraph.AreTwins.swapIso`.
- **Involution, cospectrality & eigenvectors**: `RealWeightedGraph.areTwins_iff_iso_swap`,
  `RealWeightedGraph.AreTwins.degree_eq`, `RealWeightedGraph.AreTwins.areCospectral_adjMatrix`,
  `RealWeightedGraph.AreTwins.areCospectral_laplacianMatrix`,
  `RealWeightedGraph.adjMatrix_mulVec_sub_single_eq_iff`,
  `RealWeightedGraph.areTwins_iff_adjMatrix_mulVec_sub_single`,
  `RealWeightedGraph.laplacianMatrix_mulVec_sub_single_eq_iff`,
  `RealWeightedGraph.areTwins_iff_laplacianMatrix_mulVec_sub_single`,
  `RealWeightedGraph.AreTwins.eigenvalue_mem_eigenvalueSupport_adjMatrix`,
  `RealWeightedGraph.AreTwins.eigenvalue_mem_eigenvalueSupport_laplacianMatrix`.
- **Twin set `≥ 3` obstructions**:
  `RealWeightedGraph.IsTwinSet.not_areStronglyCospectral_adjMatrix`,
  `RealWeightedGraph.IsTwinSet.not_areParallel_adjMatrix`,
  `RealWeightedGraph.IsTwinSet.not_areStronglyCospectral_laplacianMatrix`,
  `RealWeightedGraph.IsTwinSet.not_areParallel_laplacianMatrix`.
- **Support cardinality & signed twin supports**:
  `Matrix.card_eigenvalueSupport_ge_three_of_connected`,
  `RealWeightedGraph.IsConnected.card_eigenvalueSupport_adjMatrix_ge_three`,
  `RealWeightedGraph.IsConnected.card_eigenvalueSupport_laplacianMatrix_ge_three`,
  `RealWeightedGraph.IsConnected.card_posEigenvalueSupport_adjMatrix_ge_two`,
  `RealWeightedGraph.IsConnected.card_posEigenvalueSupport_laplacianMatrix_ge_two`,
  `RealWeightedGraph.IsSimple.zero_mem_posEigenvalueSupport_laplacianMatrix`.
- **Concrete witnesses**: positive strong-cospectrality and `|σ_u(A)| = 3` on `pathGraph 3`, plus
  `≥ 3` twin-set non-parallelism sharpness on `weightedComplete 3 0 1` and `n = 2` sharpness on
  `weightedComplete 2 0 1`.
-/

@[expose] public section

open scoped Matrix

namespace RealWeightedGraph

section Twins

variable {V : Type*} (X : RealWeightedGraph V)

/-- Two distinct vertices `u ≠ v` are **twins** in `X` if they have equal loop weights and equal
edge weights to every other vertex `z ∉ {u, v}`. -/
def AreTwins (u v : V) : Prop :=
  u ≠ v ∧ X.weight u u = X.weight v v ∧ ∀ z : V, z ≠ u → z ≠ v → X.weight u z = X.weight v z

/-- Definitional expansion of `RealWeightedGraph.AreTwins`. -/
theorem areTwins_def (u v : V) : X.AreTwins u v =
    (u ≠ v ∧ X.weight u u = X.weight v v ∧ ∀ z : V, z ≠ u → z ≠ v → X.weight u z = X.weight v z) :=
  rfl

/-- Equivalence unfolding `RealWeightedGraph.AreTwins`. -/
@[grind =]
theorem areTwins_iff {u v : V} : X.AreTwins u v ↔
    u ≠ v ∧ X.weight u u = X.weight v v ∧ ∀ z : V, z ≠ u → z ≠ v → X.weight u z = X.weight v z :=
  Iff.rfl

/-- Symmetry of `RealWeightedGraph.AreTwins`. -/
theorem AreTwins.symm {X : RealWeightedGraph V} {u v : V} (h : X.AreTwins u v) :
    X.AreTwins v u :=
  ⟨h.1.symm, h.2.1.symm, fun z hzv hzu ↦ (h.2.2 z hzu hzv).symm⟩

/-- Twins are distinct vertices. -/
theorem AreTwins.ne {X : RealWeightedGraph V} {u v : V} (h : X.AreTwins u v) : u ≠ v := h.1

/-- Distinct vertices `u` and `v` are **true twins** if they are adjacent twins (`w(u, v) ≠ 0`). -/
def AreTrueTwins (u v : V) : Prop := X.AreTwins u v ∧ X.weight u v ≠ 0

/-- Equivalence unfolding `RealWeightedGraph.AreTrueTwins`. -/
theorem areTrueTwins_iff {u v : V} : X.AreTrueTwins u v ↔ X.AreTwins u v ∧ X.weight u v ≠ 0 :=
  Iff.rfl

/-- Distinct vertices `u` and `v` are **false twins** if they are non-adjacent twins
(`w(u, v) = 0`). -/
def AreFalseTwins (u v : V) : Prop := X.AreTwins u v ∧ X.weight u v = 0

/-- Equivalence unfolding `RealWeightedGraph.AreFalseTwins`. -/
theorem areFalseTwins_iff {u v : V} : X.AreFalseTwins u v ↔ X.AreTwins u v ∧ X.weight u v = 0 :=
  Iff.rfl

/-- A subset `T : Finset V` with `|T| ≥ 2` is a **set of twins** `T(ω, η)` if every vertex in
`T` has loop weight `ω` and every pair of distinct vertices in `T` consists of twins with mutual
weight `η`. -/
def IsTwinSet (T : Finset V) (ω η : ℝ) : Prop :=
  2 ≤ T.card ∧ (∀ u ∈ T, X.weight u u = ω) ∧
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v → X.weight u v = η ∧ X.AreTwins u v)

/-- Definitional expansion of `RealWeightedGraph.IsTwinSet`. -/
theorem isTwinSet_def (T : Finset V) (ω η : ℝ) : X.IsTwinSet T ω η =
    (2 ≤ T.card ∧ (∀ u ∈ T, X.weight u u = ω) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → X.weight u v = η ∧ X.AreTwins u v)) := rfl

/-- Equivalence unfolding `RealWeightedGraph.IsTwinSet`. -/
theorem isTwinSet_iff {T : Finset V} {ω η : ℝ} : X.IsTwinSet T ω η ↔
    2 ≤ T.card ∧ (∀ u ∈ T, X.weight u u = ω) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → X.weight u v = η ∧ X.AreTwins u v) := Iff.rfl

/-- Any two distinct elements of a twin set `T(ω, η)` are twins. -/
theorem IsTwinSet.areTwins {X : RealWeightedGraph V} {T : Finset V} {ω η : ℝ}
    (hT : X.IsTwinSet T ω η) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
    X.AreTwins u v :=
  (hT.2.2 u hu v hv hne).2

/-- Every vertex in a twin set `T(ω, η)` has loop weight `ω`. -/
theorem IsTwinSet.weight_self {X : RealWeightedGraph V} {T : Finset V} {ω η : ℝ}
    (hT : X.IsTwinSet T ω η) {u : V} (hu : u ∈ T) : X.weight u u = ω :=
  hT.2.1 u hu

/-- Every pair of distinct vertices in a twin set `T(ω, η)` has mutual weight `η`. -/
theorem IsTwinSet.weight_ne {X : RealWeightedGraph V} {T : Finset V} {ω η : ℝ}
    (hT : X.IsTwinSet T ω η) {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
    X.weight u v = η :=
  (hT.2.2 u hu v hv hne).1

/-- Any pair `{u, v}` of twins forms a twin set `{u, v}` with `ω = w(u, u)` and `η = w(u, v)`. -/
theorem AreTwins.isTwinSet_pair [DecidableEq V] {X : RealWeightedGraph V} {u v : V}
    (huv : X.AreTwins u v) :
    X.IsTwinSet {u, v} (X.weight u u) (X.weight u v) := by
  refine ⟨by rw [Finset.card_pair huv.1], ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact huv.2.1.symm
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨rfl, huv⟩
    · rw [X.weight_symm]; exact ⟨rfl, huv.symm⟩
    · exact absurd rfl hxy

/-- Twin characterization on `G.toRealWeightedGraph` of a simple graph `G`. -/
theorem toRealWeightedGraph_areTwins_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.toRealWeightedGraph.AreTwins u v ↔
      u ≠ v ∧ ∀ z : V, z ≠ u → z ≠ v → (G.Adj u z ↔ G.Adj v z) := by
  rw [areTwins_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [and_iff_right (by simp)]
  refine forall₃_congr fun z _ _ ↦ ?_
  simp only [SimpleGraph.toRealWeightedGraph_weight]
  split_ifs <;> simp_all

/-- Weighted transposition involution switching twin vertices `u` and `v` and fixing all other
vertices. -/
def AreTwins.swapIso [DecidableEq V] {X : RealWeightedGraph V} {u v : V} (huv : X.AreTwins u v) :
    X.Aut where
  toEquiv := Equiv.swap u v
  map_weight' a b := by
    by_cases hau : a = u <;> by_cases hav : a = v <;> by_cases hbu : b = u <;> by_cases hbv : b = v
    all_goals try exact absurd (hau.symm.trans hav) huv.1
    all_goals try exact absurd (hbu.symm.trans hbv) huv.1
    · rw [hau, hbu]; simp [huv.2.1.symm]
    · rw [hau, hbv]; simp [X.weight_symm]
    · rw [hau]; simp [Equiv.swap_apply_of_ne_of_ne hbu hbv, huv.2.2 b hbu hbv]
    · rw [hav, hbu]; simp [X.weight_symm]
    · rw [hav, hbv]; simp [huv.2.1]
    · rw [hav]; simp [Equiv.swap_apply_of_ne_of_ne hbu hbv, huv.2.2 b hbu hbv]
    · rw [hbu]
      simp only [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
      rw [X.weight_symm a v, X.weight_symm a u]
      exact (huv.2.2 a hau hav).symm
    · rw [hbv]
      simp only [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
      rw [X.weight_symm a u, X.weight_symm a v]
      exact huv.2.2 a hau hav
    · simp [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]

/-- Evaluation of `huv.swapIso` as `Equiv.swap u v`. -/
@[simp]
theorem AreTwins.swapIso_apply [DecidableEq V] {X : RealWeightedGraph V} {u v : V}
    (huv : X.AreTwins u v) (x : V) : huv.swapIso x = Equiv.swap u v x := rfl

/-- **Transposition involution characterization**: distinct vertices `u ≠ v` are twins iff
`Equiv.swap u v` induces a weighted graph automorphism of `X`. -/
theorem areTwins_iff_iso_swap [DecidableEq V] {u v : V} (hne : u ≠ v) :
    X.AreTwins u v ↔ ∃ f : X.Aut, ∀ x : V, f x = Equiv.swap u v x := by
  refine ⟨fun h ↦ ⟨h.swapIso, fun _ ↦ rfl⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  refine ⟨hne, ?_, ?_⟩
  · have h := f.map_weight u u
    simpa [hf] using h.symm
  · intro z hzu hzv
    have h := f.map_weight u z
    simpa [hf, Equiv.swap_apply_of_ne_of_ne hzu hzv] using h.symm

section FiniteTwins

variable [Fintype V] [DecidableEq V]

/-- Twin vertices have equal weighted degrees. -/
theorem AreTwins.degree_eq {X : RealWeightedGraph V} {u v : V} (huv : X.AreTwins u v) :
    X.degree u = X.degree v := by
  have h := (huv.swapIso.degree_apply u).symm
  simpa [AreTwins.swapIso_apply] using h

/-- Twin vertices are cospectral with respect to `X.adjMatrix`. -/
theorem AreTwins.areCospectral_adjMatrix {X : RealWeightedGraph V} {u v : V}
    (huv : X.AreTwins u v) :
    X.adjMatrix.AreCospectral u v := by
  have h := huv.swapIso.areCospectral_adjMatrix u
  simpa [AreTwins.swapIso_apply] using h

/-- Twin vertices are cospectral with respect to `X.laplacianMatrix`. -/
theorem AreTwins.areCospectral_laplacianMatrix {X : RealWeightedGraph V} {u v : V}
    (huv : X.AreTwins u v) :
    X.laplacianMatrix.AreCospectral u v := by
  have h := huv.swapIso.areCospectral_laplacianMatrix u
  simpa [AreTwins.swapIso_apply] using h

/-- Every pair of vertices in a twin set `T(ω, η)` has equal weighted degree. -/
theorem IsTwinSet.degree_eq {X : RealWeightedGraph V} {T : Finset V} {ω η : ℝ}
    (hT : X.IsTwinSet T ω η) {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    X.degree u = X.degree v := by
  by_cases huv : u = v
  · subst huv; rfl
  · exact (hT.areTwins hu hv huv).degree_eq

/-- **Monterde's adjacency eigenvector criterion**: for distinct `u ≠ v`, `A(X)(e_u - e_v) =
θ(e_u - e_v)` holds iff `u` and `v` are twins in `X` and `θ = w(u, u) - w(u, v)`. -/
theorem adjMatrix_mulVec_sub_single_eq_iff {u v : V} (hne : u ≠ v) (θ : ℝ) :
    X.adjMatrix *ᵥ (Pi.single u 1 - Pi.single v 1) = θ • (Pi.single u 1 - Pi.single v 1) ↔
      X.AreTwins u v ∧ θ = X.weight u u - X.weight u v := by
  have hcoord (z : V) :
      (X.adjMatrix *ᵥ (Pi.single u 1 - Pi.single v 1)) z = X.weight z u - X.weight z v := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    simp
  constructor
  · intro h
    have hu := congrFun h u
    have hv := congrFun h v
    rw [hcoord u, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hne, sub_zero, smul_eq_mul, mul_one] at hu
    rw [hcoord v, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same,
      zero_sub, smul_eq_mul, mul_neg, mul_one, X.weight_symm v u] at hv
    refine ⟨⟨hne, by linarith, fun z hzu hzv ↦ ?_⟩, hu.symm⟩
    have hz := congrFun h z
    rw [hcoord z, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hzu, Pi.single_eq_of_ne hzv,
      sub_zero, smul_eq_mul, mul_zero, sub_eq_zero, X.weight_symm z u, X.weight_symm z v] at hz
    exact hz
  · rintro ⟨huv, rfl⟩
    ext z
    rw [hcoord z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases hzu : z = u
    · subst hzu; simp [hne, X.weight_symm]
    · by_cases hzv : z = v
      · subst hzv; simp [hne.symm, X.weight_symm, huv.2.1]
      · simp [hzu, hzv, X.weight_symm z u, X.weight_symm z v, huv.2.2 z hzu hzv]

/-- **Twin vs adjacency eigenvector characterization**: if `u ≠ v`, `u` and `v` are twins iff
`e_u - e_v` is an eigenvector of `X.adjMatrix` with eigenvalue `w(u, u) - w(u, v)`. -/
theorem areTwins_iff_adjMatrix_mulVec_sub_single {u v : V} (hne : u ≠ v) :
    X.AreTwins u v ↔
      X.adjMatrix *ᵥ (Pi.single u 1 - Pi.single v 1) =
        (X.weight u u - X.weight u v) • (Pi.single u 1 - Pi.single v 1) := by
  rw [X.adjMatrix_mulVec_sub_single_eq_iff hne]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- If `u` and `v` are twins in `X`, then `w(u, u) - w(u, v) ∈ σ_u(A(X))`. -/
theorem AreTwins.eigenvalue_mem_eigenvalueSupport_adjMatrix {X : RealWeightedGraph V} {u v : V}
    (huv : X.AreTwins u v) :
    X.weight u u - X.weight u v ∈ X.adjMatrix.eigenvalueSupport u := by
  have heig := (X.areTwins_iff_adjMatrix_mulVec_sub_single huv.1).mp huv
  exact X.adjMatrix.mem_eigenvalueSupport_of_mulVec heig (fun h0 ↦ by simp [huv.1] at h0)

/-- **Laplacian eigenvector coordinate criterion**: for distinct `u ≠ v`, `L(X)(e_u - e_v) =
θ(e_u - e_v)` holds iff `u` and `v` are twins and `θ = deg_X(u) - w(u, u) + w(u, v)`. -/
theorem laplacianMatrix_mulVec_sub_single_eq_iff {u v : V} (hne : u ≠ v) (θ : ℝ) :
    X.laplacianMatrix *ᵥ (Pi.single u 1 - Pi.single v 1) =
        θ • (Pi.single u 1 - Pi.single v 1) ↔
      X.AreTwins u v ∧ θ = X.degree u - X.weight u u + X.weight u v := by
  have hcoord (z : V) :
      (X.laplacianMatrix *ᵥ (Pi.single u 1 - Pi.single v 1)) z =
        (if z = u then X.degree u else 0) - X.weight z u -
          ((if z = v then X.degree v else 0) - X.weight z v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    by_cases hzu : z = u <;> by_cases hzv : z = v
    · exact absurd (hzu.symm.trans hzv) hne
    · simp [hzu, hne]
    · simp [hzv, hne.symm]
    · simp [hzu, hzv]
  constructor
  · intro h
    have hu := congrFun h u
    have hv := congrFun h v
    rw [hcoord u] at hu
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      sub_zero, smul_eq_mul, mul_one, ↓reduceIte, hne, zero_sub, sub_neg_eq_add] at hu
    rw [hcoord v] at hv
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same,
      zero_sub, smul_eq_mul, mul_neg, mul_one, hne.symm, ↓reduceIte, zero_sub,
      X.weight_symm v u] at hv
    have hother : ∀ z : V, z ≠ u → z ≠ v → X.weight u z = X.weight v z := fun z hzu hzv ↦ by
      have hz := congrFun h z
      rw [hcoord z] at hz
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hzu, Pi.single_eq_of_ne hzv,
        sub_zero, smul_eq_mul, mul_zero, hzu, hzv, ↓reduceIte, zero_sub, sub_neg_eq_add,
        X.weight_symm z u, X.weight_symm z v] at hz
      linarith
    have hdeg_eq : X.degree u - X.weight u u = X.degree v - X.weight v v := by linarith
    have hloop : X.weight u u = X.weight v v := by
      have hsu := X.degree_def u
      have hsv := X.degree_def v
      have hrest_eq : ∑ z ∈ Finset.univ.erase u, X.weight u z - X.weight u v =
          ∑ z ∈ Finset.univ.erase v, X.weight v z - X.weight v u := by
        have hmem_v : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have hmem_u : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_v, ← Finset.add_sum_erase _ _ hmem_u,
          add_sub_cancel_left, add_sub_cancel_left]
        have hpair_set : (Finset.univ.erase u).erase v = (Finset.univ.erase v).erase u := by
          ext z; simp [and_comm]
        rw [hpair_set]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have h1 := Finset.ne_of_mem_erase hz
        have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact hother z h1 h2
      rw [X.weight_symm v u] at hrest_eq
      linarith
    refine ⟨⟨hne, hloop, hother⟩, by linarith⟩
  · rintro ⟨huv, rfl⟩
    ext z
    rw [hcoord z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    by_cases hzu : z = u
    · subst hzu; simp [hne, X.weight_symm]
    · by_cases hzv : z = v
      · subst hzv; simp [hne.symm, X.weight_symm, huv.2.1, huv.degree_eq]; ring
      · simp [hzu, hzv, X.weight_symm z u, X.weight_symm z v, huv.2.2 z hzu hzv]

/-- **Twin vs Laplacian eigenvector characterization**: for `u ≠ v`, `u` and `v` are twins iff
`e_u - e_v` is an eigenvector of `X.laplacianMatrix` with eigenvalue
`deg_X(u) - w(u, u) + w(u, v)`. -/
theorem areTwins_iff_laplacianMatrix_mulVec_sub_single {u v : V} (hne : u ≠ v) :
    X.AreTwins u v ↔
      X.laplacianMatrix *ᵥ (Pi.single u 1 - Pi.single v 1) =
        (X.degree u - X.weight u u + X.weight u v) • (Pi.single u 1 - Pi.single v 1) := by
  rw [X.laplacianMatrix_mulVec_sub_single_eq_iff hne]
  exact ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩

/-- If `u` and `v` are twins in `X`, then `deg_X(u) - w(u, u) + w(u, v) ∈ σ_u(L(X))`. -/
theorem AreTwins.eigenvalue_mem_eigenvalueSupport_laplacianMatrix {X : RealWeightedGraph V}
    {u v : V} (huv : X.AreTwins u v) :
    X.degree u - X.weight u u + X.weight u v ∈ X.laplacianMatrix.eigenvalueSupport u := by
  have heig := (X.areTwins_iff_laplacianMatrix_mulVec_sub_single huv.1).mp huv
  exact X.laplacianMatrix.mem_eigenvalueSupport_of_mulVec heig (fun h0 ↦ by simp [huv.1] at h0)

private lemma not_realSpectralProj_mulVec_single_eq_smul_of_twinSet {M : Matrix V V ℝ}
    {T : Finset V} (θ : ℝ)
    (hspec_sym : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ z, z ≠ a → z ≠ b →
      M.realSpectralProj θ a z = M.realSpectralProj θ b z)
    (heig : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      M *ᵥ (Pi.single a 1 - Pi.single b 1) = θ • (Pi.single a 1 - Pi.single b 1))
    (hT3 : 3 ≤ T.card) {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ ∃ c : ℝ,
        M.realSpectralProj θ *ᵥ Pi.single u 1 = c • (M.realSpectralProj θ *ᵥ Pi.single y 1) := by
  rintro ⟨c, hc⟩
  by_cases hyT : y ∈ T
  · obtain ⟨z, hz, hzu, hzy⟩ : ∃ z ∈ T, z ≠ u ∧ z ≠ y := by
      have hne : ((T.erase u).erase y).Nonempty := by
        refine Finset.card_pos.mp ?_
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyu, hyT⟩), Finset.card_erase_of_mem hu]
        omega
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz), Finset.ne_of_mem_erase hz⟩
    let w : V → ℝ := (Pi.single u 1 - Pi.single z 1) + (Pi.single y 1 - Pi.single z 1)
    have hwu : w u = 1 := by simp [w, hyu.symm, hzu.symm]
    have hwy : w y = 1 := by simp [w, hyu, hzy.symm]
    have hw_eig : M *ᵥ w = θ • w := by
      rw [Matrix.mulVec_add, heig u hu z hz hzu.symm, heig y hyT z hz hzy.symm, ← smul_add]
    have hw_fix : M.realSpectralProj θ *ᵥ w = w := M.realSpectralProj_mulVec_eq_self hw_eig
    have hdot (a : V) : (M.realSpectralProj θ *ᵥ Pi.single a 1) ⬝ᵥ w = w a := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        M.realSpectralProj_transpose, dotProduct_comm, hw_fix]
      simp
    have h1 : (1 : ℝ) = c := by
      have hdot_eq := congrArg (· ⬝ᵥ w) hc
      rw [hdot u, smul_dotProduct, hdot y, hwu, hwy, smul_eq_mul, mul_one] at hdot_eq
      exact hdot_eq
    subst h1
    rw [one_smul] at hc
    have hdiff := M.realSpectralProj_mulVec_eq_self (heig u hu y hyT hyu.symm)
    rw [Matrix.mulVec_sub, hc, sub_self] at hdiff
    have hu0 := congrFun hdiff u
    simp [hyu.symm] at hu0
  · obtain ⟨v, hv, hvu⟩ : ∃ v ∈ T, v ≠ u := by
      have hne : (T.erase u).Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hu]; omega)
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv⟩
    have hyv : y ≠ v := fun h ↦ hyT (h ▸ hv)
    let d : V → ℝ := Pi.single u 1 - Pi.single v 1
    have hd_fix : M.realSpectralProj θ *ᵥ d = d :=
      M.realSpectralProj_mulVec_eq_self (heig u hu v hv hvu.symm)
    have hdot_u : (M.realSpectralProj θ *ᵥ Pi.single u 1) ⬝ᵥ d = 1 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        M.realSpectralProj_transpose, dotProduct_comm, hd_fix]
      simp [d, hvu.symm]
    have hdot_y : (M.realSpectralProj θ *ᵥ Pi.single y 1) ⬝ᵥ d = 0 := by
      simp [d, dotProduct_sub, hspec_sym u hu v hv hvu.symm y hyu hyv]
    have hdot_eq := congrArg (· ⬝ᵥ d) hc
    rw [smul_dotProduct, hdot_u, hdot_y, smul_eq_mul, mul_zero] at hdot_eq
    exact one_ne_zero hdot_eq

/-- If `T` is a twin set of size `≥ 3` (`ω, η : ℝ`), no `u ∈ T` satisfies
`E_{ω - η}(A(X)) e_u = c E_{ω - η}(A(X)) e_y` for any `y ≠ u`. -/
theorem IsTwinSet.not_realSpectralProj_adjMatrix_mulVec_eq_smul {X : RealWeightedGraph V}
    {T : Finset V} {ω η : ℝ} (hT : X.IsTwinSet T ω η) (hT3 : 3 ≤ T.card)
    {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ ∃ c : ℝ, X.adjMatrix.realSpectralProj (ω - η) *ᵥ Pi.single u 1 =
      c • (X.adjMatrix.realSpectralProj (ω - η) *ᵥ Pi.single y 1) := by
  refine not_realSpectralProj_mulVec_single_eq_smul_of_twinSet (ω - η)
    (fun a ha b hb hab z hza hzb ↦ ?_) (fun a ha b hb hab ↦ ?_) hT3 hu hyu
  · have hswap := ((hT.areTwins ha hb hab).swapIso).realSpectralProj_adjMatrix_apply (ω - η) a z
    rw [AreTwins.swapIso_apply, AreTwins.swapIso_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hza hzb] at hswap
    exact hswap.symm
  · rw [← hT.weight_self ha, ← hT.weight_ne ha hb hab]
    exact (X.areTwins_iff_adjMatrix_mulVec_sub_single hab).mp (hT.areTwins ha hb hab)

/-- If `T` is a twin set of size `≥ 3`, no `u ∈ T` is parallel to any `y ≠ u` wrt `A(X)`. -/
theorem IsTwinSet.not_areParallel_adjMatrix {X : RealWeightedGraph V} {T : Finset V} {ω η : ℝ}
    (hT : X.IsTwinSet T ω η) (hT3 : 3 ≤ T.card) {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ X.adjMatrix.AreParallel u y := fun hpar ↦
  hT.not_realSpectralProj_adjMatrix_mulVec_eq_smul hT3 hu hyu (hpar (ω - η)).1

/-- If `T` is a twin set of size `≥ 3`, no `u ∈ T` is strongly cospectral to any `y ≠ u`
wrt `A(X)`. -/
theorem IsTwinSet.not_areStronglyCospectral_adjMatrix {X : RealWeightedGraph V} {T : Finset V}
    {ω η : ℝ} (hT : X.IsTwinSet T ω η) (hT3 : 3 ≤ T.card)
    {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ X.adjMatrix.AreStronglyCospectral u y := fun hsc ↦
  hT.not_areParallel_adjMatrix hT3 hu hyu hsc.areParallel

/-- If `T` is a twin set of size `≥ 3` (`u ∈ T`), no `y ≠ u` satisfies
`E_θ(L(X)) e_u = c E_θ(L(X)) e_y` at `θ = deg_X(u) - ω + η`. -/
theorem IsTwinSet.not_realSpectralProj_laplacianMatrix_mulVec_eq_smul {X : RealWeightedGraph V}
    {T : Finset V} {ω η : ℝ} (hT : X.IsTwinSet T ω η) (hT3 : 3 ≤ T.card)
    {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ ∃ c : ℝ, X.laplacianMatrix.realSpectralProj (X.degree u - ω + η) *ᵥ Pi.single u 1 =
      c • (X.laplacianMatrix.realSpectralProj (X.degree u - ω + η) *ᵥ Pi.single y 1) := by
  refine not_realSpectralProj_mulVec_single_eq_smul_of_twinSet (X.degree u - ω + η)
    (fun a ha b hb hab z hza hzb ↦ ?_) (fun a ha b hb hab ↦ ?_) hT3 hu hyu
  · have hswap := ((hT.areTwins ha hb hab).swapIso).realSpectralProj_laplacianMatrix_apply
      (X.degree u - ω + η) a z
    rw [AreTwins.swapIso_apply, AreTwins.swapIso_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hza hzb] at hswap
    exact hswap.symm
  · rw [hT.degree_eq hu ha, ← hT.weight_self ha, ← hT.weight_ne ha hb hab]
    exact (X.areTwins_iff_laplacianMatrix_mulVec_sub_single hab).mp (hT.areTwins ha hb hab)

/-- If `T` is a twin set of size `≥ 3`, no `u ∈ T` is parallel to any `y ≠ u` wrt `L(X)`. -/
theorem IsTwinSet.not_areParallel_laplacianMatrix {X : RealWeightedGraph V} {T : Finset V}
    {ω η : ℝ} (hT : X.IsTwinSet T ω η) (hT3 : 3 ≤ T.card)
    {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ X.laplacianMatrix.AreParallel u y := fun hpar ↦
  hT.not_realSpectralProj_laplacianMatrix_mulVec_eq_smul hT3 hu hyu (hpar (X.degree u - ω + η)).1

/-- If `T` is a twin set of size `≥ 3`, no `u ∈ T` is strongly cospectral to any `y ≠ u` wrt
`L(X)`. -/
theorem IsTwinSet.not_areStronglyCospectral_laplacianMatrix {X : RealWeightedGraph V}
    {T : Finset V} {ω η : ℝ} (hT : X.IsTwinSet T ω η) (hT3 : 3 ≤ T.card)
    {u : V} (hu : u ∈ T) {y : V} (hyu : y ≠ u) :
    ¬ X.laplacianMatrix.AreStronglyCospectral u y := fun hsc ↦
  hT.not_areParallel_laplacianMatrix hT3 hu hyu hsc.areParallel

/-- For a simple graph `X`, if `u` and `v` are strongly cospectral wrt `L(X)`, then `0` belongs
to `posEigenvalueSupport L(X) u v`. -/
theorem IsSimple.zero_mem_posEigenvalueSupport_laplacianMatrix {X : RealWeightedGraph V}
    (hX : X.IsSimple) {u v : V} (hsc : X.laplacianMatrix.AreStronglyCospectral u v) :
    (0 : ℝ) ∈ X.laplacianMatrix.posEigenvalueSupport u v := by
  have hmem0 := hX.zero_mem_eigenvalueSupport_laplacianMatrix u
  rcases hsc 0 with hp | hn
  · exact (X.laplacianMatrix.mem_posEigenvalueSupport_iff u v 0).mpr ⟨hmem0, hp⟩
  · have hone : X.laplacianMatrix.realSpectralProj 0 *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) :=
      X.laplacianMatrix.realSpectralProj_mulVec_eq_self
        (by simpa [zero_smul] using hX.laplacianMatrix_mulVec_ones)
    have hdot (a : V) :
        (X.laplacianMatrix.realSpectralProj 0 *ᵥ Pi.single a 1) ⬝ᵥ (fun _ ↦ 1) = 1 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        X.laplacianMatrix.realSpectralProj_transpose, dotProduct_comm, hone]
      simp
    have hbad := congrArg (· ⬝ᵥ (fun _ : V ↦ (1 : ℝ))) hn
    rw [neg_dotProduct, hdot u, hdot v] at hbad
    norm_num at hbad

end FiniteTwins

end Twins

end RealWeightedGraph

/-! ### 5. Eigenvalue-Support Lower Bound `|σ_u(M)| ≥ 3` and Twin Signed Supports -/

section SupportLowerBound

private lemma exists_adj_across_pair_walk {V : Type*} (G : SimpleGraph V) {u v : V}
    {a z : V} (ha : a = u ∨ a = v) (hzu : z ≠ u) (hzv : z ≠ v) (p : G.Walk a z) :
    ∃ x : V, (x = u ∨ x = v) ∧ ∃ y : V, y ≠ u ∧ y ≠ v ∧ G.Adj x y := by
  induction p with
  | nil => rcases ha with rfl | rfl <;> contradiction
  | @cons a b c hadj _ ih =>
    by_cases hb : b = u ∨ b = v
    · exact ih hb hzu hzv
    · rw [not_or] at hb
      exact ⟨a, ha, b, hb.1, hb.2, hadj⟩

namespace Matrix

/-- **Support cardinality lower bound**: if the off-diagonal support graph of a real symmetric
matrix `M ∈ M_V(ℝ)` (`|V| ≥ 3`) is connected and `u ≠ v` are strongly cospectral wrt `M`, then
`|σ_u(M)| ≥ 3`. -/
theorem card_eigenvalueSupport_ge_three_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian) (hcard3 : 3 ≤ Fintype.card V)
    (hconn : ({ Adj := fun a b ↦ a ≠ b ∧ M a b ≠ 0
                symm := ⟨fun a b h ↦ ⟨h.1.symm, by
                  have hMt := congrArg (fun N : Matrix V V ℝ ↦ N b a) hM.eq
                  simp only [Matrix.conjTranspose_apply, star_trivial] at hMt
                  rw [← hMt]
                  exact h.2⟩⟩
                loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph V).Connected)
    {u v : V} (hne : u ≠ v) (hsc : M.AreStronglyCospectral u v) :
    3 ≤ (M.eigenvalueSupport u).card := by
  by_contra hlt
  have hle2 : (M.eigenvalueSupport u).card ≤ 2 := by omega
  have hdisj := M.disjoint_posEigenvalueSupport_negEigenvalueSupport u v
  have hunion := Matrix.posEigenvalueSupport_union_negEigenvalueSupport hsc
  have hsum : (M.posEigenvalueSupport u v).card + (M.negEigenvalueSupport u v).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; exact hle2
  have hpos_ne : (M.posEigenvalueSupport u v).Nonempty := by
    by_contra hpe
    rw [Finset.not_nonempty_iff_eq_empty] at hpe
    rw [hpe, Finset.empty_union] at hunion
    have hneg_all : ∀ θ ∈ M.eigenvalueSupport u,
        M.realSpectralProj θ *ᵥ Pi.single u 1 = -(M.realSpectralProj θ *ᵥ Pi.single v 1) := by
      intro θ hθ
      rw [← hunion] at hθ
      exact ((M.mem_negEigenvalueSupport_iff u v θ).mp hθ).2
    have hsum_u := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM u
    have hsum_v := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM v
    rw [← hsc.eigenvalueSupport_eq] at hsum_v
    have heq : (Pi.single u 1 : V → ℝ) = -(Pi.single v 1) := by
      rw [← hsum_u, ← hsum_v, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun θ hθ ↦ hneg_all θ hθ
    have hu0 := congrFun heq u
    simp [hne] at hu0
  have hneg_ne : (M.negEigenvalueSupport u v).Nonempty := by
    by_contra hne_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hne_empty
    rw [hne_empty, Finset.union_empty] at hunion
    have hpos_all : ∀ θ ∈ M.eigenvalueSupport u,
        M.realSpectralProj θ *ᵥ Pi.single u 1 = M.realSpectralProj θ *ᵥ Pi.single v 1 := by
      intro θ hθ
      rw [← hunion] at hθ
      exact ((M.mem_posEigenvalueSupport_iff u v θ).mp hθ).2
    have hsum_u := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM u
    have hsum_v := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM v
    rw [← hsc.eigenvalueSupport_eq] at hsum_v
    have heq : (Pi.single u 1 : V → ℝ) = Pi.single v 1 := by
      rw [← hsum_u, ← hsum_v]
      exact Finset.sum_congr rfl fun θ hθ ↦ hpos_all θ hθ
    have hu0 := congrFun heq u
    simp [hne] at hu0
  have hpc : (M.posEigenvalueSupport u v).card = 1 := by
    have := Finset.card_pos.mpr hpos_ne
    have := Finset.card_pos.mpr hneg_ne
    omega
  have hnc : (M.negEigenvalueSupport u v).card = 1 := by
    have := Finset.card_pos.mpr hpos_ne
    have := Finset.card_pos.mpr hneg_ne
    omega
  obtain ⟨θp, hp_eq⟩ := Finset.card_eq_one.mp hpc
  obtain ⟨θn, hn_eq⟩ := Finset.card_eq_one.mp hnc
  have hp_mem : θp ∈ M.eigenvalueSupport u :=
    ((M.mem_posEigenvalueSupport_iff u v θp).mp (hp_eq ▸ Finset.mem_singleton_self θp)).1
  have hp_vec : M.realSpectralProj θp *ᵥ Pi.single u 1 = M.realSpectralProj θp *ᵥ Pi.single v 1 :=
    ((M.mem_posEigenvalueSupport_iff u v θp).mp (hp_eq ▸ Finset.mem_singleton_self θp)).2
  have hn_mem : θn ∈ M.eigenvalueSupport u :=
    ((M.mem_negEigenvalueSupport_iff u v θn).mp (hn_eq ▸ Finset.mem_singleton_self θn)).1
  have hn_vec :
      M.realSpectralProj θn *ᵥ Pi.single u 1 = -(M.realSpectralProj θn *ᵥ Pi.single v 1) :=
    ((M.mem_negEigenvalueSupport_iff u v θn).mp (hn_eq ▸ Finset.mem_singleton_self θn)).2
  have hn_vec_v :
      M.realSpectralProj θn *ᵥ Pi.single v 1 = -(M.realSpectralProj θn *ᵥ Pi.single u 1) := by
    rw [hn_vec, neg_neg]
  have hne_eig : θp ≠ θn := fun heq ↦ by
    have hp_in := hp_eq ▸ Finset.mem_singleton_self θp
    have hn_in : θp ∈ M.negEigenvalueSupport u v := heq ▸ (hn_eq ▸ Finset.mem_singleton_self θn)
    exact Finset.disjoint_left.mp hdisj hp_in hn_in
  have hsupp_eq : M.eigenvalueSupport u = {θp, θn} := by
    rw [← hunion, hp_eq, hn_eq]; ext x; simp
  have hsum_u : M.realSpectralProj θp *ᵥ Pi.single u 1 + M.realSpectralProj θn *ᵥ Pi.single u 1 =
      Pi.single u 1 := by
    have hs := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM u
    rw [hsupp_eq, Finset.sum_pair hne_eig] at hs
    exact hs
  have hsum_v : M.realSpectralProj θp *ᵥ Pi.single v 1 + M.realSpectralProj θn *ᵥ Pi.single v 1 =
      Pi.single v 1 := by
    have hs := M.sum_realSpectralProj_eigenvalueSupport_mulVec_single hM v
    rw [← hsc.eigenvalueSupport_eq, hsupp_eq, Finset.sum_pair hne_eig] at hs
    exact hs
  have hEp : M.realSpectralProj θp *ᵥ Pi.single u 1 =
      (1 / 2 : ℝ) • (Pi.single u 1 + Pi.single v 1) := by
    have hv' := hsum_v
    rw [← hp_vec, hn_vec_v] at hv'
    ext z; have hu := congrFun hsum_u z; have hv := congrFun hv' z
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    linarith
  have hEn : M.realSpectralProj θn *ᵥ Pi.single u 1 =
      (1 / 2 : ℝ) • (Pi.single u 1 - Pi.single v 1) := by
    have hv' := hsum_v
    rw [← hp_vec, hn_vec_v] at hv'
    ext z; have hu := congrFun hsum_u z; have hv := congrFun hv' z
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    linarith
  have hMu : M *ᵥ Pi.single u 1 = θp • (M.realSpectralProj θp *ᵥ Pi.single u 1) +
      θn • (M.realSpectralProj θn *ᵥ Pi.single u 1) := by
    conv_lhs => rw [← hsum_u, Matrix.mulVec_add, Matrix.mulVec_mulVec, M.mul_realSpectralProj,
      Matrix.mulVec_mulVec, M.mul_realSpectralProj, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hMv : M *ᵥ Pi.single v 1 = θp • (M.realSpectralProj θp *ᵥ Pi.single v 1) +
      θn • (M.realSpectralProj θn *ᵥ Pi.single v 1) := by
    conv_lhs => rw [← hsum_v, Matrix.mulVec_add, Matrix.mulVec_mulVec, M.mul_realSpectralProj,
      Matrix.mulVec_mulVec, M.mul_realSpectralProj, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hz_zero (z : V) (hzu : z ≠ u) (hzv : z ≠ v) : M u z = 0 ∧ M v z = 0 := by
    have hMt : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
    have huz_col := congrFun hMu z
    rw [Matrix.mulVec_single_one] at huz_col
    simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEp, hEn, Pi.sub_apply,
      Pi.single_eq_of_ne hzu, Pi.single_eq_of_ne hzv, add_zero, sub_zero, mul_zero] at huz_col
    have hvz_col := congrFun hMv z
    rw [Matrix.mulVec_single_one] at hvz_col
    simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hp_vec,
      hn_vec_v, Pi.neg_apply, hEp, hEn, Pi.sub_apply,
      Pi.single_eq_of_ne hzu, Pi.single_eq_of_ne hzv, add_zero, sub_zero, mul_zero,
      neg_zero] at hvz_col
    have hsym (a : V) : M a z = M z a := congrArg (fun N : Matrix V V ℝ ↦ N z a) hMt
    exact ⟨huz_col.symm ▸ hsym u, hvz_col.symm ▸ hsym v⟩
  obtain ⟨z, hz⟩ : ({u, v} : Finset V)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hne]
    omega
  rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨p⟩ := hconn u z
  obtain ⟨x, hx, y, hyu, hyv, hadj⟩ := exists_adj_across_pair_walk _ (Or.inl rfl) hz.1 hz.2 p
  rcases hx with rfl | rfl
  · exact hadj.2 (hz_zero y hyu hyv).1
  · exact hadj.2 (hz_zero y hyu hyv).2

end Matrix

namespace RealWeightedGraph

/-- On a connected real-weighted graph on `≥ 3` vertices, strongly cospectral vertices `u ≠ v`
wrt `A(X)` satisfy `|σ_u(A(X))| ≥ 3`. -/
theorem IsConnected.card_eigenvalueSupport_adjMatrix_ge_three {V : Type*} [Fintype V]
    [DecidableEq V] {X : RealWeightedGraph V} (hX : X.IsConnected) (hcard3 : 3 ≤ Fintype.card V)
    {u v : V} (hne : u ≠ v) (hsc : X.adjMatrix.AreStronglyCospectral u v) :
    3 ≤ (X.adjMatrix.eigenvalueSupport u).card := by
  refine Matrix.card_eigenvalueSupport_ge_three_of_connected X.adjMatrix_isHermitian hcard3
    ?_ hne hsc
  exact hX

/-- On a connected real-weighted graph on `≥ 3` vertices, strongly cospectral vertices `u ≠ v`
wrt `L(X)` satisfy `|σ_u(L(X))| ≥ 3`. -/
theorem IsConnected.card_eigenvalueSupport_laplacianMatrix_ge_three {V : Type*} [Fintype V]
    [DecidableEq V] {X : RealWeightedGraph V} (hX : X.IsConnected) (hcard3 : 3 ≤ Fintype.card V)
    {u v : V} (hne : u ≠ v) (hsc : X.laplacianMatrix.AreStronglyCospectral u v) :
    3 ≤ (X.laplacianMatrix.eigenvalueSupport u).card := by
  refine Matrix.card_eigenvalueSupport_ge_three_of_connected X.laplacianMatrix_isHermitian hcard3
    ?_ hne hsc
  have hsupp_eq : ({ Adj := fun a b ↦ a ≠ b ∧ X.laplacianMatrix a b ≠ 0
                     symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
                       rw [← X.laplacianMatrix_isSymm]; exact h.2⟩⟩
                     loopless := ⟨fun _ h ↦ h.1 rfl⟩ } : SimpleGraph V) = X.supportGraph := by
    ext a b
    simp only [X.supportGraph_adj, X.laplacianMatrix_apply, ne_eq]
    constructor <;> rintro ⟨hab, hnz⟩
    · exact ⟨hab, fun h0 ↦ hnz (by simp [hab, h0])⟩
    · exact ⟨hab, by simp [hab, hnz]⟩
  rw [hsupp_eq]
  exact hX

/-- For strongly cospectral twins `u, v` wrt `A(X)`, `σ_{u,v}^-(A(X)) = {w(u, u) - w(u, v)}`
(`|σ_{u,v}^-| = 1`), and on connected graphs with `|V| ≥ 3`, `|σ_{u,v}^+(A(X))| ≥ 2`. -/
theorem IsConnected.card_posEigenvalueSupport_adjMatrix_ge_two {V : Type*} [Fintype V]
    [DecidableEq V] {X : RealWeightedGraph V} (hX : X.IsConnected) (hcard3 : 3 ≤ Fintype.card V)
    {u v : V} (huv : X.AreTwins u v) (hsc : X.adjMatrix.AreStronglyCospectral u v) :
    X.adjMatrix.negEigenvalueSupport u v = {X.weight u u - X.weight u v} ∧
      2 ≤ (X.adjMatrix.posEigenvalueSupport u v).card := by
  have hneg := hsc.negEigenvalueSupport_eq_of_sub_single X.adjMatrix_isHermitian huv.1
    ((X.areTwins_iff_adjMatrix_mulVec_sub_single huv.1).mp huv)
  have h3 := hX.card_eigenvalueSupport_adjMatrix_ge_three hcard3 huv.1 hsc
  have hcard : (X.adjMatrix.posEigenvalueSupport u v).card +
      (X.adjMatrix.negEigenvalueSupport u v).card = (X.adjMatrix.eigenvalueSupport u).card := by
    rw [← Finset.card_union_of_disjoint
        (X.adjMatrix.disjoint_posEigenvalueSupport_negEigenvalueSupport u v),
      Matrix.posEigenvalueSupport_union_negEigenvalueSupport hsc]
  rw [hneg, Finset.card_singleton] at hcard
  exact ⟨hneg, by omega⟩

/-- For strongly cospectral twins `u, v` wrt `L(X)`, `σ_{u,v}^-(L(X)) = {deg_X(u) - w(u, u) +
w(u, v)}` (`|σ_{u,v}^-| = 1`), and on connected graphs with `|V| ≥ 3`, `|σ_{u,v}^+(L(X))| ≥ 2`. -/
theorem IsConnected.card_posEigenvalueSupport_laplacianMatrix_ge_two {V : Type*} [Fintype V]
    [DecidableEq V] {X : RealWeightedGraph V} (hX : X.IsConnected) (hcard3 : 3 ≤ Fintype.card V)
    {u v : V} (huv : X.AreTwins u v) (hsc : X.laplacianMatrix.AreStronglyCospectral u v) :
    X.laplacianMatrix.negEigenvalueSupport u v = {X.degree u - X.weight u u + X.weight u v} ∧
      2 ≤ (X.laplacianMatrix.posEigenvalueSupport u v).card := by
  have hneg := hsc.negEigenvalueSupport_eq_of_sub_single X.laplacianMatrix_isHermitian huv.1
    ((X.areTwins_iff_laplacianMatrix_mulVec_sub_single huv.1).mp huv)
  have h3 := hX.card_eigenvalueSupport_laplacianMatrix_ge_three hcard3 huv.1 hsc
  have hcard : (X.laplacianMatrix.posEigenvalueSupport u v).card +
      (X.laplacianMatrix.negEigenvalueSupport u v).card =
      (X.laplacianMatrix.eigenvalueSupport u).card := by
    rw [← Finset.card_union_of_disjoint
        (X.laplacianMatrix.disjoint_posEigenvalueSupport_negEigenvalueSupport u v),
      Matrix.posEigenvalueSupport_union_negEigenvalueSupport hsc]
  rw [hneg, Finset.card_singleton] at hcard
  exact ⟨hneg, by omega⟩

end RealWeightedGraph

end SupportLowerBound

/-! ### 6. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

namespace RealWeightedGraph

section ConcreteWitnesses

/-- Positive witness (`|T| = 2`, connected `n = 3`): in `(SimpleGraph.pathGraph 3)`,
vertices `0` and `2` are false twins and strongly cospectral wrt `adjMatrix`. -/
theorem areFalseTwins_pathGraph_three_zero_two :
    (SimpleGraph.pathGraph 3).toRealWeightedGraph.AreFalseTwins 0 2 ∧
      (SimpleGraph.pathGraph 3).toRealWeightedGraph.adjMatrix.AreStronglyCospectral 0 2 := by
  refine ⟨⟨(toRealWeightedGraph_areTwins_iff _ 0 2).mpr ⟨by decide, fun z hzu hzv ↦ ?_⟩, ?_⟩, ?_⟩
  · fin_cases z
    · exact absurd rfl hzu
    · simp [SimpleGraph.pathGraph_adj]
    · exact absurd rfl hzv
  · simp [SimpleGraph.toRealWeightedGraph_weight, SimpleGraph.pathGraph_adj]
  · simpa [SimpleGraph.toRealWeightedGraph_adjMatrix] using
      Matrix.areStronglyCospectral_adjMatrix_pathGraph_three_zero_two

/-- Positive signed-support witness on `pathGraph 3`: `|σ_0(A)| = 3` and `|σ_{0,2}^+(A)| = 2`. -/
theorem card_posEigenvalueSupport_pathGraph_three_zero_two :
    ((SimpleGraph.pathGraph 3).toRealWeightedGraph.adjMatrix.negEigenvalueSupport 0 2) = {0} ∧
      2 ≤ ((SimpleGraph.pathGraph 3).toRealWeightedGraph.adjMatrix.posEigenvalueSupport 0 2).card :=
  by
  have hconn : (SimpleGraph.pathGraph 3).toRealWeightedGraph.IsConnected :=
    (SimpleGraph.toRealWeightedGraph_isConnected_iff _).mpr
      (SimpleGraph.connected_pathGraph_add_one 2)
  have hpair := hconn.card_posEigenvalueSupport_adjMatrix_ge_two (by decide)
    areFalseTwins_pathGraph_three_zero_two.1.1 areFalseTwins_pathGraph_three_zero_two.2
  simpa [SimpleGraph.toRealWeightedGraph_weight, SimpleGraph.pathGraph_adj] using hpair

/-- Sharpness witness for `|T| ≥ 3`: on `weightedComplete 3 0 1` (`K₃`), `{0, 1, 2}` is a twin
set of size `3`, so `0` and `1` are neither strongly cospectral nor parallel wrt `adjMatrix`. -/
theorem not_areStronglyCospectral_weightedComplete_three_zero_one :
    (weightedComplete 3 0 1).IsTwinSet Finset.univ 0 1 ∧
      ¬ (weightedComplete 3 0 1).adjMatrix.AreParallel 0 1 ∧
      ¬ (weightedComplete 3 0 1).adjMatrix.AreStronglyCospectral 0 1 := by
  have hT : (weightedComplete 3 0 1).IsTwinSet Finset.univ 0 1 := by
    refine ⟨by simp, fun u _ ↦ by simp, fun u _ v _ huv ↦ ?_⟩
    exact ⟨by simp [huv], huv, by simp, fun z hzu hzv ↦ by simp [hzu.symm, hzv.symm]⟩
  exact ⟨hT, hT.not_areParallel_adjMatrix (by simp) (Finset.mem_univ _) (by decide),
    hT.not_areStronglyCospectral_adjMatrix (by simp) (Finset.mem_univ _) (by decide)⟩

/-- Sharpness witness for `3 ≤ |V|` in `card_eigenvalueSupport_ge_three_of_connected`: on
`weightedComplete 2 0 1` (`K₂`), `0` and `1` are strongly cospectral twins with `|σ_0(A)| = 2`. -/
theorem card_eigenvalueSupport_weightedComplete_two_zero_one :
    ((weightedComplete 2 0 1).adjMatrix.eigenvalueSupport 0).card = 2 := by
  have hsc : (weightedComplete 2 0 1).adjMatrix.AreStronglyCospectral 0 1 := by
    simpa [weightedComplete_two_adjMatrix] using
      Matrix.areStronglyCospectral_weightedK2 0 one_ne_zero
  have hp : (weightedComplete 2 0 1).adjMatrix.posEigenvalueSupport 0 1 = {1} := by
    simpa [weightedComplete_two_adjMatrix] using
      Matrix.posEigenvalueSupport_weightedK2 0 one_ne_zero
  have hn : (weightedComplete 2 0 1).adjMatrix.negEigenvalueSupport 0 1 = {-1} := by
    simpa [weightedComplete_two_adjMatrix] using
      Matrix.negEigenvalueSupport_weightedK2 0 one_ne_zero
  rw [← Matrix.posEigenvalueSupport_union_negEigenvalueSupport hsc, hp, hn,
    Finset.union_comm, ← Finset.insert_eq, Finset.card_pair (by norm_num)]

end ConcreteWitnesses

end RealWeightedGraph
