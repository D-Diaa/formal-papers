/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Covering
import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.PetersenFactor
import Mathlib.Data.Fintype.Pi

/-!
# Iterated Common Coverings of Even- and Odd-Degree Generalized Graphs

This module combines Petersen's two-factorization theorem and its odd-degree semi-edge-absorbing
extension (`PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.PetersenFactor`) with the diagonal
`(a, b)`-factorizable common covering engine
(`PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Covering`) to construct explicit product-order
common coverings for finite families of regular generalized graphs:

1. **Even-degree semi-edge-free families
   (`PaperLib.SemiEdgeGraph.exists_commonCovering_family_of_even`,
   `PaperLib.SemiEdgeGraph.exists_commonCovering_of_even`)**: any finite family of nonempty finite
   `d`-regular (`Even d`) generalized graphs without semi-edges shares a finite `d`-regular
   semi-edge-free common covering on `∀ i : Fin n, V i` (of order `∏ i, |V i|`) whose vertex
   covering projections are the coordinate evaluations `x ↦ x i`, inheriting simplicity whenever
   at least one factor is simple.
2. **Odd-degree families with semi-edge-absorbing `1`-factors
   (`PaperLib.SemiEdgeGraph.exists_commonCovering_family_of_odd`,
   `PaperLib.SemiEdgeGraph.exists_commonCovering_of_odd`)**: any finite family of nonempty finite
   `d`-regular (`Odd d`) generalized graphs each possessing a `1`-factor that contains all of its
   semi-edges shares a finite `d`-regular common covering on `∀ i : Fin n, V i` (of order
   `∏ i, |V i|`) that again possesses a semi-edge-absorbing `1`-factor and inherits absence of
   semi-edges or simplicity whenever any single factor has that property.
3. **`SimpleGraph` product-order corollaries and concrete benchmarks**: extraction of `d`-regular
   `SimpleGraph` common coverings of order `∏ i, Fintype.card (V i)` when at least one factor is
   simple, illustrated on `(dipole 4, K₅)` (`d = 4`) and `(bouquet 1 1, K₄)` (`d = 3`).

## Main results

* `PaperLib.SemiEdgeGraph.exists_commonCovering_family_two_mul`,
  `PaperLib.SemiEdgeGraph.exists_commonCovering_family_of_even`,
  `PaperLib.SemiEdgeGraph.exists_toSimpleGraph_commonCovering_family_of_even`,
  `PaperLib.SemiEdgeGraph.exists_simpleGraph_card_commonCovering_family_of_even`,
  `PaperLib.SemiEdgeGraph.exists_commonCovering_of_even`: iterated and binary common coverings for
  even-degree semi-edge-free families and `SimpleGraph` extraction when a factor is simple.
* `PaperLib.SemiEdgeGraph.exists_commonCovering_family_two_mul_add_one`,
  `PaperLib.SemiEdgeGraph.exists_commonCovering_family_of_odd`,
  `PaperLib.SemiEdgeGraph.exists_toSimpleGraph_commonCovering_family_of_odd`,
  `PaperLib.SemiEdgeGraph.exists_simpleGraph_card_commonCovering_family_of_odd`,
  `PaperLib.SemiEdgeGraph.exists_commonCovering_of_odd`: iterated and binary common coverings for
  odd-degree families admitting semi-edge-absorbing `1`-factors and `SimpleGraph` extraction.
* `PaperLib.SemiEdgeGraph.exists_simple_commonCovering_dipole_four_complete_five`,
  `PaperLib.SemiEdgeGraph.exists_simple_commonCovering_bouquet_complete_four`: concrete even- and
  odd-degree simple common covering benchmarks.

## References

* Petersen, J. (1891). Die Theorie der regulären graphs. *Acta Mathematica*,
  DOI: `10.1007/bf02392606`.
* Gross, J. L. (1974). Voltage graphs. *Discrete Mathematics*, 9(3), 239–246.
* Angluin, D., & Gardiner, A. (1981). Finite common coverings of pairs of regular graphs.
  *Journal of Combinatorial Theory, Series B*, 30(2), 184–187.
  DOI: `10.1016/0095-8956(81)90062-9`.
* Leighton, F. T. (1982). Finite common coverings of graphs.
  *Journal of Combinatorial Theory, Series B*, DOI: `10.1016/0095-8956(82)90042-9`.
* Malnič, A., Nedela, R., & Škoviera, M. (2000). Lifting graph automorphisms by voltage
  assignments. *European Journal of Combinatorics*, 21(7), 927–947.
  DOI: `10.1006/eujc.2000.0390`.
* Bondy, J. A., & Murty, U. S. R. (2007). *Graph Theory*. Springer.
  DOI: `10.1007/978-1-84628-970-5`.
* Chartrand, G., Lesniak, L., & Zhang, P. (2015). *Graphs & Digraphs*. CRC Press.
  DOI: `10.1201/b19731`.
-/

public section

namespace PaperLib

universe u₁ v₁ u₂ v₂ u v

namespace SemiEdgeGraph

/-! ### 1. Even-degree iterated and binary common coverings -/

section EvenCommonCovering

/-- Iterated common covering for `(2 * b)`-regular semi-edge-free families: any finite family of
nonempty finite `(2 * b)`-regular generalized graphs without semi-edges admits a common covering on
`∀ i : Fin n, V i` with coordinate vertex projections, no semi-edges, and a
`(0, b)`-factorization. -/
theorem exists_commonCovering_family_two_mul
    {n b : ℕ} {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hns : ∀ i : Fin n, (G i).NoSemiEdges)
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree (2 * b)) :
    ∃ (D_tot : Type u) (_ : Fintype D_tot) (G_tot : SemiEdgeGraph (∀ i : Fin n, V i) D_tot),
      G_tot.IsRegularOfDegree (2 * b) ∧
      G_tot.NoSemiEdges ∧
      G_tot.HasABFactorization 0 b ∧
      (∃ π : ∀ i : Fin n, CoveringMap G_tot (G i), ∀ i x, (π i).vertMap x = x i) ∧
      (∀ i₀ : Fin n, (G i₀).IsSimple → G_tot.IsSimple) := by
  have hAB : ∀ i : Fin n, (G i).HasABFactorization 0 b :=
    fun i ↦ exists_hasABFactorization_zero_of_even (hns i) (hreg i)
  obtain ⟨D_tot, hFin, G_tot, hG_ab, hG_reg, hcov, hG_ns, _, hG_simp⟩ :=
    exists_commonCovering_family_of_hasABFactorization hAB
  rw [zero_add] at hG_reg
  refine ⟨D_tot, hFin, G_tot, hG_reg, hG_ns rfl, hG_ab, ?_, hG_simp⟩
  exact ⟨fun i ↦ (hcov i).choose, fun i x ↦ congrFun (hcov i).choose_spec x⟩

/-- **Iterated common covering for even-degree semi-edge-free families.** Given `Even d` and a
finite family of nonempty finite `d`-regular generalized graphs `G i` without semi-edges, there
exists a finite `d`-regular semi-edge-free generalized graph `G_tot` on `∀ i : Fin n, V i`
admitting a `(0, d / 2)`-factorization and covering projections `π i : G_tot → G i` with
`(π i).vertMap x = x i` (inheriting simplicity whenever some `G i₀` is simple). -/
theorem exists_commonCovering_family_of_even
    {n d : ℕ} (hd : Even d) {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hns : ∀ i : Fin n, (G i).NoSemiEdges)
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree d) :
    ∃ (D_tot : Type u) (_ : Fintype D_tot) (G_tot : SemiEdgeGraph (∀ i : Fin n, V i) D_tot),
      G_tot.IsRegularOfDegree d ∧
      G_tot.NoSemiEdges ∧
      G_tot.HasABFactorization 0 (d / 2) ∧
      (∃ π : ∀ i : Fin n, CoveringMap G_tot (G i), ∀ i x, (π i).vertMap x = x i) ∧
      (∀ i₀ : Fin n, (G i₀).IsSimple → G_tot.IsSimple) := by
  have hAB : ∀ i : Fin n, (G i).HasABFactorization 0 (d / 2) :=
    fun i ↦ exists_hasABFactorization_of_even hd (hns i) (hreg i)
  obtain ⟨D_tot, hFin, G_tot, hG_ab, hG_reg, hcov, hG_ns, _, hG_simp⟩ :=
    exists_commonCovering_family_of_hasABFactorization hAB
  have hd_eq : 0 + 2 * (d / 2) = d := by obtain ⟨b, rfl⟩ := hd; omega
  rw [hd_eq] at hG_reg
  refine ⟨D_tot, hFin, G_tot, hG_reg, hG_ns rfl, hG_ab, ?_, hG_simp⟩
  exact ⟨fun i ↦ (hcov i).choose, fun i x ↦ congrFun (hcov i).choose_spec x⟩

/-- When at least one graph in a finite even-degree semi-edge-free family is simple, the family
admits a `d`-regular `SimpleGraph (∀ i : Fin n, V i)` common covering with coordinate
projections. -/
theorem exists_toSimpleGraph_commonCovering_family_of_even
    {n d : ℕ} (hd : Even d) {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hns : ∀ i : Fin n, (G i).NoSemiEdges)
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree d)
    {i₀ : Fin n} (hS₀ : (G i₀).IsSimple) :
    ∃ (H : SimpleGraph (∀ i : Fin n, V i)) (_ : H.LocallyFinite),
      H.IsRegularOfDegree d ∧
      ∃ π : ∀ i : Fin n, CoveringMap (ofSimpleGraph H) (G i), ∀ i x, (π i).vertMap x = x i := by
  classical
  have : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  obtain ⟨_, _, G_tot, hG_reg, _, _, ⟨π, hπ⟩, hG_simp⟩ :=
    exists_commonCovering_family_of_even hd hns hreg
  have hS : G_tot.IsSimple := hG_simp i₀ hS₀
  let H : SimpleGraph (∀ i : Fin n, V i) := G_tot.toSimpleGraph
  have hLF : H.LocallyFinite := inferInstance
  have hH_reg : H.IsRegularOfDegree d :=
    (hS.isRegularOfDegree_toSimpleGraph_iff (d := d)).mpr hG_reg
  refine ⟨H, hLF, hH_reg, fun i ↦ (π i).comp hS.coveringMapOfSimpleGraphToSimpleGraph, ?_⟩
  intro i x
  simp only [CoveringMap.comp_vertMap, Function.comp_apply,
    hS.coveringMapOfSimpleGraphToSimpleGraph_vertMap, id_eq, hπ]

/-- Product-order `SimpleGraph` corollary for even-degree semi-edge-free families with at least one
simple member: produces a finite `d`-regular simple graph of order `∏ i, Fintype.card (V i)`. -/
theorem exists_simpleGraph_card_commonCovering_family_of_even
    {n d : ℕ} (hd : Even d) {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hns : ∀ i : Fin n, (G i).NoSemiEdges)
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree d)
    {i₀ : Fin n} (hS₀ : (G i₀).IsSimple) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W) (_ : H.LocallyFinite),
      Fintype.card W = (∏ i : Fin n, Fintype.card (V i)) ∧
      H.IsRegularOfDegree d ∧
      ∀ i : Fin n, Nonempty (CoveringMap (ofSimpleGraph H) (G i)) := by
  classical
  obtain ⟨H, hLF, hH_reg, π, _⟩ :=
    exists_toSimpleGraph_commonCovering_family_of_even hd hns hreg hS₀
  exact ⟨∀ i : Fin n, V i, inferInstance, inferInstance, H, hLF, Fintype.card_pi, hH_reg,
    fun i ↦ ⟨π i⟩⟩

/-- Binary even-degree common covering on `V₁ × V₂` for two nonempty finite `d`-regular
generalized graphs without semi-edges. -/
theorem exists_commonCovering_of_even
    {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂} {d : ℕ} (hd : Even d)
    [Finite V₁] [Nonempty V₁] [Finite D₁] [Finite V₂] [Nonempty V₂] [Finite D₂]
    {G₁ : SemiEdgeGraph V₁ D₁} {G₂ : SemiEdgeGraph V₂ D₂}
    (hns₁ : G₁.NoSemiEdges) (hns₂ : G₂.NoSemiEdges)
    (hreg₁ : G₁.IsRegularOfDegree d) (hreg₂ : G₂.IsRegularOfDegree d) :
    ∃ (D : Type (max u₁ u₂)) (_ : Fintype D) (G : SemiEdgeGraph (V₁ × V₂) D)
      (π₁ : CoveringMap G G₁) (π₂ : CoveringMap G G₂),
      π₁.vertMap = Prod.fst ∧ π₂.vertMap = Prod.snd ∧
      G.IsRegularOfDegree d ∧ G.NoSemiEdges ∧ G.HasABFactorization 0 (d / 2) ∧
      (G₁.IsSimple ∨ G₂.IsSimple → G.IsSimple) := by
  have h₁ := exists_hasABFactorization_of_even hd hns₁ hreg₁
  have h₂ := exists_hasABFactorization_of_even hd hns₂ hreg₂
  obtain ⟨D, hFin, G, π₁, π₂, hp₁, hp₂, hAB, hreg, hns, _, hsimp⟩ :=
    exists_commonCovering_of_hasABFactorization h₁ h₂
  have hd_eq : 0 + 2 * (d / 2) = d := by obtain ⟨b, rfl⟩ := hd; omega
  rw [hd_eq] at hreg
  exact ⟨D, hFin, G, π₁, π₂, hp₁, hp₂, hreg, hns rfl, hAB, hsimp⟩

end EvenCommonCovering

/-! ### 2. Odd-degree iterated and binary common coverings -/

section OddCommonCovering

/-- Iterated common covering for `(2 * b + 1)`-regular families possessing semi-edge-absorbing
`1`-factors. -/
theorem exists_commonCovering_family_two_mul_add_one
    {n b : ℕ} {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree (2 * b + 1))
    (hfac : ∀ i : Fin n, ∃ M : Set (D i), (G i).IsOneFactor M ∧
      ∀ e : D i, (G i).IsSemiEdge e → e ∈ M) :
    ∃ (D_tot : Type u) (_ : Fintype D_tot) (G_tot : SemiEdgeGraph (∀ i : Fin n, V i) D_tot),
      G_tot.IsRegularOfDegree (2 * b + 1) ∧
      (∃ M_tot : Set D_tot, G_tot.IsOneFactor M_tot ∧
        ∀ e : D_tot, G_tot.IsSemiEdge e → e ∈ M_tot) ∧
      G_tot.HasABFactorization 1 b ∧
      (∃ π : ∀ i : Fin n, CoveringMap G_tot (G i), ∀ i x, (π i).vertMap x = x i) ∧
      (∀ i₀ : Fin n, (G i₀).NoSemiEdges → G_tot.NoSemiEdges) ∧
      (∀ i₀ : Fin n, (G i₀).IsSimple → G_tot.IsSimple) := by
  have hAB : ∀ i : Fin n, (G i).HasABFactorization 1 b := fun i ↦ by
    obtain ⟨M, hM, hsemi⟩ := hfac i
    exact exists_hasABFactorization_one_of_isOneFactor (hreg i) hM hsemi
  obtain ⟨D_tot, hFin, G_tot, hG_ab, hG_reg, hcov, _, hG_one, hG_simp⟩ :=
    exists_commonCovering_family_of_hasABFactorization hAB
  rw [Nat.add_comm 1 (2 * b)] at hG_reg
  let π : ∀ i : Fin n, CoveringMap G_tot (G i) := fun i ↦ (hcov i).choose
  refine ⟨D_tot, hFin, G_tot, hG_reg, hG_one rfl, hG_ab,
    ⟨π, fun i x ↦ congrFun (hcov i).choose_spec x⟩,
    fun i₀ hns ↦ (π i₀).noSemiEdges_of_coveringMap hns, hG_simp⟩

/-- **Iterated common covering for odd-degree families with semi-edge-absorbing `1`-factors.**
Given `Odd d` and a finite family of nonempty finite `d`-regular generalized graphs `G i` each
possessing a `1`-factor containing every semi-edge of `G i`, there exists a finite `d`-regular
generalized graph `G_tot` on `∀ i : Fin n, V i` possessing a semi-edge-absorbing `1`-factor, a
`(1, (d - 1) / 2)`-factorization, and covering projections `π i : G_tot → G i` with
`(π i).vertMap x = x i` (inheriting `NoSemiEdges` or `IsSimple` whenever some `G i₀` has it). -/
theorem exists_commonCovering_family_of_odd
    {n d : ℕ} (hd : Odd d) {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree d)
    (hfac : ∀ i : Fin n, ∃ M : Set (D i), (G i).IsOneFactor M ∧
      ∀ e : D i, (G i).IsSemiEdge e → e ∈ M) :
    ∃ (D_tot : Type u) (_ : Fintype D_tot) (G_tot : SemiEdgeGraph (∀ i : Fin n, V i) D_tot),
      G_tot.IsRegularOfDegree d ∧
      (∃ M_tot : Set D_tot, G_tot.IsOneFactor M_tot ∧
        ∀ e : D_tot, G_tot.IsSemiEdge e → e ∈ M_tot) ∧
      G_tot.HasABFactorization 1 ((d - 1) / 2) ∧
      (∃ π : ∀ i : Fin n, CoveringMap G_tot (G i), ∀ i x, (π i).vertMap x = x i) ∧
      (∀ i₀ : Fin n, (G i₀).NoSemiEdges → G_tot.NoSemiEdges) ∧
      (∀ i₀ : Fin n, (G i₀).IsSimple → G_tot.IsSimple) := by
  have hAB : ∀ i : Fin n, (G i).HasABFactorization 1 ((d - 1) / 2) := fun i ↦ by
    obtain ⟨M, hM, hsemi⟩ := hfac i
    exact exists_hasABFactorization_of_odd hd (hreg i) hM hsemi
  obtain ⟨D_tot, hFin, G_tot, hG_ab, hG_reg, hcov, _, hG_one, hG_simp⟩ :=
    exists_commonCovering_family_of_hasABFactorization hAB
  have hd_eq : 1 + 2 * ((d - 1) / 2) = d := by obtain ⟨b, rfl⟩ := hd; omega
  rw [hd_eq] at hG_reg
  let π : ∀ i : Fin n, CoveringMap G_tot (G i) := fun i ↦ (hcov i).choose
  refine ⟨D_tot, hFin, G_tot, hG_reg, hG_one rfl, hG_ab,
    ⟨π, fun i x ↦ congrFun (hcov i).choose_spec x⟩,
    fun i₀ hns ↦ (π i₀).noSemiEdges_of_coveringMap hns, hG_simp⟩

/-- When at least one graph in a finite odd-degree family with semi-edge-absorbing `1`-factors is
simple, the family admits a `d`-regular `SimpleGraph (∀ i : Fin n, V i)` common covering with
coordinate projections. -/
theorem exists_toSimpleGraph_commonCovering_family_of_odd
    {n d : ℕ} (hd : Odd d) {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree d)
    (hfac : ∀ i : Fin n, ∃ M : Set (D i), (G i).IsOneFactor M ∧
      ∀ e : D i, (G i).IsSemiEdge e → e ∈ M)
    {i₀ : Fin n} (hS₀ : (G i₀).IsSimple) :
    ∃ (H : SimpleGraph (∀ i : Fin n, V i)) (_ : H.LocallyFinite),
      H.IsRegularOfDegree d ∧
      ∃ π : ∀ i : Fin n, CoveringMap (ofSimpleGraph H) (G i), ∀ i x, (π i).vertMap x = x i := by
  classical
  have : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  obtain ⟨_, _, G_tot, hG_reg, _, _, ⟨π, hπ⟩, _, hG_simp⟩ :=
    exists_commonCovering_family_of_odd hd hreg hfac
  have hS : G_tot.IsSimple := hG_simp i₀ hS₀
  let H : SimpleGraph (∀ i : Fin n, V i) := G_tot.toSimpleGraph
  have hLF : H.LocallyFinite := inferInstance
  have hH_reg : H.IsRegularOfDegree d :=
    (hS.isRegularOfDegree_toSimpleGraph_iff (d := d)).mpr hG_reg
  refine ⟨H, hLF, hH_reg, fun i ↦ (π i).comp hS.coveringMapOfSimpleGraphToSimpleGraph, ?_⟩
  intro i x
  simp only [CoveringMap.comp_vertMap, Function.comp_apply,
    hS.coveringMapOfSimpleGraphToSimpleGraph_vertMap, id_eq, hπ]

/-- Product-order `SimpleGraph` corollary for odd-degree families possessing semi-edge-absorbing
`1`-factors and at least one simple member: produces a finite `d`-regular simple graph of order
`∏ i, Fintype.card (V i)`. -/
theorem exists_simpleGraph_card_commonCovering_family_of_odd
    {n d : ℕ} (hd : Odd d) {V : Fin n → Type u} {D : Fin n → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, Finite (D i)]
    {G : ∀ i : Fin n, SemiEdgeGraph (V i) (D i)}
    (hreg : ∀ i : Fin n, (G i).IsRegularOfDegree d)
    (hfac : ∀ i : Fin n, ∃ M : Set (D i), (G i).IsOneFactor M ∧
      ∀ e : D i, (G i).IsSemiEdge e → e ∈ M)
    {i₀ : Fin n} (hS₀ : (G i₀).IsSimple) :
    ∃ (W : Type u) (_ : Fintype W) (_ : Nonempty W) (H : SimpleGraph W) (_ : H.LocallyFinite),
      Fintype.card W = (∏ i : Fin n, Fintype.card (V i)) ∧
      H.IsRegularOfDegree d ∧
      ∀ i : Fin n, Nonempty (CoveringMap (ofSimpleGraph H) (G i)) := by
  classical
  obtain ⟨H, hLF, hH_reg, π, _⟩ :=
    exists_toSimpleGraph_commonCovering_family_of_odd hd hreg hfac hS₀
  exact ⟨∀ i : Fin n, V i, inferInstance, inferInstance, H, hLF, Fintype.card_pi, hH_reg,
    fun i ↦ ⟨π i⟩⟩

/-- Binary odd-degree common covering on `V₁ × V₂` for two nonempty finite `d`-regular generalized
graphs each possessing a `1`-factor containing every semi-edge. -/
theorem exists_commonCovering_of_odd
    {V₁ : Type u₁} {D₁ : Type v₁} {V₂ : Type u₂} {D₂ : Type v₂} {d : ℕ} (hd : Odd d)
    [Finite V₁] [Nonempty V₁] [Finite D₁] [Finite V₂] [Nonempty V₂] [Finite D₂]
    {G₁ : SemiEdgeGraph V₁ D₁} {G₂ : SemiEdgeGraph V₂ D₂}
    (hreg₁ : G₁.IsRegularOfDegree d) (hreg₂ : G₂.IsRegularOfDegree d)
    {M₁ : Set D₁} (hM₁ : G₁.IsOneFactor M₁) (hsemi₁ : ∀ e : D₁, G₁.IsSemiEdge e → e ∈ M₁)
    {M₂ : Set D₂} (hM₂ : G₂.IsOneFactor M₂) (hsemi₂ : ∀ e : D₂, G₂.IsSemiEdge e → e ∈ M₂) :
    ∃ (D : Type (max u₁ u₂)) (_ : Fintype D) (G : SemiEdgeGraph (V₁ × V₂) D)
      (π₁ : CoveringMap G G₁) (π₂ : CoveringMap G G₂),
      π₁.vertMap = Prod.fst ∧ π₂.vertMap = Prod.snd ∧
      G.IsRegularOfDegree d ∧
      (∃ M : Set D, G.IsOneFactor M ∧ ∀ e : D, G.IsSemiEdge e → e ∈ M) ∧
      G.HasABFactorization 1 ((d - 1) / 2) ∧
      (G₁.NoSemiEdges ∨ G₂.NoSemiEdges → G.NoSemiEdges) ∧
      (G₁.IsSimple ∨ G₂.IsSimple → G.IsSimple) := by
  have h₁ := exists_hasABFactorization_of_odd hd hreg₁ hM₁ hsemi₁
  have h₂ := exists_hasABFactorization_of_odd hd hreg₂ hM₂ hsemi₂
  obtain ⟨D, hFin, G, π₁, π₂, hp₁, hp₂, hAB, hreg, _, hone, hsimp⟩ :=
    exists_commonCovering_of_hasABFactorization h₁ h₂
  have hd_eq : 1 + 2 * ((d - 1) / 2) = d := by obtain ⟨b, rfl⟩ := hd; omega
  rw [hd_eq] at hreg
  refine ⟨D, hFin, G, π₁, π₂, hp₁, hp₂, hreg, hone rfl, hAB, ?_, hsimp⟩
  rintro (hns₁ | hns₂) <;>
    [exact π₁.noSemiEdges_of_coveringMap hns₁; exact π₂.noSemiEdges_of_coveringMap hns₂]

end OddCommonCovering

/-! ### 3. Concrete intended-domain benchmarks -/

section Benchmarks

/-- Concrete even-degree benchmark (`d = 4`): the `4`-regular parallel-edge dipole `dipole 4`
(2 vertices, non-simple) and the complete simple graph `K₅` (5 vertices) share a `4`-regular
**simple** common covering on `Fin 2 × Fin 5` (10 vertices). -/
theorem exists_simple_commonCovering_dipole_four_complete_five :
    ∃ (D : Type) (_ : Fintype D) (G : SemiEdgeGraph (Fin 2 × Fin 5) D),
      G.IsSimple ∧ G.IsRegularOfDegree 4 ∧
      Nonempty (CoveringMap G (dipole 4)) ∧
      Nonempty (CoveringMap G (ofSimpleGraph (⊤ : SimpleGraph (Fin 5)))) := by
  have hK₅_reg : (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).IsRegularOfDegree 4 :=
    (isRegularOfDegree_ofSimpleGraph_iff (⊤ : SimpleGraph (Fin 5)) 4).mpr
      SimpleGraph.IsRegularOfDegree.top
  have hK₅_simp : (ofSimpleGraph (⊤ : SimpleGraph (Fin 5))).IsSimple :=
    isSimple_ofSimpleGraph (⊤ : SimpleGraph (Fin 5))
  obtain ⟨D, hFin, G, π₁, π₂, _, _, hreg, _, _, hsimp⟩ :=
    exists_commonCovering_of_even (⟨2, rfl⟩ : Even 4)
      (noSemiEdges_dipole 4) hK₅_simp.noSemiEdges (isRegularOfDegree_dipole 4) hK₅_reg
  exact ⟨D, hFin, G, hsimp (Or.inr hK₅_simp), hreg, ⟨π₁⟩, ⟨π₂⟩⟩

/-- Concrete odd-degree benchmark (`d = 3`): the single-vertex loop-and-semi-edge bouquet
`bouquet 1 1` (1 loop + 1 semi-edge) and the complete simple graph `K₄` (4 vertices) share a
`3`-regular **simple** common covering on `Unit × Fin 4` (4 vertices). -/
theorem exists_simple_commonCovering_bouquet_complete_four :
    ∃ (D : Type) (_ : Fintype D) (G : SemiEdgeGraph (Unit × Fin 4) D),
      G.IsSimple ∧ G.IsRegularOfDegree 3 ∧
      Nonempty (CoveringMap G (bouquet 1 1)) ∧
      Nonempty (CoveringMap G (ofSimpleGraph (⊤ : SimpleGraph (Fin 4)))) := by
  obtain ⟨M₁, hM₁, hsemi₁⟩ :=
    (hasABFactorization_bouquet 1 1).exists_isOneFactor_semiEdge_subset
  let K₄ := ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  have hK₄_reg : K₄.IsRegularOfDegree 3 :=
    (isRegularOfDegree_ofSimpleGraph_iff (⊤ : SimpleGraph (Fin 4)) 3).mpr
      SimpleGraph.IsRegularOfDegree.top
  have hK₄_simp : K₄.IsSimple := isSimple_ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  let swap4 : Fin 4 → Fin 4 :=
    fun v ↦ ⟨if v.val < 2 then 1 - v.val else 5 - v.val, by split_ifs <;> omega⟩
  have hswap_inv : ∀ v : Fin 4, swap4 (swap4 v) = v := fun ⟨x, hx⟩ ↦ by
    ext; dsimp only [swap4]; split_ifs <;> omega
  have hswap_ne : ∀ v : Fin 4, v ≠ swap4 v := fun ⟨x, hx⟩ h ↦ by
    have hval := congrArg Fin.val h
    dsimp only [swap4] at hval; split_ifs at hval <;> omega
  let M₂ : Set (⊤ : SimpleGraph (Fin 4)).Dart := {d | d.snd = swap4 d.fst}
  have hM₂ : K₄.IsOneFactor M₂ := by
    rw [isOneFactor_iff]
    refine ⟨?_, fun v ↦ ⟨⟨(v, swap4 v), hswap_ne v⟩, ⟨rfl, rfl⟩, ?_⟩⟩
    · rw [isMateClosed_def]
      intro d hd
      change d.fst = swap4 d.snd
      rw [show d.snd = swap4 d.fst from hd, hswap_inv]
    · rintro ⟨⟨u, w⟩, _⟩ ⟨hm, rfl⟩
      exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl hm)
  obtain ⟨D, hFin, G, π₁, π₂, _, _, hreg, _, _, _, hsimp⟩ :=
    exists_commonCovering_of_odd (⟨1, rfl⟩ : Odd 3)
      (isRegularOfDegree_bouquet 1 1) hK₄_reg hM₁ hsemi₁ hM₂
      (fun e he ↦ False.elim (noSemiEdges_iff.mp hK₄_simp.noSemiEdges e he))
  exact ⟨D, hFin, G, hsimp (Or.inr hK₄_simp), hreg, ⟨π₁⟩, ⟨π₂⟩⟩

end Benchmarks

end SemiEdgeGraph

end PaperLib
