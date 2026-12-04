module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Incidence
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline

/-!
# Melchior's Inequality, Levi's Triangle Theorem, and the Roberts–Zaslavsky Formula

This module establishes the cellular and arrangement-level Euler–Cauchy extremal theorems for
projective arrangement cellulations and topological line arrangements, culminating in Melchior's
inequality, Levi's triangle theorem, the topological Sylvester–Gallai theorem, the
Roberts–Zaslavsky region count formula, and simultaneous sharpness on the coordinate-line triangle
arrangement cellulated by the hemi-octahedron.

## Main declarations

- `TauCeti.SurfaceModel.melchior_eq`,
  `TauCeti.SurfaceModel.three_add_sum_le_vertexCountOfMultiplicity_two`,
  `TauCeti.SurfaceModel.vertexCountOfMultiplicity_two_eq_three_iff`,
  `TauCeti.SurfaceModel.levi_triangle_eq`,
  `TauCeti.SurfaceModel.four_add_two_mul_sum_le_faceCountOfSides_three`,
  `TauCeti.SurfaceModel.faceCountOfSides_three_eq_four_iff`: cellular Melchior and Levi identities,
  inequalities, and sharpness characterizations.
- `TopologicalSpace.IsTopologicalLineArrangement.isLineArrangement`,
  `LineArrangement.HasProjectiveCellulation`, `LineArrangement.melchior_inequality`,
  `LineArrangement.ordinaryVertices_nonempty_of_hasProjectiveCellulation`,
  `LineArrangement.card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation`,
  `LineArrangement.card_face_eq_one_add_sum_pointCountOfMultiplicity`,
  `LineArrangement.card_face_eq_one_add_choose_two_of_isSimple`: topological-to-incidence bridge,
  arrangement Melchior inequality, Sylvester–Gallai theorem, and Roberts–Zaslavsky formulas.
- `LineArrangement.coordinatePoint`, `LineArrangement.coordinateTriangleArrangement`,
  `LineArrangement.hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron`,
  `LineArrangement.not_hasProjectiveCellulation_empty_hemiOctahedron`: coordinate-line triangle
  arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, simultaneous sharpness witness, and
  negative separation witness.
-/

public section

open scoped LinearAlgebra.Projectivization

universe u v w

private lemma sum_range_ite_ge (a B : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Finset.range (B + 1), if a ≤ k then f k else 0) = ∑ k ∈ Finset.Icc a B, f k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma sum_Icc_sub_mul_ncard_eq_zero_iff {α : Type*} [Finite α] (g : α → ℕ) {B : ℕ}
    (hg : ∀ x : α, g x ≤ B) (c : ℕ) :
    (∑ k ∈ Finset.Icc (c + 1) B, (k - c) * {x : α | g x = k}.ncard) = 0 ↔
      ∀ x : α, g x ≤ c := by
  rw [Finset.sum_eq_zero_iff]
  refine ⟨fun h x ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra! hgt
    have hmem : g x ∈ Finset.Icc (c + 1) B := Finset.mem_Icc.mpr ⟨by omega, hg x⟩
    have hzero := h (g x) hmem
    have hncard : {y : α | g y = g x}.ncard ≠ 0 :=
      Set.ncard_ne_zero_of_mem (Set.mem_ofPred.mpr rfl) (Set.toFinite _)
    rcases mul_eq_zero.mp hzero with hsub | hcard
    · omega
    · exact hncard hcard
  · have hk_ge : c + 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hempty : {x : α | g x = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have hxle := h x
        rw [Set.mem_ofPred_eq] at hx
        omega
    rw [hempty, Set.ncard_empty, mul_zero]

namespace TauCeti.SurfaceModel

section CellularMelchiorAndLevi

private lemma card_vertex_add_card_face_eq {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nat.card S.graph.V + Nat.card S.Face = 1 + Nat.card S.graph.GeomEdge := by
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  omega

private lemma nonempty_vertex_of_cellulation {S : SurfaceModel.{u, v, w}} :
    Nonempty S.graph.V :=
  (S.graph.connected_iff.mp S.connected).1

private lemma nonempty_face_of_cellulation {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    Nonempty S.Face := by
  classical
  cases nonempty_fintype S.graph.V
  obtain ⟨v₀⟩ := nonempty_vertex_of_cellulation (S := S)
  by_contra hF
  rw [not_nonempty_iff] at hF
  have hsides : (∑ᶠ f : S.Face, S.sides f) = 0 := finsum_of_isEmpty S.sides
  have hedge0 : Nat.card S.graph.GeomEdge = 0 := by
    have h2 := S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty
    omega
  have hsum0 : ∑ v : S.graph.V, S.lineMultiplicity v = 0 := by
    rw [← finsum_eq_sum_of_fintype, ← card_geomEdge_eq_finsum_lineMultiplicity hS, hedge0]
  have hv₀_le : S.lineMultiplicity v₀ ≤ ∑ v : S.graph.V, S.lineMultiplicity v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
  have hv₀_ge := two_le_lineMultiplicity hS v₀
  omega

/-- Melchior's exact cellular identity: on a projective arrangement cellulation `S` with vertex
line multiplicities bounded by `M` and face side counts bounded by `N`,
$t_2(S) = 3 + \sum_{k=4}^M (k - 3) t_k(S) + \sum_{m=4}^N (m - 3) p_m(S)$. -/
theorem melchior_eq {S : SurfaceModel.{u, v, w}} (hS : S.IsProjectiveArrangementCellulation)
    {M N : ℕ} (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M)
    (hN : ∀ f : S.Face, S.sides f ≤ N) :
    S.vertexCountOfMultiplicity 2 =
      3 + (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) +
        ∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m := by
  obtain ⟨v₀⟩ := nonempty_vertex_of_cellulation (S := S)
  have h2M : 2 ≤ M := (two_le_lineMultiplicity hS v₀).trans (hM v₀)
  have h2sum : S.vertexCountOfMultiplicity 2 =
      ∑ k ∈ Finset.range (M + 1), if k = 2 then S.vertexCountOfMultiplicity k else 0 := by
    have h2mem : 2 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq']
    split_ifs
    rfl
  have hV_split :
      3 * (∑ k ∈ Finset.range (M + 1), S.vertexCountOfMultiplicity k) +
        (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) =
      S.vertexCountOfMultiplicity 2 +
        ∑ k ∈ Finset.range (M + 1), k * S.vertexCountOfMultiplicity k := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 4 M, ← Finset.sum_add_distrib, h2sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | _ | _ | k
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 0 < 2)]
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 1 < 2)]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs
      · omega
      · rw [zero_add, ← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
      · omega
  have hF_split :
      3 * (∑ m ∈ Finset.range (N + 1), S.faceCountOfSides m) +
        (∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m) =
      ∑ m ∈ Finset.range (N + 1), m * S.faceCountOfSides m := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 4 N, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | _ | _ | _ | m
    · simp
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 1 < 3)]
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 2 < 3)]
    · split_ifs <;> omega
    · split_ifs
      · rw [← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
  rw [← S.card_vertex_eq_sum_vertexCountOfMultiplicity hM,
    ← S.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM,
    ← card_geomEdge_eq_finsum_lineMultiplicity hS] at hV_split
  rw [← S.card_face_eq_sum_faceCountOfSides hN,
    ← S.finsum_sides_eq_sum_mul_faceCountOfSides hN,
    S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty] at hF_split
  have heuler := card_vertex_add_card_face_eq hS
  omega

/-- Melchior's cellular inequality: on a projective arrangement cellulation `S` with vertex line
multiplicities bounded by `M`,
$3 + \sum_{k=4}^M (k - 3) t_k(S) \le t_2(S)$. -/
theorem three_add_sum_le_vertexCountOfMultiplicity_two {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) {M : ℕ}
    (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M) :
    3 + ∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k ≤
      S.vertexCountOfMultiplicity 2 := by
  classical
  cases nonempty_fintype S.Face
  let N : ℕ := Finset.univ.sup S.sides
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  have heq := melchior_eq hS hM hN
  omega

/-- Every projective arrangement cellulation has at least `3` ordinary (multiplicity-`2`)
vertices. -/
theorem three_le_vertexCountOfMultiplicity_two {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    3 ≤ S.vertexCountOfMultiplicity 2 := by
  classical
  cases nonempty_fintype S.graph.V
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hle := three_add_sum_le_vertexCountOfMultiplicity_two hS hM
  omega

/-- Every projective arrangement cellulation has at least `3` vertices. -/
theorem three_le_card_vertex {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    3 ≤ Nat.card S.graph.V := by
  have h3 := three_le_vertexCountOfMultiplicity_two hS
  rw [vertexCountOfMultiplicity_def] at h3
  have hle : {v : S.graph.V | S.lineMultiplicity v = 2}.ncard ≤ Nat.card S.graph.V := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- Sharpness rigidity for Melchior's cellular inequality: on a projective arrangement cellulation
`S`, $t_2(S) = 3$ holds if and only if every vertex has line multiplicity at most `3` and every
face is a triangle (`S.sides f = 3`). -/
theorem vertexCountOfMultiplicity_two_eq_three_iff {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    S.vertexCountOfMultiplicity 2 = 3 ↔
      (∀ v : S.graph.V, S.lineMultiplicity v ≤ 3) ∧ ∀ f : S.Face, S.sides f = 3 := by
  classical
  cases nonempty_fintype S.graph.V
  cases nonempty_fintype S.Face
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  let N : ℕ := Finset.univ.sup S.sides
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  rw [melchior_eq hS hM hN]
  have hzero_iff :
      3 + (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) +
          (∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m) = 3 ↔
        (∑ k ∈ Finset.Icc 4 M, (k - 3) * S.vertexCountOfMultiplicity k) = 0 ∧
          (∑ m ∈ Finset.Icc 4 N, (m - 3) * S.faceCountOfSides m) = 0 := by
    omega
  rw [hzero_iff]
  simp_rw [vertexCountOfMultiplicity_def, PolygonalComplex.faceCountOfSides_def]
  rw [sum_Icc_sub_mul_ncard_eq_zero_iff S.lineMultiplicity hM 3,
    sum_Icc_sub_mul_ncard_eq_zero_iff S.sides hN 3]
  refine and_congr_right' (forall_congr' fun f ↦ ?_)
  have h3 := hS.three_le_sides f
  omega

/-- Levi's exact cellular triangle identity: on a projective arrangement cellulation `S` with
vertex line multiplicities bounded by `M` and face side counts bounded by `N`,
$p_3(S) = 4 + 2 \sum_{k=3}^M (k - 2) t_k(S) + \sum_{m=5}^N (m - 4) p_m(S)$. -/
theorem levi_triangle_eq {S : SurfaceModel.{u, v, w}} (hS : S.IsProjectiveArrangementCellulation)
    {M N : ℕ} (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M)
    (hN : ∀ f : S.Face, S.sides f ≤ N) :
    S.faceCountOfSides 3 =
      4 + 2 * (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) +
        ∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m := by
  obtain ⟨f₀⟩ := nonempty_face_of_cellulation hS
  have h3N : 3 ≤ N := (hS.three_le_sides f₀).trans (hN f₀)
  have h3sum : S.faceCountOfSides 3 =
      ∑ m ∈ Finset.range (N + 1), if m = 3 then S.faceCountOfSides m else 0 := by
    have h3mem : 3 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_ite_eq']
    split_ifs
    rfl
  have hV_split :
      4 * (∑ k ∈ Finset.range (M + 1), S.vertexCountOfMultiplicity k) +
        2 * (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) =
      2 * ∑ k ∈ Finset.range (M + 1), k * S.vertexCountOfMultiplicity k := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 3 M, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | _ | k
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 0 < 2)]
    · simp [vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 1 < 2)]
    · split_ifs <;> omega
    · split_ifs
      · rw [← mul_assoc, ← Nat.add_mul, ← mul_assoc]
        exact congrArg (· * _) (by omega)
      · omega
  have hF_split :
      4 * (∑ m ∈ Finset.range (N + 1), S.faceCountOfSides m) +
        (∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m) =
      S.faceCountOfSides 3 + ∑ m ∈ Finset.range (N + 1), m * S.faceCountOfSides m := by
    rw [Finset.mul_sum, ← sum_range_ite_ge 5 N, ← Finset.sum_add_distrib, h3sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases m with _ | _ | _ | _ | _ | m
    · simp
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 1 < 3)]
    · simp [faceCountOfSides_eq_zero_of_lt_three hS (by omega : 2 < 3)]
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs
      · omega
      · rw [zero_add, ← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
      · omega
  rw [← S.card_vertex_eq_sum_vertexCountOfMultiplicity hM,
    ← S.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM,
    ← card_geomEdge_eq_finsum_lineMultiplicity hS] at hV_split
  rw [← S.card_face_eq_sum_faceCountOfSides hN,
    ← S.finsum_sides_eq_sum_mul_faceCountOfSides hN,
    S.finsum_sides_eq_two_mul_card_geomEdge hS.boundaryDarts_eq_empty] at hF_split
  have heuler := card_vertex_add_card_face_eq hS
  omega

/-- Levi's cellular triangle inequality: on a projective arrangement cellulation `S` with vertex
line multiplicities bounded by `M`,
$4 + 2 \sum_{k=3}^M (k - 2) t_k(S) \le p_3(S)$. -/
theorem four_add_two_mul_sum_le_faceCountOfSides_three {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) {M : ℕ}
    (hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M) :
    4 + 2 * ∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k ≤
      S.faceCountOfSides 3 := by
  classical
  cases nonempty_fintype S.Face
  let N : ℕ := Finset.univ.sup S.sides
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  have heq := levi_triangle_eq hS hM hN
  omega

/-- Every projective arrangement cellulation has at least `4` triangular (`3`-gonal) faces. -/
theorem four_le_faceCountOfSides_three {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    4 ≤ S.faceCountOfSides 3 := by
  classical
  cases nonempty_fintype S.graph.V
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hle := four_add_two_mul_sum_le_faceCountOfSides_three hS hM
  omega

/-- Every projective arrangement cellulation has at least `4` faces. -/
theorem four_le_card_face {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    4 ≤ Nat.card S.Face := by
  have h4 := four_le_faceCountOfSides_three hS
  rw [PolygonalComplex.faceCountOfSides_def] at h4
  have hle : {f : S.Face | S.sides f = 3}.ncard ≤ Nat.card S.Face := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- Sharpness rigidity for Levi's triangle inequality: on a projective arrangement cellulation `S`,
$p_3(S) = 4$ holds if and only if every vertex has line multiplicity `2` and every face has at most
`4` sides. -/
theorem faceCountOfSides_three_eq_four_iff {S : SurfaceModel.{u, v, w}}
    (hS : S.IsProjectiveArrangementCellulation) :
    S.faceCountOfSides 3 = 4 ↔
      (∀ v : S.graph.V, S.lineMultiplicity v = 2) ∧ ∀ f : S.Face, S.sides f ≤ 4 := by
  classical
  cases nonempty_fintype S.graph.V
  cases nonempty_fintype S.Face
  let M : ℕ := Finset.univ.sup S.lineMultiplicity
  let N : ℕ := Finset.univ.sup S.sides
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ M :=
    fun v ↦ Finset.le_sup (Finset.mem_univ v)
  have hN : ∀ f : S.Face, S.sides f ≤ N := fun f ↦ Finset.le_sup (Finset.mem_univ f)
  rw [levi_triangle_eq hS hM hN]
  have hzero_iff :
      4 + 2 * (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) +
          (∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m) = 4 ↔
        (∑ k ∈ Finset.Icc 3 M, (k - 2) * S.vertexCountOfMultiplicity k) = 0 ∧
          (∑ m ∈ Finset.Icc 5 N, (m - 4) * S.faceCountOfSides m) = 0 := by
    omega
  rw [hzero_iff]
  simp_rw [vertexCountOfMultiplicity_def, PolygonalComplex.faceCountOfSides_def]
  rw [sum_Icc_sub_mul_ncard_eq_zero_iff S.lineMultiplicity hM 2,
    sum_Icc_sub_mul_ncard_eq_zero_iff S.sides hN 4]
  refine and_congr_left' (forall_congr' fun v ↦ ?_)
  have h2 := two_le_lineMultiplicity hS v
  omega

end CellularMelchiorAndLevi

end TauCeti.SurfaceModel

namespace LineArrangement

section TopologicalBridgeAndCellulation

variable {X : Type*} [TopologicalSpace X]

/-- Every topological line arrangement in a topological space `X` is an incidence line arrangement
in `X`. -/
theorem _root_.TopologicalSpace.IsTopologicalLineArrangement.isLineArrangement
    {𝒜 : Set (Set X)} (h : TopologicalSpace.IsTopologicalLineArrangement 𝒜) :
    IsLineArrangement 𝒜 := by
  rw [isLineArrangement_iff]
  exact fun _ hL₁ _ hL₂ hne ↦ h.existsUnique_inter hL₁ hL₂ hne

/-- A surface model `S` is a *projective cellulation* of a subset family `𝒜 : Set (Set X)` if `𝒜`
is a topological line arrangement in `X`, `S` is a projective arrangement cellulation, and there
exists a bijection between `vertices 𝒜` and `S.graph.V` preserving point/vertex line
multiplicities. -/
def HasProjectiveCellulation (𝒜 : Set (Set X)) (S : TauCeti.SurfaceModel.{u, v, w}) : Prop :=
  TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
    S.IsProjectiveArrangementCellulation ∧
    ∃ φ : ↥(vertices 𝒜) ≃ S.graph.V,
      ∀ p : ↥(vertices 𝒜), S.lineMultiplicity (φ p) = multiplicity 𝒜 p.1

/-- Definitional equality for `LineArrangement.HasProjectiveCellulation`. -/
lemma hasProjectiveCellulation_def (𝒜 : Set (Set X)) (S : TauCeti.SurfaceModel.{u, v, w}) :
    HasProjectiveCellulation 𝒜 S =
      (TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
        S.IsProjectiveArrangementCellulation ∧
        ∃ φ : ↥(vertices 𝒜) ≃ S.graph.V,
          ∀ p : ↥(vertices 𝒜), S.lineMultiplicity (φ p) = multiplicity 𝒜 p.1) := (rfl)

/-- Logical characterization of `LineArrangement.HasProjectiveCellulation`. -/
@[grind =]
lemma hasProjectiveCellulation_iff {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} :
    HasProjectiveCellulation 𝒜 S ↔
      TopologicalSpace.IsTopologicalLineArrangement 𝒜 ∧
        S.IsProjectiveArrangementCellulation ∧
        ∃ φ : ↥(vertices 𝒜) ≃ S.graph.V,
          ∀ p : ↥(vertices 𝒜), S.lineMultiplicity (φ p) = multiplicity 𝒜 p.1 :=
  Iff.rfl

/-- Every family admitting a projective cellulation is a topological line arrangement. -/
lemma HasProjectiveCellulation.isTopologicalLineArrangement {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    TopologicalSpace.IsTopologicalLineArrangement 𝒜 :=
  hcell.1

/-- Every family admitting a projective cellulation is an incidence line arrangement. -/
lemma HasProjectiveCellulation.isLineArrangement {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    IsLineArrangement 𝒜 :=
  hcell.isTopologicalLineArrangement.isLineArrangement

/-- The surface model of a projective cellulation is a projective arrangement cellulation. -/
lemma HasProjectiveCellulation.isProjectiveArrangementCellulation {𝒜 : Set (Set X)}
    {S : TauCeti.SurfaceModel.{u, v, w}} (hcell : HasProjectiveCellulation 𝒜 S) :
    S.IsProjectiveArrangementCellulation :=
  hcell.2.1

end TopologicalBridgeAndCellulation

section CellulationTransfer

variable {X : Type*} [TopologicalSpace X]
  {𝒜 : Set (Set X)} {S : TauCeti.SurfaceModel.{u, v, w}}

private lemma finsum_mem_vertices_eq_finsum_vertex (hcell : HasProjectiveCellulation 𝒜 S)
    (F : ℕ → ℕ) :
    (∑ᶠ p ∈ vertices 𝒜, F (multiplicity 𝒜 p)) = ∑ᶠ v : S.graph.V, F (S.lineMultiplicity v) := by
  obtain ⟨φ, hφ⟩ := hcell.2.2
  let g : S.graph.V → X := fun v ↦ (φ.symm v).1
  have hg_inj : Function.Injective g := Subtype.val_injective.comp φ.symm.injective
  have hrange : Set.range g = vertices 𝒜 := by
    ext p
    simp only [g, Set.mem_range]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (φ.symm v).2, fun hp ↦ ⟨φ ⟨p, hp⟩, by simp⟩⟩
  rw [← hrange, finsum_mem_range hg_inj]
  refine finsum_congr fun v ↦ ?_
  have hv := hφ (φ.symm v)
  rw [φ.apply_symm_apply] at hv
  rw [← hv]

/-- If `S` is a projective cellulation of `𝒜`, then `(vertices 𝒜).ncard = Nat.card S.graph.V`. -/
theorem ncard_vertices_eq_card_vertex (hcell : HasProjectiveCellulation 𝒜 S) :
    (vertices 𝒜).ncard = Nat.card S.graph.V := by
  obtain ⟨φ, -⟩ := hcell.2.2
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ]

/-- Every topological line arrangement admitting a projective cellulation has at least `3`
vertices. -/
theorem three_le_ncard_vertices_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ (vertices 𝒜).ncard := by
  rw [ncard_vertices_eq_card_vertex hcell]
  exact TauCeti.SurfaceModel.three_le_card_vertex hcell.isProjectiveArrangementCellulation

/-- A projective cellulation `S` of `𝒜` identifies the combinatorial multiplicity counts
`pointCountOfMultiplicity 𝒜 k` with the cellular vertex multiplicity counts
`S.vertexCountOfMultiplicity k` for every `k : ℕ`. -/
theorem pointCountOfMultiplicity_eq_vertexCountOfMultiplicity
    (hcell : HasProjectiveCellulation 𝒜 S) (k : ℕ) :
    pointCountOfMultiplicity 𝒜 k = S.vertexCountOfMultiplicity k := by
  obtain ⟨φ, hφ⟩ := hcell.2.2
  rw [pointCountOfMultiplicity_def, S.vertexCountOfMultiplicity_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  let eqv : ↥(verticesOfMultiplicity 𝒜 k) ≃ ↥{v : S.graph.V | S.lineMultiplicity v = k} :=
    { toFun := fun p ↦
        ⟨φ ⟨p.1, (mem_verticesOfMultiplicity_iff.mp p.2).1⟩, by
          rw [Set.mem_ofPred_eq, hφ ⟨p.1, (mem_verticesOfMultiplicity_iff.mp p.2).1⟩,
            (mem_verticesOfMultiplicity_iff.mp p.2).2]⟩
      invFun := fun v ↦
        ⟨(φ.symm v.1).1, mem_verticesOfMultiplicity_iff.mpr
          ⟨(φ.symm v.1).2, by
            have hv := hφ (φ.symm v.1)
            rw [φ.apply_symm_apply] at hv
            exact hv.symm.trans v.2⟩⟩
      left_inv := fun p ↦ by simp
      right_inv := fun v ↦ by simp }
  exact Nat.card_congr eqv

/-- Every finite topological line arrangement admitting a projective cellulation contains at least
`3` pseudolines. -/
theorem three_le_ncard_of_hasProjectiveCellulation (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ 𝒜.ncard := by
  have hV := three_le_ncard_vertices_of_hasProjectiveCellulation hcell
  have hch := ncard_vertices_le_choose_two hfin hcell.isLineArrangement
  by_contra! hlt
  have hle2 : 𝒜.ncard ≤ 2 := by omega
  have hch2 : 𝒜.ncard.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 hle2
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  omega

/-- No topological line arrangement admitting a projective cellulation is a pencil. -/
theorem not_isPencil_of_hasProjectiveCellulation (hcell : HasProjectiveCellulation 𝒜 S) :
    ¬ IsPencil 𝒜 := by
  intro hpencil
  rw [isPencil_iff] at hpencil
  obtain ⟨q, hq⟩ := hpencil
  have hsub : vertices 𝒜 ⊆ {q} := by
    intro p hp
    rw [mem_vertices_iff] at hp
    obtain ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ := hp
    obtain ⟨_, -, huniq⟩ := isLineArrangement_iff.mp hcell.isLineArrangement L₁ h₁ L₂ h₂ hne
    exact Set.mem_singleton_iff.mpr
      ((huniq p ⟨hp₁, hp₂⟩).trans (huniq q ⟨hq L₁ h₁, hq L₂ h₂⟩).symm)
  have hle : (vertices 𝒜).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton q)
  have h3 := three_le_ncard_vertices_of_hasProjectiveCellulation hcell
  omega

/-- Dual De Bruijn–Erdős bound for cellulated arrangements: for any finite topological line
arrangement `𝒜` admitting a projective cellulation `S`, `𝒜.ncard ≤ (vertices 𝒜).ncard`. -/
theorem ncard_le_ncard_vertices_of_hasProjectiveCellulation (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) :
    𝒜.ncard ≤ (vertices 𝒜).ncard := by
  have h3 := three_le_ncard_of_hasProjectiveCellulation hfin hcell
  exact ncard_le_ncard_vertices_of_not_isPencil hfin hcell.isLineArrangement (by omega)
    (not_isPencil_of_hasProjectiveCellulation hcell)

/-- Simplicial multiplicity-sum bound for a topological line arrangement `𝒜` admitting a projective
cellulation `S`:
$\sum_{p \in V(\mathcal{A})} r_{\mathcal{A}}(p) + 3 \le 3 |V(\mathcal{A})|$. -/
theorem finsum_multiplicity_add_three_le_three_mul_ncard_vertices
    (hcell : HasProjectiveCellulation 𝒜 S) :
    (∑ᶠ p ∈ vertices 𝒜, multiplicity 𝒜 p) + 3 ≤ 3 * (vertices 𝒜).ncard := by
  rw [finsum_mem_vertices_eq_finsum_vertex hcell fun k ↦ k, ncard_vertices_eq_card_vertex hcell]
  exact TauCeti.SurfaceModel.finsum_lineMultiplicity_add_three_le_three_mul_card_vertex
    hcell.isProjectiveArrangementCellulation

/-- Melchior's inequality for a finite topological line arrangement `𝒜` admitting a projective
cellulation `S`:
$3 + \sum_{k=4}^{|\mathcal{A}|} (k - 3) t_k(\mathcal{A}) \le t_2(\mathcal{A})$. -/
theorem melchior_inequality (hfin : 𝒜.Finite) (hcell : HasProjectiveCellulation 𝒜 S) :
    3 + ∑ k ∈ Finset.Icc 4 𝒜.ncard, (k - 3) * pointCountOfMultiplicity 𝒜 k ≤
      pointCountOfMultiplicity 𝒜 2 := by
  obtain ⟨φ, hφ⟩ := hcell.2.2
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ 𝒜.ncard := fun v ↦ by
    have hv := hφ (φ.symm v)
    rw [φ.apply_symm_apply] at hv
    rw [hv]
    exact multiplicity_le_ncard hfin _
  have hle := TauCeti.SurfaceModel.three_add_sum_le_vertexCountOfMultiplicity_two
    hcell.isProjectiveArrangementCellulation hM
  simp_rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell]
  exact hle

/-- Every topological line arrangement admitting a projective cellulation has at least `3` ordinary
intersection points (`3 ≤ pointCountOfMultiplicity 𝒜 2`). -/
theorem three_le_pointCountOfMultiplicity_two (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ pointCountOfMultiplicity 𝒜 2 := by
  rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell 2]
  exact TauCeti.SurfaceModel.three_le_vertexCountOfMultiplicity_two
    hcell.isProjectiveArrangementCellulation

/-- Quantitative Sylvester–Gallai bound for topological line arrangements admitting a projective
cellulation: `3 ≤ (ordinaryVertices 𝒜).ncard`. -/
theorem three_le_ncard_ordinaryVertices_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    3 ≤ (ordinaryVertices 𝒜).ncard := by
  rw [ncard_ordinaryVertices_eq]
  exact three_le_pointCountOfMultiplicity_two hcell

/-- Topological Sylvester–Gallai theorem: every topological line arrangement admitting a projective
cellulation possesses an ordinary (multiplicity-`2`) intersection vertex. -/
theorem ordinaryVertices_nonempty_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    (ordinaryVertices 𝒜).Nonempty := by
  have h3 := three_le_ncard_ordinaryVertices_of_hasProjectiveCellulation hcell
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- Roberts–Zaslavsky region count formula over vertices: for any topological line arrangement `𝒜`
admitting a projective cellulation `S`,
$|F(S)| = 1 + \sum_{p \in V(\mathcal{A})} (r_{\mathcal{A}}(p) - 1)$. -/
theorem card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation
    (hcell : HasProjectiveCellulation 𝒜 S) :
    Nat.card S.Face = 1 + ∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p - 1) := by
  rw [TauCeti.SurfaceModel.card_face_eq_one_add_finsum_lineMultiplicity_sub_one
      hcell.isProjectiveArrangementCellulation,
    finsum_mem_vertices_eq_finsum_vertex hcell (· - 1)]

/-- Stratified Roberts–Zaslavsky region count formula: for any finite topological line arrangement
`𝒜` admitting a projective cellulation `S`,
$|F(S)| = 1 + \sum_{k=2}^{|\mathcal{A}|} (k - 1) t_k(\mathcal{A})$. -/
theorem card_face_eq_one_add_sum_pointCountOfMultiplicity (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) :
    Nat.card S.Face =
      1 + ∑ k ∈ Finset.Icc 2 𝒜.ncard, (k - 1) * pointCountOfMultiplicity 𝒜 k := by
  have hS := hcell.isProjectiveArrangementCellulation
  obtain ⟨φ, hφ⟩ := hcell.2.2
  have hM : ∀ v : S.graph.V, S.lineMultiplicity v ≤ 𝒜.ncard := fun v ↦ by
    have hv := hφ (φ.symm v)
    rw [φ.apply_symm_apply] at hv
    rw [hv]
    exact multiplicity_le_ncard hfin _
  have hsplit :
      (∑ k ∈ Finset.range (𝒜.ncard + 1), S.vertexCountOfMultiplicity k) +
        (∑ k ∈ Finset.Icc 2 𝒜.ncard, (k - 1) * S.vertexCountOfMultiplicity k) =
      ∑ k ∈ Finset.range (𝒜.ncard + 1), k * S.vertexCountOfMultiplicity k := by
    rw [← sum_range_ite_ge 2 𝒜.ncard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | _ | k
    · simp [TauCeti.SurfaceModel.vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 0 < 2)]
    · simp [TauCeti.SurfaceModel.vertexCountOfMultiplicity_eq_zero_of_lt_two hS (by omega : 1 < 2)]
    · split_ifs
      · nth_rw 1 [← one_mul (S.vertexCountOfMultiplicity (k + 2))]
        rw [← Nat.add_mul]
        exact congrArg (· * _) (by omega)
      · omega
  rw [← S.card_vertex_eq_sum_vertexCountOfMultiplicity hM,
    ← S.finsum_lineMultiplicity_eq_sum_mul_vertexCountOfMultiplicity hM,
    ← TauCeti.SurfaceModel.card_geomEdge_eq_finsum_lineMultiplicity hS] at hsplit
  have heuler : (Nat.card S.graph.V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card S.Face = 1 :=
    S.eulerChar_def.symm.trans hS.eulerChar_eq_one
  simp_rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity hcell]
  omega

/-- Simple Roberts–Zaslavsky region count formula: if a finite simple topological line arrangement
`𝒜` admits a projective cellulation `S`, then $|F(S)| = 1 + \binom{|\mathcal{A}|}{2}$. -/
theorem card_face_eq_one_add_choose_two_of_isSimple (hfin : 𝒜.Finite)
    (hcell : HasProjectiveCellulation 𝒜 S) (hsimple : IsSimple 𝒜) :
    Nat.card S.Face = 1 + 𝒜.ncard.choose 2 := by
  have hV : (vertices 𝒜).Finite := finite_vertices hfin hcell.isLineArrangement
  rw [card_face_eq_one_add_finsum_multiplicity_sub_one_of_hasProjectiveCellulation hcell]
  have hcongr : (∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p - 1)) = ∑ᶠ _ ∈ vertices 𝒜, 1 :=
    finsum_mem_congr rfl fun p hp ↦ by rw [hsimple.multiplicity_eq_two hp]
  rw [hcongr, finsum_mem_eq_finite_toFinset_sum _ hV, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hV,
    (isSimple_iff_ncard_vertices_eq_choose_two hfin hcell.isLineArrangement).mp hsimple]

end CellulationTransfer

section CoordinateTriangleArrangement

/-- The `i`-th standard coordinate point `[e_i]` in the real projective plane
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ (`e_0 = [1:0:0]`, `e_1 = [0:1:0]`, `e_2 = [0:0:1]`). -/
noncomputable def coordinatePoint (i : Fin 3) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (Pi.single i 1) (by simp)

/-- Definitional equality for `LineArrangement.coordinatePoint`. -/
lemma coordinatePoint_def (i : Fin 3) :
    coordinatePoint i = Projectivization.mk ℝ (Pi.single i 1) (by simp) := (rfl)

/-- The coordinate-point map `i ↦ coordinatePoint i` on `Fin 3` is injective. -/
theorem coordinatePoint_injective : Function.Injective coordinatePoint :=
  Projectivization.mk_single_injective

/-- Two coordinate points in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ coincide if and only if their
indices in `Fin 3` coincide. -/
@[simp, grind =]
lemma coordinatePoint_eq_iff {i j : Fin 3} :
    coordinatePoint i = coordinatePoint j ↔ i = j :=
  coordinatePoint_injective.eq_iff

/-- Two standard coordinate points in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ are orthogonal if and
only if their indices in `Fin 3` are distinct. -/
@[simp, grind =]
lemma coordinatePoint_orthogonal_iff {i j : Fin 3} :
    (coordinatePoint i).orthogonal (coordinatePoint j) ↔ i ≠ j := by
  rw [coordinatePoint_def, coordinatePoint_def, Projectivization.orthogonal_mk, dotProduct,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- The coordinate point `coordinatePoint i` lies on the orthogonal projective line
`Projectivization.orthogonalLine (coordinatePoint j)` if and only if `i ≠ j`. -/
lemma coordinatePoint_mem_orthogonalLine_iff {i j : Fin 3} :
    coordinatePoint i ∈ Projectivization.orthogonalLine (coordinatePoint j) ↔ i ≠ j := by
  rw [Projectivization.mem_orthogonalLine_iff, coordinatePoint_orthogonal_iff]

/-- The coordinate-line triangle arrangement
$\mathcal{T}_{\mathbb{R}} = \{\ell(e_0), \ell(e_1), \ell(e_2)\}$ in
$\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
noncomputable def coordinateTriangleArrangement : Set (Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Projectivization.orthogonalLine '' Set.range coordinatePoint

/-- Definitional equality for `LineArrangement.coordinateTriangleArrangement`. -/
lemma coordinateTriangleArrangement_def :
    coordinateTriangleArrangement =
      Projectivization.orthogonalLine '' Set.range coordinatePoint := (rfl)

/-- Membership characterization for `LineArrangement.coordinateTriangleArrangement`. -/
@[grind =]
lemma mem_coordinateTriangleArrangement_iff {L : Set (ℙ ℝ (Fin 3 → ℝ))} :
    L ∈ coordinateTriangleArrangement ↔
      ∃ i : Fin 3, Projectivization.orthogonalLine (coordinatePoint i) = L := by
  rw [coordinateTriangleArrangement_def]
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]

/-- The coordinate-line triangle arrangement is finite. -/
theorem finite_coordinateTriangleArrangement : coordinateTriangleArrangement.Finite := by
  rw [coordinateTriangleArrangement_def]
  exact (Set.finite_range coordinatePoint).image Projectivization.orthogonalLine

/-- The coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a
topological line arrangement. -/
theorem isTopologicalLineArrangement_coordinateTriangleArrangement :
    TopologicalSpace.IsTopologicalLineArrangement coordinateTriangleArrangement := by
  rw [coordinateTriangleArrangement_def]
  exact Projectivization.isTopologicalLineArrangement_image_orthogonalLine
    (Set.range coordinatePoint)

/-- The coordinate-line triangle arrangement consists of `3` projective lines. -/
@[simp, grind =]
theorem ncard_coordinateTriangleArrangement : coordinateTriangleArrangement.ncard = 3 := by
  rw [coordinateTriangleArrangement_def,
    Set.ncard_image_of_injective _ Projectivization.orthogonalLine_injective,
    Set.ncard_range_of_injective coordinatePoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The vertex set of `LineArrangement.coordinateTriangleArrangement` is the three-point set
`Set.range coordinatePoint = {e_0, e_1, e_2}`. -/
theorem vertices_coordinateTriangleArrangement :
    vertices coordinateTriangleArrangement = Set.range coordinatePoint := by
  ext p
  rw [mem_vertices_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨L₁, hL₁, L₂, hL₂, hne, hp₁, hp₂⟩
    obtain ⟨j, rfl⟩ := mem_coordinateTriangleArrangement_iff.mp hL₁
    obtain ⟨k, rfl⟩ := mem_coordinateTriangleArrangement_iff.mp hL₂
    have hjk : j ≠ k := fun h ↦ hne (by rw [h])
    let i : Fin 3 := -(j + k)
    have hij : i ≠ j := by
      dsimp only [i]
      revert hjk
      fin_cases j <;> fin_cases k <;> decide
    have hik : i ≠ k := by
      dsimp only [i]
      revert hjk
      fin_cases j <;> fin_cases k <;> decide
    obtain ⟨_, -, huniq⟩ :=
      Projectivization.existsUnique_mem_orthogonalLine_inter (coordinatePoint_injective.ne hjk)
    have hpi : p = coordinatePoint i :=
      (huniq p ⟨hp₁, hp₂⟩).trans (huniq (coordinatePoint i)
        ⟨coordinatePoint_mem_orthogonalLine_iff.mpr hij,
          coordinatePoint_mem_orthogonalLine_iff.mpr hik⟩).symm
    exact ⟨i, hpi.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Projectivization.orthogonalLine (coordinatePoint (i + 1)),
      mem_coordinateTriangleArrangement_iff.mpr ⟨i + 1, rfl⟩,
      Projectivization.orthogonalLine (coordinatePoint (i + 2)),
      mem_coordinateTriangleArrangement_iff.mpr ⟨i + 2, rfl⟩, ?_, ?_, ?_⟩
    · rw [Ne, Projectivization.orthogonalLine_eq_iff, coordinatePoint_eq_iff]
      fin_cases i <;> decide
    · rw [coordinatePoint_mem_orthogonalLine_iff]
      fin_cases i <;> decide
    · rw [coordinatePoint_mem_orthogonalLine_iff]
      fin_cases i <;> decide

/-- The coordinate-line triangle arrangement has `3` vertices, attaining equality
`|V(𝒯_ℝ)| = 3 = |𝒯_ℝ|` in the dual De Bruijn–Erdős bound. -/
@[simp, grind =]
theorem ncard_vertices_coordinateTriangleArrangement :
    (vertices coordinateTriangleArrangement).ncard = 3 := by
  rw [vertices_coordinateTriangleArrangement,
    Set.ncard_range_of_injective coordinatePoint_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Each coordinate point `coordinatePoint i` has multiplicity `2` in
`LineArrangement.coordinateTriangleArrangement`. -/
@[simp, grind =]
theorem multiplicity_coordinateTriangleArrangement_coordinatePoint (i : Fin 3) :
    multiplicity coordinateTriangleArrangement (coordinatePoint i) = 2 := by
  rw [multiplicity_def]
  have heq : {L ∈ coordinateTriangleArrangement | coordinatePoint i ∈ L} =
      {Projectivization.orthogonalLine (coordinatePoint (i + 1)),
        Projectivization.orthogonalLine (coordinatePoint (i + 2))} := by
    ext L
    simp only [mem_coordinateTriangleArrangement_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, rfl⟩, hmem⟩
      have hij : i ≠ j := coordinatePoint_mem_orthogonalLine_iff.mp hmem
      have hj : j = i + 1 ∨ j = i + 2 := by
        revert hij
        fin_cases i <;> fin_cases j <;> decide
      rcases hj with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · refine ⟨⟨i + 1, rfl⟩, coordinatePoint_mem_orthogonalLine_iff.mpr ?_⟩
        fin_cases i <;> decide
      · refine ⟨⟨i + 2, rfl⟩, coordinatePoint_mem_orthogonalLine_iff.mpr ?_⟩
        fin_cases i <;> decide
  have hne : Projectivization.orthogonalLine (coordinatePoint (i + 1)) ≠
      Projectivization.orthogonalLine (coordinatePoint (i + 2)) := by
    rw [Ne, Projectivization.orthogonalLine_eq_iff, coordinatePoint_eq_iff]
    fin_cases i <;> decide
  rw [heq, Set.ncard_pair hne]

/-- The coordinate-line triangle arrangement is a simple line arrangement. -/
theorem isSimple_coordinateTriangleArrangement : IsSimple coordinateTriangleArrangement := by
  rw [isSimple_iff]
  refine ⟨isTopologicalLineArrangement_coordinateTriangleArrangement.isLineArrangement, ?_⟩
  intro p hp
  rw [vertices_coordinateTriangleArrangement] at hp
  rcases hp with ⟨i, rfl⟩
  exact multiplicity_coordinateTriangleArrangement_coordinatePoint i

/-- The coordinate-line triangle arrangement is not a pencil. -/
theorem not_isPencil_coordinateTriangleArrangement : ¬ IsPencil coordinateTriangleArrangement := by
  rw [isPencil_iff_ncard_vertices_eq_one finite_coordinateTriangleArrangement
    isTopologicalLineArrangement_coordinateTriangleArrangement.isLineArrangement
    (by rw [ncard_coordinateTriangleArrangement]; omega)]
  rw [ncard_vertices_coordinateTriangleArrangement]
  omega

/-- The hemi-octahedron `TauCeti.SurfaceModel.hemiOctahedron` is a projective cellulation of the
coordinate-line triangle arrangement in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$. -/
theorem hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron :
    HasProjectiveCellulation coordinateTriangleArrangement TauCeti.SurfaceModel.hemiOctahedron := by
  rw [hasProjectiveCellulation_iff]
  refine ⟨isTopologicalLineArrangement_coordinateTriangleArrangement,
    TauCeti.SurfaceModel.isProjectiveArrangementCellulation_hemiOctahedron, ?_⟩
  let e : Fin 3 ≃ ↥(Set.range coordinatePoint) :=
    Equiv.ofInjective coordinatePoint coordinatePoint_injective
  let φ₀ : ↥(vertices coordinateTriangleArrangement) ≃ Fin 3 :=
    { toFun := fun p ↦ e.symm ⟨p.1, vertices_coordinateTriangleArrangement ▸ p.2⟩
      invFun := fun i ↦ ⟨(e i).1, vertices_coordinateTriangleArrangement.symm ▸ (e i).2⟩
      left_inv := fun p ↦
        let h := congrArg Subtype.val
          (e.apply_symm_apply ⟨p.1, vertices_coordinateTriangleArrangement ▸ p.2⟩)
        Subtype.ext h
      right_inv := fun i ↦ e.symm_apply_apply i }
  let φ : ↥(vertices coordinateTriangleArrangement) ≃
      TauCeti.SurfaceModel.hemiOctahedron.graph.V := φ₀
  refine ⟨φ, fun p ↦ ?_⟩
  have hp : p.1 ∈ Set.range coordinatePoint := vertices_coordinateTriangleArrangement ▸ p.2
  rcases hp with ⟨i, hi⟩
  have hv : TauCeti.SurfaceModel.hemiOctahedron.lineMultiplicity (φ p) = 2 :=
    TauCeti.SurfaceModel.lineMultiplicity_hemiOctahedron (φ₀ p)
  rw [hv, ← hi, multiplicity_coordinateTriangleArrangement_coordinatePoint i]

/-- Sharpness of Melchior's inequality on `LineArrangement.coordinateTriangleArrangement`:
`pointCountOfMultiplicity coordinateTriangleArrangement 2 = 3`. -/
@[simp, grind =]
theorem pointCountOfMultiplicity_coordinateTriangleArrangement_two :
    pointCountOfMultiplicity coordinateTriangleArrangement 2 = 3 := by
  rw [pointCountOfMultiplicity_eq_vertexCountOfMultiplicity
      hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron 2,
    TauCeti.SurfaceModel.vertexCountOfMultiplicity_hemiOctahedron_two]

/-- Sharpness of the simplicial multiplicity-sum bound on
`LineArrangement.coordinateTriangleArrangement`:
$\sum_{p \in V(\mathcal{T}_{\mathbb{R}})} r_{\mathcal{T}_{\mathbb{R}}}(p) + 3 =
  3 |V(\mathcal{T}_{\mathbb{R}})|$. -/
theorem finsum_multiplicity_coordinateTriangleArrangement_sharp :
    (∑ᶠ p ∈ vertices coordinateTriangleArrangement,
        multiplicity coordinateTriangleArrangement p) + 3 =
      3 * (vertices coordinateTriangleArrangement).ncard := by
  rw [ncard_vertices_coordinateTriangleArrangement, vertices_coordinateTriangleArrangement,
    finsum_mem_range coordinatePoint_injective]
  simp_rw [multiplicity_coordinateTriangleArrangement_coordinatePoint]
  rw [finsum_eq_sum_of_fintype]
  decide

/-- Sharpness of the simple Roberts–Zaslavsky formula on
`(coordinateTriangleArrangement, hemiOctahedron)`:
`Nat.card hemiOctahedron.Face = 1 + coordinateTriangleArrangement.ncard.choose 2`. -/
theorem card_face_hemiOctahedron_eq_roberts :
    Nat.card TauCeti.SurfaceModel.hemiOctahedron.Face =
      1 + coordinateTriangleArrangement.ncard.choose 2 :=
  card_face_eq_one_add_choose_two_of_isSimple finite_coordinateTriangleArrangement
    hasProjectiveCellulation_coordinateTriangleArrangement_hemiOctahedron
    isSimple_coordinateTriangleArrangement

/-- Negative separation witness for `LineArrangement.HasProjectiveCellulation`: although the empty
family in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$ is a topological line arrangement and
`TauCeti.SurfaceModel.hemiOctahedron` is a projective arrangement cellulation, the hemi-octahedron
is not a projective cellulation of the empty family. -/
theorem not_hasProjectiveCellulation_empty_hemiOctahedron :
    ¬ HasProjectiveCellulation (∅ : Set (Set (ℙ ℝ (Fin 3 → ℝ))))
        TauCeti.SurfaceModel.hemiOctahedron := by
  intro h
  have h3 := three_le_ncard_vertices_of_hasProjectiveCellulation h
  rw [vertices_empty, Set.ncard_empty] at h3
  omega

end CoordinateTriangleArrangement

end LineArrangement
