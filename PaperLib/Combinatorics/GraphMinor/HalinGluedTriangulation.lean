/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Combinatorics.GraphMinor.HalinAntiprism
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation

import PaperLib.Combinatorics.GraphMinor.CliqueSumGluing
import PaperLib.Combinatorics.StructuralDecomposition.CyclicPlanarRotation

/-!
# Glued Antiprism-Bipyramid Planar Triangulation and Clique-Sum Separation

This module constructs the `36`-vertex planar triangulation
`PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation.halinCounterexampleG` obtained by
gluing the edge-deleted antiprism-bipyramids `SimpleGraph.antiprismH1` and
`SimpleGraph.antiprismH2` along their facial `4`-cycles, equips it with an explicit `204`-dart
genus-zero rotation system, and proves its Hadwiger, apex-join minor, clique-completion, and
`4`-cutset unbreakability properties under standard Lean axioms. All declarations live in
`namespace PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation`:

1. **Glued `36`-vertex triangulation and `4`-clique-sum majorization
   (`HalinGluedTriangulation.halinEmbLeft`, `HalinGluedTriangulation.halinEmbRight`,
   `HalinGluedTriangulation.halinLeftVerts`, `HalinGluedTriangulation.halinRightVerts`,
   `HalinGluedTriangulation.halinSepVerts`, `HalinGluedTriangulation.halinCounterexampleG`,
   `HalinGluedTriangulation.halinCounterexampleG_le_cliqueSum`)**:
   left and right vertex embeddings into `Fin 36` overlapping on the `4`-separator
   `{1, 2, 10, 18}`, edge union `G = H₁ ∪ H₂`, and majorization `G ≤ K₀` by a graph isomorphic to
   `SimpleGraph.cliqueSum g₁ g₂` of `SimpleGraph.antiprismM1` and `SimpleGraph.antiprismM2` along
   `K_4`.
2. **Combinatorial planar rotation and Hadwiger bounds
   (`HalinGluedTriangulation.halinPlanarRotation`,
   `HalinGluedTriangulation.isMapPlanar_halinCounterexampleG`,
   `HalinGluedTriangulation.not_hasCliqueMinor_five_halinCounterexampleG`,
   `HalinGluedTriangulation.hadwigerNum_halinCounterexampleG_le_four`,
   `HalinGluedTriangulation.isMinor_antiprismJ1_halinCounterexampleG`,
   `HalinGluedTriangulation.isMinor_antiprismJ2_halinCounterexampleG`,
   `HalinGluedTriangulation.hadwigerNum_antiprismM1_le_five`,
   `HalinGluedTriangulation.hadwigerNum_antiprismM2_le_five`,
   `HalinGluedTriangulation.hadwigerNum_antiprismM1`,
   `HalinGluedTriangulation.not_isMinor_antiprismM1_join_halinCounterexampleG`,
   `HalinGluedTriangulation.isMinor_antiprismM1_induce_left_of_isClique`,
   `HalinGluedTriangulation.isMinor_antiprismM2_induce_right_of_isClique`)**:
   explicit `204`-dart rotation system with `68` triangular faces (`36 - 102 + 68 = 2`), minor
   models of `J₁` and `J₂` inside `G`, Hadwiger upper bounds on `G, M₁, M₂`, apex-join non-minor
   separation `¬ (M₁ ⋆ K_t ≼ G ⋆ K_t)`, and summand minor recovery under separator clique
   completion.
3. **Glued `4`-cutset unbreakability
   (`HalinGluedTriangulation.halinCounterexampleG_left_unbreakable_four`,
   `HalinGluedTriangulation.halinCounterexampleG_right_unbreakable_four`)**:
   `5` pairwise internally vertex-disjoint `(1, 10)`-paths in `G` lifting `5`-connectivity of `J₁`
   and `J₂` to `4`-cutset unbreakability of `halinLeftVerts` and `halinRightVerts`.

## Main definitions

All definitions are in `PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation`:

* `HalinGluedTriangulation.halinEmbLeft`, `HalinGluedTriangulation.halinEmbRight`,
  `HalinGluedTriangulation.halinLeftVerts`, `HalinGluedTriangulation.halinRightVerts`,
  `HalinGluedTriangulation.halinSepVerts`, `HalinGluedTriangulation.halinCounterexampleG`,
  `HalinGluedTriangulation.halinPlanarRotation`.

## Main results

All theorems are in `PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation`:

* `HalinGluedTriangulation.halinCounterexampleG_le_cliqueSum`,
  `HalinGluedTriangulation.connected_halinCounterexampleG`,
  `HalinGluedTriangulation.isMapPlanar_halinCounterexampleG`,
  `HalinGluedTriangulation.not_hasCliqueMinor_five_halinCounterexampleG`,
  `HalinGluedTriangulation.hadwigerNum_halinCounterexampleG_le_four`.
* `HalinGluedTriangulation.isMinor_antiprismJ1_halinCounterexampleG`,
  `HalinGluedTriangulation.isMinor_antiprismJ2_halinCounterexampleG`,
  `HalinGluedTriangulation.hadwigerNum_antiprismM1_le_five`,
  `HalinGluedTriangulation.hadwigerNum_antiprismM2_le_five`,
  `HalinGluedTriangulation.hadwigerNum_antiprismM1`,
  `HalinGluedTriangulation.not_isMinor_antiprismM1_join_halinCounterexampleG`,
  `HalinGluedTriangulation.isMinor_antiprismM1_induce_left_of_isClique`,
  `HalinGluedTriangulation.isMinor_antiprismM2_induce_right_of_isClique`.
* `HalinGluedTriangulation.halinCounterexampleG_left_unbreakable_four`,
  `HalinGluedTriangulation.halinCounterexampleG_right_unbreakable_four`.

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186,
  `doi:10.1007/bf01917434`.
* K. Wagner, "Über eine Eigenschaft der ebenen Komplexe", *Mathematische Annalen* 114 (1937),
  570–590, `doi:10.1007/bf01594196`.
* W. T. Tutte, "How to Draw a Graph", *Proceedings of the London Mathematical Society* s3-13
  (1963), 743–767, `doi:10.1112/plms/s3-13.1.743`.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  `doi:10.56021/9780801866890`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation

open _root_.SimpleGraph

/-! ### 1. Glued `36`-vertex triangulation and `4`-clique-sum majorization -/

section GluedTriangulation

/-- Canonical inclusion of the left `20`-vertex summand onto `{0..19} ⊆ Fin 36`. -/
@[expose]
def halinEmbLeft : Fin 20 ↪ Fin 36 := Fin.castLEEmb (by decide)

/-- Underlying natural-number value of `halinEmbLeft`. -/
@[simp]
theorem halinEmbLeft_val (i : Fin 20) : (halinEmbLeft i).1 = i.1 := by
  simp [halinEmbLeft]

/-- Injection embedding the right `20`-vertex summand into `Fin 36`, sending `(1, 2, 7, 12)` to
`(1, 2, 10, 18)` and the remaining `16` vertices in order to `20..35`. -/
@[expose]
def halinEmbRight : Fin 20 ↪ Fin 36 where
  toFun i :=
    match i.1 with
    | 0 => 20
    | 1 => 1
    | 2 => 2
    | 3 => 21
    | 4 => 22
    | 5 => 23
    | 6 => 24
    | 7 => 10
    | 8 => 25
    | 9 => 26
    | 10 => 27
    | 11 => 28
    | 12 => 18
    | 13 => 29
    | 14 => 30
    | 15 => 31
    | 16 => 32
    | 17 => 33
    | 18 => 34
    | _ => 35
  inj' := by
    decide

/-- The left vertex set `V₁ = {0..19}` inside `Fin 36`. -/
def halinLeftVerts : Set (Fin 36) := Set.range halinEmbLeft

/-- Membership in `halinLeftVerts` is boundedness `< 20`. -/
@[simp]
theorem mem_halinLeftVerts_iff (v : Fin 36) : v ∈ halinLeftVerts ↔ v.1 < 20 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [halinEmbLeft_val]
    exact x.2
  · intro hv
    exact ⟨⟨v.1, hv⟩, Fin.ext (halinEmbLeft_val ⟨v.1, hv⟩)⟩

/-- The right vertex set `V₂ = Set.range halinEmbRight` inside `Fin 36`. -/
def halinRightVerts : Set (Fin 36) := Set.range halinEmbRight

/-- The `4`-vertex separator `{1, 2, 10, 18}` along which `H₁` and `H₂` are glued. -/
def halinSepVerts : Set (Fin 36) := (({1, 2, 10, 18} : Finset (Fin 36)) : Set (Fin 36))

/-- Explicit `4`-element characterization of `halinSepVerts`. -/
@[simp]
theorem mem_halinSepVerts_iff (v : Fin 36) :
    v ∈ halinSepVerts ↔ v = 1 ∨ v = 2 ∨ v = 10 ∨ v = 18 := by
  simp [halinSepVerts]

/-- The overlap of `halinLeftVerts` and `halinRightVerts` is `halinSepVerts`. -/
theorem halinLeftVerts_inter_halinRightVerts :
    halinLeftVerts ∩ halinRightVerts = halinSepVerts := by
  have hdec : ∀ v : Fin 36,
      (∃ x : Fin 20, halinEmbLeft x = v) ∧ (∃ y : Fin 20, halinEmbRight y = v) ↔
        v ∈ ({1, 2, 10, 18} : Finset (Fin 36)) := by
    decide
  ext v
  exact hdec v

/-- The union of `halinLeftVerts` and `halinRightVerts` covers `Fin 36`. -/
theorem halinLeftVerts_union_halinRightVerts :
    halinLeftVerts ∪ halinRightVerts = Set.univ := by
  have hdec : ∀ v : Fin 36,
      (∃ x : Fin 20, halinEmbLeft x = v) ∨ (∃ y : Fin 20, halinEmbRight y = v) := by
    decide
  ext v
  exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ hdec v⟩

/-- The separator `halinSepVerts` has cardinality `4`. -/
theorem ncard_halinSepVerts : halinSepVerts.ncard = 4 := by
  rw [halinSepVerts, Set.ncard_coe_finset]
  decide

/-- The `36`-vertex, `102`-edge planar triangulation `G` obtained by gluing `antiprismH1` and
`antiprismH2` along their `4`-cycles `(1, 2, 10, 18)` and `(1, 2, 7, 12)`. -/
@[expose]
def halinCounterexampleG : SimpleGraph (Fin 36) where
  Adj u v :=
    (∃ x y : Fin 20, antiprismH1.Adj x y ∧ halinEmbLeft x = u ∧ halinEmbLeft y = v) ∨
      (∃ x y : Fin 20, antiprismH2.Adj x y ∧ halinEmbRight x = u ∧ halinEmbRight y = v)
  symm.symm _ _ h :=
    h.elim (fun ⟨x, y, hxy, hx, hy⟩ ↦ Or.inl ⟨y, x, hxy.symm, hy, hx⟩)
      fun ⟨x, y, hxy, hx, hy⟩ ↦ Or.inr ⟨y, x, hxy.symm, hy, hx⟩
  loopless.irrefl _ h :=
    h.elim (fun ⟨_, _, hxy, hx, hy⟩ ↦ hxy.ne (halinEmbLeft.injective (hx.trans hy.symm)))
      fun ⟨_, _, hxy, hx, hy⟩ ↦ hxy.ne (halinEmbRight.injective (hx.trans hy.symm))

/-- Decidability of adjacency in `halinCounterexampleG`. -/
instance instDecidableRelHalinCounterexampleGAdj : DecidableRel halinCounterexampleG.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((∃ x y : Fin 20, antiprismH1.Adj x y ∧ halinEmbLeft x = u ∧ halinEmbLeft y = v) ∨
      (∃ x y : Fin 20, antiprismH2.Adj x y ∧ halinEmbRight x = u ∧ halinEmbRight y = v)))

/-- Two vertices of `halinCounterexampleG` are adjacent if and only if they come from an edge of
`antiprismH1` via `halinEmbLeft` or an edge of `antiprismH2` via `halinEmbRight`. -/
theorem halinCounterexampleG_adj_iff (u v : Fin 36) :
    halinCounterexampleG.Adj u v ↔
      (∃ x y : Fin 20, antiprismH1.Adj x y ∧ halinEmbLeft x = u ∧ halinEmbLeft y = v) ∨
        (∃ x y : Fin 20, antiprismH2.Adj x y ∧ halinEmbRight x = u ∧ halinEmbRight y = v) :=
  Iff.rfl

/-- No edge of `halinCounterexampleG` connects a vertex outside `halinRightVerts` to a vertex
outside `halinLeftVerts`. -/
theorem not_halinCounterexampleG_adj_of_left_of_right {u v : Fin 36}
    (huR : u ∉ halinRightVerts) (hvL : v ∉ halinLeftVerts) :
    ¬ halinCounterexampleG.Adj u v := by
  intro hadj
  rcases (halinCounterexampleG_adj_iff u v).mp hadj with ⟨_, y, _, _, rfl⟩ | ⟨x, _, _, rfl, _⟩
  · exact hvL ⟨y, rfl⟩
  · exact huR ⟨x, rfl⟩

private def invLeft (v : Fin 36) : Option (Fin 20) :=
  if h : v.1 < 20 then some ⟨v.1, h⟩ else none

private def invRight (v : Fin 36) : Option (Fin 20) :=
  if v = 1 then some 1
  else if v = 2 then some 2
  else if v = 10 then some 7
  else if v = 18 then some 12
  else if v = 20 then some 0
  else if v = 21 then some 3
  else if v = 22 then some 4
  else if v = 23 then some 5
  else if v = 24 then some 6
  else if v = 25 then some 8
  else if v = 26 then some 9
  else if v = 27 then some 10
  else if v = 28 then some 11
  else if v = 29 then some 13
  else if v = 30 then some 14
  else if v = 31 then some 15
  else if v = 32 then some 16
  else if v = 33 then some 17
  else if v = 34 then some 18
  else if v = 35 then some 19
  else none

private lemma invLeft_eq_some_iff :
    ∀ (v : Fin 36) (x : Fin 20), invLeft v = some x ↔ halinEmbLeft x = v := by
  decide

private lemma invRight_eq_some_iff :
    ∀ (v : Fin 36) (y : Fin 20), invRight v = some y ↔ halinEmbRight y = v := by
  decide

private def halinAdjBool (u v : Fin 36) : Bool :=
  (match invLeft u, invLeft v with
    | some x, some y => decide (antiprismH1.Adj x y)
    | _, _ => false) ||
  (match invRight u, invRight v with
    | some x, some y => decide (antiprismH2.Adj x y)
    | _, _ => false)

private lemma halinAdjBool_eq_true_iff (u v : Fin 36) :
    halinAdjBool u v = true ↔ halinCounterexampleG.Adj u v := by
  unfold halinAdjBool
  rw [Bool.or_eq_true, halinCounterexampleG_adj_iff]
  refine or_congr ?_ ?_
  · cases hlu : invLeft u with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x, _, _, rfl, _⟩
      have hsome := (invLeft_eq_some_iff (halinEmbLeft x) x).mpr rfl
      rw [hlu] at hsome
      cases hsome
    | some x =>
      cases hlv : invLeft v with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨_, y, _, _, rfl⟩
        have hsome := (invLeft_eq_some_iff (halinEmbLeft y) y).mpr rfl
        rw [hlv] at hsome
        cases hsome
      | some y =>
        rw [decide_eq_true_eq]
        have hxu := (invLeft_eq_some_iff u x).mp hlu
        have hyv := (invLeft_eq_some_iff v y).mp hlv
        exact ⟨fun h ↦ ⟨x, y, h, hxu, hyv⟩, fun ⟨x', y', h, hx', hy'⟩ ↦ by
          rw [← halinEmbLeft.injective (hx'.trans hxu.symm),
            ← halinEmbLeft.injective (hy'.trans hyv.symm)]
          exact h⟩
  · cases hru : invRight u with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨x, _, _, rfl, _⟩
      have hsome := (invRight_eq_some_iff (halinEmbRight x) x).mpr rfl
      rw [hru] at hsome
      cases hsome
    | some x =>
      cases hrv : invRight v with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨_, y, _, _, rfl⟩
        have hsome := (invRight_eq_some_iff (halinEmbRight y) y).mpr rfl
        rw [hrv] at hsome
        cases hsome
      | some y =>
        rw [decide_eq_true_eq]
        have hxu := (invRight_eq_some_iff u x).mp hru
        have hyv := (invRight_eq_some_iff v y).mp hrv
        exact ⟨fun h ↦ ⟨x, y, h, hxu, hyv⟩, fun ⟨x', y', h, hx', hy'⟩ ↦ by
          rw [← halinEmbRight.injective (hx'.trans hxu.symm),
            ← halinEmbRight.injective (hy'.trans hyv.symm)]
          exact h⟩

private def sepMap1 : Fin 4 → Fin 20
  | 0 => 1
  | 1 => 2
  | 2 => 10
  | 3 => 18

private def sepMap2 : Fin 4 → Fin 20
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | 3 => 12

private def sepCopy1 : Copy (completeGraph (Fin 4)) antiprismM1 where
  toHom :=
    { toFun := sepMap1
      map_rel' := by
        have h : ∀ a b : Fin 4, a ≠ b → antiprismM1.Adj (sepMap1 a) (sepMap1 b) := by
          decide
        intro a b hab
        exact h a b hab }
  injective' := by
    decide

private def sepCopy2 : Copy (completeGraph (Fin 4)) antiprismM2 where
  toHom :=
    { toFun := sepMap2
      map_rel' := by
        have h : ∀ a b : Fin 4, a ≠ b → antiprismM2.Adj (sepMap2 a) (sepMap2 b) := by
          decide
        intro a b hab
        exact h a b hab }
  injective' := by
    decide

private def halinCompletedK0 : SimpleGraph (Fin 36) :=
  antiprismM1.map halinEmbLeft ⊔ antiprismM2.map halinEmbRight

/-- `halinCounterexampleG` is a spanning subgraph of a graph `K₀` on `Fin 36` isomorphic to a
`4`-clique-sum of `antiprismM1` and `antiprismM2`. -/
theorem halinCounterexampleG_le_cliqueSum :
    ∃ (g₁ : Copy (completeGraph (Fin 4)) antiprismM1)
      (g₂ : Copy (completeGraph (Fin 4)) antiprismM2)
      (K₀ : SimpleGraph (Fin 36)),
      halinCounterexampleG ≤ K₀ ∧ Nonempty (K₀ ≃g cliqueSum g₁ g₂) := by
  refine ⟨sepCopy1, sepCopy2, halinCompletedK0, ?_, ?_⟩
  · refine PaperLib.SimpleGraph.le_map_sup_of_subgraphs halinEmbLeft halinEmbRight
      antiprismH1_le_antiprismM1 antiprismH2_le_antiprismM2 fun u v hadj ↦ ?_
    rcases (halinCounterexampleG_adj_iff u v).mp hadj with ⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩
    · exact Or.inl ⟨halinEmbLeft.injective.ne h.ne, x, y, h, rfl, rfl⟩
    · exact Or.inr ⟨halinEmbRight.injective.ne h.ne, x, y, h, rfl, rfl⟩
  · have hcomm : ∀ i : Fin 4, halinEmbLeft (sepCopy1 i) = halinEmbRight (sepCopy2 i) := by
      have h : ∀ i : Fin 4, halinEmbLeft (sepMap1 i) = halinEmbRight (sepMap2 i) := by decide
      exact h
    have hpull : ∀ (x y : Fin 20), halinEmbLeft x = halinEmbRight y →
        ∃ u : Fin 4, sepCopy1 u = x ∧ sepCopy2 u = y := by
      have h : ∀ (x y : Fin 20), halinEmbLeft x = halinEmbRight y →
          ∃ u : Fin 4, sepMap1 u = x ∧ sepMap2 u = y := by decide
      exact h
    exact ⟨(PaperLib.SimpleGraph.cliqueSumIsoMapSup sepCopy1 sepCopy2 halinEmbLeft halinEmbRight
      hcomm hpull halinLeftVerts_union_halinRightVerts).symm⟩

end GluedTriangulation

/-! ### 2. Explicit `PlanarRotation halinCounterexampleG` and Hadwiger bounds -/

section PlanarRotationAndHadwiger

private def halinRotList (u : Fin 36) : List (Fin 36) :=
  match u.1 with
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9]
  | 1 => [18, 24, 20, 2, 0, 9]
  | 2 => [1, 20, 21, 25, 10, 11, 3, 0]
  | 3 => [4, 0, 2, 11, 12]
  | 4 => [5, 0, 3, 12, 13]
  | 5 => [14, 6, 0, 4, 13]
  | 6 => [15, 7, 0, 5, 14]
  | 7 => [15, 16, 8, 0, 6]
  | 8 => [16, 17, 9, 0, 7]
  | 9 => [8, 17, 18, 1, 0]
  | 10 => [2, 25, 29, 34, 18, 19, 11]
  | 11 => [3, 2, 10, 19, 12]
  | 12 => [13, 4, 3, 11, 19]
  | 13 => [14, 5, 4, 12, 19]
  | 14 => [15, 6, 5, 13, 19]
  | 15 => [19, 16, 7, 6, 14]
  | 16 => [19, 17, 8, 7, 15]
  | 17 => [16, 19, 18, 9, 8]
  | 18 => [10, 34, 33, 28, 24, 1, 9, 17, 19]
  | 19 => [18, 17, 16, 15, 14, 13, 12, 11, 10]
  | 20 => [24, 23, 22, 21, 2, 1]
  | 21 => [26, 25, 2, 20, 22]
  | 22 => [26, 21, 20, 23, 27]
  | 23 => [22, 20, 24, 28, 27]
  | 24 => [23, 20, 1, 18, 28]
  | 25 => [30, 29, 10, 2, 21, 26]
  | 26 => [30, 25, 21, 22, 27, 31]
  | 27 => [31, 26, 22, 23, 28, 32]
  | 28 => [27, 23, 24, 18, 33, 32]
  | 29 => [30, 35, 34, 10, 25]
  | 30 => [35, 29, 25, 26, 31]
  | 31 => [35, 30, 26, 27, 32]
  | 32 => [31, 27, 28, 33, 35]
  | 33 => [32, 28, 18, 34, 35]
  | 34 => [10, 29, 35, 33, 18]
  | _ => [29, 30, 31, 32, 33, 34]

private lemma halinNext_adj_bool :
    ∀ u v : Fin 36, halinAdjBool u v = true →
      halinAdjBool u (PaperLib.SimpleGraph.cyclicSucc (halinRotList u) v) = true := by
  decide

private lemma halinPrev_adj_bool :
    ∀ u v : Fin 36, halinAdjBool u v = true →
      halinAdjBool u (PaperLib.SimpleGraph.cyclicSucc (halinRotList u).reverse v) = true := by
  decide

private lemma halinPrev_next :
    ∀ u v : Fin 36, halinAdjBool u v = true →
      PaperLib.SimpleGraph.cyclicSucc (halinRotList u).reverse
        (PaperLib.SimpleGraph.cyclicSucc (halinRotList u) v) = v := by
  decide

private lemma halinNext_prev :
    ∀ u v : Fin 36, halinAdjBool u v = true →
      PaperLib.SimpleGraph.cyclicSucc (halinRotList u)
        (PaperLib.SimpleGraph.cyclicSucc (halinRotList u).reverse v) = v := by
  decide

private lemma halinBaseNbr_adj_bool :
    ∀ u : Fin 36, halinAdjBool u ((halinRotList u).headD 0) = true := by
  decide

private lemma halinBaseNbr_orbit :
    ∀ u v : Fin 36, halinAdjBool u v = true →
      ∃ k : Fin 9, (PaperLib.SimpleGraph.cyclicSucc (halinRotList u))^[k.1]
        ((halinRotList u).headD 0) = v := by
  decide

private lemma halinFace_cubed :
    ∀ u v : Fin 36, halinAdjBool u v = true →
      let f : Fin 36 × Fin 36 → Fin 36 × Fin 36 :=
        fun p ↦ (PaperLib.SimpleGraph.cyclicSucc (halinRotList p.1) p.2, p.1)
      f (f (f (u, v))) = (u, v) := by
  decide

private lemma card_halinDarts : Nat.card halinCounterexampleG.Dart = 204 := by
  let S : Finset (Fin 36 × Fin 36) := Finset.univ.filter fun p ↦ halinAdjBool p.1 p.2
  let fib (u : Fin 36) : Finset (Fin 36 × Fin 36) :=
    ((Finset.univ : Finset (Fin 36)).filter fun v ↦ halinAdjBool u v = true).map
      ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hfib : S = (Finset.univ : Finset (Fin 36)).biUnion fib := by
    ext ⟨u, v⟩
    simp only [S, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map]
    refine ⟨fun h ↦ ⟨u, v, h, rfl⟩, fun ⟨_, _, h, hab⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
    exact h
  have hdisj : ((Finset.univ : Finset (Fin 36)) : Set (Fin 36)).PairwiseDisjoint fib := by
    intro u₁ _ u₂ _ hne
    change Disjoint (fib u₁) (fib u₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hS : S.card = 204 := by
    rw [hfib, Finset.card_biUnion hdisj]
    simp only [fib, Finset.card_map]
    decide
  let eqv : halinCounterexampleG.Dart ≃ S :=
    { toFun := fun d ↦ ⟨(d.fst, d.snd),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (halinAdjBool_eq_true_iff _ _).mpr d.adj⟩⟩
      invFun := fun p ↦ ⟨p.1, (halinAdjBool_eq_true_iff _ _).mp (Finset.mem_filter.mp p.2).2⟩
      left_inv := fun d ↦ by
        cases d
        rfl
      right_inv := fun p ↦ by
        cases p
        rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe, hS]

private lemma halinAdj_of_bool {u v : Fin 36} (h : halinAdjBool u v = true) :
    halinCounterexampleG.Adj u v :=
  (halinAdjBool_eq_true_iff u v).mp h

/-- Explicit genus-zero `PlanarRotation` on `halinCounterexampleG` (`36` vertices, `204` darts,
`102` edges, and `68` triangular faces). -/
def halinPlanarRotation : PlanarRotation halinCounterexampleG :=
  PaperLib.SimpleGraph.planarRotationOfCyclicLists halinCounterexampleG halinRotList 0
    (fun u v h ↦ halinAdj_of_bool (halinNext_adj_bool u v ((halinAdjBool_eq_true_iff u v).mpr h)))
    (fun u v h ↦ halinAdj_of_bool (halinPrev_adj_bool u v ((halinAdjBool_eq_true_iff u v).mpr h)))
    (fun u v h ↦ halinPrev_next u v ((halinAdjBool_eq_true_iff u v).mpr h))
    (fun u v h ↦ halinNext_prev u v ((halinAdjBool_eq_true_iff u v).mpr h))
    (fun u ↦ halinAdj_of_bool (halinBaseNbr_adj_bool u))
    (fun u v h ↦
      let ⟨k, hk⟩ := halinBaseNbr_orbit u v ((halinAdjBool_eq_true_iff u v).mpr h)
      ⟨k.1, hk⟩)
    (fun u v h ↦ halinFace_cubed u v ((halinAdjBool_eq_true_iff u v).mpr h))
    (by rw [card_halinDarts, Fintype.card_fin])

/-- `halinCounterexampleG` is connected. -/
theorem connected_halinCounterexampleG : halinCounterexampleG.Connected := by
  have hstep_b : ∀ u : Fin 36, u ≠ 0 → ∃ w : Fin 36, w < u ∧ halinAdjBool u w = true := by
    decide
  have hind : (halinCounterexampleG.induce Set.univ).Connected :=
    PaperLib.SimpleGraph.connected_induce_of_lt_adj 0 (Set.mem_univ 0) fun u _ hur ↦ by
      obtain ⟨w, hw, hadj⟩ := hstep_b u hur
      exact ⟨w, Set.mem_univ w, hw, halinAdj_of_bool hadj⟩
  let isoUniv : halinCounterexampleG.induce Set.univ ≃g halinCounterexampleG :=
    { toEquiv := Equiv.Set.univ (Fin 36)
      map_rel_iff' := Iff.rfl }
  exact isoUniv.connected_iff.mp hind

/-- `halinCounterexampleG` is map-planar. -/
theorem isMapPlanar_halinCounterexampleG : halinCounterexampleG.IsMapPlanar :=
  halinPlanarRotation.isMapPlanar connected_halinCounterexampleG
    ⟨⟨(0, 1), halinAdj_of_bool (by decide)⟩⟩

/-- `halinCounterexampleG` has no $K_5$ minor. -/
theorem not_hasCliqueMinor_five_halinCounterexampleG : ¬ halinCounterexampleG.HasCliqueMinor 5 := by
  rw [hasCliqueMinor_iff]
  exact isMapPlanar_halinCounterexampleG.isWagnerPlanar.not_isMinor_completeGraph_fin5

/-- The Hadwiger number of `halinCounterexampleG` is at most `4`. -/
theorem hadwigerNum_halinCounterexampleG_le_four : halinCounterexampleG.hadwigerNum ≤ 4 := by
  by_contra! hgt
  exact not_hasCliqueMinor_five_halinCounterexampleG (le_hadwigerNum_iff.mp hgt)

/-- `antiprismJ1` is a minor of `halinCounterexampleG`, obtained by contracting `{20..35}` onto
vertex `10` to restore the edge `{1, 10}`. -/
theorem isMinor_antiprismJ1_halinCounterexampleG : IsMinor antiprismJ1 halinCounterexampleG := by
  let Rint : Set (Fin 36) := {v : Fin 36 | 20 ≤ v.1}
  have hRint_conn : (halinCounterexampleG.induce Rint).Connected := by
    have hstep_b : ∀ u : Fin 36, 20 ≤ u.1 → u ≠ 20 →
        ∃ w : Fin 36, 20 ≤ w.1 ∧ w < u ∧ halinAdjBool u w = true := by
      decide
    exact PaperLib.SimpleGraph.connected_induce_of_lt_adj 20 (by decide : 20 ≤ (20 : Fin 36).1)
      fun u hu hur ↦ by
        obtain ⟨w, hw1, hw2, hadj⟩ := hstep_b u hu hur
        exact ⟨w, hw1, hw2, halinAdj_of_bool hadj⟩
  let B : Fin 20 → Set (Fin 36) := fun i ↦
    if i = 10 then insert (10 : Fin 36) Rint else {halinEmbLeft i}
  have hmem_emb : ∀ i : Fin 20, halinEmbLeft i ∈ B i := by
    intro i
    by_cases hi : i = 10
    · subst hi
      dsimp only [B]
      simp only [↓reduceIte]
      exact Set.mem_insert 10 Rint
    · dsimp only [B]
      simp only [hi, ↓reduceIte]
      exact rfl
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact ⟨halinEmbLeft i, hmem_emb i⟩
  · intro i
    by_cases hi : i = 10
    · subst hi
      have hB10 : B 10 = insert (10 : Fin 36) Rint := rfl
      rw [hB10]
      exact PaperLib.SimpleGraph.connected_induce_insert_of_adj hRint_conn (b := 25)
        (by decide : 20 ≤ (25 : Fin 36).1) (halinAdj_of_bool (by decide))
    · have hBi : B i = {halinEmbLeft i} := by
        dsimp only [B]
        simp [hi]
      rw [hBi]
      exact PaperLib.SimpleGraph.connected_induce_singleton halinCounterexampleG (halinEmbLeft i)
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    by_cases hi : i = 10
    · subst hi
      have hj : j ≠ 10 := hij.symm
      dsimp only [B] at hvi hvj
      simp only [↓reduceIte] at hvi
      simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hvj
      subst hvj
      rcases hvi with h10 | hge
      · exact hj (halinEmbLeft.injective h10)
      · change 20 ≤ (halinEmbLeft j).1 at hge
        rw [halinEmbLeft_val] at hge
        exact Nat.not_lt.mpr hge j.2
    · dsimp only [B] at hvi hvj
      simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hvi
      subst hvi
      by_cases hj : j = 10
      · subst hj
        simp only [↓reduceIte, Set.mem_insert_iff] at hvj
        rcases hvj with h10 | hge
        · exact hi (halinEmbLeft.injective h10)
        · change 20 ≤ (halinEmbLeft i).1 at hge
          rw [halinEmbLeft_val] at hge
          exact Nat.not_lt.mpr hge i.2
      · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hvj
        exact hij (halinEmbLeft.injective hvj)
  · intro i j hadj
    by_cases he : s(i, j) = s(1, 10)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨1, hmem_emb 1, 20, ?_, halinAdj_of_bool (by decide)⟩
        dsimp only [B]
        simp only [↓reduceIte]
        exact Set.mem_insert_of_mem 10 (by decide : 20 ≤ (20 : Fin 36).1)
      · refine ⟨20, ?_, 1, hmem_emb 1, halinAdj_of_bool (by decide)⟩
        dsimp only [B]
        simp only [↓reduceIte]
        exact Set.mem_insert_of_mem 10 (by decide : 20 ≤ (20 : Fin 36).1)
    · have hH1 : antiprismH1.Adj i j := (antiprismH1_adj i j).mpr ⟨hadj, he⟩
      exact ⟨halinEmbLeft i, hmem_emb i, halinEmbLeft j, hmem_emb j,
        (halinCounterexampleG_adj_iff _ _).mpr (Or.inl ⟨i, j, hH1, rfl, rfl⟩)⟩

/-- `antiprismJ2` is a minor of `halinCounterexampleG`, obtained by contracting
`halinLeftVerts \ halinSepVerts` onto vertex `10 = halinEmbRight 7` to restore the edge
`{1, 7}`. -/
theorem isMinor_antiprismJ2_halinCounterexampleG : IsMinor antiprismJ2 halinCounterexampleG := by
  let Lint : Set (Fin 36) := {v : Fin 36 | v.1 < 20 ∧ v ∉ ({1, 2, 10, 18} : Finset (Fin 36))}
  have hLint_conn : (halinCounterexampleG.induce Lint).Connected := by
    have hstep_b : ∀ u : Fin 36,
        (u.1 < 20 ∧ u ∉ ({1, 2, 10, 18} : Finset (Fin 36))) → u ≠ 0 →
        ∃ w : Fin 36, (w.1 < 20 ∧ w ∉ ({1, 2, 10, 18} : Finset (Fin 36))) ∧
          w < u ∧ halinAdjBool u w = true := by
      decide
    exact PaperLib.SimpleGraph.connected_induce_of_lt_adj 0 (by decide) fun u hu hur ↦ by
      obtain ⟨w, hw1, hw2, hadj⟩ := hstep_b u hu hur
      exact ⟨w, hw1, hw2, halinAdj_of_bool hadj⟩
  let B : Fin 20 → Set (Fin 36) := fun i ↦
    if i = 7 then insert (10 : Fin 36) Lint else {halinEmbRight i}
  have hmem_emb : ∀ i : Fin 20, halinEmbRight i ∈ B i := by
    intro i
    by_cases hi : i = 7
    · subst hi
      dsimp only [B]
      simp only [↓reduceIte]
      exact Set.mem_insert 10 Lint
    · dsimp only [B]
      simp only [hi, ↓reduceIte]
      exact rfl
  have hdisj_emb : ∀ i : Fin 20, halinEmbRight i ∉ Lint := by
    decide
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact ⟨halinEmbRight i, hmem_emb i⟩
  · intro i
    by_cases hi : i = 7
    · subst hi
      have hB7 : B 7 = insert (10 : Fin 36) Lint := rfl
      rw [hB7]
      exact PaperLib.SimpleGraph.connected_induce_insert_of_adj hLint_conn (b := 11)
        (by decide : (11 : Fin 36) ∈ Lint) (halinAdj_of_bool (by decide))
    · have hBi : B i = {halinEmbRight i} := by
        dsimp only [B]
        simp [hi]
      rw [hBi]
      exact PaperLib.SimpleGraph.connected_induce_singleton halinCounterexampleG (halinEmbRight i)
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    have h7 : halinEmbRight 7 = 10 := rfl
    by_cases hi : i = 7
    · subst hi
      have hj : j ≠ 7 := hij.symm
      dsimp only [B] at hvi hvj
      simp only [↓reduceIte] at hvi
      simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hvj
      subst hvj
      rcases hvi with h10 | hL
      · exact hj (halinEmbRight.injective (h10.trans h7.symm))
      · exact hdisj_emb j hL
    · dsimp only [B] at hvi hvj
      simp only [hi, ↓reduceIte, Set.mem_singleton_iff] at hvi
      subst hvi
      by_cases hj : j = 7
      · subst hj
        simp only [↓reduceIte, Set.mem_insert_iff] at hvj
        rcases hvj with h10 | hL
        · exact hi (halinEmbRight.injective (h10.trans h7.symm))
        · exact hdisj_emb i hL
      · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hvj
        exact hij (halinEmbRight.injective hvj)
  · intro i j hadj
    by_cases he : s(i, j) = s(1, 7)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨1, hmem_emb 1, 0, ?_, halinAdj_of_bool (by decide)⟩
        dsimp only [B]
        simp only [↓reduceIte]
        exact Set.mem_insert_of_mem 10 (by decide : (0 : Fin 36) ∈ Lint)
      · refine ⟨0, ?_, 1, hmem_emb 1, halinAdj_of_bool (by decide)⟩
        dsimp only [B]
        simp only [↓reduceIte]
        exact Set.mem_insert_of_mem 10 (by decide : (0 : Fin 36) ∈ Lint)
    · have hH2 : antiprismH2.Adj i j := (antiprismH2_adj i j).mpr ⟨hadj, he⟩
      exact ⟨halinEmbRight i, hmem_emb i, halinEmbRight j, hmem_emb j,
        (halinCounterexampleG_adj_iff _ _).mpr (Or.inr ⟨i, j, hH2, rfl, rfl⟩)⟩

/-- The Hadwiger number of `antiprismM1` is at most `5`. -/
theorem hadwigerNum_antiprismM1_le_five : antiprismM1.hadwigerNum ≤ 5 := by
  have hnoJ1 : ¬ antiprismJ1.HasCliqueMinor 5 := fun h5 ↦
    not_hasCliqueMinor_five_halinCounterexampleG
      ((hasCliqueMinor_iff _ _).mpr
        (((hasCliqueMinor_iff _ _).mp h5).trans isMinor_antiprismJ1_halinCounterexampleG))
  have hnoM1 : ¬ antiprismM1.HasCliqueMinor 6 := by
    refine PaperLib.SimpleGraph.not_hasCliqueMinor_succ_of_off_vertex (2 : Fin 20)
      (J := antiprismJ1) ?_ hnoJ1
    intro x y hx hy hM
    rcases (antiprismM1_adj x y).mp hM with hJ | heq
    · exact hJ
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact (hx rfl).elim
      · exact (hy rfl).elim
  by_contra! hgt
  exact hnoM1 (le_hadwigerNum_iff.mp hgt)

/-- The Hadwiger number of `antiprismM2` is at most `5`. -/
theorem hadwigerNum_antiprismM2_le_five : antiprismM2.hadwigerNum ≤ 5 := by
  have hnoJ2 : ¬ antiprismJ2.HasCliqueMinor 5 := fun h5 ↦
    not_hasCliqueMinor_five_halinCounterexampleG
      ((hasCliqueMinor_iff _ _).mpr
        (((hasCliqueMinor_iff _ _).mp h5).trans isMinor_antiprismJ2_halinCounterexampleG))
  have hnoM2 : ¬ antiprismM2.HasCliqueMinor 6 := by
    refine PaperLib.SimpleGraph.not_hasCliqueMinor_succ_of_off_vertex (2 : Fin 20)
      (J := antiprismJ2) ?_ hnoJ2
    intro x y hx hy hM
    rcases (antiprismM2_adj x y).mp hM with hJ | heq
    · exact hJ
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact (hx rfl).elim
      · exact (hy rfl).elim
  by_contra! hgt
  exact hnoM2 (le_hadwigerNum_iff.mp hgt)

/-- Exact Hadwiger number `antiprismM1.hadwigerNum = 5`. -/
theorem hadwigerNum_antiprismM1 : antiprismM1.hadwigerNum = 5 :=
  le_antisymm hadwigerNum_antiprismM1_le_five
    (le_hadwigerNum_iff.mpr hasCliqueMinor_five_antiprismM1)

/-- For every `t : ℕ`, `antiprismM1 ⋆ K_t` is not a minor of `halinCounterexampleG ⋆ K_t`. -/
theorem not_isMinor_antiprismM1_join_halinCounterexampleG (t : ℕ) :
    ¬ IsMinor (antiprismM1.join (completeGraph (Fin t)))
        (halinCounterexampleG.join (completeGraph (Fin t))) :=
  PaperLib.SimpleGraph.not_isMinor_join_completeGraph_of_hadwigerNum_lt
    (by
      have hG := hadwigerNum_halinCounterexampleG_le_four
      rw [hadwigerNum_antiprismM1]
      omega)
    t

/-- Any supergraph `K ≥ halinCounterexampleG` making `halinSepVerts` a clique contains
`antiprismM1` as a minor in its left induced subgraph `K.induce halinLeftVerts`. -/
theorem isMinor_antiprismM1_induce_left_of_isClique {K : SimpleGraph (Fin 36)}
    (hle : halinCounterexampleG ≤ K) (hcl : K.IsClique halinSepVerts) :
    IsMinor antiprismM1 (K.induce halinLeftVerts) := by
  refine PaperLib.SimpleGraph.isMinor_induce_range_of_isClique (H := antiprismH1) halinEmbLeft hle
    hcl (fun x y hH1 ↦ (halinCounterexampleG_adj_iff _ _).mpr (Or.inl ⟨x, y, hH1, rfl, rfl⟩))
    fun x y hxy hH1 ↦ ?_
  have hcheck : ∀ a b : Fin 20, antiprismM1.Adj a b → ¬ antiprismH1.Adj a b →
      halinEmbLeft a ∈ ({1, 2, 10, 18} : Finset (Fin 36)) ∧
        halinEmbLeft b ∈ ({1, 2, 10, 18} : Finset (Fin 36)) := by
    decide
  exact hcheck x y hxy hH1

/-- Symmetric right minor recovery: any supergraph `K ≥ halinCounterexampleG` making
`halinSepVerts` a clique contains `antiprismM2` as a minor in `K.induce halinRightVerts`. -/
theorem isMinor_antiprismM2_induce_right_of_isClique {K : SimpleGraph (Fin 36)}
    (hle : halinCounterexampleG ≤ K) (hcl : K.IsClique halinSepVerts) :
    IsMinor antiprismM2 (K.induce halinRightVerts) := by
  refine PaperLib.SimpleGraph.isMinor_induce_range_of_isClique (H := antiprismH2) halinEmbRight hle
    hcl (fun x y hH2 ↦ (halinCounterexampleG_adj_iff _ _).mpr (Or.inr ⟨x, y, hH2, rfl, rfl⟩))
    fun x y hxy hH2 ↦ ?_
  have hcheck : ∀ a b : Fin 20, antiprismM2.Adj a b → ¬ antiprismH2.Adj a b →
      halinEmbRight a ∈ ({1, 2, 10, 18} : Finset (Fin 36)) ∧
        halinEmbRight b ∈ ({1, 2, 10, 18} : Finset (Fin 36)) := by
    decide
  exact hcheck x y hxy hH2

end PlanarRotationAndHadwiger

/-! ### 3. Glued `4`-cutset unbreakability -/

section GluedUnbreakable

private lemma chain_halinAdj_of_bool :
    ∀ l : List (Fin 36), l.IsChain (fun a b ↦ halinAdjBool a b = true) →
      l.IsChain halinCounterexampleG.Adj
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr
      ⟨halinAdj_of_bool hab, chain_halinAdj_of_bool (b :: rest) hrest⟩

private lemma reachable_one_ten_halinCounterexampleG {A : Set (Fin 36)} (hA : A.ncard ≤ 4)
    (h1 : (1 : Fin 36) ∈ Aᶜ) (h10 : (10 : Fin 36) ∈ Aᶜ) :
    (halinCounterexampleG.induce Aᶜ).Reachable ⟨1, h1⟩ ⟨10, h10⟩ := by
  let mids : Fin 5 → List (Fin 36)
    | 0 => [2]
    | 1 => [18]
    | 2 => [0, 3, 11]
    | 3 => [9, 17, 19]
    | 4 => [20, 21, 25]
  refine PaperLib.SimpleGraph.reachable_induce_compl_of_internallyDisjoint_lists
    (Set.toFinite A) hA h1 h10 mids (by decide) ?_ ?_ ?_
  · intro i
    fin_cases i <;> exact halinAdj_of_bool (by decide)
  · intro i
    fin_cases i <;> exact chain_halinAdj_of_bool _ (by decide)
  · intro i
    fin_cases i <;> exact halinAdj_of_bool (by decide)

/-- Left `4`-cutset unbreakability: for every `A : Set (Fin 36)` with `A.ncard ≤ 4`, all surviving
vertices of `halinLeftVerts \ A` lie in a single connected component of
`halinCounterexampleG.induce Aᶜ`. -/
theorem halinCounterexampleG_left_unbreakable_four {A : Set (Fin 36)} (hA : A.ncard ≤ 4)
    {u : Fin 36} (hu : u ∈ halinLeftVerts \ A) {v : Fin 36} (hv : v ∈ halinLeftVerts \ A) :
    (halinCounterexampleG.induce Aᶜ).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩ := by
  obtain ⟨u₀, rfl⟩ := hu.1
  obtain ⟨v₀, rfl⟩ := hv.1
  have hpre_card : (halinEmbLeft ⁻¹' A).ncard ≤ 4 := by
    have hinj : (halinEmbLeft '' (halinEmbLeft ⁻¹' A)).ncard = (halinEmbLeft ⁻¹' A).ncard :=
      Set.ncard_image_of_injective _ halinEmbLeft.injective
    have hle := Set.ncard_le_ncard (Set.image_preimage_subset halinEmbLeft A)
    omega
  obtain ⟨p⟩ := antiprismBipyramid_unbreakable_four (m := 9) (r := 2) (by decide) (by decide)
    hpre_card u₀ hu.2 v₀ hv.2
  refine PaperLib.SimpleGraph.reachable_induce_compl_of_embedding_walk halinEmbLeft ?_ p
  intro x y hx hy hxy
  by_cases he : s(x, y) = s(1, 10)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact reachable_one_ten_halinCounterexampleG hA hx hy
    · exact (reachable_one_ten_halinCounterexampleG hA hy hx).symm
  · have hG : (halinCounterexampleG.induce Aᶜ).Adj ⟨halinEmbLeft x, hx⟩ ⟨halinEmbLeft y, hy⟩ :=
      (halinCounterexampleG_adj_iff _ _).mpr
        (Or.inl ⟨x, y, (antiprismH1_adj x y).mpr ⟨hxy, he⟩, rfl, rfl⟩)
    exact hG.reachable

/-- Right `4`-cutset unbreakability: for every `A : Set (Fin 36)` with `A.ncard ≤ 4`, all surviving
vertices of `halinRightVerts \ A` lie in a single connected component of
`halinCounterexampleG.induce Aᶜ`. -/
theorem halinCounterexampleG_right_unbreakable_four {A : Set (Fin 36)} (hA : A.ncard ≤ 4)
    {u : Fin 36} (hu : u ∈ halinRightVerts \ A) {v : Fin 36} (hv : v ∈ halinRightVerts \ A) :
    (halinCounterexampleG.induce Aᶜ).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩ := by
  obtain ⟨u₀, rfl⟩ := hu.1
  obtain ⟨v₀, rfl⟩ := hv.1
  have hpre_card : (halinEmbRight ⁻¹' A).ncard ≤ 4 := by
    have hinj : (halinEmbRight '' (halinEmbRight ⁻¹' A)).ncard = (halinEmbRight ⁻¹' A).ncard :=
      Set.ncard_image_of_injective _ halinEmbRight.injective
    have hle := Set.ncard_le_ncard (Set.image_preimage_subset halinEmbRight A)
    omega
  obtain ⟨p⟩ := antiprismBipyramid_unbreakable_four (m := 6) (r := 3) (by decide) (by decide)
    hpre_card u₀ hu.2 v₀ hv.2
  refine PaperLib.SimpleGraph.reachable_induce_compl_of_embedding_walk halinEmbRight ?_ p
  intro x y hx hy hxy
  by_cases he : s(x, y) = s(1, 7)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact reachable_one_ten_halinCounterexampleG hA hx hy
    · exact (reachable_one_ten_halinCounterexampleG hA hy hx).symm
  · have hG : (halinCounterexampleG.induce Aᶜ).Adj ⟨halinEmbRight x, hx⟩ ⟨halinEmbRight y, hy⟩ :=
      (halinCounterexampleG_adj_iff _ _).mpr
        (Or.inr ⟨x, y, (antiprismH2_adj x y).mpr ⟨hxy, he⟩, rfl, rfl⟩)
    exact hG.reachable

end GluedUnbreakable

end PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation
