/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.LocalIsomorphism

import Mathlib.Tactic.FinCases

/-!
# Digital Cones, Digital Suspensions, and Finite Graph Lattice Embeddings

This module develops reusable digital topology infrastructure for digital cones
(`SimpleGraph.digitalCone`), digital suspensions (`SimpleGraph.digitalSuspension`), functoriality
of both constructions under `SimpleGraph.DigitalContinuous`, connectedness and diameter-`2` bounds,
and the Lupton--Oprea--Scoville lattice embedding of any finite nonempty simple graph on `n`
vertices into `SimpleGraph.digitalGridGraph (n - 1) (n - 1)`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `SimpleGraph.digitalCone`: the digital cone `G.completeJoin (⊥ : SimpleGraph PUnit)` on
  `V ⊕ PUnit`, adjoining an apex adjacent to every vertex of `G`.
* `SimpleGraph.digitalSuspension`: the digital suspension `G.completeJoin (⊥ : SimpleGraph Bool)`
  on `V ⊕ Bool`, adjoining two non-adjacent poles each adjacent to every vertex of `G`.

## Main results

* `SimpleGraph.edist_digitalCone_inr_inl`, `SimpleGraph.edist_digitalCone_le_two`,
  `SimpleGraph.dist_digitalCone_le_two`, `SimpleGraph.connected_digitalCone`: unconditional
  connectedness and diameter-`2` bounds for digital cones.
* `SimpleGraph.DigitalContinuous.digitalConeMap`,
  `SimpleGraph.digitalContinuous_digitalConeMap_iff`: functoriality characterization of cone maps
  `Sum.map f id`.
* `SimpleGraph.edist_digitalSuspension_true_false`,
  `SimpleGraph.dist_digitalSuspension_true_false`, `SimpleGraph.edist_digitalSuspension_le_two`,
  `SimpleGraph.dist_digitalSuspension_le_two`, `SimpleGraph.connected_digitalSuspension`,
  `SimpleGraph.not_connected_digitalSuspension_of_isEmpty`,
  `SimpleGraph.connected_digitalSuspension_iff`: pole separation, diameter-`2` bounds, and
  connectedness characterization for digital suspensions.
* `SimpleGraph.DigitalContinuous.digitalSuspensionMap`,
  `SimpleGraph.digitalContinuous_digitalSuspensionMap_iff`: functoriality characterization of
  suspension maps `Sum.map f id`.
* `SimpleGraph.exists_embedding_digitalGridGraph_card_sub_one`,
  `SimpleGraph.exists_isDigitalIso_induce_digitalGridGraph`: Lupton--Oprea--Scoville lattice
  embedding of every finite nonempty simple graph on `n` vertices as an induced subgraph of
  `SimpleGraph.digitalGridGraph (n - 1) (n - 1)`.

## References

* L. Boxer, *A classical construction for the digital fundamental group*, J. Math. Imaging Vision
  10 (1999), 51--62, doi:10.1023/a:1008370600456.
* L. Boxer, *Homotopy properties of sphere-like digital images*, J. Math. Imaging Vision 24
  (2006), 167--175, doi:10.1007/s10851-005-3619-x.
* G. Lupton, J. Oprea, and N. A. Scoville, *Homotopy theory in digital topology*, Discrete Comput.
  Geom. 67 (2022), 112--165, doi:10.1007/s00454-021-00336-x.
* A. Rosenfeld, *'Continuous' functions on digital pictures*, Pattern Recognit. Lett. 4 (1986),
  177--184, doi:10.1016/0167-8655(86)90017-6.

## Tags

digital topology, digital cone, digital suspension, lattice embedding, simple graph
-/

public section

namespace SimpleGraph

private lemma completeJoin_digitalContinuous_sumMap {V W X Y : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {H₁ : SimpleGraph X} {H₂ : SimpleGraph Y}
    {f : V → W} {g : X → Y} (hf : G₁.DigitalContinuous G₂ f)
    (hg : H₁.DigitalContinuous H₂ g) :
    (G₁.completeJoin H₁).DigitalContinuous (G₂.completeJoin H₂) (Sum.map f g) := by
  intro x y hxy
  rcases x with u | u <;> rcases y with v | v
  · rcases hf ((completeJoin_adj_inl G₁ H₁ u v).mp hxy) with heq | hadj
    · exact Or.inl (congrArg Sum.inl heq)
    · exact Or.inr ((completeJoin_adj_inl G₂ H₂ (f u) (f v)).mpr hadj)
  · exact Or.inr (completeJoin_adj_inl_inr G₂ H₂ (f u) (g v))
  · exact Or.inr (completeJoin_adj_inr_inl G₂ H₂ (g u) (f v))
  · rcases hg ((completeJoin_adj_inr G₁ H₁ u v).mp hxy) with heq | hadj
    · exact Or.inl (congrArg Sum.inr heq)
    · exact Or.inr ((completeJoin_adj_inr G₂ H₂ (g u) (g v)).mpr hadj)

/-! ### 1. Digital Cones -/

section DigitalCone

variable {V : Type*}

/-- The **digital cone** over a simple graph `G : SimpleGraph V`, formed on `V ⊕ PUnit` as the
complete join `G.completeJoin (⊥ : SimpleGraph PUnit)`, attaching a single apex `.inr PUnit.unit`
adjacent to every vertex of `G`. -/
@[expose] def digitalCone (G : SimpleGraph V) : SimpleGraph (V ⊕ PUnit) :=
  G.completeJoin (⊥ : SimpleGraph PUnit)

/-- Decidable adjacency relation on `SimpleGraph.digitalCone`. -/
instance instDecidableRelDigitalConeAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (digitalCone G).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr _, .inr _ => isFalse False.elim

/-- Definitional expansion of `SimpleGraph.digitalCone`. -/
lemma digitalCone_def (G : SimpleGraph V) :
    digitalCone G = G.completeJoin (⊥ : SimpleGraph PUnit) :=
  rfl

/-- Adjacency between two base vertices in `SimpleGraph.digitalCone` coincides with adjacency in
`G`. -/
@[simp, grind =]
lemma digitalCone_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (digitalCone G).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Every base vertex `.inl u` is adjacent to the cone apex `.inr p` in
`SimpleGraph.digitalCone`. -/
@[simp, grind =]
lemma digitalCone_adj_inl_inr (G : SimpleGraph V) (u : V) (p : PUnit) :
    (digitalCone G).Adj (.inl u) (.inr p) ↔ True :=
  Iff.rfl

/-- The cone apex `.inr p` is adjacent to every base vertex `.inl u` in
`SimpleGraph.digitalCone`. -/
@[simp, grind =]
lemma digitalCone_adj_inr_inl (G : SimpleGraph V) (p : PUnit) (u : V) :
    (digitalCone G).Adj (.inr p) (.inl u) ↔ True :=
  Iff.rfl

/-- No apex-to-apex self-loop exists in `SimpleGraph.digitalCone`. -/
lemma digitalCone_adj_inr_inr (G : SimpleGraph V) (p q : PUnit) :
    (digitalCone G).Adj (.inr p) (.inr q) ↔ False :=
  Iff.rfl

/-- Logical characterization of adjacency in `SimpleGraph.digitalCone`. -/
lemma digitalCone_adj_iff (G : SimpleGraph V) (x y : V ⊕ PUnit) :
    (digitalCone G).Adj x y ↔
      match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr _, .inr _ => False := by
  rcases x with u | p <;> rcases y with v | q <;> simp

/-- Every base vertex lies at extended distance `1` from the cone apex `.inr PUnit.unit` in
`SimpleGraph.digitalCone`. -/
lemma edist_digitalCone_inr_inl (G : SimpleGraph V) (x : V) :
    (digitalCone G).edist (.inr PUnit.unit) (.inl x) = 1 := by
  rw [edist_eq_one_iff_adj]
  simp

/-- Every pair of vertices in `SimpleGraph.digitalCone` lies at extended graph distance at most
`2`. -/
theorem edist_digitalCone_le_two (G : SimpleGraph V) (x y : V ⊕ PUnit) :
    (digitalCone G).edist x y ≤ 2 := by
  rcases x with u | p <;> rcases y with v | q
  · exact (Walk.cons ((digitalCone_adj_inl_inr G u PUnit.unit).mpr trivial)
      (Walk.cons ((digitalCone_adj_inr_inl G PUnit.unit v).mpr trivial) Walk.nil)).edist_le
  · rw [edist_eq_one_iff_adj.mpr ((digitalCone_adj_inl_inr G u q).mpr trivial)]
    exact one_le_two
  · rw [edist_eq_one_iff_adj.mpr ((digitalCone_adj_inr_inl G p v).mpr trivial)]
    exact one_le_two
  · have hpq : p = q := Subsingleton.elim p q
    subst hpq
    simp

/-- Every pair of vertices in `SimpleGraph.digitalCone` lies at finite graph distance at most
`2`. -/
theorem dist_digitalCone_le_two (G : SimpleGraph V) (x y : V ⊕ PUnit) :
    (digitalCone G).dist x y ≤ 2 :=
  ENat.toNat_le_of_le_natCast (edist_digitalCone_le_two G x y)

/-- Every digital cone `digitalCone G` is connected, unconditionally on the base vertex type `V`
(even when `V` is empty, `V ⊕ PUnit` retains the apex `.inr PUnit.unit`). -/
theorem connected_digitalCone (G : SimpleGraph V) : (digitalCone G).Connected :=
  { preconnected := fun x y ↦ reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) (edist_digitalCone_le_two G x y))
    nonempty := ⟨.inr PUnit.unit⟩ }

/-- Functoriality of `SimpleGraph.digitalCone`: every digitally continuous map `f : V → W` induces
a digitally continuous map `Sum.map f id` between the corresponding digital cones. -/
theorem DigitalContinuous.digitalConeMap {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (hf : G.DigitalContinuous H f) :
    (digitalCone G).DigitalContinuous (digitalCone H) (Sum.map f id) :=
  completeJoin_digitalContinuous_sumMap hf (digitalContinuous_id (⊥ : SimpleGraph PUnit))

/-- Characterization of digital continuity for cone maps `Sum.map f id`: `Sum.map f id` is
digitally continuous between digital cones if and only if `f` is digitally continuous on the
base graphs. -/
theorem digitalContinuous_digitalConeMap_iff {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} :
    (digitalCone G).DigitalContinuous (digitalCone H) (Sum.map f id) ↔
      G.DigitalContinuous H f := by
  refine ⟨fun h u v huv ↦ ?_, DigitalContinuous.digitalConeMap⟩
  rcases h ((digitalCone_adj_inl_inl G u v).mpr huv) with heq | hadj
  · exact Or.inl (Sum.inl.inj heq)
  · simp only [Sum.map_inl, digitalCone_adj_inl_inl] at hadj
    exact Or.inr hadj

end DigitalCone

/-! ### 2. Digital Suspensions -/

section DigitalSuspension

variable {V : Type*}

/-- The **digital suspension** of a simple graph `G : SimpleGraph V`, formed on `V ⊕ Bool` as the
complete join `G.completeJoin (⊥ : SimpleGraph Bool)`, attaching an upper pole `.inr true` and a
lower pole `.inr false` each adjacent to every vertex of `G` and non-adjacent to one another. -/
@[expose] def digitalSuspension (G : SimpleGraph V) : SimpleGraph (V ⊕ Bool) :=
  G.completeJoin (⊥ : SimpleGraph Bool)

/-- Decidable adjacency relation on `SimpleGraph.digitalSuspension`. -/
instance instDecidableRelDigitalSuspensionAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (digitalSuspension G).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial
  | .inr _, .inr _ => isFalse False.elim

/-- Definitional expansion of `SimpleGraph.digitalSuspension`. -/
lemma digitalSuspension_def (G : SimpleGraph V) :
    digitalSuspension G = G.completeJoin (⊥ : SimpleGraph Bool) :=
  rfl

/-- Adjacency between two base vertices in `SimpleGraph.digitalSuspension` coincides with adjacency
in `G`. -/
@[simp, grind =]
lemma digitalSuspension_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (digitalSuspension G).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

/-- Every base vertex `.inl u` is adjacent to each suspension pole `.inr b` in
`SimpleGraph.digitalSuspension`. -/
@[simp, grind =]
lemma digitalSuspension_adj_inl_inr (G : SimpleGraph V) (u : V) (b : Bool) :
    (digitalSuspension G).Adj (.inl u) (.inr b) ↔ True :=
  Iff.rfl

/-- Each suspension pole `.inr b` is adjacent to every base vertex `.inl u` in
`SimpleGraph.digitalSuspension`. -/
@[simp, grind =]
lemma digitalSuspension_adj_inr_inl (G : SimpleGraph V) (b : Bool) (u : V) :
    (digitalSuspension G).Adj (.inr b) (.inl u) ↔ True :=
  Iff.rfl

/-- No edges join the suspension poles `.inr b₁` and `.inr b₂` directly in
`SimpleGraph.digitalSuspension`. -/
@[simp, grind =]
lemma digitalSuspension_adj_inr_inr (G : SimpleGraph V) (b₁ b₂ : Bool) :
    (digitalSuspension G).Adj (.inr b₁) (.inr b₂) ↔ False :=
  Iff.rfl

/-- Logical characterization of adjacency in `SimpleGraph.digitalSuspension`. -/
lemma digitalSuspension_adj_iff (G : SimpleGraph V) (x y : V ⊕ Bool) :
    (digitalSuspension G).Adj x y ↔
      match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr _, .inr _ => False := by
  rcases x with u | b₁ <;> rcases y with v | b₂ <;> simp

/-- Whenever `V` is nonempty, the upper pole `.inr true` and lower pole `.inr false` lie at
extended distance `2` in `SimpleGraph.digitalSuspension`. -/
theorem edist_digitalSuspension_true_false (G : SimpleGraph V) [Nonempty V] :
    (digitalSuspension G).edist (.inr true) (.inr false) = 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine edist_eq_two_iff.mpr ⟨by simp, by simp, ⟨.inl v₀, ?_⟩⟩
  rw [mem_commonNeighbors]
  simp

/-- Whenever `V` is nonempty, the upper pole `.inr true` and lower pole `.inr false` lie at
graph distance `2` in `SimpleGraph.digitalSuspension`. -/
theorem dist_digitalSuspension_true_false (G : SimpleGraph V) [Nonempty V] :
    (digitalSuspension G).dist (.inr true) (.inr false) = 2 := by
  rw [dist, edist_digitalSuspension_true_false]
  rfl

/-- Whenever `V` is nonempty, every pair of vertices in `SimpleGraph.digitalSuspension` lies at
extended graph distance at most `2`. -/
theorem edist_digitalSuspension_le_two (G : SimpleGraph V) [Nonempty V] (a b : V ⊕ Bool) :
    (digitalSuspension G).edist a b ≤ 2 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rcases a with u | b₁ <;> rcases b with v | b₂
  · exact (Walk.cons ((digitalSuspension_adj_inl_inr G u true).mpr trivial)
      (Walk.cons ((digitalSuspension_adj_inr_inl G true v).mpr trivial) Walk.nil)).edist_le
  · rw [edist_eq_one_iff_adj.mpr ((digitalSuspension_adj_inl_inr G u b₂).mpr trivial)]
    exact one_le_two
  · rw [edist_eq_one_iff_adj.mpr ((digitalSuspension_adj_inr_inl G b₁ v).mpr trivial)]
    exact one_le_two
  · exact (Walk.cons ((digitalSuspension_adj_inr_inl G b₁ v₀).mpr trivial)
      (Walk.cons ((digitalSuspension_adj_inl_inr G v₀ b₂).mpr trivial) Walk.nil)).edist_le

/-- Whenever `V` is nonempty, every pair of vertices in `SimpleGraph.digitalSuspension` lies at
finite graph distance at most `2`. -/
theorem dist_digitalSuspension_le_two (G : SimpleGraph V) [Nonempty V] (a b : V ⊕ Bool) :
    (digitalSuspension G).dist a b ≤ 2 :=
  ENat.toNat_le_of_le_natCast (edist_digitalSuspension_le_two G a b)

/-- Whenever `V` is nonempty, the digital suspension `digitalSuspension G` is connected. -/
theorem connected_digitalSuspension (G : SimpleGraph V) [Nonempty V] :
    (digitalSuspension G).Connected :=
  { preconnected := fun a b ↦ reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) (edist_digitalSuspension_le_two G a b))
    nonempty := ⟨.inr true⟩ }

/-- When `V` is empty, `digitalSuspension G` has two isolated poles `.inr true` and `.inr false`
and is therefore not connected. -/
theorem not_connected_digitalSuspension_of_isEmpty (G : SimpleGraph V) [IsEmpty V] :
    ¬ (digitalSuspension G).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn (.inr true) (.inr false)
  cases w with
  | @cons _ z _ hadj _ =>
    rcases z with v | _
    · exact isEmptyElim v
    · simp at hadj

/-- The digital suspension `digitalSuspension G` is connected if and only if the base vertex type
`V` is nonempty. -/
theorem connected_digitalSuspension_iff (G : SimpleGraph V) :
    (digitalSuspension G).Connected ↔ Nonempty V := by
  constructor
  · intro hconn
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    exact not_connected_digitalSuspension_of_isEmpty G hconn
  · intro hne
    exact connected_digitalSuspension G

/-- Functoriality of `SimpleGraph.digitalSuspension`: every digitally continuous map `f : V → W`
induces a digitally continuous map `Sum.map f id` between the corresponding digital
suspensions. -/
theorem DigitalContinuous.digitalSuspensionMap {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} (hf : G.DigitalContinuous H f) :
    (digitalSuspension G).DigitalContinuous (digitalSuspension H) (Sum.map f id) :=
  completeJoin_digitalContinuous_sumMap hf (digitalContinuous_id (⊥ : SimpleGraph Bool))

/-- Characterization of digital continuity for suspension maps `Sum.map f id`: `Sum.map f id` is
digitally continuous between digital suspensions if and only if `f` is digitally continuous on
the base graphs. -/
theorem digitalContinuous_digitalSuspensionMap_iff {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} :
    (digitalSuspension G).DigitalContinuous (digitalSuspension H) (Sum.map f id) ↔
      G.DigitalContinuous H f := by
  refine ⟨fun h u v huv ↦ ?_, DigitalContinuous.digitalSuspensionMap⟩
  rcases h ((digitalSuspension_adj_inl_inl G u v).mpr huv) with heq | hadj
  · exact Or.inl (Sum.inl.inj heq)
  · simp only [Sum.map_inl, digitalSuspension_adj_inl_inl] at hadj
    exact Or.inr hadj

end DigitalSuspension

/-! ### 3. Lupton--Oprea--Scoville Finite Graph Lattice Embedding -/

section LatticeEmbedding

private def losEmbedMap {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V)) (x : V) (i : Fin (Fintype.card V - 1)) : ℤ :=
  if (e x).val = i.val then 0
  else if (e x).val < i.val then 1
  else if G.Adj (e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩) x then 1 else 2

private lemma losEmbedMap_symm_eq {V : Type*} [Fintype V] {e : V ≃ Fin (Fintype.card V)}
    {x : V} {i : Fin (Fintype.card V - 1)} (hxi : (e x).val = i.val) :
    e.symm ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ = x := by
  have hfin : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : Fin (Fintype.card V)) =
      e x := Fin.ext hxi.symm
  rw [hfin, e.symm_apply_apply]

private lemma losEmbedMap_ne_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : V ≃ Fin (Fintype.card V)} {x y : V}
    (hlt : (e x).val < (e y).val) :
    losEmbedMap G e x ≠ losEmbedMap G e y := by
  let i₀ : Fin (Fintype.card V - 1) := ⟨(e x).val, by have := (e y).isLt; omega⟩
  intro heq
  have hval := congrFun heq i₀
  have hx0 : losEmbedMap G e x i₀ = 0 := by simp [losEmbedMap, i₀]
  have hy_ne : (e y).val ≠ i₀.val := by simp [i₀]; omega
  have hy_nlt : ¬ (e y).val < i₀.val := by simp [i₀]; omega
  rw [hx0] at hval
  simp only [losEmbedMap, hy_ne, ↓reduceIte, hy_nlt] at hval
  split_ifs at hval <;> omega

private lemma intLInfDist_losEmbedMap_le_one_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : V ≃ Fin (Fintype.card V)} {x y : V}
    (hlt : (e x).val < (e y).val) (hadj : G.Adj x y) :
    Combinatorics.Grid.intLInfDist (losEmbedMap G e x) (losEmbedMap G e y) ≤ 1 := by
  rw [Combinatorics.Grid.intLInfDist_le_iff]
  intro i
  simp only [losEmbedMap]
  by_cases hxi : (e x).val = i.val
  · have hy_ne : (e y).val ≠ i.val := by omega
    have hy_nlt : ¬ (e y).val < i.val := by omega
    have hsymm := losEmbedMap_symm_eq (e := e) hxi
    simp [hxi, hy_ne, hy_nlt, hsymm, hadj]
  · split_ifs <;> omega

private lemma adj_of_intLInfDist_losEmbedMap_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : V ≃ Fin (Fintype.card V)} {x y : V}
    (hlt : (e x).val < (e y).val)
    (hinf : Combinatorics.Grid.intLInfDist (losEmbedMap G e x) (losEmbedMap G e y) ≤ 1) :
    G.Adj x y := by
  let i₀ : Fin (Fintype.card V - 1) := ⟨(e x).val, by have := (e y).isLt; omega⟩
  have hi := (Combinatorics.Grid.intLInfDist_le_iff.mp hinf) i₀
  have hx0 : losEmbedMap G e x i₀ = 0 := by simp [losEmbedMap, i₀]
  have hy_ne : (e y).val ≠ i₀.val := by simp [i₀]; omega
  have hy_nlt : ¬ (e y).val < i₀.val := by simp [i₀]; omega
  have hsymm := losEmbedMap_symm_eq (e := e) (x := x) (i := i₀) rfl
  rw [hx0] at hi
  simp only [losEmbedMap, hy_ne, ↓reduceIte, hy_nlt, hsymm] at hi
  by_contra hnadj
  simp [hnadj] at hi

/-- **Lupton--Oprea--Scoville lattice embedding theorem**: every finite nonempty simple graph `G`
on `n = Fintype.card V` vertices admits an induced graph embedding into the `(n - 1)`-dimensional
digital grid graph `digitalGridGraph (n - 1) (n - 1)` on `ℤ^(n - 1)`. -/
theorem exists_embedding_digitalGridGraph_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Nonempty (G ↪g digitalGridGraph (Fintype.card V - 1) (Fintype.card V - 1)) := by
  classical
  -- Step 1: Handle singleton graphs (`n = 1`) via the unique constant map into `ℤ^0`.
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := V)) with h1 | _
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨⟨⟨fun _ _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩, fun {x y} ↦ ?_⟩⟩
    simp [Subsingleton.elim x y]
  -- Step 2: For `n ≥ 2`, build the Lupton--Oprea--Scoville coordinate map and check injectivity.
  · let n := Fintype.card V
    let e : V ≃ Fin n := Fintype.equivFin V
    let φ := losEmbedMap G e
    have hinj : Function.Injective φ := by
      intro x y heq
      by_contra hxy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (e.injective.ne hxy)) with hlt | hlt
      · exact losEmbedMap_ne_of_lt hlt heq
      · exact losEmbedMap_ne_of_lt hlt heq.symm
    -- Step 3: Verify induced adjacency preservation via `ℓ_∞` and `ℓ_1` bounds on `ℤ^(n - 1)`.
    refine ⟨⟨⟨φ, hinj⟩, fun {x y} ↦ ?_⟩⟩
    constructor
    · rintro ⟨hne, hinf, _⟩
      have hxy : x ≠ y := fun h ↦ hne (congrArg φ h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (e.injective.ne hxy)) with hlt | hlt
      · exact adj_of_intLInfDist_losEmbedMap_le_one hlt hinf
      · rw [Combinatorics.Grid.intLInfDist_comm] at hinf
        exact (adj_of_intLInfDist_losEmbedMap_le_one hlt hinf).symm
    · intro hadj
      have hxy : x ≠ y := hadj.ne
      have hinf : Combinatorics.Grid.intLInfDist (φ x) (φ y) ≤ 1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (e.injective.ne hxy)) with hlt | hlt
        · exact intLInfDist_losEmbedMap_le_one_of_adj hlt hadj
        · rw [Combinatorics.Grid.intLInfDist_comm]
          exact intLInfDist_losEmbedMap_le_one_of_adj hlt hadj.symm
      have hl1 : Combinatorics.Grid.intL1Dist (φ x) (φ y) ≤ n - 1 :=
        (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist (φ x) (φ y)).trans
          (by simpa using Nat.mul_le_mul_left (n - 1) hinf)
      exact ⟨hinj.ne hxy, hinf, hl1⟩

/-- Every finite nonempty simple graph `G` on `n = Fintype.card V` vertices is digitally
isomorphic to an induced subgraph of `digitalGridGraph (n - 1) (n - 1)` on a subset
`S ⊆ (Fin (n - 1) → ℤ)`. -/
theorem exists_isDigitalIso_induce_digitalGridGraph {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Set (Fin (Fintype.card V - 1) → ℤ), ∃ h : V → S,
      PaperLib.SimpleGraph.Digital.IsDigitalIso G
        ((digitalGridGraph (Fintype.card V - 1) (Fintype.card V - 1)).induce S) h := by
  obtain ⟨emb⟩ := exists_embedding_digitalGridGraph_card_sub_one G
  refine ⟨Set.range emb, fun x ↦ ⟨emb x, Set.mem_range_self x⟩, ?_⟩
  rw [PaperLib.SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  refine ⟨⟨fun x y hxy ↦ emb.injective (congrArg Subtype.val hxy), ?_⟩, fun x y ↦ ?_⟩
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  · exact emb.map_rel_iff.symm

end LatticeEmbedding

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive boundary witness: the digital cone over the empty graph `(⊥ : SimpleGraph Empty)` is
connected because it contains the cone apex `.inr PUnit.unit`. -/
theorem connected_digitalCone_empty : (digitalCone (⊥ : SimpleGraph Empty)).Connected :=
  connected_digitalCone _

/-- Negative boundary witness: the digital suspension of the empty graph `(⊥ : SimpleGraph Empty)`
is not connected, demonstrating sharpness of `[Nonempty V]` in
`SimpleGraph.connected_digitalSuspension`. -/
theorem not_connected_digitalSuspension_empty :
    ¬ (digitalSuspension (⊥ : SimpleGraph Empty)).Connected :=
  not_connected_digitalSuspension_of_isEmpty _

/-- Sharpness witness for `SimpleGraph.edist_digitalCone_le_two`: the two vertices of the edgeless
graph on `Fin 2` become joined at exact extended distance `2` inside
`digitalCone (⊥ : SimpleGraph (Fin 2))`. -/
theorem edist_digitalCone_bot_fin_two :
    (digitalCone (⊥ : SimpleGraph (Fin 2))).edist (.inl 0) (.inl 1) = 2 := by
  refine edist_eq_two_iff.mpr ⟨by simp, by simp, ⟨.inr PUnit.unit, ?_⟩⟩
  rw [mem_commonNeighbors]
  simp

/-- Positive witness on `cycleGraph 4`: `digitalSuspension (cycleGraph 4)` is connected. -/
theorem connected_digitalSuspension_cycleGraph_four :
    (digitalSuspension (cycleGraph 4)).Connected :=
  connected_digitalSuspension _

/-- Sharpness witness for `SimpleGraph.edist_digitalSuspension_le_two`: the poles `.inr true` and
`.inr false` of `digitalSuspension (cycleGraph 4)` lie at exact extended distance `2`. -/
theorem edist_digitalSuspension_cycleGraph_four_poles :
    (digitalSuspension (cycleGraph 4)).edist (.inr true) (.inr false) = 2 :=
  edist_digitalSuspension_true_false _

/-- Positive non-homomorphism cone-map witness: collapsing `{1, 2}` to `1` induces a digitally
continuous map `digitalCone (pathGraph 3) → digitalCone (pathGraph 2)` while collapsing an edge. -/
theorem digitalContinuous_digitalCone_pathGraph_three_to_two :
    (digitalCone (pathGraph 3)).DigitalContinuous (digitalCone (pathGraph 2))
      (Sum.map (fun i : Fin 3 ↦ if i.val = 0 then (0 : Fin 2) else 1) id) := by
  refine DigitalContinuous.digitalConeMap fun x y hxy ↦ ?_
  rw [pathGraph_adj] at hxy
  fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]

/-- Negative functoriality witness: a discontinuous map `pathGraph 3 → Fin 3` fails to induce a
digitally continuous map between digital cones. -/
theorem not_digitalContinuous_digitalCone_pathGraph_three :
    ¬ (digitalCone (pathGraph 3)).DigitalContinuous (digitalCone (pathGraph 3))
        (Sum.map (fun i : Fin 3 ↦ if i.val = 1 then (2 : Fin 3) else 0) id) := by
  intro h
  have hbase := digitalContinuous_digitalConeMap_iff.mp h
  have hadj01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
  rcases hbase hadj01 with heq | hadj
  · revert heq; decide
  · rw [pathGraph_adj] at hadj
    revert hadj; decide

/-- Positive Lupton--Oprea--Scoville embedding witness: `cycleGraph 4` embeds as an induced subgraph
of `digitalGridGraph 3 3` on `ℤ³`. -/
theorem exists_embedding_cycleGraph_four_digitalGridGraph :
    Nonempty (cycleGraph 4 ↪g digitalGridGraph 3 3) :=
  exists_embedding_digitalGridGraph_card_sub_one (cycleGraph 4)

/-- Positive Lupton--Oprea--Scoville digital-isomorphism witness: `pathGraph 3` is digitally
isomorphic to an induced subgraph of `digitalGridGraph 2 2` on `ℤ²`. -/
theorem exists_isDigitalIso_pathGraph_three_digitalGridGraph :
    ∃ S : Set (Fin 2 → ℤ), ∃ h : Fin 3 → S,
      PaperLib.SimpleGraph.Digital.IsDigitalIso (pathGraph 3) ((digitalGridGraph 2 2).induce S) h :=
  exists_isDigitalIso_induce_digitalGridGraph (pathGraph 3)

end Witnesses

end SimpleGraph
