module

public import PaperLib.Combinatorics.Digraph.Boundary

import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Dirac–Menger Exterior-Boundary Characterization for Finite Digraphs

This module establishes the Dirac–Menger exterior-boundary characterization of pairwise
vertex-disjoint directed paths on finite digraphs (`Digraph V`, permitting self-loops) directly on
canonical `TauCeti.ArrowWalk`s, reducing strong duality to `TauCeti`'s set-to-set Menger theorem
(`TauCeti.forall_exists_reachableAvoiding_iff_exists_paths`) on the induced subdigraph
`D.induce ({x, y}ᶜ : Set V)`.

Given a digraph `D` on a finite vertex type `V`, vertices `x y : V` with `¬ D.Adj x y`, and
`k : ℕ`, every vertex subset `X` containing `x` whose out-image avoids `y` has exterior boundary
`D.extBoundary X` of cardinality at least `k` if and only if there exist `k` pairwise
vertex-disjoint directed paths from `D.outNeighborSet x` to `D.inNeighborSet y` — and,
equivalently, `k` such paths with endpoints in `D.outNeighborSet x \ {x}` and
`D.inNeighborSet y \ {y}` whose vertices all avoid `{x, y}`.

## Main declarations

- `Digraph.exists_disjoint_paths_avoiding_of_forall_le_ncard_extBoundary`
- `Digraph.forall_le_ncard_extBoundary_iff_exists_disjoint_paths_avoiding`
- `Digraph.forall_le_ncard_extBoundary_iff_exists_disjoint_paths`
- `Digraph.exists_disjoint_paths_of_forall_le_ncard_extBoundary`
- `Digraph.exists_fin_four_dirac_menger_sharpness_witness`
-/

@[expose] public section

open Finset

namespace Digraph

section DiracMenger
variable {V : Type*}

/-- Any directed walk from an out-neighbor of `x` to an in-neighbor of `y` visits at least one
vertex in `D.extBoundary X` whenever `x ∈ X` and `y ∉ D.outImage X`. -/
private theorem exists_mem_vertices_extBoundary_of_walk {D : Digraph V} {x y : V} {X : Set V}
    (hx : x ∈ X) (hy : y ∉ D.outImage X) {a b : V} (ha : a ∈ D.outNeighborSet x)
    (hb : b ∈ D.inNeighborSet y) (p : TauCeti.ArrowWalk D.AdjHom a b) :
    ∃ z ∈ p.vertices, z ∈ D.extBoundary X := by
  by_cases haX : a ∈ X
  · have hbX : b ∉ X := fun hbX ↦ hy ⟨b, hbX, hb⟩
    obtain ⟨u, v, e, he, huX, hvX⟩ := p.exists_mem_arrows_source_mem_target_notMem haX hbX
    refine ⟨v, ?_, ⟨u, huX, e.down⟩, hvX⟩
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) he)
  · refine ⟨a, ?_, ⟨x, hx, ha⟩, haX⟩
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_self

/-- Weak duality for the Dirac–Menger exterior-boundary condition: `k` pairwise vertex-disjoint
walks from `D.outNeighborSet x` to `D.inNeighborSet y` force `k ≤ (D.extBoundary X).ncard` for
every `X` with `x ∈ X` and `y ∉ D.outImage X`. -/
private theorem forall_le_ncard_extBoundary_of_disjoint_walks [Finite V] {D : Digraph V}
    {x y : V} {k : ℕ} {a b : Fin k → V} {P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)}
    (ha : ∀ i, a i ∈ D.outNeighborSet x) (hb : ∀ i, b i ∈ D.inNeighborSet y)
    (hdisj : Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) :
    ∀ X : Set V, x ∈ X → y ∉ D.outImage X → k ≤ (D.extBoundary X).ncard := by
  intro X hx hy
  choose f hfV hfB using fun i ↦ exists_mem_vertices_extBoundary_of_walk hx hy (ha i) (hb i) (P i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hdisj hne (hfV i) (hij ▸ hfV j)
  calc
    k = (Set.univ : Set (Fin k)).ncard := by simp
    _ = (f '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hinj).symm
    _ ≤ (D.extBoundary X).ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨i, -, rfl⟩; exact hfB i) (Set.toFinite _)

/-- **Dirac–Menger exterior-boundary theorem (avoiding-pair extraction)**: in a digraph `D` on a
finite vertex type `V` with `¬ D.Adj x y`, if every set `X` containing `x` whose out-image avoids
`y` satisfies `k ≤ (D.extBoundary X).ncard`, then there exist `k` pairwise vertex-disjoint directed
paths from `D.outNeighborSet x \ {x}` to `D.inNeighborSet y \ {y}` avoiding both `x` and `y`. -/
theorem exists_disjoint_paths_avoiding_of_forall_le_ncard_extBoundary [Finite V]
    (D : Digraph V) {x y : V} (hxy : ¬ D.Adj x y) {k : ℕ}
    (h : ∀ X : Set V, x ∈ X → y ∉ D.outImage X → k ≤ (D.extBoundary X).ncard) :
    ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ D.outNeighborSet x \ {x}) ∧
      (∀ i, b i ∈ D.inNeighborSet y \ {y}) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ z ∈ (P i).vertices, z ≠ x ∧ z ≠ y) ∧
      Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices := by
  classical
  cases nonempty_fintype V
  let U : Set V := ({x, y} : Set V)ᶜ
  let D' : Digraph U := D.induce U
  let A : Finset U := Finset.univ.filter fun v ↦ D.Adj x v.1
  let B : Finset U := Finset.univ.filter fun v ↦ D.Adj v.1 y
  have hsep : ∀ S : Finset U, #S < k →
      ∃ a ∈ A, ∃ b ∈ B, TauCeti.ReachableAvoiding D'.AdjHom (S : Set U) a b := by
    intro S hSk
    by_contra hno
    push Not at hno
    let X : Set V := insert x
      {z : V | ∃ hz : z ∈ U, ∃ a ∈ A, TauCeti.ReachableAvoiding D'.AdjHom (S : Set U) a ⟨z, hz⟩}
    have hxX : x ∈ X := Set.mem_insert x _
    have hyOut : y ∉ D.outImage X := by
      rintro ⟨u, huX, huy⟩
      rcases huX with rfl | ⟨huU, a, haA, hreach⟩
      · exact hxy huy
      · exact hno a haA ⟨u, huU⟩ (by simp [B, huy]) hreach
    have hsub : D.extBoundary X ⊆ Subtype.val '' (S : Set U) := by
      rintro w ⟨⟨u, huX, huw⟩, hwX⟩
      have hwx : w ≠ x := fun heq ↦ hwX (heq ▸ hxX)
      have hwy : w ≠ y := fun heq ↦ hyOut ⟨u, huX, heq ▸ huw⟩
      have hwU : w ∈ U := by
        simp only [U, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hwx, hwy⟩
      refine ⟨⟨w, hwU⟩, ?_, rfl⟩
      by_contra hwS
      apply hwX
      refine Set.mem_insert_of_mem x ⟨hwU, ?_⟩
      rcases huX with rfl | ⟨huU, a, haA, hreach⟩
      · exact ⟨⟨w, hwU⟩, by simp [A, huw], TauCeti.ReachableAvoiding.refl hwS⟩
      · exact ⟨a, haA, hreach.tail ⟨induce_adj.mpr huw⟩ hwS⟩
    have hle : (D.extBoundary X).ncard ≤ #S := by
      calc
        (D.extBoundary X).ncard ≤ (Subtype.val '' (S : Set U)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = (S : Set U).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
        _ = #S := Set.ncard_coe_finset S
    exact (h X hxX hyOut).not_gt (hle.trans_lt hSk)
  obtain ⟨a', b', P', ha', hb', hP', _, hdisj'⟩ :=
    (TauCeti.forall_exists_reachableAvoiding_iff_exists_paths (Q := D'.AdjHom) A B k).mp hsep
  let ι : D'.Hom D := ⟨Subtype.val, fun hadj ↦ induce_adj.mp hadj⟩
  refine ⟨fun i ↦ (a' i).1, fun i ↦ (b' i).1, fun i ↦ ι.mapArrowWalk (P' i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmem := (Finset.mem_filter.mp (ha' i)).2
    have hnot : (a' i).1 ∉ ({x, y} : Set V) := (a' i).2
    exact ⟨hmem, fun heq ↦ hnot (.inl (Set.mem_singleton_iff.mp heq))⟩
  · intro i
    have hmem := (Finset.mem_filter.mp (hb' i)).2
    have hnot : (b' i).1 ∉ ({x, y} : Set V) := (b' i).2
    exact ⟨hmem, fun heq ↦ hnot (.inr (Set.mem_singleton_iff.mp heq))⟩
  · intro i
    rw [TauCeti.ArrowWalk.isPath_def, Hom.vertices_mapArrowWalk]
    exact ((TauCeti.ArrowWalk.isPath_def _).mp (hP' i)).map Subtype.val_injective
  · intro i z hz
    rw [Hom.vertices_mapArrowWalk, List.mem_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    have hnot : u.1 ∉ ({x, y} : Set V) := u.2
    exact ⟨fun heq ↦ hnot (.inl heq), fun heq ↦ hnot (.inr heq)⟩
  · intro i j hij z hzi hzj
    rw [Hom.vertices_mapArrowWalk, List.mem_map] at hzi hzj
    obtain ⟨u, hu, rfl⟩ := hzi
    obtain ⟨v, hv, hvu⟩ := hzj
    exact hdisj' hij hu ((Subtype.ext hvu.symm) ▸ hv)

/-- **Dirac–Menger exterior-boundary characterization (avoiding-pair form)**: in a digraph `D` on a
finite vertex type `V` with `¬ D.Adj x y`, every set `X` containing `x` whose out-image avoids `y`
satisfies `k ≤ (D.extBoundary X).ncard` if and only if there exist `k` pairwise vertex-disjoint
directed paths from `D.outNeighborSet x \ {x}` to `D.inNeighborSet y \ {y}` avoiding both `x` and
`y`. -/
theorem forall_le_ncard_extBoundary_iff_exists_disjoint_paths_avoiding [Finite V]
    (D : Digraph V) {x y : V} (hxy : ¬ D.Adj x y) (k : ℕ) :
    (∀ X : Set V, x ∈ X → y ∉ D.outImage X → k ≤ (D.extBoundary X).ncard) ↔
      ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ D.outNeighborSet x \ {x}) ∧
        (∀ i, b i ∈ D.inNeighborSet y \ {y}) ∧
        (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ z ∈ (P i).vertices, z ≠ x ∧ z ≠ y) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices :=
  ⟨D.exists_disjoint_paths_avoiding_of_forall_le_ncard_extBoundary hxy,
    fun ⟨_, _, _, ha, hb, _, _, hdisj⟩ ↦
      forall_le_ncard_extBoundary_of_disjoint_walks (fun i ↦ (ha i).1) (fun i ↦ (hb i).1) hdisj⟩

/-- **Dirac–Menger exterior-boundary characterization (direct form)**: in a digraph `D` on a finite
vertex type `V` with `¬ D.Adj x y`, every set `X` containing `x` whose out-image avoids `y`
satisfies `k ≤ (D.extBoundary X).ncard` if and only if there exist `k` pairwise vertex-disjoint
directed paths from `D.outNeighborSet x` to `D.inNeighborSet y`. -/
theorem forall_le_ncard_extBoundary_iff_exists_disjoint_paths [Finite V]
    (D : Digraph V) {x y : V} (hxy : ¬ D.Adj x y) (k : ℕ) :
    (∀ X : Set V, x ∈ X → y ∉ D.outImage X → k ≤ (D.extBoundary X).ncard) ↔
      ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ D.outNeighborSet x) ∧
        (∀ i, b i ∈ D.inNeighborSet y) ∧
        (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices :=
  ⟨fun h ↦
    let ⟨a, b, P, ha, hb, hP, _, hdisj⟩ :=
      D.exists_disjoint_paths_avoiding_of_forall_le_ncard_extBoundary hxy h
    ⟨a, b, P, fun i ↦ (ha i).1, fun i ↦ (hb i).1, hP, hdisj⟩,
    fun ⟨_, _, _, ha, hb, _, hdisj⟩ ↦
      forall_le_ncard_extBoundary_of_disjoint_walks ha hb hdisj⟩

/-- **Dirac–Menger exterior-boundary theorem (direct extraction)**: in a digraph `D` on a finite
vertex type `V` with `¬ D.Adj x y`, if every set `X` containing `x` whose out-image avoids `y`
satisfies `k ≤ (D.extBoundary X).ncard`, then there exist `k` pairwise vertex-disjoint directed
paths from `D.outNeighborSet x` to `D.inNeighborSet y`. -/
theorem exists_disjoint_paths_of_forall_le_ncard_extBoundary [Finite V]
    (D : Digraph V) {x y : V} (hxy : ¬ D.Adj x y) {k : ℕ}
    (h : ∀ X : Set V, x ∈ X → y ∉ D.outImage X → k ≤ (D.extBoundary X).ncard) :
    ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ D.outNeighborSet x) ∧
      (∀ i, b i ∈ D.inNeighborSet y) ∧
      (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices :=
  (D.forall_le_ncard_extBoundary_iff_exists_disjoint_paths hxy k).mp h

/-- Non-vacuity and sharpness witness on `Fin 4`: in the diamond digraph `0 → 1 → 3`, `0 → 2 → 3`,
`¬ D.Adj 0 3`, the exterior-boundary condition and existence of avoiding disjoint paths hold for
`k = 2` and both sides fail for `k = 3` (since `(D.extBoundary {0}).ncard = 2`). -/
theorem exists_fin_four_dirac_menger_sharpness_witness :
    ∃ D : Digraph (Fin 4), ¬ D.Adj 0 3 ∧
      (∀ X : Set (Fin 4), 0 ∈ X → 3 ∉ D.outImage X → 2 ≤ (D.extBoundary X).ncard) ∧
      (∃ (a b : Fin 2 → Fin 4) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ D.outNeighborSet 0 \ {0}) ∧
        (∀ i, b i ∈ D.inNeighborSet 3 \ {3}) ∧
        (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ z ∈ (P i).vertices, z ≠ 0 ∧ z ≠ 3) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) ∧
      ¬ (∀ X : Set (Fin 4), 0 ∈ X → 3 ∉ D.outImage X → 3 ≤ (D.extBoundary X).ncard) ∧
      ¬ (∃ (a b : Fin 3 → Fin 4) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ D.outNeighborSet 0) ∧
        (∀ i, b i ∈ D.inNeighborSet 3) ∧
        (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩
  have h03 : ¬ D.Adj 0 3 := by decide
  have hpaths2 :
      ∃ (a b : Fin 2 → Fin 4) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ D.outNeighborSet 0 \ {0}) ∧
        (∀ i, b i ∈ D.inNeighborSet 3 \ {3}) ∧
        (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ z ∈ (P i).vertices, z ≠ 0 ∧ z ≠ 3) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices := by
    let f : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
    refine ⟨f, f, fun i ↦ TauCeti.ArrowWalk.nil (f i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [D, f]
    · intro i; fin_cases i <;> simp [D, f]
    · intro i; exact TauCeti.ArrowWalk.isPath_nil (f i)
    · intro i z hz
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
      subst hz
      fin_cases i <;> exact ⟨by decide, by decide⟩
    · intro i j hij z hzi hzj
      rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hzi hzj
      have heq : f i = f j := hzi.symm.trans hzj
      fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbd2 : ∀ X : Set (Fin 4), 0 ∈ X → 3 ∉ D.outImage X → 2 ≤ (D.extBoundary X).ncard :=
    (D.forall_le_ncard_extBoundary_iff_exists_disjoint_paths_avoiding h03 2).mpr hpaths2
  have hnotbd3 : ¬ (∀ X : Set (Fin 4), 0 ∈ X → 3 ∉ D.outImage X → 3 ≤ (D.extBoundary X).ncard) := by
    intro h3
    have h0 : (0 : Fin 4) ∈ ({0} : Set (Fin 4)) := Set.mem_singleton 0
    have h3out : (3 : Fin 4) ∉ D.outImage {0} := by
      simpa [outImage_singleton] using h03
    have hcard : (D.extBoundary {0}).ncard = 2 := by
      have heq : D.extBoundary {0} = ({1, 2} : Set (Fin 4)) := by
        ext w
        simp only [mem_extBoundary_iff, outImage_singleton, mem_outNeighborSet_iff,
          Set.mem_singleton_iff, Set.mem_insert_iff]
        fin_cases w <;> decide
      rw [heq, Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2)]
    have hle := h3 {0} h0 h3out
    omega
  refine ⟨D, h03, hbd2, hpaths2, hnotbd3, fun hpaths3 ↦
    hnotbd3 ((D.forall_le_ncard_extBoundary_iff_exists_disjoint_paths h03 3).mpr hpaths3)⟩

end DiracMenger

end Digraph
