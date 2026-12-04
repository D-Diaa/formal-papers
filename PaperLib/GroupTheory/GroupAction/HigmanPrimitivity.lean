/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian

/-!
# Orbital Digraphs, Stabilizer Suborbits, and Higman's Primitivity Criterion

This module develops the orbital digraph theory of transitive group actions (`MulAction G X`) and
proves **Higman's Primitivity Theorem** characterizing primitive group actions via connectivity of
nondiagonal orbital graphs and strong connectivity of finite nondiagonal orbital digraphs. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MulAction.orbitProdEquivStabilizerOrbits`: canonical bijection between `G`-orbitals on
  `X × X` and `(MulAction.stabilizer G x)`-orbits on `X` when `[IsPretransitive G X]`.
- `PaperLib.MulAction.orbitalDigraph`: orbital digraph on `X` with arcs given by the `G`-orbit of
  a pair `p : X × X`.
- `PaperLib.MulAction.orbitalDigraphIso`: digraph automorphism of `orbitalDigraph G p` induced by
  any `g : G`.
- `PaperLib.MulAction.antipodalPermFinFour`: dihedral subgroup of `Equiv.Perm (Fin 4)` commuting
  with the antipodal shift `x ↦ x + 2`.

## Main results

- `PaperLib.Digraph.IsBalanced.isStronglyConnected_iff_preconnected`,
  `PaperLib.Digraph.IsBalanced.isStronglyConnected_iff_connected`: on a finite balanced digraph
  `D`, strong connectivity is equivalent to weak connectivity of `D.toSimpleGraphInclusive`.
- `PaperLib.MulAction.card_orbitProd_eq_card_stabilizerOrbits`: equality of cardinalities between
  `G`-orbitals on `X × X` and point-stabilizer suborbits on `X`.
- `PaperLib.MulAction.isBalanced_orbitalDigraph`: on `[Fintype X] [IsPretransitive G X]`, every
  orbital digraph is degree-balanced (`Digraph.IsBalanced`).
- `PaperLib.MulAction.isBlock_reachable_orbitalDigraph`: connected components of the inclusive
  underlying simple graph of any orbital digraph are blocks of imprimitivity.
- `PaperLib.MulAction.isPreprimitive_iff_forall_ne_orbitalDigraph_preconnected`,
  `PaperLib.MulAction.isPreprimitive_iff_forall_ne_orbitalDigraph_connected`: Higman's undirected
  criterion characterizing `IsPreprimitive G X` for arbitrary transitive actions (finite or
  infinite).
- `PaperLib.MulAction.isPreprimitive_iff_forall_ne_orbitalDigraph_isStronglyConnected`: Higman's
  directed criterion on `[Finite X]`, characterizing `IsPreprimitive G X` via strong connectivity
  of every nondiagonal orbital digraph.

## References

- D. G. Higman, *Intersection matrices for finite permutation groups*, J. Algebra **6** (1967),
  22–42, doi:10.1016/0021-8693(67)90011-7.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer-Verlag, New York, 1996, ISBN 9780387945996.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 9780127496504.

## Tags

group action, primitive permutation group, orbital digraph, suborbit, Higman's criterion
-/

public section

open scoped Pointwise
open Relation

namespace PaperLib.Digraph

open _root_.Digraph

/-- On a balanced finite digraph, strong connectivity is equivalent to preconnectivity of the
inclusive underlying simple graph. -/
theorem IsBalanced.isStronglyConnected_iff_preconnected {V : Type*} [Fintype V]
    {D : _root_.Digraph V} (hD : D.IsBalanced) :
    D.IsStronglyConnected ↔ D.toSimpleGraphInclusive.Preconnected := by
  simp only [isStronglyConnected_iff_forall_reflTransGen, hD.reflTransGen_iff_reachable]
  rfl

/-- On a balanced finite digraph over a nonempty vertex type, strong connectivity is equivalent to
connectivity of the inclusive underlying simple graph. -/
theorem IsBalanced.isStronglyConnected_iff_connected {V : Type*} [Fintype V] [Nonempty V]
    {D : _root_.Digraph V} (hD : D.IsBalanced) :
    D.IsStronglyConnected ↔ D.toSimpleGraphInclusive.Connected := by
  rw [IsBalanced.isStronglyConnected_iff_preconnected hD]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

end PaperLib.Digraph

namespace PaperLib.MulAction

open _root_.Digraph _root_.MulAction

/-! ### 1. Orbital–Stabilizer Suborbit Bijection -/

section OrbitalStabilizer

variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

/-- **Orbital–Stabilizer Correspondence**: for a pretransitive action of `G` on `X` and any
basepoint `x : X`, sending a `(MulAction.stabilizer G x)`-orbit `G_x • y` to the `G`-orbital
`G • (x, y)` defines a canonical bijection between suborbits of `stabilizer G x` on `X` and
orbitals of `G` on `X × X`. -/
noncomputable def orbitProdEquivStabilizerOrbits [IsPretransitive G X] (x : X) :
    orbitRel.Quotient G (X × X) ≃ orbitRel.Quotient (stabilizer G x) X :=
  (Equiv.ofBijective
    (Quotient.lift (fun y : X ↦ (⟦(x, y)⟧ : orbitRel.Quotient G (X × X))) fun y₁ y₂ h ↦ by
      obtain ⟨⟨g, hgx⟩, rfl⟩ := h
      exact Quotient.sound ⟨g, Prod.ext hgx rfl⟩)
    ⟨by
      rintro ⟨y₁⟩ ⟨y₂⟩ heq
      obtain ⟨g, hg⟩ := Quotient.exact heq
      obtain ⟨hgx, hgy⟩ := Prod.mk.inj hg
      exact Quotient.sound ⟨⟨g, hgx⟩, hgy⟩,
     by
      rintro ⟨⟨a, b⟩⟩
      obtain ⟨g, hga⟩ := exists_smul_eq G a x
      refine ⟨⟦g • b⟧, Quotient.sound ⟨g, Prod.ext hga rfl⟩⟩⟩).symm

/-- Inverse evaluation of `PaperLib.MulAction.orbitProdEquivStabilizerOrbits`: a suborbit class
`⟦y⟧` under `stabilizer G x` maps to the orbital class `⟦(x, y)⟧`. -/
@[simp]
theorem orbitProdEquivStabilizerOrbits_symm_apply [IsPretransitive G X] (x y : X) :
    (orbitProdEquivStabilizerOrbits G x).symm ⟦y⟧ = (⟦(x, y)⟧ : orbitRel.Quotient G (X × X)) := by
  rfl

/-- Forward evaluation of `PaperLib.MulAction.orbitProdEquivStabilizerOrbits` on an orbital class
anchored at the basepoint `x`. -/
@[simp]
theorem orbitProdEquivStabilizerOrbits_apply_pair [IsPretransitive G X] (x y : X) :
    orbitProdEquivStabilizerOrbits G x ⟦(x, y)⟧ = ⟦y⟧ :=
  (orbitProdEquivStabilizerOrbits G x).apply_symm_apply ⟦y⟧

/-- For a pretransitive action of `G` on `X`, the `Nat.card` of `G`-orbitals on `X × X` equals the
`Nat.card` of `(stabilizer G x)`-orbits on `X`. -/
theorem card_orbitProd_eq_card_stabilizerOrbits [IsPretransitive G X] (x : X) :
    Nat.card (orbitRel.Quotient G (X × X)) = Nat.card (orbitRel.Quotient (stabilizer G x) X) :=
  Nat.card_congr (orbitProdEquivStabilizerOrbits G x)

end OrbitalStabilizer

/-! ### 2. Orbital Digraphs, Equivariance, and Degree Balance -/

section OrbitalDigraph

variable (G : Type*) {X : Type*}

/-- The **orbital digraph** on `X` associated with a pair `p : X × X` under `SMul G X`, with an arc
`a → b` if and only if `(a, b) ∈ MulAction.orbit G p`. -/
@[expose]
def orbitalDigraph [SMul G X] (p : X × X) : _root_.Digraph X :=
  ofArcSet (orbit G p)

/-- Definitional unfolding of `PaperLib.MulAction.orbitalDigraph`. -/
lemma orbitalDigraph_def [SMul G X] (p : X × X) :
    orbitalDigraph G p = ofArcSet (orbit G p) := rfl

/-- Adjacency characterization in `PaperLib.MulAction.orbitalDigraph G p`. -/
@[simp, grind =]
theorem orbitalDigraph_adj [SMul G X] (p : X × X) (a b : X) :
    (orbitalDigraph G p).Adj a b ↔ (a, b) ∈ orbit G p := Iff.rfl

/-- Every group element `g : G` acts on `X` as a digraph automorphism of `orbitalDigraph G p`. -/
def orbitalDigraphIso [Group G] [MulAction G X] (p : X × X) (g : G) :
    (orbitalDigraph G p).Iso (orbitalDigraph G p) where
  toEquiv := toPerm g
  map_rel_iff' := by
    intro a b
    simp only [toPerm_apply, orbitalDigraph_adj, mem_orbit_iff]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by
        rw [mul_smul, Prod.smul_mk, hh, inv_smul_smul, inv_smul_smul]⟩,
      fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [mul_smul, Prod.smul_mk, hh]⟩⟩

/-- Forward evaluation of `PaperLib.MulAction.orbitalDigraphIso G p g` acts by `g • x`. -/
@[simp]
theorem orbitalDigraphIso_apply [Group G] [MulAction G X] (p : X × X) (g : G) (x : X) :
    orbitalDigraphIso G p g x = g • x := by
  rfl

/-- Inverse evaluation of `PaperLib.MulAction.orbitalDigraphIso G p g` acts by `g⁻¹ • x`. -/
@[simp]
theorem orbitalDigraphIso_symm_apply [Group G] [MulAction G X] (p : X × X) (g : G) (x : X) :
    (orbitalDigraphIso G p g).symm x = g⁻¹ • x := by
  rfl

/-- On a finite carrier `[Fintype X]`, every orbital digraph of a pretransitive group action is
degree-balanced (`inDegree v = outDegree v` for all `v : X`). -/
theorem isBalanced_orbitalDigraph {G : Type*} [Group G] [MulAction G X] [Fintype X]
    [IsPretransitive G X] (p : X × X) :
    (orbitalDigraph G p).IsBalanced := by
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨x₀⟩⟩
  · intro v
    exact hempty.elim v
  · have hout_const : ∀ v : X,
        (orbitalDigraph G p).outDegree v = (orbitalDigraph G p).outDegree x₀ := by
      intro v
      obtain ⟨g, rfl⟩ := exists_smul_eq G x₀ v
      exact (orbitalDigraphIso G p g).outDegree_eq x₀
    have hin_const : ∀ v : X,
        (orbitalDigraph G p).inDegree v = (orbitalDigraph G p).inDegree x₀ := by
      intro v
      obtain ⟨g, rfl⟩ := exists_smul_eq G x₀ v
      exact (orbitalDigraphIso G p g).inDegree_eq x₀
    have hsum := (orbitalDigraph G p).sum_outDegree_eq_sum_inDegree
    simp_rw [hout_const, hin_const, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hcard_pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
    have heq₀ : (orbitalDigraph G p).inDegree x₀ = (orbitalDigraph G p).outDegree x₀ :=
      (Nat.mul_right_inj hcard_pos.ne').mp hsum.symm
    intro v
    rw [hin_const v, hout_const v, heq₀]

end OrbitalDigraph

/-! ### 3. Higman's Primitivity Theorem -/

section HigmanTheorem

variable {G X : Type*} [Group G] [MulAction G X]

private lemma reachable_smul_orbitalDigraph (p : X × X) (g : G) {a b : X}
    (h : (orbitalDigraph G p).toSimpleGraphInclusive.Reachable a b) :
    (orbitalDigraph G p).toSimpleGraphInclusive.Reachable (g • a) (g • b) := by
  obtain ⟨walk⟩ := h
  let φ : (orbitalDigraph G p).toSimpleGraphInclusive →g
      (orbitalDigraph G p).toSimpleGraphInclusive :=
    { toFun := fun z ↦ g • z
      map_rel' := fun {x y} ⟨hne, hdir⟩ ↦
        ⟨(_root_.MulAction.injective g).ne hne,
          hdir.imp (fun h' ↦ (orbitalDigraphIso G p g).map_rel_iff.mpr h')
            (fun h' ↦ (orbitalDigraphIso G p g).map_rel_iff.mpr h')⟩ }
  exact ⟨walk.map φ⟩

/-- Every connected component `{w : X | (orbitalDigraph G p).toSimpleGraphInclusive.Reachable u w}`
of an undirected orbital graph is a block of imprimitivity (`MulAction.IsBlock G`). -/
theorem isBlock_reachable_orbitalDigraph (p : X × X) (u : X) :
    IsBlock G {w : X | (orbitalDigraph G p).toSimpleGraphInclusive.Reachable u w} := by
  let Γ := (orbitalDigraph G p).toSimpleGraphInclusive
  refine isBlock_iff_smul_eq_of_mem.mpr fun g y hy hgy ↦ ?_
  ext z
  simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq]
  constructor
  · intro hginv
    have h1 : Γ.Reachable (g • u) z := by
      simpa only [smul_inv_smul] using reachable_smul_orbitalDigraph p g hginv
    have h2 : Γ.Reachable (g • y) (g • u) := reachable_smul_orbitalDigraph p g hy.symm
    exact hgy.trans (h2.trans h1)
  · intro hz
    have h1 : Γ.Reachable (g⁻¹ • u) (g⁻¹ • z) := reachable_smul_orbitalDigraph p g⁻¹ hz
    have h2 : Γ.Reachable (g⁻¹ • (g • y)) (g⁻¹ • u) :=
      reachable_smul_orbitalDigraph p g⁻¹ hgy.symm
    rw [inv_smul_smul] at h2
    exact hy.trans (h2.trans h1)

/-- **Higman's Primitivity Criterion (Undirected Preconnected Form)**: a pretransitive group action
of `G` on `X` is preprimitive if and only if for every pair of distinct points `u ≠ v` in `X`, the
undirected orbital graph `(orbitalDigraph G (u, v)).toSimpleGraphInclusive` is preconnected. -/
theorem isPreprimitive_iff_forall_ne_orbitalDigraph_preconnected [IsPretransitive G X] :
    IsPreprimitive G X ↔
      ∀ u v : X, u ≠ v → (orbitalDigraph G (u, v)).toSimpleGraphInclusive.Preconnected := by
  constructor
  · -- Forward: the connected component of `u` in `Γ_G(u, v)` is a non-subsingleton block.
    intro hprim u v huv
    let B : Set X := {w : X | (orbitalDigraph G (u, v)).toSimpleGraphInclusive.Reachable u w}
    have huB : u ∈ B := SimpleGraph.Reachable.refl u
    have hvB : v ∈ B :=
      SimpleGraph.Adj.reachable ⟨huv, Or.inl (mem_orbit_self (u, v))⟩
    have hnot_sub : ¬ B.Subsingleton := fun hsub ↦ huv (hsub huB hvB)
    have hBuniv : B = Set.univ :=
      (hprim.isTrivialBlock_of_isBlock (isBlock_reachable_orbitalDigraph (u, v) u)).resolve_left
        hnot_sub
    intro a b
    have ha : a ∈ B := hBuniv ▸ Set.mem_univ a
    have hb : b ∈ B := hBuniv ▸ Set.mem_univ b
    exact ha.symm.trans hb
  · -- Converse: any non-subsingleton block `B` is closed under edges of `Γ_G(u, v)`.
    intro horb
    refine { isTrivialBlock_of_isBlock := fun {B} hB ↦ ?_ }
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · right
      obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hsub
      have hclosed : ∀ {x y : X}, x ∈ B →
          (orbitalDigraph G (u, v)).toSimpleGraphInclusive.Adj x y → y ∈ B := by
        rintro x y hx ⟨_, ⟨g, hg⟩ | ⟨g, hg⟩⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
          rw [← hB.smul_eq_of_mem hu hx]
          exact Set.smul_mem_smul_set hv
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
          rw [← hB.smul_eq_of_mem hv hx]
          exact Set.smul_mem_smul_set hu
      have hwalk : ∀ {w₁ w₂ : X},
          (orbitalDigraph G (u, v)).toSimpleGraphInclusive.Walk w₁ w₂ → w₁ ∈ B → w₂ ∈ B := by
        intro w₁ w₂ walk hw₁
        induction walk with
        | nil => exact hw₁
        | cons hab _ ih => exact ih (hclosed hw₁ hab)
      refine Set.eq_univ_of_forall fun z ↦ ?_
      obtain ⟨walk⟩ := horb u v huv u z
      exact hwalk walk hu

/-- **Higman's Primitivity Criterion (Connected Undirected Form)**: on a nonempty carrier
`[Nonempty X]`, a pretransitive action of `G` on `X` is preprimitive if and only if every
nondiagonal undirected orbital graph `(orbitalDigraph G (u, v)).toSimpleGraphInclusive` (`u ≠ v`) is
connected. -/
theorem isPreprimitive_iff_forall_ne_orbitalDigraph_connected [Nonempty X] [IsPretransitive G X] :
    IsPreprimitive G X ↔
      ∀ u v : X, u ≠ v → (orbitalDigraph G (u, v)).toSimpleGraphInclusive.Connected := by
  rw [isPreprimitive_iff_forall_ne_orbitalDigraph_preconnected]
  exact ⟨fun h u v huv ↦ ⟨h u v huv⟩, fun h u v huv ↦ (h u v huv).preconnected⟩

/-- **Higman's Primitivity Criterion (Finite Strongly Connected Orbital Digraph Form)**: on a finite
carrier `[Finite X]`, a pretransitive action of `G` on `X` is preprimitive if and only if every
nondiagonal orbital digraph `orbitalDigraph G (u, v)` (`u ≠ v`) is strongly connected. -/
theorem isPreprimitive_iff_forall_ne_orbitalDigraph_isStronglyConnected [Finite X]
    [IsPretransitive G X] :
    IsPreprimitive G X ↔
      ∀ u v : X, u ≠ v → (orbitalDigraph G (u, v)).IsStronglyConnected := by
  classical
  cases nonempty_fintype X
  rw [isPreprimitive_iff_forall_ne_orbitalDigraph_preconnected]
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  exact (PaperLib.Digraph.IsBalanced.isStronglyConnected_iff_preconnected
    (isBalanced_orbitalDigraph (u, v))).symm

end HigmanTheorem

/-! ### 4. Antipodal Subgroup on `Fin 4` and Separating Examples -/

section Examples

private theorem perm_fin_three_primitive_orbital_witness :
    IsPreprimitive (Equiv.Perm (Fin 3)) (Fin 3) ∧
      ∀ u v : Fin 3, u ≠ v → (orbitalDigraph (Equiv.Perm (Fin 3)) (u, v)).IsStronglyConnected := by
  have hprim : IsPreprimitive (Equiv.Perm (Fin 3)) (Fin 3) :=
    IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; decide)
  exact ⟨hprim, (isPreprimitive_iff_forall_ne_orbitalDigraph_isStronglyConnected (G :=
    Equiv.Perm (Fin 3)) (X := Fin 3)).mp hprim⟩

/-- Subgroup of `Equiv.Perm (Fin 4)` commuting with the antipodal shift `x ↦ x + 2` (dihedral group
on the `4`-cycle). -/
def antipodalPermFinFour : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | ∀ x : Fin 4, σ (x + 2) = σ x + 2}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := by
    change σ (τ (x + 2)) = σ (τ x) + 2
    rw [hτ x, hσ (τ x)]
  inv_mem' {σ} hσ x := by
    apply σ.injective
    have h1 : σ (σ.symm x + 2) = σ (σ.symm x) + 2 := hσ (σ.symm x)
    change σ (σ.symm (x + 2)) = σ (σ.symm x + 2)
    rw [σ.apply_symm_apply] at h1 ⊢
    exact h1.symm

/-- Membership characterization for `PaperLib.MulAction.antipodalPermFinFour`. -/
theorem mem_antipodalPermFinFour {σ : Equiv.Perm (Fin 4)} :
    σ ∈ antipodalPermFinFour ↔ ∀ x : Fin 4, σ (x + 2) = σ x + 2 := by
  exact Iff.rfl

/-- `PaperLib.MulAction.antipodalPermFinFour` acts pretransitively on `Fin 4`. -/
instance instIsPretransitiveAntipodalPermFinFour :
    IsPretransitive antipodalPermFinFour (Fin 4) where
  exists_smul_eq x y :=
    ⟨⟨Equiv.addRight (y - x), fun z ↦ add_right_comm z 2 (y - x)⟩, add_sub_cancel x y⟩

private theorem fin_four_imprimitive_orbital_witness :
    IsPretransitive antipodalPermFinFour (Fin 4) ∧
      ¬ (orbitalDigraph antipodalPermFinFour ((0 : Fin 4), 2)).IsStronglyConnected ∧
      ¬ IsPreprimitive antipodalPermFinFour (Fin 4) := by
  have hnot_sc :
      ¬ (orbitalDigraph antipodalPermFinFour ((0 : Fin 4), 2)).IsStronglyConnected := by
    intro hsc
    have heven : ∀ z : Fin 4,
        ReflTransGen (orbitalDigraph antipodalPermFinFour ((0 : Fin 4), 2)).Adj 0 z →
          z = 0 ∨ z = 2 := by
      intro z hz
      induction hz with
      | refl => exact Or.inl rfl
      | @tail a b _ hab ih =>
        obtain ⟨⟨g, hg_mem⟩, hg⟩ := hab
        obtain ⟨hga, hgb⟩ := Prod.mk.inj hg
        have hstep : b = a + 2 := by
          have hg2 : g 2 = g 0 + 2 := by
            simpa only [zero_add] using (mem_antipodalPermFinFour.mp hg_mem) 0
          change g 2 = b at hgb
          change g 0 = a at hga
          rw [← hgb, hg2, hga]
        rcases ih with rfl | rfl <;> rw [hstep] <;> decide
    rcases heven 1 (hsc 0 1) with h1 | h1 <;> exact absurd h1 (by decide)
  refine ⟨inferInstance, hnot_sc, fun hprim ↦ hnot_sc ?_⟩
  exact (isPreprimitive_iff_forall_ne_orbitalDigraph_isStronglyConnected
    (G := antipodalPermFinFour) (X := Fin 4)).mp hprim 0 2 (by decide)

end Examples

end PaperLib.MulAction
