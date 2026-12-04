/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Sabidussi Double Coset Graphs and Vertex-Transitive Hamiltonian Conjectures

This module develops Sabidussi's double coset digraph and simple graph constructions, subgroup
normal cores for faithful coset actions, and the canonical open conjectures on Hamiltonian paths
and cycles in finite vertex-transitive and Cayley graphs under standard Lean axioms:

1. **Double coset unions**: `Subgroup.IsDoubleCosetUnion H S` characterizes connection sets closed
   under left and right multiplication by `H` (`h₁ * s * h₂ ∈ S`), preserved by pointwise
   inversion.
2. **Sabidussi double coset digraphs and graphs**: `Digraph.doubleCoset H S` and
   `SimpleGraph.doubleCosetGraph H S` define the directed and undirected coset graphs on `G ⧸ H`,
   establishing representative-independent adjacency under `H.IsDoubleCosetUnion S`, left
   translation automorphisms, vertex-transitivity, looplessness (`Disjoint S H`), symmetry
   (`S⁻¹ = S`), strong connectivity (`Submonoid.closure (H ∪ S) = ⊤`, reducing to
   `Subgroup.closure (H ∪ S) = ⊤` for finite `G`), and undirected connectivity
   (`Subgroup.closure (H ∪ S) = ⊤`).
3. **Sabidussi's representation theorem**:
   `SimpleGraph.IsVertexTransitive.exists_iso_doubleCosetGraph` proves that every nonempty
   vertex-transitive simple graph `Γ` is isomorphic to `SimpleGraph.doubleCosetGraph H S` for a
   core-free stabilizer `H ≤ Γ ≃g Γ` and a symmetric, `H`-disjoint double coset union `S`.
4. **Canonical open conjectures**: `SimpleGraph.LovaszHamiltonianPathConjecture` and
   `SimpleGraph.CayleyHamiltonianConjecture`, together with universe-polymorphic finite-carrier
   equivalences and the unconditional reduction of Cayley Hamiltonian paths across all group orders
   `≥ 1` from `SimpleGraph.CayleyHamiltonianConjecture`.

## Main declarations

* Subgroup double cosets: `Subgroup.IsDoubleCosetUnion`, `Subgroup.isDoubleCosetUnion_def`,
  `Subgroup.isDoubleCosetUnion_iff`, `Subgroup.isDoubleCosetUnion_empty`,
  `Subgroup.isDoubleCosetUnion_univ`, `Subgroup.IsDoubleCosetUnion.inv`.
* Double coset digraphs: `Digraph.doubleCoset`, `Digraph.doubleCoset_def`,
  `Digraph.doubleCoset_adj`, `Digraph.doubleCoset_adj_mk_iff`, `Digraph.doubleCosetLeftMulIso`,
  `Digraph.doubleCosetLeftMulIso_apply`, `Digraph.isVertexTransitive_doubleCoset`,
  `Digraph.isLoopless_doubleCoset_iff`, `Digraph.isSymmetric_doubleCoset_iff`,
  `Digraph.isStronglyConnected_doubleCoset_iff`,
  `Digraph.isStronglyConnected_doubleCoset_iff_closure_eq_top`.
* Double coset simple graphs & Sabidussi representation: `SimpleGraph.doubleCosetGraph`,
  `SimpleGraph.doubleCosetGraph_def`, `SimpleGraph.doubleCosetGraph_adj`,
  `SimpleGraph.doubleCosetGraph_adj_mk_iff`, `SimpleGraph.doubleCosetGraphLeftMulIso`,
  `SimpleGraph.doubleCosetGraphLeftMulIso_apply`, `SimpleGraph.isVertexTransitive_doubleCosetGraph`,
  `SimpleGraph.connected_doubleCosetGraph_iff`,
  `SimpleGraph.IsVertexTransitive.exists_iso_doubleCosetGraph`,
  `SimpleGraph.doubleCosetGraph_bot_witness`.
* Vertex-transitive & Cayley Hamiltonian conjectures: `SimpleGraph.LovaszHamiltonianPathConjecture`,
  `SimpleGraph.lovaszHamiltonianPathConjecture_def`,
  `SimpleGraph.lovaszHamiltonianPathConjecture_iff`,
  `SimpleGraph.lovaszHamiltonianPathConjecture_iff_finite`,
  `SimpleGraph.CayleyHamiltonianConjecture`, `SimpleGraph.cayleyHamiltonianConjecture_def`,
  `SimpleGraph.cayleyHamiltonianConjecture_iff`,
  `SimpleGraph.CayleyHamiltonianConjecture.hasHamiltonianPath_mulCayley`.
-/

public section

open scoped Pointwise
open Function Relation

/-! ### 1. Double Coset Unions and Faithful Left-Coset Actions -/

namespace Subgroup

variable {G : Type*} [Group G]

/-- A subset `S : Set G` is a **union of double cosets** of `H : Subgroup G` if `h₁ * s * h₂ ∈ S`
whenever `h₁ ∈ H`, `s ∈ S`, and `h₂ ∈ H`. -/
def IsDoubleCosetUnion (H : Subgroup G) (S : Set G) : Prop :=
  ∀ ⦃h₁ s h₂ : G⦄, h₁ ∈ H → s ∈ S → h₂ ∈ H → h₁ * s * h₂ ∈ S

/-- Definitional unfolding of `Subgroup.IsDoubleCosetUnion`. -/
theorem isDoubleCosetUnion_def (H : Subgroup G) (S : Set G) :
    H.IsDoubleCosetUnion S = ∀ ⦃h₁ s h₂ : G⦄, h₁ ∈ H → s ∈ S → h₂ ∈ H → h₁ * s * h₂ ∈ S := by rfl

/-- Characterization of `Subgroup.IsDoubleCosetUnion`. -/
@[simp]
theorem isDoubleCosetUnion_iff {H : Subgroup G} {S : Set G} :
    H.IsDoubleCosetUnion S ↔ ∀ ⦃h₁ s h₂ : G⦄, h₁ ∈ H → s ∈ S → h₂ ∈ H → h₁ * s * h₂ ∈ S := by rfl

/-- The empty set is a union of double cosets of any subgroup. -/
theorem isDoubleCosetUnion_empty (H : Subgroup G) : H.IsDoubleCosetUnion ∅ := by
  intro _ _ _ _ hs _
  exact False.elim hs

/-- The full group `Set.univ` is a union of double cosets of any subgroup. -/
theorem isDoubleCosetUnion_univ (H : Subgroup G) : H.IsDoubleCosetUnion Set.univ := by
  intro _ _ _ _ _ _
  trivial

/-- Pointwise inversion preserves unions of double cosets of `H`. -/
theorem IsDoubleCosetUnion.inv {H : Subgroup G} {S : Set G} (hS : H.IsDoubleCosetUnion S) :
    H.IsDoubleCosetUnion S⁻¹ := by
  intro h₁ s h₂ hh₁ hs hh₂
  rw [Set.mem_inv] at hs ⊢
  have hmem := hS (H.inv_mem hh₂) hs (H.inv_mem hh₁)
  have heq : (h₁ * s * h₂)⁻¹ = h₂⁻¹ * s⁻¹ * h₁⁻¹ := by group
  rwa [heq]

private theorem faithfulSMul_quotient_iff_normalCore_eq_bot' (H : Subgroup G) :
    FaithfulSMul G (G ⧸ H) ↔ H.normalCore = ⊥ := by
  rw [H.normalCore_eq_ker, MonoidHom.ker_eq_bot_iff]
  constructor
  · intro hfaith g₁ g₂ hperm
    exact hfaith.eq_of_smul_eq_smul fun x ↦ Equiv.congr_fun hperm x
  · intro hinj
    refine ⟨fun {g₁ g₂} h ↦ hinj ?_⟩
    ext x
    exact h x

end Subgroup

/-! ### 2. Sabidussi Double Coset Digraphs -/

namespace Digraph

variable {G : Type*} [Group G]

/-- The **double coset digraph** `Digraph.doubleCoset H S` on left cosets `G ⧸ H`, with an arc
from `x` to `y` whenever coset representatives `a, b : G` satisfy `a⁻¹ * b ∈ S`. -/
def doubleCoset (H : Subgroup G) (S : Set G) : Digraph (G ⧸ H) where
  Adj x y := ∃ a b : G, (a : G ⧸ H) = x ∧ (b : G ⧸ H) = y ∧ a⁻¹ * b ∈ S

/-- Definitional unfolding of `Digraph.doubleCoset`. -/
theorem doubleCoset_def (H : Subgroup G) (S : Set G) :
    doubleCoset H S =
      ⟨fun x y ↦ ∃ a b : G, (a : G ⧸ H) = x ∧ (b : G ⧸ H) = y ∧ a⁻¹ * b ∈ S⟩ := by rfl

/-- Adjacency characterization for `Digraph.doubleCoset`. -/
@[simp]
theorem doubleCoset_adj (H : Subgroup G) (S : Set G) (x y : G ⧸ H) :
    (doubleCoset H S).Adj x y ↔
      ∃ a b : G, (a : G ⧸ H) = x ∧ (b : G ⧸ H) = y ∧ a⁻¹ * b ∈ S := by rfl

/-- When `S` is a union of `H`-double cosets, adjacency in `Digraph.doubleCoset H S` between cosets
`(g₁ : G ⧸ H)` and `(g₂ : G ⧸ H)` holds if and only if `g₁⁻¹ * g₂ ∈ S`. -/
theorem doubleCoset_adj_mk_iff {H : Subgroup G} {S : Set G} (hS : H.IsDoubleCosetUnion S)
    (g₁ g₂ : G) :
    (doubleCoset H S).Adj (g₁ : G ⧸ H) (g₂ : G ⧸ H) ↔ g₁⁻¹ * g₂ ∈ S := by
  refine ⟨?_, fun h ↦ ⟨g₁, g₂, rfl, rfl, h⟩⟩
  rintro ⟨a, b, ha, hb, hab⟩
  have haH : g₁⁻¹ * a ∈ H := QuotientGroup.eq.mp ha.symm
  have hbH : b⁻¹ * g₂ ∈ H := QuotientGroup.eq.mp hb
  have hprod := hS haH hab hbH
  have heq : (g₁⁻¹ * a) * (a⁻¹ * b) * (b⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
  rwa [heq] at hprod

/-- Left multiplication by `g : G` induces a digraph automorphism of `Digraph.doubleCoset H S`. -/
def doubleCosetLeftMulIso (H : Subgroup G) (S : Set G) (g : G) :
    (doubleCoset H S).Iso (doubleCoset H S) where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      refine ⟨g⁻¹ * a, g⁻¹ * b, ?_, ?_, ?_⟩
      · simpa [QuotientGroup.mk_mul, mul_smul] using congrArg (g⁻¹ • ·) ha
      · simpa [QuotientGroup.mk_mul, mul_smul] using congrArg (g⁻¹ • ·) hb
      · have heq : (g⁻¹ * a)⁻¹ * (g⁻¹ * b) = a⁻¹ * b := by group
        rwa [heq]
    · rintro ⟨a, b, rfl, rfl, hab⟩
      refine ⟨g * a, g * b, rfl, rfl, ?_⟩
      have heq : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
      rwa [heq]

/-- Evaluation of `Digraph.doubleCosetLeftMulIso` on a coset `x : G ⧸ H`. -/
@[simp]
theorem doubleCosetLeftMulIso_apply (H : Subgroup G) (S : Set G) (g : G) (x : G ⧸ H) :
    doubleCosetLeftMulIso H S g x = g • x := by rfl

/-- Every double coset digraph is vertex-transitive. -/
theorem isVertexTransitive_doubleCoset (H : Subgroup G) (S : Set G) :
    (doubleCoset H S).IsVertexTransitive := by
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction y using QuotientGroup.induction_on with
    | _ b =>
      refine ⟨doubleCosetLeftMulIso H S (b * a⁻¹), ?_⟩
      change ((b * a⁻¹) * a : G ⧸ H) = (b : G ⧸ H)
      simp

/-- For a union of `H`-double cosets `S`, `Digraph.doubleCoset H S` is loopless if and only if `S`
is disjoint from `H`. -/
theorem isLoopless_doubleCoset_iff {H : Subgroup G} {S : Set G} (hS : H.IsDoubleCosetUnion S) :
    (doubleCoset H S).IsLoopless ↔ Disjoint S (H : Set G) := by
  rw [isLoopless_iff, Set.disjoint_left]
  constructor
  · intro hloop g hgS hgH
    have h1 : (1 : G) ∈ S := by
      simpa using hS (H.inv_mem hgH) hgS H.one_mem
    exact hloop ((1 : G) : G ⧸ H) ((doubleCoset_adj_mk_iff hS 1 1).mpr (by simpa using h1))
  · intro hdisj x hx
    induction x using QuotientGroup.induction_on with
    | _ g =>
      rw [doubleCoset_adj_mk_iff hS] at hx
      simp only [inv_mul_cancel] at hx
      exact hdisj hx H.one_mem

/-- For a union of `H`-double cosets `S`, `Digraph.doubleCoset H S` is symmetric if and only if
`S⁻¹ = S`. -/
theorem isSymmetric_doubleCoset_iff {H : Subgroup G} {S : Set G} (hS : H.IsDoubleCosetUnion S) :
    (doubleCoset H S).IsSymmetric ↔ S⁻¹ = S := by
  rw [isSymmetric_iff]
  constructor
  · intro hsym
    ext g
    simp only [Set.mem_inv]
    constructor
    · intro hg
      have hadj : (doubleCoset H S).Adj ((1 : G) : G ⧸ H) (((g⁻¹ : G) : G ⧸ H)) :=
        (doubleCoset_adj_mk_iff hS 1 g⁻¹).mpr (by simpa using hg)
      have hrev := (doubleCoset_adj_mk_iff hS g⁻¹ 1).mp (hsym hadj)
      simpa using hrev
    · intro hg
      have hadj : (doubleCoset H S).Adj ((1 : G) : G ⧸ H) (g : G ⧸ H) :=
        (doubleCoset_adj_mk_iff hS 1 g).mpr (by simpa using hg)
      have hrev := (doubleCoset_adj_mk_iff hS g 1).mp (hsym hadj)
      simpa using hrev
  · intro hinv x y hxy
    induction x using QuotientGroup.induction_on with
    | _ a =>
      induction y using QuotientGroup.induction_on with
      | _ b =>
        rw [doubleCoset_adj_mk_iff hS] at hxy ⊢
        have hb : (a⁻¹ * b)⁻¹ ∈ S := by
          rw [← hinv]
          exact Set.inv_mem_inv.mpr hxy
        simpa using hb

/-- For a union of `H`-double cosets `S`, `Digraph.doubleCoset H S` is strongly connected if and
only if `(H : Set G) ∪ S` generates `G` as a submonoid. -/
theorem isStronglyConnected_doubleCoset_iff {H : Subgroup G} {S : Set G}
    (hS : H.IsDoubleCosetUnion S) :
    (doubleCoset H S).IsStronglyConnected ↔ Submonoid.closure ((H : Set G) ∪ S) = ⊤ := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  constructor
  · intro hconn
    rw [eq_top_iff]
    intro g _
    have hpath := hconn ((1 : G) : G ⧸ H) (g : G ⧸ H)
    have haux : ∀ {x y : G ⧸ H}, ReflTransGen (doubleCoset H S).Adj x y →
        ∀ a : G, (a : G ⧸ H) = x → a ∈ Submonoid.closure ((H : Set G) ∪ S) →
          ∃ b : G, (b : G ⧸ H) = y ∧ b ∈ Submonoid.closure ((H : Set G) ∪ S) := by
      intro x y hxy
      induction hxy with
      | refl =>
        intro a ha haM
        exact ⟨a, ha, haM⟩
      | tail _ hstep ih =>
        intro a ha haM
        obtain ⟨b₀, hb₀, hb₀M⟩ := ih a ha haM
        rcases hstep with ⟨u, v, hu, hv, huv⟩
        subst hv
        have hb₀u : b₀⁻¹ * u ∈ H := QuotientGroup.eq.mp (hb₀.trans hu.symm)
        have hstepS : b₀⁻¹ * v ∈ S := by
          have hp := hS hb₀u huv H.one_mem
          have heq : (b₀⁻¹ * u) * (u⁻¹ * v) * 1 = b₀⁻¹ * v := by group
          rwa [heq] at hp
        refine ⟨v, rfl, ?_⟩
        have hv_eq : v = b₀ * (b₀⁻¹ * v) := by group
        rw [hv_eq]
        exact mul_mem hb₀M (Submonoid.subset_closure (Or.inr hstepS))
    obtain ⟨b, hb, hbM⟩ := haux hpath 1 rfl (one_mem _)
    have hbg : b⁻¹ * g ∈ H := QuotientGroup.eq.mp hb
    have hg_eq : g = b * (b⁻¹ * g) := by group
    rw [hg_eq]
    exact mul_mem hbM (Submonoid.subset_closure (Or.inl hbg))
  · intro hcl x y
    induction x using QuotientGroup.induction_on with
    | _ a =>
      induction y using QuotientGroup.induction_on with
      | _ b =>
        have hmem : a⁻¹ * b ∈ Submonoid.closure ((H : Set G) ∪ S) := by
          rw [hcl]
          trivial
        suffices h1 : ∀ z ∈ Submonoid.closure ((H : Set G) ∪ S),
            ∀ u : G, ReflTransGen (doubleCoset H S).Adj (u : G ⧸ H) ((u * z : G) : G ⧸ H) by
          have hb : a * (a⁻¹ * b) = b := by group
          simpa [hb] using h1 (a⁻¹ * b) hmem a
        intro z hz
        refine Submonoid.closure_induction ?_ ?_ ?_ hz
        · rintro s (hsH | hsS) u
          · have hquot : ((u * s : G) : G ⧸ H) = (u : G ⧸ H) :=
              QuotientGroup.eq.mpr (by simpa using H.inv_mem hsH)
            rw [hquot]
          · refine Relation.ReflTransGen.single ?_
            rw [doubleCoset_adj_mk_iff hS]
            simpa using hsS
        · intro u
          rw [mul_one]
        · intro z₁ z₂ _ _ ih₁ ih₂ u
          have hstep1 := ih₁ u
          have hstep2 := ih₂ (u * z₁)
          rw [mul_assoc] at hstep2
          exact hstep1.trans hstep2

/-- On a finite group `G`, `Digraph.doubleCoset H S` is strongly connected (for a double coset
union `S`) if and only if `(H : Set G) ∪ S` generates `G` as a subgroup. -/
theorem isStronglyConnected_doubleCoset_iff_closure_eq_top [Finite G] {H : Subgroup G} {S : Set G}
    (hS : H.IsDoubleCosetUnion S) :
    (doubleCoset H S).IsStronglyConnected ↔ Subgroup.closure ((H : Set G) ∪ S) = ⊤ := by
  rw [isStronglyConnected_doubleCoset_iff hS]
  let T : Set G := (H : Set G) ∪ S
  constructor
  · intro hM
    rw [eq_top_iff]
    intro g _
    have hgM : g ∈ Submonoid.closure T := hM ▸ trivial
    exact Submonoid.closure_le.mpr Subgroup.subset_closure hgM
  · intro hG
    rw [eq_top_iff]
    intro g _
    have hgG : g ∈ Subgroup.closure T := hG ▸ trivial
    refine Subgroup.closure_induction ?_ (one_mem _) (fun _ _ _ _ ↦ mul_mem) ?_ hgG
    · intro x hx
      exact Submonoid.subset_closure hx
    · intro x _ hxM
      obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ x ^ k)
      wlog hlt : m < n generalizing m n
      · exact this n m hmn.symm heq.symm (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hmn.symm)
      have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hn : n = m + (d + 1) := by omega
      have hpow1 : x ^ m * (x ^ d * x) = x ^ m * 1 := by
        calc
          x ^ m * (x ^ d * x) = x ^ (m + (d + 1)) := by group
          _ = x ^ n := by rw [← hn]
          _ = x ^ m := heq.symm
          _ = x ^ m * 1 := (mul_one _).symm
      have hcancel : x ^ d * x = 1 := mul_left_cancel hpow1
      have hinv : x⁻¹ = x ^ d := (eq_inv_of_mul_eq_one_left hcancel).symm
      rw [hinv]
      exact pow_mem hxM d

end Digraph

/-! ### 3. Sabidussi Double Coset Simple Graphs and Representation Theorem -/

namespace SimpleGraph

section DoubleCosetGraph

variable {G : Type*} [Group G]

/-- The **double coset graph** `SimpleGraph.doubleCosetGraph H S` on left cosets `G ⧸ H`, obtained
by symmetrizing and removing loops from `Digraph.doubleCoset H S`. -/
def doubleCosetGraph (H : Subgroup G) (S : Set G) : SimpleGraph (G ⧸ H) :=
  SimpleGraph.fromRel (Digraph.doubleCoset H S).Adj

/-- Definitional unfolding of `SimpleGraph.doubleCosetGraph`. -/
theorem doubleCosetGraph_def (H : Subgroup G) (S : Set G) :
    doubleCosetGraph H S = SimpleGraph.fromRel (Digraph.doubleCoset H S).Adj := by rfl

/-- Adjacency characterization for `SimpleGraph.doubleCosetGraph`. -/
@[simp]
theorem doubleCosetGraph_adj (H : Subgroup G) (S : Set G) (x y : G ⧸ H) :
    (doubleCosetGraph H S).Adj x y ↔
      x ≠ y ∧ ((Digraph.doubleCoset H S).Adj x y ∨ (Digraph.doubleCoset H S).Adj y x) := by rfl

/-- When `S` is a symmetric union of `H`-double cosets disjoint from `H`, two cosets
`(g₁ : G ⧸ H)` and `(g₂ : G ⧸ H)` are adjacent in `SimpleGraph.doubleCosetGraph H S` if and only
if `g₁⁻¹ * g₂ ∈ S`. -/
theorem doubleCosetGraph_adj_mk_iff {H : Subgroup G} {S : Set G} (hS : H.IsDoubleCosetUnion S)
    (hsym : S⁻¹ = S) (hdisj : Disjoint S (H : Set G)) (g₁ g₂ : G) :
    (doubleCosetGraph H S).Adj (g₁ : G ⧸ H) (g₂ : G ⧸ H) ↔ g₁⁻¹ * g₂ ∈ S := by
  rw [doubleCosetGraph_adj, Digraph.doubleCoset_adj_mk_iff hS,
    Digraph.doubleCoset_adj_mk_iff hS]
  have hsym_adj : g₂⁻¹ * g₁ ∈ S ↔ g₁⁻¹ * g₂ ∈ S := by
    constructor
    · intro h
      have hi : (g₂⁻¹ * g₁)⁻¹ ∈ S := hsym ▸ Set.inv_mem_inv.mpr h
      simpa using hi
    · intro h
      have hi : (g₁⁻¹ * g₂)⁻¹ ∈ S := hsym ▸ Set.inv_mem_inv.mpr h
      simpa using hi
  rw [hsym_adj, or_self]
  refine ⟨And.right, fun hmem ↦ ⟨?_, hmem⟩⟩
  intro heq
  exact Set.disjoint_left.mp hdisj hmem (QuotientGroup.eq.mp heq)

/-- Left multiplication by `g : G` induces a graph automorphism of
`SimpleGraph.doubleCosetGraph H S`. -/
def doubleCosetGraphLeftMulIso (H : Subgroup G) (S : Set G) (g : G) :
    doubleCosetGraph H S ≃g doubleCosetGraph H S where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    let φ := Digraph.doubleCosetLeftMulIso H S g
    simp only [doubleCosetGraph_adj]
    exact and_congr (MulAction.toPerm g).injective.ne_iff
      (or_congr φ.map_rel_iff φ.map_rel_iff)

/-- Evaluation of `SimpleGraph.doubleCosetGraphLeftMulIso` on a coset `x : G ⧸ H`. -/
@[simp]
theorem doubleCosetGraphLeftMulIso_apply (H : Subgroup G) (S : Set G) (g : G) (x : G ⧸ H) :
    doubleCosetGraphLeftMulIso H S g x = g • x := by rfl

/-- Every double coset simple graph is vertex-transitive. -/
theorem isVertexTransitive_doubleCosetGraph (H : Subgroup G) (S : Set G) :
    (doubleCosetGraph H S).IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ a =>
    induction y using QuotientGroup.induction_on with
    | _ b =>
      refine ⟨doubleCosetGraphLeftMulIso H S (b * a⁻¹), ?_⟩
      change ((b * a⁻¹) * a : G ⧸ H) = (b : G ⧸ H)
      simp

/-- When `S` is a union of `H`-double cosets, `SimpleGraph.doubleCosetGraph H S` is connected if
and only if `(H : Set G) ∪ S` generates `G` as a subgroup. -/
theorem connected_doubleCosetGraph_iff {H : Subgroup G} {S : Set G}
    (hS : H.IsDoubleCosetUnion S) :
    (doubleCosetGraph H S).Connected ↔ Subgroup.closure ((H : Set G) ∪ S) = ⊤ := by
  constructor
  · intro hconn
    rw [eq_top_iff]
    intro g _
    obtain ⟨w⟩ := hconn.preconnected ((1 : G) : G ⧸ H) (g : G ⧸ H)
    have haux : ∀ {x y : G ⧸ H}, (doubleCosetGraph H S).Walk x y →
        ∀ a : G, (a : G ⧸ H) = x → a ∈ Subgroup.closure ((H : Set G) ∪ S) →
          ∃ b : G, (b : G ⧸ H) = y ∧ b ∈ Subgroup.closure ((H : Set G) ∪ S) := by
      intro x y p
      induction p with
      | nil =>
        intro a ha haC
        exact ⟨a, ha, haC⟩
      | @cons u v z huv _ ih =>
        intro a ha haC
        have hstep : ∃ b : G, (b : G ⧸ H) = v ∧ b ∈ Subgroup.closure ((H : Set G) ∪ S) := by
          induction v using QuotientGroup.induction_on with
          | _ b =>
            rw [← ha, doubleCosetGraph_adj, Digraph.doubleCoset_adj_mk_iff hS,
              Digraph.doubleCoset_adj_mk_iff hS] at huv
            refine ⟨b, rfl, ?_⟩
            have hb_eq : b = a * (a⁻¹ * b) := by group
            rw [hb_eq]
            refine mul_mem haC ?_
            rcases huv.2 with hab | hba
            · exact Subgroup.subset_closure (Or.inr hab)
            · have hinv : a⁻¹ * b = (b⁻¹ * a)⁻¹ := by group
              rw [hinv]
              exact inv_mem (Subgroup.subset_closure (Or.inr hba))
        obtain ⟨b, hb, hbC⟩ := hstep
        exact ih b hb hbC
    obtain ⟨b, hb, hbC⟩ := haux w 1 rfl (one_mem _)
    have hbg : b⁻¹ * g ∈ H := QuotientGroup.eq.mp hb
    have hg_eq : g = b * (b⁻¹ * g) := by group
    rw [hg_eq]
    exact mul_mem hbC (Subgroup.subset_closure (Or.inl hbg))
  · intro hcl
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨((1 : G) : G ⧸ H)⟩ }
    induction x using QuotientGroup.induction_on with
    | _ a =>
      induction y using QuotientGroup.induction_on with
      | _ b =>
        have hmem : a⁻¹ * b ∈ Subgroup.closure ((H : Set G) ∪ S) := by
          rw [hcl]
          trivial
        suffices h1 : ∀ z ∈ Subgroup.closure ((H : Set G) ∪ S),
            ∀ u : G, (doubleCosetGraph H S).Reachable (u : G ⧸ H) ((u * z : G) : G ⧸ H) by
          have hb : a * (a⁻¹ * b) = b := by group
          simpa [hb] using h1 (a⁻¹ * b) hmem a
        intro z hz
        refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
        · rintro s (hsH | hsS) u
          · have hquot : ((u * s : G) : G ⧸ H) = (u : G ⧸ H) :=
              QuotientGroup.eq.mpr (by simpa using H.inv_mem hsH)
            rw [hquot]
          · by_cases heq : (u : G ⧸ H) = ((u * s : G) : G ⧸ H)
            · rw [← heq]
            · refine Adj.reachable ⟨heq, Or.inl ?_⟩
              rw [Digraph.doubleCoset_adj_mk_iff hS]
              simpa using hsS
        · intro u
          simp
        · intro z₁ z₂ _ _ ih₁ ih₂ u
          have r₁ := ih₁ u
          have r₂ := ih₂ (u * z₁)
          rw [mul_assoc] at r₂
          exact r₁.trans r₂
        · intro z₀ _ ih u
          have r₀ := ih (u * z₀⁻¹)
          have hz₀ : u * z₀⁻¹ * z₀ = u := by group
          rw [hz₀] at r₀
          exact r₀.symm

/-- **Sabidussi's Representation Theorem for Vertex-Transitive Graphs**: every nonempty
vertex-transitive simple graph `Γ` is isomorphic to `SimpleGraph.doubleCosetGraph H S` for a
core-free subgroup `H ≤ (Γ ≃g Γ)` and a symmetric, `H`-disjoint double coset union `S`. -/
theorem IsVertexTransitive.exists_iso_doubleCosetGraph {V : Type*} [Nonempty V]
    {Γ : SimpleGraph V} (hvt : Γ.IsVertexTransitive) :
    ∃ (H : Subgroup (Γ ≃g Γ)) (S : Set (Γ ≃g Γ)),
      H.normalCore = ⊥ ∧ H.IsDoubleCosetUnion S ∧ Disjoint S (H : Set (Γ ≃g Γ)) ∧ S⁻¹ = S ∧
        Nonempty (Γ ≃g doubleCosetGraph H S) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  let A := Γ ≃g Γ
  let H : Subgroup A := MulAction.stabilizer A u
  let S : Set A := {g : A | Γ.Adj u (g u)}
  have hS : H.IsDoubleCosetUnion S := by
    intro h₁ s h₂ hh₁ hs hh₂
    have hu₁ : h₁ u = u := hh₁
    have hu₂ : h₂ u = u := hh₂
    change Γ.Adj u (h₁ (s (h₂ u)))
    have hs' : Γ.Adj (h₁ u) (h₁ (s u)) := h₁.map_rel_iff.mpr hs
    rw [hu₁] at hs'
    rwa [hu₂]
  have hdisj : Disjoint S (H : Set A) := by
    rw [Set.disjoint_left]
    intro g hgS hgH
    have hu : g u = u := hgH
    have hadj : Γ.Adj u (g u) := hgS
    rw [hu] at hadj
    exact Γ.loopless.irrefl u hadj
  have hsym : S⁻¹ = S := by
    ext g
    rw [Set.mem_inv]
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · intro hg
      have hadj := g.map_rel_iff.mpr hg
      have hgg : g (g⁻¹ u) = u := by
        change (g * g⁻¹) u = u
        rw [mul_inv_cancel]
        rfl
      rw [hgg] at hadj
      exact hadj.symm
    · intro hg
      have hadj := (g⁻¹).map_rel_iff.mpr hg
      have hgg : g⁻¹ (g u) = u := by
        change (g⁻¹ * g) u = u
        rw [inv_mul_cancel]
        rfl
      rw [hgg] at hadj
      exact hadj.symm
  have htrans : MulAction.IsPretransitive A V := ⟨fun x y ↦ hvt x y⟩
  let eFull : MulAction.orbit A u ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, htrans.exists_smul_eq u v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eOrb : A ⧸ H ≃ V :=
    (MulAction.orbitEquivQuotientStabilizer A u).symm.trans eFull
  have heOrb_mk : ∀ g : A, eOrb (g : A ⧸ H) = g u := fun g ↦
    MulAction.orbitEquivQuotientStabilizer_symm_apply A u g
  have heOrb_smul : ∀ (g : A) (x : A ⧸ H), eOrb (g • x) = g (eOrb x) := by
    intro g x
    induction x using QuotientGroup.induction_on with
    | _ a =>
      change eOrb ((g * a : A) : A ⧸ H) = g (eOrb (a : A ⧸ H))
      rw [heOrb_mk, heOrb_mk]
      rfl
  have hcore : H.normalCore = ⊥ := by
    rw [← Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot']
    refine ⟨fun {g₁ g₂} h ↦ ?_⟩
    ext v
    obtain ⟨x, rfl⟩ := eOrb.surjective v
    have hx := congrArg eOrb (h x)
    rwa [heOrb_smul, heOrb_smul] at hx
  refine ⟨H, S, hcore, hS, hdisj, hsym, ⟨Iso.symm ?_⟩⟩
  refine ⟨eOrb, ?_⟩
  intro x y
  induction x using QuotientGroup.induction_on with
  | _ g₁ =>
    induction y using QuotientGroup.induction_on with
    | _ g₂ =>
      rw [heOrb_mk, heOrb_mk, doubleCosetGraph_adj_mk_iff hS hsym hdisj]
      simp only [S, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hadj := (g₁⁻¹).map_rel_iff.mpr h
        have hg₁ : g₁⁻¹ (g₁ u) = u := by
          change (g₁⁻¹ * g₁) u = u
          rw [inv_mul_cancel]
          rfl
        rw [hg₁] at hadj
        exact hadj
      · intro h
        have hadj := g₁.map_rel_iff.mpr h
        have hg : g₁ ((g₁⁻¹ * g₂) u) = g₂ u := by
          change (g₁ * (g₁⁻¹ * g₂)) u = g₂ u
          simp
        rwa [hg] at hadj

/-- Concrete witness: the double coset graph of `Multiplicative (ZMod 3)` over the trivial subgroup
`⊥` with generating set `{ofAdd 1, ofAdd 2}` is connected and vertex-transitive. -/
theorem doubleCosetGraph_bot_witness :
    let S : Set (Multiplicative (ZMod 3)) :=
      {Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)}
    (doubleCosetGraph (⊥ : Subgroup (Multiplicative (ZMod 3))) S).IsVertexTransitive ∧
      (doubleCosetGraph (⊥ : Subgroup (Multiplicative (ZMod 3))) S).Connected := by
  intro S
  refine ⟨isVertexTransitive_doubleCosetGraph ⊥ S, ?_⟩
  have hS : (⊥ : Subgroup (Multiplicative (ZMod 3))).IsDoubleCosetUnion S := by
    intro h₁ s h₂ hh₁ hs hh₂
    rw [Subgroup.mem_bot] at hh₁ hh₂
    simpa [hh₁, hh₂] using hs
  rw [connected_doubleCosetGraph_iff hS, eq_top_iff]
  intro x _
  have hzmod3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hzmod3 (Multiplicative.toAdd x) with h0 | h1 | h2
  · have hx1 : x = 1 := Multiplicative.toAdd.injective h0
    rw [hx1]
    exact one_mem _
  · have hx1 : x = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
    rw [hx1]
    exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
  · have hx2 : x = Multiplicative.ofAdd 2 := Multiplicative.toAdd.injective h2
    rw [hx2]
    exact Subgroup.subset_closure (Or.inr (Or.inr rfl))

end DoubleCosetGraph

/-! ### 4. Canonical Open Conjectures on Vertex-Transitive and Cayley Hamiltonicity -/

section HamiltonianConjectures

/-- **Lovász's Hamiltonian Path Conjecture (1969)**: every finite connected vertex-transitive
simple graph possesses a Hamiltonian path. -/
def LovaszHamiltonianPathConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected → G.IsVertexTransitive → G.HasHamiltonianPath

/-- Definitional unfolding of `SimpleGraph.LovaszHamiltonianPathConjecture`. -/
theorem lovaszHamiltonianPathConjecture_def :
    LovaszHamiltonianPathConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected → G.IsVertexTransitive → G.HasHamiltonianPath := by rfl

/-- Characterization of `SimpleGraph.LovaszHamiltonianPathConjecture`. -/
@[simp]
theorem lovaszHamiltonianPathConjecture_iff :
    LovaszHamiltonianPathConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected → G.IsVertexTransitive → G.HasHamiltonianPath := by rfl

/-- Universe-polymorphic equivalence of `SimpleGraph.LovaszHamiltonianPathConjecture` across all
finite vertex types `V : Type u`. -/
theorem lovaszHamiltonianPathConjecture_iff_finite.{u} :
    LovaszHamiltonianPathConjecture ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.Connected → G.IsVertexTransitive → G.HasHamiltonianPath := by
  constructor
  · intro h V _ _ G hconn hvt
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let heIso : G ≃g G' := ⟨e, fun {a b} ↦ by simp [G']⟩
    have hconn' : G'.Connected := heIso.connected_iff.mp hconn
    have hvt' : G'.IsVertexTransitive := by
      intro x y
      obtain ⟨φ, hφ⟩ := hvt (e.symm x) (e.symm y)
      refine ⟨(heIso.symm.trans φ).trans heIso, ?_⟩
      change e (φ (e.symm x)) = y
      rw [hφ, e.apply_symm_apply]
    exact heIso.hasHamiltonianPath_iff.mpr (h (Fintype.card V) G' hconn' hvt')
  · intro h n G hconn hvt
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap e.symm
    let heIso : G ≃g G' := ⟨e, fun {a b} ↦ by simp [G']⟩
    have hconn' : G'.Connected := heIso.connected_iff.mp hconn
    have hvt' : G'.IsVertexTransitive := by
      intro x y
      obtain ⟨φ, hφ⟩ := hvt (e.symm x) (e.symm y)
      refine ⟨(heIso.symm.trans φ).trans heIso, ?_⟩
      change e (φ (e.symm x)) = y
      rw [hφ, e.apply_symm_apply]
    exact heIso.hasHamiltonianPath_iff.mpr (h (ULift.{u} (Fin n)) G' hconn' hvt')

/-- **Cayley Graph Hamiltonian Cycle Conjecture**: every connected Cayley graph `mulCayley S` on a
finite group `G` of order at least `3` is Hamiltonian. -/
def CayleyHamiltonianConjecture : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
    3 ≤ Fintype.card G → (mulCayley S).Connected → (mulCayley S).IsHamiltonian

/-- Definitional unfolding of `SimpleGraph.CayleyHamiltonianConjecture`. -/
theorem cayleyHamiltonianConjecture_def :
    CayleyHamiltonianConjecture =
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
        3 ≤ Fintype.card G → (mulCayley S).Connected → (mulCayley S).IsHamiltonian := by rfl

/-- Characterization of `SimpleGraph.CayleyHamiltonianConjecture`. -/
@[simp]
theorem cayleyHamiltonianConjecture_iff :
    CayleyHamiltonianConjecture ↔
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
        3 ≤ Fintype.card G → (mulCayley S).Connected → (mulCayley S).IsHamiltonian := by rfl

/-- Under `SimpleGraph.CayleyHamiltonianConjecture`, every connected Cayley graph `mulCayley S` on
any finite group `G` (including orders `1` and `2`) admits a Hamiltonian path. -/
theorem CayleyHamiltonianConjecture.hasHamiltonianPath_mulCayley
    (hConj : CayleyHamiltonianConjecture) {G : Type} [Group G] [Finite G] [DecidableEq G]
    {S : Set G} (hconn : (mulCayley S).Connected) :
    (mulCayley S).HasHamiltonianPath := by
  cases nonempty_fintype G
  by_cases h3 : 3 ≤ Fintype.card G
  · exact (hConj G S h3 hconn).hasHamiltonianPath
  · have hpos : 1 ≤ Fintype.card G := Fintype.card_pos
    interval_cases hcard : Fintype.card G
    · have : Unique G := (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
      exact hasHamiltonianPath_of_unique (mulCayley S)
    · have htop : mulCayley S = ⊤ := by
        ext u v
        simp only [top_adj]
        refine ⟨Adj.ne, fun huv ↦ ?_⟩
        obtain ⟨w⟩ := hconn.preconnected u v
        cases w with
        | nil => exact False.elim (huv rfl)
        | @cons _ b _ hub _ =>
          by_cases hbv : b = v
          · exact hbv ▸ hub
          · exfalso
            have h3elem : ({u, v, b} : Finset G).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [Ne.symm hbv]
              · simp [huv, hub.ne]
            have hle : ({u, v, b} : Finset G).card ≤ Fintype.card G :=
              Finset.card_le_univ _
            omega
      rw [htop]
      exact hasHamiltonianPath_top

end HamiltonianConjectures

end SimpleGraph
