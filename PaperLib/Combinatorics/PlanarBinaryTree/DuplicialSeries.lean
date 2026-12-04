/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import PaperLib.Combinatorics.PlanarBinaryTree.PruningHopf
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Formal Tree-Expanded Series, Pruning Convolution Groups, and the Duplicial Diffeomorphism Group

Formal series indexed by planar binary trees `BinaryTree Unit`: over/under convolution products and
groups (`OverGroup`, `UnderGroup`), pruning Hopf character isomorphisms, operadic vertex insertion
`duplicialInsert`, duplicial powers `seriesPow`, formal composition `comp`, formal duplicial
diffeomorphisms `DiffGroup`, suspension `suspendAut`, univariate projection onto `DiffSeries`, and
canonical subgroups (`rhoSubgroup`, `lambdaSubgroup`, `leftCombSubgroup`, `rightCombSubgroup`,
`alphaSubgroup`).

## Main declarations
* `TreeSeries`, `TreeSeries.overMul`, `TreeSeries.underMul`, `TreeSeries.overMul_underMul_assoc`
* `OverGroup`, `UnderGroup`, `UnitSeries`, `OverGroup.equivCharacter`, `UnderGroup.equivCharacter`
* `duplicialInsert`, `TreeSeries.seriesPow`, `TreeSeries.comp`, `TreeSeries.overMul_comp`,
  `TreeSeries.underMul_comp`, `TreeSeries.comp_assoc`, `TreeSeries.project_comp`
* `DiffGroup`, `TreeSeries.suspend`, `DiffGroup.suspendAut`, `DiffSeries`, `DiffGroup.projectHom`
* `DiffGroup.rhoSubgroup`, `DiffGroup.lambdaSubgroup`, `DiffGroup.leftCombSubgroup`,
  `DiffGroup.rightCombSubgroup`, `TreeSeries.alphaMap`, `TreeSeries.alphaMap_mul`,
  `DiffGroup.alphaSubgroup`
-/

@[expose] public section
noncomputable section
open scoped BinaryTree PowerSeries
namespace BinaryTree

/-! ### Private list, decomposition, and finite-tree helpers -/

private lemma nil_ne_corolla : (.nil : BinaryTree Unit) ≠ corolla := corolla_ne_nil.symm
private lemma numNodes_eq_one_iff {t : BinaryTree Unit} : t.numNodes = 1 ↔ t = corolla := by
  cases t with
  | nil => simp [nil_ne_corolla]
  | node _ l r => simp only [numNodes, corolla_def, BinaryTree.node.injEq, true_and]; exact
      ⟨fun h ↦ ⟨numNodes_eq_zero_iff.mp (by omega), numNodes_eq_zero_iff.mp (by omega)⟩,
        by rintro ⟨rfl, rfl⟩; rfl⟩
private lemma treesOfNumNodesEq_one : treesOfNumNodesEq 1 = {corolla} := by
  ext t; simp [numNodes_eq_one_iff]
private lemma list_sum_eq_single {M : Type*} [AddCommMonoid M] {α : Type*} [DecidableEq α]
    {l : List α} {a : α} (ha : a ∈ l) (f : α → M) (hf : ∀ x ∈ l.erase a, f x = 0) :
    (l.map f).sum = f a := by
  rw [((List.perm_cons_erase ha).map f).sum_eq, List.map_cons, List.sum_cons,
    List.sum_eq_zero fun _ hy ↦ by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf x hx,
    add_zero]
private lemma list_map_sum_flatMap {M : Type*} [AddCommMonoid M] {α β : Type*} (l : List α)
    (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_append, List.sum_append, ih]
private lemma list_attach_map_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x ↦ f x.1) = l.map f := by
  induction l with | nil => rfl | cons _ _ _ => simp [List.attach_cons]
private lemma list_sum_neg {M : Type*} [AddCommGroup M] {α : Type*} (l : List α) (f : α → M) :
    (l.map fun x ↦ -f x).sum = -(l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_comm]
private lemma list_sum_smul {R M : Type*} [Monoid R] [AddCommMonoid M] [DistribMulAction R M]
    {α : Type*} (l : List α) (r : R) (f : α → M) :
    (l.map fun x ↦ r • f x).sum = r • (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, smul_add]
private structure ConvSpec where
  op : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  decomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit)
  decomp_nil : decomp .nil = [(.nil, .nil)]
  mem_iff : ∀ {t p}, p ∈ decomp t ↔ op p.1 p.2 = t
  nodup : ∀ t, (decomp t).Nodup
  op_nil : ∀ u, op u .nil = u
  nil_op : ∀ v, op .nil v = v
  numNodes_op : ∀ u v, (op u v).numNodes = u.numNodes + v.numNodes
  coassoc : ∀ t,
    ((decomp t).flatMap fun p ↦ (decomp p.1).map fun q ↦ (q.1, q.2, p.2)).Perm
      ((decomp t).flatMap fun p ↦ (decomp p.2).map fun q ↦ (p.1, q.1, q.2))
private def overConvSpec : ConvSpec :=
  ⟨over, overDecomp, overDecomp_nil, mem_overDecomp_iff, nodup_overDecomp, over_nil, nil_over,
    numNodes_over, overDecomp_coassoc_perm⟩
private def underConvSpec : ConvSpec :=
  ⟨under, underDecomp, underDecomp_nil, mem_underDecomp_iff, nodup_underDecomp, under_nil,
    nil_under, numNodes_under, underDecomp_coassoc_perm⟩
private def treesOfNumNodesLe (N : ℕ) : Finset (BinaryTree Unit) :=
  (Finset.range (N + 1)).biUnion treesOfNumNodesEq
private lemma mem_treesOfNumNodesLe {N : ℕ} {t : BinaryTree Unit} :
    t ∈ treesOfNumNodesLe N ↔ t.numNodes ≤ N := by
  simp only [treesOfNumNodesLe, Finset.mem_biUnion, Finset.mem_range, mem_treesOfNumNodesEq]
  exact ⟨by rintro ⟨n, hn, rfl⟩; omega, fun h ↦ ⟨t.numNodes, by omega, rfl⟩⟩
private lemma sum_treesOfNumNodesLe {M} [AddCommMonoid M] (N : ℕ) (f : BinaryTree Unit → M) :
    ∑ t ∈ treesOfNumNodesLe N, f t =
      ∑ n ∈ Finset.range (N + 1), ∑ t ∈ treesOfNumNodesEq n, f t :=
  Finset.sum_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((mem_treesOfNumNodesEq.mp hi).symm.trans (mem_treesOfNumNodesEq.mp hj))

/-! ### Formal tree-expanded series and over/under convolution products -/

/-- Formal series indexed by planar binary trees `BinaryTree Unit` with coefficients in `A`. -/
abbrev TreeSeries (A : Type*) : Type _ := BinaryTree Unit → A

namespace TreeSeries
section Basis
variable {A : Type*} [Zero A]
/-- The tree series supported on a single tree `t` with coefficient `a`. -/
def single (t : BinaryTree Unit) (a : A) : TreeSeries A := fun u ↦ if u = t then a else 0
@[simp, grind =] theorem single_apply (t u : BinaryTree Unit) (a : A) :
    single t a u = if u = t then a else 0 := rfl
variable [One A]
/-- The unit basis tree series supported on `t` with coefficient `1`. -/
def basis (t : BinaryTree Unit) : TreeSeries A := single t 1
@[simp, grind =] theorem basis_apply (t u : BinaryTree Unit) :
    basis (A := A) t u = if u = t then 1 else 0 := rfl
/-- The convolution identity series `basis .nil`, supported on the empty leaf tree. -/
def one : TreeSeries A := basis .nil
theorem one_def : (one : TreeSeries A) = basis .nil := rfl
@[simp, grind =] theorem one_apply (u : BinaryTree Unit) :
    (one : TreeSeries A) u = if u = .nil then 1 else 0 := rfl
theorem one_nil : (one : TreeSeries A) .nil = 1 := by simp [one]
theorem one_of_ne_nil {u : BinaryTree Unit} (hu : u ≠ .nil) : (one : TreeSeries A) u = 0 := by
  simp [hu]
/-- The corolla tree series `basis BinaryTree.corolla`, the identity for duplicial composition. -/
def corollaSeries : TreeSeries A := basis BinaryTree.corolla
theorem corollaSeries_def : (corollaSeries : TreeSeries A) = basis BinaryTree.corolla := rfl
@[simp, grind =] theorem corollaSeries_apply (u : BinaryTree Unit) :
    (corollaSeries : TreeSeries A) u = if u = BinaryTree.corolla then 1 else 0 := rfl
theorem corollaSeries_corolla : (corollaSeries : TreeSeries A) BinaryTree.corolla = 1 := by
  simp [corollaSeries]
theorem corollaSeries_nil : (corollaSeries : TreeSeries A) .nil = 0 := by
  simp [nil_ne_corolla]
end Basis

section SemiringConv
variable {A : Type*} [Semiring A]
/-- Over convolution product `(F / G)(t) = ∑_{u / v = t} F(u) G(v)` on tree series. -/
def overMul (F G : TreeSeries A) : TreeSeries A :=
  fun t ↦ (t.overDecomp.map fun p ↦ F p.1 * G p.2).sum
/-- Under convolution product `(F \ G)(t) = ∑_{u \ v = t} F(u) G(v)` on tree series. -/
def underMul (F G : TreeSeries A) : TreeSeries A :=
  fun t ↦ (t.underDecomp.map fun p ↦ F p.1 * G p.2).sum
@[grind =] theorem overMul_apply (F G : TreeSeries A) (t : BinaryTree Unit) :
    overMul F G t = (t.overDecomp.map fun p ↦ F p.1 * G p.2).sum := rfl
@[grind =] theorem underMul_apply (F G : TreeSeries A) (t : BinaryTree Unit) :
    underMul F G t = (t.underDecomp.map fun p ↦ F p.1 * G p.2).sum := rfl
@[simp] theorem overMul_nil (F G : TreeSeries A) : overMul F G .nil = F .nil * G .nil := by
  simp [overMul_apply]
@[simp] theorem underMul_nil (F G : TreeSeries A) : underMul F G .nil = F .nil * G .nil := by
  simp [underMul_apply]
private def convMul (S : ConvSpec) (F G : TreeSeries A) : TreeSeries A :=
  fun t ↦ ((S.decomp t).map fun p ↦ F p.1 * G p.2).sum
private lemma convMul_one (S : ConvSpec) (F : TreeSeries A) : convMul S F one = F := by
  ext t; change ((S.decomp t).map fun p ↦ F p.1 * one p.2).sum = F t
  rw [list_sum_eq_single (a := (t, .nil)) (S.mem_iff.mpr (S.op_nil t)) _ fun p hp ↦ by
    obtain ⟨hne, hm⟩ := (List.Nodup.mem_erase_iff (S.nodup t)).mp hp
    simp [show p.2 ≠ .nil from fun h ↦
      hne (Prod.ext (by simpa [h, S.op_nil] using S.mem_iff.mp hm) h)]]; simp
private lemma one_convMul (S : ConvSpec) (F : TreeSeries A) : convMul S one F = F := by
  ext t; change ((S.decomp t).map fun p ↦ one p.1 * F p.2).sum = F t
  rw [list_sum_eq_single (a := (.nil, t)) (S.mem_iff.mpr (S.nil_op t)) _ fun p hp ↦ by
    obtain ⟨hne, hm⟩ := (List.Nodup.mem_erase_iff (S.nodup t)).mp hp
    simp [show p.1 ≠ .nil from fun h ↦
      hne (Prod.ext h (by simpa [h, S.nil_op] using S.mem_iff.mp hm))]]; simp
private lemma convMul_assoc (S : ConvSpec) (F G H : TreeSeries A) :
    convMul S (convMul S F G) H = convMul S F (convMul S G H) := by
  ext t
  have hL : convMul S (convMul S F G) H t =
      (((S.decomp t).flatMap fun p ↦ (S.decomp p.1).map fun q ↦ (q.1, q.2, p.2)).map
        fun r ↦ F r.1 * G r.2.1 * H r.2.2).sum := by
    rw [list_map_sum_flatMap]; exact congrArg List.sum (List.map_congr_left fun _ _ ↦ by
      rw [convMul, ← List.sum_map_mul_right, List.map_map]; rfl)
  have hR : convMul S F (convMul S G H) t =
      (((S.decomp t).flatMap fun p ↦ (S.decomp p.2).map fun q ↦ (p.1, q.1, q.2)).map
        fun r ↦ F r.1 * G r.2.1 * H r.2.2).sum := by
    rw [list_map_sum_flatMap]; exact congrArg List.sum (List.map_congr_left fun _ _ ↦ by
      rw [convMul, ← List.sum_map_mul_left, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun _ _ ↦ by simp [mul_assoc]))
  rw [hL, hR]; exact ((S.coassoc t).map _).sum_eq
private lemma convMul_single (S : ConvSpec) (u v : BinaryTree Unit) (a b : A) :
    convMul S (single u a) (single v b) = single (S.op u v) (a * b) := by
  have ht : ∀ p : BinaryTree Unit × BinaryTree Unit,
      single u a p.1 * single v b p.2 = if p = (u, v) then a * b else 0 := fun ⟨p1, p2⟩ ↦ by
    by_cases h1 : p1 = u <;> by_cases h2 : p2 = v <;> simp [h1, h2]
  ext t; change ((S.decomp t).map _).sum = _
  rw [← List.sum_toFinset _ (S.nodup t), Finset.sum_congr rfl fun p _ ↦ ht p, Finset.sum_ite_eq']
  simp [S.mem_iff, eq_comm]
@[simp] theorem overMul_one (F : TreeSeries A) : overMul F one = F := convMul_one overConvSpec F
@[simp] theorem one_overMul (F : TreeSeries A) : overMul one F = F := one_convMul overConvSpec F
theorem overMul_assoc (F G H : TreeSeries A) :
    overMul (overMul F G) H = overMul F (overMul G H) := convMul_assoc overConvSpec F G H
@[simp] theorem underMul_one (F : TreeSeries A) : underMul F one = F := convMul_one underConvSpec F
@[simp] theorem one_underMul (F : TreeSeries A) : underMul one F = F := one_convMul underConvSpec F
theorem underMul_assoc (F G H : TreeSeries A) :
    underMul (underMul F G) H = underMul F (underMul G H) := convMul_assoc underConvSpec F G H
@[simp] theorem zero_overMul (G : TreeSeries A) : overMul 0 G = 0 := by ext t; simp [overMul_apply]
@[simp] theorem overMul_zero (F : TreeSeries A) : overMul F 0 = 0 := by ext t; simp [overMul_apply]
@[simp] theorem zero_underMul (G : TreeSeries A) : underMul 0 G = 0 := by
  ext t; simp [underMul_apply]
@[simp] theorem underMul_zero (F : TreeSeries A) : underMul F 0 = 0 := by
  ext t; simp [underMul_apply]
theorem add_overMul (F₁ F₂ G : TreeSeries A) : overMul (F₁ + F₂) G = overMul F₁ G + overMul F₂ G :=
  by ext t; simp only [overMul_apply, Pi.add_apply, add_mul, List.sum_map_add]
theorem overMul_add (F G₁ G₂ : TreeSeries A) : overMul F (G₁ + G₂) = overMul F G₁ + overMul F G₂ :=
  by ext t; simp only [overMul_apply, Pi.add_apply, mul_add, List.sum_map_add]
theorem add_underMul (F₁ F₂ G : TreeSeries A) : underMul (F₁ + F₂) G = underMul F₁ G + underMul F₂ G
    := by ext t; simp only [underMul_apply, Pi.add_apply, add_mul, List.sum_map_add]
theorem underMul_add (F G₁ G₂ : TreeSeries A) : underMul F (G₁ + G₂) = underMul F G₁ + underMul F G₂
    := by ext t; simp only [underMul_apply, Pi.add_apply, mul_add, List.sum_map_add]
theorem smul_overMul {R : Type*} [Monoid R] [DistribMulAction R A] [IsScalarTower R A A]
    (r : R) (F G : TreeSeries A) : overMul (r • F) G = r • overMul F G := by
  ext t; simp only [overMul_apply, Pi.smul_apply, smul_mul_assoc, list_sum_smul]
theorem overMul_smul {R : Type*} [Monoid R] [DistribMulAction R A] [SMulCommClass R A A]
    (r : R) (F G : TreeSeries A) : overMul F (r • G) = r • overMul F G := by
  ext t; simp only [overMul_apply, Pi.smul_apply, mul_smul_comm, list_sum_smul]
theorem smul_underMul {R : Type*} [Monoid R] [DistribMulAction R A] [IsScalarTower R A A]
    (r : R) (F G : TreeSeries A) : underMul (r • F) G = r • underMul F G := by
  ext t; simp only [underMul_apply, Pi.smul_apply, smul_mul_assoc, list_sum_smul]
theorem underMul_smul {R : Type*} [Monoid R] [DistribMulAction R A] [SMulCommClass R A A]
    (r : R) (F G : TreeSeries A) : underMul F (r • G) = r • underMul F G := by
  ext t; simp only [underMul_apply, Pi.smul_apply, mul_smul_comm, list_sum_smul]
@[simp] theorem overMul_basis (u v : BinaryTree Unit) :
    overMul (basis (A := A) u) (basis v) = basis (u.over v) := by
  have h := convMul_single overConvSpec u v (1 : A) 1; rw [mul_one] at h; exact h
@[simp] theorem underMul_basis (u v : BinaryTree Unit) :
    underMul (basis (A := A) u) (basis v) = basis (u.under v) := by
  have h := convMul_single underConvSpec u v (1 : A) 1; rw [mul_one] at h; exact h
@[simp] theorem overMul_corollaSeries_node_nil (F : TreeSeries A) (l : BinaryTree Unit) :
    overMul F corollaSeries (l △ .nil) = F l := by
  rw [overMul_apply, list_sum_eq_single (a := (l, corolla))
    (mem_overDecomp_iff.mpr (over_corolla l)) _ fun p hp ↦ by
      obtain ⟨hne, hm⟩ := (List.Nodup.mem_erase_iff (nodup_overDecomp _)).mp hp
      simp [show p.2 ≠ corolla from fun h ↦
        hne (Prod.ext (over_left_injective corolla (by simpa [h] using mem_overDecomp_iff.mp hm))
          h)]]; simp
theorem overMul_corollaSeries_eq_zero (F : TreeSeries A) {t : BinaryTree Unit}
    (ht : t = .nil ∨ t.right ≠ .nil) : overMul F corollaSeries t = 0 := by
  rw [overMul_apply]; refine List.sum_eq_zero fun _ hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  simp [show p.2 ≠ corolla from fun h ↦
    have heq : p.1 △ .nil = t := by simpa [h, over_corolla] using mem_overDecomp_iff.mp hp
    ht.elim (fun h0 ↦ absurd heq (by simp [h0])) (fun hr ↦ hr (by rw [← heq]; rfl))]
@[simp] theorem corollaSeries_underMul_nil_node (G : TreeSeries A) (r : BinaryTree Unit) :
    underMul corollaSeries G (.nil △ r) = G r := by
  rw [underMul_apply, list_sum_eq_single (a := (corolla, r))
    (mem_underDecomp_iff.mpr (corolla_under r)) _ fun p hp ↦ by
      obtain ⟨hne, hm⟩ := (List.Nodup.mem_erase_iff (nodup_underDecomp _)).mp hp
      simp [show p.1 ≠ corolla from fun h ↦ hne (Prod.ext h
        (under_right_injective corolla (by simpa [h] using mem_underDecomp_iff.mp hm)))]]; simp
theorem corollaSeries_underMul_eq_zero (G : TreeSeries A) {t : BinaryTree Unit}
    (ht : t = .nil ∨ t.left ≠ .nil) : underMul corollaSeries G t = 0 := by
  rw [underMul_apply]; refine List.sum_eq_zero fun _ hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
  simp [show p.1 ≠ corolla from fun h ↦
    have heq : .nil △ p.2 = t := by simpa [h, corolla_under] using mem_underDecomp_iff.mp hp
    ht.elim (fun h0 ↦ absurd heq (by simp [h0])) (fun hl ↦ hl (by rw [← heq]; rfl))]

/-- Duplicial mixed associativity: `overMul F (underMul G H) = underMul (overMul F G) H` when
`G .nil = 0`. -/
theorem overMul_underMul_assoc {F G H : TreeSeries A} (hG : G .nil = 0) :
    overMul F (underMul G H) = underMul (overMul F G) H := by
  ext t; let T := BinaryTree Unit; let f (r : T × T × T) := F r.1 * G r.2.1 * H r.2.2
  let SL := t.overDecomp.toFinset.biUnion fun p ↦
    p.2.underDecomp.toFinset.image fun q ↦ (p.1, q.1, q.2)
  let SR := t.underDecomp.toFinset.biUnion fun p ↦
    p.1.overDecomp.toFinset.image fun q ↦ (q.1, q.2, p.2)
  have hLR : SL.filter (fun r ↦ r.2.1 ≠ .nil) = SR.filter (fun r ↦ r.2.1 ≠ .nil) := by
    ext ⟨a, b, c⟩
    simp only [SL, SR, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
      mem_overDecomp_iff, mem_underDecomp_iff, Prod.mk.injEq]
    exact ⟨by rintro ⟨⟨⟨u, v⟩, huv, ⟨b', c'⟩, hbc, rfl, rfl, rfl⟩, hb⟩
              exact ⟨⟨(u.over b', c'), by rw [over_under_assoc u hb c', hbc, huv], (u, b'), rfl,
                rfl, rfl, rfl⟩, hb⟩,
      by rintro ⟨⟨⟨u, v⟩, huv, ⟨a', b'⟩, hab, rfl, rfl, rfl⟩, hb⟩
         exact ⟨⟨(a', b'.under v), by rw [← over_under_assoc a' hb v, hab, huv], (b', v), rfl,
           rfl, rfl, rfl⟩, hb⟩⟩
  have hL : overMul F (underMul G H) t = ∑ r ∈ SL, f r := by
    rw [overMul_apply, ← List.sum_toFinset _ (nodup_overDecomp t), Finset.sum_biUnion
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [Finset.mem_image, List.mem_toFinset, mem_underDecomp_iff] at h₁ h₂
        rcases h₁ with ⟨⟨_, _⟩, hq₁, rfl⟩; rcases h₂ with ⟨⟨_, _⟩, hq₂, heq⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨h1, rfl, rfl⟩
        exact hne (Prod.ext h1.symm (hq₁.symm.trans hq₂))]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [underMul_apply, ← List.sum_toFinset _ (nodup_underDecomp p.2), Finset.mul_sum,
        Finset.sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa using h]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [f, mul_assoc]
  have hR : underMul (overMul F G) H t = ∑ r ∈ SR, f r := by
    rw [underMul_apply, ← List.sum_toFinset _ (nodup_underDecomp t), Finset.sum_biUnion
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [Finset.mem_image, List.mem_toFinset, mem_overDecomp_iff] at h₁ h₂
        rcases h₁ with ⟨⟨_, _⟩, hq₁, rfl⟩; rcases h₂ with ⟨⟨_, _⟩, hq₂, heq⟩
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h2⟩
        exact hne (Prod.ext (hq₁.symm.trans hq₂) h2.symm)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [overMul_apply, ← List.sum_toFinset _ (nodup_overDecomp p.1), Finset.sum_mul,
        Finset.sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa using h]
  have hfilt : ∀ S : Finset _, ∑ r ∈ S.filter (fun r ↦ r.2.1 ≠ .nil), f r = ∑ r ∈ S, f r :=
    fun S ↦ Finset.sum_filter_of_ne fun r _ hr hnil ↦ hr (by simp [f, hnil, hG])
  rw [hL, ← hfilt SL, hLR, hfilt SR, ← hR]

/-- Sharpness witness for `overMul_underMul_assoc`: fails when `G .nil ≠ 0`. -/
theorem overMul_underMul_assoc_nil_false [Nontrivial A] :
    ∃ F G H : TreeSeries A, overMul F (underMul G H) ≠ underMul (overMul F G) H :=
  ⟨corollaSeries, one, corollaSeries, fun h ↦ by
    have h' := congrFun h (corolla △ .nil); simp [corollaSeries_def, corolla_def] at h'⟩
end SemiringConv

section RingConv
variable {A : Type*} [Ring A]
theorem neg_overMul (F G : TreeSeries A) : overMul (-F) G = -overMul F G := by
  ext t; simp only [overMul_apply, Pi.neg_apply, neg_mul, list_sum_neg]
theorem overMul_neg (F G : TreeSeries A) : overMul F (-G) = -overMul F G := by
  ext t; simp only [overMul_apply, Pi.neg_apply, mul_neg, list_sum_neg]
theorem sub_overMul (F₁ F₂ G : TreeSeries A) : overMul (F₁ - F₂) G = overMul F₁ G - overMul F₂ G :=
  by rw [sub_eq_add_neg, add_overMul, neg_overMul, ← sub_eq_add_neg]
theorem overMul_sub (F G₁ G₂ : TreeSeries A) : overMul F (G₁ - G₂) = overMul F G₁ - overMul F G₂ :=
  by rw [sub_eq_add_neg, overMul_add, overMul_neg, ← sub_eq_add_neg]
theorem neg_underMul (F G : TreeSeries A) : underMul (-F) G = -underMul F G := by
  ext t; simp only [underMul_apply, Pi.neg_apply, neg_mul, list_sum_neg]
theorem underMul_neg (F G : TreeSeries A) : underMul F (-G) = -underMul F G := by
  ext t; simp only [underMul_apply, Pi.neg_apply, mul_neg, list_sum_neg]
theorem sub_underMul (F₁ F₂ G : TreeSeries A) : underMul (F₁ - F₂) G = underMul F₁ G - underMul F₂ G
    := by rw [sub_eq_add_neg, add_underMul, neg_underMul, ← sub_eq_add_neg]
theorem underMul_sub (F G₁ G₂ : TreeSeries A) : underMul F (G₁ - G₂) = underMul F G₁ - underMul F G₂
    := by rw [sub_eq_add_neg, underMul_add, underMul_neg, ← sub_eq_add_neg]
/-- Recursive left inverse for over convolution on unit-constant tree series. -/
def overInv (F : TreeSeries A) (t : BinaryTree Unit) : A :=
  if _ : t = .nil then 1
  else -((t.overDecomp.erase (t, .nil)).attach.map fun p ↦ overInv F p.1.1 * F p.1.2).sum
termination_by t.numNodes
decreasing_by exact overDecomp_erase_self_nil_fst_numNodes_lt p.2
/-- Recursive left inverse for under convolution on unit-constant tree series. -/
def underInv (F : TreeSeries A) (t : BinaryTree Unit) : A :=
  if _ : t = .nil then 1
  else -((t.underDecomp.erase (t, .nil)).attach.map fun p ↦ underInv F p.1.1 * F p.1.2).sum
termination_by t.numNodes
decreasing_by exact underDecomp_erase_self_nil_fst_numNodes_lt p.2
@[simp] theorem overInv_nil (F : TreeSeries A) : overInv F .nil = 1 := by rw [overInv]; simp
@[simp] theorem underInv_nil (F : TreeSeries A) : underInv F .nil = 1 := by rw [underInv]; simp
theorem overInv_of_ne_nil (F : TreeSeries A) {t : BinaryTree Unit} (ht : t ≠ .nil) :
    overInv F t = -((t.overDecomp.erase (t, .nil)).map fun p ↦ overInv F p.1 * F p.2).sum := by
  rw [overInv]; simp only [ht, ↓reduceDIte]; congr 2
  exact list_attach_map_eq (t.overDecomp.erase (t, .nil)) fun p ↦ overInv F p.1 * F p.2
theorem underInv_of_ne_nil (F : TreeSeries A) {t : BinaryTree Unit} (ht : t ≠ .nil) :
    underInv F t = -((t.underDecomp.erase (t, .nil)).map fun p ↦ underInv F p.1 * F p.2).sum := by
  rw [underInv]; simp only [ht, ↓reduceDIte]; congr 2
  exact list_attach_map_eq (t.underDecomp.erase (t, .nil)) fun p ↦ underInv F p.1 * F p.2
private lemma convMul_inv_left_aux (S : ConvSpec) {F G : TreeSeries A} (hF : F .nil = 1)
    (hG0 : G .nil = 1)
    (hG : ∀ {t}, t ≠ .nil → G t = -(((S.decomp t).erase (t, .nil)).map fun p ↦ G p.1 * F p.2).sum) :
    convMul S G F = one := by
  ext t
  if ht : t = .nil then
    subst ht; change ((S.decomp .nil).map _).sum = 1; simp [S.decomp_nil, hG0, hF]
  else
    rw [one_of_ne_nil ht]; change ((S.decomp t).map fun p ↦ G p.1 * F p.2).sum = 0
    rw [((List.perm_cons_erase ((S.mem_iff (p := (t, .nil))).mpr (S.op_nil t))).map
      fun p ↦ G p.1 * F p.2).sum_eq, List.map_cons, List.sum_cons, hF, mul_one, hG ht,
      neg_add_cancel]
theorem overMul_overInv_left {F : TreeSeries A} (hF : F .nil = 1) :
    overMul (overInv F) F = one :=
  convMul_inv_left_aux overConvSpec hF (overInv_nil F) (fun ht ↦ overInv_of_ne_nil F ht)
theorem underMul_underInv_left {F : TreeSeries A} (hF : F .nil = 1) :
    underMul (underInv F) F = one :=
  convMul_inv_left_aux underConvSpec hF (underInv_nil F) (fun ht ↦ underInv_of_ne_nil F ht)
end RingConv

/-! ### Univariate projection and left-comb section -/

section Project
variable {A : Type*} [Semiring A]
/-- Projection of a formal tree-expanded series onto `A⟦X⟧` summing over trees of each size. -/
def project (F : TreeSeries A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ t ∈ BinaryTree.treesOfNumNodesEq n, F t
@[grind =] theorem coeff_project (F : TreeSeries A) (n : ℕ) :
    PowerSeries.coeff n (project F) = ∑ t ∈ BinaryTree.treesOfNumNodesEq n, F t :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_project (F : TreeSeries A) :
    PowerSeries.constantCoeff (project F) = F .nil := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_project]; simp
@[simp] theorem coeff_one_project (F : TreeSeries A) :
    PowerSeries.coeff 1 (project F) = F BinaryTree.corolla := by
  rw [coeff_project, treesOfNumNodesEq_one, Finset.sum_singleton]
@[simp] theorem project_zero : project (0 : TreeSeries A) = 0 := by ext n; simp [coeff_project]
theorem project_add (F G : TreeSeries A) : project (F + G) = project F + project G := by
  ext n; simp [coeff_project, Finset.sum_add_distrib]
@[simp] theorem project_basis (t : BinaryTree Unit) :
    project (basis (A := A) t) = PowerSeries.X ^ t.numNodes := by
  ext n; rw [coeff_project, PowerSeries.X_pow_eq, PowerSeries.coeff_monomial]
  by_cases hn : n = t.numNodes <;> simp [basis_apply, hn, eq_comm]
@[simp] theorem project_one : project (one : TreeSeries A) = 1 := by simp [one_def]
@[simp] theorem project_corollaSeries : project (corollaSeries : TreeSeries A) = PowerSeries.X := by
  simp [corollaSeries_def]
private lemma project_convMul (S : ConvSpec) (F G : TreeSeries A) :
    project (convMul S F G) = project F * project G := by
  ext n; rw [coeff_project, PowerSeries.coeff_mul]
  let LS := (treesOfNumNodesEq n).biUnion fun t ↦ (S.decomp t).toFinset
  let RS := (Finset.antidiagonal n).biUnion fun p ↦ treesOfNumNodesEq p.1 ×ˢ treesOfNumNodesEq p.2
  have hset : LS = RS := by
    ext ⟨u, v⟩
    simp only [LS, RS, Finset.mem_biUnion, List.mem_toFinset, S.mem_iff, mem_treesOfNumNodesEq,
      Finset.mem_product, Finset.mem_antidiagonal]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; exact ⟨(_, _), (S.numNodes_op u v).symm, rfl, rfl⟩,
      by rintro ⟨⟨_, _⟩, hab, rfl, rfl⟩; exact ⟨S.op u v, (S.numNodes_op u v).trans hab, rfl⟩⟩
  rw [show ∑ t ∈ treesOfNumNodesEq n, convMul S F G t = ∑ q ∈ LS, F q.1 * G q.2 by
      rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rw [List.mem_toFinset, S.mem_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)]
      exact Finset.sum_congr rfl fun t _ ↦ (List.sum_toFinset _ (S.nodup t)).symm,
    show ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (project F) * PowerSeries.coeff p.2 (project G) =
          ∑ q ∈ RS, F q.1 * G q.2 by
      rw [Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ by
        simp only [Finset.mem_product, mem_treesOfNumNodesEq] at h₁ h₂
        exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [coeff_project, coeff_project, Finset.sum_mul_sum, Finset.sum_product], hset]
@[simp] theorem project_overMul (F G : TreeSeries A) :
    project (overMul F G) = project F * project G := project_convMul overConvSpec F G
@[simp] theorem project_underMul (F G : TreeSeries A) :
    project (underMul F G) = project F * project G := project_convMul underConvSpec F G
/-- Canonical section of `project` embedding `A⟦X⟧` on left-comb trees. -/
def ofLeftComb (f : A⟦X⟧) : TreeSeries A :=
  fun t ↦ if t = leftComb t.numNodes then PowerSeries.coeff t.numNodes f else 0
@[simp] theorem ofLeftComb_leftComb (f : A⟦X⟧) (n : ℕ) :
    ofLeftComb f (leftComb n) = PowerSeries.coeff n f := by simp [ofLeftComb]
@[simp] theorem ofLeftComb_nil (f : A⟦X⟧) : ofLeftComb f .nil = PowerSeries.constantCoeff f := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using ofLeftComb_leftComb f 0
@[simp] theorem ofLeftComb_corolla (f : A⟦X⟧) :
    ofLeftComb f BinaryTree.corolla = PowerSeries.coeff 1 f := by
  rw [← leftComb_one, ofLeftComb_leftComb]
@[simp] theorem project_ofLeftComb (f : A⟦X⟧) : project (ofLeftComb f) = f := by
  ext n; rw [coeff_project, Finset.sum_eq_single (leftComb n)
    (fun _ ht hne ↦ by simp [ofLeftComb, mem_treesOfNumNodesEq.mp ht, hne])
    (fun h ↦ absurd (mem_treesOfNumNodesEq.mpr (numNodes_leftComb n)) h)]; simp
end Project
theorem project_sub {A : Type*} [Ring A] (F G : TreeSeries A) :
    project (F - G) = project F - project G := by ext n; simp [coeff_project]
end TreeSeries

/-! ### Over- and under-convolution groups and Hopf character isomorphisms -/

/-- Univariate formal power series with constant coefficient `1`. -/
@[ext] structure UnitSeries (A : Type*) [Semiring A] where
  /-- Underlying formal power series. -/
  val : A⟦X⟧
  /-- Unit constant coefficient condition `constantCoeff val = 1`. -/
  constantCoeff_eq_one : PowerSeries.constantCoeff val = 1

namespace UnitSeries
attribute [simp] constantCoeff_eq_one
variable {A : Type*}
/-- Multiplicative monoid structure on `UnitSeries A`. -/
instance instMonoid [Semiring A] : Monoid (UnitSeries A) where
  one := ⟨1, map_one PowerSeries.constantCoeff⟩
  mul f g := ⟨f.val * g.val, by simp [f.constantCoeff_eq_one, g.constantCoeff_eq_one]⟩
  mul_assoc f g h := by ext1; exact mul_assoc f.val g.val h.val
  one_mul f := by ext1; exact one_mul f.val
  mul_one f := by ext1; exact mul_one f.val
@[simp] theorem one_val [Semiring A] : (1 : UnitSeries A).val = 1 := rfl
@[simp] theorem mul_val [Semiring A] (f g : UnitSeries A) : (f * g).val = f.val * g.val := rfl
/-- Group structure on `UnitSeries A` via `PowerSeries.invOfUnit`. -/
instance instGroup [Ring A] : Group (UnitSeries A) where
  inv f := ⟨PowerSeries.invOfUnit f.val 1, by simp⟩
  inv_mul_cancel f := by ext1; exact PowerSeries.invOfUnit_mul f.val 1 f.constantCoeff_eq_one
/-- Commutative group structure on `UnitSeries A` over a commutative ring. -/
instance instCommGroup [CommRing A] : CommGroup (UnitSeries A) where
  mul_comm f g := by ext1; exact mul_comm f.val g.val
end UnitSeries

/-- The over-convolution group `OverGroup A` ($G^\gamma$) of unit-constant tree series. -/
@[ext] structure OverGroup (A : Type*) [One A] where
  /-- Underlying formal tree series. -/
  val : TreeSeries A
  /-- Unit constant coefficient condition `val .nil = 1`. -/
  coeff_nil : val .nil = 1

/-- The under-convolution group `UnderGroup A` ($G^e$) of unit-constant tree series. -/
@[ext] structure UnderGroup (A : Type*) [One A] where
  /-- Underlying formal tree series. -/
  val : TreeSeries A
  /-- Unit constant coefficient condition `val .nil = 1`. -/
  coeff_nil : val .nil = 1

private lemma convInv_right_aux {A : Type*} [Ring A] (S : ConvSpec) {F G : TreeSeries A}
    (hF : F .nil = 1) (hFG : TreeSeries.convMul S F G = TreeSeries.one)
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    G t = -(((S.decomp t).erase (.nil, t)).map fun p ↦ F p.1 * G p.2).sum := by
  have h := congrFun hFG t; rw [TreeSeries.one_of_ne_nil ht] at h
  change ((S.decomp t).map fun p ↦ F p.1 * G p.2).sum = 0 at h
  rw [((List.perm_cons_erase ((S.mem_iff (p := (.nil, t))).mpr (S.nil_op t))).map
    fun p ↦ F p.1 * G p.2).sum_eq, List.map_cons, List.sum_cons, hF, one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

namespace OverGroup
attribute [simp] coeff_nil
section Semiring
variable {A : Type*} [Semiring A]
/-- Monoid structure on `OverGroup A` under over-convolution. -/
instance instMonoid : Monoid (OverGroup A) where
  one := ⟨TreeSeries.one, TreeSeries.one_nil⟩
  mul F G := ⟨TreeSeries.overMul F.val G.val, by simp [F.coeff_nil, G.coeff_nil]⟩
  mul_assoc F G H := by ext1; exact TreeSeries.overMul_assoc F.val G.val H.val
  one_mul F := by ext1; exact TreeSeries.one_overMul F.val
  mul_one F := by ext1; exact TreeSeries.overMul_one F.val
@[simp] theorem one_val : (1 : OverGroup A).val = TreeSeries.one := rfl
@[simp] theorem mul_val (F G : OverGroup A) : (F * G).val = TreeSeries.overMul F.val G.val := rfl
/-- Monoid homomorphism projecting `OverGroup A` onto `UnitSeries A`. -/
def projectHom : OverGroup A →* UnitSeries A where
  toFun F := ⟨TreeSeries.project F.val, by simp⟩
  map_one' := by ext1; exact TreeSeries.project_one
  map_mul' F G := by ext1; exact TreeSeries.project_overMul F.val G.val
@[simp] theorem projectHom_val (F : OverGroup A) : (projectHom F).val = TreeSeries.project F.val :=
  rfl
/-- Surjectivity of `OverGroup.projectHom` onto `UnitSeries A`. -/
theorem projectHom_surjective : Function.Surjective (projectHom (A := A)) := fun f ↦
  ⟨⟨TreeSeries.ofLeftComb f.val, by simp⟩, by ext1; exact TreeSeries.project_ofLeftComb f.val⟩
/-- Non-commutativity of `OverGroup A` over a nontrivial semiring. -/
theorem not_comm_of_nontrivial [Nontrivial A] : ∃ F G : OverGroup A, F * G ≠ G * F :=
  ⟨⟨TreeSeries.one + TreeSeries.basis corolla, by simp [nil_ne_corolla]⟩,
    ⟨TreeSeries.one + TreeSeries.basis (.nil △ corolla), by simp⟩, fun h ↦ by
      have h' := congrFun (congrArg OverGroup.val h) (corolla △ corolla)
      simp [TreeSeries.overMul_apply, corolla_def] at h'⟩
end Semiring
/-- Group structure on `OverGroup A` via recursive over-convolution inversion. -/
instance instGroup {A : Type*} [Ring A] : Group (OverGroup A) where
  inv F := ⟨TreeSeries.overInv F.val, TreeSeries.overInv_nil F.val⟩
  inv_mul_cancel F := by ext1; exact TreeSeries.overMul_overInv_left F.coeff_nil
theorem inv_val_of_ne_nil {A : Type*} [Ring A] (F : OverGroup A) {t : BinaryTree Unit}
    (ht : t ≠ .nil) :
    F⁻¹.val t = -((t.overDecomp.erase (t, .nil)).map fun p ↦ F⁻¹.val p.1 * F.val p.2).sum :=
  TreeSeries.overInv_of_ne_nil F.val ht
theorem inv_val_of_ne_nil_right {A : Type*} [Ring A] (F : OverGroup A) {t : BinaryTree Unit}
    (ht : t ≠ .nil) :
    F⁻¹.val t = -((t.overDecomp.erase (.nil, t)).map fun p ↦ F.val p.1 * F⁻¹.val p.2).sum :=
  convInv_right_aux overConvSpec F.coeff_nil (congrArg OverGroup.val (mul_inv_cancel F)) ht
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
private lemma liftEquiv_gen (F : OverGroup A) (u : BinaryTree Unit) :
    (WithConv.toConv (CommOverPruningHopf.liftEquiv R fun s ↦ F.val s.1))
      (CommOverPruningHopf.gen u) = F.val u :=
  if hu : u = .nil then by subst hu; simp else by simp [CommOverPruningHopf.gen_of_ne_nil hu]
/-- Canonical isomorphism `OverGroup A ≃* WithConv (CommOverPruningHopf R →ₐ[R] A)`. -/
def equivCharacter : OverGroup A ≃* WithConv (CommOverPruningHopf R →ₐ[R] A) where
  toFun F := WithConv.toConv (CommOverPruningHopf.liftEquiv R fun t ↦ F.val t.1)
  invFun φ := ⟨fun t ↦ φ (CommOverPruningHopf.gen t), by simp⟩
  left_inv F := by ext t; exact liftEquiv_gen F t
  right_inv _ := WithConv.ofConv_injective <| CommOverPruningHopf.hom_ext fun _ ↦ by simp
  map_mul' F G := WithConv.ofConv_injective <| CommOverPruningHopf.hom_ext fun t ↦ by
    have hmul := CommOverPruningHopf.convMul_gen (R := R) (WithConv.toConv
      (CommOverPruningHopf.liftEquiv R fun s ↦ F.val s.1)) (WithConv.toConv
      (CommOverPruningHopf.liftEquiv R fun s ↦ G.val s.1)) t.1
    simp only [CommOverPruningHopf.gen_coe] at hmul
    simp only [CommOverPruningHopf.liftEquiv_ι, mul_val, TreeSeries.overMul_apply, hmul]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
      rw [liftEquiv_gen F p.1, liftEquiv_gen G p.2])
@[simp] theorem equivCharacter_apply_gen (F : OverGroup A) (t : BinaryTree Unit) :
    equivCharacter (R := R) F (CommOverPruningHopf.gen t) = F.val t := liftEquiv_gen F t
@[simp] theorem equivCharacter_symm_apply_val
    (φ : WithConv (CommOverPruningHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    ((equivCharacter (R := R)).symm φ).val t = φ (CommOverPruningHopf.gen t) := rfl
end OverGroup

namespace UnderGroup
attribute [simp] coeff_nil
section Semiring
variable {A : Type*} [Semiring A]
/-- Monoid structure on `UnderGroup A` under under-convolution. -/
instance instMonoid : Monoid (UnderGroup A) where
  one := ⟨TreeSeries.one, TreeSeries.one_nil⟩
  mul F G := ⟨TreeSeries.underMul F.val G.val, by simp [F.coeff_nil, G.coeff_nil]⟩
  mul_assoc F G H := by ext1; exact TreeSeries.underMul_assoc F.val G.val H.val
  one_mul F := by ext1; exact TreeSeries.one_underMul F.val
  mul_one F := by ext1; exact TreeSeries.underMul_one F.val
@[simp] theorem one_val : (1 : UnderGroup A).val = TreeSeries.one := rfl
@[simp] theorem mul_val (F G : UnderGroup A) : (F * G).val = TreeSeries.underMul F.val G.val := rfl
/-- Monoid homomorphism projecting `UnderGroup A` onto `UnitSeries A`. -/
def projectHom : UnderGroup A →* UnitSeries A where
  toFun F := ⟨TreeSeries.project F.val, by simp⟩
  map_one' := by ext1; exact TreeSeries.project_one
  map_mul' F G := by ext1; exact TreeSeries.project_underMul F.val G.val
@[simp] theorem projectHom_val (F : UnderGroup A) : (projectHom F).val = TreeSeries.project F.val :=
  rfl
/-- Surjectivity of `UnderGroup.projectHom` onto `UnitSeries A`. -/
theorem projectHom_surjective : Function.Surjective (projectHom (A := A)) := fun f ↦
  ⟨⟨TreeSeries.ofLeftComb f.val, by simp⟩, by ext1; exact TreeSeries.project_ofLeftComb f.val⟩
/-- Non-commutativity of `UnderGroup A` over a nontrivial semiring. -/
theorem not_comm_of_nontrivial [Nontrivial A] : ∃ F G : UnderGroup A, F * G ≠ G * F :=
  ⟨⟨TreeSeries.one + TreeSeries.basis (corolla △ .nil), by simp⟩,
    ⟨TreeSeries.one + TreeSeries.basis corolla, by simp [nil_ne_corolla]⟩, fun h ↦ by
      have h' := congrFun (congrArg UnderGroup.val h) (corolla △ corolla)
      simp [TreeSeries.underMul_apply, corolla_def] at h'⟩
end Semiring
/-- Group structure on `UnderGroup A` via recursive under-convolution inversion. -/
instance instGroup {A : Type*} [Ring A] : Group (UnderGroup A) where
  inv F := ⟨TreeSeries.underInv F.val, TreeSeries.underInv_nil F.val⟩
  inv_mul_cancel F := by ext1; exact TreeSeries.underMul_underInv_left F.coeff_nil
theorem inv_val_of_ne_nil {A : Type*} [Ring A] (F : UnderGroup A) {t : BinaryTree Unit}
    (ht : t ≠ .nil) :
    F⁻¹.val t = -((t.underDecomp.erase (t, .nil)).map fun p ↦ F⁻¹.val p.1 * F.val p.2).sum :=
  TreeSeries.underInv_of_ne_nil F.val ht
theorem inv_val_of_ne_nil_right {A : Type*} [Ring A] (F : UnderGroup A) {t : BinaryTree Unit}
    (ht : t ≠ .nil) :
    F⁻¹.val t = -((t.underDecomp.erase (.nil, t)).map fun p ↦ F.val p.1 * F⁻¹.val p.2).sum :=
  convInv_right_aux underConvSpec F.coeff_nil (congrArg UnderGroup.val (mul_inv_cancel F)) ht
variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
private lemma liftEquiv_gen (F : UnderGroup A) (u : BinaryTree Unit) :
    (WithConv.toConv (CommUnderPruningHopf.liftEquiv R fun s ↦ F.val s.1))
      (CommUnderPruningHopf.gen u) = F.val u :=
  if hu : u = .nil then by subst hu; simp else by simp [CommUnderPruningHopf.gen_of_ne_nil hu]
/-- Canonical isomorphism `UnderGroup A ≃* WithConv (CommUnderPruningHopf R →ₐ[R] A)`. -/
def equivCharacter : UnderGroup A ≃* WithConv (CommUnderPruningHopf R →ₐ[R] A) where
  toFun F := WithConv.toConv (CommUnderPruningHopf.liftEquiv R fun t ↦ F.val t.1)
  invFun φ := ⟨fun t ↦ φ (CommUnderPruningHopf.gen t), by simp⟩
  left_inv F := by ext t; exact liftEquiv_gen F t
  right_inv _ := WithConv.ofConv_injective <| CommUnderPruningHopf.hom_ext fun _ ↦ by simp
  map_mul' F G := WithConv.ofConv_injective <| CommUnderPruningHopf.hom_ext fun t ↦ by
    have hmul := CommUnderPruningHopf.convMul_gen (R := R) (WithConv.toConv
      (CommUnderPruningHopf.liftEquiv R fun s ↦ F.val s.1)) (WithConv.toConv
      (CommUnderPruningHopf.liftEquiv R fun s ↦ G.val s.1)) t.1
    simp only [CommUnderPruningHopf.gen_coe] at hmul
    simp only [CommUnderPruningHopf.liftEquiv_ι, mul_val, TreeSeries.underMul_apply, hmul]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
      rw [liftEquiv_gen F p.1, liftEquiv_gen G p.2])
@[simp] theorem equivCharacter_apply_gen (F : UnderGroup A) (t : BinaryTree Unit) :
    equivCharacter (R := R) F (CommUnderPruningHopf.gen t) = F.val t := liftEquiv_gen F t
@[simp] theorem equivCharacter_symm_apply_val
    (φ : WithConv (CommUnderPruningHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    ((equivCharacter (R := R)).symm φ).val t = φ (CommUnderPruningHopf.gen t) := rfl
end UnderGroup

/-! ### Operadic duplicial vertex insertion and tree powers -/

/-- Operadic vertex insertion replacing internal vertices of `t` in inorder by trees in `xs`. -/
def duplicialInsert : BinaryTree Unit → List (BinaryTree Unit) → BinaryTree Unit
  | .nil, _ => .nil
  | .node _ l r, xs =>
    (duplicialInsert l (xs.take l.numNodes)).over
      (((xs.drop l.numNodes).headD .nil).under (duplicialInsert r (xs.drop (l.numNodes + 1))))
@[simp] theorem duplicialInsert_nil (xs : List (BinaryTree Unit)) :
    duplicialInsert .nil xs = .nil := rfl
@[simp] theorem duplicialInsert_corolla (s : BinaryTree Unit) :
    duplicialInsert corolla [s] = s := by simp [duplicialInsert, corolla_def]
theorem duplicialInsert_node_append (l r : BinaryTree Unit) (xs ys : List (BinaryTree Unit))
    (s : BinaryTree Unit) (hxs : xs.length = l.numNodes) :
    duplicialInsert (l △ r) (xs ++ s :: ys) =
      (duplicialInsert l xs).over (s.under (duplicialInsert r ys)) := by
  simp [duplicialInsert, ← hxs]
private lemma list_split_at_lt {α : Type*} (d : α) {xs : List α} {k : ℕ} (hk : k < xs.length) :
    xs = xs.take k ++ ((xs.drop k).headD d :: xs.drop (k + 1)) := by
  cases hd : xs.drop k with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons _ zs => rw [show xs.drop (k + 1) = zs by rw [← List.drop_drop, hd]; rfl,
      List.headD_cons, ← hd, List.take_append_drop]
private lemma replicate_node_split (l r s : BinaryTree Unit) :
    List.replicate (l △ r).numNodes s =
      List.replicate l.numNodes s ++ (s :: List.replicate r.numNodes s) := by
  rw [numNodes, Nat.add_assoc, List.replicate_add, List.replicate_succ]
/-- Operadic insertion distributes over Loday's over-grafting product. -/
theorem duplicialInsert_over (t₁ t₂ : BinaryTree Unit) (xs ys : List (BinaryTree Unit))
    (hxs : xs.length = t₁.numNodes) (hys : ys.length = t₂.numNodes) :
    duplicialInsert (t₁.over t₂) (xs ++ ys) =
      (duplicialInsert t₁ xs).over (duplicialInsert t₂ ys) := by
  induction t₂ using BinaryTree.unitRecOn generalizing ys with
  | base => cases ys with | nil => simp | cons _ _ => simp at hys
  | ind l r ihl _ =>
    have hl : (ys.take l.numNodes).length = l.numNodes := by simp [hys]; omega
    rw [list_split_at_lt (.nil : BinaryTree Unit) (k := l.numNodes) (xs := ys) (by simp [hys]),
      ← List.append_assoc, over_node,
      duplicialInsert_node_append (t₁.over l) r _ _ _ (by simp [hxs, hl]),
      duplicialInsert_node_append l r _ _ _ hl, ihl _ hl, over_assoc]
/-- Operadic insertion distributes over Loday's under-grafting product. -/
theorem duplicialInsert_under (t₁ t₂ : BinaryTree Unit) (xs ys : List (BinaryTree Unit))
    (hxs : xs.length = t₁.numNodes) (hne : ∀ s ∈ xs, s ≠ .nil) :
    duplicialInsert (t₁.under t₂) (xs ++ ys) =
      (duplicialInsert t₁ xs).under (duplicialInsert t₂ ys) := by
  induction t₁ using BinaryTree.unitRecOn generalizing xs with
  | base => cases xs with | nil => simp | cons _ _ => simp at hxs
  | ind l r _ ihr =>
    have hsp := list_split_at_lt (.nil : BinaryTree Unit) (k := l.numNodes) (xs := xs)
      (by simp [hxs])
    have hl : (xs.take l.numNodes).length = l.numNodes := by simp [hxs]; omega
    have hr : (xs.drop (l.numNodes + 1)).length = r.numNodes := by simp [hxs]
    set s := (xs.drop l.numNodes).headD .nil
    rw [hsp, List.append_assoc, List.cons_append, under_node,
      duplicialInsert_node_append l (r.under t₂) _ _ s hl, duplicialInsert_node_append l r _ _ s hl,
      ihr _ hr (fun w hw ↦ hne w (by rw [hsp]; simp [hw])), ← under_assoc,
      over_under_assoc _ (by simp [hne s (by rw [hsp]; simp)])]
@[simp] theorem duplicialInsert_replicate_corolla (t : BinaryTree Unit) :
    duplicialInsert t (List.replicate t.numNodes corolla) = t := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    rw [replicate_node_split, duplicialInsert_node_append l r _ _ corolla List.length_replicate,
      ihl, ihr]; rfl

namespace TreeSeries
section SeriesPow
variable {A : Type*} [Semiring A]
/-- Tree-indexed duplicial power `seriesPow B t`. -/
def seriesPow (B : TreeSeries A) : BinaryTree Unit → TreeSeries A
  | .nil => one
  | .node _ l r => overMul (seriesPow B l) (underMul B (seriesPow B r))
@[simp] theorem seriesPow_nil (B : TreeSeries A) : seriesPow B .nil = one := rfl
@[simp] theorem seriesPow_node (B : TreeSeries A) (l r : BinaryTree Unit) :
    seriesPow B (l △ r) = overMul (seriesPow B l) (underMul B (seriesPow B r)) := rfl
@[simp] theorem seriesPow_corolla (B : TreeSeries A) : seriesPow B BinaryTree.corolla = B := by
  simp [corolla_def]
/-- Tree powers are multiplicative for `over` and `overMul`. -/
theorem seriesPow_over (B : TreeSeries A) (t₁ t₂ : BinaryTree Unit) :
    seriesPow B (t₁.over t₂) = overMul (seriesPow B t₁) (seriesPow B t₂) := by
  induction t₂ using BinaryTree.unitRecOn with
  | base => simp | ind _ _ ihl _ => simp [ihl, overMul_assoc]
/-- Tree powers are multiplicative for `under` and `underMul` when `B .nil = 0`. -/
theorem seriesPow_under {B : TreeSeries A} (hB : B .nil = 0) (t₁ t₂ : BinaryTree Unit) :
    seriesPow B (t₁.under t₂) = underMul (seriesPow B t₁) (seriesPow B t₂) := by
  induction t₁ using BinaryTree.unitRecOn with
  | base => simp
  | ind _ _ _ ihr =>
    rw [under_node, seriesPow_node, ihr, ← underMul_assoc,
      overMul_underMul_assoc (by simp [hB]), ← seriesPow_node]
theorem seriesPow_basis (s t : BinaryTree Unit) :
    seriesPow (basis (A := A) s) t = basis (duplicialInsert t (List.replicate t.numNodes s)) := by
  induction t using BinaryTree.unitRecOn with
  | base => simp [one_def]
  | ind l r ihl ihr =>
    rw [seriesPow_node, ihl, ihr, underMul_basis, overMul_basis, replicate_node_split,
      duplicialInsert_node_append l r _ _ s List.length_replicate]
@[simp] theorem seriesPow_corollaSeries (t : BinaryTree Unit) :
    seriesPow (corollaSeries : TreeSeries A) t = basis t := by
  rw [corollaSeries_def, seriesPow_basis, duplicialInsert_replicate_corolla]
theorem seriesPow_eq_zero_of_lt {B : TreeSeries A} (hB : B .nil = 0) {t u : BinaryTree Unit}
    (h : u.numNodes < t.numNodes) : seriesPow B t u = 0 := by
  induction t using BinaryTree.unitRecOn generalizing u with
  | base => simp at h
  | ind l r ihl ihr =>
    rw [seriesPow_node, overMul_apply]; refine List.sum_eq_zero fun _ hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    have hpn : p.1.numNodes + p.2.numNodes = u.numNodes := by
      rw [← numNodes_over, mem_overDecomp_iff.mp hp]
    rw [underMul_apply, ← List.sum_map_mul_left]; refine List.sum_eq_zero fun _ hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
    have hqn : q.1.numNodes + q.2.numNodes = p.2.numNodes := by
      rw [← numNodes_under, mem_underDecomp_iff.mp hq]
    if hq1 : q.1 = .nil then simp [hq1, hB]
    else
      have := one_le_numNodes_iff_ne_nil.mpr hq1; simp only [numNodes] at h
      if hl : p.1.numNodes < l.numNodes then rw [ihl hl, zero_mul]
      else rw [ihr (by omega), mul_zero, mul_zero]
theorem seriesPow_nil_of_ne_nil {B : TreeSeries A} (hB : B .nil = 0) {t : BinaryTree Unit}
    (ht : t ≠ .nil) : seriesPow B t .nil = 0 :=
  seriesPow_eq_zero_of_lt hB (by simpa using numNodes_pos_iff_ne_nil.mpr ht)
private lemma convMul_diag (S : ConvSpec) {F G : TreeSeries A} {a b u : BinaryTree Unit}
    (hF0 : ∀ x, x.numNodes < a.numNodes → F x = 0) (hG0 : ∀ y, y.numNodes < b.numNodes → G y = 0)
    (hF1 : ∀ x, x.numNodes = a.numNodes → F x = if x = a then 1 else 0)
    (hG1 : ∀ y, y.numNodes = b.numNodes → G y = if y = b then 1 else 0)
    (hu : a.numNodes + b.numNodes = u.numNodes) :
    convMul S F G u = if u = S.op a b then 1 else 0 := by
  have ht : ∀ p ∈ (S.decomp u).toFinset, F p.1 * G p.2 = if p = (a, b) then 1 else 0 := by
    rintro ⟨p1, p2⟩ hp; dsimp only
    have hpn : p1.numNodes + p2.numNodes = u.numNodes := by
      rw [← S.numNodes_op, S.mem_iff.mp (List.mem_toFinset.mp hp)]
    if h1 : p1.numNodes < a.numNodes then
      rw [hF0 p1 h1, zero_mul, ite_eq_right fun h ↦ by cases h; omega]
    else if h2 : p2.numNodes < b.numNodes then
      rw [hG0 p2 h2, mul_zero, ite_eq_right fun h ↦ by cases h; omega]
    else rw [hF1 p1 (by omega), hG1 p2 (by omega)]
         by_cases ha : p1 = a <;> by_cases hb : p2 = b <;> simp [ha, hb]
  change ((S.decomp u).map fun p ↦ F p.1 * G p.2).sum = _
  rw [← List.sum_toFinset _ (S.nodup u), Finset.sum_congr rfl ht, Finset.sum_ite_eq']
  simp [S.mem_iff, eq_comm]
/-- Diagonal evaluation: `seriesPow B t u = if u = t then 1 else 0` when `|t| = |u|`. -/
theorem seriesPow_eq_of_numNodes_eq {B : TreeSeries A} (hB : B .nil = 0)
    (hB1 : B BinaryTree.corolla = 1) {t u : BinaryTree Unit} (h : t.numNodes = u.numNodes) :
    seriesPow B t u = if u = t then 1 else 0 := by
  induction t using BinaryTree.unitRecOn generalizing u with
  | base => rw [numNodes_eq_zero_iff.mp h.symm]; simp
  | ind l r ihl ihr =>
    have hR0 : ∀ y, y.numNodes < (.nil △ r).numNodes → underMul B (seriesPow B r) y = 0 :=
      fun y hy ↦ by
        rw [show underMul B (seriesPow B r) = seriesPow B (.nil △ r) by
          rw [← corolla_under r, seriesPow_under hB, seriesPow_corolla]]
        exact seriesPow_eq_zero_of_lt hB hy
    have hR1 : ∀ y, y.numNodes = (.nil △ r).numNodes →
        underMul B (seriesPow B r) y = if y = .nil △ r then 1 else 0 := fun y hy ↦
      convMul_diag underConvSpec (a := corolla) (b := r)
        (fun x hx ↦ by
          have hx0 : x.numNodes = 0 := by simp only [numNodes_corolla] at hx; omega
          rw [numNodes_eq_zero_iff.mp hx0, hB])
        (fun _ hz ↦ seriesPow_eq_zero_of_lt hB hz)
        (fun x hx ↦ by rw [numNodes_eq_one_iff.mp hx, hB1]; simp) (fun _ hz ↦ ihr hz.symm)
        (by simp only [numNodes_corolla, numNodes] at hy ⊢; omega)
    exact convMul_diag overConvSpec (a := l) (b := .nil △ r)
      (fun _ hx ↦ seriesPow_eq_zero_of_lt hB hx) hR0 (fun _ hx ↦ ihl hx.symm) hR1
      (by simp only [numNodes] at h ⊢; omega)
private lemma seriesPow_congr_bound {B₁ B₂ : TreeSeries A} (hB₁ : B₁ .nil = 0) (hB₂ : B₂ .nil = 0)
    (N : ℕ) (hagree : ∀ w : BinaryTree Unit, w.numNodes ≤ N → B₁ w = B₂ w) :
    ∀ t u : BinaryTree Unit, u.numNodes + 1 ≤ N + t.numNodes →
      seriesPow B₁ t u = seriesPow B₂ t u := by
  intro t; induction t using BinaryTree.unitRecOn with
  | base => intro _ _; rfl
  | ind l r ihl ihr =>
    intro u hle; rw [seriesPow_node, seriesPow_node, overMul_apply, overMul_apply]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hpn : p.1.numNodes + p.2.numNodes = u.numNodes := by
      rw [← numNodes_over, mem_overDecomp_iff.mp hp]
    if hl : p.1.numNodes < l.numNodes then
      rw [seriesPow_eq_zero_of_lt hB₁ hl, seriesPow_eq_zero_of_lt hB₂ hl, zero_mul, zero_mul]
    else
      rw [underMul_apply, underMul_apply, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
      have hqn : q.1.numNodes + q.2.numNodes = p.2.numNodes := by
        rw [← numNodes_under, mem_underDecomp_iff.mp hq]
      if hq1 : q.1 = .nil then simp [hq1, hB₁, hB₂]
      else
        have := one_le_numNodes_iff_ne_nil.mpr hq1
        if hr : q.2.numNodes < r.numNodes then
          rw [seriesPow_eq_zero_of_lt hB₁ hr, seriesPow_eq_zero_of_lt hB₂ hr]; simp
        else simp only [numNodes] at hle; rw [ihl p.1 (by omega), hagree q.1 (by omega),
          ihr q.2 (by omega)]
/-- For `t.numNodes ≥ 2`, `seriesPow B t u` depends only on `B` on trees smaller than `u`. -/
theorem seriesPow_congr_lt {B₁ B₂ : TreeSeries A} (hB₁ : B₁ .nil = 0) (hB₂ : B₂ .nil = 0)
    {t u : BinaryTree Unit} (ht : 2 ≤ t.numNodes)
    (hagree : ∀ w : BinaryTree Unit, w.numNodes < u.numNodes → B₁ w = B₂ w) :
    seriesPow B₁ t u = seriesPow B₂ t u :=
  if hu : u = .nil then by
    subst hu; rw [seriesPow_nil_of_ne_nil hB₁ (fun h ↦ by simp [h] at ht),
      seriesPow_nil_of_ne_nil hB₂ (fun h ↦ by simp [h] at ht)]
  else have := one_le_numNodes_iff_ne_nil.mpr hu
    seriesPow_congr_bound hB₁ hB₂ (u.numNodes - 1) (fun w hw ↦ hagree w (by omega)) t u (by omega)
@[simp] theorem project_seriesPow (B : TreeSeries A) (t : BinaryTree Unit) :
    project (seriesPow B t) = (project B) ^ t.numNodes := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind _ _ ihl ihr =>
    rw [seriesPow_node, project_overMul, project_underMul, ihl, ihr, numNodes, ← pow_succ',
      ← pow_add, Nat.add_assoc]
end SeriesPow

/-! ### Duplicial formal composition -/

section Comp
variable {A : Type*}
section SemiringComp
variable [Semiring A]
/-- Formal duplicial composition `(F ∘ G)(u) = ∑_{|t| ≤ |u|} F(t) · (seriesPow G t)(u)`. -/
def comp (F G : TreeSeries A) : TreeSeries A :=
  fun u ↦ ∑ n ∈ Finset.range (u.numNodes + 1),
    ∑ t ∈ BinaryTree.treesOfNumNodesEq n, F t * seriesPow G t u
@[grind =] theorem comp_apply (F G : TreeSeries A) (u : BinaryTree Unit) :
    comp F G u = ∑ n ∈ Finset.range (u.numNodes + 1),
      ∑ t ∈ BinaryTree.treesOfNumNodesEq n, F t * seriesPow G t u := rfl
private lemma comp_eq_sum_le (F G : TreeSeries A) (u : BinaryTree Unit) :
    comp F G u = ∑ t ∈ treesOfNumNodesLe u.numNodes, F t * seriesPow G t u :=
  (sum_treesOfNumNodesLe u.numNodes _).symm
private lemma comp_eq_sum_le_of_le {F G : TreeSeries A} (hG : G .nil = 0)
    {u : BinaryTree Unit} {N : ℕ} (hN : u.numNodes ≤ N) :
    comp F G u = ∑ t ∈ treesOfNumNodesLe N, F t * seriesPow G t u := by
  rw [comp_eq_sum_le]; refine Finset.sum_subset (fun _ ht ↦ mem_treesOfNumNodesLe.mpr
    (le_trans (mem_treesOfNumNodesLe.mp ht) hN)) fun _ _ ht' ↦ by
      rw [seriesPow_eq_zero_of_lt hG (by have := mt mem_treesOfNumNodesLe.mpr ht'; omega), mul_zero]
@[simp] theorem comp_nil (F G : TreeSeries A) : comp F G .nil = F .nil := by simp [comp_apply]
@[simp] theorem comp_corolla (F G : TreeSeries A) :
    comp F G BinaryTree.corolla = F BinaryTree.corolla * G BinaryTree.corolla := by
  rw [comp_apply, numNodes_corolla, Finset.sum_range_succ, Finset.sum_range_one,
    treesOfNumNodesEq_zero, treesOfNumNodesEq_one, Finset.sum_singleton, Finset.sum_singleton,
    seriesPow_nil, one_of_ne_nil corolla_ne_nil, mul_zero, zero_add, seriesPow_corolla]
@[simp] theorem comp_zero_left (G : TreeSeries A) : comp 0 G = 0 := by ext u; simp [comp_apply]
theorem comp_add_left (F₁ F₂ G : TreeSeries A) : comp (F₁ + F₂) G = comp F₁ G + comp F₂ G := by
  ext u; simp only [comp_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem comp_smul_left {R : Type*} [Monoid R] [DistribMulAction R A] [IsScalarTower R A A]
    (r : R) (F G : TreeSeries A) : comp (r • F) G = r • comp F G := by
  ext u; simp only [comp_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]
@[simp] theorem comp_basis_left {G : TreeSeries A} (hG : G .nil = 0) (t : BinaryTree Unit) :
    comp (basis t) G = seriesPow G t := by
  ext u; rw [comp_eq_sum_le]
  simp only [basis_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_treesOfNumNodesLe]
  split_ifs with h
  · rfl
  · exact (seriesPow_eq_zero_of_lt hG (by omega)).symm
@[simp] theorem comp_one_left (G : TreeSeries A) : comp one G = one := by
  ext u; rw [comp_eq_sum_le, Finset.sum_eq_single .nil (fun _ _ ht ↦ by simp [ht])
    (fun h ↦ absurd (mem_treesOfNumNodesLe.mpr (Nat.zero_le _)) h)]; simp
@[simp] theorem comp_corollaSeries_left {G : TreeSeries A} (hG : G .nil = 0) :
    comp corollaSeries G = G := by rw [corollaSeries_def, comp_basis_left hG, seriesPow_corolla]
@[simp] theorem comp_corollaSeries_right (F : TreeSeries A) : comp F corollaSeries = F := by
  ext u; rw [comp_eq_sum_le, Finset.sum_eq_single u (fun _ _ htu ↦ by simp [Ne.symm htu])
    (fun h ↦ absurd (mem_treesOfNumNodesLe.mpr le_rfl) h)]; simp
end SemiringComp
section CommSemiringComp
variable [CommSemiring A]
private lemma convMul_comp (S : ConvSpec)
    (hpow : ∀ (C : TreeSeries A), C .nil = 0 → ∀ t₁ t₂ : BinaryTree Unit,
      seriesPow C (S.op t₁ t₂) = convMul S (seriesPow C t₁) (seriesPow C t₂))
    (F G : TreeSeries A) {C : TreeSeries A} (hC : C .nil = 0) :
    comp (convMul S F G) C = convMul S (comp F C) (comp G C) := by
  ext u; let N := u.numNodes
  have hRHS : convMul S (comp F C) (comp G C) u =
      ∑ p ∈ treesOfNumNodesLe N ×ˢ treesOfNumNodesLe N,
        F p.1 * G p.2 * seriesPow C (S.op p.1 p.2) u := by
    have hq_le : ∀ q ∈ (S.decomp u).toFinset, comp F C q.1 * comp G C q.2 =
        ∑ p ∈ treesOfNumNodesLe N ×ˢ treesOfNumNodesLe N,
          F p.1 * G p.2 * (seriesPow C p.1 q.1 * seriesPow C p.2 q.2) := fun q hq ↦ by
      have hn : q.1.numNodes + q.2.numNodes = N := by
        rw [← S.numNodes_op, S.mem_iff.mp (List.mem_toFinset.mp hq)]
      rw [comp_eq_sum_le_of_le hC (show q.1.numNodes ≤ N by omega),
        comp_eq_sum_le_of_le hC (show q.2.numNodes ≤ N by omega),
        Finset.sum_mul_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change ((S.decomp u).map fun q ↦ comp F C q.1 * comp G C q.2).sum = _
    rw [← List.sum_toFinset _ (S.nodup u), Finset.sum_congr rfl hq_le, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [← Finset.mul_sum, List.sum_toFinset _ (S.nodup u), hpow C hC p.1 p.2]; rfl
  let subSet := (treesOfNumNodesLe N).biUnion fun t ↦ (S.decomp t).toFinset
  rw [hRHS, ← Finset.sum_subset (s₁ := subSet) fun p hp ↦ by
    obtain ⟨_, ht, hpt⟩ := Finset.mem_biUnion.mp hp
    rw [List.mem_toFinset, S.mem_iff] at hpt; rw [mem_treesOfNumNodesLe, ← hpt, S.numNodes_op] at ht
    exact Finset.mem_product.mpr ⟨mem_treesOfNumNodesLe.mpr (by omega),
      mem_treesOfNumNodesLe.mpr (by omega)⟩]
  · rw [comp_eq_sum_le, Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      by rw [List.mem_toFinset, S.mem_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [List.sum_toFinset _ (S.nodup t), convMul, ← List.sum_map_mul_right]
      exact congrArg List.sum (List.map_congr_left fun p hp ↦ by rw [S.mem_iff.mp hp])
  · intro p _ hp; rw [seriesPow_eq_zero_of_lt hC, mul_zero]; by_contra hle
    exact hp (Finset.mem_biUnion.mpr ⟨S.op p.1 p.2, mem_treesOfNumNodesLe.mpr (by omega),
      List.mem_toFinset.mpr (S.mem_iff.mpr rfl)⟩)
/-- Right distributivity of formal duplicial composition over `overMul`. -/
theorem overMul_comp (F G : TreeSeries A) {C : TreeSeries A} (hC : C .nil = 0) :
    comp (overMul F G) C = overMul (comp F C) (comp G C) :=
  convMul_comp overConvSpec (fun C _ t₁ t₂ ↦ seriesPow_over C t₁ t₂) F G hC
/-- Right distributivity of formal duplicial composition over `underMul`. -/
theorem underMul_comp (F G : TreeSeries A) {C : TreeSeries A} (hC : C .nil = 0) :
    comp (underMul F G) C = underMul (comp F C) (comp G C) :=
  convMul_comp underConvSpec (fun _ hC t₁ t₂ ↦ seriesPow_under hC t₁ t₂) F G hC
theorem seriesPow_comp (B : TreeSeries A) {C : TreeSeries A} (hC : C .nil = 0)
    (t : BinaryTree Unit) : comp (seriesPow B t) C = seriesPow (comp B C) t := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind _ _ ihl ihr =>
    rw [seriesPow_node, overMul_comp _ _ hC, underMul_comp _ _ hC, ihl, ihr, seriesPow_node]
/-- Associativity of formal duplicial composition whenever `G .nil = 0` and `H .nil = 0`. -/
theorem comp_assoc (F : TreeSeries A) {G H : TreeSeries A} (hG : G .nil = 0) (hH : H .nil = 0) :
    comp (comp F G) H = comp F (comp G H) := by
  ext u; rw [comp_eq_sum_le, comp_eq_sum_le, Finset.sum_congr rfl fun _ ht ↦ by
    rw [comp_eq_sum_le_of_le hG (mem_treesOfNumNodesLe.mp ht), Finset.sum_mul]]
  simp_rw [mul_assoc]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [← Finset.mul_sum, ← comp_eq_sum_le, seriesPow_comp G hH s]
end CommSemiringComp
/-- Univariate projection intertwines duplicial composition with `PowerSeries.subst`. -/
theorem project_comp [CommRing A] (F : TreeSeries A) {G : TreeSeries A} (hG : G .nil = 0) :
    project (comp F G) = (project F).subst (project G) := by
  ext m; rw [coeff_project,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hG])),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
  · rw [Finset.sum_congr rfl fun _ hu ↦ by rw [comp_apply, mem_treesOfNumNodesEq.mp hu],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm, smul_eq_mul, coeff_project, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [← Finset.mul_sum, ← mem_treesOfNumNodesEq.mp ht, ← project_seriesPow G t, coeff_project]
  · intro d hd; rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt; refine hd ?_
    rw [show PowerSeries.coeff m ((project G) ^ d) = 0 by
      rw [show (project G) ^ d = project (seriesPow G (leftComb d)) by simp, coeff_project]
      exact Finset.sum_eq_zero fun _ hu ↦
        seriesPow_eq_zero_of_lt hG (by rw [mem_treesOfNumNodesEq.mp hu, numNodes_leftComb]; omega),
      smul_zero]
section RingComp
variable [Ring A]
theorem comp_neg_left (F G : TreeSeries A) : comp (-F) G = -comp F G := by ext u; simp [comp_apply]
theorem comp_sub_left (F₁ F₂ G : TreeSeries A) : comp (F₁ - F₂) G = comp F₁ G - comp F₂ G := by
  rw [sub_eq_add_neg, comp_add_left, comp_neg_left, ← sub_eq_add_neg]
/-- Recursive left inverse for formal duplicial composition. -/
def diffInv (F : TreeSeries A) (u : BinaryTree Unit) : A :=
  if u = .nil then 0
  else if u = corolla then 1
  else -((Finset.range u.numNodes).attach.sum fun n ↦
    ∑ t ∈ (BinaryTree.treesOfNumNodesEq n.1).attach, diffInv F t.1 * seriesPow F t.1 u)
termination_by u.numNodes
decreasing_by
  have := BinaryTree.mem_treesOfNumNodesEq.mp t.2; have := Finset.mem_range.mp n.2; omega
@[simp] theorem diffInv_nil (F : TreeSeries A) : diffInv F .nil = 0 := by rw [diffInv]; simp
@[simp] theorem diffInv_corolla (F : TreeSeries A) : diffInv F BinaryTree.corolla = 1 := by
  rw [diffInv]; simp [corolla_ne_nil]
theorem diffInv_of_ne (F : TreeSeries A) {u : BinaryTree Unit} (hu0 : u ≠ .nil)
    (hu1 : u ≠ BinaryTree.corolla) :
    diffInv F u = -∑ n ∈ Finset.range u.numNodes,
      ∑ t ∈ BinaryTree.treesOfNumNodesEq n, diffInv F t * seriesPow F t u := by
  rw [diffInv]; simp only [hu0, hu1, ↓reduceIte]; congr 1
  rw [← Finset.sum_attach (s := Finset.range u.numNodes)]
  exact Finset.sum_congr rfl fun n _ ↦
    Finset.sum_attach (BinaryTree.treesOfNumNodesEq n.1) (fun t ↦ diffInv F t * seriesPow F t u)
/-- Left compositional inverse law `comp (diffInv F) F = corollaSeries`. -/
theorem comp_diffInv_left {F : TreeSeries A} (hF0 : F .nil = 0)
    (hF1 : F BinaryTree.corolla = 1) : comp (diffInv F) F = corollaSeries := by
  ext u
  if hu0 : u = .nil then subst hu0; simp [nil_ne_corolla]
  else if hu1 : u = corolla then subst hu1; simp [hF1]
  else
    rw [corollaSeries_apply, ite_eq_right hu1, comp_apply, Finset.sum_range_succ,
      Finset.sum_eq_single u (fun _ ht htu ↦ by
        rw [seriesPow_eq_of_numNodes_eq hF0 hF1 (mem_treesOfNumNodesEq.mp ht),
          ite_eq_right (Ne.symm htu), mul_zero])
        (fun h ↦ absurd (mem_treesOfNumNodesEq_numNodes u) h),
      seriesPow_eq_of_numNodes_eq hF0 hF1 rfl]
    simp [diffInv_of_ne F hu0 hu1]
end RingComp
/-- Strong inductive uniqueness for tree series. -/
theorem eq_of_inductive {F G : TreeSeries A}
    (hstep : ∀ u : BinaryTree Unit,
      (∀ w : BinaryTree Unit, w.numNodes < u.numNodes → F w = G w) → F u = G u) : F = G := by
  ext u; induction hn : u.numNodes using Nat.strong_induction_on generalizing u with
  | ind _ ih => exact hstep u fun w hw ↦ ih w.numNodes (hn ▸ hw) w rfl
/-- Strong inductive uniqueness for tree series agreeing on `.nil` and `corolla`. -/
theorem eq_of_inductive_of_corolla {F G : TreeSeries A}
    (h0 : F .nil = G .nil) (h1 : F BinaryTree.corolla = G BinaryTree.corolla)
    (hstep : ∀ u : BinaryTree Unit, 2 ≤ u.numNodes →
      (∀ w : BinaryTree Unit, w.numNodes < u.numNodes → F w = G w) → F u = G u) : F = G :=
  eq_of_inductive fun u ih ↦
    if hnil : u = .nil then hnil ▸ h0
    else if hcor : u = corolla then hcor ▸ h1
    else
      have := one_le_numNodes_iff_ne_nil.mpr hnil
      have : u.numNodes ≠ 1 := fun h ↦ hcor (numNodes_eq_one_iff.mp h)
      hstep u (by omega) ih
end Comp

/-! ### Suspension involution on tree series -/

variable {A : Type*} [Ring A]
/-- Suspension involution `(suspend F)(t) = (-1)^{|t| - 1} F(t)` on formal tree series. -/
def suspend (F : TreeSeries A) : TreeSeries A := fun t ↦ (-1 : A) ^ (t.numNodes - 1) * F t
@[simp, grind =] theorem suspend_apply (F : TreeSeries A) (t : BinaryTree Unit) :
    suspend F t = (-1 : A) ^ (t.numNodes - 1) * F t := rfl
theorem suspend_nil (F : TreeSeries A) : suspend F .nil = F .nil := by simp [suspend]
theorem suspend_corolla (F : TreeSeries A) :
    suspend F BinaryTree.corolla = F BinaryTree.corolla := by simp [suspend]
@[simp] theorem suspend_suspend (F : TreeSeries A) : suspend (suspend F) = F := by
  ext t; rw [suspend_apply, suspend_apply, ← mul_assoc, ← (Commute.refl (-1 : A)).mul_pow]; simp
private lemma neg_one_pow_mul (k : ℕ) (x : A) : (-1 : A) ^ k * x = ((-1 : ℤ) ^ k) • x := by
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
private lemma suspend_convMul (S : ConvSpec) {F G : TreeSeries A} (hF : F .nil = 0)
    (hG : G .nil = 0) : suspend (convMul S F G) = -convMul S (suspend F) (suspend G) := by
  ext t
  change (-1 : A) ^ (t.numNodes - 1) * ((S.decomp t).map fun p ↦ F p.1 * G p.2).sum =
    -((S.decomp t).map fun p ↦ suspend F p.1 * suspend G p.2).sum
  rw [neg_one_pow_mul, ← list_sum_smul, ← list_sum_neg]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  if h1 : p.1 = .nil then simp [h1, hF]
  else if h2 : p.2 = .nil then simp [h2, hG]
  else
    have := one_le_numNodes_iff_ne_nil.mpr h1; have := one_le_numNodes_iff_ne_nil.mpr h2
    have hsum : p.1.numNodes + p.2.numNodes = t.numNodes := by rw [← S.numNodes_op, S.mem_iff.mp hp]
    simp only [suspend_apply, neg_one_pow_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← neg_smul,
      show t.numNodes - 1 = (p.1.numNodes - 1) + (p.2.numNodes - 1) + 1 by omega, pow_succ,
      pow_add, mul_neg_one]; congr 1; ring
/-- Suspension anti-distributes over `overMul` on zero-constant tree series. -/
theorem suspend_overMul {F G : TreeSeries A} (hF : F .nil = 0) (hG : G .nil = 0) :
    suspend (overMul F G) = -overMul (suspend F) (suspend G) := suspend_convMul overConvSpec hF hG
/-- Suspension anti-distributes over `underMul` on zero-constant tree series. -/
theorem suspend_underMul {F G : TreeSeries A} (hF : F .nil = 0) (hG : G .nil = 0) :
    suspend (underMul F G) = -underMul (suspend F) (suspend G) :=
  suspend_convMul underConvSpec hF hG
private lemma suspend_seriesPow {B : TreeSeries A} (hB : B .nil = 0) {t : BinaryTree Unit}
    (ht : t ≠ .nil) :
    suspend (seriesPow B t) = ((-1 : ℤ) ^ (t.numNodes - 1)) • seriesPow (suspend B) t := by
  induction t using BinaryTree.unitRecOn with
  | base => exact absurd rfl ht
  | ind l r ihl ihr =>
    have hR : suspend (underMul B (seriesPow B r)) =
        ((-1 : ℤ) ^ r.numNodes) • underMul (suspend B) (seriesPow (suspend B) r) :=
      if hr : r = .nil then by subst hr; simp
      else by
        have := one_le_numNodes_iff_ne_nil.mpr hr
        rw [suspend_underMul hB (seriesPow_nil_of_ne_nil hB hr), ihr hr, underMul_smul, ← neg_smul]
        congr 1; conv_rhs => rw [show r.numNodes = r.numNodes - 1 + 1 by omega]
        rw [pow_succ, mul_neg_one]
    have hexp : (l △ r).numNodes - 1 = l.numNodes + r.numNodes := by simp [numNodes]
    if hl : l = .nil then subst hl; simpa [hexp] using hR
    else
      have := one_le_numNodes_iff_ne_nil.mpr hl
      rw [seriesPow_node, suspend_overMul (seriesPow_nil_of_ne_nil hB hl) (by simp [hB]),
        ihl hl, hR, smul_overMul, overMul_smul, ← neg_smul, smul_smul, seriesPow_node]
      congr 1; rw [hexp, show l.numNodes + r.numNodes = (l.numNodes - 1) + r.numNodes + 1 by omega,
        pow_succ, pow_add]; ring
/-- Suspension is a homomorphism for formal duplicial composition on zero-constant series. -/
theorem suspend_comp {F G : TreeSeries A} (hF : F .nil = 0) (hG : G .nil = 0) :
    suspend (comp F G) = comp (suspend F) (suspend G) := by
  ext u; rw [suspend_apply, neg_one_pow_mul, comp_eq_sum_le, comp_eq_sum_le, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ if ht : t = .nil then by subst ht; simp [hF] else by
    rw [← mul_smul_comm, ← neg_one_pow_mul, ← suspend_apply, suspend_seriesPow hG ht,
      Pi.smul_apply, mul_smul_comm, ← smul_mul_assoc, ← neg_one_pow_mul, ← suspend_apply]
end TreeSeries

/-! ### Formal duplicial diffeomorphism group (`DiffGroup`) and line diffeomorphisms -/

/-- The group `DiffSeries A` ($G^{\mathrm{dif}}$) of formal diffeomorphisms on a line. -/
@[ext] structure DiffSeries (A : Type*) [Semiring A] where
  /-- Underlying univariate formal power series. -/
  val : A⟦X⟧
  /-- Vanishing constant term `constantCoeff val = 0`. -/
  constantCoeff_eq_zero : PowerSeries.constantCoeff val = 0
  /-- Tangent-to-identity linear term `coeff 1 val = 1`. -/
  coeff_one_eq_one : PowerSeries.coeff 1 val = 1

namespace DiffSeries
attribute [simp] constantCoeff_eq_zero coeff_one_eq_one
variable {A : Type*} [CommRing A]
theorem hasSubst (f : DiffSeries A) : PowerSeries.HasSubst f.val :=
  PowerSeries.HasSubst.of_constantCoeff_zero' f.constantCoeff_eq_zero
private lemma coeff_one_subst {f g : A⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.coeff 1 (f.subst g) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_single _ 1 fun d hd ↦ by match d with
      | 0 => simp | 1 => exact absurd rfl hd
      | k + 2 =>
        obtain ⟨_, rfl⟩ := PowerSeries.X_dvd_iff.mpr hg
        rw [mul_pow, pow_add, mul_comm (PowerSeries.X ^ k), mul_assoc, PowerSeries.coeff_X_pow_mul']
        simp]; simp
/-- Group structure on `DiffSeries A` under formal power series substitution. -/
instance instGroup : Group (DiffSeries A) where
  one := ⟨PowerSeries.X, PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X⟩
  mul f g := ⟨f.val.subst g.val,
    PowerSeries.constantCoeff_subst_eq_zero g.constantCoeff_eq_zero f.val f.constantCoeff_eq_zero,
    by simp [coeff_one_subst g.constantCoeff_eq_zero]⟩
  inv f := ⟨f.val.substInvOfIsUnit (by simp), PowerSeries.constantCoeff_substInvOfIsUnit _ _, by
    rw [PowerSeries.coeff_one_substInvOfIsUnit,
      show (show IsUnit (PowerSeries.coeff 1 f.val) by simp).unit = 1 by ext; simp]; simp⟩
  mul_assoc f g h := by ext1; exact PowerSeries.subst_comp_subst_apply g.hasSubst h.hasSubst f.val
  one_mul f := by ext1; exact PowerSeries.subst_X f.hasSubst
  mul_one f := by ext1; exact PowerSeries.X_subst f.val
  inv_mul_cancel f := by
    ext1; exact f.val.subst_substInvOfIsUnit_left f.constantCoeff_eq_zero (by simp)
@[simp] theorem one_val : (1 : DiffSeries A).val = PowerSeries.X := rfl
@[simp] theorem mul_val (f g : DiffSeries A) : (f * g).val = f.val.subst g.val := rfl
end DiffSeries

/-- The formal duplicial diffeomorphism group `DiffGroup A` ($G^{\mathrm{dif}}_Y$). -/
@[ext] structure DiffGroup (A : Type*) [Zero A] [One A] where
  /-- Underlying formal tree series. -/
  val : TreeSeries A
  /-- Vanishing leaf-tree coefficient `val .nil = 0`. -/
  coeff_nil : val .nil = 0
  /-- Unit corolla coefficient `val corolla = 1`. -/
  coeff_corolla : val BinaryTree.corolla = 1

namespace DiffGroup
attribute [simp] coeff_nil coeff_corolla
section CommSemiring
variable {A : Type*} [CommSemiring A]
/-- Monoid structure on `DiffGroup A` under formal duplicial composition. -/
instance instMonoid : Monoid (DiffGroup A) where
  one := ⟨TreeSeries.corollaSeries, TreeSeries.corollaSeries_nil, TreeSeries.corollaSeries_corolla⟩
  mul F G := ⟨TreeSeries.comp F.val G.val, by simp, by simp⟩
  mul_assoc F G H := by ext1; exact TreeSeries.comp_assoc F.val G.coeff_nil H.coeff_nil
  one_mul F := by ext1; exact TreeSeries.comp_corollaSeries_left F.coeff_nil
  mul_one F := by ext1; exact TreeSeries.comp_corollaSeries_right F.val
@[simp] theorem one_val : (1 : DiffGroup A).val = TreeSeries.corollaSeries := rfl
@[simp] theorem mul_val (F G : DiffGroup A) : (F * G).val = TreeSeries.comp F.val G.val := rfl
end CommSemiring
section CommRing
variable {A : Type*} [CommRing A]
/-- Group structure on `DiffGroup A` under formal duplicial composition. -/
instance instGroup : Group (DiffGroup A) where
  inv F := ⟨TreeSeries.diffInv F.val, TreeSeries.diffInv_nil F.val,
    TreeSeries.diffInv_corolla F.val⟩
  inv_mul_cancel F := by ext1; exact TreeSeries.comp_diffInv_left F.coeff_nil F.coeff_corolla
/-- The suspension involution `F ↦ suspend F` as a group automorphism of `DiffGroup A`. -/
def suspendAut : DiffGroup A ≃* DiffGroup A where
  toFun F := ⟨TreeSeries.suspend F.val, by simp, by simp⟩
  invFun F := ⟨TreeSeries.suspend F.val, by simp, by simp⟩
  left_inv F := by ext1; exact TreeSeries.suspend_suspend F.val
  right_inv F := by ext1; exact TreeSeries.suspend_suspend F.val
  map_mul' F G := by ext1; exact TreeSeries.suspend_comp F.coeff_nil G.coeff_nil
@[simp] theorem suspendAut_val (F : DiffGroup A) :
    (suspendAut F).val = TreeSeries.suspend F.val := rfl
@[simp] theorem suspendAut_symm : (suspendAut (A := A)).symm = suspendAut := rfl
theorem suspendAut_involutive : Function.Involutive (suspendAut (A := A)) :=
  fun F ↦ by ext1; exact TreeSeries.suspend_suspend F.val
/-- Surjective group homomorphism projecting `DiffGroup A` onto `DiffSeries A`. -/
def projectHom : DiffGroup A →* DiffSeries A where
  toFun F := ⟨TreeSeries.project F.val, by simp, by simp⟩
  map_one' := by ext1; exact TreeSeries.project_corollaSeries
  map_mul' F G := by ext1; exact TreeSeries.project_comp F.val G.coeff_nil
@[simp] theorem projectHom_val (F : DiffGroup A) :
    (projectHom F).val = TreeSeries.project F.val := rfl
/-- Surjectivity of `DiffGroup.projectHom` onto `DiffSeries A`. -/
theorem projectHom_surjective : Function.Surjective (projectHom (A := A)) := fun f ↦
  ⟨⟨TreeSeries.ofLeftComb f.val, by simp, by simp⟩,
    by ext1; exact TreeSeries.project_ofLeftComb f.val⟩

/-! ### Canonical subgroups of `DiffGroup A` -/

private lemma mem_rho_iff_exists_over (F : DiffGroup A) :
    (∀ t : BinaryTree Unit, t.right ≠ .nil → F.val t = 0) ↔
      ∃ U : OverGroup A, F.val = TreeSeries.overMul U.val TreeSeries.corollaSeries := by
  refine ⟨fun h ↦ ⟨⟨fun l ↦ F.val (l △ .nil), by simpa [corolla_def] using F.coeff_corolla⟩, ?_⟩,
    fun ⟨_, hU⟩ _ ht ↦ by rw [hU, TreeSeries.overMul_corollaSeries_eq_zero _ (Or.inr ht)]⟩
  ext t; cases t with
  | nil => rw [F.coeff_nil, TreeSeries.overMul_corollaSeries_eq_zero _ (Or.inl rfl)]
  | node _ _ r => cases r with
    | nil => rw [TreeSeries.overMul_corollaSeries_node_nil]
    | node _ _ _ =>
      rw [h _ (by simp), TreeSeries.overMul_corollaSeries_eq_zero _ (Or.inr (by simp))]
private lemma mem_lambda_iff_exists_under (F : DiffGroup A) :
    (∀ t : BinaryTree Unit, t.left ≠ .nil → F.val t = 0) ↔
      ∃ U : UnderGroup A, F.val = TreeSeries.underMul TreeSeries.corollaSeries U.val := by
  refine ⟨fun h ↦ ⟨⟨fun r ↦ F.val (.nil △ r), by simpa [corolla_def] using F.coeff_corolla⟩, ?_⟩,
    fun ⟨_, hU⟩ _ ht ↦ by rw [hU, TreeSeries.corollaSeries_underMul_eq_zero _ (Or.inr ht)]⟩
  ext t; cases t with
  | nil => rw [F.coeff_nil, TreeSeries.corollaSeries_underMul_eq_zero _ (Or.inl rfl)]
  | node _ l _ => cases l with
    | nil => rw [TreeSeries.corollaSeries_underMul_nil_node]
    | node _ _ _ =>
      rw [h _ (by simp), TreeSeries.corollaSeries_underMul_eq_zero _ (Or.inr (by simp))]
private lemma supported_mul_mem {P : BinaryTree Unit → Prop}
    (hpow : ∀ {B : TreeSeries A}, B .nil = 0 → (∀ t, ¬ P t → B t = 0) →
      ∀ {t u : BinaryTree Unit}, P t → ¬ P u → TreeSeries.seriesPow B t u = 0)
    {F G : DiffGroup A} (hF : ∀ t, ¬ P t → F.val t = 0) (hG : ∀ t, ¬ P t → G.val t = 0)
    {u : BinaryTree Unit} (hu : ¬ P u) : (F * G).val u = 0 := by
  rw [mul_val, TreeSeries.comp_apply]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases ht : P t <;> simp [hF, hpow G.coeff_nil hG, ht, hu]
private lemma supported_inv_mem {P : BinaryTree Unit → Prop} (hcor : P corolla)
    (hpow : ∀ {B : TreeSeries A}, B .nil = 0 → (∀ t, ¬ P t → B t = 0) →
      ∀ {t u : BinaryTree Unit}, P t → ¬ P u → TreeSeries.seriesPow B t u = 0)
    {F : DiffGroup A} (hF : ∀ t, ¬ P t → F.val t = 0) : ∀ u, ¬ P u → F⁻¹.val u = 0 := by
  intro u; induction hnum : u.numNodes using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    intro hu; have hmul := congrFun (congrArg DiffGroup.val (inv_mul_cancel F)) u
    rw [mul_val, one_val, TreeSeries.corollaSeries_apply,
      ite_eq_right (fun (h : u = corolla) ↦ hu (h ▸ hcor)), TreeSeries.comp_apply,
      Finset.sum_range_succ, Finset.sum_eq_single u (fun _ ht htu ↦ by
        rw [TreeSeries.seriesPow_eq_of_numNodes_eq F.coeff_nil F.coeff_corolla
          (mem_treesOfNumNodesEq.mp ht), ite_eq_right (Ne.symm htu), mul_zero])
        (fun h ↦ absurd (mem_treesOfNumNodesEq_numNodes u) h),
      TreeSeries.seriesPow_eq_of_numNodes_eq F.coeff_nil F.coeff_corolla rfl,
      Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun t ht ↦ by
        by_cases htp : P t
        · rw [hpow F.coeff_nil hF htp hu, mul_zero]
        · rw [ih t.numNodes (hnum ▸ (mem_treesOfNumNodesEq.mp ht).symm ▸ Finset.mem_range.mp hn)
            t rfl htp, zero_mul]] at hmul
    simpa using hmul
private lemma seriesPow_comb_zero (S : ConvSpec) (comb : ℕ → BinaryTree Unit)
    (h0 : comb 0 = .nil) (h1 : comb 1 = corolla)
    (hadd : ∀ a b, comb (a + b) = S.op (comb a) (comb b))
    {B : TreeSeries A} (hpow : ∀ t₁ t₂, TreeSeries.seriesPow B (S.op t₁ t₂) =
      TreeSeries.convMul S (TreeSeries.seriesPow B t₁) (TreeSeries.seriesPow B t₂))
    (hB : ∀ t, (¬ ∃ n, t = comb n) → B t = 0) {t u : BinaryTree Unit}
    (ht : ∃ n, t = comb n) (hu : ¬ ∃ n, u = comb n) : TreeSeries.seriesPow B t u = 0 := by
  rcases ht with ⟨n, rfl⟩; induction n generalizing u with
  | zero => rw [h0]; exact TreeSeries.one_of_ne_nil fun h ↦ hu ⟨0, h.trans h0.symm⟩
  | succ k ih =>
    rw [hadd k 1, h1, hpow, TreeSeries.seriesPow_corolla]
    refine List.sum_eq_zero fun _ hy ↦ ?_; rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
    if h1p : ∃ a, p.1 = comb a then
      if h2p : ∃ b, p.2 = comb b then
        rcases h1p with ⟨a, ha⟩; rcases h2p with ⟨b, hb⟩
        exact absurd ⟨a + b, by rw [hadd, ← ha, ← hb, S.mem_iff.mp hp]⟩ hu
      else rw [hB p.2 h2p, mul_zero]
    else rw [ih h1p, zero_mul]
end CommRing
/-- The subgroup `DiffGroup.rhoSubgroup A` ($G^\rho_Y = G^\gamma / \treeA$). -/
def rhoSubgroup (A : Type*) [CommRing A] : Subgroup (DiffGroup A) where
  carrier := { F : DiffGroup A | ∀ t : BinaryTree Unit, t.right ≠ .nil → F.val t = 0 }
  one_mem' t ht := by simp [show t ≠ corolla from fun h ↦ ht (h ▸ rfl)]
  mul_mem' {F G} hF hG := by
    obtain ⟨U, hU⟩ := (mem_rho_iff_exists_over F).mp hF
    obtain ⟨V, hV⟩ := (mem_rho_iff_exists_over G).mp hG
    exact (mem_rho_iff_exists_over _).mpr ⟨⟨TreeSeries.overMul (TreeSeries.comp U.val G.val) V.val,
      by simp⟩, by rw [mul_val, hU, TreeSeries.overMul_comp _ _ G.coeff_nil,
        TreeSeries.comp_corollaSeries_left G.coeff_nil, hV, TreeSeries.overMul_assoc]⟩
  inv_mem' {F} hF := by
    obtain ⟨U, hU⟩ := (mem_rho_iff_exists_over F).mp hF
    let W : OverGroup A := ⟨TreeSeries.comp U.val F⁻¹.val, by simp⟩
    have hWF : TreeSeries.overMul W.val F⁻¹.val = TreeSeries.corollaSeries := by
      have hmul := congrArg DiffGroup.val (mul_inv_cancel F)
      rwa [mul_val, one_val, hU, TreeSeries.overMul_comp _ _ F⁻¹.coeff_nil,
        TreeSeries.comp_corollaSeries_left F⁻¹.coeff_nil] at hmul
    exact (mem_rho_iff_exists_over _).mpr ⟨W⁻¹, by rw [← TreeSeries.one_overMul F⁻¹.val,
      ← OverGroup.one_val, ← inv_mul_cancel W, OverGroup.mul_val, TreeSeries.overMul_assoc, hWF]⟩
/-- The subgroup `DiffGroup.lambdaSubgroup A` ($G^\lambda_Y = \treeA \backslash G^e$). -/
def lambdaSubgroup (A : Type*) [CommRing A] : Subgroup (DiffGroup A) where
  carrier := { F : DiffGroup A | ∀ t : BinaryTree Unit, t.left ≠ .nil → F.val t = 0 }
  one_mem' t ht := by simp [show t ≠ corolla from fun h ↦ ht (h ▸ rfl)]
  mul_mem' {F G} hF hG := by
    obtain ⟨U, hU⟩ := (mem_lambda_iff_exists_under F).mp hF
    obtain ⟨V, hV⟩ := (mem_lambda_iff_exists_under G).mp hG
    exact (mem_lambda_iff_exists_under _).mpr ⟨⟨TreeSeries.underMul V.val (TreeSeries.comp U.val
      G.val), by simp⟩, by rw [mul_val, hU, TreeSeries.underMul_comp _ _ G.coeff_nil,
        TreeSeries.comp_corollaSeries_left G.coeff_nil, hV, TreeSeries.underMul_assoc]⟩
  inv_mem' {F} hF := by
    obtain ⟨U, hU⟩ := (mem_lambda_iff_exists_under F).mp hF
    let W : UnderGroup A := ⟨TreeSeries.comp U.val F⁻¹.val, by simp⟩
    have hFW : TreeSeries.underMul F⁻¹.val W.val = TreeSeries.corollaSeries := by
      have hmul := congrArg DiffGroup.val (mul_inv_cancel F)
      rwa [mul_val, one_val, hU, TreeSeries.underMul_comp _ _ F⁻¹.coeff_nil,
        TreeSeries.comp_corollaSeries_left F⁻¹.coeff_nil] at hmul
    exact (mem_lambda_iff_exists_under _).mpr ⟨W⁻¹, by rw [← TreeSeries.underMul_one F⁻¹.val,
      ← UnderGroup.one_val, ← mul_inv_cancel W, UnderGroup.mul_val, ← TreeSeries.underMul_assoc,
      hFW]⟩
/-- The subgroup `DiffGroup.leftCombSubgroup A` of diffeomorphisms supported on left combs. -/
def leftCombSubgroup (A : Type*) [CommRing A] : Subgroup (DiffGroup A) where
  carrier := { F : DiffGroup A | ∀ t : BinaryTree Unit, ¬ IsLeftComb t → F.val t = 0 }
  one_mem' t ht := by simp [show t ≠ corolla from fun h ↦ ht ⟨1, h⟩]
  mul_mem' hF hG _ hu := by
    exact supported_mul_mem (fun _ ↦ seriesPow_comb_zero overConvSpec leftComb rfl leftComb_one
      leftComb_add (TreeSeries.seriesPow_over _)) hF hG hu
  inv_mem' hF := by
    exact supported_inv_mem ⟨1, rfl⟩ (fun _ ↦ seriesPow_comb_zero overConvSpec leftComb rfl
      leftComb_one leftComb_add (TreeSeries.seriesPow_over _)) hF
/-- The subgroup `DiffGroup.rightCombSubgroup A` of diffeomorphisms supported on right combs. -/
def rightCombSubgroup (A : Type*) [CommRing A] : Subgroup (DiffGroup A) where
  carrier := { F : DiffGroup A | ∀ t : BinaryTree Unit, ¬ IsRightComb t → F.val t = 0 }
  one_mem' t ht := by simp [show t ≠ corolla from fun h ↦ ht ⟨1, h⟩]
  mul_mem' hF hG _ hu := by
    exact supported_mul_mem (fun h0 ↦ seriesPow_comb_zero underConvSpec rightComb rfl rightComb_one
      rightComb_add (TreeSeries.seriesPow_under h0)) hF hG hu
  inv_mem' hF := by
    exact supported_inv_mem ⟨1, rfl⟩ (fun h0 ↦ seriesPow_comb_zero underConvSpec rightComb rfl
      rightComb_one rightComb_add (TreeSeries.seriesPow_under h0)) hF
variable {A : Type*} [CommRing A]
@[simp] theorem mem_rhoSubgroup_iff {F : DiffGroup A} :
    F ∈ rhoSubgroup A ↔ ∀ t : BinaryTree Unit, t.right ≠ .nil → F.val t = 0 := Iff.rfl
theorem mem_rhoSubgroup_iff_exists_over {F : DiffGroup A} :
    F ∈ rhoSubgroup A ↔
      ∃ U : OverGroup A, F.val = TreeSeries.overMul U.val TreeSeries.corollaSeries :=
  mem_rho_iff_exists_over F
@[simp] theorem mem_lambdaSubgroup_iff {F : DiffGroup A} :
    F ∈ lambdaSubgroup A ↔ ∀ t : BinaryTree Unit, t.left ≠ .nil → F.val t = 0 := Iff.rfl
theorem mem_lambdaSubgroup_iff_exists_under {F : DiffGroup A} :
    F ∈ lambdaSubgroup A ↔
      ∃ U : UnderGroup A, F.val = TreeSeries.underMul TreeSeries.corollaSeries U.val :=
  mem_lambda_iff_exists_under F
@[simp] theorem mem_leftCombSubgroup_iff {F : DiffGroup A} :
    F ∈ leftCombSubgroup A ↔ ∀ t : BinaryTree Unit, ¬ IsLeftComb t → F.val t = 0 := Iff.rfl
@[simp] theorem mem_rightCombSubgroup_iff {F : DiffGroup A} :
    F ∈ rightCombSubgroup A ↔ ∀ t : BinaryTree Unit, ¬ IsRightComb t → F.val t = 0 := Iff.rfl
theorem leftCombSubgroup_le_rhoSubgroup : leftCombSubgroup A ≤ rhoSubgroup A := fun _ hF _ ht ↦
  hF _ fun ⟨n, hn⟩ ↦ by subst hn; cases n <;> exact ht rfl
theorem rightCombSubgroup_le_lambdaSubgroup : rightCombSubgroup A ≤ lambdaSubgroup A :=
  fun _ hF _ ht ↦ hF _ fun ⟨n, hn⟩ ↦ by subst hn; cases n <;> exact ht rfl
end DiffGroup

/-! ### The `α`-parametrization and subgroup `DiffGroup.alphaSubgroup A` -/

namespace TreeSeries
variable {A : Type*} [CommRing A]
/-- The denominator element `1 - Y \ S` in `OverGroup A` defining `alphaMap S`. -/
def alphaDenom (S : TreeSeries A) : OverGroup A :=
  ⟨one - underMul corollaSeries S, by simp [nil_ne_corolla]⟩
/-- The parametrization `S ↦ (1 - Y \ S)⁻¹ / Y` of `DiffGroup.alphaSubgroup A` ($G^\alpha$). -/
def alphaMap (S : TreeSeries A) : DiffGroup A :=
  ⟨overMul (alphaDenom S)⁻¹.val corollaSeries, overMul_corollaSeries_eq_zero _ (Or.inl rfl),
    by rw [corolla_def, overMul_corollaSeries_node_nil, OverGroup.coeff_nil]⟩
theorem alphaMap_val (S : TreeSeries A) :
    (alphaMap S).val = overMul (alphaDenom S)⁻¹.val corollaSeries := rfl
/-- Fundamental defining relation `(1 - Y \ S) / α_S = Y`. -/
theorem one_sub_corolla_underMul_overMul_alphaMap (S : TreeSeries A) :
    overMul (one - underMul corollaSeries S) (alphaMap S).val = corollaSeries := by
  change overMul (alphaDenom S).val (overMul (alphaDenom S)⁻¹.val corollaSeries) = corollaSeries
  rw [← overMul_assoc, ← OverGroup.mul_val, mul_inv_cancel, OverGroup.one_val, one_overMul]
@[simp] theorem alphaMap_zero : alphaMap (0 : TreeSeries A) = 1 := by
  have h1 : alphaDenom (0 : TreeSeries A) = 1 := by ext1; simp [alphaDenom]
  ext1; rw [alphaMap_val, h1, inv_one, OverGroup.one_val, one_overMul]; rfl
/-- Exact closed-form composition law on `G^\alpha`: `α_S ∘ α_T = α_{T + S ∘ α_T}`. -/
theorem alphaMap_mul (S T : TreeSeries A) :
    alphaMap S * alphaMap T = alphaMap (T + comp S (alphaMap T).val) := by
  let V : OverGroup A := ⟨comp (alphaDenom S).val (alphaMap T).val, by simp⟩
  let V' : OverGroup A := ⟨comp (alphaDenom S)⁻¹.val (alphaMap T).val, by simp⟩
  have hVV' : V * V' = 1 := by
    ext1; rw [OverGroup.mul_val, OverGroup.one_val, ← overMul_comp _ _ (alphaMap T).coeff_nil,
      ← OverGroup.mul_val, mul_inv_cancel, OverGroup.one_val, comp_one_left]
  have hW : alphaDenom (T + comp S (alphaMap T).val) = alphaDenom T * V := by
    ext1; rw [OverGroup.mul_val]; dsimp only [alphaDenom, V]
    rw [comp_sub_left, comp_one_left, underMul_comp _ _ (alphaMap T).coeff_nil,
      comp_corollaSeries_left (alphaMap T).coeff_nil, overMul_sub, overMul_one,
      overMul_underMul_assoc (alphaMap T).coeff_nil,
      one_sub_corolla_underMul_overMul_alphaMap T, underMul_add, sub_sub]
  have hprod : overMul (alphaDenom (T + comp S (alphaMap T).val)).val
      (alphaMap S * alphaMap T).val = corollaSeries := by
    rw [hW, OverGroup.mul_val, DiffGroup.mul_val, alphaMap_val S,
      overMul_comp _ _ (alphaMap T).coeff_nil, comp_corollaSeries_left (alphaMap T).coeff_nil]
    change overMul (overMul (alphaDenom T).val V.val) (overMul V'.val (alphaMap T).val) = _
    rw [overMul_assoc, ← overMul_assoc V.val, ← OverGroup.mul_val, hVV', OverGroup.one_val,
      one_overMul]; exact one_sub_corolla_underMul_overMul_alphaMap T
  ext1; rw [← one_overMul (alphaMap S * alphaMap T).val, ← OverGroup.one_val,
    ← inv_mul_cancel (alphaDenom (T + comp S (alphaMap T).val)), OverGroup.mul_val,
    overMul_assoc, hprod]; rfl
/-- Exact closed-form inverse formula on `G^\alpha`: `(α_S)⁻¹ = α_{- S ∘ α_S⁻¹}`. -/
theorem alphaMap_inv (S : TreeSeries A) :
    (alphaMap S)⁻¹ = alphaMap (-comp S (alphaMap S)⁻¹.val) := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [alphaMap_mul, comp_neg_left, comp_assoc S (alphaMap S)⁻¹.coeff_nil (alphaMap S).coeff_nil,
    ← DiffGroup.mul_val, inv_mul_cancel, DiffGroup.one_val, comp_corollaSeries_right,
    add_neg_cancel, alphaMap_zero]
/-- Injectivity of the parameterization `TreeSeries.alphaMap`. -/
theorem alphaMap_injective : Function.Injective (alphaMap (A := A)) := fun S T hST ↦ by
  have hinv : (alphaDenom S)⁻¹ = (alphaDenom T)⁻¹ := by
    ext l; simpa [alphaMap_val] using congrFun (congrArg DiffGroup.val hST) (l △ .nil)
  ext r; simpa using congrFun (sub_right_inj.mp (congrArg OverGroup.val (inv_injective hinv)))
    (.nil △ r)
/-- Univariate projection identity `(1 - X · project S) · project (alphaMap S) = X`. -/
theorem project_alphaMap_mul (S : TreeSeries A) :
    (1 - PowerSeries.X * project S) * project (alphaMap S).val = PowerSeries.X := by
  simpa [project_sub, project_overMul, project_underMul] using
    congrArg project (one_sub_corolla_underMul_overMul_alphaMap S)
end TreeSeries

namespace DiffGroup
/-- The subgroup `DiffGroup.alphaSubgroup A` ($G^\alpha$) parametrized by `TreeSeries.alphaMap`. -/
def alphaSubgroup (A : Type*) [CommRing A] : Subgroup (DiffGroup A) where
  carrier := Set.range (TreeSeries.alphaMap (A := A))
  one_mem' := ⟨0, TreeSeries.alphaMap_zero⟩
  mul_mem' := by rintro _ _ ⟨S, rfl⟩ ⟨T, rfl⟩; exact ⟨_, (TreeSeries.alphaMap_mul S T).symm⟩
  inv_mem' := by rintro _ ⟨S, rfl⟩; exact ⟨_, (TreeSeries.alphaMap_inv S).symm⟩
variable {A : Type*} [CommRing A]
@[simp] theorem mem_alphaSubgroup_iff {F : DiffGroup A} :
    F ∈ alphaSubgroup A ↔ ∃ S : TreeSeries A, TreeSeries.alphaMap S = F := Iff.rfl
/-- Inclusion `alphaSubgroup A ≤ rhoSubgroup A` ($G^\alpha \subseteq G^\rho_Y$). -/
theorem alphaSubgroup_le_rhoSubgroup : alphaSubgroup A ≤ rhoSubgroup A := by
  rintro _ ⟨S, rfl⟩; exact mem_rhoSubgroup_iff_exists_over.mpr ⟨_, rfl⟩
/-- `alphaSubgroup A` is a strictly proper subgroup of `rhoSubgroup A` when `A` is nontrivial. -/
theorem alphaSubgroup_lt_rhoSubgroup [Nontrivial A] : alphaSubgroup A < rhoSubgroup A := by
  refine lt_of_le_of_ne alphaSubgroup_le_rhoSubgroup fun heq ↦ ?_
  let U : OverGroup A := ⟨TreeSeries.one + TreeSeries.basis (corolla △ .nil), by simp⟩
  let F : DiffGroup A := ⟨TreeSeries.overMul U.val TreeSeries.corollaSeries,
    TreeSeries.overMul_corollaSeries_eq_zero _ (Or.inl rfl),
    by rw [corolla_def, TreeSeries.overMul_corollaSeries_node_nil, OverGroup.coeff_nil]⟩
  rcases (heq ▸ mem_rhoSubgroup_iff_exists_over.mpr ⟨U, rfl⟩ : F ∈ alphaSubgroup A) with ⟨S, hS⟩
  have hU : (TreeSeries.alphaDenom S)⁻¹ = U := by
    ext l; simpa [F, TreeSeries.alphaMap_val] using congrFun (congrArg DiffGroup.val hS) (l △ .nil)
  have hmul : TreeSeries.alphaDenom S * U = 1 := by rw [← hU, mul_inv_cancel]
  have hcor : (TreeSeries.alphaDenom S).val corolla = 0 := by
    simpa [TreeSeries.overMul_apply, U, corolla_def] using
      congrFun (congrArg OverGroup.val hmul) corolla
  have hden2 : (TreeSeries.alphaDenom S).val (corolla △ .nil) = 0 := by
    simp [TreeSeries.alphaDenom,
      TreeSeries.corollaSeries_underMul_eq_zero S (t := corolla △ .nil) (Or.inr (by simp))]
  have h2 := congrFun (congrArg OverGroup.val hmul) (corolla △ .nil)
  simp only [OverGroup.mul_val, OverGroup.one_val, TreeSeries.overMul_apply, overDecomp_node,
    overDecomp_corolla, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, hcor, hden2] at h2
  simp [U, corolla_def] at h2
private lemma subgroup_lt_of_basis [Nontrivial A] {H K : Subgroup (DiffGroup A)} (hle : H ≤ K)
    {t₀ : BinaryTree Unit} (h0 : t₀ ≠ .nil) (h1 : t₀ ≠ corolla)
    (hK : (⟨TreeSeries.corollaSeries + TreeSeries.basis t₀,
      by simp [nil_ne_corolla, h0.symm], by simp [h1.symm]⟩ : DiffGroup A) ∈ K)
    (hH : ∀ F ∈ H, F.val t₀ = 0) : H < K :=
  lt_of_le_of_ne hle fun heq ↦ by have h := hH _ (heq ▸ hK); simp [h1] at h
/-- Properness witness `rhoSubgroup A < ⊤` over a nontrivial ring. -/
theorem rhoSubgroup_lt_top [Nontrivial A] : rhoSubgroup A < ⊤ :=
  subgroup_lt_of_basis le_top (t₀ := .nil △ corolla) (by simp) (by simp [corolla_def])
    (Subgroup.mem_top _) fun _ hF ↦ hF _ (by simp)
/-- Properness witness `lambdaSubgroup A < ⊤` over a nontrivial ring. -/
theorem lambdaSubgroup_lt_top [Nontrivial A] : lambdaSubgroup A < ⊤ :=
  subgroup_lt_of_basis le_top (t₀ := corolla △ .nil) (by simp) (by simp [corolla_def])
    (Subgroup.mem_top _) fun _ hF ↦ hF _ (by simp)
/-- Strictness witness `leftCombSubgroup A < rhoSubgroup A` over a nontrivial ring. -/
theorem leftCombSubgroup_lt_rhoSubgroup [Nontrivial A] : leftCombSubgroup A < rhoSubgroup A :=
  subgroup_lt_of_basis leftCombSubgroup_le_rhoSubgroup (t₀ := (.nil △ corolla) △ .nil)
    (by simp) (by simp [corolla_def]) (fun t ht ↦ by
      simp [show t ≠ corolla from (ht <| · ▸ rfl),
        show t ≠ (.nil △ corolla) △ .nil from (ht <| · ▸ rfl)])
    fun F hF ↦ hF _ fun ⟨n, hn⟩ ↦ by cases n with | zero => simp at hn | succ m => cases m <;>
      simp [corolla_def, leftComb_succ] at hn
/-- Strictness witness `rightCombSubgroup A < lambdaSubgroup A` over a nontrivial ring. -/
theorem rightCombSubgroup_lt_lambdaSubgroup [Nontrivial A] :
    rightCombSubgroup A < lambdaSubgroup A :=
  subgroup_lt_of_basis rightCombSubgroup_le_lambdaSubgroup (t₀ := .nil △ (corolla △ .nil))
    (by simp) (by simp [corolla_def]) (fun t ht ↦ by
      simp [show t ≠ corolla from (ht <| · ▸ rfl),
        show t ≠ .nil △ (corolla △ .nil) from (ht <| · ▸ rfl)])
    fun F hF ↦ hF _ fun ⟨n, hn⟩ ↦ by cases n with | zero => simp at hn | succ m => cases m <;>
      simp [corolla_def, rightComb_succ] at hn
end DiffGroup
end BinaryTree
