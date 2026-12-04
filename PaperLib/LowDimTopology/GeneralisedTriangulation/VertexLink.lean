/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.GeneralisedTriangulation.Basic
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Links, Ideal Vertices, and Four-Dimensional Dehn--Sommerville Equations

This module develops combinatorial vertex links of generalised triangulations and proves the
universal link--face incidence identity and four-dimensional Dehn--Sommerville equations:

1. **Corners and combinatorial vertex links**: `LowDimTopology.GeneralisedTriangulation.Corner`
   collects all pairs `(s, i)` of a simplex and local vertex whose `0`-face class equals `v`,
   and `LowDimTopology.GeneralisedTriangulation.vertexLink` constructs the `d`-dimensional
   vertex link triangulation `lk_T(v)` on `T.Corner v` using `Fin.succAboveEmb`.
2. **Closedness and face injectivity**: `isFacetClosed_vertexLink` and
   `isFaceInjective_vertexLink` show that `lk_T(v)` inherits empty real boundary and Regina face
   injectivity from `T`.
3. **Universal link--face incidence identity**: `sum_faceNumber_vertexLink` proves
   `∑ v : T.Face 0, (T.vertexLink v).faceNumber k = (k + 2) * T.faceNumber (k + 1)` for every
   face-injective `(d + 1)`-dimensional triangulation and `k ≤ d` by double-counting pointed
   `(k + 1)`-subsimplices modulo facet gluings.
4. **Four-dimensional Dehn--Sommerville equations**: `fourDim_two_mul_faceNumber_three`,
   `fourDim_three_mul_faceNumber_two`, `fourDim_sum_eulerChar_vertexLink`,
   `fourDim_faceNumber_four_eq`, and `fourDim_singleVertex_ideal_fVector` deduce the linear
   $f$-vector relations for closed face-injective four-dimensional triangulations whose edge-end
   links have Euler characteristic `2`, including the single-vertex ideal $f$-vector
   `(1, f₁, 4 f₁, 5 f₁, 2 f₁)` when `f₀ = 1` and `χ = 1`.

## Main declarations

* `LowDimTopology.GeneralisedTriangulation.Corner`,
  `LowDimTopology.GeneralisedTriangulation.linkPerm`,
  `LowDimTopology.GeneralisedTriangulation.vertexLink`: corners and combinatorial vertex link.
* `LowDimTopology.GeneralisedTriangulation.isFacetClosed_vertexLink`,
  `LowDimTopology.GeneralisedTriangulation.isFaceInjective_vertexLink`: inheritance of closedness
  and face injectivity.
* `LowDimTopology.GeneralisedTriangulation.sum_faceNumber_vertexLink`: universal link--face
  incidence identity.
* `LowDimTopology.GeneralisedTriangulation.fourDim_two_mul_faceNumber_three`,
  `LowDimTopology.GeneralisedTriangulation.fourDim_three_mul_faceNumber_two`,
  `LowDimTopology.GeneralisedTriangulation.fourDim_sum_eulerChar_vertexLink`,
  `LowDimTopology.GeneralisedTriangulation.fourDim_faceNumber_four_eq`,
  `LowDimTopology.GeneralisedTriangulation.fourDim_singleVertex_ideal_fVector`: four-dimensional
  Dehn--Sommerville and single-vertex $f$-vector theorems.
-/

@[expose] public section

open Finset

namespace LowDimTopology

namespace GeneralisedTriangulation

section LinkPerm

/-- Left inverse to `Fin.succAbove i` on `Fin (m + 2) \ {i}`. -/
def removeIndex {m : ℕ} : Fin (m + 2) → Fin (m + 2) → Fin (m + 1)
  | ⟨iv, hi⟩, ⟨yv, hy⟩ =>
    if h : yv < iv then ⟨yv, by have := hi; omega⟩
    else ⟨yv - 1, by have := hy; omega⟩

/-- Applying `i.succAbove` to `removeIndex i y` recovers `y` whenever `y ≠ i`. -/
theorem succAbove_removeIndex {m : ℕ} (i y : Fin (m + 2)) (hy : y ≠ i) :
    i.succAbove (removeIndex i y) = y := by
  have hne : y.1 ≠ i.1 := fun h ↦ hy (Fin.ext h)
  rcases i with ⟨iv, hi⟩
  rcases y with ⟨yv, hy⟩
  apply Fin.ext
  dsimp only [removeIndex] at hne ⊢
  split_ifs with h1
  · have hlt : (⟨yv, by have := hi; omega⟩ : Fin (m + 1)).castSucc < ⟨iv, hi⟩ :=
      (Fin.lt_def (a := (⟨yv, by have := hi; omega⟩ : Fin (m + 1)).castSucc) (b := ⟨iv, hi⟩)).mpr h1
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
  · have hle : ⟨iv, hi⟩ ≤ (⟨yv - 1, by have := hy; omega⟩ : Fin (m + 1)).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]
      dsimp only
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
    dsimp only
    omega

/-- `removeIndex i` is a left inverse to `i.succAbove`. -/
theorem removeIndex_succAbove {m : ℕ} (i : Fin (m + 2)) (x : Fin (m + 1)) :
    removeIndex i (i.succAbove x) = x := by
  apply Fin.ext
  by_cases hx : x.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    have hx' : x.1 < i.1 := Fin.lt_def.mp hx
    rcases i with ⟨iv, hi⟩
    dsimp only [removeIndex, Fin.val_castSucc] at hx' ⊢
    split_ifs
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hx)]
    have hle : i.1 ≤ x.1 := Fin.le_def.mp (not_lt.mp hx)
    rcases i with ⟨iv, hi⟩
    dsimp only [removeIndex, Fin.val_succ, Fin.val_castSucc] at hle ⊢
    split_ifs <;> dsimp only <;> omega

/-- The induced facet-gluing permutation `π_lk ∈ Perm (Fin (d + 1))` on the vertex link
corresponding to a permutation `π ∈ Perm (Fin (d + 2))` sending `i` to `i'`, uniquely
characterized by `i'.succAbove (π_lk x) = π (i.succAbove x)`. -/
def linkPerm {d : ℕ} (i i' : Fin (d + 2)) (π : Equiv.Perm (Fin (d + 2))) (hπ : π i = i') :
    Equiv.Perm (Fin (d + 1)) where
  toFun x := removeIndex i' (π (i.succAbove x))
  invFun y := removeIndex i (π.symm (i'.succAbove y))
  left_inv x := by
    dsimp only
    have hne : π (i.succAbove x) ≠ i' := by
      rw [← hπ]
      exact π.injective.ne (Fin.succAbove_ne i x)
    rw [succAbove_removeIndex _ _ hne, Equiv.symm_apply_apply, removeIndex_succAbove]
  right_inv y := by
    dsimp only
    have hπ' : π.symm i' = i := (Equiv.symm_apply_eq π).mpr hπ.symm
    have hne : π.symm (i'.succAbove y) ≠ i := by
      rw [← hπ']
      exact π.symm.injective.ne (Fin.succAbove_ne i' y)
    rw [succAbove_removeIndex _ _ hne, Equiv.apply_symm_apply, removeIndex_succAbove]

@[simp, grind =]
theorem succAbove_linkPerm {d : ℕ} (i i' : Fin (d + 2)) (π : Equiv.Perm (Fin (d + 2)))
    (hπ : π i = i') (x : Fin (d + 1)) :
    i'.succAbove (linkPerm i i' π hπ x) = π (i.succAbove x) := by
  have hne : π (i.succAbove x) ≠ i' := by
    rw [← hπ]
    exact π.injective.ne (Fin.succAbove_ne i x)
  exact succAbove_removeIndex _ _ hne

private theorem linkPerm_symm {d : ℕ} (i i' : Fin (d + 2)) (π : Equiv.Perm (Fin (d + 2)))
    (hπ : π i = i') :
    linkPerm i' i π.symm ((Equiv.symm_apply_eq π).mpr hπ.symm) = (linkPerm i i' π hπ).symm := by
  refine Equiv.ext fun y ↦ ?_
  apply Fin.succAbove_right_injective (p := i)
  rw [succAbove_linkPerm]
  have h := succAbove_linkPerm i i' π hπ ((linkPerm i i' π hπ).symm y)
  rw [Equiv.apply_symm_apply] at h
  exact (Equiv.symm_apply_eq π).mpr h

end LinkPerm

section VertexLinkDef

variable {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))

/-- A corner `(s, i)` of `T` incident to vertex `v ∈ F_0(T)`, i.e., a `(d + 1)`-simplex `s`
together with a local vertex index `i` whose `0`-face equivalence class equals `v`. -/
def Corner (v : T.Face 0) : Type :=
  { p : Fin n × Fin (d + 2) // Quotient.mk (T.faceSetoid 0) ⟨p.1, {p.2}, by simp⟩ = v }

noncomputable instance (v : T.Face 0) : Fintype (T.Corner v) := by
  classical
  exact Subtype.fintype _

/-- Transporting a corner `(s, i)` across a facet gluing `(s, f₁) ↦ (g.simplex, g.perm)` with
`f₁ ≠ i` yields a corner `(g.simplex, g.perm i)` in the same `0`-face equivalence class. -/
theorem corner_gluing_mem {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (c : T.Corner v) {f₁ : Fin (d + 2)} {g : FacetGluing n (d + 1)}
    (hg : T.gluing c.1.1 f₁ = some g) (hf₁ : f₁ ≠ c.1.2) :
    Quotient.mk (T.faceSetoid 0) ⟨g.simplex, {g.perm c.1.2}, by simp⟩ = v := by
  refine (Quotient.sound ?_).trans c.2
  apply Relation.EqvGen.symm
  apply Relation.EqvGen.rel
  refine ⟨f₁, g, hg, by simpa using hf₁, ?_⟩
  ext <;> simp

/-- The combinatorial vertex link `lk_T(v)` of a vertex `v ∈ F_0(T)` in a `(d + 1)`-dimensional
generalised triangulation `T`, forming a `d`-dimensional generalised triangulation on the corners
`T.Corner v`. -/
noncomputable def vertexLink (v : T.Face 0) :
    GeneralisedTriangulation (Fintype.card (T.Corner v)) d where
  gluing s' j :=
    let e := Fintype.equivFin (T.Corner v)
    let c := e.symm s'
    match h : T.gluing c.1.1 (Fin.succAboveEmb c.1.2 j) with
    | none => none
    | some g =>
      let c' : T.Corner v :=
        ⟨(g.simplex, g.perm c.1.2), corner_gluing_mem c h (Fin.succAbove_ne c.1.2 j)⟩
      some ⟨e c', linkPerm c.1.2 (g.perm c.1.2) g.perm rfl⟩
  symm' s₁' j₁ g_lk hg_lk := by
    dsimp only at hg_lk ⊢
    set e := Fintype.equivFin (T.Corner v)
    set c₁ := e.symm s₁'
    split at hg_lk
    · contradiction
    · rename_i g hg
      cases hg_lk
      set c₂ : T.Corner v :=
        ⟨(g.simplex, g.perm c₁.1.2), corner_gluing_mem c₁ hg (Fin.succAbove_ne c₁.1.2 j₁)⟩
      set π_lk := linkPerm c₁.1.2 (g.perm c₁.1.2) g.perm rfl
      have hc₂ : e.symm (e c₂) = c₂ := e.symm_apply_apply c₂
      have hsymm_T : T.gluing c₂.1.1 (Fin.succAboveEmb c₂.1.2 (π_lk j₁)) =
          some ⟨c₁.1.1, g.perm.symm⟩ := by
        change T.gluing g.simplex ((g.perm c₁.1.2).succAbove (π_lk j₁)) = _
        rw [succAbove_linkPerm]
        exact T.symm' c₁.1.1 (c₁.1.2.succAbove j₁) g hg
      have hgl : T.gluing (e.symm (e c₂)).1.1 (Fin.succAboveEmb (e.symm (e c₂)).1.2 (π_lk j₁)) =
          some ⟨c₁.1.1, g.perm.symm⟩ := by
        simpa [hc₂] using hsymm_T
      split
      · rename_i hnone
        rw [hgl] at hnone
        cases hnone
      · rename_i g' hg'
        rw [hgl] at hg'
        cases hg'
        congr 1
        refine FacetGluing.ext ?_ ?_
        · dsimp only
          rw [← e.apply_symm_apply s₁']
          refine congrArg e (Subtype.ext (Prod.ext rfl ?_))
          simp [hc₂, c₂, c₁]
        · dsimp only
          simp only [hc₂]
          dsimp only [c₂, π_lk]
          simp only [Equiv.symm_apply_apply]
          exact linkPerm_symm c₁.1.2 (g.perm c₁.1.2) g.perm rfl
  ne_self' s₁' j₁ g_lk hg_lk := by
    dsimp only at hg_lk
    set e := Fintype.equivFin (T.Corner v)
    set c₁ := e.symm s₁'
    split at hg_lk
    · contradiction
    · rename_i g hg
      cases hg_lk
      intro heq
      have hc_eq : (⟨(g.simplex, g.perm c₁.1.2),
          corner_gluing_mem c₁ hg (Fin.succAbove_ne c₁.1.2 j₁)⟩ : T.Corner v) = c₁ := by
        apply e.injective
        simpa [c₁] using congrArg Prod.fst heq
      have hperm_j : linkPerm c₁.1.2 (g.perm c₁.1.2) g.perm rfl j₁ = j₁ := congrArg Prod.snd heq
      have hs_eq : g.simplex = c₁.1.1 := congrArg (fun c : T.Corner v ↦ c.1.1) hc_eq
      have hi_eq : g.perm c₁.1.2 = c₁.1.2 := congrArg (fun c : T.Corner v ↦ c.1.2) hc_eq
      have hf_eq : g.perm (c₁.1.2.succAbove j₁) = c₁.1.2.succAbove j₁ := by
        calc g.perm (c₁.1.2.succAbove j₁)
            = (g.perm c₁.1.2).succAbove (linkPerm c₁.1.2 (g.perm c₁.1.2) g.perm rfl j₁) :=
              (succAbove_linkPerm _ _ _ _ _).symm
          _ = c₁.1.2.succAbove j₁ := by rw [hperm_j, hi_eq]
      exact T.ne_self' c₁.1.1 (c₁.1.2.succAbove j₁) g hg (Prod.ext hs_eq hf_eq)

/-- Every vertex link of a facet-closed generalised triangulation is facet-closed. -/
theorem isFacetClosed_vertexLink (hcl : T.IsFacetClosed) (v : T.Face 0) :
    (T.vertexLink v).IsFacetClosed := by
  rw [isFacetClosed_iff] at hcl ⊢
  intro s' j
  dsimp only [vertexLink]
  set e := Fintype.equivFin (T.Corner v)
  have hne := hcl (e.symm s').1.1 (Fin.succAboveEmb (e.symm s').1.2 j)
  split
  · rename_i hnone
    rw [hnone] at hne
    cases hne
  · simp

instance [hcl : T.IsFacetClosed] (v : T.Face 0) : (T.vertexLink v).IsFacetClosed :=
  T.isFacetClosed_vertexLink hcl v

private theorem corner_equiv_symm_apply {n d : ℕ} {T : GeneralisedTriangulation n (d + 1)}
    {v : T.Face 0} (p : Fin n × Fin (d + 2))
    (hp : Quotient.mk (T.faceSetoid 0) ⟨p.1, {p.2}, by simp⟩ = v) :
    ((Fintype.equivFin (T.Corner v)).symm
      ((Fintype.equivFin (T.Corner v)) ⟨p, hp⟩)).1 = p :=
  congrArg Subtype.val ((Fintype.equivFin (T.Corner v)).symm_apply_apply ⟨p, hp⟩)

private noncomputable def liftOrdered {v : T.Face 0} {k : ℕ}
    (x : OrderedSubsimplex (Fintype.card (T.Corner v)) d k) :
    OrderedSubsimplex n (d + 1) (k + 1) where
  simplex := ((Fintype.equivFin (T.Corner v)).symm x.simplex).1.1
  vertices :=
    let i := ((Fintype.equivFin (T.Corner v)).symm x.simplex).1.2
    ⟨Fin.cases i (fun r ↦ i.succAbove (x.vertices r)), by
      intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ r => exact absurd hab.symm (Fin.succAbove_ne i (x.vertices r))
      | succ r₁ =>
        induction b using Fin.cases with
        | zero => exact absurd hab (Fin.succAbove_ne i (x.vertices r₁))
        | succ r₂ =>
          congr 1
          exact x.vertices.injective (Fin.succAbove_right_injective hab)⟩

private theorem orderedFaceRel_liftOrdered {v : T.Face 0} {k : ℕ}
    {x y : OrderedSubsimplex (Fintype.card (T.Corner v)) d k}
    (hxy : (T.vertexLink v).OrderedFaceRel k x y) :
    T.OrderedFaceRel (k + 1) (T.liftOrdered x) (T.liftOrdered y) := by
  induction hxy with
  | rel u w huw =>
    rcases huw with ⟨j, g_lk, hg_lk, hj_not_mem, rfl⟩
    dsimp only [vertexLink] at hg_lk
    set e := Fintype.equivFin (T.Corner v)
    set c := e.symm u.simplex
    split at hg_lk
    · contradiction
    · rename_i g hg
      cases hg_lk
      apply Relation.EqvGen.rel
      refine ⟨c.1.2.succAbove j, g, hg, ?_, ?_⟩
      · rintro ⟨t, ht⟩
        induction t using Fin.cases with
        | zero => exact Fin.succAbove_ne c.1.2 j ht.symm
        | succ r => exact hj_not_mem ⟨r, Fin.succAbove_right_injective ht⟩
      · ext t
        · simp only [liftOrdered, corner_equiv_symm_apply]
        · induction t using Fin.cases with
          | zero => simp only [liftOrdered, corner_equiv_symm_apply]; rfl
          | succ r =>
            simp only [liftOrdered, corner_equiv_symm_apply]
            exact congrArg Fin.val
              (succAbove_linkPerm c.1.2 (g.perm c.1.2) g.perm rfl (u.vertices r))
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- Every vertex link of a face-injective generalised triangulation is face-injective. -/
theorem isFaceInjective_vertexLink (hinj : T.IsFaceInjective) (v : T.Face 0) :
    (T.vertexLink v).IsFaceInjective := by
  rw [isFaceInjective_iff]
  intro k hk s' κ₁ κ₂ hrange hrel
  have hlift_rel := T.orderedFaceRel_liftOrdered hrel
  have hlift_range :
      Set.range (T.liftOrdered ⟨s', κ₁⟩).vertices =
      Set.range (T.liftOrdered ⟨s', κ₂⟩).vertices := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      induction t using Fin.cases with
      | zero => exact ⟨0, rfl⟩
      | succ r =>
        obtain ⟨r', hr'⟩ := (Set.ext_iff.mp hrange (κ₁ r)).mp ⟨r, rfl⟩
        refine ⟨r'.succ, ?_⟩
        change ((Fintype.equivFin (T.Corner v)).symm s').1.2.succAbove (κ₂ r') =
          ((Fintype.equivFin (T.Corner v)).symm s').1.2.succAbove (κ₁ r)
        exact congrArg _ hr'
    · rintro ⟨t, rfl⟩
      induction t using Fin.cases with
      | zero => exact ⟨0, rfl⟩
      | succ r =>
        obtain ⟨r', hr'⟩ := (Set.ext_iff.mp hrange (κ₂ r)).mpr ⟨r, rfl⟩
        refine ⟨r'.succ, ?_⟩
        change ((Fintype.equivFin (T.Corner v)).symm s').1.2.succAbove (κ₁ r') =
          ((Fintype.equivFin (T.Corner v)).symm s').1.2.succAbove (κ₂ r)
        exact congrArg _ hr'
  have hlift_eq := hinj.eq_of_orderedFaceRel (k + 1) (by omega) _ _ _ hlift_range hlift_rel
  ext r
  have hval := congrArg (fun ι : Fin (k + 2) ↪ Fin (d + 2) ↦ ι r.succ) hlift_eq
  exact congrArg Fin.val (Fin.succAbove_right_injective hval)

instance [hinj : T.IsFaceInjective] (v : T.Face 0) : (T.vertexLink v).IsFaceInjective :=
  T.isFaceInjective_vertexLink hinj v

end VertexLinkDef

/-! ### Universal Link--Face Incidence Identity -/

section Incidence

@[ext]
private structure PointedSubsimplex (n d k : ℕ) where
  simplex : Fin n
  vertices : Finset (Fin (d + 2))
  card_eq : vertices.card = k + 2
  point : Fin (d + 2)
  point_mem : point ∈ vertices

private instance (n d k : ℕ) : Fintype (PointedSubsimplex n d k) :=
  Fintype.ofEquiv
    { p : (Fin n × Finset (Fin (d + 2))) × Fin (d + 2) // p.1.2.card = k + 2 ∧ p.2 ∈ p.1.2 }
    { toFun := fun p ↦ ⟨p.1.1.1, p.1.1.2, p.2.1, p.1.2, p.2.2⟩
      invFun := fun x ↦ ⟨((x.simplex, x.vertices), x.point), ⟨x.card_eq, x.point_mem⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def PointedStep {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (k : ℕ)
    (a b : PointedSubsimplex n d k) : Prop :=
  ∃ (f₁ : Fin (d + 2)) (g : FacetGluing n (d + 1)),
    T.gluing a.simplex f₁ = some g ∧
    f₁ ∉ a.vertices ∧
    b = ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq],
      g.perm a.point, Finset.mem_map_of_mem _ a.point_mem⟩

private theorem pointedStep_symm {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (k : ℕ)
    {a b : PointedSubsimplex n d k} (h : PointedStep T k a b) : PointedStep T k b a := by
  rcases h with ⟨f₁, g, hg, hf₁, rfl⟩
  refine ⟨g.perm f₁, ⟨a.simplex, g.perm.symm⟩, T.symm' a.simplex f₁ g hg, ?_, ?_⟩
  · simp [hf₁]
  · ext <;> simp [Finset.map_map]

private def pointedSetoid {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (k : ℕ) :
    Setoid (PointedSubsimplex n d k) where
  r := Relation.EqvGen (PointedStep T k)
  iseqv := Relation.EqvGen.is_equivalence _

private theorem pointedRel_iff_reflTransGen {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (k : ℕ) (a b : PointedSubsimplex n d k) :
    Relation.EqvGen (PointedStep T k) a b ↔ Relation.ReflTransGen (PointedStep T k) a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ hxy => exact Relation.ReflTransGen.single hxy
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ hxy ih =>
      clear hxy
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih' =>
        exact (Relation.ReflTransGen.single (pointedStep_symm T k hstep)).trans ih'
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)

private def pointedToVertex {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) {k : ℕ}
    (a : PointedSubsimplex n d k) : T.Face 0 :=
  Quotient.mk (T.faceSetoid 0) ⟨a.simplex, {a.point}, by simp⟩

private theorem pointedToVertex_eq_of_step {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    {k : ℕ} {a b : PointedSubsimplex n d k} (h : PointedStep T k a b) :
    pointedToVertex T a = pointedToVertex T b := by
  rcases h with ⟨f₁, g, hg, hf₁, rfl⟩
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨f₁, g, hg, ?_, ?_⟩
  · simp only [Finset.mem_singleton]
    rintro rfl
    exact hf₁ a.point_mem
  · ext <;> simp

private def pointedToFace {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) {k : ℕ}
    (a : PointedSubsimplex n d k) : T.Face (k + 1) :=
  Quotient.mk (T.faceSetoid (k + 1)) ⟨a.simplex, a.vertices, a.card_eq⟩

private theorem pointedToFace_eq_of_step {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    {k : ℕ} {a b : PointedSubsimplex n d k} (h : PointedStep T k a b) :
    pointedToFace T a = pointedToFace T b := by
  rcases h with ⟨f₁, g, hg, hf₁, rfl⟩
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ⟨f₁, g, hg, hf₁, rfl⟩

private noncomputable def subsimplexFromLink {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (u : Subsimplex (Fintype.card (T.Corner v)) d k) : PointedSubsimplex n d k :=
  let c := (Fintype.equivFin (T.Corner v)).symm u.simplex
  have hnot_mem : c.1.2 ∉ u.vertices.map (Fin.succAboveEmb c.1.2) := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
    intro j _ hj
    exact Fin.succAbove_ne c.1.2 j hj
  { simplex := c.1.1
    vertices := insert c.1.2 (u.vertices.map (Fin.succAboveEmb c.1.2))
    card_eq := by rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, u.card_eq]
    point := c.1.2
    point_mem := Finset.mem_insert_self _ _ }

private noncomputable def subsimplexToLink {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (a : PointedSubsimplex n d k) (ha : pointedToVertex T a = v) :
    Subsimplex (Fintype.card (T.Corner v)) d k :=
  let c : T.Corner v := ⟨(a.simplex, a.point), ha⟩
  let τ := (a.vertices.erase a.point).preimage (Fin.succAbove c.1.2)
    Fin.succAbove_right_injective.injOn
  have himg : τ.map (Fin.succAboveEmb c.1.2) = a.vertices.erase a.point := by
    ext y
    simp only [τ, Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hy
      have hne : y ≠ c.1.2 := (Finset.mem_erase.mp hy).1
      refine ⟨removeIndex c.1.2 y, ?_, succAbove_removeIndex _ _ hne⟩
      rw [succAbove_removeIndex _ _ hne]; exact hy
  { simplex := Fintype.equivFin (T.Corner v) c
    vertices := τ
    card_eq := by
      have hcard := congrArg Finset.card himg
      rw [Finset.card_map, Finset.card_erase_of_mem a.point_mem, a.card_eq] at hcard
      omega }

private theorem subsimplexFromLink_toLink {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (a : PointedSubsimplex n d k) (ha : pointedToVertex T a = v) :
    subsimplexFromLink (subsimplexToLink a ha) = a := by
  set c : T.Corner v := ⟨(a.simplex, a.point), ha⟩
  have hsymm : (Fintype.equivFin (T.Corner v)).symm (Fintype.equivFin (T.Corner v) c) = c :=
    (Fintype.equivFin (T.Corner v)).symm_apply_apply c
  have himg : ((a.vertices.erase a.point).preimage (Fin.succAbove c.1.2)
      Fin.succAbove_right_injective.injOn).map (Fin.succAboveEmb c.1.2) =
      a.vertices.erase a.point := by
    ext y
    simp only [Finset.mem_map, Finset.mem_preimage, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hy
      have hne : y ≠ c.1.2 := (Finset.mem_erase.mp hy).1
      refine ⟨removeIndex c.1.2 y, ?_, succAbove_removeIndex _ _ hne⟩
      rw [succAbove_removeIndex _ _ hne]; exact hy
  ext
  · dsimp only [subsimplexFromLink, subsimplexToLink]; rw [hsymm]
  · dsimp only [subsimplexFromLink, subsimplexToLink]
    rw [hsymm, himg, Finset.insert_erase a.point_mem]
  · dsimp only [subsimplexFromLink, subsimplexToLink]; rw [hsymm]

private theorem subsimplexToLink_fromLink {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (u : Subsimplex (Fintype.card (T.Corner v)) d k) :
    subsimplexToLink (subsimplexFromLink u)
      ((Fintype.equivFin (T.Corner v)).symm u.simplex).2 = u := by
  set c := (Fintype.equivFin (T.Corner v)).symm u.simplex
  apply Subsimplex.ext
  · dsimp only [subsimplexToLink, subsimplexFromLink]
    exact (Fintype.equivFin (T.Corner v)).apply_symm_apply u.simplex
  · refine Finset.ext fun j ↦ ?_
    simp only [subsimplexToLink, subsimplexFromLink, Finset.mem_preimage,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨_, h0 | ⟨j', hj', heq⟩⟩
      · exact absurd h0 (Fin.succAbove_ne c.1.2 _)
      · exact (Fin.succAbove_right_injective heq) ▸ hj'
    · intro hj
      exact ⟨Fin.succAbove_ne c.1.2 _, Or.inr ⟨_, hj, rfl⟩⟩

private theorem link_faceStep_to_pointedStep {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    {u₁ u₂ : Subsimplex (Fintype.card (T.Corner v)) d k}
    (h : (T.vertexLink v).FaceStep k u₁ u₂) :
    PointedStep T k (subsimplexFromLink u₁) (subsimplexFromLink u₂) := by
  rcases h with ⟨j, g_lk, hg_lk, hj, rfl⟩
  dsimp only [vertexLink] at hg_lk
  set e := Fintype.equivFin (T.Corner v)
  set c := e.symm u₁.simplex
  split at hg_lk
  · contradiction
  · rename_i g hg
    cases hg_lk
    refine ⟨c.1.2.succAbove j, g, hg, ?_, ?_⟩
    · simp only [subsimplexFromLink, Finset.mem_insert, Finset.mem_map,
        Fin.succAboveEmb_apply, not_or, not_exists, not_and]
      refine ⟨Fin.succAbove_ne c.1.2 j, fun j' hj' heq ↦ ?_⟩
      exact hj ((Fin.succAbove_right_injective heq) ▸ hj')
    · apply PointedSubsimplex.ext
      · simp only [subsimplexFromLink, corner_equiv_symm_apply]
      · refine Finset.ext fun y ↦ ?_
        simp only [subsimplexFromLink, Finset.mem_map, Finset.mem_insert,
          Fin.succAboveEmb_apply, Equiv.coe_toEmbedding, corner_equiv_symm_apply]
        constructor
        · rintro (rfl | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
          · exact ⟨c.1.2, Or.inl rfl, rfl⟩
          · refine ⟨c.1.2.succAbove x, Or.inr ⟨x, hx, rfl⟩, ?_⟩
            exact (succAbove_linkPerm c.1.2 (g.perm c.1.2) g.perm rfl x).symm
        · rintro ⟨z, rfl | ⟨x, hx, rfl⟩, rfl⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨_, ⟨x, hx, rfl⟩, ?_⟩
            exact succAbove_linkPerm c.1.2 (g.perm c.1.2) g.perm rfl x
      · simp only [subsimplexFromLink, corner_equiv_symm_apply]

private theorem pointedStep_to_link_faceStep {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    {a b : PointedSubsimplex n d k} (ha : pointedToVertex T a = v)
    (hb : pointedToVertex T b = v) (h : PointedStep T k a b) :
    (T.vertexLink v).FaceStep k (subsimplexToLink a ha) (subsimplexToLink b hb) := by
  rcases h with ⟨f₁, g, hg, hf₁, rfl⟩
  have hf₁_ne : f₁ ≠ a.point := fun heq ↦ hf₁ (heq ▸ a.point_mem)
  let j : Fin (d + 1) := removeIndex a.point f₁
  have hj_eq : a.point.succAbove j = f₁ := succAbove_removeIndex _ _ hf₁_ne
  set e := Fintype.equivFin (T.Corner v)
  set ca : T.Corner v := ⟨(a.simplex, a.point), ha⟩
  set cb : T.Corner v := ⟨(g.simplex, g.perm a.point), hb⟩
  have hgl : (T.vertexLink v).gluing (e ca) j =
      some ⟨e cb, linkPerm ca.1.2 (g.perm ca.1.2) g.perm rfl⟩ := by
    dsimp only [vertexLink]
    have hc₀ : (Fintype.equivFin (T.Corner v)).symm (e ca) = ca :=
      (Fintype.equivFin (T.Corner v)).symm_apply_apply ca
    have hg₀ : T.gluing ((Fintype.equivFin (T.Corner v)).symm (e ca)).1.1
        (Fin.succAboveEmb ((Fintype.equivFin (T.Corner v)).symm (e ca)).1.2 j) = some g := by
      rw [hc₀]
      simpa [ca, hj_eq] using hg
    split
    · rename_i hnone; rw [hg₀] at hnone; contradiction
    · rename_i g' hg'; rw [hg₀] at hg'; cases hg'; congr 1
      have h2 : ((Fintype.equivFin (T.Corner v)).symm (e ca)).1.2 = ca.1.2 :=
        congrArg (fun c : T.Corner v ↦ c.1.2) hc₀
      apply FacetGluing.ext
      · dsimp only
        exact congrArg e (Subtype.ext (Prod.ext rfl (by simp [h2, ca, cb])))
      · ext x
        dsimp only
        simp only [h2]
  refine ⟨j, ⟨e cb, linkPerm ca.1.2 (g.perm ca.1.2) g.perm rfl⟩, hgl, ?_, ?_⟩
  · simp only [subsimplexToLink, Finset.mem_preimage, Finset.mem_erase, not_and]
    intro _ hmem
    exact hf₁ (hj_eq ▸ hmem)
  · apply Subsimplex.ext
    · rfl
    · refine Finset.ext fun x ↦ ?_
      simp only [subsimplexToLink, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, z, hz, hzg⟩
        have hz_ne : z ≠ a.point := by
          rintro rfl
          exact Fin.succAbove_ne (g.perm a.point) x hzg.symm
        refine ⟨removeIndex a.point z, ⟨?_, ?_⟩, ?_⟩
        · intro heq
          rw [succAbove_removeIndex _ _ hz_ne] at heq
          exact hz_ne heq
        · rw [succAbove_removeIndex _ _ hz_ne]; exact hz
        · apply Fin.succAbove_right_injective (p := cb.1.2)
          rw [succAbove_linkPerm]
          have h1 : a.point.succAbove (removeIndex a.point z) = z :=
            succAbove_removeIndex _ _ hz_ne
          dsimp only [ca, cb]
          rw [h1]
          exact hzg
      · rintro ⟨y, ⟨_, hy⟩, rfl⟩
        refine ⟨Fin.succAbove_ne cb.1.2 _, a.point.succAbove y, hy, ?_⟩
        exact (succAbove_linkPerm ca.1.2 (g.perm ca.1.2) g.perm rfl y).symm

private theorem pointedRel_to_link_faceRel {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    {a b : PointedSubsimplex n d k} (hab : Relation.EqvGen (PointedStep T k) a b)
    (ha : pointedToVertex T a = v) (hb : pointedToVertex T b = v) :
    (T.vertexLink v).FaceRel k (subsimplexToLink a ha) (subsimplexToLink b hb) := by
  have hrefl : Relation.ReflTransGen (PointedStep T k) a b :=
    (pointedRel_iff_reflTransGen T k a b).mp hab
  clear hab
  induction hrefl with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hbc ih =>
    have hb' : pointedToVertex T _ = v := (pointedToVertex_eq_of_step T hbc).trans hb
    exact (ih hb').trans _ _ _
      (Relation.EqvGen.rel _ _ (pointedStep_to_link_faceStep hb' hb hbc))

private def liftPointedToVertex {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (k : ℕ) :
    Quotient (pointedSetoid T k) → T.Face 0 :=
  Quotient.lift (pointedToVertex T) (fun _ _ h ↦ by
    induction h with
    | rel _ _ hxy => exact pointedToVertex_eq_of_step T hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

private def liftPointedToFace {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (k : ℕ) :
    Quotient (pointedSetoid T k) → T.Face (k + 1) :=
  Quotient.lift (pointedToFace T) (fun _ _ h ↦ by
    induction h with
    | rel _ _ hxy => exact pointedToFace_eq_of_step T hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

private noncomputable def fiberVertexEquiv {n d k : ℕ}
    (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) :
    { x : Quotient (pointedSetoid T k) // liftPointedToVertex T k x = v } ≃
    (T.vertexLink v).Face k where
  toFun x :=
    let a := Classical.choose (Quotient.exists_rep x.1)
    have ha : Quotient.mk (pointedSetoid T k) a = x.1 :=
      Classical.choose_spec (Quotient.exists_rep x.1)
    have hva : pointedToVertex T a = v :=
      (congrArg (liftPointedToVertex T k) ha).trans x.2
    Quotient.mk ((T.vertexLink v).faceSetoid k) (subsimplexToLink a hva)
  invFun y :=
    ⟨Quotient.lift
      (fun u ↦ Quotient.mk (pointedSetoid T k) (subsimplexFromLink u))
      (fun u₁ u₂ (hu : (T.vertexLink v).FaceRel k u₁ u₂) ↦ by
        induction hu with
        | rel _ _ hxy =>
          exact Quotient.sound (Relation.EqvGen.rel _ _ (link_faceStep_to_pointedStep hxy))
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂) y,
     by
       refine Quotient.inductionOn y fun u ↦ ?_
       exact ((Fintype.equivFin (T.Corner v)).symm u.simplex).2⟩
  left_inv x := by
    ext1
    change Quotient.mk (pointedSetoid T k) (subsimplexFromLink (subsimplexToLink _ _)) = x.1
    exact (congrArg (Quotient.mk (pointedSetoid T k)) (subsimplexFromLink_toLink _ _)).trans
      (Classical.choose_spec (Quotient.exists_rep x.1))
  right_inv y := by
    refine Quotient.inductionOn y fun u ↦ ?_
    dsimp only
    set hex := Quotient.exists_rep (Quotient.mk (pointedSetoid T k) (subsimplexFromLink u))
    have ha : Quotient.mk (pointedSetoid T k) (Classical.choose hex) =
        Quotient.mk (pointedSetoid T k) (subsimplexFromLink u) := Classical.choose_spec hex
    have hva : pointedToVertex T (Classical.choose hex) = v :=
      (congrArg (liftPointedToVertex T k) ha).trans
        ((Fintype.equivFin (T.Corner v)).symm u.simplex).2
    exact (Quotient.sound (pointedRel_to_link_faceRel (Quotient.exact ha) hva _)).trans
      (congrArg (Quotient.mk _) (subsimplexToLink_fromLink u))

private theorem faceStep_symm {n d k : ℕ} {T : GeneralisedTriangulation n (d + 1)}
    {a b : Subsimplex n (d + 1) (k + 1)} (h : T.FaceStep (k + 1) a b) :
    T.FaceStep (k + 1) b a := by
  rcases h with ⟨f₁, g, hg, hf₁, rfl⟩
  refine ⟨g.perm f₁, ⟨a.simplex, g.perm.symm⟩, T.symm' a.simplex f₁ g hg, ?_, ?_⟩
  · simp [hf₁]
  · ext <;> simp [Finset.map_map]

private theorem faceRel_iff_reflTransGen {n d k : ℕ} {T : GeneralisedTriangulation n (d + 1)}
    (a b : Subsimplex n (d + 1) (k + 1)) :
    T.FaceRel (k + 1) a b ↔ Relation.ReflTransGen (T.FaceStep (k + 1)) a b := by
  constructor
  · intro h
    induction h with
    | rel _ _ hxy => exact Relation.ReflTransGen.single hxy
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ hxy ih =>
      clear hxy
      induction ih with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih' =>
        exact (Relation.ReflTransGen.single (faceStep_symm hstep)).trans ih'
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hstep ih => exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)

private theorem faceRel_transport_point {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)}
    {u w : Subsimplex n (d + 1) (k + 1)} (huw : T.FaceRel (k + 1) u w)
    {i : Fin (d + 2)} (hi : i ∈ u.vertices) :
    ∃ (i' : Fin (d + 2)) (hi' : i' ∈ w.vertices),
      Relation.EqvGen (PointedStep T k)
        ⟨u.simplex, u.vertices, u.card_eq, i, hi⟩
        ⟨w.simplex, w.vertices, w.card_eq, i', hi'⟩ := by
  have hrefl := (faceRel_iff_reflTransGen u w).mp huw
  clear huw
  induction hrefl with
  | refl => exact ⟨i, hi, Relation.EqvGen.refl _⟩
  | tail _ hab ih =>
    obtain ⟨i₁, hi₁, hrel₁⟩ := ih
    rcases hab with ⟨f₁, g, hg, hf₁, rfl⟩
    refine ⟨g.perm i₁, Finset.mem_map_of_mem _ hi₁, ?_⟩
    exact hrel₁.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨f₁, g, hg, hf₁, rfl⟩)

private theorem reflTransGen_pointedStep_transport_ordered {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)}
    {a b : PointedSubsimplex n d k} (hab : Relation.ReflTransGen (PointedStep T k) a b)
    (ι₁ : Fin (k + 2) ↪ Fin (d + 2)) (hrange₁ : Set.range ι₁ = a.vertices) :
    ∃ (ι₂ : Fin (k + 2) ↪ Fin (d + 2)),
      Set.range ι₂ = b.vertices ∧
      T.OrderedFaceRel (k + 1) ⟨a.simplex, ι₁⟩ ⟨b.simplex, ι₂⟩ ∧
      ∀ r : Fin (k + 2), ι₁ r = a.point → ι₂ r = b.point := by
  induction hab with
  | refl => exact ⟨ι₁, hrange₁, Relation.EqvGen.refl _, fun _ h ↦ h⟩
  | @tail b c _ hbc ih =>
    obtain ⟨ι₂, hrange₂, hord, hpt⟩ := ih
    rcases hbc with ⟨f₁, g, hg, hf₁, rfl⟩
    refine ⟨ι₂.trans g.perm.toEmbedding, ?_, ?_, ?_⟩
    · ext y
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Set.mem_range,
        Finset.coe_map, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨r, rfl⟩
        refine ⟨ι₂ r, ?_, rfl⟩
        rw [← Finset.mem_coe, ← hrange₂]; exact ⟨r, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rw [← Finset.mem_coe, ← hrange₂] at hz
        rcases hz with ⟨r, rfl⟩; exact ⟨r, rfl⟩
    · refine hord.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨f₁, g, hg, ?_, rfl⟩)
      rw [hrange₂]; exact hf₁
    · intro r hr
      simp [hpt r hr]

private noncomputable def fiberFaceEquiv {n d k : ℕ}
    {T : GeneralisedTriangulation n (d + 1)} (hinj : T.IsFaceInjective) (hk : k ≤ d)
    (F : T.Face (k + 1)) (σ₀ : Subsimplex n (d + 1) (k + 1))
    (hσ₀ : Quotient.mk (T.faceSetoid (k + 1)) σ₀ = F) :
    { i : Fin (d + 2) // i ∈ σ₀.vertices } ≃
    { x : Quotient (pointedSetoid T k) // liftPointedToFace T k x = F } := by
  classical
  have hsurj : ∀ x : { x : Quotient (pointedSetoid T k) // liftPointedToFace T k x = F },
      ∃ p : { i : Fin (d + 2) // i ∈ σ₀.vertices },
        (⟨Quotient.mk (pointedSetoid T k) ⟨σ₀.simplex, σ₀.vertices, σ₀.card_eq, p.1, p.2⟩,
          hσ₀⟩ : { x : Quotient (pointedSetoid T k) // liftPointedToFace T k x = F }) = x := by
    rintro ⟨x, hx⟩
    refine Quotient.inductionOn x (fun a ha ↦ ?_) hx
    dsimp only [liftPointedToFace] at ha
    have hrel : T.FaceRel (k + 1) ⟨a.simplex, a.vertices, a.card_eq⟩ σ₀ :=
      Quotient.exact (ha.trans hσ₀.symm)
    obtain ⟨i₀, hi₀, hprel⟩ := faceRel_transport_point hrel a.point_mem
    refine ⟨⟨i₀, hi₀⟩, ?_⟩
    ext1; exact Quotient.sound hprel.symm
  exact
    { toFun := fun i ↦
        ⟨Quotient.mk (pointedSetoid T k) ⟨σ₀.simplex, σ₀.vertices, σ₀.card_eq, i.1, i.2⟩, hσ₀⟩
      invFun := fun x ↦ Classical.choose (hsurj x)
      left_inv := fun i ↦ by
        set p := Classical.choose
          (hsurj ⟨Quotient.mk (pointedSetoid T k)
            ⟨σ₀.simplex, σ₀.vertices, σ₀.card_eq, i.1, i.2⟩, hσ₀⟩)
        have hp : Relation.EqvGen (PointedStep T k)
            ⟨σ₀.simplex, σ₀.vertices, σ₀.card_eq, p.1, p.2⟩
            ⟨σ₀.simplex, σ₀.vertices, σ₀.card_eq, i.1, i.2⟩ :=
          Quotient.exact (congrArg Subtype.val (Classical.choose_spec
            (hsurj ⟨Quotient.mk (pointedSetoid T k)
              ⟨σ₀.simplex, σ₀.vertices, σ₀.card_eq, i.1, i.2⟩, hσ₀⟩)))
        let e₀ : Fin (k + 2) ≃ σ₀.vertices :=
          (Fintype.equivFinOfCardEq (by simpa using σ₀.card_eq)).symm
        let ι₁ : Fin (k + 2) ↪ Fin (d + 2) :=
          e₀.toEmbedding.trans (Function.Embedding.subtype _)
        have hrange₁ : Set.range ι₁ = σ₀.vertices := by
          ext y
          simp only [ι₁, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Function.Embedding.coe_subtype, Set.mem_range, Finset.mem_coe]
          exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e₀ r).2, fun hy ↦ ⟨e₀.symm ⟨y, hy⟩, by simp⟩⟩
        obtain ⟨ι₂, hrange₂, hord, hpt⟩ :=
          reflTransGen_pointedStep_transport_ordered ((pointedRel_iff_reflTransGen T k _ _).mp hp)
            ι₁ hrange₁
        have hι_eq : ι₁ = ι₂ :=
          hinj.eq_of_orderedFaceRel (k + 1) (by omega) σ₀.simplex ι₁ ι₂
            (hrange₁.trans hrange₂.symm) hord
        ext
        obtain ⟨r, hr⟩ := (Set.ext_iff.mp hrange₁ p.1).mpr p.2
        have hpi := hpt r hr
        rw [← hι_eq, hr] at hpi
        exact congrArg Fin.val hpi
      right_inv := fun x ↦ Classical.choose_spec (hsurj x) }

/-- Universal link--face incidence identity: in a face-injective `(d + 1)`-dimensional
generalised triangulation `T`, summing the `k`-th face numbers of all vertex links equals
`(k + 2) * f_{k + 1}(T)` for every `k ≤ d`. -/
theorem sum_faceNumber_vertexLink {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (hinj : T.IsFaceInjective) {k : ℕ} (hk : k ≤ d) :
    ∑ v : T.Face 0, (T.vertexLink v).faceNumber k = (k + 2) * T.faceNumber (k + 1) := by
  classical
  let P := Quotient (pointedSetoid T k)
  have h1 : Fintype.card P = ∑ v : T.Face 0, (T.vertexLink v).faceNumber k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (liftPointedToVertex T k)), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact Fintype.card_congr (fiberVertexEquiv T v)
  have h2 : Fintype.card P = (k + 2) * T.faceNumber (k + 1) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (liftPointedToFace T k)), Fintype.card_sigma]
    have hterm : ∀ F : T.Face (k + 1),
        Fintype.card { x : P // liftPointedToFace T k x = F } = k + 2 := by
      intro F
      obtain ⟨σ₀, hσ₀⟩ := Quotient.exists_rep F
      rw [← Fintype.card_congr (fiberFaceEquiv hinj hk F σ₀ hσ₀), Fintype.card_coe, σ₀.card_eq]
    rw [Finset.sum_congr rfl fun F _ ↦ hterm F, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm]
    rfl
  exact h1.symm.trans h2

end Incidence

/-! ### Four-Dimensional Dehn--Sommerville Equations -/

section FourDimensional

private theorem eulerChar_dim2 {m : ℕ} (S : GeneralisedTriangulation m 2) :
    S.eulerChar = (S.faceNumber 0 : ℤ) - (S.faceNumber 1 : ℤ) + (S.faceNumber 2 : ℤ) := by
  change ∑ k ∈ Finset.range 3, (-1 : ℤ) ^ k * (S.faceNumber k : ℤ) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem eulerChar_dim3 {m : ℕ} (L : GeneralisedTriangulation m 3) :
    L.eulerChar =
      (L.faceNumber 0 : ℤ) - (L.faceNumber 1 : ℤ) + (L.faceNumber 2 : ℤ) -
        (L.faceNumber 3 : ℤ) := by
  change ∑ k ∈ Finset.range 4, (-1 : ℤ) ^ k * (L.faceNumber k : ℤ) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem eulerChar_dim4 {n : ℕ} (T : GeneralisedTriangulation n 4) :
    T.eulerChar =
      (T.faceNumber 0 : ℤ) - (T.faceNumber 1 : ℤ) + (T.faceNumber 2 : ℤ) -
        (T.faceNumber 3 : ℤ) + (T.faceNumber 4 : ℤ) := by
  change ∑ k ∈ Finset.range 5, (-1 : ℤ) ^ k * (T.faceNumber k : ℤ) = _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem dim2_two_mul_edges_eq_three_mul_faces {m : ℕ}
    (S : GeneralisedTriangulation m 2) [hcl : S.IsFacetClosed] :
    2 * S.faceNumber 1 = 3 * S.faceNumber 2 := by
  classical
  have hcl' : ∀ s f, (S.gluing s f).isSome := (isFacetClosed_iff S).mp hcl
  let ofFacet (p : Fin m × Fin 3) : Subsimplex m 2 1 :=
    ⟨p.1, Finset.univ.erase p.2, by simp⟩
  have hcompl_eq : ∀ a : Subsimplex m 2 1, ∃ f : Fin 3, a.vertices = Finset.univ.erase f := by
    intro a
    have hcomp := Finset.card_compl_add_card a.vertices
    rw [a.card_eq, Fintype.card_fin] at hcomp
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (by omega : a.verticesᶜ.card = 1)
    refine ⟨f, ?_⟩
    have h1 : a.verticesᶜᶜ = ({f} : Finset (Fin 3))ᶜ := congrArg compl hf
    simpa [Finset.compl_singleton] using h1
  let partner (p : Fin m × Fin 3) : Fin m × Fin 3 :=
    match S.gluing p.1 p.2 with
    | none => p
    | some g => (g.simplex, g.perm p.2)
  have hpartner_of : ∀ (p : Fin m × Fin 3) (g : FacetGluing m 2),
      S.gluing p.1 p.2 = some g → partner p = (g.simplex, g.perm p.2) := by
    intro p g hg
    dsimp only [partner]
    rw [hg]
  have hpartner_inv : ∀ p : Fin m × Fin 3, partner (partner p) = p := by
    intro p
    rcases Option.isSome_iff_exists.mp (hcl' p.1 p.2) with ⟨g, hg⟩
    have hsymm := S.symm' p.1 p.2 g hg
    rw [hpartner_of p g hg, hpartner_of (g.simplex, g.perm p.2) ⟨p.1, g.perm.symm⟩ hsymm]
    simp
  have hpartner_ne : ∀ p : Fin m × Fin 3, partner p ≠ p := by
    intro p
    rcases Option.isSome_iff_exists.mp (hcl' p.1 p.2) with ⟨g, hg⟩
    rw [hpartner_of p g hg]
    exact S.ne_self' p.1 p.2 g hg
  have hstep_iff : ∀ p q : Fin m × Fin 3,
      S.FaceStep 1 (ofFacet p) (ofFacet q) ↔ q = partner p := by
    intro p q
    constructor
    · rintro ⟨f₁, g, hg, hf₁, hsub⟩
      have hf_eq : f₁ = p.2 := by
        simpa [ofFacet] using hf₁
      subst hf_eq
      dsimp only [ofFacet] at hg
      have hs : q.1 = g.simplex := congrArg Subsimplex.simplex hsub
      have hv : Finset.univ.erase q.2 = (Finset.univ.erase p.2).map g.perm.toEmbedding :=
        congrArg Subsimplex.vertices hsub
      have hnot : g.perm p.2 ∉ (Finset.univ.erase p.2).map g.perm.toEmbedding := by simp
      rw [← hv, Finset.mem_erase, not_and] at hnot
      have hq2 : q.2 = g.perm p.2 :=
        Classical.byContradiction fun hne ↦ hnot (Ne.symm hne) (Finset.mem_univ _)
      rw [hpartner_of p g hg]
      exact Prod.ext hs hq2
    · rintro rfl
      rcases Option.isSome_iff_exists.mp (hcl' p.1 p.2) with ⟨g, hg⟩
      refine ⟨p.2, g, hg, by simp [ofFacet], ?_⟩
      apply Subsimplex.ext
      · simp [ofFacet, hpartner_of p g hg]
      · refine Finset.ext fun x ↦ ?_
        simp only [ofFacet, hpartner_of p g hg, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hx
          refine ⟨g.perm.symm x, ?_, g.perm.apply_symm_apply x⟩
          intro hsymm
          exact hx (by simp [← hsymm])
        · rintro ⟨y, hy, rfl⟩
          exact g.perm.injective.ne hy
  have hrel_iff : ∀ p q : Fin m × Fin 3,
      S.FaceRel 1 (ofFacet p) (ofFacet q) ↔ q = p ∨ q = partner p := by
    intro p q
    constructor
    · intro h
      have h1 : ∀ a b : Subsimplex m 2 1, S.FaceRel 1 a b →
          ∀ p q, a = ofFacet p → b = ofFacet q → q = p ∨ q = partner p := by
        intro a b hab
        induction hab with
        | rel x y hxy =>
          rintro p q rfl rfl
          exact Or.inr ((hstep_iff p q).mp hxy)
        | refl _ =>
          rintro p q rfl hq
          have hpq : p = q := by
            refine Prod.ext (congrArg Subsimplex.simplex hq) ?_
            have hv : Finset.univ.erase p.2 = Finset.univ.erase q.2 :=
              congrArg Subsimplex.vertices hq
            have hnot : q.2 ∉ Finset.univ.erase p.2 := by rw [hv]; simp
            simp at hnot
            exact hnot.symm
          exact Or.inl hpq.symm
        | symm x y _ ih =>
          rintro p q rfl rfl
          rcases ih q p rfl rfl with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (hpartner_inv q).symm
        | trans x y z _ _ ih₁ ih₂ =>
          rintro p r rfl rfl
          obtain ⟨q, hq⟩ := hcompl_eq y
          have hy : y = ofFacet (y.simplex, q) := by ext <;> simp [ofFacet, hq]
          rcases ih₁ p (y.simplex, q) rfl hy with h1' | h1' <;>
            rcases ih₂ (y.simplex, q) r hy rfl with h2' | h2'
          · exact Or.inl (h2'.trans h1')
          · exact Or.inr (h1' ▸ h2')
          · exact Or.inr (h2'.trans h1')
          · rw [h1', hpartner_inv p] at h2'
            exact Or.inl h2'
      exact h1 _ _ h p q rfl rfl
    · rintro (rfl | rfl)
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ((hstep_iff p _).mpr rfl)
  let proj : Fin m × Fin 3 → S.Face 1 := fun p ↦ Quotient.mk (S.faceSetoid 1) (ofFacet p)
  have hfib : ∀ E : S.Face 1, Fintype.card { p : Fin m × Fin 3 // proj p = E } = 2 := by
    intro E
    obtain ⟨a₀, rfl⟩ := Quotient.exists_rep E
    obtain ⟨f₀, hf₀⟩ := hcompl_eq a₀
    let p₀ : Fin m × Fin 3 := (a₀.simplex, f₀)
    have ha₀ : ofFacet p₀ = a₀ := by ext <;> simp [ofFacet, p₀, hf₀]
    have hne₀ : partner p₀ ≠ p₀ := hpartner_ne p₀
    let e : Bool ≃ { p : Fin m × Fin 3 // proj p = proj p₀ } :=
      { toFun := fun b ↦
          if b then ⟨partner p₀, Quotient.sound ((hrel_iff p₀ _).mpr (Or.inr rfl)).symm⟩
          else ⟨p₀, rfl⟩
        invFun := fun p ↦ decide (p.1 = partner p₀)
        left_inv := fun b ↦ by cases b <;> simp [hne₀.symm]
        right_inv := fun p ↦ by
          have hp : p.1 = p₀ ∨ p.1 = partner p₀ :=
            (hrel_iff p₀ p.1).mp (Quotient.exact p.2).symm
          rcases hp with h | h <;> ext <;> simp [h, hne₀.symm] }
    rw [← ha₀, ← Fintype.card_congr e, Fintype.card_bool]
  have htot : Fintype.card (Fin m × Fin 3) = 3 * S.faceNumber 2 := by
    rw [S.faceNumber_top, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [← htot, ← Fintype.card_congr (Equiv.sigmaFiberEquiv proj), Fintype.card_sigma]
  change 2 * Fintype.card (S.Face 1) =
    ∑ E : S.Face 1, Fintype.card { p : Fin m × Fin 3 // proj p = E }
  simp [hfib, mul_comm]

private theorem link3_two_mul_faceNumber_two {m : ℕ}
    (L : GeneralisedTriangulation m 3) [hinj : L.IsFaceInjective] [hcl : L.IsFacetClosed] :
    L.faceNumber 2 = 2 * L.faceNumber 3 := by
  have hsum1 := L.sum_faceNumber_vertexLink hinj (k := 1) (by omega)
  have hsum2 := L.sum_faceNumber_vertexLink hinj (k := 2) (by omega)
  simp only [Nat.reduceAdd] at hsum1 hsum2
  have hpt : ∀ w : L.Face 0,
      2 * (L.vertexLink w).faceNumber 1 = 3 * (L.vertexLink w).faceNumber 2 :=
    fun w ↦ dim2_two_mul_edges_eq_three_mul_faces (L.vertexLink w)
  have hsum_eq :
      ∑ w : L.Face 0, 2 * (L.vertexLink w).faceNumber 1 =
      ∑ w : L.Face 0, 3 * (L.vertexLink w).faceNumber 2 :=
    Finset.sum_congr rfl fun w _ ↦ hpt w
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2] at hsum_eq
  omega

/-- First four-dimensional Dehn--Sommerville equation: `2 f_3(T) = 5 f_4(T)` for every closed
face-injective generalised `4`-triangulation `T`. -/
theorem fourDim_two_mul_faceNumber_three {n : ℕ} (T : GeneralisedTriangulation n 4)
    [hinj : T.IsFaceInjective] [hcl : T.IsFacetClosed] :
    2 * T.faceNumber 3 = 5 * T.faceNumber 4 := by
  have hsum2 := T.sum_faceNumber_vertexLink hinj (k := 2) (by omega)
  have hsum3 := T.sum_faceNumber_vertexLink hinj (k := 3) (by omega)
  simp only [Nat.reduceAdd] at hsum2 hsum3
  have hsum_eq :
      ∑ v : T.Face 0, (T.vertexLink v).faceNumber 2 =
      ∑ v : T.Face 0, 2 * (T.vertexLink v).faceNumber 3 :=
    Finset.sum_congr rfl fun v _ ↦ link3_two_mul_faceNumber_two (T.vertexLink v)
  rw [← Finset.mul_sum, hsum2, hsum3] at hsum_eq
  omega

/-- Second four-dimensional Dehn--Sommerville equation: `3 f_2(T) = 2 f_1(T) + 5 f_4(T)` when
every edge-end link `(T.vertexLink v).vertexLink w` has Euler characteristic `2`. -/
theorem fourDim_three_mul_faceNumber_two {n : ℕ} (T : GeneralisedTriangulation n 4)
    [hinj : T.IsFaceInjective] [hcl : T.IsFacetClosed]
    (hlink : ∀ (v : T.Face 0) (w : (T.vertexLink v).Face 0),
      ((T.vertexLink v).vertexLink w).eulerChar = 2) :
    3 * T.faceNumber 2 = 2 * T.faceNumber 1 + 5 * T.faceNumber 4 := by
  have hlink_v : ∀ v : T.Face 0,
      2 * ((T.vertexLink v).faceNumber 0 : ℤ) =
        2 * ((T.vertexLink v).faceNumber 1 : ℤ) -
        3 * ((T.vertexLink v).faceNumber 2 : ℤ) +
        4 * ((T.vertexLink v).faceNumber 3 : ℤ) := by
    intro v
    let L := T.vertexLink v
    have hsum0 : ∑ w : L.Face 0, ((L.vertexLink w).faceNumber 0 : ℤ) =
        2 * (L.faceNumber 1 : ℤ) := by
      exact_mod_cast L.sum_faceNumber_vertexLink (T.isFaceInjective_vertexLink hinj v)
        (k := 0) (by omega)
    have hsum1 : ∑ w : L.Face 0, ((L.vertexLink w).faceNumber 1 : ℤ) =
        3 * (L.faceNumber 2 : ℤ) := by
      exact_mod_cast L.sum_faceNumber_vertexLink (T.isFaceInjective_vertexLink hinj v)
        (k := 1) (by omega)
    have hsum2 : ∑ w : L.Face 0, ((L.vertexLink w).faceNumber 2 : ℤ) =
        4 * (L.faceNumber 3 : ℤ) := by
      exact_mod_cast L.sum_faceNumber_vertexLink (T.isFaceInjective_vertexLink hinj v)
        (k := 2) (by omega)
    have hsum_chi : ∑ w : L.Face 0, (L.vertexLink w).eulerChar =
        2 * (L.faceNumber 0 : ℤ) := by
      rw [Finset.sum_congr rfl fun w _ ↦ hlink v w, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
      rfl
    have hexpand : ∑ w : L.Face 0, (L.vertexLink w).eulerChar =
        (∑ w : L.Face 0, ((L.vertexLink w).faceNumber 0 : ℤ)) -
        (∑ w : L.Face 0, ((L.vertexLink w).faceNumber 1 : ℤ)) +
        (∑ w : L.Face 0, ((L.vertexLink w).faceNumber 2 : ℤ)) := by
      simp only [eulerChar_dim2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  have hs0 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 0 : ℤ) = 2 * (T.faceNumber 1 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 0) (by omega)
  have hs1 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 1 : ℤ) = 3 * (T.faceNumber 2 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 1) (by omega)
  have hs2 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 2 : ℤ) = 4 * (T.faceNumber 3 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 2) (by omega)
  have hs3 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 3 : ℤ) = 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 3) (by omega)
  have hsum_all :
      ∑ v : T.Face 0, 2 * ((T.vertexLink v).faceNumber 0 : ℤ) =
      ∑ v : T.Face 0,
        (2 * ((T.vertexLink v).faceNumber 1 : ℤ) -
         3 * ((T.vertexLink v).faceNumber 2 : ℤ) +
         4 * ((T.vertexLink v).faceNumber 3 : ℤ)) :=
    Finset.sum_congr rfl fun v _ ↦ hlink_v v
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
  have h23 : 2 * (T.faceNumber 3 : ℤ) = 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.fourDim_two_mul_faceNumber_three
  have hlin : 3 * (T.faceNumber 2 : ℤ) = 2 * (T.faceNumber 1 : ℤ) + 5 * (T.faceNumber 4 : ℤ) := by
    linarith
  exact_mod_cast hlin

/-- Vanishing of the total vertex-link Euler characteristic:
`∑ v : T.Face 0, (T.vertexLink v).eulerChar = 0`. -/
theorem fourDim_sum_eulerChar_vertexLink {n : ℕ} (T : GeneralisedTriangulation n 4)
    [hinj : T.IsFaceInjective] [hcl : T.IsFacetClosed]
    (hlink : ∀ (v : T.Face 0) (w : (T.vertexLink v).Face 0),
      ((T.vertexLink v).vertexLink w).eulerChar = 2) :
    ∑ v : T.Face 0, (T.vertexLink v).eulerChar = 0 := by
  have hs0 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 0 : ℤ) = 2 * (T.faceNumber 1 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 0) (by omega)
  have hs1 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 1 : ℤ) = 3 * (T.faceNumber 2 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 1) (by omega)
  have hs2 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 2 : ℤ) = 4 * (T.faceNumber 3 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 2) (by omega)
  have hs3 : ∑ v : T.Face 0, ((T.vertexLink v).faceNumber 3 : ℤ) = 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.sum_faceNumber_vertexLink hinj (k := 3) (by omega)
  have h23 : 2 * (T.faceNumber 3 : ℤ) = 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.fourDim_two_mul_faceNumber_three
  have h32 : 3 * (T.faceNumber 2 : ℤ) = 2 * (T.faceNumber 1 : ℤ) + 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.fourDim_three_mul_faceNumber_two hlink
  simp only [eulerChar_dim3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- Expressing the top simplex count `f_4(T)` in terms of `f_1(T)`, `f_0(T)`, and `χ(T)`. -/
theorem fourDim_faceNumber_four_eq {n : ℕ} (T : GeneralisedTriangulation n 4)
    [hinj : T.IsFaceInjective] [hcl : T.IsFacetClosed]
    (hlink : ∀ (v : T.Face 0) (w : (T.vertexLink v).Face 0),
      ((T.vertexLink v).vertexLink w).eulerChar = 2) :
    (T.faceNumber 4 : ℤ) = 2 * (T.faceNumber 1 : ℤ) + 6 * (T.eulerChar - (T.faceNumber 0 : ℤ)) := by
  have hchi := eulerChar_dim4 T
  have h23 : 2 * (T.faceNumber 3 : ℤ) = 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.fourDim_two_mul_faceNumber_three
  have h32 : 3 * (T.faceNumber 2 : ℤ) = 2 * (T.faceNumber 1 : ℤ) + 5 * (T.faceNumber 4 : ℤ) := by
    exact_mod_cast T.fourDim_three_mul_faceNumber_two hlink
  linarith

/-- Single-vertex ideal four-dimensional $f$-vector theorem: when `f_0(T) = 1` and `χ(T) = 1`,
the entire $f$-vector is determined by `f_1(T)` as `(1, f₁, 4 f₁, 5 f₁, 2 f₁)`. -/
theorem fourDim_singleVertex_ideal_fVector {n : ℕ} (T : GeneralisedTriangulation n 4)
    [hinj : T.IsFaceInjective] [hcl : T.IsFacetClosed]
    (hlink : ∀ (v : T.Face 0) (w : (T.vertexLink v).Face 0),
      ((T.vertexLink v).vertexLink w).eulerChar = 2)
    (hf0 : T.faceNumber 0 = 1) (hchi : T.eulerChar = 1) :
    T.faceNumber 2 = 4 * T.faceNumber 1 ∧
    T.faceNumber 3 = 5 * T.faceNumber 1 ∧
    T.faceNumber 4 = 2 * T.faceNumber 1 := by
  have hf4_z : (T.faceNumber 4 : ℤ) = 2 * (T.faceNumber 1 : ℤ) := by
    have h := T.fourDim_faceNumber_four_eq hlink
    have hf0_z : (T.faceNumber 0 : ℤ) = 1 := by exact_mod_cast hf0
    linarith
  have hf4 : T.faceNumber 4 = 2 * T.faceNumber 1 := by exact_mod_cast hf4_z
  have h23 := T.fourDim_two_mul_faceNumber_three
  have h32 := T.fourDim_three_mul_faceNumber_two hlink
  omega

end FourDimensional

end GeneralisedTriangulation

end LowDimTopology
