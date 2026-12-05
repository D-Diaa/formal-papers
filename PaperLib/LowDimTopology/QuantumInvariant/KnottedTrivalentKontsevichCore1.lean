/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.KontsevichGraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Framed Trivalent Skeletons, Jacobi Diagram Algebras, and Metric Lie Weight Data

This module formalizes the foundational combinatorial and algebraic structures for framed knotted
trivalent graphs and Vassiliev weight systems:
1. Abstract framed trivalent skeletons (`FramedTrivalentSkeleton`) and their combinatorial
   operations (unknot, theta, tetrahedron, framing twists, disjoint union, and triangle moves),
   with handshaking lemmas (`even_numVertices`, `two_mul_numEdges`).
2. A trivalence bridge (`IsTrivalentKontsevich`,
   `isWeightDimensional_of_isTrivalentKontsevich_two`) to `KontsevichAdmissibleGraph`.
3. Uni-trivalent Jacobi diagrams (`JacobiDiagram`) on `m` strands, the space
   `JacobiSpace k m` modulo the AS, IHX, and STU relations (`jacobiRelSubmodule`, `stuDiagramS`,
   `stuDiagramT`, `stuDiagramU`), and metric Lie algebra / multi-strand representation data
   (`MetricLieAlgebra`, `MultiStrandRep`).
-/

public section

namespace PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich

open scoped BigOperators
open PaperLib.Topology

/-! ## Section 1: Framed Trivalent Skeletons and Algebraic Operations -/

/-- A combinatorial framed trivalent skeleton consisting of framed closed loop components
(circles without vertices) and a finite set of cyclically ordered trivalent vertices whose
half-edges are paired by a fixed-point-free involution carrying integer edge framings. -/
structure FramedTrivalentSkeleton where
  /-- Number of vertex-free closed loop components. -/
  numCircles : ℕ
  /-- Integer framing on each closed loop component. -/
  circleFraming : Fin numCircles → ℤ
  /-- Number of trivalent vertices. -/
  numVertices : ℕ
  /-- Half-edge pairing involution (each edge pairs two distinct half-edges). -/
  mate : (Fin numVertices × Fin 3) → (Fin numVertices × Fin 3)
  /-- The half-edge pairing is an involution. -/
  mate_involution : ∀ h, mate (mate h) = h
  /-- No half-edge is paired with itself. -/
  mate_ne : ∀ h, mate h ≠ h
  /-- Integer framing attached to each half-edge. -/
  edgeFraming : (Fin numVertices × Fin 3) → ℤ
  /-- Edge framing is constant on each paired edge. -/
  edgeFraming_mate : ∀ h, edgeFraming (mate h) = edgeFraming h

namespace FramedTrivalentSkeleton

/-- Total number of edges of a framed trivalent skeleton (circles plus half-edge pairs). -/
def numEdges (G : FramedTrivalentSkeleton) : ℕ :=
  G.numCircles + (3 * G.numVertices) / 2

/-- Sum of all circle framings and half-edge framings (each non-circle edge counted twice). -/
def doubleEdgeFramingSum (G : FramedTrivalentSkeleton) : ℤ :=
  (∑ c : Fin G.numCircles, 2 * G.circleFraming c) +
    ∑ h : Fin G.numVertices × Fin 3, G.edgeFraming h

private lemma even_card_of_fpf_involution {α : Type*} [Fintype α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  suffices h : ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, f x ∈ s) → Even s.card by
    exact h (Fintype.card α) Finset.univ rfl (fun _ _ => Finset.mem_univ _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ s := hclosed x hx
      have hne_x : f x ≠ x := hne x
      let t := (s.erase x).erase (f x)
      have hfx_erase : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have ht_card : t.card + 2 = s.card := by
        have h1 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_erase
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have ht_closed : ∀ y ∈ t, f y ∈ t := by
        intro y hy
        simp only [t, Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy_fx, hy_x, hy_s⟩
        refine ⟨?_, ?_, hclosed y hy_s⟩
        · intro h
          apply hy_x
          calc y = f (f y) := (hinv y).symm
            _ = f (f x) := congrArg f h
            _ = x := hinv x
        · intro h
          apply hy_fx
          calc y = f (f y) := (hinv y).symm
            _ = f x := congrArg f h
      have ht_even : Even t.card := ih t.card (by omega) t rfl ht_closed
      rcases ht_even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- Handshaking lemma for trivalent skeletons: the number of trivalent vertices is even. -/
theorem even_numVertices (G : FramedTrivalentSkeleton) : Even G.numVertices := by
  have h := even_card_of_fpf_involution G.mate G.mate_involution G.mate_ne
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  rcases h with ⟨k, hk⟩
  exact ⟨G.numVertices / 2, by omega⟩

/-- Twice the edge count equals twice the number of circles plus three times the vertex count. -/
theorem two_mul_numEdges (G : FramedTrivalentSkeleton) :
    2 * G.numEdges = 2 * G.numCircles + 3 * G.numVertices := by
  rcases even_numVertices G with ⟨k, hk⟩
  simp only [numEdges]
  omega

/-- The $f$-framed unknot skeleton: one circle of framing $f$ and no trivalent vertices. -/
@[expose] def unknot (f : ℤ) : FramedTrivalentSkeleton where
  numCircles := 1
  circleFraming := fun _ => f
  numVertices := 0
  mate := fun h => Fin.elim0 h.1
  mate_involution := fun h => Fin.elim0 h.1
  mate_ne := fun h => Fin.elim0 h.1
  edgeFraming := fun h => Fin.elim0 h.1
  edgeFraming_mate := fun h => Fin.elim0 h.1

/-- The standard framed theta graph $\Theta_{f_0, f_1, f_2}$ with 2 vertices and 3 edges. -/
@[expose] def theta (f₀ f₁ f₂ : ℤ) : FramedTrivalentSkeleton where
  numCircles := 0
  circleFraming := Fin.elim0
  numVertices := 2
  mate := fun h => (⟨1 - h.1.val, by omega⟩, h.2)
  mate_involution := fun ⟨v, i⟩ => by
    ext
    · dsimp only
      omega
    · rfl
  mate_ne := by
    rintro ⟨v, i⟩ h
    have hv := congrArg (fun p : Fin 2 × Fin 3 => p.1.val) h
    simp only at hv
    omega
  edgeFraming := fun h =>
    match h.2 with
    | ⟨0, _⟩ => f₀
    | ⟨1, _⟩ => f₁
    | ⟨2, _⟩ => f₂
  edgeFraming_mate := fun _ => rfl

/-- Half-edge pairing of the tetrahedron skeleton $K_4$. -/
def tetraMate : (Fin 4 × Fin 3) → (Fin 4 × Fin 3)
  | (⟨0, _⟩, ⟨0, _⟩) => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | (⟨1, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | (⟨0, _⟩, ⟨1, _⟩) => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | (⟨2, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | (⟨0, _⟩, ⟨2, _⟩) => (⟨3, by decide⟩, ⟨0, by decide⟩)
  | (⟨3, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | (⟨1, _⟩, ⟨1, _⟩) => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | (⟨2, _⟩, ⟨1, _⟩) => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | (⟨1, _⟩, ⟨2, _⟩) => (⟨3, by decide⟩, ⟨1, by decide⟩)
  | (⟨3, _⟩, ⟨1, _⟩) => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | (⟨2, _⟩, ⟨2, _⟩) => (⟨3, by decide⟩, ⟨2, by decide⟩)
  | (⟨3, _⟩, ⟨2, _⟩) => (⟨2, by decide⟩, ⟨2, by decide⟩)

lemma tetraMate_involution (h : Fin 4 × Fin 3) : tetraMate (tetraMate h) = h := by
  rcases h with ⟨v, i⟩
  fin_cases v <;> fin_cases i <;> rfl

lemma tetraMate_ne (h : Fin 4 × Fin 3) : tetraMate h ≠ h := by
  rcases h with ⟨v, i⟩
  fin_cases v <;> fin_cases i <;> decide

/-- The 0-framed tetrahedron skeleton $K_4$ with 4 vertices and 6 edges. -/
@[expose] def tetrahedron : FramedTrivalentSkeleton where
  numCircles := 0
  circleFraming := Fin.elim0
  numVertices := 4
  mate := tetraMate
  mate_involution := tetraMate_involution
  mate_ne := tetraMate_ne
  edgeFraming := fun _ => 0
  edgeFraming_mate := fun _ => rfl

@[simp] lemma unknot_numVertices (f : ℤ) : (unknot f).numVertices = 0 := rfl

@[simp] lemma unknot_numEdges (f : ℤ) : (unknot f).numEdges = 1 := by simp [numEdges, unknot]

@[simp] lemma theta_numVertices (f₀ f₁ f₂ : ℤ) : (theta f₀ f₁ f₂).numVertices = 2 := rfl

@[simp] lemma theta_numEdges (f₀ f₁ f₂ : ℤ) : (theta f₀ f₁ f₂).numEdges = 3 := by
  simp [numEdges, theta]

@[simp] lemma tetrahedron_numVertices : tetrahedron.numVertices = 4 := rfl

@[simp] lemma tetrahedron_numEdges : tetrahedron.numEdges = 6 := by simp [numEdges, tetrahedron]

/-- Framing twist on a closed circle component: adds $k$ to the framing of circle $c$. -/
@[expose] def twistCircle (G : FramedTrivalentSkeleton) (c : Fin G.numCircles) (k : ℤ) :
    FramedTrivalentSkeleton where
  numCircles := G.numCircles
  circleFraming := fun i => if i = c then G.circleFraming i + k else G.circleFraming i
  numVertices := G.numVertices
  mate := G.mate
  mate_involution := G.mate_involution
  mate_ne := G.mate_ne
  edgeFraming := G.edgeFraming
  edgeFraming_mate := G.edgeFraming_mate

/-- Framing twist on a non-circle edge: adds $k$ to the framing of both half-edges of $h$. -/
@[expose] def twistEdge (G : FramedTrivalentSkeleton) (h : Fin G.numVertices × Fin 3) (k : ℤ) :
    FramedTrivalentSkeleton where
  numCircles := G.numCircles
  circleFraming := G.circleFraming
  numVertices := G.numVertices
  mate := G.mate
  mate_involution := G.mate_involution
  mate_ne := G.mate_ne
  edgeFraming := fun x =>
    if x = h ∨ x = G.mate h then G.edgeFraming x + k else G.edgeFraming x
  edgeFraming_mate := fun x => by
    by_cases hx : x = h ∨ x = G.mate h
    · have hmx : G.mate x = h ∨ G.mate x = G.mate h := by
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (G.mate_involution h)
      simp [hx, hmx, G.edgeFraming_mate x]
    · have hmx : ¬ (G.mate x = h ∨ G.mate x = G.mate h) := by
        rintro (h1 | h2)
        · exact hx (Or.inr (by rw [← h1, G.mate_involution]))
        · exact hx (Or.inl (by
            have := congrArg G.mate h2
            simpa [G.mate_involution] using this))
      simp [hx, hmx, G.edgeFraming_mate x]

lemma twistCircle_zero (G : FramedTrivalentSkeleton) (c : Fin G.numCircles) :
    G.twistCircle c 0 = G := by
  cases G
  simp only [twistCircle, add_zero, ite_self]

lemma twistCircle_add (G : FramedTrivalentSkeleton) (c : Fin G.numCircles) (k₁ k₂ : ℤ) :
    (G.twistCircle c k₁).twistCircle c k₂ = G.twistCircle c (k₁ + k₂) := by
  dsimp only [twistCircle]
  congr 1
  funext i
  split_ifs <;> ring

lemma twistEdge_zero (G : FramedTrivalentSkeleton) (h : Fin G.numVertices × Fin 3) :
    G.twistEdge h 0 = G := by
  cases G
  simp [twistEdge]

lemma twistEdge_add (G : FramedTrivalentSkeleton) (h : Fin G.numVertices × Fin 3) (k₁ k₂ : ℤ) :
    (G.twistEdge h k₁).twistEdge h k₂ = G.twistEdge h (k₁ + k₂) := by
  simp only [twistEdge]
  congr 1
  funext x
  by_cases hx : x = h ∨ x = G.mate h <;> simp [hx, add_assoc]

/-- Half-edge pairing on the disjoint union of two skeletons. -/
def disjointUnionMate (G₁ G₂ : FramedTrivalentSkeleton)
    (h : Fin (G₁.numVertices + G₂.numVertices) × Fin 3) :
    Fin (G₁.numVertices + G₂.numVertices) × Fin 3 :=
  if hv : h.1.val < G₁.numVertices then
    let p := G₁.mate (⟨h.1.val, hv⟩, h.2)
    (⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt (Nat.le_add_right _ _)⟩, p.2)
  else
    let p := G₂.mate (⟨h.1.val - G₁.numVertices, by omega⟩, h.2)
    (⟨G₁.numVertices + p.1.val, by omega⟩, p.2)

/-- Edge framing on the disjoint union of two skeletons. -/
def disjointUnionFraming (G₁ G₂ : FramedTrivalentSkeleton)
    (h : Fin (G₁.numVertices + G₂.numVertices) × Fin 3) : ℤ :=
  if hv : h.1.val < G₁.numVertices then
    G₁.edgeFraming (⟨h.1.val, hv⟩, h.2)
  else
    G₂.edgeFraming (⟨h.1.val - G₁.numVertices, by omega⟩, h.2)

lemma disjointUnionMate_involution (G₁ G₂ : FramedTrivalentSkeleton)
    (h : Fin (G₁.numVertices + G₂.numVertices) × Fin 3) :
    disjointUnionMate G₁ G₂ (disjointUnionMate G₁ G₂ h) = h := by
  rcases h with ⟨v, i⟩
  unfold disjointUnionMate
  by_cases hv : v.val < G₁.numVertices
  · simp only [hv, ↓reduceDIte]
    have hlt : (G₁.mate (⟨v.val, hv⟩, i)).1.val < G₁.numVertices :=
      (G₁.mate (⟨v.val, hv⟩, i)).1.isLt
    simp only [hlt, ↓reduceDIte]
    have hinv : G₁.mate (G₁.mate (⟨v.val, hv⟩, i)) = (⟨v.val, hv⟩, i) :=
      G₁.mate_involution _
    ext <;> simp only [Fin.eta, Prod.mk.eta, hinv]
  · simp only [hv, ↓reduceDIte]
    have hnot : ¬ (G₁.numVertices + (G₂.mate (⟨v.val - G₁.numVertices, by omega⟩, i)).1.val <
        G₁.numVertices) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : G₁.numVertices + (G₂.mate (⟨v.val - G₁.numVertices, by omega⟩, i)).1.val -
        G₁.numVertices = (G₂.mate (⟨v.val - G₁.numVertices, by omega⟩, i)).1.val := by omega
    have hinv : G₂.mate (G₂.mate (⟨v.val - G₁.numVertices, by omega⟩, i)) =
        (⟨v.val - G₁.numVertices, by omega⟩, i) := G₂.mate_involution _
    ext
    · simp only [hsub, Fin.eta, Prod.mk.eta, hinv]; omega
    · simp only [hsub, Fin.eta, Prod.mk.eta, hinv]

lemma disjointUnionMate_ne (G₁ G₂ : FramedTrivalentSkeleton)
    (h : Fin (G₁.numVertices + G₂.numVertices) × Fin 3) :
    disjointUnionMate G₁ G₂ h ≠ h := by
  intro heq
  unfold disjointUnionMate at heq
  by_cases hv : h.1.val < G₁.numVertices
  · rw [dite_eq_left hv] at heq
    apply G₁.mate_ne (⟨h.1.val, hv⟩, h.2)
    ext
    · exact congrArg (fun x => x.1.val) heq
    · exact congrArg (fun x => x.2.val) heq
  · rw [dite_eq_right hv] at heq
    apply G₂.mate_ne (⟨h.1.val - G₁.numVertices, by omega⟩, h.2)
    have h1 := congrArg (fun x => x.1.val) heq
    have h2 := congrArg (fun x => x.2.val) heq
    ext
    · dsimp only at h1 ⊢; omega
    · exact h2

lemma disjointUnionFraming_mate (G₁ G₂ : FramedTrivalentSkeleton)
    (h : Fin (G₁.numVertices + G₂.numVertices) × Fin 3) :
    disjointUnionFraming G₁ G₂ (disjointUnionMate G₁ G₂ h) = disjointUnionFraming G₁ G₂ h := by
  unfold disjointUnionFraming disjointUnionMate
  by_cases hv : h.1.val < G₁.numVertices
  · simp only [hv, ↓reduceDIte, Fin.is_lt, Fin.eta, Prod.mk.eta]
    exact G₁.edgeFraming_mate (⟨h.1.val, hv⟩, h.2)
  · have hnot : ¬ G₁.numVertices + (G₂.mate (⟨h.1.val - G₁.numVertices, by omega⟩, h.2)).1.val
      < G₁.numVertices := by omega
    simp only [hv, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, Prod.mk.eta]
    exact G₂.edgeFraming_mate (⟨h.1.val - G₁.numVertices, by omega⟩, h.2)

/-- Disjoint union of two framed trivalent skeletons. -/
@[expose] def disjointUnion (G₁ G₂ : FramedTrivalentSkeleton) : FramedTrivalentSkeleton where
  numCircles := G₁.numCircles + G₂.numCircles
  circleFraming := Fin.addCases G₁.circleFraming G₂.circleFraming
  numVertices := G₁.numVertices + G₂.numVertices
  mate := disjointUnionMate G₁ G₂
  mate_involution := disjointUnionMate_involution G₁ G₂
  mate_ne := disjointUnionMate_ne G₁ G₂
  edgeFraming := disjointUnionFraming G₁ G₂
  edgeFraming_mate := disjointUnionFraming_mate G₁ G₂

@[simp] lemma numVertices_disjointUnion (G₁ G₂ : FramedTrivalentSkeleton) :
    (G₁.disjointUnion G₂).numVertices = G₁.numVertices + G₂.numVertices := rfl

lemma numEdges_disjointUnion (G₁ G₂ : FramedTrivalentSkeleton) :
    (G₁.disjointUnion G₂).numEdges = G₁.numEdges + G₂.numEdges := by
  have h := (G₁.disjointUnion G₂).two_mul_numEdges
  have h₁ := G₁.two_mul_numEdges
  have h₂ := G₂.two_mul_numEdges
  change 2 * (G₁.disjointUnion G₂).numEdges =
    2 * (G₁.numCircles + G₂.numCircles) + 3 * (G₁.numVertices + G₂.numVertices) at h
  omega

/-- Redirect a half-edge of `G` into the triangle-expanded skeleton at vertex `v`. -/
def triangleLiftHalfEdge (G : FramedTrivalentSkeleton) (v : Fin G.numVertices)
    (p : Fin G.numVertices × Fin 3) : Fin (G.numVertices + 2) × Fin 3 :=
  if p.1 = v then
    match p.2 with
    | ⟨0, _⟩ => (⟨v.val, by omega⟩, ⟨0, by decide⟩)
    | ⟨1, _⟩ => (⟨G.numVertices, by omega⟩, ⟨0, by decide⟩)
    | ⟨2, _⟩ => (⟨G.numVertices + 1, by omega⟩, ⟨0, by decide⟩)
  else
    (⟨p.1.val, by omega⟩, p.2)

/-- Half-edge pairing for the triangle (bubble-insertion) move at vertex `v`. -/
def triangleMoveMate (G : FramedTrivalentSkeleton) (v : Fin G.numVertices)
    (h : Fin (G.numVertices + 2) × Fin 3) : Fin (G.numVertices + 2) × Fin 3 :=
  let ⟨u, i⟩ := h
  if hu : u.val < G.numVertices then
    let u' : Fin G.numVertices := ⟨u.val, hu⟩
    if u' = v then
      match i with
      | ⟨0, _⟩ => G.triangleLiftHalfEdge v (G.mate (v, ⟨0, by decide⟩))
      | ⟨1, _⟩ => (⟨G.numVertices, by omega⟩, ⟨2, by decide⟩)
      | ⟨2, _⟩ => (⟨G.numVertices + 1, by omega⟩, ⟨1, by decide⟩)
    else
      G.triangleLiftHalfEdge v (G.mate (u', i))
  else if u.val = G.numVertices then
    match i with
    | ⟨0, _⟩ => G.triangleLiftHalfEdge v (G.mate (v, ⟨1, by decide⟩))
    | ⟨1, _⟩ => (⟨G.numVertices + 1, by omega⟩, ⟨2, by decide⟩)
    | ⟨2, _⟩ => (⟨v.val, by omega⟩, ⟨1, by decide⟩)
  else
    match i with
    | ⟨0, _⟩ => G.triangleLiftHalfEdge v (G.mate (v, ⟨2, by decide⟩))
    | ⟨1, _⟩ => (⟨v.val, by omega⟩, ⟨2, by decide⟩)
    | ⟨2, _⟩ => (⟨G.numVertices, by omega⟩, ⟨1, by decide⟩)

/-- Edge framing assignment for the triangle move at vertex `v`. -/
def triangleMoveFraming (G : FramedTrivalentSkeleton) (v : Fin G.numVertices)
    (h : Fin (G.numVertices + 2) × Fin 3) : ℤ :=
  let ⟨u, i⟩ := h
  if hu : u.val < G.numVertices then
    let u' : Fin G.numVertices := ⟨u.val, hu⟩
    if u' = v then
      match i with
      | ⟨0, _⟩ => G.edgeFraming (v, ⟨0, by decide⟩)
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 0
    else G.edgeFraming (u', i)
  else if u.val = G.numVertices then
    match i with
    | ⟨0, _⟩ => G.edgeFraming (v, ⟨1, by decide⟩)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
  else
    match i with
    | ⟨0, _⟩ => G.edgeFraming (v, ⟨2, by decide⟩)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0

lemma triangleMoveMate_involution (G : FramedTrivalentSkeleton) (v : Fin G.numVertices)
    (h : Fin (G.numVertices + 2) × Fin 3) :
    G.triangleMoveMate v (G.triangleMoveMate v h) = h := by
  have hlift : ∀ p : Fin G.numVertices × Fin 3,
      G.triangleMoveMate v (G.triangleLiftHalfEdge v p) = G.triangleLiftHalfEdge v (G.mate p) := by
    rintro ⟨w, ⟨j, hj⟩⟩
    by_cases hw : w = v
    · subst hw; interval_cases j <;> simp [triangleLiftHalfEdge, triangleMoveMate, w.isLt]
    · simp [triangleLiftHalfEdge, triangleMoveMate, hw, w.isLt]
  rcases h with ⟨⟨u, hu_lt⟩, ⟨i, hi_lt⟩⟩
  by_cases hu : u < G.numVertices
  · by_cases huv : (⟨u, hu⟩ : Fin G.numVertices) = v
    · have hu_eq : u = v.val := congrArg Fin.val huv
      subst hu_eq
      interval_cases i
      · have h1 : G.triangleMoveMate v (⟨v.val, hu_lt⟩, ⟨0, hi_lt⟩) =
            G.triangleLiftHalfEdge v (G.mate (v, ⟨0, by decide⟩)) := by
          simp [triangleMoveMate, hu]
        rw [h1, hlift, G.mate_involution]; simp [triangleLiftHalfEdge]
      · simp [triangleMoveMate, hu]
      · simp [triangleMoveMate, hu]
    · have h1 : G.triangleMoveMate v (⟨u, hu_lt⟩, ⟨i, hi_lt⟩) =
          G.triangleLiftHalfEdge v (G.mate (⟨u, hu⟩, ⟨i, hi_lt⟩)) := by
        simp [triangleMoveMate, hu, huv]
      rw [h1, hlift, G.mate_involution]; simp [triangleLiftHalfEdge, huv]
  · by_cases hu2 : u = G.numVertices
    · subst hu2
      interval_cases i
      · have h1 : G.triangleMoveMate v (⟨G.numVertices, hu_lt⟩, ⟨0, hi_lt⟩) =
            G.triangleLiftHalfEdge v (G.mate (v, ⟨1, by decide⟩)) := by
          simp [triangleMoveMate]
        rw [h1, hlift, G.mate_involution]; simp [triangleLiftHalfEdge]
      · simp [triangleMoveMate]
      · simp [triangleMoveMate, v.isLt]
    · have hu3 : u = G.numVertices + 1 := by omega
      subst hu3
      interval_cases i
      · have h1 : G.triangleMoveMate v (⟨G.numVertices + 1, hu_lt⟩, ⟨0, hi_lt⟩) =
            G.triangleLiftHalfEdge v (G.mate (v, ⟨2, by decide⟩)) := by
          simp [triangleMoveMate]
        rw [h1, hlift, G.mate_involution]; simp [triangleLiftHalfEdge]
      · simp [triangleMoveMate, v.isLt]
      · simp [triangleMoveMate]

lemma triangleMoveMate_ne (G : FramedTrivalentSkeleton) (v : Fin G.numVertices)
    (h : Fin (G.numVertices + 2) × Fin 3) :
    G.triangleMoveMate v h ≠ h := by
  have hlift_inj : ∀ p q : Fin G.numVertices × Fin 3,
      G.triangleLiftHalfEdge v p = G.triangleLiftHalfEdge v q → p = q := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    have hv := v.isLt; have hp1 := p1.isLt; have hq1 := q1.isLt
    dsimp [triangleLiftHalfEdge] at hpq
    by_cases hp : p1 = v <;> by_cases hq : q1 = v
    · subst hp; subst hq; fin_cases p2 <;> fin_cases q2 <;> simp_all [Fin.ext_iff] <;> omega
    · simp only [hp, hq, ↓reduceIte] at hpq
      fin_cases p2
      · exact absurd (Fin.ext (by simpa using (congrArg (fun x => x.1.val) hpq).symm)) hq
      · have h1 := congrArg (fun x => x.1.val) hpq; simp only at h1; omega
      · have h1 := congrArg (fun x => x.1.val) hpq; simp only at h1; omega
    · simp only [hp, hq, ↓reduceIte] at hpq
      fin_cases q2
      · exact absurd (Fin.ext (by simpa using congrArg (fun x => x.1.val) hpq)) hp
      · have h1 := congrArg (fun x => x.1.val) hpq; simp only at h1; omega
      · have h1 := congrArg (fun x => x.1.val) hpq; simp only at h1; omega
    · simp only [hp, hq, ↓reduceIte] at hpq
      ext
      · exact congrArg (fun x => x.1.val) hpq
      · exact congrArg (fun x => x.2.val) hpq
  rcases h with ⟨u, i⟩
  intro heq
  dsimp [triangleMoveMate] at heq
  by_cases hu : u.val < G.numVertices
  · simp only [hu, ↓reduceDIte] at heq
    by_cases huv : (⟨u.val, hu⟩ : Fin G.numVertices) = v
    · simp only [huv, ↓reduceIte] at heq
      have hu_val : u.val = v.val := congrArg Fin.val huv
      fin_cases i
      · apply G.mate_ne (v, ⟨0, by decide⟩); apply hlift_inj
        refine heq.trans ?_; simp [triangleLiftHalfEdge, Fin.ext_iff, hu_val]
      · have h1 := congrArg (fun x => x.1.val) heq; simp only at h1; omega
      · have h1 := congrArg (fun x => x.1.val) heq; simp only at h1; omega
    · simp only [huv, ↓reduceIte] at heq
      apply G.mate_ne (⟨u.val, hu⟩, i); apply hlift_inj
      rw [heq]; simp [triangleLiftHalfEdge, huv]
  · simp only [hu, ↓reduceDIte] at heq
    by_cases hu2 : u.val = G.numVertices
    · simp only [hu2, ↓reduceIte] at heq
      fin_cases i
      · apply G.mate_ne (v, ⟨1, by decide⟩); apply hlift_inj
        refine heq.trans ?_; simp [triangleLiftHalfEdge, Fin.ext_iff, hu2]
      · have h1 := congrArg (fun x => x.1.val) heq; simp only at h1; omega
      · have h1 := congrArg (fun x => x.1.val) heq; have hv := v.isLt; simp only at h1; omega
    · simp only [hu2, ↓reduceIte] at heq
      have hu3 : u.val = G.numVertices + 1 := by have := u.isLt; omega
      fin_cases i
      · apply G.mate_ne (v, ⟨2, by decide⟩); apply hlift_inj
        refine heq.trans ?_; simp [triangleLiftHalfEdge, Fin.ext_iff, hu3]
      · have h1 := congrArg (fun x => x.1.val) heq; have hv := v.isLt; simp only at h1; omega
      · have h1 := congrArg (fun x => x.1.val) heq; simp only at h1; omega

lemma triangleMoveFraming_mate (G : FramedTrivalentSkeleton) (v : Fin G.numVertices)
    (h : Fin (G.numVertices + 2) × Fin 3) :
    G.triangleMoveFraming v (G.triangleMoveMate v h) = G.triangleMoveFraming v h := by
  have hlt : ¬ G.numVertices + 1 < G.numVertices := by omega
  have hlift : ∀ p : Fin G.numVertices × Fin 3,
      G.triangleMoveFraming v (G.triangleLiftHalfEdge v p) = G.edgeFraming p := by
    rintro ⟨w, j⟩
    unfold triangleLiftHalfEdge triangleMoveFraming
    by_cases hw : w = v
    · subst w; fin_cases j <;> simp [v.isLt, hlt]
    · simp [w.isLt, hw]
  rcases h with ⟨u, i⟩
  by_cases hu : u.val < G.numVertices
  · by_cases huv : (⟨u.val, hu⟩ : Fin G.numVertices) = v
    · fin_cases i
      · trans G.edgeFraming (G.mate (v, 0))
        · simp [triangleMoveMate, hu, huv, hlift]
        · rw [G.edgeFraming_mate]; simp [triangleMoveFraming, hu, huv]
      · simp [triangleMoveMate, triangleMoveFraming, hu, huv]
      · simp [triangleMoveMate, triangleMoveFraming, hu, huv, hlt]
    · trans G.edgeFraming (G.mate (⟨u.val, hu⟩, i))
      · simp [triangleMoveMate, hu, huv, hlift]
      · rw [G.edgeFraming_mate]; simp [triangleMoveFraming, hu, huv]
  · by_cases hu2 : u.val = G.numVertices
    · fin_cases i
      · trans G.edgeFraming (G.mate (v, 1))
        · simp [triangleMoveMate, hu2, hlift]
        · rw [G.edgeFraming_mate]; simp [triangleMoveFraming, hu2]
      · simp [triangleMoveMate, triangleMoveFraming, hu2, hlt]
      · simp [triangleMoveMate, triangleMoveFraming, hu2, v.isLt]
    · fin_cases i
      · trans G.edgeFraming (G.mate (v, 2))
        · simp [triangleMoveMate, hu, hu2, hlift]
        · rw [G.edgeFraming_mate]; simp [triangleMoveFraming, hu, hu2]
      · simp [triangleMoveMate, triangleMoveFraming, hu, hu2, v.isLt]
      · simp [triangleMoveMate, triangleMoveFraming, hu, hu2]

/-- Triangle (bubble-insertion) move at vertex $v$: replaces $v$ by a triangle of 3 vertices
with 0-framed internal edges, increasing the vertex count by 2 and the edge count by 3. -/
@[expose] def triangleMove (G : FramedTrivalentSkeleton) (v : Fin G.numVertices) :
    FramedTrivalentSkeleton where
  numCircles := G.numCircles
  circleFraming := G.circleFraming
  numVertices := G.numVertices + 2
  mate := G.triangleMoveMate v
  mate_involution := G.triangleMoveMate_involution v
  mate_ne := G.triangleMoveMate_ne v
  edgeFraming := G.triangleMoveFraming v
  edgeFraming_mate := G.triangleMoveFraming_mate v

@[simp] lemma numVertices_triangleMove (G : FramedTrivalentSkeleton) (v : Fin G.numVertices) :
    (G.triangleMove v).numVertices = G.numVertices + 2 := rfl

lemma numEdges_triangleMove (G : FramedTrivalentSkeleton) (v : Fin G.numVertices) :
    (G.triangleMove v).numEdges = G.numEdges + 3 := by
  simp only [numEdges, triangleMove]
  omega

lemma triangleMove_theta_counts (f₀ f₁ f₂ : ℤ) (v : Fin 2) :
    ((theta f₀ f₁ f₂).triangleMove v).numVertices = tetrahedron.numVertices ∧
      ((theta f₀ f₁ f₂).triangleMove v).numEdges = tetrahedron.numEdges := by
  exact ⟨rfl, rfl⟩

end FramedTrivalentSkeleton

/-! ## Section 2: Bridge to `KontsevichAdmissibleGraph` and Uni-Trivalent Jacobi Diagrams -/

/-- A `KontsevichAdmissibleGraph` is trivalent when every internal vertex has out-degree 2
(matching internal trivalent vertices with one incoming and two outgoing half-edges). -/
def IsTrivalentKontsevich {n m : ℕ} (Γ : KontsevichAdmissibleGraph n m) : Prop :=
  ∀ v : Fin n, Γ.outDegree v = 2

lemma edgeCount_of_isTrivalentKontsevich {n m : ℕ}
    (Γ : KontsevichAdmissibleGraph n m) (h : IsTrivalentKontsevich Γ) :
    Γ.edgeCount = 2 * n := by
  unfold IsTrivalentKontsevich at h
  rw [Γ.edgeCount_def]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Every trivalent Kontsevich admissible graph on 2 boundary points automatically satisfies
the Kontsevich weight-dimensionality condition `edgeCount = 2 * n + m - 2`. -/
theorem isWeightDimensional_of_isTrivalentKontsevich_two {n : ℕ}
    (Γ : KontsevichAdmissibleGraph n 2) (h : IsTrivalentKontsevich Γ) :
    Γ.IsWeightDimensional := by
  rw [KontsevichAdmissibleGraph.isWeightDimensional_iff, edgeCount_of_isTrivalentKontsevich Γ h]
  omega

lemma elementaryKontsevichGraph_two_isTrivalent :
    IsTrivalentKontsevich (elementaryKontsevichGraph 2) := by
  intro v
  exact outDegree_elementaryKontsevichGraph 2 v

/-- A uni-trivalent Jacobi diagram on $m$ oriented strands: `numInternal` cyclically ordered
internal trivalent vertices, `strandLegs i` ordered univalent legs along strand $i$, and
`numEdges` edges given by a bijection between edge endpoints and all half-edges. -/
structure JacobiDiagram (m : ℕ) where
  /-- Number of internal trivalent vertices. -/
  numInternal : ℕ
  /-- Number of univalent attachments along each strand. -/
  strandLegs : Fin m → ℕ
  /-- Total number of edges in the diagram. -/
  numEdges : ℕ
  /-- Bijection pairing each edge endpoint `(e, side)` with an internal or strand half-edge. -/
  edgeEquiv :
    (Fin numEdges × Bool) ≃ ((Fin numInternal × Fin 3) ⊕ (Σ i : Fin m, Fin (strandLegs i)))

/-- The type of all half-edges (internal trivalent ports and univalent strand legs) of a
Jacobi diagram. -/
abbrev JacobiHalfEdge {m : ℕ} (D : JacobiDiagram m) : Type :=
  (Fin D.numInternal × Fin 3) ⊕ (Σ i : Fin m, Fin (D.strandLegs i))

namespace JacobiDiagram

/-- Total number of univalent strand legs of a Jacobi diagram. -/
def totalStrandLegs {m : ℕ} (D : JacobiDiagram m) : ℕ :=
  ∑ i : Fin m, D.strandLegs i

/-- The Vassiliev degree of a uni-trivalent Jacobi diagram, equal to
`numEdges - numInternal = (numInternal + totalStrandLegs) / 2`. -/
def degree {m : ℕ} (D : JacobiDiagram m) : ℕ :=
  D.numEdges - D.numInternal

lemma two_mul_numEdges {m : ℕ} (D : JacobiDiagram m) :
    2 * D.numEdges = 3 * D.numInternal + D.totalStrandLegs := by
  have h := Fintype.card_congr D.edgeEquiv
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_sum,
    Fintype.card_sigma] at h
  unfold totalStrandLegs
  linarith

/-- Twice the degree of a Jacobi diagram equals the total number of internal and univalent
vertices. -/
theorem two_mul_degree {m : ℕ} (D : JacobiDiagram m) :
    2 * D.degree = D.numInternal + D.totalStrandLegs := by
  have h := D.two_mul_numEdges
  unfold degree
  omega

/-- The empty Jacobi diagram on $m$ strands (degree 0). -/
@[expose] def empty (m : ℕ) : JacobiDiagram m where
  numInternal := 0
  strandLegs := fun _ => 0
  numEdges := 0
  edgeEquiv :=
    { toFun := fun p => Fin.elim0 p.1
      invFun := fun h => match h with
        | Sum.inl p => Fin.elim0 p.1
        | Sum.inr p => Fin.elim0 p.2
      left_inv := fun p => Fin.elim0 p.1
      right_inv := fun h => match h with
        | Sum.inl p => Fin.elim0 p.1
        | Sum.inr p => Fin.elim0 p.2 }

@[simp] lemma degree_empty (m : ℕ) : (empty m).degree = 0 := by simp [degree, empty]

/-- A single chord connecting distinct strands $i \neq j$ (degree 1). -/
@[expose] def singleChord (m : ℕ) (i j : Fin m) (hij : i ≠ j) : JacobiDiagram m where
  numInternal := 0
  strandLegs := fun s => if s = i ∨ s = j then 1 else 0
  numEdges := 1
  edgeEquiv :=
    { toFun := fun p =>
        if p.2 then Sum.inr ⟨j, ⟨0, by simp⟩⟩ else Sum.inr ⟨i, ⟨0, by simp⟩⟩
      invFun := fun h => match h with
        | Sum.inl p => Fin.elim0 p.1
        | Sum.inr ⟨s, _⟩ =>
          if s = i then (⟨0, by decide⟩, false)
          else (⟨0, by decide⟩, true)
      left_inv := fun ⟨⟨e, he⟩, b⟩ => by
        have he0 : e = 0 := by omega
        subst he0
        cases b <;> simp [hij.symm]
      right_inv := fun h => match h with
        | Sum.inl p => Fin.elim0 p.1
        | Sum.inr ⟨s, ⟨k, hk⟩⟩ => by
          by_cases hsi : s = i
          · subst hsi
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            simp
          · have hsj : s = j := by
              by_contra hsj
              simp [hsi, hsj] at hk
            subst hsj
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            simp [hij.symm] }

@[simp] lemma degree_singleChord (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    (singleChord m i j hij).degree = 1 := by simp [degree, singleChord]

/-- An isolated chord attached twice to the same strand $i$ (the framing chord $\theta_i$,
degree 1). -/
@[expose] def isolatedChord (m : ℕ) (i : Fin m) : JacobiDiagram m where
  numInternal := 0
  strandLegs := fun s => if s = i then 2 else 0
  numEdges := 1
  edgeEquiv :=
    { toFun := fun p =>
        if p.2 then Sum.inr ⟨i, ⟨1, by simp⟩⟩ else Sum.inr ⟨i, ⟨0, by simp⟩⟩
      invFun := fun h => match h with
        | Sum.inl p => Fin.elim0 p.1
        | Sum.inr ⟨_, k⟩ =>
          if k.val = 0 then (⟨0, by decide⟩, false) else (⟨0, by decide⟩, true)
      left_inv := fun ⟨⟨e, he⟩, b⟩ => by
        have he0 : e = 0 := by omega
        subst he0
        cases b <;> rfl
      right_inv := fun h => match h with
        | Sum.inl p => Fin.elim0 p.1
        | Sum.inr ⟨s, ⟨k, hk⟩⟩ => by
          have hsi : s = i := by
            by_contra hsi
            simp [hsi] at hk
          subst hsi
          simp at hk
          interval_cases k <;> rfl }

@[simp] lemma degree_isolatedChord (m : ℕ) (i : Fin m) :
    (isolatedChord m i).degree = 1 := by simp [degree, isolatedChord]

/-- The AS (antisymmetry) swap at an internal vertex $v$: exchanges half-edges `(v, 0)` and
`(v, 1)` while keeping all other attachments fixed. -/
@[expose] def swapInternal {m : ℕ} (D : JacobiDiagram m) (v : Fin D.numInternal) :
    JacobiDiagram m where
  numInternal := D.numInternal
  strandLegs := D.strandLegs
  numEdges := D.numEdges
  edgeEquiv := D.edgeEquiv.trans
    (Equiv.swap (Sum.inl (v, (0 : Fin 3))) (Sum.inl (v, (1 : Fin 3))))

@[simp] lemma degree_swapInternal {m : ℕ} (D : JacobiDiagram m) (v : Fin D.numInternal) :
    (D.swapInternal v).degree = D.degree := by simp [degree, swapInternal]

/-- Cyclic 3-permutation of the three external ports `(u, 0), (u, 1), (v, 1)` around an
internal edge connecting `u ≠ v`, used to form the $I, H, X$ triple in the IHX relation. -/
@[expose] def ihxPerm {m : ℕ} (D : JacobiDiagram m) (u v : Fin D.numInternal) :
    Equiv.Perm (JacobiHalfEdge D) :=
  (Equiv.swap (Sum.inl (u, (0 : Fin 3))) (Sum.inl (u, (1 : Fin 3)))).trans
    (Equiv.swap (Sum.inl (u, (1 : Fin 3))) (Sum.inl (v, (1 : Fin 3))))

/-- Apply one cyclic IHX step around distinct internal vertices $u \neq v$. -/
@[expose] def cycleIHX {m : ℕ} (D : JacobiDiagram m) (u v : Fin D.numInternal) :
    JacobiDiagram m where
  numInternal := D.numInternal
  strandLegs := D.strandLegs
  numEdges := D.numEdges
  edgeEquiv := D.edgeEquiv.trans (D.ihxPerm u v)

@[simp] lemma degree_cycleIHX {m : ℕ} (D : JacobiDiagram m) (u v : Fin D.numInternal) :
    (D.cycleIHX u v).degree = D.degree := by simp [degree, cycleIHX]

/-- A diagram has an internal edge joining `(u, 2)` and `(v, 0)` at edge index `e`. -/
@[expose] def HasInternalEdge {m : ℕ} (D : JacobiDiagram m) (u v : Fin D.numInternal)
    (e : Fin D.numEdges) : Prop :=
  u ≠ v ∧ D.edgeEquiv (e, false) = Sum.inl (u, 2) ∧ D.edgeEquiv (e, true) = Sum.inl (v, 0)

private def insertFinTo {r : ℕ} (p : Fin (r + 1)) : Fin r ⊕ Unit → Fin (r + 1)
  | Sum.inl k => if k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  | Sum.inr () => p

private def insertFinInv {r : ℕ} (p : Fin (r + 1)) (k : Fin (r + 1)) : Fin r ⊕ Unit :=
  if h1 : k.val < p.val then Sum.inl ⟨k.val, by omega⟩
  else if h2 : k.val = p.val then Sum.inr ()
  else Sum.inl ⟨k.val - 1, by omega⟩

private lemma insertFin_left_inv {r : ℕ} (p : Fin (r + 1)) (x : Fin r ⊕ Unit) :
    insertFinInv p (insertFinTo p x) = x := by
  rcases x with k | ⟨⟩
  · simp only [insertFinTo, insertFinInv]
    by_cases h : k.val < p.val
    · simp [h]
    · have h1 : ¬ (k.val + 1 < p.val) := by omega
      have h2 : ¬ (k.val + 1 = p.val) := by omega
      simp [h, h1, h2]
  · simp [insertFinTo, insertFinInv]

private lemma insertFin_right_inv {r : ℕ} (p : Fin (r + 1)) (k : Fin (r + 1)) :
    insertFinTo p (insertFinInv p k) = k := by
  unfold insertFinInv
  split_ifs with h1 h2
  · simp [insertFinTo, h1]
  · exact Fin.ext h2.symm
  · have h3 : ¬ k.val - 1 < p.val := by omega
    simp only [insertFinTo, h3, ↓reduceIte]
    exact Fin.ext (by dsimp only; omega)

/-- Equivalence inserting a single index into `Fin r` at position `p : Fin (r + 1)`. -/
def insertFin {r : ℕ} (p : Fin (r + 1)) : Fin r ⊕ Unit ≃ Fin (r + 1) where
  toFun := insertFinTo p
  invFun := insertFinInv p
  left_inv := insertFin_left_inv p
  right_inv := insertFin_right_inv p

@[simp] lemma insertFin_inl_lt {r : ℕ} {p : Fin (r + 1)} {k : Fin r} (h : k.val < p.val) :
    (insertFin p (Sum.inl k)).val = k.val := by simp [insertFin, insertFinTo, h]

@[simp] lemma insertFin_inl_ge {r : ℕ} {p : Fin (r + 1)} {k : Fin r} (h : ¬ k.val < p.val) :
    (insertFin p (Sum.inl k)).val = k.val + 1 := by simp [insertFin, insertFinTo, h]

@[simp] lemma insertFin_inr {r : ℕ} (p : Fin (r + 1)) :
    insertFin p (Sum.inr ()) = p := by simp [insertFin, insertFinTo]

private def insertTwoFinTo {r : ℕ} (p : Fin (r + 1)) : Fin r ⊕ Bool → Fin (r + 2)
  | Sum.inl k => if k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 2, by omega⟩
  | Sum.inr false => ⟨p.val, by omega⟩
  | Sum.inr true => ⟨p.val + 1, by omega⟩

private def insertTwoFinInv {r : ℕ} (p : Fin (r + 1)) (k : Fin (r + 2)) : Fin r ⊕ Bool :=
  if h1 : k.val < p.val then Sum.inl ⟨k.val, by omega⟩
  else if h2 : k.val = p.val then Sum.inr false
  else if h3 : k.val = p.val + 1 then Sum.inr true
  else Sum.inl ⟨k.val - 2, by omega⟩

private lemma insertTwoFin_left_inv {r : ℕ} (p : Fin (r + 1)) (x : Fin r ⊕ Bool) :
    insertTwoFinInv p (insertTwoFinTo p x) = x := by
  rcases x with k | (_ | _)
  · by_cases hk : k.val < p.val
    · simp [insertTwoFinTo, insertTwoFinInv, hk]
    · simp only [insertTwoFinTo, hk, ↓reduceIte, insertTwoFinInv]
      split_ifs <;> first | omega | (simp only [Sum.inl.injEq, Fin.ext_iff]; omega)
  · simp [insertTwoFinTo, insertTwoFinInv]
  · simp [insertTwoFinTo, insertTwoFinInv]

private lemma insertTwoFin_right_inv {r : ℕ} (p : Fin (r + 1)) (k : Fin (r + 2)) :
    insertTwoFinTo p (insertTwoFinInv p k) = k := by
  unfold insertTwoFinInv
  split_ifs with h1 h2 h3
  · ext; simp [insertTwoFinTo, h1]
  · ext; simp [insertTwoFinTo, h2]
  · ext; simp [insertTwoFinTo, h3]
  · have h4 : ¬ k.val - 2 < p.val := by omega
    ext; simp [insertTwoFinTo, h4]; omega

/-- Equivalence inserting two adjacent indices into `Fin r` at `p` and `p + 1`. -/
def insertTwoFin {r : ℕ} (p : Fin (r + 1)) : Fin r ⊕ Bool ≃ Fin (r + 2) where
  toFun := insertTwoFinTo p
  invFun := insertTwoFinInv p
  left_inv := insertTwoFin_left_inv p
  right_inv := insertTwoFin_right_inv p

@[simp] lemma insertTwoFin_inl_lt {r : ℕ} {p : Fin (r + 1)} {k : Fin r} (h : k.val < p.val) :
    (insertTwoFin p (Sum.inl k)).val = k.val := by simp [insertTwoFin, insertTwoFinTo, h]

@[simp] lemma insertTwoFin_inl_ge {r : ℕ} {p : Fin (r + 1)} {k : Fin r} (h : ¬ k.val < p.val) :
    (insertTwoFin p (Sum.inl k)).val = k.val + 2 := by simp [insertTwoFin, insertTwoFinTo, h]

@[simp] lemma insertTwoFin_inr_false_val {r : ℕ} (p : Fin (r + 1)) :
    (insertTwoFin p (Sum.inr false)).val = p.val := by simp [insertTwoFin, insertTwoFinTo]

@[simp] lemma insertTwoFin_inr_true_val {r : ℕ} (p : Fin (r + 1)) :
    (insertTwoFin p (Sum.inr true)).val = p.val + 1 := by simp [insertTwoFin, insertTwoFinTo]

/-- The `false` (`0`) or `true` (`1`) auxiliary port half-edge on the last strand `Fin.last m`
of a `(m + 1)`-strand diagram `B` with `B.strandLegs (Fin.last m) = 2`. -/
def stuPort {m : ℕ} (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (b : Bool) : JacobiHalfEdge B :=
  Sum.inr ⟨Fin.last m, Fin.cast hB.symm (if b then 1 else 0)⟩

private def stuStrandTUTo {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 2 else B.strandLegs i.castSucc)) →
      (Σ i : Fin (m + 1), Fin (B.strandLegs i))
  | ⟨i, k⟩ =>
    if hi : i = s then
      match (insertTwoFin p).symm (Fin.cast (ite_eq_left hi) k) with
      | Sum.inl k' => ⟨s.castSucc, k'⟩
      | Sum.inr b => ⟨Fin.last m, Fin.cast hB.symm (if xor b flip then 1 else 0)⟩
    else
      ⟨i.castSucc, Fin.cast (ite_eq_right hi) k⟩

private def stuStrandTUInv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    (Σ i : Fin (m + 1), Fin (B.strandLegs i)) →
      (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 2 else B.strandLegs i.castSucc))
  | ⟨i, k⟩ =>
    Fin.lastCases
      (fun k =>
        let k₂ : Fin 2 := Fin.cast hB k
        let b : Bool := xor (k₂.val == 1) flip
        ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inr b))⟩)
      (fun i' k =>
        if hi : i' = s then
          ⟨s, Fin.cast (ite_eq_left rfl).symm
            (insertTwoFin p (Sum.inl (Fin.cast (by rw [hi]) k)))⟩
        else
          ⟨i', Fin.cast (ite_eq_right hi).symm k⟩)
      i k

private lemma stuStrandTU_left_inv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool)
    (x : Σ i : Fin m,
      Fin (if i = s then B.strandLegs s.castSucc + 2 else B.strandLegs i.castSucc)) :
    stuStrandTUInv B hB s p flip (stuStrandTUTo B hB s p flip x) = x := by
  rcases x with ⟨i, k⟩
  dsimp only [stuStrandTUTo]
  by_cases hi : i = s
  · subst hi
    simp only [↓reduceDIte]
    cases hres : (insertTwoFin p).symm (Fin.cast (ite_eq_left rfl) k) with
    | inl k' =>
      have hk' := congrArg (insertTwoFin p) hres
      simp only [Equiv.apply_symm_apply] at hk'
      dsimp only [stuStrandTUInv]
      rw [Fin.lastCases_castSucc]
      simp only [↓reduceDIte]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      have hval := congrArg Fin.val hk'
      simpa using hval.symm
    | inr b =>
      have hb := congrArg (insertTwoFin p) hres
      simp only [Equiv.apply_symm_apply] at hb
      dsimp only [stuStrandTUInv]
      rw [Fin.lastCases_last]
      have hbeq : (xor ((Fin.cast hB (Fin.cast hB.symm
          (if xor b flip then (1 : Fin 2) else 0))).val == 1) flip) = b := by
        cases b <;> cases flip <;> rfl
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only
      rw [hbeq]
      have hval := congrArg Fin.val hb
      simpa using hval.symm
  · simp only [hi, ↓reduceDIte]
    dsimp only [stuStrandTUInv]
    rw [Fin.lastCases_castSucc]
    simp only [hi, ↓reduceDIte]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

private lemma stuStrandTU_right_inv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool)
    (x : Σ i : Fin (m + 1), Fin (B.strandLegs i)) :
    stuStrandTUTo B hB s p flip (stuStrandTUInv B hB s p flip x) = x := by
  rcases x with ⟨i, k⟩
  induction i using Fin.lastCases with
  | last =>
    dsimp only [stuStrandTUInv]; rw [Fin.lastCases_last]; dsimp only [stuStrandTUTo]
    simp only [↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    have hxor : ∀ b : Bool, xor (xor b flip) flip = b := fun b => by cases b <;> cases flip <;> rfl
    have hk2 : ∀ u : Fin 2, (if (u.val == 1) then (1 : Fin 2) else 0) = u := fun u => by
      fin_cases u <;> rfl
    rw [hxor, hk2]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
  | cast j =>
    dsimp only [stuStrandTUInv]; rw [Fin.lastCases_castSucc]
    by_cases hj : j = s
    · subst hj
      simp only [↓reduceDIte]
      dsimp only [stuStrandTUTo]
      simp only [↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
    · simp only [hj, ↓reduceDIte]
      dsimp only [stuStrandTUTo]
      simp only [hj, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))

/-- Raw half-edge equivalence underlying `stuDiagramTU`. -/
def stuHalfEdgeEquivTURaw {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    ((Fin B.numInternal × Fin 3) ⊕
      (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 2 else B.strandLegs i.castSucc))) ≃
      JacobiHalfEdge B :=
  Equiv.sumCongr (Equiv.refl _)
    { toFun := stuStrandTUTo B hB s p flip
      invFun := stuStrandTUInv B hB s p flip
      left_inv := stuStrandTU_left_inv B hB s p flip
      right_inv := stuStrandTU_right_inv B hB s p flip }

/-- The $T$-diagram (`flip = false`) or $U$-diagram (`flip = true`) associated to an auxiliary
2-port diagram `B : JacobiDiagram (m + 1)` at position `p` on strand `s`: attaches the two ports
of `Fin.last m` directly to adjacent positions on `s`. -/
@[expose] def stuDiagramTU {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) : JacobiDiagram m where
  numInternal := B.numInternal
  strandLegs := fun i => if i = s then B.strandLegs s.castSucc + 2 else B.strandLegs i.castSucc
  numEdges := B.numEdges
  edgeEquiv := B.edgeEquiv.trans (stuHalfEdgeEquivTURaw B hB s p flip).symm

/-- The $T$-diagram of an STU triple associated to `B`, `s`, and `p`. -/
abbrev stuDiagramT {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) : JacobiDiagram m :=
  stuDiagramTU B hB s p false

/-- The $U$-diagram of an STU triple associated to `B`, `s`, and `p`. -/
abbrev stuDiagramU {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) : JacobiDiagram m :=
  stuDiagramTU B hB s p true

@[simp] lemma stuDiagramTU_numInternal {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    (B.stuDiagramTU hB s p flip).numInternal = B.numInternal := rfl

@[simp] lemma stuDiagramTU_numEdges {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    (B.stuDiagramTU hB s p flip).numEdges = B.numEdges := rfl

@[simp] lemma stuDiagramTU_strandLegs {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) (i : Fin m) :
    (B.stuDiagramTU hB s p flip).strandLegs i =
      if i = s then B.strandLegs s.castSucc + 2 else B.strandLegs i.castSucc := rfl

/-- Canonical half-edge equivalence between `B.stuDiagramTU hB s p flip` and `B`. -/
abbrev stuHalfEdgeEquivTU {m : ℕ} (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    JacobiHalfEdge (B.stuDiagramTU hB s p flip) ≃ JacobiHalfEdge B :=
  stuHalfEdgeEquivTURaw B hB s p flip

lemma stuHalfEdgeEquivTU_edgeEquiv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) (ed : Fin B.numEdges) (b : Bool) :
    stuHalfEdgeEquivTU B hB s p flip ((B.stuDiagramTU hB s p flip).edgeEquiv (ed, b)) =
      B.edgeEquiv (ed, b) := by
  change stuHalfEdgeEquivTURaw B hB s p flip
      ((stuHalfEdgeEquivTURaw B hB s p flip).symm (B.edgeEquiv (ed, b))) = B.edgeEquiv (ed, b)
  exact Equiv.apply_symm_apply _ _

@[simp] lemma stuHalfEdgeEquivTU_inl {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool)
    (v : Fin B.numInternal) (j : Fin 3) :
    stuHalfEdgeEquivTU B hB s p flip (Sum.inl (v, j)) = Sum.inl (v, j) := by
  change stuHalfEdgeEquivTURaw B hB s p flip (Sum.inl (v, j)) = _
  rfl

lemma stuHalfEdgeEquivTU_inr_ne {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool)
    {i : Fin m} (hi : i ≠ s) (k : Fin ((B.stuDiagramTU hB s p flip).strandLegs i)) :
    stuHalfEdgeEquivTU B hB s p flip (Sum.inr ⟨i, k⟩) =
      Sum.inr ⟨i.castSucc, Fin.cast (ite_eq_right hi) k⟩ := by
  change Sum.inr (stuStrandTUTo B hB s p flip ⟨i, k⟩) = _; simp [stuStrandTUTo, hi]

lemma stuHalfEdgeEquivTU_inr_inl {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) (k : Fin (B.strandLegs s.castSucc)) :
    stuHalfEdgeEquivTU B hB s p flip
        (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inl k))⟩) =
      Sum.inr ⟨s.castSucc, k⟩ := by
  change Sum.inr (stuStrandTUTo B hB s p flip
    ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inl k))⟩) = _
  simp [stuStrandTUTo]

lemma stuHalfEdgeEquivTU_inr_false {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    stuHalfEdgeEquivTU B hB s p flip
        (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inr false))⟩) =
      B.stuPort hB flip := by
  change Sum.inr (stuStrandTUTo B hB s p flip
    ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inr false))⟩) = _
  simp [stuStrandTUTo, stuPort]

lemma stuHalfEdgeEquivTU_inr_true {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (flip : Bool) :
    stuHalfEdgeEquivTU B hB s p flip
        (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inr true))⟩) =
      B.stuPort hB (!flip) := by
  change Sum.inr (stuStrandTUTo B hB s p flip
    ⟨s, Fin.cast (ite_eq_left rfl).symm (insertTwoFin p (Sum.inr true))⟩) = _
  simp [stuStrandTUTo, stuPort]

/-- Edge index equivalence underlying `stuDiagramS`. -/
def stuEdgeEquivS (n : ℕ) : (Fin (n + 1) × Bool) ≃ (Fin n × Bool) ⊕ Bool where
  toFun p := Fin.lastCases (Sum.inr p.2) (fun e' => Sum.inl (e', p.2)) p.1
  invFun
    | Sum.inl (e', b) => (e'.castSucc, b)
    | Sum.inr b => (Fin.last n, b)
  left_inv p := by rcases p with ⟨e, b⟩; induction e using Fin.lastCases <;> simp
  right_inv x := by rcases x with ⟨e', b⟩ | b <;> simp

private def stuHalfEdgeSTo {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    ((Fin (B.numInternal + 1) × Fin 3) ⊕
      (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 1 else B.strandLegs i.castSucc))) →
      JacobiHalfEdge B ⊕ Bool
  | Sum.inl (v, j) =>
    Fin.lastCases
      (match j with
       | ⟨0, _⟩ => Sum.inl (B.stuPort hB false)
       | ⟨1, _⟩ => Sum.inl (B.stuPort hB true)
       | ⟨2, _⟩ => Sum.inr false)
      (fun v' => Sum.inl (Sum.inl (v', j))) v
  | Sum.inr ⟨i, k⟩ =>
    if hi : i = s then
      match (insertFin p).symm (Fin.cast (ite_eq_left hi) k) with
      | Sum.inl k' => Sum.inl (Sum.inr ⟨s.castSucc, k'⟩)
      | Sum.inr () => Sum.inr true
    else Sum.inl (Sum.inr ⟨i.castSucc, Fin.cast (ite_eq_right hi) k⟩)

private def stuHalfEdgeSInv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    JacobiHalfEdge B ⊕ Bool →
      ((Fin (B.numInternal + 1) × Fin 3) ⊕
        (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 1 else B.strandLegs i.castSucc)))
  | Sum.inl (Sum.inl (v', j)) => Sum.inl (v'.castSucc, j)
  | Sum.inl (Sum.inr ⟨i, k⟩) =>
    Fin.lastCases
      (fun k =>
        let k₂ : Fin 2 := Fin.cast hB k
        if k₂.val = 0 then Sum.inl (Fin.last B.numInternal, 0)
        else Sum.inl (Fin.last B.numInternal, 1))
      (fun i' k =>
        if hi : i' = s then
          Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm
            (insertFin p (Sum.inl (Fin.cast (by rw [hi]) k)))⟩
        else Sum.inr ⟨i', Fin.cast (ite_eq_right hi).symm k⟩) i k
  | Sum.inr false => Sum.inl (Fin.last B.numInternal, 2)
  | Sum.inr true => Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertFin p (Sum.inr ()))⟩

private lemma stuHalfEdgeS_left_inv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1))
    (x : (Fin (B.numInternal + 1) × Fin 3) ⊕
      (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 1 else B.strandLegs i.castSucc))) :
    stuHalfEdgeSInv B hB s p (stuHalfEdgeSTo B hB s p x) = x := by
  rcases x with ⟨v, j⟩ | ⟨i, k⟩
  · induction v using Fin.lastCases with
    | last => fin_cases j <;> simp [stuHalfEdgeSTo, stuHalfEdgeSInv, stuPort]
    | cast v' => simp [stuHalfEdgeSTo, stuHalfEdgeSInv]
  · dsimp only [stuHalfEdgeSTo]
    by_cases hi : i = s
    · subst hi; simp only [↓reduceDIte]
      cases hres : (insertFin p).symm (Fin.cast (ite_eq_left rfl) k) with
      | inl k' =>
        have hk' := congrArg (insertFin p) hres
        simp only [Equiv.apply_symm_apply] at hk'
        dsimp only [stuHalfEdgeSInv]; rw [Fin.lastCases_castSucc]; simp only [↓reduceDIte]
        congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        simpa using (congrArg Fin.val hk').symm
      | inr u =>
        cases u; have hk' := congrArg (insertFin p) hres
        simp only [Equiv.apply_symm_apply] at hk'
        dsimp only [stuHalfEdgeSInv]
        congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        simpa using (congrArg Fin.val hk').symm
    · simp only [hi, ↓reduceDIte]
      dsimp only [stuHalfEdgeSInv]; rw [Fin.lastCases_castSucc]; simp only [hi, ↓reduceDIte]
      congr 1

private lemma stuHalfEdgeS_right_inv {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1))
    (y : JacobiHalfEdge B ⊕ Bool) :
    stuHalfEdgeSTo B hB s p (stuHalfEdgeSInv B hB s p y) = y := by
  rcases y with (⟨v', j⟩ | ⟨i, k⟩) | (_ | _)
  · simp [stuHalfEdgeSInv, stuHalfEdgeSTo]
  · induction i using Fin.lastCases with
    | last =>
      dsimp only [stuHalfEdgeSInv]; rw [Fin.lastCases_last]
      rcases (by omega : (Fin.cast hB k : Fin 2).val = 0 ∨ (Fin.cast hB k : Fin 2).val = 1)
        with hval | hval
      · simp only [hval, ↓reduceIte, stuHalfEdgeSTo, Fin.lastCases_last, stuPort]
        congr 2; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_)); simpa using hval.symm
      · have hne : (Fin.cast hB k : Fin 2).val ≠ 0 := by omega
        simp only [hne, ↓reduceIte, stuHalfEdgeSTo, Fin.lastCases_last, stuPort]
        congr 2; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_)); simpa using hval.symm
    | cast j =>
      dsimp only [stuHalfEdgeSInv]; rw [Fin.lastCases_castSucc]
      by_cases hj : j = s
      · subst hj
        simp only [↓reduceDIte]
        dsimp only [stuHalfEdgeSTo]
        simp only [↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
      · simp only [hj, ↓reduceDIte]
        dsimp only [stuHalfEdgeSTo]
        simp only [hj, ↓reduceDIte]
        congr 2
  · simp [stuHalfEdgeSInv, stuHalfEdgeSTo]
  · simp only [stuHalfEdgeSInv, stuHalfEdgeSTo, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.symm_apply_apply]

/-- Raw half-edge equivalence underlying `stuDiagramS`. -/
def stuHalfEdgeEquivSRaw {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    ((Fin (B.numInternal + 1) × Fin 3) ⊕
      (Σ i : Fin m, Fin (if i = s then B.strandLegs s.castSucc + 1 else B.strandLegs i.castSucc))) ≃
      JacobiHalfEdge B ⊕ Bool where
  toFun := stuHalfEdgeSTo B hB s p
  invFun := stuHalfEdgeSInv B hB s p
  left_inv := stuHalfEdgeS_left_inv B hB s p
  right_inv := stuHalfEdgeS_right_inv B hB s p

/-- The $S$-diagram associated to an auxiliary 2-port diagram `B : JacobiDiagram (m + 1)` at
position `p` on strand `s`: attaches the two ports of `Fin.last m` to a new internal trivalent
vertex connected by a new edge to `s` at `p`. -/
@[expose] def stuDiagramS {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) : JacobiDiagram m where
  numInternal := B.numInternal + 1
  strandLegs := fun i => if i = s then B.strandLegs s.castSucc + 1 else B.strandLegs i.castSucc
  numEdges := B.numEdges + 1
  edgeEquiv := (stuEdgeEquivS B.numEdges).trans
    ((B.edgeEquiv.sumCongr (Equiv.refl Bool)).trans (stuHalfEdgeEquivSRaw B hB s p).symm)

@[simp] lemma stuDiagramS_numInternal {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    (B.stuDiagramS hB s p).numInternal = B.numInternal + 1 := rfl

@[simp] lemma stuDiagramS_numEdges {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    (B.stuDiagramS hB s p).numEdges = B.numEdges + 1 := rfl

@[simp] lemma stuDiagramS_strandLegs {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (i : Fin m) :
    (B.stuDiagramS hB s p).strandLegs i =
      if i = s then B.strandLegs s.castSucc + 1 else B.strandLegs i.castSucc := rfl

/-- Canonical equivalence splitting the half-edges of `B.stuDiagramS hB s p` into the
background half-edges `JacobiHalfEdge B` and the two endpoints `Bool` of the new STU edge. -/
abbrev stuHalfEdgeEquivS {m : ℕ} (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1)) :
    JacobiHalfEdge (B.stuDiagramS hB s p) ≃ JacobiHalfEdge B ⊕ Bool :=
  stuHalfEdgeEquivSRaw B hB s p

lemma stuHalfEdgeEquivS_edgeEquiv_castSucc {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (e : Fin B.numEdges) (b : Bool) :
    stuHalfEdgeEquivS B hB s p ((B.stuDiagramS hB s p).edgeEquiv (e.castSucc, b)) =
      Sum.inl (B.edgeEquiv (e, b)) := by
  change stuHalfEdgeEquivSRaw B hB s p
    ((stuHalfEdgeEquivSRaw B hB s p).symm
      ((B.edgeEquiv.sumCongr (Equiv.refl Bool))
        (stuEdgeEquivS B.numEdges (e.castSucc, b)))) = _
  rw [Equiv.apply_symm_apply]
  simp [stuEdgeEquivS]

lemma stuHalfEdgeEquivS_edgeEquiv_last {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (b : Bool) :
    stuHalfEdgeEquivS B hB s p ((B.stuDiagramS hB s p).edgeEquiv (Fin.last B.numEdges, b)) =
      Sum.inr b := by
  change stuHalfEdgeEquivSRaw B hB s p
    ((stuHalfEdgeEquivSRaw B hB s p).symm
      ((B.edgeEquiv.sumCongr (Equiv.refl Bool))
        (stuEdgeEquivS B.numEdges (Fin.last B.numEdges, b)))) = _
  rw [Equiv.apply_symm_apply]
  simp [stuEdgeEquivS]

@[simp] lemma stuHalfEdgeEquivS_inl_castSucc {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (v : Fin B.numInternal) (j : Fin 3) :
    stuHalfEdgeEquivS B hB s p (Sum.inl (v.castSucc, j)) = Sum.inl (Sum.inl (v, j)) := by
  change stuHalfEdgeSTo B hB s p (Sum.inl (v.castSucc, j)) = _
  simp [stuHalfEdgeSTo]

@[simp] lemma stuHalfEdgeEquivS_inl_last_zero {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    stuHalfEdgeEquivS B hB s p (Sum.inl (Fin.last B.numInternal, 0)) =
      Sum.inl (B.stuPort hB false) := by
  change stuHalfEdgeSTo B hB s p (Sum.inl (Fin.last B.numInternal, 0)) = _
  simp [stuHalfEdgeSTo]

@[simp] lemma stuHalfEdgeEquivS_inl_last_one {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    stuHalfEdgeEquivS B hB s p (Sum.inl (Fin.last B.numInternal, 1)) =
      Sum.inl (B.stuPort hB true) := by
  change stuHalfEdgeSTo B hB s p (Sum.inl (Fin.last B.numInternal, 1)) = _
  simp [stuHalfEdgeSTo]

@[simp] lemma stuHalfEdgeEquivS_inl_last_two {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    stuHalfEdgeEquivS B hB s p (Sum.inl (Fin.last B.numInternal, 2)) = Sum.inr false := by
  change stuHalfEdgeSTo B hB s p (Sum.inl (Fin.last B.numInternal, 2)) = _
  simp [stuHalfEdgeSTo]

lemma stuHalfEdgeEquivS_inr_ne {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) {i : Fin m} (hi : i ≠ s)
    (k : Fin ((B.stuDiagramS hB s p).strandLegs i)) :
    stuHalfEdgeEquivS B hB s p (Sum.inr ⟨i, k⟩) =
      Sum.inl (Sum.inr ⟨i.castSucc, Fin.cast (ite_eq_right hi) k⟩) := by
  change stuHalfEdgeSTo B hB s p (Sum.inr ⟨i, k⟩) = _
  simp [stuHalfEdgeSTo, hi]

lemma stuHalfEdgeEquivS_inr_inl {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) (k : Fin (B.strandLegs s.castSucc)) :
    stuHalfEdgeEquivS B hB s p
        (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertFin p (Sum.inl k))⟩) =
      Sum.inl (Sum.inr ⟨s.castSucc, k⟩) := by
  change stuHalfEdgeSTo B hB s p
    (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertFin p (Sum.inl k))⟩) = _
  simp only [stuHalfEdgeSTo, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.symm_apply_apply]

lemma stuHalfEdgeEquivS_inr_inr {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    stuHalfEdgeEquivS B hB s p
        (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertFin p (Sum.inr ()))⟩) =
      Sum.inr true := by
  change stuHalfEdgeSTo B hB s p
    (Sum.inr ⟨s, Fin.cast (ite_eq_left rfl).symm (insertFin p (Sum.inr ()))⟩) = _
  simp only [stuHalfEdgeSTo, ↓reduceDIte, Fin.cast_cast, Fin.cast_eq_self,
    Equiv.symm_apply_apply]

lemma stuDiagramS_degree_eq_T {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    (B.stuDiagramS hB s p).degree = (B.stuDiagramT hB s p).degree := by
  simp [degree, stuDiagramS, stuDiagramTU]

lemma stuDiagramT_degree_eq_U {m : ℕ} (B : JacobiDiagram (m + 1))
    (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
    (p : Fin (B.strandLegs s.castSucc + 1)) :
    (B.stuDiagramT hB s p).degree = (B.stuDiagramU hB s p).degree := by
  simp [degree, stuDiagramTU]

end JacobiDiagram

/-! ### The Jacobi Diagram Quotient Space $\mathcal{A}(k, m)$ -/

/-- The free $k$-module spanned by uni-trivalent Jacobi diagrams on $m$ strands. -/
abbrev FreeJacobi (k : Type*) [CommRing k] (m : ℕ) : Type _ :=
  JacobiDiagram m →₀ k

/-- Generator set for the AS, IHX, and STU relations in `FreeJacobi k m`. -/
inductive JacobiRelGen (k : Type*) [CommRing k] (m : ℕ) : FreeJacobi k m → Prop
  | as (D : JacobiDiagram m) (v : Fin D.numInternal) :
      JacobiRelGen k m (Finsupp.single D 1 + Finsupp.single (D.swapInternal v) 1)
  | ihx (D : JacobiDiagram m) (u v : Fin D.numInternal) (e : Fin D.numEdges)
      (h : D.HasInternalEdge u v e) :
      JacobiRelGen k m
        (Finsupp.single D 1 + Finsupp.single (D.cycleIHX u v) 1 +
          Finsupp.single ((D.cycleIHX u v).cycleIHX u v) 1)
  | stu (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
      (p : Fin (B.strandLegs s.castSucc + 1)) :
      JacobiRelGen k m
        (Finsupp.single (B.stuDiagramS hB s p) 1 - Finsupp.single (B.stuDiagramT hB s p) 1 +
          Finsupp.single (B.stuDiagramU hB s p) 1)

/-- The submodule of `FreeJacobi k m` generated by the AS, IHX, and STU relations. -/
noncomputable def jacobiRelSubmodule (k : Type*) [CommRing k] (m : ℕ) :
    Submodule k (FreeJacobi k m) :=
  Submodule.span k { x | JacobiRelGen k m x }

/-- Criterion for `jacobiRelSubmodule k m` to be contained in a submodule `S`. -/
lemma jacobiRelSubmodule_le {k : Type*} [CommRing k] {m : ℕ}
    {S : Submodule k (FreeJacobi k m)}
    (has : ∀ (D : JacobiDiagram m) (v : Fin D.numInternal),
      Finsupp.single D 1 + Finsupp.single (D.swapInternal v) 1 ∈ S)
    (hihx : ∀ (D : JacobiDiagram m) (u v : Fin D.numInternal) (e : Fin D.numEdges),
      D.HasInternalEdge u v e →
      Finsupp.single D 1 + Finsupp.single (D.cycleIHX u v) 1 +
        Finsupp.single ((D.cycleIHX u v).cycleIHX u v) 1 ∈ S)
    (hstu : ∀ (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2) (s : Fin m)
      (p : Fin (B.strandLegs s.castSucc + 1)),
      Finsupp.single (B.stuDiagramS hB s p) 1 - Finsupp.single (B.stuDiagramT hB s p) 1 +
        Finsupp.single (B.stuDiagramU hB s p) 1 ∈ S) :
    jacobiRelSubmodule k m ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro x (⟨D, v⟩ | ⟨D, u, v, e, h⟩ | ⟨B, hB, s, p⟩)
  · exact has D v
  · exact hihx D u v e h
  · exact hstu B hB s p

/-- The space $\mathcal{A}(k, m)$ of uni-trivalent Jacobi diagrams on $m$ strands modulo
AS, IHX, and STU. -/
abbrev JacobiSpace (k : Type*) [CommRing k] (m : ℕ) : Type _ :=
  FreeJacobi k m ⧸ jacobiRelSubmodule k m

/-- Canonical class of a Jacobi diagram in $\mathcal{A}(k, m)$. -/
noncomputable def JacobiSpace.ofDiagram {k : Type*} [CommRing k] {m : ℕ} (D : JacobiDiagram m) :
    JacobiSpace k m :=
  Submodule.Quotient.mk (Finsupp.single D 1)

@[simp] lemma JacobiSpace.liftQ_ofDiagram {k A : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] {m : ℕ} (f : FreeJacobi k m →ₗ[k] A)
    (hf : jacobiRelSubmodule k m ≤ LinearMap.ker f) (D : JacobiDiagram m) :
    Submodule.liftQ (jacobiRelSubmodule k m) f hf (JacobiSpace.ofDiagram D) =
      f (Finsupp.single D 1) := by
  simp [JacobiSpace.ofDiagram]

lemma JacobiSpace.as_rel {k : Type*} [CommRing k] {m : ℕ}
    (D : JacobiDiagram m) (v : Fin D.numInternal) :
    JacobiSpace.ofDiagram (k := k) D + JacobiSpace.ofDiagram (k := k) (D.swapInternal v) = 0 := by
  rw [JacobiSpace.ofDiagram, JacobiSpace.ofDiagram, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (JacobiRelGen.as D v)

lemma JacobiSpace.ihx_rel {k : Type*} [CommRing k] {m : ℕ}
    (D : JacobiDiagram m) (u v : Fin D.numInternal) (e : Fin D.numEdges)
    (h : D.HasInternalEdge u v e) :
    JacobiSpace.ofDiagram (k := k) D + JacobiSpace.ofDiagram (k := k) (D.cycleIHX u v) +
      JacobiSpace.ofDiagram (k := k) ((D.cycleIHX u v).cycleIHX u v) = 0 := by
  rw [JacobiSpace.ofDiagram, JacobiSpace.ofDiagram, JacobiSpace.ofDiagram,
    ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (JacobiRelGen.ihx D u v e h)

lemma JacobiSpace.stu_rel {k : Type*} [CommRing k] {m : ℕ}
    (B : JacobiDiagram (m + 1)) (hB : B.strandLegs (Fin.last m) = 2)
    (s : Fin m) (p : Fin (B.strandLegs s.castSucc + 1)) :
    JacobiSpace.ofDiagram (k := k) (B.stuDiagramS hB s p) =
      JacobiSpace.ofDiagram (k := k) (B.stuDiagramT hB s p) -
        JacobiSpace.ofDiagram (k := k) (B.stuDiagramU hB s p) := by
  have h0 : JacobiSpace.ofDiagram (k := k) (B.stuDiagramS hB s p) -
      JacobiSpace.ofDiagram (k := k) (B.stuDiagramT hB s p) +
      JacobiSpace.ofDiagram (k := k) (B.stuDiagramU hB s p) = 0 := by
    rw [JacobiSpace.ofDiagram, JacobiSpace.ofDiagram, JacobiSpace.ofDiagram,
      ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (JacobiRelGen.stu B hB s p)
  rw [sub_add_eq_add_sub, sub_eq_zero] at h0
  exact eq_sub_of_add_eq h0

/-! ## Section 3: Metric Lie Algebras and Lie Weight Systems -/

/-- A metric Lie algebra $(\mathfrak{g}, \langle \cdot, \cdot \rangle)$ over a commutative ring
$k$, equipped with an ad-invariant symmetric nondegenerate bilinear form and a finite basis
with inverse metric tensor `invMetric` satisfying completeness. -/
structure MetricLieAlgebra (k : Type*) [CommRing k] (L : Type*) [LieRing L] [LieAlgebra k L]
    (I : Type*) [Fintype I] [DecidableEq I] where
  /-- Symmetric ad-invariant bilinear form $\langle \cdot, \cdot \rangle$. -/
  inner : L →ₗ[k] L →ₗ[k] k
  /-- Symmetry of the bilinear form. -/
  inner_symm : ∀ x y : L, inner x y = inner y x
  /-- Ad-invariance: $\langle [x, y], z \rangle = \langle x, [y, z] \rangle$. -/
  inner_ad_inv : ∀ x y z : L, inner ⁅x, y⁆ z = inner x ⁅y, z⁆
  /-- Finite basis $\{e_a\}_{a \in I}$ of $L$. -/
  basis : I → L
  /-- Inverse metric tensor $g^{ab}$. -/
  invMetric : I → I → k
  /-- Symmetry of the inverse metric tensor. -/
  invMetric_symm : ∀ a b : I, invMetric a b = invMetric b a
  /-- Completeness (resolution of the identity):
  $\sum_{a, b} \langle x, e_a \rangle g^{ab} e_b = x$. -/
  completeness : ∀ x : L, ∑ a : I, ∑ b : I, (inner x (basis a) * invMetric a b) • basis b = x

/-- A multi-strand representation of a Lie algebra $L$ into an associative $k$-algebra $A$
(e.g., $\mathrm{End}_k(V^{\otimes m})$ or $U(\mathfrak{g})^{\otimes m}$), where distinct
strands act via commuting Lie algebra representations into $A$. -/
structure MultiStrandRep (k L A : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
    [Ring A] [Algebra k A] (m : ℕ) where
  /-- Action of $L$ on strand $i \in \mathrm{Fin}\ m$. -/
  act : Fin m → L →ₗ[k] A
  /-- Each strand action preserves the Lie bracket as the associative commutator. -/
  map_lie : ∀ (i : Fin m) (x y : L), act i ⁅x, y⁆ = act i x * act i y - act i y * act i x
  /-- Actions on distinct strands commute in $A$. -/
  commute : ∀ i j : Fin m, i ≠ j → ∀ x y : L, act i x * act j y = act j y * act i x

end PaperLib.LowDimTopology.QuantumInvariant.KnottedTrivalentKontsevich
