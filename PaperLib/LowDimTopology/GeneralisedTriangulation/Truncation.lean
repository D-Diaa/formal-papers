/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.GeneralisedTriangulation.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Vertex Truncation and Real-Boundary Cone-Off

This module formalizes three canonical combinatorial operations on generalised triangulations:

1. **First barycentric subdivision (`barycentricSubdivision`)**: subdivides every $d$-simplex of a
   generalised triangulation $T$ on $n$ simplices into $(d + 1)!$ barycentric $d$-simplices indexed
   by $(s, \sigma) \in \mathrm{Fin}\,n \times \mathfrak{S}_{d + 1}$, with identity gluing
   permutations across all internal and external facets. Every gluing preserves vertex rank
   strictly, making `T.barycentricSubdivision` unconditionally face-injective even when `T` fails
   face injectivity, and preserving orientability.
2. **Symmetric vertex truncation (`vertexTruncation`)**: for $T$ of dimension $d + 1$ and a vertex
   $v \in \mathcal{F}_0(T)$, keeps each non-$v$-incident barycentric simplex as $1$ simplex and
   replaces each $v$-incident barycentric simplex by $d + 1$ staircase $(d + 1)$-simplices
   triangulating the truncated prism $\Delta^d \times [0, 1]$ along the canonical rank order.
   `T.vertexTruncation v` is unconditionally face-injective, preserves orientability, has at most
   $(d + 1) \cdot (d + 2)! \cdot n$ simplices ($72 n$ in dimension $3$), and partitions its real
   boundary into the disjoint union `redBoundary T v ∪ greenBoundary T v`.
3. **Real-boundary cone-off (`boundaryConeOff`)**: adjoins $|\partial_{\mathrm{real}} U|$ cone
   $(d + 1)$-simplices to any generalised triangulation $U$ of dimension $d + 1$, gluing base
   facets to $\partial_{\mathrm{real}} U$ and lateral facets across ridge-adjacent boundary
   facets so that `U.boundaryConeOff` is facet-closed (`IsFacetClosed`).

## Main declarations

* `LowDimTopology.GeneralisedTriangulation.sdEquiv`,
  `LowDimTopology.GeneralisedTriangulation.barycentricSubdivision`,
  `LowDimTopology.GeneralisedTriangulation.isFaceInjective_of_perm_eq_one`,
  `LowDimTopology.GeneralisedTriangulation.isFaceInjective_barycentricSubdivision`,
  `LowDimTopology.GeneralisedTriangulation.isOrientable_barycentricSubdivision`: first barycentric
  subdivision, unconditional face injectivity, and orientability preservation.
* `LowDimTopology.GeneralisedTriangulation.isVertexIncident`,
  `LowDimTopology.GeneralisedTriangulation.vertexTruncationCount`,
  `LowDimTopology.GeneralisedTriangulation.TruncPiece`,
  `LowDimTopology.GeneralisedTriangulation.truncEquiv`,
  `LowDimTopology.GeneralisedTriangulation.vertexTruncation`,
  `LowDimTopology.GeneralisedTriangulation.isFaceInjective_vertexTruncation`,
  `LowDimTopology.GeneralisedTriangulation.isOrientable_vertexTruncation`,
  `LowDimTopology.GeneralisedTriangulation.redBoundary`,
  `LowDimTopology.GeneralisedTriangulation.greenBoundary`,
  `LowDimTopology.GeneralisedTriangulation.redBoundary_union_greenBoundary`,
  `LowDimTopology.GeneralisedTriangulation.disjoint_redBoundary_greenBoundary`,
  `LowDimTopology.GeneralisedTriangulation.simplices_vertexTruncation_le`: canonical symmetric
  vertex truncation, face injectivity, orientability, red/green boundary partition, and linear
  simplex bound.
* `LowDimTopology.GeneralisedTriangulation.ConePiece`,
  `LowDimTopology.GeneralisedTriangulation.coneEquiv`,
  `LowDimTopology.GeneralisedTriangulation.boundaryConeOff`,
  `LowDimTopology.GeneralisedTriangulation.isFacetClosed_boundaryConeOff`: real-boundary cone-off
  and facet-closedness.
-/

@[expose] public section

open Set Finset

namespace LowDimTopology

namespace GeneralisedTriangulation

private theorem castSucc_ne_succ {d : ℕ} (k : Fin d) : k.castSucc ≠ k.succ := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-! ### 1. First Barycentric Subdivision -/

section BarycentricSubdivision

/-- Canonical equivalence indexing the `n * (d + 1)!` simplices of the first barycentric
subdivision by pairs `(s, σ) : Fin n × Equiv.Perm (Fin (d + 1))`. -/
noncomputable def sdEquiv (n d : ℕ) :
    (Fin n × Equiv.Perm (Fin (d + 1))) ≃ Fin (n * Nat.factorial (d + 1)) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_perm])

/-- Raw facet-gluing table of the first barycentric subdivision on `(s, σ)` and facet `f`. -/
noncomputable def sdGluingRaw {n d : ℕ} (T : GeneralisedTriangulation n d)
    (p : Fin n × Equiv.Perm (Fin (d + 1))) (f : Fin (d + 1)) :
    Option (FacetGluing (n * Nat.factorial (d + 1)) d) :=
  Fin.lastCases
    (match T.gluing p.1 (p.2 (Fin.last d)) with
    | none => none
    | some g => some ⟨sdEquiv n d (g.simplex, p.2.trans g.perm), 1⟩)
    (fun k ↦ some ⟨sdEquiv n d (p.1, p.2 * Equiv.swap k.castSucc k.succ), 1⟩)
    f

private theorem sdGluingRaw_symm {n d : ℕ} (T : GeneralisedTriangulation n d)
    (p : Fin n × Equiv.Perm (Fin (d + 1))) (f₁ : Fin (d + 1))
    (g : FacetGluing (n * Nat.factorial (d + 1)) d) (hg : sdGluingRaw T p f₁ = some g) :
    sdGluingRaw T ((sdEquiv n d).symm g.simplex) (g.perm f₁) =
      some ⟨sdEquiv n d p, g.perm.symm⟩ := by
  have hone : (1 : Equiv.Perm (Fin (d + 1))).symm = 1 := rfl
  induction f₁ using Fin.lastCases with
  | last =>
    simp only [sdGluingRaw, Fin.lastCases_last] at hg
    cases hT : T.gluing p.1 (p.2 (Fin.last d)) with
    | none => simp [hT] at hg
    | some g₀ =>
      simp only [hT, Option.some.injEq] at hg; subst hg
      have htrans : (p.2.trans g₀.perm).trans g₀.perm.symm = p.2 := by ext x; simp
      simp [sdGluingRaw, Fin.lastCases_last, T.symm' p.1 (p.2 (Fin.last d)) g₀ hT, htrans, hone]
  | cast k =>
    simp only [sdGluingRaw, Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
    have hmul : (p.2 * Equiv.swap k.castSucc k.succ) * Equiv.swap k.castSucc k.succ = p.2 := by
      ext x; simp
    simp [sdGluingRaw, Fin.lastCases_castSucc, hmul, hone]

private theorem sdGluingRaw_ne_self {n d : ℕ} (T : GeneralisedTriangulation n d)
    (p : Fin n × Equiv.Perm (Fin (d + 1))) (f₁ : Fin (d + 1))
    (g : FacetGluing (n * Nat.factorial (d + 1)) d) (hg : sdGluingRaw T p f₁ = some g) :
    (g.simplex, g.perm f₁) ≠ (sdEquiv n d p, f₁) := by
  induction f₁ using Fin.lastCases with
  | last =>
    simp only [sdGluingRaw, Fin.lastCases_last] at hg
    cases hT : T.gluing p.1 (p.2 (Fin.last d)) with
    | none => simp [hT] at hg
    | some g₀ =>
      simp only [hT, Option.some.injEq] at hg; subst hg; intro heq
      have hpair := (sdEquiv n d).injective (Prod.mk.inj heq).1
      exact T.ne_self' p.1 (p.2 (Fin.last d)) g₀ hT
        (Prod.ext (Prod.mk.inj hpair).1 (congrArg (fun σ ↦ σ (Fin.last d)) (Prod.mk.inj hpair).2))
  | cast k =>
    simp only [sdGluingRaw, Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg; intro heq
    have hperm := congrArg (fun σ ↦ σ k.castSucc)
      (Prod.mk.inj ((sdEquiv n d).injective (Prod.mk.inj heq).1)).2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hperm
    exact castSucc_ne_succ k (p.2.injective hperm).symm

/-- First barycentric subdivision `sd(T)` of a generalised `d`-dimensional triangulation `T` on
`n` simplices, producing `n * (d + 1)!` simplices with identity gluing permutations. -/
noncomputable def barycentricSubdivision {n d : ℕ} (T : GeneralisedTriangulation n d) :
    GeneralisedTriangulation (n * Nat.factorial (d + 1)) d where
  gluing idx f := sdGluingRaw T ((sdEquiv n d).symm idx) f
  symm' s₁ f₁ g hg := by simpa using sdGluingRaw_symm T ((sdEquiv n d).symm s₁) f₁ g hg
  ne_self' s₁ f₁ g hg := by simpa using sdGluingRaw_ne_self T ((sdEquiv n d).symm s₁) f₁ g hg

/-- Any generalised triangulation whose gluing permutations are all the identity `1` is
unconditionally face-injective. -/
theorem isFaceInjective_of_perm_eq_one {m d : ℕ} (U : GeneralisedTriangulation m d)
    (hperm : ∀ (s₁ : Fin m) (f₁ : Fin (d + 1)) (g : FacetGluing m d),
      U.gluing s₁ f₁ = some g → g.perm = 1) :
    U.IsFaceInjective := by
  refine ⟨fun k hk s ι₁ ι₂ hrange hrel ↦ ?_⟩
  let φ : Subsimplex m d k → Fin (d + 1) → Fin (k + 1) := fun a v ↦
    if hv : v ∈ a.vertices then (a.vertices.orderIsoOfFin a.card_eq).symm ⟨v, hv⟩
    else ⟨0, Nat.zero_lt_succ k⟩
  refine U.no_self_symmetry_of_localFrameCertificate (fun a ↦ a.vertices) φ ?_ ?_ ?_ hrange hrel
  · intro a v₁ hv₁ v₂ hv₂ heq
    dsimp only [φ] at heq
    split_ifs at heq with h1 h2
    · exact Subtype.ext_iff.mp ((a.vertices.orderIsoOfFin a.card_eq).symm.injective heq)
    · exact absurd (Finset.mem_coe.mp hv₂) h2
    · exact absurd (Finset.mem_coe.mp hv₁) h1
    · exact absurd (Finset.mem_coe.mp hv₁) h1
  · rintro a b ⟨f₁, g, hg, _, rfl⟩
    simp only [hperm a.simplex f₁ g hg]; ext x
    have h1 : ∀ y : Fin (d + 1), (1 : Equiv.Perm (Fin (d + 1))).symm y = y := fun _ ↦ rfl
    simp [h1]
  · intro a f₁ g hg _ v hv
    have h1 : ∀ y : Fin (d + 1), (1 : Equiv.Perm (Fin (d + 1))).symm y = y := fun _ ↦ rfl
    have hmap : a.vertices.map (1 : Equiv.Perm (Fin (d + 1))).toEmbedding = a.vertices := by
      ext x; simp [h1]
    simp only [hperm a.simplex f₁ g hg, hmap]; rfl

/-- The first barycentric subdivision `T.barycentricSubdivision` is unconditionally face-injective,
even if `T` itself fails face injectivity. -/
theorem isFaceInjective_barycentricSubdivision {n d : ℕ} (T : GeneralisedTriangulation n d) :
    T.barycentricSubdivision.IsFaceInjective := by
  refine isFaceInjective_of_perm_eq_one T.barycentricSubdivision fun s₁ f₁ g hg ↦ ?_
  dsimp [barycentricSubdivision, sdGluingRaw] at hg
  induction f₁ using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last] at hg
    cases hT : T.gluing ((sdEquiv n d).symm s₁).1 (((sdEquiv n d).symm s₁).2 (Fin.last d)) with
    | none => simp [hT] at hg
    | some g₀ => simp only [hT, Option.some.injEq] at hg; exact hg ▸ rfl
  | cast k => simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; exact hg ▸ rfl

/-- The first barycentric subdivision preserves orientability. -/
theorem isOrientable_barycentricSubdivision {n d : ℕ} (T : GeneralisedTriangulation n d)
    (hor : T.IsOrientable) :
    T.barycentricSubdivision.IsOrientable := by
  obtain ⟨ε, hε⟩ := hor
  refine ⟨⟨fun idx ↦ ε ((sdEquiv n d).symm idx).1 * Equiv.Perm.sign ((sdEquiv n d).symm idx).2,
    fun s₁ f₁ g hg ↦ ?_⟩⟩
  dsimp [barycentricSubdivision, sdGluingRaw] at hg
  induction f₁ using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last] at hg
    cases hT : T.gluing ((sdEquiv n d).symm s₁).1 (((sdEquiv n d).symm s₁).2 (Fin.last d)) with
    | none => simp [hT] at hg
    | some g₀ =>
      simp only [hT, Option.some.injEq] at hg; subst hg
      simp only [Equiv.symm_apply_apply, Equiv.Perm.sign_one, neg_mul, one_mul]
      set p := (sdEquiv n d).symm s₁
      have htrans : p.2.trans g₀.perm = g₀.perm * p.2 := rfl
      rw [htrans, map_mul, hε p.1 (p.2 (Fin.last d)) g₀ hT]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g₀.perm) with hs | hs <;> simp [hs, mul_comm]
  | cast k =>
    simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
    simp only [Equiv.symm_apply_apply, Equiv.Perm.sign_one, neg_mul, one_mul, map_mul,
      Equiv.Perm.sign_swap (castSucc_ne_succ k), mul_neg, mul_one]

end BarycentricSubdivision

/-! ### 2. Symmetric Vertex Truncation -/

section VertexTruncation

/-- Decides whether the rank-`0` vertex `{σ 0}` of barycentric simplex `(s, σ)` lies in the
vertex equivalence class `v : T.Face 0`. -/
noncomputable def isVertexIncident {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (s : Fin n) (σ : Equiv.Perm (Fin (d + 2))) : Bool :=
  @decide (Quotient.mk (T.faceSetoid 0) ⟨s, {σ 0}, by simp⟩ = v) (Classical.propDecidable _)

@[simp, grind =]
theorem isVertexIncident_eq_true_iff {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (s : Fin n) (σ : Equiv.Perm (Fin (d + 2))) :
    T.isVertexIncident v s σ = true ↔
      Quotient.mk (T.faceSetoid 0) ⟨s, {σ 0}, by simp⟩ = v := by
  simp [isVertexIncident]

private theorem isVertexIncident_mul_swap_of_ne_zero {n d : ℕ}
    (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) (s : Fin n)
    (σ : Equiv.Perm (Fin (d + 2))) {a b : Fin (d + 2)} (ha : a ≠ 0) (hb : b ≠ 0) :
    T.isVertexIncident v s (σ * Equiv.swap a b) = T.isVertexIncident v s σ := by
  have h0 : (σ * Equiv.swap a b) 0 = σ 0 := by simp [Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
  apply Bool.eq_iff_iff.mpr; simp [h0]

private theorem isVertexIncident_trans_gluing {n d : ℕ}
    (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) {s : Fin n}
    {σ : Equiv.Perm (Fin (d + 2))} {g : FacetGluing n (d + 1)}
    (hg : T.gluing s (σ (Fin.last (d + 1))) = some g) :
    T.isVertexIncident v g.simplex (σ.trans g.perm) = T.isVertexIncident v s σ := by
  have h0_ne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hnotmem : σ (Fin.last (d + 1)) ∉ ({σ 0} : Finset (Fin (d + 2))) := by
    simp only [Finset.mem_singleton]; exact fun h ↦ h0_ne (σ.injective h.symm)
  have hstep : T.FaceStep 0 ⟨s, {σ 0}, by simp⟩ ⟨g.simplex, {(σ.trans g.perm) 0}, by simp⟩ :=
    ⟨σ (Fin.last (d + 1)), g, hg, hnotmem, by ext <;> simp⟩
  have hq : Quotient.mk (T.faceSetoid 0) ⟨g.simplex, {(σ.trans g.perm) 0}, by simp⟩ =
      Quotient.mk (T.faceSetoid 0) ⟨s, {σ 0}, by simp⟩ :=
    (Quotient.sound (Relation.EqvGen.rel _ _ hstep)).symm
  apply Bool.eq_iff_iff.mpr; simp only [isVertexIncident_eq_true_iff]
  exact ⟨fun h ↦ hq.symm.trans h, fun h ↦ hq.trans h⟩

/-- Number of `(d + 1)`-simplices in the symmetric vertex truncation `T.vertexTruncation v`:
`1` simplex for each non-`v`-incident barycentric simplex and `d + 1` staircase simplices for
each `v`-incident barycentric simplex. -/
noncomputable def vertexTruncationCount {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Equiv.Perm (Fin (d + 2)) ↦
    !T.isVertexIncident v p.1 p.2).card * 1 +
  (Finset.univ.filter fun p : Fin n × Equiv.Perm (Fin (d + 2)) ↦
    T.isVertexIncident v p.1 p.2).card * (d + 1)

/-- Indexing type for `(d + 1)`-simplices of `T.vertexTruncation v`: either an untruncated
barycentric simplex (`plain`) or the `j`-th staircase simplex (`stair`, `j : Fin (d + 1)`) of a
truncated `v`-incident barycentric simplex. -/
inductive TruncPiece {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) where
  | plain (s : Fin n) (σ : Equiv.Perm (Fin (d + 2))) (h : T.isVertexIncident v s σ = false)
  | stair (s : Fin n) (σ : Equiv.Perm (Fin (d + 2))) (h : T.isVertexIncident v s σ = true)
      (j : Fin (d + 1))
  deriving DecidableEq

/-- Canonical decomposition of `TruncPiece T v` into non-`v`-incident barycentric simplices and
`v`-incident barycentric simplices paired with staircase indices `Fin (d + 1)`. -/
def truncPieceSumEquiv {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) :
    TruncPiece T v ≃
      { p : Fin n × Equiv.Perm (Fin (d + 2)) // !T.isVertexIncident v p.1 p.2 = true } ⊕
      ({ p : Fin n × Equiv.Perm (Fin (d + 2)) // T.isVertexIncident v p.1 p.2 = true } ×
        Fin (d + 1)) where
  toFun | .plain s σ h => Sum.inl ⟨(s, σ), by simp [h]⟩ | .stair s σ h j => Sum.inr ⟨⟨(s, σ), h⟩, j⟩
  invFun
    | Sum.inl ⟨⟨s, σ⟩, h⟩ => .plain s σ (by simpa using h)
    | Sum.inr ⟨⟨⟨s, σ⟩, h⟩, j⟩ => .stair s σ h j
  left_inv | .plain _ _ _ => rfl | .stair _ _ _ _ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

noncomputable instance {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) :
    Fintype (TruncPiece T v) := Fintype.ofEquiv _ (truncPieceSumEquiv T v).symm

/-- Canonical bijection between `TruncPiece T v` and `Fin (T.vertexTruncationCount v)`. -/
noncomputable def truncEquiv {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) :
    TruncPiece T v ≃ Fin (T.vertexTruncationCount v) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_congr (truncPieceSumEquiv T v)]
    simp [vertexTruncationCount, Fintype.card_subtype])

/-- Cyclic permutation bridging facet `0` of an untruncated barycentric simplex to the bottom
facet `Fin.last (d + 1)` of the final staircase simplex `j = Fin.last d`. -/
def truncBridgePerm (d : ℕ) : Equiv.Perm (Fin (d + 2)) where
  toFun := Fin.cases (Fin.last (d + 1)) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv x := by induction x using Fin.cases <;> simp
  right_inv x := by induction x using Fin.lastCases <;> simp

private theorem truncBridgePerm_symm_eq_cycleRange (d : ℕ) :
    (truncBridgePerm d).symm = Fin.cycleRange (Fin.last (d + 1)) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [truncBridgePerm]
  | cast r =>
    simp only [truncBridgePerm, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
    rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last r)]; simp

private theorem sign_truncBridgePerm (d : ℕ) :
    Equiv.Perm.sign (truncBridgePerm d) = (-1) ^ (d + 1) := by
  rw [← Equiv.Perm.sign_symm, truncBridgePerm_symm_eq_cycleRange, Fin.sign_cycleRange]; simp

/-- Helper index for lateral transposition on staircase simplex `j` across facet `m.castSucc`. -/
def lateralSwapIndex {d : ℕ} (m j : Fin (d + 1)) (hf0 : m.castSucc ≠ j.castSucc)
    (hf1 : m.castSucc ≠ j.succ) : Fin d :=
  if hm : m.val < j.val then
    ⟨m.val, lt_of_lt_of_le hm (Nat.le_of_lt_succ j.isLt)⟩
  else
    ⟨m.val - 1, by
      have hne0 : m.val ≠ j.val := fun h ↦ hf0 (by ext; exact h)
      have hne1 : m.val ≠ j.val + 1 := fun h ↦ hf1 (by ext; exact h)
      have hm_lt := m.isLt; omega⟩

/-- Helper lemma showing `(k.succ.castSucc : Fin (d + 2)) ≠ 0`. -/
theorem succ_castSucc_ne_zero {d : ℕ} (k : Fin d) : k.succ.castSucc ≠ 0 := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-- Raw facet-gluing table for `T.vertexTruncation v`. -/
noncomputable def truncGluingRaw {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (x : TruncPiece T v) (f : Fin (d + 2)) :
    Option (FacetGluing (T.vertexTruncationCount v) (d + 1)) :=
  match x with
  | .plain s σ hfalse =>
    Fin.cases
      (let σ' := σ * Equiv.swap 0 1
       match h' : T.isVertexIncident v s σ' with
       | false => some ⟨truncEquiv T v (.plain s σ' h'), 1⟩
       | true => some ⟨truncEquiv T v (.stair s σ' h' (Fin.last d)), truncBridgePerm d⟩)
      (fun m ↦
        Fin.lastCases
          (match hg : T.gluing s (σ (Fin.last (d + 1))) with
          | none => none
          | some g =>
            some ⟨truncEquiv T v (.plain g.simplex (σ.trans g.perm)
              (by rw [isVertexIncident_trans_gluing T v hg, hfalse])), 1⟩)
          (fun k ↦
            let σ' := σ * Equiv.swap k.castSucc.succ k.succ.succ
            have hne1 : k.castSucc.succ ≠ 0 := Fin.succ_ne_zero k.castSucc
            have hne2 : k.succ.succ ≠ 0 := Fin.succ_ne_zero k.succ
            some ⟨truncEquiv T v (.plain s σ'
              (by rw [isVertexIncident_mul_swap_of_ne_zero T v s σ hne1 hne2, hfalse])), 1⟩)
          m)
      f
  | .stair s σ htrue j =>
    if hf0 : f = j.castSucc then
      Fin.cases
        none
        (fun m ↦ some ⟨truncEquiv T v (.stair s σ htrue m.castSucc), 1⟩)
        j
    else if hf1 : f = j.succ then
      Fin.lastCases
        (let σ' := σ * Equiv.swap 0 1
         match h' : T.isVertexIncident v s σ' with
         | false => some ⟨truncEquiv T v (.plain s σ' h'), (truncBridgePerm d).symm⟩
         | true => some ⟨truncEquiv T v (.stair s σ' h' (Fin.last d)), 1⟩)
        (fun m ↦ some ⟨truncEquiv T v (.stair s σ htrue m.succ), 1⟩)
        j
    else
      Fin.lastCases
        (motive := fun f' ↦ f' ≠ j.castSucc → f' ≠ j.succ →
          Option (FacetGluing (T.vertexTruncationCount v) (d + 1)))
        (fun _ _ ↦
          match hg : T.gluing s (σ (Fin.last (d + 1))) with
          | none => none
          | some g =>
            some ⟨truncEquiv T v (.stair g.simplex (σ.trans g.perm)
              (by rw [isVertexIncident_trans_gluing T v hg, htrue]) j), 1⟩)
        (fun m hm0 hm1 ↦
          let k := lateralSwapIndex m j hm0 hm1
          let σ' := σ * Equiv.swap k.succ.castSucc k.succ.succ
          have hne1 : k.succ.castSucc ≠ 0 := succ_castSucc_ne_zero k
          have hne2 : k.succ.succ ≠ 0 := Fin.succ_ne_zero k.succ
          some ⟨truncEquiv T v (.stair s σ'
            (by rw [isVertexIncident_mul_swap_of_ne_zero T v s σ hne1 hne2, htrue]) j), 1⟩)
        f hf0 hf1

private theorem truncGluingRaw_symm {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (x : TruncPiece T v) (f₁ : Fin (d + 2))
    (g : FacetGluing (T.vertexTruncationCount v) (d + 1))
    (hg : truncGluingRaw T v x f₁ = some g) :
    truncGluingRaw T v ((truncEquiv T v).symm g.simplex) (g.perm f₁) =
      some ⟨truncEquiv T v x, g.perm.symm⟩ := by
  have hone : (1 : Equiv.Perm (Fin (d + 2))).symm = 1 := rfl
  cases x with
  | plain s σ hfalse =>
    induction f₁ using Fin.cases with
    | zero =>
      simp only [truncGluingRaw, Fin.cases_zero] at hg
      have hswap : (σ * Equiv.swap 0 1) * Equiv.swap 0 1 = σ := by ext y; simp
      split at hg
      · simp only [Option.some.injEq] at hg; subst hg
        dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hswap]
        split
        · simp only [hone]
        · rename_i htrue; rw [hfalse] at htrue; cases htrue
      · simp only [Option.some.injEq] at hg; subst hg
        have hperm0 : truncBridgePerm d 0 = (Fin.last d).succ := rfl
        have hne : (Fin.last d).succ ≠ (Fin.last d).castSucc :=
          (castSucc_ne_succ (Fin.last d)).symm
        dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]
        simp only [hperm0, hne, ↓reduceDIte, Fin.lastCases_last]; rw [hswap]
        split
        · rfl
        · rename_i htrue; rw [hfalse] at htrue; cases htrue
    | succ m =>
      induction m using Fin.lastCases with
      | last =>
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT
          simp only [Option.some.injEq] at hg; subst hg
          have hsymm := T.symm' s (σ (Fin.last (d + 1))) g₀ hT
          have htrans : (σ.trans g₀.perm).trans g₀.perm.symm = σ := by ext y; simp
          have hlast : Fin.last (d + 1) = (Fin.last d).succ := rfl
          dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]; dsimp only
          conv_lhs => arg 3; rw [hlast]
          simp only [Fin.cases_succ, Fin.lastCases_last]
          split
          · rename_i hnone; simp only [Equiv.trans_apply] at hnone; rw [hsymm] at hnone; cases hnone
          · rename_i g₁ heq; simp only [Equiv.trans_apply] at heq; rw [hsymm] at heq; cases heq
            simp only [Option.some.injEq, FacetGluing.mk.injEq,
              EmbeddingLike.apply_eq_iff_eq, TruncPiece.plain.injEq, true_and]
            exact ⟨htrans, hone.symm⟩
      | cast k =>
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_castSucc,
          Option.some.injEq] at hg; subst hg
        have hmul : (σ * Equiv.swap k.castSucc.succ k.succ.succ) *
            Equiv.swap k.castSucc.succ k.succ.succ = σ := by ext y; simp
        dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]
        simp only [Fin.lastCases_castSucc, hmul, hone]
  | stair s σ htrue j =>
    dsimp [truncGluingRaw] at hg
    split_ifs at hg with hf0 hf1
    · subst hf0
      induction j using Fin.cases with
      | zero => simp at hg
      | succ m =>
        simp only [Fin.cases_succ, Option.some.injEq] at hg; subst hg
        have hne : m.castSucc.succ ≠ m.castSucc.castSucc := (castSucc_ne_succ m.castSucc).symm
        dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]
        simp only [hne, ↓reduceDIte, Fin.lastCases_castSucc, hone]
    · subst hf1
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        have hswap : (σ * Equiv.swap 0 1) * Equiv.swap 0 1 = σ := by ext y; simp
        have hperm_last : (truncBridgePerm d).symm (Fin.last (d + 1)) = 0 := by
          simp [truncBridgePerm]
        have hne : (Fin.last d).succ ≠ (Fin.last d).castSucc :=
          (castSucc_ne_succ (Fin.last d)).symm
        split at hg
        · simp only [Option.some.injEq] at hg; subst hg
          dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]; dsimp only
          rw [hperm_last, hswap]
          split
          · rename_i hfalse; rw [htrue] at hfalse; cases hfalse
          · rfl
        · simp only [Option.some.injEq] at hg; subst hg
          have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
          dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]; dsimp only; rw [hswap]
          simp only [← hlast, hne, ↓reduceDIte, Fin.lastCases_last]
          split
          · rename_i hfalse; rw [htrue] at hfalse; cases hfalse
          · simp only [hone]
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        have heq : m.castSucc.succ = m.succ.castSucc := rfl
        dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]
        simp only [heq, ↓reduceDIte, Fin.cases_succ, hone]
    · induction f₁ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT
          simp only [Option.some.injEq] at hg; subst hg
          have hsymm := T.symm' s (σ (Fin.last (d + 1))) g₀ hT
          have htrans : (σ.trans g₀.perm).trans g₀.perm.symm = σ := by ext y; simp
          dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]
          simp only [hf0, hf1, ↓reduceDIte, Fin.lastCases_last]
          split
          · rename_i hnone; simp only [Equiv.trans_apply] at hnone; rw [hsymm] at hnone; cases hnone
          · rename_i g₁ heq; simp only [Equiv.trans_apply] at heq; rw [hsymm] at heq; cases heq
            simp only [Option.some.injEq, FacetGluing.mk.injEq,
              EmbeddingLike.apply_eq_iff_eq, TruncPiece.stair.injEq, true_and, and_true]
            exact ⟨htrans, hone.symm⟩
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        set k := lateralSwapIndex m j hf0 hf1
        have hmul : (σ * Equiv.swap k.succ.castSucc k.succ.succ) *
            Equiv.swap k.succ.castSucc k.succ.succ = σ := by ext y; simp
        dsimp [truncGluingRaw]; rw [Equiv.symm_apply_apply]
        simp only [hf0, hf1, ↓reduceDIte, Fin.lastCases_castSucc, Option.some.injEq,
          FacetGluing.mk.injEq, EmbeddingLike.apply_eq_iff_eq, TruncPiece.stair.injEq,
          true_and, and_true]
        exact ⟨hmul, hone.symm⟩

private theorem truncGluingRaw_ne_self {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (x : TruncPiece T v) (f₁ : Fin (d + 2))
    (g : FacetGluing (T.vertexTruncationCount v) (d + 1))
    (hg : truncGluingRaw T v x f₁ = some g) :
    (g.simplex, g.perm f₁) ≠ (truncEquiv T v x, f₁) := by
  have hne01 : (0 : Fin (d + 2)) ≠ 1 := by intro h; have hv := congrArg Fin.val h; simp at hv
  cases x with
  | plain s σ hfalse =>
    induction f₁ using Fin.cases with
    | zero =>
      simp only [truncGluingRaw, Fin.cases_zero] at hg
      split at hg
      · simp only [Option.some.injEq] at hg; subst hg; intro heq
        injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with _ hσ
        have h0 := congrArg (fun τ ↦ τ 0) hσ
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at h0
        exact absurd (σ.injective h0) hne01.symm
      · simp only [Option.some.injEq] at hg; subst hg; intro heq
        cases (truncEquiv T v).injective (Prod.mk.inj heq).1
    | succ m =>
      induction m using Fin.lastCases with
      | last =>
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT
          simp only [Option.some.injEq] at hg; subst hg; intro heq
          injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with hs hσ
          exact T.ne_self' s (σ (Fin.last (d + 1))) g₀ hT
            (Prod.ext hs (congrArg (fun τ ↦ τ (Fin.last (d + 1))) hσ))
      | cast k =>
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_castSucc,
          Option.some.injEq] at hg; subst hg; intro heq
        injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with _ hσ
        have hk := congrArg (fun τ ↦ τ k.castSucc.succ) hσ
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hk
        exact castSucc_ne_succ k.succ (σ.injective hk).symm
  | stair s σ htrue j =>
    dsimp [truncGluingRaw] at hg
    split_ifs at hg with hf0 hf1
    · subst hf0
      induction j using Fin.cases with
      | zero => simp at hg
      | succ m =>
        simp only [Fin.cases_succ, Option.some.injEq] at hg; subst hg; intro heq
        injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with _ _ hj
        exact castSucc_ne_succ m hj
    · subst hf1
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg
        · simp only [Option.some.injEq] at hg; subst hg; intro heq
          cases (truncEquiv T v).injective (Prod.mk.inj heq).1
        · simp only [Option.some.injEq] at hg; subst hg; intro heq
          injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with _ hσ _
          have h0 := congrArg (fun τ ↦ τ 0) hσ
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at h0
          exact absurd (σ.injective h0) hne01.symm
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg; intro heq
        injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with _ _ hj
        exact castSucc_ne_succ m hj.symm
    · induction f₁ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT
          simp only [Option.some.injEq] at hg; subst hg; intro heq
          injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with hs hσ _
          exact T.ne_self' s (σ (Fin.last (d + 1))) g₀ hT
            (Prod.ext hs (congrArg (fun τ ↦ τ (Fin.last (d + 1))) hσ))
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg; intro heq
        injection (truncEquiv T v).injective (Prod.mk.inj heq).1 with _ hσ _
        generalize lateralSwapIndex m j hf0 hf1 = k at hσ
        have hk := congrArg (fun τ ↦ τ k.castSucc.succ) hσ
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left] at hk
        exact castSucc_ne_succ k.succ (σ.injective hk).symm

/-- Canonical symmetric vertex truncation `trunc(v, T)` of a generalised `(d + 1)`-dimensional
triangulation `T` at a vertex `v : T.Face 0`. -/
noncomputable def vertexTruncation {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) : GeneralisedTriangulation (T.vertexTruncationCount v) (d + 1) where
  gluing idx f := truncGluingRaw T v ((truncEquiv T v).symm idx) f
  symm' s₁ f₁ g hg := by simpa using truncGluingRaw_symm T v ((truncEquiv T v).symm s₁) f₁ g hg
  ne_self' s₁ f₁ g hg := by
    simpa using truncGluingRaw_ne_self T v ((truncEquiv T v).symm s₁) f₁ g hg

/-- Global vertex rank function on `TruncPiece T v`: ranks `0, ..., d + 1` on untruncated
barycentric simplices, and total staircase rank `1 < ... < d + 1 < d + 2 < ... < 2d + 2` on
truncated prism simplices. -/
def truncVertexRank {n d : ℕ} {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (x : TruncPiece T v) (i : Fin (d + 2)) : ℕ :=
  match x with
  | .plain _ _ _ => i.val
  | .stair _ _ _ j => if i.val ≤ j.val then i.val + 1 else d + 1 + i.val

private theorem truncVertexRank_strictMono {n d : ℕ} {T : GeneralisedTriangulation n (d + 1)}
    {v : T.Face 0} (x : TruncPiece T v) : StrictMono (truncVertexRank x) := by
  intro a b hab
  cases x with
  | plain _ _ _ => exact hab
  | stair _ _ _ j => dsimp [truncVertexRank]; have hj := j.isLt; split_ifs <;> omega

private theorem truncGluingRaw_preserves_rank {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (x : TruncPiece T v) (f₁ : Fin (d + 2))
    (g : FacetGluing (T.vertexTruncationCount v) (d + 1))
    (hg : truncGluingRaw T v x f₁ = some g) (i : Fin (d + 2)) (hi : i ≠ f₁) :
    truncVertexRank ((truncEquiv T v).symm g.simplex) (g.perm i) = truncVertexRank x i := by
  cases x with
  | plain s σ hfalse =>
    induction f₁ using Fin.cases with
    | zero =>
      simp only [truncGluingRaw, Fin.cases_zero] at hg
      split at hg
      · simp only [Option.some.injEq] at hg; subst hg; simp [truncVertexRank]
      · simp only [Option.some.injEq] at hg; subst hg
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        have hle : r.val ≤ d := Nat.le_of_lt_succ r.isLt
        simp [truncVertexRank, truncBridgePerm, hle]
    | succ m =>
      induction m using Fin.lastCases with
      | last =>
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT
          simp only [Option.some.injEq] at hg; subst hg; simp [truncVertexRank]
      | cast k =>
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_castSucc,
          Option.some.injEq] at hg; subst hg; simp [truncVertexRank]
  | stair s σ htrue j =>
    dsimp [truncGluingRaw] at hg
    split_ifs at hg with hf0 hf1
    · subst hf0
      induction j using Fin.cases with
      | zero => simp at hg
      | succ m =>
        simp only [Fin.cases_succ, Option.some.injEq] at hg; subst hg
        have hne : i.val ≠ m.val + 1 := fun h ↦ hi (by ext; exact h)
        simp only [Equiv.symm_apply_apply, Equiv.Perm.coe_one, id_eq, truncVertexRank]
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : i.val ≤ m.val <;> by_cases h2 : i.val ≤ m.val + 1 <;>
          simp only [h1, h2, ↓reduceIte] <;> omega
    · subst hf1
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg
        · simp only [Option.some.injEq] at hg; subst hg
          induction i using Fin.lastCases with
          | last => exact absurd rfl hi
          | cast r =>
            have hle : r.val ≤ d := Nat.le_of_lt_succ r.isLt
            simp [truncVertexRank, truncBridgePerm, hle]
        · simp only [Option.some.injEq] at hg; subst hg; simp [truncVertexRank]; rfl
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        have hne : i.val ≠ m.val + 1 := fun h ↦ hi (by ext; exact h)
        simp only [Equiv.symm_apply_apply, Equiv.Perm.coe_one, id_eq, truncVertexRank]
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : i.val ≤ m.val <;> by_cases h2 : i.val ≤ m.val + 1 <;>
          simp only [h1, h2, ↓reduceIte] <;> omega
    · induction f₁ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT
          simp only [Option.some.injEq] at hg; subst hg; simp [truncVertexRank]; rfl
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        simp [truncVertexRank]; rfl

/-- The symmetric vertex truncation `T.vertexTruncation v` is unconditionally face-injective,
even when `T` fails face injectivity at `v`. -/
theorem isFaceInjective_vertexTruncation {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) :
    (T.vertexTruncation v).IsFaceInjective := by
  refine ⟨fun k hk s ι₁ ι₂ hrange hrel ↦ ?_⟩
  let rankSet (a : Subsimplex (T.vertexTruncationCount v) (d + 1) k) : Finset ℕ :=
    a.vertices.image (truncVertexRank ((truncEquiv T v).symm a.simplex))
  have hcard_rank (a : Subsimplex (T.vertexTruncationCount v) (d + 1) k) :
      (rankSet a).card = k + 1 := by
    rw [Finset.card_image_of_injective _
      (truncVertexRank_strictMono ((truncEquiv T v).symm a.simplex)).injective, a.card_eq]
  let φ (a : Subsimplex (T.vertexTruncationCount v) (d + 1) k) (i : Fin (d + 2)) : Fin (k + 1) :=
    if hi : i ∈ a.vertices then
      ((rankSet a).orderIsoOfFin (hcard_rank a)).symm
        ⟨truncVertexRank ((truncEquiv T v).symm a.simplex) i, Finset.mem_image_of_mem _ hi⟩
    else ⟨0, Nat.zero_lt_succ k⟩
  have hrank_step (a : Subsimplex (T.vertexTruncationCount v) (d + 1) k) (f₁ : Fin (d + 2))
      (g : FacetGluing (T.vertexTruncationCount v) (d + 1))
      (hg : (T.vertexTruncation v).gluing a.simplex f₁ = some g) (hf₁ : f₁ ∉ a.vertices) :
      rankSet ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩ = rankSet a := by
    ext r
    simp only [rankSet, Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (truncGluingRaw_preserves_rank T v ((truncEquiv T v).symm a.simplex) f₁ g hg i
        (fun h ↦ hf₁ (h ▸ hi))).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨g.perm i, ⟨i, hi, rfl⟩, truncGluingRaw_preserves_rank T v
        ((truncEquiv T v).symm a.simplex) f₁ g hg i (fun h ↦ hf₁ (h ▸ hi))⟩
  refine (T.vertexTruncation v).no_self_symmetry_of_localFrameCertificate rankSet φ ?_ ?_ ?_
    hrange hrel
  · intro a i₁ hi₁ i₂ hi₂ heq
    dsimp only [φ] at heq
    split_ifs at heq
    · exact (truncVertexRank_strictMono ((truncEquiv T v).symm a.simplex)).injective
        (Subtype.ext_iff.mp (((rankSet a).orderIsoOfFin (hcard_rank a)).symm.injective heq))
    · exact absurd hi₂ ‹_›
    · exact absurd hi₁ ‹_›
    · exact absurd hi₁ ‹_›
  · rintro a b ⟨f₁, g, hg, hf₁, rfl⟩; exact (hrank_step a f₁ g hg hf₁).symm
  · intro a f₁ g hg hf₁ i hi
    have hi' : g.perm i ∈ a.vertices.map g.perm.toEmbedding := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    dsimp only [φ]
    split_ifs
    · have h1 : ∀ (S₁ S₂ : Finset ℕ) (hS : S₁ = S₂) (hc₁ : S₁.card = k + 1) (hc₂ : S₂.card = k + 1)
          (y₁ : S₁) (y₂ : S₂), y₁.1 = y₂.1 →
          (S₁.orderIsoOfFin hc₁).symm y₁ = (S₂.orderIsoOfFin hc₂).symm y₂ := by
        rintro S₁ _ rfl hc₁ hc₂ ⟨u, hu₁⟩ ⟨v', hv₂⟩ huv; simp only at huv; subst huv; rfl
      exact h1 _ _ (hrank_step a f₁ g hg hf₁) (hcard_rank _) (hcard_rank a) _ _
        (truncGluingRaw_preserves_rank T v ((truncEquiv T v).symm a.simplex) f₁ g hg i
          (fun h ↦ hf₁ (h ▸ hi)))
    · exact absurd hi' ‹_›

/-- Orientation sign on `TruncPiece T v` induced by `ε : Fin n → ℤˣ`. -/
def truncOrientationSign {n d : ℕ} {T : GeneralisedTriangulation n (d + 1)} {v : T.Face 0}
    (ε : Fin n → ℤˣ) : TruncPiece T v → ℤˣ
  | .plain s σ _ => ε s * Equiv.Perm.sign σ
  | .stair s σ _ j => (-1 : ℤˣ) ^ (j.val + 1) * (ε s * Equiv.Perm.sign σ)

/-- The symmetric vertex truncation preserves orientability. -/
theorem isOrientable_vertexTruncation {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) (hor : T.IsOrientable) :
    (T.vertexTruncation v).IsOrientable := by
  obtain ⟨ε, hε⟩ := hor
  refine ⟨⟨fun idx ↦ truncOrientationSign ε ((truncEquiv T v).symm idx), fun s₁ f₁ g hg ↦ ?_⟩⟩
  have hne01 : (0 : Fin (d + 2)) ≠ 1 := by intro h; have hv := congrArg Fin.val h; simp at hv
  have hswap01 : ∀ σ : Equiv.Perm (Fin (d + 2)),
      Equiv.Perm.sign (σ * Equiv.swap 0 1) = -(Equiv.Perm.sign σ) := fun σ ↦ by
    rw [map_mul, Equiv.Perm.sign_swap hne01, mul_neg_one]
  have hgluing_step : ∀ (s : Fin n) (σ : Equiv.Perm (Fin (d + 2))) (g₀ : FacetGluing n (d + 1)),
      T.gluing s (σ (Fin.last (d + 1))) = some g₀ →
      ε g₀.simplex * Equiv.Perm.sign (σ.trans g₀.perm) = -(ε s * Equiv.Perm.sign σ) := by
    intro s σ g₀ hT
    have htrans : σ.trans g₀.perm = g₀.perm * σ := rfl
    rw [htrans, map_mul, hε s (σ (Fin.last (d + 1))) g₀ hT]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g₀.perm) with hs | hs <;> simp [hs, mul_comm]
  cases hx : (truncEquiv T v).symm s₁ with
  | plain s σ hfalse =>
    simp only [vertexTruncation, hx, truncGluingRaw] at hg; simp only [hx]
    induction f₁ using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero] at hg
      split at hg
      · simp only [Option.some.injEq] at hg; subst hg
        simp [Equiv.symm_apply_apply, truncOrientationSign, hswap01]
      · simp only [Option.some.injEq] at hg; subst hg
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (d + 1)) with hp | hp <;>
          simp [hp, Equiv.symm_apply_apply, truncOrientationSign, Fin.val_last,
            sign_truncBridgePerm, hswap01, mul_left_comm]
    | succ m =>
      induction m using Fin.lastCases with
      | last =>
        simp only [Fin.cases_succ, Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT; simp only [Option.some.injEq] at hg; subst hg
          simpa [truncOrientationSign] using hgluing_step s σ g₀ hT
      | cast k =>
        simp only [Fin.cases_succ, Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        have hsw : Equiv.Perm.sign (Equiv.swap k.castSucc.succ k.succ.succ) = -1 :=
          Equiv.Perm.sign_swap (castSucc_ne_succ k.succ)
        simp only [Equiv.symm_apply_apply, truncOrientationSign, Equiv.Perm.sign_one,
          map_mul, hsw, mul_neg, neg_one_mul, mul_one]
  | stair s σ htrue j =>
    simp only [vertexTruncation, hx, truncGluingRaw] at hg; simp only [hx]
    split_ifs at hg with hf0 hf1
    · induction j using Fin.cases with
      | zero => simp at hg
      | succ m =>
        simp only [Fin.cases_succ, Option.some.injEq] at hg; subst hg
        simp only [Equiv.symm_apply_apply, truncOrientationSign, Fin.val_castSucc, Fin.val_succ,
          Equiv.Perm.sign_one, one_mul, pow_succ, mul_neg_one, neg_mul, neg_neg]
    · induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg <;>
        · simp only [Option.some.injEq] at hg; subst hg
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (d + 1)) with hp | hp <;>
            simp [hp, Equiv.symm_apply_apply, truncOrientationSign, Fin.val_last,
              Equiv.Perm.sign_symm, sign_truncBridgePerm, Equiv.Perm.sign_one, hswap01,
              mul_left_comm]
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        simp only [Equiv.symm_apply_apply, truncOrientationSign, Fin.val_castSucc, Fin.val_succ,
          Equiv.Perm.sign_one, one_mul, pow_succ, mul_neg_one, neg_mul, neg_neg]
    · induction f₁ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last] at hg
        split at hg
        · cases hg
        · rename_i g₀ hT; simp only [Option.some.injEq] at hg; subst hg
          simp only [Equiv.symm_apply_apply, truncOrientationSign, Equiv.Perm.sign_one,
            hgluing_step s σ g₀ hT, mul_neg, neg_one_mul]
      | cast m =>
        simp only [Fin.lastCases_castSucc, Option.some.injEq] at hg; subst hg
        simp only [Equiv.symm_apply_apply, truncOrientationSign, Equiv.Perm.sign_one,
          mul_one, map_mul, Equiv.Perm.sign_swap (castSucc_ne_succ _), mul_neg, neg_one_mul]

/-- The red (truncation) boundary `∂_red trunc(v, T)` consisting of the new unglued facets
at `j = 0, f = 0` introduced by slicing `v`-incident barycentric simplices. -/
noncomputable def redBoundary {n d : ℕ} (T : GeneralisedTriangulation n (d + 1)) (v : T.Face 0) :
    Finset (Fin (T.vertexTruncationCount v) × Fin (d + 2)) :=
  Finset.univ.filter fun p ↦
    ∃ (s : Fin n) (σ : Equiv.Perm (Fin (d + 2))) (h : T.isVertexIncident v s σ = true),
      (truncEquiv T v).symm p.1 = .stair s σ h 0 ∧ p.2 = 0

/-- The green boundary `∂_green trunc(v, T)` consisting of the unglued facets inherited from
the original real boundary `∂_real T`. -/
noncomputable def greenBoundary {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) : Finset (Fin (T.vertexTruncationCount v) × Fin (d + 2)) :=
  @Finset.filter _ (fun p ↦
    p.2 = Fin.last (d + 1) ∧
      match (truncEquiv T v).symm p.1 with
      | .plain s σ _ => T.gluing s (σ (Fin.last (d + 1))) = none
      | .stair s σ _ j => j ≠ Fin.last d ∧ T.gluing s (σ (Fin.last (d + 1))) = none)
    (Classical.decPred _) Finset.univ

/-- The red and green boundaries are disjoint. -/
theorem disjoint_redBoundary_greenBoundary {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) :
    Disjoint (T.redBoundary v) (T.greenBoundary v) := by
  rw [Finset.disjoint_left]
  intro p hred hgreen
  simp only [redBoundary, greenBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    at hred hgreen
  obtain ⟨_, _, _, _, hf0⟩ := hred
  have hval := congrArg Fin.val (hf0.symm.trans hgreen.1)
  simp at hval

/-- The red and green boundaries partition the real boundary of `T.vertexTruncation v`. -/
theorem redBoundary_union_greenBoundary {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) :
    T.redBoundary v ∪ T.greenBoundary v = (T.vertexTruncation v).realBoundary := by
  ext ⟨idx, f⟩
  simp only [Finset.mem_union, redBoundary, greenBoundary, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_realBoundary_iff, vertexTruncation]
  set x := (truncEquiv T v).symm idx
  cases hx : x with
  | plain s σ hfalse =>
    induction f using Fin.cases with
    | zero => simp only [truncGluingRaw]; split <;> simp
    | succ m =>
      induction m using Fin.lastCases with
      | last =>
        have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
        rw [← hlast]
        simp only [truncGluingRaw, Fin.cases_succ, Fin.lastCases_last]
        split <;> simp_all
      | cast k =>
        have hne : k.castSucc.succ ≠ Fin.last (d + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne, truncGluingRaw]
  | stair s σ htrue j =>
    have hv_eq : Quotient.mk (T.faceSetoid 0) ⟨s, {σ 0}, by simp⟩ = v :=
      (isVertexIncident_eq_true_iff T v s σ).mp htrue
    dsimp [truncGluingRaw]
    split_ifs with hf0 hf1
    · subst hf0
      induction j using Fin.cases with
      | zero => simp [hv_eq]; rfl
      | succ m => simp
    · subst hf1
      induction j using Fin.lastCases with
      | last =>
        have hne : (Fin.last d).succ ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hne, false_and, Fin.lastCases_last, not_true_eq_false]
        split <;> simp
      | cast m =>
        have hne : m.castSucc.succ ≠ Fin.last (d + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
    · induction f using Fin.lastCases with
      | last =>
        have hj_ne : j ≠ Fin.last d := fun h ↦ hf1 (by simp [h])
        have hne0 : Fin.last (d + 1) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hne0, Fin.lastCases_last, true_and, hj_ne, not_false_eq_true]
        split <;> simp_all
      | cast m =>
        have hne : m.castSucc ≠ Fin.last (d + 1) := Fin.castSucc_ne_last m
        simp only [hne, false_and, Fin.lastCases_castSucc, or_false, exists_and_right]
        have hnot0 : ¬(j = 0 ∧ m.castSucc = 0) := by rintro ⟨rfl, hm0⟩; exact hf0 hm0
        simp only [TruncPiece.stair.injEq, isVertexIncident_eq_true_iff, exists_and_left,
          exists_prop, ↓existsAndEq, true_and, exists_eq_left', Fin.castSucc_eq_zero_iff,
          reduceCtorEq, iff_false, not_and, and_imp]
        intro _ hm0 hm1
        exact hnot0 ⟨hm0, by simp [hm1]⟩

/-- Linear upper bound on the number of `(d + 1)`-simplices in `T.vertexTruncation v`:
at most `(d + 1) * (d + 2)! * n` simplices (specifically `72 * n` when `d = 2`, i.e., in
dimension `3`). -/
theorem simplices_vertexTruncation_le {n d : ℕ} (T : GeneralisedTriangulation n (d + 1))
    (v : T.Face 0) :
    T.vertexTruncationCount v ≤ (d + 1) * Nat.factorial (d + 2) * n := by
  let S_non := Finset.univ.filter fun p : Fin n × Equiv.Perm (Fin (d + 2)) ↦
    !T.isVertexIncident v p.1 p.2
  let S_inc := Finset.univ.filter fun p : Fin n × Equiv.Perm (Fin (d + 2)) ↦
    T.isVertexIncident v p.1 p.2
  have hpart : S_inc.card + S_non.card = n * Nat.factorial (d + 2) := by
    have hunion : S_inc ∪ S_non = Finset.univ := by
      ext p; cases h : T.isVertexIncident v p.1 p.2 <;> simp [S_inc, S_non, h]
    have hdisj : Disjoint S_inc S_non := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S_inc, S_non, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
        at h1 h2
      simp [h1] at h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  have h1 : S_non.card * 1 ≤ S_non.card * (d + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left 1 d)
  calc T.vertexTruncationCount v
    _ = S_non.card * 1 + S_inc.card * (d + 1) := rfl
    _ ≤ S_non.card * (d + 1) + S_inc.card * (d + 1) := Nat.add_le_add_right h1 _
    _ = (S_inc.card + S_non.card) * (d + 1) := by ring
    _ = (n * Nat.factorial (d + 2)) * (d + 1) := by rw [hpart]
    _ = (d + 1) * Nat.factorial (d + 2) * n := by ring

/-- In dimension `3` (`d = 2`), symmetric vertex truncation produces at most `72 * n` tetrahedra. -/
theorem simplices_vertexTruncation_three_le {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) :
    T.vertexTruncationCount v ≤ 72 * n := by
  have h := T.simplices_vertexTruncation_le v; norm_num [Nat.factorial] at h; exact h

end VertexTruncation

/-! ### 3. Real-Boundary Cone-Off -/

section BoundaryConeOff

/-- Indexing type for `(d + 1)`-simplices of `U.boundaryConeOff`: original simplices `Fin n`
disjoint-unioned with one cone simplex `c_b` per real boundary facet `b ∈ U.realBoundary`. -/
abbrev ConePiece {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) : Type :=
  Fin n ⊕ { b : Fin n × Fin (d + 2) // b ∈ U.realBoundary }

/-- Canonical equivalence between `ConePiece U` and `Fin (n + U.realBoundary.card)`. -/
noncomputable def coneEquiv {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) :
    ConePiece U ≃ Fin (n + U.realBoundary.card) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe])

/-- Single step walking around a codimension-`2` ridge of `U` from `(s, f_curr, f_next)` across
facet `f_next`. -/
def ridgeStep {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (st : Fin n × Fin (d + 2) × Fin (d + 2)) :
    Option (Fin n × Fin (d + 2) × Fin (d + 2)) :=
  match U.gluing st.1 st.2.2 with
  | none => none
  | some g => some (g.simplex, g.perm st.2.2, g.perm st.2.1)

/-- Reverses the two ridge-incident facets `(s, f₁, f₂) ↦ (s, f₂, f₁)`. -/
def ridgeRev {n d : ℕ} (st : Fin n × Fin (d + 2) × Fin (d + 2)) :
    Fin n × Fin (d + 2) × Fin (d + 2) :=
  (st.1, st.2.2, st.2.1)

private theorem ridgeStep_rev {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    {st st' : Fin n × Fin (d + 2) × Fin (d + 2)} (h : U.ridgeStep st = some st') :
    U.ridgeStep (ridgeRev st') = some (ridgeRev st) := by
  simp only [ridgeStep] at h
  cases hg : U.gluing st.1 st.2.2 with
  | none => simp [hg] at h
  | some g =>
    simp only [hg, Option.some.injEq] at h; subst h
    simp [ridgeStep, ridgeRev, U.symm' st.1 st.2.2 g hg]

/-- `m`-step trace of `ridgeStep U`. -/
def ridgeTrace {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) :
    ℕ → Fin n × Fin (d + 2) × Fin (d + 2) → Option (Fin n × Fin (d + 2) × Fin (d + 2))
  | 0, st => some st
  | m + 1, st => (U.ridgeTrace m st).bind (U.ridgeStep)

private theorem ridgeTrace_succ_left {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (m : ℕ) (st : Fin n × Fin (d + 2) × Fin (d + 2)) :
    U.ridgeTrace (m + 1) st = (U.ridgeStep st).bind (U.ridgeTrace m) := by
  induction m generalizing st with
  | zero => simp [ridgeTrace]
  | succ m ih =>
    change (U.ridgeTrace (m + 1) st).bind U.ridgeStep = (U.ridgeStep st).bind (U.ridgeTrace (m + 1))
    rw [ih]
    cases U.ridgeStep st with | none => rfl | some st₁ => simp [ridgeTrace]

private theorem ridgeTrace_add {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (a b : ℕ) (st : Fin n × Fin (d + 2) × Fin (d + 2)) :
    U.ridgeTrace (a + b) st = (U.ridgeTrace a st).bind (U.ridgeTrace b) := by
  induction a generalizing st with
  | zero => simp [ridgeTrace]
  | succ a ih =>
    rw [Nat.succ_add, ridgeTrace_succ_left, ridgeTrace_succ_left]
    cases U.ridgeTrace a st <;> cases U.ridgeStep st <;> simp [ih]

private theorem ridgeTrace_rev {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    {m : ℕ} {st st' : Fin n × Fin (d + 2) × Fin (d + 2)}
    (h : U.ridgeTrace m st = some st') :
    U.ridgeTrace m (ridgeRev st') = some (ridgeRev st) := by
  induction m generalizing st st' with
  | zero => simp only [ridgeTrace, Option.some.injEq] at h; subst h; rfl
  | succ m ih =>
    simp only [ridgeTrace, Option.bind_eq_some_iff] at h
    obtain ⟨st₁, hm, hstep⟩ := h
    rw [ridgeTrace_succ_left, ridgeStep_rev U hstep]
    exact ih hm

private theorem ridgeTrace_inj {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    {m : ℕ} {st₁ st₂ st : Fin n × Fin (d + 2) × Fin (d + 2)}
    (h₁ : U.ridgeTrace m st₁ = some st) (h₂ : U.ridgeTrace m st₂ = some st) :
    st₁ = st₂ := by
  have hr₁ := ridgeTrace_rev U h₁
  have hr₂ := ridgeTrace_rev U h₂
  have heq : ridgeRev st₁ = ridgeRev st₂ := Option.some.inj (hr₁.symm.trans hr₂)
  cases st₁; cases st₂
  simp only [ridgeRev, Prod.mk.injEq] at heq
  exact Prod.ext heq.1 (Prod.ext heq.2.2 heq.2.1)

/-- Fuel-bounded ridge walk accumulating the composite vertex permutation and step-count parity. -/
def ridgeWalkAux {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) :
    ℕ → Fin n × Fin (d + 2) × Fin (d + 2) → Equiv.Perm (Fin (d + 2)) → Bool →
    (Fin n × Fin (d + 2) × Fin (d + 2)) × Equiv.Perm (Fin (d + 2)) × Bool
  | 0, st, π, odd => (st, π, odd)
  | k + 1, st, π, odd =>
    match U.gluing st.1 st.2.2 with
    | none => (st, π, odd)
    | some g =>
      U.ridgeWalkAux k (g.simplex, g.perm st.2.2, g.perm st.2.1) (π.trans g.perm) (!odd)

/-- Composite vertex permutation accumulated along `m` ridge-walk steps starting at `st`. -/
def ridgePerm {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) :
    ℕ → Fin n × Fin (d + 2) × Fin (d + 2) → Equiv.Perm (Fin (d + 2))
  | 0, _ => 1
  | m + 1, st =>
    match U.gluing st.1 st.2.2 with
    | none => 1
    | some g => g.perm.trans (U.ridgePerm m (g.simplex, g.perm st.2.2, g.perm st.2.1))

private theorem ridgePerm_succ {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (m : ℕ) (st : Fin n × Fin (d + 2) × Fin (d + 2)) :
    U.ridgePerm (m + 1) st =
      match U.gluing st.1 st.2.2 with
      | none => 1
      | some g => g.perm.trans (U.ridgePerm m (g.simplex, g.perm st.2.2, g.perm st.2.1)) := rfl

private theorem ridgePerm_succ_right {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (m : ℕ) (st st' : Fin n × Fin (d + 2) × Fin (d + 2)) (g : FacetGluing n (d + 1))
    (htr : U.ridgeTrace m st = some st') (hg : U.gluing st'.1 st'.2.2 = some g) :
    U.ridgePerm (m + 1) st = (U.ridgePerm m st).trans g.perm := by
  induction m generalizing st with
  | zero =>
    simp only [ridgeTrace, Option.some.injEq] at htr; subst htr
    ext x; simp [ridgePerm, hg]
  | succ m ih =>
    simp only [ridgeTrace_succ_left] at htr
    cases hg₀ : U.gluing st.1 st.2.2 with
    | none => simp [ridgeStep, hg₀] at htr
    | some g₀ =>
      simp only [ridgeStep, hg₀, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_left'] at htr
      rw [ridgePerm_succ U (m + 1), ridgePerm_succ U m, hg₀]
      dsimp only
      rw [ih (g₀.simplex, g₀.perm st.2.2, g₀.perm st.2.1) htr, Equiv.trans_assoc]

private theorem ridgePerm_spec {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (m : ℕ) (st st' : Fin n × Fin (d + 2) × Fin (d + 2)) (htr : U.ridgeTrace m st = some st') :
    U.ridgePerm m st (if Even m then st.2.1 else st.2.2) = st'.2.1 ∧
    U.ridgePerm m st (if Even m then st.2.2 else st.2.1) = st'.2.2 ∧
    U.ridgePerm m (ridgeRev st') = (U.ridgePerm m st).symm := by
  induction m generalizing st with
  | zero =>
    simp only [ridgeTrace, Option.some.injEq] at htr; subst htr
    refine ⟨by simp [ridgePerm], by simp [ridgePerm], rfl⟩
  | succ m ih =>
    simp only [ridgeTrace_succ_left] at htr
    cases hg : U.gluing st.1 st.2.2 with
    | none => simp [ridgeStep, hg] at htr
    | some g =>
      simp only [ridgeStep, hg, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_left'] at htr
      obtain ⟨hp1, hp2, hprev⟩ := ih (g.simplex, g.perm st.2.2, g.perm st.2.1) htr
      have hev : Even (m + 1) ↔ ¬Even m := Nat.even_add_one
      refine ⟨?_, ?_, ?_⟩
      · simp only [ridgePerm, hg, Equiv.trans_apply, hev]
        by_cases hm : Even m <;>
          simp only [hm, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hp1 hp2 ⊢ <;>
          assumption
      · simp only [ridgePerm, hg, Equiv.trans_apply, hev]
        by_cases hm : Even m <;>
          simp only [hm, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hp1 hp2 ⊢ <;>
          assumption
      · rw [ridgePerm_succ_right U m (ridgeRev st') _ ⟨st.1, g.perm.symm⟩
          (ridgeTrace_rev U htr) (U.symm' st.1 st.2.2 g hg), hprev]
        ext x; simp [ridgePerm, hg]

private theorem ridgeWalkAux_of_stop {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    {m k : ℕ} (hmk : m < k) {st st' : Fin n × Fin (d + 2) × Fin (d + 2)}
    (π : Equiv.Perm (Fin (d + 2))) (odd : Bool) (htr : U.ridgeTrace m st = some st')
    (hnone : U.gluing st'.1 st'.2.2 = none) :
    U.ridgeWalkAux k st π odd =
      (st', π.trans (U.ridgePerm m st), if Even m then odd else !odd) := by
  induction m generalizing k st π odd with
  | zero =>
    simp only [ridgeTrace, Option.some.injEq] at htr; subst htr
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hmk))
    ext <;> simp [ridgeWalkAux, hnone, ridgePerm]
  | succ m ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hmk))
    simp only [ridgeTrace_succ_left] at htr
    cases hg : U.gluing st.1 st.2.2 with
    | none => simp [ridgeStep, hg] at htr
    | some g =>
      simp only [ridgeStep, hg, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_left'] at htr
      simp only [ridgeWalkAux, hg, ridgePerm]
      rw [ih (Nat.succ_lt_succ_iff.mp hmk) (π.trans g.perm) (!odd) htr]
      have hev : Even (m + 1) ↔ ¬Even m := Nat.even_add_one
      ext <;> simp [Equiv.trans_assoc, hev]
      by_cases hm : Even m <;> simp [hm]

private theorem ridgeTrace_ne_rev {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (m : ℕ) (st : Fin n × Fin (d + 2) × Fin (d + 2)) (hne : st.2.1 ≠ st.2.2) :
    U.ridgeTrace m st ≠ some (ridgeRev st) := by
  induction m using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    rcases m with _ | _ | k
    · intro h; simp only [ridgeTrace, Option.some.injEq] at h
      exact hne (congrArg (fun p ↦ p.2.2) h).symm
    · intro h
      simp only [ridgeTrace, Option.bind_eq_some_iff, Option.some.injEq,
        exists_eq_left', ridgeStep] at h
      cases hg : U.gluing st.1 st.2.2 with
      | none => simp [hg] at h
      | some g =>
        simp only [hg, Option.some.injEq] at h
        exact U.ne_self' st.1 st.2.2 g hg
          (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    · intro h
      rw [ridgeTrace_succ_left, Option.bind_eq_some_iff] at h
      obtain ⟨st₁, hstep₁, htr_k1⟩ := h
      simp only [ridgeTrace, Option.bind_eq_some_iff] at htr_k1
      obtain ⟨st₂, htr_k, hstep₂⟩ := htr_k1
      have hrev₂ := ridgeStep_rev U hstep₂
      have hrev_rev : ridgeRev (ridgeRev st) = st := by cases st; rfl
      rw [hrev_rev] at hrev₂
      have hst₁_eq : st₁ = ridgeRev st₂ := Option.some.inj (hstep₁.symm.trans hrev₂)
      have hst₂_eq : st₂ = ridgeRev st₁ := by rw [hst₁_eq]; cases st₂; rfl
      rw [hst₂_eq] at htr_k
      have hne₁ : st₁.2.1 ≠ st₁.2.2 := by
        simp only [ridgeStep] at hstep₁
        cases hg : U.gluing st.1 st.2.2 with
        | none => simp [hg] at hstep₁
        | some g =>
          simp only [hg, Option.some.injEq] at hstep₁; subst hstep₁
          exact fun heq ↦ hne (g.perm.injective heq.symm)
      exact ih k (by omega) st₁ hne₁ htr_k

private theorem ridgeWalk_terminates {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (st₀ : Fin n × Fin (d + 2) × Fin (d + 2)) (hstart : U.gluing st₀.1 st₀.2.1 = none) :
    ∃ (m : ℕ) (st' : Fin n × Fin (d + 2) × Fin (d + 2)),
      m < Fintype.card (Fin n × Fin (d + 2) × Fin (d + 2)) + 1 ∧
      U.ridgeTrace m st₀ = some st' ∧ U.gluing st'.1 st'.2.2 = none := by
  classical
  let fuel := Fintype.card (Fin n × Fin (d + 2) × Fin (d + 2)) + 1
  have hex_nat : ∃ m : ℕ, m < fuel ∧ U.ridgeTrace m st₀ = none := by
    by_contra hall; push Not at hall
    have hsome : ∀ i : Fin fuel, ∃ x, U.ridgeTrace i.val st₀ = some x := fun i ↦
      Option.ne_none_iff_exists'.mp (hall i.val i.isLt)
    let f : Fin fuel → Fin n × Fin (d + 2) × Fin (d + 2) := fun i ↦ Classical.choose (hsome i)
    have hf : ∀ i : Fin fuel, U.ridgeTrace i.val st₀ = some (f i) :=
      fun i ↦ Classical.choose_spec (hsome i)
    obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [fuel])
    have hloop : ∀ {a b : Fin fuel}, a.val < b.val → f a = f b → False := by
      intro a b hab hfab
      let c := b.val - a.val - 1
      have hb_eq : b.val = (c + 1) + a.val := by omega
      have htb := hf b
      rw [hb_eq, ridgeTrace_add, Option.bind_eq_some_iff] at htb
      obtain ⟨st₁, htc, hta⟩ := htb
      rw [ridgeTrace_inj U hta (hfab ▸ hf a)] at htc
      have hrev := ridgeTrace_rev U htc; rw [ridgeTrace_succ_left] at hrev
      cases hstep : U.ridgeStep (ridgeRev st₀) with
      | none => simp [hstep] at hrev
      | some _ => simp [ridgeStep, ridgeRev, hstart] at hstep
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hloop hlt hfij
    · exact hij_ne (Fin.ext heq)
    · exact hloop hgt hfij.symm
  have hm₀_spec := Nat.find_spec hex_nat
  generalize hm₀_def : Nat.find hex_nat = m₀ at hm₀_spec
  cases m₀ with
  | zero => simp [ridgeTrace] at hm₀_spec
  | succ m =>
    have hm_not : ¬ (m < fuel ∧ U.ridgeTrace m st₀ = none) :=
      Nat.find_min hex_nat (hm₀_def ▸ Nat.lt_succ_self m)
    obtain ⟨st', hst'⟩ := Option.ne_none_iff_exists'.mp (fun h ↦ hm_not ⟨by omega, h⟩)
    refine ⟨m, st', by omega, hst', ?_⟩
    have hsucc := hm₀_spec.2; simp only [ridgeTrace, hst'] at hsucc
    cases hg : U.gluing st'.1 st'.2.2 with
    | none => rfl
    | some g => simp [ridgeStep, hg] at hsucc

private theorem ridgeWalk_boundary_spec {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (st₀ : Fin n × Fin (d + 2) × Fin (d + 2)) (hstart : U.gluing st₀.1 st₀.2.1 = none)
    (hne_init : st₀.2.1 ≠ st₀.2.2) :
    let fuel := Fintype.card (Fin n × Fin (d + 2) × Fin (d + 2)) + 1
    let res := U.ridgeWalkAux fuel st₀ 1 false
    U.gluing res.1.1 res.1.2.2 = none ∧
    res.2.1 (if res.2.2 then st₀.2.2 else st₀.2.1) = res.1.2.1 ∧
    res.2.1 (if res.2.2 then st₀.2.1 else st₀.2.2) = res.1.2.2 ∧
    res.1.2.1 ≠ res.1.2.2 ∧ res.1 ≠ ridgeRev st₀ ∧
    U.ridgeWalkAux fuel (ridgeRev res.1) 1 false = (ridgeRev st₀, res.2.1.symm, res.2.2) := by
  intro fuel res
  obtain ⟨m, st', hm_lt, htr, hnone⟩ := ridgeWalk_terminates U st₀ hstart
  obtain ⟨hp1, hp2, hprev⟩ := ridgePerm_spec U m st₀ st' htr
  have hwalk := ridgeWalkAux_of_stop U hm_lt (1 : Equiv.Perm (Fin (d + 2))) false htr hnone
  have hrev_walk := ridgeWalkAux_of_stop U hm_lt (1 : Equiv.Perm (Fin (d + 2))) false
    (ridgeTrace_rev U htr) hstart
  have hres : res = (st', U.ridgePerm m st₀, if Even m then false else true) := by
    ext <;> simp [res, fuel, hwalk]
  have hres1 : res.1 = st' := congrArg Prod.fst hres
  have hres21 : res.2.1 = U.ridgePerm m st₀ := congrArg (fun p ↦ p.2.1) hres
  have hres22 : res.2.2 = if Even m then false else true := congrArg (fun p ↦ p.2.2) hres
  have hne_end : st'.2.1 ≠ st'.2.2 := by
    rw [← hp1, ← hp2]; intro h
    have hinj := (U.ridgePerm m st₀).injective h
    by_cases hm : Even m
    · simp only [hm, ↓reduceIte] at hinj; exact hne_init hinj
    · simp only [hm, ↓reduceIte] at hinj; exact hne_init hinj.symm
  have hne_rev : st' ≠ ridgeRev st₀ := fun h ↦ ridgeTrace_ne_rev U m st₀ hne_init (h ▸ htr)
  refine ⟨by simpa [hres1] using hnone, ?_, ?_, by simpa [hres1] using hne_end,
    by simpa [hres1] using hne_rev,
    by rw [hres1, hres21, hres22, hrev_walk, hprev]; ext <;> simp⟩
  · rw [hres1, hres21, hres22]
    by_cases hm : Even m <;> simp only [hm, ↓reduceIte] at hp1 ⊢ <;> exact hp1
  · rw [hres1, hres21, hres22]
    by_cases hm : Even m <;> simp only [hm, ↓reduceIte] at hp2 ⊢ <;> exact hp2

/-- Target-side permutation closing a lateral cone gluing according to walk-length parity. -/
def coneTargetPerm {n d : ℕ} (st' : Fin n × Fin (d + 2) × Fin (d + 2)) (odd : Bool) :
    Equiv.Perm (Fin (d + 2)) :=
  if odd then Equiv.swap 0 st'.2.2
  else (Equiv.swap st'.2.1 st'.2.2).trans (Equiv.swap 0 st'.2.2)

/-- Facet-gluing rule on original simplices `Sum.inl s` in `U.boundaryConeOff`. -/
noncomputable def coneInlGluing {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (s : Fin n) (f : Fin (d + 2)) :
    Option (FacetGluing (n + U.realBoundary.card) (d + 1)) :=
  match hg : U.gluing s f with
  | some g => some ⟨coneEquiv U (Sum.inl g.simplex), g.perm⟩
  | none =>
    some ⟨coneEquiv U (Sum.inr ⟨(s, f), U.mem_realBoundary_iff.mpr hg⟩), Equiv.swap 0 f⟩

private theorem coneInlGluing_of_some {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    {s : Fin n} {f : Fin (d + 2)} {g : FacetGluing n (d + 1)} (h : U.gluing s f = some g) :
    coneInlGluing U s f = some ⟨coneEquiv U (Sum.inl g.simplex), g.perm⟩ := by
  dsimp [coneInlGluing]; split <;> simp_all

private theorem coneInlGluing_of_none {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    {s : Fin n} {f : Fin (d + 2)} (h : U.gluing s f = none) :
    coneInlGluing U s f =
      some ⟨coneEquiv U (Sum.inr ⟨(s, f), U.mem_realBoundary_iff.mpr h⟩), Equiv.swap 0 f⟩ := by
  dsimp [coneInlGluing]; split <;> simp_all

/-- Raw facet-gluing table for `U.boundaryConeOff`. -/
noncomputable def coneGluingRaw {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (x : ConePiece U) (f : Fin (d + 2)) :
    Option (FacetGluing (n + U.realBoundary.card) (d + 1)) :=
  match x with
  | Sum.inl s => coneInlGluing U s f
  | Sum.inr ⟨⟨s, f₀⟩, hb⟩ =>
    Fin.cases
      (some ⟨coneEquiv U (Sum.inl s), Equiv.swap 0 f₀⟩)
      (fun r ↦
        let v₀ := Equiv.swap 0 f₀ r.succ
        let fuel := Fintype.card (Fin n × Fin (d + 2) × Fin (d + 2)) + 1
        let res := U.ridgeWalkAux fuel (s, f₀, v₀) 1 false
        let perm := ((Equiv.swap 0 f₀).trans res.2.1).trans (coneTargetPerm res.1 res.2.2)
        if hb' : (res.1.1, res.1.2.2) ∈ U.realBoundary then
          some ⟨coneEquiv U (Sum.inr ⟨(res.1.1, res.1.2.2), hb'⟩), perm⟩
        else
          some ⟨coneEquiv U (Sum.inr ⟨(s, f₀), hb⟩), 1⟩)
      f

private theorem perm_conj_swap {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a b x : α) :
    π.symm (Equiv.swap (π a) (π b) x) = Equiv.swap a b (π.symm x) := by
  apply π.injective
  simp only [Equiv.apply_symm_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]; split_ifs <;> simp

private theorem coneGluingRaw_symm {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (x : ConePiece U) (f₁ : Fin (d + 2))
    (g : FacetGluing (n + U.realBoundary.card) (d + 1))
    (hg : coneGluingRaw U x f₁ = some g) :
    coneGluingRaw U ((coneEquiv U).symm g.simplex) (g.perm f₁) =
      some ⟨coneEquiv U x, g.perm.symm⟩ := by
  cases x with
  | inl s =>
    dsimp [coneGluingRaw] at hg
    cases hU : U.gluing s f₁ with
    | some g₀ =>
      rw [coneInlGluing_of_some U hU, Option.some.injEq] at hg; subst hg
      simp [coneGluingRaw, coneInlGluing_of_some U (U.symm' s f₁ g₀ hU)]
    | none =>
      rw [coneInlGluing_of_none U hU, Option.some.injEq] at hg; subst hg; simp [coneGluingRaw]
  | inr b =>
    rcases b with ⟨⟨s, f₀⟩, hb⟩
    induction f₁ using Fin.cases with
    | zero =>
      simp only [coneGluingRaw, Fin.cases_zero, Option.some.injEq] at hg; subst hg
      simp [coneGluingRaw, coneInlGluing_of_none U (U.mem_realBoundary_iff.mp hb)]
    | succ r =>
      simp only [coneGluingRaw, Fin.cases_succ] at hg
      have hstart : U.gluing s f₀ = none := U.mem_realBoundary_iff.mp hb
      have hne_init : f₀ ≠ Equiv.swap 0 f₀ r.succ := fun h ↦ Fin.succ_ne_zero r
        ((Equiv.swap 0 f₀).injective ((Equiv.swap_apply_left 0 f₀).trans h)).symm
      obtain ⟨hnone', hp1, hp2, hne_end, _, hrev_walk⟩ :=
        ridgeWalk_boundary_spec U (s, f₀, Equiv.swap 0 f₀ r.succ) hstart hne_init
      dsimp at hg hnone' hp1 hp2 hne_end hrev_walk
      set fuel := Fintype.card (Fin n × Fin (d + 2) × Fin (d + 2)) + 1
      set res := U.ridgeWalkAux fuel (s, f₀, Equiv.swap 0 f₀ r.succ) 1 false
      have hb' : (res.1.1, res.1.2.2) ∈ U.realBoundary := U.mem_realBoundary_iff.mpr hnone'
      simp only [hb', ↓reduceDIte, Option.some.injEq] at hg; subst hg
      have hne0 : Equiv.swap 0 res.1.2.2 res.1.2.1 ≠ 0 := fun h ↦ hne_end
        ((Equiv.swap 0 res.1.2.2).injective (h.trans (Equiv.swap_apply_right 0 res.1.2.2).symm))
      obtain ⟨r', hr'⟩ := Fin.exists_succ_eq_of_ne_zero hne0
      have hperm_val : (((Equiv.swap 0 f₀).trans res.2.1).trans
          (coneTargetPerm res.1 res.2.2)) r.succ = r'.succ := by
        simp only [Equiv.trans_apply]
        cases hodd : res.2.2
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hp2
          simp only [coneTargetPerm, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
          rw [hp2, Equiv.swap_apply_right, ← hr']
        · simp only [hodd, ↓reduceIte] at hp1
          simp only [coneTargetPerm, ↓reduceIte]; rw [hp1, ← hr']
      have hrev_simp :
          U.ridgeWalkAux fuel (res.1.1, res.1.2.2, Equiv.swap 0 res.1.2.2 r'.succ) 1 false =
            ((s, Equiv.swap 0 f₀ r.succ, f₀), res.2.1.symm, res.2.2) := by
        rw [hr', Equiv.swap_apply_self]; simpa [ridgeRev, res, fuel] using hrev_walk
      simp only [Equiv.symm_apply_apply]; rw [hperm_val]
      simp only [coneGluingRaw, Fin.cases_succ]; rw [hrev_simp]
      simp only [hb, ↓reduceDIte, Option.some.injEq, FacetGluing.mk.injEq, true_and]
      ext y
      cases hodd : res.2.2
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hp1 hp2
        simp only [coneTargetPerm, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
          Equiv.symm_trans_apply, Equiv.symm_swap]
        have hconj : res.2.1.symm (Equiv.swap res.1.2.1 res.1.2.2 (Equiv.swap 0 res.1.2.2 y)) =
            Equiv.swap f₀ (Equiv.swap 0 f₀ r.succ) (res.2.1.symm (Equiv.swap 0 res.1.2.2 y)) := by
          rw [← hp1, ← hp2]
          exact perm_conj_swap res.2.1 f₀ (Equiv.swap 0 f₀ r.succ)
            (Equiv.swap 0 (res.2.1 (Equiv.swap 0 f₀ r.succ)) y)
        rw [hconj, Equiv.swap_comm f₀ (Equiv.swap 0 f₀ r.succ)]
      · simp only [coneTargetPerm, ↓reduceIte, Equiv.trans_apply, Equiv.symm_trans_apply,
          Equiv.symm_swap]

private theorem coneGluingRaw_ne_self {n d : ℕ} (U : GeneralisedTriangulation n (d + 1))
    (x : ConePiece U) (f₁ : Fin (d + 2))
    (g : FacetGluing (n + U.realBoundary.card) (d + 1))
    (hg : coneGluingRaw U x f₁ = some g) :
    (g.simplex, g.perm f₁) ≠ (coneEquiv U x, f₁) := by
  cases x with
  | inl s =>
    dsimp [coneGluingRaw] at hg
    cases hU : U.gluing s f₁ with
    | some g₀ =>
      rw [coneInlGluing_of_some U hU, Option.some.injEq] at hg; subst hg; intro heq
      have hs := Sum.inl.inj ((coneEquiv U).injective (Prod.mk.inj heq).1)
      exact U.ne_self' s f₁ g₀ hU (Prod.ext hs (Prod.mk.inj heq).2)
    | none =>
      rw [coneInlGluing_of_none U hU, Option.some.injEq] at hg; subst hg; intro heq
      cases (coneEquiv U).injective (Prod.mk.inj heq).1
  | inr b =>
    rcases b with ⟨⟨s, f₀⟩, hb⟩
    induction f₁ using Fin.cases with
    | zero =>
      simp only [coneGluingRaw, Fin.cases_zero, Option.some.injEq] at hg; subst hg; intro heq
      cases (coneEquiv U).injective (Prod.mk.inj heq).1
    | succ r =>
      simp only [coneGluingRaw, Fin.cases_succ] at hg
      have hstart : U.gluing s f₀ = none := U.mem_realBoundary_iff.mp hb
      have hne_init : f₀ ≠ Equiv.swap 0 f₀ r.succ := fun h ↦ Fin.succ_ne_zero r
        ((Equiv.swap 0 f₀).injective ((Equiv.swap_apply_left 0 f₀).trans h)).symm
      obtain ⟨hnone', hp1, hp2, _, hne_rev, _⟩ :=
        ridgeWalk_boundary_spec U (s, f₀, Equiv.swap 0 f₀ r.succ) hstart hne_init
      dsimp at hg hnone' hp1 hp2 hne_rev
      set fuel := Fintype.card (Fin n × Fin (d + 2) × Fin (d + 2)) + 1
      set res := U.ridgeWalkAux fuel (s, f₀, Equiv.swap 0 f₀ r.succ) 1 false
      have hb' : (res.1.1, res.1.2.2) ∈ U.realBoundary := U.mem_realBoundary_iff.mpr hnone'
      simp only [hb', ↓reduceDIte, Option.some.injEq] at hg; subst hg; intro heq
      have hsub := Subtype.ext_iff.mp (Sum.inr.inj ((coneEquiv U).injective (Prod.mk.inj heq).1))
      have hs_eq : res.1.1 = s := (Prod.mk.inj hsub).1
      have hf2_eq : res.1.2.2 = f₀ := (Prod.mk.inj hsub).2
      have hfacet := (Prod.mk.inj heq).2
      dsimp only at hfacet; simp only [Equiv.trans_apply] at hfacet
      have hf1_eq : res.1.2.1 = Equiv.swap 0 f₀ r.succ := by
        cases hodd : res.2.2
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hp2
          simp only [coneTargetPerm, hodd, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply]
            at hfacet
          rw [hp2, Equiv.swap_apply_right, hf2_eq] at hfacet
          simpa using congrArg (Equiv.swap 0 f₀) hfacet
        · simp only [hodd, ↓reduceIte] at hp1
          simp only [coneTargetPerm, hodd, ↓reduceIte] at hfacet
          rw [hp1] at hfacet
          have h0 := congrArg (Equiv.swap 0 res.1.2.2) hfacet
          simp only [Equiv.swap_apply_self] at h0; rw [hf2_eq] at h0; exact h0
      exact hne_rev (Prod.ext hs_eq (Prod.ext hf1_eq hf2_eq))

/-- Boundary cone-off `cone(U)` of a generalised `(d + 1)`-dimensional triangulation `U`,
adjoining `U.realBoundary.card` cone simplices so that every boundary facet is closed. -/
noncomputable def boundaryConeOff {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) :
    GeneralisedTriangulation (n + U.realBoundary.card) (d + 1) where
  gluing idx f := coneGluingRaw U ((coneEquiv U).symm idx) f
  symm' s₁ f₁ g hg := by simpa using coneGluingRaw_symm U ((coneEquiv U).symm s₁) f₁ g hg
  ne_self' s₁ f₁ g hg := by simpa using coneGluingRaw_ne_self U ((coneEquiv U).symm s₁) f₁ g hg

/-- The boundary cone-off `U.boundaryConeOff` is facet-closed (`∂_real cone(U) = ∅`). -/
theorem isFacetClosed_boundaryConeOff {n d : ℕ} (U : GeneralisedTriangulation n (d + 1)) :
    U.boundaryConeOff.IsFacetClosed := by
  rw [isFacetClosed_iff]
  intro idx f
  dsimp [boundaryConeOff, coneGluingRaw]
  cases (coneEquiv U).symm idx with
  | inl s =>
    cases hU : U.gluing s f with
    | some g => simp [coneInlGluing_of_some U hU]
    | none => simp [coneInlGluing_of_none U hU]
  | inr b =>
    induction f using Fin.cases with
    | zero => simp
    | succ r =>
      dsimp
      split_ifs <;> simp

end BoundaryConeOff

end GeneralisedTriangulation

end LowDimTopology
