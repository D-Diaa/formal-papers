module

public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.Smoothing
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Rat.Cast.Order
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Rev

/-!
# Uniform Edge Subdivision and Rational Metric Divisors on Dual Graphs

This module develops uniform $d$-fold edge subdivision `G.subdivide d` (`d : ℕ+`) of a dual graph
`G : TauCeti.DualGraph ι` together with its combinatorial invariants, divisor extension, piecewise
linear potential interpolation, subdivision composition, and the rational metric divisor group
$\mathrm{Div}(\Gamma_{\mathbb{Q}})$ with its principal submodule
$\mathrm{Prin}(\Gamma_{\mathbb{Q}})$.

For `d : ℕ+`, `G.subdivide d` inserts $d - 1$ rational bridge vertices of genus $0$ along every
edge of `G`, preserving vertex valences on original vertices, the first Betti number, and the
arithmetic genus, while removing all self-loops as soon as $d \ge 2$. Extension by zero
`G.subdivideExtend d` preserves divisor degree, effectivity, the unmarked canonical divisor, and
principal divisors (via piecewise linear interpolation `G.subdivideInterp d`). Iterated
subdivision satisfies `(G.subdivide m).subdivide n ≅ G.subdivide (m * n)` via `G.subdivideCompIso`,
yielding a directed system embedding into `MetricPoint G` and `MetricDivisor G` whose union of
principal submodules forms the rational metric principal submodule `G.metricPrinSubmodule`.

## Main declarations

* `TauCeti.DualGraph.subdivide`, `TauCeti.DualGraph.valence_subdivide_inl`,
  `TauCeti.DualGraph.valence_subdivide_inr`, `TauCeti.DualGraph.firstBetti_subdivide`,
  `TauCeti.DualGraph.arithmeticGenus_subdivide`,
  `TauCeti.DualGraph.halfEdgeLink_subdivide_self_eq_zero`,
  `TauCeti.DualGraph.subdivideOneIso`: uniform $d$-fold edge subdivision, invariant preservation,
  self-loop elimination for $d \ge 2$, and the $d = 1$ isomorphism.
* `TauCeti.DualGraph.subdivideExtend`, `TauCeti.DualGraph.subdivideExtend_canonicalDivisor`,
  `TauCeti.DualGraph.subdivideInterp`, `TauCeti.DualGraph.prinDiv_subdivideInterp`,
  `TauCeti.DualGraph.subdivideExtend_mem_prinSubmodule`,
  `TauCeti.DualGraph.LinearlyEquiv.subdivideExtend`: divisor extension by zero, canonical divisor
  compatibility, piecewise linear potential interpolation, and principal divisor preservation.
* `TauCeti.DualGraph.Iso.prinDiv_comp_symm`,
  `TauCeti.DualGraph.Iso.comp_symm_mem_prinSubmodule`,
  `TauCeti.DualGraph.subdivideCompIso`: transport of chip-firing along graph isomorphisms and the
  canonical composition isomorphism `((G.subdivide m).subdivide n).Iso (G.subdivide (m * n))`.
* `TauCeti.DualGraph.MetricPoint`, `TauCeti.DualGraph.MetricDivisor`,
  `TauCeti.DualGraph.metricDivDeg`, `TauCeti.DualGraph.metricPointEmbed`,
  `TauCeti.DualGraph.metricDivisorOfSubdivide`,
  `TauCeti.DualGraph.exists_subdivide_of_metricDivisor`,
  `TauCeti.DualGraph.metricDivisorOfSubdivide_mul_comp`,
  `TauCeti.DualGraph.metricPrinSubmodule`, `TauCeti.DualGraph.mem_metricPrinSubmodule_iff`:
  rational metric graph $\Gamma_{\mathbb{Q}}$, finitely supported metric divisors, subdivision
  realization, refinement compatibility, and the rational metric principal submodule.
* `TauCeti.DualGraph.twoVertexLoopGraph`: nontrivial two-vertex self-loop witness and `cycle 3`
  subdivision and metric principal-divisor witnesses.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset

universe u u' v

/-! ### Uniform $d$-fold edge subdivision -/

section Subdivide

variable {ι : Type v} (G : DualGraph.{u, v} ι)

private def subdivideVertex (d : ℕ+) (e : G.Edge) (j : ℕ) :
    G.Vertex ⊕ (G.Edge × Fin ((d : ℕ) - 1)) :=
  if h0 : j = 0 then Sum.inl (G.endpoint e 0)
  else if hlt : j < (d : ℕ) then Sum.inr (e, ⟨j - 1, by omega⟩)
  else Sum.inl (G.endpoint e 1)

private def subdivideEndpoint (d : ℕ+) (p : G.Edge × Fin d) (i : Fin 2) :
    G.Vertex ⊕ (G.Edge × Fin ((d : ℕ) - 1)) :=
  if i = 0 then
    if hk : p.2.val = 0 then Sum.inl (G.endpoint p.1 0)
    else Sum.inr (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
  else
    if hk : p.2.val + 1 < (d : ℕ) then Sum.inr (p.1, ⟨p.2.val, by omega⟩)
    else Sum.inl (G.endpoint p.1 1)

private lemma subdivideEndpoint_zero_eq_subdivideVertex (d : ℕ+) (e : G.Edge) (k : Fin d) :
    G.subdivideEndpoint d (e, k) 0 = G.subdivideVertex d e k.val := by
  simp only [subdivideEndpoint, subdivideVertex, ↓reduceIte]
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp [h0, k.isLt]

private lemma subdivideEndpoint_one_eq_subdivideVertex (d : ℕ+) (e : G.Edge) (k : Fin d) :
    G.subdivideEndpoint d (e, k) 1 = G.subdivideVertex d e (k.val + 1) := by
  simp only [subdivideEndpoint, subdivideVertex, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceDIte, Nat.add_sub_cancel]

private theorem subdivide_connected (d : ℕ+) :
    ∀ u w : G.Vertex ⊕ (G.Edge × Fin ((d : ℕ) - 1)),
      Relation.ReflTransGen
        (fun a b ↦ ∃ p : G.Edge × Fin d,
          (G.subdivideEndpoint d p 0 = a ∧ G.subdivideEndpoint d p 1 = b) ∨
          (G.subdivideEndpoint d p 0 = b ∧ G.subdivideEndpoint d p 1 = a)) u w := by
  let R : (G.Vertex ⊕ (G.Edge × Fin ((d : ℕ) - 1))) →
      (G.Vertex ⊕ (G.Edge × Fin ((d : ℕ) - 1))) → Prop :=
    fun a b ↦ ∃ p : G.Edge × Fin d,
      (G.subdivideEndpoint d p 0 = a ∧ G.subdivideEndpoint d p 1 = b) ∨
      (G.subdivideEndpoint d p 0 = b ∧ G.subdivideEndpoint d p 1 = a)
  have hRT_symm : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with ⟨p, hp⟩
      exact Relation.ReflTransGen.head ⟨p, hp.symm⟩ ih
  have hreach_seg : ∀ (e : G.Edge) (j : ℕ), j ≤ (d : ℕ) →
      Relation.ReflTransGen R (Sum.inl (G.endpoint e 0)) (G.subdivideVertex d e j) := by
    intro e j
    induction j with
    | zero => intro _; simp only [subdivideVertex, ↓reduceDIte]; exact .refl
    | succ j ih =>
      intro hj
      exact (ih (by omega)).tail ⟨(e, ⟨j, by omega⟩), .inl
        ⟨G.subdivideEndpoint_zero_eq_subdivideVertex d e ⟨j, by omega⟩,
         G.subdivideEndpoint_one_eq_subdivideVertex d e ⟨j, by omega⟩⟩⟩
  have hreach_edge : ∀ e : G.Edge,
      Relation.ReflTransGen R (Sum.inl (G.endpoint e 0)) (Sum.inl (G.endpoint e 1)) := fun e ↦ by
    have h := hreach_seg e (d : ℕ) le_rfl
    have hne : (d : ℕ) ≠ 0 := d.ne_zero
    simpa only [subdivideVertex, hne, ↓reduceDIte, lt_self_iff_false] using h
  have hreach_inl : ∀ v w : G.Vertex, Relation.ReflTransGen R (Sum.inl v) (Sum.inl w) := by
    intro v w
    induction G.connected v w with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih.trans (hreach_edge e)
      · exact ih.trans (hRT_symm (hreach_edge e))
  have hreach_any : ∀ u, ∃ v : G.Vertex, Relation.ReflTransGen R (Sum.inl v) u := by
    rintro (v | ⟨e, k⟩)
    · exact ⟨v, .refl⟩
    · refine ⟨G.endpoint e 0, ?_⟩
      have hk : k.val + 1 < (d : ℕ) := by have := k.isLt; omega
      simpa only [subdivideVertex, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        hk, Nat.add_sub_cancel] using hreach_seg e (k.val + 1) (by omega)
  intro u w
  obtain ⟨v₁, hv₁⟩ := hreach_any u
  obtain ⟨v₂, hv₂⟩ := hreach_any w
  exact (hRT_symm hv₁).trans ((hreach_inl v₁ v₂).trans hv₂)

/-- Uniform $d$-fold edge subdivision of a dual graph `G` (`d : ℕ+`): each edge `e` of `G` is
subdivided into a path of `d` edges with `d - 1` new genus-`0` interior vertices, preserving all
original vertex genera and markings. -/
abbrev subdivide (d : ℕ+) : DualGraph.{u, v} ι where
  Vertex := G.Vertex ⊕ (G.Edge × Fin ((d : ℕ) - 1))
  Edge := G.Edge × Fin d
  endpoint p i :=
    if i = 0 then
      if hk : p.2.val = 0 then Sum.inl (G.endpoint p.1 0)
      else Sum.inr (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
    else
      if hk : p.2.val + 1 < (d : ℕ) then Sum.inr (p.1, ⟨p.2.val, by omega⟩)
      else Sum.inl (G.endpoint p.1 1)
  genus := Sum.elim G.genus (fun _ ↦ 0)
  marking a := Sum.inl (G.marking a)
  connected := by exact G.subdivide_connected d

/-- Endpoint `0` of segment `(e, k)` in `G.subdivide d`. -/
@[simp]
lemma endpoint_subdivide_zero (d : ℕ+) (e : G.Edge) (k : Fin d) :
    (G.subdivide d).endpoint (e, k) 0 =
      if hk : k.val = 0 then Sum.inl (G.endpoint e 0)
      else Sum.inr (e, ⟨k.val - 1, by have := k.isLt; omega⟩) := rfl

/-- Endpoint `1` of segment `(e, k)` in `G.subdivide d`. -/
@[simp]
lemma endpoint_subdivide_one (d : ℕ+) (e : G.Edge) (k : Fin d) :
    (G.subdivide d).endpoint (e, k) 1 =
      if hk : k.val + 1 < (d : ℕ) then Sum.inr (e, ⟨k.val, by omega⟩)
      else Sum.inl (G.endpoint e 1) := rfl

/-- Original vertices retain their genus under `G.subdivide d`. -/
@[simp]
lemma genus_subdivide_inl (d : ℕ+) (v : G.Vertex) :
    (G.subdivide d).genus (.inl v) = G.genus v := rfl

/-- Newly inserted subdivision vertices have genus `0`. -/
@[simp]
lemma genus_subdivide_inr (d : ℕ+) (p : G.Edge × Fin ((d : ℕ) - 1)) :
    (G.subdivide d).genus (.inr p) = 0 := rfl

/-- Markings remain on the corresponding original vertices under `G.subdivide d`. -/
@[simp]
lemma marking_subdivide (d : ℕ+) (a : ι) :
    (G.subdivide d).marking a = .inl (G.marking a) := rfl

/-- Vertex count of the $d$-fold subdivision: $|V(G)| + |E(G)| \cdot (d - 1)$. -/
lemma card_vertex_subdivide (d : ℕ+) :
    Fintype.card (G.subdivide d).Vertex =
      Fintype.card G.Vertex + Fintype.card G.Edge * ((d : ℕ) - 1) := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-- Edge count of the $d$-fold subdivision: $|E(G)| \cdot d$. -/
lemma card_edge_subdivide (d : ℕ+) :
    Fintype.card (G.subdivide d).Edge = Fintype.card G.Edge * (d : ℕ) := by
  simp [Fintype.card_prod]

private lemma filter_halfEdge_subdivide_inr (d : ℕ+) (e : G.Edge) (k : Fin ((d : ℕ) - 1)) :
    univ.filter (fun h : (G.subdivide d).Edge × Fin 2 ↦
        (G.subdivide d).endpoint h.1 h.2 = .inr (e, k)) =
      {((e, ⟨k.val, by have := k.isLt; omega⟩), 1),
        ((e, ⟨k.val + 1, by have := k.isLt; omega⟩), 0)} := by
  have hk_lt : k.val + 1 < (d : ℕ) := by have := k.isLt; omega
  ext ⟨⟨e', m⟩, i⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, Fin.ext_iff]
  fin_cases i
  · change (G.subdivide d).endpoint (e', m) 0 = .inr (e, k) ↔ _
    rw [endpoint_subdivide_zero]
    simp only [Fin.val_zero, Fin.val_one, zero_ne_one, and_false, false_or, and_true]
    by_cases hm : m.val = 0
    · rw [dite_eq_left hm]; simp only [reduceCtorEq, false_iff, not_and]; intro _; omega
    · rw [dite_eq_right hm]; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨fun ⟨he, hval⟩ ↦ ⟨he, by omega⟩, fun ⟨he, hval⟩ ↦ ⟨he, by omega⟩⟩
  · change (G.subdivide d).endpoint (e', m) 1 = .inr (e, k) ↔ _
    rw [endpoint_subdivide_one]
    simp only [Fin.val_one, Fin.val_zero, one_ne_zero, and_false, or_false, and_true]
    by_cases hm : m.val + 1 < (d : ℕ)
    · rw [dite_eq_left hm]; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    · rw [dite_eq_right hm]; simp only [reduceCtorEq, false_iff, not_and]; intro _ hval; omega

/-- Every original vertex retains its exact valence under $d$-fold edge subdivision. -/
@[simp]
theorem valence_subdivide_inl (d : ℕ+) (v : G.Vertex) :
    (G.subdivide d).valence (.inl v) = G.valence v := by
  rw [valence_eq_sum, valence_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [card_filter, Fin.sum_univ_two, Fin.isValue, sum_add_distrib]
  have h0 : (∑ k : Fin d, if (G.subdivide d).endpoint (e, k) 0 = Sum.inl v then 1 else 0) =
      if G.endpoint e 0 = v then 1 else 0 := by
    rw [sum_eq_single (⟨0, d.pos⟩ : Fin d)
      (fun k _ hk ↦ by rw [endpoint_subdivide_zero, dite_eq_right (fun h ↦ hk (Fin.ext h))]; simp)
      (fun h ↦ False.elim (h (mem_univ _))), endpoint_subdivide_zero]
    simp
  have h1 : (∑ k : Fin d, if (G.subdivide d).endpoint (e, k) 1 = Sum.inl v then 1 else 0) =
      if G.endpoint e 1 = v then 1 else 0 := by
    have hd : 1 ≤ (d : ℕ) := d.pos
    rw [sum_eq_single (⟨(d : ℕ) - 1, by omega⟩ : Fin d)
      (fun k _ hk ↦ by
        rw [endpoint_subdivide_one, dite_eq_left (by
          have := k.isLt; have hne : k.val ≠ (d : ℕ) - 1 := fun h ↦ hk (Fin.ext h); omega)]
        simp)
      (fun h ↦ False.elim (h (mem_univ _))), endpoint_subdivide_one,
      dite_eq_right (by omega : ¬ ((d : ℕ) - 1 + 1 < (d : ℕ)))]
    simp
  exact congrArg₂ (· + ·) h0 h1

/-- Every newly inserted interior subdivision vertex has valence `2`. -/
@[simp]
theorem valence_subdivide_inr (d : ℕ+) (e : G.Edge) (k : Fin ((d : ℕ) - 1)) :
    (G.subdivide d).valence (.inr (e, k)) = 2 := by
  rw [valence_def, G.filter_halfEdge_subdivide_inr d e k, card_pair]; simp

/-- Uniform $d$-fold edge subdivision preserves the first Betti number. -/
@[simp]
theorem firstBetti_subdivide (d : ℕ+) : (G.subdivide d).firstBetti = G.firstBetti := by
  have h1 := (G.subdivide d).firstBetti_add_card_vertex
  have h2 := G.firstBetti_add_card_vertex
  rw [G.card_vertex_subdivide d, G.card_edge_subdivide d] at h1
  have hmul : Fintype.card G.Edge * (d : ℕ) =
      Fintype.card G.Edge * ((d : ℕ) - 1) + Fintype.card G.Edge := by
    calc Fintype.card G.Edge * (d : ℕ)
        = Fintype.card G.Edge * (((d : ℕ) - 1) + 1) := by rw [Nat.sub_add_cancel d.pos]
      _ = Fintype.card G.Edge * ((d : ℕ) - 1) + Fintype.card G.Edge := by ring
  omega

/-- Uniform $d$-fold edge subdivision preserves the arithmetic genus. -/
@[simp]
theorem arithmeticGenus_subdivide (d : ℕ+) :
    (G.subdivide d).arithmeticGenus = G.arithmeticGenus := by
  rw [arithmeticGenus_def, arithmeticGenus_def, G.firstBetti_subdivide d, Fintype.sum_sum_type]
  simp

/-- Any uniform subdivision with $d \ge 2$ eliminates all self-loops. -/
theorem halfEdgeLink_subdivide_self_eq_zero {d : ℕ+} (hd : 2 ≤ (d : ℕ))
    (u : (G.subdivide d).Vertex) : (G.subdivide d).halfEdgeLink u u = 0 := by
  rw [halfEdgeLink_self_eq_zero_iff]
  rintro ⟨e, k⟩ h0 h1
  rw [endpoint_subdivide_zero] at h0; rw [endpoint_subdivide_one] at h1
  have h := h0.trans h1.symm
  by_cases hk0 : k.val = 0
  · rw [dite_eq_left hk0, dite_eq_left (by omega : k.val + 1 < (d : ℕ))] at h
    exact absurd h (by simp)
  · rw [dite_eq_right hk0] at h
    by_cases hk1 : k.val + 1 < (d : ℕ)
    · rw [dite_eq_left hk1] at h; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h; omega
    · rw [dite_eq_right hk1] at h; exact absurd h (by simp)

/-- Subdividing each edge into `1` segment recovers `G` up to canonical isomorphism. -/
def subdivideOneIso : (G.subdivide 1).Iso G where
  vertexEquiv :=
    { toFun := Sum.elim id (fun p ↦ Fin.elim0 p.2)
      invFun := Sum.inl
      left_inv := fun u ↦ by cases u with | inl _ => rfl | inr p => exact Fin.elim0 p.2
      right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun := Prod.fst
      invFun := fun e ↦ (e, ⟨0, by decide⟩)
      left_inv := fun ⟨_, k⟩ ↦ Prod.ext rfl (Fin.ext (by
        change 0 = k.val; have := k.isLt; simp only [PNat.val_ofNat] at this; omega))
      right_inv := fun _ ↦ rfl }
  ends_edgeEquiv := fun ⟨e, k⟩ ↦ by
    have hk : k.val = 0 := by have := k.isLt; simp only [PNat.val_ofNat] at this; omega
    have hk1 : ¬ (k.val + 1 < ((1 : ℕ+) : ℕ)) := by simp [hk]
    rw [ends_def, ends_def, Sym2.map_mk]
    change s(G.endpoint e 0, G.endpoint e 1) =
      s(Sum.elim id (fun p : G.Edge × Fin ((1 : ℕ+) - 1 : ℕ) ↦ Fin.elim0 p.2)
          ((G.subdivide 1).endpoint (e, k) 0),
        Sum.elim id (fun p : G.Edge × Fin ((1 : ℕ+) - 1 : ℕ) ↦ Fin.elim0 p.2)
          ((G.subdivide 1).endpoint (e, k) 1))
    rw [endpoint_subdivide_zero, endpoint_subdivide_one, dite_eq_left hk, dite_eq_right hk1]; rfl
  genus_vertexEquiv := fun u ↦ by cases u with | inl _ => rfl | inr p => exact Fin.elim0 p.2
  vertexEquiv_marking := fun _ ↦ rfl

/-- On original vertices, `G.subdivideOneIso.vertexEquiv` is the identity. -/
@[grind =]
lemma subdivideOneIso_vertexEquiv_inl (v : G.Vertex) :
    G.subdivideOneIso.vertexEquiv (.inl v) = v := rfl

/-- The inverse of `G.subdivideOneIso.vertexEquiv` is `Sum.inl`. -/
@[grind =]
lemma subdivideOneIso_vertexEquiv_symm (v : G.Vertex) :
    G.subdivideOneIso.vertexEquiv.symm v = .inl v := rfl

/-- On edges, `G.subdivideOneIso.edgeEquiv` projects to the original edge. -/
@[grind =]
lemma subdivideOneIso_edgeEquiv (e : G.Edge) (k : Fin (1 : ℕ+)) :
    G.subdivideOneIso.edgeEquiv (e, k) = e := rfl

end Subdivide

/-! ### Divisor extension, canonical divisor, and piecewise linear interpolation -/

section DivisorExtension

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Extension by zero of divisors from `G` to `G.subdivide d`, sending `D` to `Sum.elim D 0`. -/
def subdivideExtend (d : ℕ+) : (G.Vertex → ℤ) →ₗ[ℤ] ((G.subdivide d).Vertex → ℤ) where
  toFun D := Sum.elim D 0
  map_add' _ _ := by ext u; cases u <;> simp
  map_smul' _ _ := by ext u; cases u <;> simp

/-- Definitional formula for `G.subdivideExtend d`. -/
lemma subdivideExtend_def (d : ℕ+) (D : G.Vertex → ℤ) :
    G.subdivideExtend d D = Sum.elim D 0 := rfl

/-- Extension by zero agrees with `D` on original vertices. -/
@[simp, grind =]
lemma subdivideExtend_apply_inl (d : ℕ+) (D : G.Vertex → ℤ) (v : G.Vertex) :
    G.subdivideExtend d D (.inl v) = D v := rfl

/-- Extension by zero vanishes on interior subdivision vertices. -/
@[simp, grind =]
lemma subdivideExtend_apply_inr (d : ℕ+) (D : G.Vertex → ℤ) (p : G.Edge × Fin ((d : ℕ) - 1)) :
    G.subdivideExtend d D (.inr p) = 0 := rfl

/-- Extension by zero preserves total divisor degree. -/
@[simp, grind =]
theorem divDeg_subdivideExtend (d : ℕ+) (D : G.Vertex → ℤ) :
    divDeg (G.subdivideExtend d D) = divDeg D := by
  rw [divDeg_def, divDeg_def, Fintype.sum_sum_type,
    sum_eq_zero (fun (_ : G.Edge × Fin ((d : ℕ) - 1)) _ ↦
      (rfl : G.subdivideExtend d D (.inr _) = 0)), add_zero]
  rfl

/-- A divisor `D` is effective iff its zero extension `G.subdivideExtend d D` is effective. -/
@[simp, grind =]
theorem subdivideExtend_nonneg_iff (d : ℕ+) (D : G.Vertex → ℤ) :
    0 ≤ G.subdivideExtend d D ↔ 0 ≤ D :=
  ⟨fun h v ↦ h (.inl v), fun h u ↦ by rcases u with v | p; exacts [h v, le_rfl]⟩

/-- Extension by zero `G.subdivideExtend d` is injective. -/
theorem subdivideExtend_injective (d : ℕ+) : Function.Injective (G.subdivideExtend d) :=
  fun _ _ h ↦ funext fun v ↦ congr_fun h (.inl v)

/-- Extending the unmarked canonical divisor of `G` by zero yields the unmarked canonical divisor
of `G.subdivide d`. -/
@[simp, grind =]
theorem subdivideExtend_canonicalDivisor (d : ℕ+) :
    G.subdivideExtend d G.canonicalDivisor = (G.subdivide d).canonicalDivisor := by
  ext u
  rcases u with v | ⟨e, k⟩
  · rw [subdivideExtend_apply_inl, canonicalDivisor_apply, canonicalDivisor_apply,
      genus_subdivide_inl, valence_subdivide_inl]
  · rw [subdivideExtend_apply_inr, canonicalDivisor_apply, genus_subdivide_inr,
      valence_subdivide_inr]
    norm_num

/-- Piecewise linear integer interpolation of a potential `f : G.Vertex → ℤ` on `G.subdivide d`,
scaled by `d` so that every subdivided segment has slope
`f (G.endpoint e 1) - f (G.endpoint e 0)`. -/
def subdivideInterp (d : ℕ+) (f : G.Vertex → ℤ) : (G.subdivide d).Vertex → ℤ
  | .inl v => (d : ℤ) * f v
  | .inr (e, k) =>
    ((d : ℤ) - ((k.val : ℤ) + 1)) * f (G.endpoint e 0) +
      ((k.val : ℤ) + 1) * f (G.endpoint e 1)

/-- Definitional formula for `G.subdivideInterp d f`. -/
lemma subdivideInterp_def (d : ℕ+) (f : G.Vertex → ℤ) :
    G.subdivideInterp d f = fun u ↦ match u with
      | .inl v => (d : ℤ) * f v
      | .inr (e, k) =>
        ((d : ℤ) - ((k.val : ℤ) + 1)) * f (G.endpoint e 0) +
          ((k.val : ℤ) + 1) * f (G.endpoint e 1) := rfl

/-- Evaluation of `G.subdivideInterp d f` at an original vertex `.inl v`. -/
@[simp, grind =]
lemma subdivideInterp_apply_inl (d : ℕ+) (f : G.Vertex → ℤ) (v : G.Vertex) :
    G.subdivideInterp d f (.inl v) = (d : ℤ) * f v := rfl

/-- Evaluation of `G.subdivideInterp d f` at an interior vertex `.inr (e, k)`. -/
@[simp, grind =]
lemma subdivideInterp_apply_inr (d : ℕ+) (f : G.Vertex → ℤ) (e : G.Edge)
    (k : Fin ((d : ℕ) - 1)) :
    G.subdivideInterp d f (.inr (e, k)) =
      ((d : ℤ) - ((k.val : ℤ) + 1)) * f (G.endpoint e 0) +
        ((k.val : ℤ) + 1) * f (G.endpoint e 1) := rfl

private lemma prinDiv_eq_sum_halfEdges {H : DualGraph.{u, v} ι} (g : H.Vertex → ℤ)
    (u : H.Vertex) :
    H.prinDiv g u =
      ∑ h ∈ univ.filter (fun h : H.Edge × Fin 2 ↦ H.endpoint h.1 h.2 = u),
        (g u - g (H.endpoint h.1 h.2.rev)) := by
  rw [H.prinDiv_apply]
  symm
  rw [← sum_fiberwise_of_maps_to (g := fun h : H.Edge × Fin 2 ↦ H.endpoint h.1 h.2.rev)
    (t := (univ : Finset H.Vertex)) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun w _ ↦ ?_
  calc ∑ h ∈ (univ.filter fun h : H.Edge × Fin 2 ↦ H.endpoint h.1 h.2 = u).filter
          (fun h ↦ H.endpoint h.1 h.2.rev = w), (g u - g (H.endpoint h.1 h.2.rev))
      = ∑ _h ∈ (univ.filter fun h : H.Edge × Fin 2 ↦ H.endpoint h.1 h.2 = u).filter
          (fun h ↦ H.endpoint h.1 h.2.rev = w), (g u - g w) :=
        sum_congr rfl fun h hh ↦ by rw [(mem_filter.mp hh).2]
    _ = (H.halfEdgeLink u w : ℤ) * (g u - g w) := by
        rw [sum_const, nsmul_eq_mul, H.halfEdgeLink_def, filter_filter]

private lemma subdivideInterp_subdivideVertex (d : ℕ+) (f : G.Vertex → ℤ) (e : G.Edge) (j : ℕ)
    (hj : j ≤ (d : ℕ)) :
    G.subdivideInterp d f (G.subdivideVertex d e j) =
      ((d : ℤ) - (j : ℤ)) * f (G.endpoint e 0) + (j : ℤ) * f (G.endpoint e 1) := by
  simp only [subdivideVertex]
  split_ifs with h0 hlt
  · subst h0; simp
  · rw [subdivideInterp_apply_inr, show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega]
  · have hjd : j = (d : ℕ) := by omega
    subst hjd; simp

private lemma subdivideInterp_endpoint_diff (d : ℕ+) (f : G.Vertex → ℤ) (e : G.Edge) (k : Fin d) :
    G.subdivideInterp d f ((G.subdivide d).endpoint (e, k) 0) -
        G.subdivideInterp d f ((G.subdivide d).endpoint (e, k) 1) =
      f (G.endpoint e 0) - f (G.endpoint e 1) := by
  have h0 : (G.subdivide d).endpoint (e, k) 0 = G.subdivideVertex d e k.val :=
    G.subdivideEndpoint_zero_eq_subdivideVertex d e k
  have h1 : (G.subdivide d).endpoint (e, k) 1 = G.subdivideVertex d e (k.val + 1) :=
    G.subdivideEndpoint_one_eq_subdivideVertex d e k
  rw [h0, h1, G.subdivideInterp_subdivideVertex d f e k.val (by have := k.isLt; omega),
    G.subdivideInterp_subdivideVertex d f e (k.val + 1) (by have := k.isLt; omega)]
  push_cast; ring

private lemma endpoint_subdivide_zero_eq_inl {d : ℕ+} {e : G.Edge} {k : Fin d} {v : G.Vertex}
    (h : (G.subdivide d).endpoint (e, k) 0 = Sum.inl v) : k.val = 0 ∧ G.endpoint e 0 = v := by
  rw [endpoint_subdivide_zero] at h
  by_cases hk : k.val = 0
  · rw [dite_eq_left hk] at h; exact ⟨hk, Sum.inl.inj h⟩
  · rw [dite_eq_right hk] at h; exact absurd h (by simp)

private lemma endpoint_subdivide_one_eq_inl {d : ℕ+} {e : G.Edge} {k : Fin d} {v : G.Vertex}
    (h : (G.subdivide d).endpoint (e, k) 1 = Sum.inl v) :
    k.val = (d : ℕ) - 1 ∧ G.endpoint e 1 = v := by
  rw [endpoint_subdivide_one] at h
  by_cases hk : k.val + 1 < (d : ℕ)
  · rw [dite_eq_left hk] at h; exact absurd h (by simp)
  · rw [dite_eq_right hk] at h; have := k.isLt; exact ⟨by omega, Sum.inl.inj h⟩

/-- The principal chip-firing divisor of `G.subdivideInterp d f` on `G.subdivide d` equals the
zero extension of `G.prinDiv f`. -/
@[simp, grind =]
theorem prinDiv_subdivideInterp (d : ℕ+) (f : G.Vertex → ℤ) :
    (G.subdivide d).prinDiv (G.subdivideInterp d f) = G.subdivideExtend d (G.prinDiv f) := by
  ext u
  rw [prinDiv_eq_sum_halfEdges]
  have hrev0 : (0 : Fin 2).rev = 1 := by decide
  have hrev1 : (1 : Fin 2).rev = 0 := by decide
  rcases u with v | ⟨e, k⟩
  · rw [subdivideExtend_apply_inl, prinDiv_eq_sum_halfEdges]
    refine sum_nbij (fun h : (G.subdivide d).Edge × Fin 2 ↦ (h.1.1, h.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨e, k⟩, i⟩ hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      fin_cases i
      · exact (G.endpoint_subdivide_zero_eq_inl hh).2
      · exact (G.endpoint_subdivide_one_eq_inl hh).2
    · rintro ⟨⟨e₁, k₁⟩, i₁⟩ h₁ ⟨⟨e₂, k₂⟩, i₂⟩ h₂ heq
      simp only [mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine Prod.ext (Prod.ext rfl (Fin.ext ?_)) rfl
      fin_cases i₁
      · exact (G.endpoint_subdivide_zero_eq_inl h₁).1.trans
          (G.endpoint_subdivide_zero_eq_inl h₂).1.symm
      · exact (G.endpoint_subdivide_one_eq_inl h₁).1.trans
          (G.endpoint_subdivide_one_eq_inl h₂).1.symm
    · rintro ⟨e, i⟩ hh
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hh
      fin_cases i
      · refine ⟨((e, ⟨0, d.pos⟩), 0), ?_, rfl⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        change (G.subdivide d).endpoint (e, ⟨0, d.pos⟩) 0 = Sum.inl v
        rw [endpoint_subdivide_zero, dite_eq_left rfl]; exact congrArg Sum.inl hh
      · have hd : 1 ≤ (d : ℕ) := d.pos
        refine ⟨((e, ⟨(d : ℕ) - 1, by omega⟩), 1), ?_, rfl⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        change (G.subdivide d).endpoint (e, ⟨(d : ℕ) - 1, by omega⟩) 1 = Sum.inl v
        rw [endpoint_subdivide_one, dite_eq_right (by omega : ¬ ((d : ℕ) - 1 + 1 < (d : ℕ)))]
        exact congrArg Sum.inl hh
    · rintro ⟨⟨e, k⟩, i⟩ hh
      simp only [mem_filter, mem_univ, true_and] at hh
      have hdiff := G.subdivideInterp_endpoint_diff d f e k
      fin_cases i
      · change G.subdivideInterp d f (Sum.inl v) -
            G.subdivideInterp d f ((G.subdivide d).endpoint (e, k) (0 : Fin 2).rev) =
          f v - f (G.endpoint e (0 : Fin 2).rev)
        have hhh : (G.subdivide d).endpoint (e, k) 0 = Sum.inl v := hh
        rw [hrev0, ← hhh, hdiff, (G.endpoint_subdivide_zero_eq_inl hhh).2]
      · change G.subdivideInterp d f (Sum.inl v) -
            G.subdivideInterp d f ((G.subdivide d).endpoint (e, k) (1 : Fin 2).rev) =
          f v - f (G.endpoint e (1 : Fin 2).rev)
        have hhh : (G.subdivide d).endpoint (e, k) 1 = Sum.inl v := hh
        rw [(G.endpoint_subdivide_one_eq_inl hhh).2] at hdiff
        rw [hrev1, ← hhh]; linarith
  · rw [subdivideExtend_apply_inr, G.filter_halfEdge_subdivide_inr d e k, sum_pair (by simp)]
    have hk_lt : k.val + 1 < (d : ℕ) := by have := k.isLt; omega
    have he1 : (G.subdivide d).endpoint (e, ⟨k.val, by omega⟩) 1 = .inr (e, k) := by
      rw [endpoint_subdivide_one, dite_eq_left hk_lt]
    have he0 : (G.subdivide d).endpoint (e, ⟨k.val + 1, by omega⟩) 0 = .inr (e, k) := by
      rw [endpoint_subdivide_zero, dite_eq_right (Nat.succ_ne_zero _)]; rfl
    have hd1 := G.subdivideInterp_endpoint_diff d f e ⟨k.val, by omega⟩
    have hd2 := G.subdivideInterp_endpoint_diff d f e ⟨k.val + 1, by omega⟩
    rw [hrev0, hrev1]; rw [he1] at hd1; rw [he0] at hd2; linarith

/-- Extension by zero maps `G.prinSubmodule` into `(G.subdivide d).prinSubmodule`. -/
theorem subdivideExtend_mem_prinSubmodule (d : ℕ+) {D : G.Vertex → ℤ}
    (hD : D ∈ G.prinSubmodule) : G.subdivideExtend d D ∈ (G.subdivide d).prinSubmodule := by
  obtain ⟨f, rfl⟩ := G.mem_prinSubmodule_iff.mp hD
  exact ((G.subdivide d).mem_prinSubmodule_iff).mpr
    ⟨G.subdivideInterp d f, G.prinDiv_subdivideInterp d f⟩

variable {G} in
/-- Extension by zero preserves linear equivalence of divisors. -/
theorem LinearlyEquiv.subdivideExtend (d : ℕ+) {D₁ D₂ : G.Vertex → ℤ}
    (h : G.LinearlyEquiv D₁ D₂) :
    (G.subdivide d).LinearlyEquiv (G.subdivideExtend d D₁) (G.subdivideExtend d D₂) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨G.subdivideInterp d f, by rw [← map_sub, hf, G.prinDiv_subdivideInterp d f]⟩

end DivisorExtension

/-! ### Graph isomorphism transport and subdivision composition -/

section IsoAndComp

variable {ι : Type v}

private lemma iso_halfEdgeLink_vertexEquiv {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι}
    (φ : G.Iso H) (u v : G.Vertex) :
    H.halfEdgeLink (φ.vertexEquiv u) (φ.vertexEquiv v) = G.halfEdgeLink u v := by
  rw [halfEdgeLink_def, halfEdgeLink_def, card_filter, card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← φ.edgeEquiv.sum_comp]
  refine sum_congr rfl fun e _ ↦ ?_
  have hrev0 : (0 : Fin 2).rev = 1 := by decide
  have hrev1 : (1 : Fin 2).rev = 0 := by decide
  rcases Sym2.eq_iff.mp (φ.mk_endpoint_edgeEquiv e) with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · simp [Fin.sum_univ_two, hrev0, hrev1, h₀, h₁, -sum_boole]
  · simp [Fin.sum_univ_two, hrev0, hrev1, h₀, h₁, add_comm, -sum_boole]

/-- Transporting a potential along a dual-graph isomorphism commutes with `prinDiv`. -/
theorem Iso.prinDiv_comp_symm {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι}
    (φ : G.Iso H) (f : G.Vertex → ℤ) :
    H.prinDiv (f ∘ φ.vertexEquiv.symm) = G.prinDiv f ∘ φ.vertexEquiv.symm := by
  ext y
  obtain ⟨u, rfl⟩ := φ.vertexEquiv.surjective y
  simp only [Function.comp_apply, Equiv.symm_apply_apply, H.prinDiv_apply, G.prinDiv_apply]
  rw [← φ.vertexEquiv.sum_comp]
  exact sum_congr rfl fun w _ ↦ by
    simp only [Equiv.symm_apply_apply, iso_halfEdgeLink_vertexEquiv φ]

/-- Transporting a principal divisor along a dual-graph isomorphism preserves `prinSubmodule`. -/
theorem Iso.comp_symm_mem_prinSubmodule {G : DualGraph.{u, v} ι} {H : DualGraph.{u', v} ι}
    (φ : G.Iso H) {D : G.Vertex → ℤ} (hD : D ∈ G.prinSubmodule) :
    D ∘ φ.vertexEquiv.symm ∈ H.prinSubmodule := by
  obtain ⟨f, rfl⟩ := G.mem_prinSubmodule_iff.mp hD
  exact H.mem_prinSubmodule_iff.mpr ⟨f ∘ φ.vertexEquiv.symm, φ.prinDiv_comp_symm f⟩

variable (G : DualGraph.{u, v} ι)

private lemma mul_add_lt_mul_of_lt {m n : ℕ+} {i r : ℕ} (hi : i < (m : ℕ)) (hr : r < (n : ℕ)) :
    (n : ℕ) * i + r < ((m * n : ℕ+) : ℕ) := by
  have hmul : (n : ℕ) * i + (n : ℕ) ≤ (m : ℕ) * (n : ℕ) := by
    calc (n : ℕ) * i + (n : ℕ) = (n : ℕ) * (i + 1) := by ring
      _ ≤ (n : ℕ) * (m : ℕ) := Nat.mul_le_mul_left _ hi
      _ = (m : ℕ) * (n : ℕ) := mul_comm _ _
  simp only [PNat.mul_coe]; omega

private lemma subdivideComp_inr_lt {m n : ℕ+} (j : Fin ((m : ℕ) - 1)) :
    (n : ℕ) * (j.val + 1) - 1 < ((m * n : ℕ+) : ℕ) - 1 := by
  have hj : j.val + 1 ≤ (m : ℕ) - 1 := by have := j.isLt; omega
  have hmul : (n : ℕ) * (j.val + 1) ≤ (n : ℕ) * ((m : ℕ) - 1) := Nat.mul_le_mul_left _ hj
  have hmn : (n : ℕ) * ((m : ℕ) - 1) + (n : ℕ) = (m : ℕ) * (n : ℕ) := by
    calc (n : ℕ) * ((m : ℕ) - 1) + (n : ℕ)
        = (n : ℕ) * (((m : ℕ) - 1) + 1) := by ring
      _ = (n : ℕ) * (m : ℕ) := by rw [Nat.sub_add_cancel m.pos]
      _ = (m : ℕ) * (n : ℕ) := mul_comm _ _
  have hpos : 1 ≤ (n : ℕ) * (j.val + 1) := Nat.mul_pos n.pos (Nat.succ_pos _)
  have hn : 1 ≤ (n : ℕ) := n.pos
  simp only [PNat.mul_coe]; omega

/-- Canonical isomorphism between iterated edge subdivision `(G.subdivide m).subdivide n` and the
uniform `(m * n)`-fold subdivision `G.subdivide (m * n)`. -/
def subdivideCompIso (m n : ℕ+) :
    ((G.subdivide m).subdivide n).Iso (G.subdivide (m * n)) where
  vertexEquiv :=
    { toFun
        | .inl (.inl v) => .inl v
        | .inl (.inr (e, j)) =>
          .inr (e, ⟨(n : ℕ) * (j.val + 1) - 1, by exact subdivideComp_inr_lt j⟩)
        | .inr ((e, i), r) =>
          .inr (e, ⟨(n : ℕ) * i.val + r.val, by
            have hr : r.val + 1 < (n : ℕ) := by have := r.isLt; omega
            have := mul_add_lt_mul_of_lt (m := m) (n := n) i.isLt hr; omega⟩)
      invFun
        | .inl v => .inl (.inl v)
        | .inr (e, t) =>
          if hrem : (t.val + 1) % (n : ℕ) = 0 then
            .inl (.inr (e, ⟨(t.val + 1) / (n : ℕ) - 1, by
              have ht : t.val + 1 < (m : ℕ) * (n : ℕ) := by
                have := t.isLt; simp only [PNat.mul_coe] at this; omega
              have hdiv := Nat.div_add_mod (t.val + 1) (n : ℕ)
              rw [hrem, add_zero] at hdiv
              have hq_pos : 0 < (t.val + 1) / (n : ℕ) :=
                Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hdiv; omega
              have hq_lt : (t.val + 1) / (n : ℕ) < (m : ℕ) :=
                (Nat.div_lt_iff_lt_mul n.pos).mpr ht
              omega⟩))
          else
            .inr ((e, ⟨(t.val + 1) / (n : ℕ), by
              have ht : t.val + 1 < (m : ℕ) * (n : ℕ) := by
                have := t.isLt; simp only [PNat.mul_coe] at this; omega
              exact (Nat.div_lt_iff_lt_mul n.pos).mpr ht⟩),
              ⟨(t.val + 1) % (n : ℕ) - 1, by have := Nat.mod_lt (t.val + 1) n.pos; omega⟩)
      left_inv := by
        rintro ((v | ⟨e, j⟩) | ⟨⟨e, i⟩, r⟩)
        · rfl
        · dsimp only
          have hadd : (n : ℕ) * (j.val + 1) - 1 + 1 = (n : ℕ) * (j.val + 1) :=
            Nat.sub_add_cancel (Nat.mul_pos n.pos (Nat.succ_pos _))
          rw [dite_eq_left (by rw [hadd, Nat.mul_mod_right])]
          congr 2; ext
          · rfl
          · simp only [hadd, Nat.mul_div_right _ n.pos, Nat.add_sub_cancel]
        · dsimp only
          have hr : r.val + 1 < (n : ℕ) := by have := r.isLt; omega
          have hadd : (n : ℕ) * i.val + r.val + 1 = (n : ℕ) * i.val + (r.val + 1) := by omega
          have hrem : ((n : ℕ) * i.val + r.val + 1) % (n : ℕ) = r.val + 1 := by
            rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          rw [dite_eq_right (by rw [hrem]; omega)]
          have hdiv : ((n : ℕ) * i.val + r.val + 1) / (n : ℕ) = i.val := by
            rw [hadd, Nat.mul_add_div n.pos, Nat.div_eq_of_lt hr, add_zero]
          refine congrArg Sum.inr (Prod.ext (Prod.ext rfl (Fin.ext (by simp [hdiv])))
            (Fin.ext (by simp [hrem])))
      right_inv := by
        rintro (v | ⟨e, t⟩)
        · rfl
        · dsimp only
          split_ifs with hrem
          · dsimp only
            have hdiv := Nat.div_add_mod (t.val + 1) (n : ℕ)
            rw [hrem, add_zero] at hdiv
            have hq_pos : 1 ≤ (t.val + 1) / (n : ℕ) :=
              Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hdiv; omega
            refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
            change (n : ℕ) * ((t.val + 1) / (n : ℕ) - 1 + 1) - 1 = t.val
            rw [Nat.sub_add_cancel hq_pos, hdiv, Nat.add_sub_cancel]
          · dsimp only
            have hdiv := Nat.div_add_mod (t.val + 1) (n : ℕ)
            refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
            change (n : ℕ) * ((t.val + 1) / (n : ℕ)) + ((t.val + 1) % (n : ℕ) - 1) = t.val
            have := Nat.pos_of_ne_zero hrem; omega }
  edgeEquiv :=
    { toFun := fun p ↦ (p.1.1, ⟨(n : ℕ) * p.1.2.val + p.2.val,
        by exact mul_add_lt_mul_of_lt p.1.2.isLt p.2.isLt⟩)
      invFun := fun p ↦
        ((p.1, ⟨p.2.val / (n : ℕ),
          (Nat.div_lt_iff_lt_mul n.pos).mpr (by simpa only [PNat.mul_coe] using p.2.isLt)⟩),
          ⟨p.2.val % (n : ℕ), Nat.mod_lt _ n.pos⟩)
      left_inv := fun ⟨⟨e, i⟩, r⟩ ↦
        Prod.ext (Prod.ext rfl (Fin.ext (by simp [Nat.mul_add_div n.pos, Nat.div_eq_of_lt r.isLt])))
          (Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt]))
      right_inv := fun ⟨e, k⟩ ↦ Prod.ext rfl (Fin.ext (Nat.div_add_mod k.val (n : ℕ))) }
  ends_edgeEquiv := fun ⟨⟨e, i⟩, r⟩ ↦ by
    rw [ends_def, ends_def, Sym2.map_mk]
    congr 1
    · change (G.subdivide (m * n)).endpoint
          (e, ⟨(n : ℕ) * i.val + r.val, mul_add_lt_mul_of_lt i.isLt r.isLt⟩) 0 = _
      rw [endpoint_subdivide_zero, endpoint_subdivide_zero]
      by_cases hr0 : r.val = 0
      · rw [dite_eq_left hr0, endpoint_subdivide_zero]
        by_cases hi0 : i.val = 0
        · rw [dite_eq_left hi0, dite_eq_left (by simp [hi0, hr0])]; rfl
        · have hnir : (n : ℕ) * i.val + r.val ≠ 0 := by
            have := Nat.mul_pos n.pos (Nat.pos_of_ne_zero hi0); omega
          rw [dite_eq_right hi0, dite_eq_right hnir]
          refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
          change (n : ℕ) * i.val + r.val - 1 = (n : ℕ) * (i.val - 1 + 1) - 1
          rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val), hr0, add_zero]
      · have hnir : (n : ℕ) * i.val + r.val ≠ 0 := by omega
        rw [dite_eq_right hr0, dite_eq_right hnir]
        refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
        change (n : ℕ) * i.val + r.val - 1 = (n : ℕ) * i.val + (r.val - 1); omega
    · change (G.subdivide (m * n)).endpoint
          (e, ⟨(n : ℕ) * i.val + r.val, mul_add_lt_mul_of_lt i.isLt r.isLt⟩) 1 = _
      rw [endpoint_subdivide_one, endpoint_subdivide_one]
      by_cases hr1 : r.val + 1 < (n : ℕ)
      · rw [dite_eq_left hr1, dite_eq_left (by
          have := mul_add_lt_mul_of_lt (m := m) (n := n) i.isLt hr1; omega)]; rfl
      · have hreq : r.val + 1 = (n : ℕ) := by have := r.isLt; omega
        rw [dite_eq_right hr1, endpoint_subdivide_one]
        by_cases hi1 : i.val + 1 < (m : ℕ)
        · have hnir : (n : ℕ) * i.val + r.val + 1 < ((m * n : ℕ+) : ℕ) := by
            have := Nat.mul_lt_mul_of_pos_left hi1 n.pos
            simp only [PNat.mul_coe]; linarith [mul_comm (m : ℕ) (n : ℕ)]
          rw [dite_eq_left hi1, dite_eq_left hnir]
          refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
          change (n : ℕ) * i.val + r.val = (n : ℕ) * (i.val + 1) - 1
          have : (n : ℕ) * (i.val + 1) = (n : ℕ) * i.val + (r.val + 1) := by rw [hreq]; ring
          omega
        · have hieq : i.val + 1 = (m : ℕ) := by have := i.isLt; omega
          have hnir : ¬ ((n : ℕ) * i.val + r.val + 1 < ((m * n : ℕ+) : ℕ)) := by
            have : (n : ℕ) * i.val + r.val + 1 = (m : ℕ) * (n : ℕ) := by
              calc (n : ℕ) * i.val + r.val + 1 = (n : ℕ) * i.val + (n : ℕ) := by omega
                _ = (n : ℕ) * (i.val + 1) := by ring
                _ = (m : ℕ) * (n : ℕ) := by rw [hieq, mul_comm]
            simp only [PNat.mul_coe]; omega
          rw [dite_eq_right hi1, dite_eq_right hnir]; rfl
  genus_vertexEquiv := fun u ↦ by rcases u with (v | ⟨e, j⟩) | ⟨⟨e, i⟩, r⟩ <;> rfl
  vertexEquiv_marking := fun _ ↦ rfl

/-- On original vertices, `G.subdivideCompIso m n` sends `.inl (.inl v)` to `.inl v`. -/
@[grind =]
lemma subdivideCompIso_vertexEquiv_inl_inl (m n : ℕ+) (v : G.Vertex) :
    (G.subdivideCompIso m n).vertexEquiv (.inl (.inl v)) = .inl v := rfl

/-- On inverse original vertices, `(G.subdivideCompIso m n).vertexEquiv.symm` sends `.inl v` to
`.inl (.inl v)`. -/
@[grind =]
lemma subdivideCompIso_vertexEquiv_symm_inl (m n : ℕ+) (v : G.Vertex) :
    (G.subdivideCompIso m n).vertexEquiv.symm (.inl v) = .inl (.inl v) := rfl

/-- On outer subdivision interior vertices, `G.subdivideCompIso m n` maps `.inl (.inr (e, j))` to
the `(n * (j + 1) - 1)`-th interior vertex along `e`. -/
@[grind =]
lemma subdivideCompIso_vertexEquiv_inl_inr (m n : ℕ+) (e : G.Edge) (j : Fin ((m : ℕ) - 1)) :
    (G.subdivideCompIso m n).vertexEquiv (.inl (.inr (e, j))) =
      .inr (e, ⟨(n : ℕ) * (j.val + 1) - 1, by exact subdivideComp_inr_lt j⟩) := rfl

end IsoAndComp

/-! ### Rational metric graph $\Gamma_{\mathbb{Q}}$ and metric divisors -/

section MetricGraph

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- Points of the rational metric graph $\Gamma_{\mathbb{Q}}$ associated to `G`: vertices of `G`
together with open rational interior points `(e, q)` (`0 < q < 1`) on each unit-length edge `e`. -/
abbrev MetricPoint : Type u := G.Vertex ⊕ (G.Edge × {q : ℚ // 0 < q ∧ q < 1})

/-- The group $\mathrm{Div}(\Gamma_{\mathbb{Q}})$ of finitely supported integer divisors on the
rational metric graph of `G`. -/
abbrev MetricDivisor : Type u := MetricPoint G →₀ ℤ

/-- Total degree homomorphism $\deg : \mathrm{Div}(\Gamma_{\mathbb{Q}}) \to_{\mathbb{Z}} \mathbb{Z}$
summing coefficients over the finite support of a metric divisor. -/
def metricDivDeg : MetricDivisor G →ₗ[ℤ] ℤ where
  toFun D := D.sum fun _ n ↦ n
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' c D := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum, Finsupp.sum, Finset.mul_sum]; rfl

/-- Definitional formula for `G.metricDivDeg`. -/
lemma metricDivDeg_def (D : MetricDivisor G) : G.metricDivDeg D = D.sum fun _ n ↦ n := rfl

/-- The total degree of a single point mass `Finsupp.single x n` is `n`. -/
@[simp, grind =]
lemma metricDivDeg_single (x : MetricPoint G) (n : ℤ) :
    G.metricDivDeg (Finsupp.single x n) = n := by
  rw [metricDivDeg_def]; exact Finsupp.sum_single_index rfl

/-- Canonical embedding of the vertices of `G.subdivide d` into `MetricPoint G`, sending interior
vertex `.inr (e, k)` to the rational coordinate `(k + 1) / d` along edge `e`. -/
def metricPointEmbed (d : ℕ+) : (G.subdivide d).Vertex ↪ MetricPoint G where
  toFun
    | .inl v => .inl v
    | .inr (e, k) =>
      .inr (e, ⟨((k.val + 1 : ℕ) : ℚ) / (d : ℚ),
        div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr d.pos),
        (div_lt_one (Nat.cast_pos.mpr d.pos)).mpr
          (Nat.cast_lt.mpr (by have := k.isLt; omega))⟩)
  inj' := by
    rintro (v₁ | ⟨e₁, k₁⟩) (v₂ | ⟨e₂, k₂⟩) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · have hp := Sum.inr.inj h
      have he : e₁ = e₂ := congrArg Prod.fst hp
      have hq : ((k₁.val + 1 : ℕ) : ℚ) / (d : ℚ) = ((k₂.val + 1 : ℕ) : ℚ) / (d : ℚ) :=
        congrArg (fun p ↦ p.2.1) hp
      have hk := (div_left_inj₀ (Nat.cast_ne_zero.mpr d.ne_zero)).mp hq
      exact congrArg Sum.inr (Prod.ext he (Fin.ext (Nat.succ.inj (Nat.cast_injective hk))))

/-- On original vertices, `G.metricPointEmbed d` sends `.inl v` to `.inl v`. -/
@[simp, grind =]
lemma metricPointEmbed_apply_inl (d : ℕ+) (v : G.Vertex) :
    G.metricPointEmbed d (.inl v) = .inl v := rfl

/-- On interior subdivision vertices, `G.metricPointEmbed d` sends `.inr (e, k)` to the rational
point `(e, (k + 1) / d)`. -/
@[simp, grind =]
lemma metricPointEmbed_apply_inr (d : ℕ+) (e : G.Edge) (k : Fin ((d : ℕ) - 1)) :
    G.metricPointEmbed d (.inr (e, k)) =
      .inr (e, ⟨((k.val + 1 : ℕ) : ℚ) / (d : ℚ),
        div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr d.pos),
        (div_lt_one (Nat.cast_pos.mpr d.pos)).mpr
          (Nat.cast_lt.mpr (by have := k.isLt; omega))⟩) := rfl

/-- Compatibility of `metricPointEmbed` with `subdivideCompIso` on the coarser vertices
`(G.subdivide m).Vertex`. -/
lemma metricPointEmbed_subdivideCompIso_inl (m n : ℕ+) (u : (G.subdivide m).Vertex) :
    G.metricPointEmbed (m * n) ((G.subdivideCompIso m n).vertexEquiv (.inl u)) =
      G.metricPointEmbed m u := by
  rcases u with v | ⟨e, j⟩
  · rfl
  · rw [subdivideCompIso_vertexEquiv_inl_inr, metricPointEmbed_apply_inr,
      metricPointEmbed_apply_inr]
    refine congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))
    simp only [PNat.mul_coe]
    rw [Nat.sub_add_cancel (Nat.mul_pos n.pos (Nat.succ_pos _))]
    have hn0 : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    push_cast; field_simp [hn0]

/-- Pushforward of a discrete divisor on `G.subdivide d` to a finitely supported rational metric
divisor on `G`. -/
noncomputable def metricDivisorOfSubdivide (d : ℕ+) :
    ((G.subdivide d).Vertex → ℤ) →ₗ[ℤ] MetricDivisor G where
  toFun D := ∑ u : (G.subdivide d).Vertex, Finsupp.single (G.metricPointEmbed d u) (D u)
  map_add' _ _ := by simp only [Pi.add_apply, Finsupp.single_add, sum_add_distrib]
  map_smul' c D := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun u _ ↦ (Finsupp.smul_single c (G.metricPointEmbed d u) (D u)).symm

/-- Definitional formula for `G.metricDivisorOfSubdivide d`. -/
lemma metricDivisorOfSubdivide_def (d : ℕ+) (D : (G.subdivide d).Vertex → ℤ) :
    G.metricDivisorOfSubdivide d D =
      ∑ u : (G.subdivide d).Vertex, Finsupp.single (G.metricPointEmbed d u) (D u) := rfl

/-- Evaluating `G.metricDivisorOfSubdivide d D` at `G.metricPointEmbed d u` recovers `D u`. -/
@[simp, grind =]
lemma metricDivisorOfSubdivide_apply_embed (d : ℕ+) (D : (G.subdivide d).Vertex → ℤ)
    (u : (G.subdivide d).Vertex) :
    G.metricDivisorOfSubdivide d D (G.metricPointEmbed d u) = D u := by
  rw [metricDivisorOfSubdivide_def, Finset.sum_apply', sum_eq_single u
    (fun w _ hwu ↦ Finsupp.single_eq_of_ne ((G.metricPointEmbed d).injective.ne hwu.symm))
    (fun hu ↦ False.elim (hu (mem_univ u))), Finsupp.single_eq_same]

/-- Evaluating `G.metricDivisorOfSubdivide d D` outside the image of `G.metricPointEmbed d` yields
`0`. -/
lemma metricDivisorOfSubdivide_apply_of_notMem_range (d : ℕ+) (D : (G.subdivide d).Vertex → ℤ)
    {x : MetricPoint G} (hx : x ∉ Set.range (G.metricPointEmbed d)) :
    G.metricDivisorOfSubdivide d D x = 0 := by
  rw [metricDivisorOfSubdivide_def, Finset.sum_apply']
  exact sum_eq_zero fun u _ ↦ Finsupp.single_eq_of_ne fun h ↦ hx ⟨u, h.symm⟩

/-- The embedding `G.metricDivisorOfSubdivide d` from discrete divisors to metric divisors is
injective. -/
theorem metricDivisorOfSubdivide_injective (d : ℕ+) :
    Function.Injective (G.metricDivisorOfSubdivide d) := fun D₁ D₂ h ↦ funext fun u ↦ by
  rw [← G.metricDivisorOfSubdivide_apply_embed d D₁ u, h,
    G.metricDivisorOfSubdivide_apply_embed d D₂ u]

/-- Pushing a discrete divisor on `G.subdivide d` to `MetricDivisor G` preserves total degree. -/
@[simp, grind =]
theorem metricDivDeg_ofSubdivide (d : ℕ+) (D : (G.subdivide d).Vertex → ℤ) :
    G.metricDivDeg (G.metricDivisorOfSubdivide d D) = divDeg D := by
  rw [metricDivisorOfSubdivide_def, map_sum, divDeg_def]
  exact sum_congr rfl fun u _ ↦ G.metricDivDeg_single _ _

/-- A discrete divisor `D` on `G.subdivide d` is effective iff its metric divisor image is
effective. -/
@[simp, grind =]
theorem metricDivisorOfSubdivide_nonneg_iff (d : ℕ+) (D : (G.subdivide d).Vertex → ℤ) :
    0 ≤ G.metricDivisorOfSubdivide d D ↔ 0 ≤ D := by
  refine ⟨fun h u ↦ ?_, fun h x ↦ ?_⟩
  · have hu : 0 ≤ G.metricDivisorOfSubdivide d D (G.metricPointEmbed d u) :=
      h (G.metricPointEmbed d u)
    rwa [G.metricDivisorOfSubdivide_apply_embed d D u] at hu
  · by_cases hx : x ∈ Set.range (G.metricPointEmbed d)
    · obtain ⟨u, rfl⟩ := hx
      change 0 ≤ G.metricDivisorOfSubdivide d D (G.metricPointEmbed d u)
      rw [G.metricDivisorOfSubdivide_apply_embed d D u]; exact h u
    · change 0 ≤ G.metricDivisorOfSubdivide d D x
      rw [G.metricDivisorOfSubdivide_apply_of_notMem_range d D hx]

/-- Every finitely supported rational metric divisor on `G` is supported on the vertices of some
uniform $d$-fold subdivision `G.subdivide d`. -/
theorem exists_subdivide_of_metricDivisor (D : MetricDivisor G) :
    ∃ (d : ℕ+) (D' : (G.subdivide d).Vertex → ℤ), G.metricDivisorOfSubdivide d D' = D := by
  let denOf : MetricPoint G → ℕ := fun x ↦ match x with
    | .inl _ => 1
    | .inr (_, q) => q.1.den
  have hden_pos : ∀ x ∈ D.support, 0 < denOf x := by
    rintro (v | ⟨e, q⟩) _; exacts [Nat.one_pos, q.1.den_pos]
  let d : ℕ+ := ⟨∏ x ∈ D.support, denOf x, Finset.prod_pos hden_pos⟩
  have hmem_range : ∀ x ∈ D.support, x ∈ Set.range (G.metricPointEmbed d) := by
    rintro (v | ⟨e, ⟨q, hq0, hq1⟩⟩) hx
    · exact ⟨.inl v, rfl⟩
    · obtain ⟨c, hc⟩ : q.den ∣ (d : ℕ) := Finset.dvd_prod_of_mem denOf hx
      have hc_pos : 0 < c := Nat.pos_of_ne_zero fun hc0 ↦ d.ne_zero (by rw [hc, hc0, mul_zero])
      have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      have hden_qpos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
      have hnum_pos : 0 < q.num := by
        exact_mod_cast (div_pos_iff_of_pos_right hden_qpos).mp (hq_eq.symm ▸ hq0)
      have hnum_lt : q.num < (q.den : ℤ) := by
        exact_mod_cast (div_lt_one hden_qpos).mp (hq_eq.symm ▸ hq1)
      let a : ℕ := q.num.toNat * c
      have ha_pos : 1 ≤ a := Nat.mul_pos (by omega) hc_pos
      have ha_lt : a < (d : ℕ) :=
        (Nat.mul_lt_mul_of_pos_right (by omega : q.num.toNat < q.den) hc_pos).trans_eq hc.symm
      refine ⟨.inr (e, ⟨a - 1, by omega⟩), ?_⟩
      rw [metricPointEmbed_apply_inr]
      refine congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))
      change (((a - 1) + 1 : ℕ) : ℚ) / ((d : ℕ) : ℚ) = q
      rw [Nat.sub_add_cancel ha_pos]
      have htoNatQ : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q.num)
      have hc0 : ((c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      calc ((q.num.toNat * c : ℕ) : ℚ) / ((d : ℕ) : ℚ)
          = ((q.num.toNat : ℕ) : ℚ) * (c : ℚ) / ((q.den : ℚ) * (c : ℚ)) := by
            rw [hc]; push_cast; rfl
        _ = (q.num : ℚ) / (q.den : ℚ) := by rw [htoNatQ]; field_simp [hc0]
        _ = q := hq_eq
  refine ⟨d, fun u ↦ D (G.metricPointEmbed d u), ?_⟩
  ext x
  by_cases hx : x ∈ Set.range (G.metricPointEmbed d)
  · obtain ⟨u, rfl⟩ := hx; exact G.metricDivisorOfSubdivide_apply_embed d _ u
  · rw [G.metricDivisorOfSubdivide_apply_of_notMem_range d _ hx]
    exact (Finsupp.notMem_support_iff.mp fun hsup ↦ hx (hmem_range x hsup)).symm

/-- Refinement compatibility: extending `D'` from `G.subdivide m` to `(G.subdivide m).subdivide n`
and transporting along `G.subdivideCompIso m n` yields the same rational metric divisor. -/
theorem metricDivisorOfSubdivide_mul_comp (m n : ℕ+) (D' : (G.subdivide m).Vertex → ℤ) :
    G.metricDivisorOfSubdivide (m * n)
      (((G.subdivide m).subdivideExtend n D') ∘ (G.subdivideCompIso m n).vertexEquiv.symm) =
      G.metricDivisorOfSubdivide m D' := by
  rw [metricDivisorOfSubdivide_def, metricDivisorOfSubdivide_def,
    ← (G.subdivideCompIso m n).vertexEquiv.sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type]
  have h1 : (∑ u : (G.subdivide m).Vertex,
      Finsupp.single (G.metricPointEmbed (m * n) ((G.subdivideCompIso m n).vertexEquiv (.inl u)))
        ((G.subdivide m).subdivideExtend n D' (.inl u))) =
      ∑ u : (G.subdivide m).Vertex, Finsupp.single (G.metricPointEmbed m u) (D' u) :=
    sum_congr rfl fun u _ ↦ by
      rw [subdivideExtend_apply_inl, G.metricPointEmbed_subdivideCompIso_inl]
  have h2 : (∑ p : (G.subdivide m).Edge × Fin ((n : ℕ) - 1),
      Finsupp.single (G.metricPointEmbed (m * n) ((G.subdivideCompIso m n).vertexEquiv (.inr p)))
        ((G.subdivide m).subdivideExtend n D' (.inr p))) = 0 :=
    sum_eq_zero fun _ _ ↦ by rw [subdivideExtend_apply_inr, Finsupp.single_zero]
  rw [h1, h2, add_zero]

private lemma exists_refine_prinSubmodule {m : ℕ+} (n : ℕ+) {D' : (G.subdivide m).Vertex → ℤ}
    (hD' : D' ∈ (G.subdivide m).prinSubmodule) :
    ∃ E' : (G.subdivide (m * n)).Vertex → ℤ,
      E' ∈ (G.subdivide (m * n)).prinSubmodule ∧
        G.metricDivisorOfSubdivide (m * n) E' = G.metricDivisorOfSubdivide m D' :=
  ⟨((G.subdivide m).subdivideExtend n D') ∘ (G.subdivideCompIso m n).vertexEquiv.symm,
    (G.subdivideCompIso m n).comp_symm_mem_prinSubmodule
      ((G.subdivide m).subdivideExtend_mem_prinSubmodule n hD'),
    G.metricDivisorOfSubdivide_mul_comp m n D'⟩

private lemma exists_refine_prinSubmodule_left (m : ℕ+) {n : ℕ+}
    {D' : (G.subdivide n).Vertex → ℤ} (hD' : D' ∈ (G.subdivide n).prinSubmodule) :
    ∃ E' : (G.subdivide (m * n)).Vertex → ℤ,
      E' ∈ (G.subdivide (m * n)).prinSubmodule ∧
        G.metricDivisorOfSubdivide (m * n) E' = G.metricDivisorOfSubdivide n D' := by
  rw [mul_comm m n]; exact G.exists_refine_prinSubmodule m hD'

/-- The submodule $\mathrm{Prin}(\Gamma_{\mathbb{Q}}) \le \mathrm{Div}(\Gamma_{\mathbb{Q}})$ of
rational metric principal divisors: metric divisors arising from a discrete principal divisor on
some uniform $d$-fold subdivision `G.subdivide d`. -/
def metricPrinSubmodule : Submodule ℤ (MetricDivisor G) where
  carrier := {D : MetricDivisor G | ∃ (d : ℕ+) (D' : (G.subdivide d).Vertex → ℤ),
    D' ∈ (G.subdivide d).prinSubmodule ∧ G.metricDivisorOfSubdivide d D' = D}
  zero_mem' := ⟨1, 0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro D₁ D₂ ⟨m, D₁', hD₁', rfl⟩ ⟨n, D₂', hD₂', rfl⟩
    obtain ⟨E₁, hE₁, hEq₁⟩ := G.exists_refine_prinSubmodule n hD₁'
    obtain ⟨E₂, hE₂, hEq₂⟩ := G.exists_refine_prinSubmodule_left m hD₂'
    exact ⟨m * n, E₁ + E₂, add_mem hE₁ hE₂, by rw [map_add, hEq₁, hEq₂]⟩
  smul_mem' := fun c _ ⟨d, D', hD', hEq⟩ ↦
    ⟨d, c • D', Submodule.smul_mem _ c hD', by rw [map_smul, hEq]⟩

/-- Definitional carrier characterization of `G.metricPrinSubmodule`. -/
lemma metricPrinSubmodule_def :
    (G.metricPrinSubmodule : Set (MetricDivisor G)) =
      {D : MetricDivisor G | ∃ (d : ℕ+) (D' : (G.subdivide d).Vertex → ℤ),
        D' ∈ (G.subdivide d).prinSubmodule ∧ G.metricDivisorOfSubdivide d D' = D} := rfl

/-- A rational metric divisor belongs to `G.metricPrinSubmodule` iff it is the pushforward of a
principal divisor on some uniform $d$-fold subdivision `G.subdivide d`. -/
@[simp, grind =]
theorem mem_metricPrinSubmodule_iff {D : MetricDivisor G} :
    D ∈ G.metricPrinSubmodule ↔
      ∃ (d : ℕ+) (D' : (G.subdivide d).Vertex → ℤ),
        D' ∈ (G.subdivide d).prinSubmodule ∧ G.metricDivisorOfSubdivide d D' = D := Iff.rfl

/-- Every discrete principal divisor on `G.subdivide d` pushes forward into
`G.metricPrinSubmodule`. -/
lemma metricDivisorOfSubdivide_mem_metricPrinSubmodule (d : ℕ+)
    {D' : (G.subdivide d).Vertex → ℤ} (hD' : D' ∈ (G.subdivide d).prinSubmodule) :
    G.metricDivisorOfSubdivide d D' ∈ G.metricPrinSubmodule :=
  ⟨d, D', hD', rfl⟩

/-- Every rational metric principal divisor has total degree `0`. -/
theorem metricDivDeg_eq_zero_of_mem_metricPrinSubmodule {D : MetricDivisor G}
    (hD : D ∈ G.metricPrinSubmodule) : G.metricDivDeg D = 0 := by
  obtain ⟨d, D', hD', rfl⟩ := hD
  rw [G.metricDivDeg_ofSubdivide d D']
  exact (G.subdivide d).divDeg_eq_zero_of_mem_prinSubmodule hD'

end MetricGraph

/-! ### Nontrivial witnesses -/

section Witnesses

/-- A nontrivial two-vertex genus-`1` dual graph with one connecting edge between vertices `0` and
`1` and one self-loop at vertex `0`. -/
abbrev twoVertexLoopGraph : DualGraph.{0, 0} Empty where
  Vertex := Fin 2
  Edge := Fin 2
  endpoint e i := if e = 0 then (if i = 0 then 0 else 1) else 0
  genus _ := 0
  marking := Empty.elim
  connected v w := by
    fin_cases v <;> fin_cases w
    · exact .refl
    · exact .single ⟨0, .inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨0, .inr ⟨rfl, rfl⟩⟩
    · exact .refl

/-- `twoVertexLoopGraph` has a nontrivial vertex set (`0 ≠ 1`). -/
theorem nontrivial_vertex_twoVertexLoopGraph : Nontrivial twoVertexLoopGraph.Vertex :=
  ⟨⟨0, 1, by decide⟩⟩

/-- Vertex `0` of `twoVertexLoopGraph` has self-loop link multiplicity `2 ≠ 0`. -/
theorem halfEdgeLink_twoVertexLoopGraph_zero_zero :
    twoVertexLoopGraph.halfEdgeLink 0 0 = 2 := by
  rw [halfEdgeLink_def]; decide

/-- `twoVertexLoopGraph` has arithmetic genus `1`. -/
theorem arithmeticGenus_twoVertexLoopGraph : twoVertexLoopGraph.arithmeticGenus = 1 := by
  rw [arithmeticGenus_def, firstBetti_def]; decide

/-- Subdividing `twoVertexLoopGraph` by `2` eliminates all self-loops while preserving arithmetic
genus `1`. -/
theorem halfEdgeLink_subdivide_two_twoVertexLoopGraph
    (u : (twoVertexLoopGraph.subdivide 2).Vertex) :
    (twoVertexLoopGraph.subdivide 2).halfEdgeLink u u = 0 :=
  twoVertexLoopGraph.halfEdgeLink_subdivide_self_eq_zero le_rfl u

/-- Subdividing `twoVertexLoopGraph` by `2` preserves arithmetic genus `1`. -/
theorem arithmeticGenus_subdivide_two_twoVertexLoopGraph :
    (twoVertexLoopGraph.subdivide 2).arithmeticGenus = 1 := by
  rw [arithmeticGenus_subdivide, arithmeticGenus_twoVertexLoopGraph]

/-- Subdividing `cycle 3` by `2` preserves arithmetic genus `1`. -/
theorem arithmeticGenus_subdivide_two_cycle_three :
    ((cycle 3).subdivide 2).arithmeticGenus = 1 := by
  rw [arithmeticGenus_subdivide, arithmeticGenus_cycle]

/-- Subdividing `cycle 3` by `2` yields `6` vertices. -/
theorem card_vertex_subdivide_two_cycle_three :
    Fintype.card ((cycle 3).subdivide 2).Vertex = 6 := by
  rw [card_vertex_subdivide]; decide

/-- Subdividing `cycle 3` by `2` yields `6` edges. -/
theorem card_edge_subdivide_two_cycle_three :
    Fintype.card ((cycle 3).subdivide 2).Edge = 6 := by
  rw [card_edge_subdivide]; decide

/-- Positive nontrivial witness for `metricPrinSubmodule` on `cycle 3`: pushing forward the
extended principal divisor of `Pi.single 0 1` lies in `(cycle 3).metricPrinSubmodule`. -/
theorem metricDivisorOfSubdivide_prinDiv_mem_metricPrinSubmodule_cycle_three :
    (cycle 3).metricDivisorOfSubdivide 2
      ((cycle 3).subdivideExtend 2 ((cycle 3).prinDiv (Pi.single (0 : ZMod 3) 1))) ∈
        (cycle 3).metricPrinSubmodule :=
  (cycle 3).metricDivisorOfSubdivide_mem_metricPrinSubmodule 2
    ((cycle 3).subdivideExtend_mem_prinSubmodule 2 ((cycle 3).prinDiv_mem_prinSubmodule _))

/-- Negative nontrivial witness for `metricPrinSubmodule` on `cycle 3`: a degree-`1` point mass
cannot be a rational metric principal divisor. -/
theorem single_notMem_metricPrinSubmodule_cycle_three :
    Finsupp.single (Sum.inl (0 : ZMod 3) : MetricPoint (cycle 3)) 1 ∉
      (cycle 3).metricPrinSubmodule := fun h ↦ by
  have h0 := (cycle 3).metricDivDeg_eq_zero_of_mem_metricPrinSubmodule h
  rw [metricDivDeg_single] at h0; omega

end Witnesses

end DualGraph

end TauCeti
