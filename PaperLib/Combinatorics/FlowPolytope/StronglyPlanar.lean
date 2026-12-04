module

public import PaperLib.Combinatorics.FlowPolytope.Basic
public import PaperLib.Combinatorics.FlowPolytope.Volume
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Order.Cover

import Mathlib.Data.List.Chain
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Planar Posets, Truncated Duals, and Order–Flow Polytope Equivalences

Foundational theory of strongly planar posets, their Hasse-diagram truncated duals, and the
Mészáros–Morales–Striker integral equivalence between the order polytope of a strongly planar
poset and the unit-flow polytope of its truncated dual, together with its concrete instantiation
on every skew Young diagram poset `YoungDiagram.SkewCell inner outer`.

## Main declarations

- **Hasse cover edges and planar Hasse duals**: `Order.HasseEdge`, `Order.toBounded`,
  `Order.IsHasseChain`, `Order.PlanarHasseDual`, `Order.IsStronglyPlanar`.
- **Order-to-flow affine correspondence**: `Order.PlanarHasseDual.extend`,
  `Order.PlanarHasseDual.extendLin`, `Order.PlanarHasseDual.toFlowMap`,
  `Order.PlanarHasseDual.exists_prefix_weights_all`, `Order.PlanarHasseDual.ofFlowMap`,
  `Order.PlanarHasseDual.orderPolytope_bijection_flowPolytope`,
  `Order.PlanarHasseDual.lattice_affineSpan_bijection`,
  `Order.PlanarHasseDual.isIntegralEquiv_orderPolytope_flowPolytope`,
  `Order.PlanarHasseDual.integrallyEquivalent_orderPolytope_flowPolytope`.
- **Concrete witness**: `Order.finTwoPlanarHasseDual`, `Order.isStronglyPlanar_fin_two`.
-/

@[expose] public section

open Finset

namespace Order

/-! ### 1. Hasse Cover Edges and Planar Hasse Duals -/

section HasseEdge

/-- An edge of the Hasse diagram of the bounded poset `WithTop (WithBot P)`, directed from `u` to
`w` where `u ⋖ w`. -/
abbrev HasseEdge (P : Type*) [Preorder P] : Type _ :=
  { p : WithTop (WithBot P) × WithTop (WithBot P) // p.1 ⋖ p.2 }

/-- Canonical `Fintype` instance on `HasseEdge P` for a finite preorder `P`. -/
noncomputable instance instFintypeHasseEdge (P : Type*) [Preorder P] [Fintype P] :
    Fintype (HasseEdge P) := by
  classical
  exact Subtype.fintype _

/-- The lower endpoint of a Hasse cover edge `e : HasseEdge P`. -/
def HasseEdge.bot {P : Type*} [Preorder P] (e : HasseEdge P) : WithTop (WithBot P) :=
  e.1.1

/-- The upper endpoint of a Hasse cover edge `e : HasseEdge P`. -/
def HasseEdge.top {P : Type*} [Preorder P] (e : HasseEdge P) : WithTop (WithBot P) :=
  e.1.2

/-- Definitional characterization of `HasseEdge.bot`. -/
@[simp, grind =]
theorem HasseEdge.bot_def {P : Type*} [Preorder P] (e : HasseEdge P) :
    e.bot = e.1.1 := rfl

/-- Definitional characterization of `HasseEdge.top`. -/
@[simp, grind =]
theorem HasseEdge.top_def {P : Type*} [Preorder P] (e : HasseEdge P) :
    e.top = e.1.2 := rfl

/-- The endpoints of a `HasseEdge` satisfy the cover relation `e.bot ⋖ e.top`. -/
theorem HasseEdge.covBy {P : Type*} [Preorder P] (e : HasseEdge P) :
    e.bot ⋖ e.top := e.2

/-- Every `HasseEdge` is directed strictly upward (`e.bot < e.top`). -/
theorem HasseEdge.lt {P : Type*} [Preorder P] (e : HasseEdge P) :
    e.bot < e.top := e.2.lt

/-- Every `HasseEdge` satisfies `e.bot ≤ e.top`. -/
theorem HasseEdge.le {P : Type*} [Preorder P] (e : HasseEdge P) :
    e.bot ≤ e.top := e.2.le

/-- Inclusion of `P` into the bounded poset `WithTop (WithBot P)`. -/
def toBounded {P : Type*} (p : P) : WithTop (WithBot P) :=
  ((p : WithBot P) : WithTop (WithBot P))

/-- Definitional characterization of `Order.toBounded`. -/
@[grind =]
theorem toBounded_def {P : Type*} (p : P) :
    toBounded p = ((p : WithBot P) : WithTop (WithBot P)) := rfl

/-- Order embedding characterization for `Order.toBounded` under `≤`. -/
@[simp, grind =]
theorem toBounded_le_iff {P : Type*} [LE P] (p q : P) :
    toBounded p ≤ toBounded q ↔ p ≤ q := by
  simp [toBounded]

/-- Order embedding characterization for `Order.toBounded` under `<`. -/
@[simp, grind =]
theorem toBounded_lt_iff {P : Type*} [LT P] (p q : P) :
    toBounded p < toBounded q ↔ p < q := by
  simp [toBounded]

/-- Injectivity characterization for `Order.toBounded`. -/
@[simp]
theorem toBounded_inj {P : Type*} (p q : P) :
    toBounded p = toBounded q ↔ p = q := by
  simp [toBounded]

/-- Every element of `P` lies strictly above `⊥` in `WithTop (WithBot P)`. -/
theorem bot_lt_toBounded {P : Type*} [Preorder P] (p : P) :
    (⊥ : WithTop (WithBot P)) < toBounded p := by
  change ((⊥ : WithBot P) : WithTop (WithBot P)) < ((p : WithBot P) : WithTop (WithBot P))
  exact WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe p)

/-- `Order.toBounded p` is strictly above `⊥`, hence never equal to `⊥`. -/
@[simp]
theorem toBounded_ne_bot {P : Type*} [Preorder P] (p : P) :
    toBounded p ≠ (⊥ : WithTop (WithBot P)) :=
  (bot_lt_toBounded p).ne'

/-- Every element of `P` lies strictly below `⊤` in `WithTop (WithBot P)`. -/
theorem toBounded_lt_top {P : Type*} [Preorder P] (p : P) :
    toBounded p < (⊤ : WithTop (WithBot P)) :=
  WithTop.coe_lt_top _

/-- `Order.toBounded p` is strictly below `⊤`, hence never equal to `⊤`. -/
@[simp]
theorem toBounded_ne_top {P : Type*} [Preorder P] (p : P) :
    toBounded p ≠ (⊤ : WithTop (WithBot P)) :=
  (toBounded_lt_top p).ne

/-- Predicate asserting that `L` is a valid edge chain from `a` to `b` in `WithTop (WithBot P)`. -/
def IsHasseChain {P : Type*} [Preorder P] (L : List (HasseEdge P))
    (a b : WithTop (WithBot P)) : Prop :=
  L ≠ [] ∧
    List.IsChain (fun e₁ e₂ : HasseEdge P ↦ e₁.top = e₂.bot) L ∧
    (L.head?.map HasseEdge.bot = some a) ∧
    (L.getLast?.map HasseEdge.top = some b)

/-- Definitional characterization of `Order.IsHasseChain`. -/
theorem isHasseChain_def {P : Type*} [Preorder P] (L : List (HasseEdge P))
    (a b : WithTop (WithBot P)) :
    IsHasseChain L a b =
      (L ≠ [] ∧
        List.IsChain (fun e₁ e₂ : HasseEdge P ↦ e₁.top = e₂.bot) L ∧
        L.head?.map HasseEdge.bot = some a ∧
        L.getLast?.map HasseEdge.top = some b) := rfl

/-- Predicate characterization of `Order.IsHasseChain`. -/
@[simp, grind =]
theorem isHasseChain_iff {P : Type*} [Preorder P] (L : List (HasseEdge P))
    (a b : WithTop (WithBot P)) :
    IsHasseChain L a b ↔
      L ≠ [] ∧
        List.IsChain (fun e₁ e₂ : HasseEdge P ↦ e₁.top = e₂.bot) L ∧
        L.head?.map HasseEdge.bot = some a ∧
        L.getLast?.map HasseEdge.top = some b := Iff.rfl

/-- A truncated dual of the Hasse diagram of `WithTop (WithBot P)` together with an upward planar
embedding `pos : WithTop (WithBot P) → ℝ × ℝ`. -/
@[ext]
structure PlanarHasseDual (P : Type*) [PartialOrder P] where
  /-- Number of interior faces beyond the source face `0` and sink face `numIntFaces + 1`. -/
  numIntFaces : ℕ
  /-- The ordered directed multigraph `G_P` on `Fin (numIntFaces + 2)` with edges `HasseEdge P`. -/
  graph : FlowPolytope.OrderedDigraph (numIntFaces + 2) (HasseEdge P)
  /-- Upward planar coordinate embedding of `WithTop (WithBot P)` into `ℝ × ℝ`. -/
  pos : WithTop (WithBot P) → ℝ × ℝ
  /-- Strict monotonicity of the vertical coordinate along the poset order. -/
  pos_strictMono_y : ∀ ⦃u v : WithTop (WithBot P)⦄, u < v → (pos u).2 < (pos v).2
  /-- Injectivity of the planar embedding on vertices of `WithTop (WithBot P)`. -/
  pos_injective : Function.Injective pos
  /-- Leftmost maximal chain of `WithTop (WithBot P)` bounding the source face `0`. -/
  leftChain : List (HasseEdge P)
  /-- Rightmost maximal chain of `WithTop (WithBot P)` bounding the sink face `Fin.last`. -/
  rightChain : List (HasseEdge P)
  /-- Bottom poset vertex of each interior face `v`. -/
  faceBot : Fin numIntFaces → WithTop (WithBot P)
  /-- Top poset vertex of each interior face `v`. -/
  faceTop : Fin numIntFaces → WithTop (WithBot P)
  /-- Left boundary chain of each interior face `v` (incoming edges into `v + 1`). -/
  inChain : Fin numIntFaces → List (HasseEdge P)
  /-- Right boundary chain of each interior face `v` (outgoing edges from `v + 1`). -/
  outChain : Fin numIntFaces → List (HasseEdge P)
  /-- Face `0` has no incoming edges. -/
  inEdges_zero_empty : ∀ e : HasseEdge P, graph.dst e ≠ 0
  /-- `leftChain` has no duplicate edges. -/
  leftChain_nodup : leftChain.Nodup
  /-- `leftChain` is a Hasse chain from `⊥` to `⊤`. -/
  leftChain_valid : IsHasseChain leftChain ⊥ ⊤
  /-- `leftChain` consists precisely of the outgoing edges from face `0`. -/
  mem_leftChain_iff : ∀ e : HasseEdge P, e ∈ leftChain ↔ graph.src e = 0
  /-- Sink face `Fin.last (numIntFaces + 1)` has no outgoing edges. -/
  outEdges_last_empty : ∀ e : HasseEdge P, graph.src e ≠ Fin.last (numIntFaces + 1)
  /-- `rightChain` has no duplicate edges. -/
  rightChain_nodup : rightChain.Nodup
  /-- `rightChain` is a Hasse chain from `⊥` to `⊤`. -/
  rightChain_valid : IsHasseChain rightChain ⊥ ⊤
  /-- `rightChain` consists precisely of the incoming edges into the sink face. -/
  mem_rightChain_iff :
    ∀ e : HasseEdge P, e ∈ rightChain ↔ graph.dst e = Fin.last (numIntFaces + 1)
  /-- Each `inChain v` has no duplicate edges. -/
  inChain_nodup : ∀ v : Fin numIntFaces, (inChain v).Nodup
  /-- Each `inChain v` is a Hasse chain from `faceBot v` to `faceTop v`. -/
  inChain_valid : ∀ v : Fin numIntFaces, IsHasseChain (inChain v) (faceBot v) (faceTop v)
  /-- `inChain v` consists precisely of the incoming edges into interior face `v + 1`. -/
  mem_inChain_iff :
    ∀ (v : Fin numIntFaces) (e : HasseEdge P), e ∈ inChain v ↔ graph.dst e = v.succ.castSucc
  /-- Each `outChain v` has no duplicate edges. -/
  outChain_nodup : ∀ v : Fin numIntFaces, (outChain v).Nodup
  /-- Each `outChain v` is a Hasse chain from `faceBot v` to `faceTop v`. -/
  outChain_valid : ∀ v : Fin numIntFaces, IsHasseChain (outChain v) (faceBot v) (faceTop v)
  /-- `outChain v` consists precisely of the outgoing edges from interior face `v + 1`. -/
  mem_outChain_iff :
    ∀ (v : Fin numIntFaces) (e : HasseEdge P), e ∈ outChain v ↔ graph.src e = v.succ.castSucc
  /-- Internal vertices of `outChain v` have not appeared as endpoints of earlier edges. -/
  fresh_internal :
    ∀ (v : Fin numIntFaces) (e : HasseEdge P),
      e ∈ outChain v → e.top ≠ faceTop v →
        ∀ (f : HasseEdge P), graph.src f < v.succ.castSucc → f.bot ≠ e.top ∧ f.top ≠ e.top

/-- A finite partial order `P` is strongly planar if it admits a planar Hasse dual and upward
planar embedding. -/
def IsStronglyPlanar (P : Type*) [PartialOrder P] : Prop :=
  Nonempty (PlanarHasseDual P)

/-- Definitional characterization of `Order.IsStronglyPlanar`. -/
theorem isStronglyPlanar_def (P : Type*) [PartialOrder P] :
    IsStronglyPlanar P = Nonempty (PlanarHasseDual P) := rfl

/-- Predicate characterization of `Order.IsStronglyPlanar`. -/
@[simp, grind =]
theorem isStronglyPlanar_iff (P : Type*) [PartialOrder P] :
    IsStronglyPlanar P ↔ Nonempty (PlanarHasseDual P) := Iff.rfl

end HasseEdge

/-! ### 2. Affine Order–Flow Equivalence (Mészáros–Morales–Striker Theorem 3.14) -/

section ChainHelpers

variable {P : Type*} [PartialOrder P]

private lemma telescope_hasseChain {L : List (HasseEdge P)}
    {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b) (ψ : WithTop (WithBot P) → ℝ) :
    (L.map (fun e ↦ ψ e.top - ψ e.bot)).sum = ψ b - ψ a := by
  rcases hL with ⟨hne, hchain, hhead, hlast⟩
  induction L generalizing a with
  | nil => exact absurd rfl hne
  | cons e L ih =>
    cases L with
    | nil =>
      simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hhead, hlast]
    | cons e' L =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
      rw [List.isChain_cons_cons] at hchain
      have hhead' : Option.map HasseEdge.bot (e' :: L).head? = some e.top := by
        simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
      have ih' := ih (List.cons_ne_nil e' L) hchain.2 hhead' (by simpa using hlast)
      rw [List.map_cons, List.sum_cons, ih', hhead]
      ring

private lemma sum_filter_eq_list_sum {E : Type*} [Fintype E]
    (L : List E) (hnd : L.Nodup) (p : E → Prop) [DecidablePred p]
    (hmem : ∀ e : E, e ∈ L ↔ p e) (f : E → ℝ) :
    (∑ e ∈ Finset.univ.filter p, f e) = (L.map f).sum := by
  classical
  have hset : Finset.univ.filter p = L.toFinset := by
    ext e
    simp [hmem e]
  rw [hset, List.sum_toFinset _ hnd]

private lemma exists_hasseChain_to_of_finite [Finite P]
    (u : WithTop (WithBot P)) (hu : u ≠ ⊥) :
    ∃ L : List (HasseEdge P), IsHasseChain L ⊥ u := by
  classical
  have _ : Fintype P := Fintype.ofFinite P
  let countBelow : WithTop (WithBot P) → ℕ :=
    fun v ↦ (Finset.univ.filter (fun w : WithTop (WithBot P) ↦ w < v)).card
  have hrec : ∀ (n : ℕ) (v : WithTop (WithBot P)),
      countBelow v = n → v ≠ ⊥ → ∃ L : List (HasseEdge P), IsHasseChain L ⊥ v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hcnt hv
      let S : Finset (WithTop (WithBot P)) := Finset.univ.filter (fun w ↦ w < v)
      have hSne : S.Nonempty := ⟨⊥, by simp [S, lt_of_le_of_ne bot_le hv.symm]⟩
      obtain ⟨w, hwS, hwmax⟩ := S.exists_maximal hSne
      have hw_lt : w < v := (Finset.mem_filter.mp hwS).2
      have hcov : w ⋖ v := ⟨hw_lt, fun z hwz hzv ↦
        not_lt_of_ge (hwmax (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv⟩) hwz.le) hwz⟩
      by_cases hw_bot : w = ⊥
      · subst hw_bot
        exact ⟨[⟨(⊥, v), hcov⟩], List.cons_ne_nil _ _, List.isChain_singleton _, rfl, rfl⟩
      · have hlt_cnt : countBelow w < countBelow v := by
          refine Finset.card_lt_card ⟨fun x hx ↦ ?_, Finset.not_subset.mpr ⟨w, hwS, ?_⟩⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.trans hw_lt
          · simp
        obtain ⟨L₁, hL₁ne, hL₁ch, hL₁head, hL₁last⟩ :=
          ih (countBelow w) (hcnt ▸ hlt_cnt) w rfl hw_bot
        refine ⟨L₁ ++ [⟨(w, v), hcov⟩], by simp, ?_, ?_, by simp⟩
        · rw [List.isChain_append]
          refine ⟨hL₁ch, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
          rw [List.getLast?_eq_some_getLast hL₁ne] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [List.getLast?_eq_some_getLast hL₁ne, Option.map_some, Option.some.injEq] at hL₁last
          subst hx; subst hy
          exact hL₁last
        · cases L₁ with
          | nil => exact absurd rfl hL₁ne
          | cons e₁ t₁ => simpa using hL₁head
  exact hrec (countBelow u) u rfl hu

private lemma isHasseChain_strictMono
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b) :
    a < b ∧ ∀ e ∈ L, a ≤ e.bot ∧ e.top ≤ b := by
  rcases hL with ⟨hne, hchain, hhead, hlast⟩
  induction L generalizing a with
  | nil => exact absurd rfl hne
  | cons e L ih =>
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    cases L with
    | nil =>
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
      refine ⟨hhead ▸ hlast ▸ e.lt, fun e' he' ↦ ?_⟩
      simp only [List.mem_singleton] at he'
      subst he'
      exact ⟨hhead.symm.le, hlast.le⟩
    | cons e' L =>
      rw [List.isChain_cons_cons] at hchain
      have hhead' : Option.map HasseEdge.bot (e' :: L).head? = some e.top := by
        simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
      obtain ⟨hlt, hmem⟩ := ih (List.cons_ne_nil _ _) hchain.2 hhead' (by simpa using hlast)
      refine ⟨(hhead ▸ e.lt).trans hlt, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · exact ⟨hhead.symm.le, hlt.le⟩
      · exact ⟨(hhead ▸ e.le).trans (hmem x hx_tail).1, (hmem x hx_tail).2⟩

private lemma isHasseChain_vertex_order
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b) :
    a < b :=
  (isHasseChain_strictMono hL).1

private lemma isHasseChain_mem_bounds
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b)
    {e : HasseEdge P} (he : e ∈ L) : a ≤ e.bot ∧ e.top ≤ b :=
  (isHasseChain_strictMono hL).2 e he

private lemma isHasseChain_nodup_of_valid
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b) :
    L.Nodup := by
  rcases hL with ⟨hne, hchain, hhead, hlast⟩
  induction L generalizing a with
  | nil => exact List.nodup_nil
  | cons e L ih =>
    cases L with
    | nil => exact List.nodup_singleton e
    | cons e' L =>
      rw [List.isChain_cons_cons] at hchain
      have hhead' : Option.map HasseEdge.bot (e' :: L).head? = some e.top := by
        simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
      have htail : IsHasseChain (e' :: L) e.top b :=
        ⟨List.cons_ne_nil _ _, hchain.2, hhead', by simpa using hlast⟩
      rw [List.nodup_cons]
      refine ⟨fun he_mem ↦ ?_, ih (List.cons_ne_nil _ _) hchain.2 hhead' (by simpa using hlast)⟩
      have hbd := isHasseChain_mem_bounds htail he_mem
      exact not_lt_of_ge hbd.1 e.lt

private lemma isHasseChain_mem_linear
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b)
    {e₁ e₂ : HasseEdge P} (h₁ : e₁ ∈ L) (h₂ : e₂ ∈ L) :
    e₁ = e₂ ∨ e₁.top ≤ e₂.bot ∨ e₂.top ≤ e₁.bot := by
  induction L generalizing a with
  | nil => simp at h₁
  | cons e L ih =>
    rcases hL with ⟨_, hchain, _, hlast⟩
    have htail_of : ∀ (e' : HasseEdge P) (L' : List (HasseEdge P)), L = e' :: L' →
        IsHasseChain (e' :: L') e.top b := fun e' L' hEq ↦ by
      subst hEq
      rw [List.isChain_cons_cons] at hchain
      refine ⟨List.cons_ne_nil _ _, hchain.2, ?_, by simpa using hlast⟩
      simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
    rcases List.mem_cons.mp h₁ with rfl | h₁_tail <;>
    rcases List.mem_cons.mp h₂ with rfl | h₂_tail
    · exact Or.inl rfl
    · cases L with
      | nil => simp at h₂_tail
      | cons e' L' => exact Or.inr (Or.inl (isHasseChain_mem_bounds (htail_of e' L' rfl) h₂_tail).1)
    · cases L with
      | nil => simp at h₁_tail
      | cons e' L' => exact Or.inr (Or.inr (isHasseChain_mem_bounds (htail_of e' L' rfl) h₁_tail).1)
    · cases L with
      | nil => simp at h₁_tail
      | cons e' L' => exact ih (htail_of e' L' rfl) h₁_tail h₂_tail

private lemma isHasseChain_exists_prev
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b)
    {e : HasseEdge P} (he : e ∈ L) (hne : e.bot ≠ a) :
    ∃ e' ∈ L, e'.top = e.bot := by
  induction L generalizing a with
  | nil => simp at he
  | cons x t ih =>
    rcases hL with ⟨_, hchain, hhead, hlast⟩
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    rcases List.mem_cons.mp he with rfl | he_t
    · exact absurd hhead hne
    · cases t with
      | nil => simp at he_t
      | cons y t' =>
        rw [List.isChain_cons_cons] at hchain
        rcases List.mem_cons.mp he_t with rfl | he_t'
        · exact ⟨x, List.mem_cons_self, hchain.1⟩
        · have hhead' : Option.map HasseEdge.bot (y :: t').head? = some x.top := by
            simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hchain.1.symm
          have htail : IsHasseChain (y :: t') x.top b :=
            ⟨List.cons_ne_nil _ _, hchain.2, hhead', by simpa using hlast⟩
          by_cases hy : e.bot = x.top
          · exact ⟨x, List.mem_cons_self, hy.symm⟩
          · obtain ⟨e', he', he'_top⟩ := ih htail (List.mem_cons_of_mem y he_t') hy
            exact ⟨e', List.mem_cons_of_mem x he', he'_top⟩

private def listSumLin {E : Type*} (L : List E) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun fl := (L.map fl).sum
  map_add' fl₁ fl₂ := by
    change (L.map (fun e ↦ fl₁ e + fl₂ e)).sum = (L.map fl₁).sum + (L.map fl₂).sum
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons e t ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
  map_smul' r fl := by
    change (L.map (fun e ↦ r * fl e)).sum = r * (L.map fl).sum
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
    | cons e t ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

private lemma listSumLin_intCast {E : Type*} (L : List E) {fl : E → ℝ} {z : E → ℤ}
    (hfl : ∀ e, fl e = (z e : ℝ)) : ∃ m : ℤ, listSumLin L fl = (m : ℝ) := by
  refine ⟨(L.map z).sum, ?_⟩
  change (L.map fl).sum = ((L.map z).sum : ℝ)
  induction L with
  | nil => simp
  | cons e t ih => simp [hfl e, ih]

private lemma sum_linearMap_hasseChain
    {L : List (HasseEdge P)} {a b : WithTop (WithBot P)} (hL : IsHasseChain L a b)
    (c : WithTop (WithBot P) → (HasseEdge P → ℝ) → ℝ)
    (fl : HasseEdge P → ℝ)
    (hc : ∀ e ∈ L, c e.top fl - c e.bot fl = fl e) :
    c b fl - c a fl = (L.map fl).sum := by
  have hmap : L.map fl = L.map (fun e ↦ c e.top fl - c e.bot fl) :=
    List.map_congr_left fun e he ↦ (hc e he).symm
  rw [hmap, telescope_hasseChain hL (fun u ↦ c u fl)]

private noncomputable def chainFilter (L : List (HasseEdge P))
    (u : WithTop (WithBot P)) : List (HasseEdge P) :=
  L.filter (fun x ↦ @decide (x.top ≤ u) (Classical.propDecidable _))

private lemma mem_chainFilter_iff {L : List (HasseEdge P)} {u : WithTop (WithBot P)}
    {x : HasseEdge P} : x ∈ chainFilter L u ↔ x ∈ L ∧ x.top ≤ u := by
  unfold chainFilter
  rw [List.mem_filter]
  exact and_congr_right fun _ ↦ @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma chainFilter_nodup {L : List (HasseEdge P)} {a b : WithTop (WithBot P)}
    (hL : IsHasseChain L a b) (u : WithTop (WithBot P)) : (chainFilter L u).Nodup := by
  unfold chainFilter
  exact (isHasseChain_nodup_of_valid hL).filter _

private lemma chainFilter_start {L : List (HasseEdge P)} {a b : WithTop (WithBot P)}
    (hL : IsHasseChain L a b) : chainFilter L a = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro x hx
  rcases mem_chainFilter_iff.mp hx with ⟨hxL, hle⟩
  exact not_lt_of_ge hle ((isHasseChain_mem_bounds hL hxL).1.trans_lt x.lt)

private lemma chainFilter_diff {L : List (HasseEdge P)} {a b : WithTop (WithBot P)}
    (hL : IsHasseChain L a b) {e : HasseEdge P} (heL : e ∈ L) (fl : HasseEdge P → ℝ) :
    listSumLin (chainFilter L e.top) fl - listSumLin (chainFilter L e.bot) fl = fl e := by
  classical
  have hsub_fin : (chainFilter L e.top).toFinset = insert e (chainFilter L e.bot).toFinset := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert, mem_chainFilter_iff]
    constructor
    · rintro ⟨hxL, hxtop⟩
      rcases isHasseChain_mem_linear hL hxL heL with rfl | hxb | hex
      · exact Or.inl rfl
      · exact Or.inr ⟨hxL, hxb⟩
      · exact absurd (hxtop.trans_lt (hex.trans_lt x.lt)) (lt_irrefl _)
    · rintro (rfl | ⟨hxL, hxbot⟩)
      · exact ⟨heL, le_rfl⟩
      · exact ⟨hxL, hxbot.trans e.le⟩
  have he_notMem : e ∉ (chainFilter L e.bot).toFinset := by
    rw [List.mem_toFinset, mem_chainFilter_iff]
    exact fun ⟨_, hle⟩ ↦ not_lt_of_ge hle e.lt
  change ((chainFilter L e.top).map fl).sum - ((chainFilter L e.bot).map fl).sum = fl e
  rw [← List.sum_toFinset _ (chainFilter_nodup hL e.top),
    ← List.sum_toFinset _ (chainFilter_nodup hL e.bot), hsub_fin, Finset.sum_insert he_notMem]
  ring

end ChainHelpers

namespace PlanarHasseDual

section ExtendOnly

variable {P : Type*}

/-- Extension of a vector `x : P → ℝ` to `WithTop (WithBot P) → ℝ` sending `⊥ ↦ 0` and
`⊤ ↦ 1`. -/
def extend (x : P → ℝ) : WithTop (WithBot P) → ℝ
  | ⊤ => 1
  | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
  | (((p : P) : WithBot P) : WithTop (WithBot P)) => x p

/-- Value of `Order.PlanarHasseDual.extend x` at `⊥`. -/
@[simp, grind =]
theorem extend_bot (x : P → ℝ) : extend x (⊥ : WithTop (WithBot P)) = 0 := rfl

/-- Value of `Order.PlanarHasseDual.extend x` at `⊤`. -/
@[simp, grind =]
theorem extend_top (x : P → ℝ) : extend x (⊤ : WithTop (WithBot P)) = 1 := rfl

/-- Value of `Order.PlanarHasseDual.extend x` on embedded elements `toBounded p`. -/
@[simp, grind =]
theorem extend_toBounded (x : P → ℝ) (p : P) : extend x (toBounded p) = x p := rfl

private lemma extend_vadd (x y : P → ℝ) (u : WithTop (WithBot P)) :
    extend (y + x) u = extend x u +
      (match u with
       | ⊤ => 0
       | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
       | (((p : P) : WithBot P) : WithTop (WithBot P)) => y p) := by
  cases u with
  | top => simp [extend]
  | coe u =>
    cases u with
    | bot => simp [extend]
    | coe p => simp [extend, add_comm]

private lemma extend_sub_zero_linear (v : P → ℝ) (u : WithTop (WithBot P)) :
    extend v u - extend (0 : P → ℝ) u =
      match u with
      | ⊤ => 0
      | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
      | (((p : P) : WithBot P) : WithTop (WithBot P)) => v p := by
  cases u with
  | top => simp [extend]
  | coe u =>
    cases u with
    | bot => simp [extend]
    | coe p => simp [extend]

/-- Linear part of `extend`, sending `⊤ ↦ 0`, `⊥ ↦ 0`, and `toBounded p ↦ v p`. -/
def extendLin (v : P → ℝ) : WithTop (WithBot P) → ℝ
  | ⊤ => 0
  | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
  | (((p : P) : WithBot P) : WithTop (WithBot P)) => v p

private lemma extend_vadd' (x v : P → ℝ) (u : WithTop (WithBot P)) :
    extend (v + x) u = extend x u + extendLin v u := by
  cases u with
  | top => simp [extend, extendLin]
  | coe u =>
    cases u with
    | bot => simp [extend, extendLin]
    | coe p => simp [extend, extendLin, add_comm]

private lemma extendLin_add (u v : P → ℝ) (w : WithTop (WithBot P)) :
    extendLin (u + v) w = extendLin u w + extendLin v w := by
  cases w with
  | top => simp [extendLin]
  | coe w =>
    cases w with
    | bot => simp [extendLin]
    | coe p => simp [extendLin]

private lemma extendLin_smul (r : ℝ) (v : P → ℝ) (w : WithTop (WithBot P)) :
    extendLin (r • v) w = r * extendLin v w := by
  cases w with
  | top => simp [extendLin]
  | coe w =>
    cases w with
    | bot => simp [extendLin]
    | coe p => simp [extendLin]

end ExtendOnly

section ExtendAndToFlow

variable {P : Type*} [PartialOrder P]

private lemma extend_monotone_of_mem_orderPolytope {x : P → ℝ} (hx : x ∈ Order.orderPolytope P) :
    Monotone (extend x) := by
  intro u v huv
  cases u with
  | top =>
    rw [top_le_iff.mp huv]
  | coe u =>
    cases u with
    | bot =>
      cases v with
      | top => simp
      | coe v =>
        cases v with
        | bot => simp
        | coe q => simpa [extend] using (hx.1 q).1
    | coe p =>
      cases v with
      | top => simpa [extend] using (hx.1 p).2
      | coe v =>
        cases v with
        | bot => exact absurd huv (WithTop.coe_le_coe.not.mpr (WithBot.not_coe_le_bot p))
        | coe q => exact hx.2 (WithTop.coe_le_coe.mp huv |> WithBot.coe_le_coe.mp)

private lemma mem_orderPolytope_of_extend_monotone {x : P → ℝ} (hmono : Monotone (extend x)) :
    x ∈ Order.orderPolytope P := by
  refine ⟨fun p ↦ ⟨?_, ?_⟩, fun p q hpq ↦ ?_⟩
  · exact hmono (bot_lt_toBounded p).le
  · exact hmono (toBounded_lt_top p).le
  · exact hmono ((toBounded_le_iff p q).mpr hpq)

/-- The affine map `Φ : (P → ℝ) →ᵃ[ℝ] (HasseEdge P → ℝ)` sending `x` to the edge-difference flow
`e ↦ extend x e.top - extend x e.bot`. -/
def toFlowMap (_D : PlanarHasseDual P) : (P → ℝ) →ᵃ[ℝ] (HasseEdge P → ℝ) where
  toFun x e := extend x e.top - extend x e.bot
  linear :=
    { toFun := fun v e ↦ extendLin v e.top - extendLin v e.bot
      map_add' := fun u v ↦ funext fun e ↦ by
        simp only [Pi.add_apply, extendLin_add]
        ring
      map_smul' := fun r v ↦ funext fun e ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendLin_smul]
        ring }
  map_vadd' x v := funext fun e ↦ by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    rw [extend_vadd' x v e.top, extend_vadd' x v e.bot]
    ring

/-- Evaluation formula for `Order.PlanarHasseDual.toFlowMap`. -/
@[simp, grind =]
theorem toFlowMap_apply (D : PlanarHasseDual P) (x : P → ℝ) (e : HasseEdge P) :
    D.toFlowMap x e = extend x e.top - extend x e.bot := rfl

/-- `D.toFlowMap` is injective on `P → ℝ` when `P` is finite. -/
theorem toFlowMap_injective (D : PlanarHasseDual P) [Finite P] :
    Function.Injective D.toFlowMap := by
  intro x y hxy
  have hdiff : ∀ e : HasseEdge P,
      extend x e.top - extend x e.bot = extend y e.top - extend y e.bot :=
    fun e ↦ congrFun hxy e
  funext p
  obtain ⟨L, hL⟩ := exists_hasseChain_to_of_finite (toBounded p) (bot_lt_toBounded p).ne'
  have hx := telescope_hasseChain hL (extend x)
  have hy := telescope_hasseChain hL (extend y)
  have hsum : (L.map (fun e ↦ extend x e.top - extend x e.bot)).sum =
      (L.map (fun e ↦ extend y e.top - extend y e.bot)).sum :=
    congrArg List.sum (List.map_congr_left fun e _ ↦ hdiff e)
  rw [hx, hy] at hsum
  have hx0 : extend x (⊥ : WithTop (WithBot P)) = 0 := rfl
  have hy0 : extend y (⊥ : WithTop (WithBot P)) = 0 := rfl
  rw [extend_toBounded, extend_toBounded, hx0, hy0] at hsum
  linarith

end ExtendAndToFlow

section FiniteDual

variable {P : Type*} [PartialOrder P] [Fintype P] (D : PlanarHasseDual P)

private lemma realNetFlow_toFlowMap_eq (x : P → ℝ) (v : Fin (D.numIntFaces + 2)) :
    FlowPolytope.realNetFlow D.graph.src D.graph.dst (D.toFlowMap x) v =
      FlowPolytope.unitNetFlow D.numIntFaces v := by
  classical
  simp only [FlowPolytope.realNetFlow_def]
  refine Fin.cases ?_ (fun i ↦ ?_) v
  · have hout : (∑ e ∈ Finset.univ.filter (fun e ↦ D.graph.src e = 0), D.toFlowMap x e) =
        extend x ⊤ - extend x ⊥ := by
      rw [sum_filter_eq_list_sum D.leftChain D.leftChain_nodup _ D.mem_leftChain_iff]
      exact telescope_hasseChain D.leftChain_valid (extend x)
    have hin : Finset.univ.filter (fun e : HasseEdge P ↦ D.graph.dst e = 0) = ∅ := by
      ext e
      simp [D.inEdges_zero_empty e]
    rw [hout, hin, Finset.sum_empty]
    have hx0 : extend x (⊥ : WithTop (WithBot P)) = 0 := rfl
    rw [extend_top, hx0, FlowPolytope.unitNetFlow_zero]
    ring
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hsucc : (Fin.last D.numIntFaces).succ = Fin.last (D.numIntFaces + 1) := rfl
      rw [hsucc]
      have hout : Finset.univ.filter (fun e : HasseEdge P ↦
          D.graph.src e = Fin.last (D.numIntFaces + 1)) = ∅ := by
        ext e
        simp [D.outEdges_last_empty e]
      have hin : (∑ e ∈ Finset.univ.filter (fun e ↦
            D.graph.dst e = Fin.last (D.numIntFaces + 1)), D.toFlowMap x e) =
          extend x ⊤ - extend x ⊥ := by
        rw [sum_filter_eq_list_sum D.rightChain D.rightChain_nodup _ D.mem_rightChain_iff]
        exact telescope_hasseChain D.rightChain_valid (extend x)
      have hx0 : extend x (⊥ : WithTop (WithBot P)) = 0 := rfl
      rw [hout, Finset.sum_empty, hin, extend_top, hx0, FlowPolytope.unitNetFlow_last]
      ring
    · have hsucc_cast : j.succ.castSucc = j.castSucc.succ := rfl
      rw [← hsucc_cast]
      have hout : (∑ e ∈ Finset.univ.filter (fun e ↦ D.graph.src e = j.succ.castSucc),
            D.toFlowMap x e) =
          extend x (D.faceTop j) - extend x (D.faceBot j) := by
        rw [sum_filter_eq_list_sum (D.outChain j) (D.outChain_nodup j) _ (D.mem_outChain_iff j)]
        exact telescope_hasseChain (D.outChain_valid j) (extend x)
      have hin : (∑ e ∈ Finset.univ.filter (fun e ↦ D.graph.dst e = j.succ.castSucc),
            D.toFlowMap x e) =
          extend x (D.faceTop j) - extend x (D.faceBot j) := by
        rw [sum_filter_eq_list_sum (D.inChain j) (D.inChain_nodup j) _ (D.mem_inChain_iff j)]
        exact telescope_hasseChain (D.inChain_valid j) (extend x)
      rw [hout, hin, sub_self]
      have hne0 : j.succ.castSucc ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hne_last : j.succ.castSucc ≠ Fin.last (D.numIntFaces + 1) :=
        Fin.castSucc_ne_last j.succ
      rw [FlowPolytope.unitNetFlow_of_ne_zero_ne_last D.numIntFaces hne0 hne_last]

/-- Every point of `Order.orderPolytope P` maps under `D.toFlowMap` into the unit-flow polytope of
`D.graph`. -/
theorem toFlowMap_mem_realFlowPolytope {x : P → ℝ} (hx : x ∈ Order.orderPolytope P) :
    D.toFlowMap x ∈
      FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
        (FlowPolytope.unitNetFlow D.numIntFaces) := by
  refine ⟨fun e ↦ ?_, fun v ↦ D.realNetFlow_toFlowMap_eq x v⟩
  exact sub_nonneg.mpr (extend_monotone_of_mem_orderPolytope hx e.le)

private lemma exists_prefix_weights_base :
    ∃ coeff : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ,
      (∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
        (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff u fl = (m : ℝ)) ∧
      (coeff ⊥ = 0) ∧
      (∀ fl, FlowPolytope.realNetFlow D.graph.src D.graph.dst fl 0 =
          FlowPolytope.unitNetFlow D.numIntFaces 0 →
        coeff ⊤ fl = 1) ∧
      (∀ e : HasseEdge P, (D.graph.src e).val < 1 →
        ∀ fl : HasseEdge P → ℝ, coeff e.top fl - coeff e.bot fl = fl e) := by
  classical
  let pref := chainFilter D.leftChain
  let coeff : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ := fun u ↦ listSumLin (pref u)
  have hint : ∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
      (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff u fl = (m : ℝ) :=
    fun u _ _ hfl ↦ listSumLin_intCast (pref u) hfl
  have hbot : coeff ⊥ = 0 := by
    refine LinearMap.ext fun fl ↦ ?_
    change ((pref ⊥).map fl).sum = 0
    simp [pref, chainFilter_start D.leftChain_valid]
  have hedge : ∀ e : HasseEdge P, (D.graph.src e).val < 1 →
      ∀ fl : HasseEdge P → ℝ, coeff e.top fl - coeff e.bot fl = fl e := fun e he_src fl ↦ by
    have heL : e ∈ D.leftChain := (D.mem_leftChain_iff e).mpr (Fin.ext (Nat.lt_one_iff.mp he_src))
    exact chainFilter_diff D.leftChain_valid heL fl
  have htop : ∀ fl, FlowPolytope.realNetFlow D.graph.src D.graph.dst fl 0 =
      FlowPolytope.unitNetFlow D.numIntFaces 0 → coeff ⊤ fl = 1 := by
    intro fl hfl
    have hbot_val : coeff ⊥ fl = 0 := by rw [hbot]; rfl
    have hsum := sum_linearMap_hasseChain D.leftChain_valid (fun u fl' ↦ coeff u fl') fl
      (fun e he ↦ hedge e (by rw [(D.mem_leftChain_iff e).mp he]; simp) fl)
    rw [hbot_val, sub_zero] at hsum
    have hnet : (D.leftChain.map fl).sum =
        FlowPolytope.realNetFlow D.graph.src D.graph.dst fl 0 := by
      rw [FlowPolytope.realNetFlow_def]
      have hin_empty : Finset.univ.filter (fun e : HasseEdge P ↦ D.graph.dst e = 0) = ∅ := by
        ext e; simp [D.inEdges_zero_empty e]
      rw [hin_empty, Finset.sum_empty, sub_zero,
        sum_filter_eq_list_sum D.leftChain D.leftChain_nodup _ D.mem_leftChain_iff]
    rw [hsum, hnet, hfl, FlowPolytope.unitNetFlow_zero]
  exact ⟨coeff, hint, hbot, htop, hedge⟩

private lemma exists_prefix_weights_step
    (k : ℕ) (hk : k < D.numIntFaces)
    (coeff : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ)
    (hint : ∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
      (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff u fl = (m : ℝ))
    (hbot : coeff ⊥ = 0)
    (htop : ∀ fl, (∀ v : Fin (D.numIntFaces + 2), v.val < k + 1 →
        FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
          FlowPolytope.unitNetFlow D.numIntFaces v) →
      coeff ⊤ fl = 1)
    (hedge : ∀ e : HasseEdge P, (D.graph.src e).val < k + 1 →
      ∀ fl : HasseEdge P → ℝ,
        (∀ v : Fin (D.numIntFaces + 2), v.val < k + 1 →
          FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
            FlowPolytope.unitNetFlow D.numIntFaces v) →
        coeff e.top fl - coeff e.bot fl = fl e) :
    ∃ coeff' : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ,
      (∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
        (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff' u fl = (m : ℝ)) ∧
      (coeff' ⊥ = 0) ∧
      (∀ fl, (∀ v : Fin (D.numIntFaces + 2), v.val < k + 2 →
          FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
            FlowPolytope.unitNetFlow D.numIntFaces v) →
        coeff' ⊤ fl = 1) ∧
      (∀ e : HasseEdge P, (D.graph.src e).val < k + 2 →
        ∀ fl : HasseEdge P → ℝ,
          (∀ v : Fin (D.numIntFaces + 2), v.val < k + 2 →
            FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
              FlowPolytope.unitNetFlow D.numIntFaces v) →
          coeff' e.top fl - coeff' e.bot fl = fl e) := by
  classical
  let vk : Fin D.numIntFaces := ⟨k, hk⟩
  let vnode : Fin (D.numIntFaces + 2) := vk.succ.castSucc
  have hvnode_val : vnode.val = k + 1 := rfl
  let pref := chainFilter (D.outChain vk)
  let isFresh : WithTop (WithBot P) → Prop := fun u ↦
    u ≠ D.faceTop vk ∧ ∃ e ∈ D.outChain vk, e.top = u
  let coeff' : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ := fun u ↦
    if isFresh u then coeff (D.faceBot vk) + listSumLin (pref u) else coeff u
  have hcoeff'_notFresh : ∀ u, ¬ isFresh u → coeff' u = coeff u := fun u hu ↦ ite_eq_right hu
  have hcoeff'_fresh : ∀ u, isFresh u → coeff' u = coeff (D.faceBot vk) + listSumLin (pref u) :=
    fun u hu ↦ ite_eq_left hu
  have hint' : ∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
      (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff' u fl = (m : ℝ) := by
    intro u fl z hfl
    by_cases hu : isFresh u
    · rw [hcoeff'_fresh u hu, LinearMap.add_apply]
      obtain ⟨m₁, hm₁⟩ := hint (D.faceBot vk) fl z hfl
      obtain ⟨m₂, hm₂⟩ := listSumLin_intCast (pref u) hfl
      exact ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩
    · rw [hcoeff'_notFresh u hu]
      exact hint u fl z hfl
  have hbot_notFresh : ¬ isFresh ⊥ := by
    rintro ⟨_, e, _, htop_bot⟩
    exact not_lt_of_ge bot_le (htop_bot ▸ e.lt)
  have htop_notFresh : ¬ isFresh ⊤ := by
    rintro ⟨hne, e, he, htop_top⟩
    have hbd := isHasseChain_mem_bounds (D.outChain_valid vk) he
    have hle : ⊤ ≤ D.faceTop vk := htop_top ▸ hbd.2
    exact hne (top_le_iff.mp hle).symm
  have hbot' : coeff' ⊥ = 0 := by
    rw [hcoeff'_notFresh ⊥ hbot_notFresh, hbot]
  have htop' : ∀ fl, (∀ v : Fin (D.numIntFaces + 2), v.val < k + 2 →
        FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
          FlowPolytope.unitNetFlow D.numIntFaces v) →
      coeff' ⊤ fl = 1 := fun fl hfl ↦ by
    rw [hcoeff'_notFresh ⊤ htop_notFresh]
    exact htop fl fun v hv ↦ hfl v (Nat.lt_succ_of_lt hv)
  have hedge_old : ∀ f : HasseEdge P, (D.graph.src f).val < k + 1 →
      ∀ fl : HasseEdge P → ℝ,
        (∀ v : Fin (D.numIntFaces + 2), v.val < k + 2 →
          FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
            FlowPolytope.unitNetFlow D.numIntFaces v) →
        coeff' f.top fl - coeff' f.bot fl = fl f := by
    intro f hf fl hfl
    have hf_lt : D.graph.src f < vnode := Fin.mk_lt_mk.mpr (hvnode_val ▸ hf)
    have hnot_top : ¬ isFresh f.top := by
      rintro ⟨hne, e, he, htop_eq⟩
      exact (D.fresh_internal vk e he (htop_eq.symm ▸ hne) f hf_lt).2 htop_eq.symm
    have hnot_bot : ¬ isFresh f.bot := by
      rintro ⟨hne, e, he, htop_eq⟩
      exact (D.fresh_internal vk e he (htop_eq.symm ▸ hne) f hf_lt).1 htop_eq.symm
    rw [hcoeff'_notFresh f.top hnot_top, hcoeff'_notFresh f.bot hnot_bot]
    exact hedge f hf fl fun v hv ↦ hfl v (Nat.lt_succ_of_lt hv)
  have hface_diff : ∀ fl : HasseEdge P → ℝ,
      (∀ v : Fin (D.numIntFaces + 2), v.val < k + 2 →
        FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
          FlowPolytope.unitNetFlow D.numIntFaces v) →
      coeff (D.faceTop vk) fl - coeff (D.faceBot vk) fl = ((D.outChain vk).map fl).sum := by
    intro fl hfl
    have hin_edges : ∀ e ∈ D.inChain vk, (D.graph.src e).val < k + 1 := by
      intro e he
      have hdst : D.graph.dst e = vnode := (D.mem_inChain_iff vk e).mp he
      have hlt : D.graph.src e < vnode := hdst ▸ D.graph.src_lt_dst e
      simpa [hvnode_val] using Fin.lt_def.mp hlt
    have hsum_in : coeff (D.faceTop vk) fl - coeff (D.faceBot vk) fl =
        ((D.inChain vk).map fl).sum :=
      sum_linearMap_hasseChain (D.inChain_valid vk) (fun u fl' ↦ coeff u fl') fl
        (fun e he ↦ hedge e (hin_edges e he) fl fun v hv ↦ hfl v (Nat.lt_succ_of_lt hv))
    have hnet_v : FlowPolytope.realNetFlow D.graph.src D.graph.dst fl vnode = 0 := by
      have hne0 : vnode ≠ 0 := fun h ↦ by
        have := congrArg Fin.val h
        simp [hvnode_val] at this
      have hne_last : vnode ≠ Fin.last (D.numIntFaces + 1) := fun h ↦ by
        have := congrArg Fin.val h
        simp only [hvnode_val, Fin.val_last] at this
        omega
      rw [hfl vnode (by simp [hvnode_val]),
        FlowPolytope.unitNetFlow_of_ne_zero_ne_last D.numIntFaces hne0 hne_last]
    rw [FlowPolytope.realNetFlow_def,
      sum_filter_eq_list_sum (D.outChain vk) (D.outChain_nodup vk) _ (D.mem_outChain_iff vk),
      sum_filter_eq_list_sum (D.inChain vk) (D.inChain_nodup vk) _ (D.mem_inChain_iff vk)] at hnet_v
    linarith
  have hedge' : ∀ e : HasseEdge P, (D.graph.src e).val < k + 2 →
      ∀ fl : HasseEdge P → ℝ,
        (∀ v : Fin (D.numIntFaces + 2), v.val < k + 2 →
          FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
            FlowPolytope.unitNetFlow D.numIntFaces v) →
        coeff' e.top fl - coeff' e.bot fl = fl e := by
    intro e he fl hfl
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
    · exact hedge_old e hlt fl hfl
    · have he_src : D.graph.src e = vnode := Fin.ext heq
      have heL : e ∈ D.outChain vk := (D.mem_outChain_iff vk e).mpr he_src
      have hfb_notFresh : ¬ isFresh (D.faceBot vk) := by
        rintro ⟨_, e₀, he₀, htop_eq⟩
        have hbd := isHasseChain_mem_bounds (D.outChain_valid vk) he₀
        exact not_lt_of_ge hbd.1 (htop_eq ▸ e₀.lt)
      have hbot_term : coeff' e.bot fl =
          coeff (D.faceBot vk) fl + listSumLin (pref e.bot) fl := by
        by_cases hbf : isFresh e.bot
        · rw [hcoeff'_fresh e.bot hbf, LinearMap.add_apply]
        · have he_bot_eq : e.bot = D.faceBot vk := by
            by_contra hne_bot
            obtain ⟨e', he', he'_top⟩ := isHasseChain_exists_prev (D.outChain_valid vk) heL hne_bot
            have he_bot_lt_top : e.bot < D.faceTop vk :=
              e.lt.trans_le (isHasseChain_mem_bounds (D.outChain_valid vk) heL).2
            exact hbf ⟨he_bot_lt_top.ne, e', he', he'_top⟩
          rw [he_bot_eq, hcoeff'_notFresh (D.faceBot vk) hfb_notFresh]
          change coeff (D.faceBot vk) fl =
            coeff (D.faceBot vk) fl + ((pref (D.faceBot vk)).map fl).sum
          simp [pref, chainFilter_start (D.outChain_valid vk)]
      have htop_term : coeff' e.top fl =
          coeff (D.faceBot vk) fl + listSumLin (pref e.top) fl := by
        by_cases htf : isFresh e.top
        · rw [hcoeff'_fresh e.top htf, LinearMap.add_apply]
        · have he_top_eq : e.top = D.faceTop vk := by
            by_contra hne_top
            exact htf ⟨hne_top, e, heL, rfl⟩
          have hft_notFresh : ¬ isFresh (D.faceTop vk) := fun h ↦ h.1 rfl
          rw [he_top_eq, hcoeff'_notFresh (D.faceTop vk) hft_notFresh]
          have hpref_all : (pref (D.faceTop vk)).toFinset = (D.outChain vk).toFinset := by
            ext x
            simp only [pref, List.mem_toFinset, mem_chainFilter_iff]
            exact ⟨And.left, fun hx ↦ ⟨hx, (isHasseChain_mem_bounds (D.outChain_valid vk) hx).2⟩⟩
          have hsum_pref : listSumLin (pref (D.faceTop vk)) fl = ((D.outChain vk).map fl).sum := by
            change ((pref (D.faceTop vk)).map fl).sum = ((D.outChain vk).map fl).sum
            rw [← List.sum_toFinset _ (chainFilter_nodup (D.outChain_valid vk) (D.faceTop vk)),
              ← List.sum_toFinset _ (D.outChain_nodup vk), hpref_all]
          rw [hsum_pref, ← hface_diff fl hfl]
          ring
      rw [htop_term, hbot_term]
      have hcd := chainFilter_diff (D.outChain_valid vk) heL fl
      linarith
  exact ⟨coeff', hint', hbot', htop', hedge'⟩

/-- Existence of a linear edge-potential reconstructing vertex values of `WithTop (WithBot P)`
from any flow vector on `D.graph`. -/
theorem exists_prefix_weights_all :
    ∃ coeff : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ,
      (∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
        (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff u fl = (m : ℝ)) ∧
      (coeff ⊥ = 0) ∧
      (∀ fl, (∀ v : Fin (D.numIntFaces + 2),
          FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
            FlowPolytope.unitNetFlow D.numIntFaces v) →
        coeff ⊤ fl = 1) ∧
      (∀ e : HasseEdge P, ∀ fl : HasseEdge P → ℝ,
        (∀ v : Fin (D.numIntFaces + 2),
          FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
            FlowPolytope.unitNetFlow D.numIntFaces v) →
        coeff e.top fl - coeff e.bot fl = fl e) := by
  have hrec : ∀ k : ℕ, k ≤ D.numIntFaces →
      ∃ coeff : WithTop (WithBot P) → (HasseEdge P → ℝ) →ₗ[ℝ] ℝ,
        (∀ u, ∀ fl : HasseEdge P → ℝ, ∀ z : HasseEdge P → ℤ,
          (∀ e, fl e = (z e : ℝ)) → ∃ m : ℤ, coeff u fl = (m : ℝ)) ∧
        (coeff ⊥ = 0) ∧
        (∀ fl, (∀ v : Fin (D.numIntFaces + 2), v.val < k + 1 →
            FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
              FlowPolytope.unitNetFlow D.numIntFaces v) →
          coeff ⊤ fl = 1) ∧
        (∀ e : HasseEdge P, (D.graph.src e).val < k + 1 →
          ∀ fl : HasseEdge P → ℝ,
            (∀ v : Fin (D.numIntFaces + 2), v.val < k + 1 →
              FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
                FlowPolytope.unitNetFlow D.numIntFaces v) →
            coeff e.top fl - coeff e.bot fl = fl e) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨coeff, hint, hbot, htop0, hedge0⟩ := exists_prefix_weights_base D
      refine ⟨coeff, hint, hbot, fun fl hfl ↦ htop0 fl (hfl 0 (by simp)),
        fun e he fl _ ↦ hedge0 e he fl⟩
    | succ k ih =>
      intro hk
      obtain ⟨coeff, hint, hbot, htop, hedge⟩ := ih (Nat.le_of_succ_le hk)
      exact exists_prefix_weights_step D k hk coeff hint hbot htop hedge
  obtain ⟨coeff, hint, hbot, htop, hedge⟩ := hrec D.numIntFaces le_rfl
  refine ⟨coeff, hint, hbot, fun fl hfl ↦ htop fl (fun v _ ↦ hfl v), fun e fl hfl ↦ ?_⟩
  have hsrc_lt : (D.graph.src e).val < D.numIntFaces + 1 := by
    have hlt := D.graph.src_lt_dst e
    have hdst : (D.graph.dst e).val < D.numIntFaces + 2 := (D.graph.dst e).isLt
    exact lt_of_lt_of_le (Fin.lt_def.mp hlt) (Nat.le_pred_of_lt hdst)
  exact hedge e hsrc_lt fl (fun v _ ↦ hfl v)

/-- Linear inverse map `ofFlowMap : (HasseEdge P → ℝ) →ₗ[ℝ] (P → ℝ)` sending a flow vector to its
chain-sum potential on `P`. -/
noncomputable def ofFlowMap : (HasseEdge P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun fl p := (exists_prefix_weights_all D).choose (toBounded p) fl
  map_add' fl₁ fl₂ := funext fun p ↦
    ((exists_prefix_weights_all D).choose (toBounded p)).map_add fl₁ fl₂
  map_smul' r fl := funext fun p ↦
    ((exists_prefix_weights_all D).choose (toBounded p)).map_smul r fl

/-- On any flow vector with unit net flow `(1, 0, ..., 0, -1)`,
`D.toFlowMap (D.ofFlowMap fl) = fl`. -/
theorem toFlowMap_ofFlowMap_eq {fl : HasseEdge P → ℝ}
    (hfl : ∀ v : Fin (D.numIntFaces + 2),
      FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
        FlowPolytope.unitNetFlow D.numIntFaces v) :
    toFlowMap D (ofFlowMap D fl) = fl := by
  have hspec := (exists_prefix_weights_all D).choose_spec
  set coeff := (exists_prefix_weights_all D).choose
  have hext : ∀ u : WithTop (WithBot P), extend (ofFlowMap D fl) u = coeff u fl := by
    intro u
    cases u with
    | top => exact (hspec.2.2.1 fl hfl).symm
    | coe u =>
      cases u with
      | bot =>
        change (0 : ℝ) = coeff (⊥ : WithTop (WithBot P)) fl
        rw [hspec.2.1]
        rfl
      | coe p => rfl
  ext e
  rw [toFlowMap_apply, hext e.top, hext e.bot]
  exact hspec.2.2.2 e fl hfl

/-- On any vector `x : P → ℝ`, `D.ofFlowMap (D.toFlowMap x) = x`. -/
theorem ofFlowMap_toFlowMap_eq (x : P → ℝ) :
    ofFlowMap D (toFlowMap D x) = x :=
  (toFlowMap_injective D) (toFlowMap_ofFlowMap_eq D (realNetFlow_toFlowMap_eq D x))

/-- Every integer flow vector `z : HasseEdge P → ℤ` maps under `D.ofFlowMap` to an integer vector
in `P → ℤ`. -/
theorem ofFlowMap_intCast (z : HasseEdge P → ℤ) :
    ∃ w : P → ℤ, ofFlowMap D (LatticePolytope.intCast z) = LatticePolytope.intCast w := by
  have hspec := (exists_prefix_weights_all D).choose_spec
  choose w hw using fun p : P ↦ hspec.1 (toBounded p) (LatticePolytope.intCast z) z fun _ ↦ rfl
  exact ⟨w, funext hw⟩

/-- Every flow `fl` in the unit-flow polytope of `D.graph` pulls back under `D.ofFlowMap` to a
point of `Order.orderPolytope P`. -/
theorem ofFlowMap_mem_orderPolytope {fl : HasseEdge P → ℝ}
    (hfl : fl ∈ FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
      (FlowPolytope.unitNetFlow D.numIntFaces)) :
    ofFlowMap D fl ∈ Order.orderPolytope P := by
  classical
  refine mem_orderPolytope_of_extend_monotone ?_
  have hdiff : ∀ e : HasseEdge P,
      extend (ofFlowMap D fl) e.top - extend (ofFlowMap D fl) e.bot = fl e := fun e ↦ by
    rw [← toFlowMap_apply D (ofFlowMap D fl) e, toFlowMap_ofFlowMap_eq D hfl.2]
  have hcov : ∀ u v : WithTop (WithBot P), u ⋖ v →
      extend (ofFlowMap D fl) u ≤ extend (ofFlowMap D fl) v := fun u v huv ↦ by
    have h := hdiff ⟨(u, v), huv⟩
    simp only [HasseEdge.top_def, HasseEdge.bot_def] at h
    have hpos : 0 ≤ fl ⟨(u, v), huv⟩ := hfl.1 ⟨(u, v), huv⟩
    linarith
  intro u v huv
  have hrec : ∀ (n : ℕ) (a b : WithTop (WithBot P)),
      (Finset.univ.filter (fun w : WithTop (WithBot P) ↦ w ≤ b)).card = n →
      a ≤ b → extend (ofFlowMap D fl) a ≤ extend (ofFlowMap D fl) b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hcard hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · let S : Finset (WithTop (WithBot P)) := Finset.univ.filter (fun w ↦ a ≤ w ∧ w < b)
        have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, hlt⟩⟩
        obtain ⟨w, hwS, hwmax⟩ := S.exists_maximal hSne
        have hw_mem := (Finset.mem_filter.mp hwS).2
        have hcov_wb : w ⋖ b := ⟨hw_mem.2, fun z hwz hzb ↦
          not_lt_of_ge (hwmax (Finset.mem_filter.mpr ⟨Finset.mem_univ z,
            hw_mem.1.trans hwz.le, hzb⟩) hwz.le) hwz⟩
        have hlt_card : (Finset.univ.filter (fun z : WithTop (WithBot P) ↦ z ≤ w)).card <
            (Finset.univ.filter (fun z : WithTop (WithBot P) ↦ z ≤ b)).card := by
          refine Finset.card_lt_card ⟨fun z hz ↦ ?_, Finset.not_subset.mpr ⟨b, by simp, ?_⟩⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hz.trans hw_mem.2.le
          · simp [not_le_of_gt hw_mem.2]
        exact (ih _ (hcard ▸ hlt_card) a w rfl hw_mem.1).trans (hcov w b hcov_wb)
  exact hrec _ u v rfl huv

/-- **Mészáros–Morales–Striker (2019, Theorem 3.14)**: for a finite strongly planar poset `P` with
planar Hasse dual `D`, the affine map `D.toFlowMap` restricts to a bijection from
`Order.orderPolytope P` onto the unit-flow polytope of `D.graph`, with inverse `D.ofFlowMap`. -/
theorem orderPolytope_bijection_flowPolytope :
    Set.BijOn (toFlowMap D) (Order.orderPolytope P)
      (FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
        (FlowPolytope.unitNetFlow D.numIntFaces)) := by
  refine ⟨fun _ hx ↦ toFlowMap_mem_realFlowPolytope D hx,
    (toFlowMap_injective D).injOn, fun fl hfl ↦ ?_⟩
  exact ⟨ofFlowMap D fl, ofFlowMap_mem_orderPolytope D hfl, toFlowMap_ofFlowMap_eq D hfl.2⟩

/-- `D.toFlowMap` restricts to a bijection between the integer lattice points of
`affineSpan ℝ (Order.orderPolytope P)` (i.e. `ℤ^P`) and the integer lattice points of the affine
span of the unit-flow polytope of `D.graph`. -/
theorem lattice_affineSpan_bijection :
    Set.BijOn (toFlowMap D)
      (Set.range (LatticePolytope.intCast (ι := P)) ∩
        (affineSpan ℝ (Order.orderPolytope P) : Set (P → ℝ)))
      (Set.range (LatticePolytope.intCast (ι := HasseEdge P)) ∩
        (affineSpan ℝ (FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
          (FlowPolytope.unitNetFlow D.numIntFaces)) : Set (HasseEdge P → ℝ))) := by
  set F := FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
    (FlowPolytope.unitNetFlow D.numIntFaces)
  have himg_span : (toFlowMap D) '' (affineSpan ℝ (Order.orderPolytope P) : Set (P → ℝ)) =
      (affineSpan ℝ F : Set (HasseEdge P → ℝ)) := by
    have hmap := AffineSubspace.map_span (toFlowMap D) (Order.orderPolytope P)
    rw [(orderPolytope_bijection_flowPolytope D).image_eq] at hmap
    exact congrArg SetLike.coe hmap
  have hnet_span : ∀ fl ∈ (affineSpan ℝ F : Set (HasseEdge P → ℝ)),
      ∀ v : Fin (D.numIntFaces + 2),
        FlowPolytope.realNetFlow D.graph.src D.graph.dst fl v =
          FlowPolytope.unitNetFlow D.numIntFaces v := by
    intro fl hfl
    have hmem : fl ∈ (toFlowMap D) '' (affineSpan ℝ (Order.orderPolytope P) : Set (P → ℝ)) :=
      himg_span.symm ▸ hfl
    rcases hmem with ⟨x, _, rfl⟩
    exact realNetFlow_toFlowMap_eq D x
  refine ⟨?_, (toFlowMap_injective D).injOn, ?_⟩
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    refine ⟨⟨fun e ↦ (match e.top with
        | ⊤ => 1
        | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
        | (((p : P) : WithBot P) : WithTop (WithBot P)) => z p) -
      (match e.bot with
        | ⊤ => 1
        | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
        | (((p : P) : WithBot P) : WithTop (WithBot P)) => z p), funext fun e ↦ ?_⟩, ?_⟩
    · simp only [LatticePolytope.intCast_apply, Int.cast_sub, toFlowMap_apply]
      have hval : ∀ u : WithTop (WithBot P),
          extend (LatticePolytope.intCast z) u =
            ((match u with
              | ⊤ => (1 : ℤ)
              | ((⊥ : WithBot P) : WithTop (WithBot P)) => 0
              | (((p : P) : WithBot P) : WithTop (WithBot P)) => z p : ℤ) : ℝ) := by
        intro u
        cases u with
        | top => simp [extend]
        | coe u =>
          cases u with
          | bot => simp [extend]
          | coe p => simp [extend]
      rw [hval e.top, hval e.bot]
    · rw [← himg_span]
      exact ⟨LatticePolytope.intCast z, hz, rfl⟩
  · rintro fl ⟨⟨w, rfl⟩, hfl⟩
    obtain ⟨z, hz⟩ := ofFlowMap_intCast D w
    have hflow_eq : toFlowMap D (LatticePolytope.intCast z) = LatticePolytope.intCast w := by
      rw [← hz]
      exact toFlowMap_ofFlowMap_eq D (hnet_span _ hfl)
    have hfl_img := himg_span.symm ▸ hfl
    rcases hfl_img with ⟨x, hx_span, hx_eq⟩
    have hx_eq_z : x = LatticePolytope.intCast z :=
      (toFlowMap_injective D) (hx_eq.trans hflow_eq.symm)
    exact ⟨LatticePolytope.intCast z, ⟨⟨z, rfl⟩, hx_eq_z ▸ hx_span⟩, hflow_eq⟩

/-- **Mészáros–Morales–Striker (2019, Theorem 3.14)**: for a finite strongly planar poset `P` with
planar Hasse dual `D`, `D.toFlowMap` is an integral equivalence between `Order.orderPolytope P`
and the unit-flow polytope of `D.graph`. -/
theorem isIntegralEquiv_orderPolytope_flowPolytope :
    PaperLib.LatticePolytope.IsIntegralEquiv (toFlowMap D) (Order.orderPolytope P)
      (FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
        (FlowPolytope.unitNetFlow D.numIntFaces)) :=
  ⟨orderPolytope_bijection_flowPolytope D, lattice_affineSpan_bijection D⟩

/-- For any finite strongly planar poset `P` with planar Hasse dual `D`, `Order.orderPolytope P`
is integrally equivalent to the unit-flow polytope of `D.graph`. -/
theorem integrallyEquivalent_orderPolytope_flowPolytope :
    PaperLib.LatticePolytope.IntegrallyEquivalent (Order.orderPolytope P)
      (FlowPolytope.realFlowPolytope D.graph.src D.graph.dst
        (FlowPolytope.unitNetFlow D.numIntFaces)) :=
  ⟨toFlowMap D, isIntegralEquiv_orderPolytope_flowPolytope D⟩

end FiniteDual

end PlanarHasseDual

/-! ### 3. Concrete Strongly Planar Witnesses (`Fin 2` and `Bool × Bool`) -/

section Witnesses

private lemma finTwo_covBy_iff_aux (u v : WithTop (WithBot (Fin 2))) :
    u ⋖ v ↔
      (u = (⊥ : WithTop (WithBot (Fin 2))) ∧ v = toBounded 0) ∨
      (u = toBounded 0 ∧ v = toBounded 1) ∨
      (u = toBounded 1 ∧ v = ⊤) := by
  constructor
  · intro huv
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · exact absurd huv.lt (lt_irrefl _)
    · exact absurd huv.lt (WithTop.not_top_lt _)
    · exact absurd huv.lt (WithTop.not_top_lt _)
    · exact absurd (bot_lt_toBounded (0 : Fin 2)) (fun h ↦ huv.2 h (toBounded_lt_top 0))
    · exact absurd huv.lt (lt_irrefl _)
    · fin_cases b
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (bot_lt_toBounded (0 : Fin 2))
          (fun h ↦ huv.2 h ((toBounded_lt_iff (0 : Fin 2) 1).mpr (by decide)))
    · fin_cases a
      · exact absurd ((toBounded_lt_iff (0 : Fin 2) 1).mpr (by decide))
          (fun h ↦ huv.2 h (toBounded_lt_top (1 : Fin 2)))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd huv.lt (not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _))
    · fin_cases a <;> fin_cases b
      · exact absurd huv.lt (lt_irrefl _)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact absurd ((toBounded_lt_iff (1 : Fin 2) 0).mp huv.lt) (by decide)
      · exact absurd huv.lt (lt_irrefl _)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨bot_lt_toBounded 0, fun z hz1 hz2 ↦ ?_⟩
      rcases z with _ | (_ | c)
      · exact (WithTop.not_top_lt _ hz2).elim
      · exact (lt_irrefl _ hz1).elim
      · have hc : c < 0 := (toBounded_lt_iff c 0).mp hz2
        omega
    · refine ⟨(toBounded_lt_iff (0 : Fin 2) 1).mpr (by decide), fun z hz1 hz2 ↦ ?_⟩
      rcases z with _ | (_ | c)
      · exact (WithTop.not_top_lt _ hz2).elim
      · exact (not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _) hz1).elim
      · have h0 : (0 : Fin 2) < c := (toBounded_lt_iff 0 c).mp hz1
        have h1 : c < 1 := (toBounded_lt_iff c 1).mp hz2
        omega
    · refine ⟨toBounded_lt_top 1, fun z hz1 hz2 ↦ ?_⟩
      rcases z with _ | (_ | c)
      · exact (lt_irrefl _ hz2).elim
      · exact (not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _) hz1).elim
      · have h1 : (1 : Fin 2) < c := (toBounded_lt_iff 1 c).mp hz1
        omega

/-- Explicit planar Hasse dual of the two-element chain `Fin 2`, with `0` interior faces
(so `G` has `2` vertices `0 < 1` and `3` parallel edges `0 → 1`). -/
def finTwoPlanarHasseDual : PlanarHasseDual (Fin 2) where
  numIntFaces := 0
  graph :=
    { src := fun _ ↦ 0
      dst := fun _ ↦ 1
      src_lt_dst := fun _ ↦ by decide }
  pos
    | none => (0, 3)
    | some none => (0, 0)
    | some (some (p : Fin 2)) => (0, (p : ℝ) + 1)
  pos_strictMono_y := by
    intro u v huv
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · exact absurd huv (lt_irrefl _)
    · exact absurd huv (WithTop.not_top_lt _)
    · exact absurd huv (WithTop.not_top_lt _)
    · norm_num
    · exact absurd huv (lt_irrefl _)
    · fin_cases b <;> norm_num
    · fin_cases a <;> norm_num
    · exact absurd huv (not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _))
    · have hab : a < b := (toBounded_lt_iff a b).mp huv
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
  pos_injective := by
    intro u v huv
    rcases u with _ | (_ | a) <;> rcases v with _ | (_ | b)
    · rfl
    · norm_num at huv
    · fin_cases b <;> norm_num at huv
    · norm_num at huv
    · rfl
    · fin_cases b <;> norm_num at huv
    · fin_cases a <;> norm_num at huv
    · fin_cases a <;> norm_num at huv
    · fin_cases a <;> fin_cases b <;> first | rfl | norm_num at huv
  leftChain :=
    [⟨(⊥, toBounded 0), by
        refine ⟨bot_lt_toBounded 0, fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact WithTop.not_top_lt _ hz2
        · exact lt_irrefl _ hz1
        · exact absurd ((toBounded_lt_iff c 0).mp hz2) (by omega)⟩,
     ⟨(toBounded 0, toBounded 1), by
        refine ⟨(toBounded_lt_iff (0 : Fin 2) 1).mpr (by decide), fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact WithTop.not_top_lt _ hz2
        · exact not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _) hz1
        · have h0 := (toBounded_lt_iff 0 c).mp hz1
          have h1 := (toBounded_lt_iff c 1).mp hz2
          omega⟩,
     ⟨(toBounded 1, ⊤), by
        refine ⟨toBounded_lt_top 1, fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact lt_irrefl _ hz2
        · exact not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _) hz1
        · exact absurd ((toBounded_lt_iff 1 c).mp hz1) (by omega)⟩]
  rightChain :=
    [⟨(⊥, toBounded 0), by
        refine ⟨bot_lt_toBounded 0, fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact WithTop.not_top_lt _ hz2
        · exact lt_irrefl _ hz1
        · exact absurd ((toBounded_lt_iff c 0).mp hz2) (by omega)⟩,
     ⟨(toBounded 0, toBounded 1), by
        refine ⟨(toBounded_lt_iff (0 : Fin 2) 1).mpr (by decide), fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact WithTop.not_top_lt _ hz2
        · exact not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _) hz1
        · have h0 := (toBounded_lt_iff 0 c).mp hz1
          have h1 := (toBounded_lt_iff c 1).mp hz2
          omega⟩,
     ⟨(toBounded 1, ⊤), by
        refine ⟨toBounded_lt_top 1, fun z hz1 hz2 ↦ ?_⟩
        rcases z with _ | (_ | c)
        · exact lt_irrefl _ hz2
        · exact not_lt_of_ge (bot_le : (⊥ : WithTop (WithBot (Fin 2))) ≤ _) hz1
        · exact absurd ((toBounded_lt_iff 1 c).mp hz1) (by omega)⟩]
  faceBot := Fin.elim0
  faceTop := Fin.elim0
  inChain := Fin.elim0
  outChain := Fin.elim0
  inEdges_zero_empty := fun _ ↦ by simp
  leftChain_nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩ <;>
      intro h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq,
        Prod.mk.injEq] at h <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        cases h1
  leftChain_valid := by
    refine ⟨by simp, ?_, rfl, rfl⟩
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨rfl, rfl, List.isChain_singleton _⟩
  mem_leftChain_iff := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq, Prod.mk.injEq,
      iff_true]
    exact (finTwo_covBy_iff_aux u v).mp huv
  outEdges_last_empty := fun _ ↦ by simp
  rightChain_nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩ <;>
      intro h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq,
        Prod.mk.injEq] at h <;> rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        cases h1
  rightChain_valid := by
    refine ⟨by simp, ?_, rfl, rfl⟩
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨rfl, rfl, List.isChain_singleton _⟩
  mem_rightChain_iff := fun e ↦ by
    rcases e with ⟨⟨u, v⟩, huv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.mk.injEq, Prod.mk.injEq]
    refine ⟨fun _ ↦ rfl, fun _ ↦ (finTwo_covBy_iff_aux u v).mp huv⟩
  inChain_nodup v := Fin.elim0 v
  inChain_valid v := Fin.elim0 v
  mem_inChain_iff v := Fin.elim0 v
  outChain_nodup v := Fin.elim0 v
  outChain_valid v := Fin.elim0 v
  mem_outChain_iff v := Fin.elim0 v
  fresh_internal v := Fin.elim0 v

/-- Concrete witness: the chain `Fin 2` is strongly planar. -/
theorem isStronglyPlanar_fin_two : IsStronglyPlanar (Fin 2) :=
  ⟨finTwoPlanarHasseDual⟩

end Witnesses

end Order
