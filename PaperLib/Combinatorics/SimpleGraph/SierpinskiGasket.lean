/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Generalized Sierpiński Gasket Graphs

This module develops generalized Sierpiński gasket graphs $S[G, t]$
(`SimpleGraph.sierpinskiGasket G t`) over arbitrary base simple graphs `G : SimpleGraph V` and
word lengths `t : ℕ`, obtained from the generalized Sierpiński graph `G.sierpinskiGraph t` by
contracting all linking edges (edges whose differing coordinate is strictly before the last index).

1. **Linking edges and quotient definition**: `SimpleGraph.IsSierpinskiLinkingEdge`,
   uniqueness of the linking partner at every word, the matching equivalence relation
   `SimpleGraph.sierpinskiLinkingSetoid`, its $G$-connectedness
   `SimpleGraph.sierpinskiLinkingSetoid_isConnectedSetoid`, the quotient graph
   `SimpleGraph.sierpinskiGasket`, projection `SimpleGraph.sierpinskiGasketProj`, and the minor
   relation `SimpleGraph.sierpinskiGasket_isMinor`.
2. **Connected components of connected quotients and base cases**: general component bijection
   `SimpleGraph.IsConnectedSetoid.connectedComponentEquiv` for $G$-connected quotients,
   `SimpleGraph.sierpinskiGasketConnectedComponentEquiv`, decidable adjacency, base cases `t = 0`,
   `t = 1` (`SimpleGraph.sierpinskiGasketOneIso`), edgeless base `⊥`, and functorial maps
   (`Hom.sierpinskiGasketMap`, `Embedding.sierpinskiGasketMap`, `Iso.sierpinskiGasketCongr`).
3. **Prefix embeddings, copy embeddings, and distinguished vertices**: extreme vertices
   `SimpleGraph.sierpinskiGasketExtreme`, contracted vertices
   `SimpleGraph.sierpinskiGasketContracted`, induced prefix embeddings
   `SimpleGraph.sierpinskiGasketPrefixEmb`, induced base-graph copy embeddings
   `SimpleGraph.sierpinskiGasketCopyEmb`, connectedness preservation, and universal
   clique/chromatic lower bounds `SimpleGraph.le_cliqueNum_sierpinskiGasket` and
   `SimpleGraph.le_chromaticNumber_sierpinskiGasket`.
4. **Chromatic conjecture for generalized Sierpiński gasket graphs**:
   `SimpleGraph.SatisfiesSierpinskiGasketChromatic` and the open conjecture
   `SimpleGraph.SierpinskiGasketChromaticConjecture` asserting $\chi(S[G, t]) = \chi(G)$ for all
   `t ≥ 1`, with unconditional base cases at `t = 1`, `G = ⊥`, and empty vertex types.

## Main declarations

* `SimpleGraph.IsSierpinskiLinkingEdge`, `SimpleGraph.sierpinskiLinkingSetoid`,
  `SimpleGraph.sierpinskiGasket`, `SimpleGraph.sierpinskiGasketProj`,
  `SimpleGraph.sierpinskiGasket_isMinor`.
* `SimpleGraph.IsConnectedSetoid.connectedComponentEquiv`,
  `SimpleGraph.sierpinskiGasketConnectedComponentEquiv`, `SimpleGraph.sierpinskiGasketOneIso`.
* `SimpleGraph.Hom.sierpinskiGasketMap`, `SimpleGraph.Embedding.sierpinskiGasketMap`,
  `SimpleGraph.Iso.sierpinskiGasketCongr`.
* `SimpleGraph.sierpinskiGasketExtreme`, `SimpleGraph.sierpinskiGasketContracted`,
  `SimpleGraph.sierpinskiGasketPrefixEmb`, `SimpleGraph.sierpinskiGasketPrefixSet`,
  `SimpleGraph.sierpinskiGasketCopyEmb`, `SimpleGraph.Connected.sierpinskiGasket`,
  `SimpleGraph.le_cliqueNum_sierpinskiGasket`, `SimpleGraph.le_chromaticNumber_sierpinskiGasket`.
* `SimpleGraph.SatisfiesSierpinskiGasketChromatic`,
  `SimpleGraph.SierpinskiGasketChromaticConjecture`.
-/

public section

namespace SimpleGraph

/-! ### 1. Linking Edges, Equivalence Relation, and Gasket Quotient -/

section Definition

variable {V W : Type*}

/-- Two words `x, y : Fin t → V` form a **linking edge** in `G.sierpinskiGraph t` if they are
adjacent at a non-terminal coordinate `p : Fin t` (`p.val + 1 < t`), i.e., `x` and `y` agree
strictly before `p`, satisfy `G.Adj (x p) (y p)`, and have constant opposite tails strictly after
`p`. -/
def IsSierpinskiLinkingEdge (G : SimpleGraph V) (t : ℕ) (x y : Fin t → V) : Prop :=
  ∃ p : Fin t, p.val + 1 < t ∧
    (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p)

/-- Definitional expansion of `SimpleGraph.IsSierpinskiLinkingEdge`. -/
lemma isSierpinskiLinkingEdge_def (G : SimpleGraph V) (t : ℕ) (x y : Fin t → V) :
    G.IsSierpinskiLinkingEdge t x y =
      ∃ p : Fin t, p.val + 1 < t ∧
        (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p) := by
  rfl

/-- Characterization of `SimpleGraph.IsSierpinskiLinkingEdge`. -/
lemma isSierpinskiLinkingEdge_iff {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V} :
    G.IsSierpinskiLinkingEdge t x y ↔
      ∃ p : Fin t, p.val + 1 < t ∧
        (∀ i < p, x i = y i) ∧ G.Adj (x p) (y p) ∧ (∀ i > p, x i = y p ∧ y i = x p) := by
  rfl

/-- Decidability of `SimpleGraph.IsSierpinskiLinkingEdge` when `V` has decidable equality and `G`
has decidable adjacency. -/
instance instDecidableIsSierpinskiLinkingEdge [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (x y : Fin t → V) :
    Decidable (G.IsSierpinskiLinkingEdge t x y) :=
  decidable_of_iff _ isSierpinskiLinkingEdge_iff.symm

/-- Linking-edge adjacency is symmetric. -/
lemma IsSierpinskiLinkingEdge.symm {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V}
    (h : G.IsSierpinskiLinkingEdge t x y) : G.IsSierpinskiLinkingEdge t y x := by
  rw [isSierpinskiLinkingEdge_iff] at h ⊢
  rcases h with ⟨p, hp, hlt, hadj, hgt⟩
  exact ⟨p, hp, fun i hi ↦ (hlt i hi).symm, hadj.symm, fun i hi ↦ ⟨(hgt i hi).2, (hgt i hi).1⟩⟩

/-- Linking-edge adjacency is irreflexive. -/
lemma IsSierpinskiLinkingEdge.ne {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V}
    (h : G.IsSierpinskiLinkingEdge t x y) : x ≠ y := by
  rw [isSierpinskiLinkingEdge_iff] at h
  rcases h with ⟨p, _, _, hadj, _⟩
  intro hxy
  subst hxy
  exact G.loopless.irrefl _ hadj

/-- Every linking edge is an edge of `G.sierpinskiGraph t`. -/
lemma IsSierpinskiLinkingEdge.sierpinskiGraph_adj {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V}
    (h : G.IsSierpinskiLinkingEdge t x y) : (G.sierpinskiGraph t).Adj x y := by
  rw [isSierpinskiLinkingEdge_iff] at h
  rcases h with ⟨p, _, hlt, hadj, hgt⟩
  exact sierpinskiGraph_adj_iff.mpr ⟨p, hlt, hadj, hgt⟩

/-- Linking edges of `G.sierpinskiGraph t` form a matching: if `x` is linked to `y` and `y` is
linked to `z`, then `x = z`. -/
lemma IsSierpinskiLinkingEdge.eq_of_trans {G : SimpleGraph V} {t : ℕ} {x y z : Fin t → V}
    (hxy : G.IsSierpinskiLinkingEdge t x y) (hyz : G.IsSierpinskiLinkingEdge t y z) :
    x = z := by
  rw [isSierpinskiLinkingEdge_iff] at hxy hyz
  rcases hxy with ⟨p, hp, hlt₁, hadj₁, hgt₁⟩
  rcases hyz with ⟨q, hq, hlt₂, hadj₂, hgt₂⟩
  rcases lt_trichotomy p q with hpq | hpq | hqp
  · have hq₁ : y q = x p := (hgt₁ q hpq).2
    have hq_next : q < ⟨q.val + 1, hq⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.val)
    have hq₂ : y ⟨q.val + 1, hq⟩ = x p := (hgt₁ ⟨q.val + 1, hq⟩ (lt_trans hpq hq_next)).2
    have hz_eq : y ⟨q.val + 1, hq⟩ = z q := (hgt₂ ⟨q.val + 1, hq⟩ hq_next).1
    rw [hq₁, ← hz_eq, hq₂] at hadj₂
    exact (G.loopless.irrefl _ hadj₂).elim
  · rcases hpq with rfl
    funext i
    rcases lt_trichotomy i p with hip | hip | hpi
    · exact (hlt₁ i hip).trans (hlt₂ i hip)
    · rw [hip]
      have hp_next : p < ⟨p.val + 1, hp⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.val)
      exact ((hgt₁ ⟨p.val + 1, hp⟩ hp_next).2).symm.trans (hgt₂ ⟨p.val + 1, hp⟩ hp_next).1
    · exact (hgt₁ i hpi).1.trans (hgt₂ i hpi).2.symm
  · have hp₁ : y p = z q := (hgt₂ p hqp).1
    have hp_next : p < ⟨p.val + 1, hp⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.val)
    have hp₂ : y ⟨p.val + 1, hp⟩ = z q := (hgt₂ ⟨p.val + 1, hp⟩ (lt_trans hqp hp_next)).1
    have hx_eq : y ⟨p.val + 1, hp⟩ = x p := (hgt₁ ⟨p.val + 1, hp⟩ hp_next).2
    rw [hp₁, ← hx_eq, hp₂] at hadj₁
    exact (G.loopless.irrefl _ hadj₁).elim

/-- The equivalence relation on `Fin t → V` identifying endpoints of each linking edge of
`G.sierpinskiGraph t`. -/
@[instance_reducible]
def sierpinskiLinkingSetoid (G : SimpleGraph V) (t : ℕ) : Setoid (Fin t → V) where
  r x y := x = y ∨ G.IsSierpinskiLinkingEdge t x y
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, fun h ↦ ?_, fun hxy hyz ↦ ?_⟩
    · exact h.elim (fun heq ↦ Or.inl heq.symm) (fun hlink ↦ Or.inr hlink.symm)
    · rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inl (hxy.eq_of_trans hyz)

/-- Characterization of the relation of `SimpleGraph.sierpinskiLinkingSetoid`. -/
lemma sierpinskiLinkingSetoid_rel_iff {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V} :
    (G.sierpinskiLinkingSetoid t).r x y ↔ x = y ∨ G.IsSierpinskiLinkingEdge t x y := by
  rfl

/-- Decidable equivalence relation instance for `SimpleGraph.sierpinskiLinkingSetoid`. -/
instance instDecidableRelSierpinskiLinkingSetoid [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : DecidableRel (G.sierpinskiLinkingSetoid t).r :=
  fun _ _ ↦ decidable_of_iff _ sierpinskiLinkingSetoid_rel_iff.symm

/-- Decidable equality on `Quotient (G.sierpinskiLinkingSetoid t)`. -/
instance instDecidableEqQuotientSierpinskiLinkingSetoid [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : DecidableEq (Quotient (G.sierpinskiLinkingSetoid t)) :=
  Quotient.decidableEq

/-- Every equivalence class of `SimpleGraph.sierpinskiLinkingSetoid` induces a connected subgraph
of `G.sierpinskiGraph t`. -/
theorem sierpinskiLinkingSetoid_isConnectedSetoid (G : SimpleGraph V) (t : ℕ) :
    (G.sierpinskiGraph t).IsConnectedSetoid (G.sierpinskiLinkingSetoid t) := by
  rw [isConnectedSetoid_iff]
  intro v
  rw [connected_iff]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨v, sierpinskiLinkingSetoid_rel_iff.mpr (Or.inl rfl)⟩⟩⟩
  have reach_v : ∀ {a : Fin t → V} (ha : (G.sierpinskiLinkingSetoid t).r a v),
      ((G.sierpinskiGraph t).induce {z | (G.sierpinskiLinkingSetoid t).r z v}).Reachable
        ⟨a, ha⟩ ⟨v, sierpinskiLinkingSetoid_rel_iff.mpr (Or.inl rfl)⟩ := by
    intro a ha
    rcases sierpinskiLinkingSetoid_rel_iff.mp ha with rfl | hlink
    · exact .refl _
    · exact Adj.reachable hlink.sierpinskiGraph_adj
  exact (reach_v hx).trans (reach_v hy).symm

/-- Canonical quotient projection from `Fin t → V` onto the vertex set of
`G.sierpinskiGasket t`. -/
def sierpinskiGasketProj (G : SimpleGraph V) (t : ℕ) :
    (Fin t → V) → Quotient (G.sierpinskiLinkingSetoid t) :=
  Quotient.mk (G.sierpinskiLinkingSetoid t)

/-- Definitional expansion of `SimpleGraph.sierpinskiGasketProj`. -/
lemma sierpinskiGasketProj_def (G : SimpleGraph V) (t : ℕ) :
    G.sierpinskiGasketProj t = Quotient.mk (G.sierpinskiLinkingSetoid t) := by
  rfl

/-- Equality characterization for `SimpleGraph.sierpinskiGasketProj`. -/
@[simp, grind =]
lemma sierpinskiGasketProj_eq_iff {G : SimpleGraph V} {t : ℕ} {x y : Fin t → V} :
    G.sierpinskiGasketProj t x = G.sierpinskiGasketProj t y ↔
      x = y ∨ G.IsSierpinskiLinkingEdge t x y := by
  rw [sierpinskiGasketProj_def]
  exact Quotient.eq

/-- `SimpleGraph.sierpinskiGasketProj` is surjective. -/
lemma sierpinskiGasketProj_surjective (G : SimpleGraph V) (t : ℕ) :
    Function.Surjective (G.sierpinskiGasketProj t) := by
  rw [sierpinskiGasketProj_def]
  exact Quotient.mk_surjective

/-- The **generalized Sierpiński gasket graph** $S[G, t]$ obtained from `G.sierpinskiGraph t` by
contracting all linking edges via `SimpleGraph.quotientGraph`. -/
def sierpinskiGasket (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph (Quotient (G.sierpinskiLinkingSetoid t)) :=
  (G.sierpinskiGraph t).quotientGraph (G.sierpinskiLinkingSetoid t)

/-- Definitional expansion of `SimpleGraph.sierpinskiGasket`. -/
lemma sierpinskiGasket_def (G : SimpleGraph V) (t : ℕ) :
    G.sierpinskiGasket t = (G.sierpinskiGraph t).quotientGraph (G.sierpinskiLinkingSetoid t) := by
  rfl

/-- Adjacency characterization for `SimpleGraph.sierpinskiGasket`. -/
lemma sierpinskiGasket_adj_iff {G : SimpleGraph V} {t : ℕ}
    {u v : Quotient (G.sierpinskiLinkingSetoid t)} :
    (G.sierpinskiGasket t).Adj u v ↔
      u ≠ v ∧ ∃ x y : Fin t → V, (G.sierpinskiGraph t).Adj x y ∧
        G.sierpinskiGasketProj t x = u ∧ G.sierpinskiGasketProj t y = v := by
  rw [sierpinskiGasket_def, sierpinskiGasketProj_def]
  exact quotientGraph_adj_iff

/-- Decidable adjacency instance for `SimpleGraph.sierpinskiGasket`. -/
instance instDecidableRelSierpinskiGasketAdj [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : DecidableRel (G.sierpinskiGasket t).Adj :=
  fun _ _ ↦ decidable_of_iff _ sierpinskiGasket_adj_iff.symm

/-- `G.sierpinskiGasket t` is a graph minor of `G.sierpinskiGraph t`. -/
theorem sierpinskiGasket_isMinor (G : SimpleGraph V) (t : ℕ) :
    IsMinor (G.sierpinskiGasket t) (G.sierpinskiGraph t) := by
  rw [sierpinskiGasket_def]
  exact (G.sierpinskiLinkingSetoid_isConnectedSetoid t).isMinor_quotientGraph

end Definition

/-! ### 2. Connected Components of Connected Quotients, Base Cases, and Functoriality -/

section ConnectedQuotientsAndBasic

variable {V W : Type*}

private lemma reachable_quotientGraph_of_reachable {G : SimpleGraph V} {s : Setoid V}
    {x y : V} (h : G.Reachable x y) :
    (G.quotientGraph s).Reachable (Quotient.mk s x) (Quotient.mk s y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons a b _ hab _ ih =>
    classical
    by_cases heq : Quotient.mk s a = Quotient.mk s b
    · rwa [heq]
    · exact (Adj.reachable (quotientGraph_adj_iff.mpr ⟨heq, a, b, hab, rfl, rfl⟩)).trans ih

private lemma IsConnectedSetoid.reachable_of_quotientMk_eq {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) {a b : V} (h : Quotient.mk s a = Quotient.mk s b) :
    G.Reachable a b := by
  have hrel : s.r a b := Quotient.exact h
  obtain ⟨p⟩ := (hs b).preconnected ⟨a, hrel⟩ ⟨b, s.iseqv.refl b⟩
  exact (p.map (SimpleGraph.Embedding.induce {x | s.r x b}).toHom).reachable

private lemma IsConnectedSetoid.reachable_of_reachable_quotientGraph {G : SimpleGraph V}
    {s : Setoid V} (hs : G.IsConnectedSetoid s) {c₁ c₂ : Quotient s}
    (h : (G.quotientGraph s).Reachable c₁ c₂) {x y : V}
    (hx : Quotient.mk s x = c₁) (hy : Quotient.mk s y = c₂) : G.Reachable x y := by
  obtain ⟨p⟩ := h
  induction p generalizing x with
  | nil => exact hs.reachable_of_quotientMk_eq (hx.trans hy.symm)
  | @cons _ _ _ hd _ ih =>
    obtain ⟨_, a, b, hab, ha, hb⟩ := quotientGraph_adj_iff.mp hd
    exact (hs.reachable_of_quotientMk_eq (hx.trans ha.symm)).trans
      (hab.reachable.trans (ih hb hy))

/-- Taking the quotient of a simple graph `G` by a $G$-connected equivalence relation `s` yields a
canonical bijection between connected components of `G` and connected components of
`G.quotientGraph s`. -/
def IsConnectedSetoid.connectedComponentEquiv {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) :
    G.ConnectedComponent ≃ (G.quotientGraph s).ConnectedComponent where
  toFun := Quot.lift (fun x ↦ (G.quotientGraph s).connectedComponentMk (Quotient.mk s x))
    fun _ _ hxy ↦ ConnectedComponent.sound (reachable_quotientGraph_of_reachable hxy)
  invFun := Quot.lift
    (Quotient.lift (fun x ↦ G.connectedComponentMk x)
      fun _ _ hrel ↦ ConnectedComponent.sound
        (hs.reachable_of_quotientMk_eq (Quotient.sound hrel)))
    fun c₁ c₂ hc ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
      exact ConnectedComponent.sound (hs.reachable_of_reachable_quotientGraph hc rfl rfl)
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    rfl
  right_inv c := by
    obtain ⟨q, rfl⟩ := Quot.exists_rep c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl

@[simp, grind =]
lemma IsConnectedSetoid.connectedComponentEquiv_apply {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) (x : V) :
    hs.connectedComponentEquiv (G.connectedComponentMk x) =
      (G.quotientGraph s).connectedComponentMk (Quotient.mk s x) := by
  rfl

@[simp, grind =]
lemma IsConnectedSetoid.connectedComponentEquiv_symm_apply {G : SimpleGraph V} {s : Setoid V}
    (hs : G.IsConnectedSetoid s) (x : V) :
    hs.connectedComponentEquiv.symm
        ((G.quotientGraph s).connectedComponentMk (Quotient.mk s x)) =
      G.connectedComponentMk x := by
  rfl

/-- Canonical bijection between connected components of `G.sierpinskiGraph t` and connected
components of `G.sierpinskiGasket t`. -/
def sierpinskiGasketConnectedComponentEquiv (G : SimpleGraph V) (t : ℕ) :
    (G.sierpinskiGraph t).ConnectedComponent ≃ (G.sierpinskiGasket t).ConnectedComponent :=
  (G.sierpinskiLinkingSetoid_isConnectedSetoid t).connectedComponentEquiv.trans
    (Equiv.cast (by rw [sierpinskiGasket_def]))

@[simp, grind =]
lemma sierpinskiGasketConnectedComponentEquiv_apply (G : SimpleGraph V) (t : ℕ)
    (x : Fin t → V) :
    G.sierpinskiGasketConnectedComponentEquiv t ((G.sierpinskiGraph t).connectedComponentMk x) =
      (G.sierpinskiGasket t).connectedComponentMk (G.sierpinskiGasketProj t x) := by
  rfl

@[simp, grind =]
lemma sierpinskiGasketConnectedComponentEquiv_symm_apply (G : SimpleGraph V) (t : ℕ)
    (x : Fin t → V) :
    (G.sierpinskiGasketConnectedComponentEquiv t).symm
        ((G.sierpinskiGasket t).connectedComponentMk (G.sierpinskiGasketProj t x)) =
      (G.sierpinskiGraph t).connectedComponentMk x := by
  rfl

/-- Preconnectedness of `G` passes to `G.sierpinskiGasket t` for every `t : ℕ`. -/
theorem Preconnected.sierpinskiGasket {G : SimpleGraph V} (hG : G.Preconnected) (t : ℕ) :
    (G.sierpinskiGasket t).Preconnected := by
  intro u v
  obtain ⟨x, rfl⟩ := G.sierpinskiGasketProj_surjective t u
  obtain ⟨y, rfl⟩ := G.sierpinskiGasketProj_surjective t v
  rw [sierpinskiGasket_def, sierpinskiGasketProj_def]
  exact reachable_quotientGraph_of_reachable (hG.sierpinskiGraph t x y)

/-- Connectedness of `G` passes to `G.sierpinskiGasket t` for every `t : ℕ`. -/
theorem Connected.sierpinskiGasket {G : SimpleGraph V} (hG : G.Connected) (t : ℕ) :
    (G.sierpinskiGasket t).Connected := by
  have hpre : (G.sierpinskiGasket t).Preconnected := hG.preconnected.sierpinskiGasket t
  exact { preconnected := hpre, nonempty := ⟨G.sierpinskiGasketProj t (fun _ ↦ hG.nonempty.some)⟩ }

/-- For `1 ≤ t`, `G.sierpinskiGasket t` is connected if and only if `G` is connected. -/
theorem connected_sierpinskiGasket_iff {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) :
    (G.sierpinskiGasket t).Connected ↔ G.Connected := by
  rw [← connected_sierpinskiGraph_iff (G := G) ht]
  constructor
  · intro h
    obtain ⟨u⟩ := h.nonempty
    obtain ⟨x, rfl⟩ := G.sierpinskiGasketProj_surjective t u
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨x⟩ }
    rw [sierpinskiGasket_def] at h
    exact (G.sierpinskiLinkingSetoid_isConnectedSetoid t).reachable_of_reachable_quotientGraph
      (h.preconnected _ _) rfl rfl
  · intro h
    obtain ⟨x⟩ := h.nonempty
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨G.sierpinskiGasketProj t x⟩ }
    obtain ⟨a, rfl⟩ := G.sierpinskiGasketProj_surjective t u
    obtain ⟨b, rfl⟩ := G.sierpinskiGasketProj_surjective t v
    rw [sierpinskiGasket_def, sierpinskiGasketProj_def]
    exact reachable_quotientGraph_of_reachable (h.preconnected a b)

/-- For `t = 0`, `G.sierpinskiGasket 0` is the edgeless graph `⊥`. -/
@[simp]
theorem sierpinskiGasket_zero_eq_bot (G : SimpleGraph V) : G.sierpinskiGasket 0 = ⊥ := by
  ext u v
  simp [sierpinskiGasket_adj_iff]

/-- Over the edgeless graph `⊥`, `(⊥ : SimpleGraph V).sierpinskiGasket t` is edgeless for every
`t : ℕ`. -/
@[simp]
theorem sierpinskiGasket_bot (V : Type*) (t : ℕ) :
    (⊥ : SimpleGraph V).sierpinskiGasket t = ⊥ := by
  ext u v
  simp [sierpinskiGasket_adj_iff]

/-- Canonical graph isomorphism $S[G, 1] \simeq_g G$. -/
def sierpinskiGasketOneIso (G : SimpleGraph V) : G.sierpinskiGasket 1 ≃g G where
  toEquiv :=
    { toFun := Quotient.lift (fun x ↦ x 0) fun _ _ hrel ↦ by
        rcases sierpinskiLinkingSetoid_rel_iff.mp hrel with rfl | hlink
        · rfl
        · rw [isSierpinskiLinkingEdge_iff] at hlink
          rcases hlink with ⟨p, hp, _⟩
          omega
      invFun := fun a ↦ G.sierpinskiGasketProj 1 (Function.const (Fin 1) a)
      left_inv := fun u ↦ by
        obtain ⟨x, hx⟩ := G.sierpinskiGasketProj_surjective 1 u
        rw [← hx, sierpinskiGasketProj_def]
        dsimp
        congr 1
        funext i
        rw [Fin.eq_zero i]
        rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro u v
    induction u using Quotient.ind with | _ x =>
    induction v using Quotient.ind with | _ y =>
    simp only [Equiv.coe_fn_mk, Quotient.lift_mk, sierpinskiGasket_adj_iff, ne_eq,
      sierpinskiGasketProj_def, Quotient.eq, sierpinskiLinkingSetoid_rel_iff,
      sierpinskiGraph_adj_iff]
    constructor
    · intro h
      refine ⟨fun heq ↦ ?_, x, y, ?_, Or.inl rfl, Or.inl rfl⟩
      · rcases heq with hxy | hlink
        · exact G.loopless.irrefl (x 0) (by rw [← congrFun hxy 0] at h; exact h)
        · rw [isSierpinskiLinkingEdge_iff] at hlink
          rcases hlink with ⟨p, hp, _⟩
          omega
      · exact ⟨0, fun i hi ↦ (Fin.not_lt_zero i hi).elim, h,
          fun i hi ↦ (lt_irrefl (0 : Fin 1) (Fin.eq_zero i ▸ hi)).elim⟩
    · rintro ⟨_, a, b, ⟨p, _, hadj, _⟩, ha, hb⟩
      have ha' : a 0 = x 0 := by
        rcases ha with rfl | hlink
        · rfl
        · rw [isSierpinskiLinkingEdge_iff] at hlink
          rcases hlink with ⟨q, hq, _⟩
          omega
      have hb' : b 0 = y 0 := by
        rcases hb with rfl | hlink
        · rfl
        · rw [isSierpinskiLinkingEdge_iff] at hlink
          rcases hlink with ⟨q, hq, _⟩
          omega
      rw [Fin.eq_zero p] at hadj
      rwa [← ha', ← hb']

@[simp, grind =]
lemma sierpinskiGasketOneIso_apply (G : SimpleGraph V) (x : Fin 1 → V) :
    G.sierpinskiGasketOneIso (G.sierpinskiGasketProj 1 x) = x 0 := by
  rfl

@[simp, grind =]
lemma sierpinskiGasketOneIso_symm_apply (G : SimpleGraph V) (a : V) :
    (G.sierpinskiGasketOneIso).symm a = G.sierpinskiGasketProj 1 (Function.const (Fin 1) a) := by
  rfl

/-- Functorial action of a graph homomorphism `f : G →g H` on `SimpleGraph.sierpinskiGasket`. -/
def Hom.sierpinskiGasketMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (t : ℕ) :
    G.sierpinskiGasket t →g H.sierpinskiGasket t where
  toFun := Quotient.lift (fun x ↦ H.sierpinskiGasketProj t (fun i ↦ f (x i))) fun x y hrel ↦ by
    apply Quotient.sound
    rcases sierpinskiLinkingSetoid_rel_iff.mp hrel with rfl | hlink
    · exact Or.inl rfl
    · rw [isSierpinskiLinkingEdge_iff] at hlink
      rcases hlink with ⟨p, hp, hlt, hadj, hgt⟩
      exact Or.inr (isSierpinskiLinkingEdge_iff.mpr
        ⟨p, hp, fun i hi ↦ congrArg f (hlt i hi), f.map_adj hadj,
          fun i hi ↦ ⟨congrArg f (hgt i hi).1, congrArg f (hgt i hi).2⟩⟩)
  map_rel' := by
    intro u v huv
    rw [sierpinskiGasket_adj_iff] at huv
    rcases huv with ⟨hne, x, y, hadj, rfl, rfl⟩
    rw [sierpinskiGasket_adj_iff]
    simp only [sierpinskiGasketProj_def, Quotient.lift_mk]
    rcases sierpinskiGraph_adj_iff.mp hadj with ⟨p, hlt, hpadj, hgt⟩
    refine ⟨?_, fun i ↦ f (x i), fun i ↦ f (y i), ?_, rfl, rfl⟩
    · intro hproj
      rw [Quotient.eq] at hproj
      rcases sierpinskiLinkingSetoid_rel_iff.mp hproj with hxy | hlink
      · exact H.ne_of_adj (f.map_adj hpadj) (congrFun hxy p)
      · rw [isSierpinskiLinkingEdge_iff] at hlink
        rcases hlink with ⟨q, hq, hltq, hqadj, hgtq⟩
        rcases lt_trichotomy q p with hqp | rfl | hpq
        · exact (H.ne_of_adj hqadj) (congrArg f (hlt q hqp))
        · exact hne (Quotient.sound (Or.inr (isSierpinskiLinkingEdge_iff.mpr
            ⟨q, hq, hlt, hpadj, hgt⟩)))
        · have hq_next : q < ⟨q.val + 1, hq⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self q.val)
          have hfx : f (x q) = f (x ⟨q.val + 1, hq⟩) :=
            congrArg f ((hgt q hpq).1.trans (hgt ⟨q.val + 1, hq⟩ (lt_trans hpq hq_next)).1.symm)
          have hq1 : f (x ⟨q.val + 1, hq⟩) = f (y q) := (hgtq ⟨q.val + 1, hq⟩ hq_next).1
          exact H.ne_of_adj hqadj (hfx.trans hq1)
    · exact sierpinskiGraph_adj_iff.mpr ⟨p, fun i hi ↦ congrArg f (hlt i hi), f.map_adj hpadj,
        fun i hi ↦ ⟨congrArg f (hgt i hi).1, congrArg f (hgt i hi).2⟩⟩

@[simp, grind =]
lemma Hom.sierpinskiGasketMap_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (t : ℕ) (x : Fin t → V) :
    f.sierpinskiGasketMap t (G.sierpinskiGasketProj t x) =
      H.sierpinskiGasketProj t (fun i ↦ f (x i)) := by
  rfl

/-- Functorial action of a graph embedding `f : G ↪g H` on `SimpleGraph.sierpinskiGasket`. -/
def Embedding.sierpinskiGasketMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (t : ℕ) :
    G.sierpinskiGasket t ↪g H.sierpinskiGasket t where
  toFun := f.toHom.sierpinskiGasketMap t
  inj' := by
    intro u v huv
    obtain ⟨x, hx⟩ := G.sierpinskiGasketProj_surjective t u
    obtain ⟨y, hy⟩ := G.sierpinskiGasketProj_surjective t v
    rw [← hx, ← hy, Hom.sierpinskiGasketMap_apply, Hom.sierpinskiGasketMap_apply,
      sierpinskiGasketProj_eq_iff] at huv
    rw [← hx, ← hy, sierpinskiGasketProj_eq_iff]
    rcases huv with hxy | hlink
    · exact Or.inl (funext fun i ↦ f.injective (congrFun hxy i))
    · rw [isSierpinskiLinkingEdge_iff] at hlink
      rcases hlink with ⟨p, hp, hlt, hadj, hgt⟩
      exact Or.inr (isSierpinskiLinkingEdge_iff.mpr
        ⟨p, hp, fun i hi ↦ f.injective (hlt i hi), f.map_adj_iff.mp hadj,
          fun i hi ↦ ⟨f.injective (hgt i hi).1, f.injective (hgt i hi).2⟩⟩)
  map_rel_iff' := by
    intro u v
    obtain ⟨x, hx⟩ := G.sierpinskiGasketProj_surjective t u
    obtain ⟨y, hy⟩ := G.sierpinskiGasketProj_surjective t v
    rw [← hx, ← hy]
    change (H.sierpinskiGasket t).Adj (f.toHom.sierpinskiGasketMap t (G.sierpinskiGasketProj t x))
        (f.toHom.sierpinskiGasketMap t (G.sierpinskiGasketProj t y)) ↔
      (G.sierpinskiGasket t).Adj (G.sierpinskiGasketProj t x) (G.sierpinskiGasketProj t y)
    constructor
    · intro hadj
      rw [Hom.sierpinskiGasketMap_apply, Hom.sierpinskiGasketMap_apply,
        sierpinskiGasket_adj_iff] at hadj
      rcases hadj with ⟨hne, a', b', hadj', ha', hb'⟩
      have rep_preimage : ∀ {z : Fin t → V} {a : Fin t → W},
          H.sierpinskiGasketProj t a = H.sierpinskiGasketProj t (fun i ↦ f (z i)) →
          ∃ z' : Fin t → V, G.sierpinskiGasketProj t z' = G.sierpinskiGasketProj t z ∧
            a = fun i ↦ f (z' i) := by
        intro z a haz
        rw [sierpinskiGasketProj_eq_iff] at haz
        rcases haz with rfl | hlink
        · exact ⟨z, rfl, rfl⟩
        · rw [isSierpinskiLinkingEdge_iff] at hlink
          rcases hlink with ⟨p, hp, hlt, hadj_p, hgt⟩
          have hp_next : p < ⟨p.val + 1, hp⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.val)
          have ha_eq : a p = f (z ⟨p.val + 1, hp⟩) := (hgt ⟨p.val + 1, hp⟩ hp_next).2.symm
          have hz_const : ∀ i > p, z i = z ⟨p.val + 1, hp⟩ := fun i hi ↦
            f.injective ((hgt i hi).2.trans (hgt ⟨p.val + 1, hp⟩ hp_next).2.symm)
          refine ⟨fun i ↦ if i < p then z i else if i = p then z ⟨p.val + 1, hp⟩ else z p,
            sierpinskiGasketProj_eq_iff.mpr (Or.inr (isSierpinskiLinkingEdge_iff.mpr
              ⟨p, hp, fun i hi ↦ by simp [hi], ?_, fun i hi ↦ ?_⟩)), funext fun i ↦ ?_⟩
          · simp only [lt_irrefl, ↓reduceIte]
            rw [ha_eq] at hadj_p
            exact f.map_adj_iff.mp hadj_p
          · simp only [not_lt_of_gt hi, ↓reduceIte, ne_of_gt hi, lt_irrefl, hz_const i hi,
              and_self]
          · rcases lt_trichotomy i p with hip | rfl | hpi
            · simp only [hip, ↓reduceIte]; exact hlt i hip
            · simp only [lt_irrefl, ↓reduceIte]; exact ha_eq
            · simp only [not_lt_of_gt hpi, ↓reduceIte, ne_of_gt hpi]
              exact (hgt i hpi).1
      obtain ⟨x', hx', rfl⟩ := rep_preimage ha'
      obtain ⟨y', hy', rfl⟩ := rep_preimage hb'
      rw [sierpinskiGasket_adj_iff]
      refine ⟨fun heq ↦ hne (congrArg (f.toHom.sierpinskiGasketMap t) heq),
        x', y', (f.sierpinskiGraphMap t).map_adj_iff.mp hadj', hx', hy'⟩
    · exact (f.toHom.sierpinskiGasketMap t).map_rel'

@[simp, grind =]
lemma Embedding.sierpinskiGasketMap_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (t : ℕ) (x : Fin t → V) :
    f.sierpinskiGasketMap t (G.sierpinskiGasketProj t x) =
      H.sierpinskiGasketProj t (fun i ↦ f (x i)) := by
  rfl

/-- Functorial action of a graph isomorphism `f : G ≃g H` on `SimpleGraph.sierpinskiGasket`. -/
def Iso.sierpinskiGasketCongr {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (t : ℕ) :
    G.sierpinskiGasket t ≃g H.sierpinskiGasket t where
  toFun := f.toEmbedding.sierpinskiGasketMap t
  invFun := f.symm.toEmbedding.sierpinskiGasketMap t
  left_inv u := by
    obtain ⟨x, hx⟩ := G.sierpinskiGasketProj_surjective t u
    rw [← hx]
    simp
  right_inv v := by
    obtain ⟨y, hy⟩ := H.sierpinskiGasketProj_surjective t v
    rw [← hy]
    simp
  map_rel_iff' {u v} := (f.toEmbedding.sierpinskiGasketMap t).map_rel_iff' (a := u) (b := v)

@[simp, grind =]
lemma Iso.sierpinskiGasketCongr_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (t : ℕ) (x : Fin t → V) :
    f.sierpinskiGasketCongr t (G.sierpinskiGasketProj t x) =
      H.sierpinskiGasketProj t (fun i ↦ f (x i)) := by
  rfl

@[simp, grind =]
lemma Iso.sierpinskiGasketCongr_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (t : ℕ) (y : Fin t → W) :
    (f.sierpinskiGasketCongr t).symm (H.sierpinskiGasketProj t y) =
      G.sierpinskiGasketProj t (fun i ↦ f.symm (y i)) := by
  rfl

end ConnectedQuotientsAndBasic

/-! ### 3. Prefix Copies, Base-Graph Embeddings, and Distinguished Vertices -/

section CopiesAndVertices

variable {V : Type*}

/-- The extreme vertex `π(a, a, ..., a)` corresponding to `a : V` in `G.sierpinskiGasket t`. -/
def sierpinskiGasketExtreme (G : SimpleGraph V) (t : ℕ) (a : V) :
    Quotient (G.sierpinskiLinkingSetoid t) :=
  G.sierpinskiGasketProj t (Function.const (Fin t) a)

/-- Definitional expansion of `SimpleGraph.sierpinskiGasketExtreme`. -/
lemma sierpinskiGasketExtreme_def (G : SimpleGraph V) (t : ℕ) (a : V) :
    G.sierpinskiGasketExtreme t a = G.sierpinskiGasketProj t (Function.const (Fin t) a) := by
  rfl

/-- The vertex `{a, b}_{t+1}` of `G.sierpinskiGasket (t + 1)` obtained by contracting the step-`t+1`
linking edge between `(a, b, ..., b)` and `(b, a, ..., a)`. -/
def sierpinskiGasketContracted (G : SimpleGraph V) (t : ℕ) (a b : V) :
    Quotient (G.sierpinskiLinkingSetoid (t + 1)) :=
  G.sierpinskiGasketProj (t + 1) (Fin.cons a (Function.const (Fin t) b))

/-- Definitional expansion of `SimpleGraph.sierpinskiGasketContracted`. -/
lemma sierpinskiGasketContracted_def (G : SimpleGraph V) (t : ℕ) (a b : V) :
    G.sierpinskiGasketContracted t a b =
      G.sierpinskiGasketProj (t + 1) (Fin.cons a (Function.const (Fin t) b)) := by
  rfl

/-- When `G.Adj a b` and `1 ≤ t`, `G.sierpinskiGasketContracted t a b` is symmetric in `a` and
`b`. -/
lemma sierpinskiGasketContracted_comm {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t) {a b : V}
    (hadj : G.Adj a b) :
    G.sierpinskiGasketContracted t a b = G.sierpinskiGasketContracted t b a := by
  rw [sierpinskiGasketContracted_def, sierpinskiGasketContracted_def, sierpinskiGasketProj_eq_iff]
  refine Or.inr (isSierpinskiLinkingEdge_iff.mpr
    ⟨0, Nat.succ_lt_succ ht, fun i hi ↦ (Fin.not_lt_zero i hi).elim, ?_, fun i hi ↦ ?_⟩)
  · simpa using hadj
  · cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hi).elim
    | succ j => simp

private lemma sierpinskiLinking_cons_iff {G : SimpleGraph V} {t : ℕ} {a : V}
    {u w : Fin t → V} :
    G.IsSierpinskiLinkingEdge (t + 1) (Fin.cons (α := fun _ ↦ V) a u)
        (Fin.cons (α := fun _ ↦ V) a w) ↔
      G.IsSierpinskiLinkingEdge t u w := by
  rw [isSierpinskiLinkingEdge_iff, isSierpinskiLinkingEdge_iff]
  constructor
  · rintro ⟨p, hp, hlt, hadj, hgt⟩
    induction p using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hadj
      exact (G.loopless.irrefl a hadj).elim
    | succ q =>
      refine ⟨q, Nat.succ_lt_succ_iff.mp hp, fun i hi ↦ ?_, hadj, fun i hi ↦ ?_⟩
      · simpa using hlt i.succ (Fin.succ_lt_succ_iff.mpr hi)
      · simpa using hgt i.succ (Fin.succ_lt_succ_iff.mpr hi)
  · rintro ⟨q, hq, hlt, hadj, hgt⟩
    refine ⟨q.succ, Nat.succ_lt_succ hq, fun i hi ↦ ?_, hadj, fun i hi ↦ ?_⟩
    · cases i using Fin.cases with
      | zero => rfl
      | succ j => exact hlt j (Fin.succ_lt_succ_iff.mp hi)
    · cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hi).elim
      | succ j => exact hgt j (Fin.succ_lt_succ_iff.mp hi)

private lemma sierpinskiLinking_head_ne_iff {G : SimpleGraph V} {t : ℕ}
    {x y : Fin (t + 1) → V} (hne : x 0 ≠ y 0) :
    G.IsSierpinskiLinkingEdge (t + 1) x y ↔
      1 ≤ t ∧ G.Adj (x 0) (y 0) ∧ Fin.tail x = Function.const (Fin t) (y 0) ∧
        Fin.tail y = Function.const (Fin t) (x 0) := by
  rw [isSierpinskiLinkingEdge_iff]
  constructor
  · rintro ⟨p, hp, hlt, hadj, hgt⟩
    cases p using Fin.cases with
    | zero =>
      refine ⟨Nat.lt_succ_iff.mp hp, hadj, funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · exact (hgt j.succ (Fin.succ_pos j)).1
      · exact (hgt j.succ (Fin.succ_pos j)).2
    | succ q =>
      exact (hne (hlt 0 (Fin.succ_pos q))).elim
  · rintro ⟨ht, hadj, hx, hy⟩
    refine ⟨0, Nat.succ_lt_succ ht, fun i hi ↦ (Fin.not_lt_zero i hi).elim, hadj, fun i hi ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hi).elim
    | succ j => exact ⟨congrFun hx j, congrFun hy j⟩

private lemma not_sierpinskiGraph_adj_of_linking_head_ne {G : SimpleGraph V} {t : ℕ}
    {a : V} {u w : Fin t → V} {x y : Fin (t + 1) → V}
    (hx : G.sierpinskiGasketProj (t + 1) x = G.sierpinskiGasketProj (t + 1) (Fin.cons a u))
    (hy : G.sierpinskiGasketProj (t + 1) y = G.sierpinskiGasketProj (t + 1) (Fin.cons a w))
    (hx0 : x 0 ≠ a)
    (hadj : (G.sierpinskiGraph (t + 1)).Adj x y)
    (hne : G.sierpinskiGasketProj (t + 1) x ≠ G.sierpinskiGasketProj (t + 1) y) : False := by
  rw [sierpinskiGasketProj_eq_iff] at hx hy
  have hx_link : G.IsSierpinskiLinkingEdge (t + 1) x (Fin.cons a u) := by
    rcases hx with hxy | hlink
    · exact (hx0 (by rw [hxy]; rfl)).elim
    · exact hlink
  obtain ⟨ht, _, hxtail, hutail⟩ := (sierpinskiLinking_head_ne_iff (by simp [hx0])).mp hx_link
  simp only [Fin.cons_zero, Fin.tail_cons] at hxtail hutail
  by_cases hy0 : y 0 = x 0
  · rw [sierpinskiGraph_succ_adj_of_head_eq hy0.symm] at hadj
    rw [hxtail] at hadj
    obtain ⟨q, _, hqadj, _⟩ := sierpinskiGraph_adj_iff.mp hadj
    have hconst : Function.const (Fin t) a q = a := rfl
    rw [hconst] at hqadj
    rcases hy with hyw | hylink
    · rw [← hy0] at hx0
      exact hx0 (by rw [hyw]; rfl)
    · have hy_ne_a : y 0 ≠ a := by rw [hy0]; exact hx0
      obtain ⟨_, _, hytail, _⟩ := (sierpinskiLinking_head_ne_iff (by simp [hy_ne_a])).mp hylink
      simp only [Fin.cons_zero] at hytail
      rw [hytail] at hqadj
      exact G.loopless.irrefl a hqadj
  · obtain ⟨_, hxt, hyt⟩ := (sierpinskiGraph_succ_adj_of_head_ne (Ne.symm hy0)).mp hadj
    have hlast_x' : Fin.tail x ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ = a :=
      congrFun hxtail ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
    have hy0_eq_a : y 0 = a := by
      have := congrFun hxt ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
      exact this.symm.trans hlast_x'
    have hyt_eq : y = Fin.cons a u := by
      funext i
      cases i using Fin.cases with
      | zero => exact hy0_eq_a
      | succ j => exact (congrFun hyt j).trans (congrFun hutail j).symm
    have hlink_xy : G.IsSierpinskiLinkingEdge (t + 1) x y := by
      rw [hyt_eq]
      exact hx_link
    exact hne (sierpinskiGasketProj_eq_iff.mpr (Or.inr hlink_xy))

/-- Canonical graph embedding of `G.sierpinskiGasket t` as the `a`-th prefix block
$S_a[G, t + 1]$ inside `G.sierpinskiGasket (t + 1)`. -/
def sierpinskiGasketPrefixEmb (G : SimpleGraph V) (t : ℕ) (a : V) :
    G.sierpinskiGasket t ↪g G.sierpinskiGasket (t + 1) where
  toFun := Quotient.lift (fun u ↦ G.sierpinskiGasketProj (t + 1) (Fin.cons a u)) fun u w hrel ↦ by
    apply Quotient.sound
    rcases sierpinskiLinkingSetoid_rel_iff.mp hrel with rfl | hlink
    · exact Or.inl rfl
    · exact Or.inr (sierpinskiLinking_cons_iff.mpr hlink)
  inj' := by
    intro u w huw
    obtain ⟨x, hx⟩ := G.sierpinskiGasketProj_surjective t u
    obtain ⟨y, hy⟩ := G.sierpinskiGasketProj_surjective t w
    rw [← hx, ← hy] at huw ⊢
    change G.sierpinskiGasketProj (t + 1) (Fin.cons a x) =
      G.sierpinskiGasketProj (t + 1) (Fin.cons a y) at huw
    rw [sierpinskiGasketProj_eq_iff] at huw ⊢
    rcases huw with hxy | hlink
    · exact Or.inl (Fin.cons_right_injective (α := fun _ ↦ V) a hxy)
    · exact Or.inr (sierpinskiLinking_cons_iff.mp hlink)
  map_rel_iff' := by
    intro u w
    obtain ⟨x, hx⟩ := G.sierpinskiGasketProj_surjective t u
    obtain ⟨y, hy⟩ := G.sierpinskiGasketProj_surjective t w
    rw [← hx, ← hy]
    change (G.sierpinskiGasket (t + 1)).Adj (G.sierpinskiGasketProj (t + 1) (Fin.cons a x))
        (G.sierpinskiGasketProj (t + 1) (Fin.cons a y)) ↔
      (G.sierpinskiGasket t).Adj (G.sierpinskiGasketProj t x) (G.sierpinskiGasketProj t y)
    simp only [sierpinskiGasket_adj_iff, ne_eq, sierpinskiGasketProj_eq_iff]
    constructor
    · rintro ⟨hne, a', b', hadj, ha', hb'⟩
      have ha_proj : G.sierpinskiGasketProj (t + 1) a' =
          G.sierpinskiGasketProj (t + 1) (Fin.cons a x) := sierpinskiGasketProj_eq_iff.mpr ha'
      have hb_proj : G.sierpinskiGasketProj (t + 1) b' =
          G.sierpinskiGasketProj (t + 1) (Fin.cons a y) := sierpinskiGasketProj_eq_iff.mpr hb'
      by_cases ha0 : a' 0 = a
      · by_cases hb0 : b' 0 = a
        · rw [sierpinskiGraph_succ_adj_of_head_eq (ha0.trans hb0.symm)] at hadj
          have ha_tail : Fin.tail a' = x ∨ G.IsSierpinskiLinkingEdge t (Fin.tail a') x := by
            rcases ha' with ha_eq | ha_link
            · exact Or.inl (by rw [ha_eq]; exact Fin.tail_cons _ _)
            · rw [← Fin.cons_self_tail a', ha0] at ha_link
              exact Or.inr (sierpinskiLinking_cons_iff.mp ha_link)
          have hb_tail : Fin.tail b' = y ∨ G.IsSierpinskiLinkingEdge t (Fin.tail b') y := by
            rcases hb' with hb_eq | hb_link
            · exact Or.inl (by rw [hb_eq]; exact Fin.tail_cons _ _)
            · rw [← Fin.cons_self_tail b', hb0] at hb_link
              exact Or.inr (sierpinskiLinking_cons_iff.mp hb_link)
          refine ⟨fun hxy ↦ hne ?_, Fin.tail a', Fin.tail b', hadj, ha_tail, hb_tail⟩
          rcases hxy with rfl | hlink
          · exact Or.inl rfl
          · exact Or.inr (sierpinskiLinking_cons_iff.mpr hlink)
        · exact (not_sierpinskiGraph_adj_of_linking_head_ne hb_proj ha_proj hb0 hadj.symm
            fun h ↦ hne (sierpinskiGasketProj_eq_iff.mp ((ha_proj.symm.trans h.symm).trans
              hb_proj))).elim
      · exact (not_sierpinskiGraph_adj_of_linking_head_ne ha_proj hb_proj ha0 hadj
          fun h ↦ hne (sierpinskiGasketProj_eq_iff.mp ((ha_proj.symm.trans h).trans
            hb_proj))).elim
    · rintro ⟨hne, x', y', hadj, hx', hy'⟩
      refine ⟨fun heq ↦ hne ?_, Fin.cons a x', Fin.cons a y',
        (G.sierpinskiPrefixEmb t a).map_adj_iff.mpr hadj, ?_, ?_⟩
      · rcases heq with hxy | hlink
        · exact Or.inl (Fin.cons_right_injective (α := fun _ ↦ V) a hxy)
        · exact Or.inr (sierpinskiLinking_cons_iff.mp hlink)
      · rcases hx' with rfl | hlink
        · exact Or.inl rfl
        · exact Or.inr (sierpinskiLinking_cons_iff.mpr hlink)
      · rcases hy' with rfl | hlink
        · exact Or.inl rfl
        · exact Or.inr (sierpinskiLinking_cons_iff.mpr hlink)

@[simp, grind =]
lemma sierpinskiGasketPrefixEmb_apply (G : SimpleGraph V) (t : ℕ) (a : V) (u : Fin t → V) :
    G.sierpinskiGasketPrefixEmb t a (G.sierpinskiGasketProj t u) =
      G.sierpinskiGasketProj (t + 1) (Fin.cons a u) := by
  rfl

/-- The vertex set of the `a`-th prefix block $S_a[G, t + 1]$ in `G.sierpinskiGasket (t + 1)`. -/
def sierpinskiGasketPrefixSet (G : SimpleGraph V) (t : ℕ) (a : V) :
    Set (Quotient (G.sierpinskiLinkingSetoid (t + 1))) :=
  Set.range (G.sierpinskiGasketPrefixEmb t a)

/-- Definitional expansion of `SimpleGraph.sierpinskiGasketPrefixSet`. -/
lemma sierpinskiGasketPrefixSet_def (G : SimpleGraph V) (t : ℕ) (a : V) :
    G.sierpinskiGasketPrefixSet t a = Set.range (G.sierpinskiGasketPrefixEmb t a) := by
  rfl

/-- Membership characterization for `SimpleGraph.sierpinskiGasketPrefixSet`. -/
lemma mem_sierpinskiGasketPrefixSet {G : SimpleGraph V} {t : ℕ} {a : V}
    {v : Quotient (G.sierpinskiLinkingSetoid (t + 1))} :
    v ∈ G.sierpinskiGasketPrefixSet t a ↔
      ∃ x : Fin (t + 1) → V, x 0 = a ∧ G.sierpinskiGasketProj (t + 1) x = v := by
  rw [sierpinskiGasketPrefixSet_def]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw⟩ := G.sierpinskiGasketProj_surjective t u
    rw [← hw, sierpinskiGasketPrefixEmb_apply]
    exact ⟨Fin.cons a w, Fin.cons_zero (α := fun _ ↦ V) a w, rfl⟩
  · rintro ⟨x, hx0, rfl⟩
    refine ⟨G.sierpinskiGasketProj t (Fin.tail x), ?_⟩
    rw [sierpinskiGasketPrefixEmb_apply]
    congr 1
    rw [← hx0, Fin.cons_self_tail]

/-- Every vertex of `G.sierpinskiGasket (t + 1)` lies in at least one prefix block
`G.sierpinskiGasketPrefixSet t a`. -/
lemma iUnion_sierpinskiGasketPrefixSet_eq_univ (G : SimpleGraph V) (t : ℕ) :
    ⋃ a : V, G.sierpinskiGasketPrefixSet t a = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, mem_sierpinskiGasketPrefixSet, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := G.sierpinskiGasketProj_surjective (t + 1) v
  exact ⟨x 0, x, rfl, rfl⟩

/-- Canonical graph embedding `G ↪g G.sierpinskiGasket (t + 1)` indexed by a prefix
`w : Fin t → V`, mapping `a : V` to `π(w, a)`. -/
def sierpinskiGasketCopyEmb (G : SimpleGraph V) :
    (t : ℕ) → (Fin t → V) → G ↪g G.sierpinskiGasket (t + 1)
  | 0, _ => G.sierpinskiGasketOneIso.symm.toEmbedding
  | t + 1, w =>
    (G.sierpinskiGasketPrefixEmb (t + 1) (w 0)).comp
      (G.sierpinskiGasketCopyEmb t (Fin.tail w))

@[simp, grind =]
lemma sierpinskiGasketCopyEmb_zero (G : SimpleGraph V) (w : Fin 0 → V) (a : V) :
    G.sierpinskiGasketCopyEmb 0 w a =
      G.sierpinskiGasketProj 1 (Function.const (Fin 1) a) := by
  rfl

@[simp, grind =]
lemma sierpinskiGasketCopyEmb_succ (G : SimpleGraph V) (t : ℕ) (w : Fin (t + 1) → V)
    (a : V) :
    G.sierpinskiGasketCopyEmb (t + 1) w a =
      G.sierpinskiGasketPrefixEmb (t + 1) (w 0)
        (G.sierpinskiGasketCopyEmb t (Fin.tail w) a) := by
  rfl

/-- Explicit word formula for `SimpleGraph.sierpinskiGasketCopyEmb`: appending `a` to the prefix
`w : Fin t → V`. -/
lemma sierpinskiGasketCopyEmb_apply_eq (G : SimpleGraph V) (t : ℕ) (w : Fin t → V) (a : V) :
    G.sierpinskiGasketCopyEmb t w a =
      G.sierpinskiGasketProj (t + 1)
        (fun i ↦ if h : i.val < t then w ⟨i.val, h⟩ else a) := by
  induction t with
  | zero =>
    rw [sierpinskiGasketCopyEmb_zero]
    simp only [Nat.not_lt_zero, ↓reduceDIte]
    rfl
  | succ k ih =>
    rw [sierpinskiGasketCopyEmb_succ, ih (Fin.tail w), sierpinskiGasketPrefixEmb_apply]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      by_cases hj : j.val < k
      · simp [hj, Fin.tail]
      · simp [hj]

/-- Every `k`-clique in `G` lifts along `G.sierpinskiGasketCopyEmb t w` to a
`k`-clique in `G.sierpinskiGasket (t + 1)`. -/
theorem IsNClique.sierpinskiGasket {G : SimpleGraph V} {t k : ℕ}
    (w : Fin t → V) {s : Finset V} (hs : G.IsNClique k s) :
    (G.sierpinskiGasket (t + 1)).IsNClique k
      (s.map (G.sierpinskiGasketCopyEmb t w).toEmbedding) := by
  refine ⟨fun a ha b hb hab ↦ ?_, by simp [hs.card_eq]⟩
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  exact (G.sierpinskiGasketCopyEmb t w).map_adj_iff.mpr
    (hs.isClique ha' hb' (fun h ↦ hab (congrArg _ h)))

/-- For `1 ≤ t` and finite `V`, the clique number of `G` is at most that of
`G.sierpinskiGasket t`. -/
theorem le_cliqueNum_sierpinskiGasket [Finite V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    G.cliqueNum ≤ (G.sierpinskiGasket t).cliqueNum := by
  by_cases hV : IsEmpty V
  · simp
  · rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hs' := hs.sierpinskiGasket (Function.const (Fin m) v₀)
    exact hs'.card_eq ▸ hs'.isClique.card_le_cliqueNum

/-- For `1 ≤ t`, the chromatic number of `G` is at most that of `G.sierpinskiGasket t`. -/
theorem le_chromaticNumber_sierpinskiGasket (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    G.chromaticNumber ≤ (G.sierpinskiGasket t).chromaticNumber := by
  by_cases hV : IsEmpty V
  · simp [chromaticNumber_eq_zero_of_isEmpty]
  · rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact chromaticNumber_mono_of_hom
      (G.sierpinskiGasketCopyEmb m (Function.const (Fin m) v₀)).toHom

end CopiesAndVertices

/-! ### 4. Chromatic Number Conjecture for Generalized Sierpiński Gasket Graphs -/

section Conjecture

universe u

/-- A simple graph `G` satisfies the **Sierpiński gasket chromatic equality** at parameter `t` if
`(G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber`. -/
def SatisfiesSierpinskiGasketChromatic {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  (G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber

/-- Definitional expansion of `SimpleGraph.SatisfiesSierpinskiGasketChromatic`. -/
lemma satisfiesSierpinskiGasketChromatic_def {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    G.SatisfiesSierpinskiGasketChromatic t =
      ((G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber) := by
  rfl

/-- Characterization of `SimpleGraph.SatisfiesSierpinskiGasketChromatic`. -/
@[simp, grind =]
lemma satisfiesSierpinskiGasketChromatic_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} :
    G.SatisfiesSierpinskiGasketChromatic t ↔
      (G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber := by
  rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesSierpinskiGasketChromatic`. -/
theorem Iso.satisfiesSierpinskiGasketChromatic_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.SatisfiesSierpinskiGasketChromatic t ↔ H.SatisfiesSierpinskiGasketChromatic t := by
  rw [SimpleGraph.satisfiesSierpinskiGasketChromatic_iff,
    SimpleGraph.satisfiesSierpinskiGasketChromatic_iff,
    chromaticNumber_congr (e.sierpinskiGasketCongr t), chromaticNumber_congr e]

/-- **Sierpiński Gasket Chromatic Conjecture** (Attarzadeh–Abbasi–Behtoei, 2024, open): for every
simple graph `G` on a vertex type `V : Type u` and every positive integer `t ≥ 1`,
`χ(S[G, t]) = χ(G)`. -/
def SierpinskiGasketChromaticConjecture : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (t : ℕ), 1 ≤ t → G.SatisfiesSierpinskiGasketChromatic t

/-- Definitional expansion of `SimpleGraph.SierpinskiGasketChromaticConjecture`. -/
lemma sierpinskiGasketChromaticConjecture_def :
    SierpinskiGasketChromaticConjecture.{u} =
      ∀ {V : Type u} (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
        G.SatisfiesSierpinskiGasketChromatic t := by
  rfl

/-- Characterization of `SimpleGraph.SierpinskiGasketChromaticConjecture`. -/
lemma sierpinskiGasketChromaticConjecture_iff :
    SierpinskiGasketChromaticConjecture.{u} ↔
      ∀ {V : Type u} (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
        (G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber := by
  rfl

/-- Unconditional base case at `t = 1`: `χ(S[G, 1]) = χ(G)` for every simple graph `G`. -/
theorem satisfiesSierpinskiGasketChromatic_one {V : Type*} (G : SimpleGraph V) :
    G.SatisfiesSierpinskiGasketChromatic 1 := by
  rw [satisfiesSierpinskiGasketChromatic_iff]
  exact chromaticNumber_congr G.sierpinskiGasketOneIso

/-- Unconditional edgeless base case: `(⊥ : SimpleGraph V)` satisfies
`χ(S[⊥, t]) = χ(⊥)` for all `t ≥ 1`. -/
theorem satisfiesSierpinskiGasketChromatic_bot (V : Type*) {t : ℕ} (ht : 1 ≤ t) :
    (⊥ : SimpleGraph V).SatisfiesSierpinskiGasketChromatic t := by
  rw [satisfiesSierpinskiGasketChromatic_iff, sierpinskiGasket_bot]
  by_cases hV : IsEmpty V
  · have : IsEmpty (Quotient ((⊥ : SimpleGraph V).sierpinskiLinkingSetoid t)) := by
      refine ⟨fun u ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (⊥ : SimpleGraph V).sierpinskiGasketProj_surjective t u
      exact hV.false (x ⟨0, ht⟩)
    simp [chromaticNumber_eq_zero_of_isEmpty]
  · rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    have : Nonempty V := ⟨v₀⟩
    have : Nonempty (Quotient ((⊥ : SimpleGraph V).sierpinskiLinkingSetoid t)) :=
      ⟨(⊥ : SimpleGraph V).sierpinskiGasketProj t (Function.const (Fin t) v₀)⟩
    simp [chromaticNumber_bot]

/-- Unconditional empty-graph base case: every graph on an empty vertex type satisfies
`χ(S[G, t]) = χ(G)` for all `t ≥ 1`. -/
theorem satisfiesSierpinskiGasketChromatic_of_isEmpty {V : Type*} [IsEmpty V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    G.SatisfiesSierpinskiGasketChromatic t := by
  have : IsEmpty (Quotient (G.sierpinskiLinkingSetoid t)) := by
    refine ⟨fun u ↦ ?_⟩
    obtain ⟨x, rfl⟩ := G.sierpinskiGasketProj_surjective t u
    exact IsEmpty.false (x ⟨0, ht⟩)
  simp [SatisfiesSierpinskiGasketChromatic, chromaticNumber_eq_zero_of_isEmpty]

/-- Conditional corollary of `SimpleGraph.SierpinskiGasketChromaticConjecture`: assuming the
conjecture holds in universe `u`, `(G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber` for
every `G : SimpleGraph V` (`V : Type u`) and `t ≥ 1`. -/
theorem SierpinskiGasketChromaticConjecture.chromaticNumber_eq
    (h : SierpinskiGasketChromaticConjecture.{u}) {V : Type u} (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) :
    (G.sierpinskiGasket t).chromaticNumber = G.chromaticNumber :=
  h G t ht

end Conjecture

end SimpleGraph
