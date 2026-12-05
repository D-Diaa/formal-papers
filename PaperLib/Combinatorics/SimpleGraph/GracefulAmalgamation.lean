/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.CactusGraph.CycleAttachment
public import PaperLib.Combinatorics.SimpleGraph.GracefulLabeling

import Mathlib.Basic.Finite.Sum

/-!
# Pointed Vertex Amalgamation and Graceful–$\alpha$ Gluing

General pointed vertex amalgamation (wedge sum) of simple graphs and Rosa-type graceful–$\alpha$
gluing, proved under standard Lean axioms on universe-polymorphic `SimpleGraph` carriers without
typeclass finiteness or decidability assumptions on vertex types:

1. **Pointed vertex amalgamation**: `SimpleGraph.vertexAmalgamSetoid`,
   `SimpleGraph.VertexAmalgamCarrier`, `SimpleGraph.vertexAmalgam`, induced embeddings
   `SimpleGraph.vertexAmalgamInl`/`SimpleGraph.vertexAmalgamInr`, universal lift
   `SimpleGraph.vertexAmalgamLift`, symmetry `SimpleGraph.vertexAmalgamSymmIso`, congruence
   `SimpleGraph.vertexAmalgamCongr`, `SimpleGraph.connected_vertexAmalgam`, and
   `SimpleGraph.edgeSet_ncard_vertexAmalgam`.
2. **Bridge with pointed cycle attachment**: `SimpleGraph.attachCycleIsoVertexAmalgam` and
   `SimpleGraph.attachCycleIsoVertexAmalgamAt` identifying `attachCycle G v₀ m` (`m ≥ 3`) with
   `vertexAmalgam G v₀ (cycleGraph m) u₀`.
3. **Graceful–$\alpha$ amalgamation and $4n$-cycle attachment**: extreme-edge lemma
   `SimpleGraph.IsGracefulLabeling.exists_adj_eq_zero_and_edgeSet_ncard`, glued labelling
   `SimpleGraph.vertexAmalgamLabeling`,
   `SimpleGraph.IsGracefulLabeling.vertexAmalgam_of_isAlphaLabeling`,
   `SimpleGraph.IsGracefulLabeling.vertexAmalgam_of_eq_edgeSet_ncard`, and $C_{4n}$ corollaries
   `SimpleGraph.IsGracefulLabeling.vertexAmalgam_cycleGraph_four_mul`,
   `SimpleGraph.IsGracefulLabeling.exists_isGracefulLabeling_attachCycle_four_mul`, and
   `SimpleGraph.IsGracefulLabeling.attachCycle_four_mul`.
4. **Concrete non-degenerate witnesses**: the seven-edge pointed amalgamation of $C_3$ and $C_4$
   (connected, graceful, non-bipartite, non-$\alpha$) and `attachCycle (cycleGraph 4) 0 4`.
-/

public section

namespace SimpleGraph

/-! ### 1. Pointed Vertex Amalgamation (`vertexAmalgam`) -/

/-- Setoid on `V ⊕ W` identifying the basepoint `Sum.inl v₀` with `Sum.inr u₀` and leaving all
other elements distinct. -/
def vertexAmalgamSetoid {V W : Type*} (v₀ : V) (u₀ : W) : Setoid (V ⊕ W) where
  r x y := x = y ∨ (x = Sum.inl v₀ ∧ y = Sum.inr u₀) ∨ (x = Sum.inr u₀ ∧ y = Sum.inl v₀)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      trans := by
        rintro _ _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
        · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · nomatch h₁
        · cases h₂; exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · cases h₂; exact Or.inl rfl
        · nomatch h₁ }

theorem vertexAmalgamSetoid_r_iff {V W : Type*} {v₀ : V} {u₀ : W} {x y : V ⊕ W} :
    (vertexAmalgamSetoid v₀ u₀).r x y ↔
      x = y ∨ (x = Sum.inl v₀ ∧ y = Sum.inr u₀) ∨ (x = Sum.inr u₀ ∧ y = Sum.inl v₀) := by rfl

/-- Quotient vertex carrier `(V ⊕ W) / ~` of the pointed vertex amalgamation identifying `v₀ : V`
with `u₀ : W`. -/
def VertexAmalgamCarrier {V W : Type*} (v₀ : V) (u₀ : W) : Type _ :=
  Quotient (vertexAmalgamSetoid v₀ u₀)

theorem vertexAmalgamCarrier_def {V W : Type*} (v₀ : V) (u₀ : W) :
    VertexAmalgamCarrier v₀ u₀ = Quotient (vertexAmalgamSetoid v₀ u₀) := by rfl

/-- `VertexAmalgamCarrier v₀ u₀` is nonempty, witnessed by the identified basepoint class. -/
instance instNonemptyVertexAmalgamCarrier {V W : Type*} (v₀ : V) (u₀ : W) :
    Nonempty (VertexAmalgamCarrier v₀ u₀) := by
  rw [vertexAmalgamCarrier_def]; exact ⟨Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl v₀)⟩

/-- `VertexAmalgamCarrier v₀ u₀` is finite whenever both `V` and `W` are finite. -/
instance instFiniteVertexAmalgamCarrier {V W : Type*} (v₀ : V) (u₀ : W) [Finite V] [Finite W] :
    Finite (VertexAmalgamCarrier v₀ u₀) := by
  rw [vertexAmalgamCarrier_def]; exact Quotient.finite (vertexAmalgamSetoid v₀ u₀)

private lemma amalgam_mk_inl_eq_inl {V W : Type*} {v₀ : V} {u₀ : W} {x x' : V} :
    (Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x) =
      Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x')) ↔ x = x' := by
  rw [Quotient.eq]; simp [vertexAmalgamSetoid_r_iff]

private lemma amalgam_mk_inr_eq_inr {V W : Type*} {v₀ : V} {u₀ : W} {y y' : W} :
    (Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y) =
      Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y')) ↔ y = y' := by
  rw [Quotient.eq]; simp [vertexAmalgamSetoid_r_iff]

private lemma amalgam_mk_inl_eq_inr {V W : Type*} {v₀ : V} {u₀ : W} {x : V} {y : W} :
    (Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x) =
      Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y)) ↔ x = v₀ ∧ y = u₀ := by
  rw [Quotient.eq]; simp [vertexAmalgamSetoid_r_iff]

private lemma amalgam_mk_inr_eq_inl {V W : Type*} {v₀ : V} {u₀ : W} {y : W} {x : V} :
    (Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y) =
      Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x)) ↔ y = u₀ ∧ x = v₀ := by
  rw [Quotient.eq]; simp [vertexAmalgamSetoid_r_iff]

/-- Pointed vertex amalgamation of `G` at `v₀` with `H` at `u₀`, inheriting all edges of `G`
and all edges of `H` on `VertexAmalgamCarrier v₀ u₀` with no additional cross-edges. -/
def vertexAmalgam {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) : SimpleGraph (VertexAmalgamCarrier v₀ u₀) where
  Adj a b :=
    (∃ x x' : V, a = Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x) ∧
      b = Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x') ∧ G.Adj x x') ∨
    (∃ y y' : W, a = Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y) ∧
      b = Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y') ∧ H.Adj y y')
  symm := ⟨by
    rintro a b (⟨x, x', ha, hb, hG⟩ | ⟨y, y', ha, hb, hH⟩)
    · exact Or.inl ⟨x', x, hb, ha, hG.symm⟩
    · exact Or.inr ⟨y', y, hb, ha, hH.symm⟩⟩
  loopless := ⟨by
    rintro a (⟨x, x', ha, hb, hG⟩ | ⟨y, y', ha, hb, hH⟩)
    · rw [ha] at hb; exact G.ne_of_adj hG (amalgam_mk_inl_eq_inl.mp hb)
    · rw [ha] at hb; exact H.ne_of_adj hH (amalgam_mk_inr_eq_inr.mp hb)⟩

/-- Canonical induced graph embedding of the left summand `G` into `vertexAmalgam G v₀ H u₀`. -/
def vertexAmalgamInl {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) : G ↪g vertexAmalgam G v₀ H u₀ where
  toFun x := Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inl x)
  inj' _ _ h := amalgam_mk_inl_eq_inl.mp h
  map_rel_iff' {a b} := by
    refine ⟨?_, fun hG ↦ Or.inl ⟨a, b, rfl, rfl, hG⟩⟩
    rintro (⟨x, x', ha, hb, hG⟩ | ⟨y, y', ha, hb, hH⟩)
    · rwa [amalgam_mk_inl_eq_inl.mp ha, amalgam_mk_inl_eq_inl.mp hb]
    · obtain ⟨_, rfl⟩ := amalgam_mk_inl_eq_inr.mp ha
      obtain ⟨_, rfl⟩ := amalgam_mk_inl_eq_inr.mp hb
      exact False.elim (H.ne_of_adj hH rfl)

/-- Canonical induced graph embedding of the right summand `H` into `vertexAmalgam G v₀ H u₀`. -/
def vertexAmalgamInr {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) : H ↪g vertexAmalgam G v₀ H u₀ where
  toFun y := Quotient.mk (vertexAmalgamSetoid v₀ u₀) (Sum.inr y)
  inj' _ _ h := amalgam_mk_inr_eq_inr.mp h
  map_rel_iff' {a b} := by
    refine ⟨?_, fun hH ↦ Or.inr ⟨a, b, rfl, rfl, hH⟩⟩
    rintro (⟨x, x', ha, hb, hG⟩ | ⟨y, y', ha, hb, hH⟩)
    · obtain ⟨_, rfl⟩ := amalgam_mk_inr_eq_inl.mp ha
      obtain ⟨_, rfl⟩ := amalgam_mk_inr_eq_inl.mp hb
      exact False.elim (G.ne_of_adj hG rfl)
    · rwa [amalgam_mk_inr_eq_inr.mp ha, amalgam_mk_inr_eq_inr.mp hb]

/-- The canonical left and right embeddings identify the chosen basepoints `v₀` and `u₀`. -/
theorem vertexAmalgamInl_eq_inr {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) :
    vertexAmalgamInl G v₀ H u₀ v₀ = vertexAmalgamInr G v₀ H u₀ u₀ :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))

@[simp, grind =] theorem vertexAmalgamInl_eq_inr_iff {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} {x : V} {y : W} :
    vertexAmalgamInl G v₀ H u₀ x = vertexAmalgamInr G v₀ H u₀ y ↔ x = v₀ ∧ y = u₀ :=
  amalgam_mk_inl_eq_inr

@[simp, grind =] theorem vertexAmalgamInr_eq_inl_iff {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} {y : W} {x : V} :
    vertexAmalgamInr G v₀ H u₀ y = vertexAmalgamInl G v₀ H u₀ x ↔ y = u₀ ∧ x = v₀ :=
  amalgam_mk_inr_eq_inl

/-- Adjacency characterization of `vertexAmalgam G v₀ H u₀` in terms of `vertexAmalgamInl` and
`vertexAmalgamInr`. -/
theorem vertexAmalgam_adj {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} {a b : VertexAmalgamCarrier v₀ u₀} :
    (vertexAmalgam G v₀ H u₀).Adj a b ↔
      (∃ x x' : V, a = vertexAmalgamInl G v₀ H u₀ x ∧
        b = vertexAmalgamInl G v₀ H u₀ x' ∧ G.Adj x x') ∨
      (∃ y y' : W, a = vertexAmalgamInr G v₀ H u₀ y ∧
        b = vertexAmalgamInr G v₀ H u₀ y' ∧ H.Adj y y') := by rfl

@[simp, grind =] theorem vertexAmalgam_adj_inl_inr {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} {x : V} {y : W} :
    (vertexAmalgam G v₀ H u₀).Adj (vertexAmalgamInl G v₀ H u₀ x)
        (vertexAmalgamInr G v₀ H u₀ y) ↔
      (y = u₀ ∧ G.Adj x v₀) ∨ (x = v₀ ∧ H.Adj u₀ y) := by
  rw [vertexAmalgam_adj]; refine ⟨?_, ?_⟩
  · rintro (⟨x₁, x₂, hx₁, hx₂, hG⟩ | ⟨y₁, y₂, hy₁, hy₂, hH⟩)
    · have hxx₁ := (vertexAmalgamInl G v₀ H u₀).injective hx₁.symm
      obtain ⟨hy, hx₂v⟩ := vertexAmalgamInr_eq_inl_iff.mp hx₂
      exact Or.inl ⟨hy, hxx₁ ▸ hx₂v ▸ hG⟩
    · obtain ⟨hx, hy₁u⟩ := vertexAmalgamInl_eq_inr_iff.mp hy₁
      have hyy₂ := (vertexAmalgamInr G v₀ H u₀).injective hy₂.symm
      exact Or.inr ⟨hx, hy₁u ▸ hyy₂ ▸ hH⟩
  · rintro (⟨hy, hG⟩ | ⟨hx, hH⟩)
    · exact Or.inl ⟨x, v₀, rfl, hy ▸ (vertexAmalgamInl_eq_inr G v₀ H u₀).symm, hG⟩
    · exact Or.inr ⟨u₀, y, hx ▸ vertexAmalgamInl_eq_inr G v₀ H u₀, rfl, hH⟩

@[simp, grind =] theorem vertexAmalgam_adj_inr_inl {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} {y : W} {x : V} :
    (vertexAmalgam G v₀ H u₀).Adj (vertexAmalgamInr G v₀ H u₀ y)
        (vertexAmalgamInl G v₀ H u₀ x) ↔
      (y = u₀ ∧ G.Adj v₀ x) ∨ (x = v₀ ∧ H.Adj y u₀) := by
  simp only [adj_comm, vertexAmalgam_adj_inl_inr]

/-- Every vertex of `vertexAmalgam G v₀ H u₀` lies in the range of `vertexAmalgamInl` or
`vertexAmalgamInr`. -/
theorem vertexAmalgam_eq_inl_or_inr {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) (z : VertexAmalgamCarrier v₀ u₀) :
    (∃ x : V, z = vertexAmalgamInl G v₀ H u₀ x) ∨
      (∃ y : W, z = vertexAmalgamInr G v₀ H u₀ y) := by
  induction z using Quotient.ind with
  | _ s => exact s.rec (fun x ↦ Or.inl ⟨x, rfl⟩) (fun y ↦ Or.inr ⟨y, rfl⟩)

/-- Universal pushout descent of compatible maps `f : V → α` and `g : W → α` (`f v₀ = g u₀`)
to `VertexAmalgamCarrier v₀ u₀`. -/
def vertexAmalgamLift {V W α : Type*} {v₀ : V} {u₀ : W}
    (f : V → α) (g : W → α) (h : f v₀ = g u₀) : VertexAmalgamCarrier v₀ u₀ → α :=
  Quotient.lift (Sum.elim f g) (by
    rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact h
    · exact h.symm)

@[simp, grind =] theorem vertexAmalgamLift_inl {V W α : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} (f : V → α) (g : W → α) (h : f v₀ = g u₀) (x : V) :
    vertexAmalgamLift f g h (vertexAmalgamInl G v₀ H u₀ x) = f x := by rfl

@[simp, grind =] theorem vertexAmalgamLift_inr {V W α : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} (f : V → α) (g : W → α) (h : f v₀ = g u₀) (y : W) :
    vertexAmalgamLift f g h (vertexAmalgamInr G v₀ H u₀ y) = g y := by rfl

/-- Canonical symmetry isomorphism swapping the left and right summands of a pointed vertex
amalgamation. -/
def vertexAmalgamSymmIso {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) : vertexAmalgam G v₀ H u₀ ≃g vertexAmalgam H u₀ G v₀ where
  toFun := vertexAmalgamLift (vertexAmalgamInr H u₀ G v₀) (vertexAmalgamInl H u₀ G v₀)
    (vertexAmalgamInl_eq_inr H u₀ G v₀).symm
  invFun := vertexAmalgamLift (vertexAmalgamInr G v₀ H u₀) (vertexAmalgamInl G v₀ H u₀)
    (vertexAmalgamInl_eq_inr G v₀ H u₀).symm
  left_inv z := by rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp
  right_inv z := by rcases vertexAmalgam_eq_inl_or_inr H u₀ G v₀ z with ⟨y, rfl⟩ | ⟨x, rfl⟩ <;> simp
  map_rel_iff' {a b} := by
    rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ a with ⟨xa, rfl⟩ | ⟨ya, rfl⟩ <;>
      rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ b with ⟨xb, rfl⟩ | ⟨yb, rfl⟩ <;>
      simp [or_comm]

@[simp, grind =] theorem vertexAmalgamSymmIso_inl {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) (x : V) :
    vertexAmalgamSymmIso G v₀ H u₀ (vertexAmalgamInl G v₀ H u₀ x) =
      vertexAmalgamInr H u₀ G v₀ x := by rfl

@[simp, grind =] theorem vertexAmalgamSymmIso_inr {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) (y : W) :
    vertexAmalgamSymmIso G v₀ H u₀ (vertexAmalgamInr G v₀ H u₀ y) =
      vertexAmalgamInl H u₀ G v₀ y := by rfl

@[simp] theorem vertexAmalgamSymmIso_symm {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) :
    (vertexAmalgamSymmIso G v₀ H u₀).symm = vertexAmalgamSymmIso H u₀ G v₀ := by rfl

/-- Pointed graph isomorphisms `eG : G ≃g G'` (`eG v₀ = v₀'`) and `eH : H ≃g H'`
(`eH u₀ = u₀'`) induce a canonical graph isomorphism between the pointed vertex amalgamations. -/
def vertexAmalgamCongr {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {v₀ : V} {v₀' : V'} {H : SimpleGraph W} {H' : SimpleGraph W'} {u₀ : W} {u₀' : W'}
    (eG : G ≃g G') (hv₀ : eG v₀ = v₀') (eH : H ≃g H') (hu₀ : eH u₀ = u₀') :
    vertexAmalgam G v₀ H u₀ ≃g vertexAmalgam G' v₀' H' u₀' where
  toFun := vertexAmalgamLift (fun x ↦ vertexAmalgamInl G' v₀' H' u₀' (eG x))
    (fun y ↦ vertexAmalgamInr G' v₀' H' u₀' (eH y)) (by rw [hv₀, hu₀, vertexAmalgamInl_eq_inr])
  invFun := vertexAmalgamLift (fun x' ↦ vertexAmalgamInl G v₀ H u₀ (eG.symm x'))
    (fun y' ↦ vertexAmalgamInr G v₀ H u₀ (eH.symm y'))
    (by rw [eG.symm_apply_eq.mpr hv₀.symm, eH.symm_apply_eq.mpr hu₀.symm, vertexAmalgamInl_eq_inr])
  left_inv z := by rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp
  right_inv z := by
    rcases vertexAmalgam_eq_inl_or_inr G' v₀' H' u₀' z with ⟨x', rfl⟩ | ⟨y', rfl⟩ <;> simp
  map_rel_iff' {a b} := by
    rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ a with ⟨xa, rfl⟩ | ⟨ya, rfl⟩ <;>
      rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ b with ⟨xb, rfl⟩ | ⟨yb, rfl⟩ <;>
      simp [← hv₀, ← hu₀, eG.injective.eq_iff, eH.injective.eq_iff, eG.map_rel_iff, eH.map_rel_iff]

@[simp, grind =] theorem vertexAmalgamCongr_inl {V V' W W' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {u₀ : W} {u₀' : W'} (eG : G ≃g G') (hv₀ : eG v₀ = v₀') (eH : H ≃g H') (hu₀ : eH u₀ = u₀')
    (x : V) : vertexAmalgamCongr eG hv₀ eH hu₀ (vertexAmalgamInl G v₀ H u₀ x) =
      vertexAmalgamInl G' v₀' H' u₀' (eG x) := by rfl

@[simp, grind =] theorem vertexAmalgamCongr_inr {V V' W W' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {u₀ : W} {u₀' : W'} (eG : G ≃g G') (hv₀ : eG v₀ = v₀') (eH : H ≃g H') (hu₀ : eH u₀ = u₀')
    (y : W) : vertexAmalgamCongr eG hv₀ eH hu₀ (vertexAmalgamInr G v₀ H u₀ y) =
      vertexAmalgamInr G' v₀' H' u₀' (eH y) := by rfl

@[simp, grind =] theorem vertexAmalgamCongr_symm_inl {V V' W W' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {u₀ : W} {u₀' : W'} (eG : G ≃g G') (hv₀ : eG v₀ = v₀') (eH : H ≃g H') (hu₀ : eH u₀ = u₀')
    (x' : V') : (vertexAmalgamCongr eG hv₀ eH hu₀).symm (vertexAmalgamInl G' v₀' H' u₀' x') =
      vertexAmalgamInl G v₀ H u₀ (eG.symm x') := by rfl

@[simp, grind =] theorem vertexAmalgamCongr_symm_inr {V V' W W' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {v₀ : V} {v₀' : V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {u₀ : W} {u₀' : W'} (eG : G ≃g G') (hv₀ : eG v₀ = v₀') (eH : H ≃g H') (hu₀ : eH u₀ = u₀')
    (y' : W') : (vertexAmalgamCongr eG hv₀ eH hu₀).symm (vertexAmalgamInr G' v₀' H' u₀' y') =
      vertexAmalgamInr G v₀ H u₀ (eH.symm y') := by rfl

/-- The pointed vertex amalgamation of two connected graphs is connected. -/
theorem connected_vertexAmalgam {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} (hG : G.Connected) (hH : H.Connected) :
    (vertexAmalgam G v₀ H u₀).Connected := by
  have hbase : ∀ z : VertexAmalgamCarrier v₀ u₀,
      (vertexAmalgam G v₀ H u₀).Reachable z (vertexAmalgamInl G v₀ H u₀ v₀) := fun z ↦ by
    rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (hG x v₀).map (vertexAmalgamInl G v₀ H u₀).toHom
    · rw [vertexAmalgamInl_eq_inr]; exact (hH y u₀).map (vertexAmalgamInr G v₀ H u₀).toHom
  exact ⟨fun a b ↦ (hbase a).trans (hbase b).symm⟩

private lemma edgeSet_vertexAmalgam_eq_union {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) :
    (vertexAmalgam G v₀ H u₀).edgeSet =
      (Sym2.map (vertexAmalgamInl G v₀ H u₀) '' G.edgeSet) ∪
        (Sym2.map (vertexAmalgamInr G v₀ H u₀) '' H.edgeSet) := by
  ext e; induction e using Sym2.ind with | _ a b => ?_
  simp only [mem_edgeSet, vertexAmalgam_adj, Set.mem_union, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨x, x', rfl, rfl, hG⟩ | ⟨y, y', rfl, rfl, hH⟩)
    · exact Or.inl ⟨s(x, x'), hG, rfl⟩
    · exact Or.inr ⟨s(y, y'), hH, rfl⟩
  · rintro (⟨eG, heG, hmap⟩ | ⟨eH, heH, hmap⟩)
    · induction eG using Sym2.ind with | _ x x' => ?_
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨x, x', rfl, rfl, heG⟩
      · exact Or.inl ⟨x', x, rfl, rfl, heG.symm⟩
    · induction eH using Sym2.ind with | _ y y' => ?_
      rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨y, y', rfl, rfl, heH⟩
      · exact Or.inr ⟨y', y, rfl, rfl, heH.symm⟩

private lemma disjoint_edgeSet_images_vertexAmalgam {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (H : SimpleGraph W) (u₀ : W) :
    Disjoint (Sym2.map (vertexAmalgamInl G v₀ H u₀) '' G.edgeSet)
      (Sym2.map (vertexAmalgamInr G v₀ H u₀) '' H.edgeSet) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨eG, heG, rfl⟩ ⟨eH, _, heq⟩
  induction eG using Sym2.ind with | _ x x' => ?_
  induction eH using Sym2.ind with | _ y y' => ?_
  simp only [Sym2.map_mk, Sym2.eq_iff, vertexAmalgamInr_eq_inl_iff] at heq
  rcases heq with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ <;> exact G.ne_of_adj heG rfl

/-- When both summands have finite edge sets, `vertexAmalgam G v₀ H u₀` has a finite edge set. -/
theorem finite_edgeSet_vertexAmalgam {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} (hG : G.edgeSet.Finite) (hH : H.edgeSet.Finite) :
    (vertexAmalgam G v₀ H u₀).edgeSet.Finite := by
  rw [edgeSet_vertexAmalgam_eq_union]; exact (hG.image _).union (hH.image _)

/-- When both summands have finite edge sets, the pointed vertex amalgamation has edge count
`|E(G ∨ H)| = |E(G)| + |E(H)|`. -/
theorem edgeSet_ncard_vertexAmalgam {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {H : SimpleGraph W} {u₀ : W} (hG : G.edgeSet.Finite) (hH : H.edgeSet.Finite) :
    (vertexAmalgam G v₀ H u₀).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  rw [edgeSet_vertexAmalgam_eq_union,
    Set.ncard_union_eq (disjoint_edgeSet_images_vertexAmalgam G v₀ H u₀)
      (hG.image _) (hH.image _),
    Set.ncard_image_of_injective G.edgeSet
      (Sym2.map.injective (vertexAmalgamInl G v₀ H u₀).injective),
    Set.ncard_image_of_injective H.edgeSet
      (Sym2.map.injective (vertexAmalgamInr G v₀ H u₀).injective)]

/-! ### 2. Bridge Between `attachCycle` and `vertexAmalgam` -/

/-- Canonical graph isomorphism identifying `attachCycle G v₀ m` (`m ≥ 3`) with the pointed
vertex amalgamation `vertexAmalgam G v₀ (cycleGraph m) ⟨0, _⟩`, sending `Sum.inl x` to
`vertexAmalgamInl ... x` and `Sum.inr i` to `vertexAmalgamInr ... ⟨i.val + 1, _⟩`. -/
def attachCycleIsoVertexAmalgam {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ} (hm : 3 ≤ m) :
    attachCycle G v₀ m ≃g vertexAmalgam G v₀ (cycleGraph m) ⟨0, by omega⟩ where
  toFun := Sum.elim (vertexAmalgamInl G v₀ (cycleGraph m) ⟨0, by omega⟩) fun i : Fin (m - 1) ↦
    vertexAmalgamInr G v₀ (cycleGraph m) ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩
  invFun := vertexAmalgamLift Sum.inl
    (fun k : Fin m ↦ if k.val = 0 then Sum.inl v₀ else Sum.inr ⟨k.val - 1, by omega⟩) (by simp)
  left_inv s := by cases s <;> simp
  right_inv z := by
    rcases vertexAmalgam_eq_inl_or_inr G v₀ (cycleGraph m) ⟨0, by omega⟩ z with ⟨x, rfl⟩ | ⟨k, rfl⟩
    · rfl
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hk0, ← vertexAmalgamInl_eq_inr]; rfl
      · simp only [vertexAmalgamLift_inr, hk, ↓reduceIte, Sum.elim_inr]; congr 1; ext; simp; omega
  map_rel_iff' {a b} := by
    rcases a with x | i <;> rcases b with y | j
    · simp
    · have hj_ne : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h ↦
        Nat.succ_ne_zero j.val (congrArg Fin.val h)
      have hiso := (attachCycleIso G v₀ hm).map_rel_iff
        (a := ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩)
        (b := ⟨Sum.inr j, mem_attachRightSet_inr v₀ j⟩)
      simp only [attachCycleIso_apply, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachCycle_adj_inl_inr, true_and] at hiso
      simp [hj_ne, hiso]
    · have hi_ne : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h ↦
        Nat.succ_ne_zero i.val (congrArg Fin.val h)
      have hiso := (attachCycleIso G v₀ hm).map_rel_iff
        (a := ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩)
        (b := ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩)
      simp only [attachCycleIso_apply, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachCycle_adj_inr_inl, true_and] at hiso
      simp [hi_ne, hiso]
    · have hiso := (attachCycleIso G v₀ hm).map_rel_iff
        (a := ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩)
        (b := ⟨Sum.inr j, mem_attachRightSet_inr v₀ j⟩)
      simp only [attachCycleIso_apply, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachCycle_adj_inr_inr] at hiso
      simp [hiso]

@[simp, grind =] theorem attachCycleIsoVertexAmalgam_apply_inl {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (x : V) :
    attachCycleIsoVertexAmalgam G v₀ hm (Sum.inl x) =
      vertexAmalgamInl G v₀ (cycleGraph m) ⟨0, by omega⟩ x := by rfl

@[simp, grind =] theorem attachCycleIsoVertexAmalgam_apply_inr {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (i : Fin (m - 1)) :
    attachCycleIsoVertexAmalgam G v₀ hm (Sum.inr i) =
      vertexAmalgamInr G v₀ (cycleGraph m) ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ := by rfl

@[simp, grind =] theorem attachCycleIsoVertexAmalgam_symm_inl {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (x : V) :
    (attachCycleIsoVertexAmalgam G v₀ hm).symm
        (vertexAmalgamInl G v₀ (cycleGraph m) ⟨0, by omega⟩ x) = Sum.inl x := by rfl

@[simp, grind =] theorem attachCycleIsoVertexAmalgam_symm_inr {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    (attachCycleIsoVertexAmalgam G v₀ hm).symm
        (vertexAmalgamInr G v₀ (cycleGraph m) ⟨0, by omega⟩ k) =
      if k.val = 0 then Sum.inl v₀ else Sum.inr ⟨k.val - 1, by omega⟩ := by rfl

/-- Canonical graph isomorphism identifying `attachCycle G v₀ m` (`m ≥ 3`) with the pointed
vertex amalgamation `vertexAmalgam G v₀ (cycleGraph m) u₀` at an arbitrary cycle vertex `u₀`. -/
def attachCycleIsoVertexAmalgamAt {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ}
    (hm : 3 ≤ m) (u₀ : Fin m) :
    attachCycle G v₀ m ≃g vertexAmalgam G v₀ (cycleGraph m) u₀ :=
  (attachCycleIsoVertexAmalgam G v₀ hm).trans
    (vertexAmalgamCongr Iso.refl (RelIso.refl_apply G.Adj v₀) (cycleGraphShiftIso m u₀) (by
      rw [cycleGraphShiftIso_apply]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt u₀.isLt]))

@[simp, grind =] theorem attachCycleIsoVertexAmalgamAt_apply_inl {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (u₀ : Fin m) (x : V) :
    attachCycleIsoVertexAmalgamAt G v₀ hm u₀ (Sum.inl x) =
      vertexAmalgamInl G v₀ (cycleGraph m) u₀ x := by simp [attachCycleIsoVertexAmalgamAt]

@[simp, grind =] theorem attachCycleIsoVertexAmalgamAt_apply_inr {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (u₀ : Fin m) (i : Fin (m - 1)) :
    attachCycleIsoVertexAmalgamAt G v₀ hm u₀ (Sum.inr i) =
      vertexAmalgamInr G v₀ (cycleGraph m) u₀ (⟨i.val + 1, by omega⟩ + u₀) := by
  simp [attachCycleIsoVertexAmalgamAt]

@[simp, grind =] theorem attachCycleIsoVertexAmalgamAt_symm_inl {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (u₀ : Fin m) (x : V) :
    (attachCycleIsoVertexAmalgamAt G v₀ hm u₀).symm
        (vertexAmalgamInl G v₀ (cycleGraph m) u₀ x) = Sum.inl x := by
  simp [attachCycleIsoVertexAmalgamAt]

@[simp, grind =] theorem attachCycleIsoVertexAmalgamAt_symm_inr {V : Type*} (G : SimpleGraph V)
    (v₀ : V) {m : ℕ} (hm : 3 ≤ m) (u₀ k : Fin m) :
    (attachCycleIsoVertexAmalgamAt G v₀ hm u₀).symm
        (vertexAmalgamInr G v₀ (cycleGraph m) u₀ k) =
      if (k - u₀).val = 0 then Sum.inl v₀ else Sum.inr ⟨(k - u₀).val - 1, by omega⟩ := by
  simp [attachCycleIsoVertexAmalgamAt]

/-! ### 3. Graceful–$\alpha$ Amalgamation and Cycle-Attachment Corollaries -/

/-- Every graceful labelling of a graph with at least one edge realizes the maximum edge
difference `|E(G)|` on an edge joining a vertex of label `0` to a vertex of label `|E(G)|`. -/
theorem IsGracefulLabeling.exists_adj_eq_zero_and_edgeSet_ncard {V : Type*}
    {G : SimpleGraph V} {f : V → ℕ} (hf : G.IsGracefulLabeling f)
    (hm : 1 ≤ G.edgeSet.ncard) :
    ∃ u v : V, G.Adj u v ∧ f u = 0 ∧ f v = G.edgeSet.ncard := by
  obtain ⟨e, he, hdiff⟩ := hf.bijOn.surjOn ⟨hm, le_rfl⟩
  induction e using Sym2.ind with | _ a b => ?_
  rw [mem_edgeSet] at he; rw [edgeDiffLabel_mk] at hdiff
  have ha := hf.le_edgeSet_ncard a; have hb := hf.le_edgeSet_ncard b
  by_cases hab : f a ≤ f b
  · exact ⟨a, b, he, by omega, by omega⟩
  · exact ⟨b, a, he.symm, by omega, by omega⟩

/-- In any $\alpha$-labelling of a graph with at least one edge, the threshold `w` is strictly
smaller than `|E(G)|`. -/
theorem IsAlphaLabeling.lt_edgeSet_ncard {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) (hm : 1 ≤ G.edgeSet.ncard) :
    w < G.edgeSet.ncard := by
  rw [isAlphaLabeling_iff] at hf
  obtain ⟨u, v, huv, _, hfv⟩ := hf.1.exists_adj_eq_zero_and_edgeSet_ncard hm
  rcases hf.2 huv with ⟨_, hw⟩ | ⟨hvw, hw⟩ <;> omega

/-- Explicit glued vertex labelling on `VertexAmalgamCarrier v₀ u₀` shifting `fG` by `w` on `G`
and shifting labels `> w` of `fH` by `G.edgeSet.ncard` on `H`. -/
noncomputable def vertexAmalgamLabeling {V W : Type*} (G : SimpleGraph V) (v₀ : V) (fG : V → ℕ)
    (u₀ : W) (fH : W → ℕ) (w : ℕ) : VertexAmalgamCarrier v₀ u₀ → ℕ :=
  vertexAmalgamLift
    (fun x ↦ @ite _ (x = v₀) (Classical.propDecidable _)
      (if fH u₀ ≤ w then fH u₀ else fH u₀ + G.edgeSet.ncard) (fG x + w))
    (fun y ↦ if fH y ≤ w then fH y else fH y + G.edgeSet.ncard)
    (by classical simp)

theorem vertexAmalgamLabeling_def {V W : Type*} (G : SimpleGraph V) (v₀ : V) (fG : V → ℕ)
    (u₀ : W) (fH : W → ℕ) (w : ℕ) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w =
      vertexAmalgamLift
        (fun x ↦ @ite _ (x = v₀) (Classical.propDecidable _)
          (if fH u₀ ≤ w then fH u₀ else fH u₀ + G.edgeSet.ncard) (fG x + w))
        (fun y ↦ if fH y ≤ w then fH y else fH y + G.edgeSet.ncard)
        (by classical simp) := by rfl

@[simp, grind =] theorem vertexAmalgamLabeling_inr {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (fG : V → ℕ) (H : SimpleGraph W) (u₀ : W) (fH : W → ℕ) (w : ℕ) (y : W) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w (vertexAmalgamInr G v₀ H u₀ y) =
      if fH y ≤ w then fH y else fH y + G.edgeSet.ncard := by rfl

/-- At the identified left basepoint `v₀`, `vertexAmalgamLabeling` agrees with the shifted
right-basepoint value at `u₀`. -/
theorem vertexAmalgamLabeling_inl_base {V W : Type*} (G : SimpleGraph V) (v₀ : V) (fG : V → ℕ)
    (H : SimpleGraph W) (u₀ : W) (fH : W → ℕ) (w : ℕ) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w (vertexAmalgamInl G v₀ H u₀ v₀) =
      if fH u₀ ≤ w then fH u₀ else fH u₀ + G.edgeSet.ncard := by
  rw [vertexAmalgamInl_eq_inr, vertexAmalgamLabeling_inr]

/-- Away from the basepoint `v₀`, `vertexAmalgamLabeling` evaluates to `fG x + w`. -/
theorem vertexAmalgamLabeling_inl_of_ne {V W : Type*} (G : SimpleGraph V) {v₀ : V} (fG : V → ℕ)
    (H : SimpleGraph W) (u₀ : W) (fH : W → ℕ) (w : ℕ) {x : V} (hx : x ≠ v₀) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w (vertexAmalgamInl G v₀ H u₀ x) = fG x + w := by
  classical
  rw [vertexAmalgamLabeling_def, vertexAmalgamLift_inl]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- When `fG v₀ = 0` and `fH u₀ = w`, `vertexAmalgamLabeling` evaluates to `fG x + w` on every
left-summand vertex `x`. -/
theorem vertexAmalgamLabeling_inl {V W : Type*} (G : SimpleGraph V) {v₀ : V} {fG : V → ℕ}
    (H : SimpleGraph W) {u₀ : W} {fH : W → ℕ} {w : ℕ}
    (hv₀ : fG v₀ = 0) (hu₀ : fH u₀ = w) (x : V) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w (vertexAmalgamInl G v₀ H u₀ x) = fG x + w := by
  by_cases hx : x = v₀
  · subst hx; rw [vertexAmalgamLabeling_inl_base]; split_ifs <;> omega
  · exact vertexAmalgamLabeling_inl_of_ne G fG H u₀ fH w hx

/-- Any right-summand vertex `y` with `fH y = 0` receives label `0` under
`vertexAmalgamLabeling`. -/
theorem vertexAmalgamLabeling_inr_of_eq_zero {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (fG : V → ℕ) (H : SimpleGraph W) (u₀ : W) {fH : W → ℕ} (w : ℕ) {y : W} (hy : fH y = 0) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w (vertexAmalgamInr G v₀ H u₀ y) = 0 := by simp [hy]

/-- Any right-summand vertex `y` with `fH y = |E(H)|` (where `w < |E(H)|`) receives the maximum
label `|E(G)| + |E(H)|` under `vertexAmalgamLabeling`. -/
theorem vertexAmalgamLabeling_inr_of_eq_edgeSet_ncard {V W : Type*} (G : SimpleGraph V) (v₀ : V)
    (fG : V → ℕ) (H : SimpleGraph W) (u₀ : W) {fH : W → ℕ} {w : ℕ} {y : W}
    (hy : fH y = H.edgeSet.ncard) (hw : w < H.edgeSet.ncard) :
    vertexAmalgamLabeling G v₀ fG u₀ fH w (vertexAmalgamInr G v₀ H u₀ y) =
      G.edgeSet.ncard + H.edgeSet.ncard := by
  rw [vertexAmalgamLabeling_inr]; split_ifs <;> omega

private lemma bijOn_image_of_comp {α β γ : Type*} {s : Set α} {t : Set γ} {f : α → β}
    {g : β → γ} (hg : Set.BijOn (g ∘ f) s t) : Set.BijOn g (f '' s) t :=
  ⟨by rintro _ ⟨x, hx, rfl⟩; exact hg.mapsTo hx,
    by rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h; exact congrArg f (hg.injOn hx₁ hx₂ h),
    fun y hy ↦ let ⟨x, hx, hxy⟩ := hg.surjOn hy; ⟨f x, ⟨x, hx, rfl⟩, hxy⟩⟩

/-- Explicit graceful–$\alpha$ amalgamation theorem: if `fG` is a graceful labelling of `G` with
`fG v₀ = 0` and `fH` is an $\alpha$-labelling of `H` with threshold `w = fH u₀`, then
`vertexAmalgamLabeling G v₀ fG u₀ fH w` is a graceful labelling of `vertexAmalgam G v₀ H u₀`. -/
theorem IsGracefulLabeling.isGracefulLabeling_vertexAmalgamLabeling {V W : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {H : SimpleGraph W} {u₀ : W} {fH : W → ℕ} {w : ℕ}
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0)
    (hh : H.IsAlphaLabeling fH w) (hu₀ : fH u₀ = w) :
    (vertexAmalgam G v₀ H u₀).IsGracefulLabeling (vertexAmalgamLabeling G v₀ fG u₀ fH w) := by
  set F := vertexAmalgamLabeling G v₀ fG u₀ fH w
  set mG := G.edgeSet.ncard; set mH := H.edgeSet.ncard
  have hh_iff := isAlphaLabeling_iff.mp hh
  have hncard : (vertexAmalgam G v₀ H u₀).edgeSet.ncard = mG + mH :=
    edgeSet_ncard_vertexAmalgam hg.finite_edgeSet hh.isGracefulLabeling.finite_edgeSet
  have hw_le : w ≤ mH := hu₀ ▸ hh.isGracefulLabeling.le_edgeSet_ncard u₀
  have hFinl : ∀ x : V, F (vertexAmalgamInl G v₀ H u₀ x) = fG x + w :=
    vertexAmalgamLabeling_inl G H hv₀ hu₀
  have hFinr : ∀ y : W,
      F (vertexAmalgamInr G v₀ H u₀ y) = if fH y ≤ w then fH y else fH y + mG :=
    vertexAmalgamLabeling_inr G v₀ fG H u₀ fH w
  have hinj : Function.Injective F := fun a b hab ↦ by
    rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ a with ⟨xa, rfl⟩ | ⟨ya, rfl⟩ <;>
      rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ b with ⟨xb, rfl⟩ | ⟨yb, rfl⟩
    · rw [hFinl xa, hFinl xb] at hab; exact congrArg _ (hg.injective (by omega))
    · rw [hFinl xa, hFinr yb] at hab; have hxa := hg.le_edgeSet_ncard xa
      split_ifs at hab with hyb
      · rw [hg.injective ((by omega : fG xa = 0).trans hv₀.symm),
          hh.isGracefulLabeling.injective ((by omega : fH yb = w).trans hu₀.symm),
          vertexAmalgamInl_eq_inr]
      · omega
    · rw [hFinr ya, hFinl xb] at hab; have hxb := hg.le_edgeSet_ncard xb
      split_ifs at hab with hya
      · rw [hh.isGracefulLabeling.injective ((by omega : fH ya = w).trans hu₀.symm),
          hg.injective ((by omega : fG xb = 0).trans hv₀.symm), vertexAmalgamInl_eq_inr]
      · omega
    · rw [hFinr ya, hFinr yb] at hab
      exact congrArg _ (hh.isGracefulLabeling.injective (by split_ifs at hab <;> omega))
  have hle : ∀ z, F z ≤ (vertexAmalgam G v₀ H u₀).edgeSet.ncard := fun z ↦ by
    rw [hncard]; rcases vertexAmalgam_eq_inl_or_inr G v₀ H u₀ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hFinl x]; have := hg.le_edgeSet_ncard x; omega
    · rw [hFinr y]; have := hh.isGracefulLabeling.le_edgeSet_ncard y; split_ifs <;> omega
  have hbijG : Set.BijOn (edgeDiffLabel F)
      (Sym2.map (vertexAmalgamInl G v₀ H u₀) '' G.edgeSet) (Set.Icc 1 mG) := by
    refine bijOn_image_of_comp (hg.bijOn.congr fun e _ ↦ ?_)
    rw [Function.comp_apply, edgeDiffLabel_map]
    have : F ∘ vertexAmalgamInl G v₀ H u₀ = fun x ↦ fG x + w := funext hFinl
    rw [this, edgeDiffLabel_add_const]
  have hbijH : Set.BijOn (edgeDiffLabel F)
      (Sym2.map (vertexAmalgamInr G v₀ H u₀) '' H.edgeSet) (Set.Icc (mG + 1) (mG + mH)) := by
    have hshift : Set.BijOn (fun d ↦ d + mG) (Set.Icc 1 mH) (Set.Icc (mG + 1) (mG + mH)) :=
      ⟨fun d hd ↦ by simp only [Set.mem_Icc] at hd ⊢; omega,
        fun a _ b _ hab ↦ by dsimp only at hab; omega,
        fun d hd ↦ ⟨d - mG, by simp only [Set.mem_Icc] at hd ⊢; omega,
          by simp only [Set.mem_Icc] at hd; dsimp only; omega⟩⟩
    refine bijOn_image_of_comp ((hshift.comp hh.isGracefulLabeling.bijOn).congr fun e he ↦ ?_)
    induction e using Sym2.ind with | _ y y' => ?_
    rw [mem_edgeSet] at he; simp only [Function.comp_apply, Sym2.map_mk, edgeDiffLabel_mk, hFinr]
    rcases hh_iff.2 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> split_ifs <;> omega
  have hbij : Set.BijOn (edgeDiffLabel F) (vertexAmalgam G v₀ H u₀).edgeSet
      (Set.Icc 1 (vertexAmalgam G v₀ H u₀).edgeSet.ncard) := by
    rw [hncard, edgeSet_vertexAmalgam_eq_union]
    have hIcc : Set.Icc 1 (mG + mH) = Set.Icc 1 mG ∪ Set.Icc (mG + 1) (mG + mH) := by
      ext d; simp only [Set.mem_Icc, Set.mem_union]; omega
    rw [hIcc]
    refine ⟨hbijG.mapsTo.union_union hbijH.mapsTo, ?_, hbijG.surjOn.union_union hbijH.surjOn⟩
    rintro e₁ (he₁ | he₁) e₂ (he₂ | he₂) heq
    · exact hbijG.injOn he₁ he₂ heq
    · have h₁ := hbijG.mapsTo he₁; have h₂ := hbijH.mapsTo he₂
      rw [heq] at h₁; simp only [Set.mem_Icc] at h₁ h₂; omega
    · have h₁ := hbijH.mapsTo he₁; have h₂ := hbijG.mapsTo he₂
      rw [heq] at h₁; simp only [Set.mem_Icc] at h₁ h₂; omega
    · exact hbijH.injOn he₁ he₂ heq
  exact isGracefulLabeling_iff.mpr ⟨hinj, hle, hbij⟩

/-- Graceful–$\alpha$ amalgamation theorem: gluing a graceful graph `(G, v₀)` at label `0` with
an $\alpha$-labelled graph `(H, u₀)` at its threshold label `w = fH u₀` yields a graceful
graph. -/
theorem IsGracefulLabeling.vertexAmalgam_of_isAlphaLabeling {V W : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {H : SimpleGraph W} {u₀ : W} {fH : W → ℕ} {w : ℕ}
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0)
    (hh : H.IsAlphaLabeling fH w) (hu₀ : fH u₀ = w) :
    (vertexAmalgam G v₀ H u₀).IsGraceful :=
  isGraceful_iff.mpr ⟨vertexAmalgamLabeling G v₀ fG u₀ fH w,
    hg.isGracefulLabeling_vertexAmalgamLabeling hv₀ hh hu₀⟩

/-- Complementary graceful–$\alpha$ amalgamation theorem: gluing a graceful graph `(G, v₀)` at
its maximum label `|E(G)|` with an $\alpha$-labelled graph `(H, u₀)` at its threshold label
`w = fH u₀` yields a graceful graph. -/
theorem IsGracefulLabeling.vertexAmalgam_of_eq_edgeSet_ncard {V W : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {H : SimpleGraph W} {u₀ : W} {fH : W → ℕ} {w : ℕ}
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = G.edgeSet.ncard)
    (hh : H.IsAlphaLabeling fH w) (hu₀ : fH u₀ = w) :
    (vertexAmalgam G v₀ H u₀).IsGraceful :=
  hg.complement.vertexAmalgam_of_isAlphaLabeling (by simp [hv₀]) hh hu₀

/-- Explicit graceful labelling of `attachCycle G v₀ m` (`m ≥ 3`) obtained by pulling back
`vertexAmalgamLabeling` along `attachCycleIsoVertexAmalgamAt` whenever `cycleGraph m` admits an
$\alpha$-labelling assigning its threshold `w` to `u₀`. -/
theorem IsGracefulLabeling.isGracefulLabeling_attachCycle_of_isAlphaLabeling {V : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {m : ℕ} (hm : 3 ≤ m)
    {u₀ : Fin m} {fH : Fin m → ℕ} {w : ℕ}
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0)
    (hh : (cycleGraph m).IsAlphaLabeling fH w) (hu₀ : fH u₀ = w) :
    (attachCycle G v₀ m).IsGracefulLabeling
      (vertexAmalgamLabeling G v₀ fG u₀ fH w ∘ attachCycleIsoVertexAmalgamAt G v₀ hm u₀) :=
  (attachCycleIsoVertexAmalgamAt G v₀ hm u₀).isGracefulLabeling_comp_iff.mpr
    (hg.isGracefulLabeling_vertexAmalgamLabeling hv₀ hh hu₀)

/-- Attaching `cycleGraph m` (`m ≥ 3`) to a graceful graph `(G, v₀)` (`fG v₀ = 0`) produces a
graceful graph whenever `cycleGraph m` admits an $\alpha$-labelling attaining its threshold `w`
at some vertex `u₀`. -/
theorem IsGracefulLabeling.attachCycle_of_isAlphaLabeling {V : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {m : ℕ} (hm : 3 ≤ m)
    {u₀ : Fin m} {fH : Fin m → ℕ} {w : ℕ}
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0)
    (hh : (cycleGraph m).IsAlphaLabeling fH w) (hu₀ : fH u₀ = w) :
    (attachCycle G v₀ m).IsGraceful :=
  isGraceful_iff.mpr ⟨_, hg.isGracefulLabeling_attachCycle_of_isAlphaLabeling hm hv₀ hh hu₀⟩

/-- Vertex `4 * n - 2` of `cycleGraph (4 * n)` (`n ≥ 1`) receives the $\alpha$-threshold label
`2 * n - 1` under Rosa's cycle labelling `rosaCycleFourLabeling n`. -/
theorem rosaCycleFourLabeling_four_mul_sub_two {n : ℕ} (hn : 1 ≤ n) :
    rosaCycleFourLabeling n ⟨4 * n - 2, by omega⟩ = 2 * n - 1 := by
  rw [rosaCycleFourLabeling_apply]; dsimp only; split_ifs <;> omega

/-- Vertex `1` of `cycleGraph (4 * n)` (`n ≥ 1`) receives the maximum label `4 * n` under
Rosa's cycle labelling `rosaCycleFourLabeling n`. -/
theorem rosaCycleFourLabeling_one {n : ℕ} (hn : 1 ≤ n) :
    rosaCycleFourLabeling n ⟨1, by omega⟩ = 4 * n := by
  simp only [rosaCycleFourLabeling_apply]; norm_num; omega

/-- Amalgamating any graceful graph `(G, v₀)` (`fG v₀ = 0`) with `cycleGraph (4 * n)` (`n ≥ 1`)
at any vertex `u₀ : Fin (4 * n)` yields a graceful graph. -/
theorem IsGracefulLabeling.vertexAmalgam_cycleGraph_four_mul {V : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0) (u₀ : Fin (4 * n)) :
    (vertexAmalgam G v₀ (cycleGraph (4 * n)) u₀).IsGraceful := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hbase : (vertexAmalgam G v₀ (cycleGraph (4 * n)) ⟨4 * n - 2, by omega⟩).IsGraceful :=
    hg.vertexAmalgam_of_isAlphaLabeling hv₀ (isAlphaLabeling_rosaCycleFourLabeling hn)
      (rosaCycleFourLabeling_four_mul_sub_two hn)
  have he :
      cycleGraphShiftIso (4 * n) (u₀ - ⟨4 * n - 2, by omega⟩) ⟨4 * n - 2, by omega⟩ = u₀ := by
    rw [cycleGraphShiftIso_apply, add_comm, sub_add_cancel]
  exact (vertexAmalgamCongr Iso.refl (RelIso.refl_apply G.Adj v₀)
    (cycleGraphShiftIso (4 * n) (u₀ - ⟨4 * n - 2, by omega⟩)) he).isGraceful_iff.mp hbase

/-- Attaching `cycleGraph (4 * n)` (`n ≥ 1`) to any graceful graph `(G, v₀)` (`fG v₀ = 0`)
yields a graceful labelling `F` of `attachCycle G v₀ (4 * n)` that assigns label `0` to the
newly attached vertex `Sum.inr ⟨1, _⟩` and `|E(G)| + 4 * n` to `Sum.inr ⟨2, _⟩`. -/
theorem IsGracefulLabeling.exists_isGracefulLabeling_attachCycle_four_mul {V : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0) :
    ∃ F : V ⊕ Fin (4 * n - 1) → ℕ,
      (attachCycle G v₀ (4 * n)).IsGracefulLabeling F ∧
        F (Sum.inr ⟨1, by omega⟩) = 0 ∧
        F (Sum.inr ⟨2, by omega⟩) = G.edgeSet.ncard + 4 * n := by
  have hm : 3 ≤ 4 * n := by omega
  let u₀ : Fin (4 * n) := ⟨4 * n - 2, by omega⟩
  refine ⟨vertexAmalgamLabeling G v₀ fG u₀ (rosaCycleFourLabeling n) (2 * n - 1) ∘
    attachCycleIsoVertexAmalgamAt G v₀ hm u₀,
    hg.isGracefulLabeling_attachCycle_of_isAlphaLabeling hm hv₀
      (isAlphaLabeling_rosaCycleFourLabeling hn) (rosaCycleFourLabeling_four_mul_sub_two hn),
    ?_, ?_⟩
  · simp only [Function.comp_apply, attachCycleIsoVertexAmalgamAt_apply_inr]
    have hrot0 : (⟨(⟨1, by omega⟩ : Fin (4 * n - 1)).val + 1, by omega⟩ : Fin (4 * n)) + u₀ =
        ⟨0, by omega⟩ := by
      ext; simp only [u₀, Fin.val_add]
      rw [show 1 + 1 + (4 * n - 2) = 4 * n by omega, Nat.mod_self]
    rw [hrot0]
    exact vertexAmalgamLabeling_inr_of_eq_zero G v₀ fG (cycleGraph (4 * n)) u₀ (2 * n - 1)
      (rosaCycleFourLabeling_zero hn)
  · simp only [Function.comp_apply, attachCycleIsoVertexAmalgamAt_apply_inr]
    have hrot1 : (⟨(⟨2, by omega⟩ : Fin (4 * n - 1)).val + 1, by omega⟩ : Fin (4 * n)) + u₀ =
        ⟨1, by omega⟩ := by
      ext; simp only [u₀, Fin.val_add]
      rw [show 2 + 1 + (4 * n - 2) = 4 * n + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hrot1]
    have hval := vertexAmalgamLabeling_inr_of_eq_edgeSet_ncard G v₀ fG (cycleGraph (4 * n)) u₀
      (w := 2 * n - 1) (y := ⟨1, by omega⟩)
      (by rw [edgeSet_ncard_cycleGraph hm]; exact rosaCycleFourLabeling_one hn)
      (by rw [edgeSet_ncard_cycleGraph hm]; omega)
    rwa [edgeSet_ncard_cycleGraph hm] at hval

/-- Attaching `cycleGraph (4 * n)` (`n ≥ 1`) to any graceful graph `(G, v₀)` (`fG v₀ = 0`)
produces a graceful graph. -/
theorem IsGracefulLabeling.attachCycle_four_mul {V : Type*}
    {G : SimpleGraph V} {v₀ : V} {fG : V → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hg : G.IsGracefulLabeling fG) (hv₀ : fG v₀ = 0) :
    (attachCycle G v₀ (4 * n)).IsGraceful := by
  obtain ⟨F, hF, _, _⟩ := hg.exists_isGracefulLabeling_attachCycle_four_mul hn hv₀
  exact isGraceful_iff.mpr ⟨F, hF⟩

/-! ### 4. Concrete Non-Degenerate Witnesses -/

/-- The triangle `cycleGraph 3` admits a graceful labelling assigning `0` to vertex `0`. -/
theorem exists_isGracefulLabeling_cycleGraph_three_zero :
    ∃ f : Fin 3 → ℕ, (cycleGraph 3).IsGracefulLabeling f ∧ f 0 = 0 := by
  obtain ⟨g, hg⟩ := isGraceful_iff.mp isGraceful_cycleGraph_three
  have hm : 1 ≤ (cycleGraph 3).edgeSet.ncard := by rw [edgeSet_ncard_cycleGraph (by omega)]; omega
  obtain ⟨u, _, _, hu, _⟩ := hg.exists_adj_eq_zero_and_edgeSet_ncard hm
  exact ⟨g ∘ cycleGraphShiftIso 3 u, (cycleGraphShiftIso 3 u).isGracefulLabeling_comp_iff.mpr hg,
    by simp [hu]⟩

/-- The pointed vertex amalgamation of `cycleGraph 3` and `cycleGraph 4` is connected. -/
theorem connected_vertexAmalgam_cycleGraph_three_four :
    (vertexAmalgam (cycleGraph 3) 0 (cycleGraph 4) ⟨2, by omega⟩).Connected :=
  connected_vertexAmalgam (connected_cycleGraph_add_one (n := 2))
    (connected_cycleGraph_add_one (n := 3))

/-- The pointed vertex amalgamation of `cycleGraph 3` and `cycleGraph 4` has `7` edges. -/
theorem edgeSet_ncard_vertexAmalgam_cycleGraph_three_four :
    (vertexAmalgam (cycleGraph 3) 0 (cycleGraph 4) ⟨2, by omega⟩).edgeSet.ncard = 7 := by
  rw [edgeSet_ncard_vertexAmalgam (Set.toFinite _) (Set.toFinite _),
    edgeSet_ncard_cycleGraph (by omega), edgeSet_ncard_cycleGraph (by omega)]

/-- The seven-edge pointed vertex amalgamation of `cycleGraph 3` at `0` with `cycleGraph 4` at `2`
is graceful. -/
theorem isGraceful_vertexAmalgam_cycleGraph_three_four :
    (vertexAmalgam (cycleGraph 3) 0 (cycleGraph 4) ⟨2, by omega⟩).IsGraceful := by
  obtain ⟨f, hf, hf0⟩ := exists_isGracefulLabeling_cycleGraph_three_zero
  exact hf.vertexAmalgam_cycleGraph_four_mul (n := 1) (by omega) hf0 ⟨2, by omega⟩

/-- The pointed vertex amalgamation of `cycleGraph 3` and `cycleGraph 4` is not bipartite because
it embeds the odd cycle `cycleGraph 3`. -/
theorem not_isBipartite_vertexAmalgam_cycleGraph_three_four :
    ¬(vertexAmalgam (cycleGraph 3) 0 (cycleGraph 4) ⟨2, by omega⟩).IsBipartite := by
  rintro ⟨c⟩
  let c' := c.comp (vertexAmalgamInl (cycleGraph 3) 0 (cycleGraph 4) ⟨2, by omega⟩).toHom
  have h01 : c' 0 ≠ c' 1 := c'.map_rel (by decide)
  have h12 : c' 1 ≠ c' 2 := c'.map_rel (by decide)
  have h20 : c' 2 ≠ c' 0 := c'.map_rel (by decide)
  omega

/-- The graceful graph `vertexAmalgam (cycleGraph 3) 0 (cycleGraph 4) ⟨2, _⟩` is not an
$\alpha$-graph. -/
theorem not_isAlphaGraph_vertexAmalgam_cycleGraph_three_four :
    ¬(vertexAmalgam (cycleGraph 3) 0 (cycleGraph 4) ⟨2, by omega⟩).IsAlphaGraph :=
  fun h ↦ not_isBipartite_vertexAmalgam_cycleGraph_three_four h.isBipartite

/-- The two-block $4$-uniform cactus `attachCycle (cycleGraph 4) 0 4` is graceful. -/
theorem isGraceful_attachCycle_cycleGraph_four :
    (attachCycle (cycleGraph 4) 0 4).IsGraceful :=
  (isGracefulLabeling_rosaCycleFourLabeling (n := 1) (by omega)).attachCycle_four_mul
    (n := 1) (by omega) (rosaCycleFourLabeling_zero (n := 1) (by omega))

end SimpleGraph
