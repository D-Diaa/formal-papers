/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.DecisionProblems
public import PaperLib.Computability.Complexity.IndependentSet

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith

/-!
# Layered Bipartite Firefighter Reduction Gadget

Constructs the bipartite firefighter gadget graph `Computability.BipartiteGadget.gadgetGraph` and
the many-one reduction map `Computability.independentSetToFirefighterBipartite` from
`IndependentSetInstance` to `FirefighterInstance`, proving bipartiteness, connectivity, singleton
initial fire, vertex decompositions, and forward/backward adjacency characterizations.

## Main declarations

- `Computability.BipartiteGadget.gadgetGraph`: layered bipartite graph encoding an Independent Set
  instance via clock vertices, forced defender vertices, original vertex blocks, and non-edge
  pair gadgets.
- `Computability.independentSetToFirefighterBipartite`: totalized reduction map producing a
  connected bipartite `FirefighterInstance` with a singleton initial fire.
- `Computability.independentSetToFirefighterBipartite_isBipartite`,
  `Computability.independentSetToFirefighterBipartite_connected`,
  `Computability.independentSetToFirefighterBipartite_ncard_fireSet`: structural invariants of the
  reduced instances.
- `Computability.BipartiteGadget.off₃_def`, `Computability.BipartiteGadget.off₅_def`,
  `Computability.BipartiteGadget.off₇_def`: block-offset definitional equations.
-/

public section

namespace Computability

/-! ### 1. Block Sizes, Offsets, Level Function, and Gadget Graph -/

namespace BipartiteGadget

/-- Clock fanout multiplicity `b * k + 2` exceeding total firefighter moves over `k` turns. -/
def ffM (b k : ℕ) : ℕ := b * k + 2

/-- Leaf-bundle weight for original-vertex gadget vertices. -/
def ffWV (b n k : ℕ) : ℕ := 2 + k * ffM b k + n + n * n + b * (k + 1)

/-- Heavy leaf-bundle weight forcing defender placements on step and final star gadgets. -/
def ffWD (b n k : ℕ) : ℕ :=
  2 + k * ffM b k + n * (1 + ffWV b n k) + n * n + b * (k + 2)

/-- Block start offset of intermediate defender vertices. -/
def off₂ (b k : ℕ) : ℕ := 1 + k * ffM b k

/-- Block start offset of intermediate defender leaf bundles. -/
def off₃ (b k : ℕ) : ℕ := off₂ b k + k * (b - 1)

/-- Block start offset of final-turn defender vertices. -/
def off₄ (b n k : ℕ) : ℕ := off₃ b k + k * (b - 1) * ffWD b n k

/-- Block start offset of final-turn defender leaf bundles. -/
def off₅ (b n k : ℕ) : ℕ := off₄ b n k + b

/-- Block start offset of original graph vertices. -/
def off₆ (b n k : ℕ) : ℕ := off₅ b n k + b * ffWD b n k

/-- Block start offset of original vertex leaf bundles. -/
def off₇ (b n k : ℕ) : ℕ := off₆ b n k + n

/-- Block start offset of non-edge pair vertices. -/
def off₈ (b n k : ℕ) : ℕ := off₇ b n k + n * ffWV b n k

/-- Total vertex count of the bipartite gadget graph. -/
def ffVerts (b n k : ℕ) : ℕ := off₈ b n k + n * n

/-- Saved-vertex threshold for the bipartite gadget firefighter instance. -/
def ffTarget (b n k : ℕ) : ℕ :=
  ((b - 1) * k + b) * (1 + ffWD b n k) + k * (1 + ffWV b n k) + k.choose 2

/-- Definitional equation for `ffM`. -/
lemma ffM_def (b k : ℕ) : ffM b k = b * k + 2 := by rfl

/-- Definitional equation for `ffWV`. -/
lemma ffWV_def (b n k : ℕ) : ffWV b n k = 2 + k * ffM b k + n + n * n + b * (k + 1) := by rfl

/-- Definitional equation for `ffWD`. -/
lemma ffWD_def (b n k : ℕ) :
    ffWD b n k = 2 + k * ffM b k + n * (1 + ffWV b n k) + n * n + b * (k + 2) := by rfl

/-- Definitional equation for `off₂`. -/
lemma off₂_def (b k : ℕ) : off₂ b k = 1 + k * ffM b k := by rfl

/-- Definitional equation for `off₃`. -/
lemma off₃_def (b k : ℕ) : off₃ b k = off₂ b k + k * (b - 1) := by rfl

/-- Definitional equation for `off₄`. -/
lemma off₄_def (b n k : ℕ) : off₄ b n k = off₃ b k + k * (b - 1) * ffWD b n k := by rfl

/-- Definitional equation for `off₅`. -/
lemma off₅_def (b n k : ℕ) : off₅ b n k = off₄ b n k + b := by rfl

/-- Definitional equation for `off₆`. -/
lemma off₆_def (b n k : ℕ) : off₆ b n k = off₅ b n k + b * ffWD b n k := by rfl

/-- Definitional equation for `off₇`. -/
lemma off₇_def (b n k : ℕ) : off₇ b n k = off₆ b n k + n := by rfl

/-- Definitional equation for `off₈`. -/
lemma off₈_def (b n k : ℕ) : off₈ b n k = off₇ b n k + n * ffWV b n k := by rfl

/-- Definitional equation for `ffVerts`. -/
lemma ffVerts_def (b n k : ℕ) : ffVerts b n k = off₈ b n k + n * n := by rfl

/-- Definitional equation for `ffTarget`. -/
lemma ffTarget_def (b n k : ℕ) :
    ffTarget b n k = ((b - 1) * k + b) * (1 + ffWD b n k) + k * (1 + ffWV b n k) + k.choose 2 := by
  rfl

/-- Monotonicity chain across block boundary offsets. -/
lemma off_mono (b n k : ℕ) :
    1 ≤ off₂ b k ∧ off₂ b k ≤ off₃ b k ∧ off₃ b k ≤ off₄ b n k ∧
      off₄ b n k ≤ off₅ b n k ∧ off₅ b n k ≤ off₆ b n k ∧ off₆ b n k ≤ off₇ b n k ∧
      off₇ b n k ≤ off₈ b n k ∧ off₈ b n k ≤ ffVerts b n k := by
  simp only [off₂, off₃, off₄, off₅, off₆, off₇, off₈, ffVerts]; omega

/-- BFS layer depth of vertex index `x`, used to certify bipartiteness via parity. -/
def vLevelNat (b n k x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x < off₂ b k then 1 + (x - 1) / ffM b k
  else if x < off₃ b k then 1 + (x - off₂ b k) / (b - 1)
  else if x < off₄ b n k then 2 + (x - off₃ b k) / ((b - 1) * ffWD b n k)
  else if x < off₅ b n k then k + 1
  else if x < off₆ b n k then k + 2
  else if x < off₇ b n k then k
  else k + 1

private lemma vLevelNat_zero (b n k : ℕ) : vLevelNat b n k 0 = 0 := by simp [vLevelNat]

private lemma vLevelNat_clk {b n k x : ℕ} (h1 : 1 ≤ x) (h2 : x < off₂ b k) :
    vLevelNat b n k x = 1 + (x - 1) / ffM b k := by
  rw [vLevelNat]; split_ifs <;> first | rfl | omega

/-- Layer depth on the intermediate defender block `[off₂, off₃)`. -/
lemma vLevelNat_dStar {b n k x : ℕ} (h1 : off₂ b k ≤ x) (h2 : x < off₃ b k) :
    vLevelNat b n k x = 1 + (x - off₂ b k) / (b - 1) := by
  have := off_mono b n k; rw [vLevelNat]; split_ifs <;> first | rfl | omega

private lemma vLevelNat_dLeaf {b n k x : ℕ} (h1 : off₃ b k ≤ x) (h2 : x < off₄ b n k) :
    vLevelNat b n k x = 2 + (x - off₃ b k) / ((b - 1) * ffWD b n k) := by
  have := off_mono b n k; rw [vLevelNat]; split_ifs <;> first | rfl | omega

/-- Layer depth on the final defender block `[off₄, off₅)`. -/
lemma vLevelNat_dFinal {b n k x : ℕ} (h1 : off₄ b n k ≤ x) (h2 : x < off₅ b n k) :
    vLevelNat b n k x = k + 1 := by
  have := off_mono b n k; rw [vLevelNat]; split_ifs <;> first | rfl | omega

private lemma vLevelNat_dFinalLeaf {b n k x : ℕ} (h1 : off₅ b n k ≤ x) (h2 : x < off₆ b n k) :
    vLevelNat b n k x = k + 2 := by
  have := off_mono b n k; rw [vLevelNat]; split_ifs <;> first | rfl | omega

/-- Layer depth on the original-vertex block `[off₆, off₇)`. -/
lemma vLevelNat_orig {b n k x : ℕ} (h1 : off₆ b n k ≤ x) (h2 : x < off₇ b n k) :
    vLevelNat b n k x = k := by
  have := off_mono b n k; rw [vLevelNat]; split_ifs <;> first | rfl | omega

private lemma vLevelNat_ge_off7 {b n k x : ℕ} (h1 : off₇ b n k ≤ x) :
    vLevelNat b n k x = k + 1 := by
  have := off_mono b n k; rw [vLevelNat]; split_ifs <;> first | rfl | omega

/-- Directed adjacency predicate from layer `t` to layer `t + 1` in the gadget graph. -/
def dirAdjNat (b n k : ℕ) (adjBit : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  if x = 0 then
    (decide (1 ≤ y) && decide (y < off₂ b k) && decide (y - 1 < ffM b k)) ||
    (decide (off₂ b k ≤ y) && decide (y < off₃ b k) && decide (y - off₂ b k < b - 1)) ||
    (decide (k = 1) && decide (off₆ b n k ≤ y) && decide (y < off₇ b n k))
  else if x < off₂ b k then
    let t := (x - 1) / ffM b k
    (decide (1 ≤ y) && decide (y < off₂ b k) && decide (y = x + ffM b k)) ||
    (decide (off₂ b k ≤ y) && decide (y < off₃ b k) &&
      decide ((y - off₂ b k) / (b - 1) = t + 1)) ||
    (decide (2 ≤ k) && decide (t = k - 2) &&
      decide (off₆ b n k ≤ y) && decide (y < off₇ b n k)) ||
    (decide (t = k - 1) && decide (off₄ b n k ≤ y) && decide (y < off₅ b n k)) ||
    (decide (t = k - 1) && decide (off₈ b n k ≤ y) && decide (y < ffVerts b n k) &&
      !(decide ((y - off₈ b n k) / n < (y - off₈ b n k) % n) &&
        !(adjBit ((y - off₈ b n k) / n) ((y - off₈ b n k) % n))))
  else if x < off₃ b k then
    decide (off₃ b k ≤ y) && decide (y < off₄ b n k) &&
      decide ((y - off₃ b k) / ffWD b n k = x - off₂ b k)
  else if x < off₄ b n k then false
  else if x < off₅ b n k then
    decide (off₅ b n k ≤ y) && decide (y < off₆ b n k) &&
      decide ((y - off₅ b n k) / ffWD b n k = x - off₄ b n k)
  else if x < off₆ b n k then false
  else if x < off₇ b n k then
    let v := x - off₆ b n k
    let a := (y - off₈ b n k) / n
    let c := (y - off₈ b n k) % n
    (decide (off₇ b n k ≤ y) && decide (y < off₈ b n k) &&
      decide ((y - off₇ b n k) / ffWV b n k = v)) ||
    (decide (off₈ b n k ≤ y) && decide (y < ffVerts b n k) &&
      decide (a < c) && !(adjBit a c) && (decide (v = a) || decide (v = c)))
  else false

/-- Definitional equation for `dirAdjNat`. -/
lemma dirAdjNat_def (b n k : ℕ) (adjBit : ℕ → ℕ → Bool) (x y : ℕ) :
    dirAdjNat b n k adjBit x y =
      if x = 0 then
        (decide (1 ≤ y) && decide (y < off₂ b k) && decide (y - 1 < ffM b k)) ||
        (decide (off₂ b k ≤ y) && decide (y < off₃ b k) && decide (y - off₂ b k < b - 1)) ||
        (decide (k = 1) && decide (off₆ b n k ≤ y) && decide (y < off₇ b n k))
      else if x < off₂ b k then
        let t := (x - 1) / ffM b k
        (decide (1 ≤ y) && decide (y < off₂ b k) && decide (y = x + ffM b k)) ||
        (decide (off₂ b k ≤ y) && decide (y < off₃ b k) &&
          decide ((y - off₂ b k) / (b - 1) = t + 1)) ||
        (decide (2 ≤ k) && decide (t = k - 2) &&
          decide (off₆ b n k ≤ y) && decide (y < off₇ b n k)) ||
        (decide (t = k - 1) && decide (off₄ b n k ≤ y) && decide (y < off₅ b n k)) ||
        (decide (t = k - 1) && decide (off₈ b n k ≤ y) && decide (y < ffVerts b n k) &&
          !(decide ((y - off₈ b n k) / n < (y - off₈ b n k) % n) &&
            !(adjBit ((y - off₈ b n k) / n) ((y - off₈ b n k) % n))))
      else if x < off₃ b k then
        decide (off₃ b k ≤ y) && decide (y < off₄ b n k) &&
          decide ((y - off₃ b k) / ffWD b n k = x - off₂ b k)
      else if x < off₄ b n k then false
      else if x < off₅ b n k then
        decide (off₅ b n k ≤ y) && decide (y < off₆ b n k) &&
          decide ((y - off₅ b n k) / ffWD b n k = x - off₄ b n k)
      else if x < off₆ b n k then false
      else if x < off₇ b n k then
        let v := x - off₆ b n k
        let a := (y - off₈ b n k) / n
        let c := (y - off₈ b n k) % n
        (decide (off₇ b n k ≤ y) && decide (y < off₈ b n k) &&
          decide ((y - off₇ b n k) / ffWV b n k = v)) ||
        (decide (off₈ b n k ≤ y) && decide (y < ffVerts b n k) &&
          decide (a < c) && !(adjBit a c) && (decide (v = a) || decide (v = c)))
      else false := by rfl

/-- Symmetrized Boolean adjacency predicate for the bipartite gadget graph. -/
def adjBoolNat (b n k : ℕ) (adjBit : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  dirAdjNat b n k adjBit x y || dirAdjNat b n k adjBit y x

/-- Definitional equation for `adjBoolNat`. -/
lemma adjBoolNat_def (b n k : ℕ) (adjBit : ℕ → ℕ → Bool) (x y : ℕ) :
    adjBoolNat b n k adjBit x y = (dirAdjNat b n k adjBit x y || dirAdjNat b n k adjBit y x) := by
  rfl

private lemma dirAdjNat_vLevel {b n k : ℕ} (hk : 1 ≤ k) (adjBit : ℕ → ℕ → Bool)
    {x y : ℕ} (h : dirAdjNat b n k adjBit x y = true) :
    vLevelNat b n k y = vLevelNat b n k x + 1 := by
  have hm := off_mono b n k; have hMpos : 0 < ffM b k := by simp [ffM]
  dsimp only [dirAdjNat] at h
  split_ifs at h with hx1 hx2 hx3 hx4 hx5 hx6 hx7
  · subst hx1; rw [vLevelNat_zero]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨⟨hy1, hy2⟩, hylt⟩ | ⟨⟨hy2, hy3⟩, hylt⟩) | ⟨⟨hk1, hy6⟩, hy7⟩
    · rw [vLevelNat_clk hy1 hy2, Nat.div_eq_of_lt hylt]
    · have hb1 : 0 < b - 1 := by by_contra; simp_all [off₃]
      rw [vLevelNat_dStar hy2 hy3, Nat.div_eq_of_lt hylt]
    · rw [vLevelNat_orig hy6 hy7, hk1]
  · rw [vLevelNat_clk (by omega) hx2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨⟨hy1, hy2⟩, hyx⟩ | ⟨⟨hy2, hy3⟩, hdiv⟩) |
        ⟨⟨⟨_, ht⟩, hy6⟩, hy7⟩) | ⟨⟨ht, hy4⟩, hy5⟩) | ⟨⟨⟨ht, hy8⟩, _⟩, _⟩
    · have hsub : y - 1 = (x - 1) + ffM b k := by omega
      rw [vLevelNat_clk hy1 hy2, hsub, Nat.add_div_right _ hMpos]; omega
    · rw [vLevelNat_dStar hy2 hy3, hdiv]; omega
    · rw [vLevelNat_orig hy6 hy7, ht]; omega
    · rw [vLevelNat_dFinal hy4 hy5, ht]; omega
    · rw [vLevelNat_ge_off7 (by omega), ht]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [vLevelNat_dStar (by omega) hx3, vLevelNat_dLeaf h.1.1 h.1.2,
      mul_comm (b - 1), ← Nat.div_div_eq_div_mul, h.2]; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [vLevelNat_dFinal (by omega) hx5, vLevelNat_dFinalLeaf h.1.1 h.1.2]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [vLevelNat_orig (by omega) hx7]
    rcases h with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rw [vLevelNat_ge_off7 (by omega)]

/-- Layered bipartite gadget `SimpleGraph` constructed from `I : IndependentSetInstance` with
`1 ≤ I.2`. -/
noncomputable def gadgetGraph (b : ℕ) (I : IndependentSetInstance) (hk : 1 ≤ I.2) :
    SimpleGraph (Fin (ffVerts b I.1.1 I.2)) where
  Adj x y := adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 y.1 = true
  symm := ⟨fun _ _ h ↦ by simpa [adjBoolNat, Bool.or_comm] using h⟩
  loopless := ⟨fun x h ↦ by
    simp only [adjBoolNat, Bool.or_eq_true] at h
    rcases h with h | h <;> have hl := dirAdjNat_vLevel hk (finGraphAdjBit I.1) h <;> omega⟩

/-- Adjacency characterization for `gadgetGraph`. -/
lemma gadgetGraph_adj_iff {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {x y : Fin (ffVerts b I.1.1 I.2)} :
    (gadgetGraph b I hk).Adj x y ↔ adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 y.1 = true :=
  Iff.rfl

end BipartiteGadget

open BipartiteGadget

/-- Unconditional polynomial-time many-one reduction from `IndependentSetInstance` to
`FirefighterInstance` producing connected bipartite graphs with singleton initial fire. -/
noncomputable def independentSetToFirefighterBipartite (b : ℕ) (I : IndependentSetInstance) :
    FirefighterInstance :=
  if h0 : I.2 = 0 then ⟨⟨2, SimpleGraph.pathGraph 2⟩, fun v ↦ decide (v.1 = 0), 1⟩
  else if _hlt : I.1.1 < I.2 then ⟨⟨2, SimpleGraph.pathGraph 2⟩, fun v ↦ decide (v.1 = 0), 2⟩
  else ⟨⟨ffVerts b I.1.1 I.2, gadgetGraph b I (Nat.pos_of_ne_zero h0)⟩,
    fun v ↦ decide (v.1 = 0), ffTarget b I.1.1 I.2⟩

namespace BipartiteGadget

/-! ### 2. Vertex Constructors, Bounds, Injectivity, and Exhaustive Cases -/

private lemma mul_add_lt {a A c C : ℕ} (ha : a < A) (hc : c < C) : a * C + c < A * C := by nlinarith

private lemma div_lt_mul_left {x A C : ℕ} (h : x < A * C) : x / C < A :=
  Nat.div_lt_of_lt_mul (mul_comm A C ▸ h)

private lemma div_mul_add {q r d : ℕ} (hd : 0 < d) (hr : r < d) :
    (q * d + r) / d = q ∧ (q * d + r) % d = r :=
  ⟨by rw [mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero],
   by rw [mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private lemma eq_of_mul_add_eq {d a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < d) (hb₂ : b₂ < d)
    (h : a₁ * d + b₁ = a₂ * d + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hb₁
  have h1 := div_mul_add hd hb₁ (q := a₁); have h2 := div_mul_add hd hb₂ (q := a₂)
  rw [h] at h1; exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

private lemma div_add_mod_mul (x d : ℕ) : (x / d) * d + x % d = x := by
  have h := Nat.div_add_mod x d; rw [mul_comm] at h; exact h

/-- Initial fire vertex `0` of the bipartite gadget. -/
def vU0 (b n k : ℕ) : Fin (ffVerts b n k) := ⟨0, by have := off_mono b n k; omega⟩

/-- Clock-layer vertex `(t, j)` forcing turn-`t` spread. -/
def vClk (b n k : ℕ) (t : Fin k) (j : Fin (ffM b k)) : Fin (ffVerts b n k) :=
  ⟨1 + t.1 * ffM b k + j.1, by
    have := off_mono b n k; have := mul_add_lt t.isLt j.isLt; simp only [off₂] at *; omega⟩

/-- Intermediate star defender vertex `(t, r)` for turn `t` and slot `r`. -/
def vDStar (b n k : ℕ) (t : Fin k) (r : Fin (b - 1)) : Fin (ffVerts b n k) :=
  ⟨off₂ b k + t.1 * (b - 1) + r.1, by
    have := off_mono b n k; have := mul_add_lt t.isLt r.isLt; simp only [off₃] at *; omega⟩

/-- Heavy leaf attached to intermediate star vertex `(t, r)`. -/
def vDLeaf (b n k : ℕ) (t : Fin k) (r : Fin (b - 1)) (l : Fin (ffWD b n k)) :
    Fin (ffVerts b n k) :=
  ⟨off₃ b k + (t.1 * (b - 1) + r.1) * ffWD b n k + l.1, by
    have := off_mono b n k; have := mul_add_lt (mul_add_lt t.isLt r.isLt) l.isLt
    simp only [off₄] at *; omega⟩

/-- Final-turn defender vertex `r`. -/
def vDFinal (b n k : ℕ) (r : Fin b) : Fin (ffVerts b n k) :=
  ⟨off₄ b n k + r.1, by have := off_mono b n k; simp only [off₅] at *; omega⟩

/-- Heavy leaf attached to final-turn defender vertex `r`. -/
def vDFinalLeaf (b n k : ℕ) (r : Fin b) (l : Fin (ffWD b n k)) : Fin (ffVerts b n k) :=
  ⟨off₅ b n k + r.1 * ffWD b n k + l.1, by
    have := off_mono b n k; have := mul_add_lt r.isLt l.isLt; simp only [off₆] at *; omega⟩

/-- Gadget vertex representing original graph vertex `v`. -/
def vOrig (b n k : ℕ) (v : Fin n) : Fin (ffVerts b n k) :=
  ⟨off₆ b n k + v.1, by have := off_mono b n k; simp only [off₇] at *; omega⟩

/-- Heavy leaf attached to original vertex `v`. -/
def vOrigLeaf (b n k : ℕ) (v : Fin n) (l : Fin (ffWV b n k)) : Fin (ffVerts b n k) :=
  ⟨off₇ b n k + v.1 * ffWV b n k + l.1, by
    have := off_mono b n k; have := mul_add_lt v.isLt l.isLt; simp only [off₈] at *; omega⟩

/-- Non-edge pair gadget vertex `(u, v)`. -/
def vPair (b n k : ℕ) (u v : Fin n) : Fin (ffVerts b n k) :=
  ⟨off₈ b n k + u.1 * n + v.1, by have := mul_add_lt u.isLt v.isLt; simp only [ffVerts]; omega⟩

/-- Index value of `vU0`. -/
@[simp] lemma vU0_val (b n k : ℕ) : (vU0 b n k).1 = 0 := by rfl

/-- Block index bounds for `vClk`. -/
lemma vClk_bounds {b n k : ℕ} (t : Fin k) (j : Fin (ffM b k)) :
    1 ≤ (vClk b n k t j).1 ∧ (vClk b n k t j).1 < off₂ b k := by
  have := mul_add_lt t.isLt j.isLt; simp only [vClk, off₂]; omega

/-- Block index bounds for `vDStar`. -/
lemma vDStar_bounds {b n k : ℕ} (t : Fin k) (r : Fin (b - 1)) :
    off₂ b k ≤ (vDStar b n k t r).1 ∧ (vDStar b n k t r).1 < off₃ b k := by
  have := mul_add_lt t.isLt r.isLt; simp only [vDStar, off₃]; omega

/-- Block index bounds for `vDLeaf`. -/
lemma vDLeaf_bounds {b n k : ℕ} (t : Fin k) (r : Fin (b - 1)) (l : Fin (ffWD b n k)) :
    off₃ b k ≤ (vDLeaf b n k t r l).1 ∧ (vDLeaf b n k t r l).1 < off₄ b n k := by
  have := mul_add_lt (mul_add_lt t.isLt r.isLt) l.isLt; simp only [vDLeaf, off₄]; omega

/-- Block index bounds for `vDFinal`. -/
lemma vDFinal_bounds {b n k : ℕ} (r : Fin b) :
    off₄ b n k ≤ (vDFinal b n k r).1 ∧ (vDFinal b n k r).1 < off₅ b n k := by
  simp only [vDFinal, off₅]; omega

/-- Block index bounds for `vDFinalLeaf`. -/
lemma vDFinalLeaf_bounds {b n k : ℕ} (r : Fin b) (l : Fin (ffWD b n k)) :
    off₅ b n k ≤ (vDFinalLeaf b n k r l).1 ∧ (vDFinalLeaf b n k r l).1 < off₆ b n k := by
  have := mul_add_lt r.isLt l.isLt; simp only [vDFinalLeaf, off₆]; omega

/-- Block index bounds for `vOrig`. -/
lemma vOrig_bounds {b n k : ℕ} (v : Fin n) :
    off₆ b n k ≤ (vOrig b n k v).1 ∧ (vOrig b n k v).1 < off₇ b n k := by
  simp only [vOrig, off₇]; omega

/-- Block index bounds for `vOrigLeaf`. -/
lemma vOrigLeaf_bounds {b n k : ℕ} (v : Fin n) (l : Fin (ffWV b n k)) :
    off₇ b n k ≤ (vOrigLeaf b n k v l).1 ∧ (vOrigLeaf b n k v l).1 < off₈ b n k := by
  have := mul_add_lt v.isLt l.isLt; simp only [vOrigLeaf, off₈]; omega

/-- Block index bounds for `vPair`. -/
lemma vPair_bounds {b n k : ℕ} (u v : Fin n) :
    off₈ b n k ≤ (vPair b n k u v).1 ∧ (vPair b n k u v).1 < ffVerts b n k := by
  have := mul_add_lt u.isLt v.isLt; simp only [vPair, ffVerts]; omega

/-- Shifted index of `vClk`. -/
lemma vClk_sub {b n k : ℕ} (t : Fin k) (j : Fin (ffM b k)) :
    (vClk b n k t j).1 - 1 = t.1 * ffM b k + j.1 := by simp [vClk]; omega

/-- Turn coordinate extraction for `vClk`. -/
@[simp] lemma vClk_div {b n k : ℕ} (t : Fin k) (j : Fin (ffM b k)) :
    ((vClk b n k t j).1 - 1) / ffM b k = t.1 := by
  rw [vClk_sub, (div_mul_add (by simp [ffM]) j.isLt).1]

/-- Clock multiplicity remainder extraction for `vClk`. -/
@[simp] lemma vClk_mod {b n k : ℕ} (t : Fin k) (j : Fin (ffM b k)) :
    ((vClk b n k t j).1 - 1) % ffM b k = j.1 := by
  rw [vClk_sub, (div_mul_add (by simp [ffM]) j.isLt).2]

private lemma vDStar_sub {b n k : ℕ} (t : Fin k) (r : Fin (b - 1)) :
    (vDStar b n k t r).1 - off₂ b k = t.1 * (b - 1) + r.1 := by simp [vDStar]; omega

/-- Turn coordinate extraction for `vDStar`. -/
@[simp] lemma vDStar_div {b n k : ℕ} (t : Fin k) (r : Fin (b - 1)) :
    ((vDStar b n k t r).1 - off₂ b k) / (b - 1) = t.1 := by
  rw [vDStar_sub, (div_mul_add (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) r.isLt).1]

private lemma vDLeaf_div {b n k : ℕ} (t : Fin k) (r : Fin (b - 1)) (l : Fin (ffWD b n k)) :
    ((vDLeaf b n k t r l).1 - off₃ b k) / ffWD b n k = t.1 * (b - 1) + r.1 := by
  rw [show (vDLeaf b n k t r l).1 - off₃ b k = (t.1 * (b - 1) + r.1) * ffWD b n k + l.1 by
    simp [vDLeaf]; omega, (div_mul_add (by simp [ffWD]) l.isLt).1]

private lemma vDFinal_sub {b n k : ℕ} (r : Fin b) : (vDFinal b n k r).1 - off₄ b n k = r.1 := by
  simp [vDFinal]

private lemma vDFinalLeaf_div {b n k : ℕ} (r : Fin b) (l : Fin (ffWD b n k)) :
    ((vDFinalLeaf b n k r l).1 - off₅ b n k) / ffWD b n k = r.1 := by
  rw [show (vDFinalLeaf b n k r l).1 - off₅ b n k = r.1 * ffWD b n k + l.1 by
    simp [vDFinalLeaf]; omega, (div_mul_add (by simp [ffWD]) l.isLt).1]

private lemma vOrig_sub {b n k : ℕ} (v : Fin n) : (vOrig b n k v).1 - off₆ b n k = v.1 := by
  simp [vOrig]

private lemma vOrigLeaf_div {b n k : ℕ} (v : Fin n) (l : Fin (ffWV b n k)) :
    ((vOrigLeaf b n k v l).1 - off₇ b n k) / ffWV b n k = v.1 := by
  rw [show (vOrigLeaf b n k v l).1 - off₇ b n k = v.1 * ffWV b n k + l.1 by
    simp [vOrigLeaf]; omega, (div_mul_add (by simp [ffWV]) l.isLt).1]

private lemma vPair_div_mod {b n k : ℕ} (u v : Fin n) :
    ((vPair b n k u v).1 - off₈ b n k) / n = u.1 ∧
      ((vPair b n k u v).1 - off₈ b n k) % n = v.1 := by
  rw [show (vPair b n k u v).1 - off₈ b n k = u.1 * n + v.1 by simp [vPair]; omega]
  exact div_mul_add (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt) v.isLt

/-- Injectivity of `vDStar`. -/
lemma vDStar_inj {b n k : ℕ} :
    Function.Injective (fun p : Fin k × Fin (b - 1) ↦ vDStar b n k p.1 p.2) := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h; have hv := congrArg Fin.val h; simp only [vDStar] at hv
  have heq : t₁.1 * (b - 1) + r₁.1 = t₂.1 * (b - 1) + r₂.1 := by omega
  obtain ⟨h1, h2⟩ := eq_of_mul_add_eq r₁.isLt r₂.isLt heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Injectivity of `vDLeaf`. -/
lemma vDLeaf_inj {b n k : ℕ} :
    Function.Injective (fun p : Fin k × Fin (b - 1) × Fin (ffWD b n k) ↦
      vDLeaf b n k p.1 p.2.1 p.2.2) := by
  rintro ⟨t₁, r₁, l₁⟩ ⟨t₂, r₂, l₂⟩ h; have hv := congrArg Fin.val h; simp only [vDLeaf] at hv
  have heq : (t₁.1 * (b - 1) + r₁.1) * ffWD b n k + l₁.1 =
      (t₂.1 * (b - 1) + r₂.1) * ffWD b n k + l₂.1 := by omega
  obtain ⟨hi, hl⟩ := eq_of_mul_add_eq l₁.isLt l₂.isLt heq
  obtain ⟨ht, hr⟩ := eq_of_mul_add_eq r₁.isLt r₂.isLt hi
  cases Fin.ext ht; cases Fin.ext hr; cases Fin.ext hl; rfl

/-- Leaf-index injectivity of `vDLeaf`. -/
lemma vDLeaf_inj_l {b n k : ℕ} {t : Fin k} {r : Fin (b - 1)} :
    Function.Injective (vDLeaf b n k t r) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [vDLeaf] at hv; omega)

/-- Injectivity of `vDFinal`. -/
lemma vDFinal_inj {b n k : ℕ} : Function.Injective (vDFinal b n k) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [vDFinal] at hv; omega)

/-- Injectivity of `vDFinalLeaf`. -/
lemma vDFinalLeaf_inj {b n k : ℕ} :
    Function.Injective (fun p : Fin b × Fin (ffWD b n k) ↦ vDFinalLeaf b n k p.1 p.2) := by
  rintro ⟨r₁, l₁⟩ ⟨r₂, l₂⟩ h; have hv := congrArg Fin.val h; simp only [vDFinalLeaf] at hv
  have heq : r₁.1 * ffWD b n k + l₁.1 = r₂.1 * ffWD b n k + l₂.1 := by omega
  obtain ⟨h1, h2⟩ := eq_of_mul_add_eq l₁.isLt l₂.isLt heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Leaf-index injectivity of `vDFinalLeaf`. -/
lemma vDFinalLeaf_inj_l {b n k : ℕ} {r : Fin b} :
    Function.Injective (vDFinalLeaf b n k r) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [vDFinalLeaf] at hv; omega)

/-- Injectivity of `vOrig`. -/
lemma vOrig_inj {b n k : ℕ} : Function.Injective (vOrig b n k) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [vOrig] at hv; omega)

/-- Injectivity of `vOrigLeaf`. -/
lemma vOrigLeaf_inj {b n k : ℕ} :
    Function.Injective (fun p : Fin n × Fin (ffWV b n k) ↦ vOrigLeaf b n k p.1 p.2) := by
  rintro ⟨v₁, l₁⟩ ⟨v₂, l₂⟩ h; have hv := congrArg Fin.val h; simp only [vOrigLeaf] at hv
  have heq : v₁.1 * ffWV b n k + l₁.1 = v₂.1 * ffWV b n k + l₂.1 := by omega
  obtain ⟨h1, h2⟩ := eq_of_mul_add_eq l₁.isLt l₂.isLt heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Injectivity of `vPair`. -/
lemma vPair_inj {b n k : ℕ} :
    Function.Injective (fun p : Fin n × Fin n ↦ vPair b n k p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h; have hv := congrArg Fin.val h; simp only [vPair] at hv
  have heq : u₁.1 * n + v₁.1 = u₂.1 * n + v₂.1 := by omega
  obtain ⟨h1, h2⟩ := eq_of_mul_add_eq v₁.isLt v₂.isLt heq
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Exhaustive block decomposition of every vertex index in `Fin (ffVerts b n k)`. -/
lemma vertex_cases {b n k : ℕ} (x : Fin (ffVerts b n k)) :
    x = vU0 b n k ∨ (∃ t j, x = vClk b n k t j) ∨ (∃ t r, x = vDStar b n k t r) ∨
    (∃ t r l, x = vDLeaf b n k t r l) ∨ (∃ r, x = vDFinal b n k r) ∨
    (∃ r l, x = vDFinalLeaf b n k r l) ∨ (∃ v, x = vOrig b n k v) ∨
    (∃ v l, x = vOrigLeaf b n k v l) ∨ (∃ u v, x = vPair b n k u v) := by
  have hx := x.isLt
  by_cases h1 : x.1 = 0
  · exact Or.inl (Fin.ext (by simp [vU0, h1]))
  · by_cases h2 : x.1 < off₂ b k
    · refine Or.inr (Or.inl ⟨
        ⟨(x.1 - 1) / ffM b k, div_lt_mul_left (by simp only [off₂] at h2; omega)⟩,
        ⟨(x.1 - 1) % ffM b k, Nat.mod_lt _ (by simp [ffM])⟩,
        Fin.ext (by simp only [vClk]; rw [add_assoc, div_add_mod_mul]; omega)⟩)
    · by_cases h3 : x.1 < off₃ b k
      · have hb1 : 0 < b - 1 := by by_contra; simp [off₃, show b - 1 = 0 by omega] at h3; omega
        exact Or.inr (Or.inr (Or.inl ⟨
          ⟨(x.1 - off₂ b k) / (b - 1), div_lt_mul_left (by simp only [off₃] at h3; omega)⟩,
          ⟨(x.1 - off₂ b k) % (b - 1), Nat.mod_lt _ hb1⟩,
          Fin.ext (by simp only [vDStar]; rw [add_assoc, div_add_mod_mul]; omega)⟩))
      · by_cases h4 : x.1 < off₄ b n k
        · have hb1 : 0 < b - 1 := by by_contra; simp [off₄, show b - 1 = 0 by omega] at h4; omega
          have hd1 : x.1 - off₃ b k < (k * (b - 1)) * ffWD b n k := by
            simp only [off₄] at h4; omega
          let idx := (x.1 - off₃ b k) / ffWD b n k
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨
            ⟨idx / (b - 1), div_lt_mul_left (div_lt_mul_left hd1)⟩,
            ⟨idx % (b - 1), Nat.mod_lt _ hb1⟩,
            ⟨(x.1 - off₃ b k) % ffWD b n k, Nat.mod_lt _ (by simp [ffWD])⟩, Fin.ext (by
              simp only [vDLeaf]; rw [div_add_mod_mul idx _, add_assoc, div_add_mod_mul]; omega)⟩)))
        · by_cases h5 : x.1 < off₅ b n k
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
              ⟨x.1 - off₄ b n k, by simp only [off₅] at h5; omega⟩,
              Fin.ext (by simp [vDFinal]; omega)⟩))))
          · by_cases h6 : x.1 < off₆ b n k
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
                ⟨(x.1 - off₅ b n k) / ffWD b n k,
                  div_lt_mul_left (by simp only [off₆] at h6; omega)⟩,
                ⟨(x.1 - off₅ b n k) % ffWD b n k, Nat.mod_lt _ (by simp [ffWD])⟩,
                Fin.ext (by simp only [vDFinalLeaf]; rw [add_assoc, div_add_mod_mul]; omega)⟩)))))
            · by_cases h7 : x.1 < off₇ b n k
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
                  ⟨x.1 - off₆ b n k, by simp only [off₇] at h7; omega⟩,
                  Fin.ext (by simp [vOrig]; omega)⟩))))))
              · by_cases h8 : x.1 < off₈ b n k
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨
                    ⟨(x.1 - off₇ b n k) / ffWV b n k,
                      div_lt_mul_left (by simp only [off₈] at h8; omega)⟩,
                    ⟨(x.1 - off₇ b n k) % ffWV b n k, Nat.mod_lt _ (by simp [ffWV])⟩, Fin.ext (by
                      simp only [vOrigLeaf]; rw [add_assoc, div_add_mod_mul]; omega)⟩)))))))
                · have hn : 0 < n := by
                    by_contra; have heq : n = 0 := by omega
                    exact h8 (by simpa only [ffVerts, heq, mul_zero, add_zero] using hx)
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨
                    ⟨(x.1 - off₈ b n k) / n, div_lt_mul_left (by simp only [ffVerts] at hx; omega)⟩,
                    ⟨(x.1 - off₈ b n k) % n, Nat.mod_lt _ hn⟩,
                    Fin.ext (by simp only [vPair]; rw [add_assoc, div_add_mod_mul]; omega)⟩)))))))

/-! ### 3. Forward and Backward Adjacency Characterizations -/

private lemma adj_of_dir {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {x y : Fin (ffVerts b I.1.1 I.2)}
    (h : dirAdjNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 y.1 = true) :
    (gadgetGraph b I hk).Adj x y := by
  change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 y.1 = true
  rw [adjBoolNat, Bool.or_eq_true]; exact Or.inl h

private lemma dirAdjNat_clk_branch {b n k : ℕ} (adjBit : ℕ → ℕ → Bool) {x y : ℕ}
    (h1 : 1 ≤ x) (h2 : x < off₂ b k) :
    dirAdjNat b n k adjBit x y =
      ((decide (1 ≤ y) && decide (y < off₂ b k) && decide (y = x + ffM b k)) ||
      (decide (off₂ b k ≤ y) && decide (y < off₃ b k) &&
        decide ((y - off₂ b k) / (b - 1) = (x - 1) / ffM b k + 1)) ||
      (decide (2 ≤ k) && decide ((x - 1) / ffM b k = k - 2) &&
        decide (off₆ b n k ≤ y) && decide (y < off₇ b n k)) ||
      (decide ((x - 1) / ffM b k = k - 1) &&
        decide (off₄ b n k ≤ y) && decide (y < off₅ b n k)) ||
      (decide ((x - 1) / ffM b k = k - 1) &&
        decide (off₈ b n k ≤ y) && decide (y < ffVerts b n k) &&
        !(decide ((y - off₈ b n k) / n < (y - off₈ b n k) % n) &&
          !(adjBit ((y - off₈ b n k) / n) ((y - off₈ b n k) % n))))) := by
  rw [dirAdjNat]; split_ifs <;> first | rfl | omega

/-- Adjacency between `vU0` and layer-0 clock vertices. -/
lemma adj_u0_clk {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    (j : Fin (ffM b I.2)) :
    (gadgetGraph b I hk).Adj (vU0 b I.1.1 I.2) (vClk b I.1.1 I.2 ⟨0, hk⟩ j) := by
  refine adj_of_dir ?_; have hb := vClk_bounds (n := I.1.1) ⟨0, hk⟩ j
  rw [dirAdjNat, vU0_val]
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; left; exact ⟨⟨hb.1, hb.2⟩, by simp [vClk, j.isLt]⟩

/-- Adjacency between consecutive clock layers along branch `j`. -/
lemma adj_clk_succ {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {t : ℕ} (ht : t + 1 < I.2) (j : Fin (ffM b I.2)) :
    (gadgetGraph b I hk).Adj (vClk b I.1.1 I.2 ⟨t, by omega⟩ j)
      (vClk b I.1.1 I.2 ⟨t + 1, ht⟩ j) := by
  refine adj_of_dir ?_; have hb1 := vClk_bounds (n := I.1.1) ⟨t, by omega⟩ j
  have hb2 := vClk_bounds (n := I.1.1) ⟨t + 1, ht⟩ j
  rw [dirAdjNat_clk_branch _ hb1.1 hb1.2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; left; left; left; exact ⟨⟨hb2.1, hb2.2⟩, by simp [vClk, Nat.add_one_mul]; omega⟩

/-- Adjacency between `vU0` and turn-0 intermediate star defender vertices. -/
lemma adj_u0_dStar {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2} (r : Fin (b - 1)) :
    (gadgetGraph b I hk).Adj (vU0 b I.1.1 I.2) (vDStar b I.1.1 I.2 ⟨0, hk⟩ r) := by
  refine adj_of_dir ?_; have hb := vDStar_bounds (n := I.1.1) ⟨0, hk⟩ r
  rw [dirAdjNat, vU0_val]
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  left; right; exact ⟨⟨hb.1, hb.2⟩, by simp [vDStar, r.isLt]⟩

/-- Adjacency between turn-`t` clock vertices and turn-`(t + 1)` intermediate star defenders. -/
lemma adj_clk_dStar {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {t : ℕ} (ht : t + 1 < I.2) (j : Fin (ffM b I.2)) (r : Fin (b - 1)) :
    (gadgetGraph b I hk).Adj (vClk b I.1.1 I.2 ⟨t, by omega⟩ j)
      (vDStar b I.1.1 I.2 ⟨t + 1, ht⟩ r) := by
  refine adj_of_dir ?_; have hb1 := vClk_bounds (n := I.1.1) ⟨t, by omega⟩ j
  have hb2 := vDStar_bounds (n := I.1.1) ⟨t + 1, ht⟩ r
  rw [dirAdjNat_clk_branch _ hb1.1 hb1.2, vClk_div, vDStar_div]; simp [hb2.1, hb2.2]

/-- Adjacency between intermediate star defenders and their heavy leaves. -/
lemma adj_dStar_dLeaf {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    (t : Fin I.2) (r : Fin (b - 1)) (l : Fin (ffWD b I.1.1 I.2)) :
    (gadgetGraph b I hk).Adj (vDStar b I.1.1 I.2 t r) (vDLeaf b I.1.1 I.2 t r l) := by
  refine adj_of_dir ?_; have := off_mono b I.1.1 I.2
  have hb1 := vDStar_bounds (n := I.1.1) t r; have hb2 := vDLeaf_bounds t r l
  rw [dirAdjNat]; split_ifs <;> try omega
  rw [vDLeaf_div, vDStar_sub]; simp [hb2.1, hb2.2]

/-- Adjacency between last-layer clock vertices and final-turn defender vertices. -/
lemma adj_clk_dFinal {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    (j : Fin (ffM b I.2)) (r : Fin b) :
    (gadgetGraph b I hk).Adj (vClk b I.1.1 I.2 ⟨I.2 - 1, by omega⟩ j)
      (vDFinal b I.1.1 I.2 r) := by
  refine adj_of_dir ?_; have hb1 := vClk_bounds (n := I.1.1) ⟨I.2 - 1, by omega⟩ j
  have hb2 := vDFinal_bounds (n := I.1.1) (k := I.2) r
  rw [dirAdjNat_clk_branch _ hb1.1 hb1.2, vClk_div]; simp [hb2.1, hb2.2]

/-- Adjacency between final-turn defenders and their heavy leaves. -/
lemma adj_dFinal_dFinalLeaf {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    (r : Fin b) (l : Fin (ffWD b I.1.1 I.2)) :
    (gadgetGraph b I hk).Adj (vDFinal b I.1.1 I.2 r) (vDFinalLeaf b I.1.1 I.2 r l) := by
  refine adj_of_dir ?_; have := off_mono b I.1.1 I.2
  have hb1 := vDFinal_bounds (n := I.1.1) (k := I.2) r; have hb2 := vDFinalLeaf_bounds r l
  rw [dirAdjNat]; split_ifs <;> try omega
  rw [vDFinalLeaf_div, vDFinal_sub]; simp [hb2.1, hb2.2]

/-- Adjacency from `vU0` to original vertices when `k = 1`. -/
lemma adj_u0_orig_of_eq_one {b : ℕ} {I : IndependentSetInstance} (hk1 : I.2 = 1)
    (v : Fin I.1.1) :
    (gadgetGraph b I (by omega)).Adj (vU0 b I.1.1 I.2) (vOrig b I.1.1 I.2 v) := by
  refine adj_of_dir ?_; have hb := vOrig_bounds (b := b) (k := I.2) v
  rw [dirAdjNat, vU0_val]
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  right; exact ⟨⟨hk1, hb.1⟩, hb.2⟩

/-- Adjacency from clock layer `k - 2` to original vertices when `2 ≤ k`. -/
lemma adj_clk_orig_of_two_le {b : ℕ} {I : IndependentSetInstance} (hk2 : 2 ≤ I.2)
    (j : Fin (ffM b I.2)) (v : Fin I.1.1) :
    (gadgetGraph b I (by omega)).Adj (vClk b I.1.1 I.2 ⟨I.2 - 2, by omega⟩ j)
      (vOrig b I.1.1 I.2 v) := by
  refine adj_of_dir ?_; have hb1 := vClk_bounds (n := I.1.1) ⟨I.2 - 2, by omega⟩ j
  have hb2 := vOrig_bounds (b := b) (k := I.2) v
  rw [dirAdjNat_clk_branch _ hb1.1 hb1.2, vClk_div]; simp [hk2, hb2.1, hb2.2]

/-- Adjacency between original vertices and their heavy leaves. -/
lemma adj_orig_origLeaf {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    (v : Fin I.1.1) (l : Fin (ffWV b I.1.1 I.2)) :
    (gadgetGraph b I hk).Adj (vOrig b I.1.1 I.2 v) (vOrigLeaf b I.1.1 I.2 v l) := by
  refine adj_of_dir ?_; have := off_mono b I.1.1 I.2
  have hb1 := vOrig_bounds (b := b) (k := I.2) v; have hb2 := vOrigLeaf_bounds v l
  rw [dirAdjNat]; split_ifs <;> try omega
  rw [vOrigLeaf_div, vOrig_sub]; simp [hb2.1, hb2.2]

/-- Adjacency between non-adjacent original vertices `u, v` (`u < v`) and `vPair u v`. -/
lemma adj_orig_pair {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {u v : Fin I.1.1} (huv : u.1 < v.1) (hnadj : ¬ I.1.2.Adj u v) (w : Fin I.1.1)
    (hw : w = u ∨ w = v) :
    (gadgetGraph b I hk).Adj (vOrig b I.1.1 I.2 w) (vPair b I.1.1 I.2 u v) := by
  refine adj_of_dir ?_; have := off_mono b I.1.1 I.2
  have hb1 := vOrig_bounds (b := b) (k := I.2) w
  have hb2 := vPair_bounds (b := b) (k := I.2) u v
  have hdm := vPair_div_mod (b := b) (k := I.2) u v
  rw [dirAdjNat]; split_ifs <;> try omega
  rw [hdm.1, hdm.2, vOrig_sub]
  have hgb : finGraphAdjBit I.1 u.1 v.1 = false := by
    classical
    change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = false
    rw [getD_encodeFinGraph_eq]; exact decide_eq_false hnadj
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  right; refine ⟨⟨⟨⟨hb2.1, hb2.2⟩, huv⟩, hgb⟩, ?_⟩; rcases hw with rfl | rfl <;> simp

/-- Adjacency between last-layer clock vertices and non-active pair vertices. -/
lemma adj_clk_pair {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    (j : Fin (ffM b I.2)) {u v : Fin I.1.1} (hnot : ¬ (u.1 < v.1 ∧ ¬ I.1.2.Adj u v)) :
    (gadgetGraph b I hk).Adj (vClk b I.1.1 I.2 ⟨I.2 - 1, by omega⟩ j)
      (vPair b I.1.1 I.2 u v) := by
  refine adj_of_dir ?_; have hb1 := vClk_bounds (n := I.1.1) ⟨I.2 - 1, by omega⟩ j
  have hb2 := vPair_bounds (b := b) (k := I.2) u v
  have hdm := vPair_div_mod (b := b) (k := I.2) u v
  rw [dirAdjNat_clk_branch _ hb1.1 hb1.2, vClk_div, hdm.1, hdm.2]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  right; refine ⟨⟨⟨trivial, hb2.1⟩, hb2.2⟩, ?_⟩
  rcases le_or_gt v.1 u.1 with hvu | huv
  · exact Or.inl (Nat.not_lt.mpr hvu)
  · right
    classical
    have hadj_uv : I.1.2.Adj u v := by_contra fun h ↦ hnot ⟨huv, h⟩
    have hgb : finGraphAdjBit I.1 u.1 v.1 = true := by
      change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true
      rw [getD_encodeFinGraph_eq]; simp [hadj_uv]
    simp [hgb]

/-- Burning turn lower bound given by BFS layer depth `vLevelNat`. -/
lemma mem_burntSeq_vLevelNat_le {b : ℕ} {I : IndependentSetInstance} (hk : 1 ≤ I.2)
    (pos : ℕ → Fin b → Fin (ffVerts b I.1.1 I.2)) {s : ℕ} {x : Fin (ffVerts b I.1.1 I.2)}
    (hx : x ∈ SimpleGraph.burntSeq (gadgetGraph b I hk)
      (fireSet (fun v : Fin (ffVerts b I.1.1 I.2) ↦ decide (v.1 = 0))) pos s) :
    vLevelNat b I.1.1 I.2 x.1 ≤ s := by
  induction s generalizing x with
  | zero =>
    rw [SimpleGraph.burntSeq_zero, mem_fireSet_iff, decide_eq_true_eq] at hx
    rw [hx, vLevelNat_zero]
  | succ s ih =>
    rw [SimpleGraph.burntSeq_succ] at hx
    rcases hx with hx | ⟨⟨u, hu, hadj⟩, _⟩
    · exact (ih hx).trans (Nat.le_succ s)
    · change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) u.1 x.1 = true at hadj
      rw [adjBoolNat, Bool.or_eq_true] at hadj; have hlu := ih hu
      rcases hadj with h | h <;> have hl := dirAdjNat_vLevel hk (finGraphAdjBit I.1) h <;> omega

private lemma dirAdjNat_leaf_false {b n k : ℕ} (adjBit : ℕ → ℕ → Bool) {x y : ℕ}
    (hx : (off₃ b k ≤ x ∧ x < off₄ b n k) ∨ (off₅ b n k ≤ x ∧ x < off₆ b n k) ∨
      off₇ b n k ≤ x) :
    dirAdjNat b n k adjBit x y = false := by
  have := off_mono b n k; rw [dirAdjNat]; split_ifs <;> first | rfl | omega

private lemma dirAdjNat_cases_ge_off3 {b n k : ℕ} {adjBit : ℕ → ℕ → Bool} {x y : ℕ}
    (hy3 : off₃ b k ≤ y) (h : dirAdjNat b n k adjBit x y = true) :
    (off₂ b k ≤ x ∧ x < off₃ b k ∧ off₃ b k ≤ y ∧ y < off₄ b n k ∧
      (y - off₃ b k) / ffWD b n k = x - off₂ b k) ∨
    (off₄ b n k ≤ x ∧ x < off₅ b n k ∧ off₅ b n k ≤ y ∧ y < off₆ b n k ∧
      (y - off₅ b n k) / ffWD b n k = x - off₄ b n k) ∨
    (off₆ b n k ≤ x ∧ x < off₇ b n k ∧
      ((off₇ b n k ≤ y ∧ y < off₈ b n k ∧ (y - off₇ b n k) / ffWV b n k = x - off₆ b n k) ∨
       (off₈ b n k ≤ y ∧ y < ffVerts b n k ∧
         (y - off₈ b n k) / n < (y - off₈ b n k) % n ∧
         adjBit ((y - off₈ b n k) / n) ((y - off₈ b n k) % n) = false ∧
         (x - off₆ b n k = (y - off₈ b n k) / n ∨
           x - off₆ b n k = (y - off₈ b n k) % n)))) ∨
    (x < off₂ b k ∧
      ((off₄ b n k ≤ y ∧ y < off₅ b n k) ∨ (off₆ b n k ≤ y ∧ y < off₇ b n k) ∨
       (off₈ b n k ≤ y ∧ y < ffVerts b n k ∧
         ¬ ((y - off₈ b n k) / n < (y - off₈ b n k) % n ∧
           adjBit ((y - off₈ b n k) / n) ((y - off₈ b n k) % n) = false)))) := by
  have hm := off_mono b n k; dsimp only [dirAdjNat] at h
  split_ifs at h with hx0 hx2 hx3 hx4 hx5 hx6 hx7
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨⟨_, hy2⟩, _⟩ | ⟨⟨_, hy3'⟩, _⟩) | ⟨⟨_, hy6⟩, hy7⟩
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl ⟨hy6, hy7⟩)⟩))
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨⟨_, hy2⟩, _⟩ | ⟨⟨_, hy3'⟩, _⟩) | ⟨⟨_, hy6⟩, hy7⟩) | ⟨⟨_, hy4⟩, hy5⟩) |
        ⟨⟨⟨_, hy8⟩, hyV⟩, hnot⟩
    · omega
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨hx2, Or.inr (Or.inl ⟨hy6, hy7⟩)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx2, Or.inl ⟨hy4, hy5⟩⟩))
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false'] at hnot
      exact Or.inr (Or.inr (Or.inr ⟨hx2, Or.inr (Or.inr ⟨hy8, hyV, fun ⟨hlt, hadj⟩ ↦ by
        rcases hnot with h1 | h2 <;> simp_all⟩)⟩))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl ⟨by omega, hx3, h.1.1, h.1.2, h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr (Or.inl ⟨by omega, hx5, h.1.1, h.1.2, h.2⟩)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨hy7, hy8⟩, hdiv⟩ | ⟨⟨⟨⟨hy8, hyV⟩, hlt⟩, hadj⟩, hu | hv⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hx7, Or.inl ⟨hy7, hy8, hdiv⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hx7, Or.inr ⟨hy8, hyV, hlt, hadj, Or.inl hu⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hx7, Or.inr ⟨hy8, hyV, hlt, hadj, Or.inr hv⟩⟩))

/-- Unique neighbor characterization for intermediate defender leaves `vDLeaf`. -/
lemma adj_dLeaf_eq {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {t : Fin I.2} {r : Fin (b - 1)} {l : Fin (ffWD b I.1.1 I.2)}
    {x : Fin (ffVerts b I.1.1 I.2)}
    (h : (gadgetGraph b I hk).Adj x (vDLeaf b I.1.1 I.2 t r l)) :
    x = vDStar b I.1.1 I.2 t r := by
  change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 _ = true at h
  have hy := vDLeaf_bounds t r l; rcases off_mono b I.1.1 I.2 with ⟨_, _, _, _, _, _, _, _⟩
  rw [adjBoolNat, dirAdjNat_leaf_false (x := (vDLeaf b I.1.1 I.2 t r l).1) _ (Or.inl hy),
    Bool.or_false] at h
  rcases dirAdjNat_cases_ge_off3 hy.1 h with h1 | h2 | h3 | ⟨_, h4⟩
  · rw [vDLeaf_div] at h1; exact Fin.ext (by simp [vDStar]; omega)
  · omega
  · rcases h3 with ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;> omega
  · rcases h4 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Unique neighbor characterization for final defender leaves `vDFinalLeaf`. -/
lemma adj_dFinalLeaf_eq {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {r : Fin b} {l : Fin (ffWD b I.1.1 I.2)} {x : Fin (ffVerts b I.1.1 I.2)}
    (h : (gadgetGraph b I hk).Adj x (vDFinalLeaf b I.1.1 I.2 r l)) :
    x = vDFinal b I.1.1 I.2 r := by
  change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 _ = true at h
  have hy := vDFinalLeaf_bounds r l; rcases off_mono b I.1.1 I.2 with ⟨_, _, _, _, _, _, _, _⟩
  rw [adjBoolNat, dirAdjNat_leaf_false (x := (vDFinalLeaf b I.1.1 I.2 r l).1) _
    (Or.inr (Or.inl hy)), Bool.or_false] at h
  rcases dirAdjNat_cases_ge_off3 (by omega) h with h1 | h2 | h3 | ⟨_, h4⟩
  · omega
  · rw [vDFinalLeaf_div] at h2; exact Fin.ext (by simp [vDFinal]; omega)
  · rcases h3 with ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;> omega
  · rcases h4 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Unique neighbor characterization for original-vertex leaves `vOrigLeaf`. -/
lemma adj_origLeaf_eq {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {v : Fin I.1.1} {l : Fin (ffWV b I.1.1 I.2)} {x : Fin (ffVerts b I.1.1 I.2)}
    (h : (gadgetGraph b I hk).Adj x (vOrigLeaf b I.1.1 I.2 v l)) :
    x = vOrig b I.1.1 I.2 v := by
  change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 _ = true at h
  have hy := vOrigLeaf_bounds v l; rcases off_mono b I.1.1 I.2 with ⟨_, _, _, _, _, _, _, _⟩
  rw [adjBoolNat, dirAdjNat_leaf_false (x := (vOrigLeaf b I.1.1 I.2 v l).1) _
    (Or.inr (Or.inr hy.1)), Bool.or_false] at h
  rcases dirAdjNat_cases_ge_off3 (by omega) h with h1 | h2 | h3 | ⟨_, h4⟩
  · omega
  · omega
  · rcases h3 with ⟨_, _, ⟨_, _, hdiv⟩ | ⟨_, _, _⟩⟩
    · rw [vOrigLeaf_div] at hdiv; exact Fin.ext (by simp [vOrig]; omega)
    · omega
  · rcases h4 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Neighbor characterization for non-edge pair vertices `vPair u v`. -/
lemma adj_pair_eq_of_nadj {b : ℕ} {I : IndependentSetInstance} {hk : 1 ≤ I.2}
    {u v : Fin I.1.1} (huv : u.1 < v.1) (hnadj : ¬ I.1.2.Adj u v)
    {x : Fin (ffVerts b I.1.1 I.2)}
    (h : (gadgetGraph b I hk).Adj x (vPair b I.1.1 I.2 u v)) :
    x = vOrig b I.1.1 I.2 u ∨ x = vOrig b I.1.1 I.2 v := by
  change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 _ = true at h
  have hy := vPair_bounds (b := b) (k := I.2) u v
  have hdm := vPair_div_mod (b := b) (k := I.2) u v
  rcases off_mono b I.1.1 I.2 with ⟨_, _, _, _, _, _, _, _⟩
  rw [adjBoolNat, dirAdjNat_leaf_false (x := (vPair b I.1.1 I.2 u v).1) _
    (Or.inr (Or.inr (by omega))), Bool.or_false] at h
  have hgb : finGraphAdjBit I.1 u.1 v.1 = false := by
    classical
    change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = false
    rw [getD_encodeFinGraph_eq]; exact decide_eq_false hnadj
  rcases dirAdjNat_cases_ge_off3 (by omega) h with h1 | h2 | h3 | ⟨_, h4⟩
  · omega
  · omega
  · rcases h3 with ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _, _, hu | hv⟩⟩
    · omega
    · rw [hdm.1] at hu; exact Or.inl (Fin.ext (by simp [vOrig]; omega))
    · rw [hdm.2] at hv; exact Or.inr (Fin.ext (by simp [vOrig]; omega))
  · rcases h4 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, hnot⟩
    · omega
    · omega
    · exfalso; apply hnot; rw [hdm.1, hdm.2]; exact ⟨huv, hgb⟩

/-- Simplification of `independentSetToFirefighterBipartite` when `I.2 = 0`. -/
lemma independentSetToFirefighterBipartite_of_zero (b : ℕ)
    {I : IndependentSetInstance} (h0 : I.2 = 0) :
    independentSetToFirefighterBipartite b I =
      ⟨⟨2, SimpleGraph.pathGraph 2⟩, fun v ↦ decide (v.1 = 0), 1⟩ := by
  rw [independentSetToFirefighterBipartite]; split_ifs; rfl

/-- Simplification of `independentSetToFirefighterBipartite` when `I.2 ≠ 0` and `I.1.1 < I.2`. -/
lemma independentSetToFirefighterBipartite_of_lt (b : ℕ)
    {I : IndependentSetInstance} (h0 : I.2 ≠ 0) (hlt : I.1.1 < I.2) :
    independentSetToFirefighterBipartite b I =
      ⟨⟨2, SimpleGraph.pathGraph 2⟩, fun v ↦ decide (v.1 = 0), 2⟩ := by
  rw [independentSetToFirefighterBipartite]; split_ifs <;> first | rfl | contradiction

/-- Simplification of `independentSetToFirefighterBipartite` in the main gadget branch. -/
lemma independentSetToFirefighterBipartite_eq_gadget (b : ℕ)
    {I : IndependentSetInstance} (h0 : I.2 ≠ 0) (hlt : ¬ I.1.1 < I.2) :
    independentSetToFirefighterBipartite b I =
      ⟨⟨ffVerts b I.1.1 I.2, gadgetGraph b I (Nat.pos_of_ne_zero h0)⟩,
        fun v ↦ decide (v.1 = 0), ffTarget b I.1.1 I.2⟩ := by
  rw [independentSetToFirefighterBipartite, dite_eq_right_of_eq_false (eq_false h0),
    dite_eq_right_of_eq_false (eq_false hlt)]

end BipartiteGadget

/-! ### 4. Structural Invariants: Bipartiteness, Connectivity, Singleton Fire -/

/-- Every graph produced by `independentSetToFirefighterBipartite b I` is bipartite. -/
theorem independentSetToFirefighterBipartite_isBipartite (b : ℕ) (I : IndependentSetInstance) :
    (independentSetToFirefighterBipartite b I).graph.2.IsBipartite := by
  by_cases h0 : I.2 = 0
  · rw [independentSetToFirefighterBipartite_of_zero b h0]
    exact SimpleGraph.IsBipartite.pathGraph 2
  · by_cases hlt : I.1.1 < I.2
    · rw [independentSetToFirefighterBipartite_of_lt b h0 hlt]
      exact SimpleGraph.IsBipartite.pathGraph 2
    · rw [independentSetToFirefighterBipartite_eq_gadget b h0 hlt]
      have hk : 1 ≤ I.2 := Nat.pos_of_ne_zero h0
      refine ⟨SimpleGraph.Coloring.mk
        (fun x ↦ ⟨vLevelNat b I.1.1 I.2 x.1 % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
      intro x y hadj heq
      change adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) x.1 y.1 = true at hadj
      rw [adjBoolNat, Bool.or_eq_true] at hadj
      have hmod := congrArg Fin.val heq; dsimp only at hmod
      rcases hadj with h | h <;> have hl := dirAdjNat_vLevel hk (finGraphAdjBit I.1) h <;> omega

private lemma gadgetGraph_reachable_u0 {b : ℕ} {I : IndependentSetInstance}
    (hk : 1 ≤ I.2) (x : Fin (ffVerts b I.1.1 I.2)) :
    (gadgetGraph b I hk).Reachable (vU0 b I.1.1 I.2) x := by
  let G := gadgetGraph b I hk; let jz : Fin (ffM b I.2) := ⟨0, by simp [ffM]⟩
  have hclk : ∀ (t : Fin I.2) (j : Fin (ffM b I.2)),
      G.Reachable (vU0 b I.1.1 I.2) (vClk b I.1.1 I.2 t j) := by
    rintro ⟨t, ht⟩ j; induction t with
    | zero => exact (adj_u0_clk j).reachable
    | succ t ih => exact (ih (by omega)).trans (adj_clk_succ ht j).reachable
  have horig : ∀ v : Fin I.1.1, G.Reachable (vU0 b I.1.1 I.2) (vOrig b I.1.1 I.2 v) := fun v ↦ by
    rcases Nat.eq_or_lt_of_le hk with h1 | h2
    · exact (adj_u0_orig_of_eq_one h1.symm v).reachable
    · exact (hclk ⟨I.2 - 2, by omega⟩ jz).trans (adj_clk_orig_of_two_le h2 jz v).reachable
  have hdstar : ∀ t r, G.Reachable (vU0 b I.1.1 I.2) (vDStar b I.1.1 I.2 t r) := by
    rintro ⟨_ | t, ht⟩ r
    · exact (adj_u0_dStar r).reachable
    · exact (hclk ⟨t, by omega⟩ jz).trans (adj_clk_dStar ht jz r).reachable
  rcases vertex_cases x with rfl | ⟨t, j, rfl⟩ | ⟨t, r, rfl⟩ | ⟨t, r, l, rfl⟩ |
      ⟨r, rfl⟩ | ⟨r, l, rfl⟩ | ⟨v, rfl⟩ | ⟨v, l, rfl⟩ | ⟨u, v, rfl⟩
  · exact SimpleGraph.Reachable.refl _
  · exact hclk t j
  · exact hdstar t r
  · exact (hdstar t r).trans (adj_dStar_dLeaf t r l).reachable
  · exact (hclk ⟨I.2 - 1, by omega⟩ jz).trans (adj_clk_dFinal jz r).reachable
  · exact ((hclk ⟨I.2 - 1, by omega⟩ jz).trans (adj_clk_dFinal jz r).reachable).trans
      (adj_dFinal_dFinalLeaf r l).reachable
  · exact horig v
  · exact (horig v).trans (adj_orig_origLeaf v l).reachable
  · by_cases hp : u.1 < v.1 ∧ ¬ I.1.2.Adj u v
    · exact (horig u).trans (adj_orig_pair hp.1 hp.2 u (Or.inl rfl)).reachable
    · exact (hclk ⟨I.2 - 1, by omega⟩ jz).trans (adj_clk_pair jz hp).reachable

/-- Every graph produced by `independentSetToFirefighterBipartite b I` is connected. -/
theorem independentSetToFirefighterBipartite_connected (b : ℕ) (I : IndependentSetInstance) :
    (independentSetToFirefighterBipartite b I).graph.2.Connected := by
  by_cases h0 : I.2 = 0
  · rw [independentSetToFirefighterBipartite_of_zero b h0]
    exact SimpleGraph.connected_pathGraph_add_one 1
  · by_cases hlt : I.1.1 < I.2
    · rw [independentSetToFirefighterBipartite_of_lt b h0 hlt]
      exact SimpleGraph.connected_pathGraph_add_one 1
    · rw [independentSetToFirefighterBipartite_eq_gadget b h0 hlt]
      have hk : 1 ≤ I.2 := Nat.pos_of_ne_zero h0
      have : Nonempty (Fin (ffVerts b I.1.1 I.2)) := ⟨vU0 b I.1.1 I.2⟩
      exact ⟨fun x y ↦ (gadgetGraph_reachable_u0 hk x).symm.trans (gadgetGraph_reachable_u0 hk y)⟩

/-- Every instance produced by `independentSetToFirefighterBipartite b I` has a singleton initial
fire (`|(fireSet initFire)| = 1`). -/
theorem independentSetToFirefighterBipartite_ncard_fireSet (b : ℕ) (I : IndependentSetInstance) :
    (fireSet (independentSetToFirefighterBipartite b I).initFire).ncard = 1 := by
  have hsingle : ∀ {m : ℕ} (_ : 0 < m),
      (fireSet (fun v : Fin m ↦ decide (v.1 = 0))).ncard = 1 := fun {m} hm ↦ by
    rw [show fireSet (fun v : Fin m ↦ decide (v.1 = 0)) = {⟨0, hm⟩} by
      ext v; simp [mem_fireSet_iff, Fin.ext_iff], Set.ncard_singleton]
  by_cases h0 : I.2 = 0
  · rw [independentSetToFirefighterBipartite_of_zero b h0]; exact hsingle (by decide)
  · by_cases hlt : I.1.1 < I.2
    · rw [independentSetToFirefighterBipartite_of_lt b h0 hlt]; exact hsingle (by decide)
    · rw [independentSetToFirefighterBipartite_eq_gadget b h0 hlt]
      rcases off_mono b I.1.1 I.2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hpos : 0 < ffVerts b I.1.1 I.2 := by omega
      exact hsingle hpos

end Computability
