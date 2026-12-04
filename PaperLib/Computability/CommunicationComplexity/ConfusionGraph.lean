/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ZMod.Basic

/-!
# Three-Party Promise Confusion Graphs and Zero-Error Coloring Bounds

This module develops the promise confusion graph for three-party simultaneous-message
communication protocols with a referee and proves vertex-coloring and clique lower bounds on
zero-error message alphabet sizes:

1. **Three-party promise confusion graph (`CommunicationComplexity.promiseConfusionGraph`)**:
   given a three-party target function $f : X_0 \times X_1 \times X_2 \to Y$, a promise predicate
   $P : X_0 \times X_1 \times X_2 \to \mathrm{Prop}$, and Player $2$'s message function
   $\beta : X_2 \to L$, two distinct inputs $y_1 \ne y_2$ in $X_1$ are adjacent iff there exist
   $x_0 \in X_0$ and $z_1, z_2 \in X_2$ satisfying $P(x_0, y_1, z_1)$, $P(x_0, y_2, z_2)$,
   $\beta(z_1) = \beta(z_2)$, and $f(x_0, y_1, z_1) \ne f(x_0, y_2, z_2)$.
2. **Zero-error protocol coloring and clique lower bounds
   (`CommunicationComplexity.coloringOfZeroError`)**:
   any zero-error simultaneous-message protocol $(\alpha, \beta, \mathrm{dec})$ satisfying
   $\mathrm{dec}(x_0, \alpha(x_1), \beta(x_2)) = f(x_0, x_1, x_2)$ on $P$ induces a proper
   $L_1$-coloring of `promiseConfusionGraph f P β`, forcing $|S| \le |L_1|$ for every clique $S$
   and $3 \le |L_1|$ whenever `promiseConfusionGraph f P β` contains a triangle.
3. **Concrete ternary examples**:
   an explicit ternary promise instance on $\mathbb{Z}/3\mathbb{Z}$ whose confusion graph contains
   a triangle, and an explicit injective-message ternary promise instance whose confusion graph is
   edgeless (`⊥`).

## Main definitions

* `CommunicationComplexity.promiseConfusionGraph`: three-party promise confusion graph on
  Player 1's input type `X₁`.
* `CommunicationComplexity.coloringOfZeroError`: proper `L₁`-coloring of
  `promiseConfusionGraph f P β` induced by a zero-error simultaneous-message protocol
  `(α, β, dec)`.

## Main results

* `CommunicationComplexity.promiseConfusionGraph_def`,
  `CommunicationComplexity.promiseConfusionGraph_adj`,
  `CommunicationComplexity.promiseConfusionGraph_eq_bot_iff`: definitional, adjacency, and
  edgelessness characterizations of `promiseConfusionGraph`.
* `CommunicationComplexity.coloringOfZeroError_def`,
  `CommunicationComplexity.coloringOfZeroError_apply`: definitional and pointwise evaluation
  identities for `coloringOfZeroError`.
* `CommunicationComplexity.card_le_of_clique_promiseConfusionGraph`,
  `CommunicationComplexity.three_le_card_of_triangle_promiseConfusionGraph`: clique and triangle
  lower bounds on Player 1's message alphabet cardinality `Fintype.card L₁`.
* `CommunicationComplexity.exists_triangle_promiseConfusionGraph_zmod_three`,
  `CommunicationComplexity.exists_edgeless_promiseConfusionGraph_zmod_three`: ternary `ZMod 3`
  instances exhibiting a triangle and an edgeless (`⊥`) confusion graph.

## References

* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory **2**
  (1956), no. 3, 8–19.
* A. C.-C. Yao, *Some complexity questions related to distributive computing (preliminary
  report)*, Proc. 11th Annu. ACM Symp. Theory Comput. (STOC '79), ACM, 1979, pp. 209–213,
  doi:10.1145/800135.804414.
* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, Cambridge,
  1997.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.
* [R. Diestel, *Graph Theory*][diestel2025], 6th ed., GTM **173**, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.

## Tags

communication complexity, promise confusion graph, zero-error protocol, graph coloring, clique bound
-/

public section

namespace CommunicationComplexity

/-! ### 1. Three-Party Promise Confusion Graph -/

section ConfusionGraph

/-- Three-party promise confusion graph on Player 1's input space `X₁`: two distinct inputs
`y₁ ≠ y₂` are adjacent iff there exist `x₀ : X₀` and `z₁, z₂ : X₂` satisfying the promise
`P x₀ y₁ z₁` and `P x₀ y₂ z₂`, identical Player 2 messages `β z₁ = β z₂`, and distinct outputs
`f x₀ y₁ z₁ ≠ f x₀ y₂ z₂`. -/
@[expose]
def promiseConfusionGraph {X₀ X₁ X₂ Y L : Type*}
    (f : X₀ → X₁ → X₂ → Y) (P : X₀ → X₁ → X₂ → Prop) (β : X₂ → L) :
    SimpleGraph X₁ where
  Adj y₁ y₂ :=
    y₁ ≠ y₂ ∧ ∃ x₀ z₁ z₂,
      P x₀ y₁ z₁ ∧ P x₀ y₂ z₂ ∧ β z₁ = β z₂ ∧ f x₀ y₁ z₁ ≠ f x₀ y₂ z₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨x₀, z₁, z₂, hp1, hp2, hβ, hf⟩ := h.2
    ⟨x₀, z₂, z₁, hp2, hp1, hβ.symm, hf.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `CommunicationComplexity.promiseConfusionGraph`. -/
lemma promiseConfusionGraph_def {X₀ X₁ X₂ Y L : Type*}
    (f : X₀ → X₁ → X₂ → Y) (P : X₀ → X₁ → X₂ → Prop) (β : X₂ → L) :
    promiseConfusionGraph f P β =
      { Adj := fun y₁ y₂ ↦
          y₁ ≠ y₂ ∧ ∃ x₀ z₁ z₂,
            P x₀ y₁ z₁ ∧ P x₀ y₂ z₂ ∧ β z₁ = β z₂ ∧ f x₀ y₁ z₁ ≠ f x₀ y₂ z₂
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨x₀, z₁, z₂, hp1, hp2, hβ, hf⟩ := h.2
          ⟨x₀, z₂, z₁, hp2, hp1, hβ.symm, hf.symm⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `CommunicationComplexity.promiseConfusionGraph`. -/
@[simp, grind =]
theorem promiseConfusionGraph_adj {X₀ X₁ X₂ Y L : Type*}
    {f : X₀ → X₁ → X₂ → Y} {P : X₀ → X₁ → X₂ → Prop} {β : X₂ → L} {y₁ y₂ : X₁} :
    (promiseConfusionGraph f P β).Adj y₁ y₂ ↔
      y₁ ≠ y₂ ∧ ∃ x₀ z₁ z₂,
        P x₀ y₁ z₁ ∧ P x₀ y₂ z₂ ∧ β z₁ = β z₂ ∧ f x₀ y₁ z₁ ≠ f x₀ y₂ z₂ := Iff.rfl

/-- `promiseConfusionGraph f P β` is edgeless (`⊥`) iff distinct Player 1 inputs never yield
distinct outputs under the promise `P` for matching referee input `x₀` and Player 2 message. -/
theorem promiseConfusionGraph_eq_bot_iff {X₀ X₁ X₂ Y L : Type*}
    {f : X₀ → X₁ → X₂ → Y} {P : X₀ → X₁ → X₂ → Prop} {β : X₂ → L} :
    promiseConfusionGraph f P β = ⊥ ↔
      ∀ x₀ y₁ y₂ z₁ z₂, y₁ ≠ y₂ → P x₀ y₁ z₁ → P x₀ y₂ z₂ → β z₁ = β z₂ →
        f x₀ y₁ z₁ = f x₀ y₂ z₂ := by
  constructor
  · intro h x₀ y₁ y₂ z₁ z₂ hne hp1 hp2 hβ
    by_contra hf
    have hadj : (promiseConfusionGraph f P β).Adj y₁ y₂ :=
      ⟨hne, x₀, z₁, z₂, hp1, hp2, hβ, hf⟩
    rw [h, SimpleGraph.bot_adj] at hadj
    exact hadj
  · intro h
    ext y₁ y₂
    simp only [promiseConfusionGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hne ⟨x₀, z₁, z₂, hp1, hp2, hβ, hf⟩
    exact hf (h x₀ y₁ y₂ z₁ z₂ hne hp1 hp2 hβ)

/-! ### 2. Zero-Error Protocol Coloring and Clique Lower Bounds -/

/-- Any zero-error three-party simultaneous-message protocol `(α, β, dec)` for `f` under promise
`P` induces a proper `L₁`-coloring `α` of `promiseConfusionGraph f P β`. -/
@[expose]
def coloringOfZeroError {X₀ X₁ X₂ Y L₁ L₂ : Type*}
    (f : X₀ → X₁ → X₂ → Y) (P : X₀ → X₁ → X₂ → Prop)
    (α : X₁ → L₁) (β : X₂ → L₂) (dec : X₀ → L₁ → L₂ → Y)
    (hzero : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → dec x₀ (α x₁) (β x₂) = f x₀ x₁ x₂) :
    (promiseConfusionGraph f P β).Coloring L₁ :=
  SimpleGraph.Coloring.mk α fun {y₁ y₂} hadj hα ↦ by
    obtain ⟨_, x₀, z₁, z₂, hp1, hp2, hβ, hf⟩ := hadj
    exact hf (by rw [← hzero x₀ y₁ z₁ hp1, ← hzero x₀ y₂ z₂ hp2, hα, hβ])

/-- Definitional unfolding of `CommunicationComplexity.coloringOfZeroError`. -/
theorem coloringOfZeroError_def {X₀ X₁ X₂ Y L₁ L₂ : Type*}
    (f : X₀ → X₁ → X₂ → Y) (P : X₀ → X₁ → X₂ → Prop)
    (α : X₁ → L₁) (β : X₂ → L₂) (dec : X₀ → L₁ → L₂ → Y)
    (hzero : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → dec x₀ (α x₁) (β x₂) = f x₀ x₁ x₂) :
    coloringOfZeroError f P α β dec hzero =
      SimpleGraph.Coloring.mk α fun {y₁ y₂} hadj hα ↦ by
        obtain ⟨_, x₀, z₁, z₂, hp1, hp2, hβ, hf⟩ := hadj
        apply hf
        rw [← hzero x₀ y₁ z₁ hp1, ← hzero x₀ y₂ z₂ hp2, hα, hβ] := rfl

/-- Pointwise evaluation of `CommunicationComplexity.coloringOfZeroError`. -/
@[simp, grind =]
theorem coloringOfZeroError_apply {X₀ X₁ X₂ Y L₁ L₂ : Type*}
    (f : X₀ → X₁ → X₂ → Y) (P : X₀ → X₁ → X₂ → Prop)
    (α : X₁ → L₁) (β : X₂ → L₂) (dec : X₀ → L₁ → L₂ → Y)
    (hzero : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → dec x₀ (α x₁) (β x₂) = f x₀ x₁ x₂) (y : X₁) :
    coloringOfZeroError f P α β dec hzero y = α y := rfl

/-- Every clique `s` in `promiseConfusionGraph f P β` lower-bounds the size of Player 1's message
alphabet `L₁` in any zero-error protocol `(α, β, dec)` for `f` under promise `P`. -/
theorem card_le_of_clique_promiseConfusionGraph {X₀ X₁ X₂ Y L₁ L₂ : Type*} [Fintype L₁]
    {f : X₀ → X₁ → X₂ → Y} {P : X₀ → X₁ → X₂ → Prop}
    {α : X₁ → L₁} {β : X₂ → L₂} {dec : X₀ → L₁ → L₂ → Y}
    (hzero : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → dec x₀ (α x₁) (β x₂) = f x₀ x₁ x₂)
    {s : Finset X₁} (hs : (promiseConfusionGraph f P β).IsClique (s : Set X₁)) :
    s.card ≤ Fintype.card L₁ :=
  hs.card_le_of_coloring (coloringOfZeroError f P α β dec hzero)

/-- Any triangle (three pairwise distinct, mutually adjacent vertices) in
`promiseConfusionGraph f P β` forces at least `3` messages in Player 1's alphabet `L₁` for any
zero-error protocol `(α, β, dec)`. -/
theorem three_le_card_of_triangle_promiseConfusionGraph {X₀ X₁ X₂ Y L₁ L₂ : Type*}
    [Fintype L₁] {f : X₀ → X₁ → X₂ → Y} {P : X₀ → X₁ → X₂ → Prop}
    {α : X₁ → L₁} {β : X₂ → L₂} {dec : X₀ → L₁ → L₂ → Y}
    (hzero : ∀ x₀ x₁ x₂, P x₀ x₁ x₂ → dec x₀ (α x₁) (β x₂) = f x₀ x₁ x₂)
    {y₀ y₁ y₂ : X₁}
    (h01 : (promiseConfusionGraph f P β).Adj y₀ y₁)
    (h02 : (promiseConfusionGraph f P β).Adj y₀ y₂)
    (h12 : (promiseConfusionGraph f P β).Adj y₁ y₂) :
    3 ≤ Fintype.card L₁ := by
  classical
  let s : Finset X₁ := {y₀, y₁, y₂}
  have hclique : (promiseConfusionGraph f P β).IsClique (s : Set X₁) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hab
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hab
  have hle := card_le_of_clique_promiseConfusionGraph hzero hclique
  have hcard : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12.ne]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01.ne, h02.ne⟩
  exact hcard ▸ hle

end ConfusionGraph

/-! ### 3. Concrete Ternary Examples -/

section Examples

/-- On `ZMod 3`, the ternary promise problem with `f _ _ z = z`, promise
`P x₀ y z := (y + z = x₀)`, and message map `β z = z * z` induces a triangle on
`(0, 1, 2) : ZMod 3` in `promiseConfusionGraph f P β`. -/
theorem exists_triangle_promiseConfusionGraph_zmod_three :
    ∃ (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3)
      (P : ZMod 3 → ZMod 3 → ZMod 3 → Prop)
      (β : ZMod 3 → ZMod 3) (y₀ y₁ y₂ : ZMod 3),
      (promiseConfusionGraph f P β).Adj y₀ y₁ ∧
      (promiseConfusionGraph f P β).Adj y₀ y₂ ∧
      (promiseConfusionGraph f P β).Adj y₁ y₂ := by
  refine ⟨fun _ _ z ↦ z, fun x₀ y z ↦ y + z = x₀, fun z ↦ z * z, 0, 1, 2, ?_, ?_, ?_⟩
  · refine ⟨by decide, 2, 2, 1, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, 1, 1, 2, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, 0, 2, 1, by decide, by decide, by decide, by decide⟩

/-- On `ZMod 3`, when Player 2 transmits `z` injectively (`β = id`) under the zero-sum promise
`x₀ + y + z = 0`, Player 1's input `y = -x₀ - z` is uniquely determined by `(x₀, β z)`, so
`promiseConfusionGraph f P id` has no edges (`= ⊥`). -/
theorem exists_edgeless_promiseConfusionGraph_zmod_three :
    ∃ (f : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3)
      (P : ZMod 3 → ZMod 3 → ZMod 3 → Prop)
      (β : ZMod 3 → ZMod 3),
      (∃ x₀ y z, P x₀ y z) ∧ promiseConfusionGraph f P β = ⊥ := by
  refine ⟨fun x₀ y z ↦ x₀ * y * z, fun x₀ y z ↦ x₀ + y + z = 0, id, ⟨0, 0, 0, by decide⟩, ?_⟩
  rw [promiseConfusionGraph_eq_bot_iff]
  rintro x₀ y₁ y₂ z₁ z₂ hne hp1 hp2 rfl
  have h1 : y₁ = -(x₀ + z₁) := eq_neg_of_add_eq_zero_right (add_right_comm x₀ y₁ z₁ ▸ hp1)
  have h2 : y₂ = -(x₀ + z₁) := eq_neg_of_add_eq_zero_right (add_right_comm x₀ y₂ z₁ ▸ hp2)
  exact absurd (h1.trans h2.symm) hne

end Examples

end CommunicationComplexity
