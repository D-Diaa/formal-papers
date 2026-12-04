module

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import PaperLib.Computability.Circuit.Formula
public import PaperLib.Computability.Circuit.Monotone
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.Positivity

/-!
# Khrapchenko's Formula Size Lower Bound, Quadratic Ceiling, and Literal Terms

This module establishes Khrapchenko's classical lower bound on De Morgan Boolean formula leaf size
over `BooleanCircuit.Formula`, together with its quadratic ceiling, the sharp $n^2$ parity witness,
complementary literal intersection for $0$- and $1$-terms, and the threshold slice-complement
identity:

1. **Hypercube coordinate flips and boundary cut edges**: single-coordinate flips `flipCoord`,
   the unit Hamming-distance relation `HammingDistOne`, bipartite hypercube cut edges
   `cubeCutEdges A B`, and Khrapchenko's functional `khrapchenkoBound A B`.
2. **Khrapchenko's lower bound**: by structural induction on `φ : Formula α`, every pair of finite
   sets `A ⊆ φ⁻¹(false)` and `B ⊆ φ⁻¹(true)` satisfies
   `(cubeCutEdges A B).card ^ 2 ≤ A.card * B.card * φ.leafSize`, yielding
   `khrapchenkoBound A B ≤ (φ.leafSize : ℝ)` whenever `A` and `B` are nonempty.
3. **Quadratic ceiling and sharp parity witness**: for every `A, B : Finset (α → Bool)`,
   `khrapchenkoBound A B ≤ (Fintype.card α : ℝ) ^ 2`; for `parityFunc` on `α → Bool`, taking `A`
   and `B` to be the even- and odd-weight layers achieves equality and forces
   `(Fintype.card α) ^ 2 ≤ φ.leafSize` for every formula computing `parityFunc`.
4. **Literal terms and threshold slice complements**: consistent literal conjunctions `IsTerm`,
   existence of opposite-polarity shared literals between any $0$-term and $1$-term
   (`zero_term_and_one_term_share_literal`), and `thresholdFunc_comp_succAbove`.

## Main declarations

- `BooleanCircuit.flipCoord`, `BooleanCircuit.flipCoord_eq`, `BooleanCircuit.HammingDistOne`,
  `BooleanCircuit.hammingDistOne_iff_hammingDist_eq_one`, `BooleanCircuit.cubeCutEdges`,
  `BooleanCircuit.khrapchenkoBound`: hypercube coordinate flips bridged to
  `BooleanFunction.flipCoord`, unit-distance adjacency bridged to `hammingDist`, bipartite cut
  edges, and the Khrapchenko complexity measure.
- `BooleanCircuit.Formula.card_cubeCutEdges_sq_le_mul_leafSize`,
  `BooleanCircuit.khrapchenko_formula_leafSize_lower_bound`,
  `BooleanCircuit.khrapchenko_formula_gateSize_lower_bound`: Khrapchenko's De Morgan formula lower
  bound in natural-number and real division forms.
- `BooleanCircuit.card_cubeCutEdges_sq_le_mul_card_sq`, `BooleanCircuit.khrapchenkoBound_le_sq`,
  `BooleanCircuit.parityFunc`, `BooleanCircuit.card_parityFunc_eq_false`,
  `BooleanCircuit.card_parityFunc_eq_true`, `BooleanCircuit.card_cubeCutEdges_parity`,
  `BooleanCircuit.khrapchenkoBound_parity`, `BooleanCircuit.parity_formula_leafSize_lower_bound`:
  Khrapchenko's $n^2$ ceiling, exact parity layer and cut cardinalities, and sharp parity formula
  lower bound.
- `BooleanCircuit.Literal`, `BooleanCircuit.IsTerm`,
  `BooleanCircuit.zero_term_and_one_term_share_literal`,
  `BooleanCircuit.thresholdFunc_comp_succAbove`: literal term intersection and threshold slice
  complement identity.
-/

@[expose] public section

namespace BooleanCircuit

/-! ### Hypercube Coordinate Flips and Bipartite Cut Edges -/

section HypercubeCut

variable {α : Type*}

/-- Flips coordinate `i` of a Boolean assignment `x : α → Bool`, defined directly via
`BooleanFunction.flipCoord`. -/
def flipCoord [DecidableEq α] (x : α → Bool) (i : α) : α → Bool :=
  BooleanFunction.flipCoord i x

/-- Bridge relating `BooleanCircuit.flipCoord` to `BooleanFunction.flipCoord`. -/
lemma flipCoord_eq [DecidableEq α] (x : α → Bool) (i : α) :
    flipCoord x i = BooleanFunction.flipCoord i x := rfl

/-- Definitional unfolding of `flipCoord`. -/
lemma flipCoord_def [DecidableEq α] (x : α → Bool) (i : α) :
    flipCoord x i = Function.update x i !(x i) := rfl

/-- Evaluating `flipCoord x i` at coordinate `i` negates `x i`. -/
@[simp, grind =] lemma flipCoord_self [DecidableEq α] (x : α → Bool) (i : α) :
    flipCoord x i i = !(x i) := by simp [flipCoord]

/-- Evaluating `flipCoord x i` at any coordinate `j ≠ i` leaves `x j` unchanged. -/
@[simp, grind =] lemma flipCoord_of_ne [DecidableEq α] (x : α → Bool) {i j : α} (h : j ≠ i) :
    flipCoord x i j = x j :=
  BooleanFunction.flipCoord_of_ne x h

/-- Flipping coordinate `i` twice recovers the original Boolean assignment. -/
@[simp, grind =] lemma flipCoord_involutive [DecidableEq α] (x : α → Bool) (i : α) :
    flipCoord (flipCoord x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Flipping coordinate `i` always changes the Boolean assignment. -/
lemma flipCoord_ne_self [DecidableEq α] (x : α → Bool) (i : α) : flipCoord x i ≠ x := by
  intro h
  have hi := congrFun h i
  rw [flipCoord_self] at hi
  cases hx : x i <;> simp [hx] at hi

/-- Flipping distinct coordinates of `x` yields distinct Boolean assignments. -/
lemma flipCoord_injective [DecidableEq α] (x : α → Bool) : Function.Injective (flipCoord x) := by
  intro i j hij
  by_contra hne
  have hi := congrFun hij i
  rw [flipCoord_self, flipCoord_of_ne x hne] at hi
  cases hx : x i <;> simp [hx] at hi

/-- Two Boolean assignments differ in a single coordinate iff `y = flipCoord x i` for some `i`. -/
def HammingDistOne [DecidableEq α] (x y : α → Bool) : Prop := ∃ i : α, y = flipCoord x i

/-- Definitional unfolding of `HammingDistOne`. -/
lemma hammingDistOne_def [DecidableEq α] (x y : α → Bool) :
    HammingDistOne x y = ∃ i : α, y = flipCoord x i := rfl

/-- Equivalence unfolding `HammingDistOne`. -/
@[simp, grind =] lemma hammingDistOne_iff [DecidableEq α] {x y : α → Bool} :
    HammingDistOne x y ↔ ∃ i : α, y = flipCoord x i := Iff.rfl

/-- Decidability of `HammingDistOne` over a finite coordinate type `α`. -/
instance instDecidableRelHammingDistOne [Fintype α] [DecidableEq α] :
    DecidableRel (HammingDistOne (α := α)) :=
  fun x y ↦ Fintype.decidableExistsFintype (p := fun i ↦ y = flipCoord x i)

/-- `HammingDistOne` is symmetric. -/
lemma HammingDistOne.symm [DecidableEq α] {x y : α → Bool} (h : HammingDistOne x y) :
    HammingDistOne y x := by
  rcases h with ⟨i, rfl⟩
  exact ⟨i, (flipCoord_involutive x i).symm⟩

/-- `HammingDistOne` is irreflexive. -/
lemma hammingDistOne_irrefl [DecidableEq α] (x : α → Bool) : ¬ HammingDistOne x x := by
  rintro ⟨i, hi⟩
  exact flipCoord_ne_self x i hi.symm

/-- `HammingDistOne` coincides with having Mathlib Hamming distance equal to `1`. -/
theorem hammingDistOne_iff_hammingDist_eq_one [Fintype α] [DecidableEq α] {x y : α → Bool} :
    HammingDistOne x y ↔ hammingDist x y = 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [hammingDist]
    have hfilt : Finset.univ.filter (fun j : α ↦ x j ≠ flipCoord x i j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji
        simp only [flipCoord_self, iff_true]
        cases hx : x j <;> simp
      · simp [hji]
    rw [hfilt, Finset.card_singleton]
  · intro hdist
    rw [hammingDist, Finset.card_eq_one] at hdist
    obtain ⟨i, hi⟩ := hdist
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k : α ↦ x k ≠ y k) := by
        rw [hi]; exact Finset.mem_singleton_self j
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      rw [flipCoord_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · have hnot : j ∉ Finset.univ.filter (fun k : α ↦ x k ≠ y k) := by
        rw [hi, Finset.mem_singleton]
        exact hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      rw [flipCoord_of_ne x hji, hnot]

/-- Non-vacuity witness for `HammingDistOne`: on `Fin 2 → Bool`, both related and unrelated pairs
exist. -/
lemma exists_hammingDistOne_and_not :
    (∃ x y : Fin 2 → Bool, HammingDistOne x y) ∧
      (∃ x y : Fin 2 → Bool, ¬ HammingDistOne x y) :=
  ⟨⟨fun _ ↦ false, flipCoord (fun _ ↦ false) 0, ⟨0, rfl⟩⟩,
    ⟨fun _ ↦ false, fun _ ↦ false, hammingDistOne_irrefl _⟩⟩

/-- Directed hypercube cut edges between finite sets `A, B ⊆ (α → Bool)`: pairs `(x, y) ∈ A × B`
at Hamming distance $1$. -/
def cubeCutEdges [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    Finset ((α → Bool) × (α → Bool)) :=
  (A ×ˢ B).filter (fun p ↦ HammingDistOne p.1 p.2)

/-- Definitional unfolding of `cubeCutEdges`. -/
lemma cubeCutEdges_def [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    cubeCutEdges A B = (A ×ˢ B).filter (fun p ↦ HammingDistOne p.1 p.2) := rfl

/-- Membership characterization for `cubeCutEdges`. -/
@[simp, grind =] lemma mem_cubeCutEdges [Fintype α] [DecidableEq α]
    {A B : Finset (α → Bool)} {p : (α → Bool) × (α → Bool)} :
    p ∈ cubeCutEdges A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ HammingDistOne p.1 p.2 := by
  simp only [cubeCutEdges, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The cut edge set with empty left side is empty. -/
@[simp, grind =] lemma cubeCutEdges_empty_left [Fintype α] [DecidableEq α]
    (B : Finset (α → Bool)) : cubeCutEdges ∅ B = ∅ := by
  ext p; simp

/-- The cut edge set with empty right side is empty. -/
@[simp, grind =] lemma cubeCutEdges_empty_right [Fintype α] [DecidableEq α]
    (A : Finset (α → Bool)) : cubeCutEdges A ∅ = ∅ := by
  ext p; simp

/-- Swapping `A` and `B` preserves the cardinality of `cubeCutEdges A B`. -/
lemma card_cubeCutEdges_swap [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    (cubeCutEdges B A).card = (cubeCutEdges A B).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases mem_cubeCutEdges.mp hp with ⟨h1, h2, hd⟩
    exact mem_cubeCutEdges.mpr ⟨h2, h1, hd.symm⟩
  · intro p _ q _ hpq
    exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  · intro p hp
    rcases mem_cubeCutEdges.mp hp with ⟨h1, h2, hd⟩
    exact ⟨(p.2, p.1), mem_cubeCutEdges.mpr ⟨h2, h1, hd.symm⟩, rfl⟩

/-- Cut edges decompose additively across a disjoint union on the right. -/
lemma card_cubeCutEdges_disjUnion_right [Fintype α] [DecidableEq α]
    (A B₁ B₂ : Finset (α → Bool)) (hdisj : Disjoint B₁ B₂) :
    (cubeCutEdges A (B₁ ∪ B₂)).card =
      (cubeCutEdges A B₁).card + (cubeCutEdges A B₂).card := by
  have hunion : cubeCutEdges A (B₁ ∪ B₂) = cubeCutEdges A B₁ ∪ cubeCutEdges A B₂ := by
    ext p
    simp only [mem_cubeCutEdges, Finset.mem_union]
    tauto
  have hdisjE : Disjoint (cubeCutEdges A B₁) (cubeCutEdges A B₂) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hdisj (mem_cubeCutEdges.mp hp1).2.1 (mem_cubeCutEdges.mp hp2).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisjE]

/-- Cut edges decompose additively across a disjoint union on the left. -/
lemma card_cubeCutEdges_disjUnion_left [Fintype α] [DecidableEq α]
    (A₁ A₂ B : Finset (α → Bool)) (hdisj : Disjoint A₁ A₂) :
    (cubeCutEdges (A₁ ∪ A₂) B).card =
      (cubeCutEdges A₁ B).card + (cubeCutEdges A₂ B).card := by
  rw [← card_cubeCutEdges_swap (A₁ ∪ A₂) B, card_cubeCutEdges_disjUnion_right B A₁ A₂ hdisj,
    card_cubeCutEdges_swap A₁ B, card_cubeCutEdges_swap A₂ B]

/-- Every vertex in `A` has at most `|α|` hypercube neighbors, so `|E(A, B)| ≤ |A| · |α|`. -/
lemma card_cubeCutEdges_le_card_left_mul [Fintype α] [DecidableEq α]
    (A B : Finset (α → Bool)) :
    (cubeCutEdges A B).card ≤ A.card * Fintype.card α := by
  have hsub : cubeCutEdges A B ⊆
      (A ×ˢ (Finset.univ : Finset α)).image (fun p ↦ (p.1, flipCoord p.1 p.2)) := by
    intro e he
    rcases mem_cubeCutEdges.mp he with ⟨h1, _, i, hi⟩
    exact Finset.mem_image.mpr
      ⟨(e.1, i), Finset.mem_product.mpr ⟨h1, Finset.mem_univ i⟩, Prod.ext rfl hi.symm⟩
  calc (cubeCutEdges A B).card
    _ ≤ ((A ×ˢ (Finset.univ : Finset α)).image (fun p ↦ (p.1, flipCoord p.1 p.2))).card :=
      Finset.card_le_card hsub
    _ ≤ (A ×ˢ (Finset.univ : Finset α)).card := Finset.card_image_le
    _ = A.card * Fintype.card α := by rw [Finset.card_product, Finset.card_univ]

/-- Symmetrically, every vertex in `B` has at most `|α|` neighbors, so `|E(A, B)| ≤ |B| · |α|`. -/
lemma card_cubeCutEdges_le_card_right_mul [Fintype α] [DecidableEq α]
    (A B : Finset (α → Bool)) :
    (cubeCutEdges A B).card ≤ B.card * Fintype.card α := by
  rw [← card_cubeCutEdges_swap]
  exact card_cubeCutEdges_le_card_left_mul B A

/-- Khrapchenko's complexity functional $|E(A, B)|^2 / (|A| \cdot |B|)$ on finite subsets
$A, B \subseteq \{0, 1\}^\alpha$. -/
noncomputable def khrapchenkoBound [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) : ℝ :=
  ((cubeCutEdges A B).card : ℝ) ^ 2 / ((A.card : ℝ) * (B.card : ℝ))

/-- Definitional unfolding of `khrapchenkoBound`. -/
lemma khrapchenkoBound_def [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    khrapchenkoBound A B = ((cubeCutEdges A B).card : ℝ) ^ 2 / ((A.card : ℝ) * (B.card : ℝ)) := rfl

/-- `khrapchenkoBound` is always nonnegative. -/
lemma khrapchenkoBound_nonneg [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    0 ≤ khrapchenkoBound A B := by
  rw [khrapchenkoBound_def]
  positivity

/-- `khrapchenkoBound` is symmetric in `A` and `B`. -/
lemma khrapchenkoBound_comm [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    khrapchenkoBound A B = khrapchenkoBound B A := by
  rw [khrapchenkoBound_def, khrapchenkoBound_def, card_cubeCutEdges_swap, mul_comm]

end HypercubeCut

/-! ### Khrapchenko's Lower Bound on De Morgan Formulas -/

section KhrapchenkoLowerBound

variable {α : Type*}

/-- Natural-number Cauchy--Schwarz combination lemma for Khrapchenko's induction step:
from $e_1^2 \le a b_1 L_1$ and $e_2^2 \le a b_2 L_2$, we obtain
$(e_1 + e_2)^2 \le a (b_1 + b_2) (L_1 + L_2)$. -/
private lemma khrapchenko_combine_nat {e₁ e₂ a b₁ b₂ L₁ L₂ : ℕ}
    (h₁ : e₁ ^ 2 ≤ a * b₁ * L₁) (h₂ : e₂ ^ 2 ≤ a * b₂ * L₂) :
    (e₁ + e₂) ^ 2 ≤ a * (b₁ + b₂) * (L₁ + L₂) := by
  have hcross_sq : (2 * e₁ * e₂) ^ 2 ≤ (a * b₁ * L₂ + a * b₂ * L₁) ^ 2 := by
    have hmul : 4 * (e₁ ^ 2 * e₂ ^ 2) ≤ 4 * ((a * b₁ * L₁) * (a * b₂ * L₂)) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul h₁ h₂)
    have h4 : 4 * ((a * b₁ * L₂) * (a * b₂ * L₁)) ≤ (a * b₁ * L₂ + a * b₂ * L₁) ^ 2 := by
      zify
      nlinarith [sq_nonneg (((a : ℤ) * b₁ * L₂) - ((a : ℤ) * b₂ * L₁))]
    have hEq1 : (2 * e₁ * e₂) ^ 2 = 4 * (e₁ ^ 2 * e₂ ^ 2) := by ring
    have hEq2 : 4 * ((a * b₁ * L₁) * (a * b₂ * L₂)) = 4 * ((a * b₁ * L₂) * (a * b₂ * L₁)) := by
      ring
    omega
  have hcross : 2 * e₁ * e₂ ≤ a * b₁ * L₂ + a * b₂ * L₁ := by
    by_contra hlt
    push Not at hlt
    have hsq : (a * b₁ * L₂ + a * b₂ * L₁) ^ 2 < (2 * e₁ * e₂) ^ 2 := by
      rw [sq, sq]
      exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  calc (e₁ + e₂) ^ 2
    _ = e₁ ^ 2 + e₂ ^ 2 + 2 * e₁ * e₂ := by ring
    _ ≤ a * b₁ * L₁ + a * b₂ * L₂ + (a * b₁ * L₂ + a * b₂ * L₁) := by omega
    _ = a * (b₁ + b₂) * (L₁ + L₂) := by ring

/-- At a single variable leaf `.var i`, every cut edge between `A ⊆ {x | x i = false}` and
`B ⊆ {y | y i = true}` flips coordinate `i`, so `cubeCutEdges A B` is a matching and
`|E(A, B)|^2 ≤ |A| · |B|`. -/
private lemma card_cubeCutEdges_var_sq_le [Fintype α] [DecidableEq α] (i : α)
    (A B : Finset (α → Bool)) (hA : ∀ x ∈ A, x i = false) (hB : ∀ y ∈ B, y i = true) :
    (cubeCutEdges A B).card ^ 2 ≤ A.card * B.card := by
  have hflip : ∀ p ∈ cubeCutEdges A B, p.2 = flipCoord p.1 i := by
    intro p hp
    rcases mem_cubeCutEdges.mp hp with ⟨hp1, hp2, j, hj⟩
    have hji : j = i := by
      by_contra hne
      have hsame : p.2 i = p.1 i := by
        rw [hj, flipCoord_of_ne p.1 (Ne.symm hne)]
      rw [hB p.2 hp2, hA p.1 hp1] at hsame
      exact Bool.false_ne_true hsame.symm
    exact hji ▸ hj
  have hleA : (cubeCutEdges A B).card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ (mem_cubeCutEdges.mp hp).1) ?_
    intro p hp q hq hpq
    exact Prod.ext hpq ((hflip p hp).trans (hpq ▸ (hflip q hq).symm))
  have hleB : (cubeCutEdges A B).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ (mem_cubeCutEdges.mp hp).2.1) ?_
    intro p hp q hq hpq
    have h1 : p.1 = flipCoord p.2 i := by rw [hflip p hp, flipCoord_involutive]
    have h2 : q.1 = flipCoord q.2 i := by rw [hflip q hq, flipCoord_involutive]
    exact Prod.ext (h1.trans (hpq ▸ h2.symm)) hpq
  rw [sq]
  exact Nat.mul_le_mul hleA hleB

/-- **Khrapchenko's Formula Size Lower Bound (natural-number form)**: for any De Morgan formula
`φ : Formula α` and any finite sets `A, B ⊆ (α → Bool)` on which `φ` evaluates to `false` and
`true` respectively, `|E(A, B)|^2 ≤ |A| · |B| · φ.leafSize`. -/
theorem Formula.card_cubeCutEdges_sq_le_mul_leafSize [Fintype α] [DecidableEq α]
    (φ : Formula α) (A B : Finset (α → Bool))
    (hA : ∀ x ∈ A, φ.eval x = false) (hB : ∀ y ∈ B, φ.eval y = true) :
    (cubeCutEdges A B).card ^ 2 ≤ A.card * B.card * φ.leafSize := by
  induction φ generalizing A B with
  | bot =>
    have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      Bool.false_ne_true (hB y hy)
    subst hBe; simp
  | top =>
    have hAe : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Bool.false_ne_true (hA x hx).symm
    subst hAe; simp
  | var i =>
    simp only [Formula.leafSize_var, mul_one]
    exact card_cubeCutEdges_var_sq_le i A B hA hB
  | compl ψ ih =>
    rw [Formula.leafSize_compl, ← card_cubeCutEdges_swap, mul_comm A.card B.card]
    refine ih B A (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    · have h := hB y hy
      rw [Formula.eval_compl] at h
      cases hψ : ψ.eval y <;> simp [hψ] at h ⊢
    · have h := hA x hx
      rw [Formula.eval_compl] at h
      cases hψ : ψ.eval x <;> simp [hψ] at h ⊢
  | sup φ₁ φ₂ ih₁ ih₂ =>
    let B₁ := B.filter (fun y ↦ φ₁.eval y = true)
    let B₂ := B.filter (fun y ↦ φ₁.eval y = false)
    have hdisj : Disjoint B₁ B₂ := Finset.disjoint_filter.mpr fun y _ h1 h2 ↦
      Bool.false_ne_true (h2.symm.trans h1)
    have hunion : B₁ ∪ B₂ = B := by
      ext y
      simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]
      cases φ₁.eval y <;> simp
    have hA1 : ∀ x ∈ A, φ₁.eval x = false := fun x hx ↦ by
      have h := hA x hx
      simp only [Formula.eval_sup, Bool.sup_eq_bor, Bool.or_eq_false_iff] at h
      exact h.1
    have hA2 : ∀ x ∈ A, φ₂.eval x = false := fun x hx ↦ by
      have h := hA x hx
      simp only [Formula.eval_sup, Bool.sup_eq_bor, Bool.or_eq_false_iff] at h
      exact h.2
    have hB1 : ∀ y ∈ B₁, φ₁.eval y = true := fun y hy ↦ (Finset.mem_filter.mp hy).2
    have hB2 : ∀ y ∈ B₂, φ₂.eval y = true := fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hyB, h1f⟩
      have h := hB y hyB
      simp only [Formula.eval_sup, Bool.sup_eq_bor, h1f, Bool.false_or] at h
      exact h
    have hcardB : B.card = B₁.card + B₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcardE : (cubeCutEdges A B).card =
        (cubeCutEdges A B₁).card + (cubeCutEdges A B₂).card := by
      rw [← hunion, card_cubeCutEdges_disjUnion_right A B₁ B₂ hdisj]
    rw [hcardE, hcardB, Formula.leafSize_sup]
    exact khrapchenko_combine_nat (ih₁ A B₁ hA1 hB1) (ih₂ A B₂ hA2 hB2)
  | inf φ₁ φ₂ ih₁ ih₂ =>
    let A₁ := A.filter (fun x ↦ φ₁.eval x = false)
    let A₂ := A.filter (fun x ↦ φ₁.eval x = true)
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦
      Bool.false_ne_true (h1.symm.trans h2)
    have hunion : A₁ ∪ A₂ = A := by
      ext x
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
      cases φ₁.eval x <;> simp
    have hB1 : ∀ y ∈ B, φ₁.eval y = true := fun y hy ↦ by
      have h := hB y hy
      simp only [Formula.eval_inf, Bool.inf_eq_band, Bool.and_eq_true] at h
      exact h.1
    have hB2 : ∀ y ∈ B, φ₂.eval y = true := fun y hy ↦ by
      have h := hB y hy
      simp only [Formula.eval_inf, Bool.inf_eq_band, Bool.and_eq_true] at h
      exact h.2
    have hA1 : ∀ x ∈ A₁, φ₁.eval x = false := fun x hx ↦ (Finset.mem_filter.mp hx).2
    have hA2 : ∀ x ∈ A₂, φ₂.eval x = false := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxA, h1t⟩
      have h := hA x hxA
      simp only [Formula.eval_inf, Bool.inf_eq_band, h1t, Bool.true_and] at h
      exact h
    have hcardA : A.card = A₁.card + A₂.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcardE : (cubeCutEdges A B).card =
        (cubeCutEdges A₁ B).card + (cubeCutEdges A₂ B).card := by
      rw [← hunion, card_cubeCutEdges_disjUnion_left A₁ A₂ B hdisj]
    rw [hcardE, hcardA, Formula.leafSize_inf, mul_comm (A₁.card + A₂.card) B.card]
    have h1 := ih₁ A₁ B hA1 hB1
    have h2 := ih₂ A₂ B hA2 hB2
    rw [mul_comm A₁.card B.card] at h1
    rw [mul_comm A₂.card B.card] at h2
    exact khrapchenko_combine_nat h1 h2

/-- **Khrapchenko's Formula Size Lower Bound**: if a De Morgan formula `φ : Formula α` computes
`f : (α → Bool) → Bool`, then for all nonempty `A ⊆ f⁻¹(false)` and `B ⊆ f⁻¹(true)`,
`khrapchenkoBound A B ≤ φ.leafSize`. -/
theorem khrapchenko_formula_leafSize_lower_bound [Fintype α] [DecidableEq α]
    {f : (α → Bool) → Bool} {φ : Formula α} (hφ : φ.Computes f)
    {A B : Finset (α → Bool)} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA : ∀ x ∈ A, f x = false) (hB : ∀ y ∈ B, f y = true) :
    khrapchenkoBound A B ≤ (φ.leafSize : ℝ) := by
  rw [khrapchenkoBound_def]
  have hden_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr hA_ne.card_pos) (Nat.cast_pos.mpr hB_ne.card_pos)
  rw [div_le_iff₀ hden_pos]
  have hnat := φ.card_cubeCutEdges_sq_le_mul_leafSize A B
    (fun x hx ↦ (hφ x).trans (hA x hx)) (fun y hy ↦ (hφ y).trans (hB y hy))
  have hreal : ((cubeCutEdges A B).card : ℝ) ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) * (φ.leafSize : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Khrapchenko lower bound on internal gate count: `khrapchenkoBound A B ≤ φ.gateSize + 1`. -/
theorem khrapchenko_formula_gateSize_lower_bound [Fintype α] [DecidableEq α]
    {f : (α → Bool) → Bool} {φ : Formula α} (hφ : φ.Computes f)
    {A B : Finset (α → Bool)} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA : ∀ x ∈ A, f x = false) (hB : ∀ y ∈ B, f y = true) :
    khrapchenkoBound A B ≤ (φ.gateSize : ℝ) + 1 := by
  have hleaf := khrapchenko_formula_leafSize_lower_bound hφ hA_ne hB_ne hA hB
  have hle : (φ.leafSize : ℝ) ≤ (φ.gateSize : ℝ) + 1 := by
    exact_mod_cast φ.leafSize_le_gateSize_add_one
  exact hleaf.trans hle

end KhrapchenkoLowerBound

/-! ### Quadratic Ceiling and Sharp Parity Lower Bound -/

section CeilingAndParity

variable {α : Type*}

/-- **Khrapchenko's Quadratic Ceiling (natural-number form)**: for any finite subsets
`A, B ⊆ (α → Bool)`, `|E(A, B)|^2 ≤ |A| · |B| · |α|^2`. -/
theorem card_cubeCutEdges_sq_le_mul_card_sq [Fintype α] [DecidableEq α]
    (A B : Finset (α → Bool)) :
    (cubeCutEdges A B).card ^ 2 ≤ A.card * B.card * (Fintype.card α) ^ 2 := by
  have hL := card_cubeCutEdges_le_card_left_mul A B
  have hR := card_cubeCutEdges_le_card_right_mul A B
  calc (cubeCutEdges A B).card ^ 2
    _ = (cubeCutEdges A B).card * (cubeCutEdges A B).card := sq _
    _ ≤ (A.card * Fintype.card α) * (B.card * Fintype.card α) := Nat.mul_le_mul hL hR
    _ = A.card * B.card * (Fintype.card α) ^ 2 := by ring

/-- **Khrapchenko's Quadratic Ceiling**: for all finite subsets `A, B ⊆ (α → Bool)`,
`khrapchenkoBound A B ≤ |α|^2`. -/
theorem khrapchenkoBound_le_sq [Fintype α] [DecidableEq α] (A B : Finset (α → Bool)) :
    khrapchenkoBound A B ≤ (Fintype.card α : ℝ) ^ 2 := by
  rw [khrapchenkoBound_def]
  rcases eq_or_ne A ∅ with rfl | hA
  · simp
  rcases eq_or_ne B ∅ with rfl | hB
  · simp
  have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
  have hBpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
  have hden : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hApos) (Nat.cast_pos.mpr hBpos)
  rw [div_le_iff₀ hden]
  have hreal : ((cubeCutEdges A B).card : ℝ) ^ 2 ≤
      (A.card : ℝ) * (B.card : ℝ) * (Fintype.card α : ℝ) ^ 2 := by
    exact_mod_cast card_cubeCutEdges_sq_le_mul_card_sq A B
  linarith

/-- $n$-bit parity Boolean function on `α → Bool`: returns `true` iff `hammingWeight x` is odd. -/
def parityFunc [Fintype α] (x : α → Bool) : Bool :=
  decide (Odd (hammingWeight x))

/-- Definitional unfolding of `parityFunc`. -/
lemma parityFunc_def [Fintype α] (x : α → Bool) :
    parityFunc x = decide (Odd (hammingWeight x)) := rfl

/-- `parityFunc x = true` iff `hammingWeight x` is odd. -/
@[simp, grind =] lemma parityFunc_eq_true_iff [Fintype α] {x : α → Bool} :
    parityFunc x = true ↔ Odd (hammingWeight x) := decide_eq_true_iff

/-- `parityFunc x = false` iff `hammingWeight x` is even. -/
@[simp, grind =] lemma parityFunc_eq_false_iff [Fintype α] {x : α → Bool} :
    parityFunc x = false ↔ Even (hammingWeight x) := by
  rw [parityFunc, decide_eq_false_iff_not, Nat.not_odd_iff_even]

/-- Flipping coordinate `i` changes `hammingWeight` by $\pm 1$. -/
lemma hammingWeight_flipCoord [Fintype α] [DecidableEq α] (x : α → Bool) (i : α) :
    hammingWeight (flipCoord x i) + (if x i = true then 1 else 0) =
      hammingWeight x + (if x i = true then 0 else 1) := by
  have hset :
      ∀ (y : α → Bool),
        Finset.univ.filter (fun j ↦ y j = true) =
          (if y i = true then {i} else ∅) ∪
            (Finset.univ.erase i).filter (fun j ↦ y j = true) := by
    intro y
    ext j
    by_cases hji : j = i
    · subst hji; cases hy : y j <;> simp [hy]
    · cases hy : y i <;> simp [hji]
  have hdisj : ∀ (y : α → Bool),
      Disjoint (if y i = true then ({i} : Finset α) else ∅)
        ((Finset.univ.erase i).filter (fun j ↦ y j = true)) := by
    intro y
    split_ifs <;> simp
  have hsame :
      (Finset.univ.erase i).filter (fun j ↦ flipCoord x i j = true) =
        (Finset.univ.erase i).filter (fun j ↦ x j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by simpa [flipCoord_of_ne x hne] using h⟩
  have hcard1 : hammingWeight (flipCoord x i) =
      (if x i = true then 0 else 1) +
        ((Finset.univ.erase i).filter (fun j ↦ x j = true)).card := by
    rw [hammingWeight_def, hset, Finset.card_union_of_disjoint (hdisj _), hsame, flipCoord_self]
    cases hx : x i <;> simp
  have hcard2 : hammingWeight x =
      (if x i = true then 1 else 0) +
        ((Finset.univ.erase i).filter (fun j ↦ x j = true)).card := by
    rw [hammingWeight_def, hset, Finset.card_union_of_disjoint (hdisj _)]
    cases hx : x i <;> simp
  omega

/-- Flipping any single coordinate negates `parityFunc`. -/
@[simp, grind =] lemma parityFunc_flipCoord [Fintype α] [DecidableEq α] (x : α → Bool) (i : α) :
    parityFunc (flipCoord x i) = !(parityFunc x) := by
  have hw := hammingWeight_flipCoord x i
  cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte, add_zero] at hw
  · cases hp : parityFunc x with
    | false =>
      have hev : Even (hammingWeight x) := parityFunc_eq_false_iff.mp hp
      exact parityFunc_eq_true_iff.mpr (hw ▸ hev.add_one)
    | true =>
      have hodd : Odd (hammingWeight x) := parityFunc_eq_true_iff.mp hp
      exact parityFunc_eq_false_iff.mpr (hw ▸ hodd.add_one)
  · cases hp : parityFunc x with
    | false =>
      have hev : Even (hammingWeight x) := parityFunc_eq_false_iff.mp hp
      have hodd : Odd (hammingWeight (flipCoord x i)) := by
        rw [Nat.odd_iff]; rcases hev with ⟨m, hm⟩; omega
      exact parityFunc_eq_true_iff.mpr hodd
    | true =>
      have hodd : Odd (hammingWeight x) := parityFunc_eq_true_iff.mp hp
      have hev : Even (hammingWeight (flipCoord x i)) := by
        rw [Nat.even_iff]; rcases hodd with ⟨m, hm⟩; omega
      exact parityFunc_eq_false_iff.mpr hev

/-- For any nonempty finite coordinate type `α`, the even-weight parity layer `parityFunc⁻¹(false)`
has exact cardinality `2 ^ (|α| - 1)`. -/
theorem card_parityFunc_eq_false [Fintype α] [DecidableEq α] [Nonempty α] :
    (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false)).card =
      2 ^ (Fintype.card α - 1) := by
  set A := Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false)
  set B := Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true)
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ ↦ flipCoord x i₀) ?_ ?_ ?_
    · intro x hx
      have hxf := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [parityFunc_flipCoord, hxf]⟩
    · intro x _ y _ hxy
      have := congrArg (fun z ↦ flipCoord z i₀) hxy
      simpa only [flipCoord_involutive] using this
    · intro y hy
      have hyt := (Finset.mem_filter.mp hy).2
      exact ⟨flipCoord y i₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [parityFunc_flipCoord, hyt]⟩,
        flipCoord_involutive y i₀⟩
  have hsum : A.card + B.card = 2 ^ Fintype.card α := by
    have hpart : A.card + (Finset.univ.filter (fun x : α → Bool ↦ ¬ parityFunc x = false)).card =
        (Finset.univ : Finset (α → Bool)).card :=
      Finset.card_filter_add_card_filter_not (fun x : α → Bool ↦ parityFunc x = false)
    have hBeq : Finset.univ.filter (fun x : α → Bool ↦ ¬ parityFunc x = false) = B := by
      ext x
      simp [B]
    rw [hBeq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hpart
    exact hpart
  have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
    have hpos : 1 ≤ Fintype.card α := Fintype.card_pos
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  omega

/-- For any nonempty finite coordinate type `α`, the odd-weight parity layer `parityFunc⁻¹(true)`
has exact cardinality `2 ^ (|α| - 1)`. -/
theorem card_parityFunc_eq_true [Fintype α] [DecidableEq α] [Nonempty α] :
    (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true)).card =
      2 ^ (Fintype.card α - 1) := by
  set A := Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false)
  set B := Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true)
  obtain ⟨i₀⟩ := ‹Nonempty α›
  have hAB : B.card = A.card := by
    refine Finset.card_bij (fun y _ ↦ flipCoord y i₀) ?_ ?_ ?_
    · intro y hy
      have hyt := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [parityFunc_flipCoord, hyt]⟩
    · intro x _ y _ hxy
      have := congrArg (fun z ↦ flipCoord z i₀) hxy
      simpa only [flipCoord_involutive] using this
    · intro x hx
      have hxf := (Finset.mem_filter.mp hx).2
      exact ⟨flipCoord x i₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [parityFunc_flipCoord, hxf]⟩,
        flipCoord_involutive x i₀⟩
  rw [hAB, card_parityFunc_eq_false]

/-- For any nonempty finite coordinate type `α`, the hypercube cut between the even-weight and
odd-weight parity layers has exact cardinality `|α| * 2 ^ (|α| - 1)`. -/
theorem card_cubeCutEdges_parity [Fintype α] [DecidableEq α] [Nonempty α] :
    (cubeCutEdges
      (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false))
      (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true))).card =
        Fintype.card α * 2 ^ (Fintype.card α - 1) := by
  set A := Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false)
  set B := Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true)
  have hbij : (cubeCutEdges A B).card = (A ×ˢ (Finset.univ : Finset α)).card := by
    refine (Finset.card_bij (fun p _ ↦ (p.1, flipCoord p.1 p.2)) ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hxA, _⟩
      have hxf := (Finset.mem_filter.mp hxA).2
      refine mem_cubeCutEdges.mpr ⟨hxA, ?_, p.2, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [parityFunc_flipCoord, hxf]⟩
    · intro p _ q _ hpq
      have h1 : p.1 = q.1 := (Prod.mk.inj hpq).1
      have h2 : flipCoord p.1 p.2 = flipCoord p.1 q.2 := h1 ▸ (Prod.mk.inj hpq).2
      exact Prod.ext h1 (flipCoord_injective p.1 h2)
    · intro e he
      rcases mem_cubeCutEdges.mp he with ⟨h1, _, i, hi⟩
      exact ⟨(e.1, i), Finset.mem_product.mpr ⟨h1, Finset.mem_univ i⟩, Prod.ext rfl hi.symm⟩
  rw [hbij, Finset.card_product, Finset.card_univ, card_parityFunc_eq_false, mul_comm]

/-- For any nonempty finite coordinate type `α`, taking `A = parityFunc⁻¹(false)` and
`B = parityFunc⁻¹(true)` attains Khrapchenko's quadratic ceiling `|α|^2`. -/
theorem khrapchenkoBound_parity [Fintype α] [DecidableEq α] [Nonempty α] :
    khrapchenkoBound
      (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false))
      (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true)) =
        (Fintype.card α : ℝ) ^ 2 := by
  rw [khrapchenkoBound_def, card_cubeCutEdges_parity, card_parityFunc_eq_false,
    card_parityFunc_eq_true]
  have hpow_ne : ((2 : ℝ) ^ (Fintype.card α - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [mul_pow, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hpow_ne)]

/-- **Sharp Parity Formula Lower Bound**: every De Morgan formula `φ : Formula α` computing
`parityFunc` has at least `|α|^2` leaves. -/
theorem parity_formula_leafSize_lower_bound [Fintype α]
    {φ : Formula α} (hφ : φ.Computes (parityFunc (α := α))) :
    (Fintype.card α) ^ 2 ≤ φ.leafSize := by
  classical
  by_cases hne : Nonempty α
  · have hA_ne : (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = false)).Nonempty :=
      ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    obtain ⟨i₀⟩ := hne
    have hB_ne : (Finset.univ.filter (fun x : α → Bool ↦ parityFunc x = true)).Nonempty :=
      ⟨flipCoord (fun _ ↦ false) i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hreal : (Fintype.card α : ℝ) ^ 2 ≤ (φ.leafSize : ℝ) := by
      rw [← @khrapchenkoBound_parity α _ _ ⟨i₀⟩]
      exact khrapchenko_formula_leafSize_lower_bound hφ hA_ne hB_ne
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    exact_mod_cast hreal
  · have hzero : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    rw [hzero]
    exact Nat.zero_le _

end CeilingAndParity

/-! ### Literal Terms and Threshold Slice Complements -/

section TermsAndThresholds

variable {α : Type*}

/-- A Boolean literal over variable type `α`: either positive (`pos i`) or negative (`neg i`). -/
inductive Literal (α : Type*) : Type _ where
  /-- Positive literal $x_i$. -/
  | pos (i : α) : Literal α
  /-- Negative literal $\neg x_i$. -/
  | neg (i : α) : Literal α
  deriving DecidableEq

namespace Literal

/-- Underlying variable of a literal. -/
def var : Literal α → α
  | .pos i => i
  | .neg i => i

/-- Definitional unfolding of `Literal.var`. -/
lemma var_def (l : Literal α) :
    l.var = match l with | .pos i => i | .neg i => i := rfl

/-- Underlying variable of a positive literal. -/
@[simp, grind =] lemma var_pos (i : α) : (Literal.pos i).var = i := rfl

/-- Underlying variable of a negative literal. -/
@[simp, grind =] lemma var_neg (i : α) : (Literal.neg i).var = i := rfl

/-- Polarity negation of a literal, swapping `pos i` and `neg i`. -/
def negate : Literal α → Literal α
  | .pos i => .neg i
  | .neg i => .pos i

/-- Definitional unfolding of `Literal.negate`. -/
lemma negate_def (l : Literal α) :
    l.negate = match l with | .pos i => .neg i | .neg i => .pos i := rfl

/-- Negating a positive literal produces the negative literal on the same variable. -/
@[simp, grind =] lemma negate_pos (i : α) : (Literal.pos i).negate = .neg i := rfl

/-- Negating a negative literal produces the positive literal on the same variable. -/
@[simp, grind =] lemma negate_neg (i : α) : (Literal.neg i).negate = .pos i := rfl

/-- Negation of literals is an involution. -/
@[simp, grind =] lemma negate_negate (l : Literal α) : l.negate.negate = l := by
  cases l <;> rfl

/-- Negation preserves the underlying variable. -/
@[simp, grind =] lemma var_negate (l : Literal α) : l.negate.var = l.var := by
  cases l <;> rfl

/-- Evaluates a literal at a Boolean assignment `x : α → Bool`. -/
def eval (l : Literal α) (x : α → Bool) : Bool := match l with
  | .pos i => x i
  | .neg i => !(x i)

/-- Definitional unfolding of `Literal.eval`. -/
lemma eval_def (l : Literal α) (x : α → Bool) :
    l.eval x = match l with | .pos i => x i | .neg i => !(x i) := rfl

/-- Evaluation of a positive literal. -/
@[simp, grind =] lemma eval_pos (i : α) (x : α → Bool) : (Literal.pos i).eval x = x i := rfl

/-- Evaluation of a negative literal. -/
@[simp, grind =] lemma eval_neg (i : α) (x : α → Bool) : (Literal.neg i).eval x = !(x i) := rfl

/-- Evaluation of a negated literal is the Boolean negation of `l.eval x`. -/
@[simp, grind =] lemma eval_negate (l : Literal α) (x : α → Bool) :
    l.negate.eval x = !(l.eval x) := by
  cases l <;> simp

/-- `Literal α` is nontrivial whenever `α` is nonempty. -/
instance instNontrivial [Nonempty α] : Nontrivial (Literal α) :=
  let ⟨i⟩ := ‹Nonempty α›
  ⟨⟨.pos i, .neg i, fun h ↦ by cases h⟩⟩

end Literal

/-- A finite set `S` of literals is a `b`-term of `f : (α → Bool) → Bool` if `S` is consistent
(contains no complementary pair `l, l.negate`) and every assignment satisfying all literals in `S`
evaluates `f` to `b`. -/
def IsTerm (S : Finset (Literal α)) (f : (α → Bool) → Bool) (b : Bool) : Prop :=
  (∀ l ∈ S, l.negate ∉ S) ∧ ∀ x : α → Bool, (∀ l ∈ S, l.eval x = true) → f x = b

/-- Definitional unfolding of `IsTerm`. -/
lemma isTerm_def (S : Finset (Literal α)) (f : (α → Bool) → Bool) (b : Bool) :
    IsTerm S f b =
      ((∀ l ∈ S, l.negate ∉ S) ∧ ∀ x : α → Bool, (∀ l ∈ S, l.eval x = true) → f x = b) := rfl

/-- Equivalence unfolding `IsTerm`. -/
@[simp, grind =] lemma isTerm_iff {S : Finset (Literal α)} {f : (α → Bool) → Bool} {b : Bool} :
    IsTerm S f b ↔
      (∀ l ∈ S, l.negate ∉ S) ∧ ∀ x : α → Bool, (∀ l ∈ S, l.eval x = true) → f x = b := Iff.rfl

/-- Positive and negative non-vacuity witness for `IsTerm` on `Fin 2 → Bool`. -/
lemma exists_isTerm_and_not_isTerm :
    (∃ S : Finset (Literal (Fin 2)), IsTerm S (fun x ↦ x 0) true) ∧
      (∃ S : Finset (Literal (Fin 2)), ¬ IsTerm S (fun x ↦ x 0) true) :=
  ⟨⟨{.pos 0}, ⟨fun l hl ↦ by simp only [Finset.mem_singleton] at hl; subst hl; decide,
      fun x hx ↦ hx (.pos 0) (by simp)⟩⟩,
    ⟨{.neg 0}, fun h ↦ Bool.false_ne_true (h.2 (fun _ ↦ false) (fun l hl ↦ by
      simp only [Finset.mem_singleton] at hl; subst hl; rfl))⟩⟩

/-- **Complementary literal intersection**: every `false`-term ($0$-term) and `true`-term
($1$-term) of a Boolean function `f` must contain a complementary pair of literals `l ∈ S₀` and
`l.negate ∈ S₁`. -/
theorem zero_term_and_one_term_share_literal {f : (α → Bool) → Bool}
    {S₀ S₁ : Finset (Literal α)} (h₀ : IsTerm S₀ f false) (h₁ : IsTerm S₁ f true) :
    ∃ l ∈ S₀, l.negate ∈ S₁ := by
  classical
  by_contra hno
  push Not at hno
  let x : α → Bool := fun i ↦ decide (Literal.pos i ∈ S₀ ∪ S₁)
  have hsat : ∀ l ∈ S₀ ∪ S₁, l.eval x = true := by
    intro l hl
    cases l with
    | pos i =>
      simp only [Literal.eval_pos, x, decide_eq_true_eq]
      exact hl
    | neg i =>
      simp only [Literal.eval_neg, x, Bool.not_eq_true', decide_eq_false_iff_not]
      intro hpos
      rcases Finset.mem_union.mp hl with hl0 | hl1 <;>
        rcases Finset.mem_union.mp hpos with hp0 | hp1
      · exact h₀.1 (.neg i) hl0 hp0
      · exact hno (.neg i) hl0 hp1
      · exact hno (.pos i) hp0 hl1
      · exact h₁.1 (.neg i) hl1 hp1
  have hf0 : f x = false := h₀.2 x (fun l hl ↦ hsat l (Finset.mem_union_left S₁ hl))
  have hf1 : f x = true := h₁.2 x (fun l hl ↦ hsat l (Finset.mem_union_right S₀ hl))
  exact Bool.false_ne_true (hf0.symm.trans hf1)

/-- **Threshold slice-complement identity**: on the exact $k$-th Hamming-weight slice
`hammingWeight x = k` of `Fin (n + 1) → Bool`, evaluating the $k$-th threshold function on the
$n$ coordinates obtained by deleting index `i` recovers `!(x i)`. -/
theorem thresholdFunc_comp_succAbove {n k : ℕ} {x : Fin (n + 1) → Bool}
    (hx : hammingWeight x = k) (i : Fin (n + 1)) :
    thresholdFunc k (x ∘ i.succAbove) = !(x i) := by
  have hwt : hammingWeight x = hammingWeight (x ∘ i.succAbove) + if x i = true then 1 else 0 := by
    rw [hammingWeight_def, hammingWeight_def]
    have hsplit : Finset.univ.filter (fun j : Fin (n + 1) ↦ x j = true) =
        (if x i = true then {i} else ∅) ∪
          (Finset.univ.filter (fun j : Fin n ↦ x (i.succAbove j) = true)).image i.succAbove := by
      ext j
      by_cases hji : j = i
      · subst hji
        cases hxi : x j <;> simp [hxi, Fin.succAbove_ne]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
        have hne : i.succAbove m ≠ i := Fin.succAbove_ne i m
        cases hxi : x i <;> simp [hne, (Fin.succAbove_right_injective (p := i)).eq_iff]
    have hdisj : Disjoint (if x i = true then ({i} : Finset (Fin (n + 1))) else ∅)
        ((Finset.univ.filter (fun j : Fin n ↦ x (i.succAbove j) = true)).image i.succAbove) := by
      split_ifs
      · simp [Fin.succAbove_ne]
      · simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.succAbove_right_injective (p := i))]
    cases hxi : x i <;> simp [add_comm]
  rw [hx] at hwt
  cases hxi : x i <;> simp only [hxi, Bool.false_eq_true, ↓reduceIte, add_zero] at hwt ⊢
  · exact thresholdFunc_eq_true_iff.mpr (by omega)
  · exact thresholdFunc_eq_false_iff.mpr (by omega)

end TermsAndThresholds

end BooleanCircuit
