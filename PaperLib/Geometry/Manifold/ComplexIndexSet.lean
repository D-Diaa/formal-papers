module

public import PaperLib.Geometry.Manifold.CornerDefiningFunction
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Polyhomogeneous Index Sets and Logarithmic Weights

Foundational algebra and order theory for complex Melrose polyhomogeneous index sets on manifolds
with corners, extending `ManifoldCorner.IsPolyhomogeneousIndexSet` from `ℝ × ℕ` to `ℂ × ℕ`,
together with the extended-union algebra on logarithmic weights `ℝ × ℕ`, verified under standard
Lean axioms:

1. **Complex index sets**: defines `IsComplexIndexSet` on `Set (ℂ × ℕ)` and the universe-polymorphic
   indexed family predicate `AllComplexIndexSets`, proves arbitrary natural-number shift closure,
   finiteness below closed real half-planes `re ≤ C`, and existence of a minimum real part on every
   nonempty complex index set.
2. **Canonical index sets and operations**: defines `natIndexSet` (`ℕ₀`), `posNatIndexSet` (`ℕ`),
   `minimalComplexIndexSet`, shift `indexSetShift`, Minkowski sum `indexSetAdd`, Melrose extended
   union `indexSetExtUnion`, real-part projection `indexSetRePart`, strict/non-strict real-part
   lower bounds `indexSetReGt`/`indexSetReGe`, and the embedding `realToComplexIndexSet` from real
   polyhomogeneous index sets.
3. **Algebraic laws, closure, and lower-bound transfer**: proves commutativity, associativity,
   identity, monotonicity, and shift-compatibility laws for `indexSetAdd` and `indexSetExtUnion`,
   establishes `IsComplexIndexSet` closure under all operations and under `realToComplexIndexSet`,
   and transfers real-part lower bounds across every operation.
4. **Logarithmic weight extended union and examples**: defines `logWeightExtUnion` on `ℝ × ℕ`,
   proves commutativity, associativity, minimum real-part projection, and diagonal logarithmic
   increment, and records concrete examples and counterexamples (`Set.univ`, negative integers,
   and `(0, 1) ∈ indexSetExtUnion natIndexSet natIndexSet`).

## Main declarations

- `ManifoldCorner.IsComplexIndexSet`, `ManifoldCorner.isComplexIndexSet_iff`,
  `ManifoldCorner.IsComplexIndexSet.shift_add_nat`, `ManifoldCorner.IsComplexIndexSet.finite_le`,
  `ManifoldCorner.IsComplexIndexSet.exists_min_re`, `ManifoldCorner.AllComplexIndexSets`.
- `ManifoldCorner.natIndexSet`, `ManifoldCorner.posNatIndexSet`,
  `ManifoldCorner.minimalComplexIndexSet`, `ManifoldCorner.indexSetShift`,
  `ManifoldCorner.indexSetAdd`, `ManifoldCorner.indexSetExtUnion`,
  `ManifoldCorner.indexSetRePart`, `ManifoldCorner.indexSetReGt`, `ManifoldCorner.indexSetReGe`,
  `ManifoldCorner.realToComplexIndexSet`.
- `ManifoldCorner.posNatIndexSet_eq_shift_one`, `ManifoldCorner.indexSetAdd_comm`,
  `ManifoldCorner.indexSetAdd_assoc`, `ManifoldCorner.indexSetExtUnion_comm`,
  `ManifoldCorner.indexSetExtUnion_assoc`, `ManifoldCorner.isComplexIndexSet_minimal`,
  `ManifoldCorner.minimalComplexIndexSet_subset`, `ManifoldCorner.IsComplexIndexSet.extUnion`,
  `ManifoldCorner.IsComplexIndexSet.add`, `ManifoldCorner.isComplexIndexSet_realToComplexIndexSet`.
- `ManifoldCorner.logWeightExtUnion`, `ManifoldCorner.logWeightExtUnion_comm`,
  `ManifoldCorner.logWeightExtUnion_assoc`, `ManifoldCorner.logWeightExtUnion_fst`,
  `ManifoldCorner.logWeightExtUnion_self`, `ManifoldCorner.logWeightExtUnion_zero_zero`.
- `ManifoldCorner.not_isComplexIndexSet_univ`, `ManifoldCorner.not_isComplexIndexSet_neg_nat`,
  `ManifoldCorner.zero_one_mem_extUnion_natIndexSet`.
-/

public section

open Set

noncomputable section

namespace ManifoldCorner

/-! ### 1. Complex Polyhomogeneous Index Sets -/

/-- A **complex Melrose polyhomogeneous index set** `E ⊆ ℂ × ℕ`: locally finite in every open left
half-plane `re z < C`, downward closed in logarithmic powers, and closed under `+ 1` shifts in the
complex exponent. -/
structure IsComplexIndexSet (E : Set (ℂ × ℕ)) : Prop where
  /-- Below any real threshold `C`, only finitely many `(z, k) ∈ E` satisfy `z.re < C`. -/
  finite_lt : ∀ C : ℝ, {p ∈ E | p.1.re < C}.Finite
  /-- Logarithmic downward closure: `(z, k) ∈ E` and `l ≤ k` imply `(z, l) ∈ E`. -/
  downward_log : ∀ {z : ℂ} {k l : ℕ}, (z, k) ∈ E → l ≤ k → (z, l) ∈ E
  /-- Integral shift closure: `(z, k) ∈ E` implies `(z + 1, k) ∈ E`. -/
  shift_add_one : ∀ {z : ℂ} {k : ℕ}, (z, k) ∈ E → (z + 1, k) ∈ E

/-- Unpacked characterization of `IsComplexIndexSet`. -/
theorem isComplexIndexSet_iff {E : Set (ℂ × ℕ)} :
    IsComplexIndexSet E ↔
      (∀ C : ℝ, {p ∈ E | p.1.re < C}.Finite) ∧
        (∀ {z : ℂ} {k l : ℕ}, (z, k) ∈ E → l ≤ k → (z, l) ∈ E) ∧
        (∀ {z : ℂ} {k : ℕ}, (z, k) ∈ E → (z + 1, k) ∈ E) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every complex index set is closed under adding any natural number to the complex exponent. -/
theorem IsComplexIndexSet.shift_add_nat {E : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E)
    {z : ℂ} {k : ℕ} (hzk : (z, k) ∈ E) : ∀ j : ℕ, (z + (j : ℂ), k) ∈ E := by
  intro j
  induction j with
  | zero => simpa using hzk
  | succ j ih =>
      have h1 := hE.shift_add_one ih
      convert h1 using 1
      ext <;> simp [Nat.cast_add]; ring

/-- Below any closed real threshold `C`, only finitely many `(z, k) ∈ E` satisfy `z.re ≤ C`. -/
theorem IsComplexIndexSet.finite_le {E : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E) (C : ℝ) :
    {p ∈ E | p.1.re ≤ C}.Finite :=
  (hE.finite_lt (C + 1)).subset fun _ hp ↦ ⟨hp.1, by linarith [hp.2]⟩

/-- Every nonempty complex index set attains a minimum real part. -/
theorem IsComplexIndexSet.exists_min_re {E : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E)
    (hne : E.Nonempty) : ∃ p ∈ E, ∀ q ∈ E, p.1.re ≤ q.1.re := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  have hfin : {p ∈ E | p.1.re ≤ p₀.1.re}.Finite := hE.finite_le p₀.1.re
  have hS_ne : hfin.toFinset.Nonempty := ⟨p₀, hfin.mem_toFinset.mpr ⟨hp₀, le_rfl⟩⟩
  obtain ⟨p, hpS, hpmin⟩ := Finset.exists_min_image hfin.toFinset (fun q : ℂ × ℕ ↦ q.1.re) hS_ne
  obtain ⟨hpE, hple⟩ := hfin.mem_toFinset.mp hpS
  refine ⟨p, hpE, fun q hqE ↦ ?_⟩
  by_cases hq : q.1.re ≤ p₀.1.re
  · exact hpmin q (hfin.mem_toFinset.mpr ⟨hqE, hq⟩)
  · linarith

/-- An indexed family of sets in `ℂ × ℕ` consists entirely of complex index sets. -/
def AllComplexIndexSets {ι : Type*} (E : ι → Set (ℂ × ℕ)) : Prop :=
  ∀ i, IsComplexIndexSet (E i)

theorem allComplexIndexSets_def {ι : Type*} (E : ι → Set (ℂ × ℕ)) :
    AllComplexIndexSets E ↔ ∀ i, IsComplexIndexSet (E i) := by rfl

theorem allComplexIndexSets_iff {ι : Type*} {E : ι → Set (ℂ × ℕ)} :
    AllComplexIndexSets E ↔ ∀ i, IsComplexIndexSet (E i) := by rfl

/-! ### 2. Canonical Index Sets and Operations -/

/-- The smooth boundary index set `ℕ₀ = {(n, 0) | n ∈ ℕ}`. -/
def natIndexSet : Set (ℂ × ℕ) :=
  {p | (∃ n : ℕ, p.1 = (n : ℂ)) ∧ p.2 = 0}

theorem natIndexSet_def :
    natIndexSet = {p | (∃ n : ℕ, p.1 = (n : ℂ)) ∧ p.2 = 0} := by rfl

@[simp, grind =]
theorem mem_natIndexSet_iff {p : ℂ × ℕ} :
    p ∈ natIndexSet ↔ (∃ n : ℕ, p.1 = (n : ℂ)) ∧ p.2 = 0 := by rfl

/-- The vanishing smooth index set `ℕ = {(n + 1, 0) | n ∈ ℕ}`. -/
def posNatIndexSet : Set (ℂ × ℕ) :=
  {p | (∃ n : ℕ, p.1 = ((n + 1 : ℕ) : ℂ)) ∧ p.2 = 0}

theorem posNatIndexSet_def :
    posNatIndexSet = {p | (∃ n : ℕ, p.1 = ((n + 1 : ℕ) : ℂ)) ∧ p.2 = 0} := by rfl

@[simp, grind =]
theorem mem_posNatIndexSet_iff {p : ℂ × ℕ} :
    p ∈ posNatIndexSet ↔ (∃ n : ℕ, p.1 = (n : ℂ) + 1) ∧ p.2 = 0 := by
  simp [posNatIndexSet_def]

/-- The minimal complex index set generated by `(z, k) ∈ ℂ × ℕ`: `{(z + m, l) | m ∈ ℕ, l ≤ k}`. -/
def minimalComplexIndexSet (z : ℂ) (k : ℕ) : Set (ℂ × ℕ) :=
  {p | (∃ m : ℕ, p.1 = z + (m : ℂ)) ∧ p.2 ≤ k}

theorem minimalComplexIndexSet_def (z : ℂ) (k : ℕ) :
    minimalComplexIndexSet z k = {p | (∃ m : ℕ, p.1 = z + (m : ℂ)) ∧ p.2 ≤ k} := by rfl

@[simp, grind =]
theorem mem_minimalComplexIndexSet_iff {z : ℂ} {k : ℕ} {p : ℂ × ℕ} :
    p ∈ minimalComplexIndexSet z k ↔ (∃ m : ℕ, p.1 = z + (m : ℂ)) ∧ p.2 ≤ k := by rfl

/-- `(z, k)` belongs to `minimalComplexIndexSet z k`. -/
theorem mem_minimalComplexIndexSet_self (z : ℂ) (k : ℕ) :
    (z, k) ∈ minimalComplexIndexSet z k :=
  ⟨⟨0, by simp⟩, le_rfl⟩

/-- Complex-exponent shift `E + c = {(z + c, k) | (z, k) ∈ E}`. -/
def indexSetShift (E : Set (ℂ × ℕ)) (c : ℂ) : Set (ℂ × ℕ) :=
  {p | ∃ q ∈ E, p = (q.1 + c, q.2)}

theorem indexSetShift_def (E : Set (ℂ × ℕ)) (c : ℂ) :
    indexSetShift E c = {p | ∃ q ∈ E, p = (q.1 + c, q.2)} := by rfl

@[simp, grind =]
theorem mem_indexSetShift_iff {E : Set (ℂ × ℕ)} {c : ℂ} {p : ℂ × ℕ} :
    p ∈ indexSetShift E c ↔ (p.1 - c, p.2) ∈ E := by
  rw [indexSetShift_def]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    refine ⟨(p.1 - c, p.2), hp, ?_⟩
    ext <;> simp

/-- Minkowski sum `E + F = {(z₁ + z₂, k₁ + k₂) | (z₁, k₁) ∈ E, (z₂, k₂) ∈ F}`. -/
def indexSetAdd (E F : Set (ℂ × ℕ)) : Set (ℂ × ℕ) :=
  {p | ∃ q ∈ E, ∃ r ∈ F, p = (q.1 + r.1, q.2 + r.2)}

theorem indexSetAdd_def (E F : Set (ℂ × ℕ)) :
    indexSetAdd E F = {p | ∃ q ∈ E, ∃ r ∈ F, p = (q.1 + r.1, q.2 + r.2)} := by rfl

@[simp, grind =]
theorem mem_indexSetAdd_iff {E F : Set (ℂ × ℕ)} {p : ℂ × ℕ} :
    p ∈ indexSetAdd E F ↔ ∃ q ∈ E, ∃ r ∈ F, p = (q.1 + r.1, q.2 + r.2) := by rfl

/-- Melrose extended union `E ∪̄ F = E ∪ F ∪ {(z, k + l + 1) | (z, k) ∈ E, (z, l) ∈ F}`. -/
def indexSetExtUnion (E F : Set (ℂ × ℕ)) : Set (ℂ × ℕ) :=
  E ∪ F ∪ {p | ∃ z : ℂ, ∃ k l : ℕ, (z, k) ∈ E ∧ (z, l) ∈ F ∧ p = (z, k + l + 1)}

theorem indexSetExtUnion_def (E F : Set (ℂ × ℕ)) :
    indexSetExtUnion E F =
      E ∪ F ∪ {p | ∃ z : ℂ, ∃ k l : ℕ, (z, k) ∈ E ∧ (z, l) ∈ F ∧ p = (z, k + l + 1)} := by rfl

@[simp, grind =]
theorem mem_indexSetExtUnion_iff {E F : Set (ℂ × ℕ)} {p : ℂ × ℕ} :
    p ∈ indexSetExtUnion E F ↔
      p ∈ E ∨ p ∈ F ∨ ∃ k l : ℕ, (p.1, k) ∈ E ∧ (p.1, l) ∈ F ∧ p.2 = k + l + 1 := by
  rw [indexSetExtUnion_def]
  simp only [mem_union, mem_ofPred_eq, or_assoc]
  constructor
  · rintro (h | h | ⟨z, k, l, hE, hF, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, l, hE, hF, rfl⟩)
  · rintro (h | h | ⟨k, l, hE, hF, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨p.1, k, l, hE, hF, ?_⟩)
      exact Prod.ext rfl h2

/-- The set of real parts `{z.re | (z, k) ∈ E}` of a complex index set `E`. -/
def indexSetRePart (E : Set (ℂ × ℕ)) : Set ℝ :=
  {r : ℝ | ∃ p ∈ E, p.1.re = r}

theorem indexSetRePart_def (E : Set (ℂ × ℕ)) :
    indexSetRePart E = {r : ℝ | ∃ p ∈ E, p.1.re = r} := by rfl

@[simp, grind =]
theorem mem_indexSetRePart_iff {E : Set (ℂ × ℕ)} {r : ℝ} :
    r ∈ indexSetRePart E ↔ ∃ p ∈ E, p.1.re = r := by rfl

/-- Strict real-part lower bound `Re E > α`: every `(z, k) ∈ E` satisfies `α < z.re`. -/
def indexSetReGt (E : Set (ℂ × ℕ)) (α : ℝ) : Prop :=
  ∀ p ∈ E, α < p.1.re

theorem indexSetReGt_def (E : Set (ℂ × ℕ)) (α : ℝ) :
    indexSetReGt E α ↔ ∀ p ∈ E, α < p.1.re := by rfl

theorem indexSetReGt_iff {E : Set (ℂ × ℕ)} {α : ℝ} :
    indexSetReGt E α ↔ ∀ p ∈ E, α < p.1.re := by rfl

/-- Non-strict real-part lower bound `Re E ≥ α`: every `(z, k) ∈ E` satisfies `α ≤ z.re`. -/
def indexSetReGe (E : Set (ℂ × ℕ)) (α : ℝ) : Prop :=
  ∀ p ∈ E, α ≤ p.1.re

theorem indexSetReGe_def (E : Set (ℂ × ℕ)) (α : ℝ) :
    indexSetReGe E α ↔ ∀ p ∈ E, α ≤ p.1.re := by rfl

theorem indexSetReGe_iff {E : Set (ℂ × ℕ)} {α : ℝ} :
    indexSetReGe E α ↔ ∀ p ∈ E, α ≤ p.1.re := by rfl

/-- Canonical embedding of a real index set `E ⊆ ℝ × ℕ` into `ℂ × ℕ` via `r ↦ (r : ℂ)`. -/
def realToComplexIndexSet (E : Set (ℝ × ℕ)) : Set (ℂ × ℕ) :=
  {p | ∃ r : ℝ, (r, p.2) ∈ E ∧ p.1 = (r : ℂ)}

theorem realToComplexIndexSet_def (E : Set (ℝ × ℕ)) :
    realToComplexIndexSet E = {p | ∃ r : ℝ, (r, p.2) ∈ E ∧ p.1 = (r : ℂ)} := by rfl

@[simp, grind =]
theorem mem_realToComplexIndexSet_iff {E : Set (ℝ × ℕ)} {p : ℂ × ℕ} :
    p ∈ realToComplexIndexSet E ↔ ∃ r : ℝ, (r, p.2) ∈ E ∧ p.1 = (r : ℂ) := by rfl

/-! ### 3. Algebraic Laws for Index Set Operations -/

/-- `ℕ = ℕ₀ + 1`: the positive natural index set is `natIndexSet` shifted by `1`. -/
theorem posNatIndexSet_eq_shift_one : posNatIndexSet = indexSetShift natIndexSet 1 := by
  ext ⟨z, k⟩
  simp only [mem_posNatIndexSet_iff, mem_indexSetShift_iff, mem_natIndexSet_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, rfl⟩
    exact ⟨⟨n, by ring⟩, rfl⟩
  · rintro ⟨⟨n, hn⟩, rfl⟩
    exact ⟨⟨n, eq_add_of_sub_eq hn⟩, rfl⟩

/-- Shifting an index set by `0` leaves it unchanged. -/
theorem indexSetShift_zero (E : Set (ℂ × ℕ)) : indexSetShift E 0 = E := by
  ext p
  simp

/-- Successive shifts compose additively: `(E + c₁) + c₂ = E + (c₁ + c₂)`. -/
theorem indexSetShift_add (E : Set (ℂ × ℕ)) (c₁ c₂ : ℂ) :
    indexSetShift (indexSetShift E c₁) c₂ = indexSetShift E (c₁ + c₂) := by
  ext p
  simp only [mem_indexSetShift_iff]
  rw [sub_sub, add_comm c₂ c₁]

/-- Minkowski addition of index sets is commutative. -/
theorem indexSetAdd_comm (E F : Set (ℂ × ℕ)) : indexSetAdd E F = indexSetAdd F E := by
  ext p
  simp only [mem_indexSetAdd_iff]
  constructor
  · rintro ⟨q, hq, r, hr, rfl⟩
    exact ⟨r, hr, q, hq, by simp [add_comm]⟩
  · rintro ⟨r, hr, q, hq, rfl⟩
    exact ⟨q, hq, r, hr, by simp [add_comm]⟩

/-- Minkowski addition of index sets is associative. -/
theorem indexSetAdd_assoc (E F G : Set (ℂ × ℕ)) :
    indexSetAdd (indexSetAdd E F) G = indexSetAdd E (indexSetAdd F G) := by
  ext p
  simp only [mem_indexSetAdd_iff]
  constructor
  · rintro ⟨qr, ⟨q, hq, r, hr, rfl⟩, s, hs, rfl⟩
    exact ⟨q, hq, (r.1 + s.1, r.2 + s.2), ⟨r, hr, s, hs, rfl⟩, by simp [add_assoc]⟩
  · rintro ⟨q, hq, rs, ⟨r, hr, s, hs, rfl⟩, rfl⟩
    exact ⟨(q.1 + r.1, q.2 + r.2), ⟨q, hq, r, hr, rfl⟩, s, hs, by simp [add_assoc]⟩

/-- Adding the empty index set on the left yields `∅`. -/
theorem indexSetAdd_empty_left (E : Set (ℂ × ℕ)) : indexSetAdd ∅ E = ∅ := by
  ext p
  simp

/-- Adding the empty index set on the right yields `∅`. -/
theorem indexSetAdd_empty_right (E : Set (ℂ × ℕ)) : indexSetAdd E ∅ = ∅ := by
  ext p
  simp

/-- Minkowski addition is monotone in both arguments. -/
theorem indexSetAdd_mono {E₁ E₂ F₁ F₂ : Set (ℂ × ℕ)} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂) :
    indexSetAdd E₁ F₁ ⊆ indexSetAdd E₂ F₂ := by
  rintro p ⟨q, hq, r, hr, rfl⟩
  exact ⟨q, hE hq, r, hF hr, rfl⟩

/-- Shifting the left summand shifts the Minkowski sum by the same complex constant. -/
theorem indexSetAdd_shift_left (E F : Set (ℂ × ℕ)) (c : ℂ) :
    indexSetAdd (indexSetShift E c) F = indexSetShift (indexSetAdd E F) c := by
  ext p
  simp only [mem_indexSetAdd_iff, mem_indexSetShift_iff]
  constructor
  · rintro ⟨q, hq, r, hr, rfl⟩
    refine ⟨(q.1 - c, q.2), hq, r, hr, ?_⟩
    ext <;> simp [sub_add_eq_add_sub]
  · rintro ⟨q, hq, r, hr, hp⟩
    refine ⟨(q.1 + c, q.2), by simpa using hq, r, hr, ?_⟩
    have h1 : p.1 - c = q.1 + r.1 := congrArg Prod.fst hp
    have h2 : p.2 = q.2 + r.2 := congrArg Prod.snd hp
    ext
    · change p.1 = q.1 + c + r.1
      rw [eq_add_of_sub_eq h1]; ring
    · exact h2

/-- Shifting the right summand shifts the Minkowski sum by the same complex constant. -/
theorem indexSetAdd_shift_right (E F : Set (ℂ × ℕ)) (c : ℂ) :
    indexSetAdd E (indexSetShift F c) = indexSetShift (indexSetAdd E F) c := by
  rw [indexSetAdd_comm, indexSetAdd_shift_left, indexSetAdd_comm]

/-- Left inclusion `E ⊆ E ∪̄ F`. -/
theorem subset_indexSetExtUnion_left (E F : Set (ℂ × ℕ)) : E ⊆ indexSetExtUnion E F :=
  fun _ hp ↦ (mem_indexSetExtUnion_iff).mpr (Or.inl hp)

/-- Right inclusion `F ⊆ E ∪̄ F`. -/
theorem subset_indexSetExtUnion_right (E F : Set (ℂ × ℕ)) : F ⊆ indexSetExtUnion E F :=
  fun _ hp ↦ (mem_indexSetExtUnion_iff).mpr (Or.inr (Or.inl hp))

/-- Extended union of index sets is commutative. -/
theorem indexSetExtUnion_comm (E F : Set (ℂ × ℕ)) :
    indexSetExtUnion E F = indexSetExtUnion F E := by
  ext p
  simp only [mem_indexSetExtUnion_iff]
  constructor
  · rintro (h | h | ⟨k, l, hE, hF, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨l, k, hF, hE, by omega⟩)
  · rintro (h | h | ⟨k, l, hF, hE, h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨l, k, hE, hF, by omega⟩)

/-- Extended union of index sets is associative. -/
theorem indexSetExtUnion_assoc (E F G : Set (ℂ × ℕ)) :
    indexSetExtUnion (indexSetExtUnion E F) G = indexSetExtUnion E (indexSetExtUnion F G) := by
  ext ⟨z, m⟩
  simp only [mem_indexSetExtUnion_iff]
  constructor
  · rintro ((hE | hF | ⟨k, l, hE, hF, hm⟩) | hG | ⟨a, c, ha, hG, hm⟩)
    · exact Or.inl hE
    · exact Or.inr (Or.inl (Or.inl hF))
    · exact Or.inr (Or.inr ⟨k, l, hE, Or.inl hF, hm⟩)
    · exact Or.inr (Or.inl (Or.inr (Or.inl hG)))
    · rcases ha with hE | hF | ⟨k, l, hE, hF, ha⟩
      · exact Or.inr (Or.inr ⟨a, c, hE, Or.inr (Or.inl hG), hm⟩)
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨a, c, hF, hG, hm⟩)))
      · exact Or.inr (Or.inr ⟨k, l + c + 1, hE, Or.inr (Or.inr ⟨l, c, hF, hG, rfl⟩), by omega⟩)
  · rintro (hE | (hF | hG | ⟨l, c, hF, hG, hm⟩) | ⟨k, b, hE, hb, hm⟩)
    · exact Or.inl (Or.inl hE)
    · exact Or.inl (Or.inr (Or.inl hF))
    · exact Or.inr (Or.inl hG)
    · exact Or.inr (Or.inr ⟨l, c, Or.inr (Or.inl hF), hG, hm⟩)
    · rcases hb with hF | hG | ⟨l, c, hF, hG, hb⟩
      · exact Or.inl (Or.inr (Or.inr ⟨k, b, hE, hF, hm⟩))
      · exact Or.inr (Or.inr ⟨k, b, Or.inl hE, hG, hm⟩)
      · exact Or.inr (Or.inr ⟨k + l + 1, c, Or.inr (Or.inr ⟨k, l, hE, hF, rfl⟩), hG, by omega⟩)

/-- `∅` is a left identity for extended union. -/
theorem indexSetExtUnion_empty_left (E : Set (ℂ × ℕ)) : indexSetExtUnion ∅ E = E := by
  ext p
  simp

/-- `∅` is a right identity for extended union. -/
theorem indexSetExtUnion_empty_right (E : Set (ℂ × ℕ)) : indexSetExtUnion E ∅ = E := by
  ext p
  simp

/-- Extended union is monotone in both arguments. -/
theorem indexSetExtUnion_mono {E₁ E₂ F₁ F₂ : Set (ℂ × ℕ)} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂) :
    indexSetExtUnion E₁ F₁ ⊆ indexSetExtUnion E₂ F₂ := by
  intro p hp
  rw [mem_indexSetExtUnion_iff] at hp ⊢
  rcases hp with h | h | ⟨k, l, h1, h2, h3⟩
  · exact Or.inl (hE h)
  · exact Or.inr (Or.inl (hF h))
  · exact Or.inr (Or.inr ⟨k, l, hE h1, hF h2, h3⟩)

/-! ### 4. Closure Properties of `IsComplexIndexSet` -/

/-- The empty set is a complex index set. -/
theorem isComplexIndexSet_empty : IsComplexIndexSet ∅ where
  finite_lt _ := by simp
  downward_log h _ := False.elim h
  shift_add_one h := False.elim h

/-- `minimalComplexIndexSet z k` is a complex index set. -/
theorem isComplexIndexSet_minimal (z : ℂ) (k : ℕ) :
    IsComplexIndexSet (minimalComplexIndexSet z k) where
  finite_lt C := by
    let M : ℕ := Nat.ceil (C - z.re) + 1
    let F : Finset (ℂ × ℕ) :=
      (Finset.range M ×ˢ Finset.range (k + 1)).image fun ml : ℕ × ℕ ↦ (z + (ml.1 : ℂ), ml.2)
    refine F.finite_toSet.subset ?_
    rintro ⟨a, l⟩ ⟨⟨⟨m, rfl⟩, hl⟩, haC⟩
    simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range, Prod.exists, Prod.mk.injEq]
    refine ⟨m, l, ⟨?_, Nat.lt_succ_of_le hl⟩, rfl, rfl⟩
    have hm_le : (m : ℝ) ≤ C - z.re := by
      have : (z + (m : ℂ)).re = z.re + (m : ℝ) := by simp
      linarith
    have hm_ceil : m ≤ Nat.ceil (C - z.re) := Nat.cast_le.mp (hm_le.trans (Nat.le_ceil (C - z.re)))
    exact Nat.lt_succ_of_le hm_ceil
  downward_log := by
    rintro a m l ⟨hm, hmk⟩ hlm
    exact ⟨hm, hlm.trans hmk⟩
  shift_add_one := by
    rintro a l ⟨⟨m, rfl⟩, hlk⟩
    refine ⟨⟨m + 1, ?_⟩, hlk⟩
    push_cast; ring

/-- `minimalComplexIndexSet z k` is the smallest complex index set containing `(z, k)`. -/
theorem minimalComplexIndexSet_subset {E : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E)
    {z : ℂ} {k : ℕ} (hzk : (z, k) ∈ E) : minimalComplexIndexSet z k ⊆ E := by
  rintro ⟨w, l⟩ ⟨⟨m, rfl⟩, hlk⟩
  exact hE.downward_log (hE.shift_add_nat hzk m) hlk

/-- `natIndexSet` (`ℕ₀`) is a complex index set. -/
theorem isComplexIndexSet_natIndexSet : IsComplexIndexSet natIndexSet := by
  have heq : natIndexSet = minimalComplexIndexSet 0 0 := by
    ext ⟨z, k⟩
    simp
  rw [heq]
  exact isComplexIndexSet_minimal 0 0

/-- Shifting a complex index set by any `c : ℂ` preserves `IsComplexIndexSet`. -/
theorem IsComplexIndexSet.shift {E : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E) (c : ℂ) :
    IsComplexIndexSet (indexSetShift E c) where
  finite_lt C := by
    refine ((hE.finite_lt (C - c.re)).image fun q : ℂ × ℕ ↦ (q.1 + c, q.2)).subset ?_
    rintro ⟨z, k⟩ ⟨hmem, hzC⟩
    rw [mem_indexSetShift_iff] at hmem
    refine ⟨(z - c, k), ⟨hmem, ?_⟩, ?_⟩
    · simp only [Complex.sub_re]
      linarith
    · ext <;> simp
  downward_log := by
    intro z k l hmem hlk
    rw [mem_indexSetShift_iff] at hmem ⊢
    exact hE.downward_log hmem hlk
  shift_add_one := by
    intro z k hmem
    rw [mem_indexSetShift_iff] at hmem ⊢
    have h1 := hE.shift_add_one hmem
    convert h1 using 1
    ext <;> simp [add_sub_right_comm]

/-- `posNatIndexSet` (`ℕ`) is a complex index set. -/
theorem isComplexIndexSet_posNatIndexSet : IsComplexIndexSet posNatIndexSet := by
  rw [posNatIndexSet_eq_shift_one]
  exact isComplexIndexSet_natIndexSet.shift 1

/-- Plain union of two complex index sets is a complex index set. -/
theorem IsComplexIndexSet.union {E F : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E)
    (hF : IsComplexIndexSet F) : IsComplexIndexSet (E ∪ F) where
  finite_lt C := by
    refine ((hE.finite_lt C).union (hF.finite_lt C)).subset ?_
    rintro p ⟨hpE | hpF, hpC⟩
    · exact Or.inl ⟨hpE, hpC⟩
    · exact Or.inr ⟨hpF, hpC⟩
  downward_log := by
    rintro z k l (h | h) hlk
    · exact Or.inl (hE.downward_log h hlk)
    · exact Or.inr (hF.downward_log h hlk)
  shift_add_one := by
    rintro z k (h | h)
    · exact Or.inl (hE.shift_add_one h)
    · exact Or.inr (hF.shift_add_one h)

/-- Melrose extended union of two complex index sets is a complex index set. -/
theorem IsComplexIndexSet.extUnion {E F : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E)
    (hF : IsComplexIndexSet F) : IsComplexIndexSet (indexSetExtUnion E F) where
  finite_lt C := by
    have hprod :=
      ((hE.finite_lt C).prod (hF.finite_lt C)).image
        (fun qr : (ℂ × ℕ) × (ℂ × ℕ) ↦ (qr.1.1, qr.1.2 + qr.2.2 + 1))
    refine (((hE.finite_lt C).union (hF.finite_lt C)).union hprod).subset ?_
    rintro ⟨z, m⟩ ⟨hmem, hzC⟩
    rw [mem_indexSetExtUnion_iff] at hmem
    rcases hmem with h | h | ⟨k, l, h1, h2, hm⟩
    · exact Or.inl (Or.inl ⟨h, hzC⟩)
    · exact Or.inl (Or.inr ⟨h, hzC⟩)
    · exact Or.inr ⟨((z, k), (z, l)), ⟨⟨h1, hzC⟩, ⟨h2, hzC⟩⟩, Prod.ext rfl hm.symm⟩
  downward_log := by
    intro z m n hmem hnm
    rw [mem_indexSetExtUnion_iff] at hmem ⊢
    rcases hmem with h | h | ⟨k, l, h1, h2, hm⟩
    · exact Or.inl (hE.downward_log h hnm)
    · exact Or.inr (Or.inl (hF.downward_log h hnm))
    · cases n with
      | zero => exact Or.inl (hE.downward_log h1 (Nat.zero_le k))
      | succ n' =>
          have hn' : n' ≤ k + l := by omega
          let k' : ℕ := min n' k
          let l' : ℕ := n' - k'
          have hk' : k' ≤ k := min_le_right n' k
          have hl' : l' ≤ l := by omega
          have hsum : n' + 1 = k' + l' + 1 := by omega
          exact Or.inr (Or.inr ⟨k', l', hE.downward_log h1 hk', hF.downward_log h2 hl', hsum⟩)
  shift_add_one := by
    intro z m hmem
    rw [mem_indexSetExtUnion_iff] at hmem ⊢
    rcases hmem with h | h | ⟨k, l, h1, h2, hm⟩
    · exact Or.inl (hE.shift_add_one h)
    · exact Or.inr (Or.inl (hF.shift_add_one h))
    · exact Or.inr (Or.inr ⟨k, l, hE.shift_add_one h1, hF.shift_add_one h2, hm⟩)

/-- Minkowski sum of two complex index sets is a complex index set. -/
theorem IsComplexIndexSet.add {E F : Set (ℂ × ℕ)} (hE : IsComplexIndexSet E)
    (hF : IsComplexIndexSet F) : IsComplexIndexSet (indexSetAdd E F) where
  finite_lt C := by
    by_cases hEne : E.Nonempty
    · by_cases hFne : F.Nonempty
      · obtain ⟨pE, _, hpE⟩ := hE.exists_min_re hEne
        obtain ⟨pF, _, hpF⟩ := hF.exists_min_re hFne
        have hfin :=
          ((hE.finite_lt (C - pF.1.re)).prod (hF.finite_lt (C - pE.1.re))).image
            (fun qr : (ℂ × ℕ) × (ℂ × ℕ) ↦ (qr.1.1 + qr.2.1, qr.1.2 + qr.2.2))
        refine hfin.subset ?_
        rintro p ⟨⟨q, hq, r, hr, rfl⟩, hpC⟩
        have hsum : q.1.re + r.1.re < C := by simpa [Complex.add_re] using hpC
        exact ⟨(q, r), ⟨⟨hq, by linarith [hpF r hr]⟩, ⟨hr, by linarith [hpE q hq]⟩⟩, rfl⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hFne, indexSetAdd_empty_right]
        simp
    · rw [Set.not_nonempty_iff_eq_empty.mp hEne, indexSetAdd_empty_left]
      simp
  downward_log := by
    intro z m l hmem hlm
    rw [mem_indexSetAdd_iff] at hmem ⊢
    rcases hmem with ⟨⟨z₁, k₁⟩, h1, ⟨z₂, k₂⟩, h2, hmk⟩
    have hz : z = z₁ + z₂ := congrArg Prod.fst hmk
    have hm : m = k₁ + k₂ := congrArg Prod.snd hmk
    let l₁ : ℕ := min l k₁
    let l₂ : ℕ := l - l₁
    have hl₁ : l₁ ≤ k₁ := min_le_right l k₁
    have hl₂ : l₂ ≤ k₂ := by omega
    have hlsum : l = l₁ + l₂ := by omega
    exact ⟨(z₁, l₁), hE.downward_log h1 hl₁, (z₂, l₂), hF.downward_log h2 hl₂,
      Prod.ext hz hlsum⟩
  shift_add_one := by
    intro z k hmem
    rw [mem_indexSetAdd_iff] at hmem ⊢
    rcases hmem with ⟨⟨z₁, k₁⟩, h1, ⟨z₂, k₂⟩, h2, hmk⟩
    have hz : z = z₁ + z₂ := congrArg Prod.fst hmk
    have hk : k = k₁ + k₂ := congrArg Prod.snd hmk
    refine ⟨(z₁ + 1, k₁), hE.shift_add_one h1, (z₂, k₂), h2, ?_⟩
    ext
    · change z + 1 = z₁ + 1 + z₂
      rw [hz]; ring
    · exact hk

/-- Every real polyhomogeneous index set embeds into a complex index set via `r ↦ (r : ℂ)`. -/
theorem isComplexIndexSet_realToComplexIndexSet {E : Set (ℝ × ℕ)}
    (hE : IsPolyhomogeneousIndexSet E) : IsComplexIndexSet (realToComplexIndexSet E) where
  finite_lt C := by
    refine ((hE.finite_le C).image fun q : ℝ × ℕ ↦ ((q.1 : ℂ), q.2)).subset ?_
    rintro ⟨z, k⟩ ⟨⟨r, hr, rfl⟩, hzC⟩
    have hrC : r ≤ C := by
      have : ((r : ℂ)).re = r := Complex.ofReal_re r
      linarith
    exact ⟨(r, k), ⟨hr, hrC⟩, rfl⟩
  downward_log := by
    rintro z k l ⟨r, hr, rfl⟩ hlk
    exact ⟨r, hE.downward_log hr hlk, rfl⟩
  shift_add_one := by
    rintro z k ⟨r, hr, rfl⟩
    exact ⟨r + 1, hE.shift_add_one hr, by push_cast; rfl⟩

/-- `realToComplexIndexSet` sends `minimalPolyhomogeneousIndexSet r k` to
`minimalComplexIndexSet (r : ℂ) k`. -/
theorem realToComplexIndexSet_minimal (r : ℝ) (k : ℕ) :
    realToComplexIndexSet (minimalPolyhomogeneousIndexSet r k) =
      minimalComplexIndexSet (r : ℂ) k := by
  ext ⟨z, l⟩
  simp only [mem_realToComplexIndexSet_iff, mem_minimalPolyhomogeneousIndexSet_iff,
    mem_minimalComplexIndexSet_iff]
  constructor
  · rintro ⟨s, ⟨⟨m, rfl⟩, hlk⟩, rfl⟩
    exact ⟨⟨m, by push_cast; rfl⟩, hlk⟩
  · rintro ⟨⟨m, rfl⟩, hlk⟩
    exact ⟨r + (m : ℝ), ⟨⟨m, rfl⟩, hlk⟩, by push_cast; rfl⟩

/-! ### 5. Real-Part Lower Bound Transfer -/

/-- A strict real-part lower bound implies the corresponding non-strict bound. -/
theorem indexSetReGt.to_ge {E : Set (ℂ × ℕ)} {α : ℝ} (h : indexSetReGt E α) :
    indexSetReGe E α :=
  fun p hp ↦ (h p hp).le

/-- Monotonicity of `indexSetReGt` in the real threshold `α`. -/
theorem indexSetReGt.mono_bound {E : Set (ℂ × ℕ)} {α β : ℝ} (hβα : β ≤ α)
    (h : indexSetReGt E α) : indexSetReGt E β :=
  fun p hp ↦ lt_of_le_of_lt hβα (h p hp)

/-- Monotonicity of `indexSetReGe` in the real threshold `α`. -/
theorem indexSetReGe.mono_bound {E : Set (ℂ × ℕ)} {α β : ℝ} (hβα : β ≤ α)
    (h : indexSetReGe E α) : indexSetReGe E β :=
  fun p hp ↦ le_trans hβα (h p hp)

/-- Antitonicity of `indexSetReGt` in the index set. -/
theorem indexSetReGt.anti {E F : Set (ℂ × ℕ)} {α : ℝ} (hFE : F ⊆ E) (h : indexSetReGt E α) :
    indexSetReGt F α :=
  fun p hp ↦ h p (hFE hp)

/-- Antitonicity of `indexSetReGe` in the index set. -/
theorem indexSetReGe.anti {E F : Set (ℂ × ℕ)} {α : ℝ} (hFE : F ⊆ E) (h : indexSetReGe E α) :
    indexSetReGe F α :=
  fun p hp ↦ h p (hFE hp)

/-- The empty index set satisfies `Re ∅ > α` for every `α : ℝ`. -/
theorem indexSetReGt_empty (α : ℝ) : indexSetReGt ∅ α :=
  fun _ h ↦ False.elim h

/-- The empty index set satisfies `Re ∅ ≥ α` for every `α : ℝ`. -/
theorem indexSetReGe_empty (α : ℝ) : indexSetReGe ∅ α :=
  fun _ h ↦ False.elim h

/-- `Re ℕ₀ ≥ α` whenever `α ≤ 0`. -/
theorem indexSetReGe_natIndexSet {α : ℝ} (hα : α ≤ 0) : indexSetReGe natIndexSet α := by
  rintro ⟨z, k⟩ ⟨⟨n, rfl⟩, _⟩
  have hnn : (0 : ℝ) ≤ (n : ℂ).re := by simp [Nat.cast_nonneg]
  linarith

/-- `Re ℕ₀ > α` whenever `α < 0`. -/
theorem indexSetReGt_natIndexSet {α : ℝ} (hα : α < 0) : indexSetReGt natIndexSet α := by
  rintro ⟨z, k⟩ ⟨⟨n, rfl⟩, _⟩
  have hnn : (0 : ℝ) ≤ (n : ℂ).re := by simp [Nat.cast_nonneg]
  linarith

/-- `Re ℕ ≥ α` whenever `α ≤ 1`. -/
theorem indexSetReGe_posNatIndexSet {α : ℝ} (hα : α ≤ 1) : indexSetReGe posNatIndexSet α := by
  rintro ⟨z, k⟩ hp
  rw [mem_posNatIndexSet_iff] at hp
  rcases hp with ⟨⟨n, rfl⟩, _⟩
  have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- `Re ℕ > α` whenever `α < 1`. -/
theorem indexSetReGt_posNatIndexSet {α : ℝ} (hα : α < 1) : indexSetReGt posNatIndexSet α := by
  rintro ⟨z, k⟩ hp
  rw [mem_posNatIndexSet_iff] at hp
  rcases hp with ⟨⟨n, rfl⟩, _⟩
  have hre : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Shifting `E` by `c` shifts a strict real-part lower bound by `c.re`. -/
theorem indexSetReGt.shift {E : Set (ℂ × ℕ)} {α : ℝ} (h : indexSetReGt E α) (c : ℂ) :
    indexSetReGt (indexSetShift E c) (α + c.re) := by
  intro p hp
  rw [mem_indexSetShift_iff] at hp
  have hlt := h (p.1 - c, p.2) hp
  simp only [Complex.sub_re] at hlt
  linarith

/-- Shifting `E` by `c` shifts a non-strict real-part lower bound by `c.re`. -/
theorem indexSetReGe.shift {E : Set (ℂ × ℕ)} {α : ℝ} (h : indexSetReGe E α) (c : ℂ) :
    indexSetReGe (indexSetShift E c) (α + c.re) := by
  intro p hp
  rw [mem_indexSetShift_iff] at hp
  have hle := h (p.1 - c, p.2) hp
  simp only [Complex.sub_re] at hle
  linarith

/-- Strict real-part lower bounds add under Minkowski sum. -/
theorem indexSetReGt.add {E F : Set (ℂ × ℕ)} {α β : ℝ} (hE : indexSetReGt E α)
    (hF : indexSetReGt F β) : indexSetReGt (indexSetAdd E F) (α + β) := by
  rintro p ⟨q, hq, r, hr, rfl⟩
  have h1 := hE q hq
  have h2 := hF r hr
  simp only [Complex.add_re]
  linarith

/-- Non-strict real-part lower bounds add under Minkowski sum. -/
theorem indexSetReGe.add {E F : Set (ℂ × ℕ)} {α β : ℝ} (hE : indexSetReGe E α)
    (hF : indexSetReGe F β) : indexSetReGe (indexSetAdd E F) (α + β) := by
  rintro p ⟨q, hq, r, hr, rfl⟩
  have h1 := hE q hq
  have h2 := hF r hr
  simp only [Complex.add_re]
  linarith

/-- Strict real-part lower bounds transfer across plain union with `min α β`. -/
theorem indexSetReGt.union {E F : Set (ℂ × ℕ)} {α β : ℝ} (hE : indexSetReGt E α)
    (hF : indexSetReGt F β) : indexSetReGt (E ∪ F) (min α β) := by
  rintro p (hp | hp)
  · exact lt_of_le_of_lt (min_le_left α β) (hE p hp)
  · exact lt_of_le_of_lt (min_le_right α β) (hF p hp)

/-- Non-strict real-part lower bounds transfer across plain union with `min α β`. -/
theorem indexSetReGe.union {E F : Set (ℂ × ℕ)} {α β : ℝ} (hE : indexSetReGe E α)
    (hF : indexSetReGe F β) : indexSetReGe (E ∪ F) (min α β) := by
  rintro p (hp | hp)
  · exact le_trans (min_le_left α β) (hE p hp)
  · exact le_trans (min_le_right α β) (hF p hp)

/-- Strict real-part lower bounds transfer across extended union with `min α β`. -/
theorem indexSetReGt.extUnion {E F : Set (ℂ × ℕ)} {α β : ℝ} (hE : indexSetReGt E α)
    (hF : indexSetReGt F β) : indexSetReGt (indexSetExtUnion E F) (min α β) := by
  intro p hp
  rw [mem_indexSetExtUnion_iff] at hp
  rcases hp with h | h | ⟨k, _, h1, _, _⟩
  · exact lt_of_le_of_lt (min_le_left α β) (hE p h)
  · exact lt_of_le_of_lt (min_le_right α β) (hF p h)
  · exact lt_of_le_of_lt (min_le_left α β) (hE (p.1, k) h1)

/-- Non-strict real-part lower bounds transfer across extended union with `min α β`. -/
theorem indexSetReGe.extUnion {E F : Set (ℂ × ℕ)} {α β : ℝ} (hE : indexSetReGe E α)
    (hF : indexSetReGe F β) : indexSetReGe (indexSetExtUnion E F) (min α β) := by
  intro p hp
  rw [mem_indexSetExtUnion_iff] at hp
  rcases hp with h | h | ⟨k, _, h1, _, _⟩
  · exact le_trans (min_le_left α β) (hE p h)
  · exact le_trans (min_le_right α β) (hF p h)
  · exact le_trans (min_le_left α β) (hE (p.1, k) h1)

/-! ### 6. Logarithmic Weight Extended Union -/

/-- Extended union of logarithmic weights `(α, k), (β, l) ∈ ℝ × ℕ`: retains the weight of smaller
real order, and on equal real orders increments the logarithmic power to `k + l + 1`. -/
def logWeightExtUnion (a b : ℝ × ℕ) : ℝ × ℕ :=
  if a.1 < b.1 then a else if b.1 < a.1 then b else (a.1, a.2 + b.2 + 1)

theorem logWeightExtUnion_def (a b : ℝ × ℕ) :
    logWeightExtUnion a b =
      if a.1 < b.1 then a else if b.1 < a.1 then b else (a.1, a.2 + b.2 + 1) := by rfl

/-- When `a.1 < b.1`, `logWeightExtUnion a b = a`. -/
theorem logWeightExtUnion_of_lt {a b : ℝ × ℕ} (h : a.1 < b.1) :
    logWeightExtUnion a b = a := by
  rw [logWeightExtUnion_def]
  split_ifs
  rfl

/-- When `b.1 < a.1`, `logWeightExtUnion a b = b`. -/
theorem logWeightExtUnion_of_gt {a b : ℝ × ℕ} (h : b.1 < a.1) :
    logWeightExtUnion a b = b := by
  rw [logWeightExtUnion_def]
  split_ifs
  · linarith
  · rfl

/-- The real order of `logWeightExtUnion a b` is `min a.1 b.1`. -/
@[simp, grind =]
theorem logWeightExtUnion_fst (a b : ℝ × ℕ) :
    (logWeightExtUnion a b).1 = min a.1 b.1 := by
  rw [logWeightExtUnion_def]
  split_ifs with h1 h2
  · exact (min_eq_left h1.le).symm
  · exact (min_eq_right h2.le).symm
  · have heq : a.1 = b.1 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    simp [heq]

/-- On equal real orders, `logWeightExtUnion (α, k) (α, l) = (α, k + l + 1)`. -/
@[simp, grind =]
theorem logWeightExtUnion_self (α : ℝ) (k l : ℕ) :
    logWeightExtUnion (α, k) (α, l) = (α, k + l + 1) := by
  rw [logWeightExtUnion_def]
  simp

/-- `logWeightExtUnion` is commutative. -/
theorem logWeightExtUnion_comm (a b : ℝ × ℕ) :
    logWeightExtUnion a b = logWeightExtUnion b a := by
  rcases a with ⟨α, k⟩
  rcases b with ⟨β, l⟩
  rcases lt_trichotomy α β with h | rfl | h
  · rw [logWeightExtUnion_of_lt h, logWeightExtUnion_of_gt h]
  · simp [add_comm]
  · rw [logWeightExtUnion_of_gt h, logWeightExtUnion_of_lt h]

/-- `logWeightExtUnion` is associative. -/
theorem logWeightExtUnion_assoc (a b c : ℝ × ℕ) :
    logWeightExtUnion (logWeightExtUnion a b) c =
      logWeightExtUnion a (logWeightExtUnion b c) := by
  rcases a with ⟨α, k⟩
  rcases b with ⟨β, l⟩
  rcases c with ⟨γ, m⟩
  rcases lt_trichotomy α β with hab | rfl | hba
  · rw [logWeightExtUnion_of_lt (a := (α, k)) (b := (β, l)) hab]
    rcases lt_trichotomy β γ with hbc | rfl | hcb
    · rw [logWeightExtUnion_of_lt (a := (α, k)) (b := (γ, m)) (hab.trans hbc),
        logWeightExtUnion_of_lt (a := (β, l)) (b := (γ, m)) hbc,
        logWeightExtUnion_of_lt (a := (α, k)) (b := (β, l)) hab]
    · rw [logWeightExtUnion_of_lt (a := (α, k)) (b := (β, m)) hab,
        logWeightExtUnion_self,
        logWeightExtUnion_of_lt (a := (α, k)) (b := (β, l + m + 1)) hab]
    · rw [logWeightExtUnion_of_gt (a := (β, l)) (b := (γ, m)) hcb]
  · rw [logWeightExtUnion_self]
    rcases lt_trichotomy α γ with hac | rfl | hca
    · rw [logWeightExtUnion_of_lt (a := (α, k + l + 1)) (b := (γ, m)) hac,
        logWeightExtUnion_of_lt (a := (α, l)) (b := (γ, m)) hac, logWeightExtUnion_self]
    · rw [logWeightExtUnion_self, logWeightExtUnion_self, logWeightExtUnion_self]
      exact Prod.ext rfl (by omega)
    · rw [logWeightExtUnion_of_gt (a := (α, k + l + 1)) (b := (γ, m)) hca,
        logWeightExtUnion_of_gt (a := (α, l)) (b := (γ, m)) hca,
        logWeightExtUnion_of_gt (a := (α, k)) (b := (γ, m)) hca]
  · rw [logWeightExtUnion_of_gt (a := (α, k)) (b := (β, l)) hba]
    rcases lt_trichotomy β γ with hbc | rfl | hcb
    · rw [logWeightExtUnion_of_lt (a := (β, l)) (b := (γ, m)) hbc,
        logWeightExtUnion_of_gt (a := (α, k)) (b := (β, l)) hba]
    · rw [logWeightExtUnion_self,
        logWeightExtUnion_of_gt (a := (α, k)) (b := (β, l + m + 1)) hba]
    · rw [logWeightExtUnion_of_gt (a := (β, l)) (b := (γ, m)) hcb,
        logWeightExtUnion_of_gt (a := (α, k)) (b := (γ, m)) (hcb.trans hba)]

/-- Concrete specialization: `logWeightExtUnion (0, 0) (0, 0) = (0, 1)`. -/
theorem logWeightExtUnion_zero_zero :
    logWeightExtUnion ((0 : ℝ), 0) ((0 : ℝ), 0) = ((0 : ℝ), 1) := by
  simp

/-! ### 7. Examples and Counterexamples -/

/-- `Set.univ : Set (ℂ × ℕ)` is not a complex index set. -/
theorem not_isComplexIndexSet_univ :
    ¬ IsComplexIndexSet (Set.univ : Set (ℂ × ℕ)) := by
  intro h
  have hfin := h.finite_lt 1
  have hinf : ({p ∈ (Set.univ : Set (ℂ × ℕ)) | p.1.re < 1}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (-(n : ℂ), 0))
      (fun a b hab ↦ by
        have h1 : -(a : ℂ) = -(b : ℂ) := congrArg Prod.fst hab
        exact_mod_cast neg_inj.mp h1) ?_
    intro n
    simp only [mem_ofPred_eq, mem_univ, true_and, Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hinf hfin

/-- `{(-n, 0) | n ∈ ℕ}` fails local finiteness below `1`, hence is not a complex index set. -/
theorem not_isComplexIndexSet_neg_nat :
    ¬ IsComplexIndexSet {p : ℂ × ℕ | ∃ n : ℕ, p = (-(n : ℂ), 0)} := by
  intro h
  have hfin := h.finite_lt 1
  have hinf : ({p ∈ {q : ℂ × ℕ | ∃ n : ℕ, q = (-(n : ℂ), 0)} | p.1.re < 1}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (-(n : ℂ), 0))
      (fun a b hab ↦ by
        have h1 : -(a : ℂ) = -(b : ℂ) := congrArg Prod.fst hab
        exact_mod_cast neg_inj.mp h1) ?_
    intro n
    refine ⟨⟨n, rfl⟩, ?_⟩
    simp only [Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hinf hfin

/-- `(0, 1)` belongs to the extended union `ℕ₀ ∪̄ ℕ₀`. -/
theorem zero_one_mem_extUnion_natIndexSet :
    ((0 : ℂ), 1) ∈ indexSetExtUnion natIndexSet natIndexSet := by
  rw [mem_indexSetExtUnion_iff]
  exact Or.inr (Or.inr ⟨0, 0, ⟨⟨0, by simp⟩, rfl⟩, ⟨⟨0, by simp⟩, rfl⟩, rfl⟩)

/-- `(0, 1)` does not belong to `ℕ₀`, distinguishing `ℕ₀ ∪̄ ℕ₀` from `ℕ₀ ∪ ℕ₀ = ℕ₀`. -/
theorem zero_one_notMem_natIndexSet : ((0 : ℂ), 1) ∉ natIndexSet := by
  simp

end ManifoldCorner
