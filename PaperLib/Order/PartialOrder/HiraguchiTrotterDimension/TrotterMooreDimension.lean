module

public import PaperLib.Order.Dimension.Product
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Sigma

import PaperLib.Order.Dimension.Hiraguchi
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.TFAE

/-!
# Order Dimension, Trotter–Moore Cycles, Standard Examples, Ore's Theorem, and Hiraguchi's Bound

This module develops foundational theory of Dushnik–Miller order dimension for arbitrary and finite
partial orders under standard Lean axioms:

1. **Extended order dimension API
   (`PaperLib.Order.HiraguchiHausdorffGalaxy.posetOrderDimension`)**:
   universe-polymorphic wrapper around `Order.orderDim` with finite realizer and chain-product
   threshold characterizations, order-embedding monotonicity, `OrderIso` invariance, and order-dual
   invariance.
2. **Alternating pair sequences and strict alternating cycles
   (`PaperLib.Order.HiraguchiHausdorffGalaxy.IsAlternatingPairSeq`,
   `PaperLib.Order.HiraguchiHausdorffGalaxy.IsStrictAlternatingCycle`)**:
   Trotter–Moore alternating sequences and chordless strict alternating cycles, injectivity of first
   and second coordinates, pullback/pushforward along order embeddings, and reversed order duality.
3. **Reversible pair sets and the Trotter–Moore criterion
   (`PaperLib.Order.HiraguchiHausdorffGalaxy.IsReversibleSet`,
   `PaperLib.Order.HiraguchiHausdorffGalaxy.trotterMoore_strictAlternatingCycle_iff_realizable`,
   `PaperLib.Order.HiraguchiHausdorffGalaxy.posetOrderDimension_le_of_reversible_cover`)**:
   characterization of sets of incomparable pairs reversible in a single linear extension via the
   absence of strict alternating cycles (for arbitrary, possibly infinite partial orders), together
   with the reversible-cover upper bound on order dimension.
4. **Standard examples $S_n$
   (`PaperLib.Order.HiraguchiHausdorffGalaxy.standardExamplePoset_orderDim_eq_n`)**:
   explicit length-$2$ strict alternating cycles between distinct indices $(a_i, b_i)$ and
   $(a_j, b_j)$ yielding $\dim(S_n) \ge n$ via Trotter–Moore and exact equality $\dim(S_n) = n$ for
   $n \ge 2$ (and $n \ge 3$).
5. **Ore's dimension-$2$ theorem
   (`PaperLib.Order.HiraguchiHausdorffGalaxy.ore_orderDim_le_two_tfae`)**:
   unconditional equivalence between $\dim(P) \le 2$ and transitive orientability of the
   incomparability graph `(Order.comparabilityGraph P)ᶜ`, and the three-way equivalence with
   embeddability into $\mathbb{R} \times \mathbb{R}$ for countable partial orders.
6. **Hiraguchi's bounds
   (`PaperLib.Order.HiraguchiHausdorffGalaxy.hiraguchi_orderDim_le_remove_add_one`,
   `PaperLib.Order.HiraguchiHausdorffGalaxy.hiraguchi_orderDim_le_halfCard`)**:
   single-point removal inequalities and Hiraguchi's $\lfloor |P|/2 \rfloor$ upper bound for
   $|P| \ge 4$, together with concrete positive and negative sharpness witnesses on $S_2$, $S_3$,
   $\mathrm{Fin}\,3$, $S_1$, and the $3$-element antichain.
-/

namespace PaperLib.Order.HiraguchiHausdorffGalaxy

public section

universe u v

/-! ### 1. Extended Order Dimension API -/

section PosetOrderDimension

/-- The extended Dushnik–Miller order dimension $\dim(P) \in \mathbb{N}_\infty$ of a partial order
$P : \mathrm{Type}\,u$. -/
@[expose]
noncomputable def posetOrderDimension (P : Type u) [PartialOrder P] : ℕ∞ :=
  Order.orderDim P

/-- Definitional unfolding of `posetOrderDimension`. -/
lemma posetOrderDimension_def (P : Type u) [PartialOrder P] :
    posetOrderDimension P = Order.orderDim P :=
  rfl

/-- Finite-threshold characterization of `posetOrderDimension` via chain-product embeddings. -/
theorem posetOrderDimension_le_coe_iff {P : Type u} [PartialOrder P] {d : ℕ} :
    posetOrderDimension P ≤ d ↔ Order.HasChainProductEmbedding P d :=
  Order.orderDim_le_coe_iff

/-- Finite-threshold characterization of `posetOrderDimension` via finite realizers. -/
theorem posetOrderDimension_le_coe_iff_exists_isRealizer {P : Type u} [PartialOrder P] {d : ℕ} :
    posetOrderDimension P ≤ d ↔ ∃ L : Fin d → P → P → Prop, Order.IsRealizer L :=
  Order.orderDim_le_coe_iff_exists_isRealizer

/-- On any finite partial order $P$, `(Order.posetDim P : ℕ∞)` agrees with
`posetOrderDimension P`. -/
theorem coe_posetDim_eq_posetOrderDimension (P : Type u) [PartialOrder P] [Finite P] :
    (Order.posetDim P : ℕ∞) = posetOrderDimension P :=
  Order.coe_posetDim_eq_orderDim P

/-- Monotonicity of `posetOrderDimension` under order embeddings across arbitrary universes. -/
theorem OrderEmbedding.posetOrderDimension_le {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) :
    posetOrderDimension P ≤ posetOrderDimension Q :=
  OrderEmbedding.orderDim_le f

/-- Invariance of `posetOrderDimension` under order isomorphisms across arbitrary universes. -/
theorem OrderIso.posetOrderDimension_eq {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    posetOrderDimension P = posetOrderDimension Q :=
  OrderIso.orderDim_eq e

/-- Invariance of `posetOrderDimension` under passing to the order dual $P^{\mathrm{od}}$. -/
@[simp]
theorem posetOrderDimension_orderDual (P : Type u) [PartialOrder P] :
    posetOrderDimension Pᵒᵈ = posetOrderDimension P :=
  Order.orderDim_orderDual P

end PosetOrderDimension

/-! ### 2. Alternating Pair Sequences and Strict Alternating Cycles -/

section AlternatingCycles

/-- An *alternating pair sequence* of length $k$ in a partial order $P$: each pair
`((seq i).1, (seq i).2)` is incomparable and `(seq i).1 ≤ (seq (i + 1)).2` for all $i + 1 < k$. -/
@[expose]
def IsAlternatingPairSeq (P : Type u) [PartialOrder P] {k : ℕ} (seq : Fin k → P × P) : Prop :=
  (∀ i : Fin k, ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1) ∧
    ∀ i : Fin k, (hi : i.1 + 1 < k) → (seq i).1 ≤ (seq ⟨i.1 + 1, hi⟩).2

/-- Definitional unfolding of `IsAlternatingPairSeq`. -/
lemma isAlternatingPairSeq_def (P : Type u) [PartialOrder P] {k : ℕ} (seq : Fin k → P × P) :
    IsAlternatingPairSeq P seq =
      ((∀ i : Fin k, ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1) ∧
        ∀ i : Fin k, (hi : i.1 + 1 < k) → (seq i).1 ≤ (seq ⟨i.1 + 1, hi⟩).2) :=
  rfl

/-- Characterization of `IsAlternatingPairSeq`. -/
@[grind =]
lemma isAlternatingPairSeq_iff {P : Type u} [PartialOrder P] {k : ℕ} {seq : Fin k → P × P} :
    IsAlternatingPairSeq P seq ↔
      (∀ i : Fin k, ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1) ∧
        ∀ i : Fin k, (hi : i.1 + 1 < k) → (seq i).1 ≤ (seq ⟨i.1 + 1, hi⟩).2 :=
  Iff.rfl

/-- Each pair in an alternating pair sequence is incomparable. -/
theorem IsAlternatingPairSeq.incomparable {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsAlternatingPairSeq P seq) (i : Fin k) :
    ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1 :=
  h.1 i

/-- Step inequality of an alternating pair sequence: `(seq i).1 ≤ (seq ⟨i.1 + 1, hi⟩).2`. -/
theorem IsAlternatingPairSeq.step {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsAlternatingPairSeq P seq) (i : Fin k) (hi : i.1 + 1 < k) :
    (seq i).1 ≤ (seq ⟨i.1 + 1, hi⟩).2 :=
  h.2 i hi

/-- Every empty sequence is an alternating pair sequence. -/
theorem isAlternatingPairSeq_zero {P : Type u} [PartialOrder P] (seq : Fin 0 → P × P) :
    IsAlternatingPairSeq P seq :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A singleton sequence is an alternating pair sequence iff its sole pair is incomparable. -/
theorem isAlternatingPairSeq_one_iff {P : Type u} [PartialOrder P] {seq : Fin 1 → P × P} :
    IsAlternatingPairSeq P seq ↔ ¬ (seq 0).1 ≤ (seq 0).2 ∧ ¬ (seq 0).2 ≤ (seq 0).1 := by
  refine ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have : i = 0 := Fin.ext (by omega)
    simpa [this] using h
  · omega

/-- Pushing an alternating pair sequence forward along an order embedding preserves and reflects
`IsAlternatingPairSeq`. -/
theorem isAlternatingPairSeq_map_iff {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (f : P ↪o Q) {k : ℕ} (seq : Fin k → P × P) :
    IsAlternatingPairSeq Q (fun i ↦ (f (seq i).1, f (seq i).2)) ↔ IsAlternatingPairSeq P seq := by
  simp only [isAlternatingPairSeq_iff, f.le_iff_le]

/-- Pushing an alternating pair sequence forward along an order embedding. -/
theorem IsAlternatingPairSeq.map {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {k : ℕ} {seq : Fin k → P × P} (h : IsAlternatingPairSeq P seq) (f : P ↪o Q) :
    IsAlternatingPairSeq Q (fun i ↦ (f (seq i).1, f (seq i).2)) :=
  (isAlternatingPairSeq_map_iff f seq).mpr h

/-- Pulling an alternating pair sequence back along an order embedding. -/
theorem IsAlternatingPairSeq.comap {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {k : ℕ} {seq : Fin k → P × P} {f : P ↪o Q}
    (h : IsAlternatingPairSeq Q (fun i ↦ (f (seq i).1, f (seq i).2))) :
    IsAlternatingPairSeq P seq :=
  (isAlternatingPairSeq_map_iff f seq).mp h

/-- Reversing the index order and swapping coordinates in the order dual `Pᵒᵈ` preserves and
reflects `IsAlternatingPairSeq`. -/
theorem isAlternatingPairSeq_dual_rev_iff {P : Type u} [PartialOrder P] {k : ℕ}
    (seq : Fin k → P × P) :
    IsAlternatingPairSeq Pᵒᵈ
      (fun i ↦ (OrderDual.toDual (seq i.rev).2, OrderDual.toDual (seq i.rev).1)) ↔
      IsAlternatingPairSeq P seq := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun h ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hrev := h.1 i.rev
    simpa [Fin.rev_rev, and_comm] using hrev
  · let j : Fin k := ⟨k - 1 - (i.1 + 1), by omega⟩
    have hj : j.1 + 1 < k := by dsimp [j]; omega
    have hstep := h.2 j hj
    dsimp only at hstep
    have hrevj : j.rev = ⟨i.1 + 1, hi⟩ := Fin.ext (by simp [Fin.val_rev, j]; omega)
    have hrevj1 : (⟨j.1 + 1, hj⟩ : Fin k).rev = i := Fin.ext (by simp [Fin.val_rev, j]; omega)
    rw [hrevj, hrevj1] at hstep
    exact hstep
  · have hrev := h.1 i.rev
    simpa [and_comm] using hrev
  · let j : Fin k := ⟨k - 1 - (i.1 + 1), by omega⟩
    have hj : j.1 + 1 < k := by dsimp [j]; omega
    have hstep := h.2 j hj
    have hrev1 : i.rev = ⟨j.1 + 1, hj⟩ := Fin.ext (by simp [Fin.val_rev, j]; omega)
    have hrev2 : (⟨i.1 + 1, hi⟩ : Fin k).rev = j := Fin.ext (by simp [Fin.val_rev, j]; omega)
    dsimp only
    rw [hrev1, hrev2]
    exact hstep

/-- Reversing an alternating pair sequence into the order dual `Pᵒᵈ`. -/
theorem IsAlternatingPairSeq.dual {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsAlternatingPairSeq P seq) :
    IsAlternatingPairSeq Pᵒᵈ
      (fun i ↦ (OrderDual.toDual (seq i.rev).2, OrderDual.toDual (seq i.rev).1)) :=
  (isAlternatingPairSeq_dual_rev_iff seq).mpr h

/-- A *strict alternating cycle* of length $k \ge 2$ in $P$: a sequence of incomparable pairs
`(a_i, b_i)` satisfying $a_i \le b_j \iff j \equiv i + 1 \pmod k$. -/
@[expose]
def IsStrictAlternatingCycle (P : Type u) [PartialOrder P] {k : ℕ} (seq : Fin k → P × P) : Prop :=
  2 ≤ k ∧ (∀ i : Fin k, ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1) ∧
    ∀ i j : Fin k, (seq i).1 ≤ (seq j).2 ↔ (j : ℕ) = ((i : ℕ) + 1) % k

/-- Definitional unfolding of `IsStrictAlternatingCycle`. -/
lemma isStrictAlternatingCycle_def (P : Type u) [PartialOrder P] {k : ℕ} (seq : Fin k → P × P) :
    IsStrictAlternatingCycle P seq =
      (2 ≤ k ∧ (∀ i : Fin k, ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1) ∧
        ∀ i j : Fin k, (seq i).1 ≤ (seq j).2 ↔ (j : ℕ) = ((i : ℕ) + 1) % k) :=
  rfl

/-- Characterization of `IsStrictAlternatingCycle`. -/
@[grind =]
lemma isStrictAlternatingCycle_iff {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} :
    IsStrictAlternatingCycle P seq ↔
      2 ≤ k ∧ (∀ i : Fin k, ¬ (seq i).1 ≤ (seq i).2 ∧ ¬ (seq i).2 ≤ (seq i).1) ∧
        ∀ i j : Fin k, (seq i).1 ≤ (seq j).2 ↔ (j : ℕ) = ((i : ℕ) + 1) % k :=
  Iff.rfl

/-- Every strict alternating cycle is an alternating pair sequence. -/
theorem IsStrictAlternatingCycle.isAlternatingPairSeq {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsStrictAlternatingCycle P seq) :
    IsAlternatingPairSeq P seq := by
  refine ⟨h.2.1, fun i hi ↦ (h.2.2 i ⟨i.1 + 1, hi⟩).mpr ?_⟩
  exact (Nat.mod_eq_of_lt hi).symm

/-- First coordinates along a strict alternating cycle are pairwise distinct. -/
theorem IsStrictAlternatingCycle.fst_injective {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsStrictAlternatingCycle P seq) :
    Function.Injective (fun i ↦ (seq i).1) := by
  intro i₁ i₂ heq
  dsimp only at heq
  have hk2 : 2 ≤ k := h.1
  have hk : 0 < k := by omega
  let j : Fin k := ⟨((i₁ : ℕ) + 1) % k, Nat.mod_lt _ hk⟩
  have hij₁ : (seq i₁).1 ≤ (seq j).2 := (h.2.2 i₁ j).mpr rfl
  have hij₂ : (j : ℕ) = ((i₂ : ℕ) + 1) % k := (h.2.2 i₂ j).mp (heq ▸ hij₁)
  have hmod : (i₁.1 + 1) % k = (i₂.1 + 1) % k := hij₂
  have hlt1 : i₁.1 < k := i₁.2
  have hlt2 : i₂.1 < k := i₂.2
  refine Fin.ext ?_
  by_cases h1 : i₁.1 + 1 < k <;> by_cases h2 : i₂.1 + 1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
  · have : i₂.1 + 1 = k := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hmod; omega
  · have : i₁.1 + 1 = k := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
  · omega

/-- Second coordinates along a strict alternating cycle are pairwise distinct. -/
theorem IsStrictAlternatingCycle.snd_injective {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsStrictAlternatingCycle P seq) :
    Function.Injective (fun i ↦ (seq i).2) := by
  intro j₁ j₂ heq
  dsimp only at heq
  have hk2 : 2 ≤ k := h.1
  have hk : 0 < k := by omega
  let i : Fin k := ⟨((j₁ : ℕ) + k - 1) % k, Nat.mod_lt _ hk⟩
  have hi_step : (j₁ : ℕ) = ((i : ℕ) + 1) % k := by
    dsimp [i]
    have hj1 : j₁.1 < k := j₁.2
    rcases Nat.eq_zero_or_pos j₁.1 with hj0 | hjpos
    · rw [hj0]; simp only [zero_add]
      have hkm1 : k - 1 < k := by omega
      rw [Nat.mod_eq_of_lt hkm1, show k - 1 + 1 = k by omega, Nat.mod_self]
    · have hkm : j₁.1 + k - 1 = (j₁.1 - 1) + k := by omega
      rw [hkm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j₁.1 - 1 < k)]
      rw [show j₁.1 - 1 + 1 = j₁.1 by omega, Nat.mod_eq_of_lt hj1]
  have hij₁ : (seq i).1 ≤ (seq j₁).2 := (h.2.2 i j₁).mpr hi_step
  have hij₂ : (j₂ : ℕ) = ((i : ℕ) + 1) % k := (h.2.2 i j₂).mp (heq ▸ hij₁)
  exact Fin.ext (hi_step.trans hij₂.symm)

/-- Pushing a strict alternating cycle forward along an order embedding preserves and reflects
`IsStrictAlternatingCycle`. -/
theorem isStrictAlternatingCycle_map_iff {P : Type u} {Q : Type v}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) {k : ℕ} (seq : Fin k → P × P) :
    IsStrictAlternatingCycle Q (fun i ↦ (f (seq i).1, f (seq i).2)) ↔
      IsStrictAlternatingCycle P seq := by
  simp only [isStrictAlternatingCycle_iff, f.le_iff_le]

/-- Pushing a strict alternating cycle forward along an order embedding. -/
theorem IsStrictAlternatingCycle.map {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {k : ℕ} {seq : Fin k → P × P} (h : IsStrictAlternatingCycle P seq) (f : P ↪o Q) :
    IsStrictAlternatingCycle Q (fun i ↦ (f (seq i).1, f (seq i).2)) :=
  (isStrictAlternatingCycle_map_iff f seq).mpr h

/-- Pulling a strict alternating cycle back along an order embedding. -/
theorem IsStrictAlternatingCycle.comap {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {k : ℕ} {seq : Fin k → P × P} {f : P ↪o Q}
    (h : IsStrictAlternatingCycle Q (fun i ↦ (f (seq i).1, f (seq i).2))) :
    IsStrictAlternatingCycle P seq :=
  (isStrictAlternatingCycle_map_iff f seq).mp h

private lemma mod_succ_rev_iff {k a b : ℕ} (hk : 2 ≤ k) (ha : a < k) (hb : b < k) :
    k - (b + 1) = (k - (a + 1) + 1) % k ↔ a = (b + 1) % k := by
  by_cases ha0 : a = 0 <;> by_cases hb1 : b + 1 = k
  · rw [ha0, hb1, Nat.mod_self, show k - (0 + 1) + 1 = k by omega, Nat.mod_self]
    constructor <;> intro _h <;> omega
  · have hblt : b + 1 < k := by omega
    rw [ha0, Nat.mod_eq_of_lt hblt]
    have hmod : (k - (0 + 1) + 1) % k = 0 := by rw [show k - (0 + 1) + 1 = k by omega, Nat.mod_self]
    rw [hmod]
    constructor <;> intro h <;> omega
  · have halt : k - (a + 1) + 1 < k := by omega
    rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt halt]
    constructor <;> intro h <;> omega
  · have halt : k - (a + 1) + 1 < k := by omega
    have hblt : b + 1 < k := by omega
    rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt]
    constructor <;> intro h <;> omega

/-- Reversing index order and swapping components in `Pᵒᵈ` preserves and reflects
`IsStrictAlternatingCycle`. -/
theorem isStrictAlternatingCycle_dual_iff {P : Type u} [PartialOrder P] {k : ℕ}
    (seq : Fin k → P × P) :
    IsStrictAlternatingCycle Pᵒᵈ
      (fun i ↦ (OrderDual.toDual (seq i.rev).2, OrderDual.toDual (seq i.rev).1)) ↔
      IsStrictAlternatingCycle P seq := by
  refine ⟨fun h ↦ ⟨h.1, fun i ↦ ?_, fun i j ↦ ?_⟩, fun h ↦ ⟨h.1, fun i ↦ ?_, fun i j ↦ ?_⟩⟩
  · simpa [Fin.rev_rev, and_comm] using h.2.1 i.rev
  · have hrel := h.2.2 j.rev i.rev
    simp only [OrderDual.toDual_le_toDual, Fin.rev_rev] at hrel
    exact hrel.trans (by
      simpa only [Fin.val_rev] using mod_succ_rev_iff h.1 j.2 i.2)
  · simpa [and_comm] using h.2.1 i.rev
  · have hrel := h.2.2 j.rev i.rev
    simp only [OrderDual.toDual_le_toDual]
    exact hrel.trans (by
      simpa only [Fin.val_rev] using mod_succ_rev_iff h.1 j.2 i.2)

/-- Reversing a strict alternating cycle into the order dual `Pᵒᵈ`. -/
theorem IsStrictAlternatingCycle.dual {P : Type u} [PartialOrder P] {k : ℕ}
    {seq : Fin k → P × P} (h : IsStrictAlternatingCycle P seq) :
    IsStrictAlternatingCycle Pᵒᵈ
      (fun i ↦ (OrderDual.toDual (seq i.rev).2, OrderDual.toDual (seq i.rev).1)) :=
  (isStrictAlternatingCycle_dual_iff seq).mpr h

end AlternatingCycles

/-! ### 3. Reversible Pair Sets and the Trotter–Moore Theorem -/

section ReversibleAndTrotterMoore

/-- A set `S : Set (P × P)` is *reversible* if there exists a linear extension `L` of `P`
reversing every pair in `S` (i.e., `L p.2 p.1 ∧ ¬ L p.1 p.2` for all `p ∈ S`). -/
@[expose]
def IsReversibleSet (P : Type u) [PartialOrder P] (S : Set (P × P)) : Prop :=
  ∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧ ∀ p ∈ S, L p.2 p.1 ∧ ¬ L p.1 p.2

/-- Definitional unfolding of `IsReversibleSet`. -/
lemma isReversibleSet_def (P : Type u) [PartialOrder P] (S : Set (P × P)) :
    IsReversibleSet P S =
      (∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧ ∀ p ∈ S, L p.2 p.1 ∧ ¬ L p.1 p.2) :=
  rfl

/-- Characterization of `IsReversibleSet`. -/
@[grind =]
lemma isReversibleSet_iff {P : Type u} [PartialOrder P] {S : Set (P × P)} :
    IsReversibleSet P S ↔
      ∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧ ∀ p ∈ S, L p.2 p.1 ∧ ¬ L p.1 p.2 :=
  Iff.rfl

/-- Every subset of a reversible set is reversible. -/
theorem IsReversibleSet.mono {P : Type u} [PartialOrder P] {S₁ S₂ : Set (P × P)}
    (hsub : S₁ ⊆ S₂) (h : IsReversibleSet P S₂) : IsReversibleSet P S₁ :=
  let ⟨L, hlin, hle, hrev⟩ := h
  ⟨L, hlin, hle, fun p hp ↦ hrev p (hsub hp)⟩

/-- Every pair `(a, b)` in a reversible set satisfies `¬ a ≤ b`. -/
theorem IsReversibleSet.not_le_of_mem {P : Type u} [PartialOrder P] {S : Set (P × P)}
    (h : IsReversibleSet P S) {p : P × P} (hp : p ∈ S) : ¬ p.1 ≤ p.2 := by
  obtain ⟨_, _, hle, hrev⟩ := h
  exact fun h12 ↦ (hrev p hp).2 (hle p.1 p.2 h12)

/-- The empty set of pairs is always reversible. -/
theorem isReversibleSet_empty (P : Type u) [PartialOrder P] : IsReversibleSet P ∅ := by
  obtain ⟨L, hlin, hle⟩ := Order.exists_linearExtension P
  exact ⟨L, hlin, hle, fun _ hp ↦ False.elim hp⟩

/-- A singleton `{p}` is reversible if and only if `¬ p.1 ≤ p.2`. -/
theorem isReversibleSet_singleton_iff {P : Type u} [PartialOrder P] {p : P × P} :
    IsReversibleSet P {p} ↔ ¬ p.1 ≤ p.2 := by
  refine ⟨fun h ↦ h.not_le_of_mem (Set.mem_singleton p), fun hp ↦ ?_⟩
  obtain ⟨L, hlin, hle, h21, h12⟩ := Order.exists_linearExtension_of_not_le hp
  exact ⟨L, hlin, hle, fun q hq ↦ by rcases hq with rfl; exact ⟨h21, h12⟩⟩

private def PathS {P : Type u} [PartialOrder P] (S : Set (P × P)) :
    List (P × P) → P → P → Prop
  | [], x, y => x ≤ y
  | p :: rest, x, y => p ∈ S ∧ x ≤ p.2 ∧ PathS S rest p.1 y

private lemma pathS_le_left {P : Type u} [PartialOrder P] {S : Set (P × P)} :
    ∀ {L : List (P × P)} {x' x y : P}, x' ≤ x → PathS S L x y → PathS S L x' y
  | [], _, _, _, hxx', hxy => hxx'.trans hxy
  | _ :: _, _, _, _, hxx', ⟨hp, hxp, hrest⟩ => ⟨hp, hxx'.trans hxp, hrest⟩

private lemma pathS_append {P : Type u} [PartialOrder P] {S : Set (P × P)} :
    ∀ {L₁ L₂ : List (P × P)} {x y z : P},
      PathS S L₁ x y → PathS S L₂ y z → PathS S (L₁ ++ L₂) x z
  | [], _, _, _, _, h1, h2 => pathS_le_left h1 h2
  | _ :: _, _, _, _, _, ⟨hp, hxp, hrest⟩, h2 => ⟨hp, hxp, pathS_append hrest h2⟩

private lemma exists_pathS_of_reflTransGen {P : Type u} [PartialOrder P] {S : Set (P × P)}
    {x y : P} (h : Relation.ReflTransGen (fun u v : P ↦ u ≤ v ∨ (v, u) ∈ S) x y) :
    ∃ L : List (P × P), PathS S L x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], le_rfl⟩
  | @head a b hstep _ ih =>
    obtain ⟨L, hL⟩ := ih
    rcases hstep with hab | hmem
    · exact ⟨L, pathS_le_left hab hL⟩
    · exact ⟨(b, a) :: L, hmem, le_rfl, hL⟩

private lemma pathS_props {P : Type u} [PartialOrder P] {S : Set (P × P)} :
    ∀ (L : List (P × P)) {x y : P}, PathS S L x y →
      (∀ i : Fin L.length, L[i.1]'i.2 ∈ S) ∧
        (∀ i : Fin L.length, (hi : i.1 + 1 < L.length) →
          (L[i.1]'i.2).1 ≤ (L[i.1 + 1]'hi).2) ∧
        (∀ hne : 0 < L.length,
          x ≤ (L[0]'hne).2 ∧ (L[L.length - 1]'(Nat.sub_lt hne Nat.one_pos)).1 ≤ y)
  | [], _, _, _ =>
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun hne ↦ absurd hne (Nat.lt_irrefl 0)⟩
  | p :: rest, x, y, ⟨hp, hxp, hrest⟩ => by
    obtain ⟨ihmem, ihstep, ihends⟩ := pathS_props rest hrest
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ hi ↦ ?_, fun _ ↦ ?_⟩
    · cases n with
      | zero => exact hp
      | succ m => exact ihmem ⟨m, Nat.lt_of_succ_lt_succ hn⟩
    · cases n with
      | zero =>
        have hrpos : 0 < rest.length := by simp only [List.length_cons] at hi; omega
        exact (ihends hrpos).1
      | succ m =>
        have hlt1 : m < rest.length := by simp only [List.length_cons] at hn; omega
        have hlt2 : m + 1 < rest.length := by simp only [List.length_cons] at hi; omega
        exact ihstep ⟨m, hlt1⟩ hlt2
    · refine ⟨hxp, ?_⟩
      cases rest with
      | nil => exact hrest
      | cons q rest' =>
        have hrpos : 0 < (q :: rest').length := Nat.zero_lt_succ _
        exact (ihends hrpos).2

private def CyclicSChain (P : Type u) [PartialOrder P] (S : Set (P × P)) (k : ℕ)
    (seq : Fin k → P × P) : Prop :=
  1 ≤ k ∧ (∀ i : Fin k, seq i ∈ S) ∧
    ∀ i : Fin k, (seq i).1 ≤ (seq ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩).2

private lemma mod_succ_add_mod (a b k : ℕ) :
    ((a + b) % k + 1) % k = (a + (b + 1) % k) % k := by
  simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma add_mod_sub_eq {i j k : ℕ} (hi : i < k) (hj : j < k) :
    (i + (j + k - i) % k) % k = j := by
  by_cases hji : i ≤ j
  · have h1 : (j + k - i) % k = j - i := by
      rw [show j + k - i = (j - i) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
  · have h1 : (j + k - i) % k = j + k - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i + (j + k - i) = j + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma exists_strictAlternatingCycle_of_cyclicSChain {P : Type u} [PartialOrder P]
    {S : Set (P × P)} (hS : ∀ p ∈ S, ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1)
    {k₀ : ℕ} {seq₀ : Fin k₀ → P × P} (hc₀ : CyclicSChain P S k₀ seq₀) :
    ∃ (k : ℕ) (seq : Fin k → P × P), (∀ i, seq i ∈ S) ∧ IsStrictAlternatingCycle P seq := by
  classical
  let Pmin : ℕ → Prop := fun k ↦ ∃ seq : Fin k → P × P, CyclicSChain P S k seq
  have hex : ∃ k, Pmin k := ⟨k₀, seq₀, hc₀⟩
  let k := Nat.find hex
  obtain ⟨seq, hk1, hmem, hstep⟩ := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_eq : k = 1 := by omega
    have h0lt : 0 < k := by omega
    have h00 := hstep ⟨0, h0lt⟩
    have hidx0 : (⟨(0 + 1) % k, Nat.mod_lt _ h0lt⟩ : Fin k) = ⟨0, h0lt⟩ :=
      Fin.ext (by simp [hk_eq])
    rw [hidx0] at h00
    exact (hS _ (hmem ⟨0, h0lt⟩)).1 h00
  refine ⟨k, seq, hmem, hk2, fun i ↦ hS _ (hmem i), fun i j ↦ ?_⟩
  refine ⟨fun hij ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hne
    have hkpos : 0 < k := by omega
    let seq' : Fin k → P × P := fun t ↦ seq ⟨(i.1 + t.1) % k, Nat.mod_lt _ hkpos⟩
    have hc' : CyclicSChain P S k seq' := by
      refine ⟨hk1, fun t ↦ hmem _, fun t ↦ ?_⟩
      dsimp [seq']
      have hidx : (⟨((i.1 + t.1) % k + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) =
          ⟨(i.1 + (t.1 + 1) % k) % k, Nat.mod_lt _ hkpos⟩ :=
        Fin.ext (mod_succ_add_mod i.1 t.1 k)
      have hs := hstep ⟨(i.1 + t.1) % k, Nat.mod_lt _ hkpos⟩
      dsimp only at hs
      rw [hidx] at hs
      exact hs
    let d : ℕ := (j.1 + k - i.1) % k
    have hd_lt : d < k := Nat.mod_lt _ hkpos
    have hadd_eq : (i.1 + d) % k = j.1 := add_mod_sub_eq i.2 j.2
    have hd_ne_zero : d ≠ 0 := by
      intro hd0
      rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt i.2] at hadd_eq
      have heqij : j = i := Fin.ext hadd_eq.symm
      exact (hS _ (hmem i)).1 (heqij ▸ hij)
    have hd_ne_one : d ≠ 1 := by
      intro hd1
      rw [hd1] at hadd_eq
      exact hne hadd_eq.symm
    have hd2 : 2 ≤ d := by omega
    let m : ℕ := k - d + 1
    have hm_pos : 0 < m := by omega
    have hm_lt : m < k := by omega
    let idx : Fin m → Fin k := fun t ↦
      if t.1 = 0 then ⟨0, hkpos⟩ else ⟨d + t.1 - 1, by have := t.2; omega⟩
    have hidx_zero : idx ⟨0, hm_pos⟩ = ⟨0, hkpos⟩ :=
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hidx_pos : ∀ {t : Fin m}, t.1 ≠ 0 →
        idx t = ⟨d + t.1 - 1, by have := t.2; omega⟩ := fun ht ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h ht
    let seq'' : Fin m → P × P := fun t ↦ seq' (idx t)
    have hchord : (seq' ⟨0, hkpos⟩).1 ≤ (seq' ⟨d, hd_lt⟩).2 := by
      dsimp [seq']
      have hi0 : (⟨i.1 % k, Nat.mod_lt _ hkpos⟩ : Fin k) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.2)
      have hjd : (⟨(i.1 + d) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = j := Fin.ext hadd_eq
      rw [hi0, hjd]
      exact hij
    have hc'' : CyclicSChain P S m seq'' := by
      refine ⟨by omega, fun t ↦ hc'.2.1 (idx t), fun t ↦ ?_⟩
      dsimp [seq'']
      by_cases ht0 : t.1 = 0
      · have h0 : idx t = ⟨0, hkpos⟩ := ite_eq_left_iff.mpr fun h ↦ absurd ht0 h
        have h1val : (t.1 + 1) % m = 1 := by
          rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
        have h1 : idx ⟨(t.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ = ⟨d, hd_lt⟩ := by
          rw [hidx_pos (by dsimp; omega)]
          exact Fin.ext (by dsimp; omega)
        rw [h0, h1]
        exact hchord
      · by_cases htlast : t.1 + 1 < m
        · have hmod : (t.1 + 1) % m = t.1 + 1 := Nat.mod_eq_of_lt htlast
          have hcur : idx t = ⟨d + t.1 - 1, by have := t.2; omega⟩ := hidx_pos ht0
          have hnxt : idx ⟨(t.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ = ⟨d + t.1, by omega⟩ := by
            rw [hidx_pos (by dsimp; omega)]
            exact Fin.ext (by dsimp; omega)
          have hstep' := hc'.2.2 (idx t)
          have hidx_eq : (⟨((idx t : ℕ) + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) =
              ⟨d + t.1, by omega⟩ := by
            refine Fin.ext ?_
            rw [hcur]
            dsimp only
            rw [show d + t.1 - 1 + 1 = d + t.1 by omega, Nat.mod_eq_of_lt (by omega)]
          rw [hcur, hnxt, ← hidx_eq, ← hcur]
          exact hstep'
        · have hteq : t.1 + 1 = m := by have := t.2; omega
          have hmod : (t.1 + 1) % m = 0 := by rw [hteq, Nat.mod_self]
          have hcur : idx t = ⟨k - 1, by omega⟩ := by
            rw [hidx_pos ht0]
            exact Fin.ext (by dsimp; omega)
          have hnxt : idx ⟨(t.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ = ⟨0, hkpos⟩ := by
            have h0eq : (⟨(t.1 + 1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ :=
              Fin.ext hmod
            rw [h0eq, hidx_zero]
          have hstep' := hc'.2.2 ⟨k - 1, by omega⟩
          have hidx_eq : (⟨(k - 1 + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = ⟨0, hkpos⟩ :=
            Fin.ext (by simp [show k - 1 + 1 = k by omega])
          rw [hcur, hnxt, ← hidx_eq]
          exact hstep'
    have hle := Nat.find_min' hex ⟨seq'', hc''⟩
    omega
  · have hj_eq : j = ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hj
    rw [hj_eq]
    exact hstep i

/-- **Trotter–Moore theorem**: a set `S` of incomparable pairs in a partial order `P` (of arbitrary
cardinality and universe) is reversible in a single linear extension if and only if `S` contains no
strict alternating cycle. -/
theorem trotterMoore_strictAlternatingCycle_iff_realizable
    {P : Type u} [PartialOrder P] {S : Set (P × P)}
    (hS : ∀ p ∈ S, ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1) :
    IsReversibleSet P S ↔
      ¬ ∃ (k : ℕ) (seq : Fin k → P × P), (∀ i, seq i ∈ S) ∧ IsStrictAlternatingCycle P seq := by
  constructor
  · rintro ⟨L, hlin, hle, hrev⟩ ⟨k, seq, hmem, hcyc⟩
    have hk2 : 2 ≤ k := hcyc.1
    have hkpos : 0 < k := by omega
    have hstep_snd : ∀ i : Fin k,
        L (seq i).2 (seq ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ hkpos⟩).2 := by
      intro i
      have h1 := (hrev (seq i) (hmem i)).1
      have h2 := hle _ _ ((hcyc.2.2 i ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ hkpos⟩).mpr rfl)
      exact hlin.trans _ _ _ h1 h2
    have hwalk : ∀ (m : ℕ) (i : Fin k),
        L (seq i).2 (seq ⟨((i : ℕ) + m) % k, Nat.mod_lt _ hkpos⟩).2 := by
      intro m
      induction m with
      | zero =>
        intro i
        have hi : (⟨((i : ℕ) + 0) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = i :=
          Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
        rw [hi]
        exact hlin.refl _
      | succ m ih =>
        intro i
        have hstep_m := hstep_snd ⟨((i : ℕ) + m) % k, Nat.mod_lt _ hkpos⟩
        have hidx : (⟨((i.1 + m) % k + 1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) =
            ⟨(i.1 + (m + 1)) % k, Nat.mod_lt _ hkpos⟩ :=
          Fin.ext (by
            dsimp
            rw [Nat.add_mod ((i.1 + m) % k) 1 k, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        rw [hidx] at hstep_m
        exact hlin.trans _ _ _ (ih i) hstep_m
    have h10 := hwalk (k - 1) ⟨1, by omega⟩
    have h10_idx : (⟨(1 + (k - 1)) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = ⟨0, hkpos⟩ :=
      Fin.ext (by simp [show 1 + (k - 1) = k by omega])
    rw [h10_idx] at h10
    have h01 : L (seq ⟨0, hkpos⟩).1 (seq ⟨1, by omega⟩).2 :=
      hle _ _ ((hcyc.2.2 ⟨0, hkpos⟩ ⟨1, by omega⟩).mpr (by simp [Nat.mod_eq_of_lt hk2]))
    exact (hrev _ (hmem ⟨0, hkpos⟩)).2 (hlin.trans _ _ _ h01 h10)
  · intro hno
    let stepRel : P → P → Prop := fun u v ↦ u ≤ v ∨ (v, u) ∈ S
    let R : P → P → Prop := Relation.ReflTransGen stepRel
    have hR_le : ((· ≤ ·) : P → P → Prop) ≤ R :=
      fun _ _ h ↦ Relation.ReflTransGen.single (Or.inl h)
    have hR_antisymm : ∀ a b : P, R a b → R b a → a = b := by
      intro a b hab hba
      by_contra hne
      obtain ⟨L₁, hL₁⟩ := exists_pathS_of_reflTransGen hab
      obtain ⟨L₂, hL₂⟩ := exists_pathS_of_reflTransGen hba
      have hL12 : PathS S (L₁ ++ L₂) a a := pathS_append hL₁ hL₂
      have hne_nil : L₁ ++ L₂ ≠ [] := by
        intro hnil
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
        exact hne (le_antisymm hL₁ hL₂)
      have hpos : 0 < (L₁ ++ L₂).length := List.length_pos_iff.mpr hne_nil
      obtain ⟨hmemL, hstepL, hendsL⟩ := pathS_props (L₁ ++ L₂) hL12
      let k := (L₁ ++ L₂).length
      let seq : Fin k → P × P := fun i ↦ (L₁ ++ L₂)[i.1]'i.2
      have hcyc : CyclicSChain P S k seq := by
        refine ⟨hpos, hmemL, fun i ↦ ?_⟩
        dsimp [seq]
        by_cases hi : i.1 + 1 < k
        · simpa only [Nat.mod_eq_of_lt hi] using hstepL i hi
        · have hi_eq : i.1 = (L₁ ++ L₂).length - 1 := by have := i.2; omega
          have hmod0 : (i.1 + 1) % k = 0 := by
            rw [show i.1 + 1 = k by have := i.2; omega, Nat.mod_self]
          have hlhs : ((L₁ ++ L₂)[i.1]'i.2).1 =
              ((L₁ ++ L₂)[(L₁ ++ L₂).length - 1]'(Nat.sub_lt hpos Nat.one_pos)).1 := by
            congr 2
          have hrhs : ((L₁ ++ L₂)[(i.1 + 1) % k]'(Nat.mod_lt _ hpos)).2 =
              ((L₁ ++ L₂)[0]'hpos).2 := by
            congr 2
          rw [hlhs, hrhs]
          exact (hendsL hpos).2.trans (hendsL hpos).1
      exact hno (exists_strictAlternatingCycle_of_cyclicSChain hS hcyc)
    have hpo : IsPartialOrder P R :=
      { refl := fun _ ↦ Relation.ReflTransGen.refl
        trans := fun _ _ _ ↦ Relation.ReflTransGen.trans
        antisymm := hR_antisymm }
    obtain ⟨L, hlin, hRL⟩ := extend_partialOrder R
    refine ⟨L, hlin, hR_le.trans hRL, fun p hp ↦ ?_⟩
    have hp21 : L p.2 p.1 := hRL p.2 p.1 (Relation.ReflTransGen.single (Or.inr hp))
    refine ⟨hp21, fun hp12 ↦ ?_⟩
    have heq : p.1 = p.2 := hlin.antisymm p.1 p.2 hp12 hp21
    exact (hS p hp).1 (le_of_eq heq)

/-- Covering all ordered incomparable pairs of `P` by `d` reversible sets (when `1 ≤ d` or
`Subsingleton P`) implies `posetOrderDimension P ≤ d`. -/
theorem posetOrderDimension_le_of_reversible_cover {P : Type u} [PartialOrder P] {d : ℕ}
    (hd : 1 ≤ d ∨ Subsingleton P) (S : Fin d → Set (P × P))
    (hrev : ∀ i, IsReversibleSet P (S i))
    (hcov : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → ∃ i, (x, y) ∈ S i) :
    posetOrderDimension P ≤ d := by
  classical
  rcases hd with hd1 | hsub
  · choose L hL using hrev
    refine posetOrderDimension_le_coe_iff_exists_isRealizer.mpr ⟨L, ?_⟩
    refine Order.IsRealizer.of_forall_isLinearOrder (fun i ↦ (hL i).1) fun x y ↦
      ⟨fun hxy i ↦ (hL i).2.1 x y hxy, fun hall ↦ ?_⟩
    by_contra hnxy
    by_cases hnyx : y ≤ x
    · let i0 : Fin d := ⟨0, hd1⟩
      have heq := (hL i0).1.antisymm x y (hall i0) ((hL i0).2.1 y x hnyx)
      exact hnxy (le_of_eq heq)
    · obtain ⟨i, hi⟩ := hcov x y hnxy hnyx
      exact ((hL i).2.2 (x, y) hi).2 (hall i)
  · rw [posetOrderDimension_def, Order.orderDim_of_subsingleton P]
    exact bot_le

/-- Characterization of `posetOrderDimension P ≤ d` via covering ordered incomparable pairs by `d`
reversible sets (when `1 ≤ d` or `Subsingleton P`). -/
theorem posetOrderDimension_le_coe_iff_exists_reversible_cover {P : Type u} [PartialOrder P]
    {d : ℕ} (hd : 1 ≤ d ∨ Subsingleton P) :
    posetOrderDimension P ≤ d ↔
      ∃ S : Fin d → Set (P × P), (∀ i, IsReversibleSet P (S i)) ∧
        ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x → ∃ i, (x, y) ∈ S i := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hrev, hcov⟩ ↦
    posetOrderDimension_le_of_reversible_cover hd S hrev hcov⟩
  obtain ⟨L, hL⟩ := posetOrderDimension_le_coe_iff_exists_isRealizer.mp h
  refine ⟨fun i ↦ {p : P × P | ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1 ∧ L i p.2 p.1 ∧ ¬ L i p.1 p.2},
    fun i ↦ ⟨L i, hL.isLinearOrder i, fun x y hxy ↦ hL.le_of_le i hxy,
      fun p hp ↦ ⟨hp.2.2.1, hp.2.2.2⟩⟩, fun x y hnxy hnyx ↦ ?_⟩
  obtain ⟨i, h1, h2⟩ := hL.exists_swap_of_not_le hnxy
  exact ⟨i, hnxy, hnyx, h1, h2⟩

end ReversibleAndTrotterMoore

/-! ### 4. Standard Examples $S_n$ -/

section StandardExamples

/-- In `Order.StandardExample n`, any two distinct indices `i ≠ j` yield a length-$2$ strict
alternating cycle `[(atom i, coatom i), (atom j, coatom j)]`. -/
theorem standardExample_pair_strictAlternatingCycle {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsStrictAlternatingCycle (Order.StandardExample n)
      (fun t : Fin 2 ↦
        if t = 0 then (Order.StandardExample.atom i, Order.StandardExample.coatom i)
        else (Order.StandardExample.atom j, Order.StandardExample.coatom j)) := by
  refine ⟨le_rfl, fun t ↦ ?_, fun s t ↦ ?_⟩
  · fin_cases t <;> simp
  · fin_cases s <;> fin_cases t <;> simp [hij, hij.symm]

/-- Direct lower bound `n ≤ posetOrderDimension (Order.StandardExample n)` for every `n : ℕ`
proved via `trotterMoore_strictAlternatingCycle_iff_realizable` and pigeonhole. -/
theorem coe_le_standardExamplePoset_orderDim (n : ℕ) :
    (n : ℕ∞) ≤ posetOrderDimension (Order.StandardExample n) := by
  by_contra hlt
  have hlt' : posetOrderDimension (Order.StandardExample n) < n := lt_of_not_ge hlt
  obtain ⟨d, hd_eq, hdn⟩ :
      ∃ d : ℕ, (d : ℕ∞) = posetOrderDimension (Order.StandardExample n) ∧ d < n := by
    have hlt_top : posetOrderDimension (Order.StandardExample n) < ⊤ :=
      lt_of_lt_of_le hlt' le_top
    lift posetOrderDimension (Order.StandardExample n) to ℕ using hlt_top.ne with d hd
    exact ⟨d, rfl, Nat.cast_lt.mp hlt'⟩
  obtain ⟨L, hL⟩ :=
    posetOrderDimension_le_coe_iff_exists_isRealizer.mp (le_of_eq hd_eq.symm)
  have hchoose : ∀ i : Fin n, ∃ r : Fin d,
      L r (Order.StandardExample.coatom i) (Order.StandardExample.atom i) ∧
        ¬ L r (Order.StandardExample.atom i) (Order.StandardExample.coatom i) := fun i ↦
    hL.exists_swap_of_not_le (by simp)
  choose c hc using hchoose
  obtain ⟨i, j, hij, hcij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt c (by simpa using hdn)
  let r := c i
  let seq : Fin 2 → Order.StandardExample n × Order.StandardExample n := fun t ↦
    if t = 0 then (Order.StandardExample.atom i, Order.StandardExample.coatom i)
    else (Order.StandardExample.atom j, Order.StandardExample.coatom j)
  let S : Set (Order.StandardExample n × Order.StandardExample n) :=
    {(Order.StandardExample.atom i, Order.StandardExample.coatom i),
      (Order.StandardExample.atom j, Order.StandardExample.coatom j)}
  have hS : ∀ p ∈ S, ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1 := by
    intro p hp
    rcases hp with rfl | rfl <;> simp
  have hrev : IsReversibleSet (Order.StandardExample n) S := by
    refine ⟨L r, hL.isLinearOrder r, fun x y hxy ↦ hL.le_of_le r hxy, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl
    · exact hc i
    · simpa [r, hcij] using hc j
  have hno := (trotterMoore_strictAlternatingCycle_iff_realizable hS).mp hrev
  refine hno ⟨2, seq, fun t ↦ ?_, standardExample_pair_strictAlternatingCycle hij⟩
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact order dimension of the standard examples:
`posetOrderDimension (Order.StandardExample n) = n` for every `2 ≤ n`. -/
theorem standardExamplePoset_orderDim_eq_n {n : ℕ} (hn : 2 ≤ n) :
    posetOrderDimension (Order.StandardExample n) = n := by
  rw [← coe_posetDim_eq_posetOrderDimension (Order.StandardExample n),
    Order.posetDim_standardExample hn]

/-- Exact order dimension of the standard examples for `3 ≤ n`. -/
theorem standardExamplePoset_orderDim_eq_n_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    posetOrderDimension (Order.StandardExample n) = n :=
  standardExamplePoset_orderDim_eq_n (by omega)

end StandardExamples

/-! ### 5. Ore's Dimension-2 Theorem -/

section OreTheorem

private lemma compl_comparabilityGraph_adj {P : Type u} [PartialOrder P] {x y : P} :
    (Order.comparabilityGraph P)ᶜ.Adj x y ↔ ¬ x ≤ y ∧ ¬ y ≤ x := by
  rw [SimpleGraph.compl_adj, Order.comparabilityGraph_adj]
  constructor
  · rintro ⟨hne, hnot⟩
    push Not at hnot
    exact ⟨fun hxy ↦ hnot.1 (lt_of_le_of_ne hxy hne),
      fun hyx ↦ hnot.2 (lt_of_le_of_ne hyx hne.symm)⟩
  · rintro ⟨hnxy, hnyx⟩
    refine ⟨fun heq ↦ hnxy (le_of_eq heq), ?_⟩
    rintro (h | h)
    · exact hnxy h.le
    · exact hnyx h.le

private lemma isPartialOrder_le_or_transOrient {P : Type u} [PartialOrder P]
    (ρ : (Order.comparabilityGraph P)ᶜ.TransitiveOrientation) :
    IsPartialOrder P (fun x y ↦ x ≤ y ∨ ρ.toDigraph.Adj x y) where
  refl _ := Or.inl le_rfl
  trans x y z hxy hyz := by
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · exact Or.inl (hxy.trans hyz)
    · by_cases hxz : x ≤ z
      · exact Or.inl hxz
      · have hzx : ¬ z ≤ x := fun h ↦
          (compl_comparabilityGraph_adj.mp (ρ.adj_of_toDigraph_adj hyz)).2 (h.trans hxy)
        have hadj := compl_comparabilityGraph_adj.mpr ⟨hxz, hzx⟩
        rcases ρ.adj_iff_or_rev.mp hadj with hxz_adj | hzx_adj
        · exact Or.inr hxz_adj
        · exfalso
          have hyx_adj := ρ.trans hyz hzx_adj
          exact (compl_comparabilityGraph_adj.mp (ρ.adj_of_toDigraph_adj hyx_adj)).2 hxy
    · by_cases hxz : x ≤ z
      · exact Or.inl hxz
      · have hzx : ¬ z ≤ x := fun h ↦
          (compl_comparabilityGraph_adj.mp (ρ.adj_of_toDigraph_adj hxy)).2 (hyz.trans h)
        have hadj := compl_comparabilityGraph_adj.mpr ⟨hxz, hzx⟩
        rcases ρ.adj_iff_or_rev.mp hadj with hxz_adj | hzx_adj
        · exact Or.inr hxz_adj
        · exfalso
          have hzy_adj := ρ.trans hzx_adj hxy
          exact (compl_comparabilityGraph_adj.mp (ρ.adj_of_toDigraph_adj hzy_adj)).2 hyz
    · exact Or.inr (ρ.trans hxy hyz)
  antisymm x y hxy hyx := by
    rcases hxy with hxy | hxy <;> rcases hyx with hyx | hyx
    · exact le_antisymm hxy hyx
    · exact ((compl_comparabilityGraph_adj.mp (ρ.adj_of_toDigraph_adj hyx)).2 hxy).elim
    · exact ((compl_comparabilityGraph_adj.mp (ρ.adj_of_toDigraph_adj hxy)).2 hyx).elim
    · exact (ρ.not_adj_symm hxy hyx).elim

/-- **Unconditional Ore characterization**: for any partial order `P : Type u` (not necessarily
countable), `posetOrderDimension P ≤ 2` if and only if the incomparability graph
`(Order.comparabilityGraph P)ᶜ` is a comparability graph (transitively orientable). -/
theorem posetOrderDimension_le_two_iff_isComparabilityGraph_compl
    {P : Type u} [PartialOrder P] :
    posetOrderDimension P ≤ 2 ↔ (Order.comparabilityGraph P)ᶜ.IsComparabilityGraph := by
  constructor
  · intro hdim
    obtain ⟨L, hL⟩ := posetOrderDimension_le_coe_iff_exists_isRealizer.mp hdim
    let D : Digraph P :=
      { Adj := fun x y ↦ ¬ x ≤ y ∧ ¬ y ≤ x ∧ L 0 x y ∧ L 1 y x }
    refine SimpleGraph.isComparabilityGraph_iff.mpr ⟨D, ?_⟩
    refine ⟨?_, fun x y z hxy hyz ↦ ?_⟩
    · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext x y
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
        intro hxy hyx
        exact hxy.1 (le_of_eq ((hL.isLinearOrder 0).antisymm x y hxy.2.2.1 hyx.2.2.1))
      · ext x y
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
          compl_comparabilityGraph_adj]
        constructor
        · rintro (h | h)
          · exact ⟨h.1, h.2.1⟩
          · exact ⟨h.2.1, h.1⟩
        · rintro ⟨hnxy, hnyx⟩
          rcases (hL.isLinearOrder 0).total x y with h0xy | h0yx <;>
            rcases (hL.isLinearOrder 1).total x y with h1xy | h1yx
          · exfalso
            apply hnxy
            refine hL.le_iff.mpr fun i ↦ ?_
            fin_cases i
            · exact h0xy
            · exact h1xy
          · exact Or.inl ⟨hnxy, hnyx, h0xy, h1yx⟩
          · exact Or.inr ⟨hnyx, hnxy, h0yx, h1xy⟩
          · exfalso
            apply hnyx
            refine hL.le_iff.mpr fun i ↦ ?_
            fin_cases i
            · exact h0yx
            · exact h1yx
    · have h0xz : L 0 x z := (hL.isLinearOrder 0).trans x y z hxy.2.2.1 hyz.2.2.1
      have h1zx : L 1 z x := (hL.isLinearOrder 1).trans z y x hyz.2.2.2 hxy.2.2.2
      refine ⟨fun hxz ↦ ?_, fun hzx ↦ ?_, h0xz, h1zx⟩
      · have heqxz : x = z := (hL.isLinearOrder 1).antisymm x z (hL.le_of_le 1 hxz) h1zx
        have heqxy : x = y :=
          (hL.isLinearOrder 0).antisymm x y hxy.2.2.1 (heqxz ▸ hyz.2.2.1)
        exact hxy.1 (le_of_eq heqxy)
      · have heqxz : x = z := (hL.isLinearOrder 0).antisymm x z h0xz (hL.le_of_le 0 hzx)
        have heqxy : x = y :=
          (hL.isLinearOrder 1).antisymm x y (heqxz ▸ hyz.2.2.2) hxy.2.2.2
        exact hxy.1 (le_of_eq heqxy)
  · intro hcomp
    obtain ⟨ρ⟩ := (SimpleGraph.isComparabilityGraph_def _).mp hcomp
    have hpo0 : IsPartialOrder P (fun x y ↦ x ≤ y ∨ ρ.toDigraph.Adj x y) :=
      isPartialOrder_le_or_transOrient ρ
    have hpo1 : IsPartialOrder P (fun x y ↦ x ≤ y ∨ ρ.reverse.toDigraph.Adj x y) :=
      isPartialOrder_le_or_transOrient ρ.reverse
    obtain ⟨L₀, hlin₀, hle₀⟩ := extend_partialOrder (fun x y ↦ x ≤ y ∨ ρ.toDigraph.Adj x y)
    obtain ⟨L₁, hlin₁, hle₁⟩ :=
      extend_partialOrder (fun x y ↦ x ≤ y ∨ ρ.reverse.toDigraph.Adj x y)
    let L : Fin 2 → P → P → Prop := fun i ↦ if i = 0 then L₀ else L₁
    refine posetOrderDimension_le_coe_iff_exists_isRealizer.mpr ⟨L, ?_⟩
    refine Order.IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)
    · fin_cases i
      · exact hlin₀
      · exact hlin₁
    · constructor
      · intro hxy i
        fin_cases i
        · exact hle₀ x y (Or.inl hxy)
        · exact hle₁ x y (Or.inl hxy)
      · intro hall
        by_contra hnxy
        have hL0xy : L₀ x y := hall 0
        have hL1xy : L₁ x y := hall 1
        by_cases hnyx : y ≤ x
        · exact hnxy (le_of_eq (hlin₀.antisymm x y hL0xy (hle₀ y x (Or.inl hnyx))))
        · have hadj := compl_comparabilityGraph_adj.mpr ⟨hnxy, hnyx⟩
          rcases ρ.adj_iff_or_rev.mp hadj with hxy_adj | hyx_adj
          · have hL1yx : L₁ y x := hle₁ y x (Or.inr hxy_adj)
            exact hnxy (le_of_eq (hlin₁.antisymm x y hL1xy hL1yx))
          · have hL0yx : L₀ y x := hle₀ y x (Or.inr hyx_adj)
            exact hnxy (le_of_eq (hlin₀.antisymm x y hL0xy hL0yx))

private theorem exists_orderEmbedding_real_of_countable_linearOrder
    (α : Type u) [LinearOrder α] [Countable α] :
    Nonempty (α ↪o ℝ) := by
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (α := α) (β := ℚ)
  refine ⟨⟨⟨fun x ↦ ((f x : ℚ) : ℝ), fun a b hab ↦ ?_⟩, ?_⟩⟩
  · have hq : f a = f b := Rat.cast_inj.mp hab
    exact f.injective hq
  · intro a b
    change ((f a : ℚ) : ℝ) ≤ ((f b : ℚ) : ℝ) ↔ a ≤ b
    rw [Rat.cast_le]
    exact f.map_rel_iff

private lemma isLinearOrder_lexExtension {P : Type u} {γ : Type v} [LinearOrder γ]
    (M : P → P → Prop) (hMlin : IsLinearOrder P M) (g : P → γ) :
    IsLinearOrder P (fun x y ↦ g x < g y ∨ (g x = g y ∧ M x y)) where
  refl x := Or.inr ⟨rfl, hMlin.refl x⟩
  trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨heqxy, hmxy⟩ <;> rcases hyz with hyz | ⟨heqyz, hmyz⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inl (heqyz ▸ hxy)
    · exact Or.inl (heqxy.symm ▸ hyz)
    · exact Or.inr ⟨heqxy.trans heqyz, hMlin.trans x y z hmxy hmyz⟩
  antisymm x y hxy hyx := by
    rcases hxy with hxy | ⟨heqxy, hmxy⟩ <;> rcases hyx with hyx | ⟨heqyx, hmyx⟩
    · exact (lt_asymm hxy hyx).elim
    · exact (lt_irrefl _ (heqyx ▸ hxy)).elim
    · exact (lt_irrefl _ (heqxy ▸ hyx)).elim
    · exact hMlin.antisymm x y hmxy hmyx
  total x y := by
    rcases lt_trichotomy (g x) (g y) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases hMlin.total x y with hmxy | hmyx
      · exact Or.inl (Or.inr ⟨heq, hmxy⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hmyx⟩)
    · exact Or.inr (Or.inl hgt)

/-- Any partial order `P : Type u` embedding into a product `α × β` of two linear orders (across
arbitrary universes) has `posetOrderDimension P ≤ 2`, proved by extending each coordinate
lexicographically with a single Szpilrajn linear extension of `P`. -/
theorem posetOrderDimension_le_two_of_orderEmbedding_prod_linearOrder
    {P : Type u} {α : Type*} {β : Type*} [PartialOrder P] [LinearOrder α] [LinearOrder β]
    (f : P ↪o α × β) :
    posetOrderDimension P ≤ 2 := by
  obtain ⟨M, hMlin, hMle⟩ := Order.exists_linearExtension P
  let L₀ : P → P → Prop := fun x y ↦ (f x).1 < (f y).1 ∨ ((f x).1 = (f y).1 ∧ M x y)
  let L₁ : P → P → Prop := fun x y ↦ (f x).2 < (f y).2 ∨ ((f x).2 = (f y).2 ∧ M x y)
  let L : Fin 2 → P → P → Prop := fun i ↦ if i = 0 then L₀ else L₁
  refine posetOrderDimension_le_coe_iff_exists_isRealizer.mpr ⟨L, ?_⟩
  refine Order.IsRealizer.of_forall_isLinearOrder (fun i ↦ ?_) (fun x y ↦ ?_)
  · fin_cases i
    · exact isLinearOrder_lexExtension M hMlin (fun x ↦ (f x).1)
    · exact isLinearOrder_lexExtension M hMlin (fun x ↦ (f x).2)
  · constructor
    · intro hxy i
      have hfx : f x ≤ f y := f.map_rel_iff.mpr hxy
      rw [Prod.le_def] at hfx
      have hm : M x y := hMle x y hxy
      fin_cases i
      · rcases lt_or_eq_of_le hfx.1 with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hm⟩
      · rcases lt_or_eq_of_le hfx.2 with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hm⟩
    · intro hall
      have h0 : L₀ x y := hall 0
      have h1 : L₁ x y := hall 1
      have hfx1 : (f x).1 ≤ (f y).1 := by
        rcases h0 with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      have hfx2 : (f x).2 ≤ (f y).2 := by
        rcases h1 with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact f.map_rel_iff.mp (Prod.le_def.mpr ⟨hfx1, hfx2⟩)

private structure ChainCopy (P : Type u) (_r : P → P → Prop) : Type u where
  val : P

@[instance_reducible]
private noncomputable def linearOrderChainCopy {P : Type u} {r : P → P → Prop}
    (hr : IsLinearOrder P r) : LinearOrder (ChainCopy P r) where
  le a b := r a.val b.val
  le_refl a := hr.refl a.val
  le_trans a b c := hr.trans a.val b.val c.val
  le_antisymm a b hab hba := by
    cases a; cases b; congr; exact hr.antisymm _ _ hab hba
  le_total a b := hr.total a.val b.val
  toDecidableLE := Classical.decRel _

/-- **Ore's theorem (countable case)**: for any countable partial order `P : Type u`, the
following are equivalent:
1. `posetOrderDimension P ≤ 2`;
2. `(Order.comparabilityGraph P)ᶜ` is a comparability graph;
3. `P` embeds order-preservingly into `ℝ × ℝ`. -/
theorem ore_orderDim_le_two_tfae (P : Type u) [PartialOrder P] [Countable P] :
    List.TFAE
      [posetOrderDimension P ≤ 2,
       (Order.comparabilityGraph P)ᶜ.IsComparabilityGraph,
       Nonempty (P ↪o ℝ × ℝ)] := by
  classical
  tfae_have 1 ↔ 2 := posetOrderDimension_le_two_iff_isComparabilityGraph_compl
  tfae_have 1 → 3 := by
    intro hdim
    obtain ⟨L, hL⟩ := posetOrderDimension_le_coe_iff_exists_isRealizer.mp hdim
    let inst0 : LinearOrder (ChainCopy P (L 0)) := linearOrderChainCopy (hL.isLinearOrder 0)
    let inst1 : LinearOrder (ChainCopy P (L 1)) := linearOrderChainCopy (hL.isLinearOrder 1)
    have hcnt0 : Countable (ChainCopy P (L 0)) :=
      Countable.of_equiv P ⟨ChainCopy.mk, ChainCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcnt1 : Countable (ChainCopy P (L 1)) :=
      Countable.of_equiv P ⟨ChainCopy.mk, ChainCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    obtain ⟨f0⟩ := @exists_orderEmbedding_real_of_countable_linearOrder
      (ChainCopy P (L 0)) inst0 hcnt0
    obtain ⟨f1⟩ := @exists_orderEmbedding_real_of_countable_linearOrder
      (ChainCopy P (L 1)) inst1 hcnt1
    refine ⟨OrderEmbedding.ofMapLEIff (fun x ↦ (f0 ⟨x⟩, f1 ⟨x⟩)) fun x y ↦ ?_⟩
    rw [Prod.le_def]
    have hf0 : f0 ⟨x⟩ ≤ f0 ⟨y⟩ ↔ L 0 x y := f0.map_rel_iff
    have hf1 : f1 ⟨x⟩ ≤ f1 ⟨y⟩ ↔ L 1 x y := f1.map_rel_iff
    rw [hf0, hf1]
    constructor
    · rintro ⟨h0, h1⟩
      refine hL.le_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact h0
      · exact h1
    · intro hxy
      exact ⟨hL.le_of_le 0 hxy, hL.le_of_le 1 hxy⟩
  tfae_have 3 → 1 := by
    rintro ⟨f⟩
    exact posetOrderDimension_le_two_of_orderEmbedding_prod_linearOrder f
  tfae_finish

end OreTheorem

/-! ### 6. Hiraguchi's Bounds -/

section HiraguchiBounds

/-- Unconditional single-element removal bound for `posetOrderDimension`:
$\dim(P) \le \max(1, \dim(P \setminus \{x\})) + 1$. -/
theorem hiraguchi_orderDim_le_remove_max_one_add_one {P : Type u} [PartialOrder P] [Finite P]
    (x : P) :
    posetOrderDimension P ≤ max 1 (posetOrderDimension {y : P // y ≠ x}) + 1 := by
  have h := Order.posetDim_le_max_one_add_one_sub x
  rw [← coe_posetDim_eq_posetOrderDimension P,
    ← coe_posetDim_eq_posetOrderDimension {y : P // y ≠ x}]
  have hmax : ((max 1 (Order.posetDim {y : P // y ≠ x}) : ℕ) : ℕ∞) =
      max 1 (Order.posetDim {y : P // y ≠ x} : ℕ∞) := by
    have hm : Monotone ((↑) : ℕ → ℕ∞) := fun _ _ hab ↦ Nat.cast_le.mpr hab
    simpa only [Nat.cast_one] using hm.map_max (a := 1) (b := Order.posetDim {y : P // y ≠ x})
  have hcast : ((max 1 (Order.posetDim {y : P // y ≠ x}) + 1 : ℕ) : ℕ∞) =
      max 1 (Order.posetDim {y : P // y ≠ x} : ℕ∞) + 1 := by
    rw [ENat.natCast_add, hmax, Nat.cast_one]
  rw [← hcast]
  exact Nat.cast_le.mpr h

/-- **Single-point removal theorem**: for any finite partial order `P` with `3 ≤ Nat.card P` and any
element `x : P`, removing `x` decreases order dimension by at most `1`. -/
theorem hiraguchi_orderDim_le_remove_add_one {P : Type u} [PartialOrder P] [Finite P]
    (x : P) (hcard : 3 ≤ Nat.card P) :
    posetOrderDimension P ≤ posetOrderDimension {y : P // y ≠ x} + 1 := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hcard
  have h := Order.posetDim_le_sub_add_one x hcard
  rw [← coe_posetDim_eq_posetOrderDimension P,
    ← coe_posetDim_eq_posetOrderDimension {y : P // y ≠ x}, ← Nat.cast_one, ← Nat.cast_add]
  exact Nat.cast_le.mpr h

/-- **Hiraguchi's inequality (1951)**: every finite partial order `P` with `4 ≤ Fintype.card P`
satisfies `posetOrderDimension P ≤ ((Fintype.card P / 2 : ℕ) : ℕ∞)`. -/
theorem hiraguchi_orderDim_le_halfCard {P : Type u} [PartialOrder P] [Fintype P]
    (hcard : 4 ≤ Fintype.card P) :
    posetOrderDimension P ≤ ((Fintype.card P / 2 : ℕ) : ℕ∞) := by
  rw [← coe_posetDim_eq_posetOrderDimension P]
  exact Nat.cast_le.mpr (Order.posetDim_le_half_card hcard)

/-- `Nat.card` form of Hiraguchi's inequality for finite partial orders with `4 ≤ Nat.card P`. -/
theorem hiraguchi_orderDim_le_half_natCard {P : Type u} [PartialOrder P] [Finite P]
    (hcard : 4 ≤ Nat.card P) :
    posetOrderDimension P ≤ ((Nat.card P / 2 : ℕ) : ℕ∞) := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card] at hcard ⊢
  exact hiraguchi_orderDim_le_halfCard hcard

end HiraguchiBounds

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `[(atom 0, coatom 0), (atom 1, coatom 1)]` is a strict alternating cycle
of length `2` in `Order.StandardExample 3`. -/
private theorem witness_strictAlternatingCycle_standardExample_three :
    ∃ seq : Fin 2 → Order.StandardExample 3 × Order.StandardExample 3,
      IsStrictAlternatingCycle (Order.StandardExample 3) seq :=
  ⟨fun t ↦ if t = 0 then (Order.StandardExample.atom 0, Order.StandardExample.coatom 0)
    else (Order.StandardExample.atom 1, Order.StandardExample.coatom 1),
    standardExample_pair_strictAlternatingCycle (by decide : (0 : Fin 3) ≠ 1)⟩

/-- Negative witness separating `IsAlternatingPairSeq` from `IsStrictAlternatingCycle`: in
`Order.StandardExample 3`, the length-`3` sequence `i ↦ (atom i, coatom i)` is an alternating pair
sequence that fails chordlessness and hence is not a strict alternating cycle. -/
private theorem witness_alternatingPairSeq_not_strictAlternatingCycle_standardExample_three :
    IsAlternatingPairSeq (Order.StandardExample 3)
        (fun i : Fin 3 ↦ (Order.StandardExample.atom i, Order.StandardExample.coatom i)) ∧
      ¬ IsStrictAlternatingCycle (Order.StandardExample 3)
        (fun i : Fin 3 ↦ (Order.StandardExample.atom i, Order.StandardExample.coatom i)) := by
  refine ⟨⟨fun i ↦ by simp, fun i hi ↦ ?_⟩, fun hcyc ↦ ?_⟩
  · simp only [Order.StandardExample.atom_le_coatom_iff, ne_eq, Fin.ext_iff]
    omega
  · have h02 := (hcyc.2.2 0 2).mp (by simp)
    norm_num at h02

/-- Positive non-singleton witness for `IsReversibleSet` in `Order.StandardExample 3`:
all incomparable pairs reversed by a single linear extension (`atom 2 < atom 1 < coatom 0 <
atom 0 < coatom 2 < coatom 1`). -/
private theorem witness_isReversibleSet_standardExample_three :
    ∃ S : Set (Order.StandardExample 3 × Order.StandardExample 3),
      IsReversibleSet (Order.StandardExample 3) S ∧
        (Order.StandardExample.atom 0, Order.StandardExample.coatom 0) ∈ S ∧
        (Order.StandardExample.atom 0, Order.StandardExample.atom 1) ∈ S ∧
        (Order.StandardExample.coatom 1, Order.StandardExample.coatom 2) ∈ S := by
  let rank : Order.StandardExample 3 → ℕ := fun x ↦
    if x.upper then
      if x.idx = 0 then 2 else if x.idx = 2 then 4 else 5
    else
      if x.idx = 2 then 0 else if x.idx = 1 then 1 else 3
  have hrank_inj : Function.Injective rank := by
    intro x y hxy
    rcases Order.StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases Order.StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [rank]
  let L : Order.StandardExample 3 → Order.StandardExample 3 → Prop := fun x y ↦ rank x ≤ rank y
  have hlin : IsLinearOrder (Order.StandardExample 3) L :=
    { refl := fun x ↦ le_rfl
      trans := fun _ _ _ h1 h2 ↦ h1.trans h2
      antisymm := fun _ _ h1 h2 ↦ hrank_inj (le_antisymm h1 h2)
      total := fun x y ↦ le_total (rank x) (rank y) }
  let S : Set (Order.StandardExample 3 × Order.StandardExample 3) :=
    {p | ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1 ∧ L p.2 p.1 ∧ ¬ L p.1 p.2}
  refine ⟨S, ⟨L, hlin, fun x y hxy ↦ ?_, fun _ hp ↦ ⟨hp.2.2.1, hp.2.2.2⟩⟩, ?_, ?_, ?_⟩
  · rcases Order.StandardExample.eq_atom_or_coatom x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases Order.StandardExample.eq_atom_or_coatom y with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      fin_cases i <;> fin_cases j <;>
      simp [Order.StandardExample.atom_le_coatom_iff] at hxy <;>
      simp [L, rank]
  · simp [S, L, rank]
  · simp [S, L, rank]
  · simp [S, L, rank]

/-- Negative witness for `IsReversibleSet`: the two-pair set
`{(atom 0, coatom 0), (atom 1, coatom 1)}` in `Order.StandardExample 3` is not reversible because
it contains a strict alternating cycle. -/
private theorem witness_not_isReversibleSet_standardExample_three :
    ¬ IsReversibleSet (Order.StandardExample 3)
      {(Order.StandardExample.atom 0, Order.StandardExample.coatom 0),
       (Order.StandardExample.atom 1, Order.StandardExample.coatom 1)} := by
  have hS : ∀ p ∈ ({(Order.StandardExample.atom 0, Order.StandardExample.coatom 0),
      (Order.StandardExample.atom 1, Order.StandardExample.coatom 1)} :
        Set (Order.StandardExample 3 × Order.StandardExample 3)),
      ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1 := by
    intro p hp
    rcases hp with rfl | rfl <;> simp
  rw [trotterMoore_strictAlternatingCycle_iff_realizable hS]
  push Not
  refine ⟨2, fun t ↦ if t = 0 then (Order.StandardExample.atom 0, Order.StandardExample.coatom 0)
    else (Order.StandardExample.atom 1, Order.StandardExample.coatom 1), fun t ↦ ?_,
    standardExample_pair_strictAlternatingCycle (by decide : (0 : Fin 3) ≠ 1)⟩
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Positive witness for Ore's theorem: `Order.StandardExample 2` has `posetOrderDimension = 2`,
its incomparability graph is transitively orientable, and it embeds in `ℝ × ℝ`. -/
private theorem witness_standardExample_two :
    posetOrderDimension (Order.StandardExample 2) = 2 ∧
      (Order.comparabilityGraph (Order.StandardExample 2))ᶜ.IsComparabilityGraph ∧
      Nonempty (Order.StandardExample 2 ↪o ℝ × ℝ) := by
  have hdim : posetOrderDimension (Order.StandardExample 2) = 2 :=
    standardExamplePoset_orderDim_eq_n (le_refl 2)
  have hle2 : posetOrderDimension (Order.StandardExample 2) ≤ 2 := le_of_eq hdim
  have htfae := ore_orderDim_le_two_tfae (Order.StandardExample 2)
  exact ⟨hdim, (htfae.out 1 2).mp hle2, (htfae.out 1 3).mp hle2⟩

/-- Negative witness for Ore's theorem: `Order.StandardExample 3` has `posetOrderDimension = 3`,
hence its incomparability graph is not transitively orientable and it admits no order embedding
into `ℝ × ℝ`. -/
private theorem witness_standardExample_three_not_le_two :
    posetOrderDimension (Order.StandardExample 3) = 3 ∧
      ¬ posetOrderDimension (Order.StandardExample 3) ≤ 2 ∧
      ¬ (Order.comparabilityGraph (Order.StandardExample 3))ᶜ.IsComparabilityGraph ∧
      IsEmpty (Order.StandardExample 3 ↪o ℝ × ℝ) := by
  have hdim : posetOrderDimension (Order.StandardExample 3) = 3 :=
    standardExamplePoset_orderDim_eq_n_of_three_le (le_refl 3)
  have hnot : ¬ posetOrderDimension (Order.StandardExample 3) ≤ 2 := by
    rw [hdim]
    decide
  have htfae := ore_orderDim_le_two_tfae (Order.StandardExample 3)
  refine ⟨hdim, hnot, fun hcomp ↦ hnot ((htfae.out 1 2).mpr hcomp), ?_⟩
  exact ⟨fun f ↦ hnot ((htfae.out 1 3).mpr (⟨f⟩ : Nonempty (Order.StandardExample 3 ↪o ℝ × ℝ)))⟩

/-- Sharpness witness for Hiraguchi's inequality at `|P| = 4`:
`posetOrderDimension (Order.StandardExample 2) = 2 = 4 / 2`. -/
private theorem witness_hiraguchi_sharp_four :
    posetOrderDimension (Order.StandardExample 2) =
      ((Fintype.card (Order.StandardExample 2) / 2 : ℕ) : ℕ∞) := by
  rw [← coe_posetDim_eq_posetOrderDimension, Order.posetDim_standardExample_two_eq_half_card]

/-- Failure of Hiraguchi's `⌊|P|/2⌋` bound at `|P| = 3`: the 3-element chain `Fin 3` satisfies
dimension `1 ≤ 3 / 2`, whereas the 3-element antichain `Σ _ : Fin 3, PUnit` has dimension
`2 > 3 / 2 = 1`. -/
private theorem witness_hiraguchi_counterexample_three :
    posetOrderDimension (Fin 3) = 1 ∧
      posetOrderDimension (Σ _ : Fin 3, PUnit.{1}) = 2 ∧
      ¬ posetOrderDimension (Σ _ : Fin 3, PUnit.{1}) ≤
        ((Fintype.card (Σ _ : Fin 3, PUnit.{1}) / 2 : ℕ) : ℕ∞) := by
  have hchain : posetOrderDimension (Fin 3) = 1 := by
    rw [posetOrderDimension_def]
    exact Order.orderDim_of_linearOrder (Fin 3)
  have hnot := Order.not_posetDim_le_half_card_sigma_punit_three
  have hcard : Fintype.card (Σ _ : Fin 3, PUnit.{1}) = 3 := by
    rw [Fintype.card_sigma]
    simp
  have hnot' : ¬ Order.posetDim (Σ _ : Fin 3, PUnit.{1}) ≤ 1 := by
    simpa [hcard] using hnot
  have hdim_le : Order.posetDim (Σ _ : Fin 3, PUnit.{1}) ≤ 2 := by
    have hlt := Order.posetDim_sigma_punit_three_lt_antichainWidth
    have hle :
        Order.antichainWidth (Σ _ : Fin 3, PUnit.{1}) ≤ Fintype.card (Σ _ : Fin 3, PUnit.{1}) :=
      Order.antichainWidth_le_card _
    omega
  have hdim_nat : Order.posetDim (Σ _ : Fin 3, PUnit.{1}) = 2 :=
    le_antisymm hdim_le (Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot'))
  have hdim_eq : posetOrderDimension (Σ _ : Fin 3, PUnit.{1}) = 2 := by
    rw [← coe_posetDim_eq_posetOrderDimension, hdim_nat]
    rfl
  refine ⟨hchain, hdim_eq, ?_⟩
  rw [← coe_posetDim_eq_posetOrderDimension]
  exact mt Nat.cast_le.mp hnot

/-- Failure of the unguarded single-point removal inequality at `|P| = 2`: removing one point from
`Order.StandardExample 1` drops the order dimension from `2` to `0`. -/
private theorem witness_pointRemoval_counterexample_two :
    ¬ posetOrderDimension (Order.StandardExample 1) ≤
      posetOrderDimension {y : Order.StandardExample 1 // y ≠
        Order.StandardExample.atom 0} + 1 := by
  have h := Order.not_posetDim_le_sub_add_one_standardExample_one
  have h1 := coe_posetDim_eq_posetOrderDimension (Order.StandardExample 1)
  have h2 := coe_posetDim_eq_posetOrderDimension
    {y : Order.StandardExample 1 // y ≠ Order.StandardExample.atom 0}
  rw [← h1, ← h2]
  intro hle
  apply h
  exact Nat.cast_le.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hle)

end Witnesses

end

end PaperLib.Order.HiraguchiHausdorffGalaxy
