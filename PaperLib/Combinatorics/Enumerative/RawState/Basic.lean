module

public import PaperLib.Combinatorics.Domination.Broadcast

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Transfer-Automaton State Types, Six-Bit Row Masks, and Cyclic Strip Embeddings

Paper-independent combinatorial foundations for transfer-automaton lower bounds and cyclic
window embeddings on Cartesian graph products, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace PaperLib.SimpleGraph`:

1. Finite-state transfer-automaton carriers (`Mask6`, `Perm6`, `ColMove`, `RawState`,
   `AutoState`, `StateTrie`) for six-row column-coverage tracking and decision-trie certificates.
2. Computational six-bit boolean mask operations, lexicographic order combinators, bounded
   boolean quantifiers and sums (`anyLt`, `allLt`, `sumLt`), row-permutation actions, and
   Pareto column-move dominance (`ColMove.dominates`).
3. Lexicographic linear order, permutation action, and bit indexing on `RawState`, together
   with `StateTrie` lookup and universal-leaf verification (`StateTrie.lookup`, `StateTrie.all`,
   `StateTrie.all_mono`).
4. Column window subsets (`gridColSet`, `gridCoreCols`, `gridInnerCols`), cyclic window
   embeddings (`stripEmbed`) from $G \mathbin{\square} P_k$ into $G \mathbin{\square} C_{n_0}$,
   local radius-$r$ ball reflection, and broadcast pushforward (`stripPush`).

## Main definitions

- **Automaton carriers**: `PaperLib.SimpleGraph.Mask6`, `PaperLib.SimpleGraph.Perm6`,
  `PaperLib.SimpleGraph.ColMove`, `PaperLib.SimpleGraph.RawState`,
  `PaperLib.SimpleGraph.AutoState`, `PaperLib.SimpleGraph.StateTrie`.
- **Mask, order, and permutation operations**: `PaperLib.SimpleGraph.Mask6.zero`,
  `PaperLib.SimpleGraph.Mask6.ofFn`, `PaperLib.SimpleGraph.Mask6.get`,
  `PaperLib.SimpleGraph.Mask6.or`, `PaperLib.SimpleGraph.Mask6.and`,
  `PaperLib.SimpleGraph.Mask6.andNot`, `PaperLib.SimpleGraph.Mask6.isZero`,
  `PaperLib.SimpleGraph.Mask6.subset`, `PaperLib.SimpleGraph.Mask6.full`,
  `PaperLib.SimpleGraph.Mask6.le`, `PaperLib.SimpleGraph.Mask6.lt`,
  `PaperLib.SimpleGraph.Mask6.perm`, `PaperLib.SimpleGraph.lexCombine`,
  `PaperLib.SimpleGraph.boolLe`, `PaperLib.SimpleGraph.anyLt`, `PaperLib.SimpleGraph.allLt`,
  `PaperLib.SimpleGraph.sumLt`, `PaperLib.SimpleGraph.Perm6.id`, `PaperLib.SimpleGraph.Perm6.ap`,
  `PaperLib.SimpleGraph.Perm6.comp`, `PaperLib.SimpleGraph.Perm6.checkValid`,
  `PaperLib.SimpleGraph.ColMove.perm`, `PaperLib.SimpleGraph.ColMove.dominates`.
- **Raw states and decision tries**: `PaperLib.SimpleGraph.RawState.le`,
  `PaperLib.SimpleGraph.RawState.lt`, `PaperLib.SimpleGraph.RawState.perm`,
  `PaperLib.SimpleGraph.RawState.getBit`, `PaperLib.SimpleGraph.StateTrie.lookup`,
  `PaperLib.SimpleGraph.StateTrie.all`.
- **Strip windows and broadcast pushforward**: `PaperLib.SimpleGraph.gridColSet`,
  `PaperLib.SimpleGraph.gridCoreCols`, `PaperLib.SimpleGraph.gridInnerCols`,
  `PaperLib.SimpleGraph.stripEmbed`, `PaperLib.SimpleGraph.stripPush`.

## Main results

- **Mask, order, and dominance laws**: `PaperLib.SimpleGraph.lexCombine_antisymm`,
  `PaperLib.SimpleGraph.lexCombine_trans`, `PaperLib.SimpleGraph.lexCombine_total`,
  `PaperLib.SimpleGraph.anyLt_eq_true_iff`, `PaperLib.SimpleGraph.allLt_eq_true_iff`,
  `PaperLib.SimpleGraph.sumLt_eq_sum_fin`, `PaperLib.SimpleGraph.Mask6.isZero_eq_true_iff`,
  `PaperLib.SimpleGraph.Mask6.subset_eq_true_iff`, `PaperLib.SimpleGraph.Mask6.le_antisymm`,
  `PaperLib.SimpleGraph.Mask6.le_trans`, `PaperLib.SimpleGraph.Mask6.le_total`,
  `PaperLib.SimpleGraph.Mask6.perm_comp`, `PaperLib.SimpleGraph.Mask6.full_perm`,
  `PaperLib.SimpleGraph.Mask6.isZero_perm_of_comp_id`,
  `PaperLib.SimpleGraph.ColMove.dominates_refl`, `PaperLib.SimpleGraph.ColMove.dominates_trans`.
- **Raw-state and decision-trie laws**: `PaperLib.SimpleGraph.RawState.le_antisymm`,
  `PaperLib.SimpleGraph.RawState.le_trans`, `PaperLib.SimpleGraph.RawState.le_total`,
  `PaperLib.SimpleGraph.RawState.perm_comp`, `PaperLib.SimpleGraph.StateTrie.lookup_of_all`,
  `PaperLib.SimpleGraph.StateTrie.all_mono`.
- **Strip embeddings and broadcast pushforward**: `PaperLib.SimpleGraph.stripEmbed_injective`,
  `PaperLib.SimpleGraph.edist_stripEmbed_le`,
  `PaperLib.SimpleGraph.exists_stripEmbed_eq_and_edist_eq_of_edist_le`,
  `PaperLib.SimpleGraph.exists_stripEmbed_eq_and_edist_eq_of_edist_le_two`,
  `PaperLib.SimpleGraph.broadcastCost_stripPush`,
  `PaperLib.SimpleGraph.broadcastRange_stripPush_eq_image_of_limited`,
  `PaperLib.SimpleGraph.broadcastRange_stripPush_eq_image`.

## References

- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, CRC Press, 2011,
  `doi:10.1201/b10959`.
- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, Chapman and Hall/CRC, 2015,
  `doi:10.1201/b19731`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- J. E. Dunbar, D. J. Erwin, T. W. Haynes, S. M. Hedetniemi, and S. T. Hedetniemi,
  *Broadcasts in graphs*, Discrete Appl. Math. 154 (2006), 59–75,
  `doi:10.1016/j.dam.2005.07.009`.
- D. Ž. Djoković, *Distance-preserving subgraphs of hypercubes*, J. Combin. Theory Ser. B
  14 (1973), 263–267, `doi:10.1016/0095-8956(73)90010-5`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Transfer-Automaton Data Types -/

/-- Six-bit boolean row-coverage mask for strips of height up to `6`. -/
@[ext]
structure Mask6 where
  /-- Bit `0`. -/
  b0 : Bool
  /-- Bit `1`. -/
  b1 : Bool
  /-- Bit `2`. -/
  b2 : Bool
  /-- Bit `3`. -/
  b3 : Bool
  /-- Bit `4`. -/
  b4 : Bool
  /-- Bit `5`. -/
  b5 : Bool
  deriving DecidableEq

/-- Six-entry row-index map representing a permutation of `{0, ..., m - 1}` fixing `{m, ..., 5}`. -/
@[ext]
structure Perm6 where
  /-- Image of `0`. -/
  p0 : Nat
  /-- Image of `1`. -/
  p1 : Nat
  /-- Image of `2`. -/
  p2 : Nat
  /-- Image of `3`. -/
  p3 : Nat
  /-- Image of `4`. -/
  p4 : Nat
  /-- Image of `5`. -/
  p5 : Nat
  deriving DecidableEq

/-- Summary of a single column's broadcast contribution at horizontal distances `0`, `1`, `2`,
together with its column broadcast cost. -/
@[ext]
structure ColMove where
  /-- Rows covered in the same column (horizontal distance `0`). -/
  c0 : Mask6
  /-- Rows covered in adjacent columns (horizontal distance `1`). -/
  c1 : Mask6
  /-- Rows covered at horizontal distance `2`. -/
  c2 : Mask6
  /-- Total broadcast strength in this column. -/
  cost : Nat
  deriving DecidableEq

/-- Uncanonicalized `4`-tuple row-mask state tracking coverage across a `4`-column boundary. -/
@[ext]
structure RawState where
  /-- Rows already covered in the incoming column. -/
  p1 : Mask6
  /-- Rows already covered one column after the incoming column. -/
  p2 : Mask6
  /-- Uncovered rows two columns back (must be covered by `mv.c2`). -/
  u2 : Mask6
  /-- Uncovered rows one column back. -/
  u1 : Mask6
  deriving DecidableEq

/-- Automaton state annotated with potential `phi`, SCC topological level `lvl`, and modular
phase `th`. -/
@[ext]
structure AutoState where
  /-- Underlying canonical `4`-tuple row-mask state. -/
  raw : RawState
  /-- Nonnegative integer potential for amortized cost charging. -/
  phi : Nat
  /-- Topological level for low-slack transitions (`v.lvl ≤ u.lvl`). -/
  lvl : Nat
  /-- Phase residue witness modulo `p` inside each strongly connected component. -/
  th : Nat
  deriving DecidableEq

/-- Binary decision trie over the `24` bits of `RawState` mapping canonical states to their
annotated `AutoState` certificates without hash collisions. -/
inductive StateTrie where
  /-- Leaf storing a single `AutoState` entry. -/
  | leaf : AutoState → StateTrie
  /-- Branch on `RawState.getBit x bit`: `false` goes left, `true` goes right. -/
  | branch : Nat → StateTrie → StateTrie → StateTrie
  deriving DecidableEq

/-! ### 2. Six-Bit Boolean Row Masks, Lexicographic Orders, and Row Permutations -/

/-- The all-`false` six-bit mask. -/
@[expose] def Mask6.zero : Mask6 := ⟨false, false, false, false, false, false⟩

/-- Construct a `Mask6` by sampling `f` at `0, 1, 2, 3, 4, 5`. -/
@[expose] def Mask6.ofFn (f : Nat → Bool) : Mask6 := ⟨f 0, f 1, f 2, f 3, f 4, f 5⟩

/-- Read bit `i` of `x : Mask6` (`false` for `6 ≤ i`). -/
@[expose] def Mask6.get (x : Mask6) : Nat → Bool
  | 0 => x.b0 | 1 => x.b1 | 2 => x.b2 | 3 => x.b3 | 4 => x.b4 | 5 => x.b5 | _ => false

/-- Bitwise OR on `Mask6`. -/
@[expose] def Mask6.or (x y : Mask6) : Mask6 :=
  ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2, x.b3 || y.b3, x.b4 || y.b4, x.b5 || y.b5⟩

/-- Bitwise AND on `Mask6`. -/
@[expose] def Mask6.and (x y : Mask6) : Mask6 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3, x.b4 && y.b4, x.b5 && y.b5⟩

/-- Bitwise relative complement `x \ y` on `Mask6`. -/
@[expose] def Mask6.andNot (x y : Mask6) : Mask6 :=
  ⟨x.b0 && !y.b0, x.b1 && !y.b1, x.b2 && !y.b2, x.b3 && !y.b3, x.b4 && !y.b4, x.b5 && !y.b5⟩

/-- Test whether every bit of `x : Mask6` is `false`. -/
@[expose] def Mask6.isZero (x : Mask6) : Bool :=
  !x.b0 && !x.b1 && !x.b2 && !x.b3 && !x.b4 && !x.b5

/-- Bitwise subset test `x ⊆ y` on `Mask6`. -/
@[expose] def Mask6.subset (x y : Mask6) : Bool := (x.andNot y).isZero

/-- Full mask on `{0, ..., m - 1}` (bits `< m` are `true`, bits `≥ m` are `false`). -/
@[expose] def Mask6.full (m : Nat) : Mask6 :=
  ⟨Nat.blt 0 m, Nat.blt 1 m, Nat.blt 2 m, Nat.blt 3 m, Nat.blt 4 m, Nat.blt 5 m⟩

@[simp] theorem Mask6.get_zero (i : Nat) : Mask6.zero.get i = false := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

@[simp] theorem Mask6.isZero_zero : Mask6.zero.isZero = true := rfl

/-- Reading `(Mask6.ofFn f)` at `i < 6` returns `f i`. -/
theorem Mask6.get_ofFn (f : Nat → Bool) {i : Nat} (hi : i < 6) :
    (Mask6.ofFn f).get i = f i := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega

/-- Reading `x : Mask6` at `6 ≤ i` returns `false`. -/
theorem Mask6.get_of_ge (x : Mask6) {i : Nat} (hi : 6 ≤ i) : x.get i = false := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 6 := ⟨i - 6, by omega⟩; rfl

/-- Extensionality of `Mask6` via `Mask6.get` on `i < 6`. -/
theorem Mask6.ext_get {x y : Mask6} (h : ∀ i < 6, x.get i = y.get i) : x = y :=
  Mask6.ext (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))
    (h 3 (by omega)) (h 4 (by omega)) (h 5 (by omega))

@[simp] theorem Mask6.get_or (x y : Mask6) (i : Nat) :
    (x.or y).get i = (x.get i || y.get i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

@[simp] theorem Mask6.get_and (x y : Mask6) (i : Nat) :
    (x.and y).get i = (x.get i && y.get i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

@[simp] theorem Mask6.get_andNot (x y : Mask6) (i : Nat) :
    (x.andNot y).get i = (x.get i && !y.get i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

@[simp] theorem Mask6.andNot_or_self (f a : Mask6) : f.andNot (f.or a) = Mask6.zero := by
  have hb : ∀ x y : Bool, (x && !(x || y)) = false := fun x _ ↦ by cases x <;> rfl
  exact Mask6.ext (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _) (hb _ _)

@[simp] theorem Mask6.andNot_or_self_or (f a b : Mask6) :
    f.andNot ((f.or a).or b) = Mask6.zero := by
  have hb : ∀ x y z : Bool, (x && !((x || y) || z)) = false := fun x _ _ ↦ by cases x <;> rfl
  exact Mask6.ext (hb _ _ _) (hb _ _ _) (hb _ _ _) (hb _ _ _) (hb _ _ _) (hb _ _ _)

@[simp] theorem Mask6.zero_andNot (a : Mask6) : Mask6.zero.andNot a = Mask6.zero := rfl

/-- `x.isZero = true` iff every bit of `x` is `false`. -/
theorem Mask6.isZero_eq_true_iff {x : Mask6} :
    x.isZero = true ↔ ∀ i, x.get i = false := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · cases x
    simp only [Mask6.isZero, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
    | 3 => exact h3 | 4 => exact h4 | 5 => exact h5 | _ + 6 => rfl
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    cases x; simp_all [Mask6.isZero, Mask6.get]

/-- `x.subset y = true` iff `x.get i = true → y.get i = true` for all `i`. -/
theorem Mask6.subset_eq_true_iff {x y : Mask6} :
    x.subset y = true ↔ ∀ i, x.get i = true → y.get i = true := by
  rw [Mask6.subset, Mask6.isZero_eq_true_iff]
  refine ⟨fun h i hx ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i; rwa [Mask6.get_andNot, hx, Bool.true_and, Bool.not_eq_false'] at hi
  · rw [Mask6.get_andNot]; cases hx : x.get i <;> simp [h i, hx]

@[simp] theorem Mask6.subset_refl (x : Mask6) : x.subset x = true :=
  Mask6.subset_eq_true_iff.mpr fun _ h ↦ h

/-- Transitivity of `Mask6.subset`. -/
theorem Mask6.subset_trans {x y z : Mask6} (hxy : x.subset y = true) (hyz : y.subset z = true) :
    x.subset z = true :=
  Mask6.subset_eq_true_iff.mpr fun i hi ↦
    Mask6.subset_eq_true_iff.mp hyz i (Mask6.subset_eq_true_iff.mp hxy i hi)

/-- For `m ≤ 6`, bit `i` of `Mask6.full m` is `true` iff `i < m`. -/
theorem Mask6.get_full_eq_true_iff {m i : Nat} (hm : m ≤ 6) :
    (Mask6.full m).get i = true ↔ i < m := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [Mask6.full, Mask6.get, Nat.blt_eq]
  | _ + 6 => simp [Mask6.get]; omega

/-- Lexicographic combinator returning `rest` when `a1 = a2` and `leA a1 a2` otherwise. -/
@[expose] def lexCombine {α : Type*} [DecidableEq α] (leA : α → α → Bool) (a1 a2 : α)
    (rest : Bool) : Bool :=
  if a1 == a2 then rest else leA a1 a2

/-- Reflexivity of `lexCombine` when the tie-breaker is `true`. -/
@[simp] theorem lexCombine_refl {α : Type*} [DecidableEq α] (leA : α → α → Bool) (a : α) :
    lexCombine leA a a true = true := by simp [lexCombine]

/-- Antisymmetry step for `lexCombine`. -/
theorem lexCombine_antisymm {α : Type*} [DecidableEq α] {leA : α → α → Bool}
    (hanti : ∀ a b, leA a b = true → leA b a = true → a = b) {a1 a2 : α} {r12 r21 : Bool}
    (h1 : lexCombine leA a1 a2 r12 = true) (h2 : lexCombine leA a2 a1 r21 = true) :
    a1 = a2 ∧ r12 = true ∧ r21 = true := by
  dsimp only [lexCombine] at h1 h2
  by_cases heq : a1 = a2
  · subst heq; simp_all
  · rw [beq_false_of_ne heq] at h1; rw [beq_false_of_ne (Ne.symm heq)] at h2
    exact absurd (hanti a1 a2 h1 h2) heq

/-- Transitivity step for `lexCombine`. -/
theorem lexCombine_trans {α : Type*} [DecidableEq α] {leA : α → α → Bool}
    (hanti : ∀ a b, leA a b = true → leA b a = true → a = b)
    (htrans : ∀ a b c, leA a b = true → leA b c = true → leA a c = true)
    {a1 a2 a3 : α} {r12 r23 r13 : Bool} (hr : r12 = true → r23 = true → r13 = true)
    (h12 : lexCombine leA a1 a2 r12 = true) (h23 : lexCombine leA a2 a3 r23 = true) :
    lexCombine leA a1 a3 r13 = true := by
  dsimp only [lexCombine] at h12 h23 ⊢
  by_cases h1 : a1 = a2
  · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h12
    by_cases h2 : a1 = a3
    · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at h23 ⊢; exact hr h12 h23
    · rw [beq_false_of_ne h2] at h23 ⊢; exact h23
  · rw [beq_false_of_ne h1] at h12
    by_cases h2 : a2 = a3
    · subst h2; rwa [beq_false_of_ne h1]
    · rw [beq_false_of_ne h2] at h23
      have h13 : a1 ≠ a3 := fun heq ↦ by subst heq; exact h1 (hanti a1 a2 h12 h23)
      rw [beq_false_of_ne h13]; exact htrans a1 a2 a3 h12 h23

/-- Totality step for `lexCombine`. -/
theorem lexCombine_total {α : Type*} [DecidableEq α] {leA : α → α → Bool}
    (htotal : ∀ a b, leA a b = true ∨ leA b a = true) {a1 a2 : α} {r12 r21 : Bool}
    (hr : r12 = true ∨ r21 = true) :
    lexCombine leA a1 a2 r12 = true ∨ lexCombine leA a2 a1 r21 = true := by
  dsimp only [lexCombine]
  by_cases heq : a1 = a2
  · subst heq; simpa using hr
  · rw [beq_false_of_ne heq, beq_false_of_ne (Ne.symm heq)]; exact htotal a1 a2

/-- Pure boolean `≤` (`false ≤ true`). -/
@[expose] def boolLe (a b : Bool) : Bool := !a || b

private lemma boolLe_antisymm (a b : Bool) (h1 : boolLe a b = true) (h2 : boolLe b a = true) :
    a = b := by cases a <;> cases b <;> simp_all [boolLe]

private lemma boolLe_trans (a b c : Bool) (h1 : boolLe a b = true) (h2 : boolLe b c = true) :
    boolLe a c = true := by cases a <;> cases b <;> cases c <;> simp_all [boolLe]

private lemma boolLe_total (a b : Bool) : boolLe a b = true ∨ boolLe b a = true := by
  cases a <;> cases b <;> simp [boolLe]

/-- Lexicographic linear order `≤` on `Mask6` (`b0` most significant, `b5` least significant). -/
@[expose] def Mask6.le (x y : Mask6) : Bool :=
  lexCombine boolLe x.b0 y.b0 (lexCombine boolLe x.b1 y.b1 (lexCombine boolLe x.b2 y.b2
    (lexCombine boolLe x.b3 y.b3
      (lexCombine boolLe x.b4 y.b4 (lexCombine boolLe x.b5 y.b5 true)))))

/-- Strict lexicographic order `<` on `Mask6`. -/
@[expose] def Mask6.lt (x y : Mask6) : Bool := x.le y && !(y.le x)

@[simp] theorem Mask6.le_refl (x : Mask6) : x.le x = true := by simp [Mask6.le]

/-- Antisymmetry of `Mask6.le`. -/
theorem Mask6.le_antisymm {x y : Mask6} (h1 : x.le y = true) (h2 : y.le x = true) : x = y := by
  obtain ⟨e0, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e1, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e2, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e3, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e4, h1, h2⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  obtain ⟨e5, _, _⟩ := lexCombine_antisymm boolLe_antisymm h1 h2
  exact Mask6.ext e0 e1 e2 e3 e4 e5

/-- Transitivity of `Mask6.le`. -/
theorem Mask6.le_trans {x y z : Mask6} (h1 : x.le y = true) (h2 : y.le z = true) :
    x.le z = true :=
  lexCombine_trans boolLe_antisymm boolLe_trans (lexCombine_trans boolLe_antisymm boolLe_trans
    (lexCombine_trans boolLe_antisymm boolLe_trans (lexCombine_trans boolLe_antisymm boolLe_trans
      (lexCombine_trans boolLe_antisymm boolLe_trans
        (lexCombine_trans boolLe_antisymm boolLe_trans (fun _ _ ↦ rfl)))))) h1 h2

/-- Totality of `Mask6.le`. -/
theorem Mask6.le_total (x y : Mask6) : x.le y = true ∨ y.le x = true :=
  lexCombine_total boolLe_total <| lexCombine_total boolLe_total <|
    lexCombine_total boolLe_total <| lexCombine_total boolLe_total <|
      lexCombine_total boolLe_total <| lexCombine_total boolLe_total (Or.inl rfl)

/-- Identity permutation on `{0, ..., 5}`. -/
@[expose] def Perm6.id : Perm6 := ⟨0, 1, 2, 3, 4, 5⟩

/-- Apply `g : Perm6` to a natural index (`i` for `6 ≤ i`). -/
@[expose] def Perm6.ap (g : Perm6) : Nat → Nat
  | 0 => g.p0 | 1 => g.p1 | 2 => g.p2 | 3 => g.p3 | 4 => g.p4 | 5 => g.p5 | i => i

/-- Composition `(g.comp h)` satisfying `(g.comp h).ap i = g.ap (h.ap i)` on `0..5`. -/
@[expose] def Perm6.comp (g h : Perm6) : Perm6 :=
  ⟨g.ap h.p0, g.ap h.p1, g.ap h.p2, g.ap h.p3, g.ap h.p4, g.ap h.p5⟩

@[simp] theorem Perm6.ap_id (i : Nat) : Perm6.id.ap i = i := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

@[simp] theorem Perm6.comp_id (g : Perm6) : g.comp Perm6.id = g := rfl

@[simp] theorem Perm6.id_comp (g : Perm6) : Perm6.id.comp g = g := by
  cases g; simp [Perm6.comp]

/-- Boolean existential quantifier over `{0, ..., m - 1}`. -/
@[expose] def anyLt : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => anyLt k p || p k

/-- Boolean universal quantifier over `{0, ..., m - 1}`. -/
@[expose] def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allLt k p && p k

/-- Sum `∑ r < m, b r` computed by structural recursion on `m`. -/
@[expose] def sumLt : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, b => sumLt k b + b k

/-- `anyLt m p = true` iff `p r = true` for some `r < m`. -/
theorem anyLt_eq_true_iff {m : Nat} {p : Nat → Bool} :
    anyLt m p = true ↔ ∃ r < m, p r = true := by
  induction m with
  | zero => simp [anyLt]
  | succ k ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    refine ⟨fun h ↦ h.elim (fun ⟨r, hr, hp⟩ ↦ ⟨r, by omega, hp⟩) (fun hp ↦ ⟨k, by omega, hp⟩),
      fun ⟨r, hr, hp⟩ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact Or.inl ⟨r, hlt, hp⟩
    · exact Or.inr hp

/-- `allLt m p = true` iff `p r = true` for all `r < m`. -/
theorem allLt_eq_true_iff {m : Nat} {p : Nat → Bool} :
    allLt m p = true ↔ ∀ r < m, p r = true := by
  induction m with
  | zero => simp [allLt]
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    refine ⟨fun ⟨h1, h2⟩ r hr ↦ ?_, fun h ↦ ⟨fun r hr ↦ h r (by omega), h k (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact h1 r hlt
    · exact h2

/-- `sumLt m b` equals the finite sum `∑ r : Fin m, b r.val`. -/
theorem sumLt_eq_sum_fin (m : Nat) (b : Nat → Nat) :
    sumLt m b = ∑ r : Fin m, b r.val := by
  induction m with
  | zero => simp [sumLt]
  | succ k ih => rw [sumLt, ih, Fin.sum_univ_castSucc]; simp [Fin.val_castSucc]

/-- Check that `g : Perm6` maps `{0, ..., m - 1}` surjectively onto `{0, ..., m - 1}` and fixes
every `i` with `m ≤ i < 6`. -/
@[expose] def Perm6.checkValid (m : Nat) (g : Perm6) : Bool :=
  (allLt 6 fun i ↦ if Nat.blt i m then Nat.blt (g.ap i) m else g.ap i == i) &&
    (allLt m fun j ↦ anyLt m fun i ↦ g.ap i == j)

@[simp] theorem Perm6.checkValid_id (m : Nat) : Perm6.id.checkValid m = true := by
  rw [Perm6.checkValid, Bool.and_eq_true_iff, allLt_eq_true_iff, allLt_eq_true_iff]
  refine ⟨fun i _ ↦ ?_, fun j hj ↦ anyLt_eq_true_iff.mpr ⟨j, hj, by simp⟩⟩
  rw [Perm6.ap_id]; cases Nat.blt i m <;> simp

private lemma Perm6.ap_lt_m_iff_of_checkValid {m : Nat} {g : Perm6}
    (hg : g.checkValid m = true) {i : Nat} (hi : i < 6) : g.ap i < m ↔ i < m := by
  obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hg
  have hi' := allLt_eq_true_iff.mp h1 i hi
  by_cases hlt : i < m
  · simp only [Nat.blt_eq.mpr hlt, ↓reduceIte, Nat.blt_eq] at hi'
    exact ⟨fun _ ↦ hlt, fun _ ↦ hi'⟩
  · have hbf : Nat.blt i m = false := Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt)
    rw [hbf] at hi'; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hi'; omega

/-- Permute a six-bit mask `x : Mask6` by pulling back along `g : Perm6`. -/
@[expose] def Mask6.perm (x : Mask6) (g : Perm6) : Mask6 :=
  ⟨x.get g.p0, x.get g.p1, x.get g.p2, x.get g.p3, x.get g.p4, x.get g.p5⟩

/-- Reading `(x.perm g)` at `i < 6` returns `x.get (g.ap i)`. -/
theorem Mask6.get_perm (x : Mask6) (g : Perm6) {i : Nat} (hi : i < 6) :
    (x.perm g).get i = x.get (g.ap i) := by
  match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega

@[simp] theorem Mask6.perm_id (x : Mask6) : x.perm Perm6.id = x := by cases x; rfl

@[simp] theorem Mask6.zero_perm (g : Perm6) : Mask6.zero.perm g = Mask6.zero :=
  Mask6.ext (Mask6.get_zero g.p0) (Mask6.get_zero g.p1) (Mask6.get_zero g.p2)
    (Mask6.get_zero g.p3) (Mask6.get_zero g.p4) (Mask6.get_zero g.p5)

/-- `Mask6.perm` distributes over `Mask6.or`. -/
theorem Mask6.or_perm (x y : Mask6) (g : Perm6) :
    (x.or y).perm g = (x.perm g).or (y.perm g) :=
  Mask6.ext (x.get_or y g.p0) (x.get_or y g.p1) (x.get_or y g.p2)
    (x.get_or y g.p3) (x.get_or y g.p4) (x.get_or y g.p5)

/-- `Mask6.perm` distributes over `Mask6.and`. -/
theorem Mask6.and_perm (x y : Mask6) (g : Perm6) :
    (x.and y).perm g = (x.perm g).and (y.perm g) :=
  Mask6.ext (x.get_and y g.p0) (x.get_and y g.p1) (x.get_and y g.p2)
    (x.get_and y g.p3) (x.get_and y g.p4) (x.get_and y g.p5)

/-- `Mask6.perm` distributes over `Mask6.andNot`. -/
theorem Mask6.andNot_perm (x y : Mask6) (g : Perm6) :
    (x.andNot y).perm g = (x.perm g).andNot (y.perm g) :=
  Mask6.ext (x.get_andNot y g.p0) (x.get_andNot y g.p1) (x.get_andNot y g.p2)
    (x.get_andNot y g.p3) (x.get_andNot y g.p4) (x.get_andNot y g.p5)

/-- Unconditional composition law `(x.perm g).perm h = x.perm (g.comp h)`. -/
theorem Mask6.perm_comp (x : Mask6) (g h : Perm6) :
    (x.perm g).perm h = x.perm (g.comp h) := by
  have hbit : ∀ k : Nat, (x.perm g).get k = x.get (g.ap k) := by
    intro k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | k + 6 => rfl
  exact Mask6.ext (hbit h.p0) (hbit h.p1) (hbit h.p2) (hbit h.p3) (hbit h.p4) (hbit h.p5)

/-- Any valid permutation `g` on `{0, ..., m - 1}` (`m ≤ 6`) fixes `Mask6.full m`. -/
theorem Mask6.full_perm {m : Nat} {g : Perm6} (hm : m ≤ 6) (hg : g.checkValid m = true) :
    (Mask6.full m).perm g = Mask6.full m := by
  refine Mask6.ext_get fun i hi ↦ ?_
  rw [Mask6.get_perm _ _ hi]
  exact Bool.eq_iff_iff.mpr ((Mask6.get_full_eq_true_iff hm).trans <|
    (Perm6.ap_lt_m_iff_of_checkValid hg hi).trans (Mask6.get_full_eq_true_iff hm).symm)

/-- A permutation `g` with right inverse `h` (`g.comp h = Perm6.id`) preserves `Mask6.isZero`. -/
theorem Mask6.isZero_perm_of_comp_id {g h : Perm6} (hinv : g.comp h = Perm6.id) (x : Mask6) :
    (x.perm g).isZero = x.isZero := by
  refine Bool.eq_iff_iff.mpr ⟨fun hpg ↦ ?_, fun hx ↦ ?_⟩
  · have hx_eq : x = (x.perm g).perm h := by
      rw [Mask6.perm_comp x g h, hinv, Mask6.perm_id]
    rw [hx_eq, Mask6.isZero_eq_true_iff]
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact Mask6.isZero_eq_true_iff.mp hpg _
    | _ + 6 => rfl
  · rw [Mask6.isZero_eq_true_iff]
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact Mask6.isZero_eq_true_iff.mp hx _
    | _ + 6 => rfl

/-- Permute the three row-coverage masks of `mv : ColMove` by `g : Perm6`. -/
@[expose] def ColMove.perm (mv : ColMove) (g : Perm6) : ColMove :=
  ⟨mv.c0.perm g, mv.c1.perm g, mv.c2.perm g, mv.cost⟩

@[simp] theorem ColMove.perm_c0 (mv : ColMove) (g : Perm6) : (mv.perm g).c0 = mv.c0.perm g := rfl

@[simp] theorem ColMove.perm_c1 (mv : ColMove) (g : Perm6) : (mv.perm g).c1 = mv.c1.perm g := rfl

@[simp] theorem ColMove.perm_c2 (mv : ColMove) (g : Perm6) : (mv.perm g).c2 = mv.c2.perm g := rfl

@[simp] theorem ColMove.perm_cost (mv : ColMove) (g : Perm6) : (mv.perm g).cost = mv.cost := rfl

@[simp] theorem ColMove.perm_id (mv : ColMove) : mv.perm Perm6.id = mv := by
  cases mv; simp [ColMove.perm]

/-- Move `mv` Pareto-dominates `col` if `mv.cost ≤ col.cost` and `col.c_d ⊆ mv.c_d` for
`d ∈ {0, 1, 2}`. -/
@[expose] def ColMove.dominates (mv col : ColMove) : Bool :=
  Nat.ble mv.cost col.cost &&
    col.c0.subset mv.c0 && col.c1.subset mv.c1 && col.c2.subset mv.c2

/-- Reflexivity of Pareto dominance on `ColMove`. -/
@[simp] theorem ColMove.dominates_refl (mv : ColMove) : mv.dominates mv = true := by
  simp [ColMove.dominates, Nat.ble_eq]

/-- Transitivity of Pareto dominance on `ColMove`. -/
theorem ColMove.dominates_trans {mv₁ mv₂ mv₃ : ColMove}
    (h12 : mv₁.dominates mv₂ = true) (h23 : mv₂.dominates mv₃ = true) :
    mv₁.dominates mv₃ = true := by
  simp only [ColMove.dominates, Bool.and_eq_true, Nat.ble_eq] at h12 h23 ⊢
  exact ⟨⟨⟨h12.1.1.1.trans h23.1.1.1, Mask6.subset_trans h23.1.1.2 h12.1.1.2⟩,
    Mask6.subset_trans h23.1.2 h12.1.2⟩, Mask6.subset_trans h23.2 h12.2⟩

/-! ### 3. Raw-State Linear Order, Permutation Action, and Decision Tries -/

/-- Lexicographic linear order `≤` on `RawState`. -/
@[expose] def RawState.le (s t : RawState) : Bool :=
  lexCombine Mask6.le s.p1 t.p1 (lexCombine Mask6.le s.p2 t.p2
    (lexCombine Mask6.le s.u2 t.u2 (lexCombine Mask6.le s.u1 t.u1 true)))

/-- Strict lexicographic order `<` on `RawState`. -/
@[expose] def RawState.lt (s t : RawState) : Bool := s.le t && !(t.le s)

@[simp] theorem RawState.le_refl (s : RawState) : s.le s = true := by
  simp [RawState.le]

/-- Antisymmetry of `RawState.le`. -/
theorem RawState.le_antisymm {s t : RawState} (h1 : s.le t = true) (h2 : t.le s = true) :
    s = t := by
  obtain ⟨e1, h1, h2⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  obtain ⟨e2, h1, h2⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  obtain ⟨e3, h1, h2⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  obtain ⟨e4, _, _⟩ := lexCombine_antisymm (fun _ _ ↦ Mask6.le_antisymm) h1 h2
  exact RawState.ext e1 e2 e3 e4

/-- Transitivity of `RawState.le`. -/
theorem RawState.le_trans {s t u : RawState} (h1 : s.le t = true) (h2 : t.le u = true) :
    s.le u = true :=
  lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
    (lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
      (lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
        (lexCombine_trans (fun _ _ ↦ Mask6.le_antisymm) (fun _ _ _ ↦ Mask6.le_trans)
          (fun _ _ ↦ rfl)))) h1 h2

/-- Totality of `RawState.le`. -/
theorem RawState.le_total (s t : RawState) : s.le t = true ∨ t.le s = true :=
  lexCombine_total Mask6.le_total <| lexCombine_total Mask6.le_total <|
    lexCombine_total Mask6.le_total <| lexCombine_total Mask6.le_total (Or.inl rfl)

/-- Permute all four component masks of `s : RawState` by `g : Perm6`. -/
@[expose] def RawState.perm (s : RawState) (g : Perm6) : RawState :=
  ⟨s.p1.perm g, s.p2.perm g, s.u2.perm g, s.u1.perm g⟩

@[simp] theorem RawState.perm_p1 (s : RawState) (g : Perm6) : (s.perm g).p1 = s.p1.perm g := rfl

@[simp] theorem RawState.perm_p2 (s : RawState) (g : Perm6) : (s.perm g).p2 = s.p2.perm g := rfl

@[simp] theorem RawState.perm_u2 (s : RawState) (g : Perm6) : (s.perm g).u2 = s.u2.perm g := rfl

@[simp] theorem RawState.perm_u1 (s : RawState) (g : Perm6) : (s.perm g).u1 = s.u1.perm g := rfl

@[simp] theorem RawState.perm_id (s : RawState) : s.perm Perm6.id = s := by
  cases s; simp [RawState.perm]

/-- Unconditional composition law `(s.perm g).perm h = s.perm (g.comp h)`. -/
theorem RawState.perm_comp (s : RawState) (g h : Perm6) :
    (s.perm g).perm h = s.perm (g.comp h) := by
  cases s; simp [RawState.perm, Mask6.perm_comp]

/-- Extract bit `0 ≤ bit < 24` of `s : RawState` (`0..5` from `p1`, `6..11` from `p2`,
`12..17` from `u2`, `18..23` from `u1`, and `false` for `24 ≤ bit`). -/
@[expose] def RawState.getBit (s : RawState) : Nat → Bool
  | 0 => s.p1.b0 | 1 => s.p1.b1 | 2 => s.p1.b2 | 3 => s.p1.b3 | 4 => s.p1.b4 | 5 => s.p1.b5
  | 6 => s.p2.b0 | 7 => s.p2.b1 | 8 => s.p2.b2 | 9 => s.p2.b3 | 10 => s.p2.b4 | 11 => s.p2.b5
  | 12 => s.u2.b0 | 13 => s.u2.b1 | 14 => s.u2.b2 | 15 => s.u2.b3 | 16 => s.u2.b4 | 17 => s.u2.b5
  | 18 => s.u1.b0 | 19 => s.u1.b1 | 20 => s.u1.b2 | 21 => s.u1.b3 | 22 => s.u1.b4 | 23 => s.u1.b5
  | _ => false

/-- Look up `x : RawState` in `trie` (`false` takes the left branch, `true` takes the right
branch). -/
@[expose] def StateTrie.lookup : StateTrie → RawState → AutoState
  | .leaf a, _ => a
  | .branch bit l r, x => if x.getBit bit then r.lookup x else l.lookup x

/-- Evaluate boolean predicate `P` at every leaf of `trie`. -/
@[expose] def StateTrie.all (P : AutoState → Bool) : StateTrie → Bool
  | .leaf a => P a
  | .branch _ l r => l.all P && r.all P

@[simp] theorem StateTrie.all_leaf (P : AutoState → Bool) (a : AutoState) :
    (StateTrie.leaf a).all P = P a := rfl

@[simp] theorem StateTrie.all_branch (P : AutoState → Bool) (bit : Nat) (l r : StateTrie) :
    (StateTrie.branch bit l r).all P = (l.all P && r.all P) := rfl

/-- Combine verified left and right sub-tries into a verified branch node without re-evaluating
leaves. -/
theorem StateTrie.all_branch_of_eq_true {P : AutoState → Bool} {bit : Nat} {l r : StateTrie}
    (hl : l.all P = true) (hr : r.all P = true) :
    (StateTrie.branch bit l r).all P = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

/-- If `trie.all P = true`, then `P (trie.lookup x) = true` for every `x : RawState`. -/
theorem StateTrie.lookup_of_all {P : AutoState → Bool} {trie : StateTrie}
    (h : trie.all P = true) (x : RawState) : P (trie.lookup x) = true := by
  induction trie with
  | leaf a => exact h
  | branch bit l r ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    cases hbit : x.getBit bit <;> simp [StateTrie.lookup, hbit, ihl hl, ihr hr]

/-- Monotonicity of `StateTrie.all` with respect to pointwise implication of leaf predicates. -/
theorem StateTrie.all_mono {P Q : AutoState → Bool} (hPQ : ∀ a, P a = true → Q a = true) :
    ∀ t : StateTrie, t.all P = true → t.all Q = true
  | .leaf a, h => hPQ a h
  | .branch _ l r, h =>
    let ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    Bool.and_eq_true_iff.mpr ⟨StateTrie.all_mono hPQ l hl, StateTrie.all_mono hPQ r hr⟩

/-! ### 4. Grid Columns, Cyclic Window Embeddings, and Broadcast Pushforward -/

section GridWindow

/-- Vertices of `V × Fin k` lying in column `j`. -/
def gridColSet (V : Type*) {k : ℕ} (j : Fin k) : Set (V × Fin k) :=
  {x | x.2 = j}

lemma gridColSet_def (V : Type*) {k : ℕ} (j : Fin k) :
    gridColSet V j = {x | x.2 = j} := Eq.symm rfl

@[simp, grind =] lemma mem_gridColSet {V : Type*} {k : ℕ} {j : Fin k} {x : V × Fin k} :
    x ∈ gridColSet V j ↔ x.2 = j := Iff.rfl

/-- Core column region (`0`-indexed columns `4 .. k - 5`) of `V × Fin k`. -/
def gridCoreCols (V : Type*) (k : ℕ) : Set (V × Fin k) :=
  {x | 4 ≤ x.2.val ∧ x.2.val + 5 ≤ k}

lemma gridCoreCols_def (V : Type*) (k : ℕ) :
    gridCoreCols V k = {x | 4 ≤ x.2.val ∧ x.2.val + 5 ≤ k} := Eq.symm rfl

@[simp, grind =] lemma mem_gridCoreCols {V : Type*} {k : ℕ} {x : V × Fin k} :
    x ∈ gridCoreCols V k ↔ 4 ≤ x.2.val ∧ x.2.val + 5 ≤ k := Iff.rfl

/-- Interior column region (`0`-indexed columns `6 .. k - 7`) of `V × Fin k`. -/
def gridInnerCols (V : Type*) (k : ℕ) : Set (V × Fin k) :=
  {x | 6 ≤ x.2.val ∧ x.2.val + 7 ≤ k}

lemma gridInnerCols_def (V : Type*) (k : ℕ) :
    gridInnerCols V k = {x | 6 ≤ x.2.val ∧ x.2.val + 7 ≤ k} := Eq.symm rfl

@[simp, grind =] lemma mem_gridInnerCols {V : Type*} {k : ℕ} {x : V × Fin k} :
    x ∈ gridInnerCols V k ↔ 6 ≤ x.2.val ∧ x.2.val + 7 ≤ k := Iff.rfl

/-- Every interior column vertex lies in the core column region. -/
lemma gridInnerCols_subset_gridCoreCols (V : Type*) (k : ℕ) :
    gridInnerCols V k ⊆ gridCoreCols V k := by
  rintro x ⟨h1, h2⟩
  exact ⟨by omega, by omega⟩

/-- Cyclic column-window map embedding `V × Fin k` into `V × Fin n₀` starting at column offset
`j₀ : Fin n₀`. -/
@[expose] def stripEmbed (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (x : V × Fin k) : V × Fin n₀ :=
  have := j₀.neZero
  (x.1, j₀ + Fin.ofNat n₀ x.2.val)

lemma stripEmbed_def (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (x : V × Fin k) :
    stripEmbed V j₀ x = (have := j₀.neZero; (x.1, j₀ + Fin.ofNat n₀ x.2.val)) := rfl

@[simp, grind =] lemma stripEmbed_apply (V : Type*) {k n₀ : ℕ} [NeZero n₀] (j₀ : Fin n₀)
    (x : V × Fin k) :
    stripEmbed V j₀ x = (x.1, j₀ + Fin.ofNat n₀ x.2.val) := rfl

@[simp] lemma stripEmbed_fst (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (x : V × Fin k) :
    (stripEmbed V j₀ x).1 = x.1 := rfl

/-- When `k ≤ n₀`, the `k`-column window map `stripEmbed V j₀` is injective. -/
theorem stripEmbed_injective (V : Type*) {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀) :
    Function.Injective (stripEmbed V (k := k) j₀) := by
  have := j₀.neZero
  rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ hxy
  simp only [stripEmbed_apply, Prod.mk.injEq] at hxy
  have h3 : (Fin.ofNat n₀ a₁.val).val = (Fin.ofNat n₀ a₂.val).val :=
    congrArg Fin.val (add_left_cancel hxy.2)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact Prod.ext hxy.1 (Fin.ext h3)

private lemma fin_add_ofNat_sub {n₀ x y : ℕ} [NeZero n₀] (hxy : x ≤ y) (j₀ : Fin n₀) :
    (j₀ + Fin.ofNat n₀ y) - (j₀ + Fin.ofNat n₀ x) = Fin.ofNat n₀ (y - x) := by
  have hadd : Fin.ofNat n₀ x + Fin.ofNat n₀ (y - x) = Fin.ofNat n₀ y := by
    ext
    simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.add_sub_of_le hxy]
  rw [← hadd, add_sub_add_left_eq_sub, add_sub_cancel_left]

private lemma cycleDist_stripEmbed_snd_le {k n₀ : ℕ} (j₀ : Fin n₀) (a b : Fin k) :
    cycleDist n₀ (have := j₀.neZero; j₀ + Fin.ofNat n₀ a.val)
        (have := j₀.neZero; j₀ + Fin.ofNat n₀ b.val) ≤
      Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) := by
  have := j₀.neZero
  rcases le_total a.val b.val with hab | hba
  · rw [cycleDist_def, fin_add_ofNat_sub hab j₀, Fin.val_ofNat]
    exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
  · rw [cycleDist_def, fin_add_ofNat_sub hba j₀, Fin.val_ofNat]
    exact (min_le_right _ _).trans ((Nat.mod_le _ _).trans (by omega))

/-- `stripEmbed V j₀` is distance-nonincreasing from `G □ pathGraph k` to `G □ cycleGraph n₀`. -/
theorem edist_stripEmbed_le {V : Type*} (G : SimpleGraph V) {k n₀ : ℕ} (j₀ : Fin n₀)
    (x y : V × Fin k) :
    (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) (stripEmbed V j₀ y) ≤
      (G □ pathGraph k).edist x y := by
  rw [edist_boxProd, edist_boxProd, edist_cycleGraph, edist_pathGraph]
  exact add_le_add le_rfl (Nat.cast_le.mpr (cycleDist_stripEmbed_snd_le j₀ x.2 y.2))

/-- Local radius-`r` ball reflection: when `x` lies at distance at least `r` from both ends of
`Fin k`, any vertex `z` of `G □ cycleGraph n₀` within extended distance `r` of `stripEmbed V j₀ x`
is the image `stripEmbed V j₀ y` of a vertex `y` in `V × Fin k` at the exact same extended distance
from `x` in `G □ pathGraph k`. -/
theorem exists_stripEmbed_eq_and_edist_eq_of_edist_le {V : Type*} (G : SimpleGraph V)
    {k n₀ r : ℕ} (j₀ : Fin n₀) {x : V × Fin k}
    (hx : r ≤ x.2.val ∧ x.2.val + (r + 1) ≤ k) {z : V × Fin n₀}
    (hz : (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z ≤ r) :
    ∃ y : V × Fin k, stripEmbed V j₀ y = z ∧
      (G □ pathGraph k).edist x y = (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z := by
  have := j₀.neZero
  have hcd_enat : (cycleDist n₀ (j₀ + Fin.ofNat n₀ x.2.val) z.2 : ℕ∞) ≤ r := by
    have hbox := hz
    rw [stripEmbed_apply, edist_boxProd, edist_cycleGraph] at hbox
    exact le_add_self.trans hbox
  have hcd : cycleDist n₀ (j₀ + Fin.ofNat n₀ x.2.val) z.2 ≤ r := by exact_mod_cast hcd_enat
  rw [cycleDist_def] at hcd
  rcases min_choice (z.2 - (j₀ + Fin.ofNat n₀ x.2.val)).val
      ((j₀ + Fin.ofNat n₀ x.2.val) - z.2).val with hmin | hmin
  · set δ := (z.2 - (j₀ + Fin.ofNat n₀ x.2.val)).val
    have : δ ≤ r := hmin ▸ hcd
    let y : V × Fin k := (z.1, ⟨x.2.val + δ, by omega⟩)
    have hy_emb : stripEmbed V j₀ y = z := by
      ext
      · rfl
      · simp only [stripEmbed_apply, y]
        have hadd : Fin.ofNat n₀ x.2.val + Fin.ofNat n₀ δ = Fin.ofNat n₀ (x.2.val + δ) := by
          ext; simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
        have hfin : Fin.ofNat n₀ δ = z.2 - (j₀ + Fin.ofNat n₀ x.2.val) := by
          ext; simp [δ]
        rw [← hadd, hfin, ← add_assoc, add_sub_cancel]
    refine ⟨y, hy_emb, le_antisymm ?_ (hy_emb ▸ edist_stripEmbed_le G j₀ x y)⟩
    rw [stripEmbed_apply, edist_boxProd, edist_boxProd, edist_pathGraph, edist_cycleGraph,
      cycleDist_def, hmin]
    refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
    dsimp [y]; omega
  · set δ := ((j₀ + Fin.ofNat n₀ x.2.val) - z.2).val
    have : δ ≤ r := hmin ▸ hcd
    let y : V × Fin k := (z.1, ⟨x.2.val - δ, by omega⟩)
    have hy_emb : stripEmbed V j₀ y = z := by
      ext
      · rfl
      · simp only [stripEmbed_apply, y]
        have hadd : Fin.ofNat n₀ (x.2.val - δ) + Fin.ofNat n₀ δ = Fin.ofNat n₀ x.2.val := by
          ext
          simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
          rw [Nat.sub_add_cancel (by omega)]
        have hfin : Fin.ofNat n₀ δ = (j₀ + Fin.ofNat n₀ x.2.val) - z.2 := by
          ext; simp [δ]
        have hsub : j₀ + Fin.ofNat n₀ (x.2.val - δ) =
            (j₀ + Fin.ofNat n₀ x.2.val) - Fin.ofNat n₀ δ := by
          rw [← hadd, ← add_assoc, add_sub_cancel_right]
        rw [hsub, hfin, sub_sub_cancel]
    refine ⟨y, hy_emb, le_antisymm ?_ (hy_emb ▸ edist_stripEmbed_le G j₀ x y)⟩
    rw [stripEmbed_apply, edist_boxProd, edist_boxProd, edist_pathGraph, edist_cycleGraph,
      cycleDist_def, hmin]
    refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
    dsimp [y]; omega

/-- Local radius-`2` ball reflection: when `x` lies in `0`-indexed columns `2 .. k - 3`, any vertex
`z` of `G □ cycleGraph n₀` within extended distance `2` of `stripEmbed V j₀ x` is the image
`stripEmbed V j₀ y` of a vertex `y` in `V × Fin k` at the exact same extended distance from `x` in
`G □ pathGraph k`. -/
theorem exists_stripEmbed_eq_and_edist_eq_of_edist_le_two {V : Type*} (G : SimpleGraph V)
    {k n₀ : ℕ} (j₀ : Fin n₀) {x : V × Fin k}
    (hx : 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k) {z : V × Fin n₀}
    (hz : (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z ≤ 2) :
    ∃ y : V × Fin k, stripEmbed V j₀ y = z ∧
      (G □ pathGraph k).edist x y = (G □ cycleGraph n₀).edist (stripEmbed V j₀ x) z :=
  exists_stripEmbed_eq_and_edist_eq_of_edist_le G j₀ hx hz

/-- Pushforward of a strip broadcast `b : V × Fin k → ℕ` along `stripEmbed V j₀`, extending by `0`
outside the window image. -/
noncomputable def stripPush (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀)
    (b : V × Fin k → ℕ) (z : V × Fin n₀) : ℕ := by
  classical
  exact if h : ∃ x : V × Fin k, stripEmbed V j₀ x = z then b h.choose else 0

lemma stripPush_def (V : Type*) {k n₀ : ℕ} (j₀ : Fin n₀) (b : V × Fin k → ℕ) (z : V × Fin n₀) :
    stripPush V j₀ b z =
      (have := Classical.propDecidable;
        if h : ∃ x : V × Fin k, stripEmbed V j₀ x = z then b h.choose else 0) := Eq.symm rfl

@[simp] lemma stripPush_stripEmbed {V : Type*} {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀)
    (b : V × Fin k → ℕ) (x : V × Fin k) :
    stripPush V j₀ b (stripEmbed V j₀ x) = b x := by
  classical
  dsimp [stripPush]
  split_ifs with h
  · exact congrArg b (stripEmbed_injective V hk j₀ h.choose_spec)
  · exact (h ⟨x, rfl⟩).elim

/-- Outside the image of `stripEmbed V j₀`, the pushforward broadcast `stripPush V j₀ b`
vanishes. -/
lemma stripPush_of_forall_ne {V : Type*} {k n₀ : ℕ} (j₀ : Fin n₀) (b : V × Fin k → ℕ)
    {z : V × Fin n₀} (hz : ∀ x : V × Fin k, stripEmbed V j₀ x ≠ z) :
    stripPush V j₀ b z = 0 := by
  classical
  dsimp [stripPush]
  split_ifs with h
  · exact (hz h.choose h.choose_spec).elim
  · rfl

/-- Pushing an `m`-limited broadcast forward along `stripEmbed V j₀` preserves `m`-limitedness. -/
lemma stripPush_isLimitedBroadcast {V : Type*} {m k n₀ : ℕ} {b : V × Fin k → ℕ}
    (hb : IsLimitedBroadcast m b) (j₀ : Fin n₀) :
    IsLimitedBroadcast m (stripPush V j₀ b) := by
  classical
  rw [isLimitedBroadcast_iff] at hb ⊢
  intro z
  rw [stripPush_def]
  split_ifs with h
  · exact hb h.choose
  · exact Nat.zero_le m

/-- If `g x = 0` or `g x = f (stripEmbed V j₀ x)` for all `x`, then `stripPush V j₀ g z` is `0`
or `f z` for all `z`. -/
lemma stripPush_eq_zero_or_eq {V : Type*} {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀)
    {f : V × Fin n₀ → ℕ} {g : V × Fin k → ℕ}
    (hg : ∀ x, g x = 0 ∨ g x = f (stripEmbed V j₀ x)) (z : V × Fin n₀) :
    stripPush V j₀ g z = 0 ∨ stripPush V j₀ g z = f z := by
  classical
  by_cases hz : ∃ x : V × Fin k, stripEmbed V j₀ x = z
  · obtain ⟨x, rfl⟩ := hz
    rw [stripPush_stripEmbed hk]
    exact hg x
  · push Not at hz
    exact Or.inl (stripPush_of_forall_ne j₀ g hz)

/-- When `k ≤ n₀`, pushing a broadcast forward along `stripEmbed V j₀` preserves `broadcastCost`. -/
theorem broadcastCost_stripPush {V : Type*} [Fintype V] {k n₀ : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀)
    (b : V × Fin k → ℕ) :
    broadcastCost (stripPush V j₀ b) = broadcastCost b := by
  classical
  rw [broadcastCost_def, broadcastCost_def]
  let img : Finset (V × Fin n₀) :=
    (Finset.univ : Finset (V × Fin k)).image (stripEmbed V (k := k) j₀)
  have hzero : ∀ z ∈ Finset.univ \ img, stripPush V j₀ b z = 0 := by
    intro z hz
    simp only [img, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
      not_exists] at hz
    exact stripPush_of_forall_ne j₀ b hz
  rw [← Finset.sum_sdiff (Finset.subset_univ img), Finset.sum_eq_zero hzero, zero_add,
    Finset.sum_image (fun x _ y _ hxy ↦ stripEmbed_injective V hk j₀ hxy)]
  exact Finset.sum_congr rfl fun x _ ↦ stripPush_stripEmbed hk j₀ b x

/-- When `k ≤ n₀`, the image under `stripEmbed V j₀` of the broadcast range of `b` is contained
in the broadcast range of `stripPush V j₀ b`. -/
lemma image_broadcastRange_subset_stripPush {V : Type*} (G : SimpleGraph V) {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) (b : V × Fin k → ℕ) :
    stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange b) ⊆
      (G □ cycleGraph n₀).broadcastRange (stripPush V j₀ b) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_broadcastRange] at hy ⊢
  obtain ⟨u, hu⟩ := hy
  rw [broadcastHears_iff] at hu
  refine ⟨stripEmbed V j₀ u, ?_⟩
  rw [broadcastHears_iff, stripPush_stripEmbed hk]
  exact ⟨hu.1, (edist_stripEmbed_le G j₀ u y).trans hu.2⟩

/-- Exact broadcast-range correspondence: if `g` is `r`-limited and supported in `0`-indexed
columns `r .. k - (r + 1)` with `k ≤ n₀`, then the broadcast range of `stripPush V j₀ g` in
`G □ cycleGraph n₀` equals `stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g)`. -/
theorem broadcastRange_stripPush_eq_image_of_limited {V : Type*} (G : SimpleGraph V)
    {k n₀ r : ℕ} (hk : k ≤ n₀) (j₀ : Fin n₀) {g : V × Fin k → ℕ}
    (hlim : IsLimitedBroadcast r g)
    (hsupp : ∀ x, 0 < g x → r ≤ x.2.val ∧ x.2.val + (r + 1) ≤ k) :
    (G □ cycleGraph n₀).broadcastRange (stripPush V j₀ g) =
      stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g) := by
  refine le_antisymm ?_ (image_broadcastRange_subset_stripPush G hk j₀ g)
  intro z hz
  rw [mem_broadcastRange] at hz
  obtain ⟨uz, huz⟩ := hz
  rw [broadcastHears_iff] at huz
  by_cases hex : ∃ u : V × Fin k, stripEmbed V j₀ u = uz
  · obtain ⟨u, rfl⟩ := hex
    rw [stripPush_stripEmbed hk] at huz
    have hu_le : g u ≤ r := isLimitedBroadcast_iff.mp hlim u
    have hdist : (G □ cycleGraph n₀).edist (stripEmbed V j₀ u) z ≤ r :=
      huz.2.trans (Nat.cast_le.mpr hu_le)
    obtain ⟨y, rfl, hedist⟩ :=
      exists_stripEmbed_eq_and_edist_eq_of_edist_le G j₀ (hsupp u huz.1) hdist
    refine ⟨y, ?_, rfl⟩
    rw [mem_broadcastRange]
    exact ⟨u, broadcastHears_iff.mpr ⟨huz.1, hedist.trans_le huz.2⟩⟩
  · push Not at hex
    rw [stripPush_of_forall_ne j₀ g hex] at huz
    exact (Nat.lt_irrefl 0 huz.1).elim

/-- Exact broadcast-range correspondence: if `g` is `2`-limited and supported in `0`-indexed
columns `2 .. k - 3` with `k ≤ n₀`, then the broadcast range of `stripPush V j₀ g` in
`G □ cycleGraph n₀` equals `stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g)`. -/
theorem broadcastRange_stripPush_eq_image {V : Type*} (G : SimpleGraph V) {k n₀ : ℕ}
    (hk : k ≤ n₀) (j₀ : Fin n₀) {g : V × Fin k → ℕ} (hlim : IsLimitedBroadcast 2 g)
    (hsupp : ∀ x, 0 < g x → 2 ≤ x.2.val ∧ x.2.val + 3 ≤ k) :
    (G □ cycleGraph n₀).broadcastRange (stripPush V j₀ g) =
      stripEmbed V j₀ '' ((G □ pathGraph k).broadcastRange g) :=
  broadcastRange_stripPush_eq_image_of_limited G hk j₀ hlim hsupp

end GridWindow

end PaperLib.SimpleGraph

end
