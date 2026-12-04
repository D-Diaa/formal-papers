module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Play-Type Hysteresis Operators, Rainflow Reductions, and Convexity

Discrete play-type hysteresis operators with deadband width `r ≥ 0` on scalar trajectories
`xs : List ℝ`, establishing state-band invariants, translation and reflection symmetries,
idempotence and collinear turning-point elimination, the four-point Rainflow cycle-extraction
identity, exact evaluation on irreducible alternating residues via unimodal nested intervals,
joint continuity on `(Fin n → ℝ) × ℝ`, and convexity on `Fin n → ℝ`.

## Main definitions

- `PaperLib.Rainflow.playStep`, `PaperLib.Rainflow.IsPlayState`, `PaperLib.Rainflow.playShift`,
  `PaperLib.Rainflow.playSwap`: single-step play state transition `(v, a, b)`, deadband width
  invariant `2 * v ≤ a + b ≤ 2 * v + r`, vertical state shift, and reflection swap.
- `PaperLib.Rainflow.playRunAux`, `PaperLib.Rainflow.playRun`, `PaperLib.Rainflow.playVariation`:
  list fold of the play operator from an arbitrary state, canonical initialization at the first
  sample `(0, -x₀, x₀)`, and cumulative play total variation.
- `PaperLib.Rainflow.adjacentRangesSum`, `PaperLib.Rainflow.IsIrreducibleAlternating`:
  deadband-clipped sum of consecutive absolute swings and four-point-irreducible strictly
  alternating turning-point sequences.

## Main results

- `PaperLib.Rainflow.playStep_collinear`, `PaperLib.Rainflow.playRun_collinear`,
  `PaperLib.Rainflow.playStep_fourPoint`, `PaperLib.Rainflow.playRun_fourPoint`,
  `PaperLib.Rainflow.playVariation_fourPoint`:
  collinear intermediate-point elimination and four-point Rainflow cycle reduction.
- `PaperLib.Rainflow.playVariation_of_isIrreducibleAlternating`:
  exact equality between play total variation and `adjacentRangesSum` on irreducible alternating
  sequences.
- `PaperLib.Rainflow.continuous_playVariation_ofFn`,
  `PaperLib.Rainflow.convexOn_playVariation_ofFn`:
  joint continuity in trajectory and deadband width, and convexity in the trajectory vector.

## References

* M. Brokate, "Some BV properties of the Preisach hysteresis operator", *Applicable Analysis*
  **32** (1989), 229–241, doi:10.1080/00036818908839851.
* M. Brokate and J. Sprekels, *Hysteresis and Phase Transitions*, Applied Mathematical Sciences
  **121**, Springer, 1996, doi:10.1007/978-1-4612-4048-8.
* A. Visintin, *Differential Models of Hysteresis*, Applied Mathematical Sciences **111**,
  Springer, 1994, doi:10.1007/978-3-662-11557-2.
* M. Al Janaideh and P. Krejčí, "An inversion formula for a Prandtl-Ishlinskii operator with time
  dependent thresholds", *Physica B: Condensed Matter* **406** (2011), 1528–1532,
  doi:10.1016/j.physb.2011.01.062.
* P. Johannesson and J.-J. Thomas, "Extrapolation of Rainflow Matrices", *Extremes* **4** (2001),
  241–262, doi:10.1023/a:1015277305308.
-/

public section

namespace PaperLib.Rainflow

/-! ### Core definitions and algebraic API -/

/-- Single-step state update of the discrete play hysteresis operator with deadband width `r`,
mapping `(v, a, b)` at input `x` to `(v', max a (v' - x), max b (v' + x))` where
`v' = max v (max (a + x - r) (b - x - r))`. -/
@[expose] def playStep (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) : ℝ × ℝ × ℝ :=
  let v' := max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r))
  (v', max s.2.1 (v' - x), max s.2.2 (v' + x))

theorem playStep_def (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    playStep r s x =
      let v' := max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r))
      (v', max s.2.1 (v' - x), max s.2.2 (v' + x)) :=
  rfl

@[simp, grind =]
theorem playStep_fst (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    (playStep r s x).1 = max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) :=
  rfl

@[simp, grind =]
theorem playStep_snd_fst (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    (playStep r s x).2.1 =
      max s.2.1 (max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) - x) :=
  rfl

@[simp, grind =]
theorem playStep_snd_snd (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    (playStep r s x).2.2 =
      max s.2.2 (max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) + x) :=
  rfl

/-- Deadband state invariant `2 * v ≤ a + b ≤ 2 * v + r` for a play operator state
`s = (v, a, b)`, expressing that `[v - a, b - v]` is a nonempty closed interval of width at most
`r`. -/
@[expose] def IsPlayState (r : ℝ) (s : ℝ × ℝ × ℝ) : Prop :=
  2 * s.1 ≤ s.2.1 + s.2.2 ∧ s.2.1 + s.2.2 ≤ 2 * s.1 + r

theorem isPlayState_def (r : ℝ) (s : ℝ × ℝ × ℝ) :
    IsPlayState r s ↔ 2 * s.1 ≤ s.2.1 + s.2.2 ∧ s.2.1 + s.2.2 ≤ 2 * s.1 + r :=
  Iff.rfl

@[simp, grind =]
theorem isPlayState_mk (r v a b : ℝ) :
    IsPlayState r (v, a, b) ↔ 2 * v ≤ a + b ∧ a + b ≤ 2 * v + r :=
  Iff.rfl

/-- Uniform additive translation `(v + c, a + c, b + c)` of all three play-state coordinates,
preserving the deadband interval `[v - a, b - v]` while incrementing accumulated variation by
`c`. -/
@[expose] def playShift (c : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1 + c, s.2.1 + c, s.2.2 + c)

theorem playShift_def (c : ℝ) (s : ℝ × ℝ × ℝ) :
    playShift c s = (s.1 + c, s.2.1 + c, s.2.2 + c) :=
  rfl

@[simp, grind =]
theorem playShift_fst (c : ℝ) (s : ℝ × ℝ × ℝ) : (playShift c s).1 = s.1 + c :=
  rfl

@[simp, grind =]
theorem playShift_snd_fst (c : ℝ) (s : ℝ × ℝ × ℝ) : (playShift c s).2.1 = s.2.1 + c :=
  rfl

@[simp, grind =]
theorem playShift_snd_snd (c : ℝ) (s : ℝ × ℝ × ℝ) : (playShift c s).2.2 = s.2.2 + c :=
  rfl

@[simp, grind =]
theorem playShift_zero (s : ℝ × ℝ × ℝ) : playShift 0 s = s := by
  ext <;> simp

@[simp, grind =]
theorem playShift_playShift (c₁ c₂ : ℝ) (s : ℝ × ℝ × ℝ) :
    playShift c₁ (playShift c₂ s) = playShift (c₂ + c₁) s := by
  ext <;> simp [add_assoc]

/-- Reflection involution `(v, b, a)` swapping the lower and upper envelope coordinates of a play
state under input negation `x ↦ -x`. -/
@[expose] def playSwap (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (s.1, s.2.2, s.2.1)

theorem playSwap_def (s : ℝ × ℝ × ℝ) : playSwap s = (s.1, s.2.2, s.2.1) :=
  rfl

@[simp, grind =]
theorem playSwap_fst (s : ℝ × ℝ × ℝ) : (playSwap s).1 = s.1 :=
  rfl

@[simp, grind =]
theorem playSwap_snd_fst (s : ℝ × ℝ × ℝ) : (playSwap s).2.1 = s.2.2 :=
  rfl

@[simp, grind =]
theorem playSwap_snd_snd (s : ℝ × ℝ × ℝ) : (playSwap s).2.2 = s.2.1 :=
  rfl

@[simp, grind =]
theorem playSwap_playSwap (s : ℝ × ℝ × ℝ) : playSwap (playSwap s) = s := by
  ext <;> rfl

@[simp, grind =]
theorem playSwap_playShift (c : ℝ) (s : ℝ × ℝ × ℝ) :
    playSwap (playShift c s) = playShift c (playSwap s) :=
  rfl

/-- Iterated play-operator fold across a list of scalar inputs starting from state `s`. -/
@[expose] def playRunAux (r : ℝ) (s : ℝ × ℝ × ℝ) (xs : List ℝ) : ℝ × ℝ × ℝ :=
  xs.foldl (playStep r) s

theorem playRunAux_def (r : ℝ) (s : ℝ × ℝ × ℝ) (xs : List ℝ) :
    playRunAux r s xs = xs.foldl (playStep r) s :=
  rfl

@[simp, grind =]
theorem playRunAux_nil (r : ℝ) (s : ℝ × ℝ × ℝ) : playRunAux r s [] = s :=
  rfl

@[simp, grind =]
theorem playRunAux_cons (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) (xs : List ℝ) :
    playRunAux r s (x :: xs) = playRunAux r (playStep r s x) xs :=
  rfl

@[simp, grind =]
theorem playRunAux_append (r : ℝ) (s : ℝ × ℝ × ℝ) (xs ys : List ℝ) :
    playRunAux r s (xs ++ ys) = playRunAux r (playRunAux r s xs) ys :=
  List.foldl_append

/-- Canonical play-operator run on a scalar trajectory `xs`, initializing at `(0, -x₀, x₀)` on the
first sample `x₀` and returning `(0, 0, 0)` on the empty trajectory. -/
@[expose] def playRun (r : ℝ) : List ℝ → ℝ × ℝ × ℝ
  | [] => (0, 0, 0)
  | x₀ :: rest => playRunAux r (0, -x₀, x₀) rest

@[simp, grind =]
theorem playRun_nil (r : ℝ) : playRun r [] = (0, 0, 0) :=
  rfl

@[simp, grind =]
theorem playRun_singleton (r x₀ : ℝ) : playRun r [x₀] = (0, -x₀, x₀) :=
  rfl

theorem playRun_cons (r x₀ : ℝ) (rest : List ℝ) :
    playRun r (x₀ :: rest) = playRunAux r (0, -x₀, x₀) rest :=
  rfl

/-- Cumulative total variation `(playRun r xs).1` of the play hysteresis operator with deadband
width `r` along `xs`. -/
@[expose] def playVariation (r : ℝ) (xs : List ℝ) : ℝ :=
  (playRun r xs).1

theorem playVariation_def (r : ℝ) (xs : List ℝ) : playVariation r xs = (playRun r xs).1 :=
  rfl

@[simp, grind =]
theorem playVariation_nil (r : ℝ) : playVariation r [] = 0 :=
  rfl

@[simp, grind =]
theorem playVariation_singleton (r x₀ : ℝ) : playVariation r [x₀] = 0 :=
  rfl

/-- Sum of deadband-clipped adjacent variations `∑ max 0 (|x_{k+1} - x_k| - r)` along a list of
real numbers. -/
@[expose] def adjacentRangesSum (r : ℝ) : List ℝ → ℝ
  | a :: b :: rest => max 0 (|b - a| - r) + adjacentRangesSum r (b :: rest)
  | _ => 0

@[simp, grind =]
theorem adjacentRangesSum_nil (r : ℝ) : adjacentRangesSum r [] = 0 :=
  rfl

@[simp, grind =]
theorem adjacentRangesSum_singleton (r a : ℝ) : adjacentRangesSum r [a] = 0 :=
  rfl

@[simp, grind =]
theorem adjacentRangesSum_cons_cons (r a b : ℝ) (rest : List ℝ) :
    adjacentRangesSum r (a :: b :: rest) =
      max 0 (|b - a| - r) + adjacentRangesSum r (b :: rest) :=
  rfl

@[simp, grind =]
theorem adjacentRangesSum_neg (r : ℝ) (xs : List ℝ) :
    adjacentRangesSum r (xs.map Neg.neg) = adjacentRangesSum r xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.map_cons] at ih ⊢
      rw [adjacentRangesSum_cons_cons, adjacentRangesSum_cons_cons, ih]
      have hab : |-b - -a| = |b - a| := by rw [← abs_neg]; ring_nf
      rw [hab]

theorem adjacentRangesSum_nonneg (r : ℝ) (xs : List ℝ) : 0 ≤ adjacentRangesSum r xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact le_rfl
    | cons b tail =>
      simp only [adjacentRangesSum_cons_cons]
      exact add_nonneg (le_max_left 0 _) ih

/-- Predicate asserting that a turning-point trajectory `qs` has distinct adjacent points,
strictly alternating consecutive increments, and no four-point Rainflow reducible quadruple. -/
@[expose] def IsIrreducibleAlternating (qs : List ℝ) : Prop :=
  (∀ i (h : i + 1 < qs.length), qs[i] ≠ qs[i + 1]) ∧
    (∀ i (h : i + 2 < qs.length), (qs[i + 1] - qs[i]) * (qs[i + 2] - qs[i + 1]) < 0) ∧
    (∀ i (h : i + 3 < qs.length),
      ¬(|qs[i + 2] - qs[i + 1]| ≤ |qs[i + 1] - qs[i]| ∧
        |qs[i + 2] - qs[i + 1]| ≤ |qs[i + 3] - qs[i + 2]|))

theorem isIrreducibleAlternating_def (qs : List ℝ) :
    IsIrreducibleAlternating qs ↔
      (∀ i (h : i + 1 < qs.length), qs[i] ≠ qs[i + 1]) ∧
        (∀ i (h : i + 2 < qs.length), (qs[i + 1] - qs[i]) * (qs[i + 2] - qs[i + 1]) < 0) ∧
        (∀ i (h : i + 3 < qs.length),
          ¬(|qs[i + 2] - qs[i + 1]| ≤ |qs[i + 1] - qs[i]| ∧
            |qs[i + 2] - qs[i + 1]| ≤ |qs[i + 3] - qs[i + 2]|)) :=
  Iff.rfl

@[simp]
theorem isIrreducibleAlternating_nil : IsIrreducibleAlternating [] :=
  ⟨by intro i h; simp at h, by intro i h; simp at h, by intro i h; simp at h⟩

@[simp]
theorem isIrreducibleAlternating_singleton (a : ℝ) : IsIrreducibleAlternating [a] :=
  ⟨by intro i h; simp at h, by intro i h; simp at h, by intro i h; simp at h⟩

@[simp, grind =]
theorem isIrreducibleAlternating_pair_iff (a b : ℝ) :
    IsIrreducibleAlternating [a, b] ↔ a ≠ b := by
  rw [isIrreducibleAlternating_def]
  constructor
  · intro h
    exact h.1 0 (by simp)
  · intro hab
    refine ⟨?_, by intro i h; simp at h, by intro i h; simp at h⟩
    intro i h
    have hi : i = 0 := by simp at h; omega
    subst hi
    exact hab

private lemma ne_of_mul_sub_neg {a b c : ℝ} (h : (b - a) * (c - b) < 0) : a ≠ b ∧ b ≠ c := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp at h

@[simp, grind =]
theorem isIrreducibleAlternating_triple_iff (a b c : ℝ) :
    IsIrreducibleAlternating [a, b, c] ↔ (b - a) * (c - b) < 0 := by
  rw [isIrreducibleAlternating_def]
  constructor
  · intro h
    exact h.2.1 0 (by simp)
  · intro habc
    obtain ⟨hab, hbc⟩ := ne_of_mul_sub_neg habc
    refine ⟨?_, ?_, by intro i h; simp at h⟩
    · intro i h
      have hi : i = 0 ∨ i = 1 := by simp at h; omega
      rcases hi with rfl | rfl
      · exact hab
      · exact hbc
    · intro i h
      have hi : i = 0 := by simp at h; omega
      subst hi
      exact habc

/-- Dropping the head element preserves `IsIrreducibleAlternating`. -/
theorem IsIrreducibleAlternating.tail {a : ℝ} {qs : List ℝ}
    (h : IsIrreducibleAlternating (a :: qs)) : IsIrreducibleAlternating qs := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have h1' := h1 (i + 1) (by simp; omega)
    simpa only [List.getElem_cons_succ] using h1'
  · intro i hi
    have h2' := h2 (i + 1) (by simp; omega)
    simpa only [Nat.add_right_comm i 1 2, List.getElem_cons_succ] using h2'
  · intro i hi
    have h3' := h3 (i + 1) (by simp; omega)
    simpa only [Nat.add_right_comm i 1 2, Nat.add_right_comm i 1 3,
      List.getElem_cons_succ] using h3'

/-- Taking any prefix preserves `IsIrreducibleAlternating`. -/
theorem IsIrreducibleAlternating.take {qs : List ℝ} (h : IsIrreducibleAlternating qs) (n : ℕ) :
    IsIrreducibleAlternating (qs.take n) := by
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i + 1 < qs.length := by simp at hi; omega
    simpa only [List.getElem_take] using h1 i hi'
  · intro i hi
    have hi' : i + 2 < qs.length := by simp at hi; omega
    simpa only [List.getElem_take] using h2 i hi'
  · intro i hi
    have hi' : i + 3 < qs.length := by simp at hi; omega
    simpa only [List.getElem_take] using h3 i hi'

/-- Dropping any prefix preserves `IsIrreducibleAlternating`. -/
theorem IsIrreducibleAlternating.drop {qs : List ℝ} (h : IsIrreducibleAlternating qs) (n : ℕ) :
    IsIrreducibleAlternating (qs.drop n) := by
  induction n generalizing qs with
  | zero => exact h
  | succ k ih =>
    cases qs with
    | nil => exact isIrreducibleAlternating_nil
    | cons a rest => exact ih h.tail

/-- Inductive step characterization of `IsIrreducibleAlternating` on a list of length at least
four. -/
@[grind =]
theorem isIrreducibleAlternating_cons₄_iff (a b c d : ℝ) (rest : List ℝ) :
    IsIrreducibleAlternating (a :: b :: c :: d :: rest) ↔
      (b - a) * (c - b) < 0 ∧
        ¬(|c - b| ≤ |b - a| ∧ |c - b| ≤ |d - c|) ∧
        IsIrreducibleAlternating (b :: c :: d :: rest) := by
  constructor
  · intro h
    exact ⟨h.2.1 0 (by simp), h.2.2 0 (by simp), h.tail⟩
  · rintro ⟨habc, hfour, htail⟩
    obtain ⟨hab, _⟩ := ne_of_mul_sub_neg habc
    rcases htail with ⟨ht1, ht2, ht3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hab
      | succ j => exact ht1 j (by simpa using hi)
    · intro i hi
      cases i with
      | zero => exact habc
      | succ j => exact ht2 j (by simpa using hi)
    · intro i hi
      cases i with
      | zero => exact hfour
      | succ j => exact ht3 j (by simpa using hi)

@[simp, grind =]
theorem isIrreducibleAlternating_neg_iff (qs : List ℝ) :
    IsIrreducibleAlternating (qs.map Neg.neg) ↔ IsIrreducibleAlternating qs := by
  suffices ∀ l : List ℝ, IsIrreducibleAlternating l → IsIrreducibleAlternating (l.map Neg.neg) by
    refine ⟨fun h ↦ ?_, this qs⟩
    have h' := this (qs.map Neg.neg) h
    simpa [List.map_map, Function.comp_def] using h'
  intro l hl
  rcases hl with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map, ne_eq, neg_inj]
    exact h1 i hi
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hmul : (-l[i + 1] - -l[i]) * (-l[i + 2] - -l[i + 1]) =
        (l[i + 1] - l[i]) * (l[i + 2] - l[i + 1]) := by ring
    rw [hmul]
    exact h2 i hi
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have ha1 : |-l[i + 2] - -l[i + 1]| = |l[i + 2] - l[i + 1]| := by
      rw [← abs_neg]; ring_nf
    have ha2 : |-l[i + 1] - -l[i]| = |l[i + 1] - l[i]| := by
      rw [← abs_neg]; ring_nf
    have ha3 : |-l[i + 3] - -l[i + 2]| = |l[i + 3] - l[i + 2]| := by
      rw [← abs_neg]; ring_nf
    rw [ha1, ha2, ha3]
    exact h3 i hi

/-! ### State invariants, symmetries, and basic bounds -/

/-- The initial play state `(0, -x₀, x₀)` satisfies `IsPlayState r` whenever `0 ≤ r`. -/
theorem isPlayState_init {r : ℝ} (hr : 0 ≤ r) (x₀ : ℝ) : IsPlayState r (0, -x₀, x₀) := by
  simp [hr]

@[simp, grind =]
theorem isPlayState_playShift {r : ℝ} (c : ℝ) (s : ℝ × ℝ × ℝ) :
    IsPlayState r (playShift c s) ↔ IsPlayState r s := by
  rw [isPlayState_def, isPlayState_def]
  simp only [playShift_fst, playShift_snd_fst, playShift_snd_snd]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

@[simp, grind =]
theorem isPlayState_playSwap {r : ℝ} (s : ℝ × ℝ × ℝ) :
    IsPlayState r (playSwap s) ↔ IsPlayState r s := by
  rw [isPlayState_def, isPlayState_def]
  simp only [playSwap_fst, playSwap_snd_fst, playSwap_snd_snd, add_comm]

/-- `playStep r` preserves the deadband invariant `IsPlayState r` for any `0 ≤ r`. -/
theorem IsPlayState.playStep {r : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r) (hs : IsPlayState r s)
    (x : ℝ) : IsPlayState r (playStep r s x) := by
  rcases hs with ⟨_, hhigh⟩
  rw [isPlayState_def, playStep_fst, playStep_snd_fst, playStep_snd_snd]
  set v' := max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r))
  have hv0 : s.1 ≤ v' := le_max_left _ _
  have hva : s.2.1 + x - r ≤ v' := (le_max_left _ _).trans (le_max_right _ _)
  have hvb : s.2.2 - x - r ≤ v' := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · have ha : v' - x ≤ max s.2.1 (v' - x) := le_max_right _ _
    have hb : v' + x ≤ max s.2.2 (v' + x) := le_max_right _ _
    linarith
  · rcases le_total s.2.1 (v' - x) with ha | ha <;>
      rcases le_total s.2.2 (v' + x) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; linarith
    · rw [max_eq_right ha, max_eq_left hb]; linarith
    · rw [max_eq_left ha, max_eq_right hb]; linarith
    · rw [max_eq_left ha, max_eq_left hb]; linarith

/-- `playRunAux r` preserves `IsPlayState r` across any input trajectory when `0 ≤ r`. -/
theorem IsPlayState.playRunAux {r : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r) (hs : IsPlayState r s)
    (xs : List ℝ) : IsPlayState r (playRunAux r s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x _ ih => exact ih (hs.playStep hr x)

/-- `playRun r xs` satisfies `IsPlayState r` for every trajectory `xs` when `0 ≤ r`. -/
theorem isPlayState_playRun {r : ℝ} (hr : 0 ≤ r) (xs : List ℝ) :
    IsPlayState r (playRun r xs) := by
  cases xs with
  | nil => simp [hr]
  | cons x₀ rest => exact (isPlayState_init hr x₀).playRunAux hr rest

/-- Stepping at `x₀` from the initial state `(0, -x₀, x₀)` is a fixed point for `0 ≤ r`. -/
@[simp, grind =]
theorem playStep_init_self {r : ℝ} (hr : 0 ≤ r) (x₀ : ℝ) :
    playStep r (0, -x₀, x₀) x₀ = (0, -x₀, x₀) := by
  have hv : max (0 : ℝ) (max (-x₀ + x₀ - r) (x₀ - x₀ - r)) = 0 := by
    have h1 : max (-x₀ + x₀ - r) (x₀ - x₀ - r) = -r := by ring_nf; exact max_self (-r)
    rw [h1]
    exact max_eq_left (by linarith)
  rw [playStep_def]
  dsimp only
  rw [hv]
  ext <;> simp

/-- `playRun` on `x₀ :: rest` equals `playRunAux` on the full list `x₀ :: rest` starting from
`(0, -x₀, x₀)` whenever `0 ≤ r`. -/
theorem playRun_cons_eq_playRunAux {r : ℝ} (hr : 0 ≤ r) (x₀ : ℝ) (rest : List ℝ) :
    playRun r (x₀ :: rest) = playRunAux r (0, -x₀, x₀) (x₀ :: rest) := by
  rw [playRun_cons, playRunAux_cons, playStep_init_self hr]

/-- `playStep` commutes with uniform vertical shifts `playShift c`. -/
@[simp, grind =]
theorem playStep_playShift (r c : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    playStep r (playShift c s) x = playShift c (playStep r s x) := by
  have hv :
      max (s.1 + c) (max (s.2.1 + c + x - r) (s.2.2 + c - x - r)) =
        max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) + c := by
    have h1 : s.2.1 + c + x - r = (s.2.1 + x - r) + c := by ring
    have h2 : s.2.2 + c - x - r = (s.2.2 - x - r) + c := by ring
    rw [h1, h2, max_add_add_right, max_add_add_right]
  ext
  · simpa [playStep_def, playShift_def] using hv
  · simp only [playStep_snd_fst, playShift_fst, playShift_snd_fst, playShift_snd_snd, hv]
    have hsub :
        max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) + c - x =
          (max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) - x) + c := by ring
    rw [hsub, max_add_add_right]
  · simp only [playStep_snd_snd, playShift_fst, playShift_snd_fst, playShift_snd_snd, hv]
    have hadd :
        max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) + c + x =
          (max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) + x) + c := by ring
    rw [hadd, max_add_add_right]

/-- `playRunAux` commutes with `playShift c`. -/
@[simp, grind =]
theorem playRunAux_playShift (r c : ℝ) (s : ℝ × ℝ × ℝ) (xs : List ℝ) :
    playRunAux r (playShift c s) xs = playShift c (playRunAux r s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih => rw [playRunAux_cons, playStep_playShift, ih, playRunAux_cons]

/-- `playStep` intertwines input negation with `playSwap`. -/
@[simp, grind =]
theorem playStep_neg (r : ℝ) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    playStep r (playSwap s) (-x) = playSwap (playStep r s x) := by
  have hv :
      max s.1 (max (s.2.2 + -x - r) (s.2.1 - -x - r)) =
        max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) := by
    have h1 : s.2.2 + -x - r = s.2.2 - x - r := by ring
    have h2 : s.2.1 - -x - r = s.2.1 + x - r := by ring
    rw [h1, h2, max_comm (s.2.2 - x - r) (s.2.1 + x - r)]
  ext
  · simpa [playStep_def, playSwap_def] using hv
  · rw [playStep_snd_fst, playSwap_fst, playSwap_snd_fst, playSwap_snd_snd, hv,
      sub_neg_eq_add, playSwap_snd_fst, playStep_snd_snd]
  · rw [playStep_snd_snd, playSwap_fst, playSwap_snd_fst, playSwap_snd_snd, hv,
      ← sub_eq_add_neg, playSwap_snd_snd, playStep_snd_fst]

/-- `playRunAux` on a negated list intertwines with `playSwap`. -/
theorem playRunAux_neg (r : ℝ) (s : ℝ × ℝ × ℝ) (xs : List ℝ) :
    playRunAux r (playSwap s) (xs.map Neg.neg) = playSwap (playRunAux r s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, playRunAux_cons, playStep_neg, ih]

/-- `playRun` on a negated list equals `playSwap` of `playRun` on the original list. -/
theorem playRun_neg (r : ℝ) (xs : List ℝ) :
    playRun r (xs.map Neg.neg) = playSwap (playRun r xs) := by
  cases xs with
  | nil => rfl
  | cons x₀ rest =>
    have hinit : (0, - -x₀, -x₀) = playSwap (0, -x₀, x₀) := by ext <;> simp
    rw [List.map_cons, playRun_cons, hinit, playRunAux_neg, playRun_cons]

/-- Play total variation is invariant under sign negation of the trajectory. -/
@[simp, grind =]
theorem playVariation_neg (r : ℝ) (xs : List ℝ) :
    playVariation r (xs.map Neg.neg) = playVariation r xs := by
  rw [playVariation_def, playRun_neg, playSwap_fst, playVariation_def]

/-- Repeated evaluation of `playStep r` at the same point `x` is idempotent for `0 ≤ r`. -/
theorem playStep_idem {r : ℝ} (hr : 0 ≤ r) (s : ℝ × ℝ × ℝ) (x : ℝ) :
    playStep r (playStep r s x) x = playStep r s x := by
  set s₁ := playStep r s x
  have hva : s.2.1 + x - r ≤ s₁.1 := (le_max_left _ _).trans (le_max_right _ _)
  have hvb : s.2.2 - x - r ≤ s₁.1 := (le_max_right _ _).trans (le_max_right _ _)
  have ha1 : s₁.2.1 + x - r ≤ s₁.1 := by
    change max s.2.1 (s₁.1 - x) + x - r ≤ s₁.1
    rcases le_total s.2.1 (s₁.1 - x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hb1 : s₁.2.2 - x - r ≤ s₁.1 := by
    change max s.2.2 (s₁.1 + x) - x - r ≤ s₁.1
    rcases le_total s.2.2 (s₁.1 + x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hv2 : max s₁.1 (max (s₁.2.1 + x - r) (s₁.2.2 - x - r)) = s₁.1 :=
    max_eq_left (max_le ha1 hb1)
  ext
  · simpa [playStep_fst] using hv2
  · simp only [playStep_snd_fst, hv2]
    exact max_eq_left (le_max_right s.2.1 (s₁.1 - x))
  · simp only [playStep_snd_snd, hv2]
    exact max_eq_left (le_max_right s.2.2 (s₁.1 + x))

/-- Consecutive duplicate samples `[a, a]` can be collapsed to `[a]` inside `playRun` for
`0 ≤ r`. -/
theorem playRun_idem {r : ℝ} (hr : 0 ≤ r) (L₁ L₂ : List ℝ) (a : ℝ) :
    playRun r (L₁ ++ [a, a] ++ L₂) = playRun r (L₁ ++ [a] ++ L₂) := by
  cases L₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append, playRun_cons, playRunAux_cons,
      playStep_init_self hr]
  | cons x₀ rest =>
    simp only [List.cons_append, playRun_cons, playRunAux_append, playRunAux_cons,
      playStep_idem hr]

/-- Consecutive duplicate samples `[a, a]` do not change `playVariation` when `0 ≤ r`. -/
theorem playVariation_idem {r : ℝ} (hr : 0 ≤ r) (L₁ L₂ : List ℝ) (a : ℝ) :
    playVariation r (L₁ ++ [a, a] ++ L₂) = playVariation r (L₁ ++ [a] ++ L₂) := by
  rw [playVariation_def, playRun_idem hr, playVariation_def]

private lemma le_playRunAux_fst (r : ℝ) (s : ℝ × ℝ × ℝ) (xs : List ℝ) :
    s.1 ≤ (playRunAux r s xs).1 := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x rest ih => exact (le_max_left _ _).trans (ih (playStep r s x))

/-- Play total variation is nonnegative for every `r` and every trajectory `xs`. -/
theorem playVariation_nonneg (r : ℝ) (xs : List ℝ) : 0 ≤ playVariation r xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x₀ rest =>
    rw [playVariation_def, playRun_cons]
    exact le_playRunAux_fst r (0, -x₀, x₀) rest

/-- If all pairs of samples in `xs` lie within distance `r`, the play total variation vanishes. -/
theorem playVariation_eq_zero_of_dist_le {r : ℝ} {xs : List ℝ}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, |x - y| ≤ r) : playVariation r xs = 0 := by
  cases xs with
  | nil => rfl
  | cons x₀ rest =>
    rw [playVariation_def, playRun_cons]
    suffices ∀ (l : List ℝ) (s : ℝ × ℝ × ℝ),
        (∀ z ∈ l, z ∈ x₀ :: rest) →
        s.1 = 0 → (∃ u ∈ x₀ :: rest, s.2.1 = -u) → (∃ w ∈ x₀ :: rest, s.2.2 = w) →
        (playRunAux r s l).1 = 0 by
      exact this rest (0, -x₀, x₀) (fun z hz ↦ List.mem_cons_of_mem x₀ hz) rfl
        ⟨x₀, List.mem_cons_self .., rfl⟩ ⟨x₀, List.mem_cons_self .., rfl⟩
    intro l
    induction l with
    | nil =>
      intro s _ hs1 _ _
      exact hs1
    | cons x tail ih =>
      intro s hl hs1 ⟨u, hu, hsu⟩ ⟨w, hw, hsw⟩
      have hx : x ∈ x₀ :: rest := hl x (List.mem_cons_self ..)
      have hxu : x - u ≤ r := (le_abs_self _).trans (h x hx u hu)
      have hwx : w - x ≤ r := (le_abs_self _).trans (h w hw x hx)
      have hv' : (playStep r s x).1 = 0 := by
        rw [playStep_fst, hs1, hsu, hsw]
        exact max_eq_left (max_le (by linarith) (by linarith))
      have hv0 : max (0 : ℝ) (max (-u + x - r) (w - x - r)) = 0 := by
        simpa [playStep_fst, hs1, hsu, hsw] using hv'
      have ha' : ∃ u' ∈ x₀ :: rest, (playStep r s x).2.1 = -u' := by
        have hstep : (playStep r s x).2.1 = max (-u) (-x) := by
          rw [playStep_snd_fst, hs1, hsu, hsw, hv0, zero_sub]
        rcases le_total (-u) (-x) with hle | hle
        · exact ⟨x, hx, by rw [hstep, max_eq_right hle]⟩
        · exact ⟨u, hu, by rw [hstep, max_eq_left hle]⟩
      have hb' : ∃ w' ∈ x₀ :: rest, (playStep r s x).2.2 = w' := by
        have hstep : (playStep r s x).2.2 = max w x := by
          rw [playStep_snd_snd, hs1, hsu, hsw, hv0, zero_add]
        rcases le_total w x with hle | hle
        · exact ⟨x, hx, by rw [hstep, max_eq_right hle]⟩
        · exact ⟨w, hw, by rw [hstep, max_eq_left hle]⟩
      exact ih (playStep r s x) (fun z hz ↦ hl z (List.mem_cons_of_mem x hz)) hv' ha' hb'

/-! ### Collinear elimination and four-point Rainflow reduction -/

/-- Helper characterizing `playStep r s₁ x` when `s₁` already contains `a` in its deadband
interval `[s₁.1 - s₁.2.1, s₁.2.2 - s₁.1]` and `a ≤ x`. -/
private lemma playStep_of_mem_of_le {r a x : ℝ} {s₁ : ℝ × ℝ × ℝ} (hr : 0 ≤ r)
    (hs₁ : IsPlayState r s₁) (ha_low : s₁.1 - a ≤ s₁.2.1) (hx : a ≤ x) :
    playStep r s₁ x =
      (max s₁.1 (s₁.2.1 + x - r), s₁.2.1, max s₁.2.2 (max s₁.1 (s₁.2.1 + x - r) + x)) := by
  have hhigh := hs₁.2
  have hβ : s₁.2.2 - x - r ≤ s₁.1 := by linarith
  have hv : max s₁.1 (max (s₁.2.1 + x - r) (s₁.2.2 - x - r)) = max s₁.1 (s₁.2.1 + x - r) := by
    rcases le_total (s₁.2.1 + x - r) (s₁.2.2 - x - r) with h | h
    · rw [max_eq_right h, max_eq_left hβ, max_eq_left (h.trans hβ)]
    · rw [max_eq_left h]
  have hα : max s₁.1 (s₁.2.1 + x - r) - x ≤ s₁.2.1 := by
    rcases le_total s₁.1 (s₁.2.1 + x - r) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  ext
  · simpa [playStep_fst] using hv
  · simp only [playStep_snd_fst, hv, max_eq_left hα]
  · simp only [playStep_snd_snd, hv]

private lemma playStep_collinear_of_le {r a b c : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r)
    (hs : IsPlayState r s) (hab : a ≤ b) (hbc : b ≤ c) :
    playStep r (playStep r (playStep r s a) b) c = playStep r (playStep r s a) c := by
  set s₁ := playStep r s a
  have hs₁ : IsPlayState r s₁ := hs.playStep hr a
  have ha_low : s₁.1 - a ≤ s₁.2.1 := le_max_right s.2.1 (s₁.1 - a)
  set s₂ := playStep r s₁ b
  have hs₂ : IsPlayState r s₂ := hs₁.playStep hr b
  have hb_low : s₂.1 - b ≤ s₂.2.1 := le_max_right s₁.2.1 (s₂.1 - b)
  have hs₂_eq := playStep_of_mem_of_le hr hs₁ ha_low hab
  have hs₃_eq := playStep_of_mem_of_le hr hs₂ hb_low hbc
  have hs₃'_eq := playStep_of_mem_of_le hr hs₁ ha_low (hab.trans hbc)
  have hs₂_fst : s₂.1 = max s₁.1 (s₁.2.1 + b - r) := congrArg Prod.fst hs₂_eq
  have hs₂_snd_fst : s₂.2.1 = s₁.2.1 := congrArg (fun p ↦ p.2.1) hs₂_eq
  have hs₂_snd_snd : s₂.2.2 = max s₁.2.2 (max s₁.1 (s₁.2.1 + b - r) + b) :=
    congrArg (fun p ↦ p.2.2) hs₂_eq
  have hbc_lin : s₁.2.1 + b - r ≤ s₁.2.1 + c - r := by linarith
  have hv_eq : max s₂.1 (s₂.2.1 + c - r) = max s₁.1 (s₁.2.1 + c - r) := by
    rw [hs₂_fst, hs₂_snd_fst, max_assoc, max_eq_right hbc_lin]
  have hv_le : max s₁.1 (s₁.2.1 + b - r) ≤ max s₁.1 (s₁.2.1 + c - r) := by
    rw [← hv_eq, ← hs₂_fst]
    exact le_max_left _ _
  rw [hs₃_eq, hs₃'_eq]
  ext
  · exact hv_eq
  · exact hs₂_snd_fst
  · dsimp only
    rw [hv_eq, hs₂_snd_snd, max_assoc]
    congr 1
    exact max_eq_right (add_le_add hv_le hbc)

/-- Collinear intermediate-point elimination: when `b` lies monotonically between `a` and `c`
(`0 ≤ (b - a) * (c - b)`), stepping through `a, b, c` equals stepping directly through `a, c`. -/
theorem playStep_collinear {r a b c : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r) (hs : IsPlayState r s)
    (hcol : 0 ≤ (b - a) * (c - b)) :
    playStep r (playStep r (playStep r s a) b) c = playStep r (playStep r s a) c := by
  rw [mul_nonneg_iff] at hcol
  rcases hcol with ⟨hab, hbc⟩ | ⟨hab, hbc⟩
  · exact playStep_collinear_of_le hr hs (by linarith) (by linarith)
  · have hswap :=
      playStep_collinear_of_le hr (isPlayState_playSwap s |>.mpr hs)
        (a := -a) (b := -b) (c := -c) (by linarith) (by linarith)
    simp only [playStep_neg] at hswap
    simpa [playSwap_playSwap] using congrArg playSwap hswap

/-- List-level collinear elimination: removing an intermediate monotone sample `b` from
`[a, b, c]` leaves `playRun r` unchanged for `0 ≤ r`. -/
theorem playRun_collinear {r a b c : ℝ} (hr : 0 ≤ r) (hcol : 0 ≤ (b - a) * (c - b))
    (L₁ L₂ : List ℝ) :
    playRun r (L₁ ++ [a, b, c] ++ L₂) = playRun r (L₁ ++ [a, c] ++ L₂) := by
  cases L₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    rw [playRun_cons_eq_playRunAux hr a (b :: c :: L₂),
      playRun_cons_eq_playRunAux hr a (c :: L₂)]
    simp only [playRunAux_cons]
    rw [playStep_collinear hr (isPlayState_init hr a) hcol]
  | cons x₀ rest =>
    simp only [List.cons_append, playRun_cons, playRunAux_append, playRunAux_cons,
      playRunAux_nil]
    have hs : IsPlayState r (playRunAux r (0, -x₀, x₀) rest) :=
      (isPlayState_init hr x₀).playRunAux hr rest
    rw [playStep_collinear hr hs hcol]

/-- List-level collinear elimination for `playVariation`. -/
theorem playVariation_collinear {r a b c : ℝ} (hr : 0 ≤ r) (hcol : 0 ≤ (b - a) * (c - b))
    (L₁ L₂ : List ℝ) :
    playVariation r (L₁ ++ [a, b, c] ++ L₂) = playVariation r (L₁ ++ [a, c] ++ L₂) := by
  rw [playVariation_def, playRun_collinear hr hcol, playVariation_def]

/-- Four-point Rainflow reduction in the ascending order `p₀ ≤ p₂ ≤ p₁ ≤ p₃`: stepping through
`p₀, p₁, p₂, p₃` shifts all three play-state coordinates of the two-point step `p₀, p₃` by
`2 * max 0 (|p₂ - p₁| - r)`. -/
theorem playStep_fourPoint_of_le {r p₀ p₁ p₂ p₃ : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r)
    (hs : IsPlayState r s) (h02 : p₀ ≤ p₂) (h21 : p₂ ≤ p₁) (h13 : p₁ ≤ p₃) :
    playStep r (playStep r (playStep r (playStep r s p₀) p₁) p₂) p₃ =
      playShift (2 * max 0 (|p₂ - p₁| - r)) (playStep r (playStep r s p₀) p₃) := by
  have habs : |p₂ - p₁| = p₁ - p₂ := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [habs]
  set s₀ := playStep r s p₀
  have hs₀ : IsPlayState r s₀ := hs.playStep hr p₀
  have hp0_low : s₀.1 - p₀ ≤ s₀.2.1 := le_max_right s.2.1 (s₀.1 - p₀)
  have hp0_high : s₀.2.2 ≤ s₀.1 + p₀ + r := by
    have h2 := hs₀.2; linarith
  have hs₁_eq := playStep_of_mem_of_le hr hs₀ hp0_low (h02.trans h21)
  rcases le_total (p₁ - p₂) r with hsmall | hlarge
  · have hmax0 : max (0 : ℝ) (p₁ - p₂ - r) = 0 := max_eq_left (by linarith)
    rw [hmax0, mul_zero, playShift_zero]
    set s₁ := playStep r s₀ p₁
    have hs₁_fst : s₁.1 = max s₀.1 (s₀.2.1 + p₁ - r) := congrArg Prod.fst hs₁_eq
    have hs₁_snd_fst : s₁.2.1 = s₀.2.1 := congrArg (fun p ↦ p.2.1) hs₁_eq
    have hs₁_snd_snd : s₁.2.2 = max s₀.2.2 (max s₀.1 (s₀.2.1 + p₁ - r) + p₁) :=
      congrArg (fun p ↦ p.2.2) hs₁_eq
    have hs₂_self : playStep r s₁ p₂ = s₁ := by
      have ha_le : s₁.2.1 + p₂ - r ≤ s₁.1 := by
        rw [hs₁_snd_fst, hs₁_fst]
        exact (by linarith : s₀.2.1 + p₂ - r ≤ s₀.2.1 + p₁ - r).trans (le_max_right _ _)
      have hb_le : s₁.2.2 - p₂ - r ≤ s₁.1 := by
        rw [hs₁_snd_snd, hs₁_fst]
        set v₁ := max s₀.1 (s₀.2.1 + p₁ - r)
        have hleft : s₀.2.2 - p₂ - r ≤ v₁ :=
          (by linarith : s₀.2.2 - p₂ - r ≤ s₀.1).trans (le_max_left _ _)
        rcases le_total s₀.2.2 (v₁ + p₁) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; exact hleft
      have hv₂ : max s₁.1 (max (s₁.2.1 + p₂ - r) (s₁.2.2 - p₂ - r)) = s₁.1 :=
        max_eq_left (max_le ha_le hb_le)
      have hα₂ : s₁.1 - p₂ ≤ s₁.2.1 := by
        rw [hs₁_fst, hs₁_snd_fst]
        rcases le_total s₀.1 (s₀.2.1 + p₁ - r) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have hβ₂ : s₁.1 + p₂ ≤ s₁.2.2 := by
        rw [hs₁_snd_snd, ← hs₁_fst]
        exact (by linarith : s₁.1 + p₂ ≤ s₁.1 + p₁).trans (le_max_right _ _)
      ext
      · simpa [playStep_fst] using hv₂
      · simp only [playStep_snd_fst, hv₂, max_eq_left hα₂]
      · simp only [playStep_snd_snd, hv₂, max_eq_left hβ₂]
    rw [hs₂_self]
    exact playStep_collinear_of_le hr hs (h02.trans h21) h13
  · have hmax_pos : max (0 : ℝ) (p₁ - p₂ - r) = p₁ - p₂ - r := max_eq_right (by linarith)
    rw [hmax_pos]
    have hv₁_lin : s₀.1 ≤ s₀.2.1 + p₁ - r := by linarith
    have hvR_lin : s₀.1 ≤ s₀.2.1 + p₃ - r := by linarith
    have hβ₁_lin : s₀.2.2 ≤ (s₀.2.1 + p₁ - r) + p₁ := by linarith
    have hβR_lin : s₀.2.2 ≤ (s₀.2.1 + p₃ - r) + p₃ := by linarith
    have hsR_eq : playStep r s₀ p₃ = (s₀.2.1 + p₃ - r, s₀.2.1, s₀.2.1 + 2 * p₃ - r) := by
      rw [playStep_of_mem_of_le hr hs₀ hp0_low ((h02.trans h21).trans h13)]
      rw [max_eq_right hvR_lin, max_eq_right hβR_lin]
      ext <;> ring
    have hs₁_simp : playStep r s₀ p₁ = (s₀.2.1 + p₁ - r, s₀.2.1, s₀.2.1 + 2 * p₁ - r) := by
      rw [hs₁_eq, max_eq_right hv₁_lin, max_eq_right hβ₁_lin]
      ext <;> ring
    have hs₂_simp :
        playStep r (playStep r s₀ p₁) p₂ =
          (s₀.2.1 + 2 * p₁ - p₂ - 2 * r, s₀.2.1 + 2 * (p₁ - p₂ - r), s₀.2.1 + 2 * p₁ - r) := by
      rw [hs₁_simp]
      have hm1 : max (s₀.2.1 + p₂ - r) (s₀.2.1 + 2 * p₁ - r - p₂ - r) =
          s₀.2.1 + 2 * p₁ - p₂ - 2 * r := by
        have hle : s₀.2.1 + p₂ - r ≤ s₀.2.1 + 2 * p₁ - r - p₂ - r := by linarith
        rw [max_eq_right hle]; ring
      have hm2 : max (s₀.2.1 + p₁ - r) (s₀.2.1 + 2 * p₁ - p₂ - 2 * r) =
          s₀.2.1 + 2 * p₁ - p₂ - 2 * r := max_eq_right (by linarith)
      ext
      · dsimp [playStep]; rw [hm1, hm2]
      · dsimp [playStep]; rw [hm1, hm2]
        rw [max_eq_right (by linarith : s₀.2.1 ≤ s₀.2.1 + 2 * p₁ - p₂ - 2 * r - p₂)]
        ring
      · dsimp [playStep]; rw [hm1, hm2]
        exact max_eq_left (by linarith)
    rw [hsR_eq, hs₂_simp]
    have hm3 :
        max (s₀.2.1 + 2 * (p₁ - p₂ - r) + p₃ - r) (s₀.2.1 + 2 * p₁ - r - p₃ - r) =
          s₀.2.1 + 2 * (p₁ - p₂ - r) + p₃ - r :=
      max_eq_left (by linarith)
    have hm4 :
        max (s₀.2.1 + 2 * p₁ - p₂ - 2 * r) (s₀.2.1 + 2 * (p₁ - p₂ - r) + p₃ - r) =
          s₀.2.1 + 2 * (p₁ - p₂ - r) + p₃ - r :=
      max_eq_right (by linarith)
    ext
    · dsimp [playStep, playShift]; rw [hm3, hm4]; ring
    · dsimp [playStep, playShift]; rw [hm3, hm4]
      exact max_eq_left (by linarith)
    · dsimp [playStep, playShift]; rw [hm3, hm4]
      rw [max_eq_right (by linarith)]; ring

/-- Four-point Rainflow reduction in the descending order `p₃ ≤ p₁ ≤ p₂ ≤ p₀`. -/
theorem playStep_fourPoint_of_ge {r p₀ p₁ p₂ p₃ : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r)
    (hs : IsPlayState r s) (h31 : p₃ ≤ p₁) (h12 : p₁ ≤ p₂) (h20 : p₂ ≤ p₀) :
    playStep r (playStep r (playStep r (playStep r s p₀) p₁) p₂) p₃ =
      playShift (2 * max 0 (|p₂ - p₁| - r)) (playStep r (playStep r s p₀) p₃) := by
  have hswap :=
    playStep_fourPoint_of_le hr (isPlayState_playSwap s |>.mpr hs)
      (p₀ := -p₀) (p₁ := -p₁) (p₂ := -p₂) (p₃ := -p₃)
      (by linarith) (by linarith) (by linarith)
  simp only [playStep_neg] at hswap
  have habs : |-p₂ - -p₁| = |p₂ - p₁| := by rw [← abs_neg]; ring_nf
  rw [habs] at hswap
  have h := congrArg playSwap hswap
  simpa [playSwap_playSwap, playSwap_playShift] using h

/-- Four-point Rainflow reduction for distinct inner turning points `p₁ ≠ p₂` under weak sign
alternation `(p₁ - p₀) * (p₂ - p₁) ≤ 0` and `(p₂ - p₁) * (p₃ - p₂) ≤ 0`. -/
theorem playStep_fourPoint_of_ne {r p₀ p₁ p₂ p₃ : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r)
    (hs : IsPlayState r s) (hne : p₁ ≠ p₂)
    (h012 : (p₁ - p₀) * (p₂ - p₁) ≤ 0) (h123 : (p₂ - p₁) * (p₃ - p₂) ≤ 0)
    (h10 : |p₂ - p₁| ≤ |p₁ - p₀|) (h32 : |p₂ - p₁| ≤ |p₃ - p₂|) :
    playStep r (playStep r (playStep r (playStep r s p₀) p₁) p₂) p₃ =
      playShift (2 * max 0 (|p₂ - p₁| - r)) (playStep r (playStep r s p₀) p₃) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : p₁ ≤ p₀ := by nlinarith
    have h3 : p₃ ≤ p₂ := by nlinarith
    rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)] at h10
    rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)] at h32
    exact playStep_fourPoint_of_ge hr hs (by linarith) hlt.le (by linarith)
  · have h1 : p₀ ≤ p₁ := by nlinarith
    have h3 : p₂ ≤ p₃ := by nlinarith
    rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)] at h10
    rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)] at h32
    exact playStep_fourPoint_of_le hr hs (by linarith) hgt.le (by linarith)

/-- Four-point Rainflow cycle-extraction identity: on any strictly alternating quadruple
`p₀, p₁, p₂, p₃` whose inner range `|p₂ - p₁|` is bounded by both outer ranges `|p₁ - p₀|` and
`|p₃ - p₂|`, the play operator extracts a full cycle of clipped variation
`2 * max 0 (|p₂ - p₁| - r)` and transitions identically to the reduced pair `p₀, p₃`. -/
theorem playStep_fourPoint {r p₀ p₁ p₂ p₃ : ℝ} {s : ℝ × ℝ × ℝ} (hr : 0 ≤ r)
    (hs : IsPlayState r s)
    (h012 : (p₁ - p₀) * (p₂ - p₁) < 0) (h123 : (p₂ - p₁) * (p₃ - p₂) < 0)
    (h10 : |p₂ - p₁| ≤ |p₁ - p₀|) (h32 : |p₂ - p₁| ≤ |p₃ - p₂|) :
    playStep r (playStep r (playStep r (playStep r s p₀) p₁) p₂) p₃ =
      playShift (2 * max 0 (|p₂ - p₁| - r)) (playStep r (playStep r s p₀) p₃) :=
  playStep_fourPoint_of_ne hr hs (ne_of_mul_sub_neg h012).2 h012.le h123.le h10 h32

/-- Sharpness witness for `playStep_fourPoint`: when `p₁ = p₂` (`[0, 2, 2, 1]` at `r = 0`), weak
inequalities `(p₁ - p₀) * (p₂ - p₁) ≤ 0` and `(p₂ - p₁) * (p₃ - p₂) ≤ 0` hold trivially while
the four-point shift identity fails (`(3, 0, 4) ≠ (1, 0, 2)`). -/
private theorem playStep_fourPoint_ne_of_eq_witness :
    IsPlayState 0 (0, 0, 0) ∧
      ((2 : ℝ) - 0) * (2 - 2) ≤ 0 ∧
      ((2 : ℝ) - 2) * (1 - 2) ≤ 0 ∧
      |(2 : ℝ) - 2| ≤ |2 - 0| ∧
      |(2 : ℝ) - 2| ≤ |1 - 2| ∧
      playStep 0 (playStep 0 (playStep 0 (playStep 0 (0, 0, 0) 0) 2) 2) 1 ≠
        playShift (2 * max 0 (|(2 : ℝ) - 2| - 0))
          (playStep 0 (playStep 0 (0, 0, 0) 0) 1) := by
  refine ⟨by simp, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  norm_num [playStep, playShift] at h1

/-- List-level four-point Rainflow reduction for `playRun` under `p₁ ≠ p₂` and weak sign
alternation. -/
theorem playRun_fourPoint_of_ne {r p₀ p₁ p₂ p₃ : ℝ} (hr : 0 ≤ r) (hne : p₁ ≠ p₂)
    (h012 : (p₁ - p₀) * (p₂ - p₁) ≤ 0) (h123 : (p₂ - p₁) * (p₃ - p₂) ≤ 0)
    (h10 : |p₂ - p₁| ≤ |p₁ - p₀|) (h32 : |p₂ - p₁| ≤ |p₃ - p₂|) (L₁ L₂ : List ℝ) :
    playRun r (L₁ ++ [p₀, p₁, p₂, p₃] ++ L₂) =
      playShift (2 * max 0 (|p₂ - p₁| - r)) (playRun r (L₁ ++ [p₀, p₃] ++ L₂)) := by
  cases L₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    rw [playRun_cons_eq_playRunAux hr p₀ (p₁ :: p₂ :: p₃ :: L₂),
      playRun_cons_eq_playRunAux hr p₀ (p₃ :: L₂)]
    simp only [playRunAux_cons]
    rw [playStep_fourPoint_of_ne hr (isPlayState_init hr p₀) hne h012 h123 h10 h32,
      playRunAux_playShift]
  | cons x₀ rest =>
    simp only [List.cons_append, playRun_cons, playRunAux_append, playRunAux_cons,
      playRunAux_nil]
    have hs : IsPlayState r (playRunAux r (0, -x₀, x₀) rest) :=
      (isPlayState_init hr x₀).playRunAux hr rest
    rw [playStep_fourPoint_of_ne hr hs hne h012 h123 h10 h32, playRunAux_playShift]

/-- List-level four-point Rainflow reduction for `playRun` on strictly alternating quadruples. -/
theorem playRun_fourPoint {r p₀ p₁ p₂ p₃ : ℝ} (hr : 0 ≤ r)
    (h012 : (p₁ - p₀) * (p₂ - p₁) < 0) (h123 : (p₂ - p₁) * (p₃ - p₂) < 0)
    (h10 : |p₂ - p₁| ≤ |p₁ - p₀|) (h32 : |p₂ - p₁| ≤ |p₃ - p₂|) (L₁ L₂ : List ℝ) :
    playRun r (L₁ ++ [p₀, p₁, p₂, p₃] ++ L₂) =
      playShift (2 * max 0 (|p₂ - p₁| - r)) (playRun r (L₁ ++ [p₀, p₃] ++ L₂)) :=
  playRun_fourPoint_of_ne hr (ne_of_mul_sub_neg h012).2 h012.le h123.le h10 h32 L₁ L₂

/-- List-level four-point Rainflow reduction for `playVariation`: extracting `[p₁, p₂]` from
`[p₀, p₁, p₂, p₃]` adds `2 * max 0 (|p₂ - p₁| - r)` to the play total variation of the reduced
trajectory. -/
theorem playVariation_fourPoint {r p₀ p₁ p₂ p₃ : ℝ} (hr : 0 ≤ r)
    (h012 : (p₁ - p₀) * (p₂ - p₁) < 0) (h123 : (p₂ - p₁) * (p₃ - p₂) < 0)
    (h10 : |p₂ - p₁| ≤ |p₁ - p₀|) (h32 : |p₂ - p₁| ≤ |p₃ - p₂|) (L₁ L₂ : List ℝ) :
    playVariation r (L₁ ++ [p₀, p₁, p₂, p₃] ++ L₂) =
      playVariation r (L₁ ++ [p₀, p₃] ++ L₂) + 2 * max 0 (|p₂ - p₁| - r) := by
  rw [playVariation_def, playRun_fourPoint hr h012 h123 h10 h32, playShift_fst,
    playVariation_def]

/-! ### Exact evaluation on irreducible alternating residues -/

/-- When `x` lies inside `[s.1 - s.2.1, s.2.2 - s.1]` of a play state `s`, `playStep r s x = s`. -/
private lemma playStep_eq_self_of_mem {r x : ℝ} {s : ℝ × ℝ × ℝ}
    (hs : IsPlayState r s) (hx_low : s.1 - s.2.1 ≤ x) (hx_high : x ≤ s.2.2 - s.1) :
    playStep r s x = s := by
  have hhigh := hs.2
  have ha : s.2.1 + x - r ≤ s.1 := by linarith
  have hb : s.2.2 - x - r ≤ s.1 := by linarith
  have hv : max s.1 (max (s.2.1 + x - r) (s.2.2 - x - r)) = s.1 :=
    max_eq_left (max_le ha hb)
  ext
  · simpa [playStep_fst] using hv
  · simp only [playStep_snd_fst, hv]
    exact max_eq_left (by linarith)
  · simp only [playStep_snd_snd, hv]
    exact max_eq_left (by linarith)

/-- Shrinking alternating swings nest inside the preceding interval: if `(b - a) * (c - b) < 0`
and `|c - b| ≤ |b - a|`, then `[min b c, max b c] ⊆ [min a b, max a b]`. -/
private lemma min_max_nested_of_alternating_le {a b c : ℝ}
    (halt : (b - a) * (c - b) < 0) (hle : |c - b| ≤ |b - a|) :
    min a b ≤ min b c ∧ max b c ≤ max a b := by
  rcases lt_or_gt_of_ne (ne_of_mul_sub_neg halt).1 with hab | hab
  · have hcb : c < b := by nlinarith
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at hle
    rw [min_eq_left hab.le, max_eq_right hab.le, min_eq_right hcb.le, max_eq_left hcb.le]
    exact ⟨by linarith, le_rfl⟩
  · have hbc : b < c := by nlinarith
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hle
    rw [min_eq_right hab.le, max_eq_left hab.le, min_eq_left hbc.le, max_eq_right hbc.le]
    exact ⟨le_rfl, by linarith⟩

/-- Absorbed decreasing-tail phase: once `|b - a| ≤ |a - p|`, `|b - a| ≤ r`, and
`[min a b, max a b] ⊆ [s.1 - s.2.1, s.2.2 - s.1]`, every subsequent swing of an irreducible
alternating sequence strictly shrinks inside the deadband and contributes `0`. -/
private lemma playRunAux_fst_of_absorbed_tail {r p a b : ℝ} {s : ℝ × ℝ × ℝ} {rest : List ℝ}
    (hs : IsPlayState r s) (hirr : IsIrreducibleAlternating (p :: a :: b :: rest))
    (hdec : |b - a| ≤ |a - p|) (hsub : |b - a| ≤ r)
    (hlow : s.1 - s.2.1 ≤ min a b) (hhigh : max a b ≤ s.2.2 - s.1) :
    (playRunAux r s rest).1 = s.1 ∧ adjacentRangesSum r (b :: rest) = 0 := by
  induction rest generalizing p a b with
  | nil => exact ⟨rfl, rfl⟩
  | cons c tail ih =>
    rw [isIrreducibleAlternating_cons₄_iff] at hirr
    rcases hirr with ⟨_, hfour, htail⟩
    have halt_abc : (b - a) * (c - b) < 0 := htail.2.1 0 (by simp)
    have hcb_lt : |c - b| < |b - a| := by
      by_contra hge
      exact hfour ⟨hdec, not_lt.mp hge⟩
    have hcb_le : |c - b| ≤ |b - a| := hcb_lt.le
    have hcb_r : |c - b| ≤ r := hcb_le.trans hsub
    obtain ⟨hmin, hmax⟩ := min_max_nested_of_alternating_le halt_abc hcb_le
    have hc_low : s.1 - s.2.1 ≤ c := (hlow.trans hmin).trans (min_le_right b c)
    have hc_high : c ≤ s.2.2 - s.1 := (le_max_right b c).trans (hmax.trans hhigh)
    rw [playRunAux_cons, playStep_eq_self_of_mem hs hc_low hc_high,
      adjacentRangesSum_cons_cons, max_eq_left (by linarith : |c - b| - r ≤ 0), zero_add]
    exact ih htail hcb_le hcb_r (hlow.trans hmin) (hmax.trans hhigh)

/-- Active pinned-up phase: when `a < b`, `r < b - a`, and the deadband of width `r` is pinned at
`[b - r, b]`, every subsequent swing either exceeds `r` (adding `b - c - r` and flipping via
`playSwap` to the negated trajectory) or drops to `≤ r` and enters the absorbed decreasing tail. -/
private lemma playRunAux_fst_of_pinned_up {r : ℝ} (hr : 0 ≤ r) :
    ∀ (n : ℕ) {a b : ℝ} {s : ℝ × ℝ × ℝ} {rest : List ℝ},
      rest.length = n → IsIrreducibleAlternating (a :: b :: rest) → a < b →
      r < b - a → s.2.1 = s.1 - b + r → s.2.2 = s.1 + b →
      (playRunAux r s rest).1 = s.1 + adjacentRangesSum r (b :: rest)
  | 0, _, _, _, [], _, _, _, _, _, _ => by simp
  | n + 1, a, b, s, c :: tail, hlen, hirr, hab, hgt, hsa, hsb => by
    have hlen' : tail.length = n := Nat.succ.inj hlen
    have halt : (b - a) * (c - b) < 0 := hirr.2.1 0 (by simp)
    have hcb : c < b := by nlinarith
    have habs_ba : |b - a| = b - a := abs_of_pos (by linarith)
    have habs_cb : |c - b| = b - c := by rw [abs_of_neg (by linarith)]; ring
    rcases le_or_gt (b - c) r with hsmall | hlarge
    · have hs : IsPlayState r s := by rw [isPlayState_def, hsa, hsb]; constructor <;> linarith
      have hlow : s.1 - s.2.1 ≤ min b c := by rw [min_eq_right hcb.le]; linarith
      have hhigh : max b c ≤ s.2.2 - s.1 := by rw [max_eq_left hcb.le]; linarith
      have hc_low : s.1 - s.2.1 ≤ c := hlow.trans (min_le_right b c)
      have hc_high : c ≤ s.2.2 - s.1 := (le_max_right b c).trans hhigh
      have hdec : |c - b| ≤ |b - a| := by rw [habs_cb, habs_ba]; linarith
      have hcb_r : |c - b| ≤ r := by rwa [habs_cb]
      obtain ⟨hfst, hsum⟩ := playRunAux_fst_of_absorbed_tail hs hirr hdec hcb_r hlow hhigh
      rw [playRunAux_cons, playStep_eq_self_of_mem hs hc_low hc_high, hfst,
        adjacentRangesSum_cons_cons, habs_cb, max_eq_left (by linarith : b - c - r ≤ 0),
        zero_add, hsum, add_zero]
    · set s' := playStep r s c
      have hv' : s'.1 = s.1 + (b - c - r) := by
        rw [playStep_fst, hsa, hsb]
        have hm1 : max (s.1 - b + r + c - r) (s.1 + b - c - r) = s.1 + b - c - r :=
          max_eq_right (by linarith)
        rw [hm1, max_eq_right (by linarith)]
        ring
      have ha' : s'.2.1 = s'.1 - c := by
        change max s.2.1 (s'.1 - c) = s'.1 - c
        rw [hsa, hv']
        exact max_eq_right (by linarith)
      have hb' : s'.2.2 = s'.1 + c + r := by
        change max s.2.2 (s'.1 + c) = s'.1 + c + r
        rw [hsb, hv', max_eq_left (by linarith)]
        ring
      have htail_neg : IsIrreducibleAlternating (-b :: -c :: tail.map Neg.neg) := by
        have ht := (isIrreducibleAlternating_neg_iff (b :: c :: tail)).mpr hirr.tail
        simpa only [List.map_cons] using ht
      have hswap_fst : (playRunAux r s' tail).1 =
          (playRunAux r (playSwap s') (tail.map Neg.neg)).1 := by
        rw [playRunAux_neg, playSwap_fst]
      have hih := playRunAux_fst_of_pinned_up hr n (s := playSwap s') (rest := tail.map Neg.neg)
        (by simp [hlen']) htail_neg (by linarith : -b < -c) (by linarith : r < -c - -b)
        (by simp [hb']) (by simp [ha']; ring)
      have hsum_neg : adjacentRangesSum r (-c :: tail.map Neg.neg) =
          adjacentRangesSum r (c :: tail) := by
        simpa only [List.map_cons] using adjacentRangesSum_neg r (c :: tail)
      rw [playRunAux_cons, hswap_fst, hih, playSwap_fst, hsum_neg, hv',
        adjacentRangesSum_cons_cons, habs_cb, max_eq_right (by linarith : 0 ≤ b - c - r)]
      ring

/-- Initial unpinned-up phase: when `a < b` and `b - a ≤ r`, `s = (0, -a, b)` tracks the expanding
hull until swings either shrink into the absorbed tail or cross `r` into the pinned phase. -/
private lemma playRunAux_fst_of_unpinned_up {r : ℝ} (hr : 0 ≤ r) :
    ∀ (n : ℕ) {a b : ℝ} {rest : List ℝ},
      rest.length = n → IsIrreducibleAlternating (a :: b :: rest) → a < b → b - a ≤ r →
      (playRunAux r (0, -a, b) rest).1 = adjacentRangesSum r (b :: rest)
  | 0, _, _, [], _, _, _, _ => rfl
  | n + 1, a, b, c :: tail, hlen, hirr, hab, hle => by
    have hlen' : tail.length = n := Nat.succ.inj hlen
    set s : ℝ × ℝ × ℝ := (0, -a, b)
    have hs : IsPlayState r s := by rw [isPlayState_mk]; constructor <;> linarith
    have halt : (b - a) * (c - b) < 0 := hirr.2.1 0 (by simp)
    have hcb : c < b := by nlinarith
    have habs_ba : |b - a| = b - a := abs_of_pos (by linarith)
    have habs_cb : |c - b| = b - c := by rw [abs_of_neg (by linarith)]; ring
    have htail : IsIrreducibleAlternating (b :: c :: tail) := hirr.tail
    rcases le_or_gt (b - c) (b - a) with hdec | hexp
    · have hdec_abs : |c - b| ≤ |b - a| := by rwa [habs_cb, habs_ba]
      have hcb_r : |c - b| ≤ r := by rw [habs_cb]; linarith
      have hlow : s.1 - s.2.1 ≤ min b c := by
        simp only [s, min_eq_right hcb.le]; linarith
      have hhigh : max b c ≤ s.2.2 - s.1 := by
        simp only [s, max_eq_left hcb.le]; linarith
      have hc_low : s.1 - s.2.1 ≤ c := hlow.trans (min_le_right b c)
      have hc_high : c ≤ s.2.2 - s.1 := (le_max_right b c).trans hhigh
      obtain ⟨hfst, hsum⟩ := playRunAux_fst_of_absorbed_tail hs hirr hdec_abs hcb_r hlow hhigh
      rw [playRunAux_cons, playStep_eq_self_of_mem hs hc_low hc_high, hfst,
        adjacentRangesSum_cons_cons, habs_cb, max_eq_left (by linarith : b - c - r ≤ 0),
        zero_add, hsum]
    · have _hca : c < a := by linarith
      rcases le_or_gt (b - c) r with hsub | hsup
      · have hv0 : max (0 : ℝ) (max (-a + c - r) (b - c - r)) = 0 :=
          max_eq_left (max_le (by linarith) (by linarith))
        have hstep : playStep r s c = (0, -c, b) := by
          ext
          · simpa [s, playStep_fst] using hv0
          · rw [playStep_snd_fst]; dsimp only [s]
            rw [hv0, zero_sub, max_eq_right (by linarith)]
          · rw [playStep_snd_snd]; dsimp only [s]
            rw [hv0, zero_add, max_eq_left hcb.le]
        have htail_neg : IsIrreducibleAlternating (-b :: -c :: tail.map Neg.neg) := by
          have ht := (isIrreducibleAlternating_neg_iff (b :: c :: tail)).mpr htail
          simpa only [List.map_cons] using ht
        have hswap_fst : (playRunAux r (0, -c, b) tail).1 =
            (playRunAux r (0, - -b, -c) (tail.map Neg.neg)).1 := by
          have hsw : (0, - -b, -c) = playSwap (0, -c, b) := by ext <;> simp
          rw [hsw, playRunAux_neg, playSwap_fst]
        have hih := playRunAux_fst_of_unpinned_up hr n (rest := tail.map Neg.neg)
          (by simp [hlen']) htail_neg (by linarith : -b < -c) (by linarith : -c - -b ≤ r)
        have hsum_neg : adjacentRangesSum r (-c :: tail.map Neg.neg) =
            adjacentRangesSum r (c :: tail) := by
          simpa only [List.map_cons] using adjacentRangesSum_neg r (c :: tail)
        rw [playRunAux_cons, hstep, hswap_fst, hih, hsum_neg,
          adjacentRangesSum_cons_cons, habs_cb, max_eq_left (by linarith : b - c - r ≤ 0),
          zero_add]
      · set s' := playStep r s c
        have hv' : s'.1 = b - c - r := by
          rw [playStep_fst]; dsimp only [s]
          rw [max_eq_right (by linarith : -a + c - r ≤ b - c - r),
            max_eq_right (by linarith : 0 ≤ b - c - r)]
        have ha' : s'.2.1 = s'.1 - c := by
          change max (-a) (s'.1 - c) = s'.1 - c
          rw [hv']
          exact max_eq_right (by linarith)
        have hb' : s'.2.2 = s'.1 + c + r := by
          change max b (s'.1 + c) = s'.1 + c + r
          rw [hv', max_eq_left (by linarith)]
          ring
        have htail_neg : IsIrreducibleAlternating (-b :: -c :: tail.map Neg.neg) := by
          have ht := (isIrreducibleAlternating_neg_iff (b :: c :: tail)).mpr htail
          simpa only [List.map_cons] using ht
        have hswap_fst : (playRunAux r s' tail).1 =
            (playRunAux r (playSwap s') (tail.map Neg.neg)).1 := by
          rw [playRunAux_neg, playSwap_fst]
        have hpin := playRunAux_fst_of_pinned_up hr n (s := playSwap s') (rest := tail.map Neg.neg)
          (by simp [hlen']) htail_neg (by linarith : -b < -c) (by linarith : r < -c - -b)
          (by simp [hb']) (by simp [ha']; ring)
        have hsum_neg : adjacentRangesSum r (-c :: tail.map Neg.neg) =
            adjacentRangesSum r (c :: tail) := by
          simpa only [List.map_cons] using adjacentRangesSum_neg r (c :: tail)
        rw [playRunAux_cons, hswap_fst, hpin, playSwap_fst, hsum_neg, hv',
          adjacentRangesSum_cons_cons, habs_cb, max_eq_right (by linarith : 0 ≤ b - c - r)]

private lemma playVariation_of_isIrreducibleAlternating_lt {r q₀ q₁ : ℝ} {rest : List ℝ}
    (hr : 0 ≤ r) (hirr : IsIrreducibleAlternating (q₀ :: q₁ :: rest)) (hlt : q₀ < q₁) :
    playVariation r (q₀ :: q₁ :: rest) = adjacentRangesSum r (q₀ :: q₁ :: rest) := by
  rw [playVariation_def, playRun_cons, playRunAux_cons, adjacentRangesSum_cons_cons,
    abs_of_pos (by linarith : 0 < q₁ - q₀)]
  rcases le_or_gt (q₁ - q₀) r with hle | hgt
  · have hv0 : max (0 : ℝ) (max (-q₀ + q₁ - r) (q₀ - q₁ - r)) = 0 :=
      max_eq_left (max_le (by linarith) (by linarith))
    have hstep : playStep r (0, -q₀, q₀) q₁ = (0, -q₀, q₁) := by
      ext
      · simpa [playStep_fst] using hv0
      · rw [playStep_snd_fst, hv0, zero_sub, max_eq_left (by linarith)]
      · rw [playStep_snd_snd, hv0, zero_add, max_eq_right hlt.le]
    rw [hstep, max_eq_left (by linarith : q₁ - q₀ - r ≤ 0), zero_add]
    exact playRunAux_fst_of_unpinned_up hr rest.length rfl hirr hlt hle
  · set s₁ := playStep r (0, -q₀, q₀) q₁
    have hv₁ : s₁.1 = q₁ - q₀ - r := by
      simp only [s₁, playStep_fst]
      rw [max_eq_left (by linarith : q₀ - q₁ - r ≤ -q₀ + q₁ - r),
        max_eq_right (by linarith : 0 ≤ -q₀ + q₁ - r)]
      ring
    have ha₁ : s₁.2.1 = s₁.1 - q₁ + r := by
      change max (-q₀) (s₁.1 - q₁) = s₁.1 - q₁ + r
      rw [hv₁, max_eq_left (by linarith)]
      ring
    have hb₁ : s₁.2.2 = s₁.1 + q₁ := by
      change max q₀ (s₁.1 + q₁) = s₁.1 + q₁
      rw [hv₁]
      exact max_eq_right (by linarith)
    rw [playRunAux_fst_of_pinned_up hr rest.length rfl hirr hlt hgt ha₁ hb₁, hv₁,
      max_eq_right (by linarith : 0 ≤ q₁ - q₀ - r)]

/-- On any four-point-irreducible strictly alternating trajectory `qs`, the play total variation
`playVariation r qs` equals the clipped adjacent-range sum `adjacentRangesSum r qs` for all
`0 ≤ r`. -/
theorem playVariation_of_isIrreducibleAlternating {r : ℝ} {qs : List ℝ} (hr : 0 ≤ r)
    (hirr : IsIrreducibleAlternating qs) : playVariation r qs = adjacentRangesSum r qs := by
  rcases qs with _ | ⟨q₀, _ | ⟨q₁, rest⟩⟩
  · rfl
  · rfl
  · have hne : q₀ ≠ q₁ := hirr.1 0 (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact playVariation_of_isIrreducibleAlternating_lt hr hirr hlt
    · rw [← playVariation_neg r (q₀ :: q₁ :: rest), ← adjacentRangesSum_neg r (q₀ :: q₁ :: rest)]
      have hirr_neg : IsIrreducibleAlternating (-q₀ :: -q₁ :: rest.map Neg.neg) := by
        have ht := (isIrreducibleAlternating_neg_iff (q₀ :: q₁ :: rest)).mpr hirr
        simpa only [List.map_cons] using ht
      simpa only [List.map_cons] using
        playVariation_of_isIrreducibleAlternating_lt hr hirr_neg (by linarith : -q₀ < -q₁)

/-! ### Joint continuity and convexity on finite-horizon vector spaces -/

/-- `playStep` is jointly continuous in the deadband width `r`, state `s`, and input `x`. -/
theorem continuous_playStep :
    Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ playStep p.1 p.2.1 p.2.2) := by
  have hr : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ p.1) := continuous_fst
  have hv : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ p.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have ha : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ p.2.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have hb : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ p.2.1.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have hx : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hv' : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) × ℝ ↦
      max p.2.1.1 (max (p.2.1.2.1 + p.2.2 - p.1) (p.2.1.2.2 - p.2.2 - p.1))) :=
    hv.max (((ha.add hx).sub hr).max ((hb.sub hx).sub hr))
  exact hv'.prodMk ((ha.max (hv'.sub hx)).prodMk (hb.max (hv'.add hx)))

private lemma continuous_playRunAux_map {α : Type*} [TopologicalSpace α] {r : α → ℝ}
    {s : α → ℝ × ℝ × ℝ} {gs : List (α → ℝ)} (hr : Continuous r) (hs : Continuous s)
    (hgs : ∀ g ∈ gs, Continuous g) :
    Continuous (fun a : α ↦ playRunAux (r a) (s a) (gs.map (fun g ↦ g a))) := by
  induction gs generalizing s with
  | nil => exact hs
  | cons g tail ih =>
    simp only [List.map_cons, playRunAux_cons]
    have hg : Continuous g := hgs g (List.mem_cons_self ..)
    have hs' : Continuous (fun a : α ↦ playStep (r a) (s a) (g a)) :=
      continuous_playStep.comp (hr.prodMk (hs.prodMk hg))
    exact ih hs' (fun h hh ↦ hgs h (List.mem_cons_of_mem g hh))

/-- `playVariation` is jointly continuous in the trajectory vector `x : Fin n → ℝ` and deadband
width `r : ℝ`. -/
theorem continuous_playVariation_ofFn (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ playVariation p.2 (List.ofFn p.1)) := by
  cases n with
  | zero =>
    simpa [List.ofFn_zero] using (continuous_const : Continuous (fun _ : (Fin 0 → ℝ) × ℝ ↦ (0 : ℝ)))
  | succ m =>
    have heq :
        (fun p : (Fin (m + 1) → ℝ) × ℝ ↦ playVariation p.2 (List.ofFn p.1)) =
          fun p : (Fin (m + 1) → ℝ) × ℝ ↦
            (playRunAux p.2 (0, -(p.1 0), p.1 0)
              (((List.finRange m).map (fun i (q : (Fin (m + 1) → ℝ) × ℝ) ↦ q.1 i.succ)).map
                (fun g ↦ g p))).1 := by
      ext p
      rw [List.ofFn_succ, playVariation_def, playRun_cons, List.ofFn_eq_map, List.map_map]
      rfl
    rw [heq]
    have hx0 : Continuous (fun p : (Fin (m + 1) → ℝ) × ℝ ↦ p.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have hs0 : Continuous (fun p : (Fin (m + 1) → ℝ) × ℝ ↦ ((0 : ℝ), -(p.1 0), p.1 0)) :=
      continuous_const.prodMk (hx0.neg.prodMk hx0)
    refine continuous_fst.comp (continuous_playRunAux_map continuous_snd hs0 ?_)
    intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact (continuous_apply i.succ).comp continuous_fst

private lemma sup_combo_le {a b u u₁ u₂ w w₁ w₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ≤ a * u₁ + b * u₂) (hw : w ≤ a * w₁ + b * w₂) :
    max u w ≤ a * max u₁ w₁ + b * max u₂ w₂ := by
  refine max_le ?_ ?_
  · exact hu.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  · exact hw.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

private lemma convexOn_playStep_coord {n : ℕ} (r : ℝ) {s : (Fin n → ℝ) → ℝ × ℝ × ℝ} (i : Fin n)
    (hv : ConvexOn ℝ Set.univ (fun x ↦ (s x).1))
    (ha : ConvexOn ℝ Set.univ (fun x ↦ (s x).2.1))
    (hb : ConvexOn ℝ Set.univ (fun x ↦ (s x).2.2)) :
    ConvexOn ℝ Set.univ (fun x ↦ (playStep r (s x) (x i)).1) ∧
      ConvexOn ℝ Set.univ (fun x ↦ (playStep r (s x) (x i)).2.1) ∧
      ConvexOn ℝ Set.univ (fun x ↦ (playStep r (s x) (x i)).2.2) := by
  have hv' : ConvexOn ℝ Set.univ (fun x ↦ (playStep r (s x) (x i)).1) := by
    refine ⟨convex_univ, fun x hx y hy a b ha0 hb0 hab ↦ ?_⟩
    simp only [smul_eq_mul, playStep_fst, Pi.add_apply, Pi.smul_apply]
    have hsv := hv.2 hx hy ha0 hb0 hab
    have hsa := ha.2 hx hy ha0 hb0 hab
    have hsb := hb.2 hx hy ha0 hb0 hab
    simp only [smul_eq_mul] at hsv hsa hsb
    have hb1 : (s (a • x + b • y)).2.1 + (a * x i + b * y i) - r ≤
        a * ((s x).2.1 + x i - r) + b * ((s y).2.1 + y i - r) := by
      have hr_eq : a * r + b * r = r := by linear_combination r * hab
      linarith
    have hb2 : (s (a • x + b • y)).2.2 - (a * x i + b * y i) - r ≤
        a * ((s x).2.2 - x i - r) + b * ((s y).2.2 - y i - r) := by
      have hr_eq : a * r + b * r = r := by linear_combination r * hab
      linarith
    exact sup_combo_le ha0 hb0 hsv (sup_combo_le ha0 hb0 hb1 hb2)
  have ha' : ConvexOn ℝ Set.univ (fun x ↦ (playStep r (s x) (x i)).2.1) := by
    refine ⟨convex_univ, fun x hx y hy a b ha0 hb0 hab ↦ ?_⟩
    have hsa := ha.2 hx hy ha0 hb0 hab
    have hsv' := hv'.2 hx hy ha0 hb0 hab
    simp only [smul_eq_mul] at hsa hsv' ⊢
    change max (s (a • x + b • y)).2.1 ((playStep r (s (a • x + b • y)) ((a • x + b • y) i)).1 -
        (a • x + b • y) i) ≤
      a * max (s x).2.1 ((playStep r (s x) (x i)).1 - x i) +
        b * max (s y).2.1 ((playStep r (s y) (y i)).1 - y i)
    have hxi : (a • x + b • y) i = a * x i + b * y i := by simp
    exact sup_combo_le ha0 hb0 hsa (by linarith)
  have hb' : ConvexOn ℝ Set.univ (fun x ↦ (playStep r (s x) (x i)).2.2) := by
    refine ⟨convex_univ, fun x hx y hy a b ha0 hb0 hab ↦ ?_⟩
    have hsb := hb.2 hx hy ha0 hb0 hab
    have hsv' := hv'.2 hx hy ha0 hb0 hab
    simp only [smul_eq_mul] at hsb hsv' ⊢
    change max (s (a • x + b • y)).2.2 ((playStep r (s (a • x + b • y)) ((a • x + b • y) i)).1 +
        (a • x + b • y) i) ≤
      a * max (s x).2.2 ((playStep r (s x) (x i)).1 + x i) +
        b * max (s y).2.2 ((playStep r (s y) (y i)).1 + y i)
    have hxi : (a • x + b • y) i = a * x i + b * y i := by simp
    exact sup_combo_le ha0 hb0 hsb (by linarith)
  exact ⟨hv', ha', hb'⟩

private lemma convexOn_playRunAux_map {n : ℕ} (r : ℝ)
    {s : (Fin n → ℝ) → ℝ × ℝ × ℝ} (is : List (Fin n))
    (hv : ConvexOn ℝ Set.univ (fun x ↦ (s x).1))
    (ha : ConvexOn ℝ Set.univ (fun x ↦ (s x).2.1))
    (hb : ConvexOn ℝ Set.univ (fun x ↦ (s x).2.2)) :
    ConvexOn ℝ Set.univ (fun x ↦ (playRunAux r (s x) (is.map x)).1) := by
  induction is generalizing s with
  | nil => exact hv
  | cons i tail ih =>
    simp only [List.map_cons, playRunAux_cons]
    obtain ⟨hv', ha', hb'⟩ := convexOn_playStep_coord r i hv ha hb
    exact ih hv' ha' hb'

/-- For every fixed deadband width `r : ℝ`, the play total variation
`x ↦ playVariation r (List.ofFn x)` is convex on `Set.univ : Set (Fin n → ℝ)`. -/
theorem convexOn_playVariation_ofFn (n : ℕ) (r : ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦ playVariation r (List.ofFn x)) := by
  cases n with
  | zero =>
    simpa [List.ofFn_zero] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ))
  | succ m =>
    have heq :
        (fun x : Fin (m + 1) → ℝ ↦ playVariation r (List.ofFn x)) =
          fun x : Fin (m + 1) → ℝ ↦
            (playRunAux r (0, -(x 0), x 0)
              (((List.finRange m).map Fin.succ).map x)).1 := by
      ext x
      rw [List.ofFn_succ, playVariation_def, playRun_cons, List.ofFn_eq_map, List.map_map]
      rfl
    rw [heq]
    have hv0 : ConvexOn ℝ Set.univ (fun _ : Fin (m + 1) → ℝ ↦ (0 : ℝ)) :=
      convexOn_const 0 convex_univ
    have ha0 : ConvexOn ℝ Set.univ (fun x : Fin (m + 1) → ℝ ↦ -(x 0)) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      linarith
    have hb0 : ConvexOn ℝ Set.univ (fun x : Fin (m + 1) → ℝ ↦ x 0) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      linarith
    exact convexOn_playRunAux_map r _ hv0 ha0 hb0

/-! ### Concrete positive and negative benchmarks -/

/-- `[0, 2, 1, 3]` is NOT four-point irreducible because its inner swing `|1 - 2| = 1` is bounded
by both outer swings `|2 - 0| = 2` and `|3 - 1| = 2`. -/
theorem not_isIrreducibleAlternating_reducible_benchmark :
    ¬IsIrreducibleAlternating [0, 2, 1, 3] := by
  intro h
  exact h.2.2 0 (by simp) ⟨by norm_num, by norm_num⟩

/-- Positive Rainflow cycle-extraction benchmark: on `[0, 2, 1, 3]` with deadband `r = 1 / 2`,
the play total variation is `7 / 2` (`2 * (1 - 1 / 2) = 1` from the inner cycle `[2, 1]` plus
`3 - 1 / 2 = 5 / 2` from the outer swing `[0, 3]`). -/
theorem playVariation_benchmark_reducible_half :
    playVariation (1 / 2) [0, 2, 1, 3] = 7 / 2 := by
  norm_num [playVariation, playRun, playRunAux, playStep]

/-- Sharpness benchmark for `playVariation_of_isIrreducibleAlternating`: on the reducible
alternating sequence `[0, 2, 1, 3]` at `r = 3 / 2`, `playVariation` equals `3 / 2` whereas
`adjacentRangesSum` equals `1`. -/
theorem playVariation_benchmark_reducible_three_halves :
    playVariation (3 / 2) [0, 2, 1, 3] = 3 / 2 ∧
      adjacentRangesSum (3 / 2) [0, 2, 1, 3] = 1 ∧
      playVariation (3 / 2) [0, 2, 1, 3] ≠ adjacentRangesSum (3 / 2) [0, 2, 1, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [playVariation, playRun, playRunAux, playStep, adjacentRangesSum]

/-- Negative sub-threshold benchmark: on `[0, 2, 1, 3]` at deadband width `r = 4`, all variations
lie inside the deadband and `playVariation 4 [0, 2, 1, 3] = 0`. -/
theorem playVariation_benchmark_subthreshold :
    playVariation 4 [0, 2, 1, 3] = 0 := by
  norm_num [playVariation, playRun, playRunAux, playStep]

/-- Positive irreducible unimodal benchmark: `[0, 1, -1, 2, 0]` (swings `1, 2, 3, 2`) satisfies
`IsIrreducibleAlternating` and has `playVariation (1 / 2) [0, 1, -1, 2, 0] = 6`. -/
theorem playVariation_benchmark_irreducible :
    IsIrreducibleAlternating [0, 1, -1, 2, 0] ∧
      playVariation (1 / 2) [0, 1, -1, 2, 0] = 6 ∧
      adjacentRangesSum (1 / 2) [0, 1, -1, 2, 0] = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isIrreducibleAlternating_cons₄_iff, isIrreducibleAlternating_cons₄_iff,
      isIrreducibleAlternating_triple_iff]
    norm_num
  · norm_num [playVariation, playRun, playRunAux, playStep]
  · norm_num [adjacentRangesSum]

end PaperLib.Rainflow

end
