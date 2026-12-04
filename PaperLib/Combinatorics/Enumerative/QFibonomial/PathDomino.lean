module

public import PaperLib.Combinatorics.Enumerative.QFibonomial.ZeckendorfStrip

/-!
# Path-Domino Tilings and Strip Lifts

This module defines northeast lattice paths, the $m \times n$ grid geometry, horizontal and
vertical tiles, path-domino tilings $\mathcal{T}_{m, n}$
(`PaperLib.QFibonomial.PathDominoTiling`), and Fibonacci $q$-weights
(`PaperLib.QFibonomial.tileExponent`, `PaperLib.QFibonomial.tilingExponent`,
`PaperLib.QFibonomial.tilingWeight`).

## Main declarations

- `PaperLib.QFibonomial.LatticeStep`, `PaperLib.QFibonomial.NortheastPath`,
  `PaperLib.QFibonomial.NortheastPath.colHeight`,
  `PaperLib.QFibonomial.northeastPathEquivHeightProfile`: northeast lattice paths from $(0, 0)$ to
  $(m, n)$ and their height-profile encoding.
- `PaperLib.QFibonomial.gridCells`, `PaperLib.QFibonomial.horizDominoCells`,
  `PaperLib.QFibonomial.vertDominoCells`, `PaperLib.QFibonomial.IsHorizTile`,
  `PaperLib.QFibonomial.IsVertTile`, `PaperLib.QFibonomial.PathDominoTiling`: path-domino tilings
  $\mathcal{T}_{m, n}$ on $[0, m] \times [0, n]$.
- `PaperLib.QFibonomial.tileExponent`, `PaperLib.QFibonomial.tilingExponent`,
  `PaperLib.QFibonomial.tilingWeight`, `PaperLib.QFibonomial.tilingWeight_eq_prod`: Fibonacci
  exponents and $q$-weights of path-domino tilings.

## References

- B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52.
- N. Bergeron, C. Ceballos, and J. Küstner, *Elliptic and $q$-analogs of the Fibonomial numbers*,
  SIGMA 16 (2020), 076.
-/

public section

namespace PaperLib.QFibonomial

section GridGeometry

/-- The finite set of $m \times n$ unit grid cells $C_{i, j}$ indexed by top-right corners
`(i, j) ∈ [1, m] × [1, n]`. -/
def gridCells (m n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 m ×ˢ Finset.Icc 1 n

/-- Definitional unfolding of `PaperLib.QFibonomial.gridCells`. -/
lemma gridCells_def (m n : ℕ) :
    gridCells m n = Finset.Icc 1 m ×ˢ Finset.Icc 1 n := by rfl

/-- Membership characterization for `PaperLib.QFibonomial.gridCells`. -/
@[simp, grind =] lemma mem_gridCells {m n : ℕ} {c : ℕ × ℕ} :
    c ∈ gridCells m n ↔ 1 ≤ c.1 ∧ c.1 ≤ m ∧ 1 ≤ c.2 ∧ c.2 ≤ n := by
  simp only [gridCells_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- The $2 \times 1$ horizontal domino `{(i - 1, j), (i, j)}` with top-right corner `(i, j)`. -/
def horizDominoCells (i j : ℕ) : Finset (ℕ × ℕ) :=
  {(i - 1, j), (i, j)}

/-- Definitional unfolding of `PaperLib.QFibonomial.horizDominoCells`. -/
lemma horizDominoCells_def (i j : ℕ) :
    horizDominoCells i j = {(i - 1, j), (i, j)} := by rfl

/-- Membership characterization for `PaperLib.QFibonomial.horizDominoCells`. -/
@[simp, grind =] lemma mem_horizDominoCells {i j : ℕ} {c : ℕ × ℕ} :
    c ∈ horizDominoCells i j ↔ c = (i - 1, j) ∨ c = (i, j) := by
  simp only [horizDominoCells_def, Finset.mem_insert, Finset.mem_singleton]

/-- The $1 \times 2$ vertical domino `{(i, j - 1), (i, j)}` with top-right corner `(i, j)`. -/
def vertDominoCells (i j : ℕ) : Finset (ℕ × ℕ) :=
  {(i, j - 1), (i, j)}

/-- Definitional unfolding of `PaperLib.QFibonomial.vertDominoCells`. -/
lemma vertDominoCells_def (i j : ℕ) :
    vertDominoCells i j = {(i, j - 1), (i, j)} := by rfl

/-- Membership characterization for `PaperLib.QFibonomial.vertDominoCells`. -/
@[simp, grind =] lemma mem_vertDominoCells {i j : ℕ} {c : ℕ × ℕ} :
    c ∈ vertDominoCells i j ↔ c = (i, j - 1) ∨ c = (i, j) := by
  simp only [vertDominoCells_def, Finset.mem_insert, Finset.mem_singleton]

/-- Predicate characterizing valid tiles above the path: $1 \times 1$ unit squares `{(i, j)}`
(`1 ≤ i`, `1 ≤ j`) and $2 \times 1$ horizontal dominoes `horizDominoCells i j`
(`2 ≤ i`, `1 ≤ j`). -/
def IsHorizTile (D : Finset (ℕ × ℕ)) : Prop :=
  (∃ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = {p}) ∨
    (∃ p ∈ D, 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = horizDominoCells p.1 p.2)

/-- Definitional unfolding of `PaperLib.QFibonomial.IsHorizTile`. -/
lemma isHorizTile_def (D : Finset (ℕ × ℕ)) :
    IsHorizTile D =
      ((∃ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = {p}) ∨
        (∃ p ∈ D, 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = horizDominoCells p.1 p.2)) := by rfl

/-- Coordinate characterization of `PaperLib.QFibonomial.IsHorizTile`. -/
@[grind =] lemma isHorizTile_iff {D : Finset (ℕ × ℕ)} :
    IsHorizTile D ↔
      (∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ D = {(i, j)}) ∨
        (∃ i j, 2 ≤ i ∧ 1 ≤ j ∧ D = horizDominoCells i j) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨p, _, hp1, hp2, hEq⟩ | ⟨p, _, hp1, hp2, hEq⟩
    · exact Or.inl ⟨p.1, p.2, hp1, hp2, hEq⟩
    · exact Or.inr ⟨p.1, p.2, hp1, hp2, hEq⟩
  · rcases h with ⟨i, j, hi, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
    · exact Or.inl ⟨(i, j), Finset.mem_singleton_self _, hi, hj, rfl⟩
    · exact Or.inr ⟨(i, j), mem_horizDominoCells.mpr (Or.inr rfl), hi, hj, rfl⟩

/-- Decidability of `PaperLib.QFibonomial.IsHorizTile`. -/
instance instDecidablePredIsHorizTile : DecidablePred IsHorizTile := fun D ↦
  inferInstanceAs (Decidable ((∃ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = {p}) ∨
    (∃ p ∈ D, 2 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = horizDominoCells p.1 p.2)))

/-- Predicate characterizing valid tiles below the path: $1 \times 1$ unit squares `{(i, j)}`
(`1 ≤ i`, `1 ≤ j`) and $1 \times 2$ vertical dominoes `vertDominoCells i j`
(`1 ≤ i`, `2 ≤ j`). -/
def IsVertTile (D : Finset (ℕ × ℕ)) : Prop :=
  (∃ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = {p}) ∨
    (∃ p ∈ D, 1 ≤ p.1 ∧ 2 ≤ p.2 ∧ D = vertDominoCells p.1 p.2)

/-- Definitional unfolding of `PaperLib.QFibonomial.IsVertTile`. -/
lemma isVertTile_def (D : Finset (ℕ × ℕ)) :
    IsVertTile D =
      ((∃ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = {p}) ∨
        (∃ p ∈ D, 1 ≤ p.1 ∧ 2 ≤ p.2 ∧ D = vertDominoCells p.1 p.2)) := by rfl

/-- Coordinate characterization of `PaperLib.QFibonomial.IsVertTile`. -/
@[grind =] lemma isVertTile_iff {D : Finset (ℕ × ℕ)} :
    IsVertTile D ↔
      (∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ D = {(i, j)}) ∨
        (∃ i j, 1 ≤ i ∧ 2 ≤ j ∧ D = vertDominoCells i j) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨p, _, hp1, hp2, hEq⟩ | ⟨p, _, hp1, hp2, hEq⟩
    · exact Or.inl ⟨p.1, p.2, hp1, hp2, hEq⟩
    · exact Or.inr ⟨p.1, p.2, hp1, hp2, hEq⟩
  · rcases h with ⟨i, j, hi, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩
    · exact Or.inl ⟨(i, j), Finset.mem_singleton_self _, hi, hj, rfl⟩
    · exact Or.inr ⟨(i, j), mem_vertDominoCells.mpr (Or.inr rfl), hi, hj, rfl⟩

/-- Decidability of `PaperLib.QFibonomial.IsVertTile`. -/
instance instDecidablePredIsVertTile : DecidablePred IsVertTile := fun D ↦
  inferInstanceAs (Decidable ((∃ p ∈ D, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ D = {p}) ∨
    (∃ p ∈ D, 1 ≤ p.1 ∧ 2 ≤ p.2 ∧ D = vertDominoCells p.1 p.2)))

/-- Every horizontal tile has constant second coordinate across all of its cells. -/
lemma IsHorizTile.snd_eq {D : Finset (ℕ × ℕ)} (hD : IsHorizTile D) {p q : ℕ × ℕ}
    (hp : p ∈ D) (hq : q ∈ D) : p.2 = q.2 := by
  rcases isHorizTile_iff.mp hD with ⟨i, j, _, _, rfl⟩ | ⟨i, j, _, _, rfl⟩
  · simp only [Finset.mem_singleton] at hp hq; rw [hp, hq]
  · simp only [mem_horizDominoCells] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl

/-- Every vertical tile has constant first coordinate across all of its cells. -/
lemma IsVertTile.fst_eq {D : Finset (ℕ × ℕ)} (hD : IsVertTile D) {p q : ℕ × ℕ}
    (hp : p ∈ D) (hq : q ∈ D) : p.1 = q.1 := by
  rcases isVertTile_iff.mp hD with ⟨i, j, _, _, rfl⟩ | ⟨i, j, _, _, rfl⟩
  · simp only [Finset.mem_singleton] at hp hq; rw [hp, hq]
  · simp only [mem_vertDominoCells] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl

end GridGeometry

section LatticePaths

/-- Elementary unit steps of a northeast lattice path: East `(1, 0)` and North `(0, 1)`. -/
inductive LatticeStep : Type
  | east : LatticeStep
  | north : LatticeStep
  deriving DecidableEq, Repr

/-- `Fintype` instance for `PaperLib.QFibonomial.LatticeStep`. -/
instance instFintypeLatticeStep : Fintype LatticeStep where
  elems := ⟨[LatticeStep.east, LatticeStep.north], by decide⟩
  complete s := by cases s <;> simp

/-- A northeast lattice path from `(0, 0)` to `(m, n)`, encoded by its sequence of `m` East
steps and `n` North steps. -/
@[ext]
structure NortheastPath (m n : ℕ) : Type where
  /-- The sequence of East and North unit steps. -/
  steps : List LatticeStep
  /-- Exact count of East steps. -/
  count_east : steps.count LatticeStep.east = m
  /-- Exact count of North steps. -/
  count_north : steps.count LatticeStep.north = n
  deriving DecidableEq

/-- Total step length of `P : NortheastPath m n` equals `m + n`. -/
lemma NortheastPath.length_steps {m n : ℕ} (P : NortheastPath m n) :
    P.steps.length = m + n := by
  have hsum : ∀ s : List LatticeStep,
      s.length = s.count LatticeStep.east + s.count LatticeStep.north := by
    intro s
    induction s with
    | nil => simp
    | cons a t ih =>
      cases a <;> simp [ih] <;> omega
  rw [hsum P.steps, P.count_east, P.count_north]

/-- `Fintype` instance for `PaperLib.QFibonomial.NortheastPath m n` via its fixed-length step
vector. -/
noncomputable instance instFintypeNortheastPath (m n : ℕ) : Fintype (NortheastPath m n) :=
  Fintype.ofInjective
    (fun (P : NortheastPath m n) (i : Fin (m + n)) ↦
      P.steps[i.1]'(by rw [P.length_steps]; exact i.2))
    fun P₁ P₂ hEq ↦ by
      ext1
      refine List.ext_getElem (by rw [P₁.length_steps, P₂.length_steps]) fun i hi₁ _ ↦ ?_
      have hi : i < m + n := by rw [← P₁.length_steps]; exact hi₁
      exact congrFun hEq ⟨i, hi⟩

/-- Helper computing the height (cumulative North steps) before the `i`-th East step. -/
def stepColHeightAux : ℕ → List LatticeStep → ℕ → ℕ
  | _, [], _ => 0
  | _, _, 0 => 0
  | y, LatticeStep.east :: _, 1 => y
  | y, LatticeStep.east :: s, i + 2 => stepColHeightAux y s (i + 1)
  | y, LatticeStep.north :: s, i + 1 => stepColHeightAux (y + 1) s (i + 1)

private lemma stepColHeightAux_zero (y : ℕ) (s : List LatticeStep) :
    stepColHeightAux y s 0 = 0 := by cases s <;> rfl

private lemma stepColHeightAux_nil (y i : ℕ) :
    stepColHeightAux y [] i = 0 := rfl

private lemma stepColHeightAux_north (y : ℕ) (t : List LatticeStep) (k : ℕ) :
    stepColHeightAux y (LatticeStep.north :: t) (k + 1) =
      stepColHeightAux (y + 1) t (k + 1) := by
  rw [stepColHeightAux]

private lemma stepColHeightAux_of_gt :
    ∀ (s : List LatticeStep) (y i : ℕ), s.count LatticeStep.east < i →
      stepColHeightAux y s i = 0
  | [], y, i, _ => stepColHeightAux_nil y i
  | LatticeStep.east :: _, _, 0, _ => stepColHeightAux_zero _ _
  | LatticeStep.east :: _, _, 1, hi => by rw [List.count_cons_self] at hi; omega
  | LatticeStep.east :: t, y, k + 2, hi => by
    rw [List.count_cons_self] at hi
    exact stepColHeightAux_of_gt t y (k + 1) (by omega)
  | LatticeStep.north :: _, _, 0, _ => stepColHeightAux_zero _ _
  | LatticeStep.north :: t, y, k + 1, hi => by
    rw [List.count_cons_of_ne (by decide)] at hi
    rw [stepColHeightAux_north]
    exact stepColHeightAux_of_gt t (y + 1) (k + 1) hi

private lemma stepColHeightAux_le :
    ∀ (s : List LatticeStep) (y i : ℕ),
      stepColHeightAux y s i ≤ y + s.count LatticeStep.north
  | [], y, _ => by simp [stepColHeightAux_nil]
  | LatticeStep.east :: _, _, 0 => by simp [stepColHeightAux_zero]
  | LatticeStep.east :: _, y, 1 => Nat.le_add_right y _
  | LatticeStep.east :: t, y, k + 2 => by
    rw [List.count_cons_of_ne (by decide)]
    exact stepColHeightAux_le t y (k + 1)
  | LatticeStep.north :: _, _, 0 => by simp [stepColHeightAux_zero]
  | LatticeStep.north :: t, y, k + 1 => by
    rw [List.count_cons_self, stepColHeightAux_north]
    have h := stepColHeightAux_le t (y + 1) (k + 1)
    omega

private lemma le_stepColHeightAux :
    ∀ (s : List LatticeStep) (y i : ℕ), 1 ≤ i → i ≤ s.count LatticeStep.east →
      y ≤ stepColHeightAux y s i
  | [], _, _, _, hle => by simp at hle; omega
  | LatticeStep.east :: _, _, 1, _, _ => le_rfl
  | LatticeStep.east :: t, y, k + 2, _, hle => by
    rw [List.count_cons_self] at hle
    exact le_stepColHeightAux t y (k + 1) (by omega) (by omega)
  | LatticeStep.north :: t, y, k + 1, _, hle => by
    rw [List.count_cons_of_ne (by decide)] at hle
    rw [stepColHeightAux_north]
    exact le_trans (Nat.le_succ y) (le_stepColHeightAux t (y + 1) (k + 1) (by omega) hle)
  | _ :: _, _, 0, hi, _ => by omega

private lemma stepColHeightAux_mono :
    ∀ (s : List LatticeStep) (y i j : ℕ),
      1 ≤ i → i ≤ j → j ≤ s.count LatticeStep.east →
      stepColHeightAux y s i ≤ stepColHeightAux y s j
  | [], _, _, _, _, _, hle => by simp at hle; omega
  | LatticeStep.east :: _, _, 1, 1, _, _, _ => le_rfl
  | LatticeStep.east :: t, y, 1, kj + 2, _, _, hle => by
    rw [List.count_cons_self] at hle
    exact le_stepColHeightAux t y (kj + 1) (by omega) (by omega)
  | LatticeStep.east :: t, y, ki + 2, kj + 2, _, hij, hle => by
    rw [List.count_cons_self] at hle
    exact stepColHeightAux_mono t y (ki + 1) (kj + 1) (by omega) (by omega) (by omega)
  | LatticeStep.north :: t, y, ki + 1, kj + 1, _, hij, hle => by
    rw [List.count_cons_of_ne (by decide)] at hle
    rw [stepColHeightAux_north, stepColHeightAux_north]
    exact stepColHeightAux_mono t (y + 1) (ki + 1) (kj + 1) (by omega) (by omega) hle
  | _ :: _, _, 0, _, hi, _, _ => by omega
  | LatticeStep.east :: _, _, _ + 2, 1, _, hij, _ => by omega
  | LatticeStep.north :: _, _, _ + 1, 0, _, hij, _ => by omega

/-- Behavior of `stepColHeightAux` when appending a single North step. -/
lemma stepColHeightAux_snoc_north (y : ℕ) (s : List LatticeStep) (i : ℕ) :
    stepColHeightAux y (s ++ [LatticeStep.north]) i = stepColHeightAux y s i := by
  induction s generalizing y i with
  | nil => cases i with | zero => rfl | succ k => cases k <;> rfl
  | cons a t ih =>
    cases i with
    | zero => simp [stepColHeightAux_zero]
    | succ k =>
      cases a with
      | east =>
        cases k with
        | zero => rfl
        | succ k' => exact ih y (k' + 1)
      | north =>
        rw [List.cons_append, stepColHeightAux_north, stepColHeightAux_north]
        exact ih (y + 1) (k + 1)

private lemma stepColHeightAux_snoc_east (y : ℕ) (s : List LatticeStep) (i : ℕ) :
    stepColHeightAux y (s ++ [LatticeStep.east]) i =
      if i = s.count LatticeStep.east + 1 then y + s.count LatticeStep.north
      else stepColHeightAux y s i := by
  induction s generalizing y i with
  | nil =>
    cases i with
    | zero => simp [stepColHeightAux_zero]
    | succ k =>
      cases k with
      | zero => simp [stepColHeightAux]
      | succ k' => simp [stepColHeightAux]
  | cons a t ih =>
    cases i with
    | zero => simp [stepColHeightAux_zero]
    | succ k =>
      cases a with
      | east =>
        rw [List.count_cons_self]
        cases k with
        | zero => simp [stepColHeightAux]
        | succ k' =>
          have hs := ih y (k' + 1)
          change stepColHeightAux y (t ++ [LatticeStep.east]) (k' + 1) = _
          rw [hs]
          split_ifs <;> first | rfl | omega
      | north =>
        rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.cons_append,
          stepColHeightAux_north, stepColHeightAux_north, ih (y + 1) (k + 1)]
        split_ifs <;> first | rfl | omega

private lemma eq_of_count_zero_east {s : List LatticeStep} (he : s.count LatticeStep.east = 0) :
    s = List.replicate (s.count LatticeStep.north) LatticeStep.north := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases a with
    | east => simp at he
    | north =>
      rw [List.count_cons_of_ne (by decide)] at he
      rw [List.count_cons_self, List.replicate_succ]
      congr 1
      exact ih he

private lemma stepColHeightAux_eq_steps_eq :
    ∀ {s₁ s₂ : List LatticeStep} {y : ℕ},
      s₁.count LatticeStep.east = s₂.count LatticeStep.east →
      s₁.count LatticeStep.north = s₂.count LatticeStep.north →
      (∀ i ∈ Finset.Icc 1 (s₁.count LatticeStep.east),
        stepColHeightAux y s₁ i = stepColHeightAux y s₂ i) →
      s₁ = s₂
  | [], s₂, _, he, hn, _ => by
    have hs₂ := eq_of_count_zero_east he.symm
    rw [← hn] at hs₂
    simpa using hs₂.symm
  | LatticeStep.east :: _, [], _, he, _, _ => by simp at he
  | LatticeStep.north :: _, [], _, _, hn, _ => by simp at hn
  | LatticeStep.east :: t₁, LatticeStep.east :: t₂, y, he, hn, hcol => by
    rw [List.count_cons_self, List.count_cons_self] at he
    rw [List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide)] at hn
    congr 1
    refine stepColHeightAux_eq_steps_eq (y := y) (by omega) hn fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact hcol (k + 2) (Finset.mem_Icc.mpr ⟨by omega, by rw [List.count_cons_self]; omega⟩)
  | LatticeStep.east :: _, LatticeStep.north :: t₂, y, he, _, hcol => by
    have hpos : 1 ≤ (LatticeStep.north :: t₂).count LatticeStep.east := by
      rw [← he, List.count_cons_self]; omega
    rw [List.count_cons_of_ne (by decide)] at hpos
    have h1 := hcol 1 (Finset.mem_Icc.mpr ⟨le_rfl, by rw [List.count_cons_self]; omega⟩)
    have h2 : y + 1 ≤ stepColHeightAux y (LatticeStep.north :: t₂) 1 := by
      rw [stepColHeightAux_north]
      exact le_stepColHeightAux t₂ (y + 1) 1 le_rfl hpos
    change y = stepColHeightAux y (LatticeStep.north :: t₂) 1 at h1
    omega
  | LatticeStep.north :: t₁, LatticeStep.east :: _, y, he, _, hcol => by
    have hpos : 1 ≤ (LatticeStep.north :: t₁).count LatticeStep.east := by
      rw [he, List.count_cons_self]; omega
    have h1 := hcol 1 (Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩)
    rw [List.count_cons_of_ne (by decide)] at hpos
    have h2 : y + 1 ≤ stepColHeightAux y (LatticeStep.north :: t₁) 1 := by
      rw [stepColHeightAux_north]
      exact le_stepColHeightAux t₁ (y + 1) 1 le_rfl hpos
    change stepColHeightAux y (LatticeStep.north :: t₁) 1 = y at h1
    omega
  | LatticeStep.north :: t₁, LatticeStep.north :: t₂, y, he, hn, hcol => by
    rw [List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide)] at he
    rw [List.count_cons_self, List.count_cons_self] at hn
    congr 1
    refine stepColHeightAux_eq_steps_eq (y := y + 1) he (by omega) fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hc := hcol (k + 1) (Finset.mem_Icc.mpr
      ⟨by omega, by rw [List.count_cons_of_ne (by decide)]; omega⟩)
    rwa [stepColHeightAux_north, stepColHeightAux_north] at hc

/-- Height $y_i$ of the $i$-th horizontal step of `P : NortheastPath m n` (for `1 ≤ i ≤ m`, and
`0` outside `[1, m]`). -/
def NortheastPath.colHeight {m n : ℕ} (P : NortheastPath m n) (i : ℕ) : ℕ :=
  stepColHeightAux 0 P.steps i

/-- Definitional unfolding of `NortheastPath.colHeight`. -/
lemma NortheastPath.colHeight_def {m n : ℕ} (P : NortheastPath m n) (i : ℕ) :
    P.colHeight i = stepColHeightAux 0 P.steps i := by rfl

/-- Boundary value `P.colHeight 0 = 0`. -/
@[simp, grind =] lemma NortheastPath.colHeight_zero {m n : ℕ} (P : NortheastPath m n) :
    P.colHeight 0 = 0 := stepColHeightAux_zero 0 P.steps

/-- Outside `[1, m]`, `P.colHeight i = 0`. -/
lemma NortheastPath.colHeight_of_gt {m n : ℕ} (P : NortheastPath m n) {i : ℕ} (hi : m < i) :
    P.colHeight i = 0 :=
  stepColHeightAux_of_gt P.steps 0 i (by rw [P.count_east]; exact hi)

/-- Height bound `P.colHeight i ≤ n`. -/
lemma NortheastPath.colHeight_le {m n : ℕ} (P : NortheastPath m n) (i : ℕ) :
    P.colHeight i ≤ n := by
  simpa [NortheastPath.colHeight_def, P.count_north] using stepColHeightAux_le P.steps 0 i

/-- Monotonicity of `P.colHeight` on `[1, m]`. -/
lemma NortheastPath.colHeight_mono {m n : ℕ} (P : NortheastPath m n) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ m) :
    P.colHeight i ≤ P.colHeight j :=
  stepColHeightAux_mono P.steps 0 i j hi hij (by rw [P.count_east]; exact hj)

/-- Two paths in `NortheastPath m n` with identical column heights on `[1, m]` are equal. -/
theorem NortheastPath.ext_colHeight {m n : ℕ} {P₁ P₂ : NortheastPath m n}
    (h : ∀ i ∈ Finset.Icc 1 m, P₁.colHeight i = P₂.colHeight i) : P₁ = P₂ := by
  ext1
  refine stepColHeightAux_eq_steps_eq (y := 0) (P₁.count_east.trans P₂.count_east.symm)
    (P₁.count_north.trans P₂.count_north.symm) fun i hi ↦ ?_
  rw [P₁.count_east] at hi
  exact h i hi

/-- Appending a North step to `P : NortheastPath m n`. -/
def NortheastPath.snocNorth {m n : ℕ} (P : NortheastPath m n) : NortheastPath m (n + 1) where
  steps := P.steps ++ [LatticeStep.north]
  count_east := by simp [List.count_append, P.count_east]
  count_north := by simp [List.count_append, P.count_north]

/-- Appending an East step to `P : NortheastPath m n`. -/
def NortheastPath.snocEast {m n : ℕ} (P : NortheastPath m n) : NortheastPath (m + 1) n where
  steps := P.steps ++ [LatticeStep.east]
  count_east := by simp [List.count_append, P.count_east]
  count_north := by simp [List.count_append, P.count_north]

/-- Appending a North step leaves all column heights unchanged. -/
@[simp, grind =] lemma NortheastPath.colHeight_snocNorth {m n : ℕ} (P : NortheastPath m n)
    (i : ℕ) :
    P.snocNorth.colHeight i = P.colHeight i :=
  stepColHeightAux_snoc_north 0 P.steps i

/-- Appending an East step sets column `m + 1` to height `n` and preserves columns `≤ m`. -/
@[simp, grind =] lemma NortheastPath.colHeight_snocEast {m n : ℕ} (P : NortheastPath m n)
    (i : ℕ) :
    P.snocEast.colHeight i = if i = m + 1 then n else P.colHeight i := by
  simpa [NortheastPath.colHeight_def, NortheastPath.snocEast, P.count_east, P.count_north] using
    stepColHeightAux_snoc_east 0 P.steps i

/-- Helper converting a nondecreasing height list back into East/North lattice steps. -/
def stepsOfHeightsAux : ℕ → List ℕ → ℕ → List LatticeStep
  | y, [], n => List.replicate (n - y) LatticeStep.north
  | y, y' :: ys, n =>
    List.replicate (y' - y) LatticeStep.north ++
      LatticeStep.east :: stepsOfHeightsAux y' ys n

private lemma count_stepsOfHeightsAux {y n : ℕ} {ys : List ℕ}
    (hchain : (y :: ys).IsChain (· ≤ ·)) (hle : ∀ z ∈ ys, z ≤ n) (hy : y ≤ n) :
    (stepsOfHeightsAux y ys n).count LatticeStep.east = ys.length ∧
      (stepsOfHeightsAux y ys n).count LatticeStep.north = n - y := by
  induction ys generalizing y with
  | nil => simp [stepsOfHeightsAux, List.count_replicate]
  | cons y' t ih =>
    rw [List.isChain_cons_cons] at hchain
    have hy'n : y' ≤ n := hle y' List.mem_cons_self
    have hrec := ih hchain.2 (fun z hz ↦ hle z (List.mem_cons_of_mem y' hz)) hy'n
    have hne : LatticeStep.north ≠ LatticeStep.east := by decide
    have hne' : LatticeStep.east ≠ LatticeStep.north := hne.symm
    simp only [stepsOfHeightsAux, List.count_append, List.count_cons_self,
      List.count_cons_of_ne hne', List.count_replicate, List.length_cons, hrec.1, hrec.2]
    refine ⟨by simp, ?_⟩
    simp only [reduceIte, beq_self_eq_true]
    omega

private lemma stepColHeightAux_replicate_north (k : ℕ) (s : List LatticeStep) (y i : ℕ)
    (hi : 1 ≤ i) :
    stepColHeightAux y (List.replicate k LatticeStep.north ++ s) i =
      stepColHeightAux (y + k) s i := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [stepColHeightAux_north]
    have hr := ih (y + 1)
    rw [show y + 1 + k = y + (k + 1) by omega] at hr
    exact hr

private lemma stepColHeightAux_stepsOfHeightsAux {y n : ℕ} {ys : List ℕ}
    (hchain : (y :: ys).IsChain (· ≤ ·)) :
    ∀ {i : ℕ} (_ : 1 ≤ i) (hil : i ≤ ys.length),
      stepColHeightAux y (stepsOfHeightsAux y ys n) i = ys[i - 1]'(by omega) := by
  induction ys generalizing y with
  | nil => intro i hi hil; simp at hil; omega
  | cons y' t ih =>
    intro i hi1 hil
    rw [List.isChain_cons_cons] at hchain
    rw [stepsOfHeightsAux, stepColHeightAux_replicate_north _ _ _ _ hi1]
    have hsub : y + (y' - y) = y' := by omega
    rw [hsub]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    cases k with
    | zero => rfl
    | succ k' =>
      change stepColHeightAux y' (stepsOfHeightsAux y' t n) (k' + 1) = (y' :: t)[k' + 1]
      exact ih hchain.2 (by omega) (by simpa using hil)

/-- Canonical bijection between northeast lattice paths `NortheastPath m n` and nondecreasing
height profiles `y : Fin m → ℕ` bounded by `n`. -/
def northeastPathEquivHeightProfile (m n : ℕ) :
    NortheastPath m n ≃ {y : Fin m → ℕ // Monotone y ∧ ∀ i, y i ≤ n} where
  toFun P :=
    ⟨fun i ↦ P.colHeight (i.1 + 1),
      fun i j hij ↦ P.colHeight_mono (by omega) (by omega) (by omega),
      fun i ↦ P.colHeight_le (i.1 + 1)⟩
  invFun y :=
    { steps := stepsOfHeightsAux 0 (List.ofFn y.1) n
      count_east := by
        have hc : (0 :: List.ofFn y.1).IsChain (· ≤ ·) := by
          rw [List.isChain_iff_getElem]
          intro i hi
          cases i with
          | zero => simp
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            simp only [List.length_cons, List.length_ofFn] at hi
            exact y.2.1 (Fin.mk_le_mk.mpr (by omega))
        have h := (count_stepsOfHeightsAux hc
          (fun z hz ↦ by
            rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
            exact y.2.2 i) (Nat.zero_le n)).1
        simpa using h
      count_north := by
        have hc : (0 :: List.ofFn y.1).IsChain (· ≤ ·) := by
          rw [List.isChain_iff_getElem]
          intro i hi
          cases i with
          | zero => simp
          | succ k =>
            simp only [List.getElem_cons_succ, List.getElem_ofFn]
            simp only [List.length_cons, List.length_ofFn] at hi
            exact y.2.1 (Fin.mk_le_mk.mpr (by omega))
        have h := (count_stepsOfHeightsAux hc
          (fun z hz ↦ by
            rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
            exact y.2.2 i) (Nat.zero_le n)).2
        simpa using h }
  left_inv P := by
    refine NortheastPath.ext_colHeight fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hc : (0 :: List.ofFn fun k : Fin m ↦ P.colHeight (k.1 + 1)).IsChain (· ≤ ·) := by
      rw [List.isChain_iff_getElem]
      intro j hj
      cases j with
      | zero => simp
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        simp only [List.length_cons, List.length_ofFn] at hj
        exact P.colHeight_mono (by omega) (by omega) (by omega)
    have hs := stepColHeightAux_stepsOfHeightsAux (n := n) hc hi.1 (by simpa using hi.2)
    simpa [NortheastPath.colHeight_def, show i - 1 + 1 = i by omega] using hs
  right_inv y := by
    ext i
    have hc : (0 :: List.ofFn y.1).IsChain (· ≤ ·) := by
      rw [List.isChain_iff_getElem]
      intro j hj
      cases j with
      | zero => simp
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        simp only [List.length_cons, List.length_ofFn] at hj
        exact y.2.1 (Fin.mk_le_mk.mpr (by omega))
    have hs := stepColHeightAux_stepsOfHeightsAux (n := n) hc (Nat.succ_pos i.1) (by simp)
    simpa [NortheastPath.colHeight_def] using hs

/-- Forward evaluation of `PaperLib.QFibonomial.northeastPathEquivHeightProfile`. -/
@[simp, grind =] lemma coe_northeastPathEquivHeightProfile_apply {m n : ℕ}
    (P : NortheastPath m n) (i : Fin m) :
    (northeastPathEquivHeightProfile m n P).1 i = P.colHeight (i.1 + 1) := by
  simp [northeastPathEquivHeightProfile]

end LatticePaths

section PathDominoTilings

/-- Unit cells of `gridCells m n` strictly above the northeast lattice path `P`. -/
def NortheastPath.aboveRegion {m n : ℕ} (P : NortheastPath m n) : Finset (ℕ × ℕ) :=
  (gridCells m n).filter fun c ↦ P.colHeight c.1 < c.2

/-- Unit cells of `gridCells m n` weakly below the northeast lattice path `P`. -/
def NortheastPath.belowRegion {m n : ℕ} (P : NortheastPath m n) : Finset (ℕ × ℕ) :=
  (gridCells m n).filter fun c ↦ c.2 ≤ P.colHeight c.1

/-- Membership characterization for `NortheastPath.aboveRegion`. -/
@[simp, grind =] lemma NortheastPath.mem_aboveRegion {m n : ℕ} {P : NortheastPath m n}
    {c : ℕ × ℕ} :
    c ∈ P.aboveRegion ↔ 1 ≤ c.1 ∧ c.1 ≤ m ∧ P.colHeight c.1 < c.2 ∧ c.2 ≤ n := by
  simp only [NortheastPath.aboveRegion, Finset.mem_filter, mem_gridCells]
  exact ⟨fun ⟨⟨h1, h2, _, h4⟩, hlt⟩ ↦ ⟨h1, h2, hlt, h4⟩,
    fun ⟨h1, h2, hlt, h4⟩ ↦ ⟨⟨h1, h2, Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt),
      h4⟩, hlt⟩⟩

/-- Membership characterization for `NortheastPath.belowRegion`. -/
@[simp, grind =] lemma NortheastPath.mem_belowRegion {m n : ℕ} {P : NortheastPath m n}
    {c : ℕ × ℕ} :
    c ∈ P.belowRegion ↔ 1 ≤ c.1 ∧ c.1 ≤ m ∧ 1 ≤ c.2 ∧ c.2 ≤ P.colHeight c.1 := by
  simp only [NortheastPath.belowRegion, Finset.mem_filter, mem_gridCells]
  exact ⟨fun ⟨⟨h1, h2, h3, _⟩, hle⟩ ↦ ⟨h1, h2, h3, hle⟩,
    fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3, le_trans hle (P.colHeight_le c.1)⟩, hle⟩⟩

/-- Disjointness of `P.aboveRegion` and `P.belowRegion`. -/
lemma NortheastPath.disjoint_above_below {m n : ℕ} (P : NortheastPath m n) :
    Disjoint P.aboveRegion P.belowRegion := by
  rw [Finset.disjoint_left]
  intro c ha hb
  rw [NortheastPath.mem_aboveRegion] at ha
  rw [NortheastPath.mem_belowRegion] at hb
  omega

/-- A path-domino tiling $T = (P, \Pi^+, \Pi^-) \in \mathcal{T}_{m, n}$ of $[0, m] \times [0, n]$,
consisting of a northeast path `P` from `(0, 0)` to `(m, n)`, a partition `abovePart` of
`P.aboveRegion` into unit squares and horizontal dominoes, and a partition `belowPart` of
`P.belowRegion` into unit squares and vertical dominoes satisfying the forced-domino constraint. -/
@[ext]
structure PathDominoTiling (m n : ℕ) : Type where
  /-- The separating northeast lattice path from `(0, 0)` to `(m, n)`. -/
  path : NortheastPath m n
  /-- Partition of the region above `path` into squares and horizontal dominoes. -/
  abovePart : Finpartition path.aboveRegion
  /-- Partition of the region below `path` into squares and vertical dominoes. -/
  belowPart : Finpartition path.belowRegion
  /-- Every block in `abovePart` is a unit square or horizontal domino. -/
  above_valid : ∀ D ∈ abovePart.parts, IsHorizTile D
  /-- Every block in `belowPart` is a unit square or vertical domino. -/
  below_valid : ∀ D ∈ belowPart.parts, IsVertTile D
  /-- Forced vertical domino immediately beneath every horizontal path step at height `≥ 1`. -/
  forced_vert : ∀ i ∈ Finset.Icc 1 m, 1 ≤ path.colHeight i →
    vertDominoCells i (path.colHeight i) ∈ belowPart.parts

/-- `Fintype` instance for `PaperLib.QFibonomial.PathDominoTiling m n`. -/
noncomputable instance instFintypePathDominoTiling (m n : ℕ) :
    Fintype (PathDominoTiling m n) :=
  Fintype.ofEquiv
    { x : Σ P : NortheastPath m n, Finpartition P.aboveRegion × Finpartition P.belowRegion //
        (∀ D ∈ x.2.1.parts, IsHorizTile D) ∧
          (∀ D ∈ x.2.2.parts, IsVertTile D) ∧
          (∀ i ∈ Finset.Icc 1 m, 1 ≤ x.1.colHeight i →
            vertDominoCells i (x.1.colHeight i) ∈ x.2.2.parts) }
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun T ↦ ⟨⟨T.path, T.abovePart, T.belowPart⟩,
        ⟨T.above_valid, T.below_valid, T.forced_vert⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }

/-- Fibonacci weight exponent of a single tile `D` relative to path `P`: `0` on unit squares,
$F_i F_j$ on horizontal dominoes `horizDominoCells i j` and unforced vertical dominoes
`vertDominoCells i j`, and $F_{i + 1} F_j$ on forced vertical dominoes (`j = P.colHeight i`). -/
def tileExponent {m n : ℕ} (P : NortheastPath m n) (D : Finset (ℕ × ℕ)) : ℕ :=
  if ∃ p ∈ D, ∃ q ∈ D, p.2 = q.2 ∧ p.1 + 1 = q.1 then
    Nat.fib (D.sup Prod.fst) * Nat.fib (D.sup Prod.snd)
  else if ∃ p ∈ D, ∃ q ∈ D, p.1 = q.1 ∧ p.2 + 1 = q.2 then
    let i := D.sup Prod.fst
    let j := D.sup Prod.snd
    if j = P.colHeight i then Nat.fib (i + 1) * Nat.fib j else Nat.fib i * Nat.fib j
  else 0

/-- Tile exponent of any unit square `{(i, j)}` is `0`. -/
@[simp, grind =] lemma tileExponent_singleton {m n : ℕ} (P : NortheastPath m n) (i j : ℕ) :
    tileExponent P ({(i, j)} : Finset (ℕ × ℕ)) = 0 := by
  simp [tileExponent]

/-- Tile exponent of a horizontal domino `horizDominoCells i j` (`2 ≤ i`, `1 ≤ j`) is
$F_i F_j$. -/
@[simp, grind =] lemma tileExponent_horizDominoCells {m n : ℕ} (P : NortheastPath m n)
    {i j : ℕ} (hi : 2 ≤ i) :
    tileExponent P (horizDominoCells i j) = Nat.fib i * Nat.fib j := by
  have hex : ∃ p ∈ horizDominoCells i j, ∃ q ∈ horizDominoCells i j,
      p.2 = q.2 ∧ p.1 + 1 = q.1 :=
    ⟨(i - 1, j), mem_horizDominoCells.mpr (Or.inl rfl),
      (i, j), mem_horizDominoCells.mpr (Or.inr rfl), rfl, by omega⟩
  have h1 : (horizDominoCells i j).sup Prod.fst = i := by
    rw [horizDominoCells_def, Finset.sup_insert, Finset.sup_singleton]
    dsimp; omega
  have h2 : (horizDominoCells i j).sup Prod.snd = j := by
    rw [horizDominoCells_def, Finset.sup_insert, Finset.sup_singleton]
    dsimp; omega
  rw [tileExponent, ite_eq_left hex, h1, h2]

/-- Tile exponent of a vertical domino `vertDominoCells i j` (`2 ≤ j`) is $F_{i + 1} F_j$ when
`j = P.colHeight i` and $F_i F_j$ otherwise. -/
@[simp, grind =] lemma tileExponent_vertDominoCells {m n : ℕ} (P : NortheastPath m n)
    {i j : ℕ} (hj : 2 ≤ j) :
    tileExponent P (vertDominoCells i j) =
      if j = P.colHeight i then Nat.fib (i + 1) * Nat.fib j else Nat.fib i * Nat.fib j := by
  have hno : ¬ ∃ p ∈ vertDominoCells i j, ∃ q ∈ vertDominoCells i j,
      p.2 = q.2 ∧ p.1 + 1 = q.1 := by
    rintro ⟨p, hp, q, hq, _, hpq⟩
    simp only [mem_vertDominoCells] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at hpq
  have hex : ∃ p ∈ vertDominoCells i j, ∃ q ∈ vertDominoCells i j,
      p.1 = q.1 ∧ p.2 + 1 = q.2 :=
    ⟨(i, j - 1), mem_vertDominoCells.mpr (Or.inl rfl),
      (i, j), mem_vertDominoCells.mpr (Or.inr rfl), rfl, by omega⟩
  have h1 : (vertDominoCells i j).sup Prod.fst = i := by
    rw [vertDominoCells_def, Finset.sup_insert, Finset.sup_singleton]
    dsimp; omega
  have h2 : (vertDominoCells i j).sup Prod.snd = j := by
    rw [vertDominoCells_def, Finset.sup_insert, Finset.sup_singleton]
    dsimp; omega
  rw [tileExponent, ite_eq_right hno, ite_eq_left hex, h1, h2]

/-- Total Fibonacci weight exponent $e(T)$ of a path-domino tiling `T : PathDominoTiling m n`. -/
def tilingExponent {m n : ℕ} (T : PathDominoTiling m n) : ℕ :=
  (∑ D ∈ T.abovePart.parts, tileExponent T.path D) +
    (∑ D ∈ T.belowPart.parts, tileExponent T.path D)

/-- Definitional unfolding of `PaperLib.QFibonomial.tilingExponent`. -/
lemma tilingExponent_def {m n : ℕ} (T : PathDominoTiling m n) :
    tilingExponent T =
      (∑ D ∈ T.abovePart.parts, tileExponent T.path D) +
        (∑ D ∈ T.belowPart.parts, tileExponent T.path D) := by rfl

/-- The $q$-weight $w(T) = q^{e(T)}$ of a path-domino tiling `T` in a semiring `A`. -/
def tilingWeight {A : Type*} [Semiring A] (q : A) {m n : ℕ} (T : PathDominoTiling m n) : A :=
  q ^ tilingExponent T

/-- Definitional unfolding of `PaperLib.QFibonomial.tilingWeight`. -/
lemma tilingWeight_def {A : Type*} [Semiring A] (q : A) {m n : ℕ}
    (T : PathDominoTiling m n) :
    tilingWeight q T = q ^ tilingExponent T := by rfl

/-- Product-over-tiles characterization of `PaperLib.QFibonomial.tilingWeight` in a commutative
semiring. -/
theorem tilingWeight_eq_prod {A : Type*} [CommSemiring A] (q : A) {m n : ℕ}
    (T : PathDominoTiling m n) :
    tilingWeight q T =
      (∏ D ∈ T.abovePart.parts, q ^ tileExponent T.path D) *
        (∏ D ∈ T.belowPart.parts, q ^ tileExponent T.path D) := by
  rw [tilingWeight_def, tilingExponent_def, pow_add, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum]

end PathDominoTilings

end PaperLib.QFibonomial
