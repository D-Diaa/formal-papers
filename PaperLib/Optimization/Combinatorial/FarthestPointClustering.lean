module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Farthest-Point Clustering and $k$-Center Approximation Bounds

This module formalizes Gonzalez's greedy farthest-point clustering algorithm on arbitrary
cost functions `d : X → Y → ℝ` and on pseudo-metric spaces `[PseudoMetricSpace X]`:

1. **Point-to-set distance and covering radius**: `Optimization.pointSetDist` (minimum distance
   from a query point `x : X` to a finite center set `C : Finset Y`) and
   `Optimization.coveringRadius` (maximum of `pointSetDist` over a finite demand set
   `S : Finset X`), together with `_def`, `@[simp, grind =]`, monotonicity, antitone-in-centers,
   and attainment lemmas (`Optimization.exists_mem_pointSetDist_eq`,
   `Optimization.exists_mem_coveringRadius_eq`).
2. **Greedy farthest-point sequence and projection**: `Optimization.farthestPointStep`,
   `Optimization.farthestPointSeq`, and `Optimization.farthestPointCenters` projecting each
   greedily selected demand point `o ∈ S` to `π o ∈ Y`, with monotonicity of the step radii
   `r_k ≤ ⋯ ≤ r_1`.
3. **Projected Pigeonhole covering bound and Gonzalez's $2$-approximation**:
   `Optimization.coveringRadius_farthestPointCenters_le` proves that if `C_opt : Finset Y` has
   `1 ≤ C_opt.card ≤ k` and any two demand points covered within radius `r_opt` by the same
   center `c ∈ C_opt` satisfy `d o' (π o) ≤ B`, then the `k`-center greedy output has covering
   radius at most `B`. Specializing to `Y = X`, `π = id`, and `d = dist` yields Gonzalez's classic
   $2$-approximation theorem (`Optimization.coveringRadius_farthestPoint_le_two_mul`).
4. **Sharpness and separation witnesses**: explicit `Fin 3` witnesses demonstrating both strict
   $2$-tightness and failure when the center budget is smaller than `C_opt.card`.

## Main declarations

- `Optimization.pointSetDist`, `Optimization.pointSetDist_def`,
  `Optimization.pointSetDist_of_nonempty`, `Optimization.pointSetDist_le_of_mem`,
  `Optimization.le_pointSetDist_iff`, `Optimization.exists_mem_pointSetDist_eq`,
  `Optimization.pointSetDist_antitone`.
- `Optimization.coveringRadius`, `Optimization.coveringRadius_def`,
  `Optimization.coveringRadius_of_nonempty`, `Optimization.pointSetDist_le_coveringRadius`,
  `Optimization.coveringRadius_le_iff`, `Optimization.exists_mem_coveringRadius_eq`,
  `Optimization.coveringRadius_antitone`.
- `Optimization.farthestPointStep`, `Optimization.farthestPointStep_mem`,
  `Optimization.pointSetDist_farthestPointStep_eq`, `Optimization.farthestPointState`,
  `Optimization.farthestPointSeq`, `Optimization.farthestPointCenters`,
  `Optimization.farthestPointCenters_card_le`, `Optimization.farthestPointRadius_antitone`.
- `Optimization.coveringRadius_farthestPointCenters_le`,
  `Optimization.coveringRadius_farthestPoint_le_two_mul`.
- `Optimization.finThreeFarthestWitnessDist`, `Optimization.finThree_two_approx_sharp`,
  `Optimization.finThree_insufficient_budget_sharpness`.
-/

@[expose] public section

namespace Optimization

universe u v

/-! ### Point-to-Set Distance and Covering Radius -/

section DistanceAndRadius

variable {X : Type u} {Y : Type v}

/-- Minimum distance from `x : X` to a nonempty finite center set `C : Finset Y` under `d`,
defaulting to `0` when `C` is empty. -/
noncomputable def pointSetDist (d : X → Y → ℝ) (x : X) (C : Finset Y) : ℝ :=
  if h : C.Nonempty then C.inf' h (d x) else 0

lemma pointSetDist_def (d : X → Y → ℝ) (x : X) (C : Finset Y) :
    pointSetDist d x C = if h : C.Nonempty then C.inf' h (d x) else 0 := rfl

@[simp, grind =]
lemma pointSetDist_empty (d : X → Y → ℝ) (x : X) :
    pointSetDist d x ∅ = 0 := by
  simp [pointSetDist_def]

@[simp, grind =]
lemma pointSetDist_singleton (d : X → Y → ℝ) (x : X) (y : Y) :
    pointSetDist d x {y} = d x y := by
  simp [pointSetDist_def]

lemma pointSetDist_of_nonempty (d : X → Y → ℝ) (x : X) {C : Finset Y} (hC : C.Nonempty) :
    pointSetDist d x C = C.inf' hC (d x) := by
  simp [pointSetDist_def, hC]

/-- The point-to-set distance `pointSetDist d x C` is at most `d x y` for any `y ∈ C`. -/
theorem pointSetDist_le_of_mem {d : X → Y → ℝ} {x : X} {C : Finset Y} {y : Y} (hy : y ∈ C) :
    pointSetDist d x C ≤ d x y := by
  rw [pointSetDist_of_nonempty d x ⟨y, hy⟩]
  exact Finset.inf'_le (d x) hy

/-- A lower bound `r ≤ pointSetDist d x C` holds on nonempty `C` iff `r ≤ d x y` for all
`y ∈ C`. -/
theorem le_pointSetDist_iff {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) {r : ℝ} :
    r ≤ pointSetDist d x C ↔ ∀ y ∈ C, r ≤ d x y := by
  rw [pointSetDist_of_nonempty d x hC, Finset.le_inf'_iff]

/-- Strict inequality `pointSetDist d x C < r` holds on nonempty `C` iff some `y ∈ C` satisfies
`d x y < r`. -/
theorem pointSetDist_lt_iff {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) {r : ℝ} :
    pointSetDist d x C < r ↔ ∃ y ∈ C, d x y < r := by
  rw [pointSetDist_of_nonempty d x hC, Finset.inf'_lt_iff]

/-- Any nonempty finite center set `C` contains a center attaining `pointSetDist d x C`. -/
theorem exists_mem_pointSetDist_eq {d : X → Y → ℝ} {x : X} {C : Finset Y} (hC : C.Nonempty) :
    ∃ y ∈ C, pointSetDist d x C = d x y := by
  classical
  induction hC using Finset.Nonempty.cons_induction with
  | singleton y => exact ⟨y, Finset.mem_singleton_self y, pointSetDist_singleton d x y⟩
  | cons y s hy hs ih =>
    rcases ih with ⟨y₀, hy₀, hEq⟩
    rw [pointSetDist_of_nonempty d x (Finset.cons_nonempty hy), Finset.inf'_cons (H := hs),
      ← pointSetDist_of_nonempty d x hs, hEq]
    rcases le_total (d x y) (d x y₀) with hle | hge
    · exact ⟨y, Finset.mem_cons_self y s, inf_of_le_left hle⟩
    · exact ⟨y₀, Finset.mem_cons_of_mem hy₀, inf_of_le_right hge⟩

/-- `pointSetDist` is antitone with respect to enlarging a nonempty finite center set `C₁ ⊆ C₂`.
-/
theorem pointSetDist_antitone {d : X → Y → ℝ} {x : X} {C₁ C₂ : Finset Y}
    (hsub : C₁ ⊆ C₂) (hC₁ : C₁.Nonempty) :
    pointSetDist d x C₂ ≤ pointSetDist d x C₁ := by
  rw [le_pointSetDist_iff hC₁]
  intro y hy
  exact pointSetDist_le_of_mem (hsub hy)

/-- Covering radius of a finite center set `C : Finset Y` over a finite demand set `S : Finset X`
under `d`: `max_{o ∈ S} min_{c ∈ C} d o c` when `S` and `C` are nonempty, and `0` if `S` is
empty. -/
noncomputable def coveringRadius (d : X → Y → ℝ) (S : Finset X) (C : Finset Y) : ℝ :=
  if hS : S.Nonempty then S.sup' hS (fun o ↦ pointSetDist d o C) else 0

lemma coveringRadius_def (d : X → Y → ℝ) (S : Finset X) (C : Finset Y) :
    coveringRadius d S C =
      if hS : S.Nonempty then S.sup' hS (fun o ↦ pointSetDist d o C) else 0 := rfl

@[simp, grind =]
lemma coveringRadius_empty (d : X → Y → ℝ) (C : Finset Y) :
    coveringRadius d ∅ C = 0 := by
  simp [coveringRadius_def]

lemma coveringRadius_of_nonempty (d : X → Y → ℝ) {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) :
    coveringRadius d S C = S.sup' hS (fun o ↦ pointSetDist d o C) := by
  simp [coveringRadius_def, hS]

/-- For every `o ∈ S`, `pointSetDist d o C` is bounded above by `coveringRadius d S C`. -/
theorem pointSetDist_le_coveringRadius {d : X → Y → ℝ} {S : Finset X} {C : Finset Y}
    {o : X} (ho : o ∈ S) :
    pointSetDist d o C ≤ coveringRadius d S C := by
  rw [coveringRadius_of_nonempty d ⟨o, ho⟩]
  exact Finset.le_sup' (fun x ↦ pointSetDist d x C) ho

/-- On nonempty `S`, `coveringRadius d S C ≤ r` holds iff `pointSetDist d o C ≤ r` for all
`o ∈ S`. -/
theorem coveringRadius_le_iff {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    {C : Finset Y} {r : ℝ} :
    coveringRadius d S C ≤ r ↔ ∀ o ∈ S, pointSetDist d o C ≤ r := by
  rw [coveringRadius_of_nonempty d hS, Finset.sup'_le_iff]

/-- On nonempty `S` and `C`, `coveringRadius d S C ≤ r` holds iff every `o ∈ S` lies within
distance `r` of some `c ∈ C`. -/
theorem coveringRadius_le_iff_exists {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    {C : Finset Y} (hC : C.Nonempty) {r : ℝ} :
    coveringRadius d S C ≤ r ↔ ∀ o ∈ S, ∃ c ∈ C, d o c ≤ r := by
  rw [coveringRadius_le_iff hS]
  refine forall₂_congr fun o _ ↦ ?_
  constructor
  · intro ho
    obtain ⟨c, hc, hEq⟩ := exists_mem_pointSetDist_eq (d := d) (x := o) hC
    exact ⟨c, hc, hEq ▸ ho⟩
  · rintro ⟨c, hc, hle⟩
    exact (pointSetDist_le_of_mem hc).trans hle

/-- Any nonempty finite demand set `S` attains `coveringRadius d S C` at some `o ∈ S`. -/
theorem exists_mem_coveringRadius_eq {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) :
    ∃ o ∈ S, coveringRadius d S C = pointSetDist d o C := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton o =>
    refine ⟨o, Finset.mem_singleton_self o, ?_⟩
    simp [coveringRadius_of_nonempty d (Finset.singleton_nonempty o)]
  | cons o s ho hs ih =>
    rcases ih with ⟨o₀, ho₀, hEq⟩
    rw [coveringRadius_of_nonempty d (Finset.cons_nonempty ho), Finset.sup'_cons (H := hs),
      ← coveringRadius_of_nonempty d hs, hEq]
    rcases le_total (pointSetDist d o C) (pointSetDist d o₀ C) with hle | hge
    · exact ⟨o₀, Finset.mem_cons_of_mem ho₀, sup_of_le_right hle⟩
    · exact ⟨o, Finset.mem_cons_self o s, sup_of_le_left hge⟩

/-- `coveringRadius` is antitone with respect to enlarging a nonempty finite center set `C₁ ⊆ C₂`.
-/
theorem coveringRadius_antitone {d : X → Y → ℝ} (S : Finset X) {C₁ C₂ : Finset Y}
    (hsub : C₁ ⊆ C₂) (hC₁ : C₁.Nonempty) :
    coveringRadius d S C₂ ≤ coveringRadius d S C₁ := by
  by_cases hS : S.Nonempty
  · rw [coveringRadius_le_iff hS]
    intro o ho
    exact (pointSetDist_antitone hsub hC₁).trans (pointSetDist_le_coveringRadius ho)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end DistanceAndRadius

/-! ### Greedy Farthest-Point Selection and Projected Covering Bound -/

section GreedySequence

variable {X : Type u} {Y : Type v}

/-- A choice of a point `o ∈ S` maximizing `pointSetDist d o C` over a nonempty demand set
`S : Finset X`. -/
noncomputable def farthestPointStep (d : X → Y → ℝ) {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) : X :=
  (exists_mem_coveringRadius_eq (d := d) hS C).choose

/-- Every greedy selection `farthestPointStep d hS C` belongs to the demand set `S`. -/
theorem farthestPointStep_mem {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) : farthestPointStep d hS C ∈ S :=
  (exists_mem_coveringRadius_eq (d := d) hS C).choose_spec.1

/-- `farthestPointStep d hS C` attains the covering radius `coveringRadius d S C`. -/
theorem pointSetDist_farthestPointStep_eq {d : X → Y → ℝ} {S : Finset X} (hS : S.Nonempty)
    (C : Finset Y) :
    pointSetDist d (farthestPointStep d hS C) C = coveringRadius d S C :=
  (exists_mem_coveringRadius_eq (d := d) hS C).choose_spec.2.symm

/-- Recursive state `(o_n, C_{n+1})` for greedy farthest-point clustering, where `o_0 = s₀`,
`C_1 = {π s₀}`, `o_{n+1} = farthestPointStep d hS C_{n+1}`, and
`C_{n+2} = insert (π o_{n+1}) C_{n+1}`. -/
noncomputable def farthestPointState (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) : ℕ → X × Finset Y
  | 0 => (s₀, {π s₀})
  | n + 1 => by
    classical
    let prev := farthestPointState d π hS s₀ n
    let next := farthestPointStep d hS prev.2
    exact (next, insert (π next) prev.2)

/-- The `n`-th demand point selected by greedy farthest-point clustering (`o_0 = s₀`). -/
noncomputable def farthestPointSeq (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) (n : ℕ) : X :=
  (farthestPointState d π hS s₀ n).1

/-- The cumulative finite set of projected centers after `k` greedy selections
`{π (o_0), ..., π (o_{k-1})}` (empty for `k = 0`). -/
noncomputable def farthestPointCenters (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) : ℕ → Finset Y
  | 0 => ∅
  | k + 1 => (farthestPointState d π hS s₀ k).2

lemma farthestPointSeq_zero (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) :
    farthestPointSeq d π hS s₀ 0 = s₀ := rfl

lemma farthestPointSeq_succ (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) (n : ℕ) :
    farthestPointSeq d π hS s₀ (n + 1) =
      farthestPointStep d hS (farthestPointCenters d π hS s₀ (n + 1)) := rfl

@[simp, grind =]
lemma farthestPointCenters_zero (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) :
    farthestPointCenters d π hS s₀ 0 = ∅ := rfl

lemma farthestPointCenters_one (d : X → Y → ℝ) (π : X → Y) {S : Finset X} (hS : S.Nonempty)
    (s₀ : X) :
    farthestPointCenters d π hS s₀ 1 = {π s₀} := rfl

lemma farthestPointCenters_succ_succ [DecidableEq Y] (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) (n : ℕ) :
    farthestPointCenters d π hS s₀ (n + 2) =
      insert (π (farthestPointSeq d π hS s₀ (n + 1)))
        (farthestPointCenters d π hS s₀ (n + 1)) := by
  ext y
  dsimp only [farthestPointCenters, farthestPointSeq, farthestPointState]
  simp only [Finset.mem_insert]

/-- When `s₀ ∈ S`, every point in `farthestPointSeq d π hS s₀` belongs to `S`. -/
theorem farthestPointSeq_mem {d : X → Y → ℝ} {π : X → Y} {S : Finset X} (hS : S.Nonempty)
    {s₀ : X} (hs₀ : s₀ ∈ S) :
    ∀ n : ℕ, farthestPointSeq d π hS s₀ n ∈ S
  | 0 => hs₀
  | n + 1 => by
    rw [farthestPointSeq_succ]
    exact farthestPointStep_mem hS _

/-- Every projected point `π (o_i)` with `i < k` belongs to `farthestPointCenters d π hS s₀ k`.
-/
theorem mem_farthestPointCenters_of_lt {d : X → Y → ℝ} {π : X → Y} {S : Finset X}
    (hS : S.Nonempty) {s₀ : X} :
    ∀ {k i : ℕ}, i < k → π (farthestPointSeq d π hS s₀ i) ∈ farthestPointCenters d π hS s₀ k
  | 0, _, hik => (Nat.not_lt_zero _ hik).elim
  | 1, i, hik => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hik
    subst hi0
    simp [farthestPointCenters_one, farthestPointSeq_zero]
  | n + 2, i, hik => by
    classical
    rw [farthestPointCenters_succ_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
    · exact Finset.mem_insert_of_mem (mem_farthestPointCenters_of_lt hS hlt)
    · exact Finset.mem_insert_self _ _

/-- `farthestPointCenters d π hS s₀ k` is nonempty whenever `1 ≤ k`. -/
theorem farthestPointCenters_nonempty (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) {k : ℕ} (hk : 1 ≤ k) :
    (farthestPointCenters d π hS s₀ k).Nonempty :=
  ⟨π (farthestPointSeq d π hS s₀ 0), mem_farthestPointCenters_of_lt hS hk⟩

/-- `farthestPointCenters d π hS s₀ k` contains at most `k` centers. -/
theorem farthestPointCenters_card_le (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) :
    ∀ k : ℕ, (farthestPointCenters d π hS s₀ k).card ≤ k
  | 0 => by simp
  | 1 => by simp [farthestPointCenters_one]
  | n + 2 => by
    classical
    rw [farthestPointCenters_succ_succ]
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ (farthestPointCenters_card_le d π hS s₀ (n + 1))

/-- `farthestPointCenters d π hS s₀` is monotone in the iteration count `k`. -/
theorem farthestPointCenters_mono (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) :
    ∀ {m k : ℕ}, m ≤ k →
      farthestPointCenters d π hS s₀ m ⊆ farthestPointCenters d π hS s₀ k
  | 0, _, _ => by simp
  | m + 1, 0, hmk => by omega
  | m + 1, k + 1, hmk => by
    induction k with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0
      exact Finset.Subset.rfl
    | succ k ih =>
      rcases Nat.le_succ_iff.mp (Nat.le_of_succ_le_succ hmk) with hle | heq
      · classical
        have hsub : farthestPointCenters d π hS s₀ (k + 1) ⊆
            farthestPointCenters d π hS s₀ (k + 2) := by
          rw [farthestPointCenters_succ_succ]
          exact Finset.subset_insert _ _
        exact (ih (Nat.succ_le_succ hle)).trans hsub
      · subst heq
        exact Finset.Subset.rfl

/-- Covering radius along `farthestPointCenters d π hS s₀` is antitone for `1 ≤ m ≤ k`. -/
theorem farthestPointRadius_antitone (d : X → Y → ℝ) (π : X → Y) {S : Finset X}
    (hS : S.Nonempty) (s₀ : X) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤
      coveringRadius d S (farthestPointCenters d π hS s₀ m) :=
  coveringRadius_antitone S (farthestPointCenters_mono d π hS s₀ hmk)
    (farthestPointCenters_nonempty d π hS s₀ hm)

/-- **Projected Farthest-Point Pigeonhole Theorem**: Let `S : Finset X` be nonempty and let
`C_opt : Finset Y` be a nonempty center set of cardinality at most `k` achieving covering radius
at most `r_opt` over `S`. Suppose any two points `o, o' ∈ S` covered within `r_opt` by a common
center `c ∈ C_opt` satisfy the projected bound `d o' (π o) ≤ B`. Then the `k`-center greedy
output `farthestPointCenters d π hS s₀ k` achieves covering radius at most `B` on `S`. -/
theorem coveringRadius_farthestPointCenters_le {d : X → Y → ℝ} {π : X → Y}
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} (hs₀ : s₀ ∈ S) {k : ℕ}
    {C_opt : Finset Y} (hCopt_ne : C_opt.Nonempty) (hCopt_card : C_opt.card ≤ k)
    {r_opt B : ℝ} (hr_opt : coveringRadius d S C_opt ≤ r_opt)
    (hbridge : ∀ ⦃c : Y⦄, c ∈ C_opt → ∀ ⦃o o' : X⦄, o ∈ S → o' ∈ S →
      d o c ≤ r_opt → d o' c ≤ r_opt → d o' (π o) ≤ B) :
    coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤ B := by
  have hcov : ∀ o ∈ S, ∃ c ∈ C_opt, d o c ≤ r_opt :=
    (coveringRadius_le_iff_exists hS hCopt_ne).mp hr_opt
  choose cOf hcOf_mem hcOf_dist using hcov
  let seq : Fin (k + 1) → X := fun i ↦ farthestPointSeq d π hS s₀ i.1
  have hseq_mem : ∀ i : Fin (k + 1), seq i ∈ S := fun i ↦ farthestPointSeq_mem hS hs₀ i.1
  let assign : Fin (k + 1) → ↥C_opt := fun i ↦ ⟨cOf (seq i) (hseq_mem i), hcOf_mem _ _⟩
  have hcard_lt : Fintype.card ↥C_opt < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le hCopt_card
  obtain ⟨i, j, hij_ne, hassign⟩ := Fintype.exists_ne_map_eq_of_card_lt assign hcard_lt
  have hassign_val : cOf (seq i) (hseq_mem i) = cOf (seq j) (hseq_mem j) :=
    congrArg Subtype.val hassign
  wlog hij_lt : i < j generalizing i j
  · exact this j i hij_ne.symm hassign.symm hassign_val.symm
      (lt_of_le_of_ne (not_lt.mp hij_lt) hij_ne.symm)
  have hj_pos : 1 ≤ j.1 := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt hij_lt)
  have hstep_le : coveringRadius d S (farthestPointCenters d π hS s₀ k) ≤
      coveringRadius d S (farthestPointCenters d π hS s₀ j.1) := by
    have hj_le_k : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    exact farthestPointRadius_antitone d π hS s₀ hj_pos hj_le_k
  have hj_succ : seq j =
      farthestPointStep d hS (farthestPointCenters d π hS s₀ j.1) := by
    have hj_eq : j.1 = (j.1 - 1) + 1 := by omega
    dsimp only [seq]
    rw [hj_eq, farthestPointSeq_succ]
  have hrad_eq :
      coveringRadius d S (farthestPointCenters d π hS s₀ j.1) =
        pointSetDist d (seq j) (farthestPointCenters d π hS s₀ j.1) := by
    rw [hj_succ, pointSetDist_farthestPointStep_eq]
  have hpi_mem : π (seq i) ∈ farthestPointCenters d π hS s₀ j.1 :=
    mem_farthestPointCenters_of_lt hS hij_lt
  have hdist_le :
      pointSetDist d (seq j) (farthestPointCenters d π hS s₀ j.1) ≤ d (seq j) (π (seq i)) :=
    pointSetDist_le_of_mem hpi_mem
  have hpair : d (seq j) (π (seq i)) ≤ B := by
    refine hbridge (hcOf_mem _ _) (hseq_mem i) (hseq_mem j)
      (hcOf_dist (seq i) (hseq_mem i)) ?_
    rw [hassign_val]
    exact hcOf_dist (seq j) (hseq_mem j)
  exact hstep_le.trans (hrad_eq ▸ hdist_le.trans hpair)

/-- **Gonzalez's (1985) Metric $k$-Center $2$-Approximation**: On any pseudo-metric space `X`,
if `C_opt : Finset X` is nonempty of size at most `k` and covers `S` with radius at most `r_opt`,
then the `k`-center greedy farthest-point set `farthestPointCenters dist id hS s₀ k` achieves
covering radius at most `2 * r_opt`. -/
theorem coveringRadius_farthestPoint_le_two_mul [PseudoMetricSpace X]
    {S : Finset X} (hS : S.Nonempty) {s₀ : X} (hs₀ : s₀ ∈ S) {k : ℕ}
    {C_opt : Finset X} (hCopt_ne : C_opt.Nonempty) (hCopt_card : C_opt.card ≤ k)
    {r_opt : ℝ} (hr_opt : coveringRadius dist S C_opt ≤ r_opt) :
    coveringRadius dist S (farthestPointCenters dist id hS s₀ k) ≤ 2 * r_opt := by
  refine coveringRadius_farthestPointCenters_le hS hs₀ hCopt_ne hCopt_card hr_opt ?_
  intro c _ o o' _ _ hoc ho'c
  calc
    dist o' o ≤ dist o' c + dist c o := dist_triangle o' c o
    _ = dist o' c + dist o c := by rw [dist_comm c o]
    _ ≤ r_opt + r_opt := add_le_add ho'c hoc
    _ = 2 * r_opt := by ring

end GreedySequence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Sharpness

/-- A `Fin 3` metric distance witness on three points (`dist 0 1 = 1`, `dist 1 2 = 1`,
`dist 0 2 = 2`) where Gonzalez's $2$-approximation is exact (`r_greedy = 2 * r_opt = 2`) for
`k = 1` with `C_opt = {1}` (`r_opt = 1`), and budget `k = 1` cannot match `C_opt = {0, 1, 2}`
(`r_opt = 0`). -/
def finThreeFarthestWitnessDist (x y : Fin 3) : ℝ :=
  if x = y then 0
  else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 2
  else 1

/-- Sharpness witness showing Gonzalez's factor-`2` bound is attained with equality (`2 = 2 * 1`)
on `finThreeFarthestWitnessDist` for `k = 1` and `Copt = {1}`. -/
theorem finThree_two_approx_sharp :
    let S : Finset (Fin 3) := Finset.univ
    let hS : S.Nonempty := Finset.univ_nonempty
    let Copt : Finset (Fin 3) := {1}
    Copt.Nonempty ∧ Copt.card ≤ 1 ∧
      coveringRadius finThreeFarthestWitnessDist S Copt = 1 ∧
      coveringRadius finThreeFarthestWitnessDist S
        (farthestPointCenters finThreeFarthestWitnessDist id hS 0 1) = 2 := by
  classical
  dsimp only
  have hcov1 : coveringRadius finThreeFarthestWitnessDist Finset.univ ({1} : Finset (Fin 3)) =
      1 := by
    apply le_antisymm
    · rw [coveringRadius_le_iff Finset.univ_nonempty]
      intro o _
      rw [pointSetDist_singleton]
      fin_cases o <;> norm_num [finThreeFarthestWitnessDist]
    · refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
        (S := Finset.univ) (C := {1}) (Finset.mem_univ (0 : Fin 3)))
      rw [pointSetDist_singleton]
      norm_num [finThreeFarthestWitnessDist]
  have hcov2 : coveringRadius finThreeFarthestWitnessDist Finset.univ
      (farthestPointCenters finThreeFarthestWitnessDist id Finset.univ_nonempty 0 1) = 2 := by
    rw [farthestPointCenters_one]
    apply le_antisymm
    · rw [coveringRadius_le_iff Finset.univ_nonempty]
      intro o _
      rw [pointSetDist_singleton]
      fin_cases o <;> norm_num [finThreeFarthestWitnessDist]
    · refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
        (S := Finset.univ) (C := {0}) (Finset.mem_univ (2 : Fin 3)))
      rw [pointSetDist_singleton]
      norm_num [finThreeFarthestWitnessDist]
  exact ⟨⟨1, by simp⟩, by simp, hcov1, hcov2⟩

/-- Budget-sharpness witness showing `1` center cannot achieve covering radius `< 1` on
`finThreeFarthestWitnessDist`, whereas `3` centers (`Copt = {0, 1, 2}`) achieve `0`. -/
theorem finThree_insufficient_budget_sharpness :
    let S : Finset (Fin 3) := Finset.univ
    let Copt : Finset (Fin 3) := {0, 1, 2}
    coveringRadius finThreeFarthestWitnessDist S Copt = 0 ∧
      ∀ C : Finset (Fin 3), C.Nonempty → C.card ≤ 1 →
        1 ≤ coveringRadius finThreeFarthestWitnessDist S C := by
  classical
  dsimp only
  refine ⟨le_antisymm ?_ ?_, fun C hCe hC ↦ ?_⟩
  · rw [coveringRadius_le_iff_exists Finset.univ_nonempty ⟨0, by simp⟩]
    intro o _
    refine ⟨o, ?_, by simp [finThreeFarthestWitnessDist]⟩
    fin_cases o <;> simp
  · refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
      (S := Finset.univ) (C := {0, 1, 2}) (Finset.mem_univ (0 : Fin 3)))
    rw [le_pointSetDist_iff ⟨0, by simp⟩]
    intro y _
    fin_cases y <;> norm_num [finThreeFarthestWitnessDist]
  · obtain ⟨c, hc⟩ := hCe
    have hCeq : C = {c} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ Finset.card_le_one.mp hC x hx c hc, fun hx ↦ hx ▸ hc⟩
    have hex : ∃ o : Fin 3, o ≠ c := by
      fin_cases c
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    obtain ⟨o, ho⟩ := hex
    refine le_trans ?_ (pointSetDist_le_coveringRadius (d := finThreeFarthestWitnessDist)
      (S := Finset.univ) (C := C) (Finset.mem_univ o))
    rw [hCeq, pointSetDist_singleton]
    fin_cases o <;> fin_cases c <;> simp_all [finThreeFarthestWitnessDist]

end Sharpness

end Optimization
