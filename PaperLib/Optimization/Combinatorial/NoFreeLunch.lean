module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# No Free Lunch Theorems for Finite Black-Box Optimization

This module formalizes deterministic non-repeating black-box optimization algorithms on finite
search spaces and establishes both the classic No Free Lunch theorem (Schumacher–Vose–Whitley,
2001) and its exact converse characterization via permutation closure (Igel–Toussaint, 2004,
Theorem 2):

* **Deterministic non-repeating black-box algorithms and traces**: `Optimization.BlackBoxAlg`
  models an adaptive query rule `next : List (Ω × Y) → Ω` that never repeats a previously queried
  point while fewer than `|Ω|` points have been evaluated, together with the execution trace
  `Optimization.blackBoxTrace`, the observed value sequence `Optimization.blackBoxValueTrace`, and
  static enumeration algorithms `Optimization.BlackBoxAlg.ofEquiv`.
* **Permutation-closed function families and equal performance distributions**:
  `Optimization.IsPermClosedFamily` records invariance of a finite objective family
  `F : Finset (Ω → Y)` under right composition with `Equiv.Perm Ω`, while
  `Optimization.EqualPerfDist` requires every performance measure `perf : List Y → ℝ` to have the
  same sum over `F` for algorithms `a` and `b` after `k` queries.
  `Optimization.equalPerfDist_iff_card_filter_eq` characterizes `EqualPerfDist` by fiber-cardinality
  equality across all value sequences `y : List Y`.
* **No Free Lunch equivalence (`Optimization.noFreeLunch_iff`)**: for any finite search space `Ω`,
  arbitrary codomain `Y`, and finite objective family `F : Finset (Ω → Y)`, `F` is closed under
  permutations of `Ω` if and only if every pair of non-repeating black-box algorithms has identical
  performance distributions over `F` for all query budgets `k ≤ Fintype.card Ω`.
* **Non-vacuity and sharpness witnesses on `Fin 3 → Bool`**:
  `Optimization.exists_isPermClosedFamily_equalPerfDist_fin_three` exhibits a proper nontrivial
  permutation-closed family with distinct algorithms satisfying `EqualPerfDist`, and
  `Optimization.exists_not_isPermClosedFamily_not_equalPerfDist_fin_three` exhibits a proper
  nontrivial non-permutation-closed family with explicit separating algorithms and performance
  measure.

## Main declarations

* `Optimization.BlackBoxAlg`, `Optimization.BlackBoxAlg.ofEquiv`.
* `Optimization.blackBoxTrace`, `Optimization.blackBoxTrace_zero`,
  `Optimization.blackBoxTrace_succ`, `Optimization.blackBoxTrace_length`,
  `Optimization.blackBoxTrace_fst_nodup`, `Optimization.blackBoxTrace_ofEquiv`.
* `Optimization.blackBoxValueTrace`, `Optimization.blackBoxValueTrace_def`,
  `Optimization.blackBoxValueTrace_apply`, `Optimization.blackBoxValueTrace_length`,
  `Optimization.blackBoxValueTrace_ofEquiv`.
* `Optimization.IsPermClosedFamily`, `Optimization.isPermClosedFamily_def`,
  `Optimization.isPermClosedFamily_iff`, `Optimization.IsPermClosedFamily.comp_perm`,
  `Optimization.isPermClosedFamily_empty`, `Optimization.isPermClosedFamily_univ`.
* `Optimization.EqualPerfDist`, `Optimization.equalPerfDist_def`,
  `Optimization.equalPerfDist_iff`, `Optimization.EqualPerfDist.sum_eq`,
  `Optimization.EqualPerfDist.refl`, `Optimization.EqualPerfDist.symm`,
  `Optimization.EqualPerfDist.trans`, `Optimization.equalPerfDist_zero`,
  `Optimization.equalPerfDist_iff_card_filter_eq`.
* `Optimization.noFreeLunch_of_isPermClosedFamily`,
  `Optimization.isPermClosedFamily_of_equalPerfDist`, `Optimization.noFreeLunch_iff`.
* `Optimization.exists_isPermClosedFamily_equalPerfDist_fin_three`,
  `Optimization.exists_not_isPermClosedFamily_not_equalPerfDist_fin_three`.
-/

public section

open scoped BigOperators

namespace Optimization

universe u v

/-! ### 1. Deterministic non-repeating black-box algorithms and traces -/

section BlackBox

/-- A deterministic non-repeating black-box optimization algorithm on a finite search space `Ω`
with objective codomain `Y`. Given any duplicate-free query history of length strictly less than
`Fintype.card Ω`, `next` returns an element of `Ω` not yet visited. -/
@[ext]
structure BlackBoxAlg (Ω : Type u) (Y : Type v) [Fintype Ω] where
  /-- Next-query decision rule taking a history of `(point, value)` pairs to a point in `Ω`. -/
  next : List (Ω × Y) → Ω
  /-- Non-repetition invariant: whenever the visited points in `hist` are duplicate-free and fewer
  than `Fintype.card Ω` queries have been made, `next hist` has not yet been queried. -/
  nodup : ∀ hist : List (Ω × Y), (hist.map Prod.fst).Nodup →
    hist.length < Fintype.card Ω → next hist ∉ hist.map Prod.fst

/-- The `k`-step evaluation trace of a black-box algorithm `a` on objective function `f : Ω → Y`,
recording the sequence of `(query, value)` pairs in chronological order. -/
@[expose]
def blackBoxTrace {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y) (f : Ω → Y) :
    ℕ → List (Ω × Y)
  | 0 => []
  | k + 1 =>
    let tr := blackBoxTrace a f k
    let x := a.next tr
    tr ++ [(x, f x)]

/-- After `0` queries, `blackBoxTrace` is empty. -/
@[simp, grind =]
theorem blackBoxTrace_zero {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) :
    blackBoxTrace a f 0 = [] :=
  rfl

/-- Appending the `(k + 1)`-st query and observed objective value to `blackBoxTrace`. -/
@[simp, grind =]
theorem blackBoxTrace_succ {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) (k : ℕ) :
    blackBoxTrace a f (k + 1) =
      blackBoxTrace a f k ++ [(a.next (blackBoxTrace a f k), f (a.next (blackBoxTrace a f k)))] :=
  rfl

/-- The `k`-step trace of `a` on `f` has exact length `k`. -/
@[simp]
theorem blackBoxTrace_length {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) (k : ℕ) :
    (blackBoxTrace a f k).length = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- For any query budget `k ≤ Fintype.card Ω`, the queried points in `blackBoxTrace a f k` are
pairwise distinct. -/
theorem blackBoxTrace_fst_nodup {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) {k : ℕ} (hk : k ≤ Fintype.card Ω) :
    ((blackBoxTrace a f k).map Prod.fst).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ Fintype.card Ω := Nat.le_of_succ_le hk
    have hnodup : ((blackBoxTrace a f k).map Prod.fst).Nodup := ih hk'
    have hlen : (blackBoxTrace a f k).length < Fintype.card Ω := by
      rw [blackBoxTrace_length]
      exact hk
    have hnot : a.next (blackBoxTrace a f k) ∉ (blackBoxTrace a f k).map Prod.fst :=
      a.nodup (blackBoxTrace a f k) hnodup hlen
    rw [blackBoxTrace_succ, List.map_append, List.map_cons, List.map_nil, List.nodup_append']
    refine ⟨hnodup, List.nodup_singleton _, ?_⟩
    intro x hx hmem
    rw [List.mem_singleton] at hmem
    dsimp only at hmem
    rw [hmem] at hx
    exact hnot hx

/-- Every `(x, y)` pair appearing in `blackBoxTrace a f k` satisfies `y = f x`. -/
theorem blackBoxTrace_mem_snd_eq {Ω : Type u} {Y : Type v} [Fintype Ω] {a : BlackBoxAlg Ω Y}
    {f : Ω → Y} {k : ℕ} {p : Ω × Y} (hp : p ∈ blackBoxTrace a f k) :
    p.2 = f p.1 := by
  induction k with
  | zero => simp at hp
  | succ k ih =>
    rw [blackBoxTrace_succ, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact ih hp
    · rfl

/-- The observed objective value sequence of length `k` produced by running `a` on `f`. -/
@[expose]
def blackBoxValueTrace {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) (k : ℕ) : List Y :=
  (blackBoxTrace a f k).map Prod.snd

/-- Unapplied defining identity for `blackBoxValueTrace`. -/
theorem blackBoxValueTrace_def {Ω : Type u} {Y : Type v} [Fintype Ω] :
    (blackBoxValueTrace : BlackBoxAlg Ω Y → (Ω → Y) → ℕ → List Y) =
      fun a f k ↦ (blackBoxTrace a f k).map Prod.snd :=
  rfl

/-- Evaluation formula expressing `blackBoxValueTrace` as the `Prod.snd` projection of
`blackBoxTrace`. -/
theorem blackBoxValueTrace_apply {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) (k : ℕ) :
    blackBoxValueTrace a f k = (blackBoxTrace a f k).map Prod.snd :=
  rfl

/-- After `0` queries, `blackBoxValueTrace` is empty. -/
@[simp, grind =]
theorem blackBoxValueTrace_zero {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) :
    blackBoxValueTrace a f 0 = [] :=
  rfl

/-- Appending the `(k + 1)`-st observed objective value to `blackBoxValueTrace`. -/
@[simp, grind =]
theorem blackBoxValueTrace_succ {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) (k : ℕ) :
    blackBoxValueTrace a f (k + 1) =
      blackBoxValueTrace a f k ++ [f (a.next (blackBoxTrace a f k))] := by
  simp [blackBoxValueTrace_apply]

/-- The observed value trace after `k` queries has exact length `k`. -/
@[simp]
theorem blackBoxValueTrace_length {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y)
    (f : Ω → Y) (k : ℕ) :
    (blackBoxValueTrace a f k).length = k := by
  simp [blackBoxValueTrace_apply]

/-- Static (non-adaptive) black-box optimization algorithm induced by an enumeration
`e : Fin (Fintype.card Ω) ≃ Ω`: at each step it queries the first index `i` in the enumeration
whose point `e i` does not yet appear in the visited history. -/
noncomputable def BlackBoxAlg.ofEquiv {Ω : Type u} {Y : Type v} [Fintype Ω] [Nonempty Ω]
    (e : Fin (Fintype.card Ω) ≃ Ω) : BlackBoxAlg Ω Y where
  next hist := by
    classical
    let S : Finset (Fin (Fintype.card Ω)) :=
      Finset.univ.filter fun i ↦ e i ∉ hist.map Prod.fst
    exact if hS : S.Nonempty then e (S.min' hS) else e ⟨0, Fintype.card_pos⟩
  nodup hist _ hlen := by
    classical
    let S : Finset (Fin (Fintype.card Ω)) :=
      Finset.univ.filter fun i ↦ e i ∉ hist.map Prod.fst
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ i : Fin (Fintype.card Ω), e i ∈ hist.map Prod.fst := by
        intro i
        by_contra hnot
        have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
        rw [hempty] at hi
        exact Finset.notMem_empty i hi
      have hsub : Finset.univ.image e ⊆ (hist.map Prod.fst).toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact List.mem_toFinset.mpr (hall i)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ,
        Fintype.card_fin] at hcard
      have hlen' : (hist.map Prod.fst).toFinset.card ≤ hist.length := by
        simpa [List.length_map] using (hist.map Prod.fst).toFinset_card_le
      omega
    dsimp only
    split_ifs with hS'
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hS')).2
    · exact False.elim (hS' hS)

private lemma map_finRange_succ {α : Type*} (k : ℕ) (g : Fin (k + 1) → α) :
    (List.finRange (k + 1)).map g =
      ((List.finRange k).map fun j ↦ g j.castSucc) ++ [g (Fin.last k)] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  by_cases hi : i < k
  · simp [List.getElem_append_left, hi]
  · have hik : i = k := by
      simp only [List.length_map, List.length_finRange] at hi₁
      omega
    subst hik
    simp [Fin.last]

/-- Along `BlackBoxAlg.ofEquiv e`, the `k`-step trace (for `k ≤ Fintype.card Ω`) visits
`e 0, e 1, …, e (k - 1)` in order. -/
theorem blackBoxTrace_ofEquiv {Ω : Type u} {Y : Type v} [Fintype Ω] [Nonempty Ω]
    (e : Fin (Fintype.card Ω) ≃ Ω) (f : Ω → Y) (k : ℕ) (hk : k ≤ Fintype.card Ω) :
    blackBoxTrace (BlackBoxAlg.ofEquiv e) f k =
      (List.finRange k).map fun j ↦
        let x := e ⟨j.1, lt_of_lt_of_le j.2 hk⟩
        (x, f x) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ Fintype.card Ω := Nat.le_of_succ_le hk
    have htr : blackBoxTrace (BlackBoxAlg.ofEquiv e) f k =
        (List.finRange k).map fun j ↦
          let x := e ⟨j.1, lt_of_lt_of_le j.2 hk'⟩
          (x, f x) :=
      ih hk'
    have hfst : (blackBoxTrace (BlackBoxAlg.ofEquiv e) f k).map Prod.fst =
        (List.finRange k).map fun j ↦ e ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ := by
      rw [htr, List.map_map]
      rfl
    let S : Finset (Fin (Fintype.card Ω)) :=
      Finset.univ.filter fun i ↦
        e i ∉ (blackBoxTrace (BlackBoxAlg.ofEquiv e) f k).map Prod.fst
    let ik : Fin (Fintype.card Ω) := ⟨k, hk⟩
    have hik : ik ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ik, ?_⟩
      rw [hfst, List.mem_map]
      rintro ⟨j, _, hj⟩
      have hval : j.1 = k := by
        simpa [ik] using congrArg Fin.val (e.injective hj)
      omega
    have hS : S.Nonempty := ⟨ik, hik⟩
    have hmin : S.min' hS = ik := by
      refine le_antisymm (Finset.min'_le S ik hik) ?_
      refine Finset.le_min' S hS ik fun i hi ↦ ?_
      have hnot := (Finset.mem_filter.mp hi).2
      rw [hfst, List.mem_map] at hnot
      by_contra hlt
      rw [not_le, Fin.lt_def] at hlt
      exact hnot ⟨⟨i.1, hlt⟩, List.mem_finRange _, rfl⟩
    have hnext : (BlackBoxAlg.ofEquiv e).next (blackBoxTrace (BlackBoxAlg.ofEquiv e) f k) =
        e ik := by
      dsimp only [BlackBoxAlg.ofEquiv]
      split_ifs with hS'
      · have hmin' : S.min' hS' = ik := by
          convert hmin
        exact congrArg e hmin'
      · exact False.elim (hS' hS)
    rw [blackBoxTrace_succ, hnext, htr, map_finRange_succ]
    rfl

/-- Value trace produced by `BlackBoxAlg.ofEquiv e` in `k ≤ Fintype.card Ω` steps. -/
theorem blackBoxValueTrace_ofEquiv {Ω : Type u} {Y : Type v} [Fintype Ω] [Nonempty Ω]
    (e : Fin (Fintype.card Ω) ≃ Ω) (f : Ω → Y) (k : ℕ) (hk : k ≤ Fintype.card Ω) :
    blackBoxValueTrace (BlackBoxAlg.ofEquiv e) f k =
      (List.finRange k).map fun j ↦ f (e ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  rw [blackBoxValueTrace_apply, blackBoxTrace_ofEquiv e f k hk, List.map_map]
  rfl

end BlackBox

/-! ### 2. Permutation-closed families and equal performance distributions -/

section Predicates

/-- A finite family `F` of objective functions `Ω → Y` is closed under permutations of the
search space `Ω` if `f ∘ σ ∈ F` whenever `f ∈ F` and `σ : Equiv.Perm Ω`. -/
def IsPermClosedFamily {Ω : Type u} {Y : Type v} (F : Finset (Ω → Y)) : Prop :=
  ∀ f ∈ F, ∀ σ : Equiv.Perm Ω, f ∘ ⇑σ ∈ F

/-- Defining equality for `IsPermClosedFamily`. -/
theorem isPermClosedFamily_def {Ω : Type u} {Y : Type v} (F : Finset (Ω → Y)) :
    IsPermClosedFamily F = (∀ f ∈ F, ∀ σ : Equiv.Perm Ω, f ∘ ⇑σ ∈ F) :=
  propext Iff.rfl

/-- Characterization of `IsPermClosedFamily`. -/
theorem isPermClosedFamily_iff {Ω : Type u} {Y : Type v} {F : Finset (Ω → Y)} :
    IsPermClosedFamily F ↔ ∀ f ∈ F, ∀ σ : Equiv.Perm Ω, f ∘ ⇑σ ∈ F :=
  Iff.rfl

/-- Closure of `IsPermClosedFamily` under right composition with a permutation `σ`. -/
theorem IsPermClosedFamily.comp_perm {Ω : Type u} {Y : Type v} {F : Finset (Ω → Y)}
    (hF : IsPermClosedFamily F) {f : Ω → Y} (hf : f ∈ F) (σ : Equiv.Perm Ω) :
    f ∘ ⇑σ ∈ F :=
  hF f hf σ

/-- The empty function family is permutation-closed. -/
theorem isPermClosedFamily_empty {Ω : Type u} {Y : Type v} :
    IsPermClosedFamily (∅ : Finset (Ω → Y)) := by
  intro f hf
  exact False.elim (Finset.notMem_empty f hf)

/-- The full function space `Finset.univ` is permutation-closed. -/
theorem isPermClosedFamily_univ {Ω : Type u} {Y : Type v} [Fintype (Ω → Y)] :
    IsPermClosedFamily (Finset.univ : Finset (Ω → Y)) := by
  intro _ _ _
  exact Finset.mem_univ _

/-- Two black-box algorithms `a` and `b` have equal performance distributions over a finite
function family `F` after `k` queries if every performance measure `perf : List Y → ℝ` yields the
same total score across `F`. -/
def EqualPerfDist {Ω : Type u} {Y : Type v} [Fintype Ω] (F : Finset (Ω → Y))
    (a b : BlackBoxAlg Ω Y) (k : ℕ) : Prop :=
  ∀ perf : List Y → ℝ,
    ∑ f ∈ F, perf (blackBoxValueTrace a f k) = ∑ f ∈ F, perf (blackBoxValueTrace b f k)

/-- Defining equality for `EqualPerfDist`. -/
theorem equalPerfDist_def {Ω : Type u} {Y : Type v} [Fintype Ω] (F : Finset (Ω → Y))
    (a b : BlackBoxAlg Ω Y) (k : ℕ) :
    EqualPerfDist F a b k =
      (∀ perf : List Y → ℝ,
        ∑ f ∈ F, perf (blackBoxValueTrace a f k) = ∑ f ∈ F, perf (blackBoxValueTrace b f k)) :=
  propext Iff.rfl

/-- Characterization of `EqualPerfDist`. -/
theorem equalPerfDist_iff {Ω : Type u} {Y : Type v} [Fintype Ω] {F : Finset (Ω → Y)}
    {a b : BlackBoxAlg Ω Y} {k : ℕ} :
    EqualPerfDist F a b k ↔
      ∀ perf : List Y → ℝ,
        ∑ f ∈ F, perf (blackBoxValueTrace a f k) = ∑ f ∈ F, perf (blackBoxValueTrace b f k) :=
  Iff.rfl

/-- Applying `EqualPerfDist` to a specific performance measure `perf`. -/
theorem EqualPerfDist.sum_eq {Ω : Type u} {Y : Type v} [Fintype Ω] {F : Finset (Ω → Y)}
    {a b : BlackBoxAlg Ω Y} {k : ℕ} (h : EqualPerfDist F a b k) (perf : List Y → ℝ) :
    ∑ f ∈ F, perf (blackBoxValueTrace a f k) = ∑ f ∈ F, perf (blackBoxValueTrace b f k) :=
  h perf

/-- `EqualPerfDist` is reflexive in the algorithm argument. -/
theorem EqualPerfDist.refl {Ω : Type u} {Y : Type v} [Fintype Ω] (F : Finset (Ω → Y))
    (a : BlackBoxAlg Ω Y) (k : ℕ) :
    EqualPerfDist F a a k := fun _ ↦ rfl

/-- `EqualPerfDist` is symmetric in the two algorithms. -/
theorem EqualPerfDist.symm {Ω : Type u} {Y : Type v} [Fintype Ω] {F : Finset (Ω → Y)}
    {a b : BlackBoxAlg Ω Y} {k : ℕ} (h : EqualPerfDist F a b k) :
    EqualPerfDist F b a k := fun perf ↦ (h perf).symm

/-- `EqualPerfDist` is transitive across algorithms. -/
theorem EqualPerfDist.trans {Ω : Type u} {Y : Type v} [Fintype Ω] {F : Finset (Ω → Y)}
    {a b c : BlackBoxAlg Ω Y} {k : ℕ} (hab : EqualPerfDist F a b k)
    (hbc : EqualPerfDist F b c k) :
    EqualPerfDist F a c k := fun perf ↦ (hab perf).trans (hbc perf)

/-- After `0` queries, any two black-box algorithms have equal performance distributions. -/
theorem equalPerfDist_zero {Ω : Type u} {Y : Type v} [Fintype Ω] (F : Finset (Ω → Y))
    (a b : BlackBoxAlg Ω Y) :
    EqualPerfDist F a b 0 := by
  intro perf
  simp

/-- Two algorithms have equal performance distributions over `F` after `k` queries if and only if
every finite value sequence `y : List Y` is produced by equally many functions in `F`. -/
theorem equalPerfDist_iff_card_filter_eq {Ω : Type u} {Y : Type v} [Fintype Ω] [DecidableEq Y]
    {F : Finset (Ω → Y)} {a b : BlackBoxAlg Ω Y} {k : ℕ} :
    EqualPerfDist F a b k ↔
      ∀ y : List Y,
        (F.filter fun f ↦ blackBoxValueTrace a f k = y).card =
          (F.filter fun f ↦ blackBoxValueTrace b f k = y).card := by
  constructor
  · intro h y
    have hsum := h (fun l ↦ if l = y then (1 : ℝ) else 0)
    simp only [Finset.sum_boole] at hsum
    exact Nat.cast_injective hsum
  · intro hcard perf
    let S : Finset (List Y) :=
      F.image (fun f ↦ blackBoxValueTrace a f k) ∪ F.image (fun f ↦ blackBoxValueTrace b f k)
    have hsum_a : ∑ f ∈ F, perf (blackBoxValueTrace a f k) =
        ∑ y ∈ S, ((F.filter fun f ↦ blackBoxValueTrace a f k = y).card : ℝ) * perf y := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun f ↦ blackBoxValueTrace a f k)
        (t := S)
        (fun f hf ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
        (fun f ↦ perf (blackBoxValueTrace a f k))]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcon : ∑ f ∈ F with blackBoxValueTrace a f k = y, perf (blackBoxValueTrace a f k) =
          ∑ _f ∈ F.filter (fun f ↦ blackBoxValueTrace a f k = y), perf y := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        rw [(Finset.mem_filter.mp hf).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hsum_b : ∑ f ∈ F, perf (blackBoxValueTrace b f k) =
        ∑ y ∈ S, ((F.filter fun f ↦ blackBoxValueTrace b f k = y).card : ℝ) * perf y := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun f ↦ blackBoxValueTrace b f k)
        (t := S)
        (fun f hf ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
        (fun f ↦ perf (blackBoxValueTrace b f k))]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcon : ∑ f ∈ F with blackBoxValueTrace b f k = y, perf (blackBoxValueTrace b f k) =
          ∑ _f ∈ F.filter (fun f ↦ blackBoxValueTrace b f k = y), perf y := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        rw [(Finset.mem_filter.mp hf).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_a, hsum_b]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hcard y]

end Predicates

/-! ### 3. Forward No Free Lunch theorem (Schumacher–Vose–Whitley, 2001) -/

section ForwardNFL

private def traceFromValues {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y) :
    List Y → List (Ω × Y) :=
  List.foldl (fun tr v ↦ tr ++ [(a.next tr, v)]) []

private lemma traceFromValues_nil {Ω : Type u} {Y : Type v} [Fintype Ω] (a : BlackBoxAlg Ω Y) :
    traceFromValues a [] = [] :=
  rfl

private lemma traceFromValues_append_singleton {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) (y : List Y) (v : Y) :
    traceFromValues a (y ++ [v]) =
      traceFromValues a y ++ [(a.next (traceFromValues a y), v)] := by
  simp [traceFromValues, List.foldl_append]

private lemma traceFromValues_map_snd_aux {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) :
    ∀ (y : List Y) (acc : List (Ω × Y)),
      (List.foldl (fun tr v ↦ tr ++ [(a.next tr, v)]) acc y).map Prod.snd =
        acc.map Prod.snd ++ y := by
  intro y
  induction y with
  | nil =>
    intro acc
    simp
  | cons v vs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp [List.append_assoc]

private lemma traceFromValues_map_snd {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) (y : List Y) :
    (traceFromValues a y).map Prod.snd = y := by
  simpa [traceFromValues] using traceFromValues_map_snd_aux a y []

private lemma traceFromValues_length {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) (y : List Y) :
    (traceFromValues a y).length = y.length := by
  simpa [List.length_map] using congrArg List.length (traceFromValues_map_snd a y)

private lemma traceFromValues_fst_nodup_aux {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) :
    ∀ (y : List Y) (acc : List (Ω × Y)),
      (acc.map Prod.fst).Nodup → acc.length + y.length ≤ Fintype.card Ω →
        ((List.foldl (fun tr v ↦ tr ++ [(a.next tr, v)]) acc y).map Prod.fst).Nodup := by
  intro y
  induction y with
  | nil =>
    intro acc hacc _
    simpa using hacc
  | cons v vs ih =>
    intro acc hacc hlen
    rw [List.foldl_cons]
    refine ih _ ?_ ?_
    · have hlt : acc.length < Fintype.card Ω := by
        simp only [List.length_cons] at hlen
        omega
      have hnot : a.next acc ∉ acc.map Prod.fst := a.nodup acc hacc hlt
      rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append']
      refine ⟨hacc, List.nodup_singleton _, ?_⟩
      intro x hx hmem
      rw [List.mem_singleton] at hmem
      dsimp only at hmem
      rw [hmem] at hx
      exact hnot hx
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega

private lemma traceFromValues_fst_nodup {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) {y : List Y} (hy : y.length ≤ Fintype.card Ω) :
    ((traceFromValues a y).map Prod.fst).Nodup := by
  exact traceFromValues_fst_nodup_aux a y [] List.nodup_nil (by simpa using hy)

private lemma traceFromValues_blackBoxValueTrace {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) (f : Ω → Y) (k : ℕ) :
    traceFromValues a (blackBoxValueTrace a f k) = blackBoxTrace a f k := by
  induction k with
  | zero => simp [traceFromValues_nil]
  | succ k ih =>
    rw [blackBoxValueTrace_succ, traceFromValues_append_singleton, ih, blackBoxTrace_succ]

private lemma blackBoxTrace_length_eq_traceFromValues {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) (f : Ω → Y) (y : List Y)
    (h : ∀ p ∈ traceFromValues a y, f p.1 = p.2) :
    blackBoxTrace a f y.length = traceFromValues a y := by
  induction y using List.reverseRecOn with
  | nil => simp [traceFromValues_nil]
  | append_singleton l v ih =>
    rw [traceFromValues_append_singleton] at h ⊢
    have hl : ∀ p ∈ traceFromValues a l, f p.1 = p.2 :=
      fun p hp ↦ h p (List.mem_append_left _ hp)
    have hv : f (a.next (traceFromValues a l)) = v :=
      h (a.next (traceFromValues a l), v) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [List.length_append, List.length_singleton, blackBoxTrace_succ, ih hl, hv]

private lemma blackBoxValueTrace_eq_iff_mem_traceFromValues {Ω : Type u} {Y : Type v} [Fintype Ω]
    (a : BlackBoxAlg Ω Y) (f : Ω → Y) {k : ℕ} {y : List Y} (hy : y.length = k) :
    blackBoxValueTrace a f k = y ↔ ∀ p ∈ traceFromValues a y, f p.1 = p.2 := by
  constructor
  · intro h p hp
    rw [← h, traceFromValues_blackBoxValueTrace] at hp
    exact (blackBoxTrace_mem_snd_eq hp).symm
  · intro h
    subst hy
    rw [blackBoxValueTrace_apply, blackBoxTrace_length_eq_traceFromValues a f y h,
      traceFromValues_map_snd]

private lemma exists_perm_map_eq {Ω : Type u} :
    ∀ (xs ys : List Ω), xs.Nodup → ys.Nodup → xs.length = ys.length →
      ∃ σ : Equiv.Perm Ω, ys.map ⇑σ = xs := by
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ hlen
    cases ys with
    | nil => exact ⟨1, rfl⟩
    | cons _ _ => simp at hlen
  | cons x xs' ih =>
    intro ys hxs hys hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      classical
      rw [List.nodup_cons] at hxs hys
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨τ, hτ⟩ := ih ys' hxs.2 hys.2 hlen
      let σ : Equiv.Perm Ω := Equiv.swap (τ y) x * τ
      refine ⟨σ, ?_⟩
      rw [List.map_cons]
      have hhead : σ y = x := by
        simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have htail : ys'.map ⇑σ = xs' := by
        rw [← hτ]
        refine List.map_congr_left fun w hw ↦ ?_
        have hwne : w ≠ y := fun hwy ↦ hys.1 (hwy ▸ hw)
        have hτwne1 : τ w ≠ τ y := fun heq ↦ hwne (τ.injective heq)
        have hτwmem : τ w ∈ xs' := hτ ▸ List.mem_map_of_mem hw
        have hτwne2 : τ w ≠ x := fun heq ↦ hxs.1 (heq ▸ hτwmem)
        simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hτwne1 hτwne2]
      rw [hhead, htail]

private lemma list_prod_eq_of_map_fst_snd {α : Type*} {β : Type*} :
    ∀ (l₁ l₂ : List (α × β)),
      l₁.map Prod.fst = l₂.map Prod.fst → l₁.map Prod.snd = l₂.map Prod.snd → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hfst _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hfst
  | cons p l₁ ih =>
    intro l₂ hfst hsnd
    cases l₂ with
    | nil => simp at hfst
    | cons q l₂ =>
      simp only [List.map_cons, List.cons.injEq] at hfst hsnd
      rw [Prod.ext hfst.1 hsnd.1, ih l₂ hfst.2 hsnd.2]

/-- **Forward No Free Lunch theorem (Schumacher–Vose–Whitley, 2001)**: if a finite family
`F : Finset (Ω → Y)` is closed under permutations of `Ω`, then every pair of deterministic
non-repeating black-box algorithms `a` and `b` has identical performance distributions over `F`
for every query budget `k ≤ Fintype.card Ω`. -/
theorem noFreeLunch_of_isPermClosedFamily {Ω : Type u} {Y : Type v} [Fintype Ω]
    {F : Finset (Ω → Y)} (hF : IsPermClosedFamily F) (a b : BlackBoxAlg Ω Y) (k : ℕ)
    (hk : k ≤ Fintype.card Ω) :
    EqualPerfDist F a b k := by
  classical
  rw [equalPerfDist_iff_card_filter_eq]
  intro y
  by_cases hy : y.length = k
  · let ta := traceFromValues a y
    let tb := traceFromValues b y
    have hnodup_a : (ta.map Prod.fst).Nodup :=
      traceFromValues_fst_nodup a (hy.symm ▸ hk)
    have hnodup_b : (tb.map Prod.fst).Nodup :=
      traceFromValues_fst_nodup b (hy.symm ▸ hk)
    have hlen : (ta.map Prod.fst).length = (tb.map Prod.fst).length := by
      simp [ta, tb, traceFromValues_length]
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (ta.map Prod.fst) (tb.map Prod.fst) hnodup_a hnodup_b hlen
    have hmap_eq : tb.map (fun p ↦ (σ p.1, p.2)) = ta := by
      refine list_prod_eq_of_map_fst_snd _ _ ?_ ?_
      · simpa [List.map_map, Function.comp_def] using hσ
      · have hsnd_a : ta.map Prod.snd = y := traceFromValues_map_snd a y
        have hsnd_b : tb.map Prod.snd = y := traceFromValues_map_snd b y
        simpa [List.map_map, Function.comp_def, hsnd_a] using hsnd_b
    refine Finset.card_bij (fun f _ ↦ f ∘ ⇑σ) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨hF.comp_perm hf.1 σ, ?_⟩
      rw [blackBoxValueTrace_eq_iff_mem_traceFromValues b (f ∘ ⇑σ) hy]
      intro q hq
      have hq' : (σ q.1, q.2) ∈ ta := by
        rw [← hmap_eq]
        exact List.mem_map_of_mem hq
      have hf' := (blackBoxValueTrace_eq_iff_mem_traceFromValues a f hy).mp hf.2
      exact hf' (σ q.1, q.2) hq'
    · intro f₁ _ f₂ _ hcomp
      ext x
      have h := congrFun hcomp (σ.symm x)
      simpa using h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨g ∘ ⇑σ⁻¹, Finset.mem_filter.mpr ⟨hF.comp_perm hg.1 σ⁻¹, ?_⟩, ?_⟩
      · rw [blackBoxValueTrace_eq_iff_mem_traceFromValues a (g ∘ ⇑σ⁻¹) hy]
        intro p hp
        change p ∈ ta at hp
        rw [← hmap_eq, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hg' := (blackBoxValueTrace_eq_iff_mem_traceFromValues b g hy).mp hg.2
        simpa using hg' q hq
      · ext x
        simp
  · have hfa : F.filter (fun f ↦ blackBoxValueTrace a f k = y) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ heq
      apply hy
      simpa using congrArg List.length heq.symm
    have hfb : F.filter (fun f ↦ blackBoxValueTrace b f k = y) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ heq
      apply hy
      simpa using congrArg List.length heq.symm
    rw [hfa, hfb]

end ForwardNFL

/-! ### 4. Converse and sharpened No Free Lunch theorem (Igel–Toussaint, 2004, Theorem 2) -/

section ConverseAndIff

/-- **Converse No Free Lunch theorem (Igel–Toussaint, 2004, Theorem 2)**: if all pairs of
deterministic non-repeating black-box algorithms have equal performance distributions over
`F : Finset (Ω → Y)` for all query budgets `k ≤ Fintype.card Ω`, then `F` is closed under
permutations of `Ω`. -/
theorem isPermClosedFamily_of_equalPerfDist {Ω : Type u} {Y : Type v} [Fintype Ω]
    {F : Finset (Ω → Y)}
    (h : ∀ (a b : BlackBoxAlg Ω Y) (k : ℕ), k ≤ Fintype.card Ω → EqualPerfDist F a b k) :
    IsPermClosedFamily F := by
  classical
  by_contra hnot
  rw [isPermClosedFamily_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨f₀, hf₀, τ₀, hτ₀⟩
  by_cases hempty : IsEmpty Ω
  · have heq : f₀ ∘ ⇑τ₀ = f₀ := by
      ext x
      exact (IsEmpty.false x).elim
    rw [heq] at hτ₀
    exact hτ₀ hf₀
  · rw [not_isEmpty_iff] at hempty
    let n : ℕ := Fintype.card Ω
    let e : Fin n ≃ Ω := (Fintype.equivFin Ω).symm
    let τ : Equiv.Perm Ω := τ₀⁻¹
    let a : BlackBoxAlg Ω Y := BlackBoxAlg.ofEquiv e
    let b : BlackBoxAlg Ω Y := BlackBoxAlg.ofEquiv (e.trans τ)
    let y : List Y := blackBoxValueTrace a f₀ n
    have hcard :=
      (equalPerfDist_iff_card_filter_eq.mp (h a b n le_rfl)) y
    have hmem_a : ∀ g : Ω → Y, blackBoxValueTrace a g n = y ↔ g = f₀ := by
      intro g
      constructor
      · intro htr
        have htra := blackBoxValueTrace_ofEquiv e g n le_rfl
        have htrf := blackBoxValueTrace_ofEquiv e f₀ n le_rfl
        dsimp only [y] at htr
        rw [htra, htrf] at htr
        ext x
        have hget := congrArg (fun l : List Y ↦ l[(e.symm x).1]?) htr
        rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
        simp only [List.getElem_map, List.getElem_finRange] at hget
        have hval := Option.some.inj hget
        simpa using hval
      · rintro rfl
        rfl
    have hfa : F.filter (fun g ↦ blackBoxValueTrace a g n = y) = {f₀} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_singleton, hmem_a]
      exact ⟨fun ⟨_, hgf⟩ ↦ hgf, fun hgf ↦ ⟨hgf ▸ hf₀, hgf⟩⟩
    have htr_b : ∀ g : Ω → Y, blackBoxValueTrace b g n = blackBoxValueTrace a (g ∘ ⇑τ) n := by
      intro g
      rw [blackBoxValueTrace_ofEquiv (e.trans τ) g n le_rfl,
        blackBoxValueTrace_ofEquiv e (g ∘ ⇑τ) n le_rfl]
      rfl
    have hfb : F.filter (fun g ↦ blackBoxValueTrace b g n = y) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hgF hgb
      rw [htr_b, hmem_a (g ∘ ⇑τ)] at hgb
      have hgf : g = f₀ ∘ ⇑τ₀ := by
        ext x
        have hcomp := congrFun hgb (τ₀ x)
        simpa [τ] using hcomp
      exact hτ₀ (hgf ▸ hgF)
    rw [hfa, hfb, Finset.card_singleton, Finset.card_empty] at hcard
    omega

/-- **Sharpened No Free Lunch theorem (Igel–Toussaint, 2004, Theorem 2)**: a finite family
`F : Finset (Ω → Y)` has identical performance distributions across all pairs of deterministic
non-repeating black-box algorithms for all query budgets `k ≤ Fintype.card Ω` if and only if
`F` is closed under permutations of `Ω`. -/
theorem noFreeLunch_iff {Ω : Type u} {Y : Type v} [Fintype Ω] {F : Finset (Ω → Y)} :
    IsPermClosedFamily F ↔
      ∀ (a b : BlackBoxAlg Ω Y) (k : ℕ), k ≤ Fintype.card Ω → EqualPerfDist F a b k :=
  ⟨fun hF a b k hk ↦ noFreeLunch_of_isPermClosedFamily hF a b k hk,
   fun h ↦ isPermClosedFamily_of_equalPerfDist h⟩

end ConverseAndIff

/-! ### 5. Concrete non-degenerate witnesses on `Fin 3 → Bool` -/

section Witnesses

private def finThreeUnit (i₀ : Fin 3) : Fin 3 → Bool :=
  fun i ↦ decide (i = i₀)

private lemma finThreeUnit_injective : Function.Injective finThreeUnit := by
  intro i j hij
  have h := congrFun hij i
  simpa [finThreeUnit] using h

private lemma finThreeUnit_comp_perm (i₀ : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    finThreeUnit i₀ ∘ ⇑σ = finThreeUnit (σ.symm i₀) := by
  ext i
  simp [finThreeUnit, σ.eq_symm_apply]

/-- Positive non-degenerate witness on `Fin 3 → Bool`: the 3-element family of weight-1 Boolean
indicators is a proper nonempty permutation-closed family over which distinct non-repeating
algorithms `a ≠ b` satisfy `EqualPerfDist` for every `k ≤ 3` (in particular at `k = 2`). -/
theorem exists_isPermClosedFamily_equalPerfDist_fin_three :
    ∃ (F : Finset (Fin 3 → Bool)) (a b : BlackBoxAlg (Fin 3) Bool),
      F.card = 3 ∧ F ≠ Finset.univ ∧ a ≠ b ∧
        IsPermClosedFamily F ∧
        (∀ a' b' : BlackBoxAlg (Fin 3) Bool, ∀ k ≤ 3, EqualPerfDist F a' b' k) ∧
        EqualPerfDist F a b 2 := by
  let F : Finset (Fin 3 → Bool) := Finset.univ.image finThreeUnit
  let enum : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let a : BlackBoxAlg (Fin 3) Bool := BlackBoxAlg.ofEquiv enum
  let b : BlackBoxAlg (Fin 3) Bool := BlackBoxAlg.ofEquiv (enum.trans (Equiv.swap (0 : Fin 3) 2))
  have hclosed : IsPermClosedFamily F := by
    intro f hf σ
    rcases Finset.mem_image.mp hf with ⟨i₀, _, rfl⟩
    rw [finThreeUnit_comp_perm]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨F, a, b, ?_, ?_, ?_, hclosed, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ finThreeUnit_injective, Finset.card_univ, Fintype.card_fin]
  · intro hF
    have hcard : F.card = 8 := by
      rw [hF, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hcard3 : F.card = 3 := by
      rw [Finset.card_image_of_injective _ finThreeUnit_injective, Finset.card_univ,
        Fintype.card_fin]
    omega
  · intro hab
    have htr := congrArg (fun alg ↦ blackBoxValueTrace alg (finThreeUnit 0) 1) hab
    have ha := blackBoxValueTrace_ofEquiv enum (finThreeUnit 0) 1 (by decide)
    have hb := blackBoxValueTrace_ofEquiv (enum.trans (Equiv.swap (0 : Fin 3) 2))
      (finThreeUnit 0) 1 (by decide)
    rw [ha, hb] at htr
    simp [enum, finThreeUnit] at htr
  · intro a' b' k hk
    exact noFreeLunch_of_isPermClosedFamily hclosed a' b' k (by simpa using hk)
  · exact noFreeLunch_of_isPermClosedFamily hclosed a b 2 (by decide)

/-- Negative non-degenerate witness on `Fin 3 → Bool`: the 2-element family `{e₀, e₁}` of
weight-1 indicators at `0` and `1` is not permutation-closed, and explicit algorithms `a` (querying
`0` first) and `b` (querying `2` first) fail `EqualPerfDist` at `k = 1` on the performance measure
indicating `[false]`. -/
theorem exists_not_isPermClosedFamily_not_equalPerfDist_fin_three :
    ∃ (F : Finset (Fin 3 → Bool)) (a b : BlackBoxAlg (Fin 3) Bool)
      (perf : List Bool → ℝ),
      F.card = 2 ∧ ¬ IsPermClosedFamily F ∧ ¬ EqualPerfDist F a b 1 ∧
        ∑ f ∈ F, perf (blackBoxValueTrace a f 1) ≠
          ∑ f ∈ F, perf (blackBoxValueTrace b f 1) := by
  let F : Finset (Fin 3 → Bool) := {finThreeUnit 0, finThreeUnit 1}
  let enum : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  let a : BlackBoxAlg (Fin 3) Bool := BlackBoxAlg.ofEquiv enum
  let b : BlackBoxAlg (Fin 3) Bool := BlackBoxAlg.ofEquiv (enum.trans (Equiv.swap (0 : Fin 3) 2))
  let perf : List Bool → ℝ := fun l ↦ if l = [false] then 1 else 0
  have hne01 : finThreeUnit 0 ≠ finThreeUnit 1 := by
    intro h
    exact absurd (finThreeUnit_injective h) (by decide)
  have ha0 : blackBoxValueTrace a (finThreeUnit 0) 1 = [true] := by
    rw [blackBoxValueTrace_ofEquiv enum (finThreeUnit 0) 1 (by decide)]
    simp [enum, finThreeUnit]
  have ha1 : blackBoxValueTrace a (finThreeUnit 1) 1 = [false] := by
    rw [blackBoxValueTrace_ofEquiv enum (finThreeUnit 1) 1 (by decide)]
    simp [enum, finThreeUnit]
  have hb0 : blackBoxValueTrace b (finThreeUnit 0) 1 = [false] := by
    rw [blackBoxValueTrace_ofEquiv (enum.trans (Equiv.swap (0 : Fin 3) 2))
      (finThreeUnit 0) 1 (by decide)]
    simp [enum, finThreeUnit]
  have hb1 : blackBoxValueTrace b (finThreeUnit 1) 1 = [false] := by
    rw [blackBoxValueTrace_ofEquiv (enum.trans (Equiv.swap (0 : Fin 3) 2))
      (finThreeUnit 1) 1 (by decide)]
    simp [enum, finThreeUnit]
  have hsep : ∑ f ∈ F, perf (blackBoxValueTrace a f 1) ≠
      ∑ f ∈ F, perf (blackBoxValueTrace b f 1) := by
    simp only [F, Finset.sum_pair hne01, ha0, ha1, hb0, hb1, perf]
    norm_num
  refine ⟨F, a, b, perf, ?_, ?_, ?_, hsep⟩
  · exact Finset.card_pair hne01
  · intro hclosed
    have hmem : finThreeUnit 0 ∘ ⇑(Equiv.swap (0 : Fin 3) 2) ∈ F :=
      hclosed (finThreeUnit 0) (Finset.mem_insert_self _ _) (Equiv.swap (0 : Fin 3) 2)
    rw [finThreeUnit_comp_perm] at hmem
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, F, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with h20 | h21
    · exact absurd (finThreeUnit_injective h20) (by decide)
    · exact absurd (finThreeUnit_injective h21) (by decide)
  · intro heq
    exact hsep (heq perf)

end Witnesses

end Optimization
