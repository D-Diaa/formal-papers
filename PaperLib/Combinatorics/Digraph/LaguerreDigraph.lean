module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Combinatorics.Enumerative.LahBell
public import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laguerre Digraphs and Multivariate Laguerre Matrices

This module develops Laguerre digraphs on `Fin n` — directed graphs in which every vertex has
out-degree at most `1` and in-degree at most `1` — together with their path/cycle decomposition,
edge-direction and 0–0 boundary vertex statistics, and the associated univariate and multivariate
Laguerre coefficient matrices and polynomials.

## Main Definitions

- `Combinatorics.LaguerreDigraph`: a directed graph on `Fin n` with every in-degree and
  out-degree at most `1`, represented by a partial injection `succ : Fin n → Option (Fin n)`.
- `Combinatorics.LaguerreDigraph.pred`, `iterSucc`, `isCyclicVertex`, `isPathVertex`,
  `numEdges`, `numPaths`, `numCycles`, `edgesLt`, `edgesEq`, `edgesGt`.
- `Combinatorics.LaguerreDigraph.extPred`, `extSucc`, `isPeak`, `isValley`, `isDoubleAscent`,
  `isDoubleDescent`, `isFixedPoint`, and the total, cycle, and path counts.
- `Combinatorics.laguerreCoeffMatrix`, `monicUnsignedLaguerre`, `revMonicUnsignedLaguerre`.
- `Combinatorics.firstMultivariateLaguerreMatrix`, `secondMultivariateLaguerreMatrix`,
  `secondMultivariateLaguerreFlatMatrix`, `genSecondMultivariateLaguerreMatrix`, and
  `genSecondMultivariateLaguerreFlatMatrix`.

## Main Results

- `Combinatorics.LaguerreDigraph.isCyclicVertex_iff_forall_isSome` and
  `isPathVertex_iff_exists_none`: characterization of cycle and path vertices.
- `Combinatorics.LaguerreDigraph.numCycles_ofPerm_eq_cycleType_add_fixedPoints`: for a
  permutation viewed as a Laguerre digraph, `numCycles` counts all cycles including fixed points.
- `Combinatorics.LaguerreDigraph.numPaths_le_numPathPeaks`: every directed path contains at
  least one path peak under 0–0 boundary conditions.
- `Combinatorics.LaguerreDigraph.numPeaks_add_numDoubleDescents_eq`,
  `numValleys_add_numDoubleAscents_eq`, `numValleys_add_numDoubleDescents_eq`, and
  `numPeaks_add_numDoubleAscents_eq`: the four linear identities linking 0–0 boundary vertex
  counts to edge-direction and path counts.
- `Combinatorics.laguerreCoeffMatrix_neg_one` and
  `monicUnsignedLaguerre_neg_one_eq_lahBellPoly`: specialization at `α = -1` recovers Lah
  numbers and Lah–Bell polynomials.
- `Combinatorics.secondMultivariateLaguerreFlatMatrix_spec_first_left` and `_right`: the two
  specializations recovering the first multivariate Laguerre coefficient matrix from the second.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Combinatorics

open Finset Polynomial

/-! ### Laguerre Digraphs and Basic Operations -/

/-- A Laguerre digraph on `Fin n` is a directed graph in which every vertex has out-degree at
most `1` and in-degree at most `1`, represented by a partial injection `succ`. -/
@[ext]
structure LaguerreDigraph (n : ℕ) where
  /-- The unique outgoing neighbor of a vertex, if it exists. -/
  succ : Fin n → Option (Fin n)
  /-- Every vertex has in-degree at most `1`. -/
  succ_injective : ∀ ⦃u v w : Fin n⦄, succ u = some w → succ v = some w → u = v

namespace LaguerreDigraph

/-- Equality on `LaguerreDigraph n` is decidable. -/
instance instDecidableEqLaguerreDigraph (n : ℕ) : DecidableEq (LaguerreDigraph n) :=
  Function.Injective.decidableEq (f := LaguerreDigraph.succ) fun _ _ h ↦ LaguerreDigraph.ext h

/-- `LaguerreDigraph n` is finite for every `n : ℕ`. -/
instance instFintypeLaguerreDigraph (n : ℕ) : Fintype (LaguerreDigraph n) :=
  Fintype.ofEquiv
    {f : Fin n → Option (Fin n) // ∀ u v w : Fin n, f u = some w → f v = some w → u = v}
    { toFun := fun f ↦ ⟨f.1, fun u v w hu hv ↦ f.2 u v w hu hv⟩
      invFun := fun G ↦ ⟨G.succ, fun _ _ _ hu hv ↦ G.succ_injective hu hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The edgeless Laguerre digraph on `Fin n` consisting of `n` isolated vertices. -/
def empty (n : ℕ) : LaguerreDigraph n where
  succ _ := none
  succ_injective _ _ _ h := by cases h

theorem empty_def (n : ℕ) :
    empty n = ⟨fun _ ↦ none, fun _ _ _ h ↦ by cases h⟩ := by rfl

@[simp] theorem empty_succ (n : ℕ) (u : Fin n) : (empty n).succ u = none := by rfl

/-- View a permutation `σ` of `Fin n` as a Laguerre digraph with `succ u = some (σ u)`. -/
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : LaguerreDigraph n where
  succ u := some (σ u)
  succ_injective _ _ _ hu hv := σ.injective (Option.some.inj (hu.trans hv.symm))

theorem ofPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ofPerm σ = ⟨fun u ↦ some (σ u),
      fun _ _ _ hu hv ↦ σ.injective (Option.some.inj (hu.trans hv.symm))⟩ := by rfl

@[simp] theorem ofPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    (ofPerm σ).succ u = some (σ u) := by rfl

/-- The unique predecessor of `w` in `G`, if an incoming edge into `w` exists. -/
def pred {n : ℕ} (G : LaguerreDigraph n) (w : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun u ↦ decide (G.succ u = some w)

theorem pred_def {n : ℕ} (G : LaguerreDigraph n) :
    G.pred = fun w ↦ (List.finRange n).find? fun u ↦ decide (G.succ u = some w) := by rfl

@[simp] theorem pred_eq_some_iff {n : ℕ} (G : LaguerreDigraph n) {w u : Fin n} :
    G.pred w = some u ↔ G.succ u = some w := by
  rw [pred_def]; dsimp only
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun x ↦ decide (G.succ x = some w)) h)
  · intro h
    cases hfind : (List.finRange n).find? (fun x ↦ decide (G.succ x = some w)) with
    | none =>
      exact absurd (decide_eq_true h) (List.find?_eq_none.mp hfind u (List.mem_finRange u))
    | some v =>
      have hv : G.succ v = some w :=
        of_decide_eq_true (List.find?_some (p := fun x ↦ decide (G.succ x = some w)) hfind)
      rw [G.succ_injective hv h]

@[simp] theorem pred_eq_none_iff {n : ℕ} (G : LaguerreDigraph n) {w : Fin n} :
    G.pred w = none ↔ ∀ u : Fin n, G.succ u ≠ some w := by
  cases hp : G.pred w with
  | none =>
    simp only [true_iff]
    intro u hu; have h1 := (G.pred_eq_some_iff).mpr hu; rw [hp] at h1; cases h1
  | some u =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨u, (G.pred_eq_some_iff).mp hp⟩

@[simp] theorem pred_empty (n : ℕ) (w : Fin n) : (empty n).pred w = none := by
  simp [pred_eq_none_iff]

theorem pred_injective {n : ℕ} (G : LaguerreDigraph n) ⦃u v w : Fin n⦄
    (hu : G.pred u = some w) (hv : G.pred v = some w) : u = v := by
  rw [pred_eq_some_iff] at hu hv; exact Option.some.inj (hu.symm.trans hv)

private theorem card_filter_add_of_partition {α : Type*} [Fintype α]
    (p q r : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hdisj : ∀ a, p a → q a → False) (hiff : ∀ a, p a ∨ q a ↔ r a) :
    #{a : α | p a} + #{a : α | q a} = #{a : α | r a} := by
  classical
  have hd : Disjoint (univ.filter p) (univ.filter q) := by
    rw [Finset.disjoint_filter]; exact fun a _ hp hq ↦ hdisj a hp hq
  rw [← Finset.card_union_of_disjoint hd]
  congr 1; ext a; simp [hiff a]

private theorem card_pred_rel_eq_succ_rel {n : ℕ} (G : LaguerreDigraph n)
    (R : Fin n → Fin n → Prop) [DecidableRel R] :
    #{i : Fin n | ∃ u, G.pred i = some u ∧ R u i} =
      #{u : Fin n | ∃ v, G.succ u = some v ∧ R u v} := by
  refine Finset.card_bij
    (fun i hi ↦ (G.pred i).get (by
      rcases (Finset.mem_filter.mp hi).2 with ⟨u, hu, _⟩; simp [hu])) ?_ ?_ ?_
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨u, hu, hR⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨i, ?_, by simpa [hu] using hR⟩
    have hget : (G.pred i).get (by simp [hu]) = u := by simp [hu]
    rw [hget]; exact (G.pred_eq_some_iff).mp hu
  · intro i₁ hi₁ i₂ hi₂ heq
    rcases (Finset.mem_filter.mp hi₁).2 with ⟨u₁, hu₁, _⟩
    rcases (Finset.mem_filter.mp hi₂).2 with ⟨u₂, hu₂, _⟩
    simp only [hu₁, hu₂, Option.get_some] at heq
    exact G.pred_injective hu₁ (heq ▸ hu₂)
  · intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨v, hv, hR⟩
    have hp : G.pred v = some u := (G.pred_eq_some_iff).mpr hv
    refine ⟨v, ?_, by simp [hp]⟩
    simp only [mem_filter, mem_univ, true_and]; exact ⟨u, hp, hR⟩

/-! ### Edge and Path Statistics -/

/-- The number of directed edges in `G`. -/
def numEdges {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{u : Fin n | (G.succ u).isSome}
theorem numEdges_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numEdges = #{u : Fin n | (G.succ u).isSome} := by rfl
@[simp] theorem numEdges_empty (n : ℕ) : (empty n).numEdges = 0 := by simp [numEdges_def]

/-- The number of directed paths in `G`, counted by vertices of out-degree `0`. -/
def numPaths {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{u : Fin n | G.succ u = none}
theorem numPaths_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numPaths = #{u : Fin n | G.succ u = none} := by rfl
@[simp] theorem numPaths_empty (n : ℕ) : (empty n).numPaths = n := by simp [numPaths_def]
@[simp] theorem numPaths_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).numPaths = 0 := by simp [numPaths_def]

theorem numEdges_add_numPaths {n : ℕ} (G : LaguerreDigraph n) :
    G.numEdges + G.numPaths = n := by
  rw [numEdges_def, numPaths_def]
  have h := card_filter_add_of_partition
    (fun u : Fin n ↦ (G.succ u).isSome) (fun u ↦ G.succ u = none) (fun _ ↦ True)
    (fun u h1 h2 ↦ by simp [h2] at h1) (fun u ↦ by cases G.succ u <;> simp)
  simpa using h

theorem numPaths_le {n : ℕ} (G : LaguerreDigraph n) : G.numPaths ≤ n := by
  linarith [G.numEdges_add_numPaths]

theorem numPaths_eq_self_iff {n : ℕ} (G : LaguerreDigraph n) :
    G.numPaths = n ↔ G = empty n := by
  constructor
  · intro h
    rw [numPaths_def] at h
    have hsub : (univ.filter fun u : Fin n ↦ G.succ u = none) = univ :=
      Finset.eq_univ_of_card _ (by simpa using h)
    ext u
    have hu : u ∈ univ.filter (fun v : Fin n ↦ G.succ v = none) := by
      rw [hsub]; exact mem_univ u
    simp [(Finset.mem_filter.mp hu).2]
  · rintro rfl; exact numPaths_empty n

/-- The number of vertices with in-degree `0` equals `numPaths`. -/
theorem card_pred_eq_none_eq_numPaths {n : ℕ} (G : LaguerreDigraph n) :
    #{w : Fin n | G.pred w = none} = G.numPaths := by
  have h1 : #{w : Fin n | (G.pred w).isSome} = G.numEdges := by
    rw [numEdges_def]
    have hl : (univ.filter fun w : Fin n ↦ (G.pred w).isSome) =
        univ.filter fun w ↦ ∃ u, G.pred w = some u ∧ True := by
      ext w; simp only [mem_filter, mem_univ, true_and, and_true, Option.isSome_iff_exists]
    have hr : (univ.filter fun u : Fin n ↦ (G.succ u).isSome) =
        univ.filter fun u ↦ ∃ v, G.succ u = some v ∧ True := by
      ext u; simp only [mem_filter, mem_univ, true_and, and_true, Option.isSome_iff_exists]
    rw [hl, hr]; exact card_pred_rel_eq_succ_rel G (fun _ _ ↦ True)
  have h2 := card_filter_add_of_partition
    (fun w : Fin n ↦ (G.pred w).isSome) (fun w ↦ G.pred w = none) (fun _ ↦ True)
    (fun w ha hb ↦ by simp [hb] at ha) (fun w ↦ by cases G.pred w <;> simp)
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h2
  linarith [G.numEdges_add_numPaths]

/-- The number of decreasing edges `u → v` with `v < u` (`e_-(G)`). -/
def edgesLt {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{u : Fin n | ∃ v, G.succ u = some v ∧ v < u}
theorem edgesLt_def {n : ℕ} (G : LaguerreDigraph n) :
    G.edgesLt = #{u : Fin n | ∃ v, G.succ u = some v ∧ v < u} := by rfl
@[simp] theorem edgesLt_empty (n : ℕ) : (empty n).edgesLt = 0 := by simp [edgesLt_def]

/-- The number of loops `u → u` (`e_0(G)`). -/
def edgesEq {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{u : Fin n | G.succ u = some u}
theorem edgesEq_def {n : ℕ} (G : LaguerreDigraph n) :
    G.edgesEq = #{u : Fin n | G.succ u = some u} := by rfl
@[simp] theorem edgesEq_empty (n : ℕ) : (empty n).edgesEq = 0 := by simp [edgesEq_def]

/-- The number of increasing edges `u → v` with `u < v` (`e_+(G)`). -/
def edgesGt {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{u : Fin n | ∃ v, G.succ u = some v ∧ u < v}
theorem edgesGt_def {n : ℕ} (G : LaguerreDigraph n) :
    G.edgesGt = #{u : Fin n | ∃ v, G.succ u = some v ∧ u < v} := by rfl
@[simp] theorem edgesGt_empty (n : ℕ) : (empty n).edgesGt = 0 := by simp [edgesGt_def]

theorem edgesLt_add_edgesEq_add_edgesGt {n : ℕ} (G : LaguerreDigraph n) :
    G.edgesLt + G.edgesEq + G.edgesGt = G.numEdges := by
  rw [edgesLt_def, edgesEq_def, edgesGt_def, numEdges_def]
  have h1 := card_filter_add_of_partition
    (fun u : Fin n ↦ ∃ v, G.succ u = some v ∧ v < u) (fun u ↦ G.succ u = some u)
    (fun u ↦ ∃ v, G.succ u = some v ∧ v ≤ u)
    (fun u ⟨v, hv, hlt⟩ heq ↦ lt_irrefl u (Option.some.inj (hv.symm.trans heq) ▸ hlt))
    (fun u ↦ by cases h : G.succ u <;> simp [le_iff_lt_or_eq, eq_comm])
  rw [h1]
  exact card_filter_add_of_partition
    (fun u : Fin n ↦ ∃ v, G.succ u = some v ∧ v ≤ u)
    (fun u ↦ ∃ v, G.succ u = some v ∧ u < v) (fun u ↦ (G.succ u).isSome)
    (fun u ⟨v, hv, hle⟩ ⟨w, hw, hgt⟩ ↦
      not_lt_of_ge hle (Option.some.inj (hw.symm.trans hv) ▸ hgt))
    (fun u ↦ by cases h : G.succ u <;> simp [le_or_gt])

/-! ### Iterated Successor, Cycle/Path Decomposition, and `numCycles` -/

/-- The `k`-fold iterated successor in `G`, returning `none` once a path terminates. -/
def iterSucc {n : ℕ} (G : LaguerreDigraph n) : ℕ → Fin n → Option (Fin n)
  | 0, u => some u
  | k + 1, u => (G.iterSucc k u).bind G.succ

theorem iterSucc_def {n : ℕ} (G : LaguerreDigraph n) (k : ℕ) (u : Fin n) :
    G.iterSucc k u = match k with
      | 0 => some u
      | m + 1 => (G.iterSucc m u).bind G.succ := by cases k <;> rfl

@[simp] theorem iterSucc_zero {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.iterSucc 0 u = some u := by rfl
@[simp] theorem iterSucc_succ {n : ℕ} (G : LaguerreDigraph n) (k : ℕ) (u : Fin n) :
    G.iterSucc (k + 1) u = (G.iterSucc k u).bind G.succ := by rfl
theorem iterSucc_one {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.iterSucc 1 u = G.succ u := by rfl

theorem iterSucc_add {n : ℕ} (G : LaguerreDigraph n) (j k : ℕ) (u : Fin n) :
    G.iterSucc (j + k) u = (G.iterSucc j u).bind (G.iterSucc k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, iterSucc_succ, ih]; cases G.iterSucc j u <;> simp

theorem iterSucc_succ' {n : ℕ} (G : LaguerreDigraph n) (k : ℕ) (u : Fin n) :
    G.iterSucc (k + 1) u = (G.succ u).bind (G.iterSucc k) := by
  rw [Nat.add_comm, iterSucc_add, iterSucc_one]

@[simp] theorem iterSucc_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (u : Fin n) :
    (ofPerm σ).iterSucc k u = some ((σ ^ k) u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterSucc_succ, ih, Option.bind_some, ofPerm_succ, pow_succ', Equiv.Perm.mul_apply]

theorem iterSucc_injective {n : ℕ} (G : LaguerreDigraph n) (k : ℕ) ⦃u v w : Fin n⦄
    (hu : G.iterSucc k u = some w) (hv : G.iterSucc k v = some w) : u = v := by
  induction k generalizing w with
  | zero => simp only [iterSucc_zero, Option.some.injEq] at hu hv; exact hu.trans hv.symm
  | succ k ih =>
    rw [iterSucc_succ] at hu hv
    cases h1 : G.iterSucc k u with
    | none => simp [h1] at hu
    | some u' =>
      cases h2 : G.iterSucc k v with
      | none => simp [h2] at hv
      | some v' =>
        simp only [h1, Option.bind_some] at hu
        simp only [h2, Option.bind_some] at hv
        exact ih h1 (G.succ_injective hu hv ▸ h2)

/-- A vertex `u` is cyclic if some positive iterate of `succ` returns to `u`. -/
def isCyclicVertex {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) : Prop :=
  ∃ k, 1 ≤ k ∧ G.iterSucc k u = some u

theorem isCyclicVertex_def {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.isCyclicVertex u = ∃ k, 1 ≤ k ∧ G.iterSucc k u = some u := by rfl

private theorem iterSucc_isSome_of_le {n : ℕ} (G : LaguerreDigraph n) {u : Fin n} {j k : ℕ}
    (hjk : j ≤ k) (hk : (G.iterSucc k u).isSome) : (G.iterSucc j u).isSome := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [iterSucc_add] at hk
  cases h : G.iterSucc j u with
  | none => simp [h] at hk
  | some _ => rfl

private theorem iterSucc_mul_eq_self {n : ℕ} (G : LaguerreDigraph n) {u : Fin n} {k : ℕ}
    (hk : G.iterSucc k u = some u) (q : ℕ) : G.iterSucc (q * k) u = some u := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, iterSucc_add, ih, Option.bind_some, hk]

private theorem exists_cycle_of_forall_isSome_le {n : ℕ} (G : LaguerreDigraph n) {u : Fin n}
    (hall : ∀ k ≤ n, (G.iterSucc k u).isSome) :
    ∃ k ∈ Finset.Icc 1 n, G.iterSucc k u = some u := by
  let f : Fin (n + 1) → Fin n := fun i ↦ (G.iterSucc i.val u).get (hall i.val (by omega))
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp : Fintype.card (Fin n) < _)
  have hwlog : ∀ a b : Fin (n + 1), a < b → f a = f b →
      ∃ k ∈ Finset.Icc 1 n, G.iterSucc k u = some u := by
    intro a b hab hfab
    have ha : G.iterSucc a.val u = some (f a) := (Option.some_get _).symm
    have hb : G.iterSucc b.val u = some (f b) := (Option.some_get _).symm
    rw [← hfab, ← Nat.sub_add_cancel (le_of_lt hab), iterSucc_add] at hb
    cases hk : G.iterSucc (b.val - a.val) u with
    | none => simp [hk] at hb
    | some v =>
      simp only [hk, Option.bind_some] at hb
      exact ⟨b.val - a.val, Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hab, by omega⟩,
        G.iterSucc_injective a.val hb ha ▸ hk⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hwlog i j h hfeq
  · exact hwlog j i h hfeq.symm

theorem isCyclicVertex_iff_forall_isSome {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.isCyclicVertex u ↔ ∀ k : ℕ, (G.iterSucc k u).isSome := by
  constructor
  · rintro ⟨k, hk1, hku⟩ m
    have hm : m ≤ (m + 1) * k := by nlinarith
    exact iterSucc_isSome_of_le G hm (by rw [iterSucc_mul_eq_self G hku (m + 1)]; rfl)
  · intro hall
    obtain ⟨k, hk, hku⟩ := exists_cycle_of_forall_isSome_le G (fun k _ ↦ hall k)
    exact ⟨k, (Finset.mem_Icc.mp hk).1, hku⟩

theorem isCyclicVertex_iff_exists_le {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.isCyclicVertex u ↔ ∃ k ∈ Finset.Icc 1 n, G.iterSucc k u = some u :=
  ⟨fun hcyc ↦ exists_cycle_of_forall_isSome_le G
      (fun k _ ↦ (G.isCyclicVertex_iff_forall_isSome u).mp hcyc k),
    fun ⟨k, hk, hku⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, hku⟩⟩

/-- Decidability of `isCyclicVertex` via the finite bound `1 ≤ k ≤ n`. -/
instance instDecidablePredIsCyclicVertex {n : ℕ} (G : LaguerreDigraph n) :
    DecidablePred G.isCyclicVertex :=
  fun u ↦ decidable_of_iff (∃ k ∈ Finset.Icc 1 n, G.iterSucc k u = some u)
    (G.isCyclicVertex_iff_exists_le u).symm

/-- A vertex `u` is a path vertex if it does not lie on a directed cycle. -/
def isPathVertex {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) : Prop := ¬ G.isCyclicVertex u

theorem isPathVertex_def {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.isPathVertex u = ¬ G.isCyclicVertex u := by rfl

/-- Decidability of `isPathVertex`. -/
instance instDecidablePredIsPathVertex {n : ℕ} (G : LaguerreDigraph n) :
    DecidablePred G.isPathVertex :=
  fun u ↦ inferInstanceAs (Decidable (¬ G.isCyclicVertex u))

theorem isPathVertex_iff_exists_none {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.isPathVertex u ↔ ∃ k ≤ n, G.iterSucc k u = none := by
  constructor
  · intro hpath; by_contra hno; push Not at hno
    have hall : ∀ k ≤ n, (G.iterSucc k u).isSome := fun k hk ↦ by
      cases h : G.iterSucc k u with
      | none => exact absurd h (hno k hk)
      | some _ => rfl
    obtain ⟨k, hk, hku⟩ := exists_cycle_of_forall_isSome_le G hall
    exact hpath ⟨k, (Finset.mem_Icc.mp hk).1, hku⟩
  · rintro ⟨k, _, hk⟩ hcyc
    have hsome := (G.isCyclicVertex_iff_forall_isSome u).mp hcyc k
    simp [hk] at hsome

theorem isCyclicVertex_of_succ {n : ℕ} (G : LaguerreDigraph n) {u v : Fin n}
    (h : G.succ u = some v) : G.isCyclicVertex u ↔ G.isCyclicVertex v := by
  rw [isCyclicVertex_iff_forall_isSome, isCyclicVertex_iff_forall_isSome]
  constructor
  · intro hall k; have hk := hall (k + 1); rwa [iterSucc_succ', h, Option.bind_some] at hk
  · intro hall k; cases k with
    | zero => simp
    | succ k => rw [iterSucc_succ', h, Option.bind_some]; exact hall k

theorem isPathVertex_of_succ {n : ℕ} (G : LaguerreDigraph n) {u v : Fin n}
    (h : G.succ u = some v) : G.isPathVertex u ↔ G.isPathVertex v := by
  simp only [isPathVertex_def, G.isCyclicVertex_of_succ h]

theorem isCyclicVertex_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n) :
    (ofPerm σ).isCyclicVertex u := by
  rw [isCyclicVertex_iff_forall_isSome]; intro k; simp

/-- A cyclic vertex `u` is a canonical cycle representative if it is the minimum vertex in its
directed cycle. -/
def isCycleMin {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) : Prop :=
  G.isCyclicVertex u ∧ ∀ k ≤ n, ∀ v : Fin n, G.iterSucc k u = some v → u ≤ v

theorem isCycleMin_def {n : ℕ} (G : LaguerreDigraph n) (u : Fin n) :
    G.isCycleMin u =
      (G.isCyclicVertex u ∧ ∀ k ≤ n, ∀ v : Fin n, G.iterSucc k u = some v → u ≤ v) := by rfl

/-- Decidability of `isCycleMin`. -/
instance instDecidablePredIsCycleMin {n : ℕ} (G : LaguerreDigraph n) :
    DecidablePred G.isCycleMin := fun u ↦ by
  rw [isCycleMin_def]
  have hiff : (∀ k ≤ n, ∀ v : Fin n, G.iterSucc k u = some v → u ≤ v) ↔
      (∀ k ∈ Finset.range (n + 1), ∀ v : Fin n, G.iterSucc k u = some v → u ≤ v) := by simp
  exact decidable_of_iff (G.isCyclicVertex u ∧
    ∀ k ∈ Finset.range (n + 1), ∀ v : Fin n, G.iterSucc k u = some v → u ≤ v)
    (and_congr_right fun _ ↦ hiff.symm)

/-- The number of directed cycles in `G`, counted via canonical minimum cycle representatives. -/
def numCycles {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{u : Fin n | G.isCycleMin u}

theorem numCycles_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycles = #{u : Fin n | G.isCycleMin u} := by rfl

@[simp] theorem numCycles_empty (n : ℕ) : (empty n).numCycles = 0 := by
  rw [numCycles_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hmin; rcases hmin.1 with ⟨k, hk1, hku⟩
  cases k with | zero => omega | succ k => rw [iterSucc_succ', empty_succ] at hku; cases hku

@[simp] theorem numCycles_zero (G : LaguerreDigraph 0) : G.numCycles = 0 := by
  simp [numCycles_def]

private theorem exists_le_iterSucc_ofPerm_iff_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : Fin n) :
    (∃ k ≤ n, (ofPerm σ).iterSucc k u = some v) ↔ Equiv.Perm.SameCycle σ u v := by
  constructor
  · rintro ⟨k, _, hk⟩
    simp only [iterSucc_ofPerm, Option.some.injEq] at hk
    exact ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩
  · intro hsc
    obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
    have hex : ∃ k : ℕ, (σ ^ k) u = v := ⟨m, hm⟩
    let k := Nat.find hex
    have hk : (σ ^ k) u = v := Nat.find_spec hex
    have hkle : k ≤ n := by
      by_contra hgt; push Not at hgt
      let f : Fin (n + 1) → Fin n := fun i ↦ (σ ^ i.val) u
      obtain ⟨a, b, hab, hfab⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt f (by simp : Fintype.card (Fin n) < _)
      have hcontra : ∀ i j : Fin (n + 1), i < j → f i = f j → False := by
        intro i j hij hfij
        have hstep : (σ ^ (j.val - i.val)) u = u := by
          apply (σ ^ i.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hij)]
          exact hfij.symm
        have hpow : (σ ^ (k - (j.val - i.val))) u = v := by
          have h2 : k = (k - (j.val - i.val)) + (j.val - i.val) := by omega
          rw [h2, pow_add, Equiv.Perm.mul_apply, hstep] at hk; exact hk
        exact Nat.find_min hex (by omega) hpow
      rcases lt_or_gt_of_ne hab with h | h
      · exact hcontra a b h hfab
      · exact hcontra b a h hfab.symm
    exact ⟨k, hkle, by simp [hk]⟩

private theorem perm_pow_eq_cycleFactor_pow {n : ℕ} {σ c : Equiv.Perm (Fin n)}
    (hc : c ∈ σ.cycleFactorsFinset) {u : Fin n} (hu : u ∈ c.support) (m : ℕ) :
    (σ ^ m) u = (c ^ m) u := by
  have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  induction m with
  | zero => simp
  | succ m ih =>
    have hmem : (σ ^ m) u ∈ c.support := by
      have hz := (Equiv.Perm.zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
        (g := σ) (x := u) (m := (m : ℤ)) (c := ⟨c, hc⟩)).mpr hu
      simpa [zpow_natCast] using hz
    rw [pow_succ', Equiv.Perm.mul_apply, ← h1.2 _ hmem, ih, pow_succ', Equiv.Perm.mul_apply]

/-- For a permutation `σ`, `(ofPerm σ).numCycles` equals the number of orbits of `σ`. -/
theorem numCycles_ofPerm_eq_natCard_quotient {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).numCycles = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  classical
  let S := Equiv.Perm.SameCycle.setoid σ
  rw [numCycles_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun u _ ↦ Quotient.mk S u) (fun _ _ ↦ mem_univ _) ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [mem_filter, mem_univ, true_and] at hu₁ hu₂
    have hsc : Equiv.Perm.SameCycle σ u₁ u₂ := Quotient.exact heq
    obtain ⟨k₁, hk₁, heq₁⟩ := (exists_le_iterSucc_ofPerm_iff_sameCycle σ u₁ u₂).mpr hsc
    obtain ⟨k₂, hk₂, heq₂⟩ := (exists_le_iterSucc_ofPerm_iff_sameCycle σ u₂ u₁).mpr hsc.symm
    exact le_antisymm (hu₁.2 k₁ hk₁ u₂ heq₁) (hu₂.2 k₂ hk₂ u₁ heq₂)
  · intro q _
    induction q using Quotient.ind with
    | _ v =>
      let C : Finset (Fin n) := univ.filter fun w ↦ Equiv.Perm.SameCycle σ v w
      have hCne : C.Nonempty := ⟨v, by simp [C, Equiv.Perm.SameCycle.rfl]⟩
      let m := C.min' hCne
      have hsc_vm : Equiv.Perm.SameCycle σ v m :=
        (Finset.mem_filter.mp (Finset.min'_mem C hCne)).2
      refine ⟨m, ?_, Quotient.sound hsc_vm.symm⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨isCyclicVertex_ofPerm σ m, fun k hk w hkw ↦ ?_⟩
      have hsc_mw := (exists_le_iterSucc_ofPerm_iff_sameCycle σ m w).mp ⟨k, hk, hkw⟩
      exact Finset.min'_le C w (by simp [C, hsc_vm.trans hsc_mw])

/-- For a permutation `σ`, `(ofPerm σ).numCycles` equals the number of nontrivial cycles in
`σ.cycleType` plus the number of fixed points of `σ`. -/
theorem numCycles_ofPerm_eq_cycleType_add_fixedPoints {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).numCycles = σ.cycleType.card + #{u : Fin n | σ u = u} := by
  classical
  let S := Equiv.Perm.SameCycle.setoid σ
  rw [numCycles_ofPerm_eq_natCard_quotient σ, Nat.card_eq_fintype_card]
  have hpart := card_filter_add_of_partition
    (fun q : Quotient S ↦ ∃ u, q = Quotient.mk S u ∧ σ u ≠ u)
    (fun q ↦ ∃ u, q = Quotient.mk S u ∧ σ u = u) (fun _ ↦ True)
    (fun q ⟨u, hu, hne⟩ ⟨v, hv, heq⟩ ↦ by
      subst hu; exact hne ((Quotient.exact hv).apply_eq_self_iff.mpr heq))
    (fun q ↦ by
      simp only [iff_true]
      induction q using Quotient.ind with
      | _ u => by_cases h : σ u = u <;> [exact Or.inr ⟨u, rfl, h⟩; exact Or.inl ⟨u, rfl, h⟩])
  simp only [Finset.filter_true, Finset.card_univ] at hpart
  have hfix : #{q : Quotient S | ∃ u, q = Quotient.mk S u ∧ σ u = u} =
      #{u : Fin n | σ u = u} := by
    refine Finset.card_bij (fun q hq ↦ Classical.choose (Finset.mem_filter.mp hq).2) ?_ ?_ ?_
    · intro q hq; simp [(Classical.choose_spec (Finset.mem_filter.mp hq).2).2]
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [(Classical.choose_spec (Finset.mem_filter.mp hq₁).2).1,
        (Classical.choose_spec (Finset.mem_filter.mp hq₂).2).1, heq]
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨Quotient.mk S u, by simp only [mem_filter, mem_univ, true_and]; exact ⟨u, rfl, hu⟩,
        ?_⟩
      have hspec := Classical.choose_spec
        (show ∃ v, Quotient.mk S u = Quotient.mk S v ∧ σ v = v from ⟨u, rfl, hu⟩)
      exact ((Quotient.exact hspec.1).eq_of_left hu).symm
  have hcyc : #{q : Quotient S | ∃ u, q = Quotient.mk S u ∧ σ u ≠ u} = σ.cycleType.card := by
    rw [Equiv.Perm.cycleType_def, Multiset.card_map, ← Finset.card_def]; symm
    refine Finset.card_bij
      (fun c hc ↦ Quotient.mk S
        (Classical.choose (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support))
      ?_ ?_ ?_
    · intro c hc
      have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      let u := Classical.choose h1.1.nonempty_support
      have hu : u ∈ c.support := Classical.choose_spec h1.1.nonempty_support
      have hne : σ u ≠ u := by rw [← h1.2 u hu]; exact Equiv.Perm.mem_support.mp hu
      simp only [mem_filter, mem_univ, true_and]; exact ⟨u, rfl, hne⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁
      have h2 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₂
      let u₁ := Classical.choose h1.1.nonempty_support
      let u₂ := Classical.choose h2.1.nonempty_support
      have hu₁ : u₁ ∈ c₁.support := Classical.choose_spec h1.1.nonempty_support
      have hu₂ : u₂ ∈ c₂.support := Classical.choose_spec h2.1.nonempty_support
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (σ ^ k) u₁ = u₂ := Quotient.exact heq
      have hu₂_c₁ : u₂ ∈ c₁.support := by
        rw [← hk]
        exact (Equiv.Perm.zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
          (g := σ) (x := u₁) (m := k) (c := ⟨c₁, hc₁⟩)).mpr hu₁
      by_contra hne
      have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne
      exact Finset.disjoint_left.mp (Equiv.Perm.disjoint_iff_disjoint_support.mp hdisj)
        hu₂_c₁ hu₂
    · intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨u, rfl, hne⟩
      obtain ⟨c, hc, hcu⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp
          (Equiv.Perm.mem_support.mpr hne)
      refine ⟨c, hc, ?_⟩
      have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      let v := Classical.choose h1.1.nonempty_support
      have hv : v ∈ c.support := Classical.choose_spec h1.1.nonempty_support
      obtain ⟨k, hk⟩ :=
        (h1.1.sameCycle (Equiv.Perm.mem_support.mp hv)
          (Equiv.Perm.mem_support.mp hcu)).exists_nat_pow_eq
      rw [← perm_pow_eq_cycleFactor_pow hc hv k] at hk
      exact Quotient.sound ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩
  exact hpart.symm.trans (by rw [hcyc, hfix])

/-! ### 0–0 Boundary Conditions and 5-Way Vertex Classification -/

/-- Extended predecessor of `i` under 0–0 boundary conditions: `j + 1` if `pred i = some j`,
and `0` if `i` has in-degree `0`. -/
def extPred {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Fin (n + 1) :=
  match G.pred i with | some j => j.succ | none => 0
theorem extPred_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.extPred i = match G.pred i with | some j => j.succ | none => 0 := by rfl
@[simp] theorem extPred_empty (n : ℕ) (i : Fin n) : (empty n).extPred i = 0 := by
  simp [extPred_def]
/-- Extended successor of `i` under 0–0 boundary conditions: `j + 1` if `succ i = some j`,
and `0` if `i` has out-degree `0`. -/
def extSucc {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Fin (n + 1) :=
  match G.succ i with | some j => j.succ | none => 0
theorem extSucc_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.extSucc i = match G.succ i with | some j => j.succ | none => 0 := by rfl
@[simp] theorem extSucc_empty (n : ℕ) (i : Fin n) : (empty n).extSucc i = 0 := by
  simp [extSucc_def]
/-- A vertex `i` is a peak if `extPred i < i.succ` and `extSucc i < i.succ`. -/
def isPeak {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Prop :=
  G.extPred i < i.succ ∧ G.extSucc i < i.succ
theorem isPeak_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isPeak i = (G.extPred i < i.succ ∧ G.extSucc i < i.succ) := by rfl
instance instDecidablePredIsPeak {n : ℕ} (G : LaguerreDigraph n) : DecidablePred G.isPeak :=
  fun i ↦ by rw [isPeak_def]; infer_instance
/-- A vertex `i` is a valley if `i.succ < extPred i` and `i.succ < extSucc i`. -/
def isValley {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Prop :=
  i.succ < G.extPred i ∧ i.succ < G.extSucc i
theorem isValley_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isValley i = (i.succ < G.extPred i ∧ i.succ < G.extSucc i) := by rfl
instance instDecidablePredIsValley {n : ℕ} (G : LaguerreDigraph n) : DecidablePred G.isValley :=
  fun i ↦ by rw [isValley_def]; infer_instance
/-- A vertex `i` is a double ascent if `extPred i < i.succ < extSucc i`. -/
def isDoubleAscent {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Prop :=
  G.extPred i < i.succ ∧ i.succ < G.extSucc i
theorem isDoubleAscent_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isDoubleAscent i = (G.extPred i < i.succ ∧ i.succ < G.extSucc i) := by rfl
instance instDecidablePredIsDoubleAscent {n : ℕ} (G : LaguerreDigraph n) :
    DecidablePred G.isDoubleAscent := fun i ↦ by rw [isDoubleAscent_def]; infer_instance
/-- A vertex `i` is a double descent if `extSucc i < i.succ < extPred i`. -/
def isDoubleDescent {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Prop :=
  i.succ < G.extPred i ∧ G.extSucc i < i.succ
theorem isDoubleDescent_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isDoubleDescent i = (i.succ < G.extPred i ∧ G.extSucc i < i.succ) := by rfl
instance instDecidablePredIsDoubleDescent {n : ℕ} (G : LaguerreDigraph n) :
    DecidablePred G.isDoubleDescent := fun i ↦ by rw [isDoubleDescent_def]; infer_instance
/-- A vertex `i` is a fixed point (loop) if `succ i = some i`. -/
def isFixedPoint {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) : Prop := G.succ i = some i
theorem isFixedPoint_def {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isFixedPoint i = (G.succ i = some i) := by rfl
instance instDecidablePredIsFixedPoint {n : ℕ} (G : LaguerreDigraph n) :
    DecidablePred G.isFixedPoint := fun i ↦ by rw [isFixedPoint_def]; infer_instance

theorem extPred_eq_succ_iff {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.extPred i = i.succ ↔ G.isFixedPoint i := by
  rw [extPred_def, isFixedPoint_def]
  cases hp : G.pred i with
  | none =>
    simp only [(Fin.succ_ne_zero i).symm, false_iff]
    intro h; have := (G.pred_eq_some_iff).mpr h; rw [hp] at this; cases this
  | some j =>
    simp only [Fin.succ_inj]
    exact ⟨fun h ↦ by subst h; exact (G.pred_eq_some_iff).mp hp,
      fun h ↦ G.succ_injective ((G.pred_eq_some_iff).mp hp) h⟩

theorem extSucc_eq_succ_iff {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.extSucc i = i.succ ↔ G.isFixedPoint i := by
  rw [extSucc_def, isFixedPoint_def]
  cases hs : G.succ i with
  | none => simp [(Fin.succ_ne_zero i).symm]
  | some j => simp [Fin.succ_inj]

theorem isFixedPoint_iff_ext {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isFixedPoint i ↔ G.extPred i = i.succ ∧ G.extSucc i = i.succ := by
  rw [extPred_eq_succ_iff, extSucc_eq_succ_iff, and_self]

theorem isFixedPoint_imp_isCyclicVertex {n : ℕ} (G : LaguerreDigraph n) {i : Fin n}
    (h : G.isFixedPoint i) : G.isCyclicVertex i := ⟨1, le_rfl, h⟩

/-- Every vertex satisfies at least one of the five 0–0 boundary classifications. -/
theorem vertex_classification {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    G.isPeak i ∨ G.isValley i ∨ G.isDoubleAscent i ∨ G.isDoubleDescent i ∨ G.isFixedPoint i := by
  by_cases hfp : G.isFixedPoint i
  · exact Or.inr (Or.inr (Or.inr (Or.inr hfp)))
  · have hne1 : G.extPred i ≠ i.succ := mt (G.extPred_eq_succ_iff i).mp hfp
    have hne2 : G.extSucc i ≠ i.succ := mt (G.extSucc_eq_succ_iff i).mp hfp
    rcases lt_or_gt_of_ne hne1 with hp | hp <;> rcases lt_or_gt_of_ne hne2 with hs | hs
    · exact Or.inl ⟨hp, hs⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hs⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hs⟩)))
    · exact Or.inr (Or.inl ⟨hp, hs⟩)

/-- The five 0–0 boundary vertex classes are pairwise disjoint. -/
theorem vertex_classification_disjoint {n : ℕ} (G : LaguerreDigraph n) (i : Fin n) :
    (G.isPeak i → ¬ G.isValley i ∧ ¬ G.isDoubleAscent i ∧ ¬ G.isDoubleDescent i ∧
        ¬ G.isFixedPoint i) ∧
    (G.isValley i → ¬ G.isDoubleAscent i ∧ ¬ G.isDoubleDescent i ∧ ¬ G.isFixedPoint i) ∧
    (G.isDoubleAscent i → ¬ G.isDoubleDescent i ∧ ¬ G.isFixedPoint i) ∧
    (G.isDoubleDescent i → ¬ G.isFixedPoint i) := by
  refine ⟨fun h ↦ ⟨fun h2 ↦ lt_asymm h.1 h2.1, fun h2 ↦ lt_asymm h.2 h2.2,
      fun h2 ↦ lt_asymm h.1 h2.1, fun h2 ↦ ne_of_lt h.1 ((G.extPred_eq_succ_iff i).mpr h2)⟩,
    fun h ↦ ⟨fun h2 ↦ lt_asymm h.1 h2.1, fun h2 ↦ lt_asymm h.2 h2.2,
      fun h2 ↦ ne_of_gt h.1 ((G.extPred_eq_succ_iff i).mpr h2)⟩,
    fun h ↦ ⟨fun h2 ↦ lt_asymm h.1 h2.1,
      fun h2 ↦ ne_of_lt h.1 ((G.extPred_eq_succ_iff i).mpr h2)⟩,
    fun h h2 ↦ ne_of_gt h.1 ((G.extPred_eq_succ_iff i).mpr h2)⟩

/-! ### Total, Cycle, and Path Vertex Counts -/

/-- Number of peaks in `G`. -/
def numPeaks {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{i : Fin n | G.isPeak i}
theorem numPeaks_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numPeaks = #{i : Fin n | G.isPeak i} := by rfl
/-- Number of valleys in `G`. -/
def numValleys {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{i : Fin n | G.isValley i}
theorem numValleys_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numValleys = #{i : Fin n | G.isValley i} := by rfl
/-- Number of double ascents in `G`. -/
def numDoubleAscents {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{i : Fin n | G.isDoubleAscent i}
theorem numDoubleAscents_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numDoubleAscents = #{i : Fin n | G.isDoubleAscent i} := by rfl
/-- Number of double descents in `G`. -/
def numDoubleDescents {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{i : Fin n | G.isDoubleDescent i}
theorem numDoubleDescents_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numDoubleDescents = #{i : Fin n | G.isDoubleDescent i} := by rfl
/-- Number of fixed points in `G`. -/
def numFixedPoints {n : ℕ} (G : LaguerreDigraph n) : ℕ := #{i : Fin n | G.isFixedPoint i}
theorem numFixedPoints_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numFixedPoints = #{i : Fin n | G.isFixedPoint i} := by rfl
theorem numFixedPoints_eq_edgesEq {n : ℕ} (G : LaguerreDigraph n) :
    G.numFixedPoints = G.edgesEq := by rfl
/-- Number of cycle peaks in `G`. -/
def numCyclePeaks {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isCyclicVertex i ∧ G.isPeak i}
theorem numCyclePeaks_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numCyclePeaks = #{i : Fin n | G.isCyclicVertex i ∧ G.isPeak i} := by rfl
/-- Number of cycle valleys in `G`. -/
def numCycleValleys {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isCyclicVertex i ∧ G.isValley i}
theorem numCycleValleys_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycleValleys = #{i : Fin n | G.isCyclicVertex i ∧ G.isValley i} := by rfl
/-- Number of cycle double ascents in `G`. -/
def numCycleDoubleAscents {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isCyclicVertex i ∧ G.isDoubleAscent i}
theorem numCycleDoubleAscents_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycleDoubleAscents = #{i : Fin n | G.isCyclicVertex i ∧ G.isDoubleAscent i} := by rfl
/-- Number of cycle double descents in `G`. -/
def numCycleDoubleDescents {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isCyclicVertex i ∧ G.isDoubleDescent i}
theorem numCycleDoubleDescents_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycleDoubleDescents = #{i : Fin n | G.isCyclicVertex i ∧ G.isDoubleDescent i} := by rfl
/-- Number of path peaks in `G`. -/
def numPathPeaks {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isPathVertex i ∧ G.isPeak i}
theorem numPathPeaks_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numPathPeaks = #{i : Fin n | G.isPathVertex i ∧ G.isPeak i} := by rfl
/-- Number of path valleys in `G`. -/
def numPathValleys {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isPathVertex i ∧ G.isValley i}
theorem numPathValleys_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numPathValleys = #{i : Fin n | G.isPathVertex i ∧ G.isValley i} := by rfl
/-- Number of path double ascents in `G`. -/
def numPathDoubleAscents {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isPathVertex i ∧ G.isDoubleAscent i}
theorem numPathDoubleAscents_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numPathDoubleAscents = #{i : Fin n | G.isPathVertex i ∧ G.isDoubleAscent i} := by rfl
/-- Number of path double descents in `G`. -/
def numPathDoubleDescents {n : ℕ} (G : LaguerreDigraph n) : ℕ :=
  #{i : Fin n | G.isPathVertex i ∧ G.isDoubleDescent i}
theorem numPathDoubleDescents_def {n : ℕ} (G : LaguerreDigraph n) :
    G.numPathDoubleDescents = #{i : Fin n | G.isPathVertex i ∧ G.isDoubleDescent i} := by rfl

private theorem card_cycle_add_path {n : ℕ} (G : LaguerreDigraph n) (p : Fin n → Prop)
    [DecidablePred p] :
    #{i : Fin n | G.isCyclicVertex i ∧ p i} + #{i : Fin n | G.isPathVertex i ∧ p i} =
      #{i : Fin n | p i} :=
  card_filter_add_of_partition _ _ _ (fun _ h1 h2 ↦ h2.1 h1.1)
    (fun i ↦ by rw [isPathVertex_def]; tauto)

theorem numCyclePeaks_add_numPathPeaks {n : ℕ} (G : LaguerreDigraph n) :
    G.numCyclePeaks + G.numPathPeaks = G.numPeaks := card_cycle_add_path G G.isPeak
theorem numCycleValleys_add_numPathValleys {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycleValleys + G.numPathValleys = G.numValleys := card_cycle_add_path G G.isValley
theorem numCycleDoubleAscents_add_numPathDoubleAscents {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycleDoubleAscents + G.numPathDoubleAscents = G.numDoubleAscents :=
  card_cycle_add_path G G.isDoubleAscent
theorem numCycleDoubleDescents_add_numPathDoubleDescents {n : ℕ} (G : LaguerreDigraph n) :
    G.numCycleDoubleDescents + G.numPathDoubleDescents = G.numDoubleDescents :=
  card_cycle_add_path G G.isDoubleDescent

@[simp] theorem numPeaks_empty (n : ℕ) : (empty n).numPeaks = n := by
  simp [numPeaks_def, isPeak_def]
@[simp] theorem numValleys_empty (n : ℕ) : (empty n).numValleys = 0 := by
  simp [numValleys_def, isValley_def]
@[simp] theorem numDoubleAscents_empty (n : ℕ) : (empty n).numDoubleAscents = 0 := by
  simp [numDoubleAscents_def, isDoubleAscent_def]
@[simp] theorem numDoubleDescents_empty (n : ℕ) : (empty n).numDoubleDescents = 0 := by
  simp [numDoubleDescents_def, isDoubleDescent_def]
@[simp] theorem numFixedPoints_empty (n : ℕ) : (empty n).numFixedPoints = 0 := by
  simp [numFixedPoints_def, isFixedPoint_def]
@[simp] theorem numCyclePeaks_empty (n : ℕ) : (empty n).numCyclePeaks = 0 := by
  rw [numCyclePeaks_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h; rcases h.1 with ⟨k, hk1, hku⟩
  cases k with | zero => omega | succ k => rw [iterSucc_succ', empty_succ] at hku; cases hku
@[simp] theorem numCycleValleys_empty (n : ℕ) : (empty n).numCycleValleys = 0 := by
  linarith [numCycleValleys_add_numPathValleys (empty n), numValleys_empty n]
@[simp] theorem numCycleDoubleAscents_empty (n : ℕ) : (empty n).numCycleDoubleAscents = 0 := by
  linarith [numCycleDoubleAscents_add_numPathDoubleAscents (empty n), numDoubleAscents_empty n]
@[simp] theorem numCycleDoubleDescents_empty (n : ℕ) : (empty n).numCycleDoubleDescents = 0 := by
  linarith [numCycleDoubleDescents_add_numPathDoubleDescents (empty n), numDoubleDescents_empty n]
@[simp] theorem numPathPeaks_empty (n : ℕ) : (empty n).numPathPeaks = n := by
  linarith [numCyclePeaks_add_numPathPeaks (empty n), numPeaks_empty n, numCyclePeaks_empty n]
@[simp] theorem numPathValleys_empty (n : ℕ) : (empty n).numPathValleys = 0 := by
  linarith [numCycleValleys_add_numPathValleys (empty n), numValleys_empty n]
@[simp] theorem numPathDoubleAscents_empty (n : ℕ) : (empty n).numPathDoubleAscents = 0 := by
  linarith [numCycleDoubleAscents_add_numPathDoubleAscents (empty n), numDoubleAscents_empty n]
@[simp] theorem numPathDoubleDescents_empty (n : ℕ) : (empty n).numPathDoubleDescents = 0 := by
  linarith [numCycleDoubleDescents_add_numPathDoubleDescents (empty n), numDoubleDescents_empty n]

/-! ### Structural Vertex-Edge Identities and Path-Peak Inequality -/

private theorem iterSucc_lt_of_succ_eq_none {n : ℕ} (G : LaguerreDigraph n) {u e : Fin n} {k : ℕ}
    (he : G.succ e = none) (hku : G.iterSucc k u = some e) : k < n := by
  have hall : ∀ j ≤ k, (G.iterSucc j u).isSome :=
    fun j hj ↦ iterSucc_isSome_of_le G hj (by rw [hku]; rfl)
  let f : Fin (k + 1) → Fin n := fun i ↦ (G.iterSucc i.val u).get (hall i.val (by omega))
  have hinj : Function.Injective f := by
    intro a b hfab; by_contra hab
    have hcyc : ∀ i j : Fin (k + 1), i < j → f i = f j → False := by
      intro i j hij hfij
      have hi : G.iterSucc i.val u = some (f i) := (Option.some_get _).symm
      have hj : G.iterSucc j.val u = some (f j) := (Option.some_get _).symm
      rw [← hfij, ← Nat.add_sub_cancel' (le_of_lt hij), iterSucc_add, hi, Option.bind_some] at hj
      have hcycf : G.isCyclicVertex (f i) := ⟨j.val - i.val, Nat.sub_pos_of_lt hij, hj⟩
      have hke : G.iterSucc (k - i.val) (f i) = some e := by
        rw [← Nat.add_sub_cancel' (show i.val ≤ k by omega), iterSucc_add, hi,
          Option.bind_some] at hku
        exact hku
      have hsome := (G.isCyclicVertex_iff_forall_isSome (f i)).mp hcycf (k - i.val + 1)
      rw [iterSucc_succ, hke, Option.bind_some, he] at hsome
      exact absurd hsome (by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · exact hcyc a b h hfab
    · exact hcyc b a h hfab.symm
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hle; omega

/-- Every directed path in a Laguerre digraph contains at least one path peak under 0–0
boundary conditions. -/
theorem numPaths_le_numPathPeaks {n : ℕ} (G : LaguerreDigraph n) :
    G.numPaths ≤ G.numPathPeaks := by
  classical
  rw [numPaths_def, numPathPeaks_def]
  let pathSet : Fin n → Finset (Fin n) :=
    fun e ↦ univ.filter fun u ↦ ∃ k ≤ n, G.iterSucc k u = some e
  have hne : ∀ e : Fin n, (pathSet e).Nonempty := fun e ↦
    ⟨e, by simp only [pathSet, mem_filter, mem_univ, true_and]; exact ⟨0, Nat.zero_le n, rfl⟩⟩
  let maxV : Fin n → Fin n := fun e ↦ (pathSet e).max' (hne e)
  refine Finset.card_le_card_of_injOn maxV ?_ ?_
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he ⊢
    have hmem : maxV e ∈ pathSet e := Finset.max'_mem (pathSet e) (hne e)
    obtain ⟨k, _, hke⟩ := (Finset.mem_filter.mp hmem).2
    have hpath : G.isPathVertex (maxV e) := by
      intro hcyc
      have hsome := (G.isCyclicVertex_iff_forall_isSome (maxV e)).mp hcyc (k + 1)
      rw [iterSucc_succ, hke, Option.bind_some, he] at hsome; simp at hsome
    refine ⟨hpath, ?_, ?_⟩
    · rw [extPred_def]
      cases hp : G.pred (maxV e) with
      | none => exact Fin.succ_pos _
      | some u =>
        have hsu : G.succ u = some (maxV e) := (G.pred_eq_some_iff).mp hp
        have hku : G.iterSucc (k + 1) u = some e := by
          rw [iterSucc_succ', hsu, Option.bind_some, hke]
        have hu_mem : u ∈ pathSet e := by
          simp only [pathSet, mem_filter, mem_univ, true_and]
          exact ⟨k + 1, le_of_lt (iterSucc_lt_of_succ_eq_none G he hku), hku⟩
        have hne_u : u ≠ maxV e := by
          rintro rfl; exact hpath (G.isFixedPoint_imp_isCyclicVertex hsu)
        exact Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne (Finset.le_max' _ u hu_mem) hne_u)
    · rw [extSucc_def]
      cases hs : G.succ (maxV e) with
      | none => exact Fin.succ_pos _
      | some v =>
        cases k with
        | zero =>
          simp only [iterSucc_zero, Option.some.injEq] at hke; rw [hke, he] at hs; cases hs
        | succ k' =>
          rw [iterSucc_succ', hs, Option.bind_some] at hke
          have hv_mem : v ∈ pathSet e := by
            simp only [pathSet, mem_filter, mem_univ, true_and]
            exact ⟨k', le_of_lt (iterSucc_lt_of_succ_eq_none G he hke), hke⟩
          have hne_v : v ≠ maxV e := by
            rintro rfl; exact hpath (G.isFixedPoint_imp_isCyclicVertex hs)
          exact Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne (Finset.le_max' _ v hv_mem) hne_v)
  · intro e₁ he₁ e₂ he₂ heq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at he₁ he₂
    have hm1 : maxV e₁ ∈ pathSet e₁ := Finset.max'_mem (pathSet e₁) (hne e₁)
    have hm2 : maxV e₂ ∈ pathSet e₂ := Finset.max'_mem (pathSet e₂) (hne e₂)
    obtain ⟨k₁, _, hk₁⟩ := (Finset.mem_filter.mp hm1).2
    obtain ⟨k₂, _, hk₂⟩ := (Finset.mem_filter.mp hm2).2
    rw [← heq] at hk₂
    have hcontra : ∀ a b : Fin n, G.succ a = none → ∀ j₁ j₂ : ℕ, j₁ < j₂ →
        G.iterSucc j₁ (maxV e₁) = some a → G.iterSucc j₂ (maxV e₁) = some b → False := by
      intro a b ha j₁ j₂ hlt h1 h2
      have hsub : j₁ + 1 + (j₂ - (j₁ + 1)) = j₂ := by omega
      rw [← hsub, iterSucc_add, iterSucc_succ, h1, Option.bind_some, ha] at h2; simp at h2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd hlt (fun h ↦ hcontra e₁ e₂ he₁ k₁ k₂ h hk₁ hk₂)
    · exact Option.some.inj (hk₁.symm.trans hk₂)
    · exact absurd hgt (fun h ↦ hcontra e₂ e₁ he₂ k₂ k₁ h hk₂ hk₁)

theorem numPaths_le_numPeaks {n : ℕ} (G : LaguerreDigraph n) : G.numPaths ≤ G.numPeaks := by
  linarith [G.numPaths_le_numPathPeaks, G.numCyclePeaks_add_numPathPeaks]

theorem numPeaks_add_numDoubleDescents_eq {n : ℕ} (G : LaguerreDigraph n) :
    G.numPeaks + G.numDoubleDescents = G.edgesLt + G.numPaths := by
  rw [numPeaks_def, numDoubleDescents_def, edgesLt_def, numPaths_def]
  have h1 := card_filter_add_of_partition G.isPeak G.isDoubleDescent
    (fun i ↦ G.extSucc i < i.succ)
    (fun i ha hb ↦ (G.vertex_classification_disjoint i).1 ha |>.2.2.1 hb)
    (fun i ↦ ⟨fun h ↦ h.elim (·.2) (·.2), fun hs ↦ by
      have hne : G.extPred i ≠ i.succ := fun hp ↦
        ne_of_lt hs ((G.extSucc_eq_succ_iff i).mpr ((G.extPred_eq_succ_iff i).mp hp))
      rcases lt_or_gt_of_ne hne with hp | hp <;> [exact Or.inl ⟨hp, hs⟩; exact Or.inr ⟨hp, hs⟩]⟩)
  have h2 := card_filter_add_of_partition
    (fun i : Fin n ↦ ∃ v, G.succ i = some v ∧ v < i) (fun i ↦ G.succ i = none)
    (fun i ↦ G.extSucc i < i.succ)
    (fun i ⟨_, hv, _⟩ hn ↦ by rw [hn] at hv; cases hv)
    (fun i ↦ by rw [extSucc_def]; cases G.succ i <;> simp [Fin.succ_lt_succ_iff])
  rw [h1, h2]

theorem numValleys_add_numDoubleAscents_eq {n : ℕ} (G : LaguerreDigraph n) :
    G.numValleys + G.numDoubleAscents = G.edgesGt := by
  rw [numValleys_def, numDoubleAscents_def, edgesGt_def]
  exact card_filter_add_of_partition G.isValley G.isDoubleAscent
    (fun i ↦ ∃ v, G.succ i = some v ∧ i < v)
    (fun i ha hb ↦ (G.vertex_classification_disjoint i).2.1 ha |>.1 hb)
    (fun i ↦ by
      have hlhs : G.isValley i ∨ G.isDoubleAscent i ↔ i.succ < G.extSucc i :=
        ⟨fun h ↦ h.elim (·.2) (·.2), fun hs ↦ by
          have hne : G.extPred i ≠ i.succ := fun hp ↦
            ne_of_gt hs ((G.extSucc_eq_succ_iff i).mpr ((G.extPred_eq_succ_iff i).mp hp))
          rcases lt_or_gt_of_ne hne with hp | hp
          · exact Or.inr ⟨hp, hs⟩
          · exact Or.inl ⟨hp, hs⟩⟩
      rw [hlhs, extSucc_def]; cases G.succ i <;> simp [Fin.succ_lt_succ_iff])

theorem numValleys_add_numDoubleDescents_eq {n : ℕ} (G : LaguerreDigraph n) :
    G.numValleys + G.numDoubleDescents = G.edgesLt := by
  rw [numValleys_def, numDoubleDescents_def, edgesLt_def,
    ← card_pred_rel_eq_succ_rel G (fun u i ↦ i < u)]
  exact card_filter_add_of_partition G.isValley G.isDoubleDescent
    (fun i ↦ ∃ u, G.pred i = some u ∧ i < u)
    (fun i ha hb ↦ (G.vertex_classification_disjoint i).2.1 ha |>.2.1 hb)
    (fun i ↦ by
      have hlhs : G.isValley i ∨ G.isDoubleDescent i ↔ i.succ < G.extPred i :=
        ⟨fun h ↦ h.elim (·.1) (·.1), fun hp ↦ by
          have hne : G.extSucc i ≠ i.succ := fun hs ↦
            ne_of_gt hp ((G.extPred_eq_succ_iff i).mpr ((G.extSucc_eq_succ_iff i).mp hs))
          rcases lt_or_gt_of_ne hne with hs | hs
          · exact Or.inr ⟨hp, hs⟩
          · exact Or.inl ⟨hp, hs⟩⟩
      rw [hlhs, extPred_def]; cases G.pred i <;> simp [Fin.succ_lt_succ_iff])

theorem numPeaks_add_numDoubleAscents_eq {n : ℕ} (G : LaguerreDigraph n) :
    G.numPeaks + G.numDoubleAscents = G.edgesGt + G.numPaths := by
  rw [← G.card_pred_eq_none_eq_numPaths, numPeaks_def, numDoubleAscents_def, edgesGt_def,
    ← card_pred_rel_eq_succ_rel G (fun u i ↦ u < i)]
  have h1 := card_filter_add_of_partition G.isPeak G.isDoubleAscent
    (fun i ↦ G.extPred i < i.succ)
    (fun i ha hb ↦ (G.vertex_classification_disjoint i).1 ha |>.2.1 hb)
    (fun i ↦ ⟨fun h ↦ h.elim (·.1) (·.1), fun hp ↦ by
      have hne : G.extSucc i ≠ i.succ := fun hs ↦
        ne_of_lt hp ((G.extPred_eq_succ_iff i).mpr ((G.extSucc_eq_succ_iff i).mp hs))
      rcases lt_or_gt_of_ne hne with hs | hs <;> [exact Or.inl ⟨hp, hs⟩; exact Or.inr ⟨hp, hs⟩]⟩)
  have h2 := card_filter_add_of_partition
    (fun i : Fin n ↦ ∃ u, G.pred i = some u ∧ u < i) (fun i ↦ G.pred i = none)
    (fun i ↦ G.extPred i < i.succ)
    (fun i ⟨_, hu, _⟩ hn ↦ by rw [hn] at hu; cases hu)
    (fun i ↦ by rw [extPred_def]; cases G.pred i <;> simp [Fin.succ_lt_succ_iff])
  rw [h1, h2]

end LaguerreDigraph

/-! ### Univariate Laguerre Coefficient Matrix and Polynomials -/

section UnivariateLaguerre

variable {R : Type*} [CommRing R]

/-- The univariate Laguerre coefficient matrix `L^(α)` with entries
`L^(α)_{n, k} = C(n, k) * (1 + α + k)^{\overline{n - k}}`. -/
noncomputable def laguerreCoeffMatrix (α : R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ (n.choose k : R) * (ascPochhammer R (n - k)).eval (1 + α + (k : R))

theorem laguerreCoeffMatrix_def (α : R) : laguerreCoeffMatrix α = Matrix.of fun n k ↦
    (n.choose k : R) * (ascPochhammer R (n - k)).eval (1 + α + (k : R)) := by rfl

@[simp] theorem laguerreCoeffMatrix_apply (α : R) (n k : ℕ) : laguerreCoeffMatrix α n k =
    (n.choose k : R) * (ascPochhammer R (n - k)).eval (1 + α + (k : R)) := by rfl

theorem isLowerTriangular_laguerreCoeffMatrix (α : R) :
    (laguerreCoeffMatrix α).IsLowerTriangular := fun _ _ hnk ↦ by
  simp [Nat.choose_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk)]

theorem laguerreCoeffMatrix_diag (α : R) (n : ℕ) : laguerreCoeffMatrix α n n = 1 := by simp

theorem laguerreCoeffMatrix_eq_descPochhammer (α : R) {n k : ℕ} (hkn : k ≤ n) :
    laguerreCoeffMatrix α n k =
      (n.choose k : R) * (descPochhammer R (n - k)).eval ((n : R) + α) := by
  rw [laguerreCoeffMatrix_apply, descPochhammer_eval_eq_ascPochhammer]
  congr 2; rw [Nat.cast_sub hkn]; ring

private theorem factorial_mul_ascPochhammer_nat (k m : ℕ) :
    k.factorial * (ascPochhammer ℕ m).eval (k + 1) = (k + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_id, ← mul_assoc, ih]
    have h : k + 1 + m = k + m + 1 := by omega
    rw [h, mul_comm, ← Nat.factorial_succ, Nat.add_assoc]

theorem laguerreCoeffMatrix_neg_one (n k : ℕ) :
    laguerreCoeffMatrix (-1 : R) n k = (Nat.lahNumber n k : R) := by
  rw [laguerreCoeffMatrix_apply]
  have h1 : (1 : R) + (-1 : R) + (k : R) = (k : R) := by ring
  rw [h1]
  by_cases hkn : k ≤ n
  · cases k with
    | zero => cases n with | zero => simp | succ n => simp [Nat.lahNumber_succ_zero]
    | succ k =>
      have hnat : n.choose (k + 1) * (ascPochhammer ℕ (n - (k + 1))).eval (k + 1) =
          Nat.lahNumber n (k + 1) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k + 1))
        rw [Nat.factorial_mul_lahNumber (by omega) (Nat.succ_pos k)]
        have hfact : k.factorial * (ascPochhammer ℕ (n - (k + 1))).eval (k + 1) =
            (n - 1).factorial := by
          have h := factorial_mul_ascPochhammer_nat k (n - (k + 1))
          have hadd : k + (n - (k + 1)) = n - 1 := by omega
          rwa [hadd] at h
        have hchoose : (k + 1) * n.choose (k + 1) = n * (n - 1).choose k := by
          cases n with
          | zero => omega
          | succ m => simpa [mul_comm] using (Nat.add_one_mul_choose_eq m k).symm
        calc (k + 1).factorial *
              (n.choose (k + 1) * (ascPochhammer ℕ (n - (k + 1))).eval (k + 1))
            = ((k + 1) * n.choose (k + 1)) *
                (k.factorial * (ascPochhammer ℕ (n - (k + 1))).eval (k + 1)) := by
              rw [Nat.factorial_succ]; ring
          _ = (n * (n - 1).choose k) * (n - 1).factorial := by rw [hchoose, hfact]
          _ = (n * (n - 1).factorial) * (n - 1).choose k := by ring
          _ = n.factorial * (n - 1).choose k := by
              cases n with | zero => omega | succ m => simp [Nat.factorial_succ]
      rw [← hnat, Nat.cast_mul, ← ascPochhammer_eval_cast]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.lahNumber_eq_zero_of_lt hlt]

/-- The monic unsigned Laguerre polynomial `L_n^(α)(x) = ∑_{k=0}^n L^(α)_{n, k} x^k`. -/
noncomputable def monicUnsignedLaguerre (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (laguerreCoeffMatrix α n k) * Polynomial.X ^ k

theorem monicUnsignedLaguerre_def (α : R) (n : ℕ) : monicUnsignedLaguerre α n =
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (laguerreCoeffMatrix α n k) * Polynomial.X ^ k :=
  by rfl

@[simp] theorem coeff_monicUnsignedLaguerre (α : R) (n k : ℕ) :
    (monicUnsignedLaguerre α n).coeff k = laguerreCoeffMatrix α n k := by
  rw [monicUnsignedLaguerre_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (isLowerTriangular_laguerreCoeffMatrix α
      (OrderDual.toDual_lt_toDual.mpr (by omega : n < k))).symm

@[simp] theorem monicUnsignedLaguerre_zero (α : R) : monicUnsignedLaguerre α 0 = 1 := by
  simp [monicUnsignedLaguerre_def]

theorem monicUnsignedLaguerre_one (α : R) :
    monicUnsignedLaguerre α 1 = Polynomial.C (1 + α) + Polynomial.X := by
  rw [monicUnsignedLaguerre_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [ascPochhammer_one]

theorem monicUnsignedLaguerre_neg_one_eq_lahBellPoly (n : ℕ) :
    monicUnsignedLaguerre (-1 : R) n = Polynomial.lahBellPoly R n := by
  ext k
  rw [coeff_monicUnsignedLaguerre, Polynomial.coeff_lahBellPoly, laguerreCoeffMatrix_neg_one]

theorem monicUnsignedLaguerre_monic (α : R) (n : ℕ) : (monicUnsignedLaguerre α n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hle : (monicUnsignedLaguerre α n).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [coeff_monicUnsignedLaguerre]
    exact isLowerTriangular_laguerreCoeffMatrix α (OrderDual.toDual_lt_toDual.mpr hk)
  by_cases htriv : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one htriv.symm
    exact Subsingleton.elim _ _
  · have hdeg : (monicUnsignedLaguerre α n).natDegree = n :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by simpa using htriv))
    rw [hdeg, coeff_monicUnsignedLaguerre, laguerreCoeffMatrix_diag]

/-- The reversed monic unsigned Laguerre polynomial
`L̄_n^(α)(x) = ∑_{k=0}^n L^(α)_{n, k} x^{n - k}`. -/
noncomputable def revMonicUnsignedLaguerre (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (laguerreCoeffMatrix α n k) * Polynomial.X ^ (n - k)

theorem revMonicUnsignedLaguerre_def (α : R) (n : ℕ) : revMonicUnsignedLaguerre α n =
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (laguerreCoeffMatrix α n k) * Polynomial.X ^ (n - k) := by rfl

@[simp] theorem coeff_revMonicUnsignedLaguerre (α : R) (n k : ℕ) :
    (revMonicUnsignedLaguerre α n).coeff k =
      if k ≤ n then laguerreCoeffMatrix α n (n - k) else 0 := by
  rw [revMonicUnsignedLaguerre_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hkn
  · rw [Finset.sum_eq_single (n - k)]
    · simp [Nat.sub_sub_self hkn]
    · intro b hb hne
      have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hne' : k ≠ n - b := by omega
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hne' : k ≠ n - b := by omega
    simp [hne']

theorem revMonicUnsignedLaguerre_eq_sum_descPochhammer (α : R) (n : ℕ) :
    revMonicUnsignedLaguerre α n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose j : R) * (descPochhammer R j).eval ((n : R) + α)) *
          Polynomial.X ^ j := by
  rw [revMonicUnsignedLaguerre_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [hsub1, hsub2, laguerreCoeffMatrix_eq_descPochhammer α (Nat.sub_le n j), hsub2,
    Nat.choose_symm hjn]

end UnivariateLaguerre

/-! ### Multivariate Laguerre Coefficient Matrices -/

section MultivariateLaguerre

variable {R : Type*} [CommRing R]

private theorem sum_filter_numPaths_eq_zero_of_lt {n k : ℕ} (hnk : n < k)
    (w : LaguerreDigraph n → R) :
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k), w G = 0 :=
  Finset.sum_eq_zero fun G hG ↦ by linarith [(Finset.mem_filter.mp hG).2, G.numPaths_le]

private theorem sum_filter_numPaths_self (n : ℕ) (w : LaguerreDigraph n → R) :
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = n), w G =
      w (LaguerreDigraph.empty n) := by
  have hf : (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = n) =
      {LaguerreDigraph.empty n} := by ext G; simp [LaguerreDigraph.numPaths_eq_self_iff]
  rw [hf, Finset.sum_singleton]

/-- The first multivariate Laguerre coefficient matrix `L^(α)(v_-, v_0, v_+)`, weighting
Laguerre digraphs by decreasing edges `e_-`, loops `e_0`, increasing edges `e_+`, and cycles. -/
def firstMultivariateLaguerreMatrix (α v_neg v_zero v_pos : R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
      v_neg ^ G.edgesLt * v_zero ^ G.edgesEq * v_pos ^ G.edgesGt * (1 + α) ^ G.numCycles

theorem firstMultivariateLaguerreMatrix_def (α v_neg v_zero v_pos : R) :
    firstMultivariateLaguerreMatrix α v_neg v_zero v_pos = Matrix.of fun n k ↦
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        v_neg ^ G.edgesLt * v_zero ^ G.edgesEq * v_pos ^ G.edgesGt * (1 + α) ^ G.numCycles :=
  by rfl

@[simp] theorem firstMultivariateLaguerreMatrix_apply (α v_neg v_zero v_pos : R) (n k : ℕ) :
    firstMultivariateLaguerreMatrix α v_neg v_zero v_pos n k =
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        v_neg ^ G.edgesLt * v_zero ^ G.edgesEq * v_pos ^ G.edgesGt * (1 + α) ^ G.numCycles :=
  by rfl

theorem isLowerTriangular_firstMultivariateLaguerreMatrix (α v_neg v_zero v_pos : R) :
    (firstMultivariateLaguerreMatrix α v_neg v_zero v_pos).IsLowerTriangular := fun _ _ hnk ↦
  sum_filter_numPaths_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk) _

theorem firstMultivariateLaguerreMatrix_diag (α v_neg v_zero v_pos : R) (n : ℕ) :
    firstMultivariateLaguerreMatrix α v_neg v_zero v_pos n n = 1 := by
  rw [firstMultivariateLaguerreMatrix_apply, sum_filter_numPaths_self]; simp
/-- The second multivariate Laguerre coefficient matrix `L̂^(α)(y_p, y_v, y_da, y_dd, y_fp)`,
weighting vertices by 0–0 boundary classifications and cycles by `1 + α`. -/
def secondMultivariateLaguerreMatrix (α yp yv yda ydd yfp : R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
      yp ^ G.numPeaks * yv ^ G.numValleys * yda ^ G.numDoubleAscents *
        ydd ^ G.numDoubleDescents * yfp ^ G.numFixedPoints * (1 + α) ^ G.numCycles
theorem secondMultivariateLaguerreMatrix_def (α yp yv yda ydd yfp : R) :
    secondMultivariateLaguerreMatrix α yp yv yda ydd yfp = Matrix.of fun n k ↦
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ G.numPeaks * yv ^ G.numValleys * yda ^ G.numDoubleAscents *
          ydd ^ G.numDoubleDescents * yfp ^ G.numFixedPoints * (1 + α) ^ G.numCycles := by rfl
@[simp] theorem secondMultivariateLaguerreMatrix_apply (α yp yv yda ydd yfp : R) (n k : ℕ) :
    secondMultivariateLaguerreMatrix α yp yv yda ydd yfp n k =
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ G.numPeaks * yv ^ G.numValleys * yda ^ G.numDoubleAscents *
          ydd ^ G.numDoubleDescents * yfp ^ G.numFixedPoints * (1 + α) ^ G.numCycles := by rfl
/-- The flat second multivariate Laguerre coefficient matrix `L̂^(α)♭`, removing the guaranteed
factor `y_p^k` coming from the `k` paths. -/
def secondMultivariateLaguerreFlatMatrix (α yp yv yda ydd yfp : R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
      yp ^ (G.numPeaks - k) * yv ^ G.numValleys * yda ^ G.numDoubleAscents *
        ydd ^ G.numDoubleDescents * yfp ^ G.numFixedPoints * (1 + α) ^ G.numCycles
theorem secondMultivariateLaguerreFlatMatrix_def (α yp yv yda ydd yfp : R) :
    secondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp = Matrix.of fun n k ↦
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ (G.numPeaks - k) * yv ^ G.numValleys * yda ^ G.numDoubleAscents *
          ydd ^ G.numDoubleDescents * yfp ^ G.numFixedPoints * (1 + α) ^ G.numCycles := by rfl
@[simp] theorem secondMultivariateLaguerreFlatMatrix_apply (α yp yv yda ydd yfp : R) (n k : ℕ) :
    secondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp n k =
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ (G.numPeaks - k) * yv ^ G.numValleys * yda ^ G.numDoubleAscents *
          ydd ^ G.numDoubleDescents * yfp ^ G.numFixedPoints * (1 + α) ^ G.numCycles := by rfl
theorem isLowerTriangular_secondMultivariateLaguerreFlatMatrix (α yp yv yda ydd yfp : R) :
    (secondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp).IsLowerTriangular := fun _ _ hnk ↦
  sum_filter_numPaths_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk) _
theorem secondMultivariateLaguerreFlatMatrix_diag (α yp yv yda ydd yfp : R) (n : ℕ) :
    secondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp n n = 1 := by
  rw [secondMultivariateLaguerreFlatMatrix_apply, sum_filter_numPaths_self]; simp

theorem secondMultivariateLaguerreMatrix_eq_mul_flat (α yp yv yda ydd yfp : R) (n k : ℕ) :
    secondMultivariateLaguerreMatrix α yp yv yda ydd yfp n k =
      secondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp n k * yp ^ k := by
  rw [secondMultivariateLaguerreMatrix_apply, secondMultivariateLaguerreFlatMatrix_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hle : k ≤ G.numPeaks := (Finset.mem_filter.mp hG).2 ▸ G.numPaths_le_numPeaks
  conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

theorem secondMultivariateLaguerreFlatMatrix_spec_first_left (α v_neg v_zero v_pos : R) :
    secondMultivariateLaguerreFlatMatrix α v_neg v_pos v_pos v_neg v_zero =
      firstMultivariateLaguerreMatrix α v_neg v_zero v_pos := by
  ext n k
  rw [secondMultivariateLaguerreFlatMatrix_apply, firstMultivariateLaguerreMatrix_apply]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hk : G.numPaths = k := (Finset.mem_filter.mp hG).2
  have hle : k ≤ G.numPeaks := hk ▸ G.numPaths_le_numPeaks
  have h1 : G.numPeaks - k + G.numDoubleDescents = G.edgesLt := by
    have := G.numPeaks_add_numDoubleDescents_eq; omega
  rw [← h1, ← G.numValleys_add_numDoubleAscents_eq, ← G.numFixedPoints_eq_edgesEq]
  simp only [pow_add]; ring

theorem secondMultivariateLaguerreFlatMatrix_spec_first_right (α v_neg v_zero v_pos : R) :
    secondMultivariateLaguerreFlatMatrix α v_pos v_neg v_pos v_neg v_zero =
      firstMultivariateLaguerreMatrix α v_neg v_zero v_pos := by
  ext n k
  rw [secondMultivariateLaguerreFlatMatrix_apply, firstMultivariateLaguerreMatrix_apply]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hk : G.numPaths = k := (Finset.mem_filter.mp hG).2
  have hle : k ≤ G.numPeaks := hk ▸ G.numPaths_le_numPeaks
  have h1 : G.numPeaks - k + G.numDoubleAscents = G.edgesGt := by
    have := G.numPeaks_add_numDoubleAscents_eq; omega
  rw [← h1, ← G.numValleys_add_numDoubleDescents_eq, ← G.numFixedPoints_eq_edgesEq]
  simp only [pow_add]; ring

theorem secondMultivariateLaguerreMatrix_spec_first_left (α v_neg v_zero v_pos : R) (n k : ℕ) :
    secondMultivariateLaguerreMatrix α v_neg v_pos v_pos v_neg v_zero n k =
      firstMultivariateLaguerreMatrix α v_neg v_zero v_pos n k * v_neg ^ k := by
  rw [secondMultivariateLaguerreMatrix_eq_mul_flat,
    secondMultivariateLaguerreFlatMatrix_spec_first_left]

theorem secondMultivariateLaguerreMatrix_spec_first_right (α v_neg v_zero v_pos : R) (n k : ℕ) :
    secondMultivariateLaguerreMatrix α v_pos v_neg v_pos v_neg v_zero n k =
      firstMultivariateLaguerreMatrix α v_neg v_zero v_pos n k * v_pos ^ k := by
  rw [secondMultivariateLaguerreMatrix_eq_mul_flat,
    secondMultivariateLaguerreFlatMatrix_spec_first_right]

/-- The generalized 9-variable second multivariate Laguerre coefficient matrix `L̃^(α)`,
assigning separate weights `(y_p, y_v, y_da, y_dd, y_fp)` to cycle vertices and
`(z_p, z_v, z_da, z_dd)` to path vertices. -/
def genSecondMultivariateLaguerreMatrix (α yp yv yda ydd yfp zp zv zda zdd : R) :
    Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
      yp ^ G.numCyclePeaks * yv ^ G.numCycleValleys * yda ^ G.numCycleDoubleAscents *
        ydd ^ G.numCycleDoubleDescents * yfp ^ G.numFixedPoints *
        zp ^ G.numPathPeaks * zv ^ G.numPathValleys * zda ^ G.numPathDoubleAscents *
        zdd ^ G.numPathDoubleDescents * (1 + α) ^ G.numCycles

theorem genSecondMultivariateLaguerreMatrix_def (α yp yv yda ydd yfp zp zv zda zdd : R) :
    genSecondMultivariateLaguerreMatrix α yp yv yda ydd yfp zp zv zda zdd = Matrix.of fun n k ↦
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ G.numCyclePeaks * yv ^ G.numCycleValleys * yda ^ G.numCycleDoubleAscents *
          ydd ^ G.numCycleDoubleDescents * yfp ^ G.numFixedPoints *
          zp ^ G.numPathPeaks * zv ^ G.numPathValleys * zda ^ G.numPathDoubleAscents *
          zdd ^ G.numPathDoubleDescents * (1 + α) ^ G.numCycles := by rfl

@[simp] theorem genSecondMultivariateLaguerreMatrix_apply
    (α yp yv yda ydd yfp zp zv zda zdd : R) (n k : ℕ) :
    genSecondMultivariateLaguerreMatrix α yp yv yda ydd yfp zp zv zda zdd n k =
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ G.numCyclePeaks * yv ^ G.numCycleValleys * yda ^ G.numCycleDoubleAscents *
          ydd ^ G.numCycleDoubleDescents * yfp ^ G.numFixedPoints *
          zp ^ G.numPathPeaks * zv ^ G.numPathValleys * zda ^ G.numPathDoubleAscents *
          zdd ^ G.numPathDoubleDescents * (1 + α) ^ G.numCycles := by rfl

/-- The flat generalized 9-variable second multivariate Laguerre coefficient matrix `L̃^(α)♭`,
removing the guaranteed factor `z_p^k` coming from path peaks. -/
def genSecondMultivariateLaguerreFlatMatrix (α yp yv yda ydd yfp zp zv zda zdd : R) :
    Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
      yp ^ G.numCyclePeaks * yv ^ G.numCycleValleys * yda ^ G.numCycleDoubleAscents *
        ydd ^ G.numCycleDoubleDescents * yfp ^ G.numFixedPoints *
        zp ^ (G.numPathPeaks - k) * zv ^ G.numPathValleys * zda ^ G.numPathDoubleAscents *
        zdd ^ G.numPathDoubleDescents * (1 + α) ^ G.numCycles

theorem genSecondMultivariateLaguerreFlatMatrix_def (α yp yv yda ydd yfp zp zv zda zdd : R) :
    genSecondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp zp zv zda zdd =
      Matrix.of fun n k ↦
        ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
          yp ^ G.numCyclePeaks * yv ^ G.numCycleValleys * yda ^ G.numCycleDoubleAscents *
            ydd ^ G.numCycleDoubleDescents * yfp ^ G.numFixedPoints *
            zp ^ (G.numPathPeaks - k) * zv ^ G.numPathValleys * zda ^ G.numPathDoubleAscents *
            zdd ^ G.numPathDoubleDescents * (1 + α) ^ G.numCycles := by rfl

@[simp] theorem genSecondMultivariateLaguerreFlatMatrix_apply
    (α yp yv yda ydd yfp zp zv zda zdd : R) (n k : ℕ) :
    genSecondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp zp zv zda zdd n k =
      ∑ G ∈ (Finset.univ : Finset (LaguerreDigraph n)).filter (fun G ↦ G.numPaths = k),
        yp ^ G.numCyclePeaks * yv ^ G.numCycleValleys * yda ^ G.numCycleDoubleAscents *
          ydd ^ G.numCycleDoubleDescents * yfp ^ G.numFixedPoints *
          zp ^ (G.numPathPeaks - k) * zv ^ G.numPathValleys * zda ^ G.numPathDoubleAscents *
          zdd ^ G.numPathDoubleDescents * (1 + α) ^ G.numCycles := by rfl

theorem isLowerTriangular_genSecondMultivariateLaguerreFlatMatrix
    (α yp yv yda ydd yfp zp zv zda zdd : R) :
    (genSecondMultivariateLaguerreFlatMatrix
      α yp yv yda ydd yfp zp zv zda zdd).IsLowerTriangular :=
  fun _ _ hnk ↦ sum_filter_numPaths_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk) _

theorem genSecondMultivariateLaguerreFlatMatrix_diag
    (α yp yv yda ydd yfp zp zv zda zdd : R) (n : ℕ) :
    genSecondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp zp zv zda zdd n n = 1 := by
  rw [genSecondMultivariateLaguerreFlatMatrix_apply, sum_filter_numPaths_self]; simp

theorem genSecondMultivariateLaguerreMatrix_eq_mul_flat
    (α yp yv yda ydd yfp zp zv zda zdd : R) (n k : ℕ) :
    genSecondMultivariateLaguerreMatrix α yp yv yda ydd yfp zp zv zda zdd n k =
      genSecondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp zp zv zda zdd n k * zp ^ k := by
  rw [genSecondMultivariateLaguerreMatrix_apply, genSecondMultivariateLaguerreFlatMatrix_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hle : k ≤ G.numPathPeaks := (Finset.mem_filter.mp hG).2 ▸ G.numPaths_le_numPathPeaks
  conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

theorem genSecondMultivariateLaguerreMatrix_same_weights (α yp yv yda ydd yfp : R) :
    genSecondMultivariateLaguerreMatrix α yp yv yda ydd yfp yp yv yda ydd =
      secondMultivariateLaguerreMatrix α yp yv yda ydd yfp := by
  ext n k
  rw [genSecondMultivariateLaguerreMatrix_apply, secondMultivariateLaguerreMatrix_apply]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [← G.numCyclePeaks_add_numPathPeaks, ← G.numCycleValleys_add_numPathValleys,
    ← G.numCycleDoubleAscents_add_numPathDoubleAscents,
    ← G.numCycleDoubleDescents_add_numPathDoubleDescents]
  simp only [pow_add]; ring

theorem genSecondMultivariateLaguerreFlatMatrix_same_weights (α yp yv yda ydd yfp : R) :
    genSecondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp yp yv yda ydd =
      secondMultivariateLaguerreFlatMatrix α yp yv yda ydd yfp := by
  ext n k
  rw [genSecondMultivariateLaguerreFlatMatrix_apply, secondMultivariateLaguerreFlatMatrix_apply]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hle : k ≤ G.numPathPeaks := (Finset.mem_filter.mp hG).2 ▸ G.numPaths_le_numPathPeaks
  have hsub : G.numCyclePeaks + (G.numPathPeaks - k) = G.numPeaks - k := by
    have := G.numCyclePeaks_add_numPathPeaks; omega
  rw [← hsub, ← G.numCycleValleys_add_numPathValleys,
    ← G.numCycleDoubleAscents_add_numPathDoubleAscents,
    ← G.numCycleDoubleDescents_add_numPathDoubleDescents]
  simp only [pow_add]; ring

end MultivariateLaguerre

/-! ### Non-Degenerate Concrete Witnesses -/

/-- A concrete Laguerre digraph on `Fin 3` containing both a 2-cycle `0 ↔ 1` and an isolated
path vertex `2`, certifying simultaneous non-vacuity of cycle and path statistics. -/
theorem exists_laguerreDigraph_cycle_and_path_witness :
    ∃ G : LaguerreDigraph 3,
      G.numEdges = 2 ∧ G.numPaths = 1 ∧ G.numCycles = 1 ∧
      G.edgesLt = 1 ∧ G.edgesEq = 0 ∧ G.edgesGt = 1 ∧
      G.numCyclePeaks = 1 ∧ G.numCycleValleys = 1 ∧ G.numPathPeaks = 1 := by
  let G : LaguerreDigraph 3 :=
    { succ := fun | ⟨0, _⟩ => some ⟨1, by omega⟩ | ⟨1, _⟩ => some ⟨0, by omega⟩ | ⟨2, _⟩ => none
      succ_injective := by intro u v w hu hv; fin_cases u <;> fin_cases v <;> simp_all }
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Concrete evaluation of `laguerreCoeffMatrix` at `n = 2` and `n = 3`. -/
theorem laguerreCoeffMatrix_witness_int :
    laguerreCoeffMatrix (0 : ℤ) 2 0 = 2 ∧ laguerreCoeffMatrix (0 : ℤ) 2 1 = 4 ∧
    laguerreCoeffMatrix (0 : ℤ) 3 1 = 18 ∧ laguerreCoeffMatrix (-1 : ℤ) 3 2 = 6 := by
  refine ⟨by simp [ascPochhammer_succ_right], by simp [ascPochhammer_succ_right],
    by simp [ascPochhammer_succ_right], by rw [laguerreCoeffMatrix_neg_one]; decide⟩

/-- Concrete evaluation of `firstMultivariateLaguerreMatrix` at `n = 2, k = 1` over `ℤ`,
exhibiting all three edge types and nontrivial cycle weighting. -/
theorem firstMultivariateLaguerreMatrix_witness_two_one (α v_neg v_zero v_pos : ℤ) :
    firstMultivariateLaguerreMatrix α v_neg v_zero v_pos 2 1 =
      v_neg + v_pos + 2 * v_zero * (1 + α) := by
  rw [firstMultivariateLaguerreMatrix_apply]
  let g_gt : LaguerreDigraph 2 :=
    ⟨fun | ⟨0, _⟩ => some ⟨1, by omega⟩ | ⟨1, _⟩ => none,
      by intro u v w hu hv; fin_cases u <;> fin_cases v <;> simp_all⟩
  let g_lt : LaguerreDigraph 2 :=
    ⟨fun | ⟨0, _⟩ => none | ⟨1, _⟩ => some ⟨0, by omega⟩,
      by intro u v w hu hv; fin_cases u <;> fin_cases v <;> simp_all⟩
  let g_eq0 : LaguerreDigraph 2 :=
    ⟨fun | ⟨0, _⟩ => some ⟨0, by omega⟩ | ⟨1, _⟩ => none,
      by intro u v w hu hv; fin_cases u <;> fin_cases v <;> simp_all⟩
  let g_eq1 : LaguerreDigraph 2 :=
    ⟨fun | ⟨0, _⟩ => none | ⟨1, _⟩ => some ⟨1, by omega⟩,
      by intro u v w hu hv; fin_cases u <;> fin_cases v <;> simp_all⟩
  have hfilt : (Finset.univ : Finset (LaguerreDigraph 2)).filter (fun G ↦ G.numPaths = 1) =
      {g_gt, g_lt, g_eq0, g_eq1} := by
    ext G; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      cases h0' : G.succ 0 with
      | none =>
        cases h1' : G.succ 1 with
        | none =>
          have h2 : G.numPaths = 2 := by
            rw [LaguerreDigraph.numPaths_def]
            have hu : (univ.filter fun u : Fin 2 ↦ G.succ u = none) = univ := by
              ext u; fin_cases u <;> simp [h0', h1']
            simp [hu]
          omega
        | some v =>
          fin_cases v
          · right; left; ext u; fin_cases u <;> simp [g_lt, h0', h1']
          · right; right; right; ext u; fin_cases u <;> simp [g_eq1, h0', h1']
      | some v =>
        cases h1' : G.succ 1 with
        | none =>
          fin_cases v
          · right; right; left; ext u; fin_cases u <;> simp [g_eq0, h0', h1']
          · left; ext u; fin_cases u <;> simp [g_gt, h0', h1']
        | some w =>
          have h0 : G.numPaths = 0 := by
            rw [LaguerreDigraph.numPaths_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _; fin_cases u <;> simp [h0', h1']
          omega
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have e : (g_gt.edgesLt = 0 ∧ g_gt.edgesEq = 0 ∧ g_gt.edgesGt = 1 ∧ g_gt.numCycles = 0) ∧
      (g_lt.edgesLt = 1 ∧ g_lt.edgesEq = 0 ∧ g_lt.edgesGt = 0 ∧ g_lt.numCycles = 0) ∧
      (g_eq0.edgesLt = 0 ∧ g_eq0.edgesEq = 1 ∧ g_eq0.edgesGt = 0 ∧ g_eq0.numCycles = 1) ∧
      (g_eq1.edgesLt = 0 ∧ g_eq1.edgesEq = 1 ∧ g_eq1.edgesGt = 0 ∧ g_eq1.numCycles = 1) := by
    decide
  simp only [e]; ring

end Combinatorics

end
