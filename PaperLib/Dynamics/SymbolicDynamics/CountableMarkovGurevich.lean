/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic

/-!
# Countable Topological Markov Shifts: Gurevich Entropy, Pressure, and Ruelle Operators

Combinatorial path counts in `ℕ∞`, Vere-Jones convergence radius independence under strong
connectedness, Gurevich topological entropy, periodic-orbit partition functions in `ℝ≥0∞`,
Gurevich topological pressure, Ruelle transfer operators, admissibility and summable variations of
potentials, and locally finite tridiagonal counterexamples showing that topological mixing,
admissibility, and summable variations alone do not guarantee finite Gurevich pressure or
boundedness of `L_ψ 1`.

All results are proved under standard Lean axioms.

## Main declarations
- Path counts and Vere-Jones radius: `PaperLib.Dynamics.markovPathCount`,
  `PaperLib.Dynamics.markovPathCount_zero`, `PaperLib.Dynamics.markovPathCount_mul_le`,
  `PaperLib.Dynamics.finite_and_card_prefixWords_le`,
  `PaperLib.Dynamics.markovPathCount_le_pow_of_outDegree_le`,
  `PaperLib.Dynamics.IsGraphStronglyConnected`,
  `PaperLib.Dynamics.isGraphStronglyConnected_iff_pos_markovPathCount`,
  `PaperLib.Dynamics.vereJonesRadius`,
  `PaperLib.Dynamics.vereJonesRadius_eq_zero_of_exists_markovPathCount_eq_top`,
  `PaperLib.Dynamics.vereJonesRadius_eq_of_stronglyConnected`.
- Gurevich entropy, pressure, and Ruelle operator: `PaperLib.Dynamics.vertexGurevichEntropy`,
  `PaperLib.Dynamics.gurevichEntropy`,
  `PaperLib.Dynamics.vertexGurevichEntropy_le_gurevichEntropy`,
  `PaperLib.Dynamics.vertexGurevichEntropy_eq_top_of_exists_markovPathCount_eq_top`,
  `PaperLib.Dynamics.gurevichEntropy_eq_top_of_exists_markovPathCount_eq_top`,
  `PaperLib.Dynamics.gurevichEntropy_empty_eq_bot`,
  `PaperLib.Dynamics.gurevichEntropy_le_log_of_outDegree_le`,
  `PaperLib.Dynamics.partitionFn`, `PaperLib.Dynamics.partitionFn_nonneg`,
  `PaperLib.Dynamics.gurevichPressure`,
  `PaperLib.Dynamics.gurevichPressure_eq_top_of_frequently_partitionFn_eq_top`,
  `PaperLib.Dynamics.ruelleOp`, `PaperLib.Dynamics.ruelleOp_nonneg`,
  `PaperLib.Dynamics.IsAdmissiblePotential`, `PaperLib.Dynamics.HasSummableVariations`.
- Tridiagonal counterexamples:
  `PaperLib.Dynamics.exists_topMixing_admissible_summableVar_top_pressure`,
  `PaperLib.Dynamics.exists_topMixing_admissible_unbounded_ruelleOp_one`.
- Infinite-branching full shift: `PaperLib.Dynamics.isGraphStronglyConnected_fullRel`,
  `PaperLib.Dynamics.markovPathCount_fullRel_eq_top`,
  `PaperLib.Dynamics.vereJonesRadius_fullRel_eq_zero`,
  `PaperLib.Dynamics.gurevichEntropy_fullRel_eq_top`,
  `PaperLib.Dynamics.gurevichPressure_fullRel_zero_eq_top`.

## References
* O. M. Sarig, *Thermodynamic formalism for countable Markov shifts*, Ergodic Theory Dynam.
  Systems **19** (1999), no. 6, 1565–1593, doi:10.1017/s0143385799146820.
* D. Vere-Jones, *Geometric ergodic properties of denumerable Markov chains*, Quart. J. Math.
  Oxford Ser. (2) **13** (1962), 7–28, doi:10.1093/qmath/13.1.7.
* D. Vere-Jones, *Ergodic properties of nonnegative matrices. I*, Pacific J. Math. **22** (1967),
  361–386, doi:10.2140/pjm.1967.22.361.
* R. D. Mauldin and M. Urbański, *Gibbs states on the symbolic space over an infinite alphabet*,
  Israel J. Math. **125** (2001), 93–130, doi:10.1007/bf02773377.
* B. P. Kitchens, *Symbolic Dynamics: One-sided, Two-sided and Countable State Markov Shifts*,
  Springer (1998), doi:10.1007/978-3-642-58822-8.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal
open _root_.Dynamics

namespace PaperLib.Dynamics

section PathCountsAndVereJones

variable {V : Type*}

/-- Extended number (`ℕ∞`) of `T`-admissible words of step length `n` starting at `a` and ending
at `b`, evaluating to `⊤` when infinitely many such paths exist. -/
noncomputable def markovPathCount (T : V → V → Prop) (n : ℕ) (a b : V) : ℕ∞ :=
  ENat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b}

/-- Definitional unfolding of `PaperLib.Dynamics.markovPathCount`. -/
theorem markovPathCount_def (T : V → V → Prop) (n : ℕ) (a b : V) :
    markovPathCount T n a b =
      ENat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} := by
  unfold markovPathCount; rfl

/-- At step length `0`, there is `1` admissible path from `a` to `b` if `a = b` and `0`
otherwise. -/
theorem markovPathCount_zero (T : V → V → Prop) [DecidableEq V] (a b : V) :
    markovPathCount T 0 a b = if a = b then 1 else 0 := by
  rw [markovPathCount_def]
  split_ifs with hab
  · subst hab
    let u : Unique {w : Fin 1 → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last 0) = a} :=
      { default := ⟨fun _ ↦ a, ⟨isMarkovWord_zero T _, rfl, rfl⟩⟩
        uniq := fun w ↦ Subtype.ext (funext fun i ↦ by
          rw [Subsingleton.elim i 0]; exact w.2.2.1) }
    exact ENat.card_eq_one_iff_unique.mpr ⟨u⟩
  · have hEmpty : IsEmpty {w : Fin 1 → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last 0) = b} :=
      ⟨fun w ↦ hab (w.2.2.1.symm.trans w.2.2.2)⟩
    exact (ENat.card_eq_zero_iff_empty _).mpr hEmpty

private def concatMarkovWord {k n : ℕ} (w₁ : Fin (k + 1) → V) (w₂ : Fin (n + 1) → V) :
    Fin (k + n + 1) → V :=
  fun i ↦ if h : i.1 ≤ k then w₁ ⟨i.1, Nat.lt_succ_of_le h⟩ else w₂ ⟨i.1 - k, by omega⟩

private lemma isMarkovWord_concatMarkovWord {T : V → V → Prop} {b : V} {k n : ℕ}
    {w₁ : Fin (k + 1) → V} {w₂ : Fin (n + 1) → V}
    (hw₁ : IsMarkovWord T w₁) (hw₁_last : w₁ (Fin.last k) = b)
    (hw₂ : IsMarkovWord T w₂) (hw₂_zero : w₂ 0 = b) :
    IsMarkovWord T (concatMarkovWord w₁ w₂) := by
  intro j
  simp only [concatMarkovWord, Fin.val_castSucc, Fin.val_succ]
  split_ifs with h1 h2 h2
  · exact hw₁ ⟨j.1, by omega⟩
  · have hleft : w₁ ⟨j.1, Nat.lt_succ_of_le h1⟩ = b := by
      have : (⟨j.1, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
      rw [this, hw₁_last]
    have hright : w₂ ⟨j.1 + 1 - k, by omega⟩ = w₂ ⟨1, by omega⟩ := by
      congr 1; exact Fin.ext (by simp; omega)
    rw [hleft, hright, ← hw₂_zero]
    exact hw₂ ⟨0, by omega⟩
  · omega
  · have hstep := hw₂ ⟨j.1 - k, by omega⟩
    have hidx : (⟨j.1 + 1 - k, by omega⟩ : Fin (n + 1)) = (⟨j.1 - k, by omega⟩ : Fin n).succ :=
      Fin.ext (by simp; omega)
    rwa [hidx]

private lemma concatMarkovWord_zero {k n : ℕ} (w₁ : Fin (k + 1) → V) (w₂ : Fin (n + 1) → V) :
    concatMarkovWord w₁ w₂ 0 = w₁ 0 := by
  simp [concatMarkovWord]

private lemma concatMarkovWord_last {k n : ℕ} {b : V} (w₁ : Fin (k + 1) → V)
    (w₂ : Fin (n + 1) → V) (hw₁_last : w₁ (Fin.last k) = b) (hw₂_zero : w₂ 0 = b) :
    concatMarkovWord w₁ w₂ (Fin.last (k + n)) = w₂ (Fin.last n) := by
  simp only [concatMarkovWord, Fin.val_last]
  split_ifs with h
  · have h1 : (⟨k + n, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
    have h2 : (Fin.last n : Fin (n + 1)) = 0 := Fin.ext (by simp; omega)
    rw [h1, hw₁_last, h2, hw₂_zero]
  · congr 1; exact Fin.ext (by simp)

private lemma concatMarkovWord_injective {k n : ℕ} {b : V} :
    Function.Injective fun p :
        {w₁ : Fin (k + 1) → V // w₁ (Fin.last k) = b} ×
        {w₂ : Fin (n + 1) → V // w₂ 0 = b} ↦
      concatMarkovWord p.1.1 p.2.1 := by
  rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ⟨⟨w₁', hw₁'⟩, ⟨w₂', hw₂'⟩⟩ h
  have h1 : w₁ = w₁' := funext fun i ↦ by
    have hi := congrFun h ⟨i.1, by omega⟩
    simp only [concatMarkovWord] at hi
    split_ifs at hi with h'
    · exact hi
    · exact (h' (Nat.le_of_lt_succ i.2)).elim
  have h2 : w₂ = w₂' := funext fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · have hj : j = 0 := Fin.ext hj0
      rw [hj, hw₂, hw₂']
    · have hj := congrFun h ⟨k + j.1, by omega⟩
      simp only [concatMarkovWord] at hj
      split_ifs at hj with h'
      · omega
      · have hidx : (⟨k + j.1 - k, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp)
        rwa [hidx] at hj
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Supermultiplicativity of `T`-admissible path counts under word concatenation. -/
theorem markovPathCount_mul_le (T : V → V → Prop) {a b c : V} {k n : ℕ} :
    markovPathCount T k a b * markovPathCount T n b c ≤ markovPathCount T (k + n) a c := by
  rw [markovPathCount_def, markovPathCount_def, markovPathCount_def, ← ENat.card_prod]
  let f : {w : Fin (k + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last k) = b} ×
      {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = b ∧ w (Fin.last n) = c} →
      {w : Fin (k + n + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last (k + n)) = c} :=
    fun p ↦ ⟨concatMarkovWord p.1.1 p.2.1,
      isMarkovWord_concatMarkovWord p.1.2.1 p.1.2.2.2 p.2.2.1 p.2.2.2.1,
      (concatMarkovWord_zero p.1.1 p.2.1).trans p.1.2.2.1,
      (concatMarkovWord_last p.1.1 p.2.1 p.1.2.2.2 p.2.2.2.1).trans p.2.2.2.2⟩
  refine ENat.card_le_card_of_injective (f := f) fun p q hpq ↦ ?_
  have hinj := @concatMarkovWord_injective V k n b
    (⟨p.1.1, p.1.2.2.2⟩, ⟨p.2.1, p.2.2.2.1⟩) (⟨q.1.1, q.1.2.2.2⟩, ⟨q.2.1, q.2.2.2.1⟩)
    (congrArg Subtype.val hpq)
  exact Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) hinj))
    (Subtype.ext (congrArg (fun z ↦ z.2.1) hinj))

private def prefixWordsEquiv (T : V → V → Prop) (n : ℕ) (a : V) :
    {w : Fin (n + 2) → V | IsMarkovWord T w ∧ w 0 = a} ≃
      Σ w' : {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a},
        {u : V | T (w'.1 (Fin.last n)) u} where
  toFun w :=
    ⟨⟨fun j ↦ w.1 j.castSucc, fun j ↦ w.2.1 j.castSucc, w.2.2⟩,
      ⟨w.1 (Fin.last (n + 1)), by simpa [Fin.succ_last] using w.2.1 (Fin.last n)⟩⟩
  invFun p :=
    ⟨Fin.snoc (α := fun _ ↦ V) p.1.1 p.2.1,
      ⟨fun j ↦ by
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact p.2.2
        · intro i
          rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          exact p.1.2.1 i,
      by
        change Fin.snoc (α := fun _ ↦ V) p.1.1 p.2.1 (0 : Fin (n + 1)).castSucc = a
        rw [Fin.snoc_castSucc]; exact p.1.2.2⟩⟩
  left_inv w := Subtype.ext (funext fun i ↦ Fin.lastCases (by simp [Fin.snoc_last])
    (fun j ↦ by simp [Fin.snoc_castSucc]) i)
  right_inv p := by ext j <;> simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- If every vertex has out-degree at most `d`, then the set of `T`-admissible words of step
length `n` starting at `a` is finite and has cardinality at most `d ^ n`. -/
theorem finite_and_card_prefixWords_le {T : V → V → Prop} {d : ℕ}
    (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d)
    (n : ℕ) (a : V) :
    Finite {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} ∧
      Nat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} ≤ d ^ n := by
  induction n with
  | zero =>
    let _ : Unique {w : Fin 1 → V | IsMarkovWord T w ∧ w 0 = a} :=
      { default := ⟨fun _ ↦ a, ⟨isMarkovWord_zero T _, rfl⟩⟩
        uniq := fun w ↦ Subtype.ext (funext fun i ↦ by
          rw [Subsingleton.elim i 0]; exact w.2.2) }
    exact ⟨inferInstance, by rw [Nat.card_unique]; simp⟩
  | succ n ih =>
    rcases ih with ⟨hfin_n, hcard_n⟩
    let _ : Fintype {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} :=
      Fintype.ofFinite _
    have _ : ∀ w' : {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a},
        Finite {u : V | T (w'.1 (Fin.last n)) u} := fun w' ↦ (hout _).1
    refine ⟨Finite.of_equiv _ (prefixWordsEquiv T n a).symm, ?_⟩
    rw [Nat.card_congr (prefixWordsEquiv T n a), Nat.card_sigma]
    calc ∑ w' : {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a},
          Nat.card {u : V | T (w'.1 (Fin.last n)) u}
        ≤ ∑ _w' : {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a}, d :=
          Finset.sum_le_sum fun w' _ ↦ (hout _).2
      _ = Nat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} * d := by
          rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
      _ ≤ d ^ n * d := Nat.mul_le_mul_right d hcard_n
      _ = d ^ (n + 1) := (pow_succ d n).symm

/-- If every vertex has out-degree at most `d`, then at most `d ^ n` admissible paths of length
`n` connect any two vertices `a` and `b`. -/
theorem markovPathCount_le_pow_of_outDegree_le {T : V → V → Prop} {d : ℕ}
    (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d)
    (n : ℕ) (a b : V) :
    markovPathCount T n a b ≤ (d : ℕ∞) ^ n := by
  rcases finite_and_card_prefixWords_le hout n a with ⟨hfin, hcard⟩
  have _ : Finite {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} := hfin
  rw [markovPathCount_def]
  let incl : {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} →
      {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} :=
    fun w ↦ ⟨w.1, w.2.1, w.2.2.1⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} ↦ x.1) h)
  have _ : Finite {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
    Finite.of_injective incl hinj
  calc ENat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b}
      ≤ ENat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} :=
        ENat.card_le_card_of_injective hinj
    _ = (Nat.card {w : Fin (n + 1) → V | IsMarkovWord T w ∧ w 0 = a} : ℕ∞) :=
        ENat.card_eq_coe_natCard _
    _ ≤ ((d ^ n : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard
    _ = (d : ℕ∞) ^ n := Nat.cast_pow d n

/-- A directed transition graph `T` is strongly connected (irreducible) if every ordered pair of
vertices is joined by at least one admissible path of some finite length `n`. -/
def IsGraphStronglyConnected (T : V → V → Prop) : Prop :=
  ∀ a b : V, ∃ n : ℕ, ∃ w : Fin (n + 1) → V,
    IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b

/-- Definitional unfolding of `PaperLib.Dynamics.IsGraphStronglyConnected`. -/
theorem isGraphStronglyConnected_def (T : V → V → Prop) :
    IsGraphStronglyConnected T =
      ∀ a b : V, ∃ n : ℕ, ∃ w : Fin (n + 1) → V,
        IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b := by
  unfold IsGraphStronglyConnected; rfl

/-- Characterization of `PaperLib.Dynamics.IsGraphStronglyConnected`. -/
@[grind =]
theorem isGraphStronglyConnected_iff {T : V → V → Prop} :
    IsGraphStronglyConnected T ↔
      ∀ a b : V, ∃ n : ℕ, ∃ w : Fin (n + 1) → V,
        IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last n) = b := by
  rw [isGraphStronglyConnected_def]

/-- Path-count characterization of `PaperLib.Dynamics.IsGraphStronglyConnected`. -/
theorem isGraphStronglyConnected_iff_pos_markovPathCount {T : V → V → Prop} :
    IsGraphStronglyConnected T ↔ ∀ a b : V, ∃ n : ℕ, 0 < markovPathCount T n a b := by
  constructor <;> intro h a b <;> obtain ⟨n, hn⟩ := h a b
  · refine ⟨n, ?_⟩
    rw [markovPathCount_def, pos_iff_ne_zero, ne_eq, ENat.card_eq_zero_iff_empty, not_isEmpty_iff]
    rcases hn with ⟨w, hw⟩
    exact ⟨⟨w, hw⟩⟩
  · rw [markovPathCount_def, pos_iff_ne_zero, ne_eq, ENat.card_eq_zero_iff_empty,
      not_isEmpty_iff] at hn
    rcases hn with ⟨⟨w, hw⟩⟩
    exact ⟨n, w, hw⟩

/-- The Vere-Jones convergence radius of the path-counting generating function between `a` and
`b`, evaluated in `ℝ≥0∞` using extended path counts `markovPathCount` in `ℕ∞` so that infinite
path counts (`⊤`) cause divergence for all `r > 0` and yield radius `0`. -/
noncomputable def vereJonesRadius (T : V → V → Prop) (a b : V) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0)
    (_ : (∑' n : ℕ, (markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n) < ⊤),
    (r : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.Dynamics.vereJonesRadius`. -/
theorem vereJonesRadius_def (T : V → V → Prop) (a b : V) :
    vereJonesRadius T a b =
      ⨆ (r : ℝ≥0)
        (_ : (∑' n : ℕ, (markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n) < ⊤),
        (r : ℝ≥0∞) := by
  unfold vereJonesRadius; rfl

/-- If infinitely many admissible paths of some fixed step length connect `a` to `b`, then the
Vere-Jones convergence radius `vereJonesRadius T a b` equals `0`. -/
theorem vereJonesRadius_eq_zero_of_exists_markovPathCount_eq_top {T : V → V → Prop} {a b : V}
    (hm : ∃ m : ℕ, markovPathCount T m a b = ⊤) :
    vereJonesRadius T a b = 0 := by
  obtain ⟨m, hm_top⟩ := hm
  rw [vereJonesRadius_def]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) zero_le
  by_cases hr0 : r = 0
  · subst hr0; simp
  · exfalso
    have hrpow_ne : (r : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (ENNReal.coe_ne_zero.mpr hr0)
    have hterm_top : (markovPathCount T m a b).toENNReal * (r : ℝ≥0∞) ^ m = ⊤ := by
      rw [hm_top, ENat.toENNReal_top, ENNReal.top_mul hrpow_ne]
    have hle_m := le_tsum (fun n : ℕ ↦ (markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n) m
    exact hr.not_ge (hterm_top ▸ hle_m)

private lemma vereJonesRadius_le_of_stronglyConnected {T : V → V → Prop}
    (hsc : IsGraphStronglyConnected T) (a b a' b' : V) :
    vereJonesRadius T a' b' ≤ vereJonesRadius T a b := by
  rw [vereJonesRadius_def, vereJonesRadius_def]
  refine iSup₂_le fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · obtain ⟨k, hk_pos⟩ := isGraphStronglyConnected_iff_pos_markovPathCount.mp hsc a' a
    obtain ⟨m, hm_pos⟩ := isGraphStronglyConnected_iff_pos_markovPathCount.mp hsc b b'
    have hk1 : (1 : ℕ∞) ≤ markovPathCount T k a' a := Order.one_le_iff_pos.mpr hk_pos
    have hm1 : (1 : ℕ∞) ≤ markovPathCount T m b b' := Order.one_le_iff_pos.mpr hm_pos
    have hpath_le : ∀ n : ℕ, markovPathCount T n a b ≤ markovPathCount T (n + (k + m)) a' b' := by
      intro n
      have hpath1 := markovPathCount_mul_le T (a := a') (b := a) (c := b) (k := k) (n := n)
      have hpath2 := markovPathCount_mul_le T (a := a') (b := b) (c := b') (k := k + n) (n := m)
      have hsum_idx : k + n + m = n + (k + m) := by omega
      calc markovPathCount T n a b
          = 1 * markovPathCount T n a b * 1 := by simp
        _ ≤ markovPathCount T k a' a * markovPathCount T n a b *
              markovPathCount T m b b' :=
            mul_le_mul' (mul_le_mul' hk1 le_rfl) hm1
        _ ≤ markovPathCount T (k + n) a' b * markovPathCount T m b b' :=
            mul_le_mul' hpath1 le_rfl
        _ ≤ markovPathCount T (k + n + m) a' b' := hpath2
        _ = markovPathCount T (n + (k + m)) a' b' := by rw [hsum_idx]
    have hshift :
        (∑' n : ℕ, (markovPathCount T (n + (k + m)) a' b').toENNReal *
          (r : ℝ≥0∞) ^ (n + (k + m))) ≤
        ∑' n : ℕ, (markovPathCount T n a' b').toENNReal * (r : ℝ≥0∞) ^ n :=
      CompleteLattice.summable.tsum_le_tsum_of_inj (fun n ↦ n + (k + m))
        (fun _ _ h ↦ Nat.add_right_cancel h) (fun _ _ ↦ zero_le) (fun _ ↦ le_rfl)
        CompleteLattice.summable
    have hdom :
        (r : ℝ≥0∞) ^ (k + m) *
          (∑' n : ℕ, (markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n) < ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      have hle_terms :
          (∑' n : ℕ, (r : ℝ≥0∞) ^ (k + m) *
            ((markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n)) ≤
          ∑' n : ℕ, (markovPathCount T (n + (k + m)) a' b').toENNReal *
            (r : ℝ≥0∞) ^ (n + (k + m)) := by
        refine CompleteLattice.summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
        have hcoe : (markovPathCount T n a b).toENNReal ≤
            (markovPathCount T (n + (k + m)) a' b').toENNReal :=
          ENat.toENNReal_mono (hpath_le n)
        calc (r : ℝ≥0∞) ^ (k + m) *
              ((markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n)
            = (markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ (n + (k + m)) := by
                rw [pow_add]; ring
          _ ≤ (markovPathCount T (n + (k + m)) a' b').toENNReal *
                (r : ℝ≥0∞) ^ (n + (k + m)) :=
                mul_le_mul_of_nonneg_right hcoe zero_le
      exact (hle_terms.trans hshift).trans_lt hr
    have hrpow_ne : (r : ℝ≥0∞) ^ (k + m) ≠ 0 :=
      pow_ne_zero (k + m) (ENNReal.coe_ne_zero.mpr hr0)
    have hsum_ab :
        (∑' n : ℕ, (markovPathCount T n a b).toENNReal * (r : ℝ≥0∞) ^ n) < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hrpow_ne] at hdom
      exact lt_irrefl _ hdom
    exact le_iSup₂ (f := fun (s : ℝ≥0)
      (_ : (∑' n : ℕ, (markovPathCount T n a b).toENNReal * (s : ℝ≥0∞) ^ n) < ⊤) ↦ (s : ℝ≥0∞))
      r hsum_ab

/-- Vere-Jones's theorem: on a strongly connected countable transition graph, the convergence
radius `vereJonesRadius T a b` is independent of the endpoints `(a, b)`. -/
theorem vereJonesRadius_eq_of_stronglyConnected {T : V → V → Prop}
    (hsc : IsGraphStronglyConnected T) (a b a' b' : V) :
    vereJonesRadius T a b = vereJonesRadius T a' b' :=
  le_antisymm (vereJonesRadius_le_of_stronglyConnected hsc a' b' a b)
    (vereJonesRadius_le_of_stronglyConnected hsc a b a' b')

end PathCountsAndVereJones

section GurevichEntropyAndPressure

variable {V : Type*}

/-- Local Gurevich entropy at vertex `a`: upper exponential growth rate of return loops at `a`,
taking value `⊥` (`-∞`) at step lengths with zero return loops and `⊤` (`+∞`) at step lengths
with infinitely many return loops. -/
noncomputable def vertexGurevichEntropy (T : V → V → Prop) (a : V) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      if markovPathCount T n a a = 0 then (⊥ : EReal)
      else if markovPathCount T n a a = ⊤ then (⊤ : EReal)
      else (((1 / (n : ℝ)) * Real.log ((markovPathCount T n a a).toNat : ℝ) : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `PaperLib.Dynamics.vertexGurevichEntropy`. -/
theorem vertexGurevichEntropy_def (T : V → V → Prop) (a : V) :
    vertexGurevichEntropy T a =
      Filter.limsup
        (fun n : ℕ ↦
          if markovPathCount T n a a = 0 then (⊥ : EReal)
          else if markovPathCount T n a a = ⊤ then (⊤ : EReal)
          else (((1 / (n : ℝ)) * Real.log ((markovPathCount T n a a).toNat : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  unfold vertexGurevichEntropy; rfl

/-- Gurevich topological entropy of the countable topological Markov shift associated with `T`. -/
noncomputable def gurevichEntropy (T : V → V → Prop) : EReal :=
  ⨆ a : V, vertexGurevichEntropy T a

/-- Definitional unfolding of `PaperLib.Dynamics.gurevichEntropy`. -/
theorem gurevichEntropy_def (T : V → V → Prop) :
    gurevichEntropy T = ⨆ a : V, vertexGurevichEntropy T a := by
  unfold gurevichEntropy; rfl

/-- The local Gurevich entropy at any vertex is bounded above by the Gurevich entropy. -/
theorem vertexGurevichEntropy_le_gurevichEntropy (T : V → V → Prop) (a : V) :
    vertexGurevichEntropy T a ≤ gurevichEntropy T :=
  le_iSup (vertexGurevichEntropy T) a

/-- If a vertex `a` has infinitely many return loops of some step length `m`, then its local
Gurevich entropy equals `⊤`. -/
theorem vertexGurevichEntropy_eq_top_of_exists_markovPathCount_eq_top {T : V → V → Prop} {a : V}
    (hm : ∃ m : ℕ, markovPathCount T m a a = ⊤) :
    vertexGurevichEntropy T a = ⊤ := by
  obtain ⟨m, hm_top⟩ := hm
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have hsub : Subsingleton {w : Fin 1 → V | IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last 0) = a} :=
      ⟨fun w₁ w₂ ↦ Subtype.ext (funext fun i ↦ by
        rw [Subsingleton.elim i 0]; exact w₁.2.2.1.trans w₂.2.2.1.symm)⟩
    have hle1 : markovPathCount T 0 a a ≤ 1 := by
      rw [markovPathCount_def]; exact (ENat.card_le_one_iff_subsingleton _).mpr hsub
    rw [hm_top] at hle1
    exact not_le_of_gt (by simp : (1 : ℕ∞) < ⊤) hle1
  have hmul_top : ∀ k : ℕ, 1 ≤ k → markovPathCount T (k * m) a a = ⊤ := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hm_top
      · have ih' := ih (Nat.pos_of_ne_zero hk0)
        have hle := markovPathCount_mul_le T (a := a) (b := a) (c := a) (k := k * m) (n := m)
        rw [ih', hm_top] at hle
        simpa [Nat.succ_mul] using eq_top_iff.mpr hle
  rw [vertexGurevichEntropy_def, eq_top_iff]
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  let k := max N 1
  refine ⟨k * m, (le_max_left N 1).trans (Nat.le_mul_of_pos_right k hm_pos), ?_⟩
  have htop : markovPathCount T (k * m) a a = ⊤ := hmul_top k (le_max_right N 1)
  simp [htop]

/-- If some vertex `a` has infinitely many return loops of some step length `m`, then the
Gurevich entropy equals `⊤`. -/
theorem gurevichEntropy_eq_top_of_exists_markovPathCount_eq_top {T : V → V → Prop} {a : V}
    (hm : ∃ m : ℕ, markovPathCount T m a a = ⊤) :
    gurevichEntropy T = ⊤ :=
  eq_top_iff.mpr ((vertexGurevichEntropy_eq_top_of_exists_markovPathCount_eq_top hm).ge.trans
    (vertexGurevichEntropy_le_gurevichEntropy T a))

/-- An edgeless transition relation has Gurevich entropy `⊥` (`-∞`). -/
theorem gurevichEntropy_empty_eq_bot {V : Type*} :
    gurevichEntropy (fun _ _ : V ↦ False) = ⊥ := by
  rw [gurevichEntropy_def]
  refine le_antisymm (iSup_le fun a ↦ ?_) bot_le
  rw [vertexGurevichEntropy_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hzero : markovPathCount (fun _ _ : V ↦ False) n a a = 0 := by
    rw [markovPathCount_def]
    have hEmpty : IsEmpty {w : Fin (n + 1) → V |
        IsMarkovWord (fun _ _ : V ↦ False) w ∧ w 0 = a ∧ w (Fin.last n) = a} :=
      ⟨fun w ↦ w.2.1 ⟨0, hn⟩⟩
    exact (ENat.card_eq_zero_iff_empty _).mpr hEmpty
  simp [hzero]

/-- If every vertex has out-degree at most `d`, the Gurevich entropy is bounded above by `log d`
(for `d = 0`, the graph has no edges and `gurevichEntropy T = ⊥`). -/
theorem gurevichEntropy_le_log_of_outDegree_le {T : V → V → Prop} {d : ℕ}
    (hout : ∀ v : V, Finite {u : V | T v u} ∧ Nat.card {u : V | T v u} ≤ d) :
    gurevichEntropy T ≤ ((Real.log (d : ℝ) : ℝ) : EReal) := by
  refine iSup_le fun a ↦ ?_
  rw [vertexGurevichEntropy_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbound : markovPathCount T n a a ≤ (d : ℕ∞) ^ n :=
    markovPathCount_le_pow_of_outDegree_le hout n a a
  have hp_ne_top : markovPathCount T n a a ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hbound
    rw [← Nat.cast_pow]
    exact ENat.natCast_ne_top _
  rcases eq_or_ne (markovPathCount T n a a) 0 with hp0 | hp0
  · simp [hp0]
  · simp only [hp0, hp_ne_top, ↓reduceIte, EReal.coe_le_coe_iff]
    have hp_pos : 0 < (markovPathCount T n a a).toNat := ENat.toNat_pos hp0 hp_ne_top
    have hp_le_nat : (markovPathCount T n a a).toNat ≤ d ^ n := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hp_ne_top, Nat.cast_pow]
      exact hbound
    have hp_le : ((markovPathCount T n a a).toNat : ℝ) ≤ (d : ℝ) ^ n := by
      exact_mod_cast hp_le_nat
    have hlog : Real.log ((markovPathCount T n a a).toNat : ℝ) ≤ (n : ℝ) * Real.log (d : ℝ) := by
      calc Real.log ((markovPathCount T n a a).toNat : ℝ)
          ≤ Real.log ((d : ℝ) ^ n) := Real.log_le_log (by exact_mod_cast hp_pos) hp_le
        _ = (n : ℝ) * Real.log (d : ℝ) := Real.log_pow (d : ℝ) n
    calc (1 / (n : ℝ)) * Real.log ((markovPathCount T n a a).toNat : ℝ)
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = Real.log (d : ℝ) := by field_simp [hn_pos.ne']

/-- Periodic-orbit partition function `Z_n(ψ, a)` anchored at initial symbol `a`, valued in
`ℝ≥0∞` so divergent periodic-orbit sums evaluate to `⊤`. -/
noncomputable def partitionFn (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (a : V) : ℝ≥0∞ :=
  ∑' x : {x : OneSidedMarkovSpace T //
      Function.IsPeriodicPt (oneSidedMarkovShift T) n x ∧ x.1 0 = a},
    ENNReal.ofReal (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n x.1))

/-- Definitional unfolding of `PaperLib.Dynamics.partitionFn`. -/
theorem partitionFn_def (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (a : V) :
    partitionFn T ψ n a =
      ∑' x : {x : OneSidedMarkovSpace T //
          Function.IsPeriodicPt (oneSidedMarkovShift T) n x ∧ x.1 0 = a},
        ENNReal.ofReal (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n x.1)) := by
  unfold partitionFn; rfl

/-- The periodic-orbit partition function is non-negative. -/
theorem partitionFn_nonneg (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (a : V) :
    0 ≤ partitionFn T ψ n a :=
  zero_le

/-- Gurevich topological pressure `P_G(ψ, a)` of a potential `ψ` anchored at vertex `a`, taking
value `⊥` (`-∞`) where `Z_n(ψ, a) = 0` and `⊤` (`+∞`) where `Z_n(ψ, a) = ⊤`. -/
noncomputable def gurevichPressure (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (a : V) : EReal :=
  Filter.limsup
    (fun n : ℕ ↦
      if partitionFn T ψ n a = 0 then (⊥ : EReal)
      else if partitionFn T ψ n a = ⊤ then (⊤ : EReal)
      else (((1 / (n : ℝ)) * Real.log (partitionFn T ψ n a).toReal : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `PaperLib.Dynamics.gurevichPressure`. -/
theorem gurevichPressure_def (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (a : V) :
    gurevichPressure T ψ a =
      Filter.limsup
        (fun n : ℕ ↦
          if partitionFn T ψ n a = 0 then (⊥ : EReal)
          else if partitionFn T ψ n a = ⊤ then (⊤ : EReal)
          else (((1 / (n : ℝ)) * Real.log (partitionFn T ψ n a).toReal : ℝ) : EReal))
        Filter.atTop := by
  unfold gurevichPressure; rfl

/-- If `partitionFn T ψ n a = ⊤` for arbitrarily large periods `n`, then the Gurevich pressure
`gurevichPressure T ψ a` equals `⊤`. -/
theorem gurevichPressure_eq_top_of_frequently_partitionFn_eq_top
    {T : V → V → Prop} {ψ : OneSidedMarkovSpace T → ℝ} {a : V}
    (hf : ∃ᶠ n : ℕ in Filter.atTop, partitionFn T ψ n a = ⊤) :
    gurevichPressure T ψ a = ⊤ := by
  rw [gurevichPressure_def, eq_top_iff]
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  exact hf.mono fun n hn ↦ by simp [hn]

/-- Ruelle transfer operator `(L_ψ g)(x) = ∑_{σ(y) = x} exp(ψ(y)) g(y)`. -/
noncomputable def ruelleOp (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (g : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  ∑' y : {y : OneSidedMarkovSpace T // oneSidedMarkovShift T y = x},
    Real.exp (ψ y.1) * g y.1

/-- Definitional unfolding of `PaperLib.Dynamics.ruelleOp`. -/
theorem ruelleOp_def (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (g : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    ruelleOp T ψ g x =
      ∑' y : {y : OneSidedMarkovSpace T // oneSidedMarkovShift T y = x},
        Real.exp (ψ y.1) * g y.1 := by
  unfold ruelleOp; rfl

/-- The Ruelle transfer operator preserves non-negativity of functions. -/
theorem ruelleOp_nonneg (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    {g : OneSidedMarkovSpace T → ℝ} (hg : ∀ y, 0 ≤ g y) (x : OneSidedMarkovSpace T) :
    0 ≤ ruelleOp T ψ g x := by
  rw [ruelleOp_def]
  exact tsum_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le (hg y.1)

/-- A potential `ψ` is admissible if for every `m ≥ 1` and `x ∈ Σ_T^+`, the `m`-step Ruelle
weight series `∑_{σ^m(y) = x} exp(S_m ψ(y))` is summable. -/
def IsAdmissiblePotential (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) : Prop :=
  ∀ (m : ℕ) (x : OneSidedMarkovSpace T), 1 ≤ m →
    Summable fun y : {y : OneSidedMarkovSpace T // (oneSidedMarkovShift T)^[m] y = x} ↦
      Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ m y.1)

/-- Definitional unfolding of `PaperLib.Dynamics.IsAdmissiblePotential`. -/
theorem isAdmissiblePotential_def (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) :
    IsAdmissiblePotential T ψ =
      ∀ (m : ℕ) (x : OneSidedMarkovSpace T), 1 ≤ m →
        Summable fun y : {y : OneSidedMarkovSpace T // (oneSidedMarkovShift T)^[m] y = x} ↦
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ m y.1) := by
  unfold IsAdmissiblePotential; rfl

/-- Characterization of `PaperLib.Dynamics.IsAdmissiblePotential`. -/
@[grind =]
theorem isAdmissiblePotential_iff {T : V → V → Prop} {ψ : OneSidedMarkovSpace T → ℝ} :
    IsAdmissiblePotential T ψ ↔
      ∀ (m : ℕ) (x : OneSidedMarkovSpace T), 1 ≤ m →
        Summable fun y : {y : OneSidedMarkovSpace T // (oneSidedMarkovShift T)^[m] y = x} ↦
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ m y.1) := by
  rw [isAdmissiblePotential_def]

/-- A potential `ψ` has summable variations if every `(n + 2)`-cylinder oscillation set is
bounded above and `∑_{n ≥ 0} var_{n+2}(ψ) < ∞`. -/
def HasSummableVariations (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) : Prop :=
  (∀ n : ℕ, BddAbove {r : ℝ | ∃ x y : OneSidedMarkovSpace T,
    OneSidedAgreesUpTo (n + 2) x y ∧ r = |ψ x - ψ y|}) ∧
  Summable fun n : ℕ ↦ oneSidedVar (n + 2) ψ

/-- Definitional unfolding of `PaperLib.Dynamics.HasSummableVariations`. -/
theorem hasSummableVariations_def (T : V → V → Prop) (ψ : OneSidedMarkovSpace T → ℝ) :
    HasSummableVariations T ψ =
      ((∀ n : ℕ, BddAbove {r : ℝ | ∃ x y : OneSidedMarkovSpace T,
        OneSidedAgreesUpTo (n + 2) x y ∧ r = |ψ x - ψ y|}) ∧
      Summable fun n : ℕ ↦ oneSidedVar (n + 2) ψ) := by
  unfold HasSummableVariations; rfl

/-- Characterization of `PaperLib.Dynamics.HasSummableVariations`. -/
@[grind =]
theorem hasSummableVariations_iff {T : V → V → Prop} {ψ : OneSidedMarkovSpace T → ℝ} :
    HasSummableVariations T ψ ↔
      (∀ n : ℕ, BddAbove {r : ℝ | ∃ x y : OneSidedMarkovSpace T,
        OneSidedAgreesUpTo (n + 2) x y ∧ r = |ψ x - ψ y|}) ∧
      Summable fun n : ℕ ↦ oneSidedVar (n + 2) ψ := by
  rw [hasSummableVariations_def]

/-! ### Locally finite tridiagonal counterexample -/

private def tridiagRel (i j : ℕ) : Prop := i ≤ j + 1 ∧ j ≤ i + 1

private def coordZeroPotential (x : OneSidedMarkovSpace tridiagRel) : ℝ := (x.1 0 : ℝ)

private def walkToward (a b n : ℕ) : ℕ :=
  if a ≤ b then min (a + n) b else max (a - n) b

private lemma walkToward_zero (a b : ℕ) : walkToward a b 0 = a := by
  simp only [walkToward]; split_ifs <;> omega

private lemma walkToward_eq_of_ge {a b n : ℕ} (hn : a + b ≤ n) : walkToward a b n = b := by
  simp only [walkToward]; split_ifs <;> omega

private lemma walkToward_step (a b n : ℕ) :
    tridiagRel (walkToward a b n) (walkToward a b (n + 1)) := by
  simp only [tridiagRel, walkToward]; split_ifs <;> omega

private lemma tridiag_topMixing :
    ∀ U V : Set (OneSidedMarkovSpace tridiagRel),
      IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ N₀ : ℕ, ∀ m ≥ N₀, ((oneSidedMarkovShift tridiagRel)^[m] '' U ∩ V).Nonempty := by
  intro U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hxU
  rw [nhds_induced, Filter.mem_comap] at hU_nhds
  obtain ⟨W, hW, hWU⟩ := hU_nhds
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨F, t, ht, hFt⟩ := hW
  let L := F.sup id + 1
  refine ⟨L + (x.1 L + y.1 0), fun m hm ↦ ?_⟩
  let zSeq : ℕ → ℕ := fun n ↦
    if n < L then x.1 n
    else if n ≤ m then walkToward (x.1 L) (y.1 0) (n - L)
    else y.1 (n - m)
  have hz_adm : IsOneSidedMarkovAdmissible tridiagRel zSeq := fun n ↦ by
    simp only [zSeq]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · exact x.2 n
    · rw [show n + 1 - L = 0 by omega, walkToward_zero, show L = n + 1 by omega]; exact x.2 n
    · omega
    · omega
    · rw [show n + 1 - L = (n - L) + 1 by omega]; exact walkToward_step (x.1 L) (y.1 0) (n - L)
    · rw [show n = m by omega, walkToward_eq_of_ge (by omega), show m + 1 - m = 1 by omega]
      exact y.2 0
    · omega
    · omega
    · rw [show n + 1 - m = (n - m) + 1 by omega]; exact y.2 (n - m)
  let z : OneSidedMarkovSpace tridiagRel := ⟨zSeq, hz_adm⟩
  have hzU : z ∈ U := hWU (hFt fun k hk ↦ by
    have hkL : k < L := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    simpa [z, zSeq, hkL] using mem_of_mem_nhds (ht k))
  have hshift_z : (oneSidedMarkovShift tridiagRel)^[m] z = y := Subtype.ext (funext fun k ↦ by
    rw [oneSidedMarkovShift_iterate_val_apply]
    simp only [z, zSeq]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [zero_add, Nat.not_lt.mpr (show L ≤ m by omega), ↓reduceIte, le_rfl]
      exact walkToward_eq_of_ge (by omega)
    · simp only [show ¬ k + m < L by omega, show ¬ k + m ≤ m by omega, ↓reduceIte,
        Nat.add_sub_cancel])
  exact ⟨y, ⟨z, hzU, hshift_z⟩, hyV⟩

private lemma tridiag_finite_pred (v : ℕ) : Finite {u : ℕ | tridiagRel u v} :=
  ((Set.finite_Iic (v + 1)).subset (t := {u : ℕ | tridiagRel u v}) fun _ hu ↦ hu.1).to_subtype

private lemma tridiag_finite_preimage (m : ℕ) (x : OneSidedMarkovSpace tridiagRel) :
    Finite {y : OneSidedMarkovSpace tridiagRel // (oneSidedMarkovShift tridiagRel)^[m] y = x} := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    let _ : Unique {y : OneSidedMarkovSpace tridiagRel // y = x} :=
      { default := ⟨x, rfl⟩, uniq := fun y ↦ Subtype.ext y.2 }
    exact inferInstance
  | succ m ih =>
    have _ := ih
    have _ : ∀ z : {z : OneSidedMarkovSpace tridiagRel //
        (oneSidedMarkovShift tridiagRel)^[m] z = x},
        Finite {u : ℕ | tridiagRel u (z.1.1 0)} := fun z ↦ tridiag_finite_pred (z.1.1 0)
    let f : {y : OneSidedMarkovSpace tridiagRel //
          (oneSidedMarkovShift tridiagRel)^[m + 1] y = x} →
        Σ z : {z : OneSidedMarkovSpace tridiagRel //
            (oneSidedMarkovShift tridiagRel)^[m] z = x},
          {u : ℕ | tridiagRel u (z.1.1 0)} :=
      fun y ↦ ⟨⟨oneSidedMarkovShift tridiagRel y.1,
        by rw [← Function.iterate_succ_apply]; exact y.2⟩, ⟨y.1.1 0, y.1.2 0⟩⟩
    refine Finite.of_injective f fun y₁ y₂ h ↦ Subtype.ext (Subtype.ext (funext fun n ↦ ?_))
    cases n with
    | zero => simpa [f] using congrArg (fun p ↦ p.2.1) h
    | succ k =>
      have hs := congrArg (fun p ↦ p.1.1.1 k) h
      simpa [f, oneSidedMarkovShift_val_apply] using hs

private lemma tridiag_isAdmissiblePotential :
    IsAdmissiblePotential tridiagRel coordZeroPotential := fun m x _ ↦ by
  have _ := tridiag_finite_preimage m x
  exact Summable.of_finite

private lemma tridiag_hasSummableVariations :
    HasSummableVariations tridiagRel coordZeroPotential := by
  have hbdd : ∀ n : ℕ, BddAbove {r : ℝ | ∃ x y : OneSidedMarkovSpace tridiagRel,
      OneSidedAgreesUpTo (n + 2) x y ∧ r = |coordZeroPotential x - coordZeroPotential y|} :=
    fun n ↦ ⟨0, by rintro r ⟨x, y, hxy, rfl⟩; simp [coordZeroPotential, hxy 0 (by omega)]⟩
  have hvar : ∀ n : ℕ, oneSidedVar (n + 2) coordZeroPotential = 0 := fun n ↦ by
    refine le_antisymm ?_ (oneSidedVar_nonneg _ _)
    rw [oneSidedVar_def]
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨x, y, hxy, rfl⟩
    simp [coordZeroPotential, hxy 0 (by omega)]
  exact hasSummableVariations_iff.mpr ⟨hbdd, by simp [hvar, summable_zero]⟩

private lemma tridiag_val_le (x : OneSidedMarkovSpace tridiagRel) (h0 : x.1 0 = 0) (i : ℕ) :
    x.1 i ≤ i := by
  induction i with
  | zero => omega
  | succ i ih => have := (x.2 i).2; omega

private lemma tridiag_finite_periodic (n : ℕ) (hn : 0 < n) :
    Finite {x : OneSidedMarkovSpace tridiagRel //
      Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) n x ∧ x.1 0 = 0} := by
  let f : {x : OneSidedMarkovSpace tridiagRel //
        Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) n x ∧ x.1 0 = 0} →
      (Fin n → Fin (n + 1)) :=
    fun x i ↦ ⟨x.1.1 i.1, Nat.lt_succ_of_le ((tridiag_val_le x.1 x.2.2 i.1).trans i.2.le)⟩
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext (Subtype.ext (funext fun m ↦ ?_))
  have hper : ∀ (z : OneSidedMarkovSpace tridiagRel),
      Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) n z → z.1 m = z.1 (m % n) := by
    intro z hz
    have hq : ((oneSidedMarkovShift tridiagRel)^[n])^[m / n] z = z :=
      Function.IsFixedPt.iterate hz (m / n)
    rw [← Function.iterate_mul] at hq
    have hval := congrArg (fun w : OneSidedMarkovSpace tridiagRel ↦ w.1 (m % n)) hq
    rw [oneSidedMarkovShift_iterate_val_apply, Nat.mod_add_div] at hval
    exact hval
  rw [hper x.1 x.2.1, hper y.1 y.2.1]
  exact congrArg Fin.val (congrFun hxy ⟨m % n, Nat.mod_lt m hn⟩)

private def triWave (k n : ℕ) : ℕ :=
  min (n % (2 * k)) (2 * k - n % (2 * k))

private lemma triWave_adm {k : ℕ} (hk : 1 ≤ k) :
    IsOneSidedMarkovAdmissible tridiagRel (triWave k) := fun n ↦ by
  have hpos : 0 < 2 * k := by omega
  have hmod : (n + 1) % (2 * k) = (n % (2 * k) + 1) % (2 * k) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * k by omega)]
  have hr : n % (2 * k) < 2 * k := Nat.mod_lt n hpos
  simp only [tridiagRel, triWave, hmod]
  by_cases hlt : n % (2 * k) + 1 < 2 * k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show n % (2 * k) + 1 = 2 * k by omega, Nat.mod_self]; omega

private def triWavePt {k : ℕ} (hk : 1 ≤ k) : OneSidedMarkovSpace tridiagRel :=
  ⟨triWave k, triWave_adm hk⟩

private lemma triWavePt_periodic {k : ℕ} (hk : 1 ≤ k) :
    Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) (2 * k) (triWavePt hk) :=
  Subtype.ext (funext fun n ↦ by
    rw [oneSidedMarkovShift_iterate_val_apply]; simp [triWavePt, triWave, Nat.add_mod_right])

private lemma sum_range_natCast (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma triWavePt_birkhoffSum_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ((k : ℝ) - 1) / 2 ≤
      birkhoffSum (oneSidedMarkovShift tridiagRel) coordZeroPotential (2 * k) (triWavePt hk) := by
  simp only [birkhoffSum]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show k ≤ 2 * k by omega))
    (f := fun j ↦ coordZeroPotential ((oneSidedMarkovShift tridiagRel)^[j] (triWavePt hk)))
    (fun _ _ _ ↦ by simp [coordZeroPotential])
  have hmatch : ∑ j ∈ Finset.range k,
      coordZeroPotential ((oneSidedMarkovShift tridiagRel)^[j] (triWavePt hk)) =
      ∑ j ∈ Finset.range k, (j : ℝ) := Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_range] at hj
    simp only [coordZeroPotential, oneSidedMarkovShift_iterate_val_apply, zero_add,
      triWavePt, triWave, Nat.mod_eq_of_lt (show j < 2 * k by omega)]
    rw [show min j (2 * k - j) = j by omega]
  rwa [hmatch, sum_range_natCast] at hle

private lemma tridiag_gurevichPressure_eq_top :
    gurevichPressure tridiagRel coordZeroPotential 0 = ⊤ := by
  rw [gurevichPressure_def, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨K, hK⟩ : ∃ K : ℕ, y < ((K : ℝ) : EReal) := by
    cases y with
    | bot => exact ⟨0, by simp⟩
    | top => exact (lt_irrefl _ hy).elim
    | coe r => obtain ⟨K, hK⟩ := exists_nat_gt r; exact ⟨K, EReal.coe_lt_coe_iff.mpr hK⟩
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  let k : ℕ := max N (4 * K + 1)
  have hk1 : 1 ≤ k := by omega
  refine ⟨2 * k, by omega, ?_⟩
  have _ := tridiag_finite_periodic (2 * k) (by omega)
  let _ : Fintype {x : OneSidedMarkovSpace tridiagRel //
      Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) (2 * k) x ∧ x.1 0 = 0} :=
    Fintype.ofFinite _
  let pt : {x : OneSidedMarkovSpace tridiagRel //
      Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) (2 * k) x ∧ x.1 0 = 0} :=
    ⟨triWavePt hk1, triWavePt_periodic hk1, by simp [triWavePt, triWave]⟩
  have hpart_ge : ENNReal.ofReal (Real.exp ((k : ℝ) * ((k : ℝ) - 1) / 2)) ≤
      partitionFn tridiagRel coordZeroPotential (2 * k) 0 := by
    rw [partitionFn_def]
    have hle_pt := le_tsum
      (fun x : {x : OneSidedMarkovSpace tridiagRel //
        Function.IsPeriodicPt (oneSidedMarkovShift tridiagRel) (2 * k) x ∧ x.1 0 = 0} ↦
        ENNReal.ofReal (Real.exp
          (birkhoffSum (oneSidedMarkovShift tridiagRel) coordZeroPotential (2 * k) x.1))) pt
    exact (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (triWavePt_birkhoffSum_ge hk1))).trans hle_pt
  have hpart_ne_zero : partitionFn tridiagRel coordZeroPotential (2 * k) 0 ≠ 0 := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp ((k : ℝ) * ((k : ℝ) - 1) / 2)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact (lt_of_lt_of_le hpos hpart_ge).ne'
  have hpart_ne_top : partitionFn tridiagRel coordZeroPotential (2 * k) 0 ≠ ⊤ := by
    rw [partitionFn_def, tsum_fintype]
    exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hpart_toReal : Real.exp ((k : ℝ) * ((k : ℝ) - 1) / 2) ≤
      (partitionFn tridiagRel coordZeroPotential (2 * k) 0).toReal := by
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono hpart_ne_top hpart_ge
  have hlog1 : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤
      Real.log (partitionFn tridiagRel coordZeroPotential (2 * k) 0).toReal := by
    rw [← Real.log_exp ((k : ℝ) * ((k : ℝ) - 1) / 2)]
    exact Real.log_le_log (Real.exp_pos _) hpart_toReal
  have hkK : (4 * K + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N (4 * K + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hstep : (K : ℝ) ≤ (1 / ((2 * k : ℕ) : ℝ)) * ((k : ℝ) * ((k : ℝ) - 1) / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show (1 / (2 * (k : ℝ))) * ((k : ℝ) * ((k : ℝ) - 1) / 2) = ((k : ℝ) - 1) / 4 by
        field_simp [hk_pos.ne']; ring]
    linarith
  simp only [hpart_ne_zero, hpart_ne_top, ↓reduceIte]
  exact hK.le.trans (EReal.coe_le_coe_iff.mpr
    (hstep.trans (mul_le_mul_of_nonneg_left hlog1 (by positivity))))

private lemma tridiag_unbounded_ruelleOp_one :
    ∀ M : ℝ, ∃ x : OneSidedMarkovSpace tridiagRel,
      M < ruelleOp tridiagRel coordZeroPotential (fun _ ↦ 1) x := fun M ↦ by
  obtain ⟨k, hk⟩ := exists_nat_gt M
  let x : OneSidedMarkovSpace tridiagRel := ⟨fun _ ↦ k, fun _ ↦ ⟨Nat.le_succ k, Nat.le_succ k⟩⟩
  have hfix : oneSidedMarkovShift tridiagRel x = x := Subtype.ext (funext fun _ ↦ rfl)
  have _ : Finite {y : OneSidedMarkovSpace tridiagRel //
      oneSidedMarkovShift tridiagRel y = x} := by simpa using tridiag_finite_preimage 1 x
  have hsum : Summable fun y : {y : OneSidedMarkovSpace tridiagRel //
      oneSidedMarkovShift tridiagRel y = x} ↦ Real.exp (coordZeroPotential y.1) * 1 :=
    Summable.of_finite
  have hle : Real.exp (k : ℝ) ≤ ruelleOp tridiagRel coordZeroPotential (fun _ ↦ 1) x := by
    rw [ruelleOp_def, show Real.exp (k : ℝ) = Real.exp (coordZeroPotential x) * 1 by
      simp [coordZeroPotential, x]]
    exact hsum.le_tsum ⟨x, hfix⟩ fun _ _ ↦ mul_nonneg (Real.exp_pos _).le zero_le_one
  exact ⟨x, hk.trans ((lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (k : ℝ))).trans_le hle)⟩

/-- Counterexample showing that topological mixing, admissibility (`IsAdmissiblePotential`),
and summable variations (`HasSummableVariations`) do not imply finite Gurevich pressure:
there exist a topologically mixing transition graph `T` on `ℕ` and a potential `ψ` depending
only on the zero-th coordinate with `IsAdmissiblePotential T ψ`, `HasSummableVariations T ψ`,
and `gurevichPressure T ψ 0 = ⊤`. -/
theorem exists_topMixing_admissible_summableVar_top_pressure :
    ∃ (T : ℕ → ℕ → Prop) (ψ : OneSidedMarkovSpace T → ℝ),
      (∀ U V : Set (OneSidedMarkovSpace T), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N₀ : ℕ, ∀ m ≥ N₀, ((oneSidedMarkovShift T)^[m] '' U ∩ V).Nonempty) ∧
      IsAdmissiblePotential T ψ ∧
      HasSummableVariations T ψ ∧
      gurevichPressure T ψ 0 = ⊤ :=
  ⟨tridiagRel, coordZeroPotential, tridiag_topMixing,
    tridiag_isAdmissiblePotential, tridiag_hasSummableVariations, tridiag_gurevichPressure_eq_top⟩

/-- Counterexample showing that topological mixing, admissibility (`IsAdmissiblePotential`),
and summable variations (`HasSummableVariations`) do not imply boundedness of the Ruelle
transfer operator applied to the constant function `1`. -/
theorem exists_topMixing_admissible_unbounded_ruelleOp_one :
    ∃ (T : ℕ → ℕ → Prop) (ψ : OneSidedMarkovSpace T → ℝ),
      (∀ U V : Set (OneSidedMarkovSpace T), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N₀ : ℕ, ∀ m ≥ N₀, ((oneSidedMarkovShift T)^[m] '' U ∩ V).Nonempty) ∧
      IsAdmissiblePotential T ψ ∧
      HasSummableVariations T ψ ∧
      ∀ M : ℝ, ∃ x : OneSidedMarkovSpace T, M < ruelleOp T ψ (fun _ ↦ 1) x :=
  ⟨tridiagRel, coordZeroPotential, tridiag_topMixing,
    tridiag_isAdmissiblePotential, tridiag_hasSummableVariations, tridiag_unbounded_ruelleOp_one⟩

end GurevichEntropyAndPressure

section InfiniteBranching

private lemma tsum_one_eq_top_of_infinite {ι : Type*} [Infinite ι] :
    (∑' _ : ι, (1 : ℝ≥0∞)) = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' _ : ι, (1 : ℝ≥0∞)).toReal
  let s : Finset ι := (Finset.range N).map (Infinite.natEmbedding ι)
  have hle : (N : ℝ≥0∞) ≤ ∑' _ : ι, (1 : ℝ≥0∞) := by
    calc (N : ℝ≥0∞) = ∑ _ ∈ s, (1 : ℝ≥0∞) := by simp [s]
      _ ≤ ∑' _ : ι, (1 : ℝ≥0∞) := sum_le_tsum s
  have hle' : (N : ℝ) ≤ (∑' _ : ι, (1 : ℝ≥0∞)).toReal := by
    simpa using ENNReal.toReal_mono hne hle
  linarith

/-- The full shift transition graph `FullRel V` on any vertex type `V` is strongly connected. -/
theorem isGraphStronglyConnected_fullRel (V : Type*) :
    IsGraphStronglyConnected (FullRel V) := by
  intro a b
  exact ⟨1, fun i : Fin 2 ↦ if i.1 = 0 then a else b, fun _ ↦ trivial, rfl, rfl⟩

/-- On an infinite vertex alphabet `V`, the full shift `FullRel V` has infinitely many admissible
paths of any step length `n ≥ 2` between any two vertices `a` and `b`. -/
theorem markovPathCount_fullRel_eq_top {V : Type*} [Infinite V] {n : ℕ} (hn : 2 ≤ n)
    (a b : V) :
    markovPathCount (FullRel V) n a b = ⊤ := by
  rw [markovPathCount_def]
  let f : V → {w : Fin (n + 1) → V |
      IsMarkovWord (FullRel V) w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
    fun v ↦ ⟨fun i ↦ if i.1 = 0 then a else if i.1 = n then b else v,
      ⟨fun _ ↦ trivial, by simp, by simp [show n ≠ 0 by omega]⟩⟩
  have hinj : Function.Injective f := fun v₁ v₂ h ↦ by
    have hv := congrFun (congrArg Subtype.val h) ⟨1, by omega⟩
    simpa [f, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ n by omega] using hv
  have _ : Infinite {w : Fin (n + 1) → V |
      IsMarkovWord (FullRel V) w ∧ w 0 = a ∧ w (Fin.last n) = b} :=
    Infinite.of_injective f hinj
  exact ENat.card_eq_top_of_infinite

/-- On an infinite vertex alphabet `V`, the Vere-Jones convergence radius of the full shift
`FullRel V` is `0`. -/
theorem vereJonesRadius_fullRel_eq_zero {V : Type*} [Infinite V] (a b : V) :
    vereJonesRadius (FullRel V) a b = 0 :=
  vereJonesRadius_eq_zero_of_exists_markovPathCount_eq_top
    ⟨2, markovPathCount_fullRel_eq_top le_rfl a b⟩

/-- On an infinite vertex alphabet `V`, the Gurevich topological entropy of the full shift
`FullRel V` equals `⊤`. -/
theorem gurevichEntropy_fullRel_eq_top {V : Type*} [Infinite V] :
    gurevichEntropy (FullRel V) = ⊤ := by
  obtain ⟨a⟩ := ‹Infinite V›.nonempty
  exact gurevichEntropy_eq_top_of_exists_markovPathCount_eq_top
    ⟨2, markovPathCount_fullRel_eq_top le_rfl a a⟩

/-- On an infinite vertex alphabet `V`, the zero potential on the full shift `FullRel V` has
Gurevich pressure `⊤` at every anchor vertex `a`. -/
theorem gurevichPressure_fullRel_zero_eq_top {V : Type*} [Infinite V] (a : V) :
    gurevichPressure (FullRel V) 0 a = ⊤ := by
  refine gurevichPressure_eq_top_of_frequently_partitionFn_eq_top ?_
  rw [Filter.frequently_atTop]
  intro N
  let n := max N 2
  have hn : 2 ≤ n := le_max_right N 2
  refine ⟨n, le_max_left N 2, ?_⟩
  let emb : V → {x : OneSidedMarkovSpace (FullRel V) //
      Function.IsPeriodicPt (oneSidedMarkovShift (FullRel V)) n x ∧ x.1 0 = a} :=
    fun v ↦ ⟨⟨fun i ↦ if i % n = 0 then a else v, fun _ ↦ trivial⟩,
      Subtype.ext (funext fun i ↦ by
        rw [oneSidedMarkovShift_iterate_val_apply]
        simp [Nat.add_mod_right]),
      by simp⟩
  have hinj : Function.Injective emb := fun v₁ v₂ h ↦ by
    have hv := congrFun (congrArg (fun z ↦ z.1.1) h) 1
    have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [emb, h1n] using hv
  have _ : Infinite {x : OneSidedMarkovSpace (FullRel V) //
      Function.IsPeriodicPt (oneSidedMarkovShift (FullRel V)) n x ∧ x.1 0 = a} :=
    Infinite.of_injective emb hinj
  rw [partitionFn_def]
  have hconst : (fun x : {x : OneSidedMarkovSpace (FullRel V) //
      Function.IsPeriodicPt (oneSidedMarkovShift (FullRel V)) n x ∧ x.1 0 = a} ↦
      ENNReal.ofReal (Real.exp (birkhoffSum (oneSidedMarkovShift (FullRel V)) 0 n x.1))) =
      fun _ ↦ 1 := by
    ext x
    simp [birkhoffSum]
  rw [hconst]
  exact tsum_one_eq_top_of_infinite

private lemma completeBipartiteNat_invariants :
    let K : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Prop := fun u v ↦ u.isLeft ≠ v.isLeft
    IsGraphStronglyConnected K ∧
      vereJonesRadius K (Sum.inl 0) (Sum.inr 0) = 0 ∧
      vertexGurevichEntropy K (Sum.inl 0) = ⊤ ∧
      gurevichEntropy K = ⊤ ∧
      gurevichPressure K 0 (Sum.inl 0) = ⊤ := by
  intro K
  have hsc : IsGraphStronglyConnected K := by
    intro a b
    by_cases hab : a.isLeft ≠ b.isLeft
    · refine ⟨1, fun i ↦ if i.1 = 0 then a else b, fun j ↦ ?_, rfl, rfl⟩
      rw [Fin.eq_zero j]
      simpa using hab
    · have ha : a.isLeft = b.isLeft := not_ne_iff.mp hab
      let c : ℕ ⊕ ℕ := if a.isLeft then Sum.inr 0 else Sum.inl 0
      have hac : K a c := by cases a <;> simp [K, c]
      have hcb : K c b := by
        cases a <;> cases b <;> simp_all [K, c]
      refine ⟨2, fun i ↦ if i.1 = 0 then a else if i.1 = 1 then c else b, fun j ↦ ?_, rfl, rfl⟩
      fin_cases j
      · exact hac
      · exact hcb
  have hpath_top : markovPathCount K 2 (Sum.inl 0) (Sum.inl 0) = ⊤ := by
    rw [markovPathCount_def]
    let f : ℕ → {w : Fin 3 → ℕ ⊕ ℕ |
        IsMarkovWord K w ∧ w 0 = Sum.inl 0 ∧ w (Fin.last 2) = Sum.inl 0} :=
      fun k ↦ ⟨fun i ↦ if i.1 = 1 then Sum.inr k else Sum.inl 0,
        ⟨fun j ↦ by fin_cases j <;> simp [K], rfl, rfl⟩⟩
    have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
      have hv := congrFun (congrArg Subtype.val h) 1
      simpa [f] using hv
    have _ : Infinite {w : Fin 3 → ℕ ⊕ ℕ |
        IsMarkovWord K w ∧ w 0 = Sum.inl 0 ∧ w (Fin.last 2) = Sum.inl 0} :=
      Infinite.of_injective f hinj
    exact ENat.card_eq_top_of_infinite
  have hvj : vereJonesRadius K (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [vereJonesRadius_eq_of_stronglyConnected hsc (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)]
    exact vereJonesRadius_eq_zero_of_exists_markovPathCount_eq_top ⟨2, hpath_top⟩
  have hvent : vertexGurevichEntropy K (Sum.inl 0) = ⊤ :=
    vertexGurevichEntropy_eq_top_of_exists_markovPathCount_eq_top ⟨2, hpath_top⟩
  have hent : gurevichEntropy K = ⊤ :=
    gurevichEntropy_eq_top_of_exists_markovPathCount_eq_top ⟨2, hpath_top⟩
  have hpress : gurevichPressure K 0 (Sum.inl 0) = ⊤ := by
    refine gurevichPressure_eq_top_of_frequently_partitionFn_eq_top ?_
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * (N + 1), by omega, ?_⟩
    let emb : ℕ → {x : OneSidedMarkovSpace K //
        Function.IsPeriodicPt (oneSidedMarkovShift K) (2 * (N + 1)) x ∧ x.1 0 = Sum.inl 0} :=
      fun k ↦ ⟨⟨fun i ↦ if i % 2 = 0 then Sum.inl 0 else Sum.inr k, fun i ↦ by
          have hmod : (i + 1) % 2 ≠ i % 2 := by omega
          by_cases hi : i % 2 = 0 <;> simp [K, hi, show (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 by omega]⟩,
        Subtype.ext (funext fun i ↦ by
          rw [oneSidedMarkovShift_iterate_val_apply]
          have hmod : (i + 2 * (N + 1)) % 2 = i % 2 := by omega
          simp [hmod]),
        by simp⟩
    have hinj : Function.Injective emb := fun k₁ k₂ h ↦ by
      have hv := congrFun (congrArg (fun z ↦ z.1.1) h) 1
      simpa [emb] using hv
    have _ : Infinite {x : OneSidedMarkovSpace K //
        Function.IsPeriodicPt (oneSidedMarkovShift K) (2 * (N + 1)) x ∧ x.1 0 = Sum.inl 0} :=
      Infinite.of_injective emb hinj
    rw [partitionFn_def]
    have hconst : (fun x : {x : OneSidedMarkovSpace K //
        Function.IsPeriodicPt (oneSidedMarkovShift K) (2 * (N + 1)) x ∧ x.1 0 = Sum.inl 0} ↦
        ENNReal.ofReal (Real.exp (birkhoffSum (oneSidedMarkovShift K) 0 (2 * (N + 1)) x.1))) =
        fun _ ↦ 1 := by
      ext x
      simp [birkhoffSum]
    rw [hconst]
    exact tsum_one_eq_top_of_infinite
  exact ⟨hsc, hvj, hvent, hent, hpress⟩

private lemma not_hasSummableVariations_coordTwo :
    ¬ HasSummableVariations (FullRel ℕ) (fun x ↦ (x.1 2 : ℝ)) := by
  intro h
  obtain ⟨M, hM⟩ := h.1 0
  obtain ⟨N, hN⟩ := exists_nat_gt M
  let x : OneSidedMarkovSpace (FullRel ℕ) := constOneSidedFull 0
  let y : OneSidedMarkovSpace (FullRel ℕ) := ⟨fun i ↦ if i = 2 then N else 0, fun _ ↦ trivial⟩
  have hxy : OneSidedAgreesUpTo 2 x y := fun k hk ↦ by
    simp [x, y, constOneSidedFull, show k ≠ 2 by omega]
  have hmem : (N : ℝ) ∈ {r : ℝ | ∃ a b : OneSidedMarkovSpace (FullRel ℕ),
      OneSidedAgreesUpTo (0 + 2) a b ∧ r = |(a.1 2 : ℝ) - (b.1 2 : ℝ)|} := by
    refine ⟨x, y, hxy, ?_⟩
    simp [x, y, constOneSidedFull]
  linarith [hM hmem]

end InfiniteBranching

end PaperLib.Dynamics
