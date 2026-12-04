module

public import PaperLib.GroupTheory.Perm.FirstReturn.LexOrder
public import PaperLib.GroupTheory.Perm.TranspositionMetric
public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.Data.Finset.Inversions
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Transposition and Kendall Metrics, Adjacency Graph, and Lexicographic Scaling

This module bridges the bi-invariant transposition Cayley metric
`PaperLib.Equiv.Perm.transpositionDist` and the left-multiplication Kendall tau metric
`PaperLib.Equiv.Perm.kendallDist` with the right-edit (left-translation-invariant) Kendall metric
`Equiv.Perm.rightKendallDist` on symmetric groups, together with their `GroupNorm` and
`MetricSpace` wrappers, the Kendall adjacency graph, exact diameter and value-range theorems, and
the regular-action Kendall scaling law under the canonical lexicographic order on
`Equiv.Perm (Fin L)`, under standard Lean axioms.

## Main declarations

- `Equiv.Perm.IsAdjSwap`, `Equiv.Perm.isAdjSwap_iff_exists_simple`,
  `Equiv.Perm.perm_mul_swap_apply_left`, `Equiv.Perm.perm_mul_swap_apply_right`,
  `Equiv.Perm.perm_mul_swap_apply_of_ne`, `Equiv.Perm.perm_mul_swap_apply_of_lt`,
  `Equiv.Perm.perm_mul_swap_apply_of_lt_of_lt`, `Equiv.Perm.perm_mul_swap_apply_of_gt`,
  `Equiv.Perm.perm_mul_swap_apply_piecewise`, `Equiv.Perm.perm_mul_swap_apply_cases`: adjacent
  transpositions on `Fin L`, identification with the simple reflections of
  `TauCeti.permCoxeterSystem L`, and piecewise vector action of right transpositions.
- `Equiv.Perm.rightKendallDist`, `Equiv.Perm.isLeast_rightKendallDist`,
  `Equiv.Perm.isLeast_transpositionDist_right`,
  `Equiv.Perm.transpositionDist_le_rightKendallDist`: left-invariant Kendall tau distance
  `PaperLib.Equiv.Perm.kendallDist r⁻¹ s⁻¹`, minimal adjacent-swap and swap word characterizations
  under right multiplication, and `transpositionDist ≤ rightKendallDist`.
- `Equiv.Perm.transpositionGroupNorm`, `Equiv.Perm.rightKendallGroupNorm`,
  `Equiv.Perm.WithTranspositionDist`, `Equiv.Perm.WithKendallDist`: `GroupNorm` and `MetricSpace`
  wrappers for the transposition and right-edit Kendall distances.
- `Equiv.Perm.kendallAdjGraph`, `Equiv.Perm.dist_kendallAdjGraph_eq_rightKendallDist`,
  `Equiv.Perm.card_neighborSet_kendallAdjGraph`, `Equiv.Perm.rightKendallDist_le_choose_two`,
  `Equiv.Perm.rightKendallDist_mul_revPerm`, `Equiv.Perm.range_transpositionDist_fin`,
  `Equiv.Perm.range_rightKendallDist_fin`: `(L - 1)`-regular connected Kendall adjacency graph,
  shortest-path metric identity, diameter `L * (L - 1) / 2`, and exact value ranges.
- `Equiv.Perm.permLexOrderIso`, `Equiv.Perm.permLexOrderIso_lt_iff`,
  `Equiv.Perm.rightKendallDist_leftMul_permLexOrderIso`,
  `Equiv.Perm.transpositionKendallBridge_witness`: canonical lexicographic order isomorphism
  `Fin L.factorial ≃o Perm (Fin L)` via `Equiv.Perm.lexLinearOrder (Fin L)` and the regular-action
  Kendall scaling factor `(L - 2)! * (L! - 1)` for all `L ≥ 2`.
-/

public section

open TauCeti
open PaperLib.Equiv.Perm (transpositionDist transpositionDist_def transpositionDist_one_right
  transpositionDist_comm transpositionDist_mul_left
  transpositionDist_eq_transpositionDist_inv_mul_one transpositionDist_eq_zero_iff
  transpositionDist_triangle isLeast_transpositionDist transpositionDist_isSwap_one)

namespace Equiv.Perm

/-! ### Adjacent Transpositions and Right-Multiplication Swap Formulas -/

/-- Predicate characterizing adjacent transpositions `(i, i + 1)` on `Fin L`. -/
def IsAdjSwap (L : ℕ) (τ : Perm (Fin L)) : Prop :=
  ∃ i : Fin (L - 1), τ = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Definitional unfolding of `Equiv.Perm.IsAdjSwap`. -/
theorem isAdjSwap_def (L : ℕ) (τ : Perm (Fin L)) :
    IsAdjSwap L τ = ∃ i : Fin (L - 1), τ = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  rfl

/-- Characterization of `Equiv.Perm.IsAdjSwap` via an adjacent index `i : Fin (L - 1)`. -/
@[simp]
theorem isAdjSwap_iff {L : ℕ} {τ : Perm (Fin L)} :
    IsAdjSwap L τ ↔ ∃ i : Fin (L - 1), τ = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
  Iff.rfl

/-- Every adjacent transposition on `Fin L` is a transposition (`Equiv.Perm.IsSwap`). -/
theorem IsAdjSwap.isSwap {L : ℕ} {τ : Perm (Fin L)} (h : IsAdjSwap L τ) : τ.IsSwap := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩, by simp [Fin.ext_iff], rfl⟩

/-- Adjacent transpositions are closed under inversion. -/
theorem IsAdjSwap.inv {L : ℕ} {τ : Perm (Fin L)} (h : IsAdjSwap L τ) : IsAdjSwap L τ⁻¹ := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, Equiv.swap_inv _ _⟩

/-- Every adjacent transposition is non-identity. -/
theorem IsAdjSwap.ne_one {L : ℕ} {τ : Perm (Fin L)} (h : IsAdjSwap L τ) : τ ≠ 1 := by
  obtain ⟨i, rfl⟩ := h
  intro heq
  have h0 := congrArg (fun σ : Perm (Fin L) ↦ (σ ⟨i.val, by omega⟩).val) heq
  simp [Equiv.swap_apply_left] at h0

/-- Adjacent transpositions on `Fin L` coincide with the simple reflections of
`TauCeti.permCoxeterSystem L`. -/
theorem isAdjSwap_iff_exists_simple {L : ℕ} {τ : Perm (Fin L)} :
    IsAdjSwap L τ ↔ ∃ i : Fin (L - 1), τ = (TauCeti.permCoxeterSystem L).simple i := by
  rw [isAdjSwap_iff]
  refine exists_congr fun i ↦ ?_
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  have h1 : TauCeti.BraidGroup.strand i = ⟨i.val, by omega⟩ :=
    Fin.ext (TauCeti.BraidGroup.val_strand i)
  have h2 : TauCeti.BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ :=
    Fin.ext (TauCeti.BraidGroup.val_strandSucc i)
  rw [h1, h2]

/-- Right-multiplying `r` by `Equiv.swap i j` places `r j` at index `i`. -/
theorem perm_mul_swap_apply_left {α : Type*} [DecidableEq α] (r : Perm α) (i j : α) :
    (r * Equiv.swap i j) i = r j := by
  simp

/-- Right-multiplying `r` by `Equiv.swap i j` places `r i` at index `j`. -/
theorem perm_mul_swap_apply_right {α : Type*} [DecidableEq α] (r : Perm α) (i j : α) :
    (r * Equiv.swap i j) j = r i := by
  simp

/-- Right-multiplying `r` by `Equiv.swap i j` fixes values at indices `k ≠ i, j`. -/
theorem perm_mul_swap_apply_of_ne {α : Type*} [DecidableEq α] (r : Perm α) {i j k : α}
    (hki : k ≠ i) (hkj : k ≠ j) :
    (r * Equiv.swap i j) k = r k := by
  simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Right-multiplying `r` by `Equiv.swap i j` fixes values at indices `k < i` when `i < j`. -/
theorem perm_mul_swap_apply_of_lt {α : Type*} [LinearOrder α] (r : Perm α) {i j k : α}
    (hij : i < j) (hki : k < i) :
    (r * Equiv.swap i j) k = r k :=
  perm_mul_swap_apply_of_ne r hki.ne (hki.trans hij).ne

/-- Right-multiplying `r` by `Equiv.swap i j` fixes values at strict intermediate indices
`i < k < j`. -/
theorem perm_mul_swap_apply_of_lt_of_lt {α : Type*} [LinearOrder α] (r : Perm α) {i j k : α}
    (hik : i < k) (hkj : k < j) :
    (r * Equiv.swap i j) k = r k :=
  perm_mul_swap_apply_of_ne r hik.ne' hkj.ne

/-- Right-multiplying `r` by `Equiv.swap i j` fixes values at indices `k > j` when `i < j`. -/
theorem perm_mul_swap_apply_of_gt {α : Type*} [LinearOrder α] (r : Perm α) {i j k : α}
    (hij : i < j) (hjk : j < k) :
    (r * Equiv.swap i j) k = r k :=
  perm_mul_swap_apply_of_ne r (hij.trans hjk).ne' hjk.ne'

/-- Full 5-case piecewise characterization of `(r * Equiv.swap i j) k` for `i < j` across the
regions `k < i`, `k = i`, `i < k < j`, `k = j`, and `j < k`. -/
theorem perm_mul_swap_apply_piecewise {α : Type*} [LinearOrder α] (r : Perm α) {i j : α}
    (hij : i < j) (k : α) :
    (r * Equiv.swap i j) k =
      if k < i then r k
      else if k = i then r j
      else if k < j then r k
      else if k = j then r i
      else r k := by
  rcases lt_trichotomy k i with hki | rfl | hik
  · simp [hki, perm_mul_swap_apply_of_lt r hij hki]
  · simp
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · simp [not_lt_of_gt hik, hik.ne', hkj, perm_mul_swap_apply_of_lt_of_lt r hik hkj]
    · simp [not_lt_of_gt hij, hij.ne']
    · have hjk' : ¬ k < j := not_lt_of_gt hjk
      have hki' : ¬ k < i := not_lt_of_gt (hij.trans hjk)
      simp [hki', (hij.trans hjk).ne', hjk', hjk.ne', perm_mul_swap_apply_of_gt r hij hjk]

/-- Five-region implication form of `(r * Equiv.swap i j) k` for `i < j`. -/
theorem perm_mul_swap_apply_cases {α : Type*} [LinearOrder α] (r : Perm α) {i j : α}
    (hij : i < j) (k : α) :
    (k < i → (r * Equiv.swap i j) k = r k) ∧
      (k = i → (r * Equiv.swap i j) k = r j) ∧
      (i < k → k < j → (r * Equiv.swap i j) k = r k) ∧
      (k = j → (r * Equiv.swap i j) k = r i) ∧
      (j < k → (r * Equiv.swap i j) k = r k) :=
  ⟨perm_mul_swap_apply_of_lt r hij, fun h ↦ h ▸ perm_mul_swap_apply_left r i j,
    perm_mul_swap_apply_of_lt_of_lt r, fun h ↦ h ▸ perm_mul_swap_apply_right r i j,
    perm_mul_swap_apply_of_gt r hij⟩

/-! ### Right-Edit Kendall Distance, Minimality, and Left Invariance -/

/-- Left-translation-invariant (right-edit) Kendall tau distance between permutations `r` and `s`
of `Fin L`, defined as `PaperLib.Equiv.Perm.kendallDist r⁻¹ s⁻¹`. -/
def rightKendallDist {L : ℕ} (r s : Perm (Fin L)) : ℕ :=
  PaperLib.Equiv.Perm.kendallDist r⁻¹ s⁻¹

/-- Definitional unfolding of `Equiv.Perm.rightKendallDist`. -/
theorem rightKendallDist_def {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = PaperLib.Equiv.Perm.kendallDist r⁻¹ s⁻¹ := by
  rfl

/-- Closed-form inversion formula: `rightKendallDist r s` equals the number of inversions of
`r⁻¹ * s`. -/
theorem rightKendallDist_eq_card_inversions {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = (Finset.univ.inversions ⇑(r⁻¹ * s)).card := by
  rw [rightKendallDist_def, PaperLib.Equiv.Perm.kendallDist_eq_card_inversions_inv_mul_symm,
    inv_inv]

/-- Symmetric closed-form inversion formula: `rightKendallDist r s` equals the number of
inversions of `s⁻¹ * r`. -/
theorem rightKendallDist_eq_card_inversions_symm {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = (Finset.univ.inversions ⇑(s⁻¹ * r)).card := by
  rw [rightKendallDist_def, PaperLib.Equiv.Perm.kendallDist_eq_inversions, inv_inv]

/-- Coxeter length formula: `rightKendallDist r s` equals the length of `r⁻¹ * s` in
`TauCeti.permCoxeterSystem L`. -/
theorem rightKendallDist_eq_coxeterLength {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = (TauCeti.permCoxeterSystem L).length (r⁻¹ * s) := by
  rw [rightKendallDist_eq_card_inversions, TauCeti.permCoxeterSystem_length_eq_card_inversion,
    Finset.inversions_univ]

private theorem list_adjSwap_iff_exists_word {L : ℕ} (l : List (Perm (Fin L))) :
    (∀ τ ∈ l, IsAdjSwap L τ) ↔
      ∃ ω : List (Fin (L - 1)), l = ω.map (TauCeti.permCoxeterSystem L).simple := by
  induction l with
  | nil => exact ⟨fun _ ↦ ⟨[], rfl⟩, fun _ τ hτ ↦ nomatch hτ⟩
  | cons a tl ih =>
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := isAdjSwap_iff_exists_simple.mp (h a List.mem_cons_self)
      obtain ⟨ω, rfl⟩ := ih.mp fun τ hτ ↦ h τ (List.mem_cons_of_mem _ hτ)
      exact ⟨i :: ω, rfl⟩
    · rintro ⟨ω, hω⟩ τ hτ
      rcases ω with _ | ⟨i, ω⟩
      · simp at hω
      · simp only [List.map_cons, List.cons.injEq] at hω
        rcases hω with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp hτ with rfl | hmem
        · exact isAdjSwap_iff_exists_simple.mpr ⟨i, rfl⟩
        · exact ih.mpr ⟨ω, rfl⟩ τ hmem

/-- `rightKendallDist r s` is the minimum length of an adjacent-transposition list `l` satisfying
`r * l.prod = s`. -/
theorem isLeast_rightKendallDist {L : ℕ} (r s : Perm (Fin L)) :
    IsLeast {k : ℕ | ∃ l : List (Perm (Fin L)),
      (∀ τ ∈ l, IsAdjSwap L τ) ∧ r * l.prod = s ∧ l.length = k}
      (rightKendallDist r s) := by
  set cs := TauCeti.permCoxeterSystem L
  rw [rightKendallDist_eq_coxeterLength]
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (r⁻¹ * s)
    refine ⟨ω.map cs.simple, (list_adjSwap_iff_exists_word _).mpr ⟨ω, rfl⟩, ?_, ?_⟩
    · have hwp : (ω.map cs.simple).prod = cs.wordProd ω := rfl
      rw [hwp, ← hprod, mul_inv_cancel_left]
    · rw [List.length_map, ← hω.eq, ← hprod]
  · rintro k ⟨l, hl, hprod, rfl⟩
    obtain ⟨ω, rfl⟩ := (list_adjSwap_iff_exists_word l).mp hl
    have hwp : cs.wordProd ω = r⁻¹ * s := eq_inv_mul_of_mul_eq hprod
    rw [List.length_map, ← hwp]
    exact cs.length_wordProd_le ω

/-- `transpositionDist r s` is the minimum length of a transposition list `l` satisfying
`r * l.prod = s`. -/
theorem isLeast_transpositionDist_right {α : Type*} [Finite α] [DecidableEq α] (r s : Perm α) :
    IsLeast {k : ℕ | ∃ l : List (Perm α), (∀ τ ∈ l, τ.IsSwap) ∧ r * l.prod = s ∧ l.length = k}
      (transpositionDist r s) := by
  have h := isLeast_transpositionDist (r⁻¹ * s) 1
  simp only [inv_one, mul_one] at h
  rw [← transpositionDist_eq_transpositionDist_inv_mul_one] at h
  have hset : {m : ℕ | ∃ l : List (Perm α), (∀ g ∈ l, g.IsSwap) ∧ l.prod = r⁻¹ * s ∧ l.length = m} =
      {k : ℕ | ∃ l : List (Perm α), (∀ τ ∈ l, τ.IsSwap) ∧ r * l.prod = s ∧ l.length = k} := by
    ext k
    exact exists_congr fun l ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨mul_eq_of_eq_inv_mul, eq_inv_mul_of_mul_eq⟩
  rwa [hset] at h

/-- Every adjacent transposition is a transposition, so `transpositionDist ≤ rightKendallDist`. -/
theorem transpositionDist_le_rightKendallDist {L : ℕ} (r s : Perm (Fin L)) :
    transpositionDist r s ≤ rightKendallDist r s := by
  classical
  obtain ⟨l, hl, hprod, hlen⟩ := (isLeast_rightKendallDist r s).1
  exact (isLeast_transpositionDist_right r s).2 ⟨l, fun τ hτ ↦ (hl τ hτ).isSwap, hprod, hlen⟩

/-- Self-distance vanishes for `rightKendallDist`. -/
@[simp]
theorem rightKendallDist_self {L : ℕ} (r : Perm (Fin L)) :
    rightKendallDist r r = 0 := by
  rw [rightKendallDist_def, PaperLib.Equiv.Perm.kendallDist_self]

/-- `rightKendallDist r s = 0` holds if and only if `r = s`. -/
@[simp]
theorem rightKendallDist_eq_zero_iff {L : ℕ} {r s : Perm (Fin L)} :
    rightKendallDist r s = 0 ↔ r = s := by
  rw [rightKendallDist_def, PaperLib.Equiv.Perm.kendallDist_eq_zero_iff, inv_inj]

/-- Strict positivity of `rightKendallDist` on distinct permutations. -/
theorem rightKendallDist_pos_iff {L : ℕ} {r s : Perm (Fin L)} :
    0 < rightKendallDist r s ↔ r ≠ s :=
  Nat.pos_iff_ne_zero.trans rightKendallDist_eq_zero_iff.not

/-- Symmetry of `rightKendallDist`. -/
theorem rightKendallDist_comm {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = rightKendallDist s r := by
  rw [rightKendallDist_def, rightKendallDist_def, PaperLib.Equiv.Perm.kendallDist_comm]

/-- Triangle inequality for `rightKendallDist`. -/
theorem rightKendallDist_triangle {L : ℕ} (r s t : Perm (Fin L)) :
    rightKendallDist r t ≤ rightKendallDist r s + rightKendallDist s t :=
  PaperLib.Equiv.Perm.kendallDist_triangle r⁻¹ s⁻¹ t⁻¹

/-- Left-translation invariance of `rightKendallDist`: multiplying both arguments on the left by
`u` preserves `rightKendallDist`. -/
@[simp]
theorem rightKendallDist_mul_left {L : ℕ} (u r s : Perm (Fin L)) :
    rightKendallDist (u * r) (u * s) = rightKendallDist r s := by
  rw [rightKendallDist_def, rightKendallDist_def, mul_inv_rev, mul_inv_rev,
    PaperLib.Equiv.Perm.kendallDist_mul_right]

/-- Reduction of `rightKendallDist r s` to the distance from `1` to `r⁻¹ * s`. -/
theorem rightKendallDist_eq_one_inv_mul {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = rightKendallDist 1 (r⁻¹ * s) := by
  rw [← rightKendallDist_mul_left r⁻¹ r s, inv_mul_cancel]

/-- Symmetric reduction of `rightKendallDist r s` to the distance from `1` to `s⁻¹ * r`. -/
theorem rightKendallDist_eq_one_inv_mul_symm {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s = rightKendallDist 1 (s⁻¹ * r) := by
  rw [rightKendallDist_comm, rightKendallDist_eq_one_inv_mul]

/-- The right-edit Kendall distance from `1` to `r` equals the number of inversions of `r`. -/
@[simp]
theorem rightKendallDist_one_left {L : ℕ} (r : Perm (Fin L)) :
    rightKendallDist 1 r = (Finset.univ.inversions ⇑r).card := by
  rw [rightKendallDist_eq_card_inversions, inv_one, one_mul]

/-- The right-edit Kendall distance from `r` to `1` equals the number of inversions of `r`. -/
@[simp]
theorem rightKendallDist_one_right {L : ℕ} (r : Perm (Fin L)) :
    rightKendallDist r 1 = (Finset.univ.inversions ⇑r).card := by
  rw [rightKendallDist_eq_card_inversions_symm, inv_one, one_mul]

/-! ### Group Norms and Metric-Space Wrappers -/

/-- Real-valued `GroupNorm` on `Equiv.Perm α` induced by `transpositionDist 1 ·`. -/
noncomputable def transpositionGroupNorm (α : Type*) [Finite α] : GroupNorm (Perm α) where
  toFun r := (transpositionDist 1 r : ℝ)
  map_one' := by simp
  mul_le' r s := by
    have h : transpositionDist 1 (r * s) ≤ transpositionDist 1 r + transpositionDist 1 s := by
      calc
        transpositionDist 1 (r * s)
          ≤ transpositionDist 1 r + transpositionDist r (r * s) :=
            transpositionDist_triangle 1 r (r * s)
        _ = transpositionDist 1 r + transpositionDist 1 s := by
            rw [← transpositionDist_mul_left r 1 s, mul_one]
    exact_mod_cast h
  inv' r := by
    have h : transpositionDist 1 r⁻¹ = transpositionDist 1 r := by
      rw [← transpositionDist_mul_left r 1 r⁻¹, mul_one, mul_inv_cancel, transpositionDist_comm]
    exact_mod_cast h
  eq_one_of_map_eq_zero' _ hr :=
    (transpositionDist_eq_zero_iff.mp (Nat.cast_eq_zero.mp hr)).symm

/-- Evaluation of `transpositionGroupNorm` casts `transpositionDist 1 r` to `ℝ`. -/
@[simp]
theorem transpositionGroupNorm_apply {α : Type*} [Finite α] (r : Perm α) :
    transpositionGroupNorm α r = (transpositionDist 1 r : ℝ) := by
  rfl

/-- Real-valued `GroupNorm` on `Equiv.Perm (Fin L)` induced by `rightKendallDist 1 ·`. -/
noncomputable def rightKendallGroupNorm (L : ℕ) : GroupNorm (Perm (Fin L)) where
  toFun r := (rightKendallDist 1 r : ℝ)
  map_one' := by simp
  mul_le' r s := by
    have h : rightKendallDist 1 (r * s) ≤ rightKendallDist 1 r + rightKendallDist 1 s := by
      calc
        rightKendallDist 1 (r * s)
          ≤ rightKendallDist 1 r + rightKendallDist r (r * s) :=
            rightKendallDist_triangle 1 r (r * s)
        _ = rightKendallDist 1 r + rightKendallDist 1 s := by
            rw [← rightKendallDist_mul_left r 1 s, mul_one]
    exact_mod_cast h
  inv' r := by
    have h : rightKendallDist 1 r⁻¹ = rightKendallDist 1 r := by
      rw [← rightKendallDist_mul_left r 1 r⁻¹, mul_one, mul_inv_cancel, rightKendallDist_comm]
    exact_mod_cast h
  eq_one_of_map_eq_zero' _ hr :=
    (rightKendallDist_eq_zero_iff.mp (Nat.cast_eq_zero.mp hr)).symm

/-- Evaluation of `rightKendallGroupNorm` casts `rightKendallDist 1 r` to `ℝ`. -/
@[simp]
theorem rightKendallGroupNorm_apply {L : ℕ} (r : Perm (Fin L)) :
    rightKendallGroupNorm L r = (rightKendallDist 1 r : ℝ) := by
  rfl

/-- Type wrapper equipping `Equiv.Perm α` with the real-valued transposition Cayley metric. -/
@[ext]
structure WithTranspositionDist (α : Type*) where
  /-- Wraps a permutation of `α` into `WithTranspositionDist α`. -/
  ofPerm ::
  /-- Extracts the underlying permutation of `α`. -/
  toPerm : Perm α

/-- Unwrapping `WithTranspositionDist.ofPerm` recovers the permutation. -/
@[simp]
theorem WithTranspositionDist.toPerm_ofPerm {α : Type*} (r : Perm α) :
    (WithTranspositionDist.ofPerm r).toPerm = r :=
  rfl

/-- Re-wrapping `x.toPerm` in `WithTranspositionDist` recovers `x`. -/
@[simp]
theorem WithTranspositionDist.ofPerm_toPerm {α : Type*} (x : WithTranspositionDist α) :
    WithTranspositionDist.ofPerm x.toPerm = x :=
  rfl

/-- `WithTranspositionDist α` is inhabited by the identity permutation. -/
instance instInhabitedWithTranspositionDist (α : Type*) : Inhabited (WithTranspositionDist α) :=
  ⟨.ofPerm 1⟩

/-- Canonical `MetricSpace` structure on `WithTranspositionDist α` with distance
`transpositionDist`. -/
noncomputable instance instMetricSpaceWithTranspositionDist {α : Type*} [Finite α] :
    MetricSpace (WithTranspositionDist α) where
  dist x y := (transpositionDist x.toPerm y.toPerm : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [transpositionDist_comm]
  dist_triangle x y z := by exact_mod_cast transpositionDist_triangle x.toPerm y.toPerm z.toPerm
  eq_of_dist_eq_zero h :=
    WithTranspositionDist.ext (transpositionDist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h))

/-- Metric distance on `WithTranspositionDist α` casts `transpositionDist` to `ℝ`. -/
@[simp]
theorem dist_withTranspositionDist {α : Type*} [Finite α] (x y : WithTranspositionDist α) :
    dist x y = (transpositionDist x.toPerm y.toPerm : ℝ) :=
  rfl

/-- Type wrapper equipping `Equiv.Perm (Fin L)` with the real-valued right-edit Kendall metric. -/
@[ext]
structure WithKendallDist (L : ℕ) where
  /-- Wraps a permutation of `Fin L` into `WithKendallDist L`. -/
  ofPerm ::
  /-- Extracts the underlying permutation of `Fin L`. -/
  toPerm : Perm (Fin L)

/-- Unwrapping `WithKendallDist.ofPerm` recovers the permutation. -/
@[simp]
theorem WithKendallDist.toPerm_ofPerm {L : ℕ} (r : Perm (Fin L)) :
    (WithKendallDist.ofPerm r).toPerm = r :=
  rfl

/-- Re-wrapping `x.toPerm` in `WithKendallDist` recovers `x`. -/
@[simp]
theorem WithKendallDist.ofPerm_toPerm {L : ℕ} (x : WithKendallDist L) :
    WithKendallDist.ofPerm x.toPerm = x :=
  rfl

/-- `WithKendallDist L` is inhabited by the identity permutation. -/
instance instInhabitedWithKendallDist (L : ℕ) : Inhabited (WithKendallDist L) :=
  ⟨.ofPerm 1⟩

/-- Canonical `MetricSpace` structure on `WithKendallDist L` with distance
`rightKendallDist`. -/
noncomputable instance instMetricSpaceWithKendallDist (L : ℕ) :
    MetricSpace (WithKendallDist L) where
  dist x y := (rightKendallDist x.toPerm y.toPerm : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [rightKendallDist_comm]
  dist_triangle x y z := by exact_mod_cast rightKendallDist_triangle x.toPerm y.toPerm z.toPerm
  eq_of_dist_eq_zero h :=
    WithKendallDist.ext (rightKendallDist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h))

/-- Metric distance on `WithKendallDist L` casts `rightKendallDist` to `ℝ`. -/
@[simp]
theorem dist_withKendallDist {L : ℕ} (x y : WithKendallDist L) :
    dist x y = (rightKendallDist x.toPerm y.toPerm : ℝ) :=
  rfl

/-! ### Kendall Adjacency Graph, Diameter, and Exact Value Ranges -/

/-- Kendall adjacency graph on `Equiv.Perm (Fin L)` joining permutations that differ by right
multiplication with a single adjacent transposition. -/
def kendallAdjGraph (L : ℕ) : SimpleGraph (Perm (Fin L)) where
  Adj u v := ∃ τ : Perm (Fin L), IsAdjSwap L τ ∧ u * τ = v
  symm := ⟨fun _ _ ⟨τ, hτ, h⟩ ↦ ⟨τ⁻¹, hτ.inv, by rw [← h, mul_inv_cancel_right]⟩⟩
  loopless := ⟨fun u ⟨τ, hτ, h⟩ ↦ hτ.ne_one (mul_left_cancel (h.trans (mul_one u).symm))⟩

/-- Adjacency in `kendallAdjGraph L` holds iff `v = u * τ` for an adjacent transposition `τ`. -/
@[simp]
theorem kendallAdjGraph_adj {L : ℕ} {u v : Perm (Fin L)} :
    (kendallAdjGraph L).Adj u v ↔ ∃ τ : Perm (Fin L), IsAdjSwap L τ ∧ u * τ = v :=
  Iff.rfl

/-- Two permutations are adjacent in `kendallAdjGraph L` iff `rightKendallDist u v = 1`. -/
theorem kendallAdjGraph_adj_iff_rightKendallDist_eq_one {L : ℕ} {u v : Perm (Fin L)} :
    (kendallAdjGraph L).Adj u v ↔ rightKendallDist u v = 1 := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hle : rightKendallDist u (u * τ) ≤ 1 :=
      (isLeast_rightKendallDist u (u * τ)).2 ⟨[τ], fun _ h ↦ (List.mem_singleton.mp h) ▸ hτ,
        by simp, rfl⟩
    have hne : rightKendallDist u (u * τ) ≠ 0 := by
      rw [ne_eq, rightKendallDist_eq_zero_iff]
      intro heq
      exact hτ.ne_one (mul_left_cancel (heq.symm.trans (mul_one u).symm))
    omega
  · intro h1
    obtain ⟨l, hl, hprod, hlen⟩ := h1 ▸ (isLeast_rightKendallDist u v).1
    obtain ⟨τ, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨τ, hl τ (List.mem_singleton_self τ), by simpa using hprod⟩

private def walkOfAdjSwapList {L : ℕ} :
    ∀ (r : Perm (Fin L)) (l : List (Perm (Fin L))),
      (∀ τ ∈ l, IsAdjSwap L τ) → (kendallAdjGraph L).Walk r (r * l.prod)
  | r, [], _ => .copy .nil rfl (mul_one r).symm
  | r, τ :: tl, hl =>
    have hadj : (kendallAdjGraph L).Adj r (r * τ) :=
      kendallAdjGraph_adj.mpr ⟨τ, hl τ List.mem_cons_self, rfl⟩
    have hw := walkOfAdjSwapList (r * τ) tl (fun σ hσ ↦ hl σ (List.mem_cons_of_mem _ hσ))
    .cons hadj (hw.copy rfl (by rw [List.prod_cons, mul_assoc]))

private theorem length_walkOfAdjSwapList {L : ℕ} (r : Perm (Fin L))
    (l : List (Perm (Fin L))) (hl : ∀ τ ∈ l, IsAdjSwap L τ) :
    (walkOfAdjSwapList r l hl).length = l.length := by
  induction l generalizing r with
  | nil => rfl
  | cons τ tl ih =>
    dsimp only [walkOfAdjSwapList]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, ih (r * τ)]
    rfl

/-- The Kendall adjacency graph on `Equiv.Perm (Fin L)` is connected for every `L : ℕ`. -/
theorem connected_kendallAdjGraph (L : ℕ) : (kendallAdjGraph L).Connected := by
  refine ⟨fun r s ↦ ?_⟩
  obtain ⟨l, hl, hprod, _⟩ := (isLeast_rightKendallDist r s).1
  exact ⟨(walkOfAdjSwapList r l hl).copy rfl hprod⟩

private theorem rightKendallDist_le_walk_length {L : ℕ} {u w : Perm (Fin L)}
    (p : (kendallAdjGraph L).Walk u w) : rightKendallDist u w ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hab : rightKendallDist a b = 1 :=
      kendallAdjGraph_adj_iff_rightKendallDist_eq_one.mp hadj
    have htri := rightKendallDist_triangle a b c
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Graph-theoretic shortest-path distance in `kendallAdjGraph L` coincides with
`rightKendallDist`. -/
theorem dist_kendallAdjGraph_eq_rightKendallDist {L : ℕ} (r s : Perm (Fin L)) :
    (kendallAdjGraph L).dist r s = rightKendallDist r s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hprod, hlen⟩ := (isLeast_rightKendallDist r s).1
    let w := (walkOfAdjSwapList r l hl).copy rfl hprod
    calc
      (kendallAdjGraph L).dist r s ≤ w.length := SimpleGraph.dist_le w
      _ = rightKendallDist r s := by simp [w, length_walkOfAdjSwapList, hlen]
  · obtain ⟨p, hp⟩ := (connected_kendallAdjGraph L).exists_walk_length_eq_dist r s
    rw [← hp]
    exact rightKendallDist_le_walk_length p

/-- Every vertex `r` in `kendallAdjGraph L` has degree `L - 1`. -/
theorem card_neighborSet_kendallAdjGraph {L : ℕ} (r : Perm (Fin L)) :
    Nat.card ((kendallAdjGraph L).neighborSet r) = L - 1 := by
  let f : Fin (L - 1) → (kendallAdjGraph L).neighborSet r := fun i ↦
    ⟨r * (TauCeti.permCoxeterSystem L).simple i,
      ⟨(TauCeti.permCoxeterSystem L).simple i, isAdjSwap_iff_exists_simple.mpr ⟨i, rfl⟩, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨v, τ, hτ, hv⟩ ↦ ?_⟩
    · have hmul : r * (TauCeti.permCoxeterSystem L).simple i =
          r * (TauCeti.permCoxeterSystem L).simple j := congrArg Subtype.val hij
      have hsimple := mul_left_cancel hmul
      rw [TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple] at hsimple
      exact TauCeti.BraidGroup.transposition_injective hsimple
    · obtain ⟨i, rfl⟩ := isAdjSwap_iff_exists_simple.mp hτ
      exact ⟨i, Subtype.ext hv⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- Upper bound `rightKendallDist r s ≤ L * (L - 1) / 2` on `Equiv.Perm (Fin L)`. -/
theorem rightKendallDist_le_choose_two {L : ℕ} (r s : Perm (Fin L)) :
    rightKendallDist r s ≤ L * (L - 1) / 2 := by
  rw [rightKendallDist_def, ← Nat.choose_two_right L]
  exact PaperLib.Equiv.Perm.kendallDist_le_choose_two r⁻¹ s⁻¹

/-- The right-edit Kendall distance between `r` and `r * Fin.revPerm` attains the maximum
`L * (L - 1) / 2`. -/
theorem rightKendallDist_mul_revPerm {L : ℕ} (r : Perm (Fin L)) :
    rightKendallDist r (r * Fin.revPerm) = L * (L - 1) / 2 := by
  have hrev_inv : (Fin.revPerm : Perm (Fin L))⁻¹ = Fin.revPerm := by
    ext i
    simp [Perm.inv_def]
  nth_rw 1 [← mul_one r]
  rw [rightKendallDist_mul_left, rightKendallDist_def, inv_one, hrev_inv,
    ← Nat.choose_two_right L, PaperLib.Equiv.Perm.kendallDist_one_revPerm]

private def prefixCyclePerm (L : ℕ) : ∀ k : ℕ, k < L → Perm (Fin L)
  | 0, _ => 1
  | k + 1, hk =>
    prefixCyclePerm L k (Nat.lt_of_succ_lt hk) * Equiv.swap ⟨0, by omega⟩ ⟨k + 1, hk⟩

private theorem prefixCyclePerm_fix_above {L : ℕ} :
    ∀ (k : ℕ) (hk : k < L) (m : Fin L), k < m.val → prefixCyclePerm L k hk m = m
  | 0, _, _, _ => rfl
  | k + 1, hk, m, hm => by
    simp only [prefixCyclePerm, Perm.coe_mul, Function.comp_apply]
    have hm0 : m ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hmk : m ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hm0 hmk]
    exact prefixCyclePerm_fix_above k (Nat.lt_of_succ_lt hk) m (by omega)

private theorem orbitCount_prefixCyclePerm {L : ℕ} :
    ∀ (k : ℕ) (hk : k < L), orbitCount (prefixCyclePerm L k hk) + k = L
  | 0, _ => by simp [prefixCyclePerm, orbitCount_one]
  | k + 1, hk => by
    simp only [prefixCyclePerm]
    have hfix : prefixCyclePerm L k (Nat.lt_of_succ_lt hk) ⟨k + 1, hk⟩ = ⟨k + 1, hk⟩ :=
      prefixCyclePerm_fix_above k (Nat.lt_of_succ_lt hk) ⟨k + 1, hk⟩ (by simp)
    have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
    have hstep := orbitCount_mul_swap_add_one hfix hne
    have ih := orbitCount_prefixCyclePerm k (Nat.lt_of_succ_lt hk)
    omega

/-- For `1 ≤ L`, the exact image of `transpositionDist` on `Equiv.Perm (Fin L)` is
`{0, ..., L - 1}`. -/
theorem range_transpositionDist_fin {L : ℕ} (hL : 1 ≤ L) :
    Set.range (Function.uncurry (transpositionDist (α := Fin L))) = Set.Iic (L - 1) := by
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  ext k
  simp only [Set.mem_range, Prod.exists, Function.uncurry_apply_pair, Set.mem_Iic]
  constructor
  · rintro ⟨r, s, rfl⟩
    have hpos : 0 < orbitCount (r * s⁻¹) := orbitCount_pos (r * s⁻¹)
    rw [transpositionDist_def, Nat.card_fin]
    omega
  · intro hk
    have hkL : k < L := by omega
    refine ⟨prefixCyclePerm L k hkL, 1, ?_⟩
    have horb := orbitCount_prefixCyclePerm k hkL
    rw [transpositionDist_one_right, Nat.card_fin]
    omega

/-- The exact image of `rightKendallDist` on `Equiv.Perm (Fin L)` is
`{0, ..., L * (L - 1) / 2}`. -/
theorem range_rightKendallDist_fin (L : ℕ) :
    Set.range (Function.uncurry (rightKendallDist (L := L))) = Set.Iic (L * (L - 1) / 2) := by
  set cs := TauCeti.permCoxeterSystem L
  obtain ⟨ω, hω, hrev⟩ := cs.exists_isReduced (Fin.revPerm : Perm (Fin L))
  have hlen : ω.length = L * (L - 1) / 2 := by
    have hrev_dist : rightKendallDist 1 (Fin.revPerm : Perm (Fin L)) = L * (L - 1) / 2 := by
      simpa using rightKendallDist_mul_revPerm (1 : Perm (Fin L))
    rw [rightKendallDist_eq_coxeterLength, inv_one, one_mul] at hrev_dist
    rw [← hω.eq, ← hrev, hrev_dist]
  ext k
  simp only [Set.mem_range, Prod.exists, Function.uncurry_apply_pair, Set.mem_Iic]
  constructor
  · rintro ⟨r, s, rfl⟩
    exact rightKendallDist_le_choose_two r s
  · intro hk
    refine ⟨1, cs.wordProd (ω.take k), ?_⟩
    rw [rightKendallDist_eq_coxeterLength, inv_one, one_mul, (hω.take k).eq,
      List.length_take_of_le (by omega)]

/-! ### Canonical Lexicographic Order Isomorphism and Regular-Action Kendall Scaling -/

section LexOrder

attribute [local instance] lexLinearOrder

/-- Canonical order isomorphism `Fin L.factorial ≃o Equiv.Perm (Fin L)` induced by the
lexicographic linear order `Equiv.Perm.lexLinearOrder (Fin L)`. -/
noncomputable def permLexOrderIso (L : ℕ) : Fin L.factorial ≃o Perm (Fin L) :=
  Fintype.orderIsoFinOfCardEq (Perm (Fin L))
    (Fintype.card_perm.trans (congrArg Nat.factorial (Fintype.card_fin L)))

/-- `(permLexOrderIso L).symm σ < (permLexOrderIso L).symm τ` holds if and only if `σ` precedes
`τ` at the first index where they differ. -/
theorem permLexOrderIso_lt_iff {L : ℕ} {σ τ : Perm (Fin L)} :
    (permLexOrderIso L).symm σ < (permLexOrderIso L).symm τ ↔
      ∃ k : Fin L, (∀ i < k, σ i = τ i) ∧ σ k < τ k :=
  (permLexOrderIso L).symm.lt_iff_lt.trans lexLT_iff_exists

private def diffIndices {L : ℕ} (p : Perm (Fin L) × Perm (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L ↦ p.1 i ≠ p.2 i

private theorem diffIndices_nonempty {L : ℕ} {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) :
    (diffIndices p).Nonempty := by
  have ⟨i, hi⟩ : ∃ i : Fin L, p.1 i ≠ p.2 i := by
    by_contra! h
    exact hp (Equiv.ext h)
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private def firstDiffIdx {L : ℕ} {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) : Fin L :=
  (diffIndices p).min' (diffIndices_nonempty hp)

private theorem firstDiffIdx_ne {L : ℕ} {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) :
    p.1 (firstDiffIdx hp) ≠ p.2 (firstDiffIdx hp) :=
  (Finset.mem_filter.mp ((diffIndices p).min'_mem (diffIndices_nonempty hp))).2

private theorem firstDiffIdx_eq_of_lt {L : ℕ} {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2)
    {i : Fin L} (hi : i < firstDiffIdx hp) : p.1 i = p.2 i := by
  by_contra hne
  exact not_le_of_gt hi
    ((diffIndices p).min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))

private theorem permLexOrderIso_lt_iff_firstDiffIdx {L : ℕ}
    {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) :
    (permLexOrderIso L).symm p.1 < (permLexOrderIso L).symm p.2 ↔
      p.1 (firstDiffIdx hp) < p.2 (firstDiffIdx hp) := by
  rw [permLexOrderIso_lt_iff]
  refine ⟨fun ⟨m, hm_eq, hm_lt⟩ ↦ ?_,
    fun h ↦ ⟨firstDiffIdx hp, fun _ ↦ firstDiffIdx_eq_of_lt hp, h⟩⟩
  have hmk : m = firstDiffIdx hp := by
    rcases lt_trichotomy m (firstDiffIdx hp) with hlt | rfl | hgt
    · exact absurd (firstDiffIdx_eq_of_lt hp hlt) hm_lt.ne
    · rfl
    · exact absurd (hm_eq _ hgt) (firstDiffIdx_ne hp)
  rwa [← hmk]

private theorem firstDiffIdx_mul_left {L : ℕ} (g : Perm (Fin L))
    {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) :
    firstDiffIdx (p := (g * p.1, g * p.2)) (fun h ↦ hp (mul_left_cancel h)) = firstDiffIdx hp := by
  have hd : diffIndices (g * p.1, g * p.2) = diffIndices p := by
    ext i
    simp [diffIndices, g.injective.ne_iff]
  simp only [firstDiffIdx, hd]

private theorem firstDiffIdx_swap_pair {L : ℕ} {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) :
    firstDiffIdx (p := (p.2, p.1)) hp.symm = firstDiffIdx hp := by
  have hd : diffIndices (p.2, p.1) = diffIndices p := by
    ext i
    simp [diffIndices, ne_comm]
  simp only [firstDiffIdx, hd]

private def firstDiffVal {L : ℕ} (hL : 2 ≤ L) (p : Perm (Fin L) × Perm (Fin L)) :
    Fin L × Fin L :=
  if hp : p.1 ≠ p.2 then (p.1 (firstDiffIdx hp), p.2 (firstDiffIdx hp))
  else (⟨0, by omega⟩, ⟨0, by omega⟩)

private theorem firstDiffVal_ne_iff {L : ℕ} (hL : 2 ≤ L) (p : Perm (Fin L) × Perm (Fin L)) :
    (firstDiffVal hL p).1 ≠ (firstDiffVal hL p).2 ↔ p.1 ≠ p.2 := by
  simp only [firstDiffVal]
  split_ifs with hp
  · exact ⟨fun _ ↦ hp, fun _ ↦ firstDiffIdx_ne hp⟩
  · simp [hp]

private theorem firstDiffVal_mem_inversions_iff {L : ℕ} (hL : 2 ≤ L) (u : Perm (Fin L))
    (p : Perm (Fin L) × Perm (Fin L)) :
    firstDiffVal hL p ∈ Finset.univ.inversions u ↔
      (permLexOrderIso L).symm p.1 < (permLexOrderIso L).symm p.2 ∧
        (permLexOrderIso L).symm (u * p.2) < (permLexOrderIso L).symm (u * p.1) := by
  rw [Finset.mem_inversions]
  simp only [Finset.mem_univ, true_and, firstDiffVal]
  split_ifs with hp
  · have hup : u * p.2 ≠ u * p.1 := fun h ↦ hp.symm (mul_left_cancel h)
    rw [permLexOrderIso_lt_iff_firstDiffIdx (p := p) hp,
      permLexOrderIso_lt_iff_firstDiffIdx (p := (u * p.2, u * p.1)) hup]
    have hidx :=
      (firstDiffIdx_mul_left u (p := (p.2, p.1)) hp.symm).trans (firstDiffIdx_swap_pair hp)
    dsimp only [Perm.mul_apply]
    rw [hidx]
  · push Not at hp
    simp [hp]

private theorem firstDiffVal_mul_left {L : ℕ} (hL : 2 ≤ L) (g : Perm (Fin L))
    {p : Perm (Fin L) × Perm (Fin L)} (hp : p.1 ≠ p.2) :
    firstDiffVal hL (g * p.1, g * p.2) = (g (firstDiffVal hL p).1, g (firstDiffVal hL p).2) := by
  have hgp : g * p.1 ≠ g * p.2 := fun h ↦ hp (mul_left_cancel h)
  dsimp only [firstDiffVal]
  rw [dite_eq_left_of_eq_true (eq_true hgp), dite_eq_left_of_eq_true (eq_true hp),
    firstDiffIdx_mul_left g hp]
  rfl

private theorem exists_perm_map_pair {L : ℕ} {a b a' b' : Fin L} (hab : a ≠ b) (ha'b' : a' ≠ b') :
    ∃ g : Perm (Fin L), g a = a' ∧ g b = b' := by
  let σ₁ : Perm (Fin L) := Equiv.swap a a'
  let σ₂ : Perm (Fin L) := Equiv.swap (σ₁ b) b'
  have hb₁ : σ₁ b ≠ a' := fun h ↦
    hab.symm (σ₁.injective (h.trans (Equiv.swap_apply_left a a').symm))
  exact ⟨σ₂ * σ₁, by simp [σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hb₁.symm ha'b'], by simp [σ₂]⟩

private theorem card_fiber_firstDiffVal_eq {L : ℕ} (hL : 2 ≤ L) {q q' : Fin L × Fin L}
    (hq : q.1 ≠ q.2) (hq' : q'.1 ≠ q'.2) :
    (Finset.univ.filter fun p ↦ firstDiffVal hL p = q).card =
      (Finset.univ.filter fun p ↦ firstDiffVal hL p = q').card := by
  obtain ⟨g, hg1, hg2⟩ := exists_perm_map_pair hq hq'
  refine Finset.card_bij (fun p _ ↦ (g * p.1, g * p.2)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (mul_left_cancel (Prod.mk.inj h).1)
      (mul_left_cancel (Prod.mk.inj h).2))
    fun p' hp' ↦ ⟨(g⁻¹ * p'.1, g⁻¹ * p'.2), ?_, by simp⟩
  · have hval : firstDiffVal hL p = q := (Finset.mem_filter.mp hp).2
    have hp_ne : p.1 ≠ p.2 := (firstDiffVal_ne_iff hL p).mp (hval ▸ hq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [firstDiffVal_mul_left hL g hp_ne, hval, hg1, hg2]⟩
  · have hval' : firstDiffVal hL p' = q' := (Finset.mem_filter.mp hp').2
    have hp'_ne : p'.1 ≠ p'.2 := (firstDiffVal_ne_iff hL p').mp (hval' ▸ hq')
    have heq := firstDiffVal_mul_left hL g (p := (g⁻¹ * p'.1, g⁻¹ * p'.2))
      fun h ↦ hp'_ne (mul_left_cancel h)
    simp only [mul_inv_cancel_left, hval'] at heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext
      (g.injective ((Prod.mk.inj heq).1.symm.trans hg1.symm))
      (g.injective ((Prod.mk.inj heq).2.symm.trans hg2.symm))⟩

private theorem card_offDiag_univ (α : Type*) [Fintype α] :
    ((Finset.univ : Finset α).offDiag).card = Fintype.card α * (Fintype.card α - 1) := by
  classical
  have hunion : (Finset.univ : Finset α) ×ˢ Finset.univ =
      (Finset.univ : Finset α).offDiag ∪ Finset.univ.diag := by
    ext x
    simp [ne_or_eq x.1 x.2]
  have hdisj : _root_.Disjoint (Finset.univ : Finset α).offDiag Finset.univ.diag :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_offDiag.mp h1).2.2 (Finset.mem_diag.mp h2).2
  have hdiag : (Finset.univ : Finset α).diag.card = Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun x _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ hx₁ _ hx₂ h ↦ Prod.ext h
        (((Finset.mem_diag.mp hx₁).2.symm.trans h).trans (Finset.mem_diag.mp hx₂).2))
      fun a _ ↦ ⟨(a, a), by simp, rfl⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_product, Finset.card_union_of_disjoint hdisj, hdiag, Finset.card_univ] at hcard
  have := (Nat.mul_sub_one (Fintype.card α) (Fintype.card α)).symm
  omega

private theorem card_fiber_firstDiffVal {L : ℕ} (hL : 2 ≤ L) {q : Fin L × Fin L} (hq : q.1 ≠ q.2) :
    (Finset.univ.filter fun p ↦ firstDiffVal hL p = q).card =
      (L - 2).factorial * (L.factorial - 1) := by
  let S := (Finset.univ : Finset (Perm (Fin L))).offDiag
  let T := (Finset.univ : Finset (Fin L)).offDiag
  have hmaps : ∀ p ∈ S, firstDiffVal hL p ∈ T := fun p hp ↦ Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _,
      (firstDiffVal_ne_iff hL p).mpr (Finset.mem_offDiag.mp hp).2.2⟩
  have hpart : S.card = ∑ q' ∈ T, (Finset.univ.filter fun p ↦ firstDiffVal hL p = q').card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := T) (f := firstDiffVal hL) hmaps]
    refine Finset.sum_congr rfl fun q' hq' ↦ congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(firstDiffVal_ne_iff hL p).mp
      (h.symm ▸ (Finset.mem_offDiag.mp hq').2.2), h⟩⟩
  have hconst : ∑ q' ∈ T, (Finset.univ.filter fun p ↦ firstDiffVal hL p = q').card =
      T.card * (Finset.univ.filter fun p ↦ firstDiffVal hL p = q).card := by
    rw [Finset.sum_congr rfl fun q' hq' ↦
      card_fiber_firstDiffVal_eq hL (Finset.mem_offDiag.mp hq').2.2 hq, Finset.sum_const,
      smul_eq_mul]
  have hoff_fin : T.card = L * (L - 1) := by
    dsimp only [T]
    rw [card_offDiag_univ, Fintype.card_fin]
  have hoff_perm : S.card = L.factorial * (L.factorial - 1) := by
    dsimp only [S]
    rw [card_offDiag_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac : L.factorial = L * (L - 1) * (L - 2).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ]
    ring
  have hmul_eq : (L * (L - 1)) * (Finset.univ.filter fun p ↦ firstDiffVal hL p = q).card =
      (L * (L - 1)) * ((L - 2).factorial * (L.factorial - 1)) := by
    nth_rw 1 [← hoff_fin]
    rw [← hconst, ← hpart, hoff_perm]
    nth_rw 1 [hfac]
    rw [mul_assoc]
  exact Nat.mul_left_cancel (Nat.mul_pos (by omega) (by omega)) hmul_eq

private theorem card_filter_equiv_prod {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α × α → Prop) (Q : β × β → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ p, P p ↔ Q (e p.1, e p.2)) :
    (Finset.univ.filter Q).card = (Finset.univ.filter P).card := by
  refine (Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ p).mp (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
    fun q hq ↦ ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩).symm
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hPQ _).mpr (by simpa using (Finset.mem_filter.mp hq).2)⟩

/-- **Regular-Action Kendall Scaling Theorem**: for every `L ≥ 2` and all
`r, s : Equiv.Perm (Fin L)`, conjugating the left-regular action `MulAction.toPerm` by
`(permLexOrderIso L).symm` scales `rightKendallDist r s` by `(L - 2)! * (L! - 1)`. -/
theorem rightKendallDist_leftMul_permLexOrderIso {L : ℕ} (hL : 2 ≤ L) (r s : Perm (Fin L)) :
    rightKendallDist ((permLexOrderIso L).symm.permCongr (MulAction.toPerm r))
      ((permLexOrderIso L).symm.permCongr (MulAction.toPerm s)) =
      (L - 2).factorial * (L.factorial - 1) * rightKendallDist r s := by
  let e : Perm (Fin L) ≃ Fin L.factorial := (permLexOrderIso L).symm.toEquiv
  have hmul : (e.permCongr (MulAction.toPerm r))⁻¹ * e.permCongr (MulAction.toPerm s) =
      e.permCongr (MulAction.toPerm (r⁻¹ * s)) := by
    change (e.permCongrHom (MulAction.toPermHom _ _ r))⁻¹ *
        e.permCongrHom (MulAction.toPermHom _ _ s) =
      e.permCongrHom (MulAction.toPermHom _ _ (r⁻¹ * s))
    rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
  set u := r⁻¹ * s
  rw [rightKendallDist_eq_card_inversions, hmul, rightKendallDist_eq_card_inversions]
  nth_rw 1 [Finset.inversions_univ]
  let P := Finset.univ.filter fun p : Perm (Fin L) × Perm (Fin L) ↦
    firstDiffVal hL p ∈ Finset.univ.inversions u
  have hbij : (Finset.univ.filter fun q : Fin L.factorial × Fin L.factorial ↦
        q.1 < q.2 ∧ e.permCongr (MulAction.toPerm u) q.2 <
          e.permCongr (MulAction.toPerm u) q.1).card = P.card :=
    card_filter_equiv_prod e _ _ fun p ↦ by
      rw [firstDiffVal_mem_inversions_iff hL u p]
      simp only [e, OrderIso.toEquiv_symm, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        MulAction.toPerm_apply, smul_eq_mul]
      rfl
  have hfib : P.card = ∑ q ∈ Finset.univ.inversions u,
      (Finset.univ.filter fun p ↦ firstDiffVal hL p = q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P) (t := Finset.univ.inversions u)
      (f := firstDiffVal hL) fun _ hp ↦ (Finset.mem_filter.mp hp).2]
    refine Finset.sum_congr rfl fun q hq ↦ congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hq, h⟩⟩
  have hsum : ∑ q ∈ Finset.univ.inversions u,
        (Finset.univ.filter fun p ↦ firstDiffVal hL p = q).card =
      (L - 2).factorial * (L.factorial - 1) * (Finset.univ.inversions u).card := by
    rw [Finset.sum_congr rfl fun q hq ↦
      card_fiber_firstDiffVal hL (Finset.mem_inversions.mp hq).2.2.1.ne, Finset.sum_const,
      smul_eq_mul, mul_comm]
  exact hbij.trans (hfib.trans hsum)

/-- Non-degenerate concrete witness on `Equiv.Perm (Fin 3)` exercising adjacent transpositions,
right-edit Kendall distance, transposition distance, Kendall graph adjacency, and the regular-action
lexicographic scaling factor `5`. -/
theorem transpositionKendallBridge_witness :
    let τ : Perm (Fin 3) := Equiv.swap 1 2
    IsAdjSwap 3 τ ∧
      rightKendallDist (1 : Perm (Fin 3)) τ = 1 ∧
      transpositionDist (1 : Perm (Fin 3)) τ = 1 ∧
      (kendallAdjGraph 3).Adj 1 τ ∧
      rightKendallDist ((permLexOrderIso 3).symm.permCongr (MulAction.toPerm (1 : Perm (Fin 3))))
        ((permLexOrderIso 3).symm.permCongr (MulAction.toPerm τ)) = 5 := by
  let τ : Perm (Fin 3) := Equiv.swap 1 2
  have hadj : IsAdjSwap 3 τ := isAdjSwap_iff.mpr ⟨⟨1, by omega⟩, rfl⟩
  have hgraph : (kendallAdjGraph 3).Adj 1 τ := kendallAdjGraph_adj.mpr ⟨τ, hadj, one_mul τ⟩
  have hrk : rightKendallDist (1 : Perm (Fin 3)) τ = 1 :=
    kendallAdjGraph_adj_iff_rightKendallDist_eq_one.mp hgraph
  have htd : transpositionDist (1 : Perm (Fin 3)) τ = 1 := by
    rw [transpositionDist_comm]
    exact transpositionDist_isSwap_one hadj.isSwap
  have hscale :
      rightKendallDist ((permLexOrderIso 3).symm.permCongr (MulAction.toPerm (1 : Perm (Fin 3))))
        ((permLexOrderIso 3).symm.permCongr (MulAction.toPerm τ)) = 5 := by
    rw [rightKendallDist_leftMul_permLexOrderIso (by decide : 2 ≤ 3), hrk]
    decide
  exact ⟨hadj, hrk, htd, hgraph, hscale⟩

end LexOrder

end Equiv.Perm
