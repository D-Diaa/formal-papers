/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiEdgeGraph.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.CyclicallyReduced
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Serre Graphs and Non-Backtracking Walk Entropy

This module extends `TauCeti.SerreGraph` with outgoing-dart neighborhoods, natural-number vertex
degrees (via `PaperLib.SemiEdgeGraph.ofSerreGraph`), endpoint characterizations for cyclically
reduced closed Serre paths (`TauCeti.SerreGraph.Path.IsCyclicallyReduced`), and the
Alon–Hoory–Linial non-backtracking walk entropy bounds (`TauCeti.SerreGraph.entropy_bound` and
`TauCeti.SerreGraph.entropy_bound_excess`), together with concrete non-vacuity and sharpness
witnesses on the `2`-vertex `3`-regular dipole `(PaperLib.SemiEdgeGraph.dipole 3).toSerreGraph`.

## Main declarations

* `TauCeti.SerreGraph.outDarts`, `TauCeti.SerreGraph.outDarts_def`,
  `TauCeti.SerreGraph.mem_outDarts`, `TauCeti.SerreGraph.deg`, `TauCeti.SerreGraph.deg_def`,
  `TauCeti.SerreGraph.deg_eq_ncard_outDarts`, `TauCeti.SerreGraph.deg_eq_card_filter`,
  `TauCeti.SerreGraph.sum_deg`: outgoing dart set, vertex degree, and handshaking identity.
* `TauCeti.SerreGraph.Path.isCyclicallyReduced_def`,
  `TauCeti.SerreGraph.Path.isCyclicallyReduced_toPath`: endpoint characterization and single-dart
  loop lemma for cyclically reduced closed Serre paths (re-exporting
  `TauCeti.SerreGraph.Path.IsCyclicallyReduced` from
  `TauCeti.Combinatorics.Graph.Serre.CyclicallyReduced`).
* `TauCeti.SerreGraph.entropy_bound`, `TauCeti.SerreGraph.entropy_bound_excess`:
  Alon–Hoory–Linial branching-entropy and excess-`k` inequalities for finite Serre graphs of
  minimum degree at least `2` with no cyclically reduced closed path of length `1 ≤ L ≤ 2 * r`.
* `PaperLib.SemiEdgeGraph.dipole_toSerreGraph_deg`,
  `PaperLib.SemiEdgeGraph.not_length_one_path_dipole`,
  `PaperLib.SemiEdgeGraph.exists_closed_reduced_path_two_dipole_three`,
  `PaperLib.SemiEdgeGraph.exists_closed_reduced_path_le_four_dipole_three`: concrete
  `[Nontrivial]` witnesses on the `2`-vertex `3`-edge theta multigraph
  `PaperLib.SemiEdgeGraph.dipole 3`.
-/

public section

open scoped BigOperators

namespace TauCeti.SerreGraph

/-! ### 1. Analytic Degree-Entropy and Base-2 Gibbs Helpers -/

section RealHelpers

private lemma nat_pow_ge_eight_pow (d : ℕ) (hd : 2 ≤ d) : 2 ^ (3 * (d - 2)) ≤ (d - 1) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep : 8 * (m - 1) ^ m ≤ m ^ (m + 1) := by
      rcases eq_or_lt_of_le hm with rfl | hm3
      · decide
      · rcases eq_or_lt_of_le (show 3 ≤ m by omega) with rfl | hm4
        · decide
        · have h1 : 2 * (m - 1) ^ m ≤ m ^ m := by
            have hbin : (m - 1) ^ m + m * (m - 1) ^ (m - 1) ≤ m ^ m := by
              have h := add_pow (m - 1) 1 m
              rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
              have hsub : ({m, m - 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
              have hle := Finset.sum_le_sum_of_subset
                (f := fun i ↦ (m - 1) ^ i * 1 ^ (m - i) * m.choose i) hsub
              rw [Finset.sum_pair (by omega : m ≠ m - 1), Nat.choose_self, one_pow, mul_one,
                mul_one, Nat.choose_symm_of_eq_add (by omega : m = (m - 1) + 1),
                Nat.choose_one_right, one_pow, mul_one] at hle
              rw [h]; linarith
            have h2 : (m - 1) ^ m ≤ m * (m - 1) ^ (m - 1) := by
              have hpow : (m - 1) ^ m = (m - 1) * (m - 1) ^ (m - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
              rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          calc 8 * (m - 1) ^ m = 4 * (2 * (m - 1) ^ m) := by ring
            _ ≤ m * m ^ m := Nat.mul_le_mul (by omega) h1
            _ = m ^ (m + 1) := by rw [pow_succ']
    rw [show 3 * (m + 1 - 2) = 3 * (m - 2) + 3 by omega, pow_add,
      show (2 : ℕ) ^ 3 = 8 by norm_num, mul_comm _ 8]
    exact (Nat.mul_le_mul_left 8 ih).trans hstep

private lemma degree_logb_two_ge (d : ℕ) (hd : 2 ≤ d) :
    3 * ((d : ℝ) - 2) ≤ (d : ℝ) * Real.logb 2 ((d : ℝ) - 1) := by
  have hnat : ((2 ^ (3 * (d - 2)) : ℕ) : ℝ) ≤ (((d - 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast nat_pow_ge_eight_pow d hd
  push_cast at hnat; rw [Nat.cast_sub (by omega), Nat.cast_one] at hnat
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hnat
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd, Nat.cast_ofNat] at hlog
  exact hlog

private lemma sum_mul_logb_two_inv_le_logb_card {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_pos : ∀ x ∈ s, 0 < p x) (hsum : ∑ x ∈ s, p x = 1) :
    ∑ x ∈ s, p x * Real.logb 2 (1 / p x) ≤ Real.logb 2 (s.card : ℝ) := by
  classical
  let f : ↥s → ENNReal := fun x ↦ ENNReal.ofReal (p x.1)
  have hf : ∑ x : ↥s, f x = 1 := by
    have hsum' : ∑ x : ↥s, p x.1 = 1 := by rw [Finset.sum_coe_sort]; exact hsum
    rw [← ENNReal.ofReal_one, ← hsum',
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hp_pos x.1 x.2).le)]
  let μ : PMF ↥s := PMF.ofFintype f hf
  have hgibbs := InformationTheory.pmfShannonEntropyReal_le_log_card μ
  rw [InformationTheory.pmfShannonEntropyReal_def, Fintype.card_coe] at hgibbs
  have hlog : ∑ x ∈ s, p x * Real.log (1 / p x) ≤ Real.log (s.card : ℝ) := by
    have hrewrite :
        ∑ x : ↥s, Real.negMulLog (μ x).toReal = ∑ x ∈ s, p x * Real.log (1 / p x) := by
      have hsub :
          ∑ x : ↥s, Real.negMulLog (μ x).toReal = ∑ x : ↥s, p x.1 * Real.log (1 / p x.1) :=
        Finset.sum_congr rfl fun x _ ↦ by
          have hx : (μ x).toReal = p x.1 := by
            simp [μ, f, ENNReal.toReal_ofReal (hp_pos x.1 x.2).le]
          rw [hx, Real.negMulLog, one_div, Real.log_inv]; ring
      rw [hsub, Finset.sum_coe_sort s (fun x ↦ p x * Real.log (1 / p x))]
    linarith
  have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  rw [Finset.sum_div] at hdiv
  simpa only [Real.logb, mul_div_assoc] using hdiv

end RealHelpers

/-! ### 2. Degrees, Cyclically Reduced Closed Paths, and Non-Backtracking Walk Entropy -/

section SerreEntropy

universe u v

/-- The set of outgoing darts at vertex `v` in a Serre graph `Γ`. -/
@[expose] def outDarts (Γ : SerreGraph.{u, v}) (v : Γ.V) : Set Γ.E :=
  (PaperLib.SemiEdgeGraph.ofSerreGraph Γ).dartSet v

/-- Definitional unfolding of `TauCeti.SerreGraph.outDarts`. -/
theorem outDarts_def (Γ : SerreGraph.{u, v}) (v : Γ.V) :
    Γ.outDarts v = {e | Γ.src e = v} := rfl

/-- Membership characterization for `TauCeti.SerreGraph.outDarts`. -/
@[simp, grind =]
theorem mem_outDarts (Γ : SerreGraph.{u, v}) {v : Γ.V} {e : Γ.E} :
    e ∈ Γ.outDarts v ↔ Γ.src e = v := Iff.rfl

/-- The natural-number out-degree of vertex `v` in a Serre graph `Γ` with finitely many darts,
defined via `PaperLib.SemiEdgeGraph.ofSerreGraph`. -/
noncomputable def deg (Γ : SerreGraph.{u, v}) [Finite Γ.E] (v : Γ.V) : ℕ :=
  (Set.toFinite (Γ.outDarts v)).toFinset.card

/-- Definitional unfolding of `TauCeti.SerreGraph.deg`. -/
theorem deg_def (Γ : SerreGraph.{u, v}) [Finite Γ.E] (v : Γ.V) :
    Γ.deg v = (PaperLib.SemiEdgeGraph.ofSerreGraph Γ).degree v := by
  rw [deg, ← Set.ncard_eq_toFinset_card (Γ.outDarts v) (Set.toFinite _),
    PaperLib.SemiEdgeGraph.degree_def]
  rfl

/-- `Γ.deg v` equals `(Γ.outDarts v).ncard`. -/
theorem deg_eq_ncard_outDarts (Γ : SerreGraph.{u, v}) [Finite Γ.E] (v : Γ.V) :
    Γ.deg v = (Γ.outDarts v).ncard :=
  (deg_def Γ v).trans (PaperLib.SemiEdgeGraph.degree_def _ v)

/-- In a `[Fintype Γ.E]` Serre graph, `Γ.deg v` is the cardinality of the finset of darts with
`src e = v`. -/
theorem deg_eq_card_filter (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (v : Γ.V) :
    Γ.deg v =
      (by classical exact (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = v).card) := by
  classical
  rw [deg_eq_ncard_outDarts, Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp

/-- Handshaking identity for finite Serre graphs: the sum of vertex degrees equals
`Fintype.card Γ.E`. -/
theorem sum_deg (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E] :
    ∑ v : Γ.V, Γ.deg v = Fintype.card Γ.E := by
  simp_rw [deg_def]
  exact (PaperLib.SemiEdgeGraph.ofSerreGraph Γ).sum_degree_eq_card_darts

/-- Endpoint characterization of `TauCeti.SerreGraph.Path.IsCyclicallyReduced`. -/
theorem Path.isCyclicallyReduced_def (Γ : SerreGraph.{u, v}) {a : Γ.V} (p : Γ.Path a a) :
    Path.IsCyclicallyReduced Γ p ↔
      Path.IsReduced Γ p ∧
        ∀ e ∈ (Path.darts Γ p).getLast?, ∀ f ∈ (Path.darts Γ p).head?, f ≠ Γ.rev e := by
  rw [Path.isCyclicallyReduced_iff, Path.isReduced_comp_iff]
  exact ⟨fun ⟨h, _, hlast⟩ ↦ ⟨h, hlast⟩, fun ⟨h, hlast⟩ ↦ ⟨h, h, hlast⟩⟩

/-- Every single-dart loop path `e.toPath : Γ.Path a a` is cyclically reduced. -/
theorem Path.isCyclicallyReduced_toPath (Γ : SerreGraph.{u, v}) {a : Γ.V} (e : Quiver.Hom a a) :
    Path.IsCyclicallyReduced Γ e.toPath := by
  simp [Path.isCyclicallyReduced_def, (Γ.rev_ne e.1).symm]

private noncomputable def outFinset (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (v : Γ.V) :
    Finset Γ.E := by
  classical exact Finset.univ.filter fun e ↦ Γ.src e = v

private lemma mem_outFinset (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {v : Γ.V} {e : Γ.E} :
    e ∈ outFinset Γ v ↔ Γ.src e = v := by
  classical simp [outFinset]

private lemma card_outFinset (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (v : Γ.V) :
    (outFinset Γ v).card = Γ.deg v := by
  rw [deg_eq_card_filter]; rfl

private noncomputable def nextDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (d : Γ.E) :
    Finset Γ.E := by
  classical exact (outFinset Γ (Γ.tgt d)).erase (Γ.rev d)

private lemma mem_nextDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {d d' : Γ.E} :
    d' ∈ nextDarts Γ d ↔ Γ.src d' = Γ.tgt d ∧ d' ≠ Γ.rev d := by
  classical simp only [nextDarts, Finset.mem_erase, mem_outFinset, and_comm]

private lemma card_nextDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (d : Γ.E) :
    (nextDarts Γ d).card = Γ.deg (Γ.tgt d) - 1 := by
  classical
  rw [← card_outFinset]
  exact Finset.card_erase_of_mem ((mem_outFinset Γ).mpr rfl)

private noncomputable def prevDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (d : Γ.E) :
    Finset Γ.E := by
  classical exact (nextDarts Γ (Γ.rev d)).image Γ.rev

private lemma mem_prevDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {d d' : Γ.E} :
    d' ∈ prevDarts Γ d ↔ Γ.tgt d' = Γ.src d ∧ d ≠ Γ.rev d' := by
  classical
  simp only [prevDarts, Finset.mem_image, mem_nextDarts, Γ.tgt_rev]
  exact ⟨fun ⟨e, ⟨hsrc, hne⟩, he⟩ ↦ ⟨he ▸ by simpa [tgt_def, Γ.rev_rev] using hsrc,
      fun h ↦ hne (by rw [← he, Γ.rev_rev] at h; rw [Γ.rev_rev]; exact h.symm)⟩,
    fun ⟨htgt, hne⟩ ↦ ⟨Γ.rev d', ⟨htgt, fun h ↦ hne (by rw [Γ.rev_rev] at h; exact h.symm)⟩,
      Γ.rev_rev d'⟩⟩

private lemma card_prevDarts (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (d : Γ.E) :
    (prevDarts Γ d).card = Γ.deg (Γ.src d) - 1 := by
  classical
  rw [prevDarts, Finset.card_image_of_injective _ Γ.rev_injective, card_nextDarts, Γ.tgt_rev]

private def IsNBSeq (Γ : SerreGraph.{u, v}) {r : ℕ} (w : Fin r → Γ.E) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < r),
    Γ.tgt (w ⟨i, Nat.lt_of_succ_lt hi⟩) = Γ.src (w ⟨i + 1, hi⟩) ∧
    w ⟨i + 1, hi⟩ ≠ Γ.rev (w ⟨i, Nat.lt_of_succ_lt hi⟩)

private def pathOfDartsAux (Γ : SerreGraph.{u, v}) {L : ℕ} (hL : 1 ≤ L) (w : Fin L → Γ.E)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L),
      Γ.tgt (w ⟨i, Nat.lt_of_succ_lt hi⟩) = Γ.src (w ⟨i + 1, hi⟩)) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ L),
      Γ.Path (Γ.src (w ⟨0, by omega⟩)) (Γ.tgt (w ⟨k - 1, by omega⟩))
  | 0, hk1, _ => absurd hk1 (by omega)
  | 1, _, _ => (Γ.dart (w ⟨0, by omega⟩)).toPath
  | k + 2, _, hkL =>
      (pathOfDartsAux Γ hL w hstep (k + 1) (by omega) (by omega)).cons
        ⟨w ⟨k + 1, by omega⟩, (hstep k (by omega)).symm, rfl⟩

private lemma pathOfDartsAux_darts (Γ : SerreGraph.{u, v}) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin L → Γ.E)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < L),
      Γ.tgt (w ⟨i, Nat.lt_of_succ_lt hi⟩) = Γ.src (w ⟨i + 1, hi⟩))
    (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    Path.darts Γ (pathOfDartsAux Γ hL w hstep k hk1 hkL) =
      List.ofFn fun i : Fin k ↦ w ⟨i.1, by omega⟩ := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    simp [pathOfDartsAux, Path.darts_toPath, List.ofFn_succ]
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hml : m + 1 ≤ L := by omega
      have ih' := ih hml
      change Path.darts Γ ((pathOfDartsAux Γ hL w hstep (m + 1) hm1 hml).cons _) = _
      rw [Path.darts_cons, ih']
      symm
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl

private lemma isCyclicallyReduced_of_closed_nbseq (Γ : SerreGraph.{u, v}) {L : ℕ} (hL : 1 ≤ L)
    (w : Fin L → Γ.E) (hnb : IsNBSeq Γ w)
    (htgt : Γ.tgt (w ⟨L - 1, by omega⟩) = Γ.src (w ⟨0, by omega⟩))
    (hrev : w ⟨0, by omega⟩ ≠ Γ.rev (w ⟨L - 1, by omega⟩)) :
    ∃ p : Γ.Path (Γ.src (w ⟨0, by omega⟩)) (Γ.src (w ⟨0, by omega⟩)),
      p.length = L ∧ Path.IsCyclicallyReduced Γ p := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < L),
      Γ.tgt (w ⟨i, Nat.lt_of_succ_lt hi⟩) = Γ.src (w ⟨i + 1, hi⟩) :=
    fun i hi ↦ (hnb i hi).1
  let p₀ := pathOfDartsAux Γ hL w hstep L hL le_rfl
  let p := p₀.cast rfl htgt
  have hdarts : Path.darts Γ p = List.ofFn w := by
    rw [Path.darts_cast, pathOfDartsAux_darts]
  refine ⟨p, ?_, ?_⟩
  · rw [← Path.length_darts Γ p, hdarts, List.length_ofFn]
  · rw [Path.isCyclicallyReduced_def, Path.isReduced_iff_isChain, hdarts]
    refine ⟨?_, fun e he f hf ↦ ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact (hnb i hi).2
    · have hl : (List.ofFn w).length = L := List.length_ofFn
      have hne : List.ofFn w ≠ [] := by
        intro hnil; have := congrArg List.length hnil; simp [hl] at this; omega
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at he
      rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hf
      rw [List.getLast_eq_getElem] at he
      rw [List.head_eq_getElem] at hf
      simp only [List.getElem_ofFn, hl] at he hf
      subst he; subst hf
      exact hrev

private lemma isNBSeq_snoc (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ} (hr : 1 ≤ r)
    (w : Fin r → Γ.E) (d : Γ.E) :
    IsNBSeq Γ (Fin.snoc (α := fun _ ↦ Γ.E) w d) ↔
      IsNBSeq Γ w ∧ d ∈ nextDarts Γ (w ⟨r - 1, by omega⟩) := by
  have hcast : ∀ (j : ℕ) (hj : j < r),
      Fin.snoc (α := fun _ ↦ Γ.E) w d ⟨j, by omega⟩ = w ⟨j, hj⟩ :=
    fun j hj ↦ Fin.snoc_castSucc (α := fun _ ↦ Γ.E) d w ⟨j, hj⟩
  have hlast : Fin.snoc (α := fun _ ↦ Γ.E) w d ⟨r, Nat.lt_succ_self r⟩ = d :=
    Fin.snoc_last (α := fun _ ↦ Γ.E) d w
  constructor
  · intro h; refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := h i (by omega)
      rw [hcast i (Nat.lt_of_succ_lt hi), hcast (i + 1) hi] at h1; exact h1
    · rw [mem_nextDarts]; have h1 := h (r - 1) (by omega)
      have hl : (⟨r - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hl, hlast, hcast (r - 1) (by omega)] at h1; exact ⟨h1.1.symm, h1.2⟩
  · rintro ⟨hw, hd⟩ i hi; rw [mem_nextDarts] at hd
    by_cases hir : i + 1 < r
    · rw [hcast i (Nat.lt_of_succ_lt hir), hcast (i + 1) hir]; exact hw i hir
    · have hl : (⟨i + 1, hi⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp; omega)
      have hp : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (r + 1)) = ⟨r - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hl, hp, hlast, hcast (r - 1) (by omega)]; exact ⟨hd.1.symm, hd.2⟩

private lemma isNBSeq_cons (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ} (hr : 1 ≤ r)
    (d : Γ.E) (w : Fin r → Γ.E) :
    IsNBSeq Γ (Fin.cons (α := fun _ ↦ Γ.E) d w) ↔
      IsNBSeq Γ w ∧ d ∈ prevDarts Γ (w ⟨0, by omega⟩) := by
  have h0 : Fin.cons (α := fun _ ↦ Γ.E) d w ⟨0, Nat.zero_lt_succ r⟩ = d :=
    Fin.cons_zero (α := fun _ ↦ Γ.E) d w
  have hs : ∀ (j : ℕ) (hj : j < r),
      Fin.cons (α := fun _ ↦ Γ.E) d w ⟨j + 1, Nat.succ_lt_succ hj⟩ = w ⟨j, hj⟩ :=
    fun j hj ↦ Fin.cons_succ (α := fun _ ↦ Γ.E) d w ⟨j, hj⟩
  constructor
  · intro h; refine ⟨fun i hi ↦ ?_, ?_⟩
    · have h1 := h (i + 1) (by omega)
      rw [hs i (Nat.lt_of_succ_lt hi), hs (i + 1) hi] at h1; exact h1
    · rw [mem_prevDarts]; have h1 := h 0 (by omega)
      rw [h0, hs 0 (by omega)] at h1; exact h1
  · rintro ⟨hw, hd⟩ i hi; rw [mem_prevDarts] at hd
    cases i with
    | zero => rw [h0, hs 0 (by omega)]; exact hd
    | succ j =>
      have hj : j + 1 < r := by omega
      rw [hs j (Nat.lt_of_succ_lt hj), hs (j + 1) hj]; exact hw j hj

private lemma eq_of_no_closed_reduced_path (Γ : SerreGraph.{u, v}) {r : ℕ} (hr : 1 ≤ r)
    (hno : ∀ (a : Γ.V) (p : Γ.Path a a), 1 ≤ p.length → p.length ≤ 2 * r →
      ¬ Path.IsCyclicallyReduced Γ p)
    {w₁ w₂ : Fin r → Γ.E} (hw₁ : IsNBSeq Γ w₁) (hw₂ : IsNBSeq Γ w₂)
    (hstart : Γ.src (w₁ ⟨0, by omega⟩) = Γ.src (w₂ ⟨0, by omega⟩))
    (hend : Γ.tgt (w₁ ⟨r - 1, by omega⟩) = Γ.tgt (w₂ ⟨r - 1, by omega⟩)) :
    w₁ = w₂ := by
  classical
  by_contra hne
  have hex : ∃ i : Fin r, w₁ i ≠ w₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S : Finset (Fin r) := Finset.univ.filter fun i ↦ w₁ i ≠ w₂ i
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let a : Fin r := S.min' hSne; let b : Fin r := S.max' hSne
  have ha_mem : a ∈ S := Finset.min'_mem S hSne
  have hb_mem : b ∈ S := Finset.max'_mem S hSne
  have hab : a.1 ≤ b.1 := Finset.min'_le S b hb_mem
  have ha_ne : w₁ a ≠ w₂ a := (Finset.mem_filter.mp ha_mem).2
  have hb_ne : w₁ b ≠ w₂ b := (Finset.mem_filter.mp hb_mem).2
  have hsrc_eq : Γ.src (w₁ a) = Γ.src (w₂ a) := by
    by_cases ha0 : a.1 = 0
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact hstart
    · have hprev_eq : w₁ ⟨a.1 - 1, by omega⟩ = w₂ ⟨a.1 - 1, by omega⟩ := by
        by_contra hpne
        have hle := Finset.min'_le S ⟨a.1 - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne⟩)
        change a.1 ≤ a.1 - 1 at hle; omega
      have h1 := (hw₁ (a.1 - 1) (by omega)).1; have h2 := (hw₂ (a.1 - 1) (by omega)).1
      rw [show (⟨a.1 - 1 + 1, by omega⟩ : Fin r) = a from Fin.ext (by dsimp; omega)] at h1 h2
      rw [← h1, ← h2, hprev_eq]
  have htgt_eq : Γ.tgt (w₁ b) = Γ.tgt (w₂ b) := by
    by_cases hbr : b.1 = r - 1
    · rw [show b = ⟨r - 1, by omega⟩ from Fin.ext hbr]; exact hend
    · have hnext_eq : w₁ ⟨b.1 + 1, by omega⟩ = w₂ ⟨b.1 + 1, by omega⟩ := by
        by_contra hnne
        have hle := Finset.le_max' S ⟨b.1 + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnne⟩)
        change b.1 + 1 ≤ b.1 at hle; omega
      rw [(hw₁ b.1 (by omega)).1, (hw₂ b.1 (by omega)).1, hnext_eq]
  let m : ℕ := b.1 - a.1 + 1
  let c : Fin (2 * m) → Γ.E := fun i ↦
    if _ : i.1 < m then w₁ ⟨a.1 + i.1, by omega⟩
    else Γ.rev (w₂ ⟨b.1 - (i.1 - m), by omega⟩)
  have hc_nb : IsNBSeq Γ c := by
    intro i hi
    by_cases h1 : i + 1 < m
    · have h0 : i < m := by omega
      simp only [c, h0, h1, ↓reduceDIte]
      simpa [show a.1 + i + 1 = a.1 + (i + 1) by omega] using hw₁ (a.1 + i) (by omega)
    · by_cases h0 : i < m
      · simp only [c, h0, h1, ↓reduceDIte]
        rw [show (⟨a.1 + i, by omega⟩ : Fin r) = b from Fin.ext (by dsimp; omega),
          show (⟨b.1 - (i + 1 - m), by omega⟩ : Fin r) = b from Fin.ext (by dsimp; omega)]
        exact ⟨htgt_eq, fun h ↦ hb_ne (Γ.rev_injective h.symm)⟩
      · simp only [c, h0, h1, ↓reduceDIte, Γ.tgt_rev]
        have hstep := hw₂ (b.1 - (i + 1 - m)) (by omega)
        have heq : b.1 - (i + 1 - m) + 1 = b.1 - (i - m) := by omega
        have h1' : Γ.tgt (w₂ ⟨b.1 - (i + 1 - m), by omega⟩) =
            Γ.src (w₂ ⟨b.1 - (i - m), by omega⟩) := by simpa [heq] using hstep.1
        have h2' : w₂ ⟨b.1 - (i - m), by omega⟩ ≠
            Γ.rev (w₂ ⟨b.1 - (i + 1 - m), by omega⟩) := by simpa [heq] using hstep.2
        refine ⟨h1'.symm, fun h ↦ ?_⟩; rw [Γ.rev_rev] at h; exact h2' h.symm
  have hc_tgt : Γ.tgt (c ⟨2 * m - 1, by omega⟩) = Γ.src (c ⟨0, by omega⟩) := by
    have hln : ¬ (2 * m - 1 < m) := by omega
    have h0 : 0 < m := by omega
    simp only [c, hln, h0, ↓reduceDIte, Γ.tgt_rev]
    rw [show (⟨b.1 - (2 * m - 1 - m), by omega⟩ : Fin r) = a from Fin.ext (by dsimp; omega),
      show (⟨a.1 + 0, by omega⟩ : Fin r) = a from Fin.ext (by simp)]
    exact hsrc_eq.symm
  have hc_rev : c ⟨0, by omega⟩ ≠ Γ.rev (c ⟨2 * m - 1, by omega⟩) := by
    have hln : ¬ (2 * m - 1 < m) := by omega
    have h0 : 0 < m := by omega
    simp only [c, hln, h0, ↓reduceDIte, Γ.rev_rev]
    rw [show (⟨b.1 - (2 * m - 1 - m), by omega⟩ : Fin r) = a from Fin.ext (by dsimp; omega),
      show (⟨a.1 + 0, by omega⟩ : Fin r) = a from Fin.ext (by simp)]
    exact ha_ne
  obtain ⟨p, hplen, hpred⟩ :=
    isCyclicallyReduced_of_closed_nbseq Γ (by omega : 1 ≤ 2 * m) c hc_nb hc_tgt hc_rev
  exact hno _ p (by omega) (by omega) hpred

private noncomputable def nbWalks (Γ : SerreGraph.{u, v}) [Fintype Γ.E] (r : ℕ) :
    Finset (Fin r → Γ.E) := by
  classical exact Finset.univ.filter (IsNBSeq Γ)

private lemma mem_nbWalks (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ} {w : Fin r → Γ.E} :
    w ∈ nbWalks Γ r ↔ IsNBSeq Γ w := by
  classical simp [nbWalks]

private noncomputable def walkProb (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ}
    (w : Fin r → Γ.E) : ℝ :=
  (1 / (Fintype.card Γ.E : ℝ)) *
    ∏ i : Fin r, if i.1 = 0 then (1 : ℝ) else 1 / ((Γ.deg (Γ.src (w i)) : ℝ) - 1)

private lemma walkProb_pos (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ}
    (hE : 0 < Fintype.card Γ.E) (hdeg : ∀ v : Γ.V, 2 ≤ Γ.deg v) (w : Fin r → Γ.E) :
    0 < walkProb Γ w := by
  unfold walkProb; refine mul_pos (by positivity) (Finset.prod_pos fun i _ ↦ ?_)
  split_ifs
  · exact zero_lt_one
  · have : (2 : ℝ) ≤ (Γ.deg (Γ.src (w i)) : ℝ) := by exact_mod_cast hdeg _
    exact one_div_pos.mpr (by linarith)

private lemma walkProb_snoc (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ}
    (hr : 1 ≤ r) (w : Fin r → Γ.E) (d : Γ.E) :
    walkProb Γ (Fin.snoc (α := fun _ ↦ Γ.E) w d) =
      walkProb Γ w * (1 / ((Γ.deg (Γ.src d) : ℝ) - 1)) := by
  unfold walkProb; rw [Fin.prod_univ_castSucc]
  have hlast : (Fin.last r).1 ≠ 0 := by dsimp; omega
  simp only [Fin.snoc_last, hlast, ↓reduceIte]; simp_rw [Fin.val_castSucc, Fin.snoc_castSucc]; ring

private lemma walkProb_cons (Γ : SerreGraph.{u, v}) [Fintype Γ.E] {r : ℕ}
    (hr : 1 ≤ r) (d : Γ.E) (w : Fin r → Γ.E) :
    walkProb Γ (Fin.cons (α := fun _ ↦ Γ.E) d w) =
      walkProb Γ w * (1 / ((Γ.deg (Γ.src (w ⟨0, by omega⟩)) : ℝ) - 1)) := by
  unfold walkProb; rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, Nat.add_one_ne_zero, Fin.cons_succ]
  have h0 : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  have hsplit : ∏ i : Fin r, 1 / ((Γ.deg (Γ.src (w i)) : ℝ) - 1) =
      (1 / ((Γ.deg (Γ.src (w ⟨0, by omega⟩)) : ℝ) - 1)) *
      ∏ i : Fin r, if i.1 = 0 then (1 : ℝ) else 1 / ((Γ.deg (Γ.src (w i)) : ℝ) - 1) := by
    rw [← Finset.mul_prod_erase _ _ h0,
      ← Finset.mul_prod_erase (s := (Finset.univ : Finset (Fin r)))
        (f := fun i ↦ if i.1 = 0 then (1 : ℝ) else 1 / ((Γ.deg (Γ.src (w i)) : ℝ) - 1)) h0]
    simp only [↓reduceIte, one_mul]; congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); simp [hi0]
  rw [hsplit]; ring

private lemma sum_walkProb_eq_inv_card (Γ : SerreGraph.{u, v}) [Fintype Γ.E]
    (hdeg : ∀ v : Γ.V, 2 ≤ Γ.deg v) :
    ∀ {r : ℕ} (i : Fin r) (d : Γ.E),
      ∑ w ∈ (by classical exact (nbWalks Γ r).filter (fun w ↦ w i = d)), walkProb Γ w =
        1 / (Fintype.card Γ.E : ℝ) := by
  classical
  intro r; induction r with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    intro i d
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi
      have hfilt : (nbWalks Γ 1).filter (fun w ↦ w ⟨0, by omega⟩ = d) = {fun _ ↦ d} := by
        ext w; simp only [Finset.mem_filter, mem_nbWalks, Finset.mem_singleton]
        refine ⟨fun ⟨_, h⟩ ↦ funext fun j ↦ ?_, fun h ↦ h ▸ ⟨fun _ hi ↦ by omega, rfl⟩⟩
        rw [show j = ⟨0, by omega⟩ from Fin.ext (by omega), h]
      rw [hfilt, Finset.sum_singleton]; simp [walkProb]
    · by_cases hilast : i.1 < r
      · let i' : Fin r := ⟨i.1, hilast⟩
        let S : Finset (Fin r → Γ.E) := (nbWalks Γ r).filter (fun w ↦ w i' = d)
        have hbij : ∑ w ∈ (nbWalks Γ (r + 1)).filter (fun w ↦ w i = d), walkProb Γ w =
            ∑ w ∈ S, ∑ e ∈ nextDarts Γ (w ⟨r - 1, by omega⟩),
              walkProb Γ (Fin.snoc (α := fun _ ↦ Γ.E) w e) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij
            (fun w _ ↦ (⟨Fin.init w, w (Fin.last r)⟩ : Σ _ : Fin r → Γ.E, Γ.E))
            ?_ ?_ ?_ ?_
          · intro w hw; simp only [Finset.mem_filter, mem_nbWalks] at hw
            have hnb := (isNBSeq_snoc Γ hr (Fin.init w) (w (Fin.last r))).mp
              (by rw [Fin.snoc_init_self]; exact hw.1)
            refine Finset.mem_sigma.mpr ⟨?_, hnb.2⟩
            simp only [S, Finset.mem_filter, mem_nbWalks]
            exact ⟨hnb.1, by simpa [Fin.init, i'] using hw.2⟩
          · intro w₁ _ w₂ _ h
            rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂]
            exact congrArg₂ (Fin.snoc (α := fun _ ↦ Γ.E))
              (congrArg Sigma.fst h) (congrArg Sigma.snd h)
          · rintro ⟨w, e⟩ hwe; rw [Finset.mem_sigma] at hwe
            simp only [S, Finset.mem_filter, mem_nbWalks] at hwe
            refine ⟨Fin.snoc (α := fun _ ↦ Γ.E) w e, ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_nbWalks]
              refine ⟨(isNBSeq_snoc Γ hr w e).mpr ⟨hwe.1.1, hwe.2⟩, ?_⟩
              rw [show i = Fin.castSucc i' from Fin.ext rfl, Fin.snoc_castSucc]; exact hwe.1.2
            · exact Sigma.ext (Fin.init_snoc (α := fun _ ↦ Γ.E) e w)
                (heq_of_eq (Fin.snoc_last (α := fun _ ↦ Γ.E) e w))
          · intro w _; exact congrArg (walkProb Γ) (Fin.snoc_init_self w).symm
        rw [hbij]
        have hinner : ∀ w ∈ S,
            ∑ e ∈ nextDarts Γ (w ⟨r - 1, by omega⟩),
                walkProb Γ (Fin.snoc (α := fun _ ↦ Γ.E) w e) =
              walkProb Γ w := by
          intro w _
          have hconst : ∀ e ∈ nextDarts Γ (w ⟨r - 1, by omega⟩),
              walkProb Γ (Fin.snoc (α := fun _ ↦ Γ.E) w e) =
                walkProb Γ w * (1 / ((Γ.deg (Γ.tgt (w ⟨r - 1, by omega⟩)) : ℝ) - 1)) :=
            fun e he ↦ by rw [walkProb_snoc Γ hr w e, (mem_nextDarts Γ |>.mp he).1]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_nextDarts]
          have h2 : (2 : ℝ) ≤ (Γ.deg (Γ.tgt (w ⟨r - 1, by omega⟩)) : ℝ) := by exact_mod_cast hdeg _
          rw [Nat.cast_sub (by have := hdeg (Γ.tgt (w ⟨r - 1, by omega⟩)); omega), Nat.cast_one]
          have hne : (Γ.deg (Γ.tgt (w ⟨r - 1, by omega⟩)) : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        rw [Finset.sum_congr rfl hinner]; exact ih i' d
      · have hi_eq : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega); subst hi_eq
        let j' : Fin r := ⟨r - 1, by omega⟩
        let S : Finset (Fin r → Γ.E) := (nbWalks Γ r).filter (fun w ↦ w j' = d)
        have hbij : ∑ w ∈ (nbWalks Γ (r + 1)).filter (fun w ↦ w (Fin.last r) = d), walkProb Γ w =
            ∑ w ∈ S, ∑ e ∈ prevDarts Γ (w ⟨0, by omega⟩),
              walkProb Γ (Fin.cons (α := fun _ ↦ Γ.E) e w) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun w _ ↦ (⟨Fin.tail w, w 0⟩ : Σ _ : Fin r → Γ.E, Γ.E))
            ?_ ?_ ?_ ?_
          · intro w hw; simp only [Finset.mem_filter, mem_nbWalks] at hw
            have hnb := (isNBSeq_cons Γ hr (w 0) (Fin.tail w)).mp
              (by rw [Fin.cons_self_tail]; exact hw.1)
            refine Finset.mem_sigma.mpr ⟨?_, hnb.2⟩
            simp only [S, Finset.mem_filter, mem_nbWalks]
            have hlast : Fin.succ j' = Fin.last r := Fin.ext (by dsimp [j']; omega)
            exact ⟨hnb.1, by simpa [Fin.tail, hlast] using hw.2⟩
          · intro w₁ _ w₂ _ h
            rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂]
            exact congrArg₂ (Fin.cons (α := fun _ ↦ Γ.E))
              (congrArg Sigma.snd h) (congrArg Sigma.fst h)
          · rintro ⟨w, e⟩ hwe; rw [Finset.mem_sigma] at hwe
            simp only [S, Finset.mem_filter, mem_nbWalks] at hwe
            refine ⟨Fin.cons (α := fun _ ↦ Γ.E) e w, ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_nbWalks]
              refine ⟨(isNBSeq_cons Γ hr e w).mpr ⟨hwe.1.1, hwe.2⟩, ?_⟩
              rw [show Fin.last r = Fin.succ j' from Fin.ext (by dsimp [j']; omega), Fin.cons_succ]
              exact hwe.1.2
            · exact Sigma.ext (Fin.tail_cons (α := fun _ ↦ Γ.E) e w)
                (heq_of_eq (Fin.cons_zero (α := fun _ ↦ Γ.E) e w))
          · intro w _; exact congrArg (walkProb Γ) (Fin.cons_self_tail w).symm
        rw [hbij]
        have hinner : ∀ w ∈ S,
            ∑ e ∈ prevDarts Γ (w ⟨0, by omega⟩), walkProb Γ (Fin.cons (α := fun _ ↦ Γ.E) e w) =
              walkProb Γ w := by
          intro w _
          have hconst : ∀ e ∈ prevDarts Γ (w ⟨0, by omega⟩),
              walkProb Γ (Fin.cons (α := fun _ ↦ Γ.E) e w) =
                walkProb Γ w * (1 / ((Γ.deg (Γ.src (w ⟨0, by omega⟩)) : ℝ) - 1)) :=
            fun e _ ↦ walkProb_cons Γ hr e w
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_prevDarts]
          have h2 : (2 : ℝ) ≤ (Γ.deg (Γ.src (w ⟨0, by omega⟩)) : ℝ) := by exact_mod_cast hdeg _
          rw [Nat.cast_sub (by have := hdeg (Γ.src (w ⟨0, by omega⟩)); omega), Nat.cast_one]
          have hne : (Γ.deg (Γ.src (w ⟨0, by omega⟩)) : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        rw [Finset.sum_congr rfl hinner]; exact ih j' d

/-- **Alon–Hoory–Linial Non-Backtracking Walk Entropy Bound (general branching-entropy form)**:
if a finite Serre graph `Γ` has at least one dart (`0 < Fintype.card Γ.E`), minimum degree at
least `2`, and no cyclically reduced closed path of length `1 ≤ L ≤ 2 * r` (with `1 ≤ r`), then
`1 + ((r - 1) / |Γ.E|) * ∑ v, d(v) * log₂ (d(v) - 1) ≤ log₂ |Γ.V|`. -/
theorem entropy_bound (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E]
    (hE : 0 < Fintype.card Γ.E) (hdeg : ∀ v : Γ.V, 2 ≤ Γ.deg v) {r : ℕ} (hr : 1 ≤ r)
    (hno : ∀ (a : Γ.V) (p : Γ.Path a a), 1 ≤ p.length → p.length ≤ 2 * r →
      ¬ Path.IsCyclicallyReduced Γ p) :
    1 + ((r : ℝ) - 1) / (Fintype.card Γ.E : ℝ) *
        ∑ v : Γ.V, (Γ.deg v : ℝ) * Real.logb 2 ((Γ.deg v : ℝ) - 1) ≤
      Real.logb 2 (Fintype.card Γ.V : ℝ) := by
  classical
  have hE_pos : (0 : ℝ) < (Fintype.card Γ.E : ℝ) := by exact_mod_cast hE
  let Wu (u : Γ.V) : Finset (Fin r → Γ.E) :=
    (nbWalks Γ r).filter (fun w ↦ Γ.src (w ⟨0, by omega⟩) = u)
  have hpu : ∀ u : Γ.V, ∑ w ∈ Wu u, walkProb Γ w = (Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ) := by
    intro u
    have hpart : Wu u = (outFinset Γ u).biUnion (fun d ↦
        (nbWalks Γ r).filter (fun w ↦ w ⟨0, by omega⟩ = d)) := by
      ext w; simp only [Wu, Finset.mem_filter, Finset.mem_biUnion, mem_outFinset]
      exact ⟨fun ⟨hw, hsrc⟩ ↦ ⟨w ⟨0, by omega⟩, hsrc, hw, rfl⟩,
        fun ⟨d, hd, hw, hwd⟩ ↦ ⟨hw, hwd.symm ▸ hd⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · simp_rw [sum_walkProb_eq_inv_card Γ hdeg]; rw [Finset.sum_const, nsmul_eq_mul, card_outFinset]
      ring
    · intro d₁ _ d₂ _ hne; exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  have hcard_Wu : ∀ u : Γ.V, (Wu u).card ≤ Fintype.card Γ.V := fun u ↦ by
    have hinj : Set.InjOn (fun w : Fin r → Γ.E ↦ Γ.tgt (w ⟨r - 1, by omega⟩)) (Wu u) := by
      intro w₁ hw₁ w₂ hw₂ heq
      simp only [Wu, Finset.mem_coe, Finset.mem_filter, mem_nbWalks] at hw₁ hw₂
      exact eq_of_no_closed_reduced_path Γ hr hno hw₁.1 hw₂.1 (hw₁.2.trans hw₂.2.symm) heq
    simpa only [Finset.card_univ] using Finset.card_le_card_of_injOn
      (f := fun w : Fin r → Γ.E ↦ Γ.tgt (w ⟨r - 1, by omega⟩))
      (fun _ _ ↦ Finset.mem_univ _) hinj
  have hgibbs_u : ∀ u : Γ.V,
      ((Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ)) * Real.logb 2 (Γ.deg u : ℝ) +
        ∑ w ∈ Wu u, walkProb Γ w *
          ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
            Real.logb 2 ((Γ.deg (Γ.src (w i)) : ℝ) - 1) ≤
      ((Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ)) * Real.logb 2 (Fintype.card Γ.V : ℝ) := by
    intro u
    have hdu_pos : (0 : ℝ) < (Γ.deg u : ℝ) := by
      have : (2 : ℝ) ≤ (Γ.deg u : ℝ) := by exact_mod_cast hdeg u
      linarith
    let pu : ℝ := (Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ)
    have hpu_pos : 0 < pu := div_pos hdu_pos hE_pos
    let q : (Fin r → Γ.E) → ℝ := fun w ↦ walkProb Γ w / pu
    have hq_sum : ∑ w ∈ Wu u, q w = 1 := by
      rw [← Finset.sum_div, hpu u]; exact div_self hpu_pos.ne'
    have hg := sum_mul_logb_two_inv_le_logb_card (Wu u) q
      (fun w _ ↦ div_pos (walkProb_pos Γ hE hdeg w) hpu_pos) hq_sum
    have hWu_pos : (0 : ℝ) < ((Wu u).card : ℝ) := by
      have hne : (Wu u).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hq_sum; norm_num at hq_sum
      exact_mod_cast hne.card_pos
    have hcard_r : ((Wu u).card : ℝ) ≤ (Fintype.card Γ.V : ℝ) := by exact_mod_cast hcard_Wu u
    have hmul := mul_le_mul_of_nonneg_left
      (hg.trans (Real.logb_le_logb_of_le one_lt_two hWu_pos hcard_r)) hpu_pos.le
    rw [Finset.mul_sum] at hmul
    have hterm : ∀ w ∈ Wu u,
        pu * (q w * Real.logb 2 (1 / q w)) =
          walkProb Γ w * Real.logb 2 (Γ.deg u : ℝ) +
          walkProb Γ w * ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
            Real.logb 2 ((Γ.deg (Γ.src (w i)) : ℝ) - 1) := by
      intro w _
      have hpq : pu * q w = walkProb Γ w := mul_div_cancel₀ _ hpu_pos.ne'
      have hprod_ne : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
          ((Γ.deg (Γ.src (w i)) : ℝ) - 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
          have : (2 : ℝ) ≤ (Γ.deg (Γ.src (w i)) : ℝ) := by exact_mod_cast hdeg _
          linarith
      have hinv : 1 / q w = (Γ.deg u : ℝ) *
          ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
            ((Γ.deg (Γ.src (w i)) : ℝ) - 1) := by
        have h0mem : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
        have hprod : ∏ i : Fin r,
            (if i.1 = 0 then (1 : ℝ) else 1 / ((Γ.deg (Γ.src (w i)) : ℝ) - 1)) =
            (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
              ((Γ.deg (Γ.src (w i)) : ℝ) - 1))⁻¹ := by
          rw [← Finset.mul_prod_erase _ _ h0mem]; simp only [↓reduceIte, one_mul]
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); simp [hi0, one_div]
        dsimp only [q, pu, walkProb]; rw [hprod]; field_simp
      have hlog : Real.logb 2 (1 / q w) =
          Real.logb 2 (Γ.deg u : ℝ) +
            ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
              Real.logb 2 ((Γ.deg (Γ.src (w i)) : ℝ) - 1) := by
        rw [hinv, Real.logb_mul hdu_pos.ne' hprod_ne]; congr 1
        rw [Real.logb, Real.log_prod]
        · rw [Finset.sum_div]; rfl
        · intro i _
          have : (2 : ℝ) ≤ (Γ.deg (Γ.src (w i)) : ℝ) := by exact_mod_cast hdeg _
          linarith
      calc pu * (q w * Real.logb 2 (1 / q w)) = (pu * q w) * Real.logb 2 (1 / q w) := by ring
        _ = walkProb Γ w * Real.logb 2 (1 / q w) := by rw [hpq]
        _ = _ := by rw [hlog, mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hpu u] at hmul
    exact hmul
  have hsum_u := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset Γ.V)) ↦ hgibbs_u u
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_u
  have hsum_pu : ∑ u : Γ.V, (Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ) = 1 := by
    rw [← Finset.sum_div, show (∑ u : Γ.V, (Γ.deg u : ℝ)) = (Fintype.card Γ.E : ℝ) from
      by exact_mod_cast sum_deg Γ, div_self hE_pos.ne']
  rw [hsum_pu, one_mul] at hsum_u
  have hfirst_ge : (1 : ℝ) ≤
      ∑ u : Γ.V, (Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ) * Real.logb 2 (Γ.deg u : ℝ) := by
    calc (1 : ℝ) = ∑ u : Γ.V, (Γ.deg u : ℝ) / (Fintype.card Γ.E : ℝ) * 1 := by simp [hsum_pu]
      _ ≤ _ := Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (by rw [← Real.logb_self_eq_one one_lt_two]
              exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hdeg u))
          (by positivity)
  have hsecond_eq :
      ∑ u : Γ.V, ∑ w ∈ Wu u, walkProb Γ w *
        ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
          Real.logb 2 ((Γ.deg (Γ.src (w i)) : ℝ) - 1) =
      ((r : ℝ) - 1) / (Fintype.card Γ.E : ℝ) *
        ∑ v : Γ.V, (Γ.deg v : ℝ) * Real.logb 2 ((Γ.deg v : ℝ) - 1) := by
    have hpart_nb : nbWalks Γ r = Finset.univ.biUnion Wu := by ext w; simp [Wu]
    have hdisj_Wu : (↑(Finset.univ : Finset Γ.V) : Set Γ.V).PairwiseDisjoint Wu :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun w h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [← Finset.sum_biUnion hdisj_Wu, ← hpart_nb]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep_i : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
        ∑ w ∈ nbWalks Γ r, walkProb Γ w * Real.logb 2 ((Γ.deg (Γ.src (w i)) : ℝ) - 1) =
          (1 / (Fintype.card Γ.E : ℝ)) *
            ∑ v : Γ.V, (Γ.deg v : ℝ) * Real.logb 2 ((Γ.deg v : ℝ) - 1) := by
      intro i _
      have hpart_d : nbWalks Γ r = (Finset.univ : Finset Γ.E).biUnion
          (fun d ↦ (nbWalks Γ r).filter (fun w ↦ w i = d)) := by ext w; simp
      have hdisj_d : (↑(Finset.univ : Finset Γ.E) : Set Γ.E).PairwiseDisjoint
          (fun d ↦ (nbWalks Γ r).filter (fun w ↦ w i = d)) := fun _ _ _ _ hne ↦
        Finset.disjoint_left.mpr fun w h₁ h₂ ↦
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [hpart_d, Finset.sum_biUnion hdisj_d]
      have hd_eval : ∀ d : Γ.E,
          ∑ w ∈ (nbWalks Γ r).filter (fun w ↦ w i = d),
            walkProb Γ w * Real.logb 2 ((Γ.deg (Γ.src (w i)) : ℝ) - 1) =
          (1 / (Fintype.card Γ.E : ℝ)) * Real.logb 2 ((Γ.deg (Γ.src d) : ℝ) - 1) := fun d ↦ by
        rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2],
          ← Finset.sum_mul, sum_walkProb_eq_inv_card Γ hdeg i d]
      simp_rw [hd_eval, ← Finset.mul_sum]; congr 1
      have hpart_v :
          (Finset.univ : Finset Γ.E) = (Finset.univ : Finset Γ.V).biUnion (outFinset Γ) := by
        ext d; simp [mem_outFinset]
      have hdisj_v : (↑(Finset.univ : Finset Γ.V) : Set Γ.V).PairwiseDisjoint (outFinset Γ) :=
        fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun d h₁ h₂ ↦
          hne (((mem_outFinset Γ).mp h₁).symm.trans ((mem_outFinset Γ).mp h₂))
      rw [hpart_v, Finset.sum_biUnion hdisj_v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_congr rfl fun d hd ↦ by rw [(mem_outFinset Γ).mp hd],
        Finset.sum_const, nsmul_eq_mul, card_outFinset]
    rw [Finset.sum_congr rfl hstep_i, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one, ← mul_assoc, one_div, div_eq_mul_inv]
    rw [Finset.mul_sum]
  linarith

/-- **Alon–Hoory–Linial Non-Backtracking Walk Entropy Bound (excess-`k` specialization)**: if a
finite Serre graph `Γ` has `0 < Fintype.card Γ.E`, minimum degree at least `2`,
`Fintype.card Γ.E = 2 * E`, `Fintype.card Γ.V + k = E`, and no cyclically reduced closed path of
length `1 ≤ L ≤ 2 * r` (with `1 ≤ r`), then `1 + (3 * k / E) * (r - 1) ≤ log₂ |Γ.V|`. -/
theorem entropy_bound_excess (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E]
    (hE : 0 < Fintype.card Γ.E) (hdeg : ∀ v : Γ.V, 2 ≤ Γ.deg v) {E k r : ℕ}
    (hDE : Fintype.card Γ.E = 2 * E) (hEk : Fintype.card Γ.V + k = E) (hr : 1 ≤ r)
    (hno : ∀ (a : Γ.V) (p : Γ.Path a a), 1 ≤ p.length → p.length ≤ 2 * r →
      ¬ Path.IsCyclicallyReduced Γ p) :
    1 + (3 * (k : ℝ) / (E : ℝ)) * ((r : ℝ) - 1) ≤ Real.logb 2 (Fintype.card Γ.V : ℝ) := by
  have hgen := entropy_bound Γ hE hdeg hr hno
  have hsum_ge : 6 * (k : ℝ) ≤ ∑ v : Γ.V, (Γ.deg v : ℝ) * Real.logb 2 ((Γ.deg v : ℝ) - 1) := by
    calc 6 * (k : ℝ) = 3 * (2 * (E : ℝ) - 2 * (Fintype.card Γ.V : ℝ)) := by
            have : (Fintype.card Γ.V : ℝ) + (k : ℝ) = (E : ℝ) := by exact_mod_cast hEk
            linarith
      _ = 3 * ∑ v : Γ.V, ((Γ.deg v : ℝ) - 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              show (∑ v : Γ.V, (Γ.deg v : ℝ)) = 2 * (E : ℝ) from by
                have := sum_deg Γ; rw [hDE] at this; exact_mod_cast this]; ring
      _ = ∑ v : Γ.V, 3 * ((Γ.deg v : ℝ) - 2) := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun v _ ↦ degree_logb_two_ge (Γ.deg v) (hdeg v)
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (show 0 < E by omega)
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hDE_real : (Fintype.card Γ.E : ℝ) = 2 * (E : ℝ) := by exact_mod_cast hDE
  have h2 : (3 * (k : ℝ) / (E : ℝ)) * ((r : ℝ) - 1) ≤
      ((r : ℝ) - 1) / (Fintype.card Γ.E : ℝ) *
        ∑ v : Γ.V, (Γ.deg v : ℝ) * Real.logb 2 ((Γ.deg v : ℝ) - 1) := by
    rw [hDE_real]
    calc (3 * (k : ℝ) / (E : ℝ)) * ((r : ℝ) - 1)
        = ((r : ℝ) - 1) / (2 * (E : ℝ)) * (6 * (k : ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  linarith

end SerreEntropy

end TauCeti.SerreGraph

namespace PaperLib

namespace SemiEdgeGraph

/-! ### 3. Nontrivial Witnesses on `PaperLib.SemiEdgeGraph.dipole 3` -/

section DipoleWitnesses

/-- Local `Fintype` instance on the vertex type of `(dipole d).toSerreGraph`. -/
local instance instFintypeDipoleSerreV (d : ℕ) :
    Fintype ((dipole d).toSerreGraph (noSemiEdges_dipole d)).V :=
  inferInstanceAs (Fintype (Fin 2))

/-- Local `Fintype` instance on the dart type of `(dipole d).toSerreGraph`. -/
local instance instFintypeDipoleSerreE (d : ℕ) :
    Fintype ((dipole d).toSerreGraph (noSemiEdges_dipole d)).E :=
  inferInstanceAs (Fintype (Fin 2 × Fin d))

/-- Every vertex of `(dipole d).toSerreGraph (noSemiEdges_dipole d)` has degree `d`. -/
theorem dipole_toSerreGraph_deg (d : ℕ) (v : Fin 2) :
    ((dipole d).toSerreGraph (noSemiEdges_dipole d)).deg v = d := by
  let Γ := (dipole d).toSerreGraph (noSemiEdges_dipole d)
  have h1 : Γ.deg v = (SemiEdgeGraph.ofSerreGraph Γ).degree v :=
    TauCeti.SerreGraph.deg_def Γ v
  rw [h1, ofSerreGraph_toSerreGraph]
  exact (isRegularOfDegree_dipole d).degree_eq v

/-- The dipole `(dipole d).toSerreGraph (noSemiEdges_dipole d)` is loopless: it has no closed path
of length `1`. -/
theorem not_length_one_path_dipole (d : ℕ) (a : Fin 2)
    (p : ((dipole d).toSerreGraph (noSemiEdges_dipole d)).Path a a) : p.length ≠ 1 := by
  let Γ := (dipole d).toSerreGraph (noSemiEdges_dipole d)
  have h : ∀ (v : Γ.V) (q : Γ.Path v v), q.length ≠ 1 := by
    intro v q hlen
    cases q with
    | nil => cases hlen
    | cons r e =>
      have hr0 : r.length = 0 := by simpa [Quiver.Path.length_cons] using hlen
      have hv : v = _ := r.eq_of_length_zero hr0
      have hloop : (dipole d).IsLoopDart e.1 :=
        ⟨noSemiEdges_dipole d e.1, e.2.2.trans (hv.trans e.2.1.symm)⟩
      exact loopless_dipole d e.1 hloop
  exact h a p

/-- Positive witness: `dipole 3` admits a cyclically reduced closed path of length `2`. -/
theorem exists_closed_reduced_path_two_dipole_three :
    ∃ p : ((dipole 3).toSerreGraph (noSemiEdges_dipole 3)).Path (0 : Fin 2) (0 : Fin 2),
      p.length = 2 ∧
        TauCeti.SerreGraph.Path.IsCyclicallyReduced
          ((dipole 3).toSerreGraph (noSemiEdges_dipole 3)) p := by
  let Γ := (dipole 3).toSerreGraph (noSemiEdges_dipole 3)
  let v₀ : Γ.V := (0 : Fin 2)
  let v₁ : Γ.V := (1 : Fin 2)
  let d₁ : Γ.E := ((0 : Fin 2), (0 : Fin 3))
  let d₂ : Γ.E := ((1 : Fin 2), (1 : Fin 3))
  let e₁ : Quiver.Hom (V := Γ.V) v₀ v₁ := ⟨d₁, rfl, rfl⟩
  let e₂ : Quiver.Hom (V := Γ.V) v₁ v₀ := ⟨d₂, rfl, rfl⟩
  let p : Γ.Path v₀ v₀ := (Quiver.Path.nil.cons e₁).cons e₂
  have hdarts : TauCeti.SerreGraph.Path.darts Γ p = [d₁, d₂] := by
    simp [p, e₁, e₂, TauCeti.SerreGraph.Path.darts_cons, TauCeti.SerreGraph.Path.darts_nil]
  have hred : TauCeti.SerreGraph.Path.IsCyclicallyReduced Γ p := by
    refine (TauCeti.SerreGraph.Path.isCyclicallyReduced_def Γ p).mpr ⟨?_, ?_⟩
    · refine (TauCeti.SerreGraph.Path.isReduced_iff_isChain Γ p).mpr ?_
      rw [hdarts]
      change ([((0 : Fin 2), (0 : Fin 3)), ((1 : Fin 2), (1 : Fin 3))] :
        List (Fin 2 × Fin 3)).IsChain (fun a b ↦ b ≠ (1 - a.1, a.2))
      decide
    · rw [hdarts]
      intro e he f hf
      simp only [List.getLast?_cons, Option.mem_some_iff] at he
      simp only [List.head?_cons, Option.mem_some_iff] at hf
      subst he; subst hf
      change ((0 : Fin 2), (0 : Fin 3)) ≠ (1 - (1 : Fin 2), (1 : Fin 3))
      decide
  exact ⟨p, rfl, hred⟩

/-- Active entropy-bound witness on the `[Nontrivial]` carrier `Fin 2`: applying
`TauCeti.SerreGraph.entropy_bound_excess` with `E = 3`, `k = 1`, and `r = 2` guarantees a
cyclically reduced closed path of length `1 ≤ p.length ≤ 4` in `(dipole 3).toSerreGraph`. -/
theorem exists_closed_reduced_path_le_four_dipole_three :
    ∃ (a : Fin 2) (p : ((dipole 3).toSerreGraph (noSemiEdges_dipole 3)).Path a a),
      1 ≤ p.length ∧ p.length ≤ 4 ∧
        TauCeti.SerreGraph.Path.IsCyclicallyReduced
          ((dipole 3).toSerreGraph (noSemiEdges_dipole 3)) p := by
  by_contra hno
  push Not at hno
  let Γ := (dipole 3).toSerreGraph (noSemiEdges_dipole 3)
  have hE : 0 < Fintype.card Γ.E := by change 0 < Fintype.card (Fin 2 × Fin 3); simp
  have hdeg : ∀ v : Γ.V, 2 ≤ Γ.deg v := fun v ↦ by rw [dipole_toSerreGraph_deg 3 v]; omega
  have hDE : Fintype.card Γ.E = 2 * 3 := by change Fintype.card (Fin 2 × Fin 3) = 2 * 3; simp
  have hV : Fintype.card Γ.V = 2 := by change Fintype.card (Fin 2) = 2; simp
  have hEk : Fintype.card Γ.V + 1 = 3 := by omega
  have hent := Γ.entropy_bound_excess hE hdeg hDE hEk (by omega : 1 ≤ 2) hno
  rw [hV] at hent
  norm_num [Real.logb_self_eq_one one_lt_two] at hent

end DipoleWitnesses

end SemiEdgeGraph

end PaperLib
