module

public import PaperLib.NumberTheory.Prime.BatemanHorn.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.NormNum.Prime

/-!
# The Hardy–Littlewood Prime $k$-Tuple Conjecture

Canonical open-conjecture formalization of the Hardy–Littlewood prime $k$-tuple conjecture
following Mathlib's `RiemannHypothesis` pattern in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`; zero `megatheorem`, zero `axiom`, zero `sorry`).

## Main declarations

- **Admissible shift tuples**: `PaperLib.Nat.IsAdmissibleShiftTuple`, `_def`/`_iff`, permutation
  and translation invariance, `PaperLib.Nat.IsAdmissibleShiftTuple.mod_two_eq`, and
  twin/triplet/`(0, 1)`/`(0, 2, 4)`/`(0, 0)` witnesses.
- **Local counts & singular series**: `PaperLib.Nat.tupleResidueCount`,
  `PaperLib.Nat.hardyLittlewoodLocalFactor`, `PaperLib.Nat.hardyLittlewoodSingularSeries`,
  `PaperLib.Nat.multipliable_hardyLittlewoodLocalFactor_of_injective`,
  `PaperLib.Nat.hardyLittlewoodSingularSeries_pos_of_isAdmissibleShiftTuple`, and twin Euler
  factors.
- **Counting & conjecture**: `PaperLib.Nat.primeTupleCount`,
  `PaperLib.Nat.SatisfiesHardyLittlewoodKTuple`, `PaperLib.Nat.HardyLittlewoodKTupleConjecture`,
  `PaperLib.Nat.HardyLittlewoodKTuplePositiveEvenConjecture`, and positive-even / zero-anchored
  equivalences.
- **$k = 1$ base case, consequences & sharpness**:
  `PaperLib.Nat.satisfiesHardyLittlewoodKTuple_fin_one`,
  `PaperLib.Nat.frequently_forall_prime_add_of_satisfiesHardyLittlewoodKTuple`, twin/triplet
  corollaries, `PaperLib.Nat.primeTupleCount_le_of_covered_prime`,
  `PaperLib.Nat.primeTupleCount_zero_two_four_le_one`,
  `PaperLib.Nat.not_satisfiesHardyLittlewoodKTuple_zero_two_four`,
  `PaperLib.Nat.not_multipliable_hardyLittlewoodLocalFactor_zero_zero`, and
  `PaperLib.Nat.not_satisfiesHardyLittlewoodKTuple_zero_zero`.
-/

public section
open Asymptotics Filter
open scoped Polynomial Topology
namespace PaperLib.Nat
/-! ### 1. Admissible Shift Tuples -/
/-- A shift tuple `a : Fin k → ℕ` is *admissible* if its entries are pairwise distinct and for
every prime `p` there is at least one residue class `r : ZMod p` avoided by `(a i : ZMod p)`. -/
@[expose] def IsAdmissibleShiftTuple {k : ℕ} (a : Fin k → ℕ) : Prop :=
  Function.Injective a ∧ ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i : Fin k, (a i : ZMod p) ≠ r
lemma isAdmissibleShiftTuple_def {k : ℕ} (a : Fin k → ℕ) :
    IsAdmissibleShiftTuple a = (Function.Injective a ∧
      ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i : Fin k, (a i : ZMod p) ≠ r) := rfl
@[grind =] theorem isAdmissibleShiftTuple_iff {k : ℕ} {a : Fin k → ℕ} :
    IsAdmissibleShiftTuple a ↔ Function.Injective a ∧
      ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i : Fin k, (a i : ZMod p) ≠ r := Iff.rfl
/-- An admissible shift tuple is injective. -/
theorem IsAdmissibleShiftTuple.injective {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) : Function.Injective a := ha.1
/-- An admissible shift tuple avoids at least one residue class modulo every prime `p`. -/
theorem IsAdmissibleShiftTuple.exists_avoided_residue {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) {p : ℕ} (hp : p.Prime) :
    ∃ r : ZMod p, ∀ i : Fin k, (a i : ZMod p) ≠ r := ha.2 p hp
/-- Every `0`-tuple is vacuously admissible. -/
theorem isAdmissibleShiftTuple_fin_zero (a : Fin 0 → ℕ) : IsAdmissibleShiftTuple a :=
  ⟨fun i ↦ Fin.elim0 i, fun _ _ ↦ ⟨0, fun i ↦ Fin.elim0 i⟩⟩
/-- Every `1`-tuple is admissible. -/
theorem isAdmissibleShiftTuple_fin_one (a : Fin 1 → ℕ) : IsAdmissibleShiftTuple a := by
  refine ⟨fun i j _ ↦ Subsingleton.elim i j, fun p hp ↦ ?_⟩
  have hfact : Fact p.Prime := ⟨hp⟩; refine ⟨(a 0 : ZMod p) + 1, fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0]; intro h
  exact one_ne_zero (by linear_combination -h : (1 : ZMod p) = 0)
/-- Admissibility of a shift tuple is invariant under coordinate permutations. -/
theorem isAdmissibleShiftTuple_comp_perm {k : ℕ} {a : Fin k → ℕ} (σ : Equiv.Perm (Fin k)) :
    IsAdmissibleShiftTuple (a ∘ σ) ↔ IsAdmissibleShiftTuple a := by
  simp only [isAdmissibleShiftTuple_iff]; constructor <;> rintro ⟨hinj, havoid⟩
  · refine ⟨fun i j hij ↦ σ.symm.injective (hinj ?_), fun p hp ↦ ?_⟩
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij
    · obtain ⟨r, hr⟩ := havoid p hp
      exact ⟨r, fun i ↦ by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hr (σ.symm i)⟩
  · refine ⟨hinj.comp σ.injective, fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := havoid p hp; exact ⟨r, fun i ↦ hr (σ i)⟩
/-- Admissibility of a shift tuple is invariant under uniform translation by `c : ℕ`. -/
theorem isAdmissibleShiftTuple_add_const {k : ℕ} {a : Fin k → ℕ} (c : ℕ) :
    IsAdmissibleShiftTuple (fun i ↦ a i + c) ↔ IsAdmissibleShiftTuple a := by
  simp only [isAdmissibleShiftTuple_iff]; constructor <;> rintro ⟨hinj, havoid⟩
  · refine ⟨fun i j hij ↦ hinj (by dsimp only; omega), fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := havoid p hp
    refine ⟨r - (c : ZMod p), fun i heq ↦ hr i ?_⟩; push_cast; rw [heq, sub_add_cancel]
  · refine ⟨fun i j hij ↦ hinj (Nat.add_right_cancel hij), fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := havoid p hp
    refine ⟨r + (c : ZMod p), fun i heq ↦ hr i ?_⟩; push_cast at heq; exact add_right_cancel heq
/-- All coordinates of an admissible shift tuple have the same parity. -/
theorem IsAdmissibleShiftTuple.mod_two_eq {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) (i j : Fin k) : a i % 2 = a j % 2 := by
  obtain ⟨r, hr⟩ := ha.exists_avoided_residue Nat.prime_two
  have h2 : ∀ u v : ZMod 2, u ≠ v → u = 1 - v := by decide
  exact (ZMod.natCast_eq_natCast_iff' (a i) (a j) 2).mp
    ((h2 _ r (hr i)).trans (h2 _ r (hr j)).symm)
/-- Positive witness: the twin prime shift tuple `(0, 2)` is admissible. -/
theorem isAdmissibleShiftTuple_twin : IsAdmissibleShiftTuple (![0, 2] : Fin 2 → ℕ) := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun p hp ↦ ?_⟩
  have hfact : Fact p.Prime := ⟨hp⟩; refine ⟨1, fun i ↦ ?_⟩
  fin_cases i
  · simp
  · intro h; have h2 : (2 : ZMod p) = 1 := by simpa using h
    exact one_ne_zero (by linear_combination h2 : (1 : ZMod p) = 0)
/-- Positive witness: the prime triplet shift tuple `(0, 2, 6)` is admissible. -/
theorem isAdmissibleShiftTuple_primeTriplet_zero_two_six :
    IsAdmissibleShiftTuple (![0, 2, 6] : Fin 3 → ℕ) := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun p hp ↦ ?_⟩
  have hfact : Fact p.Prime := ⟨hp⟩
  by_cases hp5 : p = 5
  · subst hp5; exact ⟨3, fun i ↦ by fin_cases i <;> decide⟩
  · refine ⟨1, fun i ↦ ?_⟩; fin_cases i
    · simp
    · intro h; have h2 : (2 : ZMod p) = 1 := by simpa using h
      exact one_ne_zero (by linear_combination h2 : (1 : ZMod p) = 0)
    · intro h; have h6 : (6 : ZMod p) = 1 := by simpa using h
      have h5 : ((5 : ℕ) : ZMod p) = 0 := by
        calc ((5 : ℕ) : ZMod p) = 6 - 1 := by norm_num
          _ = 0 := by rw [h6, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at h5
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with hp1 | rfl
      · exact hp.ne_one hp1
      · exact hp5 rfl
private lemma covered_two_zero_one :
    ∀ r : ZMod 2, ∃ i : Fin 2, ((![0, 1] : Fin 2 → ℕ) i : ZMod 2) = r := by decide
private lemma covered_three_zero_two_four :
    ∀ r : ZMod 3, ∃ i : Fin 3, ((![0, 2, 4] : Fin 3 → ℕ) i : ZMod 3) = r := by decide
/-- Negative witness: `(0, 1)` fails admissibility modulo `2`. -/
theorem not_isAdmissibleShiftTuple_zero_one : ¬ IsAdmissibleShiftTuple (![0, 1] : Fin 2 → ℕ) :=
  fun ha ↦ let ⟨r, hr⟩ := ha.exists_avoided_residue Nat.prime_two
    let ⟨i, hi⟩ := covered_two_zero_one r; hr i hi
/-- Negative witness: `(0, 2, 4)` fails admissibility modulo `3`. -/
theorem not_isAdmissibleShiftTuple_zero_two_four :
    ¬ IsAdmissibleShiftTuple (![0, 2, 4] : Fin 3 → ℕ) :=
  fun ha ↦ let ⟨r, hr⟩ := ha.exists_avoided_residue Nat.prime_three
    let ⟨i, hi⟩ := covered_three_zero_two_four r; hr i hi
/-- Negative witness: `(0, 0)` avoids a residue modulo every prime, yet fails injectivity. -/
theorem not_isAdmissibleShiftTuple_zero_zero : ¬ IsAdmissibleShiftTuple (![0, 0] : Fin 2 → ℕ) :=
  fun ha ↦ absurd (ha.injective rfl : (0 : Fin 2) = 1) (by decide)
/-! ### 2. Local Congruence Counts and the Singular Series -/
/-- Number of residue classes modulo `p` occupied by `a` (guarded as `0` at `p = 0`). -/
@[expose] def tupleResidueCount {k : ℕ} (a : Fin k → ℕ) (p : ℕ) : ℕ :=
  if hp : p = 0 then 0 else let _ : NeZero p := ⟨hp⟩
    ((Finset.univ : Finset (ZMod p)).filter (fun r ↦ ∃ i : Fin k, (a i : ZMod p) = r)).card
lemma tupleResidueCount_def {k : ℕ} (a : Fin k → ℕ) (p : ℕ) :
    tupleResidueCount a p = if hp : p = 0 then 0 else let _ : NeZero p := ⟨hp⟩
      ((Finset.univ : Finset (ZMod p)).filter (fun r ↦ ∃ i : Fin k, (a i : ZMod p) = r)).card :=
  rfl
@[simp] theorem tupleResidueCount_zero {k : ℕ} (a : Fin k → ℕ) :
    tupleResidueCount a 0 = 0 := by simp [tupleResidueCount]
/-- Filtered `Finset.univ` cardinality representation of `PaperLib.Nat.tupleResidueCount` for
`NeZero p`. -/
theorem tupleResidueCount_eq_card_filter {k : ℕ} (a : Fin k → ℕ) {p : ℕ} [NeZero p] :
    tupleResidueCount a p =
      ((Finset.univ : Finset (ZMod p)).filter (fun r ↦ ∃ i : Fin k, (a i : ZMod p) = r)).card := by
  simp [tupleResidueCount, NeZero.ne p]
/-- Image-cardinality representation of `PaperLib.Nat.tupleResidueCount` for `p ≠ 0`. -/
theorem tupleResidueCount_eq_card_image {k : ℕ} (a : Fin k → ℕ) {p : ℕ} (hp : p ≠ 0) :
    tupleResidueCount a p =
      ((Finset.univ : Finset (Fin k)).image (fun i ↦ (a i : ZMod p))).card := by
  have hne : NeZero p := ⟨hp⟩; rw [tupleResidueCount_eq_card_filter]; congr 1; ext r; simp [eq_comm]
@[simp] theorem tupleResidueCount_fin_zero (a : Fin 0 → ℕ) (p : ℕ) :
    tupleResidueCount a p = 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [tupleResidueCount_eq_card_image a hp]; simp
@[simp] theorem tupleResidueCount_fin_one (a : Fin 1 → ℕ) {p : ℕ} [NeZero p] :
    tupleResidueCount a p = 1 := by
  rw [tupleResidueCount_eq_card_image a (NeZero.ne p), Finset.univ_unique,
    Finset.image_singleton, Finset.card_singleton]
/-- `tupleResidueCount a p` never exceeds `p`. -/
theorem tupleResidueCount_le {k : ℕ} (a : Fin k → ℕ) (p : ℕ) : tupleResidueCount a p ≤ p := by
  by_cases hp : p = 0; · subst hp; simp
  · have hne : NeZero p := ⟨hp⟩; rw [tupleResidueCount_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card])
/-- `tupleResidueCount a p` never exceeds the tuple length `k`. -/
theorem tupleResidueCount_le_dim {k : ℕ} (a : Fin k → ℕ) (p : ℕ) :
    tupleResidueCount a p ≤ k := by
  by_cases hp : p = 0; · subst hp; simp
  · rw [tupleResidueCount_eq_card_image a hp]
    exact (Finset.card_image_le).trans_eq (Finset.card_fin k)
/-- For `NeZero p`, `tupleResidueCount a p < p` holds iff `a` avoids some residue class mod `p`. -/
theorem tupleResidueCount_lt_iff {k : ℕ} (a : Fin k → ℕ) {p : ℕ} [NeZero p] :
    tupleResidueCount a p < p ↔ ∃ r : ZMod p, ∀ i : Fin k, (a i : ZMod p) ≠ r := by
  rw [tupleResidueCount_eq_card_filter]; constructor
  · intro hlt; by_contra hall; push Not at hall
    have hfilt : (Finset.univ : Finset (ZMod p)).filter
        (fun r ↦ ∃ i : Fin k, (a i : ZMod p) = r) = Finset.univ := by ext r; simp [hall r]
    rw [hfilt, Finset.card_univ, ZMod.card p] at hlt; exact lt_irrefl p hlt
  · rintro ⟨r, hr⟩
    refine Nat.lt_of_lt_of_eq (Finset.card_lt_card
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ?_))
      (by rw [Finset.card_univ, ZMod.card p])
    exact ⟨r, Finset.mem_univ r, by simpa using hr⟩
/-- For `NeZero p`, `tupleResidueCount a p = p` iff `a` covers every residue class mod `p`. -/
theorem tupleResidueCount_eq_iff {k : ℕ} (a : Fin k → ℕ) {p : ℕ} [NeZero p] :
    tupleResidueCount a p = p ↔ ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r := by
  have hle := tupleResidueCount_le a p; have hlt := tupleResidueCount_lt_iff a (p := p)
  constructor
  · intro heq r; by_contra hnr
    have hlt' : tupleResidueCount a p < p := hlt.mpr ⟨r, by simpa using hnr⟩; omega
  · intro hcov; by_contra hne
    obtain ⟨r, hr⟩ := hlt.mp (lt_of_le_of_ne hle hne)
    obtain ⟨i, hi⟩ := hcov r; exact hr i hi
/-- `PaperLib.Nat.tupleResidueCount` is invariant under coordinate permutations. -/
theorem tupleResidueCount_comp_perm {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (p : ℕ) :
    tupleResidueCount (a ∘ σ) p = tupleResidueCount a p := by
  by_cases hp : p = 0; · subst hp; simp
  · have hne : NeZero p := ⟨hp⟩
    rw [tupleResidueCount_eq_card_filter, tupleResidueCount_eq_card_filter]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
/-- `PaperLib.Nat.tupleResidueCount` is invariant under uniform constant shifts. -/
theorem tupleResidueCount_add_const {k : ℕ} (a : Fin k → ℕ) (c p : ℕ) :
    tupleResidueCount (fun i ↦ a i + c) p = tupleResidueCount a p := by
  by_cases hp : p = 0; · subst hp; simp
  · rw [tupleResidueCount_eq_card_image _ hp, tupleResidueCount_eq_card_image a hp]
    have himg : (Finset.univ : Finset (Fin k)).image (fun i ↦ ((a i + c : ℕ) : ZMod p)) =
        ((Finset.univ : Finset (Fin k)).image (fun i ↦ (a i : ZMod p))).image
          (fun r : ZMod p ↦ r + (c : ZMod p)) := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_add]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [himg, Finset.card_image_of_injective _ (add_left_injective (c : ZMod p))]
/-- If `a` is injective and `a i < p` for all `i`, then `tupleResidueCount a p = k`. -/
theorem tupleResidueCount_eq_of_injective_of_lt {k : ℕ} {a : Fin k → ℕ}
    (ha : Function.Injective a) {p : ℕ} (hp : ∀ i : Fin k, a i < p) :
    tupleResidueCount a p = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hp0 : p ≠ 0 := by have h0 := hp ⟨0, hk⟩; omega
    rw [tupleResidueCount_eq_card_image a hp0, Finset.card_image_of_injective, Finset.card_fin]
    intro i j hij; apply ha; have hval := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (hp i), ZMod.val_natCast_of_lt (hp j)] at hval
/-- Characterization of `PaperLib.Nat.IsAdmissibleShiftTuple` via `tupleResidueCount a p < p`. -/
theorem isAdmissibleShiftTuple_iff_forall_tupleResidueCount_lt {k : ℕ} {a : Fin k → ℕ} :
    IsAdmissibleShiftTuple a ↔
      Function.Injective a ∧ ∀ p : ℕ, p.Prime → tupleResidueCount a p < p := by
  rw [isAdmissibleShiftTuple_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have hne : NeZero p := ⟨hp.ne_zero⟩; exact (tupleResidueCount_lt_iff a (p := p)).symm

/-- Local Hardy–Littlewood Euler factor `(1 - tupleResidueCount a p / p) / (1 - 1 / p) ^ k` for
prime `p`, extended by `1` on non-primes. -/
@[expose] noncomputable def hardyLittlewoodLocalFactor {k : ℕ} (a : Fin k → ℕ) (p : ℕ) : ℝ :=
  if p.Prime then (1 - (tupleResidueCount a p : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ k else 1
lemma hardyLittlewoodLocalFactor_def {k : ℕ} (a : Fin k → ℕ) (p : ℕ) :
    hardyLittlewoodLocalFactor a p = if p.Prime then
      (1 - (tupleResidueCount a p : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ k else 1 := rfl
@[simp] theorem hardyLittlewoodLocalFactor_of_not_prime {k : ℕ} (a : Fin k → ℕ) {p : ℕ}
    (hp : ¬ p.Prime) : hardyLittlewoodLocalFactor a p = 1 := by
  simp [hardyLittlewoodLocalFactor, hp]
/-- Evaluation of `PaperLib.Nat.hardyLittlewoodLocalFactor` at a prime natural number. -/
theorem hardyLittlewoodLocalFactor_of_prime {k : ℕ} (a : Fin k → ℕ) {p : ℕ} (hp : p.Prime) :
    hardyLittlewoodLocalFactor a p =
      (1 - (tupleResidueCount a p : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ k := by
  simp [hardyLittlewoodLocalFactor, hp]
private lemma one_sub_one_div_prime_pow_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < (1 - (1 : ℝ) / (p : ℝ)) ^ k := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  exact pow_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp1)).mpr hp1)) k
/-- Every local Hardy–Littlewood Euler factor is nonnegative. -/
theorem hardyLittlewoodLocalFactor_nonneg {k : ℕ} (a : Fin k → ℕ) (p : ℕ) :
    0 ≤ hardyLittlewoodLocalFactor a p := by
  by_cases hp : p.Prime
  · rw [hardyLittlewoodLocalFactor_of_prime a hp]
    refine div_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hp.pos)).mpr ?_))
      (one_sub_one_div_prime_pow_pos hp k).le
    exact_mod_cast tupleResidueCount_le a p
  · simp [hp]
/-- For prime `p`, `0 < hardyLittlewoodLocalFactor a p` holds iff `a` avoids a residue mod `p`. -/
theorem hardyLittlewoodLocalFactor_pos_iff {k : ℕ} (a : Fin k → ℕ) {p : ℕ} (hp : p.Prime) :
    0 < hardyLittlewoodLocalFactor a p ↔ ∃ r : ZMod p, ∀ i : Fin k, (a i : ZMod p) ≠ r := by
  have hne : NeZero p := ⟨hp.ne_zero⟩
  rw [hardyLittlewoodLocalFactor_of_prime a hp,
    div_pos_iff_of_pos_right (one_sub_one_div_prime_pow_pos hp k), sub_pos,
    div_lt_one (Nat.cast_pos.mpr hp.pos), Nat.cast_lt, tupleResidueCount_lt_iff]
/-- `hardyLittlewoodLocalFactor a p = 0` iff `p` is prime and `a` covers `ZMod p`. -/
theorem hardyLittlewoodLocalFactor_eq_zero_iff {k : ℕ} (a : Fin k → ℕ) (p : ℕ) :
    hardyLittlewoodLocalFactor a p = 0 ↔
      p.Prime ∧ ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r := by
  by_cases hp : p.Prime
  · have hne : NeZero p := ⟨hp.ne_zero⟩
    rw [hardyLittlewoodLocalFactor_of_prime a hp, div_eq_zero_iff,
      or_iff_left (one_sub_one_div_prime_pow_pos hp k).ne', sub_eq_zero, eq_comm (a := (1 : ℝ)),
      div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hp.ne_zero), Nat.cast_inj, tupleResidueCount_eq_iff,
      and_iff_right hp]
  · simp [hp]
@[simp] theorem hardyLittlewoodLocalFactor_fin_zero (a : Fin 0 → ℕ) (p : ℕ) :
    hardyLittlewoodLocalFactor a p = 1 := by
  by_cases hp : p.Prime <;> simp [hardyLittlewoodLocalFactor, hp]
@[simp] theorem hardyLittlewoodLocalFactor_fin_one (a : Fin 1 → ℕ) (p : ℕ) :
    hardyLittlewoodLocalFactor a p = 1 := by
  by_cases hp : p.Prime
  · have hne : NeZero p := ⟨hp.ne_zero⟩
    have hden : 1 - (1 : ℝ) / (p : ℝ) ≠ 0 := by
      simpa using (one_sub_one_div_prime_pow_pos hp 1).ne'
    rw [hardyLittlewoodLocalFactor_of_prime a hp, tupleResidueCount_fin_one, Nat.cast_one,
      pow_one, div_self hden]
  · simp [hp]
/-- `PaperLib.Nat.hardyLittlewoodLocalFactor` is invariant under coordinate permutations. -/
theorem hardyLittlewoodLocalFactor_comp_perm {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k))
    (p : ℕ) : hardyLittlewoodLocalFactor (a ∘ σ) p = hardyLittlewoodLocalFactor a p := by
  simp [hardyLittlewoodLocalFactor, tupleResidueCount_comp_perm]
/-- `PaperLib.Nat.hardyLittlewoodLocalFactor` is invariant under uniform constant shifts. -/
theorem hardyLittlewoodLocalFactor_add_const {k : ℕ} (a : Fin k → ℕ) (c p : ℕ) :
    hardyLittlewoodLocalFactor (fun i ↦ a i + c) p = hardyLittlewoodLocalFactor a p := by
  simp [hardyLittlewoodLocalFactor, tupleResidueCount_add_const]

/-- The Hardy–Littlewood singular series `∏' p : Nat.Primes, hardyLittlewoodLocalFactor a p`. -/
@[expose] noncomputable def hardyLittlewoodSingularSeries {k : ℕ} (a : Fin k → ℕ) : ℝ :=
  ∏' p : Nat.Primes, hardyLittlewoodLocalFactor a p
lemma hardyLittlewoodSingularSeries_def {k : ℕ} (a : Fin k → ℕ) :
    hardyLittlewoodSingularSeries a = ∏' p : Nat.Primes, hardyLittlewoodLocalFactor a p := rfl
/-- Explicit prime-product formula for `PaperLib.Nat.hardyLittlewoodSingularSeries`. -/
theorem hardyLittlewoodSingularSeries_eq_tprod {k : ℕ} (a : Fin k → ℕ) :
    hardyLittlewoodSingularSeries a = ∏' p : Nat.Primes,
      (1 - (tupleResidueCount a p : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ k :=
  tprod_congr fun p ↦ hardyLittlewoodLocalFactor_of_prime a p.prop
/-- The Hardy–Littlewood singular series is always nonnegative. -/
theorem hardyLittlewoodSingularSeries_nonneg {k : ℕ} (a : Fin k → ℕ) :
    0 ≤ hardyLittlewoodSingularSeries a :=
  tprod_nonneg fun p ↦ hardyLittlewoodLocalFactor_nonneg a p
@[simp] theorem hardyLittlewoodSingularSeries_fin_zero (a : Fin 0 → ℕ) :
    hardyLittlewoodSingularSeries a = 1 := by rw [hardyLittlewoodSingularSeries_def]; simp
@[simp] theorem hardyLittlewoodSingularSeries_fin_one (a : Fin 1 → ℕ) :
    hardyLittlewoodSingularSeries a = 1 := by rw [hardyLittlewoodSingularSeries_def]; simp
/-- `PaperLib.Nat.hardyLittlewoodSingularSeries` is invariant under coordinate permutations. -/
theorem hardyLittlewoodSingularSeries_comp_perm {k : ℕ} (a : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) :
    hardyLittlewoodSingularSeries (a ∘ σ) = hardyLittlewoodSingularSeries a := by
  simp [hardyLittlewoodSingularSeries_def, hardyLittlewoodLocalFactor_comp_perm]
/-- `PaperLib.Nat.hardyLittlewoodSingularSeries` is invariant under uniform constant shifts. -/
theorem hardyLittlewoodSingularSeries_add_const {k : ℕ} (a : Fin k → ℕ) (c : ℕ) :
    hardyLittlewoodSingularSeries (fun i ↦ a i + c) = hardyLittlewoodSingularSeries a := by
  simp [hardyLittlewoodSingularSeries_def, hardyLittlewoodLocalFactor_add_const]
/-- If `a` covers every residue class modulo some prime `p`, its singular series vanishes. -/
theorem hardyLittlewoodSingularSeries_eq_zero_of_exists_covered_prime {k : ℕ} {a : Fin k → ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r) :
    hardyLittlewoodSingularSeries a = 0 := by
  obtain ⟨p, hp, hcov⟩ := h
  exact tprod_of_exists_eq_zero
    ⟨⟨p, hp⟩, (hardyLittlewoodLocalFactor_eq_zero_iff a p).mpr ⟨hp, hcov⟩⟩
private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have hmul := mul_le_mul_of_nonneg_left
      (one_sub_mul_le_one_sub_pow hx0 hx1 k) (sub_nonneg.mpr hx1)
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    have hpow : (1 - x) ^ (k + 1) = (1 - x) * (1 - x) ^ k := by ring
    push_cast; rw [hpow]; linarith
private lemma one_sub_pow_le_one_sub_mul_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, (1 - x) ^ k ≤ 1 - (k : ℝ) * x + (k : ℝ) ^ 2 * x ^ 2
  | 0 => by simp
  | k + 1 => by
    have hmul := mul_le_mul_of_nonneg_left
      (one_sub_pow_le_one_sub_mul_add_sq hx0 hx1 k) (sub_nonneg.mpr hx1)
    have hcube : 0 ≤ (k : ℝ) ^ 2 * x ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg hx0 3)
    have hquad : ((k : ℝ) + (k : ℝ) ^ 2) * x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (sq_nonneg x)
    have hpow : (1 - x) ^ (k + 1) = (1 - x) * (1 - x) ^ k := by ring
    push_cast; rw [hpow]; linarith
/-- For any injective shift tuple `a`, the Euler factor defects
`‖hardyLittlewoodLocalFactor a p - 1‖` are summable over all primes `p`. -/
theorem summable_norm_hardyLittlewoodLocalFactor_sub_one_of_injective {k : ℕ} {a : Fin k → ℕ}
    (ha : Function.Injective a) :
    Summable (fun p : Nat.Primes ↦ ‖hardyLittlewoodLocalFactor a p - 1‖) := by
  let N₀ : ℕ := max (Finset.univ.sup a) (2 * k)
  let tailTerm : Nat.Primes → ℝ := fun p ↦ (2 * (k : ℝ) ^ 2) * (p : ℝ) ^ (-2 : ℝ)
  let headTerm : Nat.Primes → ℝ :=
    fun p ↦ if (p : ℕ) ≤ N₀ then ‖hardyLittlewoodLocalFactor a p - 1‖ else 0
  have htail : Summable tailTerm :=
    (Nat.Primes.summable_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left _
  let s₀ : Finset Nat.Primes := (Finset.Icc 0 N₀).subtype Nat.Prime
  have hhead : Summable headTerm :=
    summable_of_ne_finset_zero (s := s₀) fun p hp ↦ by
      have hp' : ¬ (p : ℕ) ≤ N₀ := fun hle ↦
        hp (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩))
      simp [headTerm, hp']
  refine (htail.add hhead).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  by_cases hp : (p : ℕ) ≤ N₀
  · simp only [headTerm, hp, ↓reduceIte]
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) ^ 2)
      (Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-2 : ℝ))]
  · have hlt : N₀ < (p : ℕ) := Nat.lt_of_not_ge hp
    have hcnt : tupleResidueCount a p = k := tupleResidueCount_eq_of_injective_of_lt ha fun i ↦
      lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)) hlt
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    let x : ℝ := (1 : ℝ) / (p : ℝ); have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
    have hkx_half : (k : ℝ) * x < 1 / 2 := by
      have h1 : (2 : ℝ) * (k : ℝ) < (p : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hlt
      rw [mul_one_div, div_lt_iff₀ hp_pos]; linarith
    have hbern := one_sub_mul_le_one_sub_pow hx0 hx1 k
    have hquad := one_sub_pow_le_one_sub_mul_add_sq hx0 hx1 k
    have hden_gt : (1 / 2 : ℝ) < (1 - x) ^ k := by linarith
    have hden_pos : 0 < (1 - x) ^ k := by linarith
    have hfac_eq : hardyLittlewoodLocalFactor a p = (1 - (k : ℝ) * x) / (1 - x) ^ k := by
      rw [hardyLittlewoodLocalFactor_of_prime a p.prop, hcnt]; simp [x, div_eq_mul_inv]
    have hfac_le : hardyLittlewoodLocalFactor a p ≤ 1 := by
      rw [hfac_eq]; exact (div_le_one hden_pos).mpr hbern
    have hnorm_eq : ‖hardyLittlewoodLocalFactor a p - 1‖ = 1 - hardyLittlewoodLocalFactor a p := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hfac_le), neg_sub]
    have hdiff_le : 1 - hardyLittlewoodLocalFactor a p ≤ tailTerm p := by
      rw [hfac_eq, one_sub_div hden_pos.ne']
      calc ((1 - x) ^ k - (1 - (k : ℝ) * x)) / (1 - x) ^ k
          ≤ ((k : ℝ) ^ 2 * x ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) hden_gt.le
        _ = (2 * (k : ℝ) ^ 2) * (p : ℝ) ^ (-2 : ℝ) := by
            simp only [x, one_div, inv_pow]
            rw [Real.rpow_neg hp_pos.le,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hhead_nn : 0 ≤ headTerm p := by dsimp only [headTerm]; split_ifs; positivity
    rw [hnorm_eq]; linarith
/-- For any injective shift tuple `a`, the local Hardy–Littlewood Euler product converges
unconditionally (`Multipliable`). -/
theorem multipliable_hardyLittlewoodLocalFactor_of_injective {k : ℕ} {a : Fin k → ℕ}
    (ha : Function.Injective a) :
    Multipliable (fun p : Nat.Primes ↦ hardyLittlewoodLocalFactor a p) := by
  simpa using multipliable_one_add_of_summable
    (summable_norm_hardyLittlewoodLocalFactor_sub_one_of_injective ha)
/-- Unfolded `Multipliable` form for the raw Euler product defining the singular series. -/
theorem multipliable_hardyLittlewoodEulerFactor_of_injective {k : ℕ} {a : Fin k → ℕ}
    (ha : Function.Injective a) :
    Multipliable (fun p : Nat.Primes ↦
      (1 - (tupleResidueCount a p : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ k) :=
  (multipliable_hardyLittlewoodLocalFactor_of_injective ha).congr fun p ↦
    hardyLittlewoodLocalFactor_of_prime a p.prop
/-- **Strict positivity of the singular series**: for every admissible shift tuple `a`,
`0 < hardyLittlewoodSingularSeries a`. -/
theorem hardyLittlewoodSingularSeries_pos_of_isAdmissibleShiftTuple {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) : 0 < hardyLittlewoodSingularSeries a := by
  have hne : hardyLittlewoodSingularSeries a ≠ 0 := by
    have hfac : ∀ p : Nat.Primes, 1 + (hardyLittlewoodLocalFactor a p - 1) ≠ 0 := fun p ↦ by
      rw [add_sub_cancel]
      exact ((hardyLittlewoodLocalFactor_pos_iff a p.prop).mpr
        (ha.exists_avoided_residue p.prop)).ne'
    simpa [hardyLittlewoodSingularSeries_def] using tprod_one_add_ne_zero_of_summable hfac
      (summable_norm_hardyLittlewoodLocalFactor_sub_one_of_injective ha.injective)
  exact lt_of_le_of_ne (hardyLittlewoodSingularSeries_nonneg a) hne.symm
/-- For an injective shift tuple `a`, `0 < hardyLittlewoodSingularSeries a` holds iff
`a` is admissible. -/
theorem hardyLittlewoodSingularSeries_pos_iff_isAdmissibleShiftTuple_of_injective {k : ℕ}
    {a : Fin k → ℕ} (ha : Function.Injective a) :
    0 < hardyLittlewoodSingularSeries a ↔ IsAdmissibleShiftTuple a := by
  refine ⟨fun _ ↦ ⟨ha, fun p hp ↦ ?_⟩, hardyLittlewoodSingularSeries_pos_of_isAdmissibleShiftTuple⟩
  by_contra hcov; push Not at hcov
  linarith [hardyLittlewoodSingularSeries_eq_zero_of_exists_covered_prime ⟨p, hp, hcov⟩]
/-- Twin prime residue count at `p = 2` equals `1`. -/
theorem tupleResidueCount_twin_two : tupleResidueCount (![0, 2] : Fin 2 → ℕ) 2 = 1 := by decide
/-- Twin prime residue count at any integer `p > 2` equals `2`. -/
theorem tupleResidueCount_twin_of_prime_gt_two {p : ℕ} (hp2 : 2 < p) :
    tupleResidueCount (![0, 2] : Fin 2 → ℕ) p = 2 :=
  tupleResidueCount_eq_of_injective_of_lt isAdmissibleShiftTuple_twin.injective fun i ↦ by
    fin_cases i <;> simp <;> omega
/-- Twin prime local factor at `p = 2` equals `2`. -/
theorem hardyLittlewoodLocalFactor_twin_two :
    hardyLittlewoodLocalFactor (![0, 2] : Fin 2 → ℕ) 2 = 2 := by
  rw [hardyLittlewoodLocalFactor_of_prime _ Nat.prime_two, tupleResidueCount_twin_two]; norm_num
/-- Twin prime local factor at any prime `p > 2` equals `1 - 1 / (p - 1) ^ 2`. -/
theorem hardyLittlewoodLocalFactor_twin_of_prime_gt_two {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    hardyLittlewoodLocalFactor (![0, 2] : Fin 2 → ℕ) p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  rw [hardyLittlewoodLocalFactor_of_prime _ hp, tupleResidueCount_twin_of_prime_gt_two hp2]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    linarith
  push_cast; field_simp; ring
/-- The twin prime singular series `(0, 2)` is strictly positive. -/
theorem hardyLittlewoodSingularSeries_twin_pos :
    0 < hardyLittlewoodSingularSeries (![0, 2] : Fin 2 → ℕ) :=
  hardyLittlewoodSingularSeries_pos_of_isAdmissibleShiftTuple isAdmissibleShiftTuple_twin

/-! ### 3. Prime Tuple Counting Function and Canonical Conjecture -/

/-- Number of positive integers `1 ≤ m ≤ N` such that `m + a i` is prime for all `i : Fin k`. -/
@[expose] def primeTupleCount {k : ℕ} (a : Fin k → ℕ) (N : ℕ) : ℕ :=
  ((Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + a i).Prime)).card
lemma primeTupleCount_def {k : ℕ} (a : Fin k → ℕ) (N : ℕ) :
    primeTupleCount a N =
      ((Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + a i).Prime)).card := rfl
@[simp] theorem primeTupleCount_zero {k : ℕ} (a : Fin k → ℕ) :
    primeTupleCount a 0 = 0 := by simp [primeTupleCount]
@[simp] theorem primeTupleCount_fin_zero (a : Fin 0 → ℕ) (N : ℕ) :
    primeTupleCount a N = N := by simp [primeTupleCount]
/-- `PaperLib.Nat.primeTupleCount a` is monotone nondecreasing in `N`. -/
theorem primeTupleCount_mono {k : ℕ} (a : Fin k → ℕ) : Monotone (primeTupleCount a) :=
  fun _ _ hMN ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hMN))
/-- `PaperLib.Nat.primeTupleCount` is invariant under coordinate permutations. -/
theorem primeTupleCount_comp_perm {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (N : ℕ) :
    primeTupleCount (a ∘ σ) N = primeTupleCount a N := by
  simp only [primeTupleCount_def]; congr 1; ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc, Function.comp_apply]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
/-- Upper shift bound: `primeTupleCount (fun i ↦ a i + c) N ≤ primeTupleCount a N + c`. -/
theorem primeTupleCount_add_const_le {k : ℕ} (a : Fin k → ℕ) (c N : ℕ) :
    primeTupleCount (fun i ↦ a i + c) N ≤ primeTupleCount a N + c := by
  rw [primeTupleCount_def, primeTupleCount_def]
  let S₁ := (Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + (a i + c)).Prime)
  let S₂ := (Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + a i).Prime)
  have hsub : S₁.image (fun m ↦ m + c) ⊆ S₂ ∪ Finset.Ioc N (N + c) := by
    intro n hn; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    simp only [S₁, Finset.mem_filter, Finset.mem_Ioc] at hm
    have hP : ∀ i : Fin k, (m + c + a i).Prime := fun i ↦ by
      simpa [Nat.add_assoc, Nat.add_comm c (a i)] using hm.2 i
    by_cases hmN : m + c ≤ N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hmN⟩, hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  calc S₁.card = (S₁.image (fun m ↦ m + c)).card :=
        (Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_right_cancel h).symm
    _ ≤ (S₂ ∪ Finset.Ioc N (N + c)).card := Finset.card_le_card hsub
    _ ≤ S₂.card + (Finset.Ioc N (N + c)).card := Finset.card_union_le _ _
    _ = S₂.card + c := by simp
/-- Lower shift bound: `primeTupleCount a N ≤ primeTupleCount (fun i ↦ a i + c) N + c`. -/
theorem primeTupleCount_le_add_const {k : ℕ} (a : Fin k → ℕ) (c N : ℕ) :
    primeTupleCount a N ≤ primeTupleCount (fun i ↦ a i + c) N + c := by
  rw [primeTupleCount_def, primeTupleCount_def]
  let S₁ := (Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + a i).Prime)
  let S₂ := (Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + (a i + c)).Prime)
  let T := (S₁.filter (fun m ↦ c < m)).image (fun m ↦ m - c)
  have hS₁ : S₁ = S₁.filter (fun m ↦ m ≤ c) ∪ S₁.filter (fun m ↦ c < m) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by by_cases hm : m ≤ c <;> [exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, by omega⟩],
      by rintro (h | h) <;> exact h.1⟩
  have hhead : (S₁.filter (fun m ↦ m ≤ c)).card ≤ c := by
    refine (Finset.card_le_card (t := Finset.Ioc 0 c) fun m hm ↦ ?_).trans (by simp)
    simp only [S₁, Finset.mem_filter, Finset.mem_Ioc] at hm
    exact Finset.mem_Ioc.mpr ⟨hm.1.1.1, hm.2⟩
  have htail_eq : (S₁.filter (fun m ↦ c < m)).card = T.card := by
    refine (Finset.card_image_of_injOn fun m hm n hn hmn ↦ ?_).symm
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm hn; omega
  have hTsub : T ⊆ S₂ := by
    intro u hu; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    simp only [S₁, Finset.mem_filter, Finset.mem_Ioc] at hm; rcases hm with ⟨⟨⟨_, _⟩, hmP⟩, hcm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun i ↦ ?_⟩
    rw [show m - c + (a i + c) = m + a i by omega]; exact hmP i
  calc S₁.card = (S₁.filter (fun m ↦ m ≤ c) ∪ S₁.filter (fun m ↦ c < m)).card := by rw [← hS₁]
    _ ≤ (S₁.filter (fun m ↦ m ≤ c)).card + (S₁.filter (fun m ↦ c < m)).card :=
        Finset.card_union_le _ _
    _ ≤ c + T.card := by rw [htail_eq]; exact Nat.add_le_add_right hhead _
    _ ≤ c + S₂.card := Nat.add_le_add_left (Finset.card_le_card hTsub) _
    _ = S₂.card + c := Nat.add_comm _ _
/-- If `1 ≤ m ≤ N` and every `m + a i` is prime, then `0 < primeTupleCount a N`. -/
theorem primeTupleCount_pos_of_forall_prime_add {k : ℕ} {a : Fin k → ℕ} {m N : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (hprime : ∀ i : Fin k, (m + a i).Prime) :
    0 < primeTupleCount a N :=
  Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, hmN⟩, hprime⟩⟩

/-- A shift tuple `a : Fin k → ℕ` *satisfies the Hardy–Littlewood $k$-tuple asymptotic* when
`primeTupleCount a N ~ hardyLittlewoodSingularSeries a * N / (Real.log N) ^ k` as `N → ∞`. -/
@[expose] def SatisfiesHardyLittlewoodKTuple {k : ℕ} (a : Fin k → ℕ) : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun N : ℕ ↦ (primeTupleCount a N : ℝ))
    (fun N : ℕ ↦ hardyLittlewoodSingularSeries a * (N : ℝ) / (Real.log (N : ℝ)) ^ k)
lemma satisfiesHardyLittlewoodKTuple_def {k : ℕ} (a : Fin k → ℕ) :
    SatisfiesHardyLittlewoodKTuple a = Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ (primeTupleCount a N : ℝ))
      (fun N : ℕ ↦ hardyLittlewoodSingularSeries a * (N : ℝ) / (Real.log (N : ℝ)) ^ k) := rfl
@[simp, grind =] theorem satisfiesHardyLittlewoodKTuple_iff {k : ℕ} {a : Fin k → ℕ} :
    SatisfiesHardyLittlewoodKTuple a ↔ Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ ↦ (primeTupleCount a N : ℝ))
      (fun N : ℕ ↦ hardyLittlewoodSingularSeries a * (N : ℝ) / (Real.log (N : ℝ)) ^ k) :=
  Iff.rfl

private lemma tendsto_div_log_pow_atTop (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ k) atTop atTop := by
  have ho := isLittleO_log_rpow_rpow_atTop (k : ℝ) zero_lt_one
  have hzero : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [Real.rpow_natCast, Real.rpow_one])
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ k / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact _root_.div_pos (pow_pos (Real.log_pos hx) k) (zero_lt_one.trans hx)
  exact ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
    hpos).inv_tendsto_nhdsGT_zero.congr fun _ ↦ inv_div _ _).comp tendsto_natCast_atTop_atTop
/-- Ratio-to-`1` characterization of `PaperLib.Nat.SatisfiesHardyLittlewoodKTuple` whenever
`0 < hardyLittlewoodSingularSeries a`. -/
theorem satisfiesHardyLittlewoodKTuple_iff_tendsto_div {k : ℕ} {a : Fin k → ℕ}
    (hS : 0 < hardyLittlewoodSingularSeries a) :
    SatisfiesHardyLittlewoodKTuple a ↔
      Tendsto (fun N : ℕ ↦ (primeTupleCount a N : ℝ) /
        (hardyLittlewoodSingularSeries a * (N : ℝ) / (Real.log (N : ℝ)) ^ k)) atTop (𝓝 1) := by
  rw [satisfiesHardyLittlewoodKTuple_iff]; refine isEquivalent_iff_tendsto_one ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact (_root_.div_pos (mul_pos hS (zero_lt_one.trans hN1))
    (pow_pos (Real.log_pos hN1) k)).ne'
/-- `PaperLib.Nat.SatisfiesHardyLittlewoodKTuple` is invariant under coordinate permutations. -/
theorem satisfiesHardyLittlewoodKTuple_comp_perm {k : ℕ} {a : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) :
    SatisfiesHardyLittlewoodKTuple (a ∘ σ) ↔ SatisfiesHardyLittlewoodKTuple a := by
  simp only [satisfiesHardyLittlewoodKTuple_iff, primeTupleCount_comp_perm,
    hardyLittlewoodSingularSeries_comp_perm]
/-- For an admissible shift tuple `a`, `PaperLib.Nat.SatisfiesHardyLittlewoodKTuple` is invariant
under uniform translation by `c : ℕ`. -/
theorem satisfiesHardyLittlewoodKTuple_add_const {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) (c : ℕ) :
    SatisfiesHardyLittlewoodKTuple (fun i ↦ a i + c) ↔ SatisfiesHardyLittlewoodKTuple a := by
  have hS := hardyLittlewoodSingularSeries_pos_of_isAdmissibleShiftTuple ha
  let M : ℕ → ℝ := fun N ↦ hardyLittlewoodSingularSeries a * (N : ℝ) / (Real.log (N : ℝ)) ^ k
  have hM_atTop : Tendsto M atTop atTop :=
    ((tendsto_div_log_pow_atTop k).const_mul_atTop hS).congr fun _ ↦ (mul_div_assoc _ _ _).symm
  have hbd : IsBigO atTop
      (fun N : ℕ ↦ (primeTupleCount (fun i ↦ a i + c) N : ℝ) - (primeTupleCount a N : ℝ))
      (fun _ : ℕ ↦ (c : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun N ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg c), one_mul, abs_le]
    have h1 : (primeTupleCount (fun i ↦ a i + c) N : ℝ) ≤ (primeTupleCount a N : ℝ) + c := by
      exact_mod_cast primeTupleCount_add_const_le a c N
    have h2 : (primeTupleCount a N : ℝ) ≤ (primeTupleCount (fun i ↦ a i + c) N : ℝ) + c := by
      exact_mod_cast primeTupleCount_le_add_const a c N
    constructor <;> linarith
  have hdiff_o := hbd.trans_isLittleO
    (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hM_atTop)))
  simp only [satisfiesHardyLittlewoodKTuple_iff, hardyLittlewoodSingularSeries_add_const]
  exact ⟨fun h ↦ (h.sub_isLittleO hdiff_o).congr_left (Eventually.of_forall fun _ ↦ by simp),
    fun h ↦ (h.add_isLittleO hdiff_o).congr_left (Eventually.of_forall fun _ ↦ by simp)⟩
/-- **The Hardy–Littlewood Prime $k$-Tuple Conjecture (1923)**: for every `k ≥ 1` and every
admissible shift tuple `a : Fin k → ℕ`, the prime tuple counting function satisfies
`primeTupleCount a N ~ hardyLittlewoodSingularSeries a * N / (Real.log N) ^ k` as `N → ∞`. -/
@[expose] def HardyLittlewoodKTupleConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ),
    IsAdmissibleShiftTuple a → SatisfiesHardyLittlewoodKTuple a
lemma hardyLittlewoodKTupleConjecture_def :
    HardyLittlewoodKTupleConjecture = (∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ),
      IsAdmissibleShiftTuple a → SatisfiesHardyLittlewoodKTuple a) := rfl
@[grind =] theorem hardyLittlewoodKTupleConjecture_iff :
    HardyLittlewoodKTupleConjecture ↔ ∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ),
      IsAdmissibleShiftTuple a → SatisfiesHardyLittlewoodKTuple a := Iff.rfl
/-- Positive-even-shifts formulation of the Hardy–Littlewood prime $k$-tuple conjecture,
restricting to strictly increasing tuples of positive even integers. -/
@[expose] def HardyLittlewoodKTuplePositiveEvenConjecture : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ), StrictMono a → (∀ i : Fin k, 0 < a i ∧ Even (a i)) →
    IsAdmissibleShiftTuple a → SatisfiesHardyLittlewoodKTuple a
lemma hardyLittlewoodKTuplePositiveEvenConjecture_def :
    HardyLittlewoodKTuplePositiveEvenConjecture = (∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ),
      StrictMono a → (∀ i : Fin k, 0 < a i ∧ Even (a i)) →
      IsAdmissibleShiftTuple a → SatisfiesHardyLittlewoodKTuple a) := rfl
@[grind =] theorem hardyLittlewoodKTuplePositiveEvenConjecture_iff :
    HardyLittlewoodKTuplePositiveEvenConjecture ↔ ∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ),
      StrictMono a → (∀ i : Fin k, 0 < a i ∧ Even (a i)) →
      IsAdmissibleShiftTuple a → SatisfiesHardyLittlewoodKTuple a := Iff.rfl
private lemma exists_perm_strictMono_of_injective {k : ℕ} {a : Fin k → ℕ}
    (ha : Function.Injective a) : ∃ σ : Equiv.Perm (Fin k), StrictMono (a ∘ σ) := by
  let s : Finset ℕ := Finset.univ.image a
  let e₁ : Fin k ≃o s :=
    s.orderIsoOfFin (by rw [Finset.card_image_of_injective _ ha, Finset.card_fin])
  let toS : Fin k → s := fun i ↦ ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  let e₂ : Fin k ≃ s := Equiv.ofBijective toS ⟨fun _ _ h ↦ ha (congrArg Subtype.val h),
    fun ⟨_, hy⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨e₁.toEquiv.trans e₂.symm, fun i j hij ↦ ?_⟩
  have heq : ∀ x : Fin k, a ((e₁.toEquiv.trans e₂.symm) x) = (e₁ x).1 :=
    fun x ↦ congrArg Subtype.val (Equiv.apply_symm_apply e₂ (e₁ x))
  dsimp only [Function.comp_apply]; rw [heq i, heq j]; exact e₁.strictMono hij
/-- Equivalence between `PaperLib.Nat.HardyLittlewoodKTupleConjecture` and its
positive-even-shifts formulation. -/
theorem hardyLittlewoodKTupleConjecture_iff_positiveEven :
    HardyLittlewoodKTupleConjecture ↔ HardyLittlewoodKTuplePositiveEvenConjecture := by
  refine ⟨fun hHL k hk a _ _ ha ↦ hHL k hk a ha, fun hPE k hk a ha ↦ ?_⟩
  obtain ⟨σ, hmono⟩ := exists_perm_strictMono_of_injective ha.injective
  have ha' : IsAdmissibleShiftTuple (a ∘ σ) := (isAdmissibleShiftTuple_comp_perm σ).mpr ha
  let i₀ : Fin k := ⟨0, by omega⟩; let c : ℕ := if Even (a (σ i₀)) then 2 else 1
  let b : Fin k → ℕ := fun i ↦ a (σ i) + c
  have hb_pe : ∀ i : Fin k, 0 < b i ∧ Even (b i) := fun i ↦ by
    have hmod := ha'.mod_two_eq i i₀
    dsimp only [Function.comp_apply] at hmod
    dsimp only [b, c]; by_cases hev : Even (a (σ i₀))
    · rw [ite_eq_left hev]; rw [Nat.even_iff] at hev ⊢; exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hev]; rw [Nat.even_iff] at hev ⊢; exact ⟨by omega, by omega⟩
  have hsat := hPE k hk b (fun i j hij ↦ Nat.add_lt_add_right (hmono hij) c) hb_pe
    ((isAdmissibleShiftTuple_add_const c).mpr ha')
  exact (satisfiesHardyLittlewoodKTuple_comp_perm σ).mp
    ((satisfiesHardyLittlewoodKTuple_add_const ha' c).mp hsat)
/-- Equivalence between `PaperLib.Nat.HardyLittlewoodKTupleConjecture` and the zero-anchored
positive-even-shifts variant `(0, h 0, ..., h (m - 1))`. -/
theorem hardyLittlewoodKTupleConjecture_iff_cons_zero_positive_even :
    HardyLittlewoodKTupleConjecture ↔
      ∀ (m : ℕ) (h : Fin m → ℕ), StrictMono h → (∀ i : Fin m, 0 < h i ∧ Even (h i)) →
        IsAdmissibleShiftTuple (Fin.cons 0 h) → SatisfiesHardyLittlewoodKTuple (Fin.cons 0 h) := by
  refine ⟨fun hHL m h _ _ hadm ↦ hHL (m + 1) (by omega) (Fin.cons 0 h) hadm,
    fun hCons k hk a ha ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨σ, hmono⟩ := exists_perm_strictMono_of_injective ha.injective
  have ha' : IsAdmissibleShiftTuple (a ∘ σ) := (isAdmissibleShiftTuple_comp_perm σ).mpr ha
  let c₀ : ℕ := a (σ 0); let b : Fin (m + 1) → ℕ := fun i ↦ a (σ i) - c₀
  have ha'_eq : a ∘ σ = fun i ↦ b i + c₀ := by
    ext i; dsimp only [Function.comp_apply, b, c₀]
    have hle := hmono.monotone (Fin.zero_le i); dsimp only [Function.comp_apply] at hle; omega
  have hb_adm : IsAdmissibleShiftTuple b := by
    rw [ha'_eq, isAdmissibleShiftTuple_add_const] at ha'; exact ha'
  let h : Fin m → ℕ := fun i ↦ b i.succ
  have hb_cons : Fin.cons 0 h = b := by
    ext i; refine Fin.cases (by simp [b, c₀]) (fun j ↦ by simp [h]) i
  have hh_mono : StrictMono h := fun i j hij ↦ by
    dsimp only [h, b, c₀]
    have hij' : i.succ < j.succ := Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
    have hlt := hmono hij'; have hle := hmono.monotone (Fin.zero_le i.succ)
    dsimp only [Function.comp_apply] at hlt hle; omega
  have hh_pe : ∀ i : Fin m, 0 < h i ∧ Even (h i) := fun i ↦ by
    have hlt := hmono (Fin.succ_pos i); dsimp only [Function.comp_apply] at hlt
    have hmod := hb_adm.mod_two_eq i.succ 0; have hb0 : b 0 = 0 := by simp [b, c₀]
    dsimp only [h, b, c₀]; exact ⟨by omega, by rw [Nat.even_iff, hmod, hb0]⟩
  have hsat := hCons m h hh_mono hh_pe (hb_cons.symm ▸ hb_adm); rw [hb_cons] at hsat
  exact (satisfiesHardyLittlewoodKTuple_comp_perm σ).mp
    (ha'_eq ▸ (satisfiesHardyLittlewoodKTuple_add_const hb_adm c₀).mpr hsat)

/-! ### 4. Unconditional $k = 1$ Base Case and Conditional Consequences -/
/-- For the zero `1`-tuple, `primeTupleCount` equals the ordinary prime counting function. -/
theorem primeTupleCount_fin_one_zero_eq_card_filter (N : ℕ) :
    primeTupleCount (fun _ : Fin 1 ↦ 0) N = ((Finset.Icc 1 N).filter Nat.Prime).card := by
  rw [primeTupleCount_def]; congr 1; ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, add_zero]
  exact and_congr (by omega) ⟨fun h ↦ h 0, fun h _ ↦ h⟩
/-- Unconditional verification of `SatisfiesHardyLittlewoodKTuple` for the zero `1`-tuple,
via `PaperLib.Polynomial.satisfiesBatemanHorn_X` (and `TauCeti`'s prime number theorem). -/
theorem satisfiesHardyLittlewoodKTuple_fin_one_zero :
    SatisfiesHardyLittlewoodKTuple (fun _ : Fin 1 ↦ 0) := by
  have hbh := (PaperLib.Polynomial.satisfiesBatemanHorn_iff_div_log
    (by simp : 0 < (Polynomial.X : ℤ[X]).natDegree)
    (by simp : 0 < (Polynomial.X : ℤ[X]).leadingCoeff)).mp
    PaperLib.Polynomial.satisfiesBatemanHorn_X
  simp only [PaperLib.Polynomial.batemanHornSingularSeries_X, Polynomial.natDegree_X, Nat.cast_one,
    one_mul] at hbh
  have hnat := hbh.comp_tendsto tendsto_natCast_atTop_atTop
  rw [satisfiesHardyLittlewoodKTuple_iff, hardyLittlewoodSingularSeries_fin_one]
  refine (hnat.congr_left (Eventually.of_forall fun N ↦ ?_)).congr_right
    (Eventually.of_forall fun N ↦ by simp)
  dsimp only [Function.comp_apply]
  rw [primeTupleCount_fin_one_zero_eq_card_filter,
    PaperLib.Polynomial.primeValCount_eq_card_filter, Nat.floor_natCast]
  congr 2; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Polynomial.eval_X, Int.natAbs_natCast]
  exact and_congr_right fun hn ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by exact_mod_cast hn.1, h⟩⟩
/-- **Unconditional $k = 1$ Base Case**: every `1`-tuple satisfies the Hardy–Littlewood
asymptotic unconditionally. -/
theorem satisfiesHardyLittlewoodKTuple_fin_one (a : Fin 1 → ℕ) :
    SatisfiesHardyLittlewoodKTuple a := by
  have ha_eq : a = fun i ↦ (fun _ : Fin 1 ↦ 0) i + a 0 := by
    ext i; rw [Subsingleton.elim i 0, zero_add]
  rw [ha_eq]; exact (satisfiesHardyLittlewoodKTuple_add_const
    (isAdmissibleShiftTuple_fin_one _) (a 0)).mpr satisfiesHardyLittlewoodKTuple_fin_one_zero
/-- Conditional infinitude: any admissible shift tuple satisfying the Hardy–Littlewood asymptotic
generates infinitely many prime constellations. -/
theorem infinite_forall_prime_add_of_satisfiesHardyLittlewoodKTuple {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) (hsat : SatisfiesHardyLittlewoodKTuple a) :
    {m : ℕ | ∀ i : Fin k, (m + a i).Prime}.Infinite := by
  have hS := hardyLittlewoodSingularSeries_pos_of_isAdmissibleShiftTuple ha
  have hmain : Tendsto
      (fun N : ℕ ↦ hardyLittlewoodSingularSeries a * (N : ℝ) / (Real.log (N : ℝ)) ^ k)
      atTop atTop :=
    ((tendsto_div_log_pow_atTop k).const_mul_atTop hS).congr fun _ ↦ (mul_div_assoc _ _ _).symm
  have hcnt := hsat.symm.tendsto_atTop hmain
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcnt.eventually_gt_atTop (hfin.toFinset.card : ℝ))
  have hle : primeTupleCount a N ≤ hfin.toFinset.card := by
    rw [primeTupleCount_def]
    exact Finset.card_le_card fun m hm ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hm).2
  linarith [hN N le_rfl, (Nat.cast_le (α := ℝ).mpr hle)]
/-- Frequently characterization: any admissible shift tuple satisfying the Hardy–Littlewood
asymptotic realizes simultaneous primes `∀ i, (m + a i).Prime` frequently along `atTop`. -/
theorem frequently_forall_prime_add_of_satisfiesHardyLittlewoodKTuple {k : ℕ} {a : Fin k → ℕ}
    (ha : IsAdmissibleShiftTuple a) (hsat : SatisfiesHardyLittlewoodKTuple a) :
    ∃ᶠ m : ℕ in Filter.atTop, ∀ i : Fin k, (m + a i).Prime := by
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨m, hm, hm_gt⟩ :=
    (infinite_forall_prime_add_of_satisfiesHardyLittlewoodKTuple ha hsat).exists_gt N
  exact ⟨m, hm_gt.le, hm⟩
/-- Conditional consequence: the Hardy–Littlewood prime $k$-tuple conjecture implies infinitely
many twin primes `(p, p + 2)`. -/
theorem frequently_twin_prime_of_hardyLittlewoodKTupleConjecture
    (hHL : HardyLittlewoodKTupleConjecture) :
    ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ (p + 2).Prime :=
  (frequently_forall_prime_add_of_satisfiesHardyLittlewoodKTuple isAdmissibleShiftTuple_twin
    (hHL 2 (by omega) ![0, 2] isAdmissibleShiftTuple_twin)).mono fun _ hp ↦
      ⟨by simpa using hp 0, by simpa using hp 1⟩
/-- Conditional consequence: the Hardy–Littlewood prime $k$-tuple conjecture implies infinitely
many prime triplets `(p, p + 2, p + 6)`. -/
theorem frequently_primeTriplet_zero_two_six_of_hardyLittlewoodKTupleConjecture
    (hHL : HardyLittlewoodKTupleConjecture) :
    ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime :=
  (frequently_forall_prime_add_of_satisfiesHardyLittlewoodKTuple
    isAdmissibleShiftTuple_primeTriplet_zero_two_six
    (hHL 3 (by omega) ![0, 2, 6] isAdmissibleShiftTuple_primeTriplet_zero_two_six)).mono
    fun _ hp ↦ ⟨by simpa using hp 0, by simpa using hp 1, by simpa using hp 2⟩
/-! ### 5. Sharpness and Non-Admissible Obstructions -/
/-- If `a` covers every residue class modulo a prime `p`, then any `m` making every `m + a i`
prime must satisfy `m + a i = p` for some `i`. -/
theorem forall_prime_add_eq_of_covered_prime {k : ℕ} {a : Fin k → ℕ} {p : ℕ} (hp : p.Prime)
    (hcov : ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r) {m : ℕ}
    (hm : ∀ i : Fin k, (m + a i).Prime) : ∃ i : Fin k, m + a i = p := by
  obtain ⟨i, hi⟩ := hcov (-(m : ZMod p))
  have hmod : ((m + a i : ℕ) : ZMod p) = 0 := by push_cast; rw [hi, add_neg_cancel]
  exact ⟨i, ((Nat.dvd_prime (hm i)).mp ((ZMod.natCast_eq_zero_iff _ p).mp hmod)).resolve_left
    hp.ne_one |>.symm⟩
/-- If `a` covers every residue class modulo a prime `p`, only finitely many `m` make every
`m + a i` prime. -/
theorem finite_forall_prime_add_of_covered_prime {k : ℕ} {a : Fin k → ℕ} {p : ℕ} (hp : p.Prime)
    (hcov : ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r) :
    {m : ℕ | ∀ i : Fin k, (m + a i).Prime}.Finite :=
  (Set.finite_Iic p).subset fun m hm ↦ by
    obtain ⟨_, hi⟩ := forall_prime_add_eq_of_covered_prime hp hcov hm; change m ≤ p; omega
/-- If `a` covers every residue class modulo a prime `p`, then `primeTupleCount a N ≤ k` for all
`N : ℕ`. -/
theorem primeTupleCount_le_of_covered_prime {k : ℕ} {a : Fin k → ℕ} {p : ℕ} (hp : p.Prime)
    (hcov : ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r) (N : ℕ) :
    primeTupleCount a N ≤ k := by
  rw [primeTupleCount_def]; let S := (Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin k, (m + a i).Prime)
  let f : ℕ → Fin k := fun m ↦ if hm : ∀ i : Fin k, (m + a i).Prime then
    Classical.choose (forall_prime_add_eq_of_covered_prime hp hcov hm)
    else Classical.choose (hcov 0)
  have hinj : Set.InjOn f S := fun m₁ hm₁ m₂ hm₂ hfeq ↦ by
    have h₁ := (Finset.mem_filter.mp hm₁).2; have h₂ := (Finset.mem_filter.mp hm₂).2
    have heq₁ : m₁ + a (f m₁) = p := by
      dsimp only [f]; rw [dite_eq_left h₁]
      exact Classical.choose_spec (forall_prime_add_eq_of_covered_prime hp hcov h₁)
    have heq₂ : m₂ + a (f m₂) = p := by
      dsimp only [f]; rw [dite_eq_left h₂]
      exact Classical.choose_spec (forall_prime_add_eq_of_covered_prime hp hcov h₂)
    rw [hfeq] at heq₁; omega
  calc S.card ≤ (S.image f).card := (Finset.card_image_of_injOn hinj).symm.le
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := Finset.card_fin k
private lemma not_isEquivalent_zero_of_primeTupleCount_pos {k : ℕ} {a : Fin k → ℕ} {m : ℕ}
    (hm1 : 1 ≤ m) (hprime : ∀ i : Fin k, (m + a i).Prime) :
    ¬ ((fun N : ℕ ↦ (primeTupleCount a N : ℝ)) ~[atTop] 0) := by
  intro hzero
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (isEquivalent_zero_iff_eventually_zero.mp hzero)
  have hpos := primeTupleCount_pos_of_forall_prime_add hm1 (le_max_right N₀ m) hprime
  exact hpos.ne' (Nat.cast_eq_zero.mp (hN₀ (max N₀ m) (le_max_left N₀ m)))
/-- If `a` covers every residue class modulo some prime `p` and attains at least one prime
constellation at `m ≥ 1`, then `a` fails `SatisfiesHardyLittlewoodKTuple`. -/
theorem not_satisfiesHardyLittlewoodKTuple_of_covered_prime {k : ℕ} {a : Fin k → ℕ}
    {p : ℕ} (hp : p.Prime) (hcov : ∀ r : ZMod p, ∃ i : Fin k, (a i : ZMod p) = r)
    {m : ℕ} (hm1 : 1 ≤ m) (hprime : ∀ i : Fin k, (m + a i).Prime) :
    ¬ SatisfiesHardyLittlewoodKTuple a := by
  intro hsat
  rw [satisfiesHardyLittlewoodKTuple_iff,
    hardyLittlewoodSingularSeries_eq_zero_of_exists_covered_prime ⟨p, hp, hcov⟩] at hsat
  simp only [zero_mul, zero_div] at hsat
  exact not_isEquivalent_zero_of_primeTupleCount_pos hm1 hprime hsat
/-- Residue count of `(0, 2, 4)` modulo `3` equals `3`. -/
theorem tupleResidueCount_zero_two_four_three :
    tupleResidueCount (![0, 2, 4] : Fin 3 → ℕ) 3 = 3 := by decide
/-- Local factor of `(0, 2, 4)` at `p = 3` vanishes. -/
theorem hardyLittlewoodLocalFactor_zero_two_four_three :
    hardyLittlewoodLocalFactor (![0, 2, 4] : Fin 3 → ℕ) 3 = 0 := by
  rw [hardyLittlewoodLocalFactor_of_prime _ Nat.prime_three, tupleResidueCount_zero_two_four_three]
  norm_num
/-- The singular series of `(0, 2, 4)` equals `0`. -/
theorem hardyLittlewoodSingularSeries_zero_two_four :
    hardyLittlewoodSingularSeries (![0, 2, 4] : Fin 3 → ℕ) = 0 :=
  hardyLittlewoodSingularSeries_eq_zero_of_exists_covered_prime
    ⟨3, Nat.prime_three, covered_three_zero_two_four⟩
/-- Exact prime characterization: `m, m + 2, m + 4` are all prime iff `m = 3`. -/
theorem forall_prime_add_zero_two_four_iff (m : ℕ) :
    (∀ i : Fin 3, (m + ![0, 2, 4] i).Prime) ↔ m = 3 := by
  refine ⟨fun hm ↦ ?_, by rintro rfl i; fin_cases i <;> decide⟩
  obtain ⟨i, hi⟩ :=
    forall_prime_add_eq_of_covered_prime Nat.prime_three covered_three_zero_two_four hm
  fin_cases i <;> [exact hi; (have hm1 : m = 1 := by simpa using hi); simp at hi]
  subst hm1; exact absurd (hm 0) (by decide)
/-- Exact prime tuple count for `(0, 2, 4)`: `0` for `N < 3` and `1` for `3 ≤ N`. -/
theorem primeTupleCount_zero_two_four_eq (N : ℕ) :
    primeTupleCount (![0, 2, 4] : Fin 3 → ℕ) N = if N < 3 then 0 else 1 := by
  rw [primeTupleCount_def]
  have hfilt : (Finset.Ioc 0 N).filter (fun m ↦ ∀ i : Fin 3, (m + ![0, 2, 4] i).Prime) =
      if N < 3 then ∅ else {3} := by
    ext m; split_ifs with hN <;>
      simp [Finset.mem_filter, Finset.mem_Ioc, forall_prime_add_zero_two_four_iff] <;> omega
  rw [hfilt]; split_ifs <;> simp
/-- Sharpness obstruction: `primeTupleCount ![0, 2, 4] N ≤ 1` for all `N : ℕ`. -/
theorem primeTupleCount_zero_two_four_le_one (N : ℕ) :
    primeTupleCount (![0, 2, 4] : Fin 3 → ℕ) N ≤ 1 := by
  rw [primeTupleCount_zero_two_four_eq]; split_ifs <;> omega
/-- Negative witness: `(0, 2, 4)` fails the Hardy–Littlewood `3`-tuple asymptotic. -/
theorem not_satisfiesHardyLittlewoodKTuple_zero_two_four :
    ¬ SatisfiesHardyLittlewoodKTuple (![0, 2, 4] : Fin 3 → ℕ) :=
  not_satisfiesHardyLittlewoodKTuple_of_covered_prime Nat.prime_three covered_three_zero_two_four
    (m := 3) (by omega) ((forall_prime_add_zero_two_four_iff 3).mpr rfl)
/-- Exact prime characterization: `m` and `m + 1` are both prime iff `m = 2`. -/
theorem forall_prime_add_zero_one_iff (m : ℕ) :
    (∀ i : Fin 2, (m + ![0, 1] i).Prime) ↔ m = 2 := by
  refine ⟨fun hm ↦ ?_, by rintro rfl i; fin_cases i <;> decide⟩
  obtain ⟨i, hi⟩ := forall_prime_add_eq_of_covered_prime Nat.prime_two covered_two_zero_one hm
  fin_cases i; · simpa using hi
  · have hm1 : m = 1 := by simpa using hi
    subst hm1; exact absurd (hm 0) (by decide)
/-- Sharpness obstruction: `primeTupleCount ![0, 1] N ≤ 1` for all `N : ℕ`. -/
theorem primeTupleCount_zero_one_le_one (N : ℕ) :
    primeTupleCount (![0, 1] : Fin 2 → ℕ) N ≤ 1 := by
  rw [primeTupleCount_def]
  refine (Finset.card_le_card (s := (Finset.Ioc 0 N).filter _) (t := {2}) fun m hm ↦ ?_).trans
    (by simp)
  exact Finset.mem_singleton.mpr ((forall_prime_add_zero_one_iff m).mp (Finset.mem_filter.mp hm).2)
/-- Negative witness: `(0, 1)` fails the Hardy–Littlewood `2`-tuple asymptotic. -/
theorem not_satisfiesHardyLittlewoodKTuple_zero_one :
    ¬ SatisfiesHardyLittlewoodKTuple (![0, 1] : Fin 2 → ℕ) :=
  not_satisfiesHardyLittlewoodKTuple_of_covered_prime Nat.prime_two covered_two_zero_one
    (m := 2) (by omega) ((forall_prime_add_zero_one_iff 2).mpr rfl)
/-- Non-injective obstruction: the local Euler factors of `(0, 0)` are not multipliable. -/
theorem not_multipliable_hardyLittlewoodLocalFactor_zero_zero :
    ¬ Multipliable (fun p : Nat.Primes ↦ hardyLittlewoodLocalFactor (![0, 0] : Fin 2 → ℕ) p) := by
  intro hmul; obtain ⟨r₁, _, s₁, hs₁⟩ := hmul.eventually_bounded_finsetProd
  have hfac_ge : ∀ p : Nat.Primes, 1 + (1 : ℝ) / (p : ℝ) ≤
      hardyLittlewoodLocalFactor (![0, 0] : Fin 2 → ℕ) p := fun p ↦ by
    have hcnt : tupleResidueCount (![0, 0] : Fin 2 → ℕ) p = 1 := by
      rw [tupleResidueCount_eq_card_image _ p.prop.ne_zero]
      have himg : (Finset.univ : Finset (Fin 2)).image
          (fun i ↦ ((![0, 0] : Fin 2 → ℕ) i : ZMod p)) = {0} := by
        ext r; simp [Fin.exists_fin_two, eq_comm]
      rw [himg, Finset.card_singleton]
    rw [hardyLittlewoodLocalFactor_of_prime _ p.prop, hcnt, Nat.cast_one]
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr p.prop.one_lt
    have hbase : 0 < 1 - (1 : ℝ) / (p : ℝ) :=
      sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp1)).mpr hp1)
    rw [sq, div_mul_eq_div_div, div_self hbase.ne', le_div_iff₀ hbase]
    linarith [sq_nonneg ((1 : ℝ) / (p : ℝ))]
  have hprod_ge : ∀ u : Finset Nat.Primes,
      1 + ∑ p ∈ u, (1 : ℝ) / (p : ℝ) ≤ ∏ p ∈ u, (1 + (1 : ℝ) / (p : ℝ)) := by
    intro u; classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha_nn : (0 : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by positivity
      have hu_nn : 0 ≤ ∑ p ∈ u, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith
  have hsum_le : ∀ t : Finset Nat.Primes, ∑ p ∈ t, (1 : ℝ) / (p : ℝ) ≤ r₁ := fun t ↦ by
    have hsum_t : ∑ p ∈ t, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ t ∪ s₁, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ by positivity
    have hprod_le : ∏ p ∈ t ∪ s₁, (1 + (1 : ℝ) / (p : ℝ)) ≤
        ∏ p ∈ t ∪ s₁, hardyLittlewoodLocalFactor (![0, 0] : Fin 2 → ℕ) p :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ hfac_ge p
    linarith [hprod_ge (t ∪ s₁), hs₁ (t ∪ s₁) Finset.subset_union_right]
  exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ ↦ by positivity) hsum_le)
/-- Negative witness: the non-injective tuple `(0, 0)` fails the Hardy–Littlewood `2`-tuple
asymptotic. -/
theorem not_satisfiesHardyLittlewoodKTuple_zero_zero :
    ¬ SatisfiesHardyLittlewoodKTuple (![0, 0] : Fin 2 → ℕ) := by
  intro hsat
  have hcnt_eq : ∀ N : ℕ,
      primeTupleCount (![0, 0] : Fin 2 → ℕ) N = primeTupleCount (fun _ : Fin 1 ↦ 0) N := fun N ↦ by
    rw [primeTupleCount_def, primeTupleCount_def]; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, add_zero]
    exact and_congr_right fun _ ↦
      ⟨fun h _ ↦ by simpa using h 0, fun h i ↦ by fin_cases i <;> simpa using h 0⟩
  have h1 : (fun N : ℕ ↦ (primeTupleCount (![0, 0] : Fin 2 → ℕ) N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.log (N : ℝ)) := by
    have h0 := satisfiesHardyLittlewoodKTuple_fin_one_zero
    rw [satisfiesHardyLittlewoodKTuple_iff, hardyLittlewoodSingularSeries_fin_one] at h0
    exact h0.congr' (Eventually.of_forall fun N ↦ by simp [hcnt_eq N])
      (Eventually.of_forall fun N ↦ by simp)
  rw [satisfiesHardyLittlewoodKTuple_iff] at hsat
  set C : ℝ := hardyLittlewoodSingularSeries (![0, 0] : Fin 2 → ℕ)
  rcases (hardyLittlewoodSingularSeries_nonneg _).eq_or_lt with hC0 | hC_pos
  · have hC0' : C = 0 := hC0.symm; rw [hC0'] at hsat; simp only [zero_mul, zero_div] at hsat
    exact not_isEquivalent_zero_of_primeTupleCount_pos (m := 2) (by omega)
      (fun i ↦ by fin_cases i <;> decide) hsat
  · have hdiv : Tendsto (fun N : ℕ ↦ ((N : ℝ) / Real.log (N : ℝ)) /
        (C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp (h1.symm.trans hsat)
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      exact (_root_.div_pos (mul_pos hC_pos (zero_lt_one.trans hN1))
        (pow_pos (Real.log_pos hN1) 2)).ne'
    have hlog_lim : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / C) atTop (𝓝 1) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hN0 : (N : ℝ) ≠ 0 := (zero_lt_one.trans hN1).ne'
      have hlog0 : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'; field_simp
    exact not_tendsto_atTop_of_tendsto_nhds hlog_lim
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hC_pos)
end PaperLib.Nat
