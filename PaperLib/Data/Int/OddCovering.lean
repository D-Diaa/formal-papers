/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.Data.Nat.Squarefree

import TauCeti.Data.Int.ChineseRemainder

/-!
# Odd Covering Systems of `ℤ` and the Erdős–Selfridge Conjecture

This module develops reduced congruence classes over `ℤ` (`Int.CongruenceClass.IsReduced`,
`Int.CongruenceClass.reduce`), their extensionality by covered integer cosets, unordered finite
covering sets (`Int.CongruenceClass.IsCoveringSet`) with modulus multiplicities and the
bidirectional bridge to sequence covering systems, Erdős's 1950 Odd Covering Problem and the
Erdős–Selfridge Odd Covering Conjecture (`Int.CongruenceClass.ErdosSelfridgeOddCoveringConjecture`),
two unconditional distinct-modulus arithmetic obstructions (the pairwise-coprime Chinese Remainder
obstruction and the single-base power geometric-density obstruction for bases `b ≥ 3`), and
sharpness witnesses for all three modulus conditions of an odd covering system (including Erdős's
1950 distinct-modulus covering system `{0 (mod 2), 0 (mod 3), 1 (mod 4), 5 (mod 6), 7 (mod 12)}`),
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Int.CongruenceClass.IsReduced`, `Int.CongruenceClass.reduce`:
  reduced congruence classes (`0 < m` and `0 ≤ a < m`) and canonical remainder reduction.
* `Int.CongruenceClass.IsCoveringSet`, `Int.CongruenceClass.modulusMultiset`,
  `Int.CongruenceClass.modulusCount`, `Int.CongruenceClass.lcmModuliSet`,
  `Int.CongruenceClass.toCoveringSet`:
  finite reduced covering sets, modulus multiset, multiplicity `ν_C(m)`, least common multiple, and
  canonical reduction map from list systems.
* `Int.CongruenceClass.IsOddCoveringSystem`, `Int.CongruenceClass.IsSquarefreeOddCoveringSystem`,
  `Int.CongruenceClass.IsOddCoveringSet`, `Int.CongruenceClass.IsSquarefreeOddCoveringSet`:
  odd and squarefree odd covering systems and sets with pairwise distinct moduli `> 1`.
* `Int.CongruenceClass.ExistsOddCoveringSystem`,
  `Int.CongruenceClass.ExistsSquarefreeOddCoveringSystem`,
  `Int.CongruenceClass.ErdosSelfridgeOddCoveringConjecture`:
  Erdős's 1950 Odd Covering Problem, its squarefree specialization, and the Erdős–Selfridge
  Conjecture.
* `Int.CongruenceClass.erdosDistinctCoveringSystem`:
  Erdős's 1950 five-class distinct-modulus covering system of `ℤ`.

## Main results

* `Int.CongruenceClass.isReduced_iff_bounds`, `Int.CongruenceClass.covers_reduce_iff`,
  `Int.CongruenceClass.IsReduced.eq_of_forall_covers_iff`,
  `Int.CongruenceClass.eq_iff_forall_covers_iff_of_isReduced`:
  interval characterization of reduced classes and extensionality by covered integer cosets.
* `Int.CongruenceClass.modulusCount_le_self_of_isReduced`,
  `Int.CongruenceClass.IsCoveringSystem.isCoveringSet_toCoveringSet`,
  `Int.CongruenceClass.IsCoveringSet.isCoveringSystem_toList`,
  `Int.CongruenceClass.IsCoveringSet.toCoveringSet_toList`,
  `Int.CongruenceClass.IsCoveringSet.one_le_sum_inv_modulus`,
  `Int.CongruenceClass.coversAllInt_of_coversAllFin_of_dvd`:
  multiplicity bound `ν_C(m) ≤ m`, bidirectional sequence-set bridge, harmonic density `≥ 1`, and
  periodicity lifting from `Fin M` to `ℤ`.
* `Int.CongruenceClass.existsOddCoveringSystem_iff_exists_isOddCoveringSet`,
  `Int.CongruenceClass.existsSquarefreeOddCoveringSystem_iff_exists_isSquarefreeOddCoveringSet`,
  `Int.CongruenceClass.ErdosSelfridgeOddCoveringConjecture.not_existsSquarefreeOddCoveringSystem`,
  `Int.CongruenceClass.erdosSelfridgeOddCoveringConjecture_iff_forall_not_isOddCoveringSet`:
  sequence-set equivalences for odd and squarefree odd coverings and the finite-set reformulation
  of the Erdős–Selfridge Conjecture.
* `Int.CongruenceClass.exists_forall_not_covers_of_pairwise_coprime`,
  `Int.CongruenceClass.not_isCoveringSystem_of_pairwise_coprime`,
  `Int.CongruenceClass.not_isCoveringSet_of_pairwise_coprime`,
  `Int.CongruenceClass.not_isCoveringSystem_of_prime_moduli`,
  `Int.CongruenceClass.not_isCoveringSet_of_prime_moduli`,
  `Int.CongruenceClass.not_isCoveringSystem_of_powers_of_three_le`,
  `Int.CongruenceClass.not_isCoveringSet_of_powers_of_three_le`:
  unconditional Chinese Remainder and geometric-density obstructions for pairwise coprime moduli
  `> 1`, distinct prime moduli, and distinct positive powers of `b ≥ 3`.
* `Int.CongruenceClass.isCoveringSystem_erdosDistinctCoveringSystem`,
  `Int.CongruenceClass.not_isOddCoveringSystem_erdosDistinctCoveringSystem`,
  `Int.CongruenceClass.not_isOddCoveringSystem_zero_one`,
  `Int.CongruenceClass.not_isOddCoveringSystem_mod_three_triple`:
  sharpness witnesses for dropping oddness, `1 < modulus`, and modulus distinctness.

## References

* P. Erdős, *On integers of the form $2^k + p$ and some related problems*, Summa Brasil. Math.
  **2** (1950), 113–123.
* S. Guo and Z.-W. Sun, *On odd covering systems with distinct moduli*, Adv. in Appl. Math.
  **35** (2005), 182–187.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Problem F13, Springer, New York, 2004.
* [G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the
  Theory of Numbers*][hardy2008introduction], 6th ed., Oxford University Press, 2008, Ch. V,
  ISBN 978-0-19-921986-5.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990],
  2nd ed., Graduate Texts in Mathematics **84**, Springer-Verlag, New York, 1990, Ch. 3,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.

## Tags

covering system, odd covering system, Erdős–Selfridge conjecture, congruence classes,
Chinese remainder theorem
-/

public section

namespace Int.CongruenceClass

section ReducedCongruenceClasses

/-- A congruence class `c = a (mod m)` is reduced if `0 < m` and its representative residue `a`
coincides with its canonical nonnegative remainder `c.canonicalResidue`. -/
@[expose] def IsReduced (c : CongruenceClass) : Prop :=
  0 < c.modulus ∧ c.residue = (c.canonicalResidue : ℤ)

/-- Definitional equality for `Int.CongruenceClass.IsReduced`. -/
lemma isReduced_def (c : CongruenceClass) :
    c.IsReduced = (0 < c.modulus ∧ c.residue = (c.canonicalResidue : ℤ)) := rfl

@[simp, grind =] lemma isReduced_iff (c : CongruenceClass) :
    c.IsReduced ↔ 0 < c.modulus ∧ c.residue = (c.canonicalResidue : ℤ) := Iff.rfl

/-- Decidability of `Int.CongruenceClass.IsReduced`. -/
instance instDecidablePredIsReduced : DecidablePred IsReduced := fun c ↦
  inferInstanceAs (Decidable (0 < c.modulus ∧ c.residue = (c.canonicalResidue : ℤ)))

/-- Every reduced congruence class has a strictly positive modulus. -/
theorem IsReduced.modulus_pos {c : CongruenceClass} (h : c.IsReduced) : 0 < c.modulus := h.1

/-- Every reduced congruence class has a nonnegative integer residue. -/
theorem IsReduced.residue_nonneg {c : CongruenceClass} (h : c.IsReduced) : 0 ≤ c.residue :=
  h.2 ▸ Nat.cast_nonneg c.canonicalResidue

/-- Every reduced congruence class has integer residue strictly less than its modulus. -/
theorem IsReduced.residue_lt {c : CongruenceClass} (h : c.IsReduced) :
    c.residue < (c.modulus : ℤ) :=
  h.2 ▸ Nat.cast_lt.mpr (c.canonicalResidue_lt h.1)

/-- Interval characterization of `IsReduced`: `c` is reduced if and only if `0 < c.modulus` and
`0 ≤ c.residue < c.modulus`. -/
theorem isReduced_iff_bounds {c : CongruenceClass} :
    c.IsReduced ↔ 0 < c.modulus ∧ 0 ≤ c.residue ∧ c.residue < (c.modulus : ℤ) := by
  refine ⟨fun h ↦ ⟨h.modulus_pos, h.residue_nonneg, h.residue_lt⟩, fun ⟨hm, h0, hlt⟩ ↦ ⟨hm, ?_⟩⟩
  rw [natCast_canonicalResidue hm, Int.emod_eq_of_lt h0 hlt]

/-- A natural residue `a < m` modulo a positive modulus `0 < m` forms a reduced congruence class. -/
theorem isReduced_mk_natCast {m a : ℕ} (hm : 0 < m) (ha : a < m) : IsReduced ⟨(a : ℤ), m⟩ :=
  isReduced_iff_bounds.mpr ⟨hm, Nat.cast_nonneg a, Nat.cast_lt.mpr ha⟩

/-- Canonical reduction of a congruence class `c`, replacing `c.residue` by
`(c.canonicalResidue : ℤ)` while preserving `c.modulus`. -/
@[expose] def reduce (c : CongruenceClass) : CongruenceClass :=
  ⟨(c.canonicalResidue : ℤ), c.modulus⟩

/-- Definitional equality for `Int.CongruenceClass.reduce`. -/
lemma reduce_def (c : CongruenceClass) :
    c.reduce = ⟨(c.canonicalResidue : ℤ), c.modulus⟩ := rfl

@[simp, grind =] lemma modulus_reduce (c : CongruenceClass) : c.reduce.modulus = c.modulus := rfl

@[simp, grind =] lemma residue_reduce (c : CongruenceClass) :
    c.reduce.residue = (c.canonicalResidue : ℤ) := rfl

/-- Canonical reduction preserves `canonicalResidue` unconditionally (including at modulus `0`). -/
@[simp, grind =] theorem canonicalResidue_reduce (c : CongruenceClass) :
    c.reduce.canonicalResidue = c.canonicalResidue := by
  rw [reduce_def, canonicalResidue_natCast]
  rcases Nat.eq_zero_or_pos c.modulus with hm0 | hm
  · rw [hm0, Nat.mod_zero]
  · exact Nat.mod_eq_of_lt (c.canonicalResidue_lt hm)

/-- When `0 < c.modulus`, `c.reduce` is a reduced congruence class. -/
theorem isReduced_reduce {c : CongruenceClass} (hm : 0 < c.modulus) : c.reduce.IsReduced :=
  isReduced_mk_natCast hm (c.canonicalResidue_lt hm)

/-- Any reduced congruence class is fixed by `reduce`. -/
theorem reduce_eq_self_of_isReduced {c : CongruenceClass} (hc : c.IsReduced) :
    c.reduce = c :=
  CongruenceClass.ext hc.2.symm rfl

/-- Canonical reduction is idempotent on all congruence classes. -/
@[simp, grind =] theorem reduce_idem (c : CongruenceClass) : c.reduce.reduce = c.reduce :=
  CongruenceClass.ext (congrArg Nat.cast (canonicalResidue_reduce c)) rfl

/-- For `0 < c.modulus`, `c.reduce` covers `z` if and only if `c` covers `z`. -/
theorem covers_reduce_iff {c : CongruenceClass} {z : ℤ} (hm : 0 < c.modulus) :
    c.reduce.Covers z ↔ c.Covers z := by
  rw [covers_iff, covers_iff, modulus_reduce, residue_reduce, natCast_canonicalResidue hm]
  have hmod : c.residue % (c.modulus : ℤ) ≡ c.residue [ZMOD (c.modulus : ℤ)] :=
    Int.mod_modEq c.residue c.modulus
  exact ⟨fun h ↦ h.trans hmod, fun h ↦ h.trans hmod.symm⟩

/-- Extensionality of reduced congruence classes by their covered integer cosets: two reduced
congruence classes covering the exact same integers are equal. -/
theorem IsReduced.eq_of_forall_covers_iff {c₁ c₂ : CongruenceClass}
    (h₁ : c₁.IsReduced) (h₂ : c₂.IsReduced) (hcov : ∀ z : ℤ, c₁.Covers z ↔ c₂.Covers z) :
    c₁ = c₂ := by
  have hdvd : ∀ {d₁ d₂ : CongruenceClass},
      (∀ z : ℤ, d₁.Covers z → d₂.Covers z) → d₂.modulus ∣ d₁.modulus := by
    intro d₁ d₂ hd
    have ha : d₁.residue ≡ d₂.residue [ZMOD (d₂.modulus : ℤ)] :=
      (covers_iff d₂ d₁.residue).mp (hd d₁.residue (covers_residue d₁))
    have hc1 : d₁.Covers (d₁.residue + (d₁.modulus : ℤ)) :=
      (covers_add_multiple_iff (dvd_refl _) d₁.residue).mpr (covers_residue d₁)
    have ham : d₁.residue + (d₁.modulus : ℤ) ≡ d₂.residue [ZMOD (d₂.modulus : ℤ)] :=
      (covers_iff d₂ _).mp (hd _ hc1)
    have hsub : (d₁.modulus : ℤ) ≡ 0 [ZMOD (d₂.modulus : ℤ)] := by
      simpa only [add_sub_cancel_left, sub_self] using ham.sub ha
    exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hsub)
  have hm : c₁.modulus = c₂.modulus :=
    Nat.dvd_antisymm (hdvd fun z hz ↦ (hcov z).mpr hz) (hdvd fun z hz ↦ (hcov z).mp hz)
  have hres_mod : c₁.residue ≡ c₂.residue [ZMOD (c₁.modulus : ℤ)] :=
    hm ▸ (covers_iff c₂ c₁.residue).mp ((hcov c₁.residue).mp (covers_residue c₁))
  obtain ⟨_, h10, h1lt⟩ := isReduced_iff_bounds.mp h₁
  obtain ⟨_, h20, h2lt⟩ := isReduced_iff_bounds.mp h₂
  rw [← hm] at h2lt
  have heq : c₁.residue % (c₁.modulus : ℤ) = c₂.residue % (c₁.modulus : ℤ) := hres_mod
  rw [Int.emod_eq_of_lt h10 h1lt, Int.emod_eq_of_lt h20 h2lt] at heq
  exact CongruenceClass.ext heq hm

/-- Two reduced congruence classes are equal if and only if they cover the same integers. -/
theorem eq_iff_forall_covers_iff_of_isReduced {c₁ c₂ : CongruenceClass}
    (h₁ : c₁.IsReduced) (h₂ : c₂.IsReduced) :
    c₁ = c₂ ↔ ∀ z : ℤ, c₁.Covers z ↔ c₂.Covers z :=
  ⟨by rintro rfl; exact fun _ ↦ Iff.rfl, h₁.eq_of_forall_covers_iff h₂⟩

end ReducedCongruenceClasses

section CoveringSets

/-- A finite set `C` of congruence classes is a finite covering set of `ℤ` if every element of `C`
is reduced and every integer `z : ℤ` is covered by at least one element of `C`. -/
@[expose] def IsCoveringSet (C : Finset CongruenceClass) : Prop :=
  (∀ c ∈ C, c.IsReduced) ∧ ∀ z : ℤ, ∃ c ∈ C, c.Covers z

/-- Definitional equality for `Int.CongruenceClass.IsCoveringSet`. -/
lemma isCoveringSet_def (C : Finset CongruenceClass) :
    IsCoveringSet C = ((∀ c ∈ C, c.IsReduced) ∧ ∀ z : ℤ, ∃ c ∈ C, c.Covers z) := rfl

@[simp, grind =] lemma isCoveringSet_iff (C : Finset CongruenceClass) :
    IsCoveringSet C ↔ (∀ c ∈ C, c.IsReduced) ∧ ∀ z : ℤ, ∃ c ∈ C, c.Covers z := Iff.rfl

/-- The multiset of moduli of a finite set `C` of congruence classes. -/
@[expose] def modulusMultiset (C : Finset CongruenceClass) : Multiset ℕ :=
  C.val.map CongruenceClass.modulus

/-- Definitional equality for `Int.CongruenceClass.modulusMultiset`. -/
lemma modulusMultiset_def (C : Finset CongruenceClass) :
    modulusMultiset C = C.val.map CongruenceClass.modulus := rfl

@[simp, grind =] lemma modulusMultiset_empty : modulusMultiset ∅ = 0 := rfl

@[simp, grind =] lemma card_modulusMultiset (C : Finset CongruenceClass) :
    Multiset.card (modulusMultiset C) = C.card := by
  simp only [modulusMultiset_def, Multiset.card_map, Finset.card_def]

@[simp, grind =] lemma mem_modulusMultiset {C : Finset CongruenceClass} {m : ℕ} :
    m ∈ modulusMultiset C ↔ ∃ c ∈ C, c.modulus = m := by
  simp only [modulusMultiset_def, Multiset.mem_map, Finset.mem_def]

/-- The multiplicity `ν_C(m)` of a modulus `m : ℕ` in a finite set `C` of congruence classes. -/
@[expose] def modulusCount (C : Finset CongruenceClass) (m : ℕ) : ℕ :=
  (modulusMultiset C).count m

/-- Definitional equality for `Int.CongruenceClass.modulusCount`. -/
lemma modulusCount_def (C : Finset CongruenceClass) (m : ℕ) :
    modulusCount C m = (modulusMultiset C).count m := rfl

/-- The multiplicity `modulusCount C m` equals the cardinality of `{c ∈ C : c.modulus = m}`. -/
theorem modulusCount_eq_card_filter (C : Finset CongruenceClass) (m : ℕ) :
    modulusCount C m = (C.filter fun c ↦ c.modulus = m).card := by
  rw [modulusCount_def, modulusMultiset_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 2; ext c; exact eq_comm

@[simp, grind =] lemma modulusCount_empty (m : ℕ) : modulusCount ∅ m = 0 := rfl

/-- `0 < modulusCount C m` if and only if `C` contains a congruence class of modulus `m`. -/
theorem modulusCount_pos_iff {C : Finset CongruenceClass} {m : ℕ} :
    0 < modulusCount C m ↔ ∃ c ∈ C, c.modulus = m := by
  rw [modulusCount_def, Multiset.count_pos, mem_modulusMultiset]

/-- `modulusCount C m = 0` if and only if no congruence class in `C` has modulus `m`. -/
theorem modulusCount_eq_zero_iff {C : Finset CongruenceClass} {m : ℕ} :
    modulusCount C m = 0 ↔ ∀ c ∈ C, c.modulus ≠ m := by
  rw [modulusCount_def, Multiset.count_eq_zero, mem_modulusMultiset]; push Not; rfl

/-- In any finite set `C` of reduced congruence classes, at most `m` classes have modulus `m`. -/
theorem modulusCount_le_self_of_isReduced {C : Finset CongruenceClass}
    (hred : ∀ c ∈ C, c.IsReduced) (m : ℕ) : modulusCount C m ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [modulusCount_eq_zero_iff.mpr fun c hc h0 ↦ (h0 ▸ (hred c hc).modulus_pos).false]
  · rw [modulusCount_eq_card_filter]
    refine (Finset.card_le_card_of_injOn CongruenceClass.canonicalResidue
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)).trans (by rw [Finset.card_range])
    · obtain ⟨hcC, hm_eq⟩ := Finset.mem_filter.mp hc
      rw [Finset.mem_coe, Finset.mem_range, ← hm_eq]
      exact c.canonicalResidue_lt (hred c hcC).modulus_pos
    · obtain ⟨hc₁C, hm₁⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc₂C, hm₂⟩ := Finset.mem_filter.mp hc₂
      refine CongruenceClass.ext ?_ (hm₁.trans hm₂.symm)
      rw [(hred c₁ hc₁C).2, (hred c₂ hc₂C).2, heq]

/-- In any finite covering set `C`, at most `m` classes have modulus `m`. -/
theorem IsCoveringSet.modulusCount_le_self {C : Finset CongruenceClass}
    (hC : IsCoveringSet C) (m : ℕ) : modulusCount C m ≤ m :=
  modulusCount_le_self_of_isReduced hC.1 m

/-- The least common multiple of the moduli in a finite set `C` of congruence classes. -/
@[expose] def lcmModuliSet (C : Finset CongruenceClass) : ℕ := C.lcm CongruenceClass.modulus

/-- Definitional equality for `Int.CongruenceClass.lcmModuliSet`. -/
lemma lcmModuliSet_def (C : Finset CongruenceClass) :
    lcmModuliSet C = C.lcm CongruenceClass.modulus := rfl

@[simp, grind =] lemma lcmModuliSet_empty : lcmModuliSet ∅ = 1 := Finset.lcm_empty

/-- Every congruence class in `C` has modulus dividing `lcmModuliSet C`. -/
theorem dvd_lcmModuliSet {C : Finset CongruenceClass} {c : CongruenceClass} (hc : c ∈ C) :
    c.modulus ∣ lcmModuliSet C := Finset.dvd_lcm hc

/-- No finite covering set of `ℤ` is empty. -/
theorem IsCoveringSet.nonempty {C : Finset CongruenceClass} (hC : IsCoveringSet C) :
    C.Nonempty := let ⟨c, hc, _⟩ := hC.2 0; ⟨c, hc⟩

/-- Every finite covering set `C` has strictly positive least common multiple
`0 < lcmModuliSet C`. -/
theorem IsCoveringSet.lcmModuliSet_pos {C : Finset CongruenceClass} (hC : IsCoveringSet C) :
    0 < lcmModuliSet C := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [lcmModuliSet_def, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨c, hc, hm0⟩ := h0
  exact ((hC.1 c hc).modulus_pos.ne' hm0).elim

/-- If `S` covers `Fin M` for some `0 < M` divisible by every modulus of `S`, then `S` covers all
of `ℤ`. -/
theorem coversAllInt_of_coversAllFin_of_dvd {S : List CongruenceClass} {M : ℕ}
    (hM : 0 < M) (hdvd : ∀ c ∈ S, c.modulus ∣ M) (h : CoversAllFin S M) :
    CoversAllInt S := by
  rw [coversAllInt_iff]; intro z
  have hM0 : (0 : ℤ) < M := Nat.cast_pos.mpr hM
  obtain ⟨i, hi⟩ := (coversAllFin_iff S M).mp h
    ⟨(z % (M : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg z hM0.ne')).mpr (Int.emod_lt_of_pos z hM0)⟩
  exact ⟨i, (covers_emod_toNat_iff hM (hdvd _ (S.get_mem i)) z).mp hi⟩

/-- The finite set of canonically reduced congruence classes associated to a sequence `S`. -/
@[expose] def toCoveringSet (S : List CongruenceClass) : Finset CongruenceClass :=
  S.toFinset.image reduce

/-- Definitional equality for `Int.CongruenceClass.toCoveringSet`. -/
lemma toCoveringSet_def (S : List CongruenceClass) :
    toCoveringSet S = S.toFinset.image reduce := rfl

@[simp, grind =] lemma toCoveringSet_nil : toCoveringSet [] = ∅ := by
  simp only [toCoveringSet_def, List.toFinset_nil, Finset.image_empty]

@[simp, grind =] lemma mem_toCoveringSet {S : List CongruenceClass} {c : CongruenceClass} :
    c ∈ toCoveringSet S ↔ ∃ d ∈ S, d.reduce = c := by
  simp only [toCoveringSet_def, Finset.mem_image, List.mem_toFinset]

/-- Reducing all entries of any covering system `S` yields a finite covering set
`toCoveringSet S`. -/
theorem IsCoveringSystem.isCoveringSet_toCoveringSet {S : List CongruenceClass}
    (hS : IsCoveringSystem S) : IsCoveringSet (toCoveringSet S) := by
  obtain ⟨hpos, hcov⟩ := (isCoveringSystem_iff S).mp hS
  refine ⟨fun c hc ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨d, hd, rfl⟩ := mem_toCoveringSet.mp hc
    exact isReduced_reduce (hpos d hd)
  · obtain ⟨i, hi⟩ := (coversAllInt_iff S).mp hcov z
    exact ⟨(S.get i).reduce, mem_toCoveringSet.mpr ⟨S.get i, S.get_mem i, rfl⟩,
      (covers_reduce_iff (hpos (S.get i) (S.get_mem i))).mpr hi⟩

/-- Enumerating any finite covering set `C` via `C.toList` produces a covering system of `ℤ`. -/
theorem IsCoveringSet.isCoveringSystem_toList {C : Finset CongruenceClass}
    (hC : IsCoveringSet C) : IsCoveringSystem C.toList := by
  rw [isCoveringSystem_iff, coversAllInt_iff]
  refine ⟨fun c hc ↦ (hC.1 c (Finset.mem_toList.mp hc)).modulus_pos, fun z ↦ ?_⟩
  obtain ⟨c, hc, hcz⟩ := hC.2 z
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc)
  exact ⟨i, hcz⟩

/-- For any finite set `C` of reduced congruence classes, `toCoveringSet C.toList = C`. -/
theorem toCoveringSet_toList_of_isReduced {C : Finset CongruenceClass}
    (hred : ∀ c ∈ C, c.IsReduced) : toCoveringSet C.toList = C := by
  ext c; simp only [mem_toCoveringSet, Finset.mem_toList]
  exact ⟨fun ⟨d, hd, hEq⟩ ↦ by rwa [← hEq, reduce_eq_self_of_isReduced (hred d hd)],
    fun hc ↦ ⟨c, hc, reduce_eq_self_of_isReduced (hred c hc)⟩⟩

/-- Canonical reduction of `C.toList` recovers any finite covering set `C`. -/
theorem IsCoveringSet.toCoveringSet_toList {C : Finset CongruenceClass}
    (hC : IsCoveringSet C) : toCoveringSet C.toList = C :=
  toCoveringSet_toList_of_isReduced hC.1

private lemma sum_map_toList_eq_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Harmonic density lower bound for finite covering sets: `1 ≤ ∑_{c ∈ C} (c.modulus : ℚ)⁻¹`. -/
theorem IsCoveringSet.one_le_sum_inv_modulus {C : Finset CongruenceClass}
    (hC : IsCoveringSet C) : (1 : ℚ) ≤ ∑ c ∈ C, (c.modulus : ℚ)⁻¹ := by
  have h := hC.isCoveringSystem_toList.one_le_sum_inv_moduli
  rw [moduli_def, List.map_map] at h
  simpa only [Function.comp_def, one_div, sum_map_toList_eq_sum] using h

end CoveringSets

section OddCoveringSystems

/-- An odd covering system of `ℤ` is a covering system whose moduli are all strictly greater than
`1`, odd, and pairwise distinct. -/
@[expose] def IsOddCoveringSystem (S : List CongruenceClass) : Prop :=
  IsCoveringSystem S ∧ (∀ c ∈ S, 1 < c.modulus ∧ Odd c.modulus) ∧ (moduli S).Nodup

/-- Definitional equality for `Int.CongruenceClass.IsOddCoveringSystem`. -/
lemma isOddCoveringSystem_def (S : List CongruenceClass) :
    IsOddCoveringSystem S =
      (IsCoveringSystem S ∧ (∀ c ∈ S, 1 < c.modulus ∧ Odd c.modulus) ∧ (moduli S).Nodup) := rfl

@[simp, grind =] lemma isOddCoveringSystem_iff (S : List CongruenceClass) :
    IsOddCoveringSystem S ↔
      IsCoveringSystem S ∧ (∀ c ∈ S, 1 < c.modulus ∧ Odd c.modulus) ∧ (moduli S).Nodup := Iff.rfl

/-- A squarefree odd covering system of `ℤ` is an odd covering system whose moduli are all
squarefree. -/
@[expose] def IsSquarefreeOddCoveringSystem (S : List CongruenceClass) : Prop :=
  IsOddCoveringSystem S ∧ ∀ c ∈ S, Squarefree c.modulus

/-- Definitional equality for `Int.CongruenceClass.IsSquarefreeOddCoveringSystem`. -/
lemma isSquarefreeOddCoveringSystem_def (S : List CongruenceClass) :
    IsSquarefreeOddCoveringSystem S = (IsOddCoveringSystem S ∧ ∀ c ∈ S, Squarefree c.modulus) := rfl

@[simp, grind =] lemma isSquarefreeOddCoveringSystem_iff (S : List CongruenceClass) :
    IsSquarefreeOddCoveringSystem S ↔ IsOddCoveringSystem S ∧ ∀ c ∈ S, Squarefree c.modulus :=
  Iff.rfl

/-- An odd covering set of `ℤ` is a finite covering set whose moduli are all strictly greater than
`1`, odd, and occur with multiplicity at most `1`. -/
@[expose] def IsOddCoveringSet (C : Finset CongruenceClass) : Prop :=
  IsCoveringSet C ∧ (∀ c ∈ C, 1 < c.modulus ∧ Odd c.modulus) ∧ ∀ m : ℕ, modulusCount C m ≤ 1

/-- Definitional equality for `Int.CongruenceClass.IsOddCoveringSet`. -/
lemma isOddCoveringSet_def (C : Finset CongruenceClass) :
    IsOddCoveringSet C =
      (IsCoveringSet C ∧ (∀ c ∈ C, 1 < c.modulus ∧ Odd c.modulus) ∧
        ∀ m : ℕ, modulusCount C m ≤ 1) := rfl

@[simp, grind =] lemma isOddCoveringSet_iff (C : Finset CongruenceClass) :
    IsOddCoveringSet C ↔
      IsCoveringSet C ∧ (∀ c ∈ C, 1 < c.modulus ∧ Odd c.modulus) ∧
        ∀ m : ℕ, modulusCount C m ≤ 1 := Iff.rfl

/-- Every modulus has multiplicity at most `1` in `C` if and only if `modulusMultiset C` has no
duplicate entries. -/
theorem forall_modulusCount_le_one_iff_nodup {C : Finset CongruenceClass} :
    (∀ m : ℕ, modulusCount C m ≤ 1) ↔ (modulusMultiset C).Nodup := by
  simp only [modulusCount_def, Multiset.nodup_iff_count_le_one]

/-- A squarefree odd covering set of `ℤ` is an odd covering set whose moduli are all squarefree. -/
@[expose] def IsSquarefreeOddCoveringSet (C : Finset CongruenceClass) : Prop :=
  IsOddCoveringSet C ∧ ∀ c ∈ C, Squarefree c.modulus

/-- Definitional equality for `Int.CongruenceClass.IsSquarefreeOddCoveringSet`. -/
lemma isSquarefreeOddCoveringSet_def (C : Finset CongruenceClass) :
    IsSquarefreeOddCoveringSet C = (IsOddCoveringSet C ∧ ∀ c ∈ C, Squarefree c.modulus) := rfl

@[simp, grind =] lemma isSquarefreeOddCoveringSet_iff (C : Finset CongruenceClass) :
    IsSquarefreeOddCoveringSet C ↔ IsOddCoveringSet C ∧ ∀ c ∈ C, Squarefree c.modulus := Iff.rfl

/-- Erdős's 1950 Odd Covering Problem predicate: existence of a finite covering system of `ℤ` with
pairwise distinct odd moduli `> 1` (P. Erdős, *Summa Brasil. Math.* **2** (1950), 113–123). -/
@[expose] def ExistsOddCoveringSystem : Prop := ∃ S : List CongruenceClass, IsOddCoveringSystem S

/-- Definitional equality for `Int.CongruenceClass.ExistsOddCoveringSystem`. -/
lemma existsOddCoveringSystem_def :
    ExistsOddCoveringSystem = ∃ S : List CongruenceClass, IsOddCoveringSystem S := rfl

/-- Characterization of `Int.CongruenceClass.ExistsOddCoveringSystem`. -/
lemma existsOddCoveringSystem_iff :
    ExistsOddCoveringSystem ↔ ∃ S : List CongruenceClass, IsOddCoveringSystem S := Iff.rfl

/-- Existence of a squarefree odd covering system of `ℤ` (S. Guo and Z.-W. Sun, *Adv. in Appl.
Math.* **35** (2005), 182–187). -/
@[expose] def ExistsSquarefreeOddCoveringSystem : Prop :=
  ∃ S : List CongruenceClass, IsSquarefreeOddCoveringSystem S

/-- Definitional equality for `Int.CongruenceClass.ExistsSquarefreeOddCoveringSystem`. -/
lemma existsSquarefreeOddCoveringSystem_def :
    ExistsSquarefreeOddCoveringSystem =
      ∃ S : List CongruenceClass, IsSquarefreeOddCoveringSystem S := rfl

/-- Characterization of `Int.CongruenceClass.ExistsSquarefreeOddCoveringSystem`. -/
lemma existsSquarefreeOddCoveringSystem_iff :
    ExistsSquarefreeOddCoveringSystem ↔
      ∃ S : List CongruenceClass, IsSquarefreeOddCoveringSystem S := Iff.rfl

/-- **Erdős–Selfridge Odd Covering Conjecture**: no finite covering system of `ℤ` with pairwise
distinct odd moduli strictly greater than `1` exists (P. Erdős, *Summa Brasil. Math.* **2**
(1950), 113–123; R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
Problem F13). -/
@[expose] def ErdosSelfridgeOddCoveringConjecture : Prop := ¬ ExistsOddCoveringSystem

/-- Definitional equality for `Int.CongruenceClass.ErdosSelfridgeOddCoveringConjecture`. -/
lemma erdosSelfridgeOddCoveringConjecture_def :
    ErdosSelfridgeOddCoveringConjecture = ¬ ExistsOddCoveringSystem := rfl

/-- Characterization of `Int.CongruenceClass.ErdosSelfridgeOddCoveringConjecture`. -/
lemma erdosSelfridgeOddCoveringConjecture_iff :
    ErdosSelfridgeOddCoveringConjecture ↔ ¬ ExistsOddCoveringSystem := Iff.rfl

private lemma nodup_moduli_toList_of_modulusCount_le_one {C : Finset CongruenceClass}
    (hcnt : ∀ m : ℕ, modulusCount C m ≤ 1) : (moduli C.toList).Nodup := by
  have hnod : (modulusMultiset C).Nodup := forall_modulusCount_le_one_iff_nodup.mp hcnt
  rwa [← Multiset.coe_nodup, moduli_def, ← Multiset.map_coe, Finset.coe_toList]

/-- Enumerating any odd covering set `C` via `C.toList` produces an odd covering system. -/
theorem IsOddCoveringSet.isOddCoveringSystem_toList {C : Finset CongruenceClass}
    (hC : IsOddCoveringSet C) : IsOddCoveringSystem C.toList :=
  ⟨hC.1.isCoveringSystem_toList, fun c hc ↦ hC.2.1 c (Finset.mem_toList.mp hc),
    nodup_moduli_toList_of_modulusCount_le_one hC.2.2⟩

/-- Reducing any odd covering system `S` via `toCoveringSet S` produces an odd covering set. -/
theorem IsOddCoveringSystem.isOddCoveringSet_toCoveringSet {S : List CongruenceClass}
    (hS : IsOddCoveringSystem S) : IsOddCoveringSet (toCoveringSet S) := by
  refine ⟨hS.1.isCoveringSet_toCoveringSet, fun c hc ↦ ?_,
    forall_modulusCount_le_one_iff_nodup.mpr ?_⟩
  · obtain ⟨d, hd, rfl⟩ := mem_toCoveringSet.mp hc
    exact hS.2.1 d hd
  · refine (toCoveringSet S).nodup.map_on fun c₁ hc₁ c₂ hc₂ hmod ↦ ?_
    rw [← Finset.mem_def, mem_toCoveringSet] at hc₁ hc₂
    obtain ⟨d₁, hd₁, rfl⟩ := hc₁
    obtain ⟨d₂, hd₂, rfl⟩ := hc₂
    have hinj := List.inj_on_of_nodup_map
      (by rw [← moduli_def]; exact hS.2.2 : (S.map modulus).Nodup)
    rw [hinj hd₁ hd₂ hmod]

/-- Enumerating any squarefree odd covering set `C` via `C.toList` produces a squarefree odd
covering system. -/
theorem IsSquarefreeOddCoveringSet.isSquarefreeOddCoveringSystem_toList
    {C : Finset CongruenceClass} (hC : IsSquarefreeOddCoveringSet C) :
    IsSquarefreeOddCoveringSystem C.toList :=
  ⟨hC.1.isOddCoveringSystem_toList, fun c hc ↦ hC.2 c (Finset.mem_toList.mp hc)⟩

/-- Reducing any squarefree odd covering system `S` via `toCoveringSet S` produces a squarefree odd
covering set. -/
theorem IsSquarefreeOddCoveringSystem.isSquarefreeOddCoveringSet_toCoveringSet
    {S : List CongruenceClass} (hS : IsSquarefreeOddCoveringSystem S) :
    IsSquarefreeOddCoveringSet (toCoveringSet S) := by
  refine ⟨hS.1.isOddCoveringSet_toCoveringSet, fun c hc ↦ ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_toCoveringSet.mp hc
  exact hS.2 d hd

/-- Equivalence between the sequence and finite-set formulations of `ExistsOddCoveringSystem`. -/
theorem existsOddCoveringSystem_iff_exists_isOddCoveringSet :
    ExistsOddCoveringSystem ↔ ∃ C : Finset CongruenceClass, IsOddCoveringSet C :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨toCoveringSet S, hS.isOddCoveringSet_toCoveringSet⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.toList, hC.isOddCoveringSystem_toList⟩⟩

/-- Equivalence between the sequence and finite-set formulations of
`ExistsSquarefreeOddCoveringSystem`. -/
theorem existsSquarefreeOddCoveringSystem_iff_exists_isSquarefreeOddCoveringSet :
    ExistsSquarefreeOddCoveringSystem ↔
      ∃ C : Finset CongruenceClass, IsSquarefreeOddCoveringSet C :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨toCoveringSet S, hS.isSquarefreeOddCoveringSet_toCoveringSet⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.toList, hC.isSquarefreeOddCoveringSystem_toList⟩⟩

/-- Existence of a squarefree odd covering system implies existence of an odd covering system. -/
theorem ExistsSquarefreeOddCoveringSystem.existsOddCoveringSystem
    (h : ExistsSquarefreeOddCoveringSystem) : ExistsOddCoveringSystem :=
  let ⟨S, hS⟩ := h; ⟨S, hS.1⟩

/-- Under `ErdosSelfridgeOddCoveringConjecture`, no squarefree odd covering system exists. -/
theorem ErdosSelfridgeOddCoveringConjecture.not_existsSquarefreeOddCoveringSystem
    (h : ErdosSelfridgeOddCoveringConjecture) : ¬ ExistsSquarefreeOddCoveringSystem :=
  fun hsq ↦ h hsq.existsOddCoveringSystem

/-- Finite-set reformulation of `ErdosSelfridgeOddCoveringConjecture`. -/
theorem erdosSelfridgeOddCoveringConjecture_iff_forall_not_isOddCoveringSet :
    ErdosSelfridgeOddCoveringConjecture ↔ ∀ C : Finset CongruenceClass, ¬ IsOddCoveringSet C := by
  rw [erdosSelfridgeOddCoveringConjecture_iff, existsOddCoveringSystem_iff_exists_isOddCoveringSet,
    not_exists]

end OddCoveringSystems

section Obstructions

private lemma coprime_lcmModuli_of_forall {m : ℕ} {S : List CongruenceClass}
    (hcop : ∀ d ∈ S, Nat.Coprime m d.modulus) : Nat.Coprime m (lcmModuli S) := by
  induction S with
  | nil => rw [lcmModuli_nil]; exact Nat.coprime_one_right m
  | cons d S ih =>
    rw [lcmModuli_cons]
    exact (Nat.Coprime.mul_right (hcop d List.mem_cons_self)
      (ih fun e he ↦ hcop e (List.mem_cons_of_mem d he))).coprime_dvd_right (Nat.lcm_dvd_mul _ _)

/-- **Pairwise-coprime Chinese Remainder Theorem witness**: for any finite sequence `S` of
congruence classes with moduli `> 1` that are pairwise coprime, there exists an integer `z : ℤ`
covered by none of the classes in `S`. -/
theorem exists_forall_not_covers_of_pairwise_coprime {S : List CongruenceClass}
    (hone : ∀ c ∈ S, 1 < c.modulus)
    (hcop : S.Pairwise fun c₁ c₂ ↦ Nat.Coprime c₁.modulus c₂.modulus) :
    ∃ z : ℤ, ∀ c ∈ S, ¬ c.Covers z := by
  induction S with
  | nil => exact ⟨0, fun _ hc ↦ nomatch hc⟩
  | cons c S ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hcop
    obtain ⟨z₀, hz₀⟩ := ih (fun d hd ↦ hone d (List.mem_cons_of_mem c hd)) htail
    have hgcd : Int.gcd (c.modulus : ℤ) (lcmModuli S : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact coprime_lcmModuli_of_forall hhead
    obtain ⟨z, hzc, hzM⟩ := Int.exists_modEq_and_modEq_of_modEq_gcd
      (m := (c.modulus : ℤ)) (n := (lcmModuli S : ℤ)) (x := c.residue + 1) (y := z₀)
      (by rw [hgcd, Nat.cast_one]; exact Int.modEq_one)
    refine ⟨z, fun d hd hdz ↦ ?_⟩
    rcases List.mem_cons.mp hd with hdc | hdS
    · rw [hdc] at hdz
      have h1 : c.residue + 1 ≡ c.residue [ZMOD (c.modulus : ℤ)] :=
        hzc.symm.trans ((covers_iff c z).mp hdz)
      have hsub : (1 : ℤ) ≡ 0 [ZMOD (c.modulus : ℤ)] := by
        simpa only [add_sub_cancel_left, sub_self] using h1.sub_right c.residue
      have hc1 : c.modulus ∣ 1 := Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hsub)
      exact absurd (Nat.le_of_dvd Nat.one_pos hc1) (not_le_of_gt (hone c List.mem_cons_self))
    · have hzd : z ≡ z₀ [ZMOD (d.modulus : ℤ)] :=
        hzM.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_lcmModuli hdS))
      exact hz₀ d hdS ((covers_iff d z₀).mpr (hzd.symm.trans ((covers_iff d z).mp hdz)))

/-- **Pairwise-coprime obstruction**: no sequence of congruence classes with moduli `> 1` that are
pairwise coprime can form a covering system of `ℤ`. -/
theorem not_isCoveringSystem_of_pairwise_coprime {S : List CongruenceClass}
    (hone : ∀ c ∈ S, 1 < c.modulus)
    (hcop : S.Pairwise fun c₁ c₂ ↦ Nat.Coprime c₁.modulus c₂.modulus) :
    ¬ IsCoveringSystem S := fun hS ↦ by
  obtain ⟨z, hz⟩ := exists_forall_not_covers_of_pairwise_coprime hone hcop
  obtain ⟨i, hi⟩ := (coversAllInt_iff S).mp ((isCoveringSystem_iff S).mp hS).2 z
  exact hz (S.get i) (S.get_mem i) hi

/-- **Pairwise-coprime obstruction for finite covering sets**: no finite covering set `C` can have
all moduli `> 1` and pairwise coprime across distinct classes in `C`. -/
theorem not_isCoveringSet_of_pairwise_coprime {C : Finset CongruenceClass}
    (hone : ∀ c ∈ C, 1 < c.modulus)
    (hcop : (C : Set CongruenceClass).Pairwise fun c₁ c₂ ↦ Nat.Coprime c₁.modulus c₂.modulus) :
    ¬ IsCoveringSet C := fun hC ↦
  not_isCoveringSystem_of_pairwise_coprime (fun c hc ↦ hone c (Finset.mem_toList.mp hc))
    (C.nodup_toList.pairwise_of_forall_ne fun _ hc₁ _ hc₂ hne ↦
      hcop (Finset.mem_toList.mp hc₁) (Finset.mem_toList.mp hc₂) hne)
    hC.isCoveringSystem_toList

/-- **Distinct-prime modulus obstruction**: no covering system of `ℤ` can have pairwise distinct
prime moduli. -/
theorem not_isCoveringSystem_of_prime_moduli {S : List CongruenceClass}
    (hprime : ∀ c ∈ S, Nat.Prime c.modulus) (hnodup : (moduli S).Nodup) :
    ¬ IsCoveringSystem S := by
  have hn : (S.map CongruenceClass.modulus).Pairwise (· ≠ ·) := by rwa [← moduli_def]
  exact not_isCoveringSystem_of_pairwise_coprime (fun c hc ↦ (hprime c hc).one_lt)
    (List.Pairwise.imp_of_mem
      (fun {c₁ c₂} hc₁ hc₂ h ↦ (Nat.coprime_primes (hprime c₁ hc₁) (hprime c₂ hc₂)).mpr h)
      (List.pairwise_map.mp hn))

/-- **Distinct-prime modulus obstruction for finite covering sets**: no finite covering set `C` with
`modulusCount C m ≤ 1` for all `m` can have exclusively prime moduli. -/
theorem not_isCoveringSet_of_prime_moduli {C : Finset CongruenceClass}
    (hprime : ∀ c ∈ C, Nat.Prime c.modulus) (hcnt : ∀ m : ℕ, modulusCount C m ≤ 1) :
    ¬ IsCoveringSet C := fun hC ↦
  not_isCoveringSystem_of_prime_moduli (fun c hc ↦ hprime c (Finset.mem_toList.mp hc))
    (nodup_moduli_toList_of_modulusCount_le_one hcnt) hC.isCoveringSystem_toList

private lemma mul_sum_inv_pow_succ_eq {b : ℕ} (hb : b ≠ 0) (N : ℕ) :
    ((b : ℚ) - 1) * (∑ k ∈ Finset.range N, ((b : ℚ)⁻¹) ^ (k + 1)) =
      1 - ((b : ℚ)⁻¹) ^ N := by
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hmul : (b : ℚ) * (b : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hbq
    calc 1 - ((b : ℚ)⁻¹) ^ N + ((b : ℚ) - 1) * ((b : ℚ)⁻¹) ^ (N + 1)
      _ = 1 - ((b : ℚ)⁻¹) ^ N + ((b : ℚ)⁻¹) ^ N * ((b : ℚ) * (b : ℚ)⁻¹ - (b : ℚ)⁻¹) := by ring
      _ = 1 - ((b : ℚ)⁻¹) ^ N + ((b : ℚ)⁻¹) ^ N * (1 - (b : ℚ)⁻¹) := by rw [hmul]
      _ = 1 - ((b : ℚ)⁻¹) ^ (N + 1) := by ring

private lemma sum_inv_pow_succ_lt_one {b : ℕ} (hb : 3 ≤ b) (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 : ℚ) / ((b ^ (k + 1) : ℕ) : ℚ)) < 1 := by
  have hbq_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have hb3 : (3 : ℚ) ≤ (b : ℚ) := Nat.ofNat_le_cast.mpr hb
  have hbm1_pos : (0 : ℚ) < (b : ℚ) - 1 := by linarith
  have hpow_pos : (0 : ℚ) < ((b : ℚ)⁻¹) ^ N := pow_pos (inv_pos.mpr hbq_pos) N
  have hconv : (∑ k ∈ Finset.range N, (1 : ℚ) / ((b ^ (k + 1) : ℕ) : ℚ)) =
      ∑ k ∈ Finset.range N, ((b : ℚ)⁻¹) ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_div, Nat.cast_pow, inv_pow]
  rw [hconv]
  have hlt : ((b : ℚ) - 1) * (∑ k ∈ Finset.range N, ((b : ℚ)⁻¹) ^ (k + 1)) < (b : ℚ) - 1 := by
    rw [mul_sum_inv_pow_succ_eq (by omega) N]; linarith
  exact (mul_lt_iff_lt_one_right hbm1_pos).mp hlt

/-- **Single odd-base power obstruction**: for any integer `3 ≤ b`, no sequence `S` of congruence
classes whose moduli are pairwise distinct positive powers of `b` can form a covering system of
`ℤ`. -/
theorem not_isCoveringSystem_of_powers_of_three_le {b : ℕ} (hb : 3 ≤ b)
    {S : List CongruenceClass} (hnodup : (moduli S).Nodup)
    (hpow : ∀ c ∈ S, ∃ k : ℕ, 1 ≤ k ∧ c.modulus = b ^ k) :
    ¬ IsCoveringSystem S := by
  intro hS
  have h1 := hS.one_le_sum_inv_moduli
  set N := (moduli S).sum
  have hsum_eq : ((moduli S).map fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)).sum =
      ∑ m ∈ (moduli S).toFinset, (1 : ℚ) / (m : ℚ) := by
    rw [← sum_map_toList_eq_sum]
    exact List.Perm.sum_eq
      ((List.perm_ext_iff_of_nodup hnodup (moduli S).toFinset.nodup_toList).mpr
        (fun m ↦ by simp only [Finset.mem_toList, List.mem_toFinset]) |>.map _)
  have hsub : (moduli S).toFinset ⊆ (Finset.range N).image (fun k ↦ b ^ (k + 1)) := by
    intro m hm
    have hm_mem : m ∈ moduli S := List.mem_toFinset.mp hm
    have hm_le_N : m ≤ N := List.le_sum_of_mem hm_mem
    rw [moduli_def, List.mem_map] at hm_mem
    obtain ⟨c, hcS, rfl⟩ := hm_mem
    obtain ⟨k, hk1, hcm⟩ := hpow c hcS
    have hlt : k < b ^ k := Nat.lt_pow_self (by omega : 1 < b)
    exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel hk1, hcm]⟩
  have hinj : Set.InjOn (fun k : ℕ ↦ b ^ (k + 1)) (Finset.range N) := fun k₁ _ k₂ _ heq ↦ by
    have := Nat.pow_right_injective (by omega : 2 ≤ b) heq; omega
  have hle : (∑ m ∈ (moduli S).toFinset, (1 : ℚ) / (m : ℚ)) ≤
      ∑ k ∈ Finset.range N, (1 : ℚ) / ((b ^ (k + 1) : ℕ) : ℚ) := by
    calc (∑ m ∈ (moduli S).toFinset, (1 : ℚ) / (m : ℚ))
      _ ≤ ∑ m ∈ (Finset.range N).image (fun k ↦ b ^ (k + 1)), (1 : ℚ) / (m : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ = ∑ k ∈ Finset.range N, (1 : ℚ) / ((b ^ (k + 1) : ℕ) : ℚ) := Finset.sum_image hinj
  have hlt1 := sum_inv_pow_succ_lt_one hb N
  rw [hsum_eq] at h1
  linarith

/-- **Single odd-base power obstruction for finite covering sets**: for `3 ≤ b`, no finite covering
set `C` with `modulusCount C m ≤ 1` for all `m` can have every modulus of the form `b ^ k`
(`1 ≤ k`). -/
theorem not_isCoveringSet_of_powers_of_three_le {b : ℕ} (hb : 3 ≤ b)
    {C : Finset CongruenceClass} (hcnt : ∀ m : ℕ, modulusCount C m ≤ 1)
    (hpow : ∀ c ∈ C, ∃ k : ℕ, 1 ≤ k ∧ c.modulus = b ^ k) :
    ¬ IsCoveringSet C := fun hC ↦
  not_isCoveringSystem_of_powers_of_three_le hb
    (nodup_moduli_toList_of_modulusCount_le_one hcnt)
    (fun c hc ↦ hpow c (Finset.mem_toList.mp hc)) hC.isCoveringSystem_toList

end Obstructions

section SharpnessAndWitnesses

/-- Erdős's 1950 covering system `[0 (mod 2), 0 (mod 3), 1 (mod 4), 5 (mod 6), 7 (mod 12)]` with
pairwise distinct moduli `> 1`. -/
@[expose] def erdosDistinctCoveringSystem : List CongruenceClass :=
  [⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 12⟩]

/-- Definitional equality for `Int.CongruenceClass.erdosDistinctCoveringSystem`. -/
lemma erdosDistinctCoveringSystem_def :
    erdosDistinctCoveringSystem =
      ([⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 12⟩] : List CongruenceClass) := rfl

@[simp, grind =]
lemma length_erdosDistinctCoveringSystem : erdosDistinctCoveringSystem.length = 5 := rfl

/-- `erdosDistinctCoveringSystem` covers every residue in `Fin 12`. -/
theorem coversAllFin_erdosDistinctCoveringSystem :
    CoversAllFin erdosDistinctCoveringSystem 12 := by
  rw [coversAllFin_iff, erdosDistinctCoveringSystem_def]; decide

/-- Erdős's 1950 distinct-modulus progression is a covering system of `ℤ`. -/
theorem isCoveringSystem_erdosDistinctCoveringSystem :
    IsCoveringSystem erdosDistinctCoveringSystem := by
  rw [isCoveringSystem_iff]
  refine ⟨by rw [erdosDistinctCoveringSystem_def]; decide,
    coversAllInt_of_coversAllFin_of_dvd (M := 12) (by decide)
      (by rw [erdosDistinctCoveringSystem_def]; decide) coversAllFin_erdosDistinctCoveringSystem⟩

/-- The moduli `[2, 3, 4, 6, 12]` of `erdosDistinctCoveringSystem` are pairwise distinct. -/
theorem nodup_moduli_erdosDistinctCoveringSystem :
    (moduli erdosDistinctCoveringSystem).Nodup := by
  rw [erdosDistinctCoveringSystem_def, moduli_def]; decide

/-- Every congruence class in `erdosDistinctCoveringSystem` has modulus strictly greater than
`1`. -/
theorem one_lt_modulus_erdosDistinctCoveringSystem :
    ∀ c ∈ erdosDistinctCoveringSystem, 1 < c.modulus := by
  rw [erdosDistinctCoveringSystem_def]; decide

/-- Sharpness of oddness: `erdosDistinctCoveringSystem` covers `ℤ` with pairwise distinct moduli
`> 1`, yet is not an odd covering system because `0 (mod 2)` has even modulus. -/
theorem not_isOddCoveringSystem_erdosDistinctCoveringSystem :
    ¬ IsOddCoveringSystem erdosDistinctCoveringSystem := fun h ↦
  Nat.not_odd_iff_even.mpr even_two
    (h.2.1 ⟨0, 2⟩ (by rw [erdosDistinctCoveringSystem_def]; decide)).2

/-- Every class in `[0 (mod 1)]` has odd and squarefree modulus. -/
theorem odd_and_squarefree_modulus_zero_one :
    ∀ c ∈ ([⟨0, 1⟩] : List CongruenceClass), Odd c.modulus ∧ Squarefree c.modulus := by
  intro c hc
  obtain rfl : c = ⟨0, 1⟩ := List.mem_singleton.mp hc
  exact ⟨odd_one, squarefree_one⟩

/-- The singleton progression `[0 (mod 1)]` has pairwise distinct moduli. -/
theorem nodup_moduli_zero_one : (moduli [⟨0, 1⟩]).Nodup := by
  rw [moduli_cons, moduli_nil]; exact List.nodup_singleton 1

/-- Sharpness of `1 < c.modulus`: `[0 (mod 1)]` covers `ℤ` with odd, squarefree, pairwise distinct
moduli, yet is not an odd covering system because `1` is not strictly greater than `1`. -/
theorem not_isOddCoveringSystem_zero_one : ¬ IsOddCoveringSystem [⟨0, 1⟩] := fun h ↦
  Nat.lt_irrefl 1 (h.2.1 ⟨0, 1⟩ (List.mem_singleton_self _)).1

/-- The modulo-`3` residue triple `[0 (mod 3), 1 (mod 3), 2 (mod 3)]` is a covering system of
`ℤ`. -/
theorem isCoveringSystem_mod_three_triple :
    IsCoveringSystem [⟨0, 3⟩, ⟨1, 3⟩, ⟨2, 3⟩] := by
  rw [isCoveringSystem_iff]
  refine ⟨by decide, coversAllInt_of_coversAllFin_of_dvd (M := 3) (by decide) (by decide) ?_⟩
  rw [coversAllFin_iff]; decide

/-- Every class in `[0 (mod 3), 1 (mod 3), 2 (mod 3)]` has modulus `3 > 1`, which is odd and
squarefree. -/
theorem one_lt_odd_squarefree_mod_three_triple :
    ∀ c ∈ ([⟨0, 3⟩, ⟨1, 3⟩, ⟨2, 3⟩] : List CongruenceClass),
      1 < c.modulus ∧ Odd c.modulus ∧ Squarefree c.modulus := by
  intro c hc
  have hm : c.modulus = 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rfl
  rw [hm]
  exact ⟨by decide, ⟨1, by ring⟩, Nat.prime_three.squarefree⟩

/-- Sharpness of modulus distinctness: `[0 (mod 3), 1 (mod 3), 2 (mod 3)]` covers `ℤ` with odd,
squarefree moduli `> 1`, yet is not an odd covering system because `moduli` repeats `3`. -/
theorem not_isOddCoveringSystem_mod_three_triple :
    ¬ IsOddCoveringSystem [⟨0, 3⟩, ⟨1, 3⟩, ⟨2, 3⟩] := fun h ↦ by
  have hnod := h.2.2
  rw [moduli_def] at hnod
  exact absurd hnod (by decide)

end SharpnessAndWitnesses

end Int.CongruenceClass
