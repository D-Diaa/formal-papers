module

public import PaperLib.KnotTheory.JonesPolynomial.DegreeBounds
public import TauCeti.KnotTheory.BraidWord.SeifertMatrix.Basic
public import TauCeti.KnotTheory.Markov.Basic
public import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

import all TauCeti.KnotTheory.Markov.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Data.List.Rotate
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.GroupTheory.SpecificGroups.Braid.Word
import TauCeti.KnotTheory.BraidWord.Equivalence
import TauCeti.KnotTheory.BraidWord.FreeCancellation.SeifertMatrix
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.BraidRelation
import TauCeti.KnotTheory.Markov.Components
import TauCeti.KnotTheory.SeifertMatrix.Alexander

/-!
# Canonical Braid Seifert Matrices and Markov S-Equivalence

This module develops braid-word level usage predicates, closed-braid knot and connected-sum
operations, the homology rank identity `w.seifertLoops.card + (usedLevels w).card = w.length`,
and canonical integral Seifert matrices up to Trotter--Murasugi S-equivalence for braid isotopy
and Markov moves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Word & closed-braid API**: `KnotTheory.KrammerGenusThurston.usedLevels`,
  `KnotTheory.KrammerGenusThurston.UsesAllLevels`,
  `KnotTheory.KrammerGenusThurston.IsNegative`, `KnotTheory.KrammerGenusThurston.IsHomogeneous`,
  `KnotTheory.KrammerGenusThurston.isHomogeneous_of_isPositive`,
  `KnotTheory.KrammerGenusThurston.selfLinking`,
  `KnotTheory.KrammerGenusThurston.selfLinking_eq_of_isPositive`,
  `KnotTheory.KrammerGenusThurston.IsKnot`, `KnotTheory.KrammerGenusThurston.connectedSum`,
  `KnotTheory.KrammerGenusThurston.card_seifertLoops_add_card_usedLevels`,
  `KnotTheory.KrammerGenusThurston.isKnot_connectedSum_iff`.
- **Canonical Seifert matrix & Markov S-equivalence**:
  `KnotTheory.KrammerGenusThurston.seifertLoopsFinEquiv`,
  `KnotTheory.KrammerGenusThurston.integralSeifertMatrix`,
  `KnotTheory.KrammerGenusThurston.sEquivalent_submatrix_integralSeifertMatrix`,
  `KnotTheory.KrammerGenusThurston.exists_toBraid_eq_and_usesAllLevels`,
  `KnotTheory.KrammerGenusThurston.sEquivalent_integralSeifertMatrix_of_toBraid_eq`,
  `KnotTheory.KrammerGenusThurston.sEquivalent_integralSeifertMatrix_of_markovEquiv`.
-/

public section

namespace KnotTheory.KrammerGenusThurston

open Matrix
open TauCeti TauCeti.BraidGroup TauCeti.BraidWord TauCeti.KnotTheory TauCeti.MarkovBraid

/-! ## Section 1: Braid Words, Closed-Braid Knots, and Homology Rank -/

section WordAndKnotAPI

/-- Generator levels occurring in a braid word `w : BraidWord n`. -/
def usedLevels {n : ℕ} (w : BraidWord n) : Finset (Fin (n - 1)) :=
  (w.map Prod.fst).toFinset

theorem usedLevels_def {n : ℕ} (w : BraidWord n) :
    usedLevels w = (w.map Prod.fst).toFinset := (rfl)

@[simp]
theorem mem_usedLevels {n : ℕ} {w : BraidWord n} {i : Fin (n - 1)} :
    i ∈ usedLevels w ↔ ∃ x ∈ w, x.1 = i := by
  simp [usedLevels_def]

@[simp]
theorem usedLevels_nil (n : ℕ) : usedLevels ([] : BraidWord n) = ∅ := by
  rw [usedLevels_def]; rfl

@[simp]
theorem usedLevels_append {n : ℕ} (u v : BraidWord n) :
    usedLevels (u ++ v) = usedLevels u ∪ usedLevels v := by
  simp [usedLevels_def, List.toFinset_append]

@[simp]
theorem usedLevels_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    usedLevels (w.stabilize ε) =
      insert (Fin.last n) ((usedLevels w).image Fin.castSucc) := by
  ext i
  simp only [mem_usedLevels, BraidWord.stabilize_def, BraidWord.strandIncl_def,
    List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨x, (⟨y, hy, rfl⟩ | rfl), rfl⟩
    · exact Or.inr ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨a, ⟨y, hy, rfl⟩, rfl⟩)
    · exact ⟨(Fin.last n, ε), Or.inr rfl, rfl⟩
    · exact ⟨(y.1.castSucc, y.2), Or.inl ⟨y, hy, rfl⟩, rfl⟩

/-- Predicate that a braid word uses every generator level `i : Fin (n - 1)`. -/
def UsesAllLevels {n : ℕ} (w : BraidWord n) : Prop :=
  usedLevels w = Finset.univ

theorem usesAllLevels_def {n : ℕ} (w : BraidWord n) :
    UsesAllLevels w = (usedLevels w = Finset.univ) := (rfl)

theorem usesAllLevels_iff {n : ℕ} {w : BraidWord n} :
    UsesAllLevels w ↔ ∀ i : Fin (n - 1), ∃ x ∈ w, x.1 = i := by
  simp [usesAllLevels_def, Finset.eq_univ_iff_forall]

@[simp]
theorem usesAllLevels_stabilize {n : ℕ} (w : BraidWord (n + 1)) (ε : ℤˣ) :
    UsesAllLevels (w.stabilize ε) ↔ UsesAllLevels w := by
  rw [usesAllLevels_iff, usesAllLevels_iff]
  constructor
  · intro h i
    obtain ⟨x, hx, hxi⟩ := h i.castSucc
    rw [BraidWord.stabilize_def, BraidWord.strandIncl_def] at hx
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · exact ⟨y, hy, Fin.castSucc_injective n hxi⟩
    · exact False.elim ((Fin.castSucc_lt_last i).ne hxi.symm)
  · intro h i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · obtain ⟨y, hy, rfl⟩ := h j
      refine ⟨(y.1.castSucc, y.2), ?_, rfl⟩
      rw [BraidWord.stabilize_def, BraidWord.strandIncl_def]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · refine ⟨(Fin.last n, ε), ?_, rfl⟩
      rw [BraidWord.stabilize_def]
      simp

/-- Negativity of a braid word: every crossing has sign `-1`. -/
def IsNegative {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ x ∈ w, x.2 = -1

theorem isNegative_def {n : ℕ} (w : BraidWord n) :
    IsNegative w = ∀ x ∈ w, x.2 = -1 := (rfl)

@[simp]
theorem isNegative_iff {n : ℕ} {w : BraidWord n} :
    IsNegative w ↔ ∀ x ∈ w, x.2 = -1 := by
  rw [isNegative_def]

/-- Homogeneity of a braid word: all crossings on any given level carry the same sign. -/
def IsHomogeneous {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2

theorem isHomogeneous_def {n : ℕ} (w : BraidWord n) :
    IsHomogeneous w = ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2 := (rfl)

@[simp]
theorem isHomogeneous_iff {n : ℕ} {w : BraidWord n} :
    IsHomogeneous w ↔ ∀ x ∈ w, ∀ y ∈ w, x.1 = y.1 → x.2 = y.2 := by
  rw [isHomogeneous_def]

theorem isHomogeneous_of_isPositive {n : ℕ} {w : BraidWord n} (hw : IsPositive w) :
    IsHomogeneous w := by
  rw [BraidWord.isPositive_iff] at hw
  rw [isHomogeneous_iff]
  intro x hx y hy _
  rw [hw x hx, hw y hy]

theorem IsNegative.isHomogeneous {n : ℕ} {w : BraidWord n} (hw : IsNegative w) :
    IsHomogeneous w := by
  rw [isNegative_iff] at hw
  rw [isHomogeneous_iff]
  intro x hx y hy _
  rw [hw x hx, hw y hy]

/-- Self-linking number `writhe(w) - n` of a braid word `w : BraidWord n`. -/
noncomputable def selfLinking {n : ℕ} (w : BraidWord n) : ℤ :=
  Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) w.toBraid) - n

theorem selfLinking_def {n : ℕ} (w : BraidWord n) :
    selfLinking w =
      Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) w.toBraid) - n :=
  (rfl)

private theorem exponentSum_toBraid_eq_sum {n : ℕ} (w : BraidWord n) :
    Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) w.toBraid) =
      (w.map fun x ↦ (x.2 : ℤ)).sum := by
  rw [BraidWord.exponentSum_toBraid, toAdd_ofAdd]

theorem selfLinking_eq_of_isPositive {n : ℕ} {w : BraidWord n} (hw : IsPositive w) :
    selfLinking w = (w.length : ℤ) - n := by
  rw [BraidWord.isPositive_iff] at hw
  rw [selfLinking_def, exponentSum_toBraid_eq_sum]
  have hmap : w.map (fun x ↦ (x.2 : ℤ)) = List.replicate w.length (1 : ℤ) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hiw : i < w.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      rw [hw w[i] (List.getElem_mem hiw), Units.val_one]
  rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]

theorem IsNegative.selfLinking_eq {n : ℕ} {w : BraidWord n} (hw : IsNegative w) :
    selfLinking w = -(w.length : ℤ) - n := by
  rw [isNegative_iff] at hw
  rw [selfLinking_def, exponentSum_toBraid_eq_sum]
  have hmap : w.map (fun x ↦ (x.2 : ℤ)) = List.replicate w.length (-1 : ℤ) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hiw : i < w.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      rw [hw w[i] (List.getElem_mem hiw), Units.val_neg, Units.val_one]
  rw [hmap, List.sum_replicate, smul_neg, nsmul_eq_mul, mul_one]

theorem selfLinking_le_length_sub {n : ℕ} (w : BraidWord n) :
    selfLinking w ≤ (w.length : ℤ) - n := by
  rw [selfLinking_def, exponentSum_toBraid_eq_sum]
  have hsum : (w.map fun x ↦ (x.2 : ℤ)).sum ≤ (w.length : ℤ) := by
    induction w with
    | nil => simp
    | cons x v ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rcases Int.units_eq_one_or x.2 with hx | hx <;> rw [hx] <;> simp <;> omega
  omega

/-- Predicate that a closed `MarkovBraid` has a single link component (is a knot). -/
def IsKnot (β : MarkovBraid) : Prop :=
  β.componentCount = 1

theorem isKnot_def (β : MarkovBraid) :
    IsKnot β = (β.componentCount = 1) := (rfl)

@[simp]
theorem isKnot_iff (β : MarkovBraid) :
    IsKnot β ↔ β.componentCount = 1 := by
  rw [isKnot_def]

private theorem componentCount_eq_orbitCount (β : MarkovBraid) :
    β.componentCount = orbitCount (BraidGroup.permHom (β.predStrands + 1) β.braid) :=
  (rfl)

theorem isKnot_iff_natCard_components (β : MarkovBraid) :
    IsKnot β ↔ Nat.card β.Components = 1 := by
  rw [isKnot_iff, componentCount_eq_orbitCount, orbitCount_def]

theorem markovEquiv_isKnot_iff {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    IsKnot β ↔ IsKnot γ := by
  rw [isKnot_iff, isKnot_iff, h.componentCount_eq]

theorem isKnot_one : IsKnot ⟨0, 1⟩ := by
  rw [isKnot_iff, MarkovBraid.componentCount_one]

/-- Connected sum `β₁ # β₂` of two closed braids along their outer strand. -/
def connectedSum (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨β₁.predStrands + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid⟩

theorem connectedSum_def (β₁ β₂ : MarkovBraid) :
    connectedSum β₁ β₂ =
      ⟨β₁.predStrands + β₂.predStrands,
        BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid⟩ :=
  (rfl)

@[simp]
theorem connectedSum_mk {n m : ℕ} (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    connectedSum ⟨n, b₁⟩ ⟨m, b₂⟩ = ⟨n + m, BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂⟩ := by
  rw [connectedSum_def]

/-- Homology rank identity: `w.seifertLoops.card + (usedLevels w).card = w.length`. -/
theorem card_seifertLoops_add_card_usedLevels {n : ℕ} (w : BraidWord n) :
    w.seifertLoops.card + (usedLevels w).card = w.length := by
  let loopEmb : w.seifertLoops ↪ Fin w.length :=
    ⟨fun a ↦ ⟨a.1.1, ((w.mem_seifertLoops).mp a.2).fst_lt_length⟩,
      fun a b h ↦ Subtype.ext <|
        ((w.mem_seifertLoops).mp a.2).eq_of_fst_eq ((w.mem_seifertLoops).mp b.2) (Fin.ext_iff.mp h)⟩
  let lastPos (i : Fin (n - 1)) : ℕ :=
    Nat.findGreatest (fun j ↦ w.levelAt j = some (i : ℕ)) w.length
  have hlast_spec {i : Fin (n - 1)} (hi : i ∈ usedLevels w) :
      lastPos i < w.length ∧ w.levelAt (lastPos i) = some (i : ℕ) ∧
        ∀ k, lastPos i < k → w.levelAt k ≠ some (i : ℕ) := by
    obtain ⟨x, hx, rfl⟩ := mem_usedLevels.mp hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have htl : w.levelAt (lastPos w[k].1) = some (w[k].1 : ℕ) :=
      Nat.findGreatest_spec (P := fun j ↦ w.levelAt j = some (w[k].1 : ℕ)) hk.le
        (w.levelAt_of_lt hk)
    refine ⟨(w.levelAt_ne_none_iff).mp (by simp [htl]), htl, fun j hj hjl ↦ ?_⟩
    exact Nat.findGreatest_is_greatest hj ((w.levelAt_ne_none_iff).mp (by simp [hjl])).le hjl
  let S₁ : Finset (Fin w.length) := Finset.univ.map loopEmb
  let S₂ : Finset (Fin w.length) :=
    (usedLevels w).attach.image fun i ↦ ⟨lastPos i.1, (hlast_spec i.2).1⟩
  have hcard1 : S₁.card = w.seifertLoops.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hcard2 : S₂.card = (usedLevels w).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    have hab' : lastPos a.1 = lastPos b.1 := Fin.ext_iff.mp hab
    have ha := (hlast_spec a.2).2.1
    have hb := (hlast_spec b.2).2.1
    rw [hab'] at ha
    exact Subtype.ext (Fin.ext (Option.some_inj.mp (ha.symm.trans hb)))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ht1
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ht2
    have ha := (w.mem_seifertLoops).mp a.2
    have hspec := hlast_spec i.2
    have heq : a.1.1 = lastPos i.1 := (Fin.ext_iff.mp hi).symm
    have hl : w.levelAt a.1.2 = some (i.1 : ℕ) := by
      rw [(w.isSeifertLoop_iff.mp ha).2.2.1, heq, hspec.2.1]
    exact hspec.2.2 a.1.2 (heq ▸ ha.fst_lt_snd) hl
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    let i : Fin (n - 1) := w[t.1].1
    have hi : i ∈ usedLevels w := mem_usedLevels.mpr ⟨w[t.1], List.getElem_mem t.isLt, rfl⟩
    have hspec := hlast_spec hi
    have htle : t.1 ≤ lastPos i := by_contra fun hlt ↦
      hspec.2.2 t.1 (not_le.mp hlt) (w.levelAt_of_lt t.isLt)
    rcases eq_or_lt_of_le htle with heq | hlt
    · exact Or.inr (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, Fin.ext heq.symm⟩)
    · refine Or.inl ?_
      have hex : ∃ k, t.1 < k ∧ w.levelAt k = some (i : ℕ) := ⟨lastPos i, hlt, hspec.2.1⟩
      classical
      have hq : t.1 < Nat.find hex ∧ w.levelAt (Nat.find hex) = some (i : ℕ) :=
        Nat.find_spec hex
      have hloop : w.IsSeifertLoop (t.1, Nat.find hex) := (w.isSeifertLoop_iff).mpr
        ⟨hq.1, (w.levelAt_ne_none_iff).mp (by simp [hq.2]),
          hq.2.trans (w.levelAt_of_lt t.isLt).symm,
          fun k hk1 hk2 hkl ↦ Nat.find_min hex hk1 ⟨hk2, hkl.trans (w.levelAt_of_lt t.isLt)⟩⟩
      exact Finset.mem_map.mpr
        ⟨⟨(t.1, Nat.find hex), (w.mem_seifertLoops).mpr hloop⟩, Finset.mem_univ _, rfl⟩
  calc w.seifertLoops.card + (usedLevels w).card
      = S₁.card + S₂.card := by rw [hcard1, hcard2]
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = (Finset.univ : Finset (Fin w.length)).card := by rw [hunion]
    _ = w.length := by simp

theorem UsesAllLevels.card_seifertLoops_add {n : ℕ} {w : BraidWord (n + 1)}
    (hw : UsesAllLevels w) : w.seifertLoops.card + n = w.length := by
  have h := card_seifertLoops_add_card_usedLevels w
  have hu_eq : usedLevels w = Finset.univ := (usesAllLevels_def w) ▸ hw
  have hu : (usedLevels w).card = n := by
    rw [hu_eq, Finset.card_univ, Fintype.card_fin]
    omega
  omega

theorem UsesAllLevels.le_length {n : ℕ} {w : BraidWord (n + 1)} (hw : UsesAllLevels w) :
    n ≤ w.length := by
  have h := hw.card_seifertLoops_add
  omega

theorem UsesAllLevels.card_seifertLoops {n : ℕ} {w : BraidWord (n + 1)}
    (hw : UsesAllLevels w) : w.seifertLoops.card = w.length - n := by
  have h := hw.card_seifertLoops_add
  omega

private theorem permHom_word_preserves_le {n : ℕ} (w : BraidWord (n + 1)) (i : Fin n)
    (hi : ∀ x ∈ w, x.1 ≠ i) (x : Fin (n + 1)) :
    ((BraidGroup.permHom (n + 1) w.toBraid x : ℕ) ≤ (i : ℕ)) ↔ (x : ℕ) ≤ (i : ℕ) := by
  induction w generalizing x with
  | nil => rw [BraidWord.toBraid_nil, map_one, Equiv.Perm.one_apply]
  | cons a v ih =>
      have ha : a.1 ≠ i := hi a List.mem_cons_self
      have hv : ∀ y ∈ v, y.1 ≠ i := fun y hy ↦ hi y (List.mem_cons_of_mem a hy)
      have htrans : ∀ y : Fin (n + 1),
          ((BraidGroup.transposition a.1 y : ℕ) ≤ (i : ℕ)) ↔ (y : ℕ) ≤ (i : ℕ) := by
        intro y
        rw [BraidGroup.val_transposition_apply]
        have hai : (a.1 : ℕ) ≠ (i : ℕ) := fun h ↦ ha (Fin.ext h)
        split_ifs <;> omega
      rw [BraidWord.toBraid_cons, map_mul, map_zpow, Equiv.Perm.mul_apply]
      have hinv : (BraidGroup.transposition a.1)⁻¹ = BraidGroup.transposition a.1 :=
        inv_eq_of_mul_eq_one_left (BraidGroup.transposition_mul_self a.1)
      rcases Int.units_eq_one_or a.2 with ha2 | ha2
      · rw [ha2, Units.val_one, zpow_one, BraidGroup.permHom_sigma, htrans, ih hv]
      · rw [ha2, Units.val_neg, Units.val_one, _root_.zpow_neg, zpow_one,
          BraidGroup.permHom_sigma, hinv, htrans, ih hv]

/-- Every braid word `w : BraidWord (n + 1)` closing to a knot uses all `n` generator levels. -/
theorem UsesAllLevels.of_isKnot {n : ℕ} {w : BraidWord (n + 1)}
    (hk : IsKnot ⟨n, w.toBraid⟩) : UsesAllLevels w := by
  rw [usesAllLevels_iff]
  intro i
  by_contra hnot
  have hi : ∀ x ∈ w, x.1 ≠ i := fun x hx hxi ↦ hnot ⟨x, hx, hxi⟩
  have hinv : ∀ k : ℕ, ((BraidGroup.permHom (n + 1) w.toBraid ^ k) 0 : ℕ) ≤ (i : ℕ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, permHom_word_preserves_le w i hi]
        exact ih
  have horb : orbitCount (BraidGroup.permHom (n + 1) w.toBraid) = 1 := by
    rw [← componentCount_eq_orbitCount ⟨n, w.toBraid⟩, ← isKnot_iff]
    exact hk
  have hsc := (TauCeti.orbitCount_le_one_iff.mp horb.le) 0 (Fin.last n)
  obtain ⟨k, hkpow⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
  have hle := hinv k
  rw [hkpow] at hle
  simp only [Fin.val_last] at hle
  exact absurd hle (not_le.mpr i.isLt)

private theorem permHom_castAdd_apply {n m : ℕ} (b : BraidGroup (n + 1)) (x : Fin (n + m + 1)) :
    (BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b) x : ℕ) =
      if hx : (x : ℕ) < n + 1 then
        (BraidGroup.permHom (n + 1) b ⟨x.1, hx⟩ : ℕ)
      else (x : ℕ) := by
  induction b using BraidGroup.sigma_induction_on generalizing x with
  | sigma i =>
      rw [BraidGroup.castAdd_sigma, BraidGroup.permHom_sigma, BraidGroup.permHom_sigma]
      simp only [BraidGroup.val_transposition_apply]
      split_ifs <;> simp_all
  | one =>
      simp only [map_one, Equiv.Perm.one_apply]
      split_ifs <;> rfl
  | mul b₁ b₂ ih₁ ih₂ =>
      let z := BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b₂) x
      have h1 := ih₁ z
      have h2 := ih₂ x
      rw [map_mul, map_mul, Equiv.Perm.mul_apply]
      change (BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b₁) z : ℕ) = _
      rw [h1]
      by_cases hx : (x : ℕ) < n + 1
      · have h2' : (z : ℕ) = (BraidGroup.permHom (n + 1) b₂ ⟨x.1, hx⟩ : ℕ) := by
          dsimp only [z]; rw [h2]; split_ifs; rfl
        have hz : (z : ℕ) < n + 1 := by rw [h2']; exact Fin.isLt _
        split_ifs
        have hfin : (⟨(z : ℕ), hz⟩ : Fin (n + 1)) = BraidGroup.permHom (n + 1) b₂ ⟨x.1, hx⟩ :=
          Fin.ext h2'
        rw [hfin, map_mul, Equiv.Perm.mul_apply]
      · have h2' : (z : ℕ) = (x : ℕ) := by
          dsimp only [z]; rw [h2]; split_ifs; rfl
        have hnz : ¬ (z : ℕ) < n + 1 := by rw [h2']; exact hx
        split_ifs
        exact h2'
  | inv b ih =>
      let τ := BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b)
      let σ := BraidGroup.permHom (n + 1) b
      let z : Fin (n + m + 1) :=
        ⟨if hy : (x : ℕ) < n + 1 then (σ.symm ⟨x.1, hy⟩ : ℕ) else x.1, by split_ifs <;> omega⟩
      have hz : τ z = x := by
        ext
        rw [ih z]
        dsimp [z]
        split_ifs with hy hlt
        · have hfin : (⟨(σ.symm ⟨x.1, hy⟩ : ℕ), hlt⟩ : Fin (n + 1)) = σ.symm ⟨x.1, hy⟩ :=
            Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]
        · exact False.elim (hlt (Fin.isLt _))
        · rfl
      have hEq : τ.symm x = z := by rw [← hz, Equiv.symm_apply_apply]
      have hval := congrArg Fin.val hEq
      simpa [τ, σ, map_inv, Equiv.Perm.inv_def, z] using hval

private theorem permHom_natAdd_apply {n m : ℕ} (b : BraidGroup (m + 1)) (x : Fin (n + m + 1)) :
    (BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b) x : ℕ) =
      if hx : n ≤ (x : ℕ) then
        n + (BraidGroup.permHom (m + 1) b ⟨x.1 - n, by omega⟩ : ℕ)
      else (x : ℕ) := by
  induction b using BraidGroup.sigma_induction_on generalizing x with
  | sigma i =>
      rw [BraidGroup.natAdd_sigma, BraidGroup.permHom_sigma, BraidGroup.permHom_sigma]
      simp only [BraidGroup.val_transposition_apply]
      split_ifs <;> simp_all <;> omega
  | one =>
      simp only [map_one, Equiv.Perm.one_apply]
      split_ifs <;> omega
  | mul b₁ b₂ ih₁ ih₂ =>
      let z := BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b₂) x
      have h1 := ih₁ z
      have h2 := ih₂ x
      rw [map_mul, map_mul, Equiv.Perm.mul_apply]
      change (BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b₁) z : ℕ) = _
      rw [h1]
      by_cases hx : n ≤ (x : ℕ)
      · have h2' : (z : ℕ) = n + (BraidGroup.permHom (m + 1) b₂ ⟨x.1 - n, by omega⟩ : ℕ) := by
          dsimp only [z]; rw [h2]; split_ifs; rfl
        have hz : n ≤ (z : ℕ) := by rw [h2']; omega
        split_ifs
        have hfin : (⟨(z : ℕ) - n, by omega⟩ : Fin (m + 1)) =
            BraidGroup.permHom (m + 1) b₂ ⟨x.1 - n, by omega⟩ :=
          Fin.ext (by dsimp; rw [h2', Nat.add_sub_cancel_left])
        rw [hfin, map_mul, Equiv.Perm.mul_apply]
      · have h2' : (z : ℕ) = (x : ℕ) := by
          dsimp only [z]; rw [h2]; split_ifs; rfl
        have hnz : ¬ n ≤ (z : ℕ) := by rw [h2']; exact hx
        split_ifs
        exact h2'
  | inv b ih =>
      let τ := BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b)
      let σ := BraidGroup.permHom (m + 1) b
      let z : Fin (n + m + 1) :=
        ⟨if hy : n ≤ (x : ℕ) then n + (σ.symm ⟨x.1 - n, by omega⟩ : ℕ) else x.1,
          by split_ifs <;> omega⟩
      have hz : τ z = x := by
        ext
        rw [ih z]
        dsimp [z]
        split_ifs with hy hge
        · have hfin : (⟨n + (σ.symm ⟨x.1 - n, by omega⟩ : ℕ) - n, by omega⟩ : Fin (m + 1)) =
              σ.symm ⟨x.1 - n, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hfin, Equiv.apply_symm_apply]
          dsimp
          omega
        · exact False.elim (hge (by omega))
        · rfl
      have hEq : τ.symm x = z := by rw [← hz, Equiv.symm_apply_apply]
      have hval := congrArg Fin.val hEq
      simpa [τ, σ, map_inv, Equiv.Perm.inv_def, z] using hval

private theorem permHom_castAdd_mul_natAdd_of_lt {n m : ℕ}
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂)
        (Fin.castLE (by omega) a) =
      Fin.castLE (by omega) (BraidGroup.permHom (n + 1) b₁ a) := by
  have han : (a : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h ↦ ha (Fin.ext h))
  have hnat : BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b₂) (Fin.castLE (by omega) a) =
      Fin.castLE (by omega) a := by
    ext
    rw [permHom_natAdd_apply]
    split_ifs with h
    · exfalso; simp at h; omega
    · rfl
  ext
  rw [map_mul, Equiv.Perm.mul_apply, hnat, permHom_castAdd_apply]
  split_ifs with h
  · rfl
  · exfalso; simp at h; omega

private theorem permHom_castAdd_mul_natAdd_of_gt {n m : ℕ}
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) (b : Fin (m + 1))
    (hb : BraidGroup.permHom (m + 1) b₂ b ≠ 0) :
    BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂)
        (Fin.natAdd n b) =
      Fin.natAdd n (BraidGroup.permHom (m + 1) b₂ b) := by
  have hb0 : 0 < (BraidGroup.permHom (m + 1) b₂ b : ℕ) :=
    Nat.pos_of_ne_zero fun h ↦ hb (Fin.ext h)
  have hnat : BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b₂) (Fin.natAdd n b) =
      Fin.natAdd n (BraidGroup.permHom (m + 1) b₂ b) := by
    ext
    rw [permHom_natAdd_apply]
    split_ifs with h
    · have hfin : (⟨(Fin.natAdd n b : ℕ) - n, by omega⟩ : Fin (m + 1)) = b := by
        ext; simp [Fin.val_natAdd]
      rw [hfin]; rfl
    · exfalso; apply h; simp
  ext
  rw [map_mul, Equiv.Perm.mul_apply, hnat, permHom_castAdd_apply]
  split_ifs with h
  · exfalso; simp [Fin.val_natAdd] at h; omega
  · rfl

private theorem permHom_castAdd_mul_natAdd_of_eq_zero {n m : ℕ}
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) (b : Fin (m + 1))
    (hb : BraidGroup.permHom (m + 1) b₂ b = 0) :
    BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂)
        (Fin.natAdd n b) =
      Fin.castLE (by omega) (BraidGroup.permHom (n + 1) b₁ (Fin.last n)) := by
  have hnat : BraidGroup.permHom (n + m + 1) (BraidGroup.natAdd n b₂) (Fin.natAdd n b) =
      Fin.castLE (by omega) (Fin.last n) := by
    ext
    rw [permHom_natAdd_apply]
    split_ifs with h
    · have hfin : (⟨(Fin.natAdd n b : ℕ) - n, by omega⟩ : Fin (m + 1)) = b := by
        ext; simp [Fin.val_natAdd]
      rw [hfin, hb]; simp
    · exfalso; apply h; simp
  ext
  rw [map_mul, Equiv.Perm.mul_apply, hnat, permHom_castAdd_apply]
  split_ifs with h
  · rfl
  · exfalso; apply h; simp

/-- Connected sum of two closed braids is a knot if and only if both summands are knots. -/
theorem isKnot_connectedSum_iff (β₁ β₂ : MarkovBraid) :
    IsKnot (connectedSum β₁ β₂) ↔ IsKnot β₁ ∧ IsKnot β₂ := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  rw [connectedSum_mk, isKnot_iff, isKnot_iff, isKnot_iff, componentCount_eq_orbitCount,
    componentCount_eq_orbitCount, componentCount_eq_orbitCount]
  dsimp only
  let σ₁ := BraidGroup.permHom (n + 1) b₁
  let σ₂ := BraidGroup.permHom (m + 1) b₂
  let τ := BraidGroup.permHom (n + m + 1) (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂)
  constructor
  · intro hτ
    have hτsc : ∀ x y : Fin (n + m + 1), τ.SameCycle x y :=
      TauCeti.orbitCount_le_one_iff.mp hτ.le
    constructor
    · refine le_antisymm ?_ (Equiv.Perm.orbitCount_pos σ₁)
      rw [TauCeti.orbitCount_le_one_iff]
      intro a₁ a₂
      have htolast : ∀ a : Fin (n + 1), σ₁.SameCycle a (Fin.last n) := by
        intro a
        by_contra hnot
        have hstep : ∀ u : Fin (n + 1), σ₁.SameCycle a u →
            ∃ v : Fin (n + 1), σ₁.SameCycle a v ∧
              τ (Fin.castLE (by omega) u) = Fin.castLE (by omega) v := by
          intro u hu
          have hne : u ≠ Fin.last n := fun h ↦ hnot (h ▸ hu)
          exact ⟨σ₁ u, hu.trans ⟨1, by simp⟩,
            permHom_castAdd_mul_natAdd_of_lt b₁ b₂ u hne⟩
        have hpow : ∀ k : ℕ, ∃ v : Fin (n + 1), σ₁.SameCycle a v ∧
            (τ ^ k) (Fin.castLE (by omega) a) = Fin.castLE (by omega) v := by
          intro k
          induction k with
          | zero => exact ⟨a, .rfl, rfl⟩
          | succ k ih =>
              obtain ⟨v, hv, hvk⟩ := ih
              obtain ⟨w, hw, hvw⟩ := hstep v hv
              exact ⟨w, hw, by rw [pow_succ', Equiv.Perm.mul_apply, hvk, hvw]⟩
        obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
          (hτsc (Fin.castLE (by omega) a) (Fin.castLE (by omega) (Fin.last n)))
        obtain ⟨v, hv, hvk⟩ := hpow k
        rw [hk] at hvk
        have hvlast : v = Fin.last n := Fin.ext (congrArg Fin.val hvk).symm
        exact hnot (hvlast ▸ hv)
      exact (htolast a₁).trans (htolast a₂).symm
    · refine le_antisymm ?_ (Equiv.Perm.orbitCount_pos σ₂)
      rw [TauCeti.orbitCount_le_one_iff]
      intro c₁ c₂
      have htozero : ∀ c : Fin (m + 1), σ₂.SameCycle c 0 := by
        intro c
        by_contra hnot
        have hpow : ∀ k : ℕ, ∃ v : Fin (m + 1), σ₂.SameCycle c v ∧
            (τ ^ k) (Fin.natAdd n c) = Fin.natAdd n v := by
          intro k
          induction k with
          | zero => exact ⟨c, .rfl, rfl⟩
          | succ k ih =>
              obtain ⟨v, hv, hvk⟩ := ih
              have hne : σ₂ v ≠ 0 := fun h ↦ hnot (hv.trans (h ▸ ⟨1, by simp⟩))
              exact ⟨σ₂ v, hv.trans ⟨1, by simp⟩,
                by rw [pow_succ', Equiv.Perm.mul_apply, hvk,
                  permHom_castAdd_mul_natAdd_of_gt b₁ b₂ v hne]⟩
        obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
          (hτsc (Fin.natAdd n c) (Fin.natAdd n (0 : Fin (m + 1))))
        obtain ⟨v, hv, hvk⟩ := hpow k
        rw [hk] at hvk
        have hv0 : v = 0 := Fin.natAdd_injective (m + 1) n hvk.symm
        exact hnot (hv0 ▸ hv)
      exact (htozero c₁).trans (htozero c₂).symm
  · rintro ⟨hσ₁, hσ₂⟩
    refine le_antisymm ?_ (Equiv.Perm.orbitCount_pos τ)
    rw [TauCeti.orbitCount_le_one_iff]
    have h1 : ∀ a₁ a₂ : Fin (n + 1), σ₁.SameCycle a₁ a₂ :=
      TauCeti.orbitCount_le_one_iff.mp hσ₁.le
    have h2 : ∀ c₁ c₂ : Fin (m + 1), σ₂.SameCycle c₁ c₂ :=
      TauCeti.orbitCount_le_one_iff.mp hσ₂.le
    have hstep_last : τ.SameCycle (Fin.castLE (by omega) (Fin.last n))
        (Fin.castLE (by omega) (σ₁ (Fin.last n))) := by
      have hex : ∃ k : ℕ, 0 < k ∧ (σ₂ ^ k) 0 = 0 :=
        ⟨orderOf σ₂, orderOf_pos σ₂, pow_orderOf_eq_one σ₂ ▸ rfl⟩
      classical
      let r := Nat.find hex
      have hr : 0 < r ∧ (σ₂ ^ r) 0 = 0 := Nat.find_spec hex
      have hmin : ∀ t < r, 0 < t → (σ₂ ^ t) 0 ≠ 0 := fun t ht ht0 hEq ↦
        Nat.find_min hex ht ⟨ht0, hEq⟩
      have hstay : ∀ t < r,
          (τ ^ t) (Fin.natAdd n (0 : Fin (m + 1))) = Fin.natAdd n ((σ₂ ^ t) 0) := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
            have ht_lt : t < r := Nat.lt_of_succ_lt ht
            have hne : σ₂ ((σ₂ ^ t) 0) ≠ 0 := by
              rw [← Equiv.Perm.mul_apply, ← pow_succ']
              exact hmin (t + 1) ht (Nat.succ_pos t)
            rw [pow_succ', Equiv.Perm.mul_apply, ih ht_lt,
              permHom_castAdd_mul_natAdd_of_gt b₁ b₂ _ hne, pow_succ']
            rfl
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.1.ne'
      have hback : (τ ^ r) (Fin.natAdd n (0 : Fin (m + 1))) =
          Fin.castLE (by omega) (σ₁ (Fin.last n)) := by
        rw [hr', pow_succ', Equiv.Perm.mul_apply, hstay r' (by omega),
          permHom_castAdd_mul_natAdd_of_eq_zero]
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show r' + 1 = r from hr'.symm]
        exact hr.2
      have hnat0 : Fin.natAdd n (0 : Fin (m + 1)) = Fin.castLE (by omega) (Fin.last n) := by
        ext; simp
      rw [hnat0] at hback
      exact hback ▸ ⟨r, by simp⟩
    have hcast_sc : ∀ a : Fin (n + 1),
        τ.SameCycle (Fin.castLE (by omega) a) (Fin.castLE (by omega) (σ₁ a)) := by
      intro a
      by_cases ha : a = Fin.last n
      · subst ha; exact hstep_last
      · dsimp only [τ, σ₁]
        rw [← permHom_castAdd_mul_natAdd_of_lt b₁ b₂ a ha]
        exact ⟨1, by simp⟩
    have hcast_all : ∀ a₁ a₂ : Fin (n + 1),
        τ.SameCycle (Fin.castLE (by omega) a₁) (Fin.castLE (by omega) a₂) := by
      intro a₁ a₂
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (h1 a₁ a₂)
      rw [← hk]
      clear hk
      induction k with
      | zero => exact .rfl
      | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih.trans (hcast_sc ((σ₁ ^ k) a₁))
    have hreach : ∀ x : Fin (n + m + 1),
        ∃ a : Fin (n + 1), τ.SameCycle x (Fin.castLE (by omega) a) := by
      intro x
      by_cases hx : (x : ℕ) ≤ n
      · have hxeq : Fin.castLE (by omega) (⟨x.1, by omega⟩ : Fin (n + 1)) = x := Fin.ext rfl
        exact ⟨⟨x.1, by omega⟩, by rw [hxeq]⟩
      · let c : Fin (m + 1) := ⟨x.1 - n, by omega⟩
        have hxc : x = Fin.natAdd n c := by ext; simp [c]; omega
        have hex : ∃ k : ℕ, (σ₂ ^ k) c = 0 := by
          obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (h2 c 0)
          exact ⟨k, hk⟩
        classical
        let t := Nat.find hex
        have ht : (σ₂ ^ t) c = 0 := Nat.find_spec hex
        have ht0 : 0 < t := by
          by_contra hle
          have ht_zero : t = 0 := by omega
          rw [ht_zero, pow_zero] at ht
          have : (c : ℕ) = 0 := congrArg Fin.val ht
          simp [c] at this
          omega
        obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
        have hstay : ∀ s ≤ t', (τ ^ s) (Fin.natAdd n c) = Fin.natAdd n ((σ₂ ^ s) c) := by
          intro s hs
          induction s with
          | zero => rfl
          | succ s ih =>
              have hne : σ₂ ((σ₂ ^ s) c) ≠ 0 := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ']
                exact Nat.find_min hex (by omega)
              rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hs),
                permHom_castAdd_mul_natAdd_of_gt b₁ b₂ _ hne, pow_succ']
              rfl
        have hland : (τ ^ t) (Fin.natAdd n c) =
            Fin.castLE (by omega) (σ₁ (Fin.last n)) := by
          rw [ht', pow_succ', Equiv.Perm.mul_apply, hstay t' le_rfl,
            permHom_castAdd_mul_natAdd_of_eq_zero]
          rw [← Equiv.Perm.mul_apply, ← pow_succ', show t' + 1 = t from ht'.symm]
          exact ht
        rw [hxc]
        exact ⟨σ₁ (Fin.last n), hland ▸ ⟨t, by simp⟩⟩
    intro x y
    obtain ⟨ax, hax⟩ := hreach x
    obtain ⟨ay, hay⟩ := hreach y
    exact hax.trans ((hcast_all ax ay).trans hay.symm)

end WordAndKnotAPI

/-! ## Section 2: Canonical Integral Seifert Matrices and Markov S-Equivalence -/

section SeifertEquivalenceBridge

/-- Canonical lexicographic `Fin`-indexing of `w.seifertLoops`. -/
noncomputable def seifertLoopsFinEquiv {n : ℕ} (w : BraidWord n) :
    Fin w.seifertLoops.card ≃ w.seifertLoops :=
  ((w.seifertLoops.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)).toEquiv.trans
    (toLex.subtypeEquiv fun _ ↦ by simp).symm

theorem seifertLoopsFinEquiv_def {n : ℕ} (w : BraidWord n) :
    seifertLoopsFinEquiv w =
      ((w.seifertLoops.map toLex.toEmbedding).orderIsoOfFin (Finset.card_map _)).toEquiv.trans
        (toLex.subtypeEquiv fun _ ↦ by simp).symm := (rfl)

/-- Canonical integral square Seifert matrix `⟨w.seifertLoops.card, Ṽ(w)⟩` of
`w : BraidWord n`. -/
noncomputable def integralSeifertMatrix {n : ℕ} (w : BraidWord n) : IntegralSquareMatrix :=
  ⟨w.seifertLoops.card, w.seifertMatrix.submatrix (seifertLoopsFinEquiv w) (seifertLoopsFinEquiv w)⟩

theorem integralSeifertMatrix_def {n : ℕ} (w : BraidWord n) :
    integralSeifertMatrix w =
      ⟨w.seifertLoops.card,
        w.seifertMatrix.submatrix (seifertLoopsFinEquiv w) (seifertLoopsFinEquiv w)⟩ :=
  (rfl)

@[simp]
theorem fst_integralSeifertMatrix {n : ℕ} (w : BraidWord n) :
    (integralSeifertMatrix w).1 = w.seifertLoops.card := by
  rw [integralSeifertMatrix_def]

private theorem sEquivalent_submatrix_perm {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) :
    IntegralSquareMatrix.SEquivalent ⟨n, V.submatrix σ σ⟩ ⟨n, V⟩ := by
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hPPt : P * Pᵀ = 1 := by
    ext i k
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (σ k)]
    · simp [σ.injective.eq_iff]
    · intro j _ hjk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk
    · intro hk
      exact absurd (Finset.mem_univ (σ k)) hk
  have hP : IsUnit P.det :=
    IsUnit.of_mul_eq_one Pᵀ.det (by rw [← Matrix.det_mul, hPPt, Matrix.det_one])
  have hPV : P * V * Pᵀ = V.submatrix σ σ := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.submatrix_apply]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [← hPV]
  exact (IntegralSquareMatrix.sEquivalent_congr V P hP).symm

theorem sEquivalent_submatrix_integralSeifertMatrix {n N : ℕ} (w : BraidWord n)
    (e : Fin N ≃ w.seifertLoops) :
    IntegralSquareMatrix.SEquivalent ⟨N, w.seifertMatrix.submatrix e e⟩
      (integralSeifertMatrix w) := by
  have hN : N = w.seifertLoops.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e
  subst hN
  let σ : Equiv.Perm (Fin w.seifertLoops.card) := e.trans (seifertLoopsFinEquiv w).symm
  have hsub : w.seifertMatrix.submatrix e e =
      (w.seifertMatrix.submatrix (seifertLoopsFinEquiv w)
        (seifertLoopsFinEquiv w)).submatrix σ σ := by
    ext a b
    simp [σ]
  rw [integralSeifertMatrix_def, hsub]
  exact sEquivalent_submatrix_perm _ σ

private theorem submatrix_mul_mul_transpose_equiv {α β R : Type*} [CommRing R]
    [Fintype α] [Fintype β] (M P : Matrix α α R) (e : β ≃ α) :
    (P * M * Pᵀ).submatrix e e =
      P.submatrix e e * M.submatrix e e * (P.submatrix e e)ᵀ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  congr 1
  exact (e.sum_comp _).symm

private theorem sEquivalent_integralSeifertMatrix_of_congr {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m}
    (ι : w'.seifertLoops ≃ w.seifertLoops) (P : Matrix w.seifertLoops w.seifertLoops ℤ)
    (hP : IsUnit P.det) (hW : w'.seifertMatrix = (P * w.seifertMatrix * Pᵀ).submatrix ι ι) :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix w') (integralSeifertMatrix w) := by
  let V₀ := w.seifertMatrix.submatrix (seifertLoopsFinEquiv w) (seifertLoopsFinEquiv w)
  have hcard : w'.seifertLoops.card = w.seifertLoops.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ι
  let e' : Fin w.seifertLoops.card ≃ w'.seifertLoops :=
    (finCongr hcard.symm).trans (seifertLoopsFinEquiv w')
  let Q := P.submatrix (seifertLoopsFinEquiv w) (seifertLoopsFinEquiv w)
  have hQ : IsUnit Q.det := by
    simpa only [Q, Matrix.det_submatrix_equiv_self] using hP
  let σ : Equiv.Perm (Fin w.seifertLoops.card) := e'.trans (ι.trans (seifertLoopsFinEquiv w).symm)
  have hsub : w'.seifertMatrix.submatrix e' e' = (Q * V₀ * Qᵀ).submatrix σ σ := by
    have hmul := submatrix_mul_mul_transpose_equiv w.seifertMatrix P (seifertLoopsFinEquiv w)
    dsimp only [Q, V₀]
    rw [← hmul]
    ext a b
    simp [hW, σ]
  refine (sEquivalent_submatrix_integralSeifertMatrix w' e').symm.trans ?_
  rw [integralSeifertMatrix_def, hsub]
  exact (sEquivalent_submatrix_perm _ σ).trans
    (IntegralSquareMatrix.sEquivalent_congr V₀ Q hQ).symm

private theorem sEquivalent_integralSeifertMatrix_of_congr_submatrix {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m} (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P M : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ)
    (MFin : Matrix (Fin (w.seifertLoops.card + 2)) (Fin (w.seifertLoops.card + 2)) ℤ)
    (hP : IsUnit P.det) (hPV : P * w'.seifertMatrix.submatrix ι ι * Pᵀ = M)
    (hM : M.submatrix
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (seifertLoopsFinEquiv w) (Equiv.refl (Fin 2))))
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (seifertLoopsFinEquiv w) (Equiv.refl (Fin 2)))) = MFin)
    (hmove : IntegralSquareMatrix.SEquivalent
      (integralSeifertMatrix w) ⟨w.seifertLoops.card + 2, MFin⟩) :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix w') (integralSeifertMatrix w) := by
  let f : Fin (w.seifertLoops.card + 2) ≃ w.seifertLoops ⊕ Fin 2 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (seifertLoopsFinEquiv w) (Equiv.refl (Fin 2)))
  let Q := P.submatrix f f
  have hQ : IsUnit Q.det := by simpa only [Q, Matrix.det_submatrix_equiv_self] using hP
  have hcongr : Q * w'.seifertMatrix.submatrix (f.trans ι) (f.trans ι) * Qᵀ = MFin := by
    have hcomp : (w'.seifertMatrix.submatrix ι ι).submatrix f f =
        w'.seifertMatrix.submatrix (f.trans ι) (f.trans ι) := by ext a b; rfl
    rw [← hcomp, ← submatrix_mul_mul_transpose_equiv _ P f, hPV, hM]
  refine (sEquivalent_submatrix_integralSeifertMatrix w' (f.trans ι)).symm.trans ?_
  have hstep1 := IntegralSquareMatrix.sEquivalent_congr
    (w'.seifertMatrix.submatrix (f.trans ι) (f.trans ι)) Q hQ
  rw [hcongr] at hstep1
  exact hstep1.trans hmove.symm

private theorem sEquivalent_integralSeifertMatrix_of_enlargeRow {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m} (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ) (η : w.seifertLoops → ℤ)
    (hP : IsUnit P.det)
    (hPV : P * w'.seifertMatrix.submatrix ι ι * Pᵀ = enlargeRow w.seifertMatrix η) :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix w') (integralSeifertMatrix w) :=
  sEquivalent_integralSeifertMatrix_of_congr_submatrix ι P _
    (enlargeRowFin (w.seifertMatrix.submatrix (seifertLoopsFinEquiv w) (seifertLoopsFinEquiv w))
      (η ∘ seifertLoopsFinEquiv w)) hP hPV
    (by
      rw [enlargeRowFin_def]
      ext a b
      simp only [Matrix.submatrix_apply, Equiv.trans_apply]
      rcases finSumFinEquiv.symm a with a' | a' <;>
        rcases finSumFinEquiv.symm b with b' | b' <;>
        (try fin_cases a') <;> (try fin_cases b') <;> simp)
    (by rw [integralSeifertMatrix_def]; exact IntegralSquareMatrix.sEquivalent_enlargeRow _ _)

private theorem sEquivalent_integralSeifertMatrix_of_enlargeColumn {n m : ℕ}
    {w : BraidWord n} {w' : BraidWord m} (ι : w.seifertLoops ⊕ Fin 2 ≃ w'.seifertLoops)
    (P : Matrix (w.seifertLoops ⊕ Fin 2) (w.seifertLoops ⊕ Fin 2) ℤ) (ξ : w.seifertLoops → ℤ)
    (hP : IsUnit P.det)
    (hPV : P * w'.seifertMatrix.submatrix ι ι * Pᵀ = enlargeColumn w.seifertMatrix ξ) :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix w') (integralSeifertMatrix w) :=
  sEquivalent_integralSeifertMatrix_of_congr_submatrix ι P _
    (enlargeColumnFin (w.seifertMatrix.submatrix (seifertLoopsFinEquiv w) (seifertLoopsFinEquiv w))
      (ξ ∘ seifertLoopsFinEquiv w)) hP hPV
    (by
      rw [enlargeColumnFin_def]
      ext a b
      simp only [Matrix.submatrix_apply, Equiv.trans_apply]
      rcases finSumFinEquiv.symm a with a' | a' <;>
        rcases finSumFinEquiv.symm b with b' | b' <;>
        (try fin_cases a') <;> (try fin_cases b') <;> simp)
    (by rw [integralSeifertMatrix_def]; exact IntegralSquareMatrix.sEquivalent_enlargeColumn _ _)

private def levelPad (n : ℕ) : BraidWord n :=
  (List.finRange (n - 1)).flatMap fun i ↦ [(i, 1), (i, -1)]

private theorem toBraid_levelPad (n : ℕ) : (levelPad n).toBraid = 1 := by
  have haux : ∀ l : List (Fin (n - 1)),
      toBraid (l.flatMap fun i ↦ ([(i, 1), (i, -1)] : BraidWord n)) = 1 := by
    intro l
    induction l with
    | nil => rw [List.flatMap_nil, BraidWord.toBraid_nil]
    | cons i l ih =>
        rw [List.flatMap_cons, BraidWord.toBraid_append, ih, mul_one,
          BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_nil, mul_one]
        simp
  exact haux (List.finRange (n - 1))

private theorem usedLevels_levelPad (n : ℕ) : usedLevels (levelPad n) = Finset.univ := by
  ext i
  simp only [mem_usedLevels, Finset.mem_univ, iff_true]
  exact ⟨(i, 1), List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩, rfl⟩

private theorem usesAllLevels_append_levelPad {n : ℕ} (z : BraidWord n) :
    UsesAllLevels (z ++ levelPad n) := by
  rw [usesAllLevels_def, usedLevels_append, usedLevels_levelPad]
  simp

private theorem sEquivalent_integralSeifertMatrix_insert_of_mem {n : ℕ}
    (u v : BraidWord n) {i : Fin (n - 1)} (ε : ℤˣ) (hi : i ∈ usedLevels (u ++ v)) :
    IntegralSquareMatrix.SEquivalent
      (integralSeifertMatrix (u ++ (i, ε) :: (i, -ε) :: v))
      (integralSeifertMatrix (u ++ v)) := by
  have hex : ∃ x ∈ u ++ v, x.1 = i := mem_usedLevels.mp hi
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨ι, P, η, hP, hPV⟩ := exists_seifertMatrix_insert_congr_enlargeRow u v i hex
    exact sEquivalent_integralSeifertMatrix_of_enlargeRow ι P η hP hPV
  · obtain ⟨ι, P, ξ, hP, hPV⟩ := exists_seifertMatrix_insert_congr_enlargeColumn u v i hex
    simpa only [neg_neg] using sEquivalent_integralSeifertMatrix_of_enlargeColumn ι P ξ hP hPV

private theorem sEquivalent_integralSeifertMatrix_append_levelPad {n : ℕ}
    {z : BraidWord n} (hz : UsesAllLevels z) :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix (z ++ levelPad n))
      (integralSeifertMatrix z) := by
  have haux : ∀ (l : List (Fin (n - 1))) (u : BraidWord n), UsesAllLevels u →
      IntegralSquareMatrix.SEquivalent
        (integralSeifertMatrix (u ++ l.flatMap fun i ↦ ([(i, 1), (i, -1)] : BraidWord n)))
        (integralSeifertMatrix u) := by
    intro l
    induction l with
    | nil =>
        intro u _
        simp only [List.flatMap_nil, List.append_nil]
        exact IntegralSquareMatrix.SEquivalent.refl _
    | cons i l ih =>
        intro u hu
        have hu_eq : usedLevels u = Finset.univ := (usesAllLevels_def u) ▸ hu
        have hu' : UsesAllLevels (u ++ [(i, 1), (i, -1)]) := by
          rw [usesAllLevels_def, usedLevels_append, hu_eq]; simp
        have hstep : IntegralSquareMatrix.SEquivalent
            (integralSeifertMatrix (u ++ [(i, 1), (i, -1)]))
            (integralSeifertMatrix u) := by
          simpa only [List.append_nil] using
            sEquivalent_integralSeifertMatrix_insert_of_mem u [] 1
              (by rw [List.append_nil, hu_eq]; exact Finset.mem_univ i)
        simpa only [List.flatMap_cons, List.append_assoc] using (ih _ hu').trans hstep
  exact haux (List.finRange (n - 1)) z hz

private theorem sEquivalent_integralSeifertMatrix_rotate {n : ℕ} (w : BraidWord n) (k : ℕ) :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix (n := n) (w.rotate k))
      (integralSeifertMatrix w) := by
  induction k with
  | zero => rw [List.rotate_zero]
  | succ k ih =>
      rw [← List.rotate_rotate]
      rcases h : w.rotate k with _ | ⟨x, v⟩
      · rw [h] at ih
        simpa only [List.rotate_nil] using ih
      · rw [h] at ih
        rw [List.rotate_cons_succ, List.rotate_zero]
        obtain ⟨ι, P, hP, hW⟩ := exists_seifertMatrix_append_singleton x v
        exact (sEquivalent_integralSeifertMatrix_of_congr ι P hP hW).trans ih

theorem exists_toBraid_eq_and_usesAllLevels {n : ℕ} (b : BraidGroup n) :
    ∃ w : BraidWord n, w.toBraid = b ∧ UsesAllLevels w := by
  obtain ⟨u, rfl⟩ := BraidWord.toBraid_surjective b
  exact ⟨u ++ levelPad n, by rw [BraidWord.toBraid_append, toBraid_levelPad, mul_one],
    usesAllLevels_append_levelPad u⟩

/-- All-level braid words representing the same braid have `S`-equivalent Seifert matrices. -/
theorem sEquivalent_integralSeifertMatrix_of_toBraid_eq {n : ℕ} {w w' : BraidWord n}
    (hb : w.toBraid = w'.toBraid) (hw : UsesAllLevels w) (hw' : UsesAllLevels w') :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix w) (integralSeifertMatrix w') := by
  have hwe : WordEquiv w w' := toBraid_eq_iff_wordEquiv.mp hb
  have hartin {u v : BraidWord n} (hs : ArtinStep u v) :
      IntegralSquareMatrix.SEquivalent (integralSeifertMatrix (u ++ levelPad n))
        (integralSeifertMatrix (v ++ levelPad n)) := by
    have hs' : ArtinStep (u ++ levelPad n) (v ++ levelPad n) := by
      cases hs with
      | commute a b h =>
          rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
            List.cons_append, List.cons_append]
          exact ArtinStep.commute a (b ++ levelPad n) h
      | braid a b ε hij =>
          rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append,
            List.cons_append, List.cons_append, List.cons_append, List.cons_append]
          exact ArtinStep.braid a (b ++ levelPad n) ε hij
    obtain ⟨ι, P, hP, hW⟩ := exists_seifertMatrix_of_artinStep hs'
    exact (sEquivalent_integralSeifertMatrix_of_congr ι P hP hW).symm
  have hcancel {u v : BraidWord n} (hs : FreeCancelStep u v) :
      IntegralSquareMatrix.SEquivalent (integralSeifertMatrix (u ++ levelPad n))
        (integralSeifertMatrix (v ++ levelPad n)) := by
    cases hs with
    | insert a b i ε =>
        have hi : i ∈ usedLevels (a ++ (b ++ levelPad n)) := by
          have hu := usesAllLevels_append_levelPad (a ++ b)
          rw [usesAllLevels_def] at hu
          rw [← List.append_assoc, hu]
          exact Finset.mem_univ i
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          (sEquivalent_integralSeifertMatrix_insert_of_mem a (b ++ levelPad n) ε hi).symm
    | delete a b i ε =>
        have hi : i ∈ usedLevels (a ++ (b ++ levelPad n)) := by
          have hv := usesAllLevels_append_levelPad (a ++ b)
          rw [usesAllLevels_def] at hv
          rw [← List.append_assoc, hv]
          exact Finset.mem_univ i
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          sEquivalent_integralSeifertMatrix_insert_of_mem a (b ++ levelPad n) ε hi
  have hpad : IntegralSquareMatrix.SEquivalent
      (integralSeifertMatrix (w ++ levelPad n)) (integralSeifertMatrix (w' ++ levelPad n)) :=
    hwe.induction hartin hcancel
      (fun u ↦ IntegralSquareMatrix.SEquivalent.refl _)
      (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
  exact (sEquivalent_integralSeifertMatrix_append_levelPad hw).symm.trans
    (hpad.trans (sEquivalent_integralSeifertMatrix_append_levelPad hw'))

/-- Markov-equivalent all-level braid words have `S`-equivalent canonical Seifert matrices. -/
theorem sEquivalent_integralSeifertMatrix_of_markovEquiv {n m : ℕ}
    {w : BraidWord (n + 1)} {w' : BraidWord (m + 1)}
    (h : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩)
    (hw : UsesAllLevels w) (hw' : UsesAllLevels w') :
    IntegralSquareMatrix.SEquivalent (integralSeifertMatrix w) (integralSeifertMatrix w') := by
  have hmove : ∀ {β γ : MarkovBraid}, IsMarkovMove β γ →
      ∀ (u : BraidWord (β.predStrands + 1)) (v : BraidWord (γ.predStrands + 1)),
        u.toBraid = β.braid → v.toBraid = γ.braid →
        UsesAllLevels u → UsesAllLevels v →
        IntegralSquareMatrix.SEquivalent (integralSeifertMatrix u) (integralSeifertMatrix v) := by
    intro β γ hm
    cases hm with
    | @conj k b c =>
        intro u v hb hc hu hv
        dsimp only at u v hb hc
        obtain ⟨z, rfl⟩ := BraidWord.toBraid_surjective c
        let zInv : BraidWord (k + 1) := z.reverse.map fun x ↦ (x.1, -x.2)
        have hzInv : zInv.toBraid = z.toBraid⁻¹ := BraidWord.toBraid_reverse_map_neg z
        have hv_eq : usedLevels v = Finset.univ := (usesAllLevels_def v) ▸ hv
        have hall1 : UsesAllLevels (z ++ (v ++ zInv)) := by
          rw [usesAllLevels_def, usedLevels_append, usedLevels_append, hv_eq]; simp
        have hall2 : UsesAllLevels (v ++ zInv ++ z) := by
          rw [usesAllLevels_def, usedLevels_append, usedLevels_append, hv_eq]; simp
        have hconj : u.toBraid = (z ++ (v ++ zInv)).toBraid := by
          rw [hb, ← hc, BraidWord.toBraid_append, BraidWord.toBraid_append, hzInv, mul_assoc]
        have hrot : IntegralSquareMatrix.SEquivalent
            (integralSeifertMatrix (v ++ zInv ++ z))
            (integralSeifertMatrix (z ++ (v ++ zInv))) := by
          have hr := sEquivalent_integralSeifertMatrix_rotate (z ++ (v ++ zInv)) z.length
          rw [List.rotate_append_length_eq, ← List.append_assoc] at hr
          simpa only [List.append_assoc] using hr
        have hcancel : (v ++ zInv ++ z).toBraid = v.toBraid := by
          rw [BraidWord.toBraid_append, BraidWord.toBraid_append, hzInv, mul_assoc,
            inv_mul_cancel, mul_one]
        exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq hconj hu hall1).trans
          (hrot.symm.trans (sEquivalent_integralSeifertMatrix_of_toBraid_eq hcancel hall2 hv))
    | @stabilize k b =>
        intro u v hb hc hu hv
        dsimp only at u v hb hc
        have hall : UsesAllLevels (v.stabilize 1) := (usesAllLevels_stabilize v 1).mpr hv
        have hbr : u.toBraid = (v.stabilize 1).toBraid := by
          rw [hb, ← hc, BraidWord.toBraid_stabilize, Units.val_one, zpow_one]
        obtain ⟨ι, hW⟩ := exists_seifertMatrix_stabilize v 1
        exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq hbr hu hall).trans
          (sEquivalent_integralSeifertMatrix_of_congr ι 1 (by simp) (by simpa using hW))
    | @stabilizeInv k b =>
        intro u v hb hc hu hv
        dsimp only at u v hb hc
        have hall : UsesAllLevels (v.stabilize (-1)) := (usesAllLevels_stabilize v (-1)).mpr hv
        have hbr : u.toBraid = (v.stabilize (-1)).toBraid := by
          rw [hb, ← hc, BraidWord.toBraid_stabilize, Units.val_neg, Units.val_one, _root_.zpow_neg,
            zpow_one]
        obtain ⟨ι, hW⟩ := exists_seifertMatrix_stabilize v (-1)
        exact (sEquivalent_integralSeifertMatrix_of_toBraid_eq hbr hu hall).trans
          (sEquivalent_integralSeifertMatrix_of_congr ι 1 (by simp) (by simpa using hW))
  have hgen : ∀ {β γ : MarkovBraid}, MarkovEquiv β γ →
      ∀ (u : BraidWord (β.predStrands + 1)) (v : BraidWord (γ.predStrands + 1)),
        u.toBraid = β.braid → v.toBraid = γ.braid → UsesAllLevels u → UsesAllLevels v →
        IntegralSquareMatrix.SEquivalent (integralSeifertMatrix u) (integralSeifertMatrix v) := by
    intro β γ hM
    refine hM.induction
      (motive := fun α δ ↦
        ∀ (u : BraidWord (α.predStrands + 1)) (v : BraidWord (δ.predStrands + 1)),
          u.toBraid = α.braid → v.toBraid = δ.braid → UsesAllLevels u → UsesAllLevels v →
          IntegralSquareMatrix.SEquivalent (integralSeifertMatrix u) (integralSeifertMatrix v))
      (fun hm u v hu hv h1 h2 ↦ hmove hm u v hu hv h1 h2)
      (fun _ u v hu hv h1 h2 ↦ sEquivalent_integralSeifertMatrix_of_toBraid_eq (hu.trans hv.symm)
        h1 h2)
      (fun _ ih u v hu hv h1 h2 ↦ (ih v u hv hu h2 h1).symm)
      (fun {_ γ _} _ _ ih₁ ih₂ u v hu hv h1 h2 ↦ by
        obtain ⟨m, hmb, hm_all⟩ := exists_toBraid_eq_and_usesAllLevels γ.braid
        exact (ih₁ u m hu hmb h1 hm_all).trans (ih₂ m v hmb hv hm_all h2))
  exact hgen h w w' rfl rfl hw hw'

end SeifertEquivalenceBridge

end KnotTheory.KrammerGenusThurston
