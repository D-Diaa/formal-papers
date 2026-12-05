module

public import PaperLib.Combinatorics.PermutationPattern.Defs

/-!
# Small Permutation Patterns and Equivalence-Level Avoidance

Canonical length-3 and length-4 permutation patterns (`perm132`, `perm213`, `perm231`, `perm312`,
`perm3412`, `perm3421`), their dihedral symmetry identities, explicit index-inequality
characterizations of containment and avoidance on `PatternPerm` (including the combined
`3412`/`3421` characterization), and computable equivalence-level containment and avoidance
(`Equiv.Perm.ContainsPattern`, `Equiv.Perm.AvoidsPattern`) on `Equiv.Perm (Fin n)` for all `n : ℕ`
(including `n = 0`).

## Main declarations

- `PatternPerm.perm132`, `PatternPerm.perm213`, `PatternPerm.perm231`, `PatternPerm.perm312`,
  `PatternPerm.perm3412`, `PatternPerm.perm3421`: canonical small patterns via `PatternPerm.ofList`.
- `PatternPerm.permsOfSize_three_eq`, `PatternPerm.eq_of_size_eq_three`: exhaustive classification
  of the six length-3 permutations.
- `PatternPerm.reverse_perm*`, `PatternPerm.complement_perm*`, `PatternPerm.revComplement_perm*`,
  `PatternPerm.inv_perm*`, `PatternPerm.le_reverse_iff`, `PatternPerm.le_complement_iff`,
  `PatternPerm.le_revComplement_iff`, `PatternPerm.le_inv_iff`, `PatternPerm.avoids_*_iff`:
  dihedral symmetry identities and avoidance transport.
- `PatternPerm.perm123_le_iff`, `PatternPerm.perm132_le_iff`, `PatternPerm.perm213_le_iff`,
  `PatternPerm.perm231_le_iff`, `PatternPerm.perm312_le_iff`, `PatternPerm.perm321_le_iff`,
  `PatternPerm.perm3412_le_iff`, `PatternPerm.perm3421_le_iff`,
  `PatternPerm.perm3412_le_or_perm3421_le_iff`, and corresponding `avoids_*_iff` lemmas
  (`avoids_perm321_iff` lives in `PaperLib.Combinatorics.PermutationPattern.Basic`).
- `Equiv.Perm.ContainsPattern`, `Equiv.Perm.AvoidsPattern`, computable `Decidable` instances,
  `Equiv.Perm.containsPattern_iff_exists_orderEmbedding`,
  `Equiv.Perm.containsPattern_iff_exists_ofTuple_eq`,
  `Equiv.Perm.avoidsPattern_iff_forall_ofTuple_ne`, dihedral invariance, and explicit index
  characterizations `containsPattern_perm*_iff` / `avoidsPattern_perm*_iff` for all `n : ℕ`.
-/

@[expose] public section

private lemma not_exists_triple {α : Type*} [LT α] {P : α → α → α → Prop} :
    (¬ ∃ i j k : α, i < j ∧ j < k ∧ P i j k) ↔ ∀ i j k : α, i < j → j < k → ¬ P i j k :=
  ⟨fun h i j k hij hjk hp ↦ h ⟨i, j, k, hij, hjk, hp⟩,
   fun h ⟨i, j, k, hij, hjk, hp⟩ ↦ h i j k hij hjk hp⟩

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

namespace PatternPerm

section SmallConstants

/-- The permutation `132` of size `3` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`). -/
def perm132 : PatternPerm := ofList [1, 3, 2] (by decide) (by decide) (by decide)

/-- The permutation `213` of size `3` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2`). -/
def perm213 : PatternPerm := ofList [2, 1, 3] (by decide) (by decide) (by decide)

/-- The permutation `231` of size `3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def perm231 : PatternPerm := ofList [2, 3, 1] (by decide) (by decide) (by decide)

/-- The permutation `312` of size `3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def perm312 : PatternPerm := ofList [3, 1, 2] (by decide) (by decide) (by decide)

/-- The permutation `3412` of size `4` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 0, 3 ↦ 1`). -/
def perm3412 : PatternPerm := ofList [3, 4, 1, 2] (by decide) (by decide) (by decide)

/-- The permutation `3421` of size `4` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 1, 3 ↦ 0`). -/
def perm3421 : PatternPerm := ofList [3, 4, 2, 1] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm132 : perm132.size = 3 := rfl

@[simp, grind =] theorem size_perm213 : perm213.size = 3 := rfl

@[simp, grind =] theorem size_perm231 : perm231.size = 3 := rfl

@[simp, grind =] theorem size_perm312 : perm312.size = 3 := rfl

@[simp, grind =] theorem size_perm3412 : perm3412.size = 4 := rfl

@[simp, grind =] theorem size_perm3421 : perm3421.size = 4 := rfl

theorem val_perm_perm132 (i : Fin 3) :
    (perm132.perm i).val = ([0, 2, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm213 (i : Fin 3) :
    (perm213.perm i).val = ([1, 0, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm231 (i : Fin 3) :
    (perm231.perm i).val = ([1, 2, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm312 (i : Fin 3) :
    (perm312.perm i).val = ([2, 0, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm3412 (i : Fin 4) :
    (perm3412.perm i).val = ([2, 3, 0, 1] : List ℕ)[i.val] := by fin_cases i <;> rfl

theorem val_perm_perm3421 (i : Fin 4) :
    (perm3421.perm i).val = ([2, 3, 1, 0] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- The six named length-3 patterns exhaust `permsOfSize 3`. -/
theorem permsOfSize_three_eq :
    permsOfSize 3 = {perm123, perm132, perm213, perm231, perm312, perm321} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_permsOfSize]; decide)
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_permsOfSize.mpr rfl

/-- Every permutation of size `3` is one of the six canonical length-3 patterns. -/
theorem eq_of_size_eq_three {π : PatternPerm} (h : π.size = 3) :
    π = perm123 ∨ π = perm132 ∨ π = perm213 ∨ π = perm231 ∨ π = perm312 ∨ π = perm321 := by
  have hmem : π ∈ permsOfSize 3 := mem_permsOfSize.mpr h
  rw [permsOfSize_three_eq] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

end SmallConstants

section DihedralIdentities

@[simp, grind =] theorem reverse_perm123 : perm123.reverse = perm321 := by decide

@[simp, grind =] theorem complement_perm123 : perm123.complement = perm321 := by decide

@[simp, grind =] theorem revComplement_perm123 : perm123.revComplement = perm123 := by decide

@[simp, grind =] theorem inv_perm123 : perm123.inv = perm123 := by decide

@[simp, grind =] theorem reverse_perm321 : perm321.reverse = perm123 := by decide

@[simp, grind =] theorem complement_perm321 : perm321.complement = perm123 := by decide

@[simp, grind =] theorem revComplement_perm321 : perm321.revComplement = perm321 := by decide

@[simp, grind =] theorem inv_perm321 : perm321.inv = perm321 := by decide

@[simp, grind =] theorem reverse_perm132 : perm132.reverse = perm231 := by decide

@[simp, grind =] theorem complement_perm132 : perm132.complement = perm312 := by decide

@[simp, grind =] theorem revComplement_perm132 : perm132.revComplement = perm213 := by decide

@[simp, grind =] theorem inv_perm132 : perm132.inv = perm132 := by decide

@[simp, grind =] theorem reverse_perm213 : perm213.reverse = perm312 := by decide

@[simp, grind =] theorem complement_perm213 : perm213.complement = perm231 := by decide

@[simp, grind =] theorem revComplement_perm213 : perm213.revComplement = perm132 := by decide

@[simp, grind =] theorem inv_perm213 : perm213.inv = perm213 := by decide

@[simp, grind =] theorem reverse_perm231 : perm231.reverse = perm132 := by decide

@[simp, grind =] theorem complement_perm231 : perm231.complement = perm213 := by decide

@[simp, grind =] theorem revComplement_perm231 : perm231.revComplement = perm312 := by decide

@[simp, grind =] theorem inv_perm231 : perm231.inv = perm312 := by decide

@[simp, grind =] theorem reverse_perm312 : perm312.reverse = perm213 := by decide

@[simp, grind =] theorem complement_perm312 : perm312.complement = perm132 := by decide

@[simp, grind =] theorem revComplement_perm312 : perm312.revComplement = perm231 := by decide

@[simp, grind =] theorem inv_perm312 : perm312.inv = perm231 := by decide

@[simp, grind =] theorem revComplement_perm3412 : perm3412.revComplement = perm3412 := by decide

@[simp, grind =] theorem inv_perm3412 : perm3412.inv = perm3412 := by decide

/-- Reversal and complement coincide on `3412` (both give `2143`). -/
theorem reverse_perm3412_eq_complement : perm3412.reverse = perm3412.complement := by decide

/-- Inverse and reverse-complement coincide on `3421` (both give `4312`). -/
theorem inv_perm3421_eq_revComplement : perm3421.inv = perm3421.revComplement := by decide

theorem le_reverse_iff {σ π : PatternPerm} : σ ≤ π.reverse ↔ σ.reverse ≤ π := by
  simpa only [reverseOrderIso_apply, reverse_reverse] using
    reverseOrderIso.le_iff_le (x := σ.reverse) (y := π)

theorem le_complement_iff {σ π : PatternPerm} : σ ≤ π.complement ↔ σ.complement ≤ π := by
  simpa only [complementOrderIso_apply, complement_complement] using
    complementOrderIso.le_iff_le (x := σ.complement) (y := π)

theorem le_revComplement_iff {σ π : PatternPerm} :
    σ ≤ π.revComplement ↔ σ.revComplement ≤ π := by
  simpa only [revComplementOrderIso_apply, revComplement_revComplement] using
    revComplementOrderIso.le_iff_le (x := σ.revComplement) (y := π)

theorem le_inv_iff {σ π : PatternPerm} : σ ≤ π.inv ↔ σ.inv ≤ π := by
  simpa only [invOrderIso_apply, inv_inv] using invOrderIso.le_iff_le (x := σ.inv) (y := π)

theorem avoids_reverse_iff (π σ : PatternPerm) : π.reverse.Avoids σ ↔ π.Avoids σ.reverse :=
  (avoids_iff.trans le_reverse_iff.not).trans avoids_iff.symm

theorem avoids_complement_iff (π σ : PatternPerm) :
    π.complement.Avoids σ ↔ π.Avoids σ.complement :=
  (avoids_iff.trans le_complement_iff.not).trans avoids_iff.symm

theorem avoids_revComplement_iff (π σ : PatternPerm) :
    π.revComplement.Avoids σ ↔ π.Avoids σ.revComplement :=
  (avoids_iff.trans le_revComplement_iff.not).trans avoids_iff.symm

theorem avoids_inv_iff (π σ : PatternPerm) : π.inv.Avoids σ ↔ π.Avoids σ.inv :=
  (avoids_iff.trans le_inv_iff.not).trans avoids_iff.symm

theorem avoids_perm231_reverse (π : PatternPerm) :
    π.reverse.Avoids perm231 ↔ π.Avoids perm132 := by rw [avoids_reverse_iff, reverse_perm231]

theorem avoids_perm231_complement (π : PatternPerm) :
    π.complement.Avoids perm231 ↔ π.Avoids perm213 := by
  rw [avoids_complement_iff, complement_perm231]

theorem avoids_perm231_revComplement (π : PatternPerm) :
    π.revComplement.Avoids perm231 ↔ π.Avoids perm312 := by
  rw [avoids_revComplement_iff, revComplement_perm231]

theorem avoids_perm231_inv (π : PatternPerm) :
    π.inv.Avoids perm231 ↔ π.Avoids perm312 := by rw [avoids_inv_iff, inv_perm231]

theorem avoids_perm3412_revComplement (π : PatternPerm) :
    π.revComplement.Avoids perm3412 ↔ π.Avoids perm3412 := by
  rw [avoids_revComplement_iff, revComplement_perm3412]

theorem avoids_perm3412_inv (π : PatternPerm) :
    π.inv.Avoids perm3412 ↔ π.Avoids perm3412 := by rw [avoids_inv_iff, inv_perm3412]

end DihedralIdentities

section IndexCharacterizations

private lemma isOrderIsomorphic_iff_strictMono_comp_symm {σ π : PatternPerm}
    (pos : Fin σ.size → Fin π.size) :
    IsOrderIsomorphic (fun t ↦ π.perm (pos t)) σ.perm ↔
      StrictMono (fun x : Fin σ.size ↦ π.perm (pos (σ.perm.symm x))) := by
  rw [isOrderIsomorphic_def]
  refine ⟨fun h x y hxy ↦ (h (σ.perm.symm x) (σ.perm.symm y)).mpr ?_, fun hsm a b ↦ ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hxy
  · simpa only [Equiv.symm_apply_apply] using hsm.lt_iff_lt (a := σ.perm a) (b := σ.perm b)

private lemma strictMono_fin3_iff {α : Type*} [Preorder α] (f : Fin 3 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma strictMono_fin4_iff {α : Type*} [Preorder α] (f : Fin 4 → α) :
    StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private def pos3 {α : Type*} (i j k : α) : Fin 3 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k

private def pos4 {α : Type*} (i j k l : α) : Fin 4 → α
  | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k | ⟨3, _⟩ => l

private lemma le_iff_triple {σ π : PatternPerm} (hsz : σ.size = 3) (a b c : Fin 3)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2) :
    σ ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧
        π.perm (pos3 i j k a) < π.perm (pos3 i j k b) ∧
        π.perm (pos3 i j k b) < π.perm (pos3 i j k c) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc; subst hsz
    have ha' : p a = 0 := Fin.ext ha
    have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 3, pos3 (f 0) (f 1) (f 2) t = f t := fun t ↦ by fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f.strictMono (by decide : (0 : Fin 3) < 1),
        f.strictMono (by decide : (1 : Fin 3) < 2), ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
    · rintro ⟨i, j, k, hij, hjk, hab, hbc⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos3 i j k)
          ((strictMono_fin3_iff (pos3 i j k)).mpr ⟨hij, hjk⟩),
        (isOrderIsomorphic_iff_strictMono_comp_symm (σ := ⟨3, hm, p⟩) (pos3 i j k)).mpr ?_⟩⟩
      exact (strictMono_fin3_iff _).mpr ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc⟩

private lemma le_iff_quad {σ π : PatternPerm} (hsz : σ.size = 4) (a b c d : Fin 4)
    (ha : (σ.perm (a.cast hsz.symm)).val = 0)
    (hb : (σ.perm (b.cast hsz.symm)).val = 1)
    (hc : (σ.perm (c.cast hsz.symm)).val = 2)
    (hd : (σ.perm (d.cast hsz.symm)).val = 3) :
    σ ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm (pos4 i j k l a) < π.perm (pos4 i j k l b) ∧
        π.perm (pos4 i j k l b) < π.perm (pos4 i j k l c) ∧
        π.perm (pos4 i j k l c) < π.perm (pos4 i j k l d) := by
  cases σ with
  | mk m hm p =>
    dsimp only at hsz ha hb hc hd; subst hsz
    have ha' : p a = 0 := Fin.ext ha
    have hb' : p b = 1 := Fin.ext hb
    have hc' : p c = 2 := Fin.ext hc
    have hd' : p d = 3 := Fin.ext hd
    have h0 : p.symm 0 = a := (Equiv.symm_apply_eq p).mpr ha'.symm
    have h1 : p.symm 1 = b := (Equiv.symm_apply_eq p).mpr hb'.symm
    have h2 : p.symm 2 = c := (Equiv.symm_apply_eq p).mpr hc'.symm
    have h3 : p.symm 3 = d := (Equiv.symm_apply_eq p).mpr hd'.symm
    rw [le_iff_nonempty_embedding]
    constructor
    · rintro ⟨f⟩
      have hpos : ∀ t : Fin 4, pos4 (f 0) (f 1) (f 2) (f 3) t = f t := fun t ↦ by
        fin_cases t <;> rfl
      refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide : (0 : Fin 4) < 1),
        f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3),
        ?_, ?_, ?_⟩
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p a < p b; rw [ha', hb']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p b < p c; rw [hb', hc']; decide
      · rw [hpos, hpos, f.perm_apply_lt_iff]; change p c < p d; rw [hc', hd']; decide
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hab, hbc, hcd⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (pos4 i j k l)
          ((strictMono_fin4_iff (pos4 i j k l)).mpr ⟨hij, hjk, hkl⟩),
        (isOrderIsomorphic_iff_strictMono_comp_symm (σ := ⟨4, hm, p⟩) (pos4 i j k l)).mpr ?_⟩⟩
      exact (strictMono_fin4_iff _).mpr
        ⟨by simpa [h0, h1] using hab, by simpa [h1, h2] using hbc, by simpa [h2, h3] using hcd⟩

/-- `123` is contained in `π` iff there exist `i < j < k` with `π(i) < π(j) < π(k)`. -/
theorem perm123_le_iff (π : PatternPerm) :
    perm123 ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧ π.perm i < π.perm j ∧ π.perm j < π.perm k :=
  le_iff_triple size_perm123 0 1 2 rfl rfl rfl

theorem avoids_perm123_iff (π : PatternPerm) :
    π.Avoids perm123 ↔
      ∀ i j k : Fin π.size, i < j → j < k → ¬ (π.perm i < π.perm j ∧ π.perm j < π.perm k) :=
  (avoids_iff.trans (perm123_le_iff π).not).trans not_exists_triple

/-- `321` is contained in `π` iff there exist `i < j < k` with `π(k) < π(j) < π(i)`. -/
theorem perm321_le_iff (π : PatternPerm) :
    perm321 ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧ π.perm k < π.perm j ∧ π.perm j < π.perm i :=
  le_iff_triple size_perm321 2 1 0 rfl rfl rfl

/-- `132` is contained in `π` iff there exist `i < j < k` with `π(i) < π(k) < π(j)`. -/
theorem perm132_le_iff (π : PatternPerm) :
    perm132 ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧ π.perm i < π.perm k ∧ π.perm k < π.perm j :=
  le_iff_triple size_perm132 0 2 1 rfl rfl rfl

theorem avoids_perm132_iff (π : PatternPerm) :
    π.Avoids perm132 ↔
      ∀ i j k : Fin π.size, i < j → j < k → ¬ (π.perm i < π.perm k ∧ π.perm k < π.perm j) :=
  (avoids_iff.trans (perm132_le_iff π).not).trans not_exists_triple

/-- `213` is contained in `π` iff there exist `i < j < k` with `π(j) < π(i) < π(k)`. -/
theorem perm213_le_iff (π : PatternPerm) :
    perm213 ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧ π.perm j < π.perm i ∧ π.perm i < π.perm k :=
  le_iff_triple size_perm213 1 0 2 rfl rfl rfl

theorem avoids_perm213_iff (π : PatternPerm) :
    π.Avoids perm213 ↔
      ∀ i j k : Fin π.size, i < j → j < k → ¬ (π.perm j < π.perm i ∧ π.perm i < π.perm k) :=
  (avoids_iff.trans (perm213_le_iff π).not).trans not_exists_triple

/-- `231` is contained in `π` iff there exist `i < j < k` with `π(k) < π(i) < π(j)`. -/
theorem perm231_le_iff (π : PatternPerm) :
    perm231 ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧ π.perm k < π.perm i ∧ π.perm i < π.perm j :=
  le_iff_triple size_perm231 2 0 1 rfl rfl rfl

theorem avoids_perm231_iff (π : PatternPerm) :
    π.Avoids perm231 ↔
      ∀ i j k : Fin π.size, i < j → j < k → ¬ (π.perm k < π.perm i ∧ π.perm i < π.perm j) :=
  (avoids_iff.trans (perm231_le_iff π).not).trans not_exists_triple

/-- `312` is contained in `π` iff there exist `i < j < k` with `π(j) < π(k) < π(i)`. -/
theorem perm312_le_iff (π : PatternPerm) :
    perm312 ≤ π ↔
      ∃ i j k : Fin π.size, i < j ∧ j < k ∧ π.perm j < π.perm k ∧ π.perm k < π.perm i :=
  le_iff_triple size_perm312 1 2 0 rfl rfl rfl

theorem avoids_perm312_iff (π : PatternPerm) :
    π.Avoids perm312 ↔
      ∀ i j k : Fin π.size, i < j → j < k → ¬ (π.perm j < π.perm k ∧ π.perm k < π.perm i) :=
  (avoids_iff.trans (perm312_le_iff π).not).trans not_exists_triple

/-- `3412` is contained in `π` iff there exist `i < j < k < l` with
`π(k) < π(l) < π(i) < π(j)`. -/
theorem perm3412_le_iff (π : PatternPerm) :
    perm3412 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm k < π.perm l ∧ π.perm l < π.perm i ∧ π.perm i < π.perm j :=
  le_iff_quad size_perm3412 2 3 0 1 rfl rfl rfl rfl

theorem avoids_perm3412_iff (π : PatternPerm) :
    π.Avoids perm3412 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm k < π.perm l ∧ π.perm l < π.perm i ∧ π.perm i < π.perm j) :=
  (avoids_iff.trans (perm3412_le_iff π).not).trans not_exists_quad

/-- `3421` is contained in `π` iff there exist `i < j < k < l` with
`π(l) < π(k) < π(i) < π(j)`. -/
theorem perm3421_le_iff (π : PatternPerm) :
    perm3421 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm l < π.perm k ∧ π.perm k < π.perm i ∧ π.perm i < π.perm j :=
  le_iff_quad size_perm3421 3 2 0 1 rfl rfl rfl rfl

theorem avoids_perm3421_iff (π : PatternPerm) :
    π.Avoids perm3421 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm l < π.perm k ∧ π.perm k < π.perm i ∧ π.perm i < π.perm j) :=
  (avoids_iff.trans (perm3421_le_iff π).not).trans not_exists_quad

/-- A permutation contains `3412` or `3421` iff it has positions `i < j < k < l` with
`π(i) < π(j)`, `π(k) < π(i)`, and `π(l) < π(i)`. -/
theorem perm3412_le_or_perm3421_le_iff (π : PatternPerm) :
    perm3412 ≤ π ∨ perm3421 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm i < π.perm j ∧ π.perm k < π.perm i ∧ π.perm l < π.perm i := by
  rw [perm3412_le_iff, perm3421_le_iff]
  constructor
  · rintro (⟨i, j, k, l, hij, hjk, hkl, hkl', hli, hij'⟩ |
      ⟨i, j, k, l, hij, hjk, hkl, hlk', hki, hij'⟩)
    · exact ⟨i, j, k, l, hij, hjk, hkl, hij', hkl'.trans hli, hli⟩
    · exact ⟨i, j, k, l, hij, hjk, hkl, hij', hki, hlk'.trans hki⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, hij', hki, hli⟩
    rcases lt_or_gt_of_ne (fun h ↦ hkl.ne (π.perm.injective h)) with hlt | hgt
    · exact Or.inl ⟨i, j, k, l, hij, hjk, hkl, hlt, hli, hij'⟩
    · exact Or.inr ⟨i, j, k, l, hij, hjk, hkl, hgt, hki, hij'⟩

/-- A permutation avoids both `3412` and `3421` iff no quadruple `i < j < k < l` satisfies
`π(i) < π(j)`, `π(k) < π(i)`, and `π(l) < π(i)`. -/
theorem avoids_perm3412_and_perm3421_iff (π : PatternPerm) :
    (π.Avoids perm3412 ∧ π.Avoids perm3421) ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm i < π.perm j ∧ π.perm k < π.perm i ∧ π.perm l < π.perm i) := by
  rw [avoids_iff, avoids_iff, ← not_or, perm3412_le_or_perm3421_le_iff]
  exact not_exists_quad

end IndexCharacterizations

section PatternWitnesses

theorem perm231_le_perm3412 : perm231 ≤ perm3412 := by decide

theorem perm231_le_perm3421 : perm231 ≤ perm3421 := by decide

theorem perm312_le_perm3412 : perm312 ≤ perm3412 := by decide

theorem perm321_le_perm3421 : perm321 ≤ perm3421 := by decide

/-- Any `231`-avoiding permutation also avoids `3412`. -/
theorem Avoids.perm3412_of_perm231 {π : PatternPerm} (h : π.Avoids perm231) :
    π.Avoids perm3412 := h.mono_right perm231_le_perm3412

/-- Any `231`-avoiding permutation also avoids `3421`. -/
theorem Avoids.perm3421_of_perm231 {π : PatternPerm} (h : π.Avoids perm231) :
    π.Avoids perm3421 := h.mono_right perm231_le_perm3421

theorem perm3412_ne_perm3421 : perm3412 ≠ perm3421 := by decide

theorem perm231_le_self : perm231 ≤ perm231 := by decide

theorem avoids_perm231_perm312 : perm231.Avoids perm312 := by decide

theorem avoids_perm231_perm321 : perm231.Avoids perm321 := by decide

theorem not_avoids_perm231_self : ¬ perm231.Avoids perm231 := by decide

theorem perm3412_le_self : perm3412 ≤ perm3412 := by decide

theorem avoids_perm3412_perm3421 : perm3412.Avoids perm3421 := by decide

theorem avoids_perm3412_perm321 : perm3412.Avoids perm321 := by decide

theorem perm3421_le_self : perm3421 ≤ perm3421 := by decide

theorem avoids_perm3421_perm3412 : perm3421.Avoids perm3412 := by decide

theorem avoids_perm3421_perm312 : perm3421.Avoids perm312 := by decide

end PatternWitnesses

end PatternPerm

namespace Equiv.Perm

section Core

/-- A permutation `ω : Equiv.Perm (Fin n)` (for any `n : ℕ`, including `n = 0`) contains the
nonempty pattern `π : PatternPerm` when `0 < n` and `π ≤ PatternPerm.ofPerm h ω`. -/
def ContainsPattern {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) : Prop :=
  ∃ h : 0 < n, π ≤ PatternPerm.ofPerm h ω

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids the nonempty pattern `π : PatternPerm` when it
does not contain `π`. -/
def AvoidsPattern {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) : Prop :=
  ¬ ω.ContainsPattern π

theorem containsPattern_def {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.ContainsPattern π ↔ ∃ h : 0 < n, π ≤ PatternPerm.ofPerm h ω := Iff.rfl

theorem avoidsPattern_def {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.AvoidsPattern π ↔ ¬ ω.ContainsPattern π := Iff.rfl

@[simp, grind =] theorem avoidsPattern_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.AvoidsPattern π ↔ ¬ ω.ContainsPattern π := Iff.rfl

/-- Computable decidability of `Equiv.Perm.ContainsPattern`. -/
instance instDecidableContainsPattern {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    Decidable (ω.ContainsPattern π) :=
  if hn : 0 < n then
    decidable_of_iff (π ≤ PatternPerm.ofPerm hn ω) ⟨fun h ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨h, _⟩ ↦ hn h

/-- Computable decidability of `Equiv.Perm.AvoidsPattern`. -/
instance instDecidableAvoidsPattern {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    Decidable (ω.AvoidsPattern π) :=
  inferInstanceAs (Decidable (¬ ω.ContainsPattern π))

/-- For positive `n`, `ContainsPattern` coincides with `≤` against `PatternPerm.ofPerm hn ω`. -/
theorem containsPattern_iff_le_ofPerm {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.ContainsPattern π ↔ π ≤ PatternPerm.ofPerm hn ω :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

/-- For positive `n`, `AvoidsPattern` coincides with `PatternPerm.Avoids`. -/
theorem avoidsPattern_iff_avoids_ofPerm {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n))
    (π : PatternPerm) :
    ω.AvoidsPattern π ↔ (PatternPerm.ofPerm hn ω).Avoids π :=
  (avoidsPattern_iff ω π).trans
    ((containsPattern_iff_le_ofPerm hn ω π).not.trans PatternPerm.avoids_iff.symm)

theorem size_le_of_containsPattern {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    (h : ω.ContainsPattern π) : π.size ≤ n := by
  rcases h with ⟨hn, hle⟩
  simpa only [PatternPerm.size_ofPerm] using PatternPerm.size_le_of_le hle

theorem not_containsPattern_of_lt {n : ℕ} (ω : Perm (Fin n)) {π : PatternPerm}
    (h : n < π.size) : ¬ ω.ContainsPattern π :=
  fun hc ↦ not_le_of_gt h (size_le_of_containsPattern hc)

theorem avoidsPattern_of_lt {n : ℕ} (ω : Perm (Fin n)) {π : PatternPerm}
    (h : n < π.size) : ω.AvoidsPattern π := not_containsPattern_of_lt ω h

@[simp] theorem not_containsPattern_zero (ω : Perm (Fin 0)) (π : PatternPerm) :
    ¬ ω.ContainsPattern π := not_containsPattern_of_lt ω π.size_pos

theorem avoidsPattern_zero (ω : Perm (Fin 0)) (π : PatternPerm) : ω.AvoidsPattern π :=
  not_containsPattern_zero ω π

theorem containsPattern_perm1 {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm1 := ⟨hn, PatternPerm.perm1_le _⟩

@[simp, grind =] theorem containsPattern_perm1_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm1 ↔ 0 < n :=
  ⟨fun ⟨hn, _⟩ ↦ hn, fun hn ↦ containsPattern_perm1 hn ω⟩

theorem containsPattern_self {n : ℕ} (hn : 0 < n) (ω : Perm (Fin n)) :
    ω.ContainsPattern (PatternPerm.ofPerm hn ω) := ⟨hn, le_rfl⟩

theorem ContainsPattern.of_le {n : ℕ} {ω : Perm (Fin n)} {σ π : PatternPerm}
    (h : ω.ContainsPattern π) (hσπ : σ ≤ π) : ω.ContainsPattern σ := by
  rcases h with ⟨hn, hle⟩; exact ⟨hn, hσπ.trans hle⟩

theorem AvoidsPattern.mono_right {n : ℕ} {ω : Perm (Fin n)} {σ τ : PatternPerm}
    (h : ω.AvoidsPattern σ) (hστ : σ ≤ τ) : ω.AvoidsPattern τ :=
  fun hτ ↦ h (hτ.of_le hστ)

private lemma containsPattern_congr {n : ℕ} {ω₁ ω₂ : Perm (Fin n)} {π₁ π₂ : PatternPerm}
    (h : ∀ hn : 0 < n, π₁ ≤ PatternPerm.ofPerm hn ω₁ ↔ π₂ ≤ PatternPerm.ofPerm hn ω₂) :
    ω₁.ContainsPattern π₁ ↔ ω₂.ContainsPattern π₂ := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, containsPattern_iff_le_ofPerm hn]; exact h hn
  · exact ⟨fun ⟨h', _⟩ ↦ absurd h' hn, fun ⟨h', _⟩ ↦ absurd h' hn⟩

/-- Inversion reflects `ContainsPattern` via `π.inv`. -/
theorem containsPattern_inv_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω⁻¹.ContainsPattern π ↔ ω.ContainsPattern π.inv :=
  containsPattern_congr fun hn ↦ PatternPerm.le_inv_iff (π := PatternPerm.ofPerm hn ω)

theorem avoidsPattern_inv_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω⁻¹.AvoidsPattern π ↔ ω.AvoidsPattern π.inv :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_inv_iff ω π).not.trans (avoidsPattern_iff _ _).symm)

/-- Reversing positions (`ω * Fin.revPerm`) reflects `ContainsPattern` via `π.reverse`. -/
theorem containsPattern_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    (ω * Fin.revPerm).ContainsPattern π ↔ ω.ContainsPattern π.reverse :=
  containsPattern_congr fun hn ↦ PatternPerm.le_reverse_iff (π := PatternPerm.ofPerm hn ω)

theorem avoidsPattern_mul_revPerm_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    (ω * Fin.revPerm).AvoidsPattern π ↔ ω.AvoidsPattern π.reverse :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_mul_revPerm_iff ω π).not.trans (avoidsPattern_iff _ _).symm)

/-- Complementing values (`Fin.revPerm * ω`) reflects `ContainsPattern` via `π.complement`. -/
theorem containsPattern_revPerm_mul_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    (Fin.revPerm * ω).ContainsPattern π ↔ ω.ContainsPattern π.complement :=
  containsPattern_congr fun hn ↦ PatternPerm.le_complement_iff (π := PatternPerm.ofPerm hn ω)

theorem avoidsPattern_revPerm_mul_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    (Fin.revPerm * ω).AvoidsPattern π ↔ ω.AvoidsPattern π.complement :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_revPerm_mul_iff ω π).not.trans (avoidsPattern_iff _ _).symm)

/-- Reverse-complement (`Fin.revPerm * ω * Fin.revPerm`) reflects `ContainsPattern` via
`π.revComplement`. -/
theorem containsPattern_revComplement_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    (Fin.revPerm * ω * Fin.revPerm).ContainsPattern π ↔ ω.ContainsPattern π.revComplement := by
  rw [containsPattern_mul_revPerm_iff, containsPattern_revPerm_mul_iff,
    PatternPerm.revComplement_def]

theorem avoidsPattern_revComplement_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    (Fin.revPerm * ω * Fin.revPerm).AvoidsPattern π ↔ ω.AvoidsPattern π.revComplement :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_revComplement_iff ω π).not.trans (avoidsPattern_iff _ _).symm)

/-- Order-embedding characterization of `ContainsPattern` for all `n : ℕ` (including `n = 0`). -/
theorem containsPattern_iff_exists_orderEmbedding {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.ContainsPattern π ↔
      ∃ e : Fin π.size ↪o Fin n, IsOrderIsomorphic (fun i ↦ ω (e i)) π.perm := by
  constructor
  · rintro ⟨hn, ⟨f⟩⟩; exact ⟨f.toOrderEmbedding, f.orderIso_values⟩
  · rintro ⟨e, hiso⟩
    exact ⟨(Nat.zero_le _).trans_lt (e ⟨0, π.size_pos⟩).isLt, ⟨⟨e, hiso⟩⟩⟩

/-- Standardization characterization of `ContainsPattern` via `PatternPerm.ofTuple`. -/
theorem containsPattern_iff_exists_ofTuple_eq {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.ContainsPattern π ↔
      ∃ e : Fin π.size ↪o Fin n,
        PatternPerm.ofTuple π.size_pos (fun i ↦ ω (e i)) (ω.injective.comp e.injective) = π := by
  rw [containsPattern_iff_exists_orderEmbedding]
  refine exists_congr fun e ↦ ⟨fun hiso ↦ ?_, fun heq ↦ ?_⟩
  · exact (PatternPerm.ofTuple_eq_of_isOrderIsomorphic π.size_pos
      (ω.injective.comp e.injective) rfl hiso.symm).symm
  · have hval := (PatternPerm.ext_iff.mp heq).2
    have hiso := (isOrderIsomorphic_def _ _).mp (PatternPerm.isOrderIsomorphic_ofTuple π.size_pos
      (fun i ↦ ω (e i)) (ω.injective.comp e.injective))
    refine (isOrderIsomorphic_def _ _).mpr fun i j ↦ (hiso i j).symm.trans ?_
    change ((PatternPerm.ofTuple π.size_pos (fun i ↦ ω (e i))
        (ω.injective.comp e.injective)).perm i).val <
      ((PatternPerm.ofTuple π.size_pos (fun i ↦ ω (e i))
        (ω.injective.comp e.injective)).perm j).val ↔ (π.perm i).val < (π.perm j).val
    rw [hval i, hval j]; rfl

/-- Standardization characterization of `AvoidsPattern` via `PatternPerm.ofTuple`. -/
theorem avoidsPattern_iff_forall_ofTuple_ne {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.AvoidsPattern π ↔
      ∀ e : Fin π.size ↪o Fin n,
        PatternPerm.ofTuple π.size_pos (fun i ↦ ω (e i)) (ω.injective.comp e.injective) ≠ π := by
  rw [avoidsPattern_iff, containsPattern_iff_exists_ofTuple_eq, not_exists]

end Core

section SmallIndexCharacterizations

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

theorem containsPattern_perm123_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm123 ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω i < ω j ∧ ω j < ω k :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm123_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm123_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm123 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω i < ω j ∧ ω j < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm123_iff ω).not.trans not_exists_triple)

theorem containsPattern_perm321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm321 ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω k < ω j ∧ ω j < ω i :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm321_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm321_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm321 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω k < ω j ∧ ω j < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm321_iff ω).not.trans not_exists_triple)

theorem containsPattern_perm132_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm132 ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω i < ω k ∧ ω k < ω j :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm132_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm132_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm132 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω i < ω k ∧ ω k < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm132_iff ω).not.trans not_exists_triple)

theorem containsPattern_perm213_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm213 ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω j < ω i ∧ ω i < ω k :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm213_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm213_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm213 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω j < ω i ∧ ω i < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm213_iff ω).not.trans not_exists_triple)

theorem containsPattern_perm231_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm231 ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω k < ω i ∧ ω i < ω j :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm231_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm231_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm231 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω k < ω i ∧ ω i < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm231_iff ω).not.trans not_exists_triple)

theorem containsPattern_perm312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm312 ↔
      ∃ i j k : Fin n, i < j ∧ j < k ∧ ω j < ω k ∧ ω k < ω i :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm312_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm312_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm312 ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (ω j < ω k ∧ ω k < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm312_iff ω).not.trans not_exists_triple)

theorem containsPattern_perm3412_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm3412 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω l ∧ ω l < ω i ∧ ω i < ω j :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm3412_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm3412_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm3412 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω l ∧ ω l < ω i ∧ ω i < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm3412_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm3421_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm3421 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω l < ω k ∧ ω k < ω i ∧ ω i < ω j :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm3421_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm3421_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm3421 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω l < ω k ∧ ω k < ω i ∧ ω i < ω j) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm3421_iff ω).not.trans not_exists_quad)

/-- `ω : Perm (Fin n)` contains `3412` or `3421` iff there exist `i < j < k < l` with
`ω i < ω j`, `ω k < ω i`, and `ω l < ω i`. -/
theorem containsPattern_perm3412_or_perm3421_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm3412 ∨ ω.ContainsPattern PatternPerm.perm3421 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω j ∧ ω k < ω i ∧ ω l < ω i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, containsPattern_iff_le_ofPerm hn]
    exact PatternPerm.perm3412_le_or_perm3421_le_iff (PatternPerm.ofPerm hn ω)
  · refine ⟨fun h ↦ h.elim (fun ⟨h', _⟩ ↦ absurd h' hn) (fun ⟨h', _⟩ ↦ absurd h' hn), ?_⟩
    rintro ⟨i, _⟩; exact absurd ((Nat.zero_le _).trans_lt i.isLt) hn

/-- `ω : Perm (Fin n)` avoids both `3412` and `3421` iff no quadruple `i < j < k < l` satisfies
`ω i < ω j`, `ω k < ω i`, and `ω l < ω i`. -/
theorem avoidsPattern_perm3412_and_perm3421_iff {n : ℕ} (ω : Perm (Fin n)) :
    (ω.AvoidsPattern PatternPerm.perm3412 ∧ ω.AvoidsPattern PatternPerm.perm3421) ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω j ∧ ω k < ω i ∧ ω l < ω i) := by
  rw [avoidsPattern_iff, avoidsPattern_iff, ← not_or, containsPattern_perm3412_or_perm3421_iff]
  exact not_exists_quad

theorem avoidsPattern_perm3412_of_avoidsPattern_perm231 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm231) : ω.AvoidsPattern PatternPerm.perm3412 :=
  h.mono_right PatternPerm.perm231_le_perm3412

theorem avoidsPattern_perm3421_of_avoidsPattern_perm231 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm231) : ω.AvoidsPattern PatternPerm.perm3421 :=
  h.mono_right PatternPerm.perm231_le_perm3421

end SmallIndexCharacterizations

section PermWitnesses

/-- The identity permutation on `Fin 4` avoids `3412` and `3421` and contains `123`. -/
theorem one_avoidsPattern_perm3412_and_perm3421_fin4 :
    (1 : Perm (Fin 4)).AvoidsPattern PatternPerm.perm3412 ∧
      (1 : Perm (Fin 4)).AvoidsPattern PatternPerm.perm3421 ∧
      (1 : Perm (Fin 4)).ContainsPattern PatternPerm.perm123 := by decide

/-- `Fin.revPerm` on `Fin 4` avoids `3412` and `3421` and contains `321`. -/
theorem revPerm_avoidsPattern_perm3412_and_perm3421_fin4 :
    (Fin.revPerm : Perm (Fin 4)).AvoidsPattern PatternPerm.perm3412 ∧
      (Fin.revPerm : Perm (Fin 4)).AvoidsPattern PatternPerm.perm3421 ∧
      (Fin.revPerm : Perm (Fin 4)).ContainsPattern PatternPerm.perm321 := by decide

/-- `perm231.perm` contains `231` and avoids `312` and `321`. -/
theorem perm231_witness_fin3 :
    (PatternPerm.perm231.perm : Perm (Fin 3)).ContainsPattern PatternPerm.perm231 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm312 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm321 := by decide

/-- `perm3412.perm` contains `3412` and avoids `3421`. -/
theorem perm3412_witness_fin4 :
    (PatternPerm.perm3412.perm : Perm (Fin 4)).ContainsPattern PatternPerm.perm3412 ∧
      (PatternPerm.perm3412.perm : Perm (Fin 4)).AvoidsPattern PatternPerm.perm3421 := by decide

/-- `perm3421.perm` contains `3421` and avoids `3412`. -/
theorem perm3421_witness_fin4 :
    (PatternPerm.perm3421.perm : Perm (Fin 4)).ContainsPattern PatternPerm.perm3421 ∧
      (PatternPerm.perm3421.perm : Perm (Fin 4)).AvoidsPattern PatternPerm.perm3412 := by decide

/-- Zero-length boundary witness: the unique permutation on `Fin 0` avoids `1`, `231`, `3412`,
and `3421`. -/
theorem one_avoidsPattern_fin0 :
    (1 : Perm (Fin 0)).AvoidsPattern PatternPerm.perm1 ∧
      (1 : Perm (Fin 0)).AvoidsPattern PatternPerm.perm231 ∧
      (1 : Perm (Fin 0)).AvoidsPattern PatternPerm.perm3412 ∧
      (1 : Perm (Fin 0)).AvoidsPattern PatternPerm.perm3421 := by decide

end PermWitnesses

end Equiv.Perm
