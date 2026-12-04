module

public import PaperLib.GroupTheory.Sequenceable.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Prod

/-!
# Small-Group Witnesses for Sequenceable, Binary, R-Sequenceable, and Terraced Groups

This module provides concrete `[Nontrivial]` positive and negative witnesses for every predicate
introduced in `PaperLib.GroupTheory.Sequenceable.Basic`:

1. **Sequenceability on small abelian groups**: $\mathbb{Z}/2\mathbb{Z}$ and
   $\mathbb{Z}/4\mathbb{Z}$ are additively sequenceable; $\mathbb{Z}/3\mathbb{Z}$ and
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ are not.
2. **Binary groups on small groups**: $\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and
   $Q_8$ (`QuaternionGroup 2`) are binary; $\mathbb{Z}/3\mathbb{Z}$,
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, and $D_6$ (`DihedralGroup 3`) are not.
3. **R-sequenceability on small abelian groups**: $\mathbb{Z}/3\mathbb{Z}$,
   $\mathbb{Z}/5\mathbb{Z}$, and $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ are
   additively R-sequenceable; $\mathbb{Z}/2\mathbb{Z}$ is not.
4. **Terraced small abelian groups**: $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}$ are
   additively terraced; $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ is not.
5. **Non-sequenceability of $D_6$, $D_8$, and $Q_8$**: a sound kernel-verified backtracking checker
   `canExtendSequencing` proves that `DihedralGroup 3`, `DihedralGroup 4`, and `QuaternionGroup 2`
   are not sequenceable.
6. **Explicit normalized terraces for $D_6$, $D_8$, and $Q_8$**: `dihedralGroupThreeTerrace`,
   `dihedralGroupFourTerrace`, and `quaternionGroupTwoTerrace` prove that all three exceptional
   small nonabelian groups are terraced.

## Main declarations

- `isAddSequenceable_zmod_two`, `isAddSequenceable_zmod_four`,
  `not_isAddSequenceable_zmod_three`, `not_isAddSequenceable_zmod_two_prod`.
- `isAddBinaryGroup_zmod_two`, `isAddBinaryGroup_zmod_four`,
  `isBinaryGroup_quaternionGroup_two`, `not_isAddBinaryGroup_zmod_three`,
  `not_isAddBinaryGroup_zmod_two_prod`, `not_isBinaryGroup_dihedralGroup_three`.
- `isAddRSequenceable_zmod_three`, `isAddRSequenceable_zmod_five`,
  `isAddRSequenceable_zmod_two_prod`, `not_isAddRSequenceable_zmod_two`.
- `isAddTerraced_zmod_two`, `isAddTerraced_zmod_three`, `not_isAddTerraced_zmod_two_prod`.
- `not_isSequenceable_dihedralGroup_three`, `not_isSequenceable_dihedralGroup_four`,
  `not_isSequenceable_quaternionGroup_two`.
- `dihedralGroupThreeTerrace`, `isNormalizedTerrace_dihedralGroupThreeTerrace`,
  `isTerraced_dihedralGroup_three`, `dihedralGroupFourTerrace`,
  `isNormalizedTerrace_dihedralGroupFourTerrace`, `isTerraced_dihedralGroup_four`,
  `quaternionGroupTwoTerrace`, `isNormalizedTerrace_quaternionGroupTwoTerrace`,
  `isTerraced_quaternionGroup_two`.
-/

@[expose] public section

/-! ### 1. Small Abelian Sequenceability Witnesses -/

section SmallAbelianSequenceable

/-- `ZMod 2` is additively sequenceable via `![0, 1]`. -/
theorem isAddSequenceable_zmod_two : IsAddSequenceable (ZMod 2) := by
  refine ⟨2, ![0, 1], by decide, rfl, ?_, ?_⟩ <;>
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩

/-- `ZMod 4` is additively sequenceable via `![0, 1, 3, 2]`. -/
theorem isAddSequenceable_zmod_four : IsAddSequenceable (ZMod 4) := by
  refine ⟨4, ![0, 1, 3, 2], by decide, rfl, ?_, ?_⟩ <;>
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩

/-- `ZMod 3` is not additively sequenceable (the sum of all elements is `0`). -/
theorem not_isAddSequenceable_zmod_three : ¬ IsAddSequenceable (ZMod 3) :=
  fun h ↦ h.sum_univ_ne_zero (by decide)

/-- The Klein four-group `ZMod 2 × ZMod 2` is not additively sequenceable (the sum of all elements
is `(0, 0)`). -/
theorem not_isAddSequenceable_zmod_two_prod : ¬ IsAddSequenceable (ZMod 2 × ZMod 2) :=
  fun h ↦ h.sum_univ_ne_zero (by decide)

end SmallAbelianSequenceable

/-! ### 2. Small Binary Group Witnesses -/

section SmallBinary

/-- `ZMod 2` is an additive binary group. -/
theorem isAddBinaryGroup_zmod_two : IsAddBinaryGroup (ZMod 2) :=
  isAddBinaryGroup_zmod_two_pow (l := 1) le_rfl

/-- `ZMod 4` is an additive binary group. -/
theorem isAddBinaryGroup_zmod_four : IsAddBinaryGroup (ZMod 4) :=
  isAddBinaryGroup_zmod_two_pow (l := 2) (by decide)

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) is a binary group (with unique involution
`QuaternionGroup.a 2`). -/
theorem isBinaryGroup_quaternionGroup_two : IsBinaryGroup (QuaternionGroup 2) :=
  isBinaryGroup_iff_existsUnique_sq_eq_one.mpr ⟨QuaternionGroup.a 2, by decide, by decide⟩

/-- `ZMod 3` is not an additive binary group. -/
theorem not_isAddBinaryGroup_zmod_three : ¬ IsAddBinaryGroup (ZMod 3) := by
  rw [isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero]
  rintro ⟨x, ⟨hxne, hx2⟩, _⟩
  revert x hxne hx2
  decide

/-- The Klein four-group `ZMod 2 × ZMod 2` is not an additive binary group (it has three
involutions). -/
theorem not_isAddBinaryGroup_zmod_two_prod : ¬ IsAddBinaryGroup (ZMod 2 × ZMod 2) := by
  rw [isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero]
  rintro ⟨x, _, huniq⟩
  have h1 : ((1 : ZMod 2), (0 : ZMod 2)) = x := huniq (1, 0) (by decide)
  have h2 : ((0 : ZMod 2), (1 : ZMod 2)) = x := huniq (0, 1) (by decide)
  exact absurd (h1.trans h2.symm) (by decide)

/-- The dihedral group $D_6$ (`DihedralGroup 3`) is not a binary group (it has three
reflections of order $2$). -/
theorem not_isBinaryGroup_dihedralGroup_three : ¬ IsBinaryGroup (DihedralGroup 3) := by
  rw [isBinaryGroup_iff_existsUnique_sq_eq_one]
  rintro ⟨x, _, huniq⟩
  have h1 : DihedralGroup.sr (0 : ZMod 3) = x := huniq (DihedralGroup.sr 0) (by decide)
  have h2 : DihedralGroup.sr (1 : ZMod 3) = x := huniq (DihedralGroup.sr 1) (by decide)
  exact absurd (h1.trans h2.symm) (by decide)

end SmallBinary

/-! ### 3. Small R-Sequenceability Witnesses -/

section SmallRSequenceable

/-- `ZMod 3` is additively R-sequenceable via `![1, 2]`. -/
theorem isAddRSequenceable_zmod_three : IsAddRSequenceable (ZMod 3) :=
  ⟨2, ![1, 2], (isAddRSequencing_iff_of_card_eq (by decide) _).mpr
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- `ZMod 5` is additively R-sequenceable via `![1, 2, 4, 3]`. -/
theorem isAddRSequenceable_zmod_five : IsAddRSequenceable (ZMod 5) :=
  ⟨4, ![1, 2, 4, 3], (isAddRSequencing_iff_of_card_eq (by decide) _).mpr
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- The Klein four-group `ZMod 2 × ZMod 2` is additively R-sequenceable via
`![(1, 0), (0, 1), (1, 1)]`. -/
theorem isAddRSequenceable_zmod_two_prod : IsAddRSequenceable (ZMod 2 × ZMod 2) :=
  ⟨3, ![(1, 0), (0, 1), (1, 1)], (isAddRSequencing_iff_of_card_eq (by decide) _).mpr
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- `ZMod 2` is not additively R-sequenceable (the unique cyclic difference of a length-1 sequence
is `0`). -/
theorem not_isAddRSequenceable_zmod_two : ¬ IsAddRSequenceable (ZMod 2) := by
  rintro ⟨m, g, hg⟩
  have hm : m = 1 := by
    have hcard := hg.card_eq
    have hc : Fintype.card (ZMod 2) = 2 := by decide
    omega
  subst hm
  refine hg.addRConsecutiveDiff_ne_zero 0 ?_
  rw [addRConsecutiveDiff_apply]
  have hidx : (⟨((0 : Fin 1).1 + 1) % 1, Nat.mod_lt _ Nat.one_pos⟩ : Fin 1) = 0 :=
    Subsingleton.elim _ _
  rw [hidx, neg_add_cancel]

end SmallRSequenceable

/-! ### 4. Small Abelian Terrace Witnesses -/

section SmallAbelianTerraced

/-- `ZMod 2` is additively terraced. -/
theorem isAddTerraced_zmod_two : IsAddTerraced (ZMod 2) :=
  isAddSequenceable_zmod_two.isAddTerraced

/-- `ZMod 3` is additively terraced via `![0, 1, 2]`. -/
theorem isAddTerraced_zmod_three : IsAddTerraced (ZMod 3) :=
  ⟨3, ![0, 1, 2], (isAddTerrace_iff_card_filter _).mpr
    ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩,
      by decide, by decide⟩⟩

/-- The Klein four-group `ZMod 2 × ZMod 2` is not additively terraced. -/
theorem not_isAddTerraced_zmod_two_prod : ¬ IsAddTerraced (ZMod 2 × ZMod 2) := by
  have h2 : ∀ x : ZMod 2 × ZMod 2, 2 • x = 0 := by decide
  rw [isAddTerraced_iff_isAddSequenceable_of_two_nsmul_eq_zero h2]
  exact not_isAddSequenceable_zmod_two_prod

end SmallAbelianTerraced

/-! ### 5. Non-Sequenceability of $D_6$, $D_8$, and $Q_8$ -/

section NonSequenceableSmallNonabelian

private def canExtendSequencing {G : Type*} [Group G] [DecidableEq G]
    (elems : List G) : ℕ → G → List G → List G → Bool
  | 0, _, _, _ => true
  | rem + 1, last, usedVals, usedQuots =>
      elems.any fun x ↦
        let q := last⁻¹ * x
        if x ∈ usedVals ∨ q ∈ usedQuots then false
        else canExtendSequencing elems rem x (x :: usedVals) (q :: usedQuots)

private lemma canExtendSequencing_of_seq {G : Type*} [Group G] [DecidableEq G]
    (elems : List G) (helems : ∀ x : G, x ∈ elems) {n : ℕ} (g : Fin n → G)
    (hbij : Function.Bijective g) (hqbij : Function.Bijective (consecutiveQuotient g)) :
    ∀ (rem k : ℕ) (hk : k < n) (_ : k + 1 + rem = n)
      (usedVals usedQuots : List G),
      (∀ x ∈ usedVals, ∃ i : Fin n, i.1 ≤ k ∧ g i = x) →
      (∀ q ∈ usedQuots, ∃ i : Fin n, i.1 ≤ k ∧ consecutiveQuotient g i = q) →
      canExtendSequencing elems rem (g ⟨k, hk⟩) usedVals usedQuots = true
  | 0, _, _, _, _, _, _, _ => rfl
  | rem + 1, k, hk, hrem, usedVals, usedQuots, hvals, hquots => by
    dsimp only [canExtendSequencing]
    rw [List.any_eq_true]
    have hk1 : k + 1 < n := by omega
    refine ⟨g ⟨k + 1, hk1⟩, helems _, ?_⟩
    have hx_not : g ⟨k + 1, hk1⟩ ∉ usedVals := fun hmem ↦ by
      obtain ⟨i, hi_le, hi_eq⟩ := hvals _ hmem
      have : i.1 = k + 1 := congr_arg Fin.val (hbij.1 hi_eq)
      omega
    have hq_eq := consecutiveQuotient_mk_succ g hk1
    have hq_not : (g ⟨k, hk⟩)⁻¹ * g ⟨k + 1, hk1⟩ ∉ usedQuots := fun hmem ↦ by
      obtain ⟨i, hi_le, hi_eq⟩ := hquots _ hmem
      have : i.1 = k + 1 := congr_arg Fin.val (hqbij.1 (hi_eq.trans hq_eq.symm))
      omega
    have hcond : ¬ (g ⟨k + 1, hk1⟩ ∈ usedVals ∨ (g ⟨k, hk⟩)⁻¹ * g ⟨k + 1, hk1⟩ ∈ usedQuots) :=
      fun h ↦ h.elim hx_not hq_not
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine canExtendSequencing_of_seq elems helems g hbij hqbij rem (k + 1) hk1 (by omega)
      (g ⟨k + 1, hk1⟩ :: usedVals) ((g ⟨k, hk⟩)⁻¹ * g ⟨k + 1, hk1⟩ :: usedQuots) ?_ ?_
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨⟨k + 1, hk1⟩, le_rfl, rfl⟩
      · obtain ⟨i, hi_le, hi_eq⟩ := hvals y hy'
        exact ⟨i, Nat.le_succ_of_le hi_le, hi_eq⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨⟨k + 1, hk1⟩, le_rfl, hq_eq⟩
      · obtain ⟨i, hi_le, hi_eq⟩ := hquots r hr'
        exact ⟨i, Nat.le_succ_of_le hi_le, hi_eq⟩

private theorem not_isSequenceable_of_canExtendSequencing_eq_false
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (elems : List G) (helems : ∀ x : G, x ∈ elems)
    (hcard : 0 < Fintype.card G)
    (hfalse : canExtendSequencing elems (Fintype.card G - 1) 1 [1] [1] = false) :
    ¬ IsSequenceable G := by
  intro hseq
  obtain ⟨g, hg⟩ := isSequenceable_iff_exists_fin_card.mp hseq
  have htrue : canExtendSequencing elems (Fintype.card G - 1) 1 [1] [1] = true := by
    have h0 := canExtendSequencing_of_seq elems helems g hg.bijective
      hg.consecutiveQuotient_bijective (Fintype.card G - 1) 0 hcard (by omega) [1] [1]
      (fun x hx ↦ ⟨⟨0, hcard⟩, le_rfl, List.mem_singleton.mp hx ▸ hg.apply_zero⟩)
      (fun q hq ↦ ⟨⟨0, hcard⟩, le_rfl, List.mem_singleton.mp hq ▸
        consecutiveQuotient_mk_zero g hcard⟩)
    rwa [hg.apply_zero] at h0
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private def dihedralGroupThreeElems : List (DihedralGroup 3) :=
  [DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2,
   DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2]

private def dihedralGroupFourElems : List (DihedralGroup 4) :=
  [DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.r 3,
   DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2, DihedralGroup.sr 3]

private def quaternionGroupTwoElems : List (QuaternionGroup 2) :=
  [QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3,
   QuaternionGroup.xa 0, QuaternionGroup.xa 1, QuaternionGroup.xa 2, QuaternionGroup.xa 3]

/-- The dihedral group $D_6$ (`DihedralGroup 3`) of order $6$ is not sequenceable. -/
theorem not_isSequenceable_dihedralGroup_three : ¬ IsSequenceable (DihedralGroup 3) := by
  refine not_isSequenceable_of_canExtendSequencing_eq_false dihedralGroupThreeElems
    (by decide) (by decide) ?_
  rw [show Fintype.card (DihedralGroup 3) = 6 by decide]
  decide

/-- The dihedral group $D_8$ (`DihedralGroup 4`) of order $8$ is not sequenceable. -/
theorem not_isSequenceable_dihedralGroup_four : ¬ IsSequenceable (DihedralGroup 4) := by
  refine not_isSequenceable_of_canExtendSequencing_eq_false dihedralGroupFourElems
    (by decide) (by decide) ?_
  rw [show Fintype.card (DihedralGroup 4) = 8 by decide]
  decide

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) of order $8$ is not sequenceable. -/
theorem not_isSequenceable_quaternionGroup_two : ¬ IsSequenceable (QuaternionGroup 2) := by
  refine not_isSequenceable_of_canExtendSequencing_eq_false quaternionGroupTwoElems
    (by decide) (by decide) ?_
  rw [show Fintype.card (QuaternionGroup 2) = 8 by decide]
  decide

end NonSequenceableSmallNonabelian

/-! ### 6. Explicit Normalized Terraces for $D_6$, $D_8$, and $Q_8$ -/

section SmallNonabelianTerraces

private lemma isNormalizedTerrace_of_decide {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n : ℕ} {g : Fin n → G} (hn : 0 < n) (hg0 : g ⟨0, hn⟩ = 1)
    (hinj : Function.Injective g) (hcard : n = Fintype.card G)
    (h2 : ∀ a : G, a ^ 2 ≠ 1 →
      (Finset.univ.filter
        (fun i : Fin n ↦ consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹)).card = 2)
    (h1 : ∀ a : G, a ^ 2 = 1 →
      (Finset.univ.filter (fun i : Fin n ↦ consecutiveQuotient g i = a)).card = 1) :
    IsNormalizedTerrace g :=
  ⟨hn, hg0, (isTerrace_iff_card_filter g).mpr
    ⟨(Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, (Fintype.card_fin n).trans hcard⟩,
      h2, h1⟩⟩

/-- Explicit normalized terrace of length $6$ in $D_6$ (`DihedralGroup 3`). -/
def dihedralGroupThreeTerrace : Fin 6 → DihedralGroup 3 :=
  ![DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.sr 0,
    DihedralGroup.r 2, DihedralGroup.sr 1, DihedralGroup.sr 2]

@[simp, grind =]
lemma dihedralGroupThreeTerrace_zero : dihedralGroupThreeTerrace 0 = 1 := rfl

/-- `dihedralGroupThreeTerrace` is a normalized terrace of `DihedralGroup 3`. -/
theorem isNormalizedTerrace_dihedralGroupThreeTerrace :
    IsNormalizedTerrace dihedralGroupThreeTerrace :=
  isNormalizedTerrace_of_decide (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The dihedral group $D_6$ (`DihedralGroup 3`) is terraced. -/
theorem isTerraced_dihedralGroup_three : IsTerraced (DihedralGroup 3) :=
  ⟨6, dihedralGroupThreeTerrace, isNormalizedTerrace_dihedralGroupThreeTerrace.isTerrace⟩

/-- Explicit normalized terrace of length $8$ in $D_8$ (`DihedralGroup 4`). -/
def dihedralGroupFourTerrace : Fin 8 → DihedralGroup 4 :=
  ![DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.sr 0, DihedralGroup.r 3,
    DihedralGroup.sr 3, DihedralGroup.sr 1, DihedralGroup.sr 2, DihedralGroup.r 2]

@[simp, grind =]
lemma dihedralGroupFourTerrace_zero : dihedralGroupFourTerrace 0 = 1 := rfl

/-- `dihedralGroupFourTerrace` is a normalized terrace of `DihedralGroup 4`. -/
theorem isNormalizedTerrace_dihedralGroupFourTerrace :
    IsNormalizedTerrace dihedralGroupFourTerrace :=
  isNormalizedTerrace_of_decide (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The dihedral group $D_8$ (`DihedralGroup 4`) is terraced. -/
theorem isTerraced_dihedralGroup_four : IsTerraced (DihedralGroup 4) :=
  ⟨8, dihedralGroupFourTerrace, isNormalizedTerrace_dihedralGroupFourTerrace.isTerrace⟩

/-- Explicit normalized terrace of length $8$ in $Q_8$ (`QuaternionGroup 2`). -/
def quaternionGroupTwoTerrace : Fin 8 → QuaternionGroup 2 :=
  ![QuaternionGroup.a 0, QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.a 3,
    QuaternionGroup.xa 1, QuaternionGroup.xa 3, QuaternionGroup.xa 2, QuaternionGroup.a 2]

@[simp, grind =]
lemma quaternionGroupTwoTerrace_zero : quaternionGroupTwoTerrace 0 = 1 := rfl

/-- `quaternionGroupTwoTerrace` is a normalized terrace of `QuaternionGroup 2`. -/
theorem isNormalizedTerrace_quaternionGroupTwoTerrace :
    IsNormalizedTerrace quaternionGroupTwoTerrace :=
  isNormalizedTerrace_of_decide (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) is terraced. -/
theorem isTerraced_quaternionGroup_two : IsTerraced (QuaternionGroup 2) :=
  ⟨8, quaternionGroupTwoTerrace, isNormalizedTerrace_quaternionGroupTwoTerrace.isTerrace⟩

end SmallNonabelianTerraces
