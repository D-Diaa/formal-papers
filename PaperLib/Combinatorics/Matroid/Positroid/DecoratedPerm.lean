module

public import PaperLib.Combinatorics.Matroid.Positroid.BoundedAffine
public import PaperLib.Combinatorics.Matroid.Positroid.CyclicInterval
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Decorated Permutations, Cyclic Orders, and Grassmann Necklaces

Cyclically shifted linear orders, cyclic intervals, and cyclic Gale dominance on `Fin n`,
Postnikov's Grassmann necklaces and decorated permutations, the Knutson–Lam–Speyer equivalence
`PaperLib.Matroid.DecoratedPerm n ≃ PaperLib.BoundedAffinePerm n` preserving rank and Grassmann
necklaces, and Postnikov's mutually-inverse bijection between decorated permutations and Grassmann
necklaces.

## Main declarations

- `PaperLib.Fin.CyclicLe`, `PaperLib.Fin.CyclicLt`, `PaperLib.Fin.cyclicIcc`,
  `PaperLib.Fin.cyclicIoc`, `PaperLib.Fin.mem_cyclicIoc_iff_cyclicLt`,
  `PaperLib.Fin.cyclicIcc_eq_ite`, `PaperLib.Fin.card_cyclicIcc`,
  `PaperLib.Fin.isCyclicInterval_coe_cyclicIcc`: cyclically shifted orders `<_i` on `Fin n`,
  closed and half-open cyclic intervals, and anti-exceedance duality
  `x ∈ cyclicIoc a b ↔ CyclicLt x b a`.
- `PaperLib.Finset.CyclicGaleLe`, `PaperLib.Finset.cyclicGaleLe_zero_iff`,
  `PaperLib.Finset.cyclicGaleLe_iff_card_inter_cyclicIcc`: cyclically shifted Gale dominance `≤_i`.
- `PaperLib.Matroid.GrassmannNecklace`,
  `PaperLib.Matroid.GrassmannNecklace.sdiff_eq_singleton_of_rotate_ne`,
  `PaperLib.Matroid.GrassmannNecklace.existsUnique_of_rotate_ne`: Grassmann necklaces of type
  `(k, n)`.
- `PaperLib.Matroid.DecoratedPerm`, `PaperLib.Matroid.DecoratedPerm.IsLoop`,
  `PaperLib.Matroid.DecoratedPerm.IsColoop`, `PaperLib.Matroid.DecoratedPerm.trichotomy`,
  `PaperLib.Matroid.DecoratedPerm.dual`, `PaperLib.Matroid.DecoratedPerm.unif`,
  `PaperLib.Matroid.DecoratedPerm.antiExceedance`, `PaperLib.Matroid.DecoratedPerm.rank`,
  `PaperLib.Matroid.DecoratedPerm.equivBoundedAffinePerm`,
  `PaperLib.Matroid.DecoratedPerm.toGrassmannNecklace`,
  `PaperLib.Matroid.GrassmannNecklace.toDecoratedPerm`,
  `PaperLib.Matroid.DecoratedPerm.toDecoratedPerm_toGrassmannNecklace`,
  `PaperLib.Matroid.GrassmannNecklace.antiExceedance_toDecoratedPerm`: decorated permutations,
  equivalence with bounded affine permutations, and Postnikov's Grassmann necklace bijection.
-/

public section

open Function

/-! ### 1. Cyclic Orders, Cyclic Intervals, and Cyclic Gale Dominance -/

namespace PaperLib.Fin

section CyclicOrder

variable {n : ℕ}

private lemma val_finCycle_symm (i x : Fin n) :
    ((finCycle i).symm x).val = if i ≤ x then x.val - i.val else x.val + n - i.val := by
  match n with
  | 0 => exact i.elim0
  | m + 1 =>
    change (x - i).val = _; rw [Fin.val_sub]; split_ifs with hix
    · have hle : i.val ≤ x.val := hix
      rw [show m + 1 - i.val + x.val = (x.val - i.val) + 1 * (m + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · have hlt : x.val < i.val := lt_of_not_ge hix
      rw [show m + 1 - i.val + x.val = x.val + (m + 1) - i.val by omega,
        Nat.mod_eq_of_lt (by omega)]

/-- The cyclically shifted weak linear order `≤_i` on `Fin n` with minimum element `i`. -/
def CyclicLe (i x y : Fin n) : Prop := (finCycle i).symm x ≤ (finCycle i).symm y

/-- The cyclically shifted strict linear order `<_i` on `Fin n` with minimum element `i`. -/
def CyclicLt (i x y : Fin n) : Prop := (finCycle i).symm x < (finCycle i).symm y

theorem cyclicLe_def (i x y : Fin n) :
    CyclicLe i x y ↔ (finCycle i).symm x ≤ (finCycle i).symm y := Iff.rfl

theorem cyclicLt_def (i x y : Fin n) :
    CyclicLt i x y ↔ (finCycle i).symm x < (finCycle i).symm y := Iff.rfl

/-- Decidability of `PaperLib.Fin.CyclicLe i`. -/
instance instDecidableRelCyclicLe (i : Fin n) : DecidableRel (CyclicLe i) :=
  fun x y ↦ inferInstanceAs (Decidable ((finCycle i).symm x ≤ (finCycle i).symm y))

/-- Decidability of `PaperLib.Fin.CyclicLt i`. -/
instance instDecidableRelCyclicLt (i : Fin n) : DecidableRel (CyclicLt i) :=
  fun x y ↦ inferInstanceAs (Decidable ((finCycle i).symm x < (finCycle i).symm y))

@[refl, simp] theorem CyclicLe.refl (i x : Fin n) : CyclicLe i x x := le_rfl

theorem CyclicLe.antisymm {i x y : Fin n} (hxy : CyclicLe i x y) (hyx : CyclicLe i y x) : x = y :=
  (finCycle i).symm.injective (le_antisymm hxy hyx)

@[trans] theorem CyclicLe.trans {i x y z : Fin n} (hxy : CyclicLe i x y) (hyz : CyclicLe i y z) :
    CyclicLe i x z := le_trans hxy hyz

theorem cyclicLe_total (i x y : Fin n) : CyclicLe i x y ∨ CyclicLe i y x := le_total _ _

theorem cyclicLt_iff_le_not_le (i x y : Fin n) :
    CyclicLt i x y ↔ CyclicLe i x y ∧ ¬ CyclicLe i y x := lt_iff_le_not_ge

theorem cyclicLt_iff_le_and_ne (i x y : Fin n) :
    CyclicLt i x y ↔ CyclicLe i x y ∧ x ≠ y := by
  rw [cyclicLt_def, cyclicLe_def, lt_iff_le_and_ne, ne_eq, (finCycle i).symm.injective.eq_iff]

@[simp] theorem not_cyclicLe {i x y : Fin n} : ¬ CyclicLe i x y ↔ CyclicLt i y x := not_le

@[simp] theorem not_cyclicLt {i x y : Fin n} : ¬ CyclicLt i x y ↔ CyclicLe i y x := not_lt

@[simp] theorem cyclicLt_irrefl (i x : Fin n) : ¬ CyclicLt i x x := lt_irrefl _

@[simp] theorem cyclicLe_zero_iff [NeZero n] (x y : Fin n) : CyclicLe 0 x y ↔ x ≤ y := by
  simp [CyclicLe]

@[simp] theorem cyclicLt_zero_iff [NeZero n] (x y : Fin n) : CyclicLt 0 x y ↔ x < y := by
  simp [CyclicLt]

@[simp] theorem cyclicLe_self_left (i x : Fin n) : CyclicLe i i x := by
  have := NeZero.of_pos i.pos; simp [CyclicLe]

/-- Every `x : Fin n` is bounded above by `j` in the cyclic order based at `finRotate n j`. -/
theorem cyclicLe_pred_right (j x : Fin n) : CyclicLe (finRotate n j) x j := by
  match n with
  | 0 => exact j.elim0
  | m + 1 =>
    rw [cyclicLe_def, Fin.le_def, val_finCycle_symm, val_finCycle_symm]
    simp only [Fin.le_def, coe_finRotate j, Fin.ext_iff, Fin.val_last]; split_ifs <;> omega

/-- The closed cyclic interval `[a, b]_cyc` in `Fin n`. -/
def cyclicIcc (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun x ↦ CyclicLe a x b

theorem cyclicIcc_def (a b : Fin n) :
    cyclicIcc a b = Finset.univ.filter (fun x ↦ CyclicLe a x b) := by exact Eq.refl _

@[simp, grind =] theorem mem_cyclicIcc {a b x : Fin n} : x ∈ cyclicIcc a b ↔ CyclicLe a x b := by
  simp [cyclicIcc]

theorem left_mem_cyclicIcc (a b : Fin n) : a ∈ cyclicIcc a b :=
  mem_cyclicIcc.mpr (cyclicLe_self_left a b)

theorem right_mem_cyclicIcc (a b : Fin n) : b ∈ cyclicIcc a b :=
  mem_cyclicIcc.mpr (CyclicLe.refl a b)

@[simp] theorem cyclicIcc_self (a : Fin n) : cyclicIcc a a = {a} := by
  ext x; simp only [mem_cyclicIcc, Finset.mem_singleton]
  exact ⟨fun h ↦ h.antisymm (cyclicLe_self_left a x), fun h ↦ h ▸ CyclicLe.refl a a⟩

/-- Explicit decomposition of `PaperLib.Fin.cyclicIcc a b` into standard intervals on `Fin n`. -/
theorem cyclicIcc_eq_ite (a b : Fin n) :
    cyclicIcc a b = if a ≤ b then Finset.Icc a b else Finset.Ici a ∪ Finset.Iic b := by
  ext x; simp only [mem_cyclicIcc, CyclicLe, Fin.le_def, val_finCycle_symm]
  split_ifs <;>
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ici, Finset.mem_Iic, Fin.le_def] <;>
    omega

private lemma map_finCycle_symm_cyclicIcc (a b : Fin n) :
    (cyclicIcc a b).map (finCycle a).symm.toEmbedding = Finset.Iic ((finCycle a).symm b) := by
  have := NeZero.of_pos a.pos; ext r; simp [mem_cyclicIcc, CyclicLe]

/-- The cardinality of `PaperLib.Fin.cyclicIcc a b` is `((finCycle a).symm b).val + 1`. -/
theorem card_cyclicIcc (a b : Fin n) : (cyclicIcc a b).card = ((finCycle a).symm b).val + 1 := by
  rw [← (cyclicIcc a b).card_map (finCycle a).symm.toEmbedding, map_finCycle_symm_cyclicIcc,
    Fin.card_Iic]

/-- Every closed cyclic interval `PaperLib.Fin.cyclicIcc a b` is a `PaperLib.Fin.IsCyclicInterval`
as a set. -/
theorem isCyclicInterval_coe_cyclicIcc (a b : Fin n) :
    IsCyclicInterval (cyclicIcc a b : Set (Fin n)) := by
  refine Or.inr ⟨a, b, ?_⟩; rw [cyclicIcc_eq_ite]; split_ifs <;> simp

/-- The half-open cyclic interval `(a, b]_cyc := [a, b]_cyc \ {a}` (empty when `a = b`). -/
def cyclicIoc (a b : Fin n) : Finset (Fin n) := (cyclicIcc a b).erase a

theorem cyclicIoc_def (a b : Fin n) : cyclicIoc a b = (cyclicIcc a b).erase a := by exact Eq.refl _

@[simp, grind =] theorem mem_cyclicIoc {a b x : Fin n} :
    x ∈ cyclicIoc a b ↔ x ≠ a ∧ CyclicLe a x b := by simp [cyclicIoc]

/-- **Cyclic interval anti-exceedance duality**: `x ∈ (a, b]_cyc` iff `b <_x a`. -/
theorem mem_cyclicIoc_iff_cyclicLt {a b x : Fin n} : x ∈ cyclicIoc a b ↔ CyclicLt x b a := by
  simp only [mem_cyclicIoc, ne_eq, Fin.ext_iff, CyclicLe, CyclicLt, Fin.le_def, Fin.lt_def,
    val_finCycle_symm]; split_ifs <;> omega

@[simp] theorem cyclicIoc_self (a : Fin n) : cyclicIoc a a = ∅ := by simp [cyclicIoc_def]

/-- The cardinality of `PaperLib.Fin.cyclicIoc a b` is `((finCycle a).symm b).val`. -/
theorem card_cyclicIoc (a b : Fin n) : (cyclicIoc a b).card = ((finCycle a).symm b).val := by
  rw [cyclicIoc_def, Finset.card_erase_of_mem (left_mem_cyclicIcc a b), card_cyclicIcc]; simp

/-- Inserting `a` into `PaperLib.Fin.cyclicIoc a b` recovers `PaperLib.Fin.cyclicIcc a b`. -/
theorem cyclicIcc_eq_insert_cyclicIoc (a b : Fin n) : cyclicIcc a b = insert a (cyclicIoc a b) :=
  (Finset.insert_erase (left_mem_cyclicIcc a b)).symm

end CyclicOrder

end PaperLib.Fin

namespace PaperLib.Finset

open _root_.Finset

section CyclicGaleOrder

variable {n : ℕ}

/-- **Cyclically shifted Gale order** `A ≤_i B` on `Finset (Fin n)`. -/
def CyclicGaleLe (i : Fin n) (A B : Finset (Fin n)) : Prop :=
  (A.map (finCycle i).symm.toEmbedding).GaleLe (B.map (finCycle i).symm.toEmbedding)

theorem cyclicGaleLe_def (i : Fin n) (A B : Finset (Fin n)) :
    CyclicGaleLe i A B ↔
      (A.map (finCycle i).symm.toEmbedding).GaleLe (B.map (finCycle i).symm.toEmbedding) := Iff.rfl

/-- Decidability of `PaperLib.Finset.CyclicGaleLe i A B`. -/
instance instDecidableCyclicGaleLe (i : Fin n) (A B : Finset (Fin n)) :
    Decidable (CyclicGaleLe i A B) :=
  decidable_of_iff _ ((cyclicGaleLe_def i A B).trans (Finset.galeLe_iff_card_filter_le _ _)).symm

@[refl] theorem CyclicGaleLe.refl (i : Fin n) (A : Finset (Fin n)) : CyclicGaleLe i A A :=
  GaleLe.refl _

@[trans] theorem CyclicGaleLe.trans {i : Fin n} {A B C : Finset (Fin n)} (hAB : CyclicGaleLe i A B)
    (hBC : CyclicGaleLe i B C) : CyclicGaleLe i A C := GaleLe.trans hAB hBC

theorem CyclicGaleLe.antisymm {i : Fin n} {A B : Finset (Fin n)} (hAB : CyclicGaleLe i A B)
    (hBA : CyclicGaleLe i B A) : A = B :=
  Finset.map_injective (finCycle i).symm.toEmbedding (GaleLe.antisymm hAB hBA)

theorem CyclicGaleLe.card_eq {i : Fin n} {A B : Finset (Fin n)} (h : CyclicGaleLe i A B) :
    A.card = B.card := by simpa using GaleLe.card_eq h

/-- At basepoint `0`, `PaperLib.Finset.CyclicGaleLe 0` coincides with standard `Finset.GaleLe`. -/
@[simp] theorem cyclicGaleLe_zero_iff [NeZero n] (A B : Finset (Fin n)) :
    CyclicGaleLe 0 A B ↔ A.GaleLe B := by
  have hmap : ∀ S : Finset (Fin n), S.map (finCycle (0 : Fin n)).symm.toEmbedding = S :=
    fun S ↦ by ext x; simp
  rw [cyclicGaleLe_def, hmap, hmap]

/-- **Threshold-count characterization of `PaperLib.Finset.CyclicGaleLe`**: `A ≤_i B` iff
`|A| = |B|` and `|B ∩ [i, j]_cyc| ≤ |A ∩ [i, j]_cyc|` for every `j : Fin n`. -/
theorem cyclicGaleLe_iff_card_inter_cyclicIcc (i : Fin n) (A B : Finset (Fin n)) :
    CyclicGaleLe i A B ↔ A.card = B.card ∧
      ∀ j : Fin n, (B ∩ Fin.cyclicIcc i j).card ≤ (A ∩ Fin.cyclicIcc i j).card := by
  have := NeZero.of_pos i.pos
  rw [cyclicGaleLe_def, galeLe_iff_card_filter_le, card_map, card_map]
  have hcnt : ∀ (S : Finset (Fin n)) (j : Fin n),
      ((S.map (finCycle i).symm.toEmbedding).filter (· ≤ (finCycle i).symm j)).card =
        (S ∩ Fin.cyclicIcc i j).card := fun S j ↦ by
    rw [← (S ∩ Fin.cyclicIcc i j).card_map (finCycle i).symm.toEmbedding]
    congr 1; ext r; simp [Fin.mem_cyclicIcc, Fin.CyclicLe]
  refine and_congr_right fun _ ↦ ⟨fun hall j ↦ ?_, fun hall m ↦ ?_⟩
  · simpa only [hcnt] using hall ((finCycle i).symm j)
  · simpa only [← hcnt, Equiv.symm_apply_apply] using hall (finCycle i m)

end CyclicGaleOrder

end PaperLib.Finset

/-! ### 2. Grassmann Necklaces -/

namespace PaperLib.Matroid

/-- A **Grassmann necklace** of type `(k, n)` (Postnikov) is an `n`-tuple `(I_0, ..., I_{n-1})` of
`k`-element subsets of `Fin n` satisfying the cyclic replacement axiom at every `i : Fin n`. -/
structure GrassmannNecklace (k n : ℕ) where
  /-- Component `k`-subsets indexed by `Fin n`. -/
  sets : Fin n → Finset (Fin n)
  /-- Every component has cardinality `k`. -/
  card_eq : ∀ i : Fin n, (sets i).card = k
  /-- Necklace transition when `i ∈ sets i`: `sets (finRotate n i)` replaces `i` by some `j`. -/
  step_mem : ∀ i : Fin n, i ∈ sets i →
    ∃ j : Fin n, sets (finRotate n i) = insert j ((sets i).erase i)
  /-- Necklace transition when `i ∉ sets i`: `sets (finRotate n i) = sets i`. -/
  step_notMem : ∀ i : Fin n, i ∉ sets i → sets (finRotate n i) = sets i

namespace GrassmannNecklace

variable {k n : ℕ}

/-- `FunLike` coercion evaluating a Grassmann necklace at `i : Fin n`. -/
instance instFunLike : FunLike (GrassmannNecklace k n) (Fin n) (Finset (Fin n)) where
  coe I := I.sets
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr

@[simp, grind =] theorem sets_apply (I : GrassmannNecklace k n) (i : Fin n) : I.sets i = I i := by
  exact Eq.refl _

@[ext] theorem ext {I₁ I₂ : GrassmannNecklace k n} (h : ∀ i : Fin n, I₁ i = I₂ i) : I₁ = I₂ :=
  DFunLike.ext I₁ I₂ h

/-- Decidable equality on `GrassmannNecklace k n`. -/
instance instDecidableEq : DecidableEq (GrassmannNecklace k n) :=
  fun I₁ I₂ ↦ decidable_of_iff (∀ i, I₁ i = I₂ i) ⟨ext, fun h _ ↦ h ▸ rfl⟩

@[simp] theorem card_apply (I : GrassmannNecklace k n) (i : Fin n) : (I i).card = k := I.card_eq i

/-- For nonempty ground set `Fin n` (`[NeZero n]`), any `GrassmannNecklace k n` has `k ≤ n`. -/
theorem le_of_nonempty [NeZero n] (I : GrassmannNecklace k n) : k ≤ n := by
  simpa using Finset.card_le_univ (I 0)

/-- If `I (finRotate n i) ≠ I i`, then necessarily `i ∈ I i`. -/
theorem mem_of_rotate_ne (I : GrassmannNecklace k n) {i : Fin n}
    (hne : I (finRotate n i) ≠ I i) : i ∈ I i := by
  by_contra hni; exact hne (I.step_notMem i hni)

/-- If `I (finRotate n i) ≠ I i` and `I (finRotate n i) = insert j ((I i).erase i)`, then `j ∉ I i`,
`j ≠ i`, `I (finRotate n i) \ I i = {j}`, and `I i \ I (finRotate n i) = {i}`. -/
theorem sdiff_eq_singleton_of_rotate_ne (I : GrassmannNecklace k n) {i j : Fin n}
    (hne : I (finRotate n i) ≠ I i) (hj : I (finRotate n i) = insert j ((I i).erase i)) :
    j ∉ I i ∧ j ≠ i ∧ I (finRotate n i) \ I i = {j} ∧ I i \ I (finRotate n i) = {i} := by
  have hi : i ∈ I i := I.mem_of_rotate_ne hne
  have hj_notMem : j ∉ I i := fun hjI ↦ by
    by_cases hji : j = i
    · subst hji; exact hne (hj.trans (Finset.insert_erase hi))
    · have hcard := congr_arg Finset.card
        (hj.trans (Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨hji, hjI⟩)))
      rw [I.card_apply, Finset.card_erase_of_mem hi, I.card_apply] at hcard
      have : 0 < k := I.card_apply i ▸ Finset.card_pos.mpr ⟨i, hi⟩; omega
  have hji : j ≠ i := fun h ↦ hj_notMem (h ▸ hi)
  refine ⟨hj_notMem, hji, ?_, ?_⟩ <;> ext x <;>
    simp only [hj, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  · exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right fun h ↦ hnx h.2,
      by rintro rfl; exact ⟨Or.inl rfl, hj_notMem⟩⟩
  · exact ⟨fun ⟨hx, hnx⟩ ↦ by by_contra hxi; exact hnx (Or.inr ⟨hxi, hx⟩),
      by rintro rfl; exact ⟨hi, fun h ↦ h.elim hji.symm fun hc ↦ hc.1 rfl⟩⟩

/-- If `I (finRotate n i) ≠ I i`, then `i ∉ I (finRotate n i)`. -/
theorem notMem_rotate_of_rotate_ne (I : GrassmannNecklace k n) {i : Fin n}
    (hne : I (finRotate n i) ≠ I i) : i ∉ I (finRotate n i) := by
  obtain ⟨j, hj⟩ := I.step_mem i (I.mem_of_rotate_ne hne)
  rw [sets_apply, sets_apply] at hj
  exact (Finset.mem_sdiff.mp ((I.sdiff_eq_singleton_of_rotate_ne hne hj).2.2.2 ▸
    Finset.mem_singleton_self i)).2

/-- Uniqueness of the replacement element `j` when `I (finRotate n i) ≠ I i`. -/
theorem existsUnique_of_rotate_ne (I : GrassmannNecklace k n) {i : Fin n}
    (hne : I (finRotate n i) ≠ I i) :
    ∃! j : Fin n, I (finRotate n i) = insert j ((I i).erase i) := by
  obtain ⟨j, hj⟩ := I.step_mem i (I.mem_of_rotate_ne hne)
  rw [sets_apply, sets_apply] at hj
  refine ⟨j, hj, fun j' hj' ↦ Finset.singleton_injective ?_⟩
  rw [← (I.sdiff_eq_singleton_of_rotate_ne hne hj').2.2.1,
    (I.sdiff_eq_singleton_of_rotate_ne hne hj).2.2.1]

end GrassmannNecklace

/-! ### 3. Decorated Permutations, Bounded Affine Equivalence, and Postnikov's Bijection -/

/-- A **decorated permutation** of `Fin n` (Postnikov) is a permutation `toPerm` of `Fin n` equipped
with a fixed-point coloring `col : Fin n → ℤ` in `{-1, 0, 1}` with `col i = 0 ↔ toPerm i ≠ i`. -/
structure DecoratedPerm (n : ℕ) where
  /-- Underlying permutation of `Fin n`. -/
  toPerm : Equiv.Perm (Fin n)
  /-- Fixed-point coloring taking values in `{-1, 0, 1}`. -/
  col : Fin n → ℤ
  /-- Every color lies in `{-1, 0, 1}`. -/
  col_mem : ∀ i : Fin n, col i = -1 ∨ col i = 0 ∨ col i = 1
  /-- Unfixed points are precisely the color-`0` positions. -/
  col_eq_zero_iff : ∀ i : Fin n, col i = 0 ↔ toPerm i ≠ i

namespace DecoratedPerm

section BasicAPI

variable {n : ℕ}

@[ext] theorem ext {π₁ π₂ : DecoratedPerm n} (hperm : ∀ i : Fin n, π₁.toPerm i = π₂.toPerm i)
    (hcol : ∀ i : Fin n, π₁.col i = π₂.col i) : π₁ = π₂ := by
  cases π₁; cases π₂; simp only [mk.injEq]; exact ⟨Equiv.ext hperm, funext hcol⟩

/-- Decidable equality on `DecoratedPerm n`. -/
instance instDecidableEq : DecidableEq (DecoratedPerm n) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.toPerm = π₂.toPerm ∧ π₁.col = π₂.col)
    ⟨fun ⟨hp, hc⟩ ↦ ext (congr_fun (congr_arg DFunLike.coe hp)) (congr_fun hc),
      fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Position `i` is a *loop* (clockwise fixed point) of `π` if `π.col i = 1`. -/
def IsLoop (π : DecoratedPerm n) (i : Fin n) : Prop := π.col i = 1

/-- Position `i` is a *coloop* (counterclockwise fixed point) of `π` if `π.col i = -1`. -/
def IsColoop (π : DecoratedPerm n) (i : Fin n) : Prop := π.col i = -1

theorem isLoop_def {π : DecoratedPerm n} {i : Fin n} : π.IsLoop i ↔ π.col i = 1 := Iff.rfl

theorem isColoop_def {π : DecoratedPerm n} {i : Fin n} : π.IsColoop i ↔ π.col i = -1 := Iff.rfl

/-- Decidability of `DecoratedPerm.IsLoop`. -/
instance instDecidablePredIsLoop (π : DecoratedPerm n) : DecidablePred π.IsLoop :=
  fun i ↦ inferInstanceAs (Decidable (π.col i = 1))

/-- Decidability of `DecoratedPerm.IsColoop`. -/
instance instDecidablePredIsColoop (π : DecoratedPerm n) : DecidablePred π.IsColoop :=
  fun i ↦ inferInstanceAs (Decidable (π.col i = -1))

theorem IsLoop.toPerm_eq {π : DecoratedPerm n} {i : Fin n} (h : π.IsLoop i) : π.toPerm i = i := by
  by_contra hne; have h0 := (π.col_eq_zero_iff i).mpr hne; rw [isLoop_def] at h; omega

theorem IsLoop.symm_eq {π : DecoratedPerm n} {i : Fin n} (h : π.IsLoop i) :
    π.toPerm.symm i = i := π.toPerm.symm_apply_eq.mpr h.toPerm_eq.symm

theorem IsColoop.toPerm_eq {π : DecoratedPerm n} {i : Fin n} (h : π.IsColoop i) :
    π.toPerm i = i := by
  by_contra hne; have h0 := (π.col_eq_zero_iff i).mpr hne; rw [isColoop_def] at h; omega

theorem IsColoop.symm_eq {π : DecoratedPerm n} {i : Fin n} (h : π.IsColoop i) :
    π.toPerm.symm i = i := π.toPerm.symm_apply_eq.mpr h.toPerm_eq.symm

/-- Pointwise trichotomy: every `i : Fin n` is either unfixed by `π`, a loop, or a coloop. -/
theorem trichotomy (π : DecoratedPerm n) (i : Fin n) :
    π.toPerm i ≠ i ∨ π.IsLoop i ∨ π.IsColoop i := by
  rcases π.col_mem i with hm | h0 | hp
  · exact Or.inr (Or.inr hm)
  · exact Or.inl ((π.col_eq_zero_iff i).mp h0)
  · exact Or.inr (Or.inl hp)

/-- The **dual decorated permutation** `π.dual`, inverting `toPerm` and negating `col`. -/
def dual (π : DecoratedPerm n) : DecoratedPerm n where
  toPerm := π.toPerm.symm
  col i := -π.col i
  col_mem i := by rcases π.col_mem i with h | h | h <;> omega
  col_eq_zero_iff i := by
    rw [neg_eq_zero, π.col_eq_zero_iff, ne_eq, ne_eq, Equiv.symm_apply_eq, eq_comm]

@[simp, grind =] theorem dual_toPerm (π : DecoratedPerm n) : π.dual.toPerm = π.toPerm.symm := by
  exact Eq.refl _

@[simp, grind =] theorem dual_col (π : DecoratedPerm n) (i : Fin n) : π.dual.col i = -π.col i := by
  exact Eq.refl _

@[simp] theorem dual_dual (π : DecoratedPerm n) : π.dual.dual = π := by ext i <;> simp

@[simp] theorem isLoop_dual_iff (π : DecoratedPerm n) (i : Fin n) :
    π.dual.IsLoop i ↔ π.IsColoop i := by simp only [IsLoop, IsColoop, dual_col]; omega

@[simp] theorem isColoop_dual_iff (π : DecoratedPerm n) (i : Fin n) :
    π.dual.IsColoop i ↔ π.IsLoop i := by simp only [IsLoop, IsColoop, dual_col]; omega

/-- The decorated permutation representing the uniform matroid `U_{k, n}` (`k ≤ n`). -/
def unif (k n : ℕ) (hk : k ≤ n) : DecoratedPerm n :=
  if hk0 : k = 0 then
    { toPerm := Equiv.refl (Fin n), col := fun _ ↦ 1
      col_mem := fun _ ↦ Or.inr (Or.inr rfl), col_eq_zero_iff := fun _ ↦ by simp }
  else if hkn : k = n then
    { toPerm := Equiv.refl (Fin n), col := fun _ ↦ -1
      col_mem := fun _ ↦ Or.inl rfl, col_eq_zero_iff := fun _ ↦ by simp }
  else
    have hk_lt : k < n := lt_of_le_of_ne hk hkn
    { toPerm := finCycle ⟨k, hk_lt⟩, col := fun _ ↦ 0
      col_mem := fun _ ↦ Or.inr (Or.inl rfl)
      col_eq_zero_iff := fun _ ↦ by
        have := NeZero.of_pos (Nat.zero_lt_of_lt hk_lt)
        simp [finCycle_apply, Fin.ext_iff, hk0] }

/-- The `i`-th **anti-exceedance set** of `π : DecoratedPerm n`. -/
def antiExceedance (π : DecoratedPerm n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ Fin.CyclicLt i j (π.toPerm.symm j) ∨ π.col j = -1

theorem antiExceedance_def (π : DecoratedPerm n) (i : Fin n) :
    π.antiExceedance i =
      Finset.univ.filter (fun j : Fin n ↦ Fin.CyclicLt i j (π.toPerm.symm j) ∨ π.col j = -1) := by
  exact Eq.refl _

@[simp, grind =] theorem mem_antiExceedance (π : DecoratedPerm n) (i j : Fin n) :
    j ∈ π.antiExceedance i ↔ Fin.CyclicLt i j (π.toPerm.symm j) ∨ π.col j = -1 := by
  simp [antiExceedance]

/-- The **rank** (number of anti-exceedances) of `π : DecoratedPerm n`. -/
def rank (π : DecoratedPerm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ π.toPerm i < i ∨ π.col i = -1).card

theorem rank_def (π : DecoratedPerm n) :
    π.rank = (Finset.univ.filter fun i : Fin n ↦ π.toPerm i < i ∨ π.col i = -1).card := by
  exact Eq.refl _

theorem rank_le (π : DecoratedPerm n) : π.rank ≤ n := by
  simpa [rank_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ π.toPerm i < i ∨ π.col i = -1)

/-- Dual rank identity: `π.dual.rank + π.rank = n` for every `π : DecoratedPerm n`. -/
theorem rank_dual (π : DecoratedPerm n) : π.dual.rank + π.rank = n := by
  have hbij : π.dual.rank =
      (Finset.univ.filter fun i : Fin n ↦ ¬ (π.toPerm i < i ∨ π.col i = -1)).card := by
    rw [rank_def]
    refine Finset.card_bij (fun j _ ↦ π.toPerm.symm j) ?_
      (fun _ _ _ _ h ↦ π.toPerm.symm.injective h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dual_toPerm, dual_col, not_or,
        not_lt, Equiv.apply_symm_apply] at hj ⊢
      rcases hj with hlt | hcol
      · refine ⟨hlt.le, fun hc ↦ hlt.ne ?_⟩
        have hfix := IsColoop.toPerm_eq hc; rwa [Equiv.apply_symm_apply, eq_comm] at hfix
      · have hloop : π.IsLoop j := by simp [IsLoop]; omega
        rw [hloop.symm_eq, isLoop_def.mp hloop]; exact ⟨le_rfl, by decide⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi
      refine ⟨π.toPerm i, ?_, π.toPerm.symm_apply_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dual_toPerm, dual_col,
        Equiv.symm_apply_apply]
      rcases lt_or_eq_of_le hi.1 with hlt | heq
      · exact Or.inl hlt
      · right; rw [heq.symm]
        have h0 : π.col i ≠ 0 := fun h ↦ (π.col_eq_zero_iff i).mp h heq.symm
        rcases π.col_mem i with hm | hz | hp <;> omega
  rw [hbij, rank_def, add_comm]
  simpa using Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ π.toPerm i < i ∨ π.col i = -1)

/-- The uniform decorated permutation `DecoratedPerm.unif k n hk` has rank `k`. -/
@[simp] theorem rank_unif (k n : ℕ) (hk : k ≤ n) : (unif k n hk).rank = k := by
  rw [rank_def, unif]; split_ifs with hk0 hkn
  · subst hk0; simp
  · subst hkn; simp
  · have hk_lt : k < n := lt_of_le_of_ne hk hkn
    have := NeZero.of_pos (Nat.zero_lt_of_lt hk_lt)
    have hflt : (Finset.univ.filter fun i : Fin n ↦ finCycle ⟨k, hk_lt⟩ i < i ∨ False) =
        Finset.univ.filter fun i : Fin n ↦ n - k ≤ i.val := by
      ext i; have := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, or_false, finCycle_apply,
        Fin.lt_def, Fin.val_add]
      refine ⟨fun hlt ↦ by by_contra h; rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega, fun hge ↦
        by rw [show i.val + k = (i.val + k - n) + 1 * n by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega)]; omega⟩
    dsimp only; rw [hflt]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ n - k ≤ i.val)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at hc
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)] at hc; omega

end BasicAPI

section BoundedAffineEquiv

variable {n : ℕ}

private def window (π : DecoratedPerm n) (i : Fin n) : ℤ :=
  if π.toPerm i < i ∨ π.col i = -1 then (π.toPerm i : ℤ) + n else (π.toPerm i : ℤ)

private lemma window_le_lo (π : DecoratedPerm n) (i : Fin n) : (i : ℤ) ≤ window π i := by
  simp only [window]; split_ifs with h
  · have := i.isLt; omega
  · push Not at h; exact_mod_cast h.1

private lemma window_le_hi (π : DecoratedPerm n) (i : Fin n) : window π i ≤ (i : ℤ) + n := by
  simp only [window]; split_ifs with h
  · rcases h with hlt | hc
    · have : (π.toPerm i : ℤ) < i := by exact_mod_cast hlt
      omega
    · rw [IsColoop.toPerm_eq hc]
  · have := (π.toPerm i).isLt; omega

private lemma window_mod_eq (π : DecoratedPerm n) (i : Fin n) :
    window π i % (n : ℤ) = (π.toPerm i : ℤ) := by
  simp only [window]; have hlt : (π.toPerm i : ℤ) < n := Nat.cast_lt.mpr (π.toPerm i).isLt
  split_ifs <;> simp [Int.add_emod_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]

private lemma window_mod_injective (π : DecoratedPerm n) :
    Function.Injective fun i : Fin n ↦ window π i % (n : ℤ) := fun i j hij ↦ by
  dsimp only at hij; rw [window_mod_eq, window_mod_eq] at hij
  exact π.toPerm.injective (Fin.ext (by exact_mod_cast hij))

private def modFin [NeZero n] (x : ℤ) : Fin n :=
  ⟨(x % (n : ℤ)).toNat, by
    have hpos : (0 : ℤ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have := Int.emod_nonneg x hpos.ne'; have := Int.emod_lt_of_pos x hpos; omega⟩

private lemma coe_modFin [NeZero n] (x : ℤ) : ((modFin (n := n) x : ℕ) : ℤ) = x % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (Nat.cast_pos.mpr (NeZero.pos n)).ne')

private lemma modFin_coe [NeZero n] (i : Fin n) : modFin (n := n) i = i :=
  Fin.ext (by
    have h := coe_modFin (n := n) i
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)] at h; exact_mod_cast h)

private lemma modFin_periodic_comp [NeZero n] {g : ℤ → ℤ}
    (hg : ∀ x q : ℤ, g (x + q * n) = g x + q * n) (x : ℤ) :
    modFin (n := n) (g (modFin (n := n) x)) = modFin (n := n) (g x) := by
  apply Fin.ext
  have hx : x = (modFin (n := n) x : ℤ) + (x / n) * n := by
    rw [coe_modFin, mul_comm (x / (n : ℤ)) (n : ℤ), Int.emod_add_mul_ediv]
  have hmod : g x % (n : ℤ) = g (modFin (n := n) x) % (n : ℤ) := by
    conv_lhs => rw [hx, hg, Int.add_mul_emod_self_right]
  exact_mod_cast (coe_modFin (n := n) _).trans (hmod.symm.trans (coe_modFin (n := n) _).symm)

private lemma coe_modFin_apply [NeZero n] (f : BoundedAffinePerm n) (i : Fin n) :
    ((modFin (n := n) (f i) : ℕ) : ℤ) = if f i < n then f i else f i - n := by
  have hlo := f.self_le_apply i; have hhi := f.apply_le_add_nat i; have hi : (i : ℤ) < n := by
    exact_mod_cast i.isLt
  rw [coe_modFin]; split_ifs with hlt
  · exact Int.emod_eq_of_lt (le_trans (Nat.cast_nonneg _) hlo) hlt
  · have h0 : 0 ≤ f i - (n : ℤ) := by omega
    have h1 : f i - (n : ℤ) < (n : ℤ) := by omega
    have hmod : f i % (n : ℤ) = (f i - (n : ℤ)) % (n : ℤ) := by
      conv_lhs => rw [show f i = (f i - (n : ℤ)) + 1 * (n : ℤ) by omega]
      exact Int.add_mul_emod_self_right _ _ _
    exact hmod.trans (Int.emod_eq_of_lt h0 h1)

private def ofBoundedAffine [NeZero n] (f : BoundedAffinePerm n) : DecoratedPerm n where
  toPerm :=
    { toFun := fun i ↦ modFin (f i), invFun := fun j ↦ modFin (f.toEquiv.symm j)
      left_inv := fun i ↦ by
        dsimp only
        have hper : ∀ x q : ℤ, f.toEquiv.symm (x + q * n) = f.toEquiv.symm x + q * n := fun x q ↦
          f.toEquiv.injective (by
            rw [Equiv.apply_symm_apply, BoundedAffinePerm.coe_toEquiv, f.apply_add_mul,
              f.apply_symm_apply])
        rw [modFin_periodic_comp hper, f.symm_apply_apply, modFin_coe]
      right_inv := fun j ↦ by
        dsimp only; rw [modFin_periodic_comp f.apply_add_mul, f.apply_symm_apply, modFin_coe] }
  col i := if f i = i then 1 else if f i = i + n then -1 else 0
  col_mem i := by split_ifs <;> omega
  col_eq_zero_iff i := by
    have hlo := f.self_le_apply i; have hhi := f.apply_le_add_nat i; have := i.isLt
    have hmod : (modFin (n := n) (f i) = i) ↔ (f i = i ∨ f i = i + n) := by
      rw [Fin.ext_iff, ← Nat.cast_inj (R := ℤ), coe_modFin_apply]; split_ifs <;> omega
    rw [ne_eq, Equiv.coe_fn_mk, hmod]
    split_ifs with h1 h2
    · exact iff_of_false (by decide) (not_not.mpr (Or.inl h1))
    · exact iff_of_false (by decide) (not_not.mpr (Or.inr h2))
    · exact iff_of_true rfl (not_or.mpr ⟨h1, h2⟩)

/-- **Canonical equivalence** `DecoratedPerm n ≃ BoundedAffinePerm n` (Knutson–Lam–Speyer). -/
noncomputable def equivBoundedAffinePerm (n : ℕ) : DecoratedPerm n ≃ BoundedAffinePerm n :=
  if hn : n = 0 then
    { toFun := fun _ ↦ BoundedAffinePerm.id n
      invFun := fun _ ↦
        { toPerm := Equiv.refl (Fin n), col := fun i ↦ (hn ▸ i).elim0
          col_mem := fun i ↦ (hn ▸ i).elim0, col_eq_zero_iff := fun i ↦ (hn ▸ i).elim0 }
      left_inv := fun _ ↦ by subst hn; ext i <;> exact i.elim0
      right_inv := fun f ↦ by
        subst hn; ext x; have := f.self_le_apply x; have := f.apply_le_add_nat x
        simp only [BoundedAffinePerm.id_apply]; omega }
  else
    let _ : NeZero n := ⟨hn⟩
    { toFun := fun π ↦ BoundedAffinePerm.ofWindow (window π) (window_le_lo π) (window_le_hi π)
        (window_mod_injective π)
      invFun := ofBoundedAffine
      left_inv := fun π ↦ by
        apply DecoratedPerm.ext <;> intro i
        · simp only [ofBoundedAffine, Equiv.coe_fn_mk, BoundedAffinePerm.ofWindow_apply_fin]
          apply Fin.ext
          have hc := coe_modFin (n := n) (window π i); rw [window_mod_eq] at hc; exact_mod_cast hc
        · simp only [ofBoundedAffine, BoundedAffinePerm.ofWindow_apply_fin, window, Fin.lt_def]
          have := i.isLt; have := (π.toPerm i).isLt
          rcases π.col_mem i with hm | hz | hp
          · have hfix := IsColoop.toPerm_eq hm; rw [hfix, hm]; split_ifs <;> omega
          · have hne : (π.toPerm i : ℤ) ≠ i := fun h ↦
              (π.col_eq_zero_iff i).mp hz (Fin.ext (by exact_mod_cast h))
            rw [hz]; split_ifs <;> omega
          · have hfix := IsLoop.toPerm_eq hp; simp [hfix, hp]
      right_inv := fun f ↦ by
        ext x
        have hwin : ∀ i : Fin n, window (ofBoundedAffine f) i = f i := fun i ↦ by
          have hlo := f.self_le_apply i; have hhi := f.apply_le_add_nat i; have := i.isLt
          have hr := coe_modFin_apply f i
          have hlt_iff : (ofBoundedAffine f).toPerm i < i ↔ n ≤ f i ∧ f i < i + n := by
            change modFin (f i) < i ↔ _
            rw [Fin.lt_def, ← Nat.cast_lt (α := ℤ), hr]; split_ifs <;> omega
          have hcol_iff : (ofBoundedAffine f).col i = -1 ↔ f i = i + n := by
            dsimp only [ofBoundedAffine]
            split_ifs with h1 h2
            · exact iff_of_false (by decide) (by omega)
            · exact iff_of_true rfl h2
            · exact iff_of_false (by decide) h2
          have hperm : ((ofBoundedAffine f).toPerm i : ℤ) = if f i < n then f i else f i - n := hr
          simp only [window, hlt_iff, hcol_iff, hperm]; split_ifs <;> omega
        have hx : x = (modFin (n := n) x : ℤ) + (x / n) * n := by
          rw [coe_modFin, mul_comm (x / (n : ℤ)) (n : ℤ), Int.emod_add_mul_ediv]
        conv_lhs => rw [hx]
        conv_rhs => rw [hx]
        rw [(BoundedAffinePerm.ofWindow _ _ _ _).apply_add_mul, f.apply_add_mul,
          BoundedAffinePerm.ofWindow_apply_fin, hwin] }

private lemma equivBoundedAffinePerm_apply_fin (π : DecoratedPerm n) (i : Fin n) :
    equivBoundedAffinePerm n π i = window π i := by
  have hn : n ≠ 0 := i.pos.ne'; let _ : NeZero n := ⟨hn⟩; simp [equivBoundedAffinePerm, hn]

private lemma symm_equivBoundedAffinePerm_fin (π : DecoratedPerm n) (j : Fin n) :
    (equivBoundedAffinePerm n π).toEquiv.symm j =
      if j < π.toPerm.symm j ∨ π.col j = -1 then (π.toPerm.symm j : ℤ) - n
      else (π.toPerm.symm j : ℤ) := by
  let a := π.toPerm.symm j
  have ha : π.toPerm a = j := π.toPerm.apply_symm_apply j
  have hcol_iff : π.col a = -1 ↔ π.col j = -1 :=
    ⟨fun hc ↦ by rw [← ha, IsColoop.toPerm_eq hc]; exact hc,
      fun hc ↦ by change π.col (π.toPerm.symm j) = -1; rwa [IsColoop.symm_eq hc]⟩
  apply (equivBoundedAffinePerm n π).toEquiv.injective
  rw [BoundedAffinePerm.coe_toEquiv, BoundedAffinePerm.apply_symm_apply]
  have hwin := equivBoundedAffinePerm_apply_fin π a
  simp only [window, ha, hcol_iff] at hwin
  split_ifs with h
  · rw [ite_eq_left h] at hwin; rw [(equivBoundedAffinePerm n π).apply_sub_nat, hwin]; omega
  · rw [ite_eq_right h] at hwin; exact hwin.symm

/-- `DecoratedPerm.equivBoundedAffinePerm` identifies exceedance rank with `DecoratedPerm.rank`. -/
@[simp] theorem exceedanceRank_equivBoundedAffinePerm (π : DecoratedPerm n) :
    (equivBoundedAffinePerm n π).exceedanceRank = π.rank := by
  rw [BoundedAffinePerm.exceedanceRank_def, rank_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, equivBoundedAffinePerm_apply_fin, window]
  have := (π.toPerm i).isLt; split_ifs with h
  · exact iff_of_true (by omega) h
  · exact iff_of_false (by omega) h

/-- `DecoratedPerm.equivBoundedAffinePerm` identifies `BoundedAffinePerm.grassmannNecklace` with
`DecoratedPerm.antiExceedance`. -/
@[simp] theorem grassmannNecklace_equivBoundedAffinePerm (π : DecoratedPerm n) (i : Fin n) :
    (equivBoundedAffinePerm n π).grassmannNecklace i = π.antiExceedance i := by
  ext j
  rw [BoundedAffinePerm.grassmannNecklace_def, Finset.mem_map_equiv,
    BoundedAffinePerm.mem_juggling_iff, mem_antiExceedance]
  have hr := Fin.val_finCycle_symm i j
  have hsymm := symm_equivBoundedAffinePerm_fin π j
  have ha_cyc := Fin.val_finCycle_symm i (π.toPerm.symm j)
  have := i.isLt; have := j.isLt; have := (π.toPerm.symm j).isLt
  have hcol_fix : π.col j = -1 → (π.toPerm.symm j).val = j.val := fun hc ↦
    congr_arg Fin.val (IsColoop.symm_eq hc)
  by_cases hij : i ≤ j
  · have hsum : (i : ℤ) + (((finCycle i).symm j : ℕ) : ℤ) = j := by
      rw [hr, ite_eq_left hij]; have : i.val ≤ j.val := hij; omega
    rw [hsum, hsymm]
    simp only [Fin.CyclicLt, Fin.lt_def, Fin.le_def, hr, ha_cyc] at hij ⊢; split_ifs <;> omega
  · have hsum : (i : ℤ) + (((finCycle i).symm j : ℕ) : ℤ) = (j : ℤ) + n := by
      rw [hr, ite_eq_right hij]; have : j.val < i.val := lt_of_not_ge hij; omega
    rw [hsum, (equivBoundedAffinePerm n π).symm_periodic, hsymm]
    simp only [Fin.CyclicLt, Fin.lt_def, Fin.le_def, hr, ha_cyc] at hij ⊢; split_ifs <;> omega

/-- Every anti-exceedance set `π.antiExceedance i` has cardinality `π.rank`. -/
@[simp] theorem card_antiExceedance (π : DecoratedPerm n) (i : Fin n) :
    (π.antiExceedance i).card = π.rank := by
  rw [← grassmannNecklace_equivBoundedAffinePerm, BoundedAffinePerm.card_grassmannNecklace,
    exceedanceRank_equivBoundedAffinePerm]

end BoundedAffineEquiv

/-! ### 4. Postnikov's Bijection Between Decorated Permutations and Grassmann Necklaces -/

section PostnikovBijection

variable {n : ℕ}

private lemma mem_antiExceedance_iff_cyclicIoc (π : DecoratedPerm n) (i j : Fin n) :
    j ∈ π.antiExceedance i ↔ i ∈ Fin.cyclicIoc (π.toPerm.symm j) j ∨ π.col j = -1 := by
  rw [mem_antiExceedance, Fin.mem_cyclicIoc_iff_cyclicLt]

private lemma rotate_mem_cyclicIoc_iff (a j i : Fin n) :
    finRotate n i ∈ Fin.cyclicIoc a j ↔
      (a ≠ j ∧ i = a) ∨ (i ≠ j ∧ i ∈ Fin.cyclicIoc a j) := by
  match n with
  | 0 => exact i.elim0
  | m + 1 =>
    simp only [Fin.mem_cyclicIoc, Fin.CyclicLe, Fin.le_def, Fin.val_finCycle_symm, ne_eq,
      Fin.ext_iff, coe_finRotate i, Fin.val_last]; split_ifs <;> omega

private lemma antiExceedance_rotate (π : DecoratedPerm n) (i : Fin n) :
    π.antiExceedance (finRotate n i) =
      if i ∈ π.antiExceedance i then insert (π.toPerm i) ((π.antiExceedance i).erase i)
      else π.antiExceedance i := by
  by_cases hfix : π.toPerm i = i
  · have hsame : π.antiExceedance (finRotate n i) = π.antiExceedance i := by
      ext j
      rw [mem_antiExceedance_iff_cyclicIoc, mem_antiExceedance_iff_cyclicIoc,
        rotate_mem_cyclicIoc_iff]
      refine ⟨?_, ?_⟩
      · rintro ((⟨haj, rfl⟩ | ⟨_, hmem⟩) | hc)
        · rw [Equiv.apply_symm_apply] at hfix; exact absurd hfix.symm haj
        · exact Or.inl hmem
        · exact Or.inr hc
      · rintro (hmem | hc)
        · refine Or.inl (Or.inr ⟨fun hji ↦ ?_, hmem⟩)
          subst hji; rw [π.toPerm.symm_apply_eq.mpr hfix.symm, Fin.cyclicIoc_self] at hmem
          exact Finset.notMem_empty i hmem
        · exact Or.inr hc
    rw [hsame]; split_ifs with hi
    · rw [hfix, Finset.insert_erase hi]
    · rfl
  · have hi : i ∈ π.antiExceedance i := (mem_antiExceedance_iff_cyclicIoc π i i).mpr (Or.inl
      (Fin.mem_cyclicIoc.mpr ⟨fun h ↦ hfix (π.toPerm.eq_symm_apply.mp h), Fin.CyclicLe.refl _ i⟩))
    rw [ite_eq_left hi]; ext j
    simp only [Finset.mem_insert, Finset.mem_erase, mem_antiExceedance_iff_cyclicIoc,
      rotate_mem_cyclicIoc_iff]
    refine ⟨?_, ?_⟩
    · rintro ((⟨_, hia⟩ | ⟨hij, hmem⟩) | hc)
      · exact Or.inl (by rw [hia, Equiv.apply_symm_apply])
      · exact Or.inr ⟨Ne.symm hij, Or.inl hmem⟩
      · by_cases hji : j = i
        · subst hji; exact absurd ((π.col_eq_zero_iff j).mpr hfix) (by omega)
        · exact Or.inr ⟨hji, Or.inr hc⟩
    · rintro (rfl | ⟨hji, hmem | hc⟩)
      · exact Or.inl (Or.inl ⟨by rw [Equiv.symm_apply_apply]; exact Ne.symm hfix,
          (Equiv.symm_apply_apply _ _).symm⟩)
      · exact Or.inl (Or.inr ⟨Ne.symm hji, hmem⟩)
      · exact Or.inr hc

/-- The **Grassmann necklace** `(π.antiExceedance 0, ..., π.antiExceedance (n - 1))` of `π`. -/
def toGrassmannNecklace (π : DecoratedPerm n) : GrassmannNecklace π.rank n where
  sets := π.antiExceedance
  card_eq := π.card_antiExceedance
  step_mem i hi := ⟨π.toPerm i, by rw [antiExceedance_rotate, ite_eq_left hi]⟩
  step_notMem i hni := by rw [antiExceedance_rotate, ite_eq_right hni]

@[simp, grind =] theorem toGrassmannNecklace_apply (π : DecoratedPerm n) (i : Fin n) :
    π.toGrassmannNecklace i = π.antiExceedance i := by exact Eq.refl _

end PostnikovBijection

end DecoratedPerm

namespace GrassmannNecklace

section InverseBijection

variable {k n : ℕ}

private def stepFun (I : GrassmannNecklace k n) (i : Fin n) : Fin n :=
  if h : I (finRotate n i) = I i then i
  else (I (finRotate n i) \ I i).min' (by
    obtain ⟨j, hj⟩ := I.step_mem i (I.mem_of_rotate_ne h); rw [sets_apply, sets_apply] at hj
    rw [(I.sdiff_eq_singleton_of_rotate_ne h hj).2.2.1]; exact Finset.singleton_nonempty j)

private lemma stepFun_of_eq (I : GrassmannNecklace k n) {i : Fin n}
    (heq : I (finRotate n i) = I i) : stepFun I i = i := by simp only [stepFun, heq, ↓reduceDIte]

private lemma stepFun_spec_of_ne (I : GrassmannNecklace k n) {i : Fin n}
    (hne : I (finRotate n i) ≠ I i) :
    I (finRotate n i) = insert (stepFun I i) ((I i).erase i) ∧ stepFun I i ∉ I i ∧
      stepFun I i ≠ i ∧ I (finRotate n i) \ I i = {stepFun I i} ∧
      I i \ I (finRotate n i) = {i} := by
  obtain ⟨j, hj⟩ := I.step_mem i (I.mem_of_rotate_ne hne); rw [sets_apply, sets_apply] at hj
  obtain ⟨h1, h2, hs1, hs2⟩ := I.sdiff_eq_singleton_of_rotate_ne hne hj
  have hstep : stepFun I i = j := by
    simp only [stepFun, hne, ↓reduceDIte]
    exact Finset.mem_singleton.mp (hs1 ▸ Finset.min'_mem (I (finRotate n i) \ I i) _)
  rw [hstep]; exact ⟨hj, h1, h2, hs1, hs2⟩

private lemma stepFun_eq_self_iff (I : GrassmannNecklace k n) (i : Fin n) :
    stepFun I i = i ↔ I (finRotate n i) = I i := by
  by_cases h : I (finRotate n i) = I i
  · exact ⟨fun _ ↦ h, fun _ ↦ stepFun_of_eq I h⟩
  · exact ⟨fun hs ↦ absurd hs (stepFun_spec_of_ne I h).2.2.1, fun heq ↦ absurd heq h⟩

private lemma card_enter_eq_card_exit (I : GrassmannNecklace k n) (j : Fin n) :
    (Finset.univ.filter fun r : Fin n ↦ j ∉ I r ∧ j ∈ I (finRotate n r)).card =
      (Finset.univ.filter fun r : Fin n ↦ j ∈ I r ∧ j ∉ I (finRotate n r)).card := by
  let A := Finset.univ.filter fun r : Fin n ↦ j ∈ I r
  let B := Finset.univ.filter fun r : Fin n ↦ j ∈ I (finRotate n r)
  have hAB : A.card = B.card := by
    rw [show B = A.map (finRotate n).symm.toEmbedding by ext r; simp [A, B], Finset.card_map]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm B A] at hB
  convert (show (B \ A).card = (A \ B).card by omega) using 2 <;> ext r <;> simp [A, B, and_comm]

private lemma mem_enter_iff (I : GrassmannNecklace k n) (r j : Fin n) :
    (j ∉ I r ∧ j ∈ I (finRotate n r)) ↔ stepFun I r = j ∧ stepFun I r ≠ r := by
  by_cases h : I (finRotate n r) = I r
  · rw [h, stepFun_of_eq I h]; simp
  · obtain ⟨_, _, hne, hs1, _⟩ := stepFun_spec_of_ne I h
    rw [and_comm, ← Finset.mem_sdiff, hs1, Finset.mem_singleton]
    exact ⟨fun hj ↦ ⟨hj.symm, hne⟩, fun ⟨hj, _⟩ ↦ hj.symm⟩

private lemma mem_exit_iff (I : GrassmannNecklace k n) (r j : Fin n) :
    (j ∈ I r ∧ j ∉ I (finRotate n r)) ↔ r = j ∧ stepFun I j ≠ j := by
  by_cases h : I (finRotate n r) = I r
  · rw [h]; exact ⟨fun ⟨h1, h2⟩ ↦ absurd h1 h2, fun ⟨hrj, hne⟩ ↦ by
      subst hrj; exact absurd (stepFun_of_eq I h) hne⟩
  · obtain ⟨_, _, hne, _, hs2⟩ := stepFun_spec_of_ne I h
    rw [← Finset.mem_sdiff, hs2, Finset.mem_singleton]
    exact ⟨fun hjr ↦ ⟨hjr.symm, hjr ▸ hne⟩, fun ⟨hrj, _⟩ ↦ hrj.symm⟩

private lemma stepFun_bijective (I : GrassmannNecklace k n) : Function.Bijective (stepFun I) := by
  refine Finite.surjective_iff_bijective.mp fun j ↦ ?_
  by_cases hfix : stepFun I j = j
  · exact ⟨j, hfix⟩
  · have hexit : (Finset.univ.filter fun r : Fin n ↦ j ∈ I r ∧ j ∉ I (finRotate n r)) = {j} := by
      ext r; rw [Finset.mem_filter, mem_exit_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.1, fun hrj ↦ ⟨Finset.mem_univ _, hrj, hfix⟩⟩
    have hcard := card_enter_eq_card_exit I j; rw [hexit, Finset.card_singleton] at hcard
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_one)
    exact ⟨r, ((mem_enter_iff I r j).mp (Finset.mem_filter.mp hr).2).1⟩

private def stepPerm (I : GrassmannNecklace k n) : Equiv.Perm (Fin n) where
  toFun := stepFun I
  invFun j := (Finset.univ.filter fun i ↦ stepFun I i = j).min'
    (let ⟨i, hi⟩ := (stepFun_bijective I).2 j; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
  left_inv i := (stepFun_bijective I).1 (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun r ↦ stepFun I r = stepFun I i)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).2
  right_inv j := (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun r ↦ stepFun I r = j)
    (let ⟨i, hi⟩ := (stepFun_bijective I).2 j;
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩))).2

/-- The **decorated permutation** associated to `I : GrassmannNecklace k n` (`Postnikov`). -/
def toDecoratedPerm (I : GrassmannNecklace k n) : DecoratedPerm n where
  toPerm := stepPerm I
  col i := if I (finRotate n i) = I i then (if i ∈ I i then -1 else 1) else 0
  col_mem i := by split_ifs <;> omega
  col_eq_zero_iff i := by
    have hperm : stepPerm I i = stepFun I i := rfl
    rw [ne_eq, hperm, stepFun_eq_self_iff]
    by_cases h1 : I (finRotate n i) = I i
    · simp only [h1, ↓reduceIte, not_true_eq_false, iff_false]; split_ifs <;> decide
    · simp only [h1, ↓reduceIte, not_false_eq_true]

private lemma toDecoratedPerm_toPerm_apply (I : GrassmannNecklace k n) (i : Fin n) :
    I.toDecoratedPerm.toPerm i = stepFun I i := by exact Eq.refl _

private lemma mem_rotate_iff_of_no_step (I : GrassmannNecklace k n) {r j : Fin n}
    (henter : ¬ (stepFun I r = j ∧ stepFun I r ≠ r))
    (hexit : ¬ (r = j ∧ stepFun I j ≠ j)) : j ∈ I (finRotate n r) ↔ j ∈ I r := by
  have := mt (mem_enter_iff I r j).mp henter; have := mt (mem_exit_iff I r j).mp hexit; tauto

private lemma rotate_iterate_eq_finCycle_apply {a : Fin n} {m : ℕ} (hm : m < n) :
    (finRotate n)^[m] a = finCycle a ⟨m, hm⟩ := by
  have := NeZero.of_pos (Nat.zero_lt_of_lt hm)
  rw [← congr_fun (finCycle_eq_finRotate_iterate (k := ⟨m, hm⟩)) a, finCycle_apply,
    finCycle_apply, add_comm]

private lemma one_le_val_finCycle_symm_iff [NeZero n] (a x : Fin n) :
    1 ≤ ((finCycle a).symm x).val ↔ x ≠ a := by
  rw [Nat.one_le_iff_ne_zero, Fin.val_ne_zero_iff, ne_eq, (finCycle a).symm_apply_eq,
    finCycle_apply, zero_add]

/-- Every Grassmann necklace `I` is recovered as `I.toDecoratedPerm.antiExceedance`. -/
@[simp] theorem antiExceedance_toDecoratedPerm (I : GrassmannNecklace k n) (i : Fin n) :
    I.toDecoratedPerm.antiExceedance i = I i := by
  have := NeZero.of_pos i.pos; ext j
  by_cases hfix : stepFun I j = j
  · have hrot_eq : ∀ r : Fin n, j ∈ I (finRotate n r) ↔ j ∈ I r := fun r ↦
      mem_rotate_iff_of_no_step I
        (fun ⟨hrj, hne⟩ ↦ hne ((stepFun_bijective I).1 (hrj.trans hfix.symm) ▸ hfix))
        (fun ⟨_, hne⟩ ↦ hne hfix)
    have hiter : ∀ m : ℕ, j ∈ I ((finRotate n)^[m] j) ↔ j ∈ I j := fun m ↦ by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', hrot_eq, ih]
    have hpos_i : (finRotate n)^[((finCycle j).symm i).val] j = i :=
      (rotate_iterate_eq_finCycle_apply ((finCycle j).symm i).isLt).trans
        ((finCycle j).apply_symm_apply i)
    have hsymm_j : I.toDecoratedPerm.toPerm.symm j = j :=
      I.toDecoratedPerm.toPerm.symm_apply_eq.mpr (by rw [toDecoratedPerm_toPerm_apply, hfix])
    rw [DecoratedPerm.mem_antiExceedance, hsymm_j, ← hpos_i, hiter]
    simp only [Fin.cyclicLt_irrefl, false_or, toDecoratedPerm,
      ite_eq_left ((stepFun_eq_self_iff I j).mp hfix)]
    split_ifs with hjI <;> simp [hjI]
  · let a := I.toDecoratedPerm.toPerm.symm j
    have ha_step : stepFun I a = j :=
      (toDecoratedPerm_toPerm_apply I a).symm.trans (I.toDecoratedPerm.toPerm.apply_symm_apply j)
    have haj : a ≠ j := fun h ↦ hfix (h ▸ ha_step)
    have ha_ne : stepFun I a ≠ a := ha_step.symm ▸ haj.symm
    have hrot_ne_a : I (finRotate n a) ≠ I a := mt (stepFun_eq_self_iff I a).mpr ha_ne
    have hrot_ne_j : I (finRotate n j) ≠ I j := mt (stepFun_eq_self_iff I j).mpr hfix
    let d := ((finCycle a).symm j).val
    have hd_pos : 1 ≤ d := (one_le_val_finCycle_symm_iff a j).mpr haj.symm
    have hwalk : ∀ m < n, j ∈ I ((finRotate n)^[m] a) ↔ 1 ≤ m ∧ m ≤ d := fun m ↦ by
      induction m with
      | zero =>
        intro _; have hs := (stepFun_spec_of_ne I hrot_ne_a).2.1
        rw [ha_step] at hs; exact iff_of_false hs (by omega)
      | succ m ih =>
        intro hm1; have hm : m < n := Nat.lt_of_succ_lt hm1; rw [Function.iterate_succ_apply']
        by_cases hm0 : m = 0
        · subst hm0; simp only [Function.iterate_zero_apply, le_rfl, hd_pos, and_self, iff_true]
          exact ((mem_enter_iff I a j).mpr ⟨ha_step, ha_ne⟩).2
        · by_cases hmd : m = d
          · subst hmd
            have hrj : (finRotate n)^[d] a = j :=
              (rotate_iterate_eq_finCycle_apply ((finCycle a).symm j).isLt).trans
                ((finCycle a).apply_symm_apply j)
            rw [hrj]; exact iff_of_false (((mem_exit_iff I j j).mpr ⟨rfl, hfix⟩).2) (by omega)
          · have hr_ne_a : (finRotate n)^[m] a ≠ a := fun h ↦ hm0 (congr_arg Fin.val
              (show (⟨m, hm⟩ : Fin n) = 0 by
                simpa using (finCycle a).eq_symm_apply.mpr
                  ((rotate_iterate_eq_finCycle_apply hm).symm.trans h)))
            have hr_ne_j : (finRotate n)^[m] a ≠ j := fun h ↦ hmd (congr_arg Fin.val
              ((finCycle a).eq_symm_apply.mpr ((rotate_iterate_eq_finCycle_apply hm).symm.trans h)))
            rw [mem_rotate_iff_of_no_step I
              (fun ⟨hs, _⟩ ↦ hr_ne_a ((stepFun_bijective I).1 (hs.trans ha_step.symm)))
              (fun ⟨hrj, _⟩ ↦ hr_ne_j hrj), ih hm]; omega
    let m := ((finCycle a).symm i).val
    have hpos_i : (finRotate n)^[m] a = i :=
      (rotate_iterate_eq_finCycle_apply ((finCycle a).symm i).isLt).trans
        ((finCycle a).apply_symm_apply i)
    have hcol0 : I.toDecoratedPerm.col j = 0 := by
      simp only [toDecoratedPerm, ite_eq_right hrot_ne_j]
    have hmem_i : j ∈ I i ↔ 1 ≤ m ∧ m ≤ d := hpos_i ▸ hwalk m ((finCycle a).symm i).isLt
    rw [DecoratedPerm.mem_antiExceedance_iff_cyclicIoc, hcol0, hmem_i]
    change i ∈ Fin.cyclicIoc a j ∨ (0 : ℤ) = -1 ↔ 1 ≤ m ∧ m ≤ d
    rw [Fin.mem_cyclicIoc, Fin.CyclicLe, Fin.le_def, ← one_le_val_finCycle_symm_iff a i]; omega

/-- For `[NeZero n]`, `I.toDecoratedPerm` has rank `k`. -/
@[simp] theorem rank_toDecoratedPerm [NeZero n] (I : GrassmannNecklace k n) :
    I.toDecoratedPerm.rank = k := by
  rw [← DecoratedPerm.card_antiExceedance I.toDecoratedPerm 0, I.antiExceedance_toDecoratedPerm,
    I.card_apply]

end InverseBijection

end GrassmannNecklace

namespace DecoratedPerm

/-- **Postnikov's bijection (left inverse)**: `π.toGrassmannNecklace.toDecoratedPerm = π`. -/
@[simp] theorem toDecoratedPerm_toGrassmannNecklace {n : ℕ} (π : DecoratedPerm n) :
    π.toGrassmannNecklace.toDecoratedPerm = π := by
  let I := π.toGrassmannNecklace
  have hrot_iff : ∀ i : Fin n, I (finRotate n i) = I i ↔ π.toPerm i = i := fun i ↦ by
    change π.antiExceedance (finRotate n i) = π.antiExceedance i ↔ π.toPerm i = i
    rw [antiExceedance_rotate]
    rcases π.trichotomy i with hne | hloop | hcol
    · have hi : i ∈ π.antiExceedance i := (mem_antiExceedance_iff_cyclicIoc π i i).mpr (Or.inl
        (Fin.mem_cyclicIoc.mpr ⟨fun h ↦ hne (π.toPerm.eq_symm_apply.mp h), Fin.CyclicLe.refl _ i⟩))
      rw [ite_eq_left hi]; refine ⟨fun heq ↦ absurd ?_ hne, fun hfix ↦ absurd hfix hne⟩
      by_contra hne'
      exact (show i ∉ insert (π.toPerm i) ((π.antiExceedance i).erase i) by simp [Ne.symm hne'])
        (heq.symm ▸ hi)
    · have hni : i ∉ π.antiExceedance i := by
        rw [mem_antiExceedance, hloop.symm_eq, isLoop_def.mp hloop]; simp
      rw [ite_eq_right hni]; exact ⟨fun _ ↦ hloop.toPerm_eq, fun _ ↦ rfl⟩
    · have hi : i ∈ π.antiExceedance i := (mem_antiExceedance π i i).mpr (Or.inr hcol)
      rw [ite_eq_left hi, hcol.toPerm_eq, Finset.insert_erase hi]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply DecoratedPerm.ext <;> intro i
  · rw [GrassmannNecklace.toDecoratedPerm_toPerm_apply]
    by_cases hfix : π.toPerm i = i
    · rw [GrassmannNecklace.stepFun_of_eq I ((hrot_iff i).mpr hfix), hfix]
    · have hrot_ne : I (finRotate n i) ≠ I i := mt (hrot_iff i).mp hfix
      obtain ⟨_, _, huniq⟩ := I.existsUnique_of_rotate_ne hrot_ne
      have hi : i ∈ π.antiExceedance i := I.mem_of_rotate_ne hrot_ne
      have h2 : I (finRotate n i) = insert (π.toPerm i) ((I i).erase i) := by
        change π.antiExceedance (finRotate n i) = insert (π.toPerm i) ((π.antiExceedance i).erase i)
        rw [antiExceedance_rotate, ite_eq_left hi]
      exact (huniq _ (GrassmannNecklace.stepFun_spec_of_ne I hrot_ne).1).trans (huniq _ h2).symm
  · dsimp only [GrassmannNecklace.toDecoratedPerm]
    rcases π.trichotomy i with hne | hloop | hcol
    · rw [ite_eq_right (mt (hrot_iff i).mp hne), (π.col_eq_zero_iff i).mpr hne]
    · have hni : i ∉ I i := by
        rw [toGrassmannNecklace_apply, mem_antiExceedance, hloop.symm_eq, isLoop_def.mp hloop]; simp
      rw [ite_eq_left ((hrot_iff i).mpr hloop.toPerm_eq), ite_eq_right hni, isLoop_def.mp hloop]
    · have hi : i ∈ I i := by rw [toGrassmannNecklace_apply, mem_antiExceedance]; exact Or.inr hcol
      rw [ite_eq_left ((hrot_iff i).mpr hcol.toPerm_eq), ite_eq_left hi, isColoop_def.mp hcol]

/-- **Nontrivial `Fin 5` witness**: a decorated permutation on `Fin 5` simultaneously exhibiting a
loop at `0`, a coloop at `2`, and the `3`-cycle `1 ↦ 3 ↦ 4 ↦ 1`, with rank `2`, dual rank `3`, and
anti-exceedance sets `I_0 = {1, 2}` and `I_2 = {2, 3}`. -/
private theorem exists_fin5_loop_coloop_cycle_witness :
    ∃ π : DecoratedPerm 5,
      π.IsLoop 0 ∧ π.IsColoop 2 ∧ π.toPerm 1 = 3 ∧ π.toPerm 3 = 4 ∧ π.toPerm 4 = 1 ∧
      π.rank = 2 ∧ π.dual.rank = 3 ∧ π.antiExceedance 0 = {1, 2} ∧ π.antiExceedance 2 = {2, 3} := by
  let π : DecoratedPerm 5 :=
    { toPerm := Equiv.swap 1 3 * Equiv.swap 3 4
      col := fun i ↦ if i = 0 then 1 else if i = 2 then -1 else 0
      col_mem := fun i ↦ by fin_cases i <;> decide
      col_eq_zero_iff := fun i ↦ by fin_cases i <;> decide }
  have hrk : π.rank = 2 := by decide
  refine ⟨π, rfl, rfl, by decide, by decide, by decide, hrk, ?_, ?_, ?_⟩
  · have hd := π.rank_dual; omega
  · ext j; fin_cases j <;> decide
  · ext j; fin_cases j <;> decide

end DecoratedPerm

end PaperLib.Matroid

end
