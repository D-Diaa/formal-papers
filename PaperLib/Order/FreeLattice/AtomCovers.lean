module

public import PaperLib.Order.FreeLattice.Canonical
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Atom Intervals and Covers in Free Lattices

This module develops atom products `FreeLattice.atomProd`, their lower and upper cover relations
in `FreeLattice (Fin n)`, the cardinality-`4` interval characterization
`Iic (atomProd i ⊔ atomProd j)`, the `n ≥ 4` third cover (`atomProd_sup_covBy_of_four_le`),
the sharp `n ≥ 3` third cover (`atomProd_sup_covBy_inf_of_three_le`), and the refutation at `n = 3`
(`not_covBy_atomProd_sup_atomProd_fin_three`).

## Main declarations

- `FreeLattice.atomProd`, `FreeLattice.atomProd_def`, `FreeLattice.atomProd_eq_inf'`,
  `FreeLattice.atomProd_le_of`, `FreeLattice.atomProd_le_or_le_of`,
  `FreeLattice.not_atomProd_le_of`, `FreeLattice.bot_lt_atomProd`:
  atom products in `FreeLattice (Fin n)`.
- `FreeLattice.bot_covBy_atomProd`, `FreeLattice.atomProd_covBy_sup`,
  `FreeLattice.Iic_atomProd_sup_eq`, `FreeLattice.ncard_Iic_atomProd_sup`,
  `FreeLattice.atomProd_sup_covBy_inf_of_three_le`, `FreeLattice.atomProd_sup_covBy_of_four_le`,
  `FreeLattice.not_covBy_atomProd_sup_atomProd_fin_three`:
  atom intervals and covers in `FreeLattice (Fin n)`.
-/

@[expose] public section

/-! ### Atom Intervals and Covers (`[FJN Ex 3.45]`) -/

section AtomCovers

namespace FreeLattice

/-- Atom product `∏_{l ≠ i} of l` in `FreeLattice (Fin n)` (`of i` when `n = 1`). -/
def atomProd {n : ℕ} (i : Fin n) : FreeLattice (Fin n) :=
  if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).inf' h of else of i

/-- Definition unfolding lemma for `atomProd i`. -/
lemma atomProd_def {n : ℕ} (i : Fin n) : atomProd i =
    if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).inf' h of else of i := rfl

private lemma erase_fin_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (Finset.univ.erase i).Nonempty :=
  Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)

@[simp, grind =] lemma atomProd_eq_inf' {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    atomProd i = (Finset.univ.erase i).inf' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)) of := by
  simp [atomProd_def, erase_fin_nonempty hn i]

/-- Whenever `l ≠ i`, `atomProd i ≤ of l` in `FreeLattice (Fin n)`. -/
lemma atomProd_le_of {n : ℕ} {i l : Fin n} (hli : l ≠ i) : atomProd i ≤ of l :=
  atomProd_eq_inf' (Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨l, i, hli⟩))
    i ▸ Finset.inf'_le of (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩)

/-- Dichotomy for `atomProd i` (`n ≥ 2`): every `w` satisfies either `atomProd i ≤ w` or
`w ≤ of i`. -/
lemma atomProd_le_or_le_of {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (w : FreeLattice (Fin n)) :
    atomProd i ≤ w ∨ w ≤ of i := by
  refine ind (fun t ↦ ?_) w
  have hsub : t.vars ⊆ Finset.univ.erase i ∪ {i} := fun a _ ↦
    if hai : a = i then Finset.mem_union_right _ (Finset.mem_singleton.mpr hai)
    else Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩)
  simpa [atomProd_eq_inf' hn i] using inf'_le_or_le_sup'_of_vars_subset
    (erase_fin_nonempty hn i) ⟨i, Finset.mem_singleton_self i⟩ hsub

private lemma toFreeDistrib_atomProd_at_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (toFreeDistrib (atomProd i)).1 (fun l ↦ decide (l ≠ i)) = true :=
  atomProd_eq_inf' hn i ▸ toFreeDistrib_inf'_eq_true (erase_fin_nonempty hn i)
    fun _ hl ↦ decide_eq_true (Finset.mem_erase.mp hl).1

/-- `atomProd i ≰ of i` in `FreeLattice (Fin n)` for `n ≥ 2`. -/
lemma not_atomProd_le_of {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ¬ atomProd i ≤ of i := fun h ↦ by
  have hm := (OrderHomClass.mono toFreeDistrib h) (fun l ↦ decide (l ≠ i))
  rw [toFreeDistrib_atomProd_at_ne hn i] at hm
  simp only [toFreeDistrib_of, FreeDistribLattice.of_apply, decide_not, ne_eq] at hm
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hm)

private lemma atomProd_not_le_of_ne {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ¬ atomProd j ≤ atomProd i :=
  fun h ↦ not_atomProd_le_of hn j (h.trans (atomProd_le_of hij.symm))

/-- Each `atomProd i` lies strictly above `⊥` when `n ≥ 2`. -/
theorem bot_lt_atomProd {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (⊥ : FreeLattice (Fin n)) < atomProd i :=
  lt_of_le_of_ne bot_le fun hbot ↦
    not_atomProd_le_of hn i (hbot.symm.le.trans (Finset.inf'_le of (Finset.mem_univ i)))

/-- Bottom cover: `⊥ ⋖ atomProd i` in `FreeLattice (Fin n)` for `n ≥ 2`. -/
theorem bot_covBy_atomProd {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (⊥ : FreeLattice (Fin n)) ⋖ atomProd i := by
  refine ⟨bot_lt_atomProd hn i, fun w hw1 hw2 ↦ ?_⟩
  rcases atomProd_le_or_le_of hn i w with h1 | h2
  · exact hw2.not_ge h1
  · exact hw1.not_ge (Finset.le_inf' Finset.univ_nonempty of fun l _ ↦
      if hli : l = i then hli ▸ h2 else hw2.le.trans (atomProd_le_of hli))

/-- Cover above atom product: `atomProd i ⋖ atomProd i ⊔ atomProd j` (`i ≠ j`, `n ≥ 2`). -/
theorem atomProd_covBy_sup {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    atomProd i ⋖ atomProd i ⊔ atomProd j := by
  refine ⟨lt_of_le_of_ne le_sup_left fun h ↦
    atomProd_not_le_of_ne hn hij (le_sup_right.trans h.symm.le), fun w hw1 hw2 ↦ ?_⟩
  rcases atomProd_le_or_le_of hn j w with h1 | h2
  · exact hw2.not_ge (sup_le hw1.le h1)
  · exact hw1.not_ge (atomProd_eq_inf' hn i ▸ Finset.le_inf' (erase_fin_nonempty hn i) of
      fun l hl ↦ if hlj : l = j then hlj ▸ h2 else hw2.le.trans (sup_le
        (atomProd_le_of (Finset.mem_erase.mp hl).1) (atomProd_le_of hlj)))

/-- Principal down-set characterization:
`Set.Iic (atomProd i ⊔ atomProd j) = {⊥, atomProd i, atomProd j, atomProd i ⊔ atomProd j}`. -/
theorem Iic_atomProd_sup_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    Set.Iic (atomProd i ⊔ atomProd j) =
      ({⊥, atomProd i, atomProd j, atomProd i ⊔ atomProd j} : Set (FreeLattice (Fin n))) := by
  ext w; simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;>
    [exact bot_le; exact le_sup_left; exact le_sup_right; exact le_rfl]⟩
  rcases atomProd_le_or_le_of hn i w with hi1 | hi2 <;>
    rcases atomProd_le_or_le_of hn j w with hj1 | hj2
  · exact Or.inr (Or.inr (Or.inr (le_antisymm hw (sup_le hi1 hj1))))
  · exact Or.inr (Or.inl (le_antisymm (atomProd_eq_inf' hn i ▸ Finset.le_inf'
      (erase_fin_nonempty hn i) of fun l hl ↦ if hlj : l = j then hlj ▸ hj2 else hw.trans
      (sup_le (atomProd_le_of (Finset.mem_erase.mp hl).1) (atomProd_le_of hlj))) hi1))
  · exact Or.inr (Or.inr (Or.inl (le_antisymm (atomProd_eq_inf' hn j ▸ Finset.le_inf'
      (erase_fin_nonempty hn j) of fun l hl ↦ if hli : l = i then hli ▸ hi2 else hw.trans
      (sup_le (atomProd_le_of hli) (atomProd_le_of (Finset.mem_erase.mp hl).1))) hj1)))
  · exact Or.inl (le_antisymm (Finset.le_inf' Finset.univ_nonempty of fun l _ ↦
      if hli : l = i then hli ▸ hi2 else if hlj : l = j then hlj ▸ hj2
      else hw.trans (sup_le (atomProd_le_of hli) (atomProd_le_of hlj))) bot_le)

/-- `Set.Iic (atomProd i ⊔ atomProd j)` is finite and has cardinality `4` when `i ≠ j`. -/
theorem ncard_Iic_atomProd_sup {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (Set.Iic (atomProd i ⊔ atomProd j)).Finite ∧
      (Set.Iic (atomProd i ⊔ atomProd j)).ncard = 4 := by
  let S : Finset (FreeLattice (Fin n)) := {⊥, atomProd i, atomProd j, atomProd i ⊔ atomProd j}
  have hS : Set.Iic (atomProd i ⊔ atomProd j) = (S : Set (FreeLattice (Fin n))) := by
    rw [Iic_atomProd_sup_eq hn i j]; simp [S]
  rw [hS]; refine ⟨S.finite_toSet, ?_⟩; rw [Set.ncard_coe_finset]
  have h4 : atomProd i ≠ atomProd j := fun h ↦ atomProd_not_le_of_ne hn hij h.ge
  have h6 : atomProd j ≠ atomProd i ⊔ atomProd j :=
    fun h ↦ (atomProd_covBy_sup hn hij.symm).lt.ne (h.trans (sup_comm _ _))
  simp only [S]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [(bot_lt_atomProd hn i).ne, (bot_lt_atomProd hn j).ne,
      ((bot_lt_atomProd hn i).trans_le le_sup_left).ne, h4, (atomProd_covBy_sup hn hij).lt.ne, h6]

private lemma third_cover_trichotomy {n : ℕ} (hn : 3 ≤ n) (i j : Fin n)
    (v : FreeLattice (Fin n)) (hv_of : ∀ l ∈ (Finset.univ.erase i).erase j, v ≤ of l)
    (hv_u : ∀ k ∈ (Finset.univ.erase i).erase j,
      v ≤ (atomProd i ⊔ atomProd j) ⊔ atomProd k) : ∀ t : LatticeTerm (Fin n),
      v ≤ mk t ∨ mk t ≤ atomProd i ⊔ atomProd j ∨ mk t ≤ of i ∨ mk t ≤ of j := by
  intro t; have hn2 : 2 ≤ n := by omega
  let A := (Finset.univ.erase i).erase j; let u := atomProd i ⊔ atomProd j
  induction t with
  | var l =>
    by_cases hli : l = i; · exact Or.inr (Or.inr (Or.inl (hli ▸ le_rfl)))
    by_cases hlj : l = j; · exact Or.inr (Or.inr (Or.inr (hlj ▸ le_rfl)))
    exact Or.inl (hv_of l (Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, by simp⟩⟩))
  | inf s t ihs iht =>
    rw [mk_inf]; rcases ihs with hs | hs | hs | hs
    · rcases iht with ht | ht | ht | ht <;> first
        | exact Or.inl (le_inf hs ht) | exact Or.inr (Or.inl (inf_le_right.trans ht))
        | exact Or.inr (Or.inr (Or.inl (inf_le_right.trans ht)))
        | exact Or.inr (Or.inr (Or.inr (inf_le_right.trans ht)))
    · exact Or.inr (Or.inl (inf_le_left.trans hs))
    · exact Or.inr (Or.inr (Or.inl (inf_le_left.trans hs)))
    · exact Or.inr (Or.inr (Or.inr (inf_le_left.trans hs)))
  | sup s t ihs iht =>
    rw [mk_sup]; let x := mk s ⊔ mk t
    by_cases hxi : x ≤ of i; · exact Or.inr (Or.inr (Or.inl hxi))
    by_cases hxj : x ≤ of j; · exact Or.inr (Or.inr (Or.inr hxj))
    have hu : u ≤ x := sup_le ((atomProd_le_or_le_of hn2 i x).resolve_right hxi)
      ((atomProd_le_or_le_of hn2 j x).resolve_right hxj)
    have hstep : ∀ y, y ≤ of i ∨ y ≤ of j → ¬ y ≤ u → y ≤ x → v ≤ x :=
      fun y hy hyu hyx ↦ by
        have hk : ∃ k ∈ A, ¬ y ≤ of k := by
          by_contra hall; push Not at hall; rcases hy with hyi | hyj
          · exact hyu ((atomProd_eq_inf' hn2 j ▸ Finset.le_inf' (erase_fin_nonempty hn2 j) of
              fun l hl ↦ if hli : l = i then hli ▸ hyi else hall l (Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp hl).1, Finset.mem_erase.mpr ⟨hli, by simp⟩⟩)).trans
              le_sup_right)
          · exact hyu ((atomProd_eq_inf' hn2 i ▸ Finset.le_inf' (erase_fin_nonempty hn2 i) of
              fun l hl ↦ if hlj : l = j then hlj ▸ hyj else hall l
                (Finset.mem_erase.mpr ⟨hlj, hl⟩)).trans le_sup_left)
        obtain ⟨k, hkA, hnk⟩ := hk
        exact (hv_u k hkA).trans
          (sup_le hu (((atomProd_le_or_le_of hn2 k y).resolve_right hnk).trans hyx))
    by_cases hvs : v ≤ mk s; · exact Or.inl (hvs.trans le_sup_left)
    by_cases hvt : v ≤ mk t; · exact Or.inl (hvt.trans le_sup_right)
    by_cases hsu : mk s ≤ u
    · by_cases htu : mk t ≤ u; · exact Or.inr (Or.inl (sup_le hsu htu))
      exact Or.inl (hstep _ ((iht.resolve_left hvt).resolve_left htu) htu le_sup_right)
    · exact Or.inl (hstep _ ((ihs.resolve_left hvs).resolve_left hsu) hsu le_sup_left)

/-- Sharp third cover valid for all `n ≥ 3`:
`atomProd i ⊔ atomProd j ⋖`
`(∏_{k ≠ i,j} of k) ⊓ ∏_{k ≠ i,j} (atomProd i ⊔ atomProd j ⊔ atomProd k)`. -/
theorem atomProd_sup_covBy_inf_of_three_le {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    let hA : ((Finset.univ.erase i).erase j).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
    let u := atomProd i ⊔ atomProd j
    u ⋖ ((Finset.univ.erase i).erase j).inf' hA of ⊓
      ((Finset.univ.erase i).erase j).inf' hA fun k ↦ u ⊔ atomProd k := by
  classical
  intro hA u; let A := (Finset.univ.erase i).erase j
  let v := A.inf' hA of ⊓ A.inf' hA fun k ↦ u ⊔ atomProd k; have hn2 : 2 ≤ n := by omega
  have huv : u ≤ v := le_inf (Finset.le_inf' hA of fun k hk ↦
    sup_le (atomProd_le_of (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
      (atomProd_le_of (Finset.mem_erase.mp hk).1)) (Finset.le_inf' hA _ fun _ _ ↦ le_sup_left)
  have hnv : ¬ v ≤ u := fun hle ↦ by
    let F : Finset (FreeLattice (Fin n)) := A.image of ∪ A.image fun k ↦ u ⊔ atomProd k
    have hF : F.Nonempty := (hA.image of).mono Finset.subset_union_left
    have hFinf : F.inf' hF id = v := by
      rw [Finset.inf'_union (hA.image of) (hA.image _), Finset.inf'_image, Finset.inf'_image]; rfl
    have hsup_eq : ({atomProd i, atomProd j} : Finset (FreeLattice (Fin n))).sup'
        ⟨atomProd i, Finset.mem_insert_self _ _⟩ id = u := by simp [u, Finset.sup'_insert]
    rcases (freeLattice_satisfiesWhitman (Fin n)).inf'_le_sup' hF
        ⟨atomProd i, Finset.mem_insert_self _ _⟩ id id
        (hFinf.symm ▸ hle.trans hsup_eq.symm.le) with ⟨p, hp, hpu⟩ | ⟨b, hb, hvb⟩
    · rw [hsup_eq] at hpu; rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hkA
        rcases (of_le_sup_iff k (atomProd i) (atomProd j)).mp hpu with h1 | h2
        · exact hkj (of_le_of_iff.mp (h1.trans (atomProd_le_of hij.symm)))
        · exact (Finset.mem_erase.mp hki).1 (of_le_of_iff.mp (h2.trans (atomProd_le_of hij)))
      · obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hp2
        obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hkA
        exact not_atomProd_le_of hn2 k ((le_sup_right.trans hpu).trans
          (sup_le (atomProd_le_of (Finset.mem_erase.mp hki).1) (atomProd_le_of hkj)))
    · rw [hFinf] at hvb
      exact Finset.mem_insert.mp hb |>.elim
        (fun h ↦ not_atomProd_le_of hn2 j
          ((le_sup_right.trans huv).trans ((h ▸ hvb).trans (atomProd_le_of hij.symm))))
        fun h ↦ not_atomProd_le_of hn2 i ((le_sup_left.trans huv).trans
          (((Finset.mem_singleton.mp h) ▸ hvb).trans (atomProd_le_of hij)))
  refine ⟨lt_of_le_of_ne huv fun heq ↦ hnv heq.ge, fun w hw1 hw2 ↦ ind (fun t ht1 ht2 ↦ ?_)
    w hw1 hw2⟩
  rcases third_cover_trichotomy hn i j v (fun l hl ↦ inf_le_left.trans (Finset.inf'_le of hl))
      (fun k hk ↦ inf_le_right.trans (Finset.inf'_le _ hk)) t with h | h | h | h <;> first
    | exact ht2.not_ge h | exact ht1.not_ge h
    | exact not_atomProd_le_of hn2 i (le_sup_left.trans (ht1.le.trans h))
    | exact not_atomProd_le_of hn2 j (le_sup_right.trans (ht1.le.trans h))

/-- Third cover valid for `n ≥ 4`:
`atomProd i ⊔ atomProd j ⋖ ∏_{k ≠ i, j} (atomProd i ⊔ atomProd j ⊔ atomProd k)`. -/
theorem atomProd_sup_covBy_of_four_le {n : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    let hA : ((Finset.univ.erase i).erase j).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega)
    let u := atomProd i ⊔ atomProd j
    u ⋖ ((Finset.univ.erase i).erase j).inf' hA fun k ↦ u ⊔ atomProd k := by
  intro hA u; let A := (Finset.univ.erase i).erase j
  have hcardA : 2 ≤ A.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  have hle_of : A.inf' hA (fun k ↦ u ⊔ atomProd k) ≤ A.inf' hA of :=
    Finset.le_inf' hA of fun l hl ↦ by
      have hcard_er : (A.erase l).card = A.card - 1 := Finset.card_erase_of_mem hl
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase l).card)
      obtain ⟨hkl, hkA⟩ := Finset.mem_erase.mp hk
      obtain ⟨hlj, hli⟩ := Finset.mem_erase.mp hl
      exact (Finset.inf'_le (fun k ↦ u ⊔ atomProd k) hkA).trans (sup_le (sup_le
        (atomProd_le_of (Finset.mem_erase.mp hli).1) (atomProd_le_of hlj))
        (atomProd_le_of hkl.symm))
  have heq : A.inf' hA of ⊓ A.inf' hA (fun k ↦ u ⊔ atomProd k) =
      A.inf' hA (fun k ↦ u ⊔ atomProd k) := inf_eq_right.mpr hle_of
  dsimp only [A] at heq; rw [← heq]; exact atomProd_sup_covBy_inf_of_three_le (by omega) hij

/-- Separation witness at `n = 3`: `atomProd 0 ⊔ atomProd 1` does not cover
`atomProd 0 ⊔ atomProd 1 ⊔ atomProd 2` because
`of 2 ⊓ (atomProd 0 ⊔ atomProd 1 ⊔ atomProd 2)` lies strictly between them. -/
theorem not_covBy_atomProd_sup_atomProd_fin_three :
    let u : FreeLattice (Fin 3) := atomProd 0 ⊔ atomProd 1
    let v : FreeLattice (Fin 3) := u ⊔ atomProd 2
    let w : FreeLattice (Fin 3) := of 2 ⊓ v
    u < w ∧ w < v ∧ ¬ (u ⋖ v) := by
  intro u v w
  have hatom : ∀ a b c : Fin 3, b ≠ a → c ≠ a → b ≠ c →
      atomProd a = of b ⊓ of c := fun a b c hba hca hbc ↦ by
    rw [atomProd_eq_inf' (by omega)]
    refine le_antisymm (le_inf
      (Finset.inf'_le of (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩))
      (Finset.inf'_le of (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩)))
      (Finset.le_inf' _ of fun l hl ↦ ?_)
    have hla := (Finset.mem_erase.mp hl).1
    rcases (by omega : l = b ∨ l = c) with rfl | rfl <;> [exact inf_le_left; exact inf_le_right]
  have h0 : atomProd (0 : Fin 3) = of 1 ⊓ of 2 :=
    by simpa using hatom 0 1 2 (by decide) (by decide) (by decide)
  have h1 : atomProd (1 : Fin 3) = of 0 ⊓ of 2 :=
    by simpa using hatom 1 0 2 (by decide) (by decide) (by decide)
  have h2 : atomProd (2 : Fin 3) = of 0 ⊓ of 1 :=
    by simpa using hatom 2 0 1 (by decide) (by decide) (by decide)
  have huw : u < w := lt_iff_le_not_ge.mpr
    ⟨by dsimp [u, v, w]; rw [h0, h1, h2]; decide, by dsimp [u, v, w]; rw [h0, h1, h2]; decide⟩
  have hwv : w < v := lt_iff_le_not_ge.mpr
    ⟨by dsimp [u, v, w]; rw [h0, h1, h2]; decide, by dsimp [u, v, w]; rw [h0, h1, h2]; decide⟩
  exact ⟨huw, hwv, fun hcov ↦ hcov.2 huw hwv⟩

end FreeLattice

end AtomCovers
