module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Catalan Enumeration of Length-3 Pattern-Avoiding Permutations

This module establishes the exact Catalan enumeration of `Equiv.Perm (Fin n)` avoiding any of the
four length-3 non-monotone patterns `perm312`, `perm231`, `perm132`, and `perm213` (complementing
the `123`/`321` bijection in `PaperLib.Combinatorics.Enumerative.Krattenthaler`).

1. **Block decomposition for `312`-avoiding permutations**: for `ω : Equiv.Perm (Fin (n + 1))`
   avoiding `perm312`, if `k = ω.symm 0` is the position of `0`, every value to the left of `k`
   is strictly smaller than every value to the right of `k`, inducing the Catalan block-splitting
   bijection `Equiv.Perm.avoids312SplitEquiv`.
2. **Catalan counts**: induction yields
   `Equiv.Perm.card_avoidsPattern_perm312_eq_catalan`, and dihedral symmetries from
   `PaperLib.Combinatorics.PermutationPattern.SmallPatterns` immediately transport this count
   to `perm231`, `perm132`, and `perm213`.

## Main declarations

- `Equiv.Perm.avoids312SplitEquiv`: recursive Catalan block decomposition of `312`-avoiding
  permutations around the position of `0`.
- `Equiv.Perm.card_avoidsPattern_perm312_eq_catalan`,
  `Equiv.Perm.card_avoidsPattern_perm231_eq_catalan`,
  `Equiv.Perm.card_avoidsPattern_perm132_eq_catalan`,
  `Equiv.Perm.card_avoidsPattern_perm213_eq_catalan`: Catalan enumeration of all four
  non-monotone length-3 pattern avoidance classes.
- `Equiv.Perm.card_avoidsPattern_perm312_three`,
  `Equiv.Perm.card_avoidsPattern_perm312_four`: concrete verification witnesses on `Fin 3` and
  `Fin 4`.
-/

public section

namespace Equiv.Perm

section BlockSplit312

private lemma val_lt_val_of_lt_symm_zero_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {a c : Fin (n + 1)}
    (ha : a < ω.symm 0) (hc : ω.symm 0 < c) : ω a < ω c := by
  have hav := (avoidsPattern_perm312_iff ω).mp hω a (ω.symm 0) c ha hc
  have hzero : ω (ω.symm 0) = 0 := ω.apply_symm_apply 0
  have hc_pos : ω (ω.symm 0) < ω c := by
    rw [hzero]
    exact Fin.pos_of_ne_zero fun hcz ↦ hc.ne' (ω.injective (hcz.trans hzero.symm))
  by_contra hnot
  rcases lt_or_eq_of_le (not_lt.mp hnot) with hca | hca
  · exact hav ⟨hc_pos, hca⟩
  · exact (ha.trans hc).ne (ω.injective hca.symm)

private lemma val_le_of_lt_symm_zero {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {a : Fin (n + 1)}
    (ha : a < ω.symm 0) : (ω a).1 ≤ (ω.symm 0).1 := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun c ↦ ω.symm 0 < c
  have hcardS : S.card = n - (ω.symm 0).1 := by
    have hbij : S = Finset.Ioi (ω.symm 0) := by ext c; simp [S]
    rw [hbij, Fin.card_Ioi]
    omega
  have himg : S.image ω ⊆ Finset.Ioi (ω a) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact Finset.mem_Ioi.mpr (val_lt_val_of_lt_symm_zero_lt hω ha hc)
  have hle : S.card ≤ (Finset.Ioi (ω a)).card := by
    rw [← Finset.card_image_of_injective S ω.injective]
    exact Finset.card_le_card himg
  rw [hcardS, Fin.card_Ioi] at hle
  have hlt := (ω a).isLt
  have hk := (ω.symm 0).isLt
  omega

private lemma val_pos_of_lt_symm_zero {n : ℕ} {ω : Perm (Fin (n + 1))}
    {a : Fin (n + 1)} (ha : a < ω.symm 0) : 1 ≤ (ω a).1 := by
  have hne : ω a ≠ 0 := fun hz ↦ ha.ne (ω.injective (hz.trans (ω.apply_symm_apply 0).symm))
  exact Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))

private lemma symm_zero_lt_val_of_symm_zero_lt {n : ℕ} {ω : Perm (Fin (n + 1))}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {c : Fin (n + 1)}
    (hc : ω.symm 0 < c) : (ω.symm 0).1 < (ω c).1 := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun a ↦ a < ω.symm 0
  have hcardS : S.card = (ω.symm 0).1 := by
    have hbij : S = Finset.Iio (ω.symm 0) := by ext a; simp [S]
    rw [hbij, Fin.card_Iio]
  have himg : S.image ω ⊆ Finset.Ioo 0 (ω c) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.mem_Ioo.mpr
      ⟨Fin.pos_of_ne_zero fun hz ↦ ?_, val_lt_val_of_lt_symm_zero_lt hω ha hc⟩
    exact ha.ne (ω.injective (hz.trans (ω.apply_symm_apply 0).symm))
  have hle : S.card ≤ (Finset.Ioo 0 (ω c)).card := by
    rw [← Finset.card_image_of_injective S ω.injective]
    exact Finset.card_le_card himg
  have hc_pos : 0 < (ω c).1 :=
    Nat.pos_of_ne_zero fun h ↦ hc.ne' (ω.injective ((Fin.ext h).trans (ω.apply_symm_apply 0).symm))
  rw [hcardS, Fin.card_Ioo] at hle
  dsimp only [Fin.val_zero] at hle
  omega

private noncomputable def splitLeft312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    Perm (Fin (ω.symm 0).1) :=
  let k := ω.symm 0
  let f : Fin k.1 → Fin k.1 := fun i ↦
    ⟨(ω ⟨i.1, i.isLt.trans k.isLt⟩).1 - 1, by
      have ha : (⟨i.1, i.isLt.trans k.isLt⟩ : Fin (n + 1)) < ω.symm 0 := Fin.lt_def.mpr i.isLt
      have hle := val_le_of_lt_symm_zero hω ha
      have hpos := val_pos_of_lt_symm_zero ha
      omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    have hi : 1 ≤ (ω ⟨i.1, i.isLt.trans k.isLt⟩).1 :=
      val_pos_of_lt_symm_zero (Fin.lt_def.mpr i.isLt)
    have hj : 1 ≤ (ω ⟨j.1, j.isLt.trans k.isLt⟩).1 :=
      val_pos_of_lt_symm_zero (Fin.lt_def.mpr j.isLt)
    have hval : (ω ⟨i.1, i.isLt.trans k.isLt⟩).1 = (ω ⟨j.1, j.isLt.trans k.isLt⟩).1 := by
      have := congrArg Fin.val hij
      dsimp only [f] at this
      omega
    exact congrArg (Fin.val : Fin (n + 1) → ℕ) (ω.injective (Fin.ext hval))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

private lemma val_splitLeft312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) (i : Fin (ω.symm 0).1) :
    (splitLeft312 ω hω i).1 = (ω ⟨i.1, i.isLt.trans (ω.symm 0).isLt⟩).1 - 1 := rfl

private lemma splitLeft312_avoids {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    (splitLeft312 ω hω).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  intro i j m hij hjm ⟨hjm_val, hmi_val⟩
  have hav := (avoidsPattern_perm312_iff ω).mp hω
    ⟨i.1, i.isLt.trans (ω.symm 0).isLt⟩
    ⟨j.1, j.isLt.trans (ω.symm 0).isLt⟩
    ⟨m.1, m.isLt.trans (ω.symm 0).isLt⟩ hij hjm
  have hi1 : 1 ≤ (ω ⟨i.1, i.isLt.trans (ω.symm 0).isLt⟩).1 :=
    val_pos_of_lt_symm_zero (Fin.lt_def.mpr i.isLt)
  have hj1 : 1 ≤ (ω ⟨j.1, j.isLt.trans (ω.symm 0).isLt⟩).1 :=
    val_pos_of_lt_symm_zero (Fin.lt_def.mpr j.isLt)
  have hm1 : 1 ≤ (ω ⟨m.1, m.isLt.trans (ω.symm 0).isLt⟩).1 :=
    val_pos_of_lt_symm_zero (Fin.lt_def.mpr m.isLt)
  change (splitLeft312 ω hω j).1 < (splitLeft312 ω hω m).1 at hjm_val
  change (splitLeft312 ω hω m).1 < (splitLeft312 ω hω i).1 at hmi_val
  rw [val_splitLeft312, val_splitLeft312] at hjm_val hmi_val
  exact hav ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private noncomputable def splitRight312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    Perm (Fin (n - (ω.symm 0).1)) :=
  let k := ω.symm 0
  let f : Fin (n - k.1) → Fin (n - k.1) := fun j ↦
    ⟨(ω ⟨k.1 + 1 + j.1, by have := j.isLt; omega⟩).1 - (k.1 + 1), by
      have hj := j.isLt
      have hval := (ω ⟨k.1 + 1 + j.1, by omega⟩).isLt
      omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    have hiLt := i.isLt
    have hjLt := j.isLt
    have hi := symm_zero_lt_val_of_symm_zero_lt hω
      (Fin.lt_def.mpr (by dsimp only; omega) :
        ω.symm 0 < ⟨k.1 + 1 + i.1, by omega⟩)
    have hj := symm_zero_lt_val_of_symm_zero_lt hω
      (Fin.lt_def.mpr (by dsimp only; omega) :
        ω.symm 0 < ⟨k.1 + 1 + j.1, by omega⟩)
    have hval : (ω ⟨k.1 + 1 + i.1, by omega⟩).1 = (ω ⟨k.1 + 1 + j.1, by omega⟩).1 := by
      have := congrArg Fin.val hij
      dsimp only [f] at this
      omega
    have hinj := congrArg (Fin.val : Fin (n + 1) → ℕ) (ω.injective (Fin.ext hval))
    dsimp only at hinj
    omega
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)

private lemma val_splitRight312 {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) (j : Fin (n - (ω.symm 0).1)) :
    (splitRight312 ω hω j).1 =
      (ω ⟨(ω.symm 0).1 + 1 + j.1, by have := j.isLt; omega⟩).1 - ((ω.symm 0).1 + 1) := rfl

private lemma splitRight312_avoids {n : ℕ} (ω : Perm (Fin (n + 1)))
    (hω : ω.AvoidsPattern PatternPerm.perm312) :
    (splitRight312 ω hω).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  intro i j m hij hjm ⟨hjm_val, hmi_val⟩
  let k := ω.symm 0
  have hiLt := i.isLt
  have hjLt := j.isLt
  have hmLt := m.isLt
  have hav := (avoidsPattern_perm312_iff ω).mp hω
    ⟨k.1 + 1 + i.1, by omega⟩ ⟨k.1 + 1 + j.1, by omega⟩ ⟨k.1 + 1 + m.1, by omega⟩
    (Fin.lt_def.mpr (by change i.1 < j.1 at hij; dsimp only; omega))
    (Fin.lt_def.mpr (by change j.1 < m.1 at hjm; dsimp only; omega))
  have hi := symm_zero_lt_val_of_symm_zero_lt hω
    (Fin.lt_def.mpr (by dsimp only; omega) : ω.symm 0 < ⟨k.1 + 1 + i.1, by omega⟩)
  have hj := symm_zero_lt_val_of_symm_zero_lt hω
    (Fin.lt_def.mpr (by dsimp only; omega) : ω.symm 0 < ⟨k.1 + 1 + j.1, by omega⟩)
  have hm := symm_zero_lt_val_of_symm_zero_lt hω
    (Fin.lt_def.mpr (by dsimp only; omega) : ω.symm 0 < ⟨k.1 + 1 + m.1, by omega⟩)
  change (splitRight312 ω hω j).1 < (splitRight312 ω hω m).1 at hjm_val
  change (splitRight312 ω hω m).1 < (splitRight312 ω hω i).1 at hmi_val
  rw [val_splitRight312, val_splitRight312] at hjm_val hmi_val
  dsimp only [k] at hi hj hm hav
  exact hav ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private def join312Fun {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) (i : Fin (n + 1)) : Fin (n + 1) :=
  if hi : i.1 < k.1 then
    ⟨(α ⟨i.1, hi⟩).1 + 1, by have := (α ⟨i.1, hi⟩).isLt; have := k.isLt; omega⟩
  else if _heq : i.1 = k.1 then 0
  else
    ⟨k.1 + 1 + (β ⟨i.1 - (k.1 + 1), by omega⟩).1, by
      have := (β ⟨i.1 - (k.1 + 1), by omega⟩).isLt; omega⟩

private lemma join312Fun_lt_val {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) {i : Fin (n + 1)} (hi : i.1 < k.1) :
    (join312Fun k α β i).1 = (α ⟨i.1, hi⟩).1 + 1 := by
  simp [join312Fun, hi]

private lemma join312Fun_eq {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) {i : Fin (n + 1)} (hi : i.1 = k.1) :
    join312Fun k α β i = 0 := by
  simp [join312Fun, hi]

private lemma join312Fun_gt_val {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) {i : Fin (n + 1)} (hi : k.1 < i.1) :
    (join312Fun k α β i).1 = k.1 + 1 + (β ⟨i.1 - (k.1 + 1), by omega⟩).1 := by
  simp [join312Fun, Nat.not_lt.mpr hi.le, hi.ne']

private lemma join312Fun_lt_bounds {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) {i : Fin (n + 1)} (hi : i.1 < k.1) :
    1 ≤ (join312Fun k α β i).1 ∧ (join312Fun k α β i).1 ≤ k.1 := by
  rw [join312Fun_lt_val k α β hi]
  have := (α ⟨i.1, hi⟩).isLt
  omega

private lemma join312Fun_gt_bound {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) {i : Fin (n + 1)} (hi : k.1 < i.1) :
    k.1 + 1 ≤ (join312Fun k α β i).1 := by
  rw [join312Fun_gt_val k α β hi]
  omega

private lemma join312Fun_injective {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) : Function.Injective (join312Fun k α β) := by
  intro i j hij
  have hij_val : (join312Fun k α β i).1 = (join312Fun k α β j).1 := congrArg Fin.val hij
  rcases lt_trichotomy i.1 k.1 with hi | hi | hi <;>
    rcases lt_trichotomy j.1 k.1 with hj | hj | hj
  · rw [join312Fun_lt_val k α β hi, join312Fun_lt_val k α β hj] at hij_val
    have hinj := congrArg (Fin.val : Fin k.1 → ℕ)
      (α.injective (Fin.ext (by omega : (α ⟨i.1, hi⟩).1 = (α ⟨j.1, hj⟩).1)))
    exact Fin.ext hinj
  · have hb := (join312Fun_lt_bounds k α β hi).1
    rw [join312Fun_eq k α β hj, Fin.val_zero] at hij_val
    omega
  · have hb1 := (join312Fun_lt_bounds k α β hi).2
    have hb2 := join312Fun_gt_bound k α β hj
    omega
  · have hb := (join312Fun_lt_bounds k α β hj).1
    rw [join312Fun_eq k α β hi, Fin.val_zero] at hij_val
    omega
  · exact Fin.ext (hi.trans hj.symm)
  · have hb := join312Fun_gt_bound k α β hj
    rw [join312Fun_eq k α β hi, Fin.val_zero] at hij_val
    omega
  · have hb1 := join312Fun_gt_bound k α β hi
    have hb2 := (join312Fun_lt_bounds k α β hj).2
    omega
  · have hb := join312Fun_gt_bound k α β hi
    rw [join312Fun_eq k α β hj, Fin.val_zero] at hij_val
    omega
  · rw [join312Fun_gt_val k α β hi, join312Fun_gt_val k α β hj] at hij_val
    have hinj := congrArg (Fin.val : Fin (n - k.1) → ℕ)
      (β.injective (Fin.ext (by omega : (β ⟨i.1 - (k.1 + 1), by omega⟩).1 =
        (β ⟨j.1 - (k.1 + 1), by omega⟩).1)))
    dsimp only at hinj
    exact Fin.ext (by omega)

private noncomputable def join312 {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) : Perm (Fin (n + 1)) :=
  Equiv.ofBijective (join312Fun k α β)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨join312Fun_injective k α β, rfl⟩)

private lemma join312_symm_zero {n : ℕ} (k : Fin (n + 1)) (α : Perm (Fin k.1))
    (β : Perm (Fin (n - k.1))) : (join312 k α β).symm 0 = k := by
  rw [Equiv.symm_apply_eq]
  symm
  exact join312Fun_eq k α β rfl

private lemma join312_avoids {n : ℕ} (k : Fin (n + 1))
    (α : {p : Perm (Fin k.1) // p.AvoidsPattern PatternPerm.perm312})
    (β : {p : Perm (Fin (n - k.1)) // p.AvoidsPattern PatternPerm.perm312}) :
    (join312 k α.1 β.1).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  intro a b c hab hbc ⟨hbc_val, hca_val⟩
  have h1 : (join312Fun k α.1 β.1 b).1 < (join312Fun k α.1 β.1 c).1 := hbc_val
  have h2 : (join312Fun k α.1 β.1 c).1 < (join312Fun k α.1 β.1 a).1 := hca_val
  have hab' : a.1 < b.1 := hab
  have hbc' : b.1 < c.1 := hbc
  by_cases ha : a.1 < k.1
  · by_cases hc : c.1 < k.1
    · have hb : b.1 < k.1 := hbc'.trans hc
      rw [join312Fun_lt_val k α.1 β.1 hb, join312Fun_lt_val k α.1 β.1 hc] at h1
      rw [join312Fun_lt_val k α.1 β.1 hc, join312Fun_lt_val k α.1 β.1 ha] at h2
      have hα := (avoidsPattern_perm312_iff α.1).mp α.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩
        (Fin.lt_def.mpr hab') (Fin.lt_def.mpr hbc')
      exact hα ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · by_cases hceq : c.1 = k.1
      · rw [join312Fun_eq k α.1 β.1 hceq, Fin.val_zero] at h1
        omega
      · have hck : k.1 < c.1 := by omega
        have hcb := join312Fun_gt_bound k α.1 β.1 hck
        have habnd := (join312Fun_lt_bounds k α.1 β.1 ha).2
        omega
  · by_cases haeq : a.1 = k.1
    · rw [join312Fun_eq k α.1 β.1 haeq, Fin.val_zero] at h2
      omega
    · have hak : k.1 < a.1 := by omega
      have hbk : k.1 < b.1 := hak.trans hab'
      have hck : k.1 < c.1 := hbk.trans hbc'
      rw [join312Fun_gt_val k α.1 β.1 hbk, join312Fun_gt_val k α.1 β.1 hck] at h1
      rw [join312Fun_gt_val k α.1 β.1 hck, join312Fun_gt_val k α.1 β.1 hak] at h2
      have hβ := (avoidsPattern_perm312_iff β.1).mp β.2
        ⟨a.1 - (k.1 + 1), by omega⟩ ⟨b.1 - (k.1 + 1), by omega⟩ ⟨c.1 - (k.1 + 1), by omega⟩
        (Fin.lt_def.mpr (by change a.1 - (k.1 + 1) < b.1 - (k.1 + 1); omega))
        (Fin.lt_def.mpr (by change b.1 - (k.1 + 1) < c.1 - (k.1 + 1); omega))
      exact hβ ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

private lemma sigma_pair_eq_of_eq {n : ℕ} {k k' : Fin (n + 1)} (hk : k' = k)
    {L' : {p : Perm (Fin k'.1) // p.AvoidsPattern PatternPerm.perm312}}
    {R' : {p : Perm (Fin (n - k'.1)) // p.AvoidsPattern PatternPerm.perm312}}
    {L : {p : Perm (Fin k.1) // p.AvoidsPattern PatternPerm.perm312}}
    {R : {p : Perm (Fin (n - k.1)) // p.AvoidsPattern PatternPerm.perm312}}
    (hL : ∀ i j, i.1 = j.1 → (L'.1 i).1 = (L.1 j).1)
    (hR : ∀ i j, i.1 = j.1 → (R'.1 i).1 = (R.1 j).1) :
    (⟨k', L', R'⟩ : Σ m : Fin (n + 1),
      {p : Perm (Fin m.1) // p.AvoidsPattern PatternPerm.perm312} ×
      {p : Perm (Fin (n - m.1)) // p.AvoidsPattern PatternPerm.perm312}) =
      ⟨k, L, R⟩ := by
  subst hk
  congr 1
  ext i
  · exact hL i i rfl
  · exact hR i i rfl

/-- Recursive block decomposition of `312`-avoiding permutations of `Fin (n + 1)` around the
unique index `k = ω.symm 0` where `ω` attains `0`. -/
noncomputable def avoids312SplitEquiv (n : ℕ) :
    {ω : Perm (Fin (n + 1)) // ω.AvoidsPattern PatternPerm.perm312} ≃
      Σ k : Fin (n + 1),
        {α : Perm (Fin k.1) // α.AvoidsPattern PatternPerm.perm312} ×
        {β : Perm (Fin (n - k.1)) // β.AvoidsPattern PatternPerm.perm312} where
  toFun ω := ⟨ω.1.symm 0,
    ⟨splitLeft312 ω.1 ω.2, splitLeft312_avoids ω.1 ω.2⟩,
    ⟨splitRight312 ω.1 ω.2, splitRight312_avoids ω.1 ω.2⟩⟩
  invFun p := ⟨join312 p.1 p.2.1.1 p.2.2.1, join312_avoids p.1 p.2.1 p.2.2⟩
  left_inv ω := Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
    change (join312Fun (ω.1.symm 0) (splitLeft312 ω.1 ω.2) (splitRight312 ω.1 ω.2) i).1 =
      (ω.1 i).1
    rcases lt_trichotomy i.1 (ω.1.symm 0).1 with hlt | heq | hgt
    · rw [join312Fun_lt_val _ _ _ hlt, val_splitLeft312]
      have hpos : 1 ≤ (ω.1 i).1 := val_pos_of_lt_symm_zero (Fin.lt_def.mpr hlt)
      have hcongr : (ω.1 ⟨(⟨i.1, hlt⟩ : Fin (ω.1.symm 0).1).1,
          hlt.trans (ω.1.symm 0).isLt⟩).1 = (ω.1 i).1 := rfl
      omega
    · have hieq : i = ω.1.symm 0 := Fin.ext heq
      subst hieq
      rw [join312Fun_eq _ _ _ rfl]
      simp
    · rw [join312Fun_gt_val _ _ _ hgt, val_splitRight312]
      have hval := symm_zero_lt_val_of_symm_zero_lt ω.2 (Fin.lt_def.mpr hgt)
      have hcongr : (ω.1 ⟨(ω.1.symm 0).1 + 1 +
          (⟨i.1 - ((ω.1.symm 0).1 + 1), by omega⟩ : Fin (n - (ω.1.symm 0).1)).1,
          by dsimp only; omega⟩).1 = (ω.1 i).1 :=
        congrArg (fun x ↦ (ω.1 x).1) (Fin.ext (by dsimp only; omega))
      omega
  right_inv p := by
    rcases p with ⟨k, ⟨α, hα⟩, ⟨β, hβ⟩⟩
    have hk : (join312 k α β).symm 0 = k := join312_symm_zero k α β
    refine sigma_pair_eq_of_eq hk (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · rw [val_splitLeft312]
      have hi : i.1 < k.1 := by rw [hij]; exact j.isLt
      change (join312Fun k α β ⟨i.1, _⟩).1 - 1 = (α j).1
      rw [join312Fun_lt_val k α β hi]
      have heq : (⟨i.1, hi⟩ : Fin k.1) = j := Fin.ext hij
      rw [heq]
      omega
    · rw [val_splitRight312]
      have hkval : ((join312 k α β).symm 0).1 = k.1 := congrArg Fin.val hk
      have hlt : k.1 < ((join312 k α β).symm 0).1 + 1 + i.1 := by omega
      change (join312Fun k α β ⟨((join312 k α β).symm 0).1 + 1 + i.1, _⟩).1 -
        (((join312 k α β).symm 0).1 + 1) = (β j).1
      rw [join312Fun_gt_val k α β hlt]
      have heq : (⟨((join312 k α β).symm 0).1 + 1 + i.1 - (k.1 + 1), by omega⟩ :
          Fin (n - k.1)) = j := Fin.ext (by dsimp only; omega)
      rw [heq]
      omega

end BlockSplit312

section CatalanEnumeration

private theorem card_subtype_avoids312 (n : ℕ) :
    Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm312} = catalan n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have : Unique {ω : Perm (Fin 0) // ω.AvoidsPattern PatternPerm.perm312} :=
        ⟨⟨⟨1, avoidsPattern_zero 1 _⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      simp [Fintype.card_unique]
    | succ m =>
      rw [Fintype.card_congr (avoids312SplitEquiv m), Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, ih k.1 k.isLt, ih (m - k.1) (by omega)]

/-- The number of `312`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm312_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm312).card =
      catalan n := by
  rw [← Fintype.card_subtype]
  exact card_subtype_avoids312 n

/-- The number of `231`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm231_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm231).card =
      catalan n := by
  rw [← card_avoidsPattern_perm312_eq_catalan n]
  refine Finset.card_bij (fun ω _ ↦ ω⁻¹) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ inv_injective h) (fun ω hω ↦ ⟨ω⁻¹, ?_, inv_inv ω⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_inv_iff, PatternPerm.inv_perm312]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_inv_iff, PatternPerm.inv_perm231]

/-- The number of `132`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm132_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm132).card =
      catalan n := by
  rw [← card_avoidsPattern_perm312_eq_catalan n]
  refine Finset.card_bij (fun ω _ ↦ Fin.revPerm * ω) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun ω hω ↦ ⟨Fin.revPerm * ω, ?_, by ext x; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_revPerm_mul_iff, PatternPerm.complement_perm312]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_revPerm_mul_iff, PatternPerm.complement_perm132]

/-- The number of `213`-avoiding permutations in `Equiv.Perm (Fin n)` is `catalan n`. -/
theorem card_avoidsPattern_perm213_eq_catalan (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern PatternPerm.perm213).card =
      catalan n := by
  rw [← card_avoidsPattern_perm312_eq_catalan n]
  refine Finset.card_bij (fun ω _ ↦ ω * Fin.revPerm) (fun ω hω ↦ ?_)
    (fun _ _ _ _ h ↦ mul_right_cancel h) (fun ω hω ↦ ⟨ω * Fin.revPerm, ?_, by ext x; simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm312]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rwa [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm213]

end CatalanEnumeration

section Witnesses

/-- In `S_3`, exactly `5 = catalan 3` permutations avoid `312`. -/
theorem card_avoidsPattern_perm312_three :
    (Finset.univ.filter fun ω : Perm (Fin 3) ↦ ω.AvoidsPattern PatternPerm.perm312).card = 5 := by
  rw [card_avoidsPattern_perm312_eq_catalan]
  exact catalan_three

/-- In `S_4`, exactly `14 = catalan 4` permutations avoid `312` (whereas `|S_4| = 24`). -/
theorem card_avoidsPattern_perm312_four :
    (Finset.univ.filter fun ω : Perm (Fin 4) ↦ ω.AvoidsPattern PatternPerm.perm312).card = 14 := by
  rw [card_avoidsPattern_perm312_eq_catalan, catalan_eq_centralBinom_div]
  norm_num [Nat.centralBinom, Nat.choose]

end Witnesses

end Equiv.Perm
