module

public import PaperLib.Combinatorics.Permutation.GeneratingTree4132
public import PaperLib.Combinatorics.PermutationPattern.Baxter
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Generating Tree for `2413`-Avoiding Permutations and Wilf Equivalence with `1342`

Constructs a finite-set-labeled generating tree for `2413`-avoiding permutations whose succession
rule equals `PatternPerm.bonaTreeChildren` from `GeneratingTree4132`. Matching the root label
`(2, ∅)` at length `1` yields exact equality of avoidance counts for all lengths and hence the
Wilf equivalences `4132 ~ 2413` and `1342 ~ 2413`.

## Main definitions

- `Equiv.Perm.inactPrefixCount2413`: count of active sites left of `jt` newly deactivated by
  inserting the maximum at `jt`.
- `Equiv.Perm.label2413`: generating-tree label `(k, A)` for `2413`-avoidance.

## Main results

- `Equiv.Perm.mem_activeSites_perm2413_iff`, `Equiv.Perm.activeSiteCountFor_perm2413_insertMax`,
  `Equiv.Perm.map_label2413_activeSites_perm2413`: active-site characterization, count update, and
  child-label multiset identity.
- `Equiv.Perm.card_avoidingFibers_perm2413`,
  `Equiv.Perm.card_avoidsPattern_perm2413_eq_bonaTreeCount`,
  `Equiv.Perm.card_avoidsPattern_perm4132_eq_perm2413`,
  `Equiv.Perm.card_avoidsPattern_perm1342_eq_perm2413`,
  `PatternPerm.isWilfEquivalent_perm4132_perm2413`,
  `PatternPerm.isWilfEquivalent_perm1342_perm2413`: enumeration and Wilf equivalence.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Equiv.Perm

open PatternPerm

section ActiveSites2413

private def has2413At {m : ℕ} (w : Perm (Fin m)) (j : ℕ) : Prop :=
  ∃ a b c : Fin m, a.val < j ∧ j ≤ b.val ∧ b < c ∧ w b < w a ∧ w a < w c

private def newInactAt {m : ℕ} (w : Perm (Fin m)) (s t : ℕ) : Prop :=
  ∃ a b : Fin m, a.val < s ∧ s ≤ b.val ∧ b.val < t ∧ w b < w a

private instance instDecidableNewInactAt {m : ℕ} (w : Perm (Fin m)) (s t : ℕ) :
    Decidable (newInactAt w s t) :=
  inferInstanceAs (Decidable (∃ a b : Fin m, a.val < s ∧ s ≤ b.val ∧ b.val < t ∧ w b < w a))

private lemma newInactAt_mono_right {m : ℕ} {w : Perm (Fin m)} {s t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h : newInactAt w s t₁) : newInactAt w s t₂ :=
  let ⟨a, b, ha, hsb, hbt, hba⟩ := h; ⟨a, b, ha, hsb, lt_of_lt_of_le hbt hle, hba⟩

private lemma not_newInactAt_zero {m : ℕ} (w : Perm (Fin m)) (t : ℕ) : ¬ newInactAt w 0 t :=
  fun ⟨_, _, ha, _⟩ ↦ Nat.not_lt_zero _ ha

private lemma not_newInactAt_of_ge {m : ℕ} (w : Perm (Fin m)) {s t : ℕ} (h : t ≤ s) :
    ¬ newInactAt w s t := fun ⟨_, _, _, hsb, hbt, _⟩ ↦ by omega

private lemma val_succAbove_of_lt {m : ℕ} {j : Fin (m + 1)} {a : Fin m} (h : a.val < j.val) :
    (j.succAbove a).val = a.val := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h)]; rfl

private lemma val_succAbove_of_le {m : ℕ} {j : Fin (m + 1)} {a : Fin m} (h : j.val ≤ a.val) :
    (j.succAbove a).val = a.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr h)]; rfl

private lemma val_succAbove_lt_iff {m : ℕ} (jt : Fin (m + 1)) (a : Fin m) (p : ℕ) :
    (jt.succAbove a).val < p ↔ a.val < if p ≤ jt.val then p else p - 1 := by
  by_cases h : a.val < jt.val
  · rw [val_succAbove_of_lt h]; split_ifs <;> omega
  · rw [val_succAbove_of_le (Nat.le_of_not_lt h)]; split_ifs <;> omega

private lemma le_val_succAbove_iff {m : ℕ} (jt : Fin (m + 1)) (b : Fin m) (p : ℕ) :
    p ≤ (jt.succAbove b).val ↔ (if p ≤ jt.val then p else p - 1) ≤ b.val := by
  rw [← not_lt, val_succAbove_lt_iff, not_lt]

private lemma card_split_fin {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    S.card = (S.filter (· < a)).card + (if a ∈ S then 1 else 0) + (S.filter (a < ·)).card := by
  have h1 := (Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ a))).symm
  have h2 := (Finset.card_filter_add_card_filter_not (s := S.filter (· ≤ a)) (p := (· < a))).symm
  have hgt : S.filter (fun x ↦ ¬ x ≤ a) = S.filter (a < ·) := by ext; simp [not_le]
  have hlt : (S.filter (· ≤ a)).filter (· < a) = S.filter (· < a) := by
    ext; simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have heq : (S.filter (· ≤ a)).filter (fun x ↦ ¬ x < a) = if a ∈ S then {a} else ∅ := by
    ext x; split_ifs with ha <;>
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, not_lt]
    · exact ⟨fun h ↦ le_antisymm h.1.2 h.2, fun h ↦ by subst h; exact ⟨⟨ha, le_rfl⟩, le_rfl⟩⟩
    · exact ⟨fun h ↦ ha (le_antisymm h.1.2 h.2 ▸ h.1.1), False.elim⟩
  rw [hgt] at h1; rw [hlt, heq] at h2; split_ifs at h2 ⊢ <;> simp at h2 <;> omega

private lemma card_split_fin_pair {m : ℕ} (S : Finset (Fin (m + 2))) (jt : Fin (m + 1)) :
    S.card = (S.filter (· < jt.castSucc)).card + (if jt.castSucc ∈ S then 1 else 0) +
      (if jt.succ ∈ S then 1 else 0) + (S.filter (jt.succ < ·)).card := by
  have h1 := card_split_fin S jt.castSucc
  have h2 := card_split_fin (S.filter (jt.castSucc < ·)) jt.succ
  have hempty : (S.filter (jt.castSucc < ·)).filter (· < jt.succ) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ hp ↦ by
      have h := Finset.mem_filter.mp hp; have h' := Finset.mem_filter.mp h.1
      have := Fin.lt_def.mp h'.2; have := Fin.lt_def.mp h.2
      simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
  have hgt : (S.filter (jt.castSucc < ·)).filter (jt.succ < ·) = S.filter (jt.succ < ·) := by
    ext; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_trans Fin.castSucc_lt_succ h.2⟩, h.2⟩⟩
  have hmem : jt.succ ∈ S.filter (jt.castSucc < ·) ↔ jt.succ ∈ S := by simp
  simp only [hempty, Finset.card_empty, zero_add, hgt, hmem] at h2; rw [h1, h2, ← add_assoc]

private lemma card_filter_lt_castSucc {m : ℕ} {S : Finset (Fin (m + 2))} {T : Finset (Fin (m + 1))}
    (jt : Fin (m + 1)) (h : ∀ s < jt, s.castSucc ∈ S ↔ s ∈ T) :
    (S.filter (· < jt.castSucc)).card = (T.filter (· < jt)).card :=
  (Finset.card_bij (fun s _ ↦ s.castSucc)
    (fun s hs ↦ let hs' := Finset.mem_filter.mp hs; Finset.mem_filter.mpr
      ⟨(h s hs'.2).mpr hs'.1, Fin.castSucc_lt_castSucc_iff.mpr hs'.2⟩)
    (fun _ _ _ _ heq ↦ Fin.castSucc_injective _ heq)
    (fun (p : Fin (m + 2)) hp ↦ let hp' := Finset.mem_filter.mp hp
      have hlt : (⟨p.val, lt_trans (Fin.lt_def.mp hp'.2) jt.isLt⟩ : Fin (m + 1)) < jt :=
        Fin.lt_def.mpr (Fin.lt_def.mp hp'.2)
      ⟨_, Finset.mem_filter.mpr ⟨(h _ hlt).mp hp'.1, hlt⟩, Fin.ext rfl⟩)).symm

private lemma card_filter_gt_succ {m : ℕ} {S : Finset (Fin (m + 2))} {T : Finset (Fin (m + 1))}
    (jt : Fin (m + 1)) (h : ∀ s, jt < s → (s.succ ∈ S ↔ s ∈ T)) :
    (S.filter (jt.succ < ·)).card = (T.filter (jt < ·)).card :=
  (Finset.card_bij (fun s _ ↦ s.succ)
    (fun s hs ↦ let hs' := Finset.mem_filter.mp hs; Finset.mem_filter.mpr
      ⟨(h s hs'.2).mpr hs'.1, Fin.succ_lt_succ_iff.mpr hs'.2⟩)
    (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq)
    (fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp; have hgt := Fin.lt_def.mp hp'.2
      simp only [Fin.val_succ] at hgt
      let s : Fin (m + 1) := ⟨p.val - 1, by have := p.isLt; omega⟩
      have hsjt : jt < s := Fin.lt_def.mpr (by dsimp [s]; omega)
      have hps : s.succ = p := Fin.ext (by simp [s]; omega)
      exact ⟨s, Finset.mem_filter.mpr ⟨(h s hsjt).mp (hps.symm ▸ hp'.1), hsjt⟩, hps⟩)).symm

private lemma exists_succAbove_of_lt_insertMax {m : ℕ} {w : Perm (Fin m)} {j x y : Fin (m + 1)}
    (h : insertMax w j x < insertMax w j y) : ∃ a : Fin m, j.succAbove a = x :=
  Fin.exists_succAbove_eq fun hx ↦
    not_lt_of_ge (Fin.le_last _) (by rwa [hx, insertMax_apply_self] at h)

/-- For a `2413`-avoiding permutation `w`, a site `j` is active iff no triple `a < j ≤ b < c`
satisfies `w b < w a < w c`. -/
theorem mem_activeSites_perm2413_iff {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) (j : Fin (m + 1)) :
    j ∈ activeSites perm2413 w ↔
      ¬ ∃ a b c : Fin m, a.val < j.val ∧ j.val ≤ b.val ∧ b < c ∧ w b < w a ∧ w a < w c := by
  rw [mem_activeSites, isActiveSite_def, avoidsPattern_iff]
  refine not_congr ?_; rw [containsPattern_perm2413_iff]
  constructor
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, h20, h03, h31⟩
    obtain ⟨a, rfl⟩ := exists_succAbove_of_lt_insertMax h03
    obtain ⟨b, rfl⟩ := exists_succAbove_of_lt_insertMax h20
    obtain ⟨c, rfl⟩ := exists_succAbove_of_lt_insertMax h31
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h20 h03
    by_cases hi1 : i₁ = j
    · subst hi1
      exact ⟨a, b, c, by simpa using (val_succAbove_lt_iff i₁ a i₁.val).mp (Fin.lt_def.mp h01),
        by simpa using (le_val_succAbove_iff i₁ b i₁.val).mp (le_of_lt (Fin.lt_def.mp h12)),
        (Fin.succAbove_lt_succAbove_iff (p := i₁)).mp h23, h20, h03⟩
    · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hi1
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h31
      exact absurd ⟨a, d, b, c, (Fin.succAbove_lt_succAbove_iff (p := j)).mp h01,
        (Fin.succAbove_lt_succAbove_iff (p := j)).mp h12,
        (Fin.succAbove_lt_succAbove_iff (p := j)).mp h23, h20, h03, h31⟩
        ((containsPattern_perm2413_iff w).not.mp ((avoidsPattern_iff _ _).mp hw))
  · rintro ⟨a, b, c, ha, hb, hbc, hba, hac⟩
    exact ⟨j.succAbove a, j, j.succAbove b, j.succAbove c,
      Fin.lt_def.mpr (by rw [val_succAbove_of_lt ha]; exact ha),
      Fin.lt_def.mpr (by rw [val_succAbove_of_le hb]; omega),
      (Fin.succAbove_lt_succAbove_iff (p := j)).mpr hbc,
      by simpa [insertMax_apply_succAbove] using hba,
      by simpa [insertMax_apply_succAbove] using hac,
      by rw [insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _⟩

private lemma mem_activeSites_iff_not_has {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) (j : Fin (m + 1)) :
    j ∈ activeSites perm2413 w ↔ ¬ has2413At w j.val := mem_activeSites_perm2413_iff hw j

/-- Site `0` is always active for a `2413`-avoiding permutation. -/
theorem zero_mem_activeSites_perm2413 {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) : (0 : Fin (m + 1)) ∈ activeSites perm2413 w :=
  (mem_activeSites_perm2413_iff hw 0).mpr fun ⟨_, _, _, ha, _⟩ ↦ Nat.not_lt_zero _ ha

/-- Site `Fin.last m` is always active for a `2413`-avoiding permutation. -/
theorem last_mem_activeSites_perm2413 {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) : Fin.last m ∈ activeSites perm2413 w :=
  (mem_activeSites_perm2413_iff hw _).mpr fun ⟨_, b, _, _, hb, _⟩ ↦ not_lt_of_ge hb b.isLt

/-- Every nonempty `2413`-avoiding permutation has at least `2` active sites. -/
theorem two_le_activeSiteCountFor_perm2413 {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) : 2 ≤ activeSiteCountFor perm2413 w := by
  have hsub : ({(0 : Fin (m + 1)), Fin.last m} : Finset (Fin (m + 1))) ⊆
      activeSites perm2413 w := fun _ hj ↦ (Finset.mem_insert.mp hj).elim
    (fun h ↦ h ▸ zero_mem_activeSites_perm2413 hw)
    (fun h ↦ Finset.mem_singleton.mp h ▸ last_mem_activeSites_perm2413 hw)
  have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

end ActiveSites2413

section Label2413

private def inactPrefixSet2413 {m : ℕ} (w : Perm (Fin m)) (jt : ℕ) : Finset (Fin (m + 1)) :=
  (activeSites perm2413 w).filter fun s ↦ s.val < jt ∧ newInactAt w s.val jt

private lemma mem_inactPrefixSet {m : ℕ} {w : Perm (Fin m)} {jt : ℕ} {s : Fin (m + 1)} :
    s ∈ inactPrefixSet2413 w jt ↔
      s ∈ activeSites perm2413 w ∧ s.val < jt ∧ newInactAt w s.val jt := Finset.mem_filter

/-- Number of active sites of `w` strictly left of `jt` that become newly inactive upon inserting
the maximum at `jt`. -/
def inactPrefixCount2413 {m : ℕ} (w : Perm (Fin m)) (jt : ℕ) : ℕ :=
  ((activeSites perm2413 w).filter fun s ↦
    s.val < jt ∧ ∃ a b : Fin m, a.val < s.val ∧ s.val ≤ b.val ∧ b.val < jt ∧ w b < w a).card

private lemma inactPrefixCount2413_eq_card {m : ℕ} (w : Perm (Fin m)) (jt : ℕ) :
    inactPrefixCount2413 w jt = (inactPrefixSet2413 w jt).card := rfl

/-- Generating-tree label `(k, A)` of a permutation `w : Perm (Fin m)` for `2413`-avoidance. -/
def label2413 {m : ℕ} (w : Perm (Fin m)) : ℕ × Finset ℕ :=
  let k := activeSiteCountFor perm2413 w
  let A := ((activeSites perm2413 w).filter fun j ↦ 0 < inactPrefixCount2413 w j.val).image
    fun j ↦ k + 1 - inactPrefixCount2413 w j.val
  (k, A)

private lemma inactPrefixCount2413_add_two_le {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w) :
    inactPrefixCount2413 w jt.val + 2 ≤ activeSiteCountFor perm2413 w := by
  by_cases h0 : jt = 0
  · subst h0
    have hempty : inactPrefixSet2413 w 0 = ∅ :=
      Finset.eq_empty_of_forall_notMem fun _ hs ↦ Nat.not_lt_zero _ (mem_inactPrefixSet.mp hs).2.1
    rw [Fin.val_zero, inactPrefixCount2413_eq_card, hempty, Finset.card_empty, zero_add]
    exact two_le_activeSiteCountFor_perm2413 hm hw
  · have hsub : inactPrefixSet2413 w jt.val ⊆ ((activeSites perm2413 w).erase 0).erase jt :=
      fun _ hs ↦ let hs' := mem_inactPrefixSet.mp hs; Finset.mem_erase.mpr
        ⟨fun h ↦ Nat.lt_irrefl _ (h ▸ hs'.2.1), Finset.mem_erase.mpr
          ⟨fun h ↦ not_newInactAt_zero w jt.val (by simpa [h] using hs'.2.2), hs'.1⟩⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0, hjt⟩),
      Finset.card_erase_of_mem (zero_mem_activeSites_perm2413 hw)] at hcard
    have h2 := two_le_activeSiteCountFor_perm2413 hm hw
    rw [activeSiteCountFor_def] at h2 ⊢; rw [inactPrefixCount2413_eq_card]; omega

/-- Every nonempty `2413`-avoiding permutation has at least `2` active sites in its `2413` label. -/
theorem two_le_label2413_fst {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) : 2 ≤ (label2413 w).1 :=
  two_le_activeSiteCountFor_perm2413 hm hw

/-- For `0 < m` and a `2413`-avoiding permutation `w`, `(label2413 w).2` is a subset of
`Finset.Icc 3 (label2413 w).1`. -/
theorem label2413_snd_subset {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) : (label2413 w).2 ⊆ Finset.Icc 3 (label2413 w).1 := by
  intro a ha; dsimp only [label2413] at ha ⊢
  rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨hjA, hpos⟩
  have := inactPrefixCount2413_add_two_le hm hw hjA; rw [Finset.mem_Icc]; omega

private lemma has2413At_insertMax_iff {m : ℕ} {w : Perm (Fin m)} (jt : Fin (m + 1)) (p : ℕ) :
    has2413At (insertMax w jt) p ↔
      newInactAt w p jt.val ∨ has2413At w (if p ≤ jt.val then p else p - 1) := by
  constructor
  · rintro ⟨x, y, z, hxp, hpy, hyz, hyx, hxz⟩
    obtain ⟨a, rfl⟩ := exists_succAbove_of_lt_insertMax hxz
    obtain ⟨b, rfl⟩ := exists_succAbove_of_lt_insertMax hyx
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hyx
    by_cases hz : z = jt
    · subst hz
      have hbt : b.val < z.val := by
        simpa using (val_succAbove_lt_iff z b z.val).mp (Fin.lt_def.mp hyz)
      have hat : a.val < z.val := by
        simpa using (val_succAbove_lt_iff z a z.val).mp
          (lt_trans (lt_of_lt_of_le hxp hpy) (Fin.lt_def.mp hyz))
      rw [val_succAbove_of_lt hat] at hxp; rw [val_succAbove_of_lt hbt] at hpy
      exact Or.inl ⟨a, b, hxp, hpy, hbt, hyx⟩
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hz
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hxz
      exact Or.inr ⟨a, b, c, (val_succAbove_lt_iff jt a p).mp hxp,
        (le_val_succAbove_iff jt b p).mp hpy,
        (Fin.succAbove_lt_succAbove_iff (p := jt)).mp hyz, hyx, hxz⟩
  · rintro (⟨a, b, hap, hpb, hbt, hba⟩ | ⟨a, b, c, hap, hpb, hbc, hba, hac⟩)
    · exact ⟨jt.succAbove a, jt.succAbove b, jt,
        by rw [val_succAbove_of_lt (by omega)]; exact hap,
        by rw [val_succAbove_of_lt hbt]; exact hpb,
        Fin.lt_def.mpr (by rw [val_succAbove_of_lt hbt]; exact hbt),
        by simpa [insertMax_apply_succAbove] using hba,
        by rw [insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _⟩
    · exact ⟨jt.succAbove a, jt.succAbove b, jt.succAbove c,
        (val_succAbove_lt_iff jt a p).mpr hap, (le_val_succAbove_iff jt b p).mpr hpb,
        (Fin.succAbove_lt_succAbove_iff (p := jt)).mpr hbc,
        by simpa [insertMax_apply_succAbove] using hba,
        by simpa [insertMax_apply_succAbove] using hac⟩

private lemma avoids_insertMax_of_mem {m : ℕ} {w : Perm (Fin m)} {jt : Fin (m + 1)}
    (hjt : jt ∈ activeSites perm2413 w) : (insertMax w jt).AvoidsPattern perm2413 :=
  (isActiveSite_def _ _ _).mp ((mem_activeSites _ _ _).mp hjt)

private lemma castSucc_mem_activeSites_insertMax_iff {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {s : Fin (m + 1)} (hs : s < jt) :
    s.castSucc ∈ activeSites perm2413 (insertMax w jt) ↔
      s ∈ activeSites perm2413 w ∧ ¬ newInactAt w s.val jt.val := by
  rw [mem_activeSites_iff_not_has (avoids_insertMax_of_mem hjt), mem_activeSites_iff_not_has hw,
    has2413At_insertMax_iff, Fin.val_castSucc,
    ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt (Fin.lt_def.mp hs)) h, not_or]; exact and_comm

private lemma castSucc_self_mem_activeSites_insertMax {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w) :
    jt.castSucc ∈ activeSites perm2413 (insertMax w jt) := by
  rw [mem_activeSites_iff_not_has (avoids_insertMax_of_mem hjt), has2413At_insertMax_iff]
  simp [not_newInactAt_of_ge w le_rfl, (mem_activeSites_iff_not_has hw jt).mp hjt]

private lemma succ_self_mem_activeSites_insertMax {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w) :
    jt.succ ∈ activeSites perm2413 (insertMax w jt) := by
  rw [mem_activeSites_iff_not_has (avoids_insertMax_of_mem hjt), has2413At_insertMax_iff]
  simp [not_newInactAt_of_ge w (Nat.le_succ _), (mem_activeSites_iff_not_has hw jt).mp hjt]

private lemma succ_mem_activeSites_insertMax_iff {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {s : Fin (m + 1)} (hs : jt < s) :
    s.succ ∈ activeSites perm2413 (insertMax w jt) ↔ s ∈ activeSites perm2413 w := by
  rw [mem_activeSites_iff_not_has (avoids_insertMax_of_mem hjt), mem_activeSites_iff_not_has hw,
    has2413At_insertMax_iff, Fin.val_succ,
    ite_eq_right_iff.mpr (fun h ↦ by have := Fin.lt_def.mp hs; omega), Nat.add_sub_cancel]
  simp [not_newInactAt_of_ge w (by have := Fin.lt_def.mp hs; omega : jt.val ≤ s.val + 1)]

/-- Inserting the maximum at an active site `jt` of a `2413`-avoiding permutation updates the
active-site count by `activeSiteCountFor perm2413 w + 1 - inactPrefixCount2413 w jt.val`. -/
theorem activeSiteCountFor_perm2413_insertMax {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w) :
    activeSiteCountFor perm2413 (insertMax w jt) =
      activeSiteCountFor perm2413 w + 1 - inactPrefixCount2413 w jt.val := by
  have hw_sp := card_split_fin (activeSites perm2413 w) jt
  have hu_sp := card_split_fin_pair (activeSites perm2413 (insertMax w jt)) jt
  have hlt : ((activeSites perm2413 (insertMax w jt)).filter (· < jt.castSucc)).card =
      (((activeSites perm2413 w).filter (· < jt)).filter
        fun s ↦ ¬ newInactAt w s.val jt.val).card := by
    refine (card_filter_lt_castSucc jt (T := (activeSites perm2413 w).filter
      fun s ↦ ¬ newInactAt w s.val jt.val) fun s hs ↦ by
        rw [castSucc_mem_activeSites_insertMax_iff hw hjt hs, Finset.mem_filter]).trans ?_
    congr 1; ext; simp [and_assoc, and_comm]
  have hgt := card_filter_gt_succ jt (S := activeSites perm2413 (insertMax w jt))
    (T := activeSites perm2413 w) fun _ hs ↦ succ_mem_activeSites_insertMax_iff hw hjt hs
  have h2 : inactPrefixSet2413 w jt.val =
      ((activeSites perm2413 w).filter (· < jt)).filter fun s ↦ newInactAt w s.val jt.val := by
    ext; simp only [mem_inactPrefixSet, Finset.mem_filter, Fin.lt_def]; tauto
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (activeSites perm2413 w).filter (· < jt)) (p := fun s ↦ newInactAt w s.val jt.val)
  rw [activeSiteCountFor_def, activeSiteCountFor_def, hu_sp, hlt, hgt, inactPrefixCount2413_eq_card,
    h2, ite_eq_left_iff.mpr (fun h ↦ absurd (castSucc_self_mem_activeSites_insertMax hw hjt) h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (succ_self_mem_activeSites_insertMax hw hjt) h)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjt h)] at hw_sp; omega

private lemma newInactAt_suffix {m : ℕ} {w : Perm (Fin m)} (hw : w.AvoidsPattern perm2413)
    {s₁ : Fin (m + 1)} (hs₁ : s₁ ∈ activeSites perm2413 w) {s₂ t : ℕ}
    (h12 : s₁.val < s₂) (h2t : s₂ < t) (htm : t ≤ m) (h : newInactAt w s₁.val t) :
    newInactAt w s₂ t := by
  rcases h with ⟨a, b, has1, hs1b, hbt, hba⟩
  by_cases h2b : s₂ ≤ b.val
  · exact ⟨a, b, lt_trans has1 h12, h2b, hbt, hba⟩
  · let c : Fin m := ⟨s₂, by omega⟩
    have hne : w c ≠ w a := fun h ↦ by
      have hv := congrArg Fin.val (w.injective h); dsimp [c] at hv; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, c, lt_trans has1 h12, le_rfl, h2t, hlt⟩
    · exact absurd ⟨a, b, c, has1, hs1b, Fin.lt_def.mpr (by dsimp [c]; omega), hba, hgt⟩
        ((mem_activeSites_iff_not_has hw s₁).mp hs₁)

private lemma inactPrefixSet2413_mono {m : ℕ} {w : Perm (Fin m)} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    inactPrefixSet2413 w t₁ ⊆ inactPrefixSet2413 w t₂ := fun _ hs ↦
  let ⟨hsA, hst, hni⟩ := mem_inactPrefixSet.mp hs
  mem_inactPrefixSet.mpr ⟨hsA, lt_of_lt_of_le hst hle, newInactAt_mono_right hle hni⟩

private lemma newInactAt_of_pos_of_lt {m : ℕ} {w : Perm (Fin m)} (hw : w.AvoidsPattern perm2413)
    {jt t : Fin (m + 1)} (hjtt : jt < t) (hpos : 0 < inactPrefixCount2413 w jt.val) :
    newInactAt w jt.val t.val := by
  rw [inactPrefixCount2413_eq_card] at hpos
  rcases Finset.card_pos.mp hpos with ⟨s₀, hs₀⟩
  rcases mem_inactPrefixSet.mp hs₀ with ⟨hs₀A, hs₀lt, hs₀ni⟩
  exact newInactAt_suffix hw hs₀A hs₀lt (Fin.lt_def.mp hjtt) (Nat.le_of_lt_succ t.isLt)
    (newInactAt_mono_right (le_of_lt (Fin.lt_def.mp hjtt)) hs₀ni)

private lemma inactPrefixCount2413_strictMono_of_pos {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {t₁ t₂ : Fin (m + 1)}
    (ht₁ : t₁ ∈ activeSites perm2413 w) (hlt : t₁ < t₂)
    (hpos : 0 < inactPrefixCount2413 w t₁.val) :
    inactPrefixCount2413 w t₁.val < inactPrefixCount2413 w t₂.val := by
  have ht₁ni := newInactAt_of_pos_of_lt hw hlt hpos
  rw [inactPrefixCount2413_eq_card, inactPrefixCount2413_eq_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨inactPrefixSet2413_mono (le_of_lt (Fin.lt_def.mp hlt)), fun heq ↦ ?_⟩)
  have hmem : t₁ ∈ inactPrefixSet2413 w t₂.val :=
    mem_inactPrefixSet.mpr ⟨ht₁, Fin.lt_def.mp hlt, ht₁ni⟩
  rw [← heq] at hmem; exact Nat.lt_irrefl _ (mem_inactPrefixSet.mp hmem).2.1

private lemma newInactAt_insertMax_of_le_of_ge {m : ℕ} {w : Perm (Fin m)} (jt : Fin (m + 1))
    {p t : ℕ} (hp : p ≤ jt.val) (ht : jt.val ≤ t) :
    newInactAt (insertMax w jt) p (t + 1) ↔ newInactAt w p t := by
  constructor
  · rintro ⟨x, y, hxp, hpy, hyt, hyx⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show x ≠ jt from fun h ↦ by subst h; omega)
    obtain ⟨b, rfl⟩ := exists_succAbove_of_lt_insertMax hyx
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hyx
    have hbt := (val_succAbove_lt_iff jt b (t + 1)).mp hyt
    rw [ite_eq_right_iff.mpr (by omega)] at hbt
    exact ⟨a, b, by simpa [hp] using (val_succAbove_lt_iff jt a p).mp hxp,
      by simpa [hp] using (le_val_succAbove_iff jt b p).mp hpy, by omega, hyx⟩
  · rintro ⟨a, b, hap, hpb, hbt, hba⟩
    exact ⟨jt.succAbove a, jt.succAbove b, (val_succAbove_lt_iff jt a p).mpr (by simpa [hp]),
      (le_val_succAbove_iff jt b p).mpr (by simpa [hp]),
      (val_succAbove_lt_iff jt b (t + 1)).mpr (by rw [ite_eq_right_iff.mpr (by omega)]; omega),
      by simpa [insertMax_apply_succAbove] using hba⟩

private lemma newInactAt_insertMax_of_gt {m : ℕ} {w : Perm (Fin m)} (jt : Fin (m + 1))
    {p q : ℕ} (hjp : jt.val < p) (hpq : p < q) (hqm : q ≤ m + 1) :
    newInactAt (insertMax w jt) p q := by
  let y : Fin (m + 1) := ⟨p, by omega⟩
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq
    (show y ≠ jt from fun h ↦ by have := congrArg Fin.val h; dsimp [y] at this; omega)
  exact ⟨jt, y, hjp, le_rfl, hpq, by
    rw [← hb, insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _⟩

private lemma inactPrefixCount2413_insertMax_of_le_succ {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {q : Fin (m + 2)} (hq : q.val ≤ jt.val + 1) :
    inactPrefixCount2413 (insertMax w jt) q.val = 0 := by
  rw [inactPrefixCount2413_eq_card, Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun p hp ↦ ?_
  rcases mem_inactPrefixSet.mp hp with ⟨hpA, hpq, hpni⟩
  have hw_ni : newInactAt w p.val jt.val :=
    (newInactAt_insertMax_of_le_of_ge jt (by omega) le_rfl).mp (newInactAt_mono_right hq hpni)
  by_cases hpeq : p.val = jt.val
  · exact not_newInactAt_of_ge w le_rfl (hpeq ▸ hw_ni)
  · let s : Fin (m + 1) := ⟨p.val, by have := jt.isLt; omega⟩
    have hsjt : s < jt := Fin.lt_def.mpr (by dsimp [s]; omega)
    exact ((castSucc_mem_activeSites_insertMax_iff hw hjt hsjt).mp
      ((show s.castSucc = p from Fin.ext rfl).symm ▸ hpA)).2 hw_ni

private lemma exists_succ_of_insertMax_pos {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {q : Fin (m + 2)} (hqA : q ∈ activeSites perm2413 (insertMax w jt))
    (hqpos : 0 < inactPrefixCount2413 (insertMax w jt) q.val) :
    ∃ t ∈ activeSites perm2413 w, jt < t ∧ t.succ = q := by
  have hqgt : jt.val + 1 < q.val := by
    by_contra hle
    rw [inactPrefixCount2413_insertMax_of_le_succ hw hjt (Nat.le_of_not_lt hle)] at hqpos
    exact Nat.lt_irrefl 0 hqpos
  let t : Fin (m + 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
  have hqt : t.succ = q := Fin.ext (by simp [t]; omega)
  have hjtt : jt < t := Fin.lt_def.mpr (by simp [t]; omega)
  exact ⟨t, (succ_mem_activeSites_insertMax_iff hw hjt hjtt).mp (hqt.symm ▸ hqA), hjtt, hqt⟩

private lemma inactPrefixCount2413_insertMax_succ_pos {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {t : Fin (m + 1)} (hjtt : jt < t) :
    0 < inactPrefixCount2413 (insertMax w jt) t.succ.val :=
  Finset.card_pos.mpr ⟨jt.succ, mem_inactPrefixSet.mpr
    ⟨succ_self_mem_activeSites_insertMax hw hjt, Nat.succ_lt_succ (Fin.lt_def.mp hjtt),
      newInactAt_insertMax_of_gt jt (Nat.lt_succ_self _) (Nat.succ_lt_succ (Fin.lt_def.mp hjtt))
        (Nat.succ_le_succ (Nat.le_of_lt_succ t.isLt))⟩⟩

private lemma inactPrefixCount2413_insertMax_succ_card {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {t : Fin (m + 1)} (hjtt : jt < t) :
    inactPrefixCount2413 (insertMax w jt) t.succ.val =
      (((inactPrefixSet2413 w t.val).filter (· < jt)).card - inactPrefixCount2413 w jt.val) +
        (if newInactAt w jt.val t.val then 1 else 0) + 1 +
        ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t).card := by
  rw [inactPrefixCount2413_eq_card,
    card_split_fin_pair (inactPrefixSet2413 (insertMax w jt) t.succ.val) jt]
  have hlt : ((inactPrefixSet2413 (insertMax w jt) t.succ.val).filter (· < jt.castSucc)).card =
      ((inactPrefixSet2413 w t.val).filter (· < jt) \ inactPrefixSet2413 w jt.val).card := by
    refine (card_filter_lt_castSucc jt
      (T := inactPrefixSet2413 w t.val \ inactPrefixSet2413 w jt.val) fun s hs ↦ by
        rw [mem_inactPrefixSet, Finset.mem_sdiff, mem_inactPrefixSet, mem_inactPrefixSet,
          castSucc_mem_activeSites_insertMax_iff hw hjt hs, Fin.val_castSucc, Fin.val_succ,
          newInactAt_insertMax_of_le_of_ge jt (le_of_lt (Fin.lt_def.mp hs))
            (le_of_lt (Fin.lt_def.mp hjtt))]
        have := Fin.lt_def.mp (lt_trans hs hjtt); have := Fin.lt_def.mp hs
        have : s.val < t.val + 1 := by omega
        tauto).trans (by congr 1; ext; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto)
  have hsub : inactPrefixSet2413 w jt.val ⊆ (inactPrefixSet2413 w t.val).filter (· < jt) :=
    fun _ hs ↦ Finset.mem_filter.mpr ⟨inactPrefixSet2413_mono (le_of_lt (Fin.lt_def.mp hjtt)) hs,
      Fin.lt_def.mpr (mem_inactPrefixSet.mp hs).2.1⟩
  have hgt : ((inactPrefixSet2413 (insertMax w jt) t.succ.val).filter (jt.succ < ·)).card =
      ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t).card := by
    refine (card_filter_gt_succ jt (T := (activeSites perm2413 w).filter (· < t)) fun s hs ↦ by
      rw [mem_inactPrefixSet, Finset.mem_filter, succ_mem_activeSites_insertMax_iff hw hjt hs,
        Fin.val_succ, Fin.val_succ]
      exact ⟨fun h ↦ ⟨h.1, Fin.lt_def.mpr (by omega)⟩, fun ⟨hsA, hst⟩ ↦
        ⟨hsA, Nat.succ_lt_succ (Fin.lt_def.mp hst),
          newInactAt_insertMax_of_gt jt (by have := Fin.lt_def.mp hs; omega)
            (Nat.succ_lt_succ (Fin.lt_def.mp hst)) (Nat.succ_le_succ (Nat.le_of_lt_succ t.isLt))⟩⟩
      ).trans (by congr 1; ext; simp only [Finset.mem_filter]; tauto)
  have hmid1 : jt.castSucc ∈ inactPrefixSet2413 (insertMax w jt) t.succ.val ↔
      newInactAt w jt.val t.val := by
    rw [mem_inactPrefixSet, Fin.val_castSucc, Fin.val_succ,
      newInactAt_insertMax_of_le_of_ge jt le_rfl (le_of_lt (Fin.lt_def.mp hjtt))]
    exact ⟨(·.2.2), fun h ↦ ⟨castSucc_self_mem_activeSites_insertMax hw hjt,
      by have := Fin.lt_def.mp hjtt; omega, h⟩⟩
  have hmid2 : jt.succ ∈ inactPrefixSet2413 (insertMax w jt) t.succ.val :=
    mem_inactPrefixSet.mpr ⟨succ_self_mem_activeSites_insertMax hw hjt,
      Nat.succ_lt_succ (Fin.lt_def.mp hjtt),
      newInactAt_insertMax_of_gt jt (Nat.lt_succ_self _) (Nat.succ_lt_succ (Fin.lt_def.mp hjtt))
        (Nat.succ_le_succ (Nat.le_of_lt_succ t.isLt))⟩
  rw [hlt, Finset.card_sdiff_of_subset hsub, hgt,
    ite_congr (propext hmid1) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_eq_left_iff.mpr (fun h ↦ absurd hmid2 h), inactPrefixCount2413_eq_card]

private lemma inactPrefixCount2413_insertMax_succ_of_newInact {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {t : Fin (m + 1)} (hjtt : jt < t) (hni : newInactAt w jt.val t.val) :
    inactPrefixCount2413 (insertMax w jt) t.succ.val =
      inactPrefixCount2413 w t.val + 1 - inactPrefixCount2413 w jt.val := by
  have hsp := card_split_fin (inactPrefixSet2413 w t.val) jt
  have hgt : (inactPrefixSet2413 w t.val).filter (jt < ·) =
      (activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t := by
    ext; simp only [Finset.mem_filter, mem_inactPrefixSet]
    exact ⟨fun ⟨⟨hsA, hst, _⟩, hsjt⟩ ↦ ⟨hsA, hsjt, Fin.lt_def.mpr hst⟩, fun ⟨hsA, hsjt, hst⟩ ↦
      ⟨⟨hsA, Fin.lt_def.mp hst, newInactAt_suffix hw hjt (Fin.lt_def.mp hsjt) (Fin.lt_def.mp hst)
        (Nat.le_of_lt_succ t.isLt) hni⟩, hsjt⟩⟩
  have hle : inactPrefixCount2413 w jt.val ≤ ((inactPrefixSet2413 w t.val).filter (· < jt)).card :=
    Finset.card_le_card fun _ hs ↦ Finset.mem_filter.mpr
      ⟨inactPrefixSet2413_mono (le_of_lt (Fin.lt_def.mp hjtt)) hs,
        Fin.lt_def.mpr (mem_inactPrefixSet.mp hs).2.1⟩
  rw [inactPrefixCount2413_insertMax_succ_card hw hjt hjtt,
    ite_eq_left_iff.mpr (fun h ↦ absurd hni h)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_inactPrefixSet.mpr ⟨hjt, Fin.lt_def.mp hjtt,
    hni⟩) h),
    hgt] at hsp
  rw [inactPrefixCount2413_eq_card] at hle ⊢; rw [inactPrefixCount2413_eq_card]; omega

private lemma inactPrefixCount2413_insertMax_succ_of_not_newInact {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    {t : Fin (m + 1)} (hjtt : jt < t) (hni : ¬ newInactAt w jt.val t.val) :
    inactPrefixCount2413 (insertMax w jt) t.succ.val =
      1 + ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t).card := by
  have hempty : (inactPrefixSet2413 w t.val).filter (· < jt) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun _ hs ↦
      let ⟨hs', hsjt⟩ := Finset.mem_filter.mp hs
      let ⟨hsA, _, hsni⟩ := mem_inactPrefixSet.mp hs'
      hni (newInactAt_suffix hw hsA (Fin.lt_def.mp hsjt) (Fin.lt_def.mp hjtt)
        (Nat.le_of_lt_succ t.isLt) hsni)
  have hzero : inactPrefixCount2413 w jt.val = 0 := by
    have hsub : inactPrefixSet2413 w jt.val ⊆ (inactPrefixSet2413 w t.val).filter (· < jt) :=
      fun _ hs ↦ Finset.mem_filter.mpr ⟨inactPrefixSet2413_mono (le_of_lt (Fin.lt_def.mp hjtt)) hs,
        Fin.lt_def.mpr (mem_inactPrefixSet.mp hs).2.1⟩
    rw [hempty, Finset.subset_empty] at hsub
    rw [inactPrefixCount2413_eq_card, hsub, Finset.card_empty]
  rw [inactPrefixCount2413_insertMax_succ_card hw hjt hjtt, hempty, Finset.card_empty,
    hzero, ite_eq_right_iff.mpr (fun h ↦ absurd h hni), Nat.sub_zero, add_zero, zero_add]

private lemma mem_label2413_insertMax_of_not_newInact {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt t : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    (ht : t ∈ activeSites perm2413 w) (hjtt : jt < t)
    (hzero : inactPrefixCount2413 w jt.val = 0) (hni : ¬ newInactAt w jt.val t.val) {c : ℕ}
    (hc : c ≤ ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t).card) :
    activeSiteCountFor perm2413 w + 1 - c ∈ (label2413 (insertMax w jt)).2 := by
  set M := ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s ≤ t).filter
    fun t' ↦ c ≤ ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t').card
  have hMne : M.Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht, hjtt, le_rfl⟩, hc⟩⟩
  let t' := M.min' hMne; have ht'M := Finset.mem_filter.mp (Finset.min'_mem M hMne)
  have ht'S := Finset.mem_filter.mp ht'M.1
  have hcard : ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t').card = c := by
    refine le_antisymm ?_ ht'M.2; by_contra hgt; push Not at hgt
    set B := (activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t'
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    let t'' := B.max' hBne; have ht''B := Finset.mem_filter.mp (Finset.max'_mem B hBne)
    have hBeq : B = insert t'' ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t'') := by
      ext s; simp only [B, Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun hs ↦ (lt_or_eq_of_le (Finset.le_max' B s (Finset.mem_filter.mpr hs))).elim
        (fun h ↦ Or.inr ⟨hs.1, hs.2.1, h⟩) Or.inl,
        fun h ↦ h.elim (fun e ↦ e ▸ ht''B) fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, lt_trans h3 ht''B.2.2⟩⟩
    have hcB : B.card = ((activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t'').card + 1 := by
      rw [hBeq, Finset.card_insert_of_notMem (by simp)]
    exact not_lt_of_ge (Finset.min'_le M t'' (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨ht''B.1, ht''B.2.1, le_of_lt (lt_of_lt_of_le ht''B.2.2 ht'S.2.2)⟩,
        by omega⟩)) ht''B.2.2
  have hru := inactPrefixCount2413_insertMax_succ_of_not_newInact hw hjt ht'S.2.1
    (fun h ↦ hni (newInactAt_mono_right (Fin.le_def.mp ht'S.2.2) h))
  have hk_u : activeSiteCountFor perm2413 (insertMax w jt) = activeSiteCountFor perm2413 w + 1 := by
    rw [activeSiteCountFor_perm2413_insertMax hw hjt, hzero]; omega
  dsimp only [label2413]; rw [hk_u]
  exact Finset.mem_image.mpr ⟨t'.succ, Finset.mem_filter.mpr
    ⟨(succ_mem_activeSites_insertMax_iff hw hjt ht'S.2.1).mpr ht'S.1,
      inactPrefixCount2413_insertMax_succ_pos hw hjt ht'S.2.1⟩, by rw [hru, hcard]; omega⟩

private lemma lt_of_inactPrefixCount_lt {m : ℕ} {w : Perm (Fin m)} {jt t : Fin (m + 1)}
    (h : inactPrefixCount2413 w jt.val < inactPrefixCount2413 w t.val) : jt < t := by
  by_contra hle; push Not at hle
  have := Finset.card_le_card (inactPrefixSet2413_mono (w := w) (Fin.le_def.mp hle))
  rw [← inactPrefixCount2413_eq_card, ← inactPrefixCount2413_eq_card] at this; omega

private lemma label2413_insertMax_pos {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    (hpos : 0 < inactPrefixCount2413 w jt.val) :
    label2413 (insertMax w jt) =
      ((label2413 w).1 + 1 - inactPrefixCount2413 w jt.val,
        (label2413 w).2.filter (· < (label2413 w).1 + 1 - inactPrefixCount2413 w jt.val)) := by
  set k := activeSiteCountFor perm2413 w; set r := inactPrefixCount2413 w jt.val
  have hk_u := activeSiteCountFor_perm2413_insertMax hw hjt
  have hr2 := inactPrefixCount2413_add_two_le hm hw hjt
  refine Prod.ext hk_u ?_; ext a
  rw [Finset.mem_filter]; simp only [label2413, Finset.mem_image, Finset.mem_filter]; rw [hk_u]
  constructor
  · rintro ⟨q, ⟨hqA, hqpos⟩, rfl⟩
    obtain ⟨t, htA, hjtt, rfl⟩ := exists_succ_of_insertMax_pos hw hjt hqA hqpos
    have := inactPrefixCount2413_strictMono_of_pos hw hjt hjtt hpos
    have := inactPrefixCount2413_add_two_le hm hw htA
    have hru := inactPrefixCount2413_insertMax_succ_of_newInact hw hjt hjtt
      (newInactAt_of_pos_of_lt hw hjtt hpos)
    rw [hru]; exact ⟨⟨t, ⟨htA, by omega⟩, by omega⟩, by omega⟩
  · rintro ⟨⟨t, ⟨htA, _⟩, rfl⟩, halt⟩
    have := inactPrefixCount2413_add_two_le hm hw htA
    have hjtt : jt < t := lt_of_inactPrefixCount_lt (w := w) (jt := jt) (t := t) (by omega)
    have hru := inactPrefixCount2413_insertMax_succ_of_newInact hw hjt hjtt
      (newInactAt_of_pos_of_lt hw hjtt hpos)
    exact ⟨t.succ, ⟨(succ_mem_activeSites_insertMax_iff hw hjt hjtt).mpr htA,
      inactPrefixCount2413_insertMax_succ_pos hw hjt hjtt⟩, by rw [hru]; omega⟩

private lemma label2413_insertMax_zero_subset {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    (hzero : inactPrefixCount2413 w jt.val = 0) :
    (label2413 w).2 ⊆ (label2413 (insertMax w jt)).2 := by
  intro a ha; dsimp only [label2413] at ha
  rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
  rcases Finset.mem_filter.mp ht with ⟨htA, htpos⟩
  have hjtt : jt < t := lt_of_inactPrefixCount_lt (w := w) (jt := jt) (t := t) (by omega)
  by_cases hni : newInactAt w jt.val t.val
  · have hru := inactPrefixCount2413_insertMax_succ_of_newInact hw hjt hjtt hni
    have hk_u : activeSiteCountFor perm2413 (insertMax w jt) =
        activeSiteCountFor perm2413 w + 1 := by
      rw [activeSiteCountFor_perm2413_insertMax hw hjt, hzero]; omega
    dsimp only [label2413]; rw [hk_u]
    exact Finset.mem_image.mpr ⟨t.succ, Finset.mem_filter.mpr
      ⟨(succ_mem_activeSites_insertMax_iff hw hjt hjtt).mpr htA,
        inactPrefixCount2413_insertMax_succ_pos hw hjt hjtt⟩, by rw [hru, hzero]; omega⟩
  · have hsub : inactPrefixSet2413 w t.val ⊆
        (activeSites perm2413 w).filter fun s ↦ jt < s ∧ s < t := fun s hs ↦ by
      rcases mem_inactPrefixSet.mp hs with ⟨hsA, hst, hsni⟩
      refine Finset.mem_filter.mpr ⟨hsA, ?_, Fin.lt_def.mpr hst⟩
      by_contra h; push Not at h
      exact (lt_or_eq_of_le h).elim (fun hsjt ↦ hni (newInactAt_suffix hw hsA (Fin.lt_def.mp hsjt)
        (Fin.lt_def.mp hjtt) (Nat.le_of_lt_succ t.isLt) hsni)) fun heq ↦ hni (heq ▸ hsni)
    exact mem_label2413_insertMax_of_not_newInact hw hjt htA hjtt hzero hni
      (inactPrefixCount2413_eq_card w t.val ▸ Finset.card_le_card hsub)

private lemma label2413_insertMax_zero_upward {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w)
    (hzero : inactPrefixCount2413 w jt.val = 0) {x y : ℕ}
    (hx : x ∈ (label2413 (insertMax w jt)).2 \ (label2413 w).2)
    (hxy : x ≤ y) (hy : y ≤ activeSiteCountFor perm2413 w + 1) :
    y ∈ (label2413 (insertMax w jt)).2 := by
  have hk_u : activeSiteCountFor perm2413 (insertMax w jt) =
      activeSiteCountFor perm2413 w + 1 := by
    rw [activeSiteCountFor_perm2413_insertMax hw hjt, hzero]; omega
  rcases Finset.mem_sdiff.mp hx with ⟨hx_u, hx_not⟩
  dsimp only [label2413] at hx_u hx_not; rw [hk_u] at hx_u
  rcases Finset.mem_image.mp hx_u with ⟨q, hq, rfl⟩
  rcases Finset.mem_filter.mp hq with ⟨hqA, hqpos⟩
  obtain ⟨t, htA, hjtt, rfl⟩ := exists_succ_of_insertMax_pos hw hjt hqA hqpos
  have hnot_ni : ¬ newInactAt w jt.val t.val := fun hni ↦ by
    have hru := inactPrefixCount2413_insertMax_succ_of_newInact hw hjt hjtt hni
    have htpos : 0 < inactPrefixCount2413 w t.val :=
      Finset.card_pos.mpr ⟨jt, mem_inactPrefixSet.mpr ⟨hjt, Fin.lt_def.mp hjtt, hni⟩⟩
    exact hx_not (Finset.mem_image.mpr
      ⟨t, Finset.mem_filter.mpr ⟨htA, htpos⟩, by rw [hru, hzero]; omega⟩)
  have hru := inactPrefixCount2413_insertMax_succ_of_not_newInact hw hjt hjtt hnot_ni
  have hmem := mem_label2413_insertMax_of_not_newInact hw hjt htA hjtt hzero hnot_ni
    (c := activeSiteCountFor perm2413 w + 1 - y) (by rw [hru] at hxy; omega)
  rwa [show activeSiteCountFor perm2413 w + 1 - (activeSiteCountFor perm2413 w + 1 - y) = y
    by omega] at hmem

private lemma label2413_injOn_pos {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) :
    Set.InjOn (fun j : Fin (m + 1) ↦ activeSiteCountFor perm2413 w + 1 -
      inactPrefixCount2413 w j.val)
      ((activeSites perm2413 w).filter fun j ↦ 0 < inactPrefixCount2413 w j.val) := by
  intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq
  rcases Finset.mem_filter.mp hj₁ with ⟨hj₁A, hj₁p⟩
  rcases Finset.mem_filter.mp hj₂ with ⟨hj₂A, hj₂p⟩
  have := inactPrefixCount2413_add_two_le hm hw hj₁A
  have := inactPrefixCount2413_add_two_le hm hw hj₂A
  have hr : inactPrefixCount2413 w j₁.val = inactPrefixCount2413 w j₂.val := by omega
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd hr (ne_of_lt (inactPrefixCount2413_strictMono_of_pos hw hj₁A hlt hj₁p))
  · rfl
  · exact absurd hr.symm (ne_of_lt (inactPrefixCount2413_strictMono_of_pos hw hj₂A hgt hj₂p))

private lemma card_label2413_insertMax_snd {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) {jt : Fin (m + 1)} (hjt : jt ∈ activeSites perm2413 w) :
    (label2413 (insertMax w jt)).2.card =
      ((activeSites perm2413 w).filter fun t ↦ jt < t).card := by
  dsimp only [label2413]
  rw [Finset.card_image_of_injOn
    (label2413_injOn_pos (Nat.succ_pos m) (avoids_insertMax_of_mem hjt))]
  have heq : ((activeSites perm2413 (insertMax w jt)).filter
      fun q ↦ 0 < inactPrefixCount2413 (insertMax w jt) q.val) =
      ((activeSites perm2413 w).filter fun t ↦ jt < t).image Fin.succ := by
    ext q; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨hqA, hqpos⟩ ↦
        let ⟨t, htA, hjtt, hqt⟩ := exists_succ_of_insertMax_pos hw hjt hqA hqpos
        ⟨t, ⟨htA, hjtt⟩, hqt⟩,
      fun ⟨t, ⟨htA, hjtt⟩, hqt⟩ ↦ hqt ▸ ⟨(succ_mem_activeSites_insertMax_iff hw hjt hjtt).mpr htA,
        inactPrefixCount2413_insertMax_succ_pos hw hjt hjtt⟩⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective _)]

/-- The multiset of child labels obtained by inserting `Fin.last m` at all active sites of a
`2413`-avoiding permutation `w` equals `bonaTreeChildren (label2413 w).1 (label2413 w).2`. -/
theorem map_label2413_activeSites_perm2413 {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm2413) :
    ((activeSites perm2413 w).val.map fun j ↦ label2413 (insertMax w j)) =
      bonaTreeChildren (label2413 w).1 (label2413 w).2 := by
  set k := activeSiteCountFor perm2413 w; set A := (label2413 w).2
  set S₁ := (activeSites perm2413 w).filter fun j ↦ 0 < inactPrefixCount2413 w j.val
  set S₀ := (activeSites perm2413 w).filter fun j ↦ inactPrefixCount2413 w j.val = 0
  have hpart : activeSites perm2413 w = S₁ ∪ S₀ := by
    ext; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hj ↦ (Nat.eq_zero_or_pos _).elim (fun h ↦ Or.inr ⟨hj, h⟩) (fun h ↦ Or.inl ⟨hj, h⟩),
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hdisj : _root_.Disjoint S₁ S₀ := Finset.disjoint_left.mpr fun _ h1 h0 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h0).2; omega
  have hval_part : (activeSites perm2413 w).val = S₁.val + S₀.val := by
    rw [hpart, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
  have hinj1 := label2413_injOn_pos hm hw
  have hmap1 : S₁.val.map (fun j ↦ label2413 (insertMax w j)) =
      A.val.map fun a ↦ (a, A.filter (· < a)) := by
    have hAval : A.val = S₁.val.map fun j ↦ k + 1 - inactPrefixCount2413 w j.val := by
      change (S₁.image fun j ↦ k + 1 - inactPrefixCount2413 w j.val).val = _
      rw [Finset.image_val, Multiset.Nodup.dedup]
      exact S₁.nodup.map_on fun _ hj₁ _ hj₂ h ↦
        hinj1 (Finset.mem_val.mp hj₁) (Finset.mem_val.mp hj₂) h
    rw [hAval, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ hj ↦
      let ⟨hjA, hjp⟩ := Finset.mem_filter.mp (Finset.mem_val.mp hj)
      label2413_insertMax_pos hm hw hjA hjp
  set D := Finset.Icc 3 (k + 1) \ A
  set T_L := S₀.val.map fun j ↦ label2413 (insertMax w j)
  set T_R : Multiset (ℕ × Finset ℕ) :=
    {(k + 1, A)} + D.val.map fun b ↦ (k + 1, A ∪ Finset.Icc b (k + 1))
  have hmap0 : T_L = T_R := by
    have hndL : T_L.Nodup := S₀.nodup.map_on fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hj₁A := (Finset.mem_filter.mp (Finset.mem_val.mp hj₁)).1
      have hj₂A := (Finset.mem_filter.mp (Finset.mem_val.mp hj₂)).1
      have hcard : ((activeSites perm2413 w).filter (j₁ < ·)).card =
          ((activeSites perm2413 w).filter (j₂ < ·)).card := by
        rw [← card_label2413_insertMax_snd hw hj₁A, ← card_label2413_insertMax_snd hw hj₂A, heq]
      have hstrict : ∀ {a b : Fin (m + 1)}, b ∈ activeSites perm2413 w → a < b →
          ((activeSites perm2413 w).filter (b < ·)).card <
            ((activeSites perm2413 w).filter (a < ·)).card := fun hb hab ↦
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun _ ht ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ht).1, lt_trans hab (Finset.mem_filter.mp ht).2⟩, fun h ↦ by
          have hm' : _ ∈ (activeSites perm2413 w).filter (_ < ·) := Finset.mem_filter.mpr ⟨hb, hab⟩
          rw [← h] at hm'; exact lt_irrefl _ (Finset.mem_filter.mp hm').2⟩)
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact absurd hcard.symm (ne_of_lt (hstrict hj₂A hlt))
      · rfl
      · exact absurd hcard (ne_of_lt (hstrict hj₁A hgt))
    have hsub : T_L ⊆ T_R := by
      intro p hp; rcases Multiset.mem_map.mp hp with ⟨jt, hjt_m, rfl⟩
      rcases Finset.mem_filter.mp (Finset.mem_val.mp hjt_m) with ⟨hjtA, hzero⟩
      have hfst : (label2413 (insertMax w jt)).1 = k + 1 := by
        dsimp only [label2413]; rw [activeSiteCountFor_perm2413_insertMax hw hjtA, hzero]; omega
      have hA_sub := label2413_insertMax_zero_subset hw hjtA hzero
      have hIcc_sub : (label2413 (insertMax w jt)).2 ⊆ Finset.Icc 3 (k + 1) := by
        have h' := label2413_snd_subset (Nat.succ_pos m) (avoids_insertMax_of_mem hjtA)
        rwa [hfst] at h'
      by_cases hne : ((label2413 (insertMax w jt)).2 \ A).Nonempty
      · let b := ((label2413 (insertMax w jt)).2 \ A).min' hne
        have hb_mem := Finset.min'_mem _ hne
        have hbD : b ∈ D := Finset.mem_sdiff.mpr
          ⟨hIcc_sub (Finset.mem_sdiff.mp hb_mem).1, (Finset.mem_sdiff.mp hb_mem).2⟩
        have hsnd : (label2413 (insertMax w jt)).2 = A ∪ Finset.Icc b (k + 1) := by
          ext y; simp only [Finset.mem_union, Finset.mem_Icc]
          exact ⟨fun hy ↦ if hyA : y ∈ A then Or.inl hyA else Or.inr
              ⟨Finset.min'_le _ y (Finset.mem_sdiff.mpr ⟨hy, hyA⟩),
                (Finset.mem_Icc.mp (hIcc_sub hy)).2⟩,
            fun h ↦ h.elim (fun hyA ↦ hA_sub hyA) fun ⟨hby, hyk⟩ ↦
              label2413_insertMax_zero_upward hw hjtA hzero hb_mem hby hyk⟩
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr
          ⟨b, Finset.mem_val.mpr hbD, Prod.ext hfst.symm hsnd.symm⟩))
      · have hsnd : (label2413 (insertMax w jt)).2 = A := le_antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)) hA_sub
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton.mpr (Prod.ext hfst hsnd)))
    have hcard_eq : T_R.card ≤ T_L.card := by
      have hA_Icc : A ⊆ Finset.Icc 3 (k + 1) :=
        (label2413_snd_subset hm hw).trans (Finset.Icc_subset_Icc_right (Nat.le_succ k))
      have hA_card : A.card = S₁.card := Finset.card_image_of_injOn hinj1
      have hS_sum : S₁.card + S₀.card = k := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart]; rfl
      have h2k := two_le_activeSiteCountFor_perm2413 hm hw
      have hA_le := Finset.card_le_card hA_Icc
      simp only [T_L, T_R, D, Multiset.card_add, Multiset.card_map, Multiset.card_singleton,
        Finset.card_val, Finset.card_sdiff_of_subset hA_Icc, Nat.card_Icc] at hA_le ⊢; omega
    exact Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hndL).mpr hsub) hcard_eq
  rw [hval_part, Multiset.map_add, hmap1]; change _ + T_L = _; rw [hmap0, ← add_assoc]; rfl

/-- The cardinality of the depth-`m` fiber above a `2413`-avoiding permutation `w : Perm (Fin n)`
(`0 < n`) equals `bonaTreeCount m (label2413 w).1 (label2413 w).2`. -/
theorem card_avoidingFibers_perm2413 (n m : ℕ) (hn : 0 < n) (w : Perm (Fin n))
    (hw : w.AvoidsPattern perm2413) :
    (avoidingFibers perm2413 n m w).card = bonaTreeCount m (label2413 w).1 (label2413 w).2 := by
  induction m generalizing n w with
  | zero =>
    rw [card_avoidingFibers_zero, ite_eq_left_iff.mpr fun h ↦ absurd hw h, bonaTreeCount_zero]
  | succ m ih =>
    rw [card_avoidingFibers_succ, bonaTreeCount_succ, ← map_label2413_activeSites_perm2413 hn hw,
      Multiset.map_map, Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun j hj ↦
      ih (n + 1) (Nat.succ_pos n) (insertMax w j) (avoids_insertMax_of_mem hj))

private lemma label2413_fin1 (w : Perm (Fin 1)) : label2413 w = (2, ∅) := by
  have hw : w.AvoidsPattern perm2413 := avoidsPattern_of_lt w (by decide)
  have hk : activeSiteCountFor perm2413 w = 2 := activeSiteCountFor_fin1 perm2413 w (by decide)
  refine Prod.ext hk (Finset.eq_empty_of_forall_notMem fun a ha ↦ ?_)
  have := label2413_snd_subset Nat.zero_lt_one hw ha
  dsimp only [label2413] at this; rw [hk] at this; simp at this

/-- The number of `2413`-avoiding permutations of length `m + 1` equals `bonaTreeCount m 2 ∅`. -/
theorem card_avoidsPattern_perm2413_eq_bonaTreeCount (m : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin (m + 1)) ↦ ω.AvoidsPattern perm2413).card =
      bonaTreeCount m 2 ∅ := by
  have hw : (1 : Perm (Fin 1)).AvoidsPattern perm2413 := avoidsPattern_of_lt _ (by decide)
  have h1 := card_avoidingFibers_perm2413 1 m Nat.zero_lt_one 1 hw
  rw [label2413_fin1] at h1; dsimp only at h1; rw [← h1]
  have hcomm : m + 1 = 1 + m := Nat.add_comm m 1
  exact Finset.card_bij (fun ω _ ↦ castPerm hcomm ω)
    (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (avoidsPattern_castPerm_iff hcomm ω perm2413).mpr (Finset.mem_filter.mp hω).2,
      Subsingleton.elim _ _⟩)
    (fun _ _ _ _ h ↦ castPerm_injective hcomm h)
    (fun u hu ↦ ⟨castPerm hcomm.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (avoidsPattern_castPerm_iff hcomm.symm u perm2413).mpr (Finset.mem_filter.mp hu).2.1⟩,
      by simp [castPerm_castPerm, castPerm_refl]⟩)

/-- For every length `n`, the number of `4132`-avoiding permutations equals the number of
`2413`-avoiding permutations. -/
theorem card_avoidsPattern_perm4132_eq_perm2413 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern perm4132).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern perm2413).card := by
  cases n with
  | zero => decide
  | succ m =>
    rw [card_avoidsPattern_perm4132_eq_bonaTreeCount, card_avoidsPattern_perm2413_eq_bonaTreeCount]

/-- For every length `n`, the number of `1342`-avoiding permutations equals the number of
`2413`-avoiding permutations. -/
theorem card_avoidsPattern_perm1342_eq_perm2413 (n : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern perm1342).card =
      (Finset.univ.filter fun ω : Perm (Fin n) ↦ ω.AvoidsPattern perm2413).card := by
  cases n with
  | zero => decide
  | succ m =>
    rw [card_avoidsPattern_perm1342_eq_bonaTreeCount, card_avoidsPattern_perm2413_eq_bonaTreeCount]

end Label2413

section Witnesses

/-- Concrete `n = 6` witness confirming `|S₆(1342)| = |S₆(2413)| = bonaTreeCount 5 2 ∅ = 512`. -/
theorem bona1342Wilf_witness_fin6 :
    (Finset.univ.filter fun ω : Perm (Fin 6) ↦ ω.AvoidsPattern perm1342).card = 512 ∧
      (Finset.univ.filter fun ω : Perm (Fin 6) ↦ ω.AvoidsPattern perm2413).card = 512 ∧
      bonaTreeCount 5 2 ∅ = 512 :=
  ⟨(card_avoidsPattern_perm1342_eq_bonaTreeCount 5).trans bonaTreeCount_five_two_empty,
   (card_avoidsPattern_perm2413_eq_bonaTreeCount 5).trans bonaTreeCount_five_two_empty,
   bonaTreeCount_five_two_empty⟩

end Witnesses

end Equiv.Perm

namespace PatternPerm

/-- The patterns `4132` and `2413` are Wilf equivalent. -/
theorem isWilfEquivalent_perm4132_perm2413 : IsWilfEquivalent perm4132 perm2413 :=
  (isWilfEquivalent_def _ _).mpr Equiv.Perm.card_avoidsPattern_perm4132_eq_perm2413

/-- The patterns `1342` and `2413` are Wilf equivalent. -/
theorem isWilfEquivalent_perm1342_perm2413 : IsWilfEquivalent perm1342 perm2413 :=
  (isWilfEquivalent_def _ _).mpr Equiv.Perm.card_avoidsPattern_perm1342_eq_perm2413

end PatternPerm
