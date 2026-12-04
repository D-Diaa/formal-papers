module

public import TauCeti.GroupTheory.Coxeter.Parabolic

/-!
# Periodic Subwords, First Reduced Positions, and `c`-Sortable Elements

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. Following Reading, to any list `c : List B` of simple generators we attach the semi-infinite
periodic word `c^∞`, reduced subword position sequences `cs.IsReducedSubwordPos c w P`, the unique
coordinatewise lexicographically minimum reduced subword position sequence `cs.firstSubwordPos c w`
(`I_c(w)`), the block sets `cs.sortableBlock c w b` (`K_b^c(w)`), and the predicate
`cs.IsSortable c w` characterizing `c`-sortable elements via antitone block sets.

## Main declarations

* `CoxeterSystem.IsReducedSubwordPos`: strictly lexicographically increasing position lists in `c^∞`
  of length `cs.length w` spelling `w`, with `mem_parabolic` and `isReduced_map`.
* `CoxeterSystem.exists_isReducedSubwordPos` and
  `CoxeterSystem.existsUnique_min_isReducedSubwordPos`: existence and lexicographic minimum
  uniqueness of reduced subword position sequences for `w ∈ cs.parabolic {i | i ∈ c}`.
* `CoxeterSystem.firstSubwordPos`: the unique lexicographically minimum reduced subword position
  sequence `I_c(w)`, together with its minimality characterization `eq_firstSubwordPos_iff` and the
  empty-block shift-down bound `firstSubwordPos_fst_lt_length`.
* `CoxeterSystem.sortableBlock`: block sets `K_b^c(w)` and the duplicate-free membership criterion
  `getElem_mem_sortableBlock_iff_of_nodup`.
* `CoxeterSystem.IsSortable`: the `c`-sortability predicate (`w ∈ cs.parabolic {i | i ∈ c}` with
  antitone block sets `cs.sortableBlock c w`) and its basic API.
-/

public section

namespace CoxeterSystem

/-! ### Periodic subwords, lexicographically first reduced positions, and `c`-sortable elements -/

section PeriodicSubwords

private def posCode {m : ℕ} (p : ℕ × Fin m) : ℕ := p.1 * m + p.2.1

private lemma posCode_injective {m : ℕ} : Function.Injective (@posCode m) := by
  rintro ⟨b₁, ⟨i₁, hi₁⟩⟩ ⟨b₂, ⟨i₂, hi₂⟩⟩ h
  simp only [posCode] at h
  have hm : 0 < m := Nat.zero_lt_of_lt hi₁
  have hb : b₁ = b₂ := by
    have hdiv := congrArg (· / m) h
    rwa [Nat.mul_comm b₁ m, Nat.mul_comm b₂ m, Nat.mul_add_div hm, Nat.mul_add_div hm,
      Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂, add_zero, add_zero] at hdiv
  subst hb
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h))

private lemma prodLex_iff_posCode_lt {m : ℕ} {p q : ℕ × Fin m} :
    Prod.Lex (· < ·) (· < ·) p q ↔ posCode p < posCode q := by
  rcases p with ⟨b₁, ⟨i₁, hi₁⟩⟩; rcases q with ⟨b₂, ⟨i₂, hi₂⟩⟩
  simp only [Prod.lex_def, posCode, Fin.mk_lt_mk]
  refine ⟨?_, ?_⟩
  · rintro (hb | ⟨rfl, hi⟩)
    · have hle : (b₁ + 1) * m ≤ b₂ * m := Nat.mul_le_mul_right m hb
      rw [Nat.add_mul, one_mul] at hle
      omega
    · omega
  · intro hlt
    rcases lt_trichotomy b₁ b₂ with hb | rfl | hb
    · exact Or.inl hb
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have hle : (b₂ + 1) * m ≤ b₁ * m := Nat.mul_le_mul_right m hb
      rw [Nat.add_mul, one_mul] at hle
      omega

private lemma pairwise_of_isChain_prodLex {m : ℕ} {L : List (ℕ × Fin m)}
    (h : L.IsChain (Prod.Lex (· < ·) (· < ·))) : L.Pairwise (Prod.Lex (· < ·) (· < ·)) := by
  have : IsTrans (ℕ × Fin m) (Prod.Lex (· < ·) (· < ·)) :=
    ⟨fun _ _ _ h₁ h₂ ↦ prodLex_iff_posCode_lt.mpr
      (lt_trans (prodLex_iff_posCode_lt.mp h₁) (prodLex_iff_posCode_lt.mp h₂))⟩
  exact List.IsChain.pairwise h

private lemma wf_prodLex_pos (m : ℕ) :
    WellFounded (Prod.Lex (· < ·) (· < ·) : (ℕ × Fin m) → (ℕ × Fin m) → Prop) :=
  Subrelation.wf (fun h ↦ prodLex_iff_posCode_lt.mp h) (InvImage.wf posCode Nat.lt_wfRel.wf)

private lemma wf_listLex_of_length (m : ℕ) :
    ∀ k : ℕ, WellFounded (fun P Q : {L : List (ℕ × Fin m) // L.length = k} ↦
      List.Lex (Prod.Lex (· < ·) (· < ·)) P.1 Q.1)
  | 0 => ⟨fun ⟨L, hL⟩ ↦ ⟨_, fun ⟨_, _⟩ hlex ↦ by
      cases L with | nil => cases hlex | cons => simp at hL⟩⟩
  | k + 1 => by
    let f : {L : List (ℕ × Fin m) // L.length = k + 1} →
        (ℕ × Fin m) × {T : List (ℕ × Fin m) // T.length = k} :=
      fun ⟨L, hL⟩ ↦ (L.head (by intro h; simp [h] at hL), ⟨L.tail, by simp [hL]⟩)
    have hw : WellFounded (Prod.Lex (Prod.Lex (· < ·) (· < ·))
        (fun T₁ T₂ : {T : List (ℕ × Fin m) // T.length = k} ↦
          List.Lex (Prod.Lex (· < ·) (· < ·)) T₁.1 T₂.1)) :=
      WellFounded.prod_lex (wf_prodLex_pos m) (wf_listLex_of_length m k)
    refine Subrelation.wf (r := InvImage _ f) (fun {P Q} hlex ↦ ?_) (InvImage.wf f hw)
    rcases P with ⟨_ | ⟨a, s⟩, hP⟩; · simp at hP
    rcases Q with ⟨_ | ⟨b, t⟩, hQ⟩; · simp at hQ
    cases hlex with
    | rel hab => exact Prod.Lex.left _ _ hab
    | cons hst => exact Prod.Lex.right _ hst

private lemma listLex_trichotomous {m : ℕ} {P Q : List (ℕ × Fin m)}
    (hnot1 : ¬ List.Lex (Prod.Lex (· < ·) (· < ·)) P Q)
    (hnot2 : ¬ List.Lex (Prod.Lex (· < ·) (· < ·)) Q P) : P = Q := by
  have : Std.Trichotomous (Prod.Lex (· < ·) (· < ·) : (ℕ × Fin m) → (ℕ × Fin m) → Prop) :=
    ⟨fun a b hab hba ↦ posCode_injective (Nat.le_antisymm
      (Nat.not_lt.mp (mt prodLex_iff_posCode_lt.mpr hba))
      (Nat.not_lt.mp (mt prodLex_iff_posCode_lt.mpr hab)))⟩
  exact Std.Trichotomous.trichotomous P Q hnot1 hnot2

private lemma listLex_map_of_le_of_exists_lt {m : ℕ} (f : (ℕ × Fin m) → (ℕ × Fin m)) :
    ∀ {L : List (ℕ × Fin m)},
      (∀ p ∈ L, f p = p ∨ Prod.Lex (· < ·) (· < ·) (f p) p) →
      (∃ p ∈ L, Prod.Lex (· < ·) (· < ·) (f p) p) →
      List.Lex (Prod.Lex (· < ·) (· < ·)) (L.map f) L
  | [], _, ⟨_, hp, _⟩ => by simp at hp
  | a :: t, hle, ⟨p, hp, hlt⟩ => by
    rcases hle a List.mem_cons_self with heq | ha
    · rw [List.map_cons, heq]
      refine List.Lex.cons (listLex_map_of_le_of_exists_lt f
        (fun q hq ↦ hle q (List.mem_cons_of_mem a hq)) ?_)
      rcases List.mem_cons.mp hp with rfl | hpt
      · rw [heq, prodLex_iff_posCode_lt] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · exact ⟨p, hpt, hlt⟩
    · rw [List.map_cons]
      exact List.Lex.rel ha

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A list `P` of positions in the semi-infinite periodic word `c^∞` is a reduced subword position
sequence for `w` if `P` is strictly increasing under `Prod.Lex (· < ·) (· < ·)`, has length
`cs.length w`, and its letters spell `w`. -/
def IsReducedSubwordPos (c : List B) (w : W) (P : List (ℕ × Fin c.length)) : Prop :=
  P.IsChain (Prod.Lex (· < ·) (· < ·)) ∧
    P.length = cs.length w ∧
    cs.wordProd (P.map fun p ↦ (c)[p.2]) = w

/-- Definitional unfolding of `CoxeterSystem.IsReducedSubwordPos`. -/
theorem isReducedSubwordPos_def (c : List B) (w : W) (P : List (ℕ × Fin c.length)) :
    cs.IsReducedSubwordPos c w P = (P.IsChain (Prod.Lex (· < ·) (· < ·)) ∧
      P.length = cs.length w ∧ cs.wordProd (P.map fun p ↦ (c)[p.2]) = w) := (rfl)

/-- Characterization of `cs.IsReducedSubwordPos c w P` via strict lexicographic increase, length
`cs.length w`, and word product `w`. -/
@[simp, grind =]
theorem isReducedSubwordPos_iff {c : List B} {w : W} {P : List (ℕ × Fin c.length)} :
    cs.IsReducedSubwordPos c w P ↔ P.IsChain (Prod.Lex (· < ·) (· < ·)) ∧
      P.length = cs.length w ∧ cs.wordProd (P.map fun p ↦ (c)[p.2]) = w := Iff.rfl

section DotSubwordPos

variable {cs}

/-- A reduced subword position sequence spells an element of `cs.parabolic {i | i ∈ c}`. -/
theorem IsReducedSubwordPos.mem_parabolic {c : List B} {w : W} {P : List (ℕ × Fin c.length)}
    (hP : cs.IsReducedSubwordPos c w P) : w ∈ cs.parabolic {i | i ∈ c} := by
  rw [← hP.2.2]
  refine cs.wordProd_mem_parabolic fun b hb ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
  exact List.getElem_mem p.2.2

/-- The word spelled by a reduced subword position sequence is reduced in `cs`. -/
theorem IsReducedSubwordPos.isReduced_map {c : List B} {w : W} {P : List (ℕ × Fin c.length)}
    (hP : cs.IsReducedSubwordPos c w P) : cs.IsReduced (P.map fun p ↦ (c)[p.2]) := by
  rw [IsReduced, hP.2.2, List.length_map, hP.2.1]

end DotSubwordPos

/-- Every element `w ∈ cs.parabolic {i | i ∈ c}` admits a reduced subword position sequence in
`c^∞` whose block indices are all strictly less than `cs.length w`. -/
theorem exists_isReducedSubwordPos {c : List B} {w : W} (hw : w ∈ cs.parabolic {i | i ∈ c}) :
    ∃ P : List (ℕ × Fin c.length),
      cs.IsReducedSubwordPos c w P ∧ ∀ p ∈ P, p.1 < cs.length w := by
  classical
  obtain ⟨ω, hred, hωc, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hw
  have hex : ∀ k : Fin ω.length, ∃ j : Fin c.length, (c)[j] = ω[k] := fun k ↦ by
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (hωc ω[k] (List.getElem_mem k.2))
    exact ⟨⟨j, hj⟩, heq⟩
  let P : List (ℕ × Fin c.length) :=
    (List.finRange ω.length).map fun k ↦ (k.1, (hex k).choose)
  have hpair : P.Pairwise (Prod.Lex (· < ·) (· < ·)) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [P, List.length_map, List.length_finRange, List.getElem_map,
      List.getElem_finRange] at ha hb ⊢
    exact Prod.Lex.left _ _ hab
  have hmap : (P.map fun p ↦ (c)[p.2]) = ω := by
    refine List.ext_getElem (by simp [P]) fun k hk1 hk2 ↦ ?_
    simp only [P, List.getElem_map, List.getElem_finRange]
    exact (hex ⟨k, hk2⟩).choose_spec
  refine ⟨P, ⟨hpair.isChain, ?_, by rw [hmap]⟩, ?_⟩
  · simp [P, hred.eq]
  · rintro p hp; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp; simp [hred.eq]

/-- Under coordinatewise lexicographic comparison on position lists, every element
`w ∈ cs.parabolic {i | i ∈ c}` admits a unique minimum reduced subword position sequence. -/
theorem existsUnique_min_isReducedSubwordPos {c : List B} {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ c}) :
    ∃! P : List (ℕ × Fin c.length),
      cs.IsReducedSubwordPos c w P ∧
        ∀ Q : List (ℕ × Fin c.length), cs.IsReducedSubwordPos c w Q →
          ¬ List.Lex (Prod.Lex (· < ·) (· < ·)) Q P := by
  obtain ⟨P₀, hP₀, -⟩ := cs.exists_isReducedSubwordPos hw
  let S : Set {L : List (ℕ × Fin c.length) // L.length = cs.length w} :=
    {L | cs.IsReducedSubwordPos c w L.1}
  have hne : S.Nonempty := ⟨⟨P₀, hP₀.2.1⟩, hP₀⟩
  obtain ⟨⟨Pmin, hlen⟩, hPmin, hmin⟩ := (wf_listLex_of_length c.length (cs.length w)).has_min S hne
  refine ⟨Pmin, ⟨hPmin, fun Q hQ ↦ hmin ⟨Q, hQ.2.1⟩ hQ⟩, ?_⟩
  rintro Q ⟨hQ, hQmin⟩
  exact listLex_trichotomous (hmin ⟨Q, hQ.2.1⟩ hQ) (hQmin Pmin hPmin)

/-- The coordinatewise lexicographically minimum reduced subword position sequence `I_c(w)` of `w`
in `c^∞` when `w ∈ cs.parabolic {i | i ∈ c}`, and `[]` otherwise. -/
noncomputable def firstSubwordPos (c : List B) (w : W) : List (ℕ × Fin c.length) :=
  @dite _ (w ∈ cs.parabolic {i | i ∈ c}) (Classical.propDecidable _)
    (fun hw ↦ (cs.existsUnique_min_isReducedSubwordPos hw).choose)
    (fun _ ↦ [])

/-- Outside `cs.parabolic {i | i ∈ c}`, `cs.firstSubwordPos c w` defaults to `[]`. -/
theorem firstSubwordPos_of_notMem_parabolic {c : List B} {w : W}
    (hw : w ∉ cs.parabolic {i | i ∈ c}) : cs.firstSubwordPos c w = [] := by
  simp [firstSubwordPos, hw]

/-- For `w ∈ cs.parabolic {i | i ∈ c}`, `cs.firstSubwordPos c w` is a reduced subword position
sequence for `w`. -/
theorem firstSubwordPos_isReducedSubwordPos {c : List B} {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ c}) :
    cs.IsReducedSubwordPos c w (cs.firstSubwordPos c w) := by
  simp only [firstSubwordPos, hw, ↓reduceDIte]
  exact (cs.existsUnique_min_isReducedSubwordPos hw).choose_spec.1.1

/-- Coordinatewise lexicographic minimality of `cs.firstSubwordPos c w` among all reduced subword
position sequences for `w`. -/
theorem firstSubwordPos_min {c : List B} {w : W} {P : List (ℕ × Fin c.length)}
    (hP : cs.IsReducedSubwordPos c w P) :
    ¬ List.Lex (Prod.Lex (· < ·) (· < ·)) P (cs.firstSubwordPos c w) := by
  have hw : w ∈ cs.parabolic {i | i ∈ c} := hP.mem_parabolic
  simp only [firstSubwordPos, hw, ↓reduceDIte]
  exact (cs.existsUnique_min_isReducedSubwordPos hw).choose_spec.1.2 P hP

/-- Uniqueness characterization of `cs.firstSubwordPos c w` as the unique lexicographically minimum
reduced subword position sequence for `w ∈ cs.parabolic {i | i ∈ c}`. -/
theorem eq_firstSubwordPos_iff {c : List B} {w : W} (hw : w ∈ cs.parabolic {i | i ∈ c})
    {P : List (ℕ × Fin c.length)} :
    P = cs.firstSubwordPos c w ↔
      cs.IsReducedSubwordPos c w P ∧
        ∀ Q : List (ℕ × Fin c.length), cs.IsReducedSubwordPos c w Q →
          ¬ List.Lex (Prod.Lex (· < ·) (· < ·)) Q P := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact ⟨cs.firstSubwordPos_isReducedSubwordPos hw, fun _ hQ ↦ cs.firstSubwordPos_min hQ⟩
  · simp only [firstSubwordPos, hw, ↓reduceDIte]
    exact (cs.existsUnique_min_isReducedSubwordPos hw).choose_spec.2 P h

/-- Every position sequence `cs.firstSubwordPos c w` is strictly `Prod.Lex`-increasing. -/
theorem firstSubwordPos_isChain (c : List B) (w : W) :
    (cs.firstSubwordPos c w).IsChain (Prod.Lex (· < ·) (· < ·)) := by
  by_cases hw : w ∈ cs.parabolic {i | i ∈ c}
  · exact (cs.firstSubwordPos_isReducedSubwordPos hw).1
  · simp [cs.firstSubwordPos_of_notMem_parabolic hw]

/-- For `w ∈ cs.parabolic {i | i ∈ c}`, the length of `cs.firstSubwordPos c w` equals
`cs.length w`. -/
theorem length_firstSubwordPos {c : List B} {w : W} (hw : w ∈ cs.parabolic {i | i ∈ c}) :
    (cs.firstSubwordPos c w).length = cs.length w :=
  (cs.firstSubwordPos_isReducedSubwordPos hw).2.1

/-- For `w ∈ cs.parabolic {i | i ∈ c}`, the word spelled by `cs.firstSubwordPos c w` is reduced. -/
theorem isReduced_map_firstSubwordPos {c : List B} {w : W} (hw : w ∈ cs.parabolic {i | i ∈ c}) :
    cs.IsReduced ((cs.firstSubwordPos c w).map fun p ↦ (c)[p.2]) :=
  (cs.firstSubwordPos_isReducedSubwordPos hw).isReduced_map

/-- For `w ∈ cs.parabolic {i | i ∈ c}`, the word spelled by `cs.firstSubwordPos c w` evaluates to
`w`. -/
theorem wordProd_map_firstSubwordPos {c : List B} {w : W} (hw : w ∈ cs.parabolic {i | i ∈ c}) :
    cs.wordProd ((cs.firstSubwordPos c w).map fun p ↦ (c)[p.2]) = w :=
  (cs.firstSubwordPos_isReducedSubwordPos hw).2.2

/-- Every entry of `cs.firstSubwordPos c w` lies in a block with index strictly less than
`cs.length w` (empty-block shift-down bound). -/
theorem firstSubwordPos_fst_lt_length {c : List B} {w : W} {p : ℕ × Fin c.length}
    (hp : p ∈ cs.firstSubwordPos c w) : p.1 < cs.length w := by
  classical
  have hw : w ∈ cs.parabolic {i | i ∈ c} := by
    by_contra hnot
    simp [cs.firstSubwordPos_of_notMem_parabolic hnot] at hp
  by_contra! hge
  set P := cs.firstSubwordPos c w
  have hP := cs.firstSubwordPos_isReducedSubwordPos hw
  set k := cs.length w
  let used : Finset ℕ := (P.map Prod.fst).toFinset
  have hcard_le : used.card ≤ k := by
    calc used.card ≤ (P.map Prod.fst).length := List.toFinset_card_le _
      _ = P.length := List.length_map _
      _ = k := hP.2.1
  have hnot_sub : ¬ Finset.range k ⊆ used := fun hsub ↦ by
    have hp_used : p.1 ∈ used := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
    have hp_not_range : p.1 ∉ Finset.range k := by simp [hge]
    have hins : insert p.1 (Finset.range k) ⊆ used := Finset.insert_subset hp_used hsub
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hp_not_range, Finset.card_range] at hcard
    omega
  obtain ⟨b₀, hb₀_range, hb₀_not⟩ := Finset.not_subset.mp hnot_sub
  have hb₀_lt : b₀ < k := Finset.mem_range.mp hb₀_range
  have hne_b₀ : ∀ q ∈ P, q.1 ≠ b₀ := fun q hq hqb ↦
    hb₀_not (hqb ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hq))
  let shift : (ℕ × Fin c.length) → (ℕ × Fin c.length) :=
    fun q ↦ (if b₀ < q.1 then q.1 - 1 else q.1, q.2)
  have hpair := pairwise_of_isChain_prodLex hP.1
  have hpair' : (P.map shift).Pairwise (Prod.Lex (· < ·) (· < ·)) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {q₁ q₂} hq₁ hq₂ hlex ↦ ?_) hpair
    have h1 := hne_b₀ q₁ hq₁
    have h2 := hne_b₀ q₂ hq₂
    rcases q₁ with ⟨b₁, j₁⟩; rcases q₂ with ⟨b₂, j₂⟩
    rcases Prod.lex_def.mp hlex with hfst | ⟨hfst, hsnd⟩
    · refine Prod.Lex.left _ _ ?_
      change (if b₀ < b₁ then b₁ - 1 else b₁) < (if b₀ < b₂ then b₂ - 1 else b₂)
      dsimp only at h1 h2 hfst
      split_ifs <;> omega
    · dsimp only at hfst hsnd; subst hfst; exact Prod.Lex.right _ hsnd
  have hvalid' : cs.IsReducedSubwordPos c w (P.map shift) := by
    refine ⟨hpair'.isChain, (List.length_map _).trans hP.2.1, ?_⟩
    have hmap : ((P.map shift).map fun q ↦ (c)[q.2]) = P.map fun q ↦ (c)[q.2] := by
      rw [List.map_map]; rfl
    rw [hmap, hP.2.2]
  have hlex_lt : List.Lex (Prod.Lex (· < ·) (· < ·)) (P.map shift) P := by
    refine listLex_map_of_le_of_exists_lt shift (fun q _ ↦ ?_) ⟨p, hp, ?_⟩
    · rcases q with ⟨b, j⟩
      change (if b₀ < b then b - 1 else b, j) = (b, j) ∨
        Prod.Lex (· < ·) (· < ·) (if b₀ < b then b - 1 else b, j) (b, j)
      split_ifs with hq
      · exact Or.inr (Prod.Lex.left _ _ (by omega))
      · exact Or.inl rfl
    · refine Prod.Lex.left _ _ ?_
      split_ifs <;> omega
  exact cs.firstSubwordPos_min hvalid' hlex_lt

/-- For the empty generator list `[]`, `cs.firstSubwordPos [] w` is empty. -/
@[simp]
theorem firstSubwordPos_nil (w : W) : cs.firstSubwordPos [] w = [] := by
  cases cs.firstSubwordPos [] w with | nil => rfl | cons p => exact Fin.elim0 p.2

/-- The lexicographically first reduced subword position sequence of `1` is empty. -/
@[simp]
theorem firstSubwordPos_one (c : List B) : cs.firstSubwordPos c 1 = [] := by
  rw [← List.length_eq_zero_iff, cs.length_firstSubwordPos (one_mem _), cs.length_one]

/-- An element `w ∈ cs.parabolic {i | i ∈ c}` has empty `cs.firstSubwordPos c w` if and only if
`w = 1`. -/
@[simp]
theorem firstSubwordPos_eq_nil_iff_of_mem_parabolic {c : List B} {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ c}) : cs.firstSubwordPos c w = [] ↔ w = 1 := by
  rw [← List.length_eq_zero_iff, cs.length_firstSubwordPos hw, cs.length_eq_zero_iff]

/-- The `b`-th block set `K_b^c(w)` of generators occurring in block `b` of
`cs.firstSubwordPos c w`. -/
def sortableBlock (c : List B) (w : W) (b : ℕ) : Set B :=
  {t : B | ∃ j : Fin c.length, (b, j) ∈ cs.firstSubwordPos c w ∧ (c)[j] = t}

/-- Definitional unfolding of `CoxeterSystem.sortableBlock`. -/
theorem sortableBlock_def (c : List B) (w : W) (b : ℕ) :
    cs.sortableBlock c w b =
      {t : B | ∃ j : Fin c.length, (b, j) ∈ cs.firstSubwordPos c w ∧ (c)[j] = t} := (rfl)

/-- Membership characterization of the block set `cs.sortableBlock c w b`. -/
@[simp, grind =]
theorem mem_sortableBlock {c : List B} {w : W} {b : ℕ} {t : B} :
    t ∈ cs.sortableBlock c w b ↔
      ∃ j : Fin c.length, (b, j) ∈ cs.firstSubwordPos c w ∧ (c)[j] = t := Iff.rfl

/-- For the empty generator list `[]`, every block set `cs.sortableBlock [] w b` is empty. -/
@[simp]
theorem sortableBlock_nil (w : W) (b : ℕ) : cs.sortableBlock [] w b = ∅ := by ext t; simp

/-- Every block set `cs.sortableBlock c 1 b` of the identity element `1` is empty. -/
@[simp]
theorem sortableBlock_one (c : List B) (b : ℕ) : cs.sortableBlock c 1 b = ∅ := by ext t; simp

/-- When `c` has no duplicate letters, `(c)[j]` lies in `cs.sortableBlock c w b` if and only if
`(b, j)` belongs to `cs.firstSubwordPos c w`. -/
theorem getElem_mem_sortableBlock_iff_of_nodup {c : List B} (hc : c.Nodup) (w : W) (b : ℕ)
    (j : Fin c.length) :
    (c)[j] ∈ cs.sortableBlock c w b ↔ (b, j) ∈ cs.firstSubwordPos c w := by
  rw [cs.mem_sortableBlock]; refine ⟨fun ⟨j', hj', heq⟩ ↦ ?_, fun hj ↦ ⟨j, hj, rfl⟩⟩
  exact Fin.ext ((List.Nodup.getElem_inj_iff hc).mp heq) ▸ hj'

/-- An element `w : W` is `c`-sortable if `w ∈ cs.parabolic {i | i ∈ c}` and its block sets
`b ↦ cs.sortableBlock c w b` form a non-increasing (`Antitone`) sequence of subsets of `B`. -/
def IsSortable (c : List B) (w : W) : Prop :=
  w ∈ cs.parabolic {i | i ∈ c} ∧ Antitone (cs.sortableBlock c w)

/-- Definitional unfolding of `CoxeterSystem.IsSortable`. -/
theorem isSortable_def (c : List B) (w : W) :
    cs.IsSortable c w = (w ∈ cs.parabolic {i | i ∈ c} ∧ Antitone (cs.sortableBlock c w)) := (rfl)

/-- Characterization of `cs.IsSortable c w` as parabolic membership with antitone block sets. -/
@[grind =]
theorem isSortable_iff {c : List B} {w : W} :
    cs.IsSortable c w ↔ w ∈ cs.parabolic {i | i ∈ c} ∧ Antitone (cs.sortableBlock c w) := Iff.rfl

/-- An element is `[]`-sortable if and only if it equals `1`. -/
@[simp]
theorem isSortable_nil_iff {w : W} : cs.IsSortable [] w ↔ w = 1 := by
  have hemp : {i : B | i ∈ ([] : List B)} = ∅ := by ext; simp
  rw [cs.isSortable_iff, hemp, cs.parabolic_empty, Subgroup.mem_bot]
  exact ⟨And.left, fun h ↦ h ▸ ⟨rfl, fun _ _ _ ↦ by simp⟩⟩

/-- The identity element `1` is `c`-sortable for every generator list `c`. -/
@[simp]
theorem isSortable_one (c : List B) : cs.IsSortable c 1 :=
  ⟨one_mem _, fun _ _ _ ↦ by simp⟩

section DotSortable

variable {cs}

/-- Every `c`-sortable element lies in `cs.parabolic {i | i ∈ c}`. -/
theorem IsSortable.mem_parabolic {c : List B} {w : W} (hw : cs.IsSortable c w) :
    w ∈ cs.parabolic {i | i ∈ c} := hw.1

/-- For a `c`-sortable element `w`, the block sequence `cs.sortableBlock c w` is `Antitone`. -/
theorem IsSortable.antitone_sortableBlock {c : List B} {w : W} (hw : cs.IsSortable c w) :
    Antitone (cs.sortableBlock c w) := hw.2

end DotSortable

/-! ### Non-vacuity witness for `IsReducedSubwordPos` and `IsSortable` -/

/-- In any Coxeter system with a generator `i : B`, the group `W` is nontrivial and `cs.simple i`
provides positive and negative witnesses for both `cs.IsReducedSubwordPos` and `cs.IsSortable`. -/
theorem isReducedSubwordPos_and_isSortable_nonvacuous (i : B) :
    Nontrivial W ∧
      cs.IsReducedSubwordPos [i] (cs.simple i) [(0, ⟨0, Nat.zero_lt_one⟩)] ∧
      ¬ cs.IsReducedSubwordPos [i] (cs.simple i) [] ∧
      cs.IsSortable [i] (cs.simple i) ∧
      ¬ cs.IsSortable [] (cs.simple i) := by
  have hne : cs.simple i ≠ 1 := fun h ↦ by
    have hlen := congrArg cs.length h
    simp at hlen
  have hpos : cs.IsReducedSubwordPos [i] (cs.simple i) [(0, ⟨0, Nat.zero_lt_one⟩)] := by
    simp [cs.length_simple]
  have hfirst : cs.firstSubwordPos [i] (cs.simple i) = [(0, ⟨0, Nat.zero_lt_one⟩)] := by
    refine ((cs.eq_firstSubwordPos_iff (cs.simple_mem_parabolic (by simp))).mpr ⟨hpos, ?_⟩).symm
    intro Q hQ
    cases Q with
    | nil =>
      have hlen := hQ.2.1
      simp [cs.length_simple] at hlen
    | cons p rest =>
      cases rest with
      | nil =>
        rcases p with ⟨b, ⟨j, hj⟩⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        intro hlex
        cases hlex with
        | rel h =>
          cases h with
          | left _ _ hlt => omega
          | right _ hlt => exact lt_irrefl _ hlt
        | cons h => cases h
      | cons _ _ =>
        have hlen := hQ.2.1
        simp [cs.length_simple] at hlen
  refine ⟨⟨⟨cs.simple i, 1, hne⟩⟩, hpos, ?_, ?_, ?_⟩
  · intro hnil
    have hlen := hnil.2.1
    simp [cs.length_simple] at hlen
  · refine ⟨cs.simple_mem_parabolic (by simp), fun b₁ b₂ hle t ht ↦ ?_⟩
    rw [cs.mem_sortableBlock, hfirst] at ht ⊢
    rcases ht with ⟨j, hj, rfl⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hj
    have hb₁ : b₁ = 0 := by omega
    subst hb₁
    exact ⟨⟨0, Nat.zero_lt_one⟩, by simp, by simp [hj.2]⟩
  · rw [cs.isSortable_nil_iff]
    exact hne

end PeriodicSubwords

end CoxeterSystem
