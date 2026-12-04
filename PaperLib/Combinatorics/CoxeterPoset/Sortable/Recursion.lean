module

public import PaperLib.Combinatorics.CoxeterPoset.Sortable.Basic
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Parabolic and Cyclic Recursions for `c`-Sortable Elements

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. Building on `PaperLib.Combinatorics.CoxeterPoset.Sortable.Basic`, this module establishes
compatibility of `cs.firstSubwordPos` and `cs.IsSortable` with restriction to a standard parabolic
Coxeter system `cs.parabolicSystem J`, together with Reading's parabolic deletion and cyclic shift
recursions for duplicate-free generator lists `c`.

## Main declarations

* `CoxeterSystem.parabolicSystem_firstSubwordPos` and
  `CoxeterSystem.parabolicSystem_isSortable_iff`: compatibility of `firstSubwordPos` and
  `IsSortable` with restriction to `cs.parabolicSystem J`.
* `CoxeterSystem.firstSubwordPos_cons_of_not_isLeftDescent` and
  `CoxeterSystem.isSortable_cons_iff_of_not_isLeftDescent`: parabolic deletion recursion when `s` is
  not a left descent of `w`.
* `CoxeterSystem.cyclicShiftPos`: shift of positions in `(c' ++ [s])^∞` forward by one step into
  `(s :: c')^∞ \ {(0, 0)}`, with `cyclicShiftPos_def` and `getElem_cyclicShiftPos`.
* `CoxeterSystem.firstSubwordPos_cons_of_isLeftDescent` and
  `CoxeterSystem.isSortable_cons_iff_of_isLeftDescent`: cyclic shift recursion when `s` is a left
  descent of `w`.
-/

public section

namespace CoxeterSystem

/-! ### Parabolic and cyclic recursions for `c`-sortable elements -/

section SortableRecursion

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

private lemma isChain_map_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    (hf : ∀ a b, s (f a) (f b) ↔ r a b) : ∀ L : List α, (L.map f).IsChain s ↔ L.IsChain r
  | [] => by simp
  | [_] => by simp
  | a :: b :: t => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons, List.isChain_cons_cons, hf,
      ← List.map_cons, isChain_map_iff hf (b :: t)]

private lemma listLex_cons_cons_iff {α : Type*} {r : α → α → Prop} {a b : α} {l₁ l₂ : List α} :
    List.Lex r (a :: l₁) (b :: l₂) ↔ r a b ∨ a = b ∧ List.Lex r l₁ l₂ :=
  ⟨fun h ↦ by cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl, h⟩,
   fun | Or.inl h => List.Lex.rel h | Or.inr ⟨h, hl⟩ => h ▸ List.Lex.cons hl⟩

private lemma listLex_map_iff {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    (hinj : Function.Injective f) (hf : ∀ a b, s (f a) (f b) ↔ r a b) {L₁ L₂ : List α} :
    List.Lex s (L₁.map f) (L₂.map f) ↔ List.Lex r L₁ L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    rcases L₂ with _ | ⟨_, _⟩
    · simp
    · exact ⟨fun _ ↦ .nil, fun _ ↦ .nil⟩
  | cons a t₁ ih =>
    rcases L₂ with _ | ⟨b, t₂⟩
    · simp only [List.map_nil, List.map_cons]; constructor <;> intro h <;> cases h
    · simp only [List.map_cons, listLex_cons_cons_iff, hinj.eq_iff, hf, ih]

private lemma exists_map_eq_of_forall_mem {α β : Type*} {f : α → β} (L : List β)
    (h : ∀ b ∈ L, ∃ a, f a = b) : ∃ L' : List α, L'.map f = L := by
  classical
  refine ⟨L.attach.map fun ⟨b, hb⟩ ↦ (h b hb).choose, ?_⟩
  simp only [List.map_map, Function.comp_def]
  conv_rhs => rw [← List.attach_map_subtype_val L]
  exact List.map_congr_left fun ⟨b, hb⟩ _ ↦ (h b hb).choose_spec

private def consPos {B : Type*} (s : B) (c' : List B) (p : ℕ × Fin c'.length) :
    ℕ × Fin (s :: c').length := (p.1, p.2.succ)

private lemma consPos_injective {B : Type*} (s : B) (c' : List B) :
    Function.Injective (consPos s c') := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
  injection h with hb hi; exact Prod.ext hb (Fin.succ_injective _ hi)

private lemma prodLex_consPos_iff {B : Type*} (s : B) (c' : List B)
    {p q : ℕ × Fin c'.length} :
    Prod.Lex (· < ·) (· < ·) (consPos s c' p) (consPos s c' q) ↔ Prod.Lex (· < ·) (· < ·) p q := by
  rcases p with ⟨b₁, i₁⟩; rcases q with ⟨b₂, i₂⟩; simp [consPos, Prod.lex_def]

private lemma nodup_append_singleton_of_nodup_cons {α : Type*} {s : α} {c' : List α}
    (hc : (s :: c').Nodup) : (c' ++ [s]).Nodup := by
  obtain ⟨hs_not, hc'⟩ := List.nodup_cons.mp hc
  refine List.nodup_append.mpr ⟨hc', List.nodup_singleton s, ?_⟩
  rintro x hx y hy rfl; exact hs_not (List.mem_singleton.mp hy ▸ hx)

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma mem_of_isReduced_of_wordProd_mem_parabolic {J : Set B} {ω : List B}
    (hred : cs.IsReduced ω) (hw : cs.wordProd ω ∈ cs.parabolic J) {i : B} (hi : i ∈ ω) :
    i ∈ J :=
  cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isReduced ω hred hw i hi)

private lemma mem_parabolic_parabolicSystem_iff (J : Set B) (c : List J) (x : cs.parabolic J) :
    x ∈ (cs.parabolicSystem J).parabolic {i : J | i ∈ c} ↔
      x.1 ∈ cs.parabolic {b : B | b ∈ c.map Subtype.val} := by
  rw [(cs.parabolicSystem J).mem_parabolic_iff_exists_wordProd_eq,
    cs.mem_parabolic_iff_exists_wordProd_eq]
  refine ⟨fun ⟨ω, hω, hprod⟩ ↦ ⟨ω.map Subtype.val, ?_, ?_⟩, fun ⟨ω', hω', hprod⟩ ↦ ?_⟩
  · rintro b hb; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb; exact List.mem_map_of_mem (hω i hi)
  · rw [← cs.parabolicSystem_wordProd, hprod]
  · have hmemJ : ∀ b ∈ ω', b ∈ J := fun b hb ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp (hω' b hb)
      exact i.2
    let ω : List J := ω'.attach.map fun x ↦ ⟨x.1, hmemJ x.1 x.2⟩
    have hmap : ω.map Subtype.val = ω' := by simp [ω, Function.comp_def]
    refine ⟨ω, fun i hi ↦ ?_, Subtype.ext ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hi
      obtain ⟨j, hj, hjb⟩ := List.mem_map.mp (hω' x.1 x.2)
      exact (Subtype.ext hjb : j = ⟨x.1, hmemJ x.1 x.2⟩) ▸ hj
    · rw [cs.parabolicSystem_wordProd, hmap, hprod]

/-- Compatibility of `firstSubwordPos` with restriction to a standard parabolic Coxeter system. -/
theorem parabolicSystem_firstSubwordPos (J : Set B) (c : List J) (x : cs.parabolic J) :
    cs.firstSubwordPos (c.map Subtype.val) x.1 =
      ((cs.parabolicSystem J).firstSubwordPos c x).map
        fun p ↦ (p.1, p.2.cast (by simp)) := by
  let csJ := cs.parabolicSystem J
  let cB := c.map (Subtype.val : J → B)
  have hlen_cB : cB.length = c.length := List.length_map Subtype.val
  let castPos : ℕ × Fin c.length → ℕ × Fin cB.length := fun p ↦ (p.1, p.2.cast hlen_cB.symm)
  let uncastPos : ℕ × Fin cB.length → ℕ × Fin c.length := fun p ↦ (p.1, p.2.cast hlen_cB)
  have hleft : ∀ p, uncastPos (castPos p) = p := fun ⟨_, _⟩ ↦ rfl
  have hinj : Function.Injective castPos := Function.LeftInverse.injective hleft
  have hlex : ∀ p q, Prod.Lex (· < ·) (· < ·) (castPos p) (castPos q) ↔
      Prod.Lex (· < ·) (· < ·) p q := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp [castPos, Prod.lex_def]
  have hvalid : ∀ P : List (ℕ × Fin c.length),
      cs.IsReducedSubwordPos cB x.1 (P.map castPos) ↔ csJ.IsReducedSubwordPos c x P := fun P ↦ by
    rw [cs.isReducedSubwordPos_iff, csJ.isReducedSubwordPos_iff, isChain_map_iff hlex,
      List.length_map, cs.parabolicSystem_length]
    have hmap : ((P.map castPos).map fun p ↦ (cB)[p.2]) =
        (P.map fun p ↦ (c)[p.2]).map Subtype.val := by
      simp [cB, castPos, List.map_map, Function.comp_def]
    rw [hmap, ← cs.parabolicSystem_wordProd, Subtype.ext_iff]
  by_cases hx : x ∈ csJ.parabolic {i : J | i ∈ c}
  · have hx' : x.1 ∈ cs.parabolic {b : B | b ∈ cB} :=
      (mem_parabolic_parabolicSystem_iff cs J c x).mp hx
    symm
    rw [cs.eq_firstSubwordPos_iff hx']
    refine ⟨(hvalid _).mpr (csJ.firstSubwordPos_isReducedSubwordPos hx), fun Q hQ hlt ↦ ?_⟩
    have hQeq : (Q.map uncastPos).map castPos = Q :=
      List.ext_getElem (by simp) fun k _ _ ↦ by simp [castPos, uncastPos]
    rw [← hQeq] at hQ hlt
    exact csJ.firstSubwordPos_min ((hvalid _).mp hQ) ((listLex_map_iff hinj hlex).mp hlt)
  · have hx' : x.1 ∉ cs.parabolic {b : B | b ∈ cB} :=
      mt (mem_parabolic_parabolicSystem_iff cs J c x).mpr hx
    rw [csJ.firstSubwordPos_of_notMem_parabolic hx, cs.firstSubwordPos_of_notMem_parabolic hx',
      List.map_nil]

/-- Compatibility of `IsSortable` with restriction to a standard parabolic Coxeter system: for any
subset `J : Set B`, list `c : List J`, and element `x : cs.parabolic J`, `x` is `c`-sortable in
`cs.parabolicSystem J` if and only if `x.1` is `(c.map Subtype.val)`-sortable in `cs`. -/
theorem parabolicSystem_isSortable_iff (J : Set B) (c : List J) (x : cs.parabolic J) :
    (cs.parabolicSystem J).IsSortable c x ↔ cs.IsSortable (c.map Subtype.val) x.1 := by
  rw [(cs.parabolicSystem J).isSortable_iff, cs.isSortable_iff,
    mem_parabolic_parabolicSystem_iff cs J c x]
  refine and_congr_right fun _ ↦ ?_
  have hblk : ∀ b : ℕ,
      cs.sortableBlock (c.map Subtype.val) x.1 b =
        Subtype.val '' (cs.parabolicSystem J).sortableBlock c x b := fun b ↦ by
    ext t
    simp only [cs.mem_sortableBlock, (cs.parabolicSystem J).mem_sortableBlock,
      cs.parabolicSystem_firstSubwordPos J c x, Set.mem_image, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, ⟨⟨b', i⟩, hi, hpair⟩, ht⟩
      injection hpair with hb hij; subst hb; subst hij
      refine ⟨(c)[i], ⟨i, hi, rfl⟩, ?_⟩
      simpa [Fin.getElem_fin] using ht
    · rintro ⟨u, ⟨i, hi, hu⟩, htu⟩
      refine ⟨i.cast (by simp), ⟨(b, i), hi, rfl⟩, ?_⟩
      simpa [Fin.getElem_fin, ← hu] using htu
  refine ⟨fun hant b₁ b₂ hb ↦ ?_, fun hant b₁ b₂ hb ↦ ?_⟩
  · rw [hblk b₁, hblk b₂]; exact Set.image_mono (hant hb)
  · rw [← Set.image_subset_image_iff Subtype.val_injective, ← hblk b₁, ← hblk b₂]; exact hant hb

private lemma firstSubwordPos_cons_eq_map_of_mem_parabolic {s : B} {c' : List B}
    (hs_notMem : s ∉ c') {w : W} (hw : w ∈ cs.parabolic {i | i ∈ c'}) :
    cs.firstSubwordPos (s :: c') w = (cs.firstSubwordPos c' w).map (consPos s c') := by
  have hw_cons : w ∈ cs.parabolic {i | i ∈ s :: c'} :=
    cs.parabolic_mono (fun _ hi ↦ List.mem_cons_of_mem s hi) hw
  have hvalid : ∀ P : List (ℕ × Fin c'.length),
      cs.IsReducedSubwordPos (s :: c') w (P.map (consPos s c')) ↔ cs.IsReducedSubwordPos c' w P :=
    fun P ↦ by
      rw [cs.isReducedSubwordPos_iff, cs.isReducedSubwordPos_iff,
        isChain_map_iff (fun _ _ ↦ prodLex_consPos_iff s c'), List.length_map]
      have hmap : ((P.map (consPos s c')).map fun p ↦ (s :: c')[p.2]) =
          P.map fun p ↦ (c')[p.2] := by
        simp [consPos, List.map_map, Function.comp_def]
      rw [hmap]
  symm
  rw [cs.eq_firstSubwordPos_iff hw_cons]
  refine ⟨(hvalid _).mpr (cs.firstSubwordPos_isReducedSubwordPos hw), fun Q hQ hlt ↦ ?_⟩
  have hex_pre : ∀ q ∈ Q, ∃ p : ℕ × Fin c'.length, consPos s c' p = q := fun ⟨b, j⟩ hq ↦ by
    have hj0 : j ≠ ⟨0, by simp⟩ := fun hzero ↦ by
      have hw_eq : cs.wordProd (Q.map fun p ↦ (s :: c')[p.2]) ∈ cs.parabolic {i | i ∈ c'} :=
        (cs.isReducedSubwordPos_iff.mp hQ).2.2.symm ▸ hw
      have hmem_c' := mem_of_isReduced_of_wordProd_mem_parabolic cs hQ.isReduced_map hw_eq
        (List.mem_map_of_mem (f := fun p : ℕ × Fin (s :: c').length ↦ (s :: c')[p.2]) hq)
      rcases j with ⟨jv, hjlt⟩
      obtain rfl : jv = 0 := congrArg Fin.val hzero
      exact hs_notMem hmem_c'
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
    exact ⟨(b, i), rfl⟩
  obtain ⟨Q', rfl⟩ := exists_map_eq_of_forall_mem Q hex_pre
  exact cs.firstSubwordPos_min ((hvalid Q').mp hQ)
    ((listLex_map_iff (consPos_injective s c') (fun _ _ ↦ prodLex_consPos_iff s c')).mp hlt)

private lemma zero_notMem_firstSubwordPos_cons_of_not_isLeftDescent {s : B} {c' : List B}
    {w : W} (hs : ¬ cs.IsLeftDescent w s) :
    (0, (⟨0, by simp⟩ : Fin (s :: c').length)) ∉ cs.firstSubwordPos (s :: c') w := by
  intro hmem
  have hw : w ∈ cs.parabolic {i | i ∈ s :: c'} := by
    by_contra hnot
    simp [cs.firstSubwordPos_of_notMem_parabolic hnot] at hmem
  rcases hP : cs.firstSubwordPos (s :: c') w with _ | ⟨p, rest⟩
  · simp [hP] at hmem
  · have hchain := cs.firstSubwordPos_isChain (s :: c') w
    rw [hP] at hchain hmem
    have hpair := pairwise_of_isChain_prodLex hchain
    have hp0 : p = (0, ⟨0, by simp⟩) := by
      rcases List.mem_cons.mp hmem with hpeq | hrest
      · exact hpeq.symm
      · exfalso
        have hlt := (List.pairwise_cons.mp hpair).1 _ hrest
        rw [prodLex_iff_posCode_lt] at hlt
        simp [posCode] at hlt
    have hred := cs.isReduced_map_firstSubwordPos hw
    have hprod := cs.wordProd_map_firstSubwordPos hw
    rw [hP, hp0, List.map_cons] at hred hprod
    exact hs (hprod ▸ by simpa [Fin.getElem_fin] using hred.isLeftDescent_wordProd_cons)

/-- When `s :: c'` has no duplicates, `w` is `(s :: c')`-sortable, and `s` is not a left descent of
`w`, `cs.firstSubwordPos (s :: c') w` is obtained from `cs.firstSubwordPos c' w` by incrementing
all column indices. -/
theorem firstSubwordPos_cons_of_not_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {w : W} (hw : cs.IsSortable (s :: c') w) (hs : ¬ cs.IsLeftDescent w s) :
    cs.firstSubwordPos (s :: c') w =
      (cs.firstSubwordPos c' w).map fun p ↦ (p.1, p.2.succ) := by
  have hs_notMem : s ∉ c' := (List.nodup_cons.mp hc).1
  have hnot_b0 : s ∉ cs.sortableBlock (s :: c') w 0 := by
    have hiff := cs.getElem_mem_sortableBlock_iff_of_nodup hc w 0 ⟨0, by simp⟩
    simpa [Fin.getElem_fin] using
      mt hiff.mp (zero_notMem_firstSubwordPos_cons_of_not_isLeftDescent cs hs)
  have hnot_all : ∀ b : ℕ, s ∉ cs.sortableBlock (s :: c') w b := fun b hb ↦
    hnot_b0 (hw.antitone_sortableBlock (Nat.zero_le b) hb)
  have hw_c' : w ∈ cs.parabolic {i | i ∈ c'} := by
    rw [← cs.wordProd_map_firstSubwordPos hw.mem_parabolic]
    refine cs.wordProd_mem_parabolic fun t ht ↦ ?_
    obtain ⟨⟨b, j⟩, hbj, rfl⟩ := List.mem_map.mp ht
    have hmem_sc : (s :: c')[j] ∈ s :: c' := List.getElem_mem j.2
    rcases List.mem_cons.mp hmem_sc with heq | hmem'
    · exact absurd (cs.mem_sortableBlock.mpr ⟨j, hbj, heq⟩) (hnot_all b)
    · exact hmem'
  exact firstSubwordPos_cons_eq_map_of_mem_parabolic cs hs_notMem hw_c'

/-- Parabolic deletion recursion for `c`-sortable elements: when `(s :: c').Nodup` and `s` is not a
left descent of `w`, `w` is `(s :: c')`-sortable if and only if `w` is `c'`-sortable. -/
theorem isSortable_cons_iff_of_not_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {w : W} (hs : ¬ cs.IsLeftDescent w s) :
    cs.IsSortable (s :: c') w ↔ cs.IsSortable c' w := by
  have hs_notMem : s ∉ c' := (List.nodup_cons.mp hc).1
  have hblk_eq : ∀ (hw : w ∈ cs.parabolic {i | i ∈ c'}) (b : ℕ),
      cs.sortableBlock (s :: c') w b = cs.sortableBlock c' w b := fun hw b ↦ by
    ext t
    simp [cs.mem_sortableBlock,
      firstSubwordPos_cons_eq_map_of_mem_parabolic cs hs_notMem hw, consPos]
  refine ⟨fun hw ↦ ?_, fun hw' ↦ ?_⟩
  · have hpos := cs.firstSubwordPos_cons_of_not_isLeftDescent hc hw hs
    have hw_c' : w ∈ cs.parabolic {i | i ∈ c'} := by
      rw [← cs.wordProd_map_firstSubwordPos hw.mem_parabolic, hpos, List.map_map]
      refine cs.wordProd_mem_parabolic fun t ht ↦ ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp ht
      simp
    refine cs.isSortable_iff.mpr ⟨hw_c', fun b₁ b₂ hb ↦ ?_⟩
    rw [← hblk_eq hw_c' b₁, ← hblk_eq hw_c' b₂]
    exact hw.antitone_sortableBlock hb
  · have hw_cons : w ∈ cs.parabolic {i | i ∈ s :: c'} :=
      cs.parabolic_mono (fun _ hi ↦ List.mem_cons_of_mem s hi) hw'.mem_parabolic
    refine cs.isSortable_iff.mpr ⟨hw_cons, fun b₁ b₂ hb ↦ ?_⟩
    rw [hblk_eq hw'.mem_parabolic b₁, hblk_eq hw'.mem_parabolic b₂]
    exact hw'.antitone_sortableBlock hb

/-- Shift a position in `(c' ++ [s])^∞` forward by one step into `(s :: c')^∞ \ {(0, 0)}`, sending
`(b, j)` to `(b, j + 1)` for `j < c'.length` and `(b, c'.length)` to `(b + 1, 0)`. -/
def cyclicShiftPos (s : B) (c' : List B) (p : ℕ × Fin (c' ++ [s]).length) :
    ℕ × Fin (s :: c').length :=
  if h : p.2.1 < c'.length then
    (p.1, ⟨p.2.1 + 1, by simp; omega⟩)
  else
    (p.1 + 1, ⟨0, by simp⟩)

/-- Definitional unfolding of `CoxeterSystem.cyclicShiftPos`. -/
theorem cyclicShiftPos_def (s : B) (c' : List B) (p : ℕ × Fin (c' ++ [s]).length) :
    cyclicShiftPos s c' p = if h : p.2.1 < c'.length then (p.1, ⟨p.2.1 + 1, by simp; omega⟩)
      else (p.1 + 1, ⟨0, by simp⟩) := (rfl)

private lemma posCode_cyclicShiftPos (s : B) (c' : List B) (p : ℕ × Fin (c' ++ [s]).length) :
    posCode (cyclicShiftPos s c' p) = posCode p + 1 := by
  rcases p with ⟨b, ⟨j, hj⟩⟩; have hj' : j < c'.length + 1 := by simpa using hj
  by_cases h : j < c'.length
  · simp [cyclicShiftPos, h, posCode, add_assoc]
  · have hjeq : j = c'.length := by omega
    subst hjeq
    simp [cyclicShiftPos, posCode, Nat.add_mul]
    omega

private lemma cyclicShiftPos_injective (s : B) (c' : List B) :
    Function.Injective (cyclicShiftPos s c') := fun p q h ↦ by
  have hc := congrArg posCode h
  rw [posCode_cyclicShiftPos, posCode_cyclicShiftPos] at hc
  exact posCode_injective (Nat.add_right_cancel hc)

private lemma prodLex_cyclicShiftPos_iff (s : B) (c' : List B)
    {p q : ℕ × Fin (c' ++ [s]).length} :
    Prod.Lex (· < ·) (· < ·) (cyclicShiftPos s c' p) (cyclicShiftPos s c' q) ↔
      Prod.Lex (· < ·) (· < ·) p q := by
  rw [prodLex_iff_posCode_lt, prodLex_iff_posCode_lt, posCode_cyclicShiftPos,
    posCode_cyclicShiftPos]
  omega

private lemma exists_cyclicShiftPos_eq (s : B) (c' : List B)
    {q : ℕ × Fin (s :: c').length} (hq : q ≠ (0, ⟨0, by simp⟩)) :
    ∃ p : ℕ × Fin (c' ++ [s]).length, cyclicShiftPos s c' p = q := by
  rcases q with ⟨b, ⟨j, hj⟩⟩
  have hj' : j < c'.length + 1 := by simpa using hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hb : 0 < b := by
      by_contra hb0
      exact hq (by simp [Nat.eq_zero_of_not_pos hb0])
    refine ⟨(b - 1, ⟨c'.length, by simp⟩), posCode_injective ?_⟩
    rw [posCode_cyclicShiftPos]
    simp only [posCode, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    have hmul : (b - 1 + 1) * (c'.length + 1) = b * (c'.length + 1) := by congr 1; omega
    rw [← hmul, Nat.add_mul, one_mul]
    omega
  · refine ⟨(b, ⟨j - 1, by simp; omega⟩), posCode_injective ?_⟩
    rw [posCode_cyclicShiftPos]
    simp only [posCode, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega

/-- The letter of `s :: c'` at `cyclicShiftPos s c' p` agrees with the letter of `c' ++ [s]` at
`p`. -/
@[simp]
theorem getElem_cyclicShiftPos (s : B) (c' : List B) (p : ℕ × Fin (c' ++ [s]).length) :
    (s :: c')[((cyclicShiftPos s c' p).2 : ℕ)] = (c' ++ [s])[(p.2 : ℕ)] := by
  rcases p with ⟨b, ⟨j, hj⟩⟩; have hj' : j < c'.length + 1 := by simpa using hj
  by_cases h : j < c'.length
  · simp [cyclicShiftPos, h, List.getElem_append_left h]
  · have hjeq : j = c'.length := by omega
    subst hjeq
    simp [cyclicShiftPos]

private lemma parabolic_append_singleton_eq_cons (s : B) (c' : List B) :
    cs.parabolic {i | i ∈ c' ++ [s]} = cs.parabolic {i | i ∈ s :: c'} := by
  congr 1; ext i; simp [or_comm]

/-- When `w ∈ cs.parabolic {i | i ∈ s :: c'}` has `s` as a left descent,
`cs.firstSubwordPos (s :: c') w` starts with `(0, 0)` followed by the `cyclicShiftPos`-image of
`cs.firstSubwordPos (c' ++ [s]) (cs.simple s * w)`. -/
theorem firstSubwordPos_cons_of_isLeftDescent (s : B) (c' : List B) {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ s :: c'}) (hs : cs.IsLeftDescent w s) :
    cs.firstSubwordPos (s :: c') w =
      (0, ⟨0, by simp⟩) ::
        (cs.firstSubwordPos (c' ++ [s]) (cs.simple s * w)).map (cyclicShiftPos s c') := by
  have hsw_mem : cs.simple s * w ∈ cs.parabolic {i | i ∈ c' ++ [s]} := by
    rw [parabolic_append_singleton_eq_cons]
    exact mul_mem (cs.simple_mem_parabolic List.mem_cons_self) hw
  have hlen_w : cs.length (cs.simple s * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp hs
  have hvalid_cons : ∀ Q : List (ℕ × Fin (c' ++ [s]).length),
      cs.IsReducedSubwordPos (s :: c') w ((0, ⟨0, by simp⟩) :: Q.map (cyclicShiftPos s c')) ↔
        cs.IsReducedSubwordPos (c' ++ [s]) (cs.simple s * w) Q := fun Q ↦ by
    rw [cs.isReducedSubwordPos_iff, cs.isReducedSubwordPos_iff]
    have hchain_iff :
        ((0, ⟨0, by simp⟩) :: Q.map (cyclicShiftPos s c')).IsChain (Prod.Lex (· < ·) (· < ·)) ↔
          Q.IsChain (Prod.Lex (· < ·) (· < ·)) := by
      rcases Q with _ | ⟨q, Qrest⟩
      · simp
      · rw [List.map_cons, List.isChain_cons_cons, ← List.map_cons,
          isChain_map_iff (fun _ _ ↦ prodLex_cyclicShiftPos_iff s c'), and_iff_right]
        rw [prodLex_iff_posCode_lt, posCode_cyclicShiftPos]
        simp [posCode]
    have hlen_iff : ((0, ⟨0, by simp⟩) :: Q.map (cyclicShiftPos s c')).length = cs.length w ↔
        Q.length = cs.length (cs.simple s * w) := by
      rw [List.length_cons, List.length_map, ← hlen_w]
      omega
    have hprod_iff :
        cs.wordProd (((0, ⟨0, by simp⟩) :: Q.map (cyclicShiftPos s c')).map fun p ↦
          (s :: c')[p.2]) = w ↔
          cs.wordProd (Q.map fun q ↦ (c' ++ [s])[q.2]) = cs.simple s * w := by
      have hmap_eq : ((Q.map (cyclicShiftPos s c')).map fun p ↦ (s :: c')[p.2]) =
          Q.map fun q ↦ (c' ++ [s])[q.2] := by
        rw [List.map_map]
        exact List.map_congr_left fun q _ ↦ by simp
      rw [List.map_cons, hmap_eq, cs.wordProd_cons]
      have h0 : (s :: c')[(⟨0, by simp⟩ : Fin (s :: c').length)] = s := rfl
      rw [h0]
      exact ⟨fun h ↦ by rw [← h, cs.simple_mul_simple_cancel_left],
        fun h ↦ by rw [h, cs.simple_mul_simple_cancel_left]⟩
    rw [hchain_iff, hlen_iff, hprod_iff]
  symm
  rw [cs.eq_firstSubwordPos_iff hw]
  refine ⟨(hvalid_cons _).mpr (cs.firstSubwordPos_isReducedSubwordPos hsw_mem),
    fun P hP hlt ↦ ?_⟩
  rcases P with _ | ⟨p₀, Ptail⟩
  · have h0 := (cs.isReducedSubwordPos_iff.mp hP).2.1
    simp only [List.length_nil] at h0
    omega
  · cases hlt with
    | rel hrel =>
      rw [prodLex_iff_posCode_lt] at hrel
      simp [posCode] at hrel
    | cons htail =>
      have hpair := pairwise_of_isChain_prodLex (cs.isReducedSubwordPos_iff.mp hP).1
      have hne0 : ∀ q ∈ Ptail, q ≠ (0, ⟨0, by simp⟩) := fun q hq hq0 ↦ by
        have hlt0 := prodLex_iff_posCode_lt.mp ((List.pairwise_cons.mp hpair).1 q hq)
        rw [hq0] at hlt0
        exact Nat.lt_irrefl _ hlt0
      obtain ⟨Q', rfl⟩ := exists_map_eq_of_forall_mem Ptail
        fun q hq ↦ exists_cyclicShiftPos_eq s c' (hne0 q hq)
      exact cs.firstSubwordPos_min ((hvalid_cons Q').mp hP)
        ((listLex_map_iff (cyclicShiftPos_injective s c')
          (fun _ _ ↦ prodLex_cyclicShiftPos_iff s c')).mp htail)

private lemma mem_sortableBlock_cyclic_of_ne {s : B} {c' : List B} {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ s :: c'}) (hs : cs.IsLeftDescent w s)
    {t : B} (ht : t ≠ s) (b : ℕ) :
    t ∈ cs.sortableBlock (c' ++ [s]) (cs.simple s * w) b ↔
      t ∈ cs.sortableBlock (s :: c') w b := by
  rw [cs.mem_sortableBlock, cs.mem_sortableBlock,
    cs.firstSubwordPos_cons_of_isLeftDescent s c' hw hs]
  refine ⟨fun ⟨⟨j, hj⟩, hmem, heq⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hmem, heq⟩ ↦ ?_⟩
  · have hj_lt : j < c'.length := by
      have hj' : j < c'.length + 1 := by simpa using hj
      by_contra hge
      have hjeq : j = c'.length := by omega
      subst hjeq
      simp at heq
      exact ht heq.symm
    refine ⟨⟨j + 1, by simp; omega⟩, List.mem_cons_of_mem _ ?_, ?_⟩
    · have hshift : cyclicShiftPos s c' (b, ⟨j, hj⟩) = (b, ⟨j + 1, by simp; omega⟩) := by
        simp [cyclicShiftPos, hj_lt]
      exact hshift ▸ List.mem_map_of_mem hmem
    · simpa [Fin.getElem_fin, List.getElem_append_left hj_lt] using heq
  · have hj_pos : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp at heq; exact absurd heq.symm ht
      · exact hpos
    rcases List.mem_cons.mp hmem with h0 | hmap
    · injection h0 with _ hfin
      have : j = 0 := congrArg Fin.val hfin
      omega
    · obtain ⟨⟨b', ⟨i, hi⟩⟩, hi_mem, hshift⟩ := List.mem_map.mp hmap
      have hi_lt : i < c'.length := by
        by_contra hge
        simp [cyclicShiftPos, hge] at hshift
        omega
      simp only [cyclicShiftPos, hi_lt, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hshift
      rcases hshift with ⟨rfl, hij⟩
      refine ⟨⟨i, hi⟩, hi_mem, ?_⟩
      have hj_eq : j = i + 1 := hij.symm
      subst hj_eq
      simpa [Fin.getElem_fin, List.getElem_append_left hi_lt] using heq

private lemma mem_sortableBlock_cyclic_self {s : B} {c' : List B} (hc : (s :: c').Nodup) {w : W}
    (hw : w ∈ cs.parabolic {i | i ∈ s :: c'}) (hs : cs.IsLeftDescent w s) (b : ℕ) :
    s ∈ cs.sortableBlock (c' ++ [s]) (cs.simple s * w) b ↔
      s ∈ cs.sortableBlock (s :: c') w (b + 1) := by
  have hc_tilde := nodup_append_singleton_of_nodup_cons hc
  have h1 := cs.getElem_mem_sortableBlock_iff_of_nodup hc_tilde (cs.simple s * w) b
    ⟨c'.length, by simp⟩
  have h2 := cs.getElem_mem_sortableBlock_iff_of_nodup hc w (b + 1) ⟨0, by simp⟩
  have h1' : s ∈ cs.sortableBlock (c' ++ [s]) (cs.simple s * w) b ↔
      (b, (⟨c'.length, by simp⟩ : Fin (c' ++ [s]).length)) ∈
        cs.firstSubwordPos (c' ++ [s]) (cs.simple s * w) := by
    simpa [Fin.getElem_fin] using h1
  have h2' : s ∈ cs.sortableBlock (s :: c') w (b + 1) ↔
      (b + 1, (⟨0, by simp⟩ : Fin (s :: c').length)) ∈ cs.firstSubwordPos (s :: c') w := by
    simpa [Fin.getElem_fin] using h2
  rw [h1', h2', cs.firstSubwordPos_cons_of_isLeftDescent s c' hw hs, List.mem_cons]
  have hne : ((b + 1, (⟨0, by simp⟩ : Fin (s :: c').length)) = (0, ⟨0, by simp⟩)) ↔ False := by
    simp
  rw [hne, false_or]
  have hshift : cyclicShiftPos s c' (b, ⟨c'.length, by simp⟩) = (b + 1, ⟨0, by simp⟩) := by
    simp [cyclicShiftPos]
  rw [← hshift, List.mem_map_of_injective (cyclicShiftPos_injective s c')]

/-- Cyclic shift recursion for `c`-sortable elements: when `(s :: c').Nodup` and `s` is a left
descent of `w`, `w` is `(s :: c')`-sortable if and only if `cs.simple s * w` is
`(c' ++ [s])`-sortable. -/
theorem isSortable_cons_iff_of_isLeftDescent {s : B} {c' : List B} (hc : (s :: c').Nodup)
    {w : W} (hs : cs.IsLeftDescent w s) :
    cs.IsSortable (s :: c') w ↔ cs.IsSortable (c' ++ [s]) (cs.simple s * w) := by
  have hmem_iff : w ∈ cs.parabolic {i | i ∈ s :: c'} ↔
      cs.simple s * w ∈ cs.parabolic {i | i ∈ c' ++ [s]} := by
    rw [parabolic_append_singleton_eq_cons]
    exact ⟨fun hw ↦ mul_mem (cs.simple_mem_parabolic List.mem_cons_self) hw, fun hsw ↦ by
      simpa [cs.simple_mul_simple_cancel_left] using
        mul_mem (cs.simple_mem_parabolic List.mem_cons_self) hsw⟩
  rw [cs.isSortable_iff, cs.isSortable_iff, ← hmem_iff]
  refine and_congr_right fun hw ↦ ?_
  have hs0 : s ∈ cs.sortableBlock (s :: c') w 0 := by
    rw [cs.mem_sortableBlock, cs.firstSubwordPos_cons_of_isLeftDescent s c' hw hs]
    exact ⟨⟨0, by simp⟩, List.mem_cons_self, rfl⟩
  refine ⟨fun hant b₁ b₂ hb t ht ↦ ?_, fun hant ↦ antitone_nat_of_succ_le fun b t ht ↦ ?_⟩
  · by_cases hts : t = s
    · subst hts
      rw [mem_sortableBlock_cyclic_self cs hc hw hs] at ht ⊢
      exact hant (Nat.add_le_add_right hb 1) ht
    · rw [mem_sortableBlock_cyclic_of_ne cs hw hs hts] at ht ⊢
      exact hant hb ht
  · by_cases hts : t = s
    · subst hts
      rcases b with _ | b'
      · exact hs0
      · rw [← mem_sortableBlock_cyclic_self cs hc hw hs] at ht ⊢
        exact hant (Nat.le_succ b') ht
    · rw [← mem_sortableBlock_cyclic_of_ne cs hw hs hts] at ht ⊢
      exact hant (Nat.le_succ b) ht

end SortableRecursion

end CoxeterSystem
