module

public import PaperLib.GroupTheory.SmallCancellation.FreeProductContract

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Subdivision Pieces and Free-Product `C'(1/6)` Arc Bounds

Establishes the metric small-cancellation piece bound for block subdivisions of free-product
relators, used in the elimination of interior self-gluings and the free-product Lyndon–Schupp
theorem (`LyndonSchupp.lean`).

## Main declarations

* `Monoid.CoprodI.IsSubdivisionOf.invLetters`: formal inversion of a block subdivision of `r` is
  a block subdivision of `r⁻¹`.
* `Monoid.CoprodI.subdivision_rot_piece_data`: cyclic rotations of `R`-subdivisions evaluate to
  elements of `R` of word length `≤ min (wordLen r + 1) W.length` and decompose semi-reducedly at
  any reduced prefix of length `2..wordLen r`.
* `Monoid.CoprodI.subdivision_arc_lt_length`: under `SatisfiesSmallCanc 6 R`, any non-empty
  reduced arc `A` occurring as a prefix of cyclic rotations of two non-cancelling `R`-subdivisions
  `W₁, W₂` satisfies `6 * A.length < W₁.length`.
-/

@[expose] public section

namespace Monoid.CoprodI

open Group

section SubdivisionPieces

variable {I : Type*} {H : I → Type*} [∀ i, Group (H i)]

/-- Helper: every list of non-empty lists has length at most the length of its flattening. -/
private lemma length_le_length_flatten {α : Type*} :
    ∀ (bs : List (List α)), (∀ b ∈ bs, b ≠ []) → bs.length ≤ bs.flatten.length
  | [], _ => le_rfl
  | b :: bs, hbs => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    have hpos : 0 < b.length := List.length_pos_of_ne_nil (hbs b (by simp))
    have iht := length_le_length_flatten bs fun x hx ↦ hbs x (by simp [hx])
    omega

/-- Helper: locate index `p < blocks.flatten.length` inside a unique block `blocks[t]`. -/
private lemma locate_block_in_flatten {α : Type*} :
    ∀ (blocks : List (List α)) (p : ℕ) (hp : p < blocks.flatten.length),
      ∃ (t : ℕ) (ht : t < blocks.length) (q : ℕ) (hq : q < blocks[t].length),
        blocks.flatten.take p = (blocks.take t).flatten ++ blocks[t].take q ∧
        blocks.flatten[p]'hp = blocks[t][q] ∧
        blocks.flatten.drop p = blocks[t].drop q ++ (blocks.drop (t + 1)).flatten
  | [], _, hp => by simp at hp
  | b :: bs, p, hp => by
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases hlt : p < b.length
    · refine ⟨0, by simp, p, hlt, ?_, ?_, ?_⟩
      · simp [List.take_append_of_le_length (le_of_lt hlt)]
      · simp [List.getElem_append_left hlt]
      · simp [List.drop_append_of_le_length (le_of_lt hlt)]
    · obtain ⟨t, ht, q, hq, htake, hget, hdrop⟩ :=
        locate_block_in_flatten bs (p - b.length) (by omega)
      refine ⟨t + 1, by simp [ht], q, hq, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.take_append,
          List.take_of_length_le (show b.length ≤ p by omega),
          List.take_succ_cons, htake, List.append_assoc]
        rfl
      · simp only [List.flatten_cons, List.getElem_append_right (show b.length ≤ p by omega)]
        exact hget
      · simp only [List.flatten_cons, List.drop_append,
          List.drop_eq_nil_of_le (show b.length ≤ p by omega), List.nil_append,
          List.drop_succ_cons]
        exact hdrop

/-- `invLetters` distributes over `List.flatten` by reversing the block order. -/
private lemma invLetters_flatten :
    ∀ (bs : List (List (Letter H))),
      invLetters bs.flatten = (bs.reverse.map invLetters).flatten
  | [] => rfl
  | b :: t => by
    rw [List.flatten_cons, invLetters_append, invLetters_flatten t, List.reverse_cons,
      List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]

/-- Formal inversion of a subdivision of `r` is a subdivision of `r⁻¹`. -/
theorem IsSubdivisionOf.invLetters {W : List (Letter H)} {r : CoprodI H}
    (h : IsSubdivisionOf W r) : IsSubdivisionOf (Monoid.CoprodI.invLetters W) r⁻¹ := by
  rcases h with ⟨hcr, hlen, blocks, hblen, rfl, hblk⟩
  let blocks' := blocks.reverse.map Monoid.CoprodI.invLetters
  have hlen_inv : wordLen r⁻¹ = wordLen r := wordLen_inv r
  have hblen' : blocks'.length = wordLen r⁻¹ := by simp [blocks', hblen, hlen_inv]
  refine ⟨hcr.inv, hlen_inv.symm ▸ hlen, blocks', hblen', invLetters_flatten blocks, ?_⟩
  intro t ht
  have ht_r : t < wordLen r := hlen_inv ▸ ht
  let s := wordLen r - 1 - t
  have hs : s < wordLen r := by omega
  have hget_b : blocks'[t]'(hblen'.symm ▸ ht) =
      Monoid.CoprodI.invLetters (blocks[s]'(hblen.symm ▸ hs)) := by
    simp only [blocks', List.getElem_map, List.getElem_reverse, hblen]; rfl
  have hget_w : (toWord r⁻¹).toList[t]'ht =
      (⟨((toWord r).toList[s]'hs).1, ((toWord r).toList[s]'hs).2⁻¹⟩ : Σ i, H i) := by
    simp only [toWord_inv, Word.inv_toList, List.getElem_reverse, List.length_map,
      List.getElem_map, ← wordLen_def]; rfl
  rw [hget_b]
  refine ⟨fun h0 ↦ (hblk s hs).1 ?_, fun a ha ↦ ?_, ?_⟩
  · have hl := congrArg List.length h0
    rw [invLetters_length, List.length_nil] at hl
    exact List.eq_nil_of_length_eq_zero hl
  · have ha' : invLetter a ∈ blocks[s]'(hblen.symm ▸ hs) := by
      have hmem : invLetter a ∈ Monoid.CoprodI.invLetters
          (Monoid.CoprodI.invLetters (blocks[s]'(hblen.symm ▸ hs))) := by
        rw [invLetters_def]; exact List.mem_reverse.mpr (List.mem_map_of_mem ha)
      rwa [invLetters_invLetters] at hmem
    change a.1 = ((toWord r⁻¹).toList[t]'ht).1
    rw [hget_w]
    simpa using (hblk s hs).2.1 (invLetter a) ha'
  · change evalLetters (Monoid.CoprodI.invLetters (blocks[s]'(hblen.symm ▸ hs))) =
      of ((toWord r⁻¹).toList[t]'ht).2
    rw [hget_w, evalLetters_invLetters, (hblk s hs).2.2, ← map_inv]

/-- Cyclic rotation commutes with `invLetters`: `invLetters (rotList m W)` equals a cyclic rotation
of `invLetters W`. -/
private lemma invLetters_rotList (m : ℕ) (W : List (Letter H)) :
    invLetters (rotList m W) = rotList (W.length - m % W.length) (invLetters W) := by
  by_cases h0 : W.length = 0
  · have hnil : W = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp [rotList]
  · by_cases hr0 : m % W.length = 0
    · simp [rotList, hr0, invLetters_length]
    · set r := m % W.length with hr_def
      have hr : r < W.length := Nat.mod_lt m (Nat.pos_of_ne_zero h0)
      have hsplit : W = W.take r ++ W.drop r := (List.take_append_drop r W).symm
      have hinv_split : invLetters W = invLetters (W.drop r) ++ invLetters (W.take r) := by
        conv_lhs => rw [hsplit]
        rw [invLetters_append]
      have hlen_drop : (invLetters (W.drop r)).length = W.length - r := by
        rw [invLetters_length, List.length_drop]
      have hmod_eq : (W.length - r) % (invLetters W).length = W.length - r := by
        rw [invLetters_length]; exact Nat.mod_eq_of_lt (by omega)
      rw [rotList, ← hr_def, invLetters_append, rotList, hmod_eq, hinv_split,
        List.drop_left' hlen_drop, List.take_left' hlen_drop]

/-- Rotating a block decomposition `blocks` of a cyclically reduced relator `r ∈ R` by `t` blocks
yields a cyclically reduced relator `r' ∈ R` of the same word length with rotated blocks
`blocks.drop t ++ blocks.take t`. -/
private lemma block_rot_data {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    {r : CoprodI H} (hr : r ∈ R) (hcr : IsCyclicallyReduced r) (hlen2 : 2 ≤ wordLen r)
    (blocks : List (List (Letter H))) (hblen : blocks.length = wordLen r)
    (hblk : ∀ (s : ℕ) (hs : s < wordLen r),
      blocks[s]'(hblen.symm ▸ hs) ≠ [] ∧
      (∀ a ∈ blocks[s]'(hblen.symm ▸ hs),
        a.1 = ((toWord r).toList[s]'(by rw [← wordLen_def]; exact hs)).1) ∧
      evalLetters (blocks[s]'(hblen.symm ▸ hs)) =
        of ((toWord r).toList[s]'(by rw [← wordLen_def]; exact hs)).2)
    (t : ℕ) (ht : t < wordLen r) :
    ∃ (r' : CoprodI H) (C : List (List (Letter H))) (hC_len : C.length = wordLen r'),
      r' ∈ R ∧ C = blocks.drop t ++ blocks.take t ∧
      IsCyclicallyReduced r' ∧ wordLen r' = wordLen r ∧
      ∀ (s : ℕ) (hs : s < wordLen r'),
        C[s]'(by rw [hC_len]; exact hs) ≠ [] ∧
        (∀ a ∈ C[s]'(by rw [hC_len]; exact hs),
          a.1 = ((toWord r').toList[s]'(by rw [← wordLen_def]; exact hs)).1) ∧
        evalLetters (C[s]'(by rw [hC_len]; exact hs)) =
          of ((toWord r').toList[s]'(by rw [← wordLen_def]; exact hs)).2 := by
  classical
  set Lr := (toWord r).toList
  have hLr_len : Lr.length = wordLen r := rfl
  let Lr' := Lr.drop t ++ Lr.take t
  have hLr'_len : Lr'.length = wordLen r := by
    rw [List.length_append, List.length_drop, List.length_take, hLr_len]; omega
  have hLr'_rot : Lr' = rotList t Lr := by
    dsimp only [Lr', rotList]; rw [Nat.mod_eq_of_lt (hLr_len.symm ▸ ht)]
  have hne' : ∀ l ∈ Lr', l.2 ≠ 1 := fun l hl ↦ by
    rcases List.mem_append.mp hl with h | h
    · exact (toWord r).ne_one l (List.mem_of_mem_drop h)
    · exact (toWord r).ne_one l (List.mem_of_mem_take h)
  have hch' : Lr'.IsChain (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.isChain_iff_getElem]
    intro u hu
    have hu_rot : u + 1 < (rotList t Lr).length := by rwa [← hLr'_rot]
    have hu_r : u + 1 < Lr.length := by rwa [rotList_length] at hu_rot
    have hget_u : Lr'[u]'(by omega) = Lr[(t + u) % Lr.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [hLr'_rot]; exact rotList_getElem t Lr (by omega)
    have hget_u1 : Lr'[u + 1]'hu = Lr[(t + (u + 1)) % Lr.length]'(Nat.mod_lt _ (by omega)) := by
      simp only [hLr'_rot]; exact rotList_getElem t Lr hu_rot
    rw [hget_u, hget_u1]
    by_cases hwrap : (t + u) % Lr.length + 1 < Lr.length
    · have hmod2 : (t + (u + 1)) % Lr.length = (t + u) % Lr.length + 1 := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod (t + u) Lr.length 1, Nat.mod_eq_of_lt hwrap]
      simp only [hmod2]
      exact List.isChain_iff_getElem.mp (toWord r).chain_ne _ hwrap
    · have hlast : (t + u) % Lr.length = Lr.length - 1 := by
        have := Nat.mod_lt (t + u) (by omega : 0 < Lr.length); omega
      have hmod2 : (t + (u + 1)) % Lr.length = 0 := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod (t + u) Lr.length 1, hlast,
          show Lr.length - 1 + 1 = Lr.length by omega, Nat.mod_self]
      simp only [hlast, hmod2]
      have hcr_r := hcr.resolve_left (by omega)
      have h0_mem : Lr[0]'(by omega) ∈ Lr.head? := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
      have hl_mem : Lr[Lr.length - 1]'(by omega) ∈ Lr.getLast? := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
          List.getLast_eq_getElem]; rfl
      exact (hcr_r _ h0_mem _ hl_mem).symm
  let wd' : Word H := ⟨Lr', hne', hch'⟩
  let r' := wd'.prod
  have htoW' : toWord r' = wd' := toWord_prod wd'
  have hlen_r' : wordLen r' = wordLen r := by rw [wordLen_def, htoW']; exact hLr'_len
  have hcr' : IsCyclicallyReduced r' := by
    right; intro a ha b hb
    rw [htoW'] at ha hb
    change a ∈ Lr'.head? at ha; change b ∈ Lr'.getLast? at hb
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [Lr', List.drop_zero, List.take_zero, List.append_nil] at ha hb
      exact (hcr.resolve_left (by omega)) a ha b hb
    · have hd_ne : Lr.drop t ≠ [] := by
        intro hnil; have h0 := List.length_eq_zero_iff.mpr hnil
        rw [List.length_drop, hLr_len] at h0; omega
      have ht_ne : Lr.take t ≠ [] := by
        intro hnil; have h0 := List.length_eq_zero_iff.mpr hnil
        rw [List.length_take, hLr_len] at h0; omega
      rw [List.head?_append_of_ne_nil _ hd_ne] at ha
      rw [List.getLast?_append_of_ne_nil _ ht_ne] at hb
      have hch_td : (Lr.take t ++ Lr.drop t).IsChain (fun x y ↦ x.1 ≠ y.1) := by
        rw [List.take_append_drop]; exact (toWord r).chain_ne
      exact ((List.isChain_append.mp hch_td).2.2 b hb a ha).symm
  have hr'_mem : r' ∈ R := by
    let u := (Lr.take t |>.map fun l ↦ (of l.2 : CoprodI H)).prod
    have hr_split : r = u * (Lr.drop t |>.map fun l ↦ (of l.2 : CoprodI H)).prod := by
      have h1 : r = (Lr.map fun l ↦ (of l.2 : CoprodI H)).prod := (prod_toWord r).symm
      have h2 : Lr.map (fun l ↦ (of l.2 : CoprodI H)) =
          (Lr.take t).map (fun l ↦ (of l.2 : CoprodI H)) ++
            (Lr.drop t).map (fun l ↦ (of l.2 : CoprodI H)) := by
        rw [← List.map_append, List.take_append_drop]
      rw [h1, h2, List.prod_append]
    have hr'_conj : r' = u⁻¹ * r * u := by
      change (Lr'.map fun l ↦ (of l.2 : CoprodI H)).prod = _
      simp only [Lr', List.map_append, List.prod_append, hr_split, u]; group
    have hinv_inv : u⁻¹ * r * (u⁻¹)⁻¹ = r' := by rw [inv_inv, hr'_conj]
    rw [← hinv_inv]
    exact hsym.2.1 r hr u⁻¹ (hinv_inv ▸ hcr'.isWeaklyCyclicallyReduced)
  let C := blocks.drop t ++ blocks.take t
  have hC_len : C.length = wordLen r' := by
    rw [hlen_r', List.length_append, List.length_drop, List.length_take, hblen]; omega
  have hC_rot : C = rotList t blocks := by
    dsimp only [C, rotList]; rw [Nat.mod_eq_of_lt (hblen.symm ▸ ht)]
  refine ⟨r', C, hC_len, hr'_mem, rfl, hcr', hlen_r', fun s hs ↦ ?_⟩
  have hs_r : s < wordLen r := hlen_r' ▸ hs
  let idx := (t + s) % wordLen r
  have hidx : idx < wordLen r := Nat.mod_lt _ (by omega)
  have hget_b : C[s]'(by rw [hC_len]; exact hs) = blocks[idx]'(hblen.symm ▸ hidx) := by
    have hs_rot : s < (rotList t blocks).length := by rw [rotList_length, hblen]; exact hs_r
    have h1 : C[s]'(by rw [hC_len]; exact hs) = (rotList t blocks)[s]'hs_rot := by
      simp only [hC_rot]
    rw [h1, rotList_getElem t blocks hs_rot]
    congr 1; rw [hblen]
  have hget_w : (toWord r').toList[s]'(by rw [← wordLen_def]; exact hs) =
      Lr[idx]'(hLr_len.symm ▸ hidx) := by
    have hs_rot : s < (rotList t Lr).length := by rw [rotList_length, hLr_len]; exact hs_r
    have h1 : (toWord r').toList[s]'(by rw [← wordLen_def]; exact hs) =
        (rotList t Lr)[s]'hs_rot := by
      simp only [htoW', wd', hLr'_rot]
    rw [h1, rotList_getElem t Lr hs_rot]
    congr 1
  rw [hget_b, hget_w]
  exact hblk idx hidx

/-- Helper: given non-empty blocks `C_0, ..., C_{m-1}` in pairwise adjacent distinct factors with
non-identity evaluations, if a reduced prefix `A'` of length `1 ≤ A'.length ≤ m` satisfies
`C.flatten = A' ++ V'`, then `IsSemiReduced (evalLetters A') (evalLetters V')`. -/
private lemma semiReduced_of_reduced_prefix_blocks
    (C : List (List (Letter H)))
    (hC_ne : ∀ s (hs : s < C.length), C[s] ≠ [])
    (hC_fac : ∀ s (hs : s < C.length), ∃ i : I, ∀ a ∈ C[s], a.1 = i)
    (hC_adj : ∀ s (hs : s + 1 < C.length) (a : Letter H), a ∈ C[s] →
      ∀ b ∈ C[s + 1], a.1 ≠ b.1)
    (hC_ev_ne1 : ∀ s (hs : s < C.length), evalLetters C[s] ≠ 1)
    {A' V' : List (Letter H)} (hflat : C.flatten = A' ++ V')
    (hA'_red : IsReducedLetters A') (hA'_pos : 1 ≤ A'.length) (hA'_le : A'.length ≤ C.length) :
    IsSemiReduced (evalLetters A') (evalLetters V') := by
  let k := A'.length
  have hk_pos : 0 < k := hA'_pos
  have hk_le_C : k ≤ C.length := hA'_le
  have hprefix_1 : ∀ s : ℕ, (hs : s < k) →
      (∀ t (ht : t < s), (C[t]'(by omega)).length = 1) ∧
      (C.take s).flatten.length = s ∧
      A'[s]'hs = (C[s]'(by omega))[0]'(List.length_pos_of_ne_nil (hC_ne s (by omega))) := by
    intro s
    induction s with
    | zero =>
      intro hs
      refine ⟨fun _ ht ↦ by omega, by simp, ?_⟩
      have hC_cons : C = C[0]'(by omega) :: C.drop 1 := by
        simpa using List.drop_eq_getElem_cons (by omega : 0 < C.length)
      have h0_pos : 0 < (C[0]'(by omega)).length := List.length_pos_of_ne_nil (hC_ne 0 (by omega))
      have h1 : C.flatten[0]'(by rw [hflat, List.length_append]; omega) = A'[0]'hs := by
        simp only [hflat, List.getElem_append_left hs]
      have h2 : C.flatten[0]'(by rw [hflat, List.length_append]; omega) =
          (C[0]'(by omega))[0]'h0_pos := by
        have hfl : C.flatten = C[0]'(by omega) ++ (C.drop 1).flatten := by
          conv_lhs => rw [hC_cons, List.flatten_cons]
        simp only [hfl, List.getElem_append_left h0_pos]
      exact h1.symm.trans h2
    | succ s ih =>
      intro hs
      obtain ⟨hprev_len, htake_s, hAs⟩ := ih (by omega)
      have hs_pos : 0 < (C[s]'(by omega)).length := List.length_pos_of_ne_nil (hC_ne s (by omega))
      have hCs_len1 : (C[s]'(by omega)).length = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ (C[s]'(by omega)).length := by omega
        have hsplit_C : C.flatten =
            (C.take s).flatten ++ (C[s]'(by omega) ++ (C.drop (s + 1)).flatten) := by
          conv_lhs => rw [← List.take_append_drop s C,
            List.drop_eq_getElem_cons (by omega : s < C.length), List.flatten_append,
            List.flatten_cons]
        have hget_s1 : C.flatten[s + 1]'(by rw [hflat, List.length_append]; omega) = A'[s + 1]'hs :=
          by simp only [hflat, List.getElem_append_left hs]
        have hget_Cs1 : C.flatten[s + 1]'(by rw [hflat, List.length_append]; omega) =
            (C[s]'(by omega))[1]'(by omega) := by
          simp only [hsplit_C]
          rw [List.getElem_append_right (by rw [htake_s]; omega),
            List.getElem_append_left (by rw [htake_s]; omega)]
          congr 1; rw [htake_s]; omega
        obtain ⟨i_s, hi_s⟩ := hC_fac s (by omega)
        have hf0 : (A'[s]'(by omega)).1 = i_s := by
          rw [hAs]; exact hi_s _ (List.getElem_mem hs_pos)
        have hf1 : (A'[s + 1]'hs).1 = i_s := by
          rw [← hget_s1, hget_Cs1]; exact hi_s _ (List.getElem_mem (by omega))
        exact hA'_red s hs (hf0.trans hf1.symm)
      have htake_s1 : (C.take (s + 1)).flatten.length = s + 1 := by
        rw [List.take_succ_eq_append_getElem (by omega : s < C.length), List.flatten_append,
          List.length_append, htake_s, List.flatten_singleton, hCs_len1]
      refine ⟨fun t ht ↦ by
        by_cases hts : t < s
        · exact hprev_len t hts
        · have : t = s := by omega
          subst this; exact hCs_len1, htake_s1, ?_⟩
      have hsplit_C1 : C.flatten =
          (C.take (s + 1)).flatten ++ (C[s + 1]'(by omega) ++ (C.drop (s + 2)).flatten) := by
        conv_lhs => rw [← List.take_append_drop (s + 1) C,
          List.drop_eq_getElem_cons (by omega : s + 1 < C.length), List.flatten_append,
          List.flatten_cons]
      have hs1_pos : 0 < (C[s + 1]'(by omega)).length :=
        List.length_pos_of_ne_nil (hC_ne (s + 1) (by omega))
      have hget_A : C.flatten[s + 1]'(by rw [hflat, List.length_append]; omega) = A'[s + 1]'hs :=
        by simp only [hflat, List.getElem_append_left hs]
      have hget_C : C.flatten[s + 1]'(by rw [hflat, List.length_append]; omega) =
          (C[s + 1]'(by omega))[0]'hs1_pos := by
        simp only [hsplit_C1]
        rw [List.getElem_append_right (by rw [htake_s1]),
          List.getElem_append_left (by rw [htake_s1]; omega)]
        congr 1; rw [htake_s1, Nat.sub_self]
      exact hget_A.symm.trans hget_C
  obtain ⟨_, htake_km1, hlast_A⟩ := hprefix_1 (k - 1) (by omega)
  have hkm1_pos : 0 < (C[k - 1]'(by omega)).length :=
    List.length_pos_of_ne_nil (hC_ne (k - 1) (by omega))
  set b0 := (C[k - 1]'(by omega))[0]'hkm1_pos
  set b_rem := (C[k - 1]'(by omega)).drop 1
  have hcons_km1 : C[k - 1]'(by omega) = b0 :: b_rem := by
    simpa [b0, b_rem] using List.drop_eq_getElem_cons hkm1_pos
  have hflat_split : C.flatten =
      ((C.take (k - 1)).flatten ++ [b0]) ++ (b_rem ++ (C.drop k).flatten) := by
    conv_lhs => rw [← List.take_append_drop (k - 1) C,
      List.drop_eq_getElem_cons (by omega : k - 1 < C.length)]
    simp only [List.flatten_append, List.flatten_cons]
    conv_lhs => rw [hcons_km1]
    simp [List.append_assoc, show k - 1 + 1 = k by omega]
  have hlen_left : ((C.take (k - 1)).flatten ++ [b0]).length = A'.length := by
    rw [List.length_append, htake_km1, List.length_singleton]; omega
  have hV'_eq : V' = b_rem ++ (C.drop k).flatten := by
    have hdrop := congrArg (List.drop A'.length) (hflat.symm.trans hflat_split)
    rwa [List.drop_left, List.drop_left' hlen_left] at hdrop
  have hb_prod : evalLetter b0 * evalLetters b_rem = evalLetters (C[k - 1]'(by omega)) := by
    conv_rhs => rw [hcons_km1]
    rw [evalLetters_cons]
  have hblk_word : ∀ s (hs : s < C.length),
      ∃ l : Σ i, H i, l.2 ≠ 1 ∧ evalLetters C[s] = of l.2 ∧ ∀ a ∈ C[s], a.1 = l.1 := by
    intro s hs
    obtain ⟨i_s, hi_s⟩ := hC_fac s hs
    obtain ⟨g_s, hg_s⟩ := evalLetters_mem_factor hi_s
    have hg_ne : g_s ≠ 1 := fun h1 ↦ hC_ev_ne1 s hs (by rw [hg_s, h1, map_one])
    exact ⟨⟨i_s, g_s⟩, hg_ne, hg_s, hi_s⟩
  choose blkL hblkL_ne hblkL_ev hblkL_fac using hblk_word
  let tailList : List (Σ i, H i) :=
    (List.finRange (C.length - k)).map fun j ↦ blkL (k + j.1) (by omega)
  have htail_len : tailList.length = C.length - k := by simp [tailList]
  have htail_get : ∀ (r : ℕ) (hr : r < C.length - k),
      tailList[r]'(by rw [htail_len]; exact hr) = blkL (k + r) (by omega) := fun r hr ↦ by
    simp [tailList]
  have htail_ne1 : ∀ l ∈ tailList, l.2 ≠ 1 := by
    intro l hl; rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
    exact hblkL_ne (k + j.1) (by omega)
  have htail_ch : tailList.IsChain (fun x y ↦ x.1 ≠ y.1) := by
    rw [List.isChain_iff_getElem]
    intro r hr
    have hr' : r + 1 < C.length - k := by rwa [htail_len] at hr
    rw [htail_get r (by omega), htail_get (r + 1) hr']
    let s1 := k + r
    have hs1 : s1 + 1 < C.length := by omega
    have hp1 : 0 < (C[s1]'(by omega)).length := List.length_pos_of_ne_nil (hC_ne s1 (by omega))
    have hp2 : 0 < (C[s1 + 1]'hs1).length := List.length_pos_of_ne_nil (hC_ne (s1 + 1) hs1)
    have hf1 := hblkL_fac s1 (by omega) ((C[s1]'(by omega))[0]'hp1) (List.getElem_mem hp1)
    have hf2 := hblkL_fac (s1 + 1) hs1 ((C[s1 + 1]'hs1)[0]'hp2) (List.getElem_mem hp2)
    change (blkL s1 (by omega)).1 ≠ (blkL (s1 + 1) hs1).1
    rw [← hf1, ← hf2]
    exact hC_adj s1 hs1 _ (List.getElem_mem hp1) _ (List.getElem_mem hp2)
  have htail_prod : (tailList.map fun l ↦ (of l.2 : CoprodI H)).prod =
      evalLetters (C.drop k).flatten := by
    rw [evalLetters_flatten]
    congr 1
    apply List.ext_getElem
    · simp [htail_len]
    · intro r h1 _
      have hr : r < C.length - k := by simpa [htail_len] using h1
      simp only [List.getElem_map, List.getElem_drop]
      rw [htail_get r hr]
      exact (hblkL_ev (k + r) (by omega)).symm
  have htoW_A' : (toWord (evalLetters A')).toList = A'.map (fun a ↦ ⟨a.1, a.2.1⟩) :=
    toWord_evalLetters_of_isReduced hA'_red
  have hA'_last : ∀ a ∈ (toWord (evalLetters A')).toList.getLast?,
      a = ⟨b0.1, b0.2.1⟩ := by
    intro a ha
    rw [htoW_A', List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp; omega)),
      Option.mem_some_iff, List.getLast_eq_getElem] at ha
    simp only [List.length_map, List.getElem_map] at ha
    rw [← ha, hlast_A]
  have hne_fac_k : ∀ hlt_C : k < C.length, b0.1 ≠ (blkL k hlt_C).1 := fun hlt_C ↦ by
    have hp_k : 0 < (C[k]'hlt_C).length := List.length_pos_of_ne_nil (hC_ne k hlt_C)
    have hf_bk : ((C[k]'hlt_C)[0]'hp_k).1 = (blkL k hlt_C).1 :=
      hblkL_fac k hlt_C _ (List.getElem_mem hp_k)
    rw [← hf_bk]
    have hmem_k : (C[k]'hlt_C)[0]'hp_k ∈ C[k - 1 + 1]'(by omega) := by
      convert List.getElem_mem hp_k using 2; omega
    exact hC_adj (k - 1) (by omega) b0 (List.getElem_mem hkm1_pos) _ hmem_k
  by_cases hbrem_1 : evalLetters b_rem = 1
  · let wdV : Word H := ⟨tailList, htail_ne1, htail_ch⟩
    have hV_prod : evalLetters V' = wdV.prod := by
      rw [hV'_eq, evalLetters_append, hbrem_1, one_mul, ← htail_prod]; rfl
    have htoW_V : (toWord (evalLetters V')).toList = tailList := by
      rw [hV_prod, toWord_prod]
    intro a ha b hb heq
    have ha_eq := hA'_last a ha
    rw [htoW_V] at hb
    by_cases hlt_C : k < C.length
    · have hb_eq : b = blkL k hlt_C := by
        have hhead : tailList.head? = some (blkL k hlt_C) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [htail_len]; omega),
            htail_get 0 (by omega)]
          simp
        rw [hhead, Option.mem_some_iff] at hb; exact hb.symm
      rcases (of_mul_of_eq_one_iff (ha_eq ▸ b0.2.2) (hb_eq ▸ hblkL_ne k hlt_C)).mp heq with
        ⟨hij, _⟩
      rw [ha_eq, hb_eq] at hij
      exact hne_fac_k hlt_C hij
    · have hnil : tailList = [] := List.eq_nil_of_length_eq_zero (by rw [htail_len]; omega)
      rw [hnil] at hb; simp at hb
  · obtain ⟨i_km1, hi_km1⟩ := hC_fac (k - 1) (by omega)
    have hbrem_fac : ∀ x ∈ b_rem, x.1 = i_km1 :=
      fun x hx ↦ hi_km1 x (List.mem_of_mem_drop hx)
    obtain ⟨g_rem, hg_rem⟩ := evalLetters_mem_factor hbrem_fac
    have hg_rem_ne1 : g_rem ≠ 1 := fun h1 ↦ hbrem_1 (by rw [hg_rem, h1, map_one])
    have hb0_fac : b0.1 = i_km1 := hi_km1 b0 (List.getElem_mem hkm1_pos)
    have hch_V : ((⟨i_km1, g_rem⟩ : Σ i, H i) :: tailList).IsChain (fun x y ↦ x.1 ≠ y.1) := by
      refine htail_ch.cons fun y hy ↦ ?_
      by_cases hlt_C : k < C.length
      · have hy_eq : y = blkL k hlt_C := by
          have hhead : tailList.head? = some (blkL k hlt_C) := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [htail_len]; omega),
              htail_get 0 (by omega)]
            simp
          rw [hhead, Option.mem_some_iff] at hy; exact hy.symm
        change i_km1 ≠ y.1
        rw [hy_eq, ← hb0_fac]
        exact hne_fac_k hlt_C
      · have hnil : tailList = [] := List.eq_nil_of_length_eq_zero (by rw [htail_len]; omega)
        rw [hnil] at hy; simp at hy
    let wdV : Word H :=
      { toList := ⟨i_km1, g_rem⟩ :: tailList
        ne_one := fun l hl ↦ by
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hg_rem_ne1
          · exact htail_ne1 l hl
        chain_ne := hch_V }
    have hV_prod : evalLetters V' = wdV.prod := by
      rw [hV'_eq, evalLetters_append, hg_rem]
      simp [wdV, Word.prod, htail_prod]
    have htoW_V : (toWord (evalLetters V')).toList = ⟨i_km1, g_rem⟩ :: tailList := by
      rw [hV_prod, toWord_prod]
    intro a ha b hb heq
    have ha_eq := hA'_last a ha
    rw [htoW_V, List.head?_cons, Option.mem_some_iff] at hb
    subst ha_eq; subst hb
    have hev_prod : evalLetter b0 * evalLetters b_rem = 1 := by
      rw [evalLetter_def, hg_rem]; exact heq
    exact hC_ev_ne1 (k - 1) (by omega) (hb_prod.symm.trans hev_prod)

/-- **Cyclic Rotation Piece Data for `R`-Subdivisions**: for any `r ∈ R` (under `IsSymmetrized R`),
`hsub : IsSubdivisionOf W r`, rotation `k : ℕ`, and decomposition `rotList k W = A' ++ V'` with
`IsReducedLetters A'`, `2 ≤ A'.length`, and `A'.length ≤ wordLen r`:
1. `evalLetters (rotList k W) ∈ R`,
2. `wordLen (evalLetters (rotList k W)) ≤ min (wordLen r + 1) W.length`,
3. `IsSemiReduced (evalLetters A') (evalLetters V')`. -/
theorem subdivision_rot_piece_data {R : Set (CoprodI H)} (hsym : IsSymmetrized R)
    {W : List (Letter H)} {r : CoprodI H} (hr : r ∈ R) (hsub : IsSubdivisionOf W r)
    {k : ℕ} {A' V' : List (Letter H)} (hrot : rotList k W = A' ++ V')
    (hA'_red : IsReducedLetters A') (hA'_ge2 : 2 ≤ A'.length) (hA'_le : A'.length ≤ wordLen r) :
    evalLetters (rotList k W) ∈ R ∧
      wordLen (evalLetters (rotList k W)) ≤ min (wordLen r + 1) W.length ∧
      IsSemiReduced (evalLetters A') (evalLetters V') := by
  classical
  have hW_pos : 0 < W.length := by
    have := hsub.wordLen_le; have := hsub.2.1; omega
  set m := k % W.length
  have hm_lt : m < W.length := Nat.mod_lt k hW_pos
  have hrot_m : rotList k W = W.drop m ++ W.take m := rfl
  rcases hsub with ⟨hcr_r, hlen2_r, blocks, hblen, hW_eq, hblk⟩
  have hW_ge_r : wordLen r ≤ W.length := by
    rw [hW_eq, ← hblen]
    exact length_le_length_flatten blocks fun b hb ↦ by
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb
      exact (hblk s (hblen ▸ hs)).1
  obtain ⟨t, ht, q, hq, htake_m, _, hdrop_m⟩ :=
    locate_block_in_flatten blocks m (hW_eq ▸ hm_lt)
  have ht_r : t < wordLen r := hblen ▸ ht
  obtain ⟨r', C_base, hC_len, hr'_mem, hC_def, hcr', hlen_r', hC_blk⟩ :=
    block_rot_data hsym hr hcr_r hlen2_r blocks hblen hblk t ht_r
  have hC0_eq : C_base[0]'(by rw [hC_len, hlen_r']; omega) = blocks[t]'ht := by
    simp only [hC_def]
    rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
    simp
  have hrot_C : rotList k W =
      (blocks[t].drop q) ++ (C_base.drop 1).flatten ++ (blocks[t].take q) := by
    have hdrop1 : (C_base.drop 1).flatten =
        (blocks.drop (t + 1)).flatten ++ (blocks.take t).flatten := by
      have hdt : blocks.drop t = blocks[t] :: blocks.drop (t + 1) :=
        List.drop_eq_getElem_cons ht
      have hC_cons : C_base = blocks[t] :: (blocks.drop (t + 1) ++ blocks.take t) := by
        simp only [hC_def, hdt, List.cons_append]
      rw [hC_cons, List.drop_succ_cons, List.drop_zero, List.flatten_append]
    rw [hrot_m, hdrop1]
    have h1 : W.drop m = blocks[t].drop q ++ (blocks.drop (t + 1)).flatten := by
      have hd := hdrop_m; rwa [← hW_eq] at hd
    have h2 : W.take m = (blocks.take t).flatten ++ blocks[t].take q := by
      have htk := htake_m; rwa [← hW_eq] at htk
    rw [h1, h2]; simp [List.append_assoc]
  set P := blocks[t].take q
  set S := blocks[t].drop q
  have hS_ne : S ≠ [] := fun hnil ↦ by
    have hle : blocks[t].length ≤ q := List.drop_eq_nil_iff.mp hnil
    omega
  have h0_lt : 0 < wordLen r' := by rw [hlen_r']; omega
  have h0_lt_w : 0 < (toWord r').toList.length := by rw [← wordLen_def]; exact h0_lt
  let i₀ := ((toWord r').toList[0]'h0_lt_w).1
  let g₀ := ((toWord r').toList[0]'h0_lt_w).2
  have hbt_fac : ∀ a ∈ blocks[t], a.1 = i₀ := by
    have h0 := (hC_blk 0 h0_lt).2.1
    rwa [hC0_eq] at h0
  have hPS_ev : evalLetters P * evalLetters S = of g₀ := by
    have h0 := (hC_blk 0 h0_lt).2.2
    rw [hC0_eq] at h0
    rw [← evalLetters_append, List.take_append_drop]
    exact h0
  by_cases hP_ev1 : evalLetters P = 1
  · let C₁ : List (List (Letter H)) := S :: C_base.drop 1
    have hC₁_len : C₁.length = wordLen r' := by
      simp only [C₁, List.length_cons, List.length_drop, hC_len]; omega
    have hC₁_get : ∀ (s : ℕ) (hs : s < C₁.length),
        (s = 0 ∧ C₁[s] = S) ∨
        (∃ _ : 0 < s, C₁[s] = C_base[s]'(by rw [hC_len, ← hC₁_len]; exact hs)) := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨hpos, ?_⟩
        rcases s with _ | s'
        · omega
        · simp [C₁]
    have hC₁_ne : ∀ s (hs : s < C₁.length), C₁[s] ≠ [] := fun s hs ↦ by
      rcases hC₁_get s hs with ⟨_, h0⟩ | ⟨_, hs_eq⟩
      · rw [h0]; exact hS_ne
      · rw [hs_eq]; exact (hC_blk s (hC₁_len ▸ hs)).1
    have hS_ev : evalLetters S = of g₀ := by
      rw [hP_ev1, one_mul] at hPS_ev; exact hPS_ev
    have hC₁_ev : ∀ s (hs : s < C₁.length),
        evalLetters C₁[s] =
          of ((toWord r').toList[s]'(by rw [← wordLen_def, ← hC₁_len]; exact hs)).2 := by
      intro s hs
      rcases hC₁_get s hs with ⟨rfl, h0⟩ | ⟨_, hs_eq⟩
      · rw [h0]; exact hS_ev
      · rw [hs_eq]; exact (hC_blk s (hC₁_len ▸ hs)).2.2
    have hC₁_fac_r' : ∀ s (hs : s < C₁.length) (a : Letter H), a ∈ C₁[s] →
        a.1 = ((toWord r').toList[s]'(by rw [← wordLen_def, ← hC₁_len]; exact hs)).1 := by
      intro s hs a ha
      rcases hC₁_get s hs with ⟨rfl, h0⟩ | ⟨_, hs_eq⟩
      · rw [h0] at ha; exact hbt_fac a (List.mem_of_mem_drop ha)
      · rw [hs_eq] at ha; exact (hC_blk s (hC₁_len ▸ hs)).2.1 a ha
    have hC₁_fac : ∀ s (hs : s < C₁.length), ∃ i : I, ∀ a ∈ C₁[s], a.1 = i :=
      fun s hs ↦ ⟨_, hC₁_fac_r' s hs⟩
    have hC₁_adj : ∀ s (hs : s + 1 < C₁.length) (a : Letter H), a ∈ C₁[s] →
        ∀ b ∈ C₁[s + 1], a.1 ≠ b.1 := fun s hs a ha b hb ↦ by
      rw [hC₁_fac_r' s (by omega) a ha, hC₁_fac_r' (s + 1) hs b hb]
      exact List.isChain_iff_getElem.mp (toWord r').chain_ne s
        (by rw [← wordLen_def, ← hC₁_len]; exact hs)
    have hC₁_ev_ne1 : ∀ s (hs : s < C₁.length), evalLetters C₁[s] ≠ 1 := fun s hs h1 ↦ by
      rw [hC₁_ev s hs] at h1
      exact (toWord r').ne_one _
        (List.getElem_mem (by rw [← wordLen_def, ← hC₁_len]; exact hs))
        (of_injective _ (by simpa using h1))
    have hC₁_len_ge : C₁.length ≤ C₁.flatten.length :=
      length_le_length_flatten C₁ fun b hb ↦ by
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb; exact hC₁_ne s hs
    have hA'_le_C₁ : A'.length ≤ C₁.flatten.length := by
      calc A'.length ≤ wordLen r := hA'_le
        _ = C₁.length := by rw [hC₁_len, hlen_r']
        _ ≤ C₁.flatten.length := hC₁_len_ge
    have hrot_C₁P : rotList k W = C₁.flatten ++ P := by
      simpa [C₁, List.append_assoc] using hrot_C
    have hA'_eq_take : A' = C₁.flatten.take A'.length := by
      have htk := congrArg (List.take A'.length) (hrot.symm.trans hrot_C₁P)
      rwa [List.take_left, List.take_append_of_le_length hA'_le_C₁] at htk
    set V_mid := C₁.flatten.drop A'.length
    have hC₁_split : C₁.flatten = A' ++ V_mid := by
      conv_lhs => rw [← List.take_append_drop A'.length C₁.flatten, ← hA'_eq_take]
    have hV'_split : V' = V_mid ++ P := by
      have hdr := congrArg (List.drop A'.length) (hrot.symm.trans hrot_C₁P)
      rwa [List.drop_left, List.drop_append_of_le_length hA'_le_C₁] at hdr
    have hev_C₁ : evalLetters C₁.flatten = r' := by
      rw [evalLetters_flatten]
      have hmap : C₁.map evalLetters =
          (toWord r').toList.map (fun l ↦ (of l.2 : CoprodI H)) := by
        apply List.ext_getElem
        · rw [List.length_map, List.length_map, hC₁_len, wordLen_def]
        · intro s h1 _; simp only [List.getElem_map]
          exact hC₁_ev s (by simpa using h1)
      rw [hmap, ← Word.prod, prod_toWord]
    have hev_rot : evalLetters (rotList k W) = r' := by
      rw [hrot_C₁P, evalLetters_append, hev_C₁, hP_ev1, mul_one]
    have hev_V' : evalLetters V' = evalLetters V_mid := by
      rw [hV'_split, evalLetters_append, hP_ev1, mul_one]
    refine ⟨hev_rot ▸ hr'_mem, ?_, ?_⟩
    · rw [hev_rot, hlen_r']
      exact le_min (Nat.le_succ _) hW_ge_r
    · rw [hev_V']
      exact semiReduced_of_reduced_prefix_blocks C₁ hC₁_ne hC₁_fac hC₁_adj hC₁_ev_ne1 hC₁_split
        hA'_red (by omega) (by rw [hC₁_len, hlen_r']; exact hA'_le)
  · have hP_ne : P ≠ [] := fun hnil ↦ hP_ev1 (by simp [hnil])
    have hS_len1 : S.length = 1 := by
      by_contra hne1
      have hS_ge2 : 2 ≤ S.length := by
        have := List.length_pos_of_ne_nil hS_ne; omega
      have hS_pos : 0 < S.length := by omega
      have hA_pos : 0 < A'.length := by omega
      have h0_eq : A'[0]'hA_pos = S[0]'hS_pos := by
        have h := congrArg (fun L ↦ L[0]?) (hrot.symm.trans hrot_C)
        rw [List.getElem?_append_left hA_pos, List.append_assoc,
          List.getElem?_append_left hS_pos, List.getElem?_eq_getElem hA_pos,
          List.getElem?_eq_getElem hS_pos] at h
        exact Option.some.inj h
      have h1_eq : A'[1]'hA'_ge2 = S[1]'hS_ge2 := by
        have h := congrArg (fun L ↦ L[1]?) (hrot.symm.trans hrot_C)
        rw [List.getElem?_append_left hA'_ge2, List.append_assoc,
          List.getElem?_append_left hS_ge2, List.getElem?_eq_getElem hA'_ge2,
          List.getElem?_eq_getElem hS_ge2] at h
        exact Option.some.inj h
      have hf0 : (A'[0]'hA_pos).1 = i₀ := by
        rw [h0_eq]; exact hbt_fac _ (List.mem_of_mem_drop (List.getElem_mem hS_pos))
      have hf1 : (A'[1]'hA'_ge2).1 = i₀ := by
        rw [h1_eq]; exact hbt_fac _ (List.mem_of_mem_drop (List.getElem_mem hS_ge2))
      exact hA'_red 0 hA'_ge2 (hf0.trans hf1.symm)
    have hS_ev_ne1 : evalLetters S ≠ 1 := by
      rcases hS_cons : S with _ | ⟨s₀, _ | _⟩
      · simp [hS_cons] at hS_len1
      · rw [evalLetters_singleton]; exact evalLetter_ne_one s₀
      · simp [hS_cons] at hS_len1
    obtain ⟨c_p, hc_p⟩ := evalLetters_mem_factor (i := i₀)
      (fun a ha ↦ hbt_fac a (List.mem_of_mem_take ha))
    have hc_p_ne1 : c_p ≠ 1 := fun h1 ↦ hP_ev1 (by rw [hc_p, h1, map_one])
    have hS_ev_of : evalLetters S = of (c_p⁻¹ * g₀) := by
      have hmul : (of c_p : CoprodI H) * evalLetters S = of g₀ := by
        rw [← hc_p]; exact hPS_ev
      rw [map_mul, map_inv]
      exact eq_inv_mul_of_mul_eq hmul
    have hc_inv_g0_ne1 : c_p⁻¹ * g₀ ≠ 1 := fun h1 ↦ hS_ev_ne1 (by rw [hS_ev_of, h1, map_one])
    have hLr'_cons : (toWord r').toList = ⟨i₀, g₀⟩ :: ((toWord r').toList.drop 1) := by
      simpa [i₀, g₀] using List.drop_eq_getElem_cons h0_lt_w
    have htail_r'_ne : (toWord r').toList.drop 1 ≠ [] := by
      intro hnil
      have hle1 : (toWord r').toList.length ≤ 1 := List.drop_eq_nil_iff.mp hnil
      have : 2 ≤ (toWord r').toList.length := by rw [← wordLen_def, hlen_r']; exact hlen2_r
      omega
    have hconj_data := toWord_conj_of_same_factor hcr' hLr'_cons htail_r'_ne
      (inv_ne_one.mpr hc_p_ne1) hc_inv_g0_ne1
    let w_rot := of c_p⁻¹ * r' * (of c_p⁻¹)⁻¹
    let C₂ : List (List (Letter H)) := (S :: C_base.drop 1) ++ [P]
    have hrot_C₂ : rotList k W = C₂.flatten := by
      simpa [C₂, List.append_assoc] using hrot_C
    have hev_rot_eq : evalLetters (rotList k W) = w_rot := by
      have hr'_split : r' = of g₀ * ((C_base.drop 1).map evalLetters).prod := by
        have hev_C : evalLetters C_base.flatten = r' := by
          rw [evalLetters_flatten]
          have hmap : C_base.map evalLetters =
              (toWord r').toList.map (fun l ↦ (of l.2 : CoprodI H)) := by
            apply List.ext_getElem
            · rw [List.length_map, List.length_map, hC_len, wordLen_def]
            · intro s h1 _; simp only [List.getElem_map]
              have hs_r' : s < wordLen r' := by rw [← hC_len]; simpa using h1
              exact (hC_blk s hs_r').2.2
          rw [hmap, ← Word.prod, prod_toWord]
        have hC_cons : C_base = C_base[0]'(by rw [hC_len]; exact h0_lt) :: C_base.drop 1 := by
          simpa using List.drop_eq_getElem_cons (by rw [hC_len]; exact h0_lt : 0 < C_base.length)
        have h0_ev : evalLetters (C_base[0]'(by rw [hC_len]; exact h0_lt)) = of g₀ :=
          (hC_blk 0 h0_lt).2.2
        calc r' = evalLetters C_base.flatten := hev_C.symm
          _ = evalLetters (C_base[0]'(by rw [hC_len]; exact h0_lt) ++ (C_base.drop 1).flatten) := by
              conv_lhs => rw [hC_cons, List.flatten_cons]
          _ = of g₀ * ((C_base.drop 1).map evalLetters).prod := by
              rw [evalLetters_append, h0_ev, evalLetters_flatten]
      have hP_ev : evalLetters P = of c_p := hc_p
      rw [hrot_C₂, evalLetters_flatten]
      simp only [C₂, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one, hS_ev_of, hP_ev, w_rot, hr'_split, map_mul,
        map_inv]
      group
    have hw_rot_mem : w_rot ∈ R := hsym.2.1 r' hr'_mem (of c_p⁻¹) hconj_data.2
    have hw_rot_len : wordLen w_rot = wordLen r + 1 := by
      rw [wordLen_def, hconj_data.1, List.length_cons, List.length_append, List.length_drop,
        List.length_singleton, ← wordLen_def, hlen_r']
      omega
    have hlen_left : (S :: C_base.drop 1).length = wordLen r := by
      rw [List.length_cons, List.length_drop, hC_len, hlen_r']; omega
    have hC₂_len_r : C₂.length = wordLen r + 1 := by
      change ((S :: C_base.drop 1) ++ [P]).length = wordLen r + 1
      rw [List.length_append, hlen_left, List.length_singleton]
    have hW_len_ge : wordLen r + 1 ≤ W.length := by
      have hge : C₂.length ≤ C₂.flatten.length := length_le_length_flatten C₂ fun b hb ↦ by
        simp only [C₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with (rfl | hb) | rfl
        · exact hS_ne
        · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hb)
          exact (hC_blk s (hC_len ▸ hs)).1
        · exact hP_ne
      have hflat_len : C₂.flatten.length = W.length := by rw [← hrot_C₂, rotList_length]
      omega
    have hC₂_len : C₂.length = wordLen w_rot := by rw [hw_rot_len, hC₂_len_r]
    have hw_list : (toWord w_rot).toList =
        ⟨i₀, c_p⁻¹ * g₀⟩ :: ((toWord r').toList.drop 1 ++ [⟨i₀, (c_p⁻¹)⁻¹⟩]) := hconj_data.1
    have hC₂_get_w : ∀ (s : ℕ) (hs : s < C₂.length),
        C₂[s] ≠ [] ∧
        (∀ a ∈ C₂[s],
          a.1 = ((toWord w_rot).toList[s]'(by rw [← wordLen_def, ← hC₂_len]; exact hs)).1) ∧
        evalLetters C₂[s] =
          of ((toWord w_rot).toList[s]'(by rw [← wordLen_def, ← hC₂_len]; exact hs)).2 := by
      intro s hs
      have hs_lim : s < wordLen r + 1 := by rwa [hC₂_len_r] at hs
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · have hC0 : C₂[0] = S := rfl
        have hw0 : (toWord w_rot).toList[0]'(by rw [← wordLen_def, ← hC₂_len]; exact hs) =
            ⟨i₀, c_p⁻¹ * g₀⟩ := by
          have h := congrArg (fun L ↦ L[0]?) hw_list
          rw [List.getElem?_eq_getElem (by rw [← wordLen_def, ← hC₂_len]; exact hs)] at h
          exact Option.some.inj h
        rw [hC0, hw0]
        exact ⟨hS_ne, fun a ha ↦ hbt_fac a (List.mem_of_mem_drop ha), hS_ev_of⟩
      · by_cases hs_lt : s < wordLen r
        · have hs_in : s < (S :: C_base.drop 1).length := by rw [hlen_left]; exact hs_lt
          have hCs : C₂[s] = C_base[s]'(by rw [hC_len, hlen_r']; exact hs_lt) := by
            simp only [C₂, List.getElem_append_left hs_in]
            rcases s with _ | s'
            · omega
            · simp
          have hws : (toWord w_rot).toList[s]'(by rw [← wordLen_def, ← hC₂_len]; exact hs) =
              (toWord r').toList[s]'(by rw [← wordLen_def, hlen_r']; exact hs_lt) := by
            rcases s with _ | s'
            · omega
            · have hs'_lt : s' < ((toWord r').toList.drop 1).length := by
                rw [List.length_drop, ← wordLen_def, hlen_r']; omega
              have h := congrArg (fun L ↦ L[s' + 1]?) hw_list
              rw [List.getElem?_eq_getElem (by rw [← wordLen_def, ← hC₂_len]; exact hs),
                List.getElem?_cons_succ, List.getElem?_append_left hs'_lt,
                List.getElem?_eq_getElem hs'_lt, List.getElem_drop] at h
              simpa [Nat.add_comm 1 s'] using Option.some.inj h
          rw [hCs, hws]
          exact hC_blk s (hlen_r'.symm ▸ hs_lt)
        · have hs_eq : s = wordLen r := by omega
          have hCs : C₂[s] = P := by
            have h1 : C₂[s]? = some C₂[s] := List.getElem?_eq_getElem hs
            have h2 : C₂[s]? = some P := by
              change ((S :: C_base.drop 1) ++ [P])[s]? = some P
              rw [List.getElem?_append_right (by rw [hlen_left]; omega), hlen_left, hs_eq,
                Nat.sub_self]
              rfl
            exact Option.some.inj (h1.symm.trans h2)
          have hws : (toWord w_rot).toList[s]'(by rw [← wordLen_def, ← hC₂_len]; exact hs) =
              ⟨i₀, (c_p⁻¹)⁻¹⟩ := by
            have h := congrArg (fun L ↦ L[s]?) hw_list
            rw [List.getElem?_eq_getElem (by rw [← wordLen_def, ← hC₂_len]; exact hs)] at h
            rcases s with _ | s'
            · omega
            · have hs'_eq : ((toWord r').toList.drop 1).length = s' := by
                rw [List.length_drop, ← wordLen_def, hlen_r']; omega
              rw [List.getElem?_cons_succ,
                List.getElem?_append_right (le_of_eq hs'_eq)] at h
              simp only [hs'_eq, Nat.sub_self] at h
              exact Option.some.inj h
          rw [hCs, hws]
          refine ⟨hP_ne, fun a ha ↦ hbt_fac a (List.mem_of_mem_take ha), ?_⟩
          rw [inv_inv]; exact hc_p
    have hC₂_ne : ∀ s (hs : s < C₂.length), C₂[s] ≠ [] := fun s hs ↦ (hC₂_get_w s hs).1
    have hC₂_fac : ∀ s (hs : s < C₂.length), ∃ i : I, ∀ a ∈ C₂[s], a.1 = i :=
      fun s hs ↦ ⟨_, (hC₂_get_w s hs).2.1⟩
    have hC₂_adj : ∀ s (hs : s + 1 < C₂.length) (a : Letter H), a ∈ C₂[s] →
        ∀ b ∈ C₂[s + 1], a.1 ≠ b.1 := fun s hs a ha b hb ↦ by
      rw [(hC₂_get_w s (by omega)).2.1 a ha, (hC₂_get_w (s + 1) hs).2.1 b hb]
      exact List.isChain_iff_getElem.mp (toWord w_rot).chain_ne s
        (by rw [← wordLen_def, ← hC₂_len]; exact hs)
    have hC₂_ev_ne1 : ∀ s (hs : s < C₂.length), evalLetters C₂[s] ≠ 1 := fun s hs h1 ↦ by
      rw [(hC₂_get_w s hs).2.2] at h1
      exact (toWord w_rot).ne_one _
        (List.getElem_mem (by rw [← wordLen_def, ← hC₂_len]; exact hs))
        (of_injective _ (by simpa using h1))
    refine ⟨hev_rot_eq ▸ hw_rot_mem, ?_, ?_⟩
    · rw [hev_rot_eq, hw_rot_len]
      exact le_min le_rfl hW_len_ge
    · exact semiReduced_of_reduced_prefix_blocks C₂ hC₂_ne hC₂_fac hC₂_adj hC₂_ev_ne1
        (hrot_C₂.symm.trans hrot) hA'_red (by omega) (by rw [hC₂_len_r]; omega)

/-- **Subdivision Piece Bound**: under `SatisfiesSmallCanc 6 R`, if a non-empty reduced arc `A`
occurs as `A <+: rotList k₁ W₁` and `invLetters A <+: rotList k₂ W₂` for subdivisions `W₁, W₂` of
`r₁, r₂ ∈ R` with `evalLetters (rotList k₁ W₁) ≠ (evalLetters (rotList (k₂ + A.length) W₂))⁻¹`,
then `6 * A.length < W₁.length`. -/
theorem subdivision_arc_lt_length {R : Set (CoprodI H)} (hsc : SatisfiesSmallCanc 6 R)
    {W₁ W₂ : List (Letter H)} {r₁ r₂ : CoprodI H}
    (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hsub₁ : IsSubdivisionOf W₁ r₁) (hsub₂ : IsSubdivisionOf W₂ r₂)
    {k₁ k₂ : ℕ} {A : List (Letter H)}
    (hA_pos : 1 ≤ A.length) (hA_red : IsReducedLetters A)
    (hpre₁ : A <+: rotList k₁ W₁) (hpre₂ : invLetters A <+: rotList k₂ W₂)
    (hno_cancel : evalLetters (rotList k₁ W₁) ≠ (evalLetters (rotList (k₂ + A.length) W₂))⁻¹) :
    6 * A.length < W₁.length := by
  have hsym := hsc.1
  have hr₁_gt6 : 6 < wordLen r₁ := hsc.2.1 r₁ hr₁
  have hr₂_gt6 : 6 < wordLen r₂ := hsc.2.1 r₂ hr₂
  by_cases hA1 : A.length = 1
  · rw [hA1, Nat.mul_one]
    exact lt_of_lt_of_le hr₁_gt6 hsub₁.wordLen_le
  · have hA_ge2 : 2 ≤ A.length := by omega
    let m := min A.length (min (wordLen r₁) (wordLen r₂))
    have hm_ge2 : 2 ≤ m := le_min hA_ge2 (le_min (by omega) (by omega))
    have hm_le_A : m ≤ A.length := min_le_left _ _
    have hm_le_r1 : m ≤ wordLen r₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hm_le_r2 : m ≤ wordLen r₂ := (min_le_right _ _).trans (min_le_right _ _)
    let A' := A.take m
    have hA'_len : A'.length = m := List.length_take_of_le hm_le_A
    have hA'_red : IsReducedLetters A' := fun i hi ↦ by
      have hi_A : i + 1 < A.length := by rw [hA'_len] at hi; omega
      simp only [A', List.getElem_take]
      exact hA_red i hi_A
    have hA'_wlen : wordLen (evalLetters A') = m := by
      rw [wordLen_evalLetters_of_isReduced hA'_red, hA'_len]
    rcases hpre₁ with ⟨U₁, hU₁⟩
    rcases hpre₂ with ⟨U₂, hU₂⟩
    have hrot₁_A' : rotList k₁ W₁ = A' ++ (A.drop m ++ U₁) := by
      rw [← hU₁, ← List.append_assoc, List.take_append_drop]
    have hrot2_shift : rotList (k₂ + A.length) W₂ = U₂ ++ invLetters A := by
      rw [← rotList_rotList A.length k₂ W₂, ← hU₂]
      by_cases hfull : U₂ = []
      · subst hfull
        rw [List.append_nil, List.nil_append, rotList, invLetters_length, Nat.mod_self,
          List.drop_zero, List.take_zero, List.append_nil]
      · have hU2_pos : 0 < U₂.length := List.length_pos_of_ne_nil hfull
        have hlt : A.length < (invLetters A ++ U₂).length := by simp; omega
        rw [rotList, Nat.mod_eq_of_lt hlt,
          List.drop_left' (by rw [invLetters_length]),
          List.take_left' (by rw [invLetters_length])]
    have hinv_rot2 : invLetters (rotList (k₂ + A.length) W₂) =
        A' ++ (A.drop m ++ invLetters U₂) := by
      rw [hrot2_shift, invLetters_append, invLetters_invLetters, ← List.append_assoc,
        List.take_append_drop]
    let k₂' := W₂.length - (k₂ + A.length) % W₂.length
    have hrot₂_inv : rotList k₂' (invLetters W₂) = A' ++ (A.drop m ++ invLetters U₂) := by
      rw [← invLetters_rotList (k₂ + A.length) W₂]; exact hinv_rot2
    have hsub₂_inv : IsSubdivisionOf (invLetters W₂) r₂⁻¹ := hsub₂.invLetters
    have hr₂_inv : r₂⁻¹ ∈ R := hsym.2.2 r₂ hr₂
    obtain ⟨hw₁_R, hw₁_len, hsr₁⟩ := subdivision_rot_piece_data hsym hr₁ hsub₁ hrot₁_A'
      hA'_red (by rw [hA'_len]; exact hm_ge2) (by rw [hA'_len]; exact hm_le_r1)
    obtain ⟨hw₂_R, hw₂_len, hsr₂⟩ := subdivision_rot_piece_data hsym hr₂_inv hsub₂_inv hrot₂_inv
      hA'_red (by rw [hA'_len]; exact hm_ge2) (by rw [hA'_len, wordLen_inv]; exact hm_le_r2)
    let w₁ := evalLetters (rotList k₁ W₁)
    let w₂ := evalLetters (rotList k₂' (invLetters W₂))
    have hw₂_eq : w₂ = (evalLetters (rotList (k₂ + A.length) W₂))⁻¹ := by
      dsimp only [w₂, k₂']
      rw [← invLetters_rotList (k₂ + A.length) W₂, evalLetters_invLetters]
    have hw_ne : w₁ ≠ w₂ := by rw [hw₂_eq]; exact hno_cancel
    have hw₁_fac : w₁ = evalLetters A' * evalLetters (A.drop m ++ U₁) := by
      dsimp only [w₁]; rw [hrot₁_A', evalLetters_append]
    have hw₂_fac : w₂ = evalLetters A' * evalLetters (A.drop m ++ invLetters U₂) := by
      dsimp only [w₂]; rw [hrot₂_inv, evalLetters_append]
    have hp : IsPiece R (evalLetters A') :=
      ⟨w₁, hw₁_R, w₂, hw₂_R, hw_ne, _, _, hsr₁, hw₁_fac, hsr₂, hw₂_fac⟩
    have hsc1 : 6 * m < wordLen w₁ := by
      rw [← hA'_wlen]; exact hsc.2.2 w₁ hw₁_R _ _ hsr₁ hw₁_fac hp
    have hsc2 : 6 * m < wordLen w₂ := by
      rw [← hA'_wlen]; exact hsc.2.2 w₂ hw₂_R _ _ hsr₂ hw₂_fac hp
    have hw₁_le1 : wordLen w₁ ≤ wordLen r₁ + 1 := hw₁_len.trans (min_le_left _ _)
    have hw₁_leW : wordLen w₁ ≤ W₁.length := hw₁_len.trans (min_le_right _ _)
    have hw₂_le2 : wordLen w₂ ≤ wordLen r₂ + 1 := by
      have h := hw₂_len.trans (min_le_left _ _)
      rwa [wordLen_inv] at h
    have hm_lt_r1 : m < wordLen r₁ := by omega
    have hm_lt_r2 : m < wordLen r₂ := by omega
    have hm_eq_A : m = A.length := by
      dsimp only [m] at hm_lt_r1 hm_lt_r2 ⊢
      omega
    omega

end SubdivisionPieces

end Monoid.CoprodI
