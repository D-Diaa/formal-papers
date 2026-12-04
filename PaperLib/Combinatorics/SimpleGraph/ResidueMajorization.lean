module

public import PaperLib.Combinatorics.SimpleGraph.HavelHakimi
public import PaperLib.Combinatorics.SimpleGraph.Majorization

import Mathlib.Algebra.BigOperators.Fin

/-!
# Majorization Monotonicity of the Havel–Hakimi Residue

Proves the majorization monotonicity theorem of Favaron, Mahéo, and Saclé (1991): descending
majorization `MajorizesDesc L₁ L₂` preserves Havel–Hakimi validity downward and satisfies
`hhResidueList L₁ ≤ hhResidueList L₂`, with the corresponding degree-sequence inequality
`seqResidue d₁ ≤ seqResidue d₂`.

## Main declarations

* `SimpleGraph.IsHHValidList.of_majorizesDesc`
* `SimpleGraph.hhResidueList_le_of_majorizes`
* `SimpleGraph.seqResidue_le_of_majorizesDesc`
-/

public section

namespace SimpleGraph

open scoped Finset

private lemma antitone_getElem_of_pairwise_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[j] ≤ L[i]'(by omega) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj hlt

private lemma list_sum_eq_sum_fin_of_len {a b : List ℕ} (hlen : a.length = b.length) :
    b.sum = ∑ i : Fin a.length, b[i.1]'(hlen ▸ i.2) := by
  have h : b = List.ofFn fun i : Fin a.length ↦ b[i.1]'(hlen ▸ i.2) :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  conv_lhs => rw [h, Fin.sum_ofFn]

private lemma countP_ge_sortDesc_iff {L : List ℕ} {i d : ℕ} (hi : i < (sortDesc L).length) :
    d ≤ (sortDesc L)[i] ↔ i + 1 ≤ L.countP (fun x ↦ decide (d ≤ x)) := by
  rw [← (sortDesc_perm L).countP_eq]
  suffices h : ∀ M : List ℕ, M.Pairwise (· ≥ ·) → ∀ j (hj : j < M.length),
      d ≤ M[j] ↔ j + 1 ≤ M.countP (fun x ↦ decide (d ≤ x)) from h _ (pairwise_ge_sortDesc L) i hi
  intro M hM; induction M with
  | nil => intro j hj; simp at hj
  | cons a M ih =>
    rcases List.pairwise_cons.mp hM with ⟨ha, hM'⟩
    have hzero : ¬ d ≤ a → M.countP (fun x ↦ decide (d ≤ x)) = 0 := fun hda ↦
      List.countP_eq_zero.mpr fun x hx ↦ by have := ha x hx; simp only [decide_eq_true_eq]; omega
    intro j hj; cases j with
    | zero => by_cases hda : d ≤ a <;> simp [hda, hzero]
    | succ j =>
      simp only [List.getElem_cons_succ, List.countP_cons]; have hih := ih hM' j (by simpa using hj)
      by_cases hda : d ≤ a
      · simp only [decide_eq_true hda, ↓reduceIte]; rw [hih]; omega
      · have hlt : ¬ d ≤ M[j]'(by simpa using hj) := by
          have := ha (M[j]'(by simpa using hj)) (List.getElem_mem _); omega
        simp [hda, hlt, hzero hda]

private lemma countP_mono_of_pointwise {a b : List ℕ} (p : ℕ → Bool) (hlen : a.length = b.length)
    (hle : ∀ t (ht : t < a.length), b[t]'(hlen ▸ ht) ≤ a[t])
    (hmono : ∀ x y, x ≤ y → p x = true → p y = true) : b.countP p ≤ a.countP p := by
  induction a generalizing b with
  | nil => cases b <;> simp at hlen ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hxy := hle 0 (by simp)
      have hrest := ih (by simpa using hlen) fun t ht ↦ hle (t + 1) (by simpa using ht)
      simp only [List.countP_cons]
      by_cases hpy : p y = true <;> [rw [hpy, hmono y x hxy hpy]; skip] <;> simp [hpy] <;> omega

private lemma sortDesc_getElem_le_of_pointwise {u v : List ℕ} (hlen : u.length = v.length)
    (hle : ∀ t (ht : t < u.length), v[t]'(hlen ▸ ht) ≤ u[t]) {i : ℕ}
    (hi : i < (sortDesc u).length) :
    (sortDesc v)[i]'(by rw [length_sortDesc, ← hlen, ← length_sortDesc]; exact hi) ≤
      (sortDesc u)[i] := by
  have hiv : i < (sortDesc v).length := by rw [length_sortDesc, ← hlen, ← length_sortDesc]; exact hi
  rw [countP_ge_sortDesc_iff hi]
  exact ((countP_ge_sortDesc_iff hiv).mp le_rfl).trans (countP_mono_of_pointwise _ hlen hle
    fun x y hxy hx ↦ by simp only [decide_eq_true_eq] at hx ⊢; omega)

private lemma exists_lt_le_sortDesc_iff {u v : List ℕ} (hlen : u.length = v.length)
    (hle : ∀ t (ht : t < u.length), v[t]'(hlen ▸ ht) ≤ u[t]) (c : ℕ) :
    (∃ (t : ℕ) (ht : t < (sortDesc u).length),
        (sortDesc v)[t]'(by rw [length_sortDesc, ← hlen, ← length_sortDesc]; exact ht) <
          (sortDesc u)[t] ∧
        (sortDesc v)[t]'(by rw [length_sortDesc, ← hlen, ← length_sortDesc]; exact ht) ≤ c) ↔
      (∃ (s : ℕ) (hs : s < u.length), v[s]'(hlen ▸ hs) < u[s] ∧ v[s]'(hlen ▸ hs) ≤ c) := by
  let f : ℕ → ℕ := fun z ↦ min z (c + 1)
  have hchar : ∀ {a b : List ℕ} (hl : a.length = b.length)
      (hp : ∀ t (ht : t < a.length), b[t]'(hl ▸ ht) ≤ a[t]),
      (∃ (t : ℕ) (ht : t < a.length), b[t]'(hl ▸ ht) < a[t] ∧ b[t]'(hl ▸ ht) ≤ c) ↔
      (b.map f).sum < (a.map f).sum := fun {a b} hl hp ↦ by
    rw [list_sum_eq_sum_fin_of_len (a := a) (by simp [hl]),
      list_sum_eq_sum_fin_of_len (a := a) (by simp)]
    simp only [List.getElem_map, f]
    refine ⟨fun ⟨t, ht, hlt, hbc⟩ ↦ Finset.sum_lt_sum (fun i _ ↦ by have := hp i.1 i.2; omega)
      ⟨⟨t, ht⟩, Finset.mem_univ _, by dsimp only; omega⟩, fun hlt ↦ ?_⟩
    by_contra hno; push Not at hno
    exact (not_lt_of_ge (Finset.sum_le_sum fun i _ ↦ by
      have := hp i.1 i.2; have := hno i.1 i.2; omega)) hlt
  rw [hchar (by simp [hlen]) (fun _ ht ↦ sortDesc_getElem_le_of_pointwise hlen hle ht),
    hchar hlen hle, ((sortDesc_perm v).map f).sum_eq, ((sortDesc_perm u).map f).sum_eq]

private lemma getElem_le_sortDesc_zero {L : List ℕ} {t : ℕ} (ht : t < L.length) :
    L[t] ≤ (sortDesc L)[0]'(by rw [length_sortDesc]; omega) := by
  obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem (mem_sortDesc.mpr (List.getElem_mem ht))
  exact hr_eq ▸ antitone_getElem_of_pairwise_ge (pairwise_ge_sortDesc L) (Nat.zero_le r) hr

private lemma exists_getElem_eq_sortDesc_zero {L : List ℕ} (h0 : 0 < L.length) :
    ∃ (s : ℕ) (hs : s < L.length), L[s] = (sortDesc L)[0]'(by rw [length_sortDesc]; exact h0) :=
  List.getElem_of_mem (mem_sortDesc.mp (List.getElem_mem (by rw [length_sortDesc]; exact h0)))

private def hhStepRaw (k : ℕ) (r : List ℕ) : List ℕ :=
  (r.take (k + 1)).map (· - 1) ++ r.drop (k + 1)

private lemma hhStepList_of_head_succ_raw {L r : List ℕ} {k : ℕ}
    (h : sortDesc L = (k + 1) :: r) : hhStepList L = sortDesc (hhStepRaw k r) :=
  hhStepList_of_head_succ h

@[simp] private lemma length_hhStepRaw (k : ℕ) (r : List ℕ) :
    (hhStepRaw k r).length = r.length := by
  simp only [hhStepRaw, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

private lemma getElem_hhStepRaw {k : ℕ} {r : List ℕ} (hk : k + 1 ≤ r.length) (s : ℕ)
    (hs : s < r.length) :
    (hhStepRaw k r)[s]'(by rw [length_hhStepRaw]; exact hs) =
      if s < k + 1 then r[s] - 1 else r[s] := by
  have h1 : s < ((r.take (k + 1)).map (· - 1) ++ r.drop (k + 1)).length := by simp; omega
  change ((r.take (k + 1)).map (· - 1) ++ r.drop (k + 1))[s]'h1 = _
  have htl : ((r.take (k + 1)).map (· - 1)).length = k + 1 := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hk]
  split_ifs with hlt
  · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_take]
  · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega

private lemma sum_hhStepRaw {k : ℕ} {r : List ℕ} (hk : k + 1 ≤ r.length)
    (hpos : ∀ x ∈ r.take (k + 1), 1 ≤ x) : (hhStepRaw k r).sum + (k + 1) = r.sum := by
  have hmap : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → (L.map (· - 1)).sum + L.length = L.sum := fun L ↦ by
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro h; have := h a List.mem_cons_self
      have := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  dsimp only [hhStepRaw]; rw [List.sum_append]
  have := hmap (r.take (k + 1)) hpos
  have : (r.take (k + 1)).length = k + 1 := by rw [List.length_take, Nat.min_eq_left hk]
  have : (r.take (k + 1)).sum + (r.drop (k + 1)).sum = r.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

private lemma pairwise_ge_cons_zero_all {rest : List ℕ} (h : (0 :: rest).Pairwise (· ≥ ·)) :
    ∀ x ∈ 0 :: rest, x = 0 := fun x hx ↦ by
  rcases List.mem_cons.mp hx with rfl | hx'
  · rfl
  · have := (List.pairwise_cons.mp h).1 x hx'; omega

private lemma countP_ge_card_finset (L : List ℕ) (d : ℕ) (S : Finset (Fin L.length))
    (hS : ∀ idx ∈ S, d ≤ L[idx.1]) : #S ≤ L.countP (fun z ↦ decide (d ≤ z)) := by
  have hgen : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.ofFn f).filter (fun z ↦ decide (d ≤ z))).length =
      #(Finset.univ.filter fun idx : Fin n ↦ d ≤ f idx) := fun {n} ↦ by
    induction n with
    | zero => intro f; simp
    | succ n ihn =>
      intro f; rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
      by_cases h0 : d ≤ f 0 <;> simp [h0, ihn]
  conv_rhs => rw [show L = List.ofFn fun idx : Fin L.length ↦ L[idx.1] by simp,
    List.countP_eq_length_filter, hgen]
  exact Finset.card_le_card fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS idx hidx⟩

private lemma countP_ge_of_prefix (L : List ℕ) (d m : ℕ) (hm : m ≤ L.length)
    (hpref : ∀ t (ht : t < m), d ≤ L[t]'(by omega)) : m ≤ L.countP (fun z ↦ decide (d ≤ z)) := by
  let emb : Fin m ↪ Fin L.length :=
    ⟨fun t ↦ ⟨t.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  simpa using countP_ge_card_finset L d (Finset.univ.map emb) fun idx hidx ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hidx; exact hpref t.1 t.2

private lemma countP_ge_of_prefix_insert (L : List ℕ) (d m r : ℕ)
    (hr : r < L.length) (hmr : m ≤ r) (hpref : ∀ t (ht : t < m), d ≤ L[t]'(by omega))
    (hrd : d ≤ L[r]) : m + 1 ≤ L.countP (fun z ↦ decide (d ≤ z)) := by
  let emb : Fin m ↪ Fin L.length :=
    ⟨fun t ↦ ⟨t.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S0 : Finset (Fin L.length) := Finset.univ.map emb; let fr : Fin L.length := ⟨r, hr⟩
  have hfr : fr ∉ S0 := by
    simp only [S0, Finset.mem_map, Finset.mem_univ, true_and, not_exists, fr, emb]
    intro t ht; have : t.1 = r := congrArg Fin.val ht; omega
  have h := countP_ge_card_finset L d (insert fr S0) fun idx hidx ↦ by
    rcases Finset.mem_insert.mp hidx with rfl | h0
    · exact hrd
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp h0; exact hpref t.1 t.2
  rw [Finset.card_insert_of_notMem hfr] at h; simpa [S0] using h

private lemma list_sum_diff_pointwise {a b : List ℕ} (hlen : a.length = b.length)
    (hle : ∀ t (ht : t < a.length), b[t]'(hlen ▸ ht) ≤ a[t]) :
    a.sum = b.sum + ∑ t : Fin a.length, (a[t.1] - b[t.1]'(hlen ▸ t.2)) := by
  rw [list_sum_eq_sum_fin_of_len rfl, list_sum_eq_sum_fin_of_len hlen, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by have := hle t.1 t.2; omega

private lemma eq_of_pointwise_le_and_sum_diff {a b : List ℕ} (hlen : a.length = b.length)
    (hle : ∀ t (ht : t < a.length), b[t]'(hlen ▸ ht) ≤ a[t]) {s c : ℕ} (hs : s < a.length)
    (hsum : a.sum ≤ b.sum + c) (hsc : c ≤ a[s] - b[s]'(hlen ▸ hs))
    {t : ℕ} (ht : t < a.length) (hts : t ≠ s) : a[t] = b[t]'(hlen ▸ ht) := by
  by_contra hne; have := hle t ht; have := list_sum_diff_pointwise hlen hle
  have hft : (⟨t, ht⟩ : Fin a.length) ∈ (Finset.univ : Finset (Fin a.length)).erase ⟨s, hs⟩ :=
    Finset.mem_erase.mpr ⟨fun h ↦ hts (congrArg Fin.val h), Finset.mem_univ _⟩
  have : (a[s] - b[s]'(hlen ▸ hs)) + (a[t] - b[t]'(hlen ▸ ht)) ≤
      ∑ z : Fin a.length, (a[z.1] - b[z.1]'(hlen ▸ z.2)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s, hs⟩ : Fin a.length)),
      ← Finset.add_sum_erase _ _ hft]; dsimp only; omega
  omega

private lemma getElem_pos_of_take_pos {L : List ℕ} {m : ℕ} (hm : m ≤ L.length)
    (hpos : ∀ a ∈ L.take m, 1 ≤ a) (s : ℕ) (hs : s < m) : 1 ≤ L[s]'(by omega) := by
  have h1 : (L.take m)[s]'(by rw [List.length_take, Nat.min_eq_left hm]; exact hs) =
      L[s]'(by omega) := List.getElem_take
  exact hpos _ (h1 ▸ List.getElem_mem _)

private def isB (x y : List ℕ) : Prop :=
  x.Pairwise (· ≥ ·) ∧ y.Pairwise (· ≥ ·) ∧ ∃ (hlen : x.length = y.length) (h0 : 0 < x.length),
    x.sum = y.sum + 2 ∧ (∀ t (ht : t < x.length), y[t]'(hlen ▸ ht) ≤ x[t]) ∧
      x[0] ≤ y[0]'(hlen ▸ h0) + 1 ∧ (0 < y[0]'(hlen ▸ h0) →
        ∃ hk : y[0]'(hlen ▸ h0) + 1 < y.length, ∃ (t : ℕ) (ht : t < x.length),
          y[t]'(hlen ▸ ht) < x[t] ∧ y[t]'(hlen ▸ ht) ≤ y[y[0]'(hlen ▸ h0) + 1]'hk)

private lemma take_pos_of_pointwise {rx ry : List ℕ} (hrlen : rx.length = ry.length)
    {kx ky : ℕ} (hk : kx ≤ ky) (hky_le : ky + 1 ≤ ry.length)
    (hky_pos : ∀ a ∈ ry.take (ky + 1), 1 ≤ a)
    (hpt : ∀ s (hs : s < kx + 1), ry[s]'(by omega) ≤ rx[s]'(by omega)) :
    ∀ a ∈ rx.take (kx + 1), 1 ≤ a := fun _ ha ↦ by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ha
  rw [List.length_take, Nat.min_eq_left (by omega)] at hs; rw [List.getElem_take]
  have := getElem_pos_of_take_pos hky_le hky_pos s (by omega); have := hpt s hs; omega

private lemma isB_of_hhStepRaw {kx ky : ℕ} {rx ry : List ℕ} (hk_le : kx ≤ ky)
    (hrlen : rx.length = ry.length) (hkx_le : kx + 1 ≤ rx.length) (hky_le : ky + 1 ≤ ry.length)
    (hrx_pt : ∀ s (hs : s < rx.length), ry[s]'(hrlen ▸ hs) ≤ rx[s])
    (hsum : (hhStepRaw kx rx).sum = (hhStepRaw ky ry).sum + 2)
    (hhead : (sortDesc (hhStepRaw kx rx))[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) ≤
      (sortDesc (hhStepRaw ky ry))[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) + 1)
    (hstep : 0 < (sortDesc (hhStepRaw ky ry))[0]'(by
        rw [length_sortDesc, length_hhStepRaw]; omega) →
      ∃ hk : (sortDesc (hhStepRaw ky ry))[0]'(by
          rw [length_sortDesc, length_hhStepRaw]; omega) + 1 < ry.length,
        ∃ (s : ℕ) (hs : s < rx.length),
          (hhStepRaw ky ry)[s]'(by rw [length_hhStepRaw]; omega) <
            (hhStepRaw kx rx)[s]'(by rw [length_hhStepRaw]; omega) ∧
          (sortDesc (hhStepRaw ky ry))[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) + 2 ≤
            (hhStepRaw ky ry).countP fun z ↦
              decide ((hhStepRaw ky ry)[s]'(by rw [length_hhStepRaw]; omega) ≤ z)) :
    isB (sortDesc (hhStepRaw kx rx)) (sortDesc (hhStepRaw ky ry)) := by
  set ux := hhStepRaw kx rx; set uy := hhStepRaw ky ry
  have hux_len : ux.length = rx.length := length_hhStepRaw kx rx
  have huy_len : uy.length = ry.length := length_hhStepRaw ky ry
  have hux_uy_len : ux.length = uy.length := by omega
  have hux_get := getElem_hhStepRaw hkx_le; have huy_get := getElem_hhStepRaw hky_le
  have huy_le_ux : ∀ s (hs : s < ux.length), uy[s]'(hux_uy_len ▸ hs) ≤ ux[s] := fun s hs ↦ by
    have := hrx_pt s (by omega); rw [hux_get s (by omega), huy_get s (by omega)]
    split_ifs <;> omega
  refine ⟨pairwise_ge_sortDesc ux, pairwise_ge_sortDesc uy,
    by rw [length_sortDesc, length_sortDesc, hux_uy_len], by rw [length_sortDesc, hux_len]; omega,
    by rw [sum_sortDesc, sum_sortDesc, hsum],
    fun t ht ↦ sortDesc_getElem_le_of_pointwise hux_uy_len huy_le_ux ht, hhead, ?_⟩
  intro hpos; obtain ⟨hk, s, hs, hlt, hcnt⟩ := hstep hpos
  have hk' : (sortDesc uy)[0]'(by rw [length_sortDesc]; omega) + 1 < (sortDesc uy).length :=
    lt_of_lt_of_eq hk (length_sortDesc uy ▸ huy_len).symm
  refine ⟨hk', ?_⟩; rw [exists_lt_le_sortDesc_iff hux_uy_len huy_le_ux]
  exact ⟨s, by rw [hux_len]; exact hs, hlt, (countP_ge_sortDesc_iff hk').mpr hcnt⟩

private lemma hhStepRaw_sum_add_two {kx ky : ℕ} {rx ry : List ℕ}
    (hkx_le : kx + 1 ≤ rx.length) (hky_le : ky + 1 ≤ ry.length)
    (hkx_pos : ∀ a ∈ rx.take (kx + 1), 1 ≤ a) (hky_pos : ∀ a ∈ ry.take (ky + 1), 1 ≤ a)
    (hsum : rx.sum + (ky + 1) = ry.sum + (kx + 1) + 2) :
    (hhStepRaw kx rx).sum = (hhStepRaw ky ry).sum + 2 := by
  have h1 := sum_hhStepRaw hkx_le hkx_pos; have h2 := sum_hhStepRaw hky_le hky_pos; omega

private lemma isA1_step_pos_zero {x y rx ry : List ℕ} {kx ky j : ℕ}
    (hA : IsDescUnitTransfer x y) (hx_pw : x.Pairwise (· ≥ ·)) (hy_pw : y.Pairwise (· ≥ ·))
    (hlen : x.length = y.length) (hx_eq : x = (kx + 1) :: rx) (hy_eq : y = (ky + 1) :: ry)
    (hj : j < x.length) (h0j : 0 < j) (hxj_pos : 1 ≤ x[j])
    (hy_def : ∀ t (ht : t < x.length),
      y[t]'(hlen ▸ ht) = if t = 0 then x[t] + 1 else if t = j then x[t] - 1 else x[t])
    (hky_le : ky + 1 ≤ ry.length) (hky_pos : ∀ a ∈ ry.take (ky + 1), 1 ≤ a) :
    kx + 1 ≤ rx.length ∧ (∀ a ∈ rx.take (kx + 1), 1 ≤ a) ∧ isB (hhStepList x) (hhStepList y) := by
  have hy_sort : sortDesc y = (ky + 1) :: ry := (sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq
  have hx_sort : sortDesc x = (kx + 1) :: rx := (sortDesc_eq_self_of_pairwise hx_pw).trans hx_eq
  have hrlen : rx.length = ry.length := by simpa [hx_eq, hy_eq] using hlen
  obtain ⟨hrx_le_head, hrx_pw⟩ := List.pairwise_cons.mp (hx_eq ▸ hx_pw)
  have hry_pw := (List.pairwise_cons.mp (hy_eq ▸ hy_pw)).2
  have hrx_le_kx : ∀ s (hs : s < rx.length), rx[s] ≤ kx + 1 := fun s hs ↦
    hrx_le_head _ (List.getElem_mem hs)
  have hky_pos_get := getElem_pos_of_take_pos hky_le hky_pos
  have hky_eq : ky = kx + 1 := by have h0 := hy_def 0 (by omega); simp [hx_eq, hy_eq] at h0; omega
  have hkx_le : kx + 1 ≤ rx.length := by omega
  have hrx_ry_get : ∀ s (hs : s < rx.length),
      ry[s]'(by omega) = if s + 1 = j then rx[s] - 1 else rx[s] := fun s hs ↦ by
    simpa [hx_eq, hy_eq] using hy_def (s + 1) (by rw [hx_eq]; simp; omega)
  have hkx_pos : ∀ a ∈ rx.take (kx + 1), 1 ≤ a := take_pos_of_pointwise hrlen (by omega) hky_le
    hky_pos fun s hs ↦ by have := hrx_ry_get s (by omega); split_ifs at this <;> omega
  refine ⟨hkx_le, hkx_pos, ?_⟩
  set ux := hhStepRaw kx rx; set uy := hhStepRaw ky ry
  have hux_len : ux.length = rx.length := length_hhStepRaw kx rx
  have huy_len : uy.length = ry.length := length_hhStepRaw ky ry
  have hux_get := getElem_hhStepRaw hkx_le; have huy_get := getElem_hhStepRaw hky_le
  have hxsum : x.sum = y.sum := hA.majorizesDesc.sum_eq
  have hsum_eq : ux.sum = uy.sum + 2 := hhStepRaw_sum_add_two hkx_le hky_le hkx_pos hky_pos (by
    rw [hx_eq, hy_eq, List.sum_cons, List.sum_cons] at hxsum; omega)
  have hhead_le : (sortDesc ux)[0]'(by rw [length_sortDesc]; omega) ≤
      (sortDesc uy)[0]'(by rw [length_sortDesc]; omega) + 1 := by
    obtain ⟨s, hs, hs_eq⟩ := exists_getElem_eq_sortDesc_zero (L := ux) (by omega)
    by_cases hsj : s + 1 = j ∧ s = kx + 1
    · have hle0 := getElem_le_sortDesc_zero (L := uy) (t := 0) (by omega)
      have := antitone_getElem_of_pairwise_ge hrx_pw (Nat.zero_le s) (by omega)
      rw [← hs_eq, hux_get s (by omega)]; rw [huy_get 0 (by omega), hrx_ry_get 0 (by omega)] at hle0
      split_ifs at hle0 ⊢ <;> omega
    · have hles := getElem_le_sortDesc_zero (L := uy) (t := s) (by omega)
      rw [← hs_eq, hux_get s (by omega)]; rw [huy_get s (by omega), hrx_ry_get s (by omega)] at hles
      split_ifs at hles ⊢ <;> omega
  rw [hhStepList_of_head_succ_raw hx_sort, hhStepList_of_head_succ_raw hy_sort]
  refine isB_of_hhStepRaw (by omega) hrlen hkx_le hky_le (fun s hs ↦ by
    have := hrx_ry_get s hs; split_ifs at this <;> omega) hsum_eq hhead_le fun _ ↦ ?_
  set m0 := (sortDesc uy)[0]'(by rw [length_sortDesc]; omega) with hm0_def
  obtain ⟨hm0_le, hsy0_le⟩ : m0 ≤ kx + 1 ∧ m0 + 1 < ry.length := by
    obtain ⟨s, hs, hs_eq⟩ := exists_getElem_eq_sortDesc_zero (L := uy) (by omega)
    have := hrx_le_kx s (by omega)
    rw [hm0_def, ← hs_eq, huy_get s (by omega), hrx_ry_get s (by omega)]
    split_ifs <;> omega
  refine ⟨hsy0_le, ?_⟩
  by_cases hj_le : j ≤ kx + 2
  · have hlt_s : uy[kx + 1]'(by omega) < ux[kx + 1]'(by omega) := by
      have hpos_s := hky_pos_get (kx + 1) (by omega)
      rw [hux_get (kx + 1) (by omega), huy_get (kx + 1) (by omega), hrx_ry_get (kx + 1) (by omega)]
      rw [hrx_ry_get (kx + 1) (by omega)] at hpos_s; split_ifs at hpos_s ⊢ <;> omega
    have hpref : ∀ t (ht : t < kx + 2), uy[kx + 1]'(by omega) ≤ uy[t]'(by omega) := fun t ht ↦ by
      have := antitone_getElem_of_pairwise_ge hry_pw (i := t) (j := kx + 1) (by omega) (by omega)
      rw [huy_get (kx + 1) (by omega), huy_get t (by omega)]; split_ifs <;> omega
    refine ⟨kx + 1, by omega, hlt_s, ?_⟩
    by_cases hm0_lt : m0 ≤ kx
    · exact (by omega : m0 + 2 ≤ kx + 2).trans (countP_ge_of_prefix uy _ (kx + 2) (by omega) hpref)
    · obtain ⟨r, hr, hr_eq⟩ := exists_getElem_eq_sortDesc_zero (L := uy) (by omega)
      have hr_ge : kx + 2 ≤ r := by
        by_contra hlt_r; have := hrx_le_kx r (by omega)
        rw [huy_get r (by omega), hrx_ry_get r (by omega)] at hr_eq; split_ifs at hr_eq <;> omega
      have hrd : uy[kx + 1]'(by omega) ≤ uy[r] := by
        have := hrx_le_kx (kx + 1) (by omega)
        rw [hr_eq, huy_get (kx + 1) (by omega), hrx_ry_get (kx + 1) (by omega)]; split_ifs <;> omega
      exact (by omega : m0 + 2 ≤ (kx + 2) + 1).trans
        (countP_ge_of_prefix_insert uy _ (kx + 2) r hr hr_ge hpref hrd)
  · have hs_lt : j - 1 < rx.length := by rw [hx_eq, List.length_cons] at hj; omega
    have hxj_eq : rx[j - 1] = x[j] := by cases j with | zero => omega | succ k => simp [hx_eq]
    refine ⟨j - 1, hs_lt, by
      rw [hux_get (j - 1) hs_lt, huy_get (j - 1) (by omega), hrx_ry_get (j - 1) hs_lt]
      split_ifs <;> omega, (by omega : m0 + 2 ≤ (kx + 2) + 1).trans
        (countP_ge_of_prefix_insert uy _ (kx + 2) (j - 1) (by omega) (by omega) (fun t ht ↦ by
          have := antitone_getElem_of_pairwise_ge hrx_pw (i := t) (j := j - 1) (by omega) hs_lt
          rw [huy_get (j - 1) (by omega), huy_get t (by omega), hrx_ry_get (j - 1) hs_lt,
            hrx_ry_get t (by omega)]; split_ifs <;> omega) le_rfl)⟩

private lemma isA1_step_pos {x y : List ℕ} (hA : IsDescUnitTransfer x y)
    (hy_valid : IsHHValidList y) {kx ky : ℕ} {rx ry : List ℕ}
    (hx_eq : x = (kx + 1) :: rx) (hy_eq : y = (ky + 1) :: ry) :
    kx + 1 ≤ rx.length ∧ (∀ a ∈ rx.take (kx + 1), 1 ≤ a) ∧
      (MajorizesDesc (hhStepList x) (hhStepList y) ∨ isB (hhStepList x) (hhStepList y)) := by
  obtain ⟨hx_pw, hy_pw, hlen, i, j, hi, hj, hij, hxj_pos, _, _, hy_def⟩ :=
    (isDescUnitTransfer_def x y).mp hA
  have hy_sort : sortDesc y = (ky + 1) :: ry := (sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq
  have hx_sort : sortDesc x = (kx + 1) :: rx := (sortDesc_eq_self_of_pairwise hx_pw).trans hx_eq
  obtain ⟨hky_le, hky_pos, _⟩ := (isHHValidList_iff_of_head_succ hy_sort).mp hy_valid
  by_cases hi0 : i = 0
  · subst hi0; obtain ⟨h1, h2, h3⟩ := isA1_step_pos_zero hA hx_pw hy_pw hlen hx_eq hy_eq hj hij
      hxj_pos hy_def hky_le hky_pos; exact ⟨h1, h2, Or.inr h3⟩
  · have hrlen : rx.length = ry.length := by simpa [hx_eq, hy_eq] using hlen
    have hky_pos_get := getElem_pos_of_take_pos hky_le hky_pos
    have hky_eq : ky = kx := by
      have h0 := hy_def 0 (by omega); simp only [hx_eq, hy_eq, List.getElem_cons_zero] at h0
      split_ifs at h0 <;> omega
    have hkx_le : kx + 1 ≤ rx.length := by omega
    have hrx_ry_get : ∀ s (hs : s < rx.length), ry[s]'(by omega) =
        if s + 1 = i then rx[s] + 1 else if s + 1 = j then rx[s] - 1 else rx[s] := fun s hs ↦ by
      simpa [hx_eq, hy_eq] using hy_def (s + 1) (by rw [hx_eq]; simp; omega)
    have hkx_pos : ∀ a ∈ rx.take (kx + 1), 1 ≤ a := by
      intro a ha; obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ha
      rw [List.length_take, Nat.min_eq_left hkx_le] at hs; rw [List.getElem_take]
      have := hky_pos_get s (by omega); have h2 := hrx_ry_get s (by omega)
      by_cases hsj : s + 1 < j
      · have := antitone_getElem_of_pairwise_ge hx_pw (i := s + 1) (j := j) (by omega) hj
        have : x[s + 1]'(by rw [hx_eq]; simp; omega) = rx[s] := by simp [hx_eq]
        omega
      · split_ifs at h2 <;> omega
    refine ⟨hkx_le, hkx_pos, Or.inl ?_⟩
    set ux := hhStepRaw kx rx; set uy := hhStepRaw ky ry
    have hux_len : ux.length = rx.length := length_hhStepRaw kx rx
    have huy_len : uy.length = ry.length := length_hhStepRaw ky ry
    have hux_get := getElem_hhStepRaw hkx_le; have huy_get := getElem_hhStepRaw hky_le
    rw [hhStepList_of_head_succ_raw hx_sort, hhStepList_of_head_succ_raw hy_sort,
      majorizesDesc_sortDesc_left, majorizesDesc_sortDesc_right]
    have hi1 : i - 1 < ux.length := by rw [hx_eq, List.length_cons] at hi; omega
    have hj1 : j - 1 < ux.length := by rw [hx_eq, List.length_cons] at hj; omega
    have hrx_ji := antitone_getElem_of_pairwise_ge (List.pairwise_cons.mp (hx_eq ▸ hx_pw)).2
      (i := i - 1) (j := j - 1) (by omega) (by omega)
    have hrx_j_pos : 1 ≤ rx[j - 1]'(by omega) := by
      cases j with | zero => omega | succ k => simpa [hx_eq] using hxj_pos
    have hky_j : j - 1 < kx + 1 → 1 ≤ ry[j - 1]'(by omega) := fun hjt ↦
      hky_pos_get (j - 1) (by omega)
    refine majorizesDesc_of_unitTransfer (u := ux) (v := uy) (by omega) hi1 hj1 (by omega)
      (by rw [hux_get (i - 1) (by omega), hux_get (j - 1) (by omega)]; split_ifs <;> omega)
      (by rw [hux_get (i - 1) (by omega), huy_get (i - 1) (by omega), hrx_ry_get (i - 1) (by omega)]
          split_ifs <;> omega)
      (by rw [hux_get (j - 1) (by omega), huy_get (j - 1) (by omega),
            hrx_ry_get (j - 1) (by omega)]
          by_cases hjt : j - 1 < kx + 1
          · have h1 := hky_j hjt; rw [hrx_ry_get (j - 1) (by omega)] at h1
            split_ifs at h1 ⊢ <;> omega
          · split_ifs <;> omega)
      (by rw [hux_get (j - 1) (by omega)]
          by_cases hjt : j - 1 < kx + 1
          · have h1 := hky_j hjt; rw [hrx_ry_get (j - 1) (by omega)] at h1
            split_ifs at h1 ⊢ <;> omega
          · split_ifs; omega)
      fun t ht hti htj ↦ by
        rw [hux_get t (by omega), huy_get t (by omega), hrx_ry_get t (by omega)]
        split_ifs <;> omega

private lemma isB_step_pos_eq_head {rx ry : List ℕ} {ky tw : ℕ}
    (hrlen : rx.length = ry.length) (hrx_pw : rx.Pairwise (· ≥ ·))
    (hrx_pt : ∀ s (hs : s < rx.length), ry[s]'(hrlen ▸ hs) ≤ rx[s])
    (hky_lt_ry : ky + 1 < ry.length) (hrx_sum : rx.sum = ry.sum + 2)
    (htw_r : tw < rx.length) (htw_diff_r : ry[tw]'(by omega) < rx[tw])
    (htw_le_r : ry[tw]'(by omega) ≤ ry[ky + 1]'hky_lt_ry) :
    (sortDesc (hhStepRaw ky rx))[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) ≤
    (sortDesc (hhStepRaw ky ry))[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) + 1 := by
  set ux := hhStepRaw ky rx; set uy := hhStepRaw ky ry
  change (sortDesc ux)[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) ≤
    (sortDesc uy)[0]'(by rw [length_sortDesc, length_hhStepRaw]; omega) + 1
  have hux_len : ux.length = rx.length := length_hhStepRaw ky rx
  have huy_len : uy.length = ry.length := length_hhStepRaw ky ry
  have hux_get := getElem_hhStepRaw (k := ky) (r := rx) (by omega)
  have huy_get := getElem_hhStepRaw (k := ky) (r := ry) (by omega)
  obtain ⟨s, hs, hs_eq⟩ := exists_getElem_eq_sortDesc_zero (L := ux) (by omega)
  have hs' : s < rx.length := by omega
  by_cases hgap2 : rx[s] ≤ ry[s]'(by omega) + 1
  · have hles := getElem_le_sortDesc_zero (L := uy) (t := s) (by omega)
    rw [← hs_eq, hux_get s hs']; rw [huy_get s (by omega)] at hles; split_ifs at hles ⊢ <;> omega
  · have huniq : ∀ t (ht : t < rx.length), t ≠ s → rx[t] = ry[t]'(hrlen ▸ ht) :=
      fun t ht hts ↦ eq_of_pointwise_le_and_sum_diff hrlen hrx_pt hs' hrx_sum.le (by omega) ht hts
    by_cases hs0 : s = 0
    · have htw0 : tw = 0 := by by_contra hne; have := huniq tw htw_r (by omega); omega
      have hry0_le : ry[0]'(by omega) ≤ ry[ky + 1]'hky_lt_ry := by simpa [htw0] using htw_le_r
      have hlek := getElem_le_sortDesc_zero (L := uy) (t := ky + 1) (by omega)
      rw [huy_get (ky + 1) hky_lt_ry] at hlek
      have := list_sum_diff_pointwise hrlen hrx_pt
      have hle2 : rx[s] - ry[s]'(hrlen ▸ hs') ≤
          ∑ z : Fin rx.length, (rx[z.1] - ry[z.1]'(hrlen ▸ z.2)) :=
        Finset.single_le_sum (f := fun z : Fin rx.length ↦ rx[z.1] - ry[z.1]'(hrlen ▸ z.2))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨s, hs'⟩)
      rw [← hs_eq, hux_get s hs']; subst hs0; split_ifs at hlek ⊢ <;> omega
    · have h0eq := huniq 0 (by omega) (Ne.symm hs0)
      have hle0 := getElem_le_sortDesc_zero (L := uy) (t := 0) (by omega)
      rw [huy_get 0 (by omega)] at hle0
      have := antitone_getElem_of_pairwise_ge hrx_pw (Nat.zero_le s) hs'
      rw [← hs_eq, hux_get s hs']; split_ifs at hle0 ⊢ <;> omega

private lemma isB_step_pos_eq {x y rx ry : List ℕ} {ky tw : ℕ}
    (hx_pw : x.Pairwise (· ≥ ·)) (hy_pw : y.Pairwise (· ≥ ·)) (hlen : x.length = y.length)
    (hx_eq : x = (ky + 1) :: rx) (hy_eq : y = (ky + 1) :: ry) (hsum_eq : x.sum = y.sum + 2)
    (hpt : ∀ t (ht : t < x.length), y[t]'(hlen ▸ ht) ≤ x[t])
    (hky_le : ky + 1 ≤ ry.length) (hky_pos : ∀ a ∈ ry.take (ky + 1), 1 ≤ a)
    (hky_lt_y : y[0]'(by rw [hy_eq]; simp) + 1 < y.length)
    (htw_lt_x : tw < x.length) (htw_diff : y[tw]'(hlen ▸ htw_lt_x) < x[tw])
    (htw_le : y[tw]'(hlen ▸ htw_lt_x) ≤ y[y[0]'(by rw [hy_eq]; simp) + 1]'hky_lt_y) :
    ky + 1 ≤ rx.length ∧ (∀ a ∈ rx.take (ky + 1), 1 ≤ a) ∧ isB (hhStepList x) (hhStepList y) := by
  cases tw with
  | zero => simp only [hx_eq, hy_eq, List.getElem_cons_zero] at htw_diff; omega
  | succ tw =>
  have hy_sort : sortDesc y = (ky + 1) :: ry := (sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq
  have hx_sort : sortDesc x = (ky + 1) :: rx := (sortDesc_eq_self_of_pairwise hx_pw).trans hx_eq
  have hrlen : rx.length = ry.length := by simpa [hx_eq, hy_eq] using hlen
  obtain ⟨hrx_le_head, hrx_pw⟩ := List.pairwise_cons.mp (hx_eq ▸ hx_pw)
  obtain ⟨hry_le_head, hry_pw⟩ := List.pairwise_cons.mp (hy_eq ▸ hy_pw)
  have hrx_le_ky : ∀ s (hs : s < rx.length), rx[s] ≤ ky + 1 := fun s hs ↦
    hrx_le_head _ (List.getElem_mem hs)
  have hry_le_ky : ∀ s (hs : s < ry.length), ry[s] ≤ ky + 1 := fun s hs ↦
    hry_le_head _ (List.getElem_mem hs)
  have hky_pos_get := getElem_pos_of_take_pos hky_le hky_pos
  have hrx_pt : ∀ s (hs : s < rx.length), ry[s]'(hrlen ▸ hs) ≤ rx[s] := fun s hs ↦ by
    simpa [hx_eq, hy_eq] using hpt (s + 1) (by rw [hx_eq]; simp; omega)
  have hky_lt_ry : ky + 1 < ry.length := by simpa [hy_eq] using hky_lt_y
  have hkx_le : ky + 1 ≤ rx.length := by omega
  have hkx_pos : ∀ a ∈ rx.take (ky + 1), 1 ≤ a :=
    take_pos_of_pointwise hrlen le_rfl hky_le hky_pos fun s hs ↦ hrx_pt s (by omega)
  refine ⟨hkx_le, hkx_pos, ?_⟩
  set ux := hhStepRaw ky rx; set uy := hhStepRaw ky ry
  have hux_len : ux.length = rx.length := length_hhStepRaw ky rx
  have huy_len : uy.length = ry.length := length_hhStepRaw ky ry
  have hux_get := getElem_hhStepRaw hkx_le; have huy_get := getElem_hhStepRaw hky_le
  have hrx_sum : rx.sum = ry.sum + 2 := by
    rw [hx_eq, hy_eq, List.sum_cons, List.sum_cons] at hsum_eq; omega
  have hsum_u : ux.sum = uy.sum + 2 := by
    have h1 : ux.sum + (ky + 1) = rx.sum := sum_hhStepRaw hkx_le hkx_pos
    have h2 : uy.sum + (ky + 1) = ry.sum := sum_hhStepRaw hky_le hky_pos; omega
  have htw_r : tw < rx.length := by simpa [hx_eq] using htw_lt_x
  have htw_diff_r : ry[tw]'(by omega) < rx[tw] := by simpa [hx_eq, hy_eq] using htw_diff
  have htw_le_r : ry[tw]'(by omega) ≤ ry[ky + 1]'hky_lt_ry := by simpa [hy_eq] using htw_le
  have := list_sum_diff_pointwise hrlen hrx_pt
  have hhead_le_u :=
    isB_step_pos_eq_head hrlen hrx_pw hrx_pt hky_lt_ry hrx_sum htw_r htw_diff_r htw_le_r
  rw [hhStepList_of_head_succ_raw hx_sort, hhStepList_of_head_succ_raw hy_sort]
  refine isB_of_hhStepRaw le_rfl hrlen hkx_le hky_le hrx_pt hsum_u hhead_le_u fun hsy0_pos ↦ ?_
  set m0 := (sortDesc uy)[0]'(by rw [length_sortDesc]; omega) with hm0_def
  have hm0_le_ky : m0 ≤ ky + 1 := by
    obtain ⟨s, hs, hs_eq⟩ := exists_getElem_eq_sortDesc_zero (L := uy) (by omega)
    have := hry_le_ky s (by omega); rw [hm0_def, ← hs_eq, huy_get s (by omega)]; split_ifs <;> omega
  have hsy0_le : m0 + 1 < ry.length := by
    by_cases hlt : m0 + 1 < ry.length
    · exact hlt
    · obtain ⟨r, hr, hr_eq⟩ := exists_getElem_eq_sortDesc_zero (L := uy) (by omega)
      have hry_r : ry[r]'(by omega) = ky + 1 ∧ ky + 1 ≤ r := by
        have := hry_le_ky r (by omega)
        rw [huy_get r (by omega)] at hr_eq; split_ifs at hr_eq <;> omega
      have hzero : ∑ z : Fin rx.length, (rx[z.1] - ry[z.1]'(hrlen ▸ z.2)) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by
          have := antitone_getElem_of_pairwise_ge hry_pw (i := z.1) (j := r) (by omega) (by omega)
          have := hrx_le_ky z.1 z.2; have := hrx_pt z.1 z.2; omega
      omega
  refine ⟨hsy0_le, ?_⟩
  let D : Finset (Fin rx.length) :=
    Finset.univ.filter fun s ↦ uy[s.1]'(by omega) < ux[s.1]'(by omega)
  have htw_mem_D : (⟨tw, htw_r⟩ : Fin rx.length) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hux_get tw htw_r, huy_get tw (by omega)]
    split_ifs with htw_k <;> [have := hky_pos_get tw htw_k; skip] <;> omega⟩
  obtain ⟨smin, hsmin_mem, hsmin_min⟩ := Finset.exists_min_image D
    (fun s : Fin rx.length ↦ uy[s.1]'(by omega)) ⟨⟨tw, htw_r⟩, htw_mem_D⟩
  have hsmin_lt : uy[smin.1]'(by omega) < ux[smin.1]'(by omega) :=
    (Finset.mem_filter.mp hsmin_mem).2
  set d := uy[smin.1]'(by omega); refine ⟨smin.1, smin.2, hsmin_lt, ?_⟩
  by_cases hm0_eq : m0 = ky + 1
  · obtain ⟨r, hr, hr_eq⟩ := exists_getElem_eq_sortDesc_zero (L := uy) (by omega)
    have hr_ge : ky + 1 ≤ r ∧ ry[r]'(by omega) = ky + 1 := by
      have := hry_le_ky r (by omega)
      rw [huy_get r (by omega)] at hr_eq; split_ifs at hr_eq <;> omega
    have hpref_eq :
        ∀ t (ht : t < ky + 2), ry[t]'(by omega) = ky + 1 ∧ rx[t]'(by omega) = ky + 1 :=
      fun t ht ↦ by
        have := antitone_getElem_of_pairwise_ge hry_pw (i := t) (j := r) (by omega) (by omega)
        have := hrx_le_ky t (by omega); have := hrx_pt t (by omega); omega
    have hsmin_ge : ky + 2 ≤ smin.1 := by
      by_contra hlt_sm; have := hpref_eq smin.1 (by omega)
      have hlt' : uy[smin.1]'(by omega) < ux[smin.1]'(by omega) := hsmin_lt
      rw [hux_get smin.1 smin.2, huy_get smin.1 (by omega)] at hlt'; split_ifs at hlt' <;> omega
    have hd_le_ky : d ≤ ky := by
      have h1 : uy[smin.1]'(by omega) = ry[smin.1]'(by omega) := by
        rw [huy_get smin.1 (by omega)]; split_ifs <;> omega
      have h2 : ux[smin.1]'(by omega) = rx[smin.1] := by
        rw [hux_get smin.1 smin.2]; split_ifs <;> omega
      have := hrx_le_ky smin.1 smin.2; omega
    exact (by omega : m0 + 2 ≤ (ky + 2) + 1).trans (countP_ge_of_prefix_insert uy d (ky + 2)
      smin.1 (by omega) hsmin_ge (fun t ht ↦ by
        have := hpref_eq t ht; rw [huy_get t (by omega)]; split_ifs <;> omega) le_rfl)
  · have hd_le_tw : d ≤ uy[tw]'(by omega) := hsmin_min ⟨tw, htw_r⟩ htw_mem_D
    have hry_ky_ge : d + 1 ≤ ry[ky]'(by omega) := by
      have := antitone_getElem_of_pairwise_ge hry_pw (i := ky) (j := ky + 1) (by omega) hky_lt_ry
      rw [huy_get tw (by omega)] at hd_le_tw
      by_cases htw_k : tw < ky + 1
      · have := hky_pos_get tw htw_k; split_ifs at hd_le_tw; omega
      · by_contra hle_d
        have hrx_ky : d + 1 ≤ rx[ky]'(by omega) := by
          have := antitone_getElem_of_pairwise_ge hrx_pw (i := ky) (j := tw) (by omega) htw_r
          split_ifs at hd_le_tw; omega
        have := hky_pos_get ky (Nat.lt_succ_self ky)
        have hmin_ky := hsmin_min ⟨ky, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hux_get ky (by omega), huy_get ky (by omega)]; split_ifs at hd_le_tw ⊢ <;> omega⟩)
        rw [huy_get ky (by omega)] at hmin_ky; split_ifs at hd_le_tw hmin_ky <;> omega
    exact (by omega : m0 + 2 ≤ ky + 2).trans
      (countP_ge_of_prefix uy d (ky + 2) (by omega) fun t ht ↦ by
        rw [huy_get t (by omega)]; by_cases htl : t < ky + 1
        · have := antitone_getElem_of_pairwise_ge hry_pw (i := t) (j := ky) (by omega) (by omega)
          split_ifs; omega
        · have hteq : t = ky + 1 := by omega
          rw [huy_get tw (by omega)] at hd_le_tw; subst hteq; split_ifs at hd_le_tw ⊢ <;> omega)

private lemma isB_step_pos_succ {x y rx ry : List ℕ} {ky tw : ℕ}
    (hx_pw : x.Pairwise (· ≥ ·)) (hy_pw : y.Pairwise (· ≥ ·)) (hlen : x.length = y.length)
    (hx_eq : x = (ky + 2) :: rx) (hy_eq : y = (ky + 1) :: ry) (hsum_eq : x.sum = y.sum + 2)
    (hpt : ∀ t (ht : t < x.length), y[t]'(hlen ▸ ht) ≤ x[t])
    (hky_le : ky + 1 ≤ ry.length) (hky_pos : ∀ a ∈ ry.take (ky + 1), 1 ≤ a)
    (hky_lt_y : y[0]'(by rw [hy_eq]; simp) + 1 < y.length)
    (htw_lt_x : tw < x.length) (htw_diff : y[tw]'(hlen ▸ htw_lt_x) < x[tw])
    (htw_le : y[tw]'(hlen ▸ htw_lt_x) ≤ y[y[0]'(by rw [hy_eq]; simp) + 1]'hky_lt_y) :
    ky + 2 ≤ rx.length ∧ (∀ a ∈ rx.take (ky + 2), 1 ≤ a) ∧
      MajorizesDesc (hhStepList x) (hhStepList y) := by
  have hy_sort : sortDesc y = (ky + 1) :: ry := (sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq
  have hx_sort : sortDesc x = (ky + 2) :: rx := (sortDesc_eq_self_of_pairwise hx_pw).trans hx_eq
  have hrlen : rx.length = ry.length := by simpa [hx_eq, hy_eq] using hlen
  have hrx_pw := (List.pairwise_cons.mp (hx_eq ▸ hx_pw)).2
  obtain ⟨hry_le_head, hry_pw⟩ := List.pairwise_cons.mp (hy_eq ▸ hy_pw)
  have hry_le_ky : ∀ s (hs : s < ry.length), ry[s] ≤ ky + 1 :=
    fun s hs ↦ hry_le_head ry[s] (List.getElem_mem hs)
  have hky_pos_get := getElem_pos_of_take_pos hky_le hky_pos
  have hrx_pt : ∀ s (hs : s < rx.length), ry[s]'(hrlen ▸ hs) ≤ rx[s] := fun s hs ↦ by
    simpa [hx_eq, hy_eq] using hpt (s + 1) (by rw [hx_eq]; simp; omega)
  have hky_lt_ry : ky + 1 < ry.length := by simpa [hy_eq] using hky_lt_y
  have hkx_le : ky + 2 ≤ rx.length := by omega
  have hrx_sum : rx.sum = ry.sum + 1 := by
    rw [hx_eq, hy_eq, List.sum_cons, List.sum_cons] at hsum_eq; omega
  have := list_sum_diff_pointwise hrlen hrx_pt
  have hex_s0 : ∃ s0 : Fin rx.length, 0 < rx[s0.1] - ry[s0.1]'(hrlen ▸ s0.2) := by
    by_contra hno; push Not at hno
    have := Finset.sum_eq_zero (s := Finset.univ)
      (f := fun z : Fin rx.length ↦ rx[z.1] - ry[z.1]'(hrlen ▸ z.2))
      fun z _ ↦ by have := hno z; omega
    omega
  obtain ⟨s0, hs0_pos⟩ := hex_s0
  have hs0_eq : rx[s0.1] = ry[s0.1]'(hrlen ▸ s0.2) + 1 := by
    have := Finset.single_le_sum (f := fun z : Fin rx.length ↦ rx[z.1] - ry[z.1]'(hrlen ▸ z.2))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s0)
    have := hrx_pt s0.1 s0.2; omega
  have huniq_s0 : ∀ s (hs : s < rx.length), s ≠ s0.1 → rx[s] = ry[s]'(hrlen ▸ hs) :=
    fun s hs hne ↦ eq_of_pointwise_le_and_sum_diff hrlen hrx_pt s0.2 hrx_sum.le hs0_pos hs hne
  have hy_k1_eq : y[y[0]'(by rw [hy_eq]; simp) + 1]'hky_lt_y = ry[ky + 1]'hky_lt_ry := by
    simp [hy_eq]
  have htw_le_ry : y[tw]'(hlen ▸ htw_lt_x) ≤ ry[ky + 1]'hky_lt_ry := hy_k1_eq ▸ htw_le
  have hrx_k1_pos : 1 ≤ rx[ky + 1]'(by omega) := by
    by_contra hzero; have : ry[ky + 1]'hky_lt_ry = 0 := by
      have := hrx_pt (ky + 1) (by omega); omega
    cases tw with
    | zero => simp only [hy_eq, List.getElem_cons_zero] at htw_le_ry; omega
    | succ tw =>
      have htw_r : tw < rx.length := by simpa [hx_eq] using htw_lt_x
      simp only [hx_eq, hy_eq, List.getElem_cons_succ] at htw_diff htw_le_ry
      have : ¬ tw < ky + 1 := fun hlt ↦ by have := hky_pos_get tw hlt; omega
      have := antitone_getElem_of_pairwise_ge hrx_pw (i := ky + 1) (j := tw) (by omega) htw_r; omega
  have hkx_pos : ∀ a ∈ rx.take (ky + 2), 1 ≤ a := by
    intro a ha; obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_take, Nat.min_eq_left hkx_le] at hs; rw [List.getElem_take]
    have := antitone_getElem_of_pairwise_ge hrx_pw (i := s) (j := ky + 1) (by omega) (by omega)
    omega
  refine ⟨hkx_le, hkx_pos, ?_⟩
  set ux := hhStepRaw (ky + 1) rx; set uy := hhStepRaw ky ry
  have hux_len : ux.length = rx.length := length_hhStepRaw (ky + 1) rx
  have huy_len : uy.length = ry.length := length_hhStepRaw ky ry
  have hux_get := getElem_hhStepRaw hkx_le; have huy_get := getElem_hhStepRaw hky_le
  rw [hhStepList_of_head_succ_raw hx_sort, hhStepList_of_head_succ_raw hy_sort,
    majorizesDesc_sortDesc_left, majorizesDesc_sortDesc_right]
  change MajorizesDesc ux uy
  by_cases hs0_eq_k1 : s0.1 = ky + 1
  · rw [show ux = uy from List.ext_getElem (by omega) fun s hs1 _ ↦ by
      rw [hux_get s (by omega), huy_get s (by omega)]
      by_cases hss0 : s = s0.1
      · subst hss0; rw [hs0_eq]; split_ifs <;> omega
      · rw [huniq_s0 s (by omega) hss0]; split_ifs <;> omega]
    exact MajorizesDesc.refl uy
  · have hry_s0_le : ry[s0.1]'(hrlen ▸ s0.2) ≤ ry[ky + 1]'hky_lt_ry := by
      by_cases hs0_gt : ky + 1 < s0.1
      · exact antitone_getElem_of_pairwise_ge hry_pw (i := ky + 1) (j := s0.1) (by omega) (by omega)
      · by_cases hy0_eq : ky + 1 ≤ ry[ky + 1]'hky_lt_ry
        · have := hry_le_ky s0.1 (hrlen ▸ s0.2); omega
        · cases tw with
          | zero => simp only [hy_eq, List.getElem_cons_zero] at htw_le_ry; omega
          | succ tw =>
            have htw_r : tw < rx.length := by simpa [hx_eq] using htw_lt_x
            simp only [hx_eq, hy_eq, List.getElem_cons_succ] at htw_diff htw_le_ry
            have htw_eq_s0 : tw = s0.1 := by by_contra hne; have := huniq_s0 tw htw_r hne; omega
            simpa [htw_eq_s0] using htw_le_ry
    have hry_k1_eq := huniq_s0 (ky + 1) (by omega) (Ne.symm hs0_eq_k1)
    refine majorizesDesc_of_unitTransfer (u := ux) (v := uy) (by omega) (by omega) (by omega)
      (Ne.symm hs0_eq_k1) ?_
      (by rw [hux_get (ky + 1) (by omega), huy_get (ky + 1) hky_lt_ry, hry_k1_eq]
          split_ifs <;> omega)
      (by rw [hux_get s0.1 s0.2, huy_get s0.1 (hrlen ▸ s0.2), hs0_eq]; split_ifs <;> omega) ?_
      fun t ht htk hts ↦ by
        rw [hux_get t (by omega), huy_get t (by omega), huniq_s0 t (by omega) hts]
        split_ifs <;> omega
    · rw [hux_get (ky + 1) (by omega), hux_get s0.1 s0.2, hs0_eq, hry_k1_eq]
      by_cases hlt : s0.1 < ky + 1
      · split_ifs <;> omega
      · have := antitone_getElem_of_pairwise_ge hrx_pw (i := ky + 1) (j := s0.1) (by omega) s0.2
        split_ifs <;> omega
    · rw [hux_get s0.1 s0.2, hs0_eq]
      by_cases hlt : s0.1 < ky + 1
      · have := hky_pos_get s0.1 hlt; split_ifs <;> omega
      · split_ifs <;> omega

private lemma isB_base_zero {x y rx ry : List ℕ} {ax : ℕ}
    (hx_pw : x.Pairwise (· ≥ ·)) (hy_pw : y.Pairwise (· ≥ ·)) (hlen : x.length = y.length)
    (hx_eq : x = ax :: rx) (hy_eq : y = 0 :: ry) (hsum_eq : x.sum = y.sum + 2)
    (hhead_le : x[0]'(by rw [hx_eq]; simp) ≤ y[0]'(by rw [hy_eq]; simp) + 1) :
    IsHHValidList x ∧ hhResidueList x ≤ hhResidueList y := by
  have hysum0 : y.sum = 0 := by
    rw [hy_eq, List.sum_eq_zero_iff]; exact pairwise_ge_cons_zero_all (hy_eq ▸ hy_pw)
  have hax_eq1 : ax = 1 := by
    simp only [hx_eq, hy_eq, List.getElem_cons_zero] at hhead_le; by_contra hne
    have hax0 : ax = 0 := by omega
    have : x.sum = 0 := by
      rw [hx_eq, hax0, List.sum_eq_zero_iff]
      exact pairwise_ge_cons_zero_all (hax0 ▸ hx_eq ▸ hx_pw)
    omega
  subst hax_eq1; have hrx_sum : rx.sum = 1 := by rw [hx_eq, List.sum_cons] at hsum_eq; omega
  have hrx_ne : rx ≠ [] := fun h ↦ by rw [h] at hrx_sum; simp at hrx_sum
  rcases List.exists_cons_of_ne_nil hrx_ne with ⟨b, rx', hrx_eq⟩
  have hb_le1 : b ≤ 1 := by
    have := (List.pairwise_cons.mp (hx_eq ▸ hx_pw)).1 b; rw [hrx_eq] at this
    exact this List.mem_cons_self
  have hb_eq1 : b = 1 := by
    by_contra hne; have hb0 : b = 0 := by omega
    have : rx.sum = 0 := by
      rw [hrx_eq, hb0, List.sum_eq_zero_iff]
      exact pairwise_ge_cons_zero_all (hb0 ▸ hrx_eq ▸ (List.pairwise_cons.mp (hx_eq ▸ hx_pw)).2)
    omega
  subst hb_eq1
  have hrx'_0 : ∀ z ∈ rx', z = 0 :=
    List.sum_eq_zero_iff.mp (by rw [hrx_eq, List.sum_cons] at hrx_sum; omega)
  have hx_sort : sortDesc x = 1 :: 1 :: rx' := by
    rw [sortDesc_eq_self_of_pairwise hx_pw, hx_eq, hrx_eq]
  have hstep_x : hhStepList x = List.replicate (rx'.length + 1) 0 := by
    rw [hhStepList_of_head_succ_raw hx_sort, show hhStepRaw 0 (1 :: rx') =
        List.replicate (rx'.length + 1) 0 from List.eq_replicate_iff.mpr ⟨by simp, fun z hz ↦ by
          simp only [hhStepRaw, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            Nat.sub_self, List.drop_succ_cons, List.drop_zero, List.singleton_append,
            List.mem_cons] at hz
          rcases hz with rfl | hz' <;> [rfl; exact hrx'_0 z hz']⟩, sortDesc_replicate]
  refine ⟨(isHHValidList_iff_of_head_succ hx_sort).mpr
    ⟨by simp, by simp, hstep_x ▸ isHHValidList_replicate_zero _⟩, ?_⟩
  rw [hhResidueList_eq_hhStepList hx_sort, hstep_x, hhResidueList_replicate_zero,
    hhResidueList_of_head_zero ((sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq),
    ← hlen, hx_eq, hrx_eq]; simp

private lemma majorizesDesc_and_isB_aux : ∀ n : ℕ,
    (∀ x y : List ℕ, x.length = n → x.Pairwise (· ≥ ·) → y.Pairwise (· ≥ ·) → MajorizesDesc x y →
      IsHHValidList y → IsHHValidList x ∧ hhResidueList x ≤ hhResidueList y) ∧
    (∀ x y : List ℕ, x.length = n → isB x y → IsHHValidList y →
      IsHHValidList x ∧ hhResidueList x ≤ hhResidueList y) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  have hlift : ∀ {x y rx ry : List ℕ} {kx ky : ℕ}, x.length = n →
      x.Pairwise (· ≥ ·) → y.Pairwise (· ≥ ·) → x = (kx + 1) :: rx → y = (ky + 1) :: ry →
      IsHHValidList y → kx + 1 ≤ rx.length → (∀ a ∈ rx.take (kx + 1), 1 ≤ a) →
      (MajorizesDesc (hhStepList x) (hhStepList y) ∨ isB (hhStepList x) (hhStepList y)) →
      IsHHValidList x ∧ hhResidueList x ≤ hhResidueList y := by
    intro x y rx ry kx ky hxlen hx_pw hy_pw hx_eq hy_eq hy_valid hkx_le hkx_pos htrans
    have hx_sort : sortDesc x = (kx + 1) :: rx := (sortDesc_eq_self_of_pairwise hx_pw).trans hx_eq
    have hy_sort : sortDesc y = (ky + 1) :: ry := (sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq
    have hstep_y_valid := ((isHHValidList_iff_of_head_succ hy_sort).mp hy_valid).2.2
    have hstep_len : (hhStepList x).length = rx.length := by
      simp [hhStepList_of_head_succ_raw hx_sort]
    have hrx_lt : rx.length < n := by rw [← hxlen, hx_eq, List.length_cons]; omega
    have hres := htrans.elim (fun hmaj ↦ (ih rx.length hrx_lt).1 _ _ hstep_len
        (hhStepList_of_head_succ hx_sort ▸ pairwise_ge_sortDesc _)
        (hhStepList_of_head_succ hy_sort ▸ pairwise_ge_sortDesc _) hmaj hstep_y_valid)
      fun hBn ↦ (ih rx.length hrx_lt).2 _ _ hstep_len hBn hstep_y_valid
    exact ⟨(isHHValidList_iff_of_head_succ hx_sort).mpr ⟨hkx_le, hkx_pos, hres.1⟩, by
      rw [hhResidueList_eq_hhStepList hx_sort, hhResidueList_eq_hhStepList hy_sort]; exact hres.2⟩
  have hB_step : ∀ x y : List ℕ, x.length = n → isB x y → IsHHValidList y →
      IsHHValidList x ∧ hhResidueList x ≤ hhResidueList y := by
    intro x y hxlen ⟨hx_pw, hy_pw, hlen, h0, hsum_eq, hpt, hhead_le, htail_wit⟩ hy_valid
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h0) with ⟨ax, rx, hx_eq⟩
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < y.length)) with
      ⟨ay, ry, hy_eq⟩
    cases ay with
    | zero => exact isB_base_zero hx_pw hy_pw hlen hx_eq hy_eq hsum_eq hhead_le
    | succ ky =>
      have hax_cases : ax = ky + 1 ∨ ax = ky + 2 := by
        have := hpt 0 h0; simp only [hx_eq, hy_eq, List.getElem_cons_zero] at this hhead_le; omega
      have hy_sort : sortDesc y = (ky + 1) :: ry := (sortDesc_eq_self_of_pairwise hy_pw).trans hy_eq
      obtain ⟨hky_le, hky_pos, _⟩ := (isHHValidList_iff_of_head_succ hy_sort).mp hy_valid
      obtain ⟨hky_lt_y, tw, htw_lt_x, htw_diff, htw_le⟩ := htail_wit (by simp [hy_eq])
      rcases hax_cases with rfl | rfl
      · obtain ⟨h1, h2, h3⟩ := isB_step_pos_eq hx_pw hy_pw hlen hx_eq hy_eq hsum_eq hpt hky_le
          hky_pos hky_lt_y htw_lt_x htw_diff htw_le
        exact hlift hxlen hx_pw hy_pw hx_eq hy_eq hy_valid h1 h2 (Or.inr h3)
      · obtain ⟨h1, h2, h3⟩ := isB_step_pos_succ hx_pw hy_pw hlen hx_eq hy_eq hsum_eq hpt hky_le
          hky_pos hky_lt_y htw_lt_x htw_diff htw_le
        exact hlift hxlen hx_pw hy_pw hx_eq hy_eq hy_valid h1 h2 (Or.inl h3)
  have hA1_step : ∀ x y : List ℕ, x.length = n → IsDescUnitTransfer x y → IsHHValidList y →
      IsHHValidList x ∧ hhResidueList x ≤ hhResidueList y := by
    intro x y hxlen hA hy_v
    obtain ⟨hx_pw, hy_pw, hlen, i, j, hi, hj, hij, hxj_pos, _, _, hy_def⟩ :=
      (isDescUnitTransfer_def x y).mp hA
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < x.length)) with
      ⟨ax, rx, hx_eq⟩
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < y.length)) with
      ⟨ay, ry, hy_eq⟩
    have hax_pos : 1 ≤ ax := by
      have := antitone_getElem_of_pairwise_ge hx_pw (Nat.zero_le j) hj
      have : x[0]'(by omega) = ax := by simp [hx_eq]
      omega
    have hay_pos : 1 ≤ ay := by
      have h0 := hy_def 0 (by omega); simp only [hx_eq, hy_eq, List.getElem_cons_zero] at h0
      split_ifs at h0 <;> omega
    obtain ⟨kx, rfl⟩ : ∃ kx, ax = kx + 1 := ⟨ax - 1, by omega⟩
    obtain ⟨ky, rfl⟩ : ∃ ky, ay = ky + 1 := ⟨ay - 1, by omega⟩
    obtain ⟨h1, h2, h3⟩ := isA1_step_pos hA hy_v hx_eq hy_eq
    exact hlift hxlen hx_pw hy_pw hx_eq hy_eq hy_v h1 h2 h3
  refine ⟨fun x y hxlen hx_pw hy_pw hmaj hy_valid ↦
    majorizesDesc_induction_unitTransfer
      (P := fun a b ↦ a.length = n → IsHHValidList b →
        IsHHValidList a ∧ hhResidueList a ≤ hhResidueList b)
      (fun _ _ _ ha_val ↦ ⟨ha_val, le_rfl⟩)
      (fun a a' _ hA1 _ ih_tail halen hb_val ↦ by
        obtain ⟨ha'_val, hres_tail⟩ :=
          ih_tail (hA1.majorizesDesc.length_eq.symm.trans halen) hb_val
        obtain ⟨ha_val, hres_head⟩ := hA1_step a a' halen hA1 ha'_val
        exact ⟨ha_val, hres_head.trans hres_tail⟩)
      hx_pw hy_pw hmaj hxlen hy_valid, hB_step⟩

/-- Downward closure of Havel–Hakimi validity under descending majorization: if
`MajorizesDesc L₁ L₂` and `L₂` is Havel–Hakimi valid, then `L₁` is Havel–Hakimi valid. -/
theorem IsHHValidList.of_majorizesDesc {L₁ L₂ : List ℕ} (hmaj : MajorizesDesc L₁ L₂)
    (hvalid : IsHHValidList L₂) : IsHHValidList L₁ :=
  (isHHValidList_sortDesc L₁).mp (((majorizesDesc_and_isB_aux (sortDesc L₁).length).1
    (sortDesc L₁) (sortDesc L₂) rfl (pairwise_ge_sortDesc L₁) (pairwise_ge_sortDesc L₂)
    (by simpa using hmaj) ((isHHValidList_sortDesc L₂).mpr hvalid)).1)

/-- **Favaron–Mahéo–Saclé majorization monotonicity of the residue**: if `MajorizesDesc L₁ L₂` and
`L₂` is Havel–Hakimi valid, then `hhResidueList L₁ ≤ hhResidueList L₂`. -/
theorem hhResidueList_le_of_majorizes {L₁ L₂ : List ℕ} (hmaj : MajorizesDesc L₁ L₂)
    (hvalid : IsHHValidList L₂) : hhResidueList L₁ ≤ hhResidueList L₂ := by
  simpa only [hhResidueList_sortDesc] using ((majorizesDesc_and_isB_aux (sortDesc L₁).length).1
    (sortDesc L₁) (sortDesc L₂) rfl (pairwise_ge_sortDesc L₁) (pairwise_ge_sortDesc L₂)
    (by simpa using hmaj) ((isHHValidList_sortDesc L₂).mpr hvalid)).2

/-- Sequence form of majorization monotonicity: if `sortDegreesDesc d₁` is majorized by
`sortDegreesDesc d₂` and `d₂` is graphical, then `seqResidue d₁ ≤ seqResidue d₂`. -/
theorem seqResidue_le_of_majorizesDesc {V W : Type*} [Fintype V] [Fintype W]
    {d₁ : V → ℕ} {d₂ : W → ℕ}
    (hmaj : MajorizesDesc (sortDegreesDesc d₁) (sortDegreesDesc d₂)) (hd₂ : IsGraphical d₂) :
    seqResidue d₁ ≤ seqResidue d₂ := by
  rw [seqResidue_def, seqResidue_def]
  exact hhResidueList_le_of_majorizes hmaj hd₂.isHHValidList_sortDegreesDesc

end SimpleGraph
