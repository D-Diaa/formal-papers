module

public import PaperLib.Combinatorics.KeyPolynomial.KohnertMatching
public import PaperLib.Combinatorics.KeyPolynomial.KohnertPlacement

/-!
# Demazure Crystal Closure on Kohnert Diagrams

This module establishes the Demazure crystal closure properties of `kohnertDiagrams α` under the
adjacent-row parenthesis-matching crystal operators `kohnertRaise r` and `kohnertLower r` from
`KohnertMatching`, using the placement characterization from `KohnertPlacement`.

Specifically:
- `kohnertDiagrams α` is closed under `kohnertRaise r` (and hence contains the `r`-string head
  `rStringHead r D` of every diagram `D ∈ kohnertDiagrams α`).
- When `α (strand r) ≤ α (strandSucc r)`, `kohnertDiagrams α` is closed under `kohnertLower r`.
- For arbitrary `α`, `kohnertDiagrams α` is closed under `kohnertLower r` at every diagram with
  `unmatchedClose r D ≠ []` (so each `r`-string fiber of `kohnertDiagrams β` is either a singleton
  head or a complete `r`-string).
- When `β (strandSucc r) < β (strand r)`, `kohnertDiagrams β ⊆ kohnertDiagrams (adjSwap β r)`, and
  every `r`-string head of `kohnertDiagrams (adjSwap β r)` lies in `kohnertDiagrams β`.

## Main declarations

- `KeyPolynomial.kohnertRaise_mem_kohnertDiagrams`,
  `KeyPolynomial.kohnertRaiseIter_mem_kohnertDiagrams`,
  `KeyPolynomial.rStringHead_mem_kohnertDiagrams`: raising closure of `kohnertDiagrams`.
- `KeyPolynomial.kohnertLower_mem_kohnertDiagrams_of_le`,
  `KeyPolynomial.kohnertLower_mem_kohnertDiagrams_of_close_ne_nil`,
  `KeyPolynomial.kohnertLowerIter_mem_kohnertDiagrams_of_le`,
  `KeyPolynomial.kohnertLowerIter_mem_kohnertDiagrams_of_close_ne_nil`: lowering closure of
  `kohnertDiagrams`.
- `KeyPolynomial.kohnertDiagrams_subset_adjSwap_of_gt`,
  `KeyPolynomial.mem_kohnertDiagrams_of_unmatchedClose_nil`: inclusion and head-matching between
  `kohnertDiagrams β` and `kohnertDiagrams (adjSwap β r)`.
-/

@[expose] public section

namespace KeyPolynomial

open TauCeti.BraidGroup

section CrystalClosure

variable {n : ℕ}

private lemma lt_strandSucc_iff_le_strand {r : Fin (n - 1)} {x : Fin n} :
    x < strandSucc r ↔ x ≤ strand r := by
  simp only [Fin.lt_def, Fin.le_def, val_strand, val_strandSucc]; omega

private lemma strand_lt_iff_strandSucc_le {r : Fin (n - 1)} {x : Fin n} :
    strand r < x ↔ strandSucc r ≤ x := by
  simp only [Fin.lt_def, Fin.le_def, val_strand, val_strandSucc]; omega

private lemma strand_lt_strandSucc (r : Fin (n - 1)) : strand r < strandSucc r :=
  lt_strandSucc_iff_le_strand.mpr le_rfl

private lemma adjSwap_apply_strand (α : Fin n → ℕ) (r : Fin (n - 1)) :
    adjSwap α r (strand r) = α (strandSucc r) := by simp [adjSwap_apply]

private lemma adjSwap_apply_strandSucc (α : Fin n → ℕ) (r : Fin (n - 1)) :
    adjSwap α r (strandSucc r) = α (strand r) := by simp [adjSwap_apply]

private lemma adjSwap_apply_of_ne {α : Fin n → ℕ} {r : Fin (n - 1)} {s : Fin n}
    (h1 : s ≠ strand r) (h2 : s ≠ strandSucc r) : adjSwap α r s = α s := by
  simp [adjSwap_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma exists_append_singleton_of_getLast?_eq_some {l : List ℕ} {c₀ : ℕ}
    (h : l.getLast? = some c₀) : ∃ op_init : List ℕ, l = op_init ++ [c₀] := by
  have hne : l ≠ [] := fun heq ↦ by simp [heq] at h
  refine ⟨l.dropLast, ?_⟩
  have hgl : l.getLast hne = c₀ := by
    rw [List.getLast?_eq_some_getLast hne] at h; exact Option.some.inj h
  rw [← hgl, List.dropLast_append_getLast hne]

/-- `kohnertDiagrams α` is closed under the crystal raising operator `kohnertRaise r`. -/
theorem kohnertRaise_mem_kohnertDiagrams {α : Fin n → ℕ} {r : Fin (n - 1)} {D D' : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (h : kohnertRaise r D = some D') :
    D' ∈ kohnertDiagrams α := by
  rw [kohnertRaise_def] at h
  cases hcl : unmatchedClose r D with
  | nil => simp [hcl] at h
  | cons d cl_tail =>
    simp only [hcl, Option.some.injEq] at h; subst h
    obtain ⟨P, hP⟩ := mem_kohnertDiagrams_iff_exists_placement.mp hD
    have hd_cl : IsCloseCol D r d := mem_unmatchedClose_isCloseCol (hcl ▸ List.mem_cons_self ..)
    obtain ⟨r₀, hd_lt, hPr₀⟩ := hP.2.1 (strandSucc r, d) hd_cl.2
    dsimp only at hd_lt hPr₀
    let S : Finset ℕ := (Finset.range (α r₀)).filter (fun c ↦ d ≤ c ∧ P r₀ c = strandSucc r)
    have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, le_rfl, hPr₀⟩
    let c_end := S.max' ⟨d, hdS⟩
    rcases Finset.mem_filter.mp (Finset.max'_mem S ⟨d, hdS⟩) with ⟨hc_end_lt, hd_le_end, hPend⟩
    rw [Finset.mem_range] at hc_end_lt
    have hPr₀_seg : ∀ c : ℕ, d ≤ c → c ≤ c_end → c < α r₀ ∧ P r₀ c = strandSucc r :=
      fun c hdc hce ↦
        ⟨lt_of_le_of_lt hce hc_end_lt,
          le_antisymm (hPr₀ ▸ hP.mono_le hdc (lt_of_le_of_lt hce hc_end_lt))
            (hPend ▸ hP.mono_le hce hc_end_lt)⟩
    have hnext_le : c_end + 1 < α r₀ → P r₀ (c_end + 1) ≤ strand r := by
      intro hlt
      have hle : P r₀ (c_end + 1) ≤ strandSucc r := hPend ▸ hP.2.2.2.2 r₀ c_end hlt
      have hne : P r₀ (c_end + 1) ≠ strandSucc r := fun heq ↦ by
        have := Finset.le_max' S (c_end + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega, heq⟩)
        omega
      exact lt_strandSucc_iff_le_strand.mp (lt_of_le_of_ne hle hne)
    have hi_seg : ∀ k : ℕ, d < k → k ≤ c_end → (strand r, k) ∈ D := by
      intro k hdk hke
      have hjk : (strandSucc r, k) ∈ D :=
        (hPr₀_seg k (by omega) hke).2 ▸ hP.1 r₀ k (hPr₀_seg k (by omega) hke).1
      have hnc : ¬ IsCloseCol D r k := not_isCloseCol_after_head_close hcl hdk (fun m hdm hmk ho ↦
        ho.2 ((hPr₀_seg m (by omega) (by omega)).2 ▸
          hP.1 r₀ m (hPr₀_seg m (by omega) (by omega)).1))
      by_contra hni; exact hnc ⟨hni, hjk⟩
    rw [mem_kohnertDiagrams_iff_exists_placement]
    refine ⟨_, isKohnertPlacement_of_move_and_swap hP (strand_ne_strandSucc r).symm hd_lt hPr₀
      hd_cl.1 (fun c ↦ d < c ∧ c ≤ c_end) (by omega)
      (fun c ⟨h1, h2⟩ ↦ ⟨(hPr₀_seg c (by omega) h2).1,
        (hPr₀_seg c (by omega) h2).2, hi_seg c h1 h2⟩)
      ?_ ?_⟩
    · intro s c hc
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, hc0 | ⟨_, h2⟩⟩
        · subst hc0; exact (strand_lt_strandSucc r).le.trans (hPr₀ ▸ hP.2.2.2.1 s c hc)
        · exact (strand_lt_strandSucc r).le.trans
            ((hPr₀_seg c (by omega) h2).2 ▸ hP.2.2.2.1 s c hc)
      · have hle : strand r ≤ s := h2.2.2 ▸ hP.2.2.2.1 s c hc
        have hne : s ≠ strand r := by
          rintro rfl
          have hPid : P (strand r) d = strand r :=
            hP.eq_self_of_le (show d ≤ c by omega) hc h2.2.2
          exact hd_cl.1 (hPid ▸ hP.1 (strand r) d (by omega))
        exact strand_lt_iff_strandSucc_le.mp (lt_of_le_of_ne hle hne.symm)
      · exact hP.2.2.2.1 s c hc
    · intro s c hc
      by_cases hsr : s = r₀
      · subst s
        by_cases hc1 : c + 1 = d ∨ (d < c + 1 ∧ c + 1 ≤ c_end) <;>
        by_cases hc0 : c = d ∨ (d < c ∧ c ≤ c_end)
        · simp only [hc1, hc0, and_self, ite_true, le_refl]
        · have hcd : c + 1 = d := by omega
          have hnot2 : ¬ ((d < c ∧ c ≤ c_end) ∧ c < α r₀ ∧ P r₀ c = strand r) := fun h ↦ by omega
          simp only [hc1, hc0, and_self, and_false, hnot2, ite_true, ite_false]
          have hstep := hP.2.2.2.2 r₀ c hc; rw [hcd, hPr₀] at hstep
          exact (strand_lt_strandSucc r).le.trans hstep
        · have hnot1 : ¬ ((d < c + 1 ∧ c + 1 ≤ c_end) ∧ c + 1 < α r₀ ∧ P r₀ (c + 1) = strand r) :=
            fun h ↦ hc1 (Or.inr h.1)
          have hce : c = c_end := by omega
          simp only [hc1, hnot1, hc0, and_self, and_false, ite_true, ite_false]
          exact hce ▸ hnext_le (hce ▸ hc)
        · have hnot1 : ¬ ((d < c + 1 ∧ c + 1 ≤ c_end) ∧ c + 1 < α r₀ ∧ P r₀ (c + 1) = strand r) :=
            fun h ↦ hc1 (Or.inr h.1)
          have hnot2 : ¬ ((d < c ∧ c ≤ c_end) ∧ c < α r₀ ∧ P r₀ c = strand r) :=
            fun h ↦ hc0 (Or.inr h.1)
          simp only [hc1, hnot1, hc0, hnot2, and_false, ite_false]
          exact hP.2.2.2.2 r₀ c hc
      · have hn1 : ¬ (s = r₀ ∧ (c + 1 = d ∨ (d < c + 1 ∧ c + 1 ≤ c_end))) := fun h ↦ hsr h.1
        have hn2 : ¬ (s = r₀ ∧ (c = d ∨ (d < c ∧ c ≤ c_end))) := fun h ↦ hsr h.1
        simp only [hn1, hn2, ite_false]
        by_cases h1 : (d < c + 1 ∧ c + 1 ≤ c_end) ∧ c + 1 < α s ∧ P s (c + 1) = strand r <;>
        by_cases h2 : (d < c ∧ c ≤ c_end) ∧ c < α s ∧ P s c = strand r
        · simp only [h1, h2, le_refl]
        · simp only [h1, h2, ite_false]
          by_cases hgt : strand r < P s c
          · exact strand_lt_iff_strandSucc_le.mp hgt
          · exfalso
            have hPsc : P s c = strand r :=
              le_antisymm (le_of_not_gt hgt) (h1.2.2 ▸ hP.2.2.2.2 s c hc)
            have hcd : c = d := by
              by_contra hne; exact h2 ⟨⟨by omega, by omega⟩, Nat.lt_of_succ_lt hc, hPsc⟩
            exact hd_cl.1 (hPsc ▸ hcd ▸ hP.1 s c (Nat.lt_of_succ_lt hc))
        · simp only [h1, h2, ite_false]
          exact (hP.2.2.2.2 s c hc).trans (h2.2.2 ▸ (strand_lt_strandSucc r).le)
        · simp only [h1, h2, ite_false]; exact hP.2.2.2.2 s c hc

/-- Iterated crystal raising preserves membership in `kohnertDiagrams α`. -/
theorem kohnertRaiseIter_mem_kohnertDiagrams {α : Fin n → ℕ} {r : Fin (n - 1)} :
    ∀ (k : ℕ) {D : Diagram n}, D ∈ kohnertDiagrams α →
      kohnertRaiseIter r k D ∈ kohnertDiagrams α := by
  intro k; induction k with
  | zero => intro D hD; exact hD
  | succ k ih =>
    intro D hD; rw [kohnertRaiseIter_succ]
    cases h : kohnertRaise r D with
    | none => exact hD
    | some D' => exact ih (kohnertRaise_mem_kohnertDiagrams hD h)

/-- The `r`-string head of any Kohnert diagram of `α` belongs to `kohnertDiagrams α`. -/
theorem rStringHead_mem_kohnertDiagrams {α : Fin n → ℕ} {r : Fin (n - 1)} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) : rStringHead r D ∈ kohnertDiagrams α :=
  kohnertRaiseIter_mem_kohnertDiagrams (unmatchedClose r D).length hD

private lemma isKohnertPlacement_lower_of_ne_strand {α : Fin n → ℕ} {r : Fin (n - 1)}
    {D : Diagram n} {P : Fin n → ℕ → Fin n} (hP : IsKohnertPlacement α D P)
    {op_init : List ℕ} {c₀ : ℕ} (hlast : unmatchedOpen r D = op_init ++ [c₀])
    {r₀ : Fin n} (hc₀ : c₀ < α r₀) (hPr₀ : P r₀ c₀ = strand r) (hr₀_ne : r₀ ≠ strand r) :
    kohnertMove D (strand r) (strandSucc r) c₀ ∈ kohnertDiagrams α := by
  have hc_op : IsOpenCol D r c₀ :=
    mem_unmatchedOpen_isOpenCol (hlast ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hr₀_ge : strandSucc r ≤ r₀ :=
    strand_lt_iff_strandSucc_le.mp (lt_of_le_of_ne (hPr₀ ▸ hP.2.2.2.1 r₀ c₀ hc₀) hr₀_ne.symm)
  let S : Finset ℕ := (Finset.range (c₀ + 1)).filter (fun c ↦ P r₀ c = strand r)
  have hcS : c₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self c₀), hPr₀⟩
  let c_start := S.min' ⟨c₀, hcS⟩
  rcases Finset.mem_filter.mp (Finset.min'_mem S ⟨c₀, hcS⟩) with ⟨hcs_lt, hPstart⟩
  rw [Finset.mem_range] at hcs_lt
  have hPr₀_seg : ∀ c : ℕ, c_start ≤ c → c ≤ c₀ → c < α r₀ ∧ P r₀ c = strand r := fun c h1 h2 ↦
    ⟨lt_of_le_of_lt h2 hc₀, le_antisymm (hPstart ▸ hP.mono_le h1 (lt_of_le_of_lt h2 hc₀))
      (hPr₀ ▸ hP.mono_le h2 hc₀)⟩
  have hprev_ge : ∀ c : ℕ, c + 1 = c_start → strandSucc r ≤ P r₀ c := by
    intro c hc1
    have hge : strand r ≤ P r₀ c := by
      have h := hP.2.2.2.2 r₀ c (by omega); rw [hc1, hPstart] at h; exact h
    have hne : P r₀ c ≠ strand r := fun heq ↦ by
      have := Finset.min'_le S c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
      omega
    exact strand_lt_iff_strandSucc_le.mp (lt_of_le_of_ne hge hne.symm)
  have hj_seg : ∀ k : ℕ, c_start ≤ k → k < c₀ → (strandSucc r, k) ∈ D := by
    intro k h1 h2
    have hik : (strand r, k) ∈ D :=
      (hPr₀_seg k h1 (by omega)).2 ▸ hP.1 r₀ k (hPr₀_seg k h1 (by omega)).1
    have hno : ¬ IsOpenCol D r k := not_isOpenCol_before_last_open hlast h2 (fun m hkm hmc hcl ↦
      hcl.1 ((hPr₀_seg m (by omega) (by omega)).2 ▸
        hP.1 r₀ m (hPr₀_seg m (by omega) (by omega)).1))
    by_contra hnj; exact hno ⟨hik, hnj⟩
  rw [mem_kohnertDiagrams_iff_exists_placement]
  refine ⟨_, isKohnertPlacement_of_move_and_swap hP (strand_ne_strandSucc r) hc₀ hPr₀ hc_op.2
    (fun c ↦ c_start ≤ c ∧ c < c₀) (by omega)
    (fun c ⟨h1, h2⟩ ↦ ⟨(hPr₀_seg c h1 (by omega)).1, (hPr₀_seg c h1 (by omega)).2, hj_seg c h1 h2⟩)
    ?_ ?_⟩
  · intro s c hc
    split_ifs with h1 h2
    · exact h1.1 ▸ hr₀_ge
    · exact (strand_lt_strandSucc r).le.trans (h2.2.2 ▸ hP.2.2.2.1 s c hc)
    · exact hP.2.2.2.1 s c hc
  · intro s c hc
    by_cases hsr : s = r₀
    · subst s
      by_cases hc1 : c + 1 = c₀ ∨ (c_start ≤ c + 1 ∧ c + 1 < c₀) <;>
      by_cases hc0 : c = c₀ ∨ (c_start ≤ c ∧ c < c₀)
      · simp only [hc1, hc0, and_self, ite_true, le_refl]
      · have hcs : c + 1 = c_start := by omega
        have hnot2 : ¬ ((c_start ≤ c ∧ c < c₀) ∧ c < α r₀ ∧ P r₀ c = strandSucc r) :=
          fun h ↦ by omega
        simp only [hc1, hc0, and_self, and_false, hnot2, ite_true, ite_false]
        exact hprev_ge c hcs
      · have hnot1 :
            ¬ ((c_start ≤ c + 1 ∧ c + 1 < c₀) ∧ c + 1 < α r₀ ∧ P r₀ (c + 1) = strandSucc r) :=
          fun h ↦ hc1 (Or.inr h.1)
        have hcc : c = c₀ := by omega
        simp only [hc1, hnot1, hc0, and_self, and_false, ite_true, ite_false]
        subst hcc; exact (hPr₀ ▸ hP.2.2.2.2 r₀ c hc).trans (strand_lt_strandSucc r).le
      · have hnot1 :
            ¬ ((c_start ≤ c + 1 ∧ c + 1 < c₀) ∧ c + 1 < α r₀ ∧ P r₀ (c + 1) = strandSucc r) :=
          fun h ↦ hc1 (Or.inr h.1)
        have hnot2 : ¬ ((c_start ≤ c ∧ c < c₀) ∧ c < α r₀ ∧ P r₀ c = strandSucc r) :=
          fun h ↦ hc0 (Or.inr h.1)
        simp only [hc1, hnot1, hc0, hnot2, and_false, ite_false]
        exact hP.2.2.2.2 r₀ c hc
    · have hn1 : ¬ (s = r₀ ∧ (c + 1 = c₀ ∨ (c_start ≤ c + 1 ∧ c + 1 < c₀))) := fun h ↦ hsr h.1
      have hn2 : ¬ (s = r₀ ∧ (c = c₀ ∨ (c_start ≤ c ∧ c < c₀))) := fun h ↦ hsr h.1
      simp only [hn1, hn2, ite_false]
      by_cases h1 : (c_start ≤ c + 1 ∧ c + 1 < c₀) ∧ c + 1 < α s ∧ P s (c + 1) = strandSucc r <;>
      by_cases h2 : (c_start ≤ c ∧ c < c₀) ∧ c < α s ∧ P s c = strandSucc r
      · simp only [h1, h2, le_refl]
      · simp only [h1, h2, ite_false]
        exact (strand_lt_strandSucc r).le.trans (h1.2.2 ▸ hP.2.2.2.2 s c hc)
      · simp only [h1, h2, ite_false]
        by_cases hlt : P s (c + 1) < strandSucc r
        · exact lt_strandSucc_iff_le_strand.mp hlt
        · exfalso
          have hPsc1 : P s (c + 1) = strandSucc r :=
            le_antisymm (h2.2.2 ▸ hP.2.2.2.2 s c hc) (le_of_not_gt hlt)
          have hcc : c + 1 = c₀ := by by_contra hne; exact h1 ⟨⟨by omega, by omega⟩, hc, hPsc1⟩
          exact hc_op.2 (hPsc1 ▸ hcc ▸ hP.1 s (c + 1) hc)
      · simp only [h1, h2, ite_false]; exact hP.2.2.2.2 s c hc

/-- When `α (strand r) ≤ α (strandSucc r)`, `kohnertDiagrams α` is closed under `kohnertLower r`. -/
theorem kohnertLower_mem_kohnertDiagrams_of_le {α : Fin n → ℕ} {r : Fin (n - 1)}
    (hle : α (strand r) ≤ α (strandSucc r)) {D D' : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (h : kohnertLower r D = some D') :
    D' ∈ kohnertDiagrams α := by
  rw [kohnertLower_def] at h
  cases hlast : (unmatchedOpen r D).getLast? with
  | none => simp [hlast] at h
  | some c₀ =>
    simp only [hlast, Option.some.injEq] at h; subst h
    obtain ⟨op_init, hop⟩ := exists_append_singleton_of_getLast?_eq_some hlast
    obtain ⟨P, hP⟩ := mem_kohnertDiagrams_iff_exists_placement.mp hD
    let i := strand r; let j := strandSucc r
    let Swap : ℕ → Prop := fun c ↦ c < α i ∧ P j c < P i c
    let Q : Fin n → ℕ → Fin n := fun s c ↦ if Swap c then P (Equiv.swap i j s) c else P s c
    have hQi : ∀ k < α i, Q i k = min (P i k) (P j k) := fun k hk ↦ by
      by_cases hlt : P j k < P i k
      · simp [Q, Swap, hk, hlt, hlt.le]
      · simp [Q, Swap, hk, hlt, le_of_not_gt hlt]
    have hQj : ∀ k < α i, Q j k = max (P i k) (P j k) := fun k hk ↦ by
      by_cases hlt : P j k < P i k
      · simp [Q, Swap, hk, hlt, hlt.le]
      · simp [Q, Swap, hk, hlt, le_of_not_gt hlt]
    have hQ : IsKohnertPlacement α D Q := by
      refine isKohnertPlacement_of_swap_pair hP Swap
        (fun c hc ↦ ⟨hc.1, lt_of_lt_of_le hc.1 hle⟩) ?_ ?_
      · intro s c hc
        split_ifs with hsc
        · by_cases hsi : s = i
          · subst s; rw [Equiv.swap_apply_left]; exact hsc.2.le.trans (hP.2.2.2.1 i c hc)
          · by_cases hsj : s = j
            · subst s; rw [Equiv.swap_apply_right]
              exact (hP.2.2.2.1 i c hsc.1).trans (strand_lt_strandSucc r).le
            · rw [Equiv.swap_apply_of_ne_of_ne hsi hsj]; exact hP.2.2.2.1 s c hc
        · exact hP.2.2.2.1 s c hc
      · intro s c hc
        by_cases hsi : s = i
        · subst s; change Q i (c + 1) ≤ Q i c
          rw [hQi (c + 1) hc, hQi c (Nat.lt_of_succ_lt hc)]
          exact min_le_min (hP.2.2.2.2 i c hc) (hP.2.2.2.2 j c (lt_of_lt_of_le hc hle))
        · by_cases hsj : s = j
          · subst s; change Q j (c + 1) ≤ Q j c
            by_cases hcM : c + 1 < α i
            · rw [hQj (c + 1) hcM, hQj c (Nat.lt_of_succ_lt hcM)]
              exact max_le_max (hP.2.2.2.2 i c hcM) (hP.2.2.2.2 j c hc)
            · have hQ1 : Q j (c + 1) = P j (c + 1) := by
                simp [Q, show ¬ Swap (c + 1) from fun h ↦ hcM h.1]
              rw [hQ1]
              by_cases hcM0 : c < α i
              · rw [hQj c hcM0]; exact (hP.2.2.2.2 j c hc).trans (le_max_right _ _)
              · have hQ0 : Q j c = P j c := by simp [Q, show ¬ Swap c from fun h ↦ hcM0 h.1]
                rw [hQ0]; exact hP.2.2.2.2 j c hc
          · have hsw : Equiv.swap i j s = s := Equiv.swap_apply_of_ne_of_ne hsi hsj
            change (if Swap (c + 1) then P (Equiv.swap i j s) (c + 1) else P s (c + 1)) ≤
              (if Swap c then P (Equiv.swap i j s) c else P s c)
            simp only [hsw, ite_self]; exact hP.2.2.2.2 s c hc
    have hc_op : IsOpenCol D r c₀ :=
      mem_unmatchedOpen_isOpenCol (hop ▸ List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨r₀, hc₀, hQr₀⟩ := hQ.2.1 (i, c₀) hc_op.1
    dsimp only at hc₀ hQr₀
    have hr₀_ne : r₀ ≠ i := by
      rintro rfl
      have hmin : min (P i c₀) (P j c₀) = i := (hQi c₀ hc₀).symm.trans hQr₀
      have hPi : P i c₀ = i :=
        le_antisymm (hP.2.2.2.1 i c₀ hc₀) (calc i = min (P i c₀) (P j c₀) := hmin.symm
          _ ≤ P i c₀ := min_le_left _ _)
      have hc₀_j : c₀ < α j := lt_of_lt_of_le hc₀ hle
      have hPj_ne : P j c₀ ≠ i := fun heq ↦
        strand_ne_strandSucc r (hP.2.2.1 c₀ i j hc₀ hc₀_j (hPi.trans heq.symm))
      have hPj_ge : i ≤ P j c₀ := calc i = min (P i c₀) (P j c₀) := hmin.symm
        _ ≤ P j c₀ := min_le_right _ _
      have hPj : P j c₀ = j := le_antisymm (hP.2.2.2.1 j c₀ hc₀_j)
        (strand_lt_iff_strandSucc_le.mp (lt_of_le_of_ne hPj_ge hPj_ne.symm))
      exact hc_op.2 (by have h := hP.1 j c₀ hc₀_j; rw [hPj] at h; exact h)
    exact isKohnertPlacement_lower_of_ne_strand hQ hop hc₀ hQr₀ hr₀_ne

/-- If `D ∈ kohnertDiagrams α` has at least one unmatched closing column at `r`, then
`kohnertDiagrams α` is closed under `kohnertLower r` at `D`. -/
theorem kohnertLower_mem_kohnertDiagrams_of_close_ne_nil {α : Fin n → ℕ} {r : Fin (n - 1)}
    {D D' : Diagram n} (hD : D ∈ kohnertDiagrams α) (hcl : unmatchedClose r D ≠ [])
    (h : kohnertLower r D = some D') : D' ∈ kohnertDiagrams α := by
  rw [kohnertLower_def] at h
  cases hlast : (unmatchedOpen r D).getLast? with
  | none => simp [hlast] at h
  | some c₀ =>
    simp only [hlast, Option.some.injEq] at h; subst h
    obtain ⟨op_init, hop⟩ := exists_append_singleton_of_getLast?_eq_some hlast
    obtain ⟨P, hP⟩ := mem_kohnertDiagrams_iff_exists_placement.mp hD
    have hc_mem : c₀ ∈ unmatchedOpen r D :=
      hop ▸ List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨r₀, hc₀, hPr₀⟩ := hP.2.1 (strand r, c₀) (mem_unmatchedOpen_isOpenCol hc_mem).1
    dsimp only at hc₀ hPr₀
    have hr₀_ne : r₀ ≠ strand r := by
      rintro rfl
      rcases List.exists_cons_of_ne_nil hcl with ⟨d, _, hd⟩
      have hd_mem : d ∈ unmatchedClose r D := hd ▸ List.mem_cons_self ..
      have hdc : d < c₀ := unmatchedClose_lt_unmatchedOpen hd_mem hc_mem
      have hPid : P (strand r) d = strand r := hP.eq_self_of_le hdc.le hc₀ hPr₀
      exact (mem_unmatchedClose_isCloseCol hd_mem).1 (hPid ▸ hP.1 (strand r) d (lt_trans hdc hc₀))
    exact isKohnertPlacement_lower_of_ne_strand hP hop hc₀ hPr₀ hr₀_ne

/-- When `α (strand r) ≤ α (strandSucc r)`, iterated lowering preserves `kohnertDiagrams α`. -/
theorem kohnertLowerIter_mem_kohnertDiagrams_of_le {α : Fin n → ℕ} {r : Fin (n - 1)}
    (hle : α (strand r) ≤ α (strandSucc r)) :
    ∀ (k : ℕ) {D : Diagram n}, D ∈ kohnertDiagrams α →
      kohnertLowerIter r k D ∈ kohnertDiagrams α := by
  intro k; induction k with
  | zero => intro D hD; exact hD
  | succ k ih =>
    intro D hD; rw [kohnertLowerIter_succ]
    cases h : kohnertLower r D with
    | none => exact hD
    | some D' => exact ih (kohnertLower_mem_kohnertDiagrams_of_le hle hD h)

/-- Iterated lowering from any `D ∈ kohnertDiagrams α` with `unmatchedClose r D ≠ []` stays inside
`kohnertDiagrams α` for every `k ≤ (unmatchedOpen r D).length`. -/
theorem kohnertLowerIter_mem_kohnertDiagrams_of_close_ne_nil {α : Fin n → ℕ} {r : Fin (n - 1)} :
    ∀ (k : ℕ) {D : Diagram n}, D ∈ kohnertDiagrams α → unmatchedClose r D ≠ [] →
      k ≤ (unmatchedOpen r D).length → kohnertLowerIter r k D ∈ kohnertDiagrams α := by
  intro k; induction k with
  | zero => intro D hD _ _; exact hD
  | succ k ih =>
    intro D hD hcl hk
    have hne : unmatchedOpen r D ≠ [] := fun h ↦ by simp [h] at hk
    cases hlast : (unmatchedOpen r D).getLast? with
    | none => exact absurd hlast (by rw [List.getLast?_eq_some_getLast hne]; simp)
    | some c₀ =>
      obtain ⟨op_init, hop⟩ := exists_append_singleton_of_getLast?_eq_some hlast
      have hlow : kohnertLower r D = some (kohnertMove D (strand r) (strandSucc r) c₀) := by
        rw [kohnertLower_def, hlast]
      set D' := kohnertMove D (strand r) (strandSucc r) c₀
      have hpair := rPairing_kohnertLower hop rfl
      have hcl' : unmatchedClose r D' ≠ [] := by
        have h1 : unmatchedClose r D' = c₀ :: unmatchedClose r D := congrArg Prod.fst hpair
        rw [h1]; exact List.cons_ne_nil c₀ _
      have hk' : k ≤ (unmatchedOpen r D').length := by
        have h2 : unmatchedOpen r D' = op_init := congrArg Prod.snd hpair
        rw [h2]; rw [hop, List.length_append, List.length_singleton] at hk; omega
      rw [kohnertLowerIter_succ, hlow]; dsimp only
      exact ih (kohnertLower_mem_kohnertDiagrams_of_close_ne_nil hD hcl hlow) hcl' hk'

/-- If `β (strandSucc r) < β (strand r)`, then every Kohnert diagram of `β` is also a Kohnert
diagram of `adjSwap β r`. -/
theorem kohnertDiagrams_subset_adjSwap_of_gt {β : Fin n → ℕ} {r : Fin (n - 1)}
    (hgt : β (strandSucc r) < β (strand r)) :
    kohnertDiagrams β ⊆ kohnertDiagrams (adjSwap β r) := by
  intro D hD
  obtain ⟨P, hP⟩ := mem_kohnertDiagrams_iff_exists_placement.mp hD
  let i := strand r; let j := strandSucc r
  have hij : i ≠ j := strand_ne_strandSucc r
  have hαi : adjSwap β r i = β j := adjSwap_apply_strand β r
  have hαj : adjSwap β r j = β i := adjSwap_apply_strandSucc β r
  let Q : Fin n → ℕ → Fin n := fun s c ↦
    if s = i then min (P i c) (P j c)
    else if s = j then (if c < β j then max (P i c) (P j c) else P i c)
    else P s c
  let φ : ℕ → Equiv.Perm (Fin n) := fun c ↦
    if c < β j ∧ P i c ≤ P j c then Equiv.refl _ else Equiv.swap i j
  have hφ : ∀ c s, c < adjSwap β r s → c < β (φ c s) ∧ Q s c = P (φ c s) c := by
    intro c s hs
    by_cases hsi : s = i
    · subst s; rw [hαi] at hs; dsimp only [φ, Q]
      by_cases hle : P i c ≤ P j c
      · simp only [hs, hle, and_self, ite_true, Equiv.refl_apply, min_eq_left hle, and_true]
        exact lt_trans hs hgt
      · simp only [hs, hle, and_false, ite_true, ite_false, Equiv.swap_apply_left,
          min_eq_right (le_of_not_ge hle), and_self]
    · by_cases hsj : s = j
      · subst s; rw [hαj] at hs; dsimp only [φ, Q]
        by_cases hcj : c < β j
        · by_cases hle : P i c ≤ P j c
          · simp only [hcj, hle, and_self, hij.symm, ite_false, ite_true, Equiv.refl_apply,
              max_eq_right hle]
          · simp only [hcj, hle, and_false, hij.symm, ite_false, ite_true, Equiv.swap_apply_right,
              max_eq_left (le_of_not_ge hle), and_true]
            exact hs
        · simp only [hcj, false_and, hij.symm, ite_false, ite_true, Equiv.swap_apply_right,
            and_true]
          exact hs
      · have hne : Equiv.swap i j s = s := Equiv.swap_apply_of_ne_of_ne hsi hsj
        have hφs : φ c s = s := by dsimp only [φ]; split_ifs <;> simp [hne]
        rw [adjSwap_apply_of_ne hsi hsj] at hs
        rw [hφs]; exact ⟨hs, by simp [Q, hsi, hsj]⟩
  have hφ_symm : ∀ c s, c < β s → c < adjSwap β r (φ c s) := by
    intro c s hs
    by_cases hsi : s = i
    · subst s; dsimp only [φ]; split_ifs with hc
      · rw [Equiv.refl_apply, hαi]; exact hc.1
      · rw [Equiv.swap_apply_left, hαj]; exact hs
    · by_cases hsj : s = j
      · subst s; dsimp only [φ]; split_ifs with hc
        · rw [Equiv.refl_apply, hαj]; exact lt_trans hs hgt
        · rw [Equiv.swap_apply_right, hαi]; exact hs
      · have hne : Equiv.swap i j s = s := Equiv.swap_apply_of_ne_of_ne hsi hsj
        have hφs : φ c s = s := by dsimp only [φ]; split_ifs <;> simp [hne]
        rw [hφs, adjSwap_apply_of_ne hsi hsj]; exact hs
  have hφ_inv : ∀ c s, φ c (φ c s) = s := fun c s ↦ by
    dsimp only [φ]; split_ifs <;> simp
  rw [mem_kohnertDiagrams_iff_exists_placement]
  refine ⟨Q, fun s c hc ↦ (hφ c s hc).2 ▸ hP.1 (φ c s) c (hφ c s hc).1,
    fun ⟨row, c⟩ hp ↦ by
      rcases hP.2.1 (row, c) hp with ⟨s, hcs, hPs⟩
      refine ⟨φ c s, hφ_symm c s hcs, ?_⟩
      rw [(hφ c (φ c s) (hφ_symm c s hcs)).2, hφ_inv, hPs],
    fun c s₁ s₂ h1 h2 heq ↦ (φ c).injective (hP.2.2.1 c _ _ (hφ c s₁ h1).1 (hφ c s₂ h2).1
      ((hφ c s₁ h1).2.symm.trans (heq.trans (hφ c s₂ h2).2))), ?_, ?_⟩
  · intro s c hc
    dsimp only [Q]
    by_cases hsi : s = i
    · subst s; rw [hαi] at hc; simp only [ite_true]
      exact (min_le_left _ _).trans (hP.2.2.2.1 i c (lt_trans hc hgt))
    · by_cases hsj : s = j
      · subst s; rw [hαj] at hc; simp only [hij.symm, ite_false, ite_true]
        split_ifs with hcj
        · exact max_le ((hP.2.2.2.1 i c hc).trans (strand_lt_strandSucc r).le) (hP.2.2.2.1 j c hcj)
        · exact (hP.2.2.2.1 i c hc).trans (strand_lt_strandSucc r).le
      · rw [adjSwap_apply_of_ne hsi hsj] at hc
        simp only [hsi, hsj, ite_false]; exact hP.2.2.2.1 s c hc
  · intro s c hc
    dsimp only [Q]
    by_cases hsi : s = i
    · subst s; rw [hαi] at hc; simp only [ite_true]
      exact min_le_min (hP.2.2.2.2 i c (lt_trans hc hgt)) (hP.2.2.2.2 j c hc)
    · by_cases hsj : s = j
      · subst s; rw [hαj] at hc; simp only [hij.symm, ite_false, ite_true]
        split_ifs with hc1 hc0
        · exact max_le_max (hP.2.2.2.2 i c hc) (hP.2.2.2.2 j c hc1)
        · omega
        · exact (hP.2.2.2.2 i c hc).trans (le_max_left _ _)
        · exact hP.2.2.2.2 i c hc
      · rw [adjSwap_apply_of_ne hsi hsj] at hc
        simp only [hsi, hsj, ite_false]; exact hP.2.2.2.2 s c hc

private lemma exists_placement_j_fixed_implies_i_fixed {α : Fin n → ℕ} {r : Fin (n - 1)}
    {D : Diagram n} (hD : D ∈ kohnertDiagrams α) (hcl : unmatchedClose r D = []) :
    ∃ Q : Fin n → ℕ → Fin n, IsKohnertPlacement α D Q ∧
      ∀ c : ℕ, c < α (strandSucc r) → Q (strandSucc r) c = strandSucc r →
        c < α (strand r) ∧ Q (strand r) c = strand r := by
  let i := strand r; let j := strandSucc r
  suffices hmain : ∀ m : ℕ, ∀ P : Fin n → ℕ → Fin n, IsKohnertPlacement α D P →
      ((Finset.range (α j)).filter (fun c ↦ P j c = j)).card = m →
      ∃ Q : Fin n → ℕ → Fin n, IsKohnertPlacement α D Q ∧
        ∀ c : ℕ, c < α j → Q j c = j → c < α i ∧ Q i c = i by
    obtain ⟨P, hP⟩ := mem_kohnertDiagrams_iff_exists_placement.mp hD
    exact hmain _ P hP rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P hP hm
    let S : Finset ℕ := (Finset.range (α j)).filter (fun c ↦ P j c = j)
    by_cases hS : S.Nonempty
    · let c₀ := S.max' hS
      rcases Finset.mem_filter.mp (Finset.max'_mem S hS) with ⟨hc₀_lt, hPj0⟩
      rw [Finset.mem_range] at hc₀_lt
      have hPj_le : ∀ k : ℕ, k ≤ c₀ → k < α j ∧ P j k = j := fun k hk ↦
        ⟨lt_of_le_of_lt hk hc₀_lt, hP.eq_self_of_le hk hc₀_lt hPj0⟩
      have hnc : ¬ IsCloseCol D r c₀ := not_isCloseCol_of_unmatchedClose_nil hcl (fun k hkc ho ↦
        ho.2 (by have h := hP.1 j k (hPj_le k hkc.le).1; rw [(hPj_le k hkc.le).2] at h; exact h))
      have hi_c₀ : (i, c₀) ∈ D := by
        by_contra hni; apply hnc
        exact ⟨hni, by have h := hP.1 j c₀ hc₀_lt; rw [hPj0] at h; exact h⟩
      obtain ⟨r_c, hc₀_rc, hPrc⟩ := hP.2.1 (i, c₀) hi_c₀
      dsimp only at hc₀_rc hPrc
      by_cases hrc_i : r_c = i
      · subst r_c
        refine ⟨P, hP, fun c hc hPjc ↦ ?_⟩
        have hcle := Finset.le_max' S c (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hPjc⟩)
        exact ⟨lt_of_le_of_lt hcle hc₀_rc, hP.eq_self_of_le hcle hc₀_rc hPrc⟩
      · have hrc_ne_j : r_c ≠ j := fun h ↦ strand_ne_strandSucc r (hPrc.symm.trans (h ▸ hPj0))
        have hj_lt_rc : j < r_c := by
          have hle_rc : i ≤ r_c := by rw [← hPrc]; exact hP.2.2.2.1 r_c c₀ hc₀_rc
          have hj_le : j ≤ r_c :=
            strand_lt_iff_strandSucc_le.mp (lt_of_le_of_ne hle_rc (Ne.symm hrc_i))
          exact lt_of_le_of_ne hj_le hrc_ne_j.symm
        let T : Finset ℕ := (Finset.range (c₀ + 1)).filter (fun c ↦ P r_c c = i)
        have hcT : c₀ ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self c₀), hPrc⟩
        let c₁ := T.min' ⟨c₀, hcT⟩
        rcases Finset.mem_filter.mp (Finset.min'_mem T ⟨c₀, hcT⟩) with ⟨hc₁_lt, hPrc1⟩
        rw [Finset.mem_range] at hc₁_lt
        have hPrc_seg : ∀ c : ℕ, c₁ ≤ c → c ≤ c₀ → c < α r_c ∧ P r_c c = i := fun c h1 h2 ↦
          ⟨lt_of_le_of_lt h2 hc₀_rc,
            le_antisymm (hPrc1 ▸ hP.mono_le h1 (lt_of_le_of_lt h2 hc₀_rc))
              (hPrc ▸ hP.mono_le h2 hc₀_rc)⟩
        have hprev_ge : ∀ c : ℕ, c + 1 = c₁ → j ≤ P r_c c := by
          intro c hc1
          have hge : i ≤ P r_c c := by
            have h := hP.2.2.2.2 r_c c (by omega); rw [hc1, hPrc1] at h; exact h
          have hne : P r_c c ≠ i := fun heq ↦ by
            have := Finset.min'_le T c
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩)
            omega
          exact strand_lt_iff_strandSucc_le.mp (lt_of_le_of_ne hge hne.symm)
        have hnext_j : c₀ + 1 < α j → P j (c₀ + 1) ≤ i := by
          intro hlt
          have hle : P j (c₀ + 1) ≤ j := by
            have h := hP.2.2.2.2 j c₀ hlt; rw [hPj0] at h; exact h
          have hne : P j (c₀ + 1) ≠ j := fun heq ↦ by
            have := Finset.le_max' S (c₀ + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, heq⟩)
            omega
          exact lt_strandSucc_iff_le_strand.mp (lt_of_le_of_ne hle hne)
        let Swap : ℕ → Prop := fun c ↦ c₁ ≤ c ∧ c ≤ c₀
        let P' : Fin n → ℕ → Fin n := fun s c ↦ if Swap c then P (Equiv.swap j r_c s) c else P s c
        have hP' : IsKohnertPlacement α D P' := by
          refine isKohnertPlacement_of_swap_pair hP Swap
            (fun c ⟨_, h2⟩ ↦ ⟨lt_of_le_of_lt h2 hc₀_lt, lt_of_le_of_lt h2 hc₀_rc⟩) ?_ ?_
          · intro s c hc
            split_ifs with hsc
            · by_cases hsj : s = j
              · subst s; rw [Equiv.swap_apply_left, (hPrc_seg c hsc.1 hsc.2).2]
                exact (strand_lt_strandSucc r).le
              · by_cases hsr : s = r_c
                · subst s; rw [Equiv.swap_apply_right, (hPj_le c hsc.2).2]; exact hj_lt_rc.le
                · rw [Equiv.swap_apply_of_ne_of_ne hsj hsr]; exact hP.2.2.2.1 s c hc
            · exact hP.2.2.2.1 s c hc
          · intro s c hc
            by_cases hsj : s = j
            · subst s
              by_cases h1 : Swap (c + 1) <;> by_cases h2 : Swap c
              · simp only [h1, h2, ite_true, Equiv.swap_apply_left,
                  (hPrc_seg (c + 1) h1.1 h1.2).2, (hPrc_seg c h2.1 h2.2).2, le_refl]
              · simp only [h1, h2, ite_true, ite_false, Equiv.swap_apply_left,
                  (hPrc_seg (c + 1) h1.1 h1.2).2, (hPj_le c (by omega)).2]
                exact (strand_lt_strandSucc r).le
              · have hce : c = c₀ := by omega
                simp only [h1, h2, ite_true, ite_false, Equiv.swap_apply_left,
                  (hPrc_seg c h2.1 h2.2).2]
                exact hce ▸ hnext_j (hce ▸ hc)
              · simp only [h1, h2, ite_false]; exact hP.2.2.2.2 j c hc
            · by_cases hsr : s = r_c
              · subst s
                by_cases h1 : Swap (c + 1) <;> by_cases h2 : Swap c
                · simp only [h1, h2, ite_true, Equiv.swap_apply_right,
                    (hPj_le (c + 1) h1.2).2, (hPj_le c h2.2).2, le_refl]
                · simp only [h1, h2, ite_true, ite_false, Equiv.swap_apply_right,
                    (hPj_le (c + 1) h1.2).2]
                  exact hprev_ge c (by omega)
                · have hce : c = c₀ := by omega
                  simp only [h1, h2, ite_true, ite_false, Equiv.swap_apply_right,
                    (hPj_le c h2.2).2]
                  have hstep := hP.2.2.2.2 r_c c hc; rw [hce, hPrc] at hstep
                  exact hce.symm ▸ (hstep.trans (strand_lt_strandSucc r).le)
                · simp only [h1, h2, ite_false]; exact hP.2.2.2.2 r_c c hc
              · have hsw : Equiv.swap j r_c s = s := Equiv.swap_apply_of_ne_of_ne hsj hsr
                simp only [hsw, ite_self]; exact hP.2.2.2.2 s c hc
        have hcard_lt : ((Finset.range (α j)).filter (fun c ↦ P' j c = j)).card < m := by
          rw [← hm]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro c hc
            rcases Finset.mem_filter.mp hc with ⟨hclt, hP'c⟩
            refine Finset.mem_filter.mpr ⟨hclt, ?_⟩
            dsimp only [P'] at hP'c
            split_ifs at hP'c with hsc
            · rw [Equiv.swap_apply_left, (hPrc_seg c hsc.1 hsc.2).2] at hP'c
              exact absurd hP'c (strand_ne_strandSucc r)
            · exact hP'c
          · intro heq
            have hc₀_in : c₀ ∈ (Finset.range (α j)).filter (fun c ↦ P' j c = j) := by
              rw [heq]; exact Finset.max'_mem S hS
            have hP'0 : P' j c₀ = j := (Finset.mem_filter.mp hc₀_in).2
            have hsw0 : Swap c₀ := ⟨by omega, le_rfl⟩
            simp only [P', hsw0, ite_true, Equiv.swap_apply_left, hPrc] at hP'0
            exact strand_ne_strandSucc r hP'0
        exact ih _ hcard_lt P' hP' rfl
    · refine ⟨P, hP, fun c hc hPjc ↦ ?_⟩
      exact False.elim (hS ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hPjc⟩⟩)

/-- If `β (strandSucc r) < β (strand r)` and `D ∈ kohnertDiagrams (adjSwap β r)` is an `r`-string
head (`unmatchedClose r D = []`), then `D ∈ kohnertDiagrams β`. -/
theorem mem_kohnertDiagrams_of_unmatchedClose_nil {β : Fin n → ℕ} {r : Fin (n - 1)}
    (hgt : β (strandSucc r) < β (strand r)) {D : Diagram n}
    (hD : D ∈ kohnertDiagrams (adjSwap β r)) (hcl : unmatchedClose r D = []) :
    D ∈ kohnertDiagrams β := by
  let i := strand r; let j := strandSucc r
  have hij : i ≠ j := strand_ne_strandSucc r
  have hαi : adjSwap β r i = β j := adjSwap_apply_strand β r
  have hαj : adjSwap β r j = β i := adjSwap_apply_strandSucc β r
  obtain ⟨Q, hQ, hfix⟩ := exists_placement_j_fixed_implies_i_fixed hD hcl
  have hQ_tail_le : ∀ c : ℕ, β j ≤ c → c < β i → Q j c ≤ i := fun c _ h2 ↦
    lt_strandSucc_iff_le_strand.mp (lt_of_le_of_ne (hQ.2.2.2.1 j c (by rw [hαj]; exact h2))
      fun heq ↦ by have := (hfix c (by rw [hαj]; exact h2) heq).1; rw [hαi] at this; omega)
  let Swap : ℕ → Prop := fun c ↦ c < β j ∧ Q j c ≠ j ∧ Q i c < Q j c
  let P' : Fin n → ℕ → Fin n := fun s c ↦
    if s = i then (if c < β j then (if Swap c then Q j c else Q i c) else Q j c)
    else if s = j then (if Swap c then Q i c else Q j c)
    else Q s c
  let φ : ℕ → Equiv.Perm (Fin n) := fun c ↦
    if c < β j ∧ ¬ Swap c then Equiv.refl _ else Equiv.swap i j
  have hφ : ∀ c s, c < β s → c < adjSwap β r (φ c s) ∧ P' s c = Q (φ c s) c := by
    intro c s hs
    by_cases hsi : s = i
    · subst s; dsimp only [φ, P']
      by_cases hcj : c < β j
      · by_cases hsw : Swap c
        · simp only [hcj, hsw, not_true_eq_false, and_false, ite_false, ite_true,
            Equiv.swap_apply_left, and_true]; rw [hαj]; exact hs
        · simp only [hcj, hsw, not_false_eq_true, and_self, ite_true, ite_false,
            Equiv.refl_apply, and_true]; rw [hαi]; exact hcj
      · simp only [hcj, false_and, ite_false, ite_true, Equiv.swap_apply_left, and_true]
        rw [hαj]; exact hs
    · by_cases hsj : s = j
      · subst s; dsimp only [φ, P']
        by_cases hsw : Swap c
        · simp only [hsw, not_true_eq_false, and_false, hij.symm, ite_false, ite_true,
            Equiv.swap_apply_right, and_true]; rw [hαi]; exact hs
        · simp only [hs, hsw, not_false_eq_true, and_self, hij.symm, ite_false, ite_true,
            Equiv.refl_apply, and_true]; rw [hαj]; exact lt_trans hs hgt
      · have hne : Equiv.swap i j s = s := Equiv.swap_apply_of_ne_of_ne hsi hsj
        have hφs : φ c s = s := by dsimp only [φ]; split_ifs <;> simp [hne]
        rw [hφs, adjSwap_apply_of_ne hsi hsj]; exact ⟨hs, by simp [P', hsi, hsj]⟩
  have hφ_symm : ∀ c s, c < adjSwap β r s → c < β (φ c s) := by
    intro c s hs
    by_cases hsi : s = i
    · subst s; rw [hαi] at hs; dsimp only [φ]; split_ifs
      · rw [Equiv.refl_apply]; exact lt_trans hs hgt
      · rw [Equiv.swap_apply_left]; exact hs
    · by_cases hsj : s = j
      · subst s; rw [hαj] at hs; dsimp only [φ]; split_ifs with hc
        · rw [Equiv.refl_apply]; exact hc.1
        · rw [Equiv.swap_apply_right]; exact hs
      · have hne : Equiv.swap i j s = s := Equiv.swap_apply_of_ne_of_ne hsi hsj
        have hφs : φ c s = s := by dsimp only [φ]; split_ifs <;> simp [hne]
        rw [hφs]; rw [adjSwap_apply_of_ne hsi hsj] at hs; exact hs
  have hφ_inv : ∀ c s, φ c (φ c s) = s := fun c s ↦ by dsimp only [φ]; split_ifs <;> simp
  have hPi_eq : ∀ k : ℕ, k < β j →
      (if Swap k then Q j k else Q i k) = if Q j k = j then i else max (Q i k) (Q j k) := by
    intro k hk
    by_cases hQjk : Q j k = j
    · have hnot : ¬ Swap k := fun h ↦ h.2.1 hQjk
      simp only [hnot, hQjk, ite_true, ite_false]
      exact (hfix k (by rw [hαj]; exact lt_trans hk hgt) hQjk).2
    · by_cases hlt : Q i k < Q j k
      · simp [Swap, hk, hQjk, hlt, hlt.le]
      · simp [Swap, hk, hQjk, hlt, le_of_not_gt hlt]
  have hPj_eq : ∀ k : ℕ, k < β j →
      (if Swap k then Q i k else Q j k) = if Q j k = j then j else min (Q i k) (Q j k) := by
    intro k hk
    by_cases hQjk : Q j k = j
    · simp [show ¬ Swap k from fun h ↦ h.2.1 hQjk, hQjk]
    · by_cases hlt : Q i k < Q j k
      · simp [Swap, hk, hQjk, hlt, hlt.le]
      · simp [Swap, hk, hQjk, hlt, le_of_not_gt hlt]
  rw [mem_kohnertDiagrams_iff_exists_placement]
  refine ⟨P', fun s c hc ↦ (hφ c s hc).2 ▸ hQ.1 (φ c s) c (hφ c s hc).1,
    fun ⟨row, c⟩ hp ↦ by
      rcases hQ.2.1 (row, c) hp with ⟨s, hcs, hQs⟩
      refine ⟨φ c s, hφ_symm c s hcs, ?_⟩
      rw [(hφ c (φ c s) (hφ_symm c s hcs)).2, hφ_inv, hQs],
    fun c s₁ s₂ h1 h2 heq ↦ (φ c).injective (hQ.2.2.1 c _ _ (hφ c s₁ h1).1 (hφ c s₂ h2).1
      ((hφ c s₁ h1).2.symm.trans (heq.trans (hφ c s₂ h2).2))), ?_, ?_⟩
  · intro s c hc
    dsimp only [P']
    by_cases hsi : s = i
    · subst s; simp only [ite_true]
      split_ifs with hcj hsw
      · exact lt_strandSucc_iff_le_strand.mp
          (lt_of_le_of_ne (hQ.2.2.2.1 j c (by rw [hαj]; exact hc)) hsw.2.1)
      · exact hQ.2.2.2.1 i c (by rw [hαi]; exact hcj)
      · exact hQ_tail_le c (Nat.le_of_not_lt hcj) hc
    · by_cases hsj : s = j
      · subst s; simp only [hij.symm, ite_false, ite_true]
        split_ifs with hsw
        · exact (hQ.2.2.2.1 i c (by rw [hαi]; exact hc)).trans (strand_lt_strandSucc r).le
        · exact hQ.2.2.2.1 j c (by rw [hαj]; exact lt_trans hc hgt)
      · simp only [hsi, hsj, ite_false]
        exact hQ.2.2.2.1 s c (by rw [adjSwap_apply_of_ne hsi hsj]; exact hc)
  · intro s c hc
    dsimp only [P']
    by_cases hsi : s = i
    · subst s; simp only [ite_true]
      by_cases hc1 : c + 1 < β j <;> by_cases hc0 : c < β j
      · simp only [hc1, hc0, ite_true, hPi_eq (c + 1) hc1, hPi_eq c hc0]
        by_cases hQjc : Q j c = j
        · simp only [hQjc, ite_true]
          split_ifs with hQjc1
          · exact le_rfl
          · exact max_le (hQ.2.2.2.1 i (c + 1) (by rw [hαi]; exact hc1))
              (lt_strandSucc_iff_le_strand.mp
                (lt_of_le_of_ne (hQ.2.2.2.1 j (c + 1) (by rw [hαj]; exact hc)) hQjc1))
        · have hQjc1 : Q j (c + 1) ≠ j := fun heq ↦ hQjc (le_antisymm
            (hQ.2.2.2.1 j c (by rw [hαj]; exact Nat.lt_of_succ_lt hc))
            (by have h := hQ.2.2.2.2 j c (by rw [hαj]; exact hc); rw [heq] at h; exact h))
          simp only [hQjc, hQjc1, ite_false]
          exact max_le_max (hQ.2.2.2.2 i c (by rw [hαi]; exact hc1))
            (hQ.2.2.2.2 j c (by rw [hαj]; exact hc))
      · omega
      · simp only [hc1, hc0, ite_false, ite_true, hPi_eq c hc0]
        split_ifs with hQjc
        · exact hQ_tail_le (c + 1) (Nat.le_of_not_lt hc1) hc
        · exact (hQ.2.2.2.2 j c (by rw [hαj]; exact hc)).trans (le_max_right _ _)
      · simp only [hc1, hc0, ite_false]; exact hQ.2.2.2.2 j c (by rw [hαj]; exact hc)
    · by_cases hsj : s = j
      · subst s; simp only [hij.symm, ite_false, ite_true]
        rw [hPj_eq (c + 1) hc, hPj_eq c (Nat.lt_of_succ_lt hc)]
        by_cases hQjc : Q j c = j
        · simp only [hQjc, ite_true]
          split_ifs with hQjc1
          · exact le_rfl
          · exact (min_le_right _ _).trans
              (hQ.2.2.2.1 j (c + 1) (by rw [hαj]; exact lt_trans hc hgt))
        · have hQjc1 : Q j (c + 1) ≠ j := fun heq ↦ hQjc (le_antisymm
            (hQ.2.2.2.1 j c (by rw [hαj]; exact lt_trans (Nat.lt_of_succ_lt hc) hgt))
            (by have h := hQ.2.2.2.2 j c (by rw [hαj]; exact lt_trans hc hgt)
                rw [heq] at h; exact h))
          simp only [hQjc, hQjc1, ite_false]
          exact min_le_min (hQ.2.2.2.2 i c (by rw [hαi]; exact hc))
            (hQ.2.2.2.2 j c (by rw [hαj]; exact lt_trans hc hgt))
      · simp only [hsi, hsj, ite_false]
        exact hQ.2.2.2.2 s c (by rw [adjSwap_apply_of_ne hsi hsj]; exact hc)

end CrystalClosure

end KeyPolynomial
