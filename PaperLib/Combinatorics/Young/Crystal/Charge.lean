module

public import PaperLib.Combinatorics.Young.KnuthEquivalence
public import PaperLib.Combinatorics.Young.Tableau.Basic

import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Lascoux--Schützenberger Charge and Knuth Invariance

This module develops the combinatorial Lascoux--Schützenberger charge statistic on words and
semistandard Young tableaux via cyclic standard-subword decomposition, proves that it agrees with
the standard-word charge on permutations of `0, ..., k - 1`, vanishes on highest-weight tableaux,
and is invariant under Knuth (plactic) equivalence on `List ℕ`.

## Main declarations

- `YoungDiagram.TypeACrystal.standardCharge`: standard-word charge on permutations of
  `0, ..., k - 1`.
- `YoungDiagram.TypeACrystal.IsPartitionWeight`: predicate that letter multiplicities are weakly
  decreasing.
- `YoungDiagram.TypeACrystal.findPrevCyclic`, `extractSubwordPositions`, `positionsCharge`,
  `removeIndices`, `lascouxSchutzenbergerCharge`: cyclic standard-subword extraction and recursive
  Lascoux--Schützenberger charge.
- `YoungDiagram.TypeACrystal.lascouxSchutzenbergerCharge_of_standard`: agreement with
  `standardCharge` on standard words.
- `YoungDiagram.TypeACrystal.lascouxSchutzenbergerCharge_highestWeight`: vanishing on
  highest-weight tableaux.
- `YoungDiagram.TypeACrystal.isPartitionWeight_rowWord_of_weight_eq`: partition-weight reading
  word for any tableau of partition weight `μ.rowLen`.
- `YoungDiagram.TypeACrystal.lascouxSchutzenbergerCharge_eq_of_knuthCon`: invariance of
  `lascouxSchutzenbergerCharge` under Knuth (plactic) equivalence `FreeMonoid.knuthCon ℕ`.

All results are proved under standard Lean axioms.
-/

public section

namespace YoungDiagram.TypeACrystal

/-! ### Part 1: Cyclic Standard-Subword Decomposition and Charge -/

/-- Standard-word charge for a standard word containing `0, 1, ..., k - 1` each once. -/
def standardCharge (k : ℕ) (w : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k - 1),
    (k - 1 - j) * if w.idxOf j < w.idxOf (j + 1) then 1 else 0

/-- A word `w : List ℕ` has **partition weight** if letter multiplicities are weakly decreasing. -/
def IsPartitionWeight (w : List ℕ) : Prop :=
  ∀ i : ℕ, w.count (i + 1) ≤ w.count i

/-- Cyclic right-to-left search for `val` before index `pos` in `w`: returns the largest
`idx < pos` with `w[idx]? = some val`, or wraps around to the largest `idx < w.length` with
`w[idx]? = some val` if none exists strictly left of `pos`. -/
def findPrevCyclic (w : List ℕ) (pos val : ℕ) : Option ℕ :=
  let idxs := (List.range w.length).filter (fun idx ↦ w[idx]? == some val)
  match (idxs.filter (· < pos)).getLast? with
  | some idx => some idx
  | none => idxs.getLast?

private theorem getLast?_filter_range_eq_none (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).getLast? = none ↔ ∀ r < n, P r = false := by
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  simp only [List.mem_range, Bool.not_eq_true]

private theorem getLast?_filter_range_eq_some (n : ℕ) (P : ℕ → Bool) (idx : ℕ) :
    ((List.range n).filter P).getLast? = some idx ↔
      idx < n ∧ P idx = true ∧ ∀ r, idx < r → r < n → P r = false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases hp : P n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, ih]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Nat.lt_succ_of_lt h1, h2, fun r hr1 hr2 ↦ ?_⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h2, fun r hr1 hr2 ↦ h3 r hr1 (Nat.lt_succ_of_lt hr2)⟩⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr2 with hlt | rfl; exacts [h3 r hr1 hlt, hp]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | rfl; exacts [hlt, by simp [hp] at h2]
    | true =>
      simp only [↓reduceIte, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil n []),
        List.getLast?_singleton, Option.some.injEq]
      refine ⟨fun h ↦ by subst h; exact ⟨Nat.lt_succ_self _, hp, fun _ _ _ ↦ by omega⟩,
        fun ⟨h1, _, h3⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | rfl
      · exfalso; have := h3 n hlt (Nat.lt_succ_self n); simp [hp] at this
      · rfl

private theorem findPrevCyclic_eq_none_iff (w : List ℕ) (pos val : ℕ) :
    findPrevCyclic w pos val = none ↔ val ∉ w := by
  unfold findPrevCyclic; dsimp only; rw [List.filter_filter]
  cases h1 : ((List.range w.length).filter
      (fun idx ↦ decide (idx < pos) && (w[idx]? == some val))).getLast? with
  | some idx =>
    simp only [reduceCtorEq, false_iff, not_not]
    have hspec := (getLast?_filter_range_eq_some w.length _ idx).mp h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hspec
    exact List.mem_of_getElem? hspec.2.1.2
  | none =>
    simp only [getLast?_filter_range_eq_none, beq_eq_false_iff_ne]
    refine ⟨fun h hmem ↦ ?_, fun hnot r hr heq ↦ hnot (List.mem_of_getElem? heq)⟩
    obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hmem; exact h idx hlt (by simp [hlt])

private theorem findPrevCyclic_eq_some_iff (w : List ℕ) (pos val idx : ℕ) :
    findPrevCyclic w pos val = some idx ↔
      idx < w.length ∧ w[idx]? = some val ∧
        ((idx < pos ∧ ∀ r, idx < r → r < pos → w[r]? ≠ some val) ∨
          ((∀ r < pos, w[r]? ≠ some val) ∧ ∀ r, idx < r → r < w.length → w[r]? ≠ some val)) := by
  unfold findPrevCyclic; dsimp only; rw [List.filter_filter]
  have hge_none : ∀ r, w.length ≤ r → w[r]? ≠ some val := fun r hr ↦ by
    rw [List.getElem?_eq_none hr]; simp
  cases h1 : ((List.range w.length).filter
      (fun r ↦ decide (r < pos) && (w[r]? == some val))).getLast? with
  | some k =>
    have hk := (getLast?_filter_range_eq_some w.length _ k).mp h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hk
    simp only [Option.some.injEq]
    refine ⟨fun h ↦ by
      subst h
      refine ⟨hk.1, hk.2.1.2, Or.inl ⟨hk.2.1.1, fun r hr1 hr2 hget ↦ ?_⟩⟩
      by_cases hrw : r < w.length
      · rcases hk.2.2 r hr1 hrw with hge | hne; exacts [by omega, hne hget]
      · exact hge_none r (Nat.le_of_not_lt hrw) hget, fun ⟨hidx, hget, hdisj⟩ ↦ ?_⟩
    rcases hdisj with ⟨hlt, hmax⟩ | ⟨hnone, _⟩
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · rcases hk.2.2 idx hlt' hidx with h1' | h2'; exacts [by omega, h2' hget]
      · exact hmax k hgt' hk.2.1.1 hk.2.1.2
    · exact absurd hk.2.1.2 (hnone k hk.2.1.1)
  | none =>
    have hnone := (getLast?_filter_range_eq_none w.length _).mp h1
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hnone
    rw [getLast?_filter_range_eq_some]
    simp only [beq_iff_eq, beq_eq_false_iff_ne]
    have hall : ∀ r < pos, w[r]? ≠ some val := fun r hr hget ↦ by
      by_cases hrw : r < w.length
      · rcases hnone r hrw with hge | hne; exacts [by omega, hne hget]
      · exact hge_none r (Nat.le_of_not_lt hrw) hget
    refine ⟨fun ⟨h1', h2', h3'⟩ ↦ ⟨h1', h2', Or.inr ⟨hall, h3'⟩⟩, fun ⟨h1', h2', hdisj⟩ ↦ ?_⟩
    rcases hdisj with ⟨hlt, _⟩ | ⟨_, hmax⟩
    · exact absurd h2' (hall idx hlt)
    · exact ⟨h1', h2', hmax⟩

private def extractSubwordAux (w : List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, val, pos =>
    match findPrevCyclic w pos val with
    | none => []
    | some idx => idx :: extractSubwordAux w fuel (val + 1) idx

/-- Selected positions `[p_0, p_1, ..., p_{k-1}]` of the first cyclic standard subword of `w`. -/
def extractSubwordPositions (w : List ℕ) : List ℕ :=
  extractSubwordAux w w.length 0 w.length

/-- Charge contribution of a single cyclic standard subword given by its index list `ps`. -/
def positionsCharge (ps : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range (ps.length - 1),
    (ps.length - 1 - j) * if ps.getD j 0 < ps.getD (j + 1) 0 then 1 else 0

/-- Word obtained by deleting all indices in `ps` from `w`. -/
def removeIndices (w : List ℕ) (ps : List ℕ) : List ℕ :=
  (w.zipIdx.filter (fun p ↦ p.2 ∉ ps)).map Prod.fst

private theorem map_fst_zipIdx (w : List ℕ) (k : ℕ) : (w.zipIdx k).map Prod.fst = w := by
  induction w generalizing k with
  | nil => rfl
  | cons a ws ih => simp [List.zipIdx_cons, ih]

private theorem extractSubwordAux_spec (w : List ℕ) :
    ∀ fuel val pos : ℕ,
      let ps := extractSubwordAux w fuel val pos
      (∀ j (hj : j < ps.length), ps[j] < w.length ∧ w[ps[j]]? = some (val + j)) ∧
      (ps.length < fuel → val + ps.length ∉ w) := by
  intro fuel; induction fuel with
  | zero => intro val pos; simp [extractSubwordAux]
  | succ fuel ih =>
    intro val pos; dsimp only [extractSubwordAux]
    rcases Option.eq_none_or_eq_some (findPrevCyclic w pos val) with hf | ⟨idx, hf⟩
    · simp only [hf]
      exact ⟨by simp, fun _ ↦ by simpa using (findPrevCyclic_eq_none_iff w pos val).mp hf⟩
    · simp only [hf]
      have hidx := (findPrevCyclic_eq_some_iff w pos val idx).mp hf
      obtain ⟨hget, hstop⟩ := ih (val + 1) idx
      refine ⟨fun j hj ↦ ?_, fun hlt ↦ by
        simpa [Nat.add_assoc, Nat.add_comm 1] using hstop (by simpa using hlt)⟩
      cases j with
      | zero => simpa using ⟨hidx.1, hidx.2.1⟩
      | succ j' => simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hget j' (by simpa using hj)

private theorem extractSubwordPositions_length_not_mem (w : List ℕ) :
    (extractSubwordPositions w).length ∉ w := by
  obtain ⟨hget, hstop⟩ := extractSubwordAux_spec w w.length 0 w.length
  dsimp only [extractSubwordPositions]
  by_cases hlt : (extractSubwordAux w w.length 0 w.length).length < w.length
  · simpa using hstop hlt
  · intro hmem
    have hle : ∀ f v p, (extractSubwordAux w f v p).length ≤ f := fun f ↦ by
      induction f with
      | zero => simp [extractSubwordAux]
      | succ f ih =>
        intro v p; dsimp only [extractSubwordAux]
        cases findPrevCyclic w p v with
        | none => simp | some _ => exact Nat.succ_le_succ (ih _ _)
    have heq : (extractSubwordAux w w.length 0 w.length).length = w.length :=
      le_antisymm (hle w.length 0 w.length) (Nat.le_of_not_lt hlt)
    let f : Fin w.length → Fin w.length := fun j ↦
      ⟨(extractSubwordAux w w.length 0 w.length)[j.1]'(by omega), (hget j.1 (by omega)).1⟩
    have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
      have hv : (extractSubwordAux w w.length 0 w.length)[j₁.1]'(by omega) =
          (extractSubwordAux w w.length 0 w.length)[j₂.1]'(by omega) := congrArg Fin.val h
      have hg1 := (hget j₁.1 (by omega)).2; have hg2 := (hget j₂.1 (by omega)).2
      rw [hv] at hg1; exact Fin.ext (by simpa using Option.some.inj (hg1.symm.trans hg2))
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨idx, hidx⟩
    have hv : (extractSubwordAux w w.length 0 w.length)[j.1]'(by omega) = idx := congrArg Fin.val hj
    have hg := (hget j.1 (by omega)).2
    rw [hv, List.getElem?_eq_getElem hidx, hval] at hg
    have := Option.some.inj hg; omega

private theorem mem_of_lt_length_extractSubwordPositions {w : List ℕ} {j : ℕ}
    (hj : j < (extractSubwordPositions w).length) : j ∈ w := by
  have := ((extractSubwordAux_spec w w.length 0 w.length).1 j hj).2
  rw [Nat.zero_add] at this; exact List.mem_of_getElem? this

private theorem length_removeIndices_lt (w : List ℕ) (h : extractSubwordPositions w ≠ []) :
    (removeIndices w (extractSubwordPositions w)).length < w.length := by
  unfold removeIndices; rw [List.length_map]
  set idx := (extractSubwordPositions w)[0]'(List.length_pos_of_ne_nil h)
  have hidx_lt : idx < w.length :=
    ((extractSubwordAux_spec w w.length 0 w.length).1 0 (List.length_pos_of_ne_nil h)).1
  have hlt : (w.zipIdx.filter (fun p ↦ decide (p.2 ∉ extractSubwordPositions w))).length <
      w.zipIdx.length := List.length_filter_lt_length_iff_exists.mpr
    ⟨(w[idx], idx), List.mem_iff_getElem.mpr ⟨idx, by simpa using hidx_lt, by simp⟩, by simp [idx]⟩
  simpa [List.length_zipIdx] using hlt

/-- **Lascoux--Schützenberger charge** of a word `w : List ℕ`, computed recursively by cyclic
standard-subword decomposition. -/
def lascouxSchutzenbergerCharge (w : List ℕ) : ℕ :=
  let ps := extractSubwordPositions w
  if ps = [] then 0
  else positionsCharge ps + lascouxSchutzenbergerCharge (removeIndices w ps)
termination_by w.length
decreasing_by exact length_removeIndices_lt w (by assumption)

@[simp, grind =]
theorem lascouxSchutzenbergerCharge_nil : lascouxSchutzenbergerCharge [] = 0 := by
  rw [lascouxSchutzenbergerCharge]; simp [extractSubwordPositions, extractSubwordAux]

private theorem extractSubwordPositions_getElem {w : List ℕ} {j : ℕ}
    (hj : j < (extractSubwordPositions w).length) :
    (extractSubwordPositions w)[j] < w.length ∧
      w[(extractSubwordPositions w)[j]]? = some j := by
  have h := (extractSubwordAux_spec w w.length 0 w.length).1 j hj
  rw [Nat.zero_add] at h; exact h

/-- On a standard word (permutation of `0, 1, ..., k - 1`), `lascouxSchutzenbergerCharge`
agrees with `standardCharge`. -/
theorem lascouxSchutzenbergerCharge_of_standard {k : ℕ} {w : List ℕ}
    (hw : w.Perm (List.range k)) :
    lascouxSchutzenbergerCharge w = standardCharge k w := by
  have hlen : w.length = k := by simpa using hw.length_eq
  have hnodup : w.Nodup := hw.nodup_iff.mpr List.nodup_range
  have hmem_iff : ∀ a, a ∈ w ↔ a < k := fun a ↦ by rw [hw.mem_iff, List.mem_range]
  have hps_len : (extractSubwordPositions w).length = k := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      exact Nat.lt_irrefl k ((hmem_iff k).mp (mem_of_lt_length_extractSubwordPositions (by omega)))
    · by_contra hlt
      exact extractSubwordPositions_length_not_mem w ((hmem_iff _).mpr (Nat.lt_of_not_le hlt))
  have hps_eq : ∀ j (hj : j < k),
      (extractSubwordPositions w)[j]'(by omega) = w.idxOf j := fun j hj ↦ by
    have hg := extractSubwordPositions_getElem (w := w) (j := j) (by omega)
    have hgj : w[(extractSubwordPositions w)[j]'(by omega)]'(hg.1) = j := by
      have := hg.2; rw [List.getElem?_eq_getElem hg.1] at this; exact Option.some.inj this
    exact (List.Nodup.idxOf_getElem hnodup _ hg.1).symm.trans (by rw [hgj])
  cases k with
  | zero => rw [List.eq_nil_of_length_eq_zero hlen]; simp [standardCharge]
  | succ k' =>
    have hne : extractSubwordPositions w ≠ [] := fun he ↦ by rw [he] at hps_len; simp at hps_len
    rw [lascouxSchutzenbergerCharge]; simp only [hne, ↓reduceIte]
    have hrem : removeIndices w (extractSubwordPositions w) = [] := by
      unfold removeIndices; rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro p hp; simp only [decide_eq_true_eq, not_not]
      have hb := List.mem_zipIdx hp; simp only [Nat.zero_le, Nat.zero_add, true_and] at hb
      have hplt : p.2 < w.length := hb.1
      have hval : w[p.2]'hplt = p.1 := hb.2.symm
      have hlt : p.1 < k' + 1 := (hmem_iff p.1).mp (hval ▸ List.getElem_mem hplt)
      have hidx : w.idxOf p.1 = p.2 := by
        rw [← hval]; exact List.Nodup.idxOf_getElem hnodup p.2 hplt
      rw [← hidx, ← hps_eq p.1 hlt]; exact List.getElem_mem (by omega)
    rw [hrem, lascouxSchutzenbergerCharge_nil, Nat.add_zero]
    unfold positionsCharge standardCharge; rw [hps_len]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k' := by simpa using hj
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      hps_eq j (by omega), hps_eq (j + 1) (by omega)]

private theorem lascouxSchutzenbergerCharge_eq_zero_of_pairwise_ge :
    ∀ n : ℕ, ∀ w : List ℕ, w.length ≤ n → w.Pairwise (· ≥ ·) →
      lascouxSchutzenbergerCharge w = 0 := by
  intro n; induction n with
  | zero =>
    intro w hlen _; rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)]
    exact lascouxSchutzenbergerCharge_nil
  | succ n ih =>
    intro w hlen hpair
    rw [lascouxSchutzenbergerCharge]; split_ifs with hne
    · rfl
    · have hrem_lt := length_removeIndices_lt w hne
      have hsub : List.Sublist (removeIndices w (extractSubwordPositions w)) w := by
        unfold removeIndices
        simpa [map_fst_zipIdx] using List.Sublist.map Prod.fst
          (List.filter_sublist (l := w.zipIdx)
            (p := fun p ↦ decide (p.2 ∉ extractSubwordPositions w)))
      rw [ih _ (by omega) (hpair.sublist hsub), Nat.add_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j + 1 < (extractSubwordPositions w).length := by
        have := Finset.mem_range.mp hj; omega
      have h1 := extractSubwordPositions_getElem (w := w) (j := j) (by omega)
      have h2 := extractSubwordPositions_getElem hjlt
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hjlt]
      have hnotlt : ¬ ((extractSubwordPositions w)[j]'(by omega) <
          (extractSubwordPositions w)[j + 1]'hjlt) := fun hlt ↦ by
        have hpw := List.pairwise_iff_getElem.mp hpair _ _ h1.1 h2.1 hlt
        have hv1 := h1.2; rw [List.getElem?_eq_getElem h1.1] at hv1
        have hv2 := h2.2; rw [List.getElem?_eq_getElem h2.1] at hv2
        have := Option.some.inj hv1; have := Option.some.inj hv2; omega
      simp [hnotlt]

/-- The highest-weight tableau of any shape `μ` has zero Lascoux--Schützenberger charge. -/
theorem lascouxSchutzenbergerCharge_highestWeight (μ : YoungDiagram) :
    lascouxSchutzenbergerCharge (SemistandardTableau.highestWeight μ).rowWord = 0 := by
  apply lascouxSchutzenbergerCharge_eq_zero_of_pairwise_ge
    (SemistandardTableau.highestWeight μ).rowWord.length _ le_rfl
  rw [SemistandardTableau.rowWord_def, List.rowReading_def, SemistandardTableau.toRows_def]
  have hrow : ∀ i : Fin (μ.colLen 0),
      (List.ofFn fun j : Fin (μ.rowLen i) ↦
        SemistandardTableau.highestWeight μ ⟨(i, j), YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt⟩) =
      List.replicate (μ.rowLen i) i.1 := fun i ↦
    List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)
  simp_rw [hrow]; rw [List.pairwise_flatten]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · rw [List.mem_reverse, List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl; exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · rw [List.pairwise_reverse, List.pairwise_ofFn]
    intro i₁ i₂ hlt a ha b hb
    rw [List.mem_replicate] at ha hb; rw [ha.2, hb.2]; exact le_of_lt hlt

/-- Any semistandard tableau whose weight equals `μ.rowLen` has a partition-weight reading word. -/
theorem isPartitionWeight_rowWord_of_weight_eq {lam μ : YoungDiagram}
    {T : SemistandardTableau lam ℕ} (hwt : ⇑T.weight = μ.rowLen) :
    IsPartitionWeight T.rowWord := fun i ↦ by
  rw [SemistandardTableau.count_rowWord, SemistandardTableau.count_rowWord, hwt]
  exact μ.rowLen_anti i (i + 1) (Nat.le_succ i)

/-! ### Part 2: Knuth (Plactic) Invariance of Lascoux--Schützenberger Charge -/

private def removeIndicesFrom (off : ℕ) (w ps : List ℕ) : List ℕ :=
  ((w.zipIdx off).filter fun p ↦ p.2 ∉ ps).map Prod.fst

private theorem removeIndices_eq_from (w ps : List ℕ) :
    removeIndices w ps = removeIndicesFrom 0 w ps := rfl

private theorem removeIndicesFrom_nil (off : ℕ) (ps : List ℕ) :
    removeIndicesFrom off [] ps = [] := rfl

private theorem removeIndicesFrom_cons (off a : ℕ) (w ps : List ℕ) :
    removeIndicesFrom off (a :: w) ps =
      (if off ∉ ps then [a] else []) ++ removeIndicesFrom (off + 1) w ps := by
  unfold removeIndicesFrom; rw [List.zipIdx_cons, List.filter_cons]
  by_cases h : off ∉ ps <;> simp [h]

private theorem removeIndicesFrom_append (off : ℕ) (u v ps : List ℕ) :
    removeIndicesFrom off (u ++ v) ps =
      removeIndicesFrom off u ps ++ removeIndicesFrom (off + u.length) v ps := by
  simp [removeIndicesFrom, List.zipIdx_append]

private theorem removeIndices_append3 (a m b ps : List ℕ) :
    removeIndices (a ++ m ++ b) ps =
      removeIndicesFrom 0 a ps ++ removeIndicesFrom a.length m ps ++
        removeIndicesFrom (a.length + m.length) b ps := by
  simp only [removeIndices_eq_from, removeIndicesFrom_append, Nat.zero_add, List.length_append]

private theorem removeIndicesFrom_congr {off : ℕ} {u ps qs : List ℕ}
    (h : ∀ k, off ≤ k → k < off + u.length → (k ∈ ps ↔ k ∈ qs)) :
    removeIndicesFrom off u ps = removeIndicesFrom off u qs := by
  unfold removeIndicesFrom; congr 1; apply List.filter_congr
  intro p hp; have hb := List.mem_zipIdx hp; simp [h p.2 hb.1 hb.2.1]

private theorem positionsCharge_eq_of_lt_iff {ps qs : List ℕ} (hlen : ps.length = qs.length)
    (hlt : ∀ j (hj : j + 1 < ps.length),
      (ps[j]'(by omega) < ps[j + 1]'hj ↔ qs[j]'(by omega) < qs[j + 1]'(by omega))) :
    positionsCharge ps = positionsCharge qs := by
  unfold positionsCharge; rw [hlen]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j + 1 < ps.length := by have := Finset.mem_range.mp hj; omega
  rw [List.getD_eq_getElem _ _ (by omega : j < ps.length), List.getD_eq_getElem _ _ hjlt,
    List.getD_eq_getElem _ _ (by omega : j < qs.length),
    List.getD_eq_getElem _ _ (by omega : j + 1 < qs.length)]
  simp only [hlt j hjlt]

private theorem findPrevCyclic_swap {w₁ w₂ : List ℕ} {n x z pos₁ val : ℕ}
    (hlen : w₁.length = w₂.length) (hn : n + 1 < w₁.length)
    (hget : ∀ r, w₂[r]? = w₁[Equiv.swap n (n + 1) r]?)
    (hx : w₁[n]? = some x) (hz : w₁[n + 1]? = some z) (hne : x ≠ z)
    (hguard : (pos₁ = n → val ≠ z) ∧ (pos₁ = n + 1 → val ≠ x)) :
    findPrevCyclic w₂ (Equiv.swap n (n + 1) pos₁) val =
      (findPrevCyclic w₁ pos₁ val).map (Equiv.swap n (n + 1)) := by
  set σ := Equiv.swap n (n + 1)
  have hσ_lt : ∀ r, σ r < w₁.length ↔ r < w₁.length := fun r ↦ by
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> omega
  have hσ_pos : ∀ r, w₁[r]? = some val → (σ r < σ pos₁ ↔ r < pos₁) := fun r hr ↦ by
    have h1 : ¬ (r = n ∧ pos₁ = n + 1) := by
      rintro ⟨rfl, h⟩; exact hguard.2 h (Option.some.inj (hr.symm.trans hx))
    have h2 : ¬ (r = n + 1 ∧ pos₁ = n) := by
      rintro ⟨rfl, h⟩; exact hguard.1 h (Option.some.inj (hr.symm.trans hz))
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> omega
  have hσ_ord : ∀ r₁ r₂, w₁[r₁]? = some val → w₁[r₂]? = some val →
      (σ r₁ < σ r₂ ↔ r₁ < r₂) := fun r₁ r₂ h1 h2 ↦ by
    have hne12 : ¬ (r₁ = n ∧ r₂ = n + 1) := by
      rintro ⟨rfl, rfl⟩; exact hne (Option.some.inj (hx.symm.trans (h1.trans (h2.symm.trans hz))))
    have hne21 : ¬ (r₁ = n + 1 ∧ r₂ = n) := by
      rintro ⟨rfl, rfl⟩; exact hne (Option.some.inj (hx.symm.trans (h2.trans (h1.symm.trans hz))))
    simp only [σ, Equiv.swap_apply_def]; split_ifs <;> omega
  rcases Option.eq_none_or_eq_some (findPrevCyclic w₁ pos₁ val) with h | ⟨k, h⟩
  · rw [h, Option.map_none, findPrevCyclic_eq_none_iff]
    have hnot := (findPrevCyclic_eq_none_iff w₁ pos₁ val).mp h
    intro hmem; obtain ⟨r, hr, hval⟩ := List.getElem_of_mem hmem
    exact hnot (List.mem_of_getElem? (by rw [← hget, List.getElem?_eq_getElem hr, hval]))
  · rw [h, Option.map_some, findPrevCyclic_eq_some_iff]
    obtain ⟨hk_lt, hk_val, hdisj⟩ := (findPrevCyclic_eq_some_iff w₁ pos₁ val k).mp h
    refine ⟨hlen ▸ (hσ_lt k).mpr hk_lt, by rw [hget, Equiv.swap_apply_self]; exact hk_val, ?_⟩
    rcases hdisj with ⟨hlt, hmax⟩ | ⟨hnone, hmax⟩
    · refine Or.inl ⟨(hσ_pos k hk_val).mpr hlt, fun r hr1 hr2 hrval ↦ ?_⟩
      rw [hget] at hrval
      exact hmax (σ r) ((hσ_ord k (σ r) hk_val hrval).mp (by simpa [σ] using hr1))
        ((hσ_pos (σ r) hrval).mp (by simpa [σ] using hr2)) hrval
    · refine Or.inr ⟨fun r hr hrval ↦ ?_, fun r hr1 hr2 hrval ↦ ?_⟩
      · rw [hget] at hrval
        exact hnone (σ r) ((hσ_pos (σ r) hrval).mp (by simpa [σ] using hr)) hrval
      · rw [hget] at hrval
        exact hmax (σ r) ((hσ_ord k (σ r) hk_val hrval).mp (by simpa [σ] using hr1))
          ((hσ_lt (σ r)).mp (by simpa [σ, hlen] using hr2)) hrval

private theorem extractSubwordAux_swap {w₁ w₂ : List ℕ} {n x z : ℕ}
    (hlen : w₁.length = w₂.length) (hn : n + 1 < w₁.length)
    (hget : ∀ r, w₂[r]? = w₁[Equiv.swap n (n + 1) r]?)
    (hx : w₁[n]? = some x) (hz : w₁[n + 1]? = some z) (hxz : x + 2 ≤ z) :
    ∀ fuel val pos₁, (pos₁ = n → val = x + 1) → (pos₁ = n + 1 → val = z + 1) →
      extractSubwordAux w₂ fuel val (Equiv.swap n (n + 1) pos₁) =
        (extractSubwordAux w₁ fuel val pos₁).map (Equiv.swap n (n + 1)) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; simp [extractSubwordAux]
  | succ fuel ih =>
    intro val pos₁ h1 h2; dsimp only [extractSubwordAux]
    have hfp := findPrevCyclic_swap (pos₁ := pos₁) (val := val) hlen hn hget hx hz (by omega)
      ⟨fun h ↦ by have := h1 h; omega, fun h ↦ by have := h2 h; omega⟩
    rw [hfp]
    rcases Option.eq_none_or_eq_some (findPrevCyclic w₁ pos₁ val) with hf | ⟨idx, hf⟩
    · simp [hf]
    · simp only [hf, Option.map_some, List.map_cons]; congr 1
      have hidx := (findPrevCyclic_eq_some_iff w₁ pos₁ val idx).mp hf
      exact ih (val + 1) idx
        (fun heq ↦ by subst heq; have := Option.some.inj (hx.symm.trans hidx.2.1); omega)
        (fun heq ↦ by subst heq; have := Option.some.inj (hz.symm.trans hidx.2.1); omega)

private theorem charge_swap_far :
    ∀ N : ℕ, ∀ a b : List ℕ, ∀ x z : ℕ, (a ++ [x, z] ++ b).length ≤ N → x + 2 ≤ z →
      lascouxSchutzenbergerCharge (a ++ [x, z] ++ b) =
        lascouxSchutzenbergerCharge (a ++ [z, x] ++ b) := by
  intro N; induction N with
  | zero => intro a b x z hlen; simp at hlen
  | succ N ih =>
    intro a b x z hlen hxz
    set w₁ := a ++ [x, z] ++ b; set w₂ := a ++ [z, x] ++ b; set n := a.length
    set σ := Equiv.swap n (n + 1)
    have hwlen : w₁.length = w₂.length := by simp [w₁, w₂]
    have hn : n + 1 < w₁.length := by simp [w₁, n]
    have hx : w₁[n]? = some x := by simp [w₁, n]
    have hz : w₁[n + 1]? = some z := by simp [w₁, n]
    have hget : ∀ r, w₂[r]? = w₁[σ r]? := fun r ↦ by
      simp only [σ, Equiv.swap_apply_def, w₁, w₂, List.append_assoc, List.cons_append,
        List.nil_append]
      split_ifs with h1 h2
      · subst h1; simp [n]
      · subst h2; simp [n]
      · by_cases hr : r < n
        · simp [List.getElem?_append_left hr]
        · rw [List.getElem?_append_right (by omega : a.length ≤ r),
            List.getElem?_append_right (by omega : a.length ≤ r),
            show r - a.length = (r - a.length - 2) + 2 by omega]; rfl
    have hqs : extractSubwordPositions w₂ = (extractSubwordPositions w₁).map σ := by
      unfold extractSubwordPositions; rw [← hwlen]
      have hfix : σ w₁.length = w₁.length := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      simpa [σ, hfix] using extractSubwordAux_swap hwlen hn hget hx hz hxz w₁.length 0 w₁.length
        (by omega) (by omega)
    conv_lhs => rw [lascouxSchutzenbergerCharge]
    conv_rhs => rw [lascouxSchutzenbergerCharge]
    rw [hqs]; split_ifs with hne
    · rfl
    · simp only [hne, List.map_eq_nil_iff, not_true_eq_false] at *
    · simp only [List.map_eq_nil_iff] at *; exact absurd ‹_› hne
    · congr 1
      · refine positionsCharge_eq_of_lt_iff (by simp) fun j hj ↦ ?_
        simp only [List.getElem_map]
        have h1 := extractSubwordPositions_getElem (w := w₁) (j := j) (by omega)
        have h2 := extractSubwordPositions_getElem (w := w₁) (j := j + 1) hj
        set p1 := (extractSubwordPositions w₁)[j]'(by omega)
        set p2 := (extractSubwordPositions w₁)[j + 1]'hj
        have hne1 : ¬ (p1 = n ∧ p2 = n + 1) := by
          rintro ⟨he1, he2⟩
          have := Option.some.inj (hx.symm.trans (he1 ▸ h1.2))
          have := Option.some.inj (hz.symm.trans (he2 ▸ h2.2)); omega
        have hne2 : ¬ (p1 = n + 1 ∧ p2 = n) := by
          rintro ⟨he1, he2⟩
          have := Option.some.inj (hz.symm.trans (he1 ▸ h1.2))
          have := Option.some.inj (hx.symm.trans (he2 ▸ h2.2)); omega
        simp only [σ, Equiv.swap_apply_def]; split_ifs <;> omega
      · set ps := extractSubwordPositions w₁
        have hrem_lt : (removeIndices w₁ ps).length < w₁.length := length_removeIndices_lt w₁ hne
        have hmem_map : ∀ k, k ∈ ps.map σ ↔ σ k ∈ ps := fun k ↦
          ⟨fun h ↦ by
            obtain ⟨r, hr, hrk⟩ := List.mem_map.mp h
            exact (by simpa [σ] using congrArg σ hrk : r = σ k) ▸ hr,
           fun h ↦ by simpa [σ] using List.mem_map_of_mem (f := σ) h⟩
        have ha_eq : removeIndicesFrom 0 a ps = removeIndicesFrom 0 a (ps.map σ) :=
          removeIndicesFrom_congr fun k _ hk ↦ by
            rw [hmem_map, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        have hb_eq : removeIndicesFrom (n + 2) b ps = removeIndicesFrom (n + 2) b (ps.map σ) :=
          removeIndicesFrom_congr fun k hk _ ↦ by
            rw [hmem_map, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        have hmem_n : n ∈ ps.map σ ↔ n + 1 ∈ ps := by rw [hmem_map]; simp [σ]
        have hmem_n1 : n + 1 ∈ ps.map σ ↔ n ∈ ps := by rw [hmem_map]; simp [σ]
        have hw1_rem : removeIndices w₁ ps =
            removeIndicesFrom 0 a ps ++ removeIndicesFrom n [x, z] ps ++
              removeIndicesFrom (n + 2) b ps := removeIndices_append3 a [x, z] b ps
        have hw2_rem : removeIndices w₂ (ps.map σ) =
            removeIndicesFrom 0 a (ps.map σ) ++ removeIndicesFrom n [z, x] (ps.map σ) ++
              removeIndicesFrom (n + 2) b (ps.map σ) := removeIndices_append3 a [z, x] b (ps.map σ)
        rw [hw1_rem, hw2_rem, ha_eq, hb_eq]
        by_cases h1 : n ∈ ps <;> by_cases h2 : n + 1 ∈ ps
        · congr 1; congr 1; simp only [removeIndicesFrom_cons, removeIndicesFrom_nil,
            h1, h2, hmem_n, hmem_n1, not_true_eq_false, ↓reduceIte, List.append_nil]
        · congr 1; congr 1; simp only [removeIndicesFrom_cons, removeIndicesFrom_nil,
            h1, h2, hmem_n, hmem_n1, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            List.nil_append, List.append_nil]
        · congr 1; congr 1; simp only [removeIndicesFrom_cons, removeIndicesFrom_nil,
            h1, h2, hmem_n, hmem_n1, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            List.nil_append, List.append_nil]
        · have hmid1 : removeIndicesFrom n [x, z] ps = [x, z] := by
            simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, h1, h2, not_false_eq_true,
              ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
          have hmid2 : removeIndicesFrom n [z, x] (ps.map σ) = [z, x] := by
            simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, h1, h2, hmem_n, hmem_n1,
              not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
          rw [hmid1, hmid2]
          exact ih _ _ x z (by rw [← hmid1, ← ha_eq, ← hb_eq, ← hw1_rem]; omega) hxz

private theorem findPrevCyclic_eq_of_avoid3 {w₁ w₂ : List ℕ} {n pos₁ pos₂ val : ℕ}
    (hlen : w₁.length = w₂.length)
    (hagree : ∀ r, r < n ∨ n + 3 ≤ r → w₁[r]? = w₂[r]?)
    (hwin : ∀ r, n ≤ r → r < n + 3 → w₁[r]? ≠ some val ∧ w₂[r]? ≠ some val)
    (hpos : pos₁ = pos₂ ∨ (n ≤ pos₁ ∧ pos₁ < n + 3 ∧ n ≤ pos₂ ∧ pos₂ < n + 3)) :
    findPrevCyclic w₁ pos₁ val = findPrevCyclic w₂ pos₂ val ∧
      ∀ k, findPrevCyclic w₁ pos₁ val = some k → k < n ∨ n + 3 ≤ k := by
  have hiff : ∀ r, w₁[r]? = some val ↔ w₂[r]? = some val := fun r ↦ by
    by_cases hr : r < n ∨ n + 3 ≤ r
    · rw [hagree r hr]
    · have h := hwin r (by omega) (by omega); simp [h.1, h.2]
  have hout : ∀ r, w₁[r]? = some val → r < n ∨ n + 3 ≤ r := fun r hr ↦ by
    by_contra h; exact (hwin r (by omega) (by omega)).1 hr
  have hpos_iff : ∀ r, w₁[r]? = some val → (r < pos₁ ↔ r < pos₂) := fun r hr ↦ by
    have := hout r hr; rcases hpos with rfl | ⟨_, _, _, _⟩ <;> omega
  rcases Option.eq_none_or_eq_some (findPrevCyclic w₁ pos₁ val) with h | ⟨k, h⟩
  · rw [h]; refine ⟨?_, by simp⟩; symm; rw [findPrevCyclic_eq_none_iff]
    have hnot := (findPrevCyclic_eq_none_iff w₁ pos₁ val).mp h
    intro hmem; obtain ⟨r, hr, hval⟩ := List.getElem_of_mem hmem
    exact hnot (List.mem_of_getElem? ((hiff r).mpr (by rw [List.getElem?_eq_getElem hr, hval])))
  · obtain ⟨hk1, hk2, hdisj⟩ := (findPrevCyclic_eq_some_iff w₁ pos₁ val k).mp h
    have hkout := hout k hk2
    refine ⟨?_, fun k' hk' ↦ by obtain rfl := Option.some.inj (h.symm.trans hk'); exact hkout⟩
    rw [h]; symm; rw [findPrevCyclic_eq_some_iff]
    refine ⟨hlen ▸ hk1, (hiff k).mp hk2, ?_⟩
    rcases hdisj with ⟨hlt, hmax⟩ | ⟨hnone, hmax⟩
    · exact Or.inl ⟨(hpos_iff k hk2).mp hlt, fun r hr1 hr2 hr2v ↦
        hmax r hr1 ((hpos_iff r ((hiff r).mpr hr2v)).mpr hr2) ((hiff r).mpr hr2v)⟩
    · exact Or.inr ⟨fun r hr hr2v ↦
        hnone r ((hpos_iff r ((hiff r).mpr hr2v)).mpr hr) ((hiff r).mpr hr2v),
        fun r hr1 hr2 hr2v ↦ hmax r hr1 (hlen ▸ hr2) ((hiff r).mpr hr2v)⟩

private theorem extractSubwordAux_eq_of_avoid3 {w₁ w₂ : List ℕ} {n : ℕ}
    (hlen : w₁.length = w₂.length)
    (hagree : ∀ r, r < n ∨ n + 3 ≤ r → w₁[r]? = w₂[r]?) :
    ∀ fuel val pos₁ pos₂,
      (∀ v, val ≤ v → ∀ r, n ≤ r → r < n + 3 → w₁[r]? ≠ some v ∧ w₂[r]? ≠ some v) →
      (pos₁ = pos₂ ∨ (n ≤ pos₁ ∧ pos₁ < n + 3 ∧ n ≤ pos₂ ∧ pos₂ < n + 3)) →
      extractSubwordAux w₁ fuel val pos₁ = extractSubwordAux w₂ fuel val pos₂ ∧
        ∀ k ∈ extractSubwordAux w₁ fuel val pos₁, k < n ∨ n + 3 ≤ k := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _; simp [extractSubwordAux]
  | succ fuel ih =>
    intro val pos₁ pos₂ hwin hpos; dsimp only [extractSubwordAux]
    obtain ⟨hfp, hout⟩ := findPrevCyclic_eq_of_avoid3 hlen hagree (hwin val le_rfl) hpos
    rw [hfp]
    rcases Option.eq_none_or_eq_some (findPrevCyclic w₂ pos₂ val) with hf | ⟨idx, hf⟩
    · simp [hf]
    · simp only [hf]
      obtain ⟨htl, htl_out⟩ := ih (val + 1) idx idx (fun v hv ↦ hwin v (by omega)) (Or.inl rfl)
      refine ⟨congrArg (idx :: ·) htl, fun k hk ↦ ?_⟩
      rcases List.mem_cons.mp hk with hkeq | hk'
      · exact hkeq ▸ hout idx (hfp.trans hf)
      · exact htl_out k (htl ▸ hk')

private theorem extractSubwordAux_split_avoid3 {w₁ w₂ : List ℕ} {n : ℕ}
    (hlen : w₁.length = w₂.length)
    (hagree : ∀ r, r < n ∨ n + 3 ≤ r → w₁[r]? = w₂[r]?) :
    ∀ k fuel val pos,
      (∀ v, val ≤ v → v < val + k →
        ∀ r, n ≤ r → r < n + 3 → w₁[r]? ≠ some v ∧ w₂[r]? ≠ some v) →
      (pos < n ∨ n + 3 ≤ pos) →
      (extractSubwordAux w₁ fuel val pos = extractSubwordAux w₂ fuel val pos ∧
        ∀ p ∈ extractSubwordAux w₁ fuel val pos, p < n ∨ n + 3 ≤ p) ∨
      (∃ pref pos' fuel',
        pref.length = k ∧ fuel = k + fuel' ∧ (pos' < n ∨ n + 3 ≤ pos') ∧
        (∀ j (hj : j < pref.length), pref[j] < w₁.length ∧ w₁[pref[j]]? = some (val + j)) ∧
        (∀ p ∈ pref, p < n ∨ n + 3 ≤ p) ∧
        extractSubwordAux w₁ fuel val pos = pref ++ extractSubwordAux w₁ fuel' (val + k) pos' ∧
        extractSubwordAux w₂ fuel val pos = pref ++ extractSubwordAux w₂ fuel' (val + k) pos') := by
  intro k; induction k with
  | zero =>
    intro fuel val pos _ hpos
    exact Or.inr ⟨[], pos, fuel, rfl, by omega, hpos, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro fuel val pos hwin hpos
    cases fuel with
    | zero => exact Or.inl ⟨rfl, by simp [extractSubwordAux]⟩
    | succ fuel =>
      dsimp only [extractSubwordAux]
      obtain ⟨hfp, hout⟩ :=
        findPrevCyclic_eq_of_avoid3 hlen hagree (hwin val le_rfl (by omega)) (Or.inl rfl)
      rw [hfp]
      rcases Option.eq_none_or_eq_some (findPrevCyclic w₂ pos val) with hf | ⟨idx, hf⟩
      · simp [hf]
      · simp only [hf]
        have hf1 : findPrevCyclic w₁ pos val = some idx := hfp.trans hf
        have hidx_out := hout idx hf1
        have hidx_spec := (findPrevCyclic_eq_some_iff w₁ pos val idx).mp hf1
        rcases ih fuel (val + 1) idx (fun v hv1 hv2 ↦ hwin v (by omega) (by omega)) hidx_out with
          ⟨heq, hav⟩ | ⟨pref, pos', fuel', hpl, hfl, hpout, hget, hpav, he1, he2⟩
        · refine Or.inl ⟨congrArg (idx :: ·) heq, fun p hp ↦ ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hidx_out
          · exact hav p (heq ▸ hp')
        · refine Or.inr ⟨idx :: pref, pos', fuel', by simp [hpl], by omega, hpout,
            fun j hj ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
          · cases j with
            | zero => simpa using ⟨hidx_spec.1, hidx_spec.2.1⟩
            | succ j' => simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hget j' (by simpa using hj)
          · rcases List.mem_cons.mp hp with rfl | hp'; exacts [hidx_out, hpav p hp']
          · simp [he1, Nat.add_assoc, Nat.add_comm 1 k]
          · simp [he2, Nat.add_assoc, Nat.add_comm 1 k]

private theorem add_three_le_of_pref_avoid3 {w : List ℕ} {n x : ℕ} {pref : List ℕ}
    (hn : n + 2 < w.length) (hplen : pref.length = x)
    (hget : ∀ j (hj : j < pref.length), pref[j] < w.length ∧ w[pref[j]]? = some j)
    (hav : ∀ p ∈ pref, p < n ∨ n + 3 ≤ p) : x + 3 ≤ w.length := by
  let f : Fin (x + 3) → Fin w.length := fun j ↦
    if hj : j.1 < x then ⟨pref[j.1]'(by omega), (hget j.1 (by omega)).1⟩
    else ⟨n + (j.1 - x), by omega⟩
  have hinj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; simp only [f] at hv; split_ifs at hv with h1 h2 h2
    all_goals dsimp only at hv
    · have hg1 := (hget j₁.1 (by omega)).2; have hg2 := (hget j₂.1 (by omega)).2
      rw [hv] at hg1; exact Fin.ext (Option.some.inj (hg1.symm.trans hg2))
    · have := hav (pref[j₁.1]'(by omega)) (List.getElem_mem (by omega)); omega
    · have := hav (pref[j₂.1]'(by omega)) (List.getElem_mem (by omega)); omega
    · exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f hinj

private theorem positionsCharge_window3 {n p0 p1 q0 q1 : ℕ} {pref tail : List ℕ}
    (hpref : ∀ p ∈ pref, p < n ∨ n + 3 ≤ p) (htail : ∀ p ∈ tail, p < n ∨ n + 3 ≤ p)
    (h0 : p0 = q0 ∨ (n ≤ p0 ∧ p0 < n + 3 ∧ n ≤ q0 ∧ q0 < n + 3))
    (h1 : p1 = q1 ∨ (n ≤ p1 ∧ p1 < n + 3 ∧ n ≤ q1 ∧ q1 < n + 3))
    (h01 : p0 < p1 ↔ q0 < q1) :
    positionsCharge (pref ++ p0 :: p1 :: tail) = positionsCharge (pref ++ q0 :: q1 :: tail) := by
  refine positionsCharge_eq_of_lt_iff (by simp) fun j hj ↦ ?_
  by_cases hlt1 : j + 1 < pref.length
  · simp only [List.getElem_append_left (by omega : j < pref.length),
      List.getElem_append_left hlt1]
  · by_cases heq1 : j + 1 = pref.length
    · rw [List.getElem_append_left (by omega : j < pref.length),
        List.getElem_append_right (by omega : pref.length ≤ j + 1),
        List.getElem_append_left (by omega : j < pref.length),
        List.getElem_append_right (by omega : pref.length ≤ j + 1)]
      have hz : j + 1 - pref.length = 0 := by omega
      simp only [hz, List.getElem_cons_zero]
      have := hpref (pref[j]'(by omega)) (List.getElem_mem (by omega))
      rcases h0 with rfl | ⟨_, _, _, _⟩ <;> omega
    · by_cases heq2 : j = pref.length
      · rw [List.getElem_append_right (by omega : pref.length ≤ j),
          List.getElem_append_right (by omega : pref.length ≤ j + 1),
          List.getElem_append_right (by omega : pref.length ≤ j),
          List.getElem_append_right (by omega : pref.length ≤ j + 1)]
        have hz0 : j - pref.length = 0 := by omega
        have hz1 : j + 1 - pref.length = 1 := by omega
        simpa [hz0, hz1] using h01
      · by_cases heq3 : j = pref.length + 1
        · rw [List.getElem_append_right (by omega : pref.length ≤ j),
            List.getElem_append_right (by omega : pref.length ≤ j + 1),
            List.getElem_append_right (by omega : pref.length ≤ j),
            List.getElem_append_right (by omega : pref.length ≤ j + 1)]
          have hz1 : j - pref.length = 1 := by omega
          have hz2 : j + 1 - pref.length = 2 := by omega
          simp only [hz1, hz2, List.getElem_cons_succ, List.getElem_cons_zero]
          have htl0 : 0 < tail.length := by simp at hj; omega
          have := htail (tail[0]'htl0) (List.getElem_mem htl0)
          rcases h1 with rfl | ⟨_, _, _, _⟩ <;> omega
        · rw [List.getElem_append_right (by omega : pref.length ≤ j),
            List.getElem_append_right (by omega : pref.length ≤ j + 1),
            List.getElem_append_right (by omega : pref.length ≤ j),
            List.getElem_append_right (by omega : pref.length ≤ j + 1)]
          obtain ⟨d1, hd1⟩ : ∃ d1, j - pref.length = d1 + 2 := ⟨j - pref.length - 2, by omega⟩
          obtain ⟨d2, hd2⟩ : ∃ d2, j + 1 - pref.length = d2 + 2 :=
            ⟨j + 1 - pref.length - 2, by omega⟩
          simp only [hd1, hd2, List.getElem_cons_succ]

private theorem findPrevCyclic_window3_dichotomy {w₁ w₂ : List ℕ} {n pos val r₁ r₂ : ℕ}
    (hlen : w₁.length = w₂.length) (hn : n + 2 < w₁.length)
    (hagree : ∀ r, r < n ∨ n + 3 ≤ r → w₁[r]? = w₂[r]?)
    (hpos : pos < n ∨ n + 3 ≤ pos)
    (hr1 : n ≤ r₁ ∧ r₁ < n + 3 ∧ w₁[r₁]? = some val ∧
      ∀ r, r₁ < r → r < n + 3 → w₁[r]? ≠ some val)
    (hr2 : n ≤ r₂ ∧ r₂ < n + 3 ∧ w₂[r₂]? = some val ∧
      ∀ r, r₂ < r → r < n + 3 → w₂[r]? ≠ some val) :
    (∃ k, (k < n ∨ n + 3 ≤ k) ∧
        findPrevCyclic w₁ pos val = some k ∧ findPrevCyclic w₂ pos val = some k) ∨
      (findPrevCyclic w₁ pos val = some r₁ ∧ findPrevCyclic w₂ pos val = some r₂) := by
  rcases Option.eq_none_or_eq_some (findPrevCyclic w₁ pos val) with h | ⟨k, h⟩
  · exact absurd (List.mem_of_getElem? hr1.2.2.1) ((findPrevCyclic_eq_none_iff w₁ pos val).mp h)
  · obtain ⟨hk1, hk2, hdisj⟩ := (findPrevCyclic_eq_some_iff w₁ pos val k).mp h
    by_cases hkout : k < n ∨ n + 3 ≤ k
    · refine Or.inl ⟨k, hkout, h, (findPrevCyclic_eq_some_iff w₂ pos val k).mpr
        ⟨hlen ▸ hk1, (hagree k hkout).symm.trans hk2, ?_⟩⟩
      rcases hdisj with ⟨hlt, hmax⟩ | ⟨hnone, hmax⟩
      · refine Or.inl ⟨hlt, fun r hr1' hr2' hrval ↦ ?_⟩
        have hrout : r < n ∨ n + 3 ≤ r := by
          rcases hkout with hklt | hkge
          · rcases hpos with hplt | hpge
            · omega
            · exact absurd hr1.2.2.1 (hmax r₁ (by omega) (by omega))
          · omega
        exact hmax r hr1' hr2' ((hagree r hrout).trans hrval)
      · have hplt : pos < n := by
          rcases hpos with hplt | hpge
          · exact hplt
          · exact absurd hr1.2.2.1 (hnone r₁ (by omega))
        have hkge : n + 3 ≤ k := by
          rcases hkout with hklt | hkge
          · exact absurd hr1.2.2.1 (hmax r₁ (by omega) (by omega))
          · exact hkge
        refine Or.inr ⟨fun r hr hrval ↦ hnone r hr ((hagree r (Or.inl (by omega))).trans hrval),
          fun r hr1' hr2' hrval ↦
            hmax r hr1' (hlen ▸ hr2') ((hagree r (Or.inr (by omega))).trans hrval)⟩
    · have hkr1 : k = r₁ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · rcases hdisj with ⟨hklt, hmax⟩ | ⟨_, hmax⟩
          · exact hmax r₁ hlt (by rcases hpos with _ | _ <;> omega) hr1.2.2.1
          · exact hmax r₁ hlt (by omega) hr1.2.2.1
        · exact hr1.2.2.2 k hgt (by omega) hk2
      subst hkr1
      refine Or.inr ⟨h, (findPrevCyclic_eq_some_iff w₂ pos val r₂).mpr
        ⟨by omega, hr2.2.2.1, ?_⟩⟩
      rcases hdisj with ⟨hlt, hmax⟩ | ⟨hnone, hmax⟩
      · have hpge : n + 3 ≤ pos := by rcases hpos with _ | _ <;> omega
        refine Or.inl ⟨by omega, fun r hr1' hr2' hrval ↦ ?_⟩
        by_cases hrlt : r < n + 3
        · exact hr2.2.2.2 r hr1' hrlt hrval
        · exact hmax r (by omega) hr2' ((hagree r (Or.inr (by omega))).trans hrval)
      · have hplt : pos < n := by
          rcases hpos with hplt | hpge
          · exact hplt
          · exact absurd hr1.2.2.1 (hnone k (by omega))
        refine Or.inr ⟨fun r hr hrval ↦ hnone r hr ((hagree r (Or.inl (by omega))).trans hrval),
          fun r hr1' hr2' hrval ↦ ?_⟩
        by_cases hrlt : r < n + 3
        · exact hr2.2.2.2 r hr1' hrlt hrval
        · exact hmax r (by omega) (hlen ▸ hr2') ((hagree r (Or.inr (by omega))).trans hrval)

private theorem getElem?_append3_outside (a m₁ m₂ b : List ℕ) (hmlen : m₁.length = m₂.length) :
    ∀ r, r < a.length ∨ a.length + m₁.length ≤ r →
      (a ++ m₁ ++ b)[r]? = (a ++ m₂ ++ b)[r]? := fun r hr ↦ by
  rcases hr with hlt | hge
  · simp [List.getElem?_append_left hlt, List.append_assoc]
  · rw [List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [hmlen]

private theorem charge_knuth_ii :
    ∀ N : ℕ, ∀ a b : List ℕ, ∀ x : ℕ, (a ++ [x, x + 1, x] ++ b).length ≤ N →
      lascouxSchutzenbergerCharge (a ++ [x, x + 1, x] ++ b) =
        lascouxSchutzenbergerCharge (a ++ [x + 1, x, x] ++ b) := by
  intro N; induction N with
  | zero => intro a b x hlen; simp at hlen
  | succ N ih =>
    intro a b x hlen
    set w₁ := a ++ [x, x + 1, x] ++ b; set w₂ := a ++ [x + 1, x, x] ++ b; set n := a.length
    have hwlen : w₁.length = w₂.length := by simp [w₁, w₂]
    have hn : n + 2 < w₁.length := by simp [w₁, n]
    have hagree : ∀ r, r < n ∨ n + 3 ≤ r → w₁[r]? = w₂[r]? :=
      getElem?_append3_outside a [x, x + 1, x] [x + 1, x, x] b rfl
    have hw1_0 : w₁[n]? = some x := by simp [w₁, n]
    have hw1_1 : w₁[n + 1]? = some (x + 1) := by simp [w₁, n]
    have hw1_2 : w₁[n + 2]? = some x := by simp [w₁, n]
    have hw2_0 : w₂[n]? = some (x + 1) := by simp [w₂, n]
    have hw2_1 : w₂[n + 1]? = some x := by simp [w₂, n]
    have hw2_2 : w₂[n + 2]? = some x := by simp [w₂, n]
    have hwin_ne : ∀ v, v ≠ x → v ≠ x + 1 → ∀ r, n ≤ r → r < n + 3 →
        w₁[r]? ≠ some v ∧ w₂[r]? ≠ some v := fun v hv1 hv2 r hr1 hr2 ↦ by
      have hcases : r = n ∨ r = n + 1 ∨ r = n + 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [hw1_0, hw1_1, hw1_2, hw2_0, hw2_1, hw2_2,
        hv1.symm, hv2.symm]
    have hstep_same : extractSubwordPositions w₁ = extractSubwordPositions w₂ →
        (∀ p ∈ extractSubwordPositions w₁, p < n ∨ n + 3 ≤ p) →
        lascouxSchutzenbergerCharge w₁ = lascouxSchutzenbergerCharge w₂ := fun hps hav ↦ by
      conv_lhs => rw [lascouxSchutzenbergerCharge]
      conv_rhs => rw [lascouxSchutzenbergerCharge]
      rw [← hps]; split_ifs with hne
      · rfl
      · congr 1
        set ps := extractSubwordPositions w₁
        have hrem_lt : (removeIndices w₁ ps).length < w₁.length := length_removeIndices_lt w₁ hne
        have hn0 : n ∉ ps := fun h ↦ by have := hav n h; omega
        have hn1 : n + 1 ∉ ps := fun h ↦ by have := hav (n + 1) h; omega
        have hn2 : n + 2 ∉ ps := fun h ↦ by have := hav (n + 2) h; omega
        have hr1 : removeIndices w₁ ps =
            removeIndicesFrom 0 a ps ++ removeIndicesFrom n [x, x + 1, x] ps ++
              removeIndicesFrom (n + 3) b ps := removeIndices_append3 a [x, x + 1, x] b ps
        have hr2 : removeIndices w₂ ps =
            removeIndicesFrom 0 a ps ++ removeIndicesFrom n [x + 1, x, x] ps ++
              removeIndicesFrom (n + 3) b ps := removeIndices_append3 a [x + 1, x, x] b ps
        have hm1 : removeIndicesFrom n [x, x + 1, x] ps = [x, x + 1, x] := by
          simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, Nat.add_assoc, hn0, hn1, hn2,
            not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
        have hm2 : removeIndicesFrom n [x + 1, x, x] ps = [x + 1, x, x] := by
          simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, Nat.add_assoc, hn0, hn1, hn2,
            not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
        rw [hr1, hr2, hm1, hm2]
        exact ih _ _ x (by rw [← hm1, ← hr1]; omega)
    rcases extractSubwordAux_split_avoid3 hwlen hagree x w₁.length 0 w₁.length
        (fun v _ hv2 ↦ hwin_ne v (by omega) (by omega)) (Or.inr (by omega)) with
      ⟨heq, hav⟩ | ⟨pref, pos', fuel', hpl, hfl, hpout, hget, hpav, he1, he2⟩
    · exact hstep_same (by unfold extractSubwordPositions; rw [← hwlen]; exact heq) hav
    · have hx3 : x + 3 ≤ w₁.length := add_three_le_of_pref_avoid3 hn hpl
        (fun j hj ↦ by simpa using hget j hj) hpav
      obtain ⟨f, hf⟩ : ∃ f, fuel' = f + 2 := ⟨fuel' - 2, by omega⟩
      have hps1 : extractSubwordPositions w₁ = pref ++ extractSubwordAux w₁ (f + 2) x pos' := by
        unfold extractSubwordPositions; simpa [hf] using he1
      have hps2 : extractSubwordPositions w₂ = pref ++ extractSubwordAux w₂ (f + 2) x pos' := by
        unfold extractSubwordPositions; rw [← hwlen]; simpa [hf] using he2
      have hstep_x := findPrevCyclic_window3_dichotomy (val := x) (r₁ := n + 2) (r₂ := n + 2)
        hwlen hn hagree hpout ⟨by omega, by omega, hw1_2, fun _ _ _ ↦ by omega⟩
        ⟨by omega, by omega, hw2_2, fun _ _ _ ↦ by omega⟩
      have hfinish_eq : ∀ p0, (p0 < n ∨ n + 2 ≤ p0) →
          findPrevCyclic w₁ pos' x = some p0 → findPrevCyclic w₂ pos' x = some p0 →
          findPrevCyclic w₁ p0 (x + 1) = some (n + 1) → findPrevCyclic w₂ p0 (x + 1) = some n →
          lascouxSchutzenbergerCharge w₁ = lascouxSchutzenbergerCharge w₂ :=
        fun p0 hp0 hfx1 hfx2 hf1 hf2 ↦ by
          obtain ⟨htl, htl_av⟩ := extractSubwordAux_eq_of_avoid3 hwlen hagree f (x + 2) (n + 1) n
            (fun v hv ↦ hwin_ne v (by omega) (by omega)) (Or.inr (by omega))
          set tail := extractSubwordAux w₁ f (x + 2) (n + 1)
          have hps1' : extractSubwordPositions w₁ = pref ++ p0 :: (n + 1) :: tail := by
            rw [hps1]; simp [extractSubwordAux, hfx1, hf1, tail]
          have hps2' : extractSubwordPositions w₂ = pref ++ p0 :: n :: tail := by
            rw [hps2]; simp [extractSubwordAux, hfx2, hf2, ← htl, tail]
          conv_lhs => rw [lascouxSchutzenbergerCharge]
          conv_rhs => rw [lascouxSchutzenbergerCharge]
          rw [hps1', hps2']
          have hne1 : pref ++ p0 :: (n + 1) :: tail ≠ [] := by simp
          have hne2 : pref ++ p0 :: n :: tail ≠ [] := by simp
          simp only [hne1, hne2, ↓reduceIte]; congr 1
          · exact positionsCharge_window3 hpav htl_av (Or.inl rfl) (Or.inr (by omega))
              (by rcases hp0 with _ | _ <;> omega)
          · congr 1
            set ps1 := pref ++ p0 :: (n + 1) :: tail
            set qs1 := pref ++ p0 :: n :: tail
            have hr1 : removeIndices w₁ ps1 =
                removeIndicesFrom 0 a ps1 ++ removeIndicesFrom n [x, x + 1, x] ps1 ++
                  removeIndicesFrom (n + 3) b ps1 := removeIndices_append3 a [x, x + 1, x] b ps1
            have hr2 : removeIndices w₂ qs1 =
                removeIndicesFrom 0 a qs1 ++ removeIndicesFrom n [x + 1, x, x] qs1 ++
                  removeIndicesFrom (n + 3) b qs1 := removeIndices_append3 a [x + 1, x, x] b qs1
            have ha_eq := removeIndicesFrom_congr (off := 0) (u := a) (ps := ps1) (qs := qs1)
              fun k _ hk ↦ by simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
            have hb_eq := removeIndicesFrom_congr (off := n + 3) (u := b) (ps := ps1) (qs := qs1)
              fun k hk _ ↦ by simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
            have hnotin : ∀ r, n ≤ r → r < n + 3 → r ∉ pref ∧ r ∉ tail := fun r h1 h2 ↦
              ⟨fun h ↦ by have := hpav r h; omega, fun h ↦ by have := htl_av r h; omega⟩
            have h0p : n ∉ ps1 := by
              simp only [ps1, List.mem_append, List.mem_cons, not_or]
              exact ⟨(hnotin n (by omega) (by omega)).1, by omega, by omega,
                (hnotin n (by omega) (by omega)).2⟩
            have h1p : n + 1 ∈ ps1 := by simp [ps1]
            have h0q : n ∈ qs1 := by simp [qs1]
            have h1q : n + 1 ∉ qs1 := by
              simp only [qs1, List.mem_append, List.mem_cons, not_or]
              exact ⟨(hnotin (n + 1) (by omega) (by omega)).1, by omega, by omega,
                (hnotin (n + 1) (by omega) (by omega)).2⟩
            have h2iff : n + 2 ∈ ps1 ↔ n + 2 ∈ qs1 := by
              simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
            have h2q : n + 2 ∈ qs1 ↔ n + 2 ∈ ps1 := h2iff.symm
            rw [hr1, hr2, ha_eq, hb_eq]; congr 1; congr 1
            by_cases h2 : n + 2 ∈ ps1 <;>
              simp only [removeIndicesFrom_cons, removeIndicesFrom_nil,
                show n + 1 + 1 = n + 2 from rfl, h0p, h1p, h0q, h1q, h2q, h2,
                not_true_eq_false, not_false_eq_true, ↓reduceIte,
                List.nil_append, List.append_nil]
      rcases hstep_x with ⟨p0, hp0_out, hfx1, hfx2⟩ | ⟨hfx1, hfx2⟩
      · rcases findPrevCyclic_window3_dichotomy (val := x + 1) (r₁ := n + 1) (r₂ := n)
            hwlen hn hagree hp0_out
            ⟨by omega, by omega, hw1_1, fun r hr1 hr2 ↦ by
              rw [show r = n + 2 by omega]; simp [hw1_2]⟩
            ⟨by omega, by omega, hw2_0, fun r hr1 hr2 ↦ by
              have : r = n + 1 ∨ r = n + 2 := by omega
              rcases this with rfl | rfl <;> simp [hw2_1, hw2_2]⟩ with
          ⟨p1, hp1_out, hf1, hf2⟩ | ⟨hf1, hf2⟩
        · obtain ⟨htl, htl_av⟩ := extractSubwordAux_eq_of_avoid3 hwlen hagree f (x + 2) p1 p1
            (fun v hv ↦ hwin_ne v (by omega) (by omega)) (Or.inl rfl)
          apply hstep_same
          · rw [hps1, hps2]; simp [extractSubwordAux, hfx1, hfx2, hf1, hf2, htl]
          · rw [hps1]; simp only [extractSubwordAux, hfx1, hf1, List.mem_append, List.mem_cons]
            rintro p (hp | rfl | rfl | hp)
            exacts [hpav p hp, hp0_out, hp1_out, htl_av p hp]
        · exact hfinish_eq p0 (by rcases hp0_out with _ | _ <;> omega) hfx1 hfx2 hf1 hf2
      · have hf1 : findPrevCyclic w₁ (n + 2) (x + 1) = some (n + 1) :=
          (findPrevCyclic_eq_some_iff w₁ (n + 2) (x + 1) (n + 1)).mpr
            ⟨by omega, hw1_1, Or.inl ⟨by omega, fun _ _ _ ↦ by omega⟩⟩
        have hf2 : findPrevCyclic w₂ (n + 2) (x + 1) = some n :=
          (findPrevCyclic_eq_some_iff w₂ (n + 2) (x + 1) n).mpr
            ⟨by omega, hw2_0, Or.inl ⟨by omega, fun r hr1 hr2 ↦ by
              rw [show r = n + 1 by omega]; simp [hw2_1]⟩⟩
        exact hfinish_eq (n + 2) (Or.inr le_rfl) hfx1 hfx2 hf1 hf2

private theorem charge_knuth_iii :
    ∀ N : ℕ, ∀ a b : List ℕ, ∀ x : ℕ, (a ++ [x + 1, x, x + 1] ++ b).length ≤ N →
      lascouxSchutzenbergerCharge (a ++ [x + 1, x, x + 1] ++ b) =
        lascouxSchutzenbergerCharge (a ++ [x + 1, x + 1, x] ++ b) := by
  intro N; induction N with
  | zero => intro a b x hlen; simp at hlen
  | succ N ih =>
    intro a b x hlen
    set w₁ := a ++ [x + 1, x, x + 1] ++ b; set w₂ := a ++ [x + 1, x + 1, x] ++ b; set n := a.length
    have hwlen : w₁.length = w₂.length := by simp [w₁, w₂]
    have hn : n + 2 < w₁.length := by simp [w₁, n]
    have hagree : ∀ r, r < n ∨ n + 3 ≤ r → w₁[r]? = w₂[r]? :=
      getElem?_append3_outside a [x + 1, x, x + 1] [x + 1, x + 1, x] b rfl
    have hw1_0 : w₁[n]? = some (x + 1) := by simp [w₁, n]
    have hw1_1 : w₁[n + 1]? = some x := by simp [w₁, n]
    have hw1_2 : w₁[n + 2]? = some (x + 1) := by simp [w₁, n]
    have hw2_0 : w₂[n]? = some (x + 1) := by simp [w₂, n]
    have hw2_1 : w₂[n + 1]? = some (x + 1) := by simp [w₂, n]
    have hw2_2 : w₂[n + 2]? = some x := by simp [w₂, n]
    have hwin_ne : ∀ v, v ≠ x → v ≠ x + 1 → ∀ r, n ≤ r → r < n + 3 →
        w₁[r]? ≠ some v ∧ w₂[r]? ≠ some v := fun v hv1 hv2 r hr1 hr2 ↦ by
      have hcases : r = n ∨ r = n + 1 ∨ r = n + 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [hw1_0, hw1_1, hw1_2, hw2_0, hw2_1, hw2_2,
        hv1.symm, hv2.symm]
    have hstep_same : extractSubwordPositions w₁ = extractSubwordPositions w₂ →
        (∀ p ∈ extractSubwordPositions w₁, p < n ∨ n + 3 ≤ p) →
        lascouxSchutzenbergerCharge w₁ = lascouxSchutzenbergerCharge w₂ := fun hps hav ↦ by
      conv_lhs => rw [lascouxSchutzenbergerCharge]
      conv_rhs => rw [lascouxSchutzenbergerCharge]
      rw [← hps]; split_ifs with hne
      · rfl
      · congr 1
        set ps := extractSubwordPositions w₁
        have hrem_lt : (removeIndices w₁ ps).length < w₁.length := length_removeIndices_lt w₁ hne
        have hn0 : n ∉ ps := fun h ↦ by have := hav n h; omega
        have hn1 : n + 1 ∉ ps := fun h ↦ by have := hav (n + 1) h; omega
        have hn2 : n + 2 ∉ ps := fun h ↦ by have := hav (n + 2) h; omega
        have hr1 : removeIndices w₁ ps =
            removeIndicesFrom 0 a ps ++ removeIndicesFrom n [x + 1, x, x + 1] ps ++
              removeIndicesFrom (n + 3) b ps := removeIndices_append3 a [x + 1, x, x + 1] b ps
        have hr2 : removeIndices w₂ ps =
            removeIndicesFrom 0 a ps ++ removeIndicesFrom n [x + 1, x + 1, x] ps ++
              removeIndicesFrom (n + 3) b ps := removeIndices_append3 a [x + 1, x + 1, x] b ps
        have hm1 : removeIndicesFrom n [x + 1, x, x + 1] ps = [x + 1, x, x + 1] := by
          simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, Nat.add_assoc, hn0, hn1, hn2,
            not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
        have hm2 : removeIndicesFrom n [x + 1, x + 1, x] ps = [x + 1, x + 1, x] := by
          simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, Nat.add_assoc, hn0, hn1, hn2,
            not_false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil]
        rw [hr1, hr2, hm1, hm2]
        exact ih _ _ x (by rw [← hm1, ← hr1]; omega)
    rcases extractSubwordAux_split_avoid3 hwlen hagree x w₁.length 0 w₁.length
        (fun v _ hv2 ↦ hwin_ne v (by omega) (by omega)) (Or.inr (by omega)) with
      ⟨heq, hav⟩ | ⟨pref, pos', fuel', hpl, hfl, hpout, hget, hpav, he1, he2⟩
    · exact hstep_same (by unfold extractSubwordPositions; rw [← hwlen]; exact heq) hav
    · have hx3 : x + 3 ≤ w₁.length := add_three_le_of_pref_avoid3 hn hpl
        (fun j hj ↦ by simpa using hget j hj) hpav
      obtain ⟨f, hf⟩ : ∃ f, fuel' = f + 2 := ⟨fuel' - 2, by omega⟩
      have hps1 : extractSubwordPositions w₁ = pref ++ extractSubwordAux w₁ (f + 2) x pos' := by
        unfold extractSubwordPositions; simpa [hf] using he1
      have hps2 : extractSubwordPositions w₂ = pref ++ extractSubwordAux w₂ (f + 2) x pos' := by
        unfold extractSubwordPositions; rw [← hwlen]; simpa [hf] using he2
      rcases findPrevCyclic_window3_dichotomy (val := x) (r₁ := n + 1) (r₂ := n + 2)
          hwlen hn hagree hpout
          ⟨by omega, by omega, hw1_1, fun r hr1 hr2 ↦ by
            rw [show r = n + 2 by omega]; simp [hw1_2]⟩
          ⟨by omega, by omega, hw2_2, fun _ _ _ ↦ by omega⟩ with
        ⟨p0, hp0_out, hfx1, hfx2⟩ | ⟨hfx1, hfx2⟩
      · rcases findPrevCyclic_window3_dichotomy (val := x + 1) (r₁ := n + 2) (r₂ := n + 1)
            hwlen hn hagree hp0_out
            ⟨by omega, by omega, hw1_2, fun _ _ _ ↦ by omega⟩
            ⟨by omega, by omega, hw2_1, fun r hr1 hr2 ↦ by
              rw [show r = n + 2 by omega]; simp [hw2_2]⟩ with
          ⟨p1, hp1_out, hf1, hf2⟩ | ⟨hf1, hf2⟩
        · obtain ⟨htl, htl_av⟩ := extractSubwordAux_eq_of_avoid3 hwlen hagree f (x + 2) p1 p1
            (fun v hv ↦ hwin_ne v (by omega) (by omega)) (Or.inl rfl)
          apply hstep_same
          · rw [hps1, hps2]; simp [extractSubwordAux, hfx1, hfx2, hf1, hf2, htl]
          · rw [hps1]; simp only [extractSubwordAux, hfx1, hf1, List.mem_append, List.mem_cons]
            rintro p (hp | rfl | rfl | hp)
            exacts [hpav p hp, hp0_out, hp1_out, htl_av p hp]
        · obtain ⟨htl, htl_av⟩ := extractSubwordAux_eq_of_avoid3 hwlen hagree f (x + 2)
            (n + 2) (n + 1) (fun v hv ↦ hwin_ne v (by omega) (by omega)) (Or.inr (by omega))
          set tail := extractSubwordAux w₁ f (x + 2) (n + 2)
          set ps1 := pref ++ p0 :: (n + 2) :: tail
          set qs1 := pref ++ p0 :: (n + 1) :: tail
          have hps1' : extractSubwordPositions w₁ = ps1 := by
            rw [hps1]; simp [extractSubwordAux, hfx1, hf1, tail, ps1]
          have hps2' : extractSubwordPositions w₂ = qs1 := by
            rw [hps2]; simp [extractSubwordAux, hfx2, hf2, ← htl, tail, qs1]
          conv_lhs => rw [lascouxSchutzenbergerCharge]
          conv_rhs => rw [lascouxSchutzenbergerCharge]
          rw [hps1', hps2']
          have hne1 : ps1 ≠ [] := by simp [ps1]
          have hne2 : qs1 ≠ [] := by simp [qs1]
          simp only [hne1, hne2, ↓reduceIte]; congr 1
          · exact positionsCharge_window3 hpav htl_av (Or.inl rfl) (Or.inr (by omega))
              (by rcases hp0_out with _ | _ <;> omega)
          · congr 1
            have hr1 : removeIndices w₁ ps1 =
                removeIndicesFrom 0 a ps1 ++ removeIndicesFrom n [x + 1, x, x + 1] ps1 ++
                  removeIndicesFrom (n + 3) b ps1 := removeIndices_append3 a [x + 1, x, x + 1] b ps1
            have hr2 : removeIndices w₂ qs1 =
                removeIndicesFrom 0 a qs1 ++ removeIndicesFrom n [x + 1, x + 1, x] qs1 ++
                  removeIndicesFrom (n + 3) b qs1 := removeIndices_append3 a [x + 1, x + 1, x] b qs1
            have ha_eq := removeIndicesFrom_congr (off := 0) (u := a) (ps := ps1) (qs := qs1)
              fun k _ hk ↦ by simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
            have hb_eq := removeIndicesFrom_congr (off := n + 3) (u := b) (ps := ps1) (qs := qs1)
              fun k hk _ ↦ by simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
            have hnotin : ∀ r, n ≤ r → r < n + 3 → r ∉ pref ∧ r ∉ tail := fun r h1 h2 ↦
              ⟨fun h ↦ by have := hpav r h; omega, fun h ↦ by have := htl_av r h; omega⟩
            have h0p : n ∉ ps1 := by
              simp only [ps1, List.mem_append, List.mem_cons, not_or]
              exact ⟨(hnotin n (by omega) (by omega)).1, by omega, by omega,
                (hnotin n (by omega) (by omega)).2⟩
            have h1p : n + 1 ∉ ps1 := by
              simp only [ps1, List.mem_append, List.mem_cons, not_or]
              exact ⟨(hnotin (n + 1) (by omega) (by omega)).1, by omega, by omega,
                (hnotin (n + 1) (by omega) (by omega)).2⟩
            have h2p : n + 2 ∈ ps1 := by simp [ps1]
            have h0q : n ∉ qs1 := by
              simp only [qs1, List.mem_append, List.mem_cons, not_or]
              exact ⟨(hnotin n (by omega) (by omega)).1, by omega, by omega,
                (hnotin n (by omega) (by omega)).2⟩
            have h1q : n + 1 ∈ qs1 := by simp [qs1]
            have h2q : n + 2 ∉ qs1 := by
              simp only [qs1, List.mem_append, List.mem_cons, not_or]
              exact ⟨(hnotin (n + 2) (by omega) (by omega)).1, by omega, by omega,
                (hnotin (n + 2) (by omega) (by omega)).2⟩
            rw [hr1, hr2, ha_eq, hb_eq]; congr 1; congr 1
            simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, Nat.add_assoc, h0p, h1p, h2p,
              h0q, h1q, h2q, not_true_eq_false, not_false_eq_true, ↓reduceIte, List.nil_append,
              List.append_nil]
      · have hf1 : findPrevCyclic w₁ (n + 1) (x + 1) = some n :=
          (findPrevCyclic_eq_some_iff w₁ (n + 1) (x + 1) n).mpr
            ⟨by omega, hw1_0, Or.inl ⟨by omega, fun _ _ _ ↦ by omega⟩⟩
        have hf2 : findPrevCyclic w₂ (n + 2) (x + 1) = some (n + 1) :=
          (findPrevCyclic_eq_some_iff w₂ (n + 2) (x + 1) (n + 1)).mpr
            ⟨by omega, hw2_1, Or.inl ⟨by omega, fun _ _ _ ↦ by omega⟩⟩
        obtain ⟨htl, htl_av⟩ := extractSubwordAux_eq_of_avoid3 hwlen hagree f (x + 2) n (n + 1)
          (fun v hv ↦ hwin_ne v (by omega) (by omega)) (Or.inr (by omega))
        set tail := extractSubwordAux w₁ f (x + 2) n
        set ps1 := pref ++ (n + 1) :: n :: tail
        set qs1 := pref ++ (n + 2) :: (n + 1) :: tail
        have hps1' : extractSubwordPositions w₁ = ps1 := by
          rw [hps1]; simp [extractSubwordAux, hfx1, hf1, tail, ps1]
        have hps2' : extractSubwordPositions w₂ = qs1 := by
          rw [hps2]; simp [extractSubwordAux, hfx2, hf2, ← htl, tail, qs1]
        conv_lhs => rw [lascouxSchutzenbergerCharge]
        conv_rhs => rw [lascouxSchutzenbergerCharge]
        rw [hps1', hps2']
        have hne1 : ps1 ≠ [] := by simp [ps1]
        have hne2 : qs1 ≠ [] := by simp [qs1]
        simp only [hne1, hne2, ↓reduceIte]; congr 1
        · exact positionsCharge_window3 hpav htl_av (Or.inr (by omega)) (Or.inr (by omega))
            (by omega)
        · congr 1
          have hr1 : removeIndices w₁ ps1 =
              removeIndicesFrom 0 a ps1 ++ removeIndicesFrom n [x + 1, x, x + 1] ps1 ++
                removeIndicesFrom (n + 3) b ps1 := removeIndices_append3 a [x + 1, x, x + 1] b ps1
          have hr2 : removeIndices w₂ qs1 =
              removeIndicesFrom 0 a qs1 ++ removeIndicesFrom n [x + 1, x + 1, x] qs1 ++
                removeIndicesFrom (n + 3) b qs1 := removeIndices_append3 a [x + 1, x + 1, x] b qs1
          have ha_eq := removeIndicesFrom_congr (off := 0) (u := a) (ps := ps1) (qs := qs1)
            fun k _ hk ↦ by simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
          have hb_eq := removeIndicesFrom_congr (off := n + 3) (u := b) (ps := ps1) (qs := qs1)
            fun k hk _ ↦ by simp only [ps1, qs1, List.mem_append, List.mem_cons]; grind
          have hnotin : ∀ r, n ≤ r → r < n + 3 → r ∉ pref ∧ r ∉ tail := fun r h1 h2 ↦
            ⟨fun h ↦ by have := hpav r h; omega, fun h ↦ by have := htl_av r h; omega⟩
          have h0p : n ∈ ps1 := by simp [ps1]
          have h1p : n + 1 ∈ ps1 := by simp [ps1]
          have h2p : n + 2 ∉ ps1 := by
            simp only [ps1, List.mem_append, List.mem_cons, not_or]
            exact ⟨(hnotin (n + 2) (by omega) (by omega)).1, by omega, by omega,
              (hnotin (n + 2) (by omega) (by omega)).2⟩
          have h0q : n ∉ qs1 := by
            simp only [qs1, List.mem_append, List.mem_cons, not_or]
            exact ⟨(hnotin n (by omega) (by omega)).1, by omega, by omega,
              (hnotin n (by omega) (by omega)).2⟩
          have h1q : n + 1 ∈ qs1 := by simp [qs1]
          have h2q : n + 2 ∈ qs1 := by simp [qs1]
          rw [hr1, hr2, ha_eq, hb_eq]; congr 1; congr 1
          simp only [removeIndicesFrom_cons, removeIndicesFrom_nil, Nat.add_assoc, h0p, h1p, h2p,
            h0q, h1q, h2q, not_true_eq_false, not_false_eq_true, ↓reduceIte, List.nil_append,
            List.append_nil]

private def chargeCon : Con (FreeMonoid ℕ) where
  r u v := ∀ a b : List ℕ,
    lascouxSchutzenbergerCharge (a ++ FreeMonoid.toList u ++ b) =
      lascouxSchutzenbergerCharge (a ++ FreeMonoid.toList v ++ b)
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h a b ↦ (h a b).symm, fun h1 h2 a b ↦ (h1 a b).trans (h2 a b)⟩
  mul' := fun {w x y z} h1 h2 a b ↦ by
    have ha := h1 a (FreeMonoid.toList y ++ b)
    have hb := h2 (a ++ FreeMonoid.toList x) b
    rw [List.append_assoc] at hb
    simpa [List.append_assoc] using ha.trans hb

/-- **Knuth (plactic) invariance of Lascoux--Schützenberger charge**: Knuth-equivalent words in
`List ℕ` have the same Lascoux--Schützenberger charge. -/
theorem lascouxSchutzenbergerCharge_eq_of_knuthCon {u v : List ℕ}
    (h : FreeMonoid.knuthCon ℕ (FreeMonoid.ofList u) (FreeMonoid.ofList v)) :
    lascouxSchutzenbergerCharge u = lascouxSchutzenbergerCharge v := by
  have hle : FreeMonoid.knuthCon ℕ ≤ chargeCon := by
    rw [FreeMonoid.knuthCon_def, Con.conGen_le]
    intro x y hxy a b
    rcases FreeMonoid.knuthRel_iff.mp hxy with
      ⟨p, q, r, hpq, hqr, rfl, rfl⟩ | ⟨p, q, r, hpq, hqr, rfl, rfl⟩
    · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
      by_cases hpr : p + 2 ≤ r
      · simpa [List.append_assoc] using
          charge_swap_far (a ++ [p, r] ++ (q :: b)).length a (q :: b) p r le_rfl hpr
      · have hq : q = p := by omega
        have hr : r = p + 1 := by omega
        rw [hq, hr]
        simpa [List.append_assoc] using
          charge_knuth_ii (a ++ [p, p + 1, p] ++ b).length a b p le_rfl
    · simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
      by_cases hpr : p + 2 ≤ r
      · simpa [List.append_assoc] using
          charge_swap_far ((a ++ [q]) ++ [p, r] ++ b).length (a ++ [q]) b p r le_rfl hpr
      · have hq : q = p + 1 := by omega
        have hr : r = p + 1 := by omega
        rw [hq, hr]
        simpa [List.append_assoc] using
          charge_knuth_iii (a ++ [p + 1, p, p + 1] ++ b).length a b p le_rfl
  simpa using hle h [] []

/-! ### Part 3: Concrete Non-Vacuity Witnesses -/

private theorem charge_of_perm_range3 {w : List ℕ}
    (hw : w.Perm (List.range 3)) : lascouxSchutzenbergerCharge w = standardCharge 3 w :=
  lascouxSchutzenbergerCharge_of_standard hw

/-- Explicit charge values on standard words of length `3`. -/
theorem standardCharge_witnesses_three :
    lascouxSchutzenbergerCharge [2, 1, 0] = 0 ∧
      lascouxSchutzenbergerCharge [1, 2, 0] = 1 ∧
      lascouxSchutzenbergerCharge [2, 0, 1] = 2 ∧
      lascouxSchutzenbergerCharge [0, 1, 2] = 3 := by
  have hp1 : ([2, 1, 0] : List ℕ).Perm (List.range 3) :=
    List.perm_iff_count.mpr fun a ↦ by match a with | 0 | 1 | 2 | _ + 3 => rfl
  have hp2 : ([1, 2, 0] : List ℕ).Perm (List.range 3) :=
    List.perm_iff_count.mpr fun a ↦ by match a with | 0 | 1 | 2 | _ + 3 => rfl
  have hp3 : ([2, 0, 1] : List ℕ).Perm (List.range 3) :=
    List.perm_iff_count.mpr fun a ↦ by match a with | 0 | 1 | 2 | _ + 3 => rfl
  have hp4 : ([0, 1, 2] : List ℕ).Perm (List.range 3) := List.Perm.refl _
  rw [charge_of_perm_range3 hp1, charge_of_perm_range3 hp2, charge_of_perm_range3 hp3,
    charge_of_perm_range3 hp4]
  decide

/-- Concrete witness of Knuth invariance of charge on `[2, 0, 1] ~ [0, 2, 1]`. -/
theorem knuthInvariance_witness_two_zero_one :
    FreeMonoid.knuthCon ℕ (FreeMonoid.ofList [2, 0, 1]) (FreeMonoid.ofList [0, 2, 1]) ∧
      lascouxSchutzenbergerCharge [2, 0, 1] = 2 ∧
      lascouxSchutzenbergerCharge [0, 2, 1] = 2 := by
  have hrel : FreeMonoid.KnuthRel ℕ (FreeMonoid.ofList [0, 2, 1]) (FreeMonoid.ofList [2, 0, 1]) :=
    FreeMonoid.knuthRel_iff.mpr <| Or.inl ⟨0, 1, 2, by omega, by omega, rfl, rfl⟩
  have hcon : FreeMonoid.knuthCon ℕ (FreeMonoid.ofList [2, 0, 1]) (FreeMonoid.ofList [0, 2, 1]) :=
    (FreeMonoid.knuthCon ℕ).symm <| by
      rw [FreeMonoid.knuthCon_def]; exact (Con.conGen_le.mp le_rfl) _ _ hrel
  have hp : ([0, 2, 1] : List ℕ).Perm (List.range 3) :=
    List.perm_iff_count.mpr fun a ↦ by match a with | 0 | 1 | 2 | _ + 3 => rfl
  have h021 : lascouxSchutzenbergerCharge [0, 2, 1] = 2 := by
    rw [charge_of_perm_range3 hp]; decide
  exact ⟨hcon, (lascouxSchutzenbergerCharge_eq_of_knuthCon hcon).trans h021, h021⟩

end YoungDiagram.TypeACrystal
