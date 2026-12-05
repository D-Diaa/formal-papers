module

public import PaperLib.Combinatorics.Permutation.CyclicArrangement
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear and Cyclic Pinnacle–Vale Statistics on Words

Foundational theory of linear and cyclic peaks and vales on finite words over `[LinearOrder α]`,
without assuming duplicate-freeness (`List.Nodup`), together with the cyclic pinnacle–vale
balance theorem proved via a telescopic `ℤ`-sum.

## Main declarations

- `PaperLib.List.isPeakAt_map_of_strictMono`, `PaperLib.List.peakWord_map_of_strictMono`:
  invariance of `List.IsPeakAt` and `List.peakWord` under strictly monotone maps.
- `PaperLib.List.IsValeAt`, `PaperLib.List.valeWord`, `PaperLib.List.pinnacles`,
  `PaperLib.List.pinnacleFinset`, `PaperLib.List.vales`, `PaperLib.List.valeSet`: linear vale
  predicate and word, multiset and finset pinnacle/vale statistics, `StrictMono` and `StrictAnti`
  transport, reversal invariance, duplicate-free characterizations
  (`PaperLib.List.mem_pinnacleFinset_iff_of_nodup`, `PaperLib.List.mem_valeSet_iff_of_nodup`), and
  disjointness (`PaperLib.List.disjoint_pinnacleFinset_valeSet_of_nodup`).
- `PaperLib.Equiv.Perm.peakValSet_eq_toWord_pinnacleFinset`,
  `PaperLib.Combinatorics.permOneBasedList_eq_map_toWord`: bridges connecting
  `Equiv.Perm.peakValSet`, `Equiv.Perm.toWord`, and `PaperLib.Combinatorics.permOneBasedList`.
- `PaperLib.List.IsCyclicPeakAt`, `PaperLib.List.IsCyclicValeAt`, `PaperLib.List.cyclicPeakWord`,
  `PaperLib.List.cyclicValeWord`, `PaperLib.List.cyclicPinnacles`,
  `PaperLib.List.cyclicPinnacleSet`, `PaperLib.List.cyclicVales`, `PaperLib.List.cyclicValeSet`:
  cyclic peak and vale statistics with rotation, reversal, and `StrictMono` invariance.
- `PaperLib.List.length_cyclicPeakWord_eq_length_cyclicValeWord`,
  `PaperLib.List.length_cyclicPeakWord_eq_length_cyclicValeWord_of_nodup`,
  `PaperLib.List.card_cyclicPinnacles_eq_card_cyclicVales`,
  `PaperLib.List.card_cyclicPinnacles_eq_card_cyclicVales_of_nodup`,
  `PaperLib.List.card_cyclicPinnacleSet_eq_card_cyclicValeSet_of_nodup`: the cyclic pinnacle–vale
  balance theorem for cyclically adjacent-distinct and duplicate-free words.

## References

- R. Davis, S. A. Nelson, T. K. Petersen, and B. E. Tenner, *The pinnacle set of a permutation*,
  Discrete Mathematics (2018), DOI: 10.1016/j.disc.2018.08.011.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Advances in Mathematics (2007),
  DOI: 10.1016/j.aim.2006.05.016.
- T. K. Petersen, *Eulerian Numbers*, Birkhäuser Advanced Texts Basler Lehrbücher, Birkhäuser
  (2015), DOI: 10.1007/978-1-4939-3091-3.
- S. Kitaev, *Patterns in Permutations and Words*, Springer (2011),
  DOI: 10.1007/978-3-642-17333-2.
-/

public section

private lemma finRange_filter_map_cast {α : Type*} {n m : ℕ} (h : n = m)
    (p : Fin n → Bool) (f : Fin n → α) :
    ((List.finRange n).filter p).map f =
      ((List.finRange m).filter (fun i ↦ p (i.cast h.symm))).map (fun i ↦ f (i.cast h.symm)) := by
  subst h; rfl

private lemma finRange_rotate (n r : ℕ) :
    (List.finRange n).rotate r =
      (List.finRange n).map (fun i ↦ ⟨(i.val + r) % n, Nat.mod_lt _ i.pos⟩) := by
  refine List.ext_getElem (by simp) fun k _ _ ↦ ?_
  simp only [List.getElem_rotate, List.length_finRange, List.getElem_finRange, List.getElem_map]
  rfl

private lemma finRange_reverse_eq_map (n : ℕ) :
    (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ Fin.ext ?_
  simp only [List.length_reverse, List.length_finRange] at hi
  simp; omega

private lemma length_finRange_filter_eq_sum_ite {n : ℕ} (p : Fin n → Bool) :
    (((List.finRange n).filter p).length : ℤ) =
      ∑ i : Fin n, if p i = true then (1 : ℤ) else 0 := by
  have hcard : ((List.finRange n).filter p).length =
      (Finset.univ.filter (fun i : Fin n ↦ p i = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext i; simp
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma list_filter_map_rotate_congr {α : Type*} {n : ℕ} (w : List α)
    (hw : w.length = n) (P Q : Fin n → Bool) (r : ℕ)
    (hPQ : ∀ i : Fin n, P i = Q ⟨(i.val + r) % n, Nat.mod_lt _ i.pos⟩) :
    (((List.finRange n).filter P).map (fun i ↦ (w.rotate r)[i.val]'(by simp [hw]))) ~r
      (((List.finRange n).filter Q).map (fun i ↦ w[i.val]'(hw ▸ i.isLt))) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have h1 : (((List.finRange n).filter P).map (fun i ↦ (w.rotate r)[i.val]'(by simp [hw]))) =
      (((List.finRange n).rotate r).filter Q).map (fun i ↦ w[i.val]'(hw ▸ i.isLt)) := by
    rw [finRange_rotate, List.filter_map, List.map_map]
    have hfilt : (List.finRange n).filter
        (Q ∘ fun i : Fin n ↦ ⟨(i.val + r) % n, Nat.mod_lt _ i.pos⟩) =
        (List.finRange n).filter P :=
      List.filter_congr fun i _ ↦ (hPQ i).symm
    rw [hfilt]
    exact List.map_congr_left fun i _ ↦ by simp [List.getElem_rotate, hw]
  rw [h1]
  have hlen : (List.finRange n).length = n := List.length_finRange
  have hmod : r % n ≤ (List.finRange n).length := by rw [hlen]; exact (Nat.mod_lt r hpos).le
  rw [← List.rotate_mod, hlen, List.rotate_eq_drop_append_take hmod]
  let B := (List.finRange n).drop (r % n)
  rw [List.filter_append, List.map_append]
  conv_rhs => rw [← List.take_append_drop (r % n) (List.finRange n), List.filter_append,
    List.map_append]
  exact ⟨((B.filter Q).map (fun i ↦ w[i.val]'(hw ▸ i.isLt))).length,
    List.rotate_append_length_eq _ _⟩

private lemma list_filter_map_congr {α β : Type*} (n : ℕ) (P Q : Fin n → Bool)
    (f : Fin n → α) (g : Fin n → β) (h : α → β)
    (hPQ : ∀ i : Fin n, P i = Q i) (hfg : ∀ i : Fin n, g i = h (f i)) :
    ((List.finRange n).filter P).map g = (((List.finRange n).filter Q).map f).map h := by
  rw [List.filter_congr fun i _ ↦ hPQ i, List.map_map]
  exact List.map_congr_left fun i _ ↦ hfg i

private lemma int_ite_balance {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) :
    (if a < b then (1 : ℤ) else 0) - (if b < c then 1 else 0) =
      (if a < b ∧ c < b then 1 else 0) - (if b < a ∧ b < c then 1 else 0) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
  · simp only [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, and_false, false_and, ↓reduceIte,
      sub_self]
  · simp only [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, and_self, ↓reduceIte]
  · simp only [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, and_self, ↓reduceIte]
  · simp only [h1, h2, not_lt_of_gt h1, not_lt_of_gt h2, false_and, and_false, ↓reduceIte]

/-! ### Linear word vales, pinnacles, and peak-word maps -/

namespace PaperLib.List

section LinearWordStatistics

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

@[simp] theorem not_isPeakAt_nil (k : ℕ) : ¬ ([] : List α).IsPeakAt k := by
  rintro ⟨_, h2, _⟩; simp at h2

@[simp] theorem not_isPeakAt_singleton (a : α) (k : ℕ) : ¬ [a].IsPeakAt k := by
  rintro ⟨_, h2, _⟩; simp at h2

@[simp] theorem not_isPeakAt_pair (a b : α) (k : ℕ) : ¬ [a, b].IsPeakAt k := by
  rintro ⟨_, h2, _⟩; simp at h2; omega

@[simp, grind =] theorem peakWord_pair (a b : α) : [a, b].peakWord = [] := by
  simp [_root_.List.peakWord_def, _root_.List.finRange_succ]

/-- Strictly monotone maps preserve linear peak positions. -/
theorem isPeakAt_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) (k : ℕ) :
    (w.map f).IsPeakAt k ↔ w.IsPeakAt k := by
  simp only [_root_.List.isPeakAt_def, _root_.List.length_map]
  constructor <;> rintro ⟨h1, h2, hlt1, hlt2⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
  · exact hf.lt_iff_lt.mp (by simpa [_root_.List.getElem_map] using hlt1)
  · exact hf.lt_iff_lt.mp (by simpa [_root_.List.getElem_map] using hlt2)
  · simpa [_root_.List.getElem_map] using hf hlt1
  · simpa [_root_.List.getElem_map] using hf hlt2

/-- Strictly monotone maps commute with `List.peakWord`. -/
theorem peakWord_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    (w.map f).peakWord = w.peakWord.map f := by
  rw [_root_.List.peakWord_def, _root_.List.peakWord_def,
    finRange_filter_map_cast (_root_.List.length_map f)]
  exact list_filter_map_congr w.length _ _ _ _ f
    (fun i ↦ by simp [isPeakAt_map_of_strictMono hf]) (fun i ↦ by simp)

/-- Position `k` is a vale (interior strict local minimum) of `w`. -/
@[expose] def IsValeAt (w : List α) (k : ℕ) : Prop :=
  ∃ (h1 : 0 < k) (h2 : k + 1 < w.length), w[k] < w[k - 1] ∧ w[k] < w[k + 1]

theorem isValeAt_def (w : List α) (k : ℕ) :
    IsValeAt w k ↔ ∃ (h1 : 0 < k) (h2 : k + 1 < w.length), w[k] < w[k - 1] ∧ w[k] < w[k + 1] :=
  Iff.rfl

/-- Computable decidability of `PaperLib.List.IsValeAt`. -/
instance instDecidableIsValeAt (w : List α) (k : ℕ) : Decidable (IsValeAt w k) :=
  if h1 : 0 < k then
    if h2 : k + 1 < w.length then
      decidable_of_iff (w[k] < w[k - 1] ∧ w[k] < w[k + 1])
        ⟨fun h ↦ ⟨h1, h2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'
  else isFalse fun ⟨h1', _⟩ ↦ h1 h1'

/-- `w` has a vale at `k` iff `w.map OrderDual.toDual` has a peak at `k`. -/
theorem isValeAt_iff_isPeakAt_toDual (w : List α) (k : ℕ) :
    IsValeAt w k ↔ (w.map OrderDual.toDual).IsPeakAt k := by
  simp only [isValeAt_def, _root_.List.isPeakAt_def, _root_.List.length_map]
  constructor <;> rintro ⟨h1, h2, hlt1, hlt2⟩ <;> exact ⟨h1, h2, by simpa using hlt1,
    by simpa using hlt2⟩

@[simp] theorem not_isValeAt_zero (w : List α) : ¬ IsValeAt w 0 :=
  fun ⟨h1, _⟩ ↦ Nat.lt_irrefl 0 h1

@[simp] theorem not_isValeAt_nil (k : ℕ) : ¬ IsValeAt ([] : List α) k := by
  rw [isValeAt_iff_isPeakAt_toDual, _root_.List.map_nil]; simp

@[simp] theorem not_isValeAt_singleton (a : α) (k : ℕ) : ¬ IsValeAt [a] k := by
  rw [isValeAt_iff_isPeakAt_toDual, _root_.List.map_singleton]; simp

@[simp] theorem not_isValeAt_pair (a b : α) (k : ℕ) : ¬ IsValeAt [a, b] k := by
  rw [isValeAt_iff_isPeakAt_toDual, _root_.List.map_cons, _root_.List.map_singleton]; simp

/-- Strictly monotone maps preserve linear vale positions. -/
theorem isValeAt_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) (k : ℕ) :
    IsValeAt (w.map f) k ↔ IsValeAt w k := by
  rw [isValeAt_iff_isPeakAt_toDual, isValeAt_iff_isPeakAt_toDual]
  let g : αᵒᵈ → βᵒᵈ := fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x))
  have hg : StrictMono g := fun _ _ hab ↦ hf hab
  have hmap : (w.map f).map OrderDual.toDual = (w.map OrderDual.toDual).map g := by
    simp [_root_.List.map_map, g]
  rw [hmap, isPeakAt_map_of_strictMono hg]

/-- Strictly antitone maps exchange linear peaks and vales. -/
theorem isPeakAt_map_of_strictAnti {φ : α → β} (hφ : StrictAnti φ) (w : List α) (k : ℕ) :
    (w.map φ).IsPeakAt k ↔ IsValeAt w k := by
  rw [isValeAt_iff_isPeakAt_toDual]
  let g : αᵒᵈ → β := fun x ↦ φ (OrderDual.ofDual x)
  have hg : StrictMono g := fun _ _ hab ↦ hφ hab
  have hmap : w.map φ = (w.map OrderDual.toDual).map g := by simp [_root_.List.map_map, g]
  rw [hmap, isPeakAt_map_of_strictMono hg]

/-- Strictly antitone maps send linear vales to linear peaks. -/
theorem isValeAt_map_of_strictAnti {φ : α → β} (hφ : StrictAnti φ) (w : List α) (k : ℕ) :
    IsValeAt (w.map φ) k ↔ w.IsPeakAt k := by
  rw [isValeAt_iff_isPeakAt_toDual]
  let g : α → βᵒᵈ := fun x ↦ OrderDual.toDual (φ x)
  have hg : StrictMono g := fun _ _ hab ↦ hφ hab
  have hmap : (w.map φ).map OrderDual.toDual = w.map g := by simp [_root_.List.map_map, g]
  rw [hmap, isPeakAt_map_of_strictMono hg]

/-- The vale word of `w`, consisting of all vale values `w[k]` read from left to right. -/
@[expose] def valeWord (w : List α) : List α :=
  ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsValeAt w i.val))).map
    (fun i ↦ w[i.val])

theorem valeWord_def (w : List α) :
    valeWord w =
      ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsValeAt w i.val))).map
        (fun i ↦ w[i.val]) := rfl

theorem valeWord_eq_map_ofDual_peakWord (w : List α) :
    valeWord w = (w.map OrderDual.toDual).peakWord.map OrderDual.ofDual := by
  rw [valeWord_def, _root_.List.peakWord_def,
    finRange_filter_map_cast (_root_.List.length_map OrderDual.toDual)]
  exact list_filter_map_congr w.length _ _ _ _ OrderDual.ofDual
    (fun i ↦ by simp [isValeAt_iff_isPeakAt_toDual]) (fun i ↦ by simp)

@[simp, grind =] theorem valeWord_nil : valeWord ([] : List α) = [] := rfl

@[simp, grind =] theorem valeWord_singleton (a : α) : valeWord [a] = [] := by
  simp [valeWord_def, _root_.List.finRange_succ]

@[simp, grind =] theorem valeWord_pair (a b : α) : valeWord [a, b] = [] := by
  simp [valeWord_def, _root_.List.finRange_succ]

theorem mem_valeWord_iff (w : List α) (v : α) :
    v ∈ valeWord w ↔ ∃ (k : ℕ) (hk : k < w.length), IsValeAt w k ∧ w[k] = v := by
  simp only [valeWord_def, _root_.List.mem_map, _root_.List.mem_filter, _root_.List.mem_finRange,
    true_and, decide_eq_true_eq]
  exact ⟨fun ⟨i, hv, heq⟩ ↦ ⟨i.val, i.isLt, hv, heq⟩, fun ⟨k, hk, hv, heq⟩ ↦ ⟨⟨k, hk⟩, hv, heq⟩⟩

@[simp, grind =] theorem valeWord_reverse (w : List α) :
    valeWord w.reverse = (valeWord w).reverse := by
  rw [valeWord_eq_map_ofDual_peakWord, valeWord_eq_map_ofDual_peakWord, _root_.List.map_reverse,
    _root_.List.peakWord_reverse, _root_.List.map_reverse]

/-- Strictly monotone maps commute with `PaperLib.List.valeWord`. -/
theorem valeWord_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    valeWord (w.map f) = (valeWord w).map f := by
  rw [valeWord_eq_map_ofDual_peakWord, valeWord_eq_map_ofDual_peakWord]
  let g : αᵒᵈ → βᵒᵈ := fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x))
  have hg : StrictMono g := fun _ _ hab ↦ hf hab
  have hmap : (w.map f).map OrderDual.toDual = (w.map OrderDual.toDual).map g := by
    simp [_root_.List.map_map, g]
  rw [hmap, peakWord_map_of_strictMono hg, _root_.List.map_map]
  simp [_root_.List.map_map, g]

theorem nodup_valeWord {w : List α} (hw : w.Nodup) : (valeWord w).Nodup := by
  rw [valeWord_eq_map_ofDual_peakWord]
  exact (_root_.List.nodup_peakWord (hw.map fun _ _ h ↦ OrderDual.toDual.injective h)).map
    OrderDual.ofDual.injective

/-- The pinnacle multiset of `w`. -/
@[expose] def pinnacles (w : List α) : Multiset α := (w.peakWord : Multiset α)

theorem pinnacles_def (w : List α) : pinnacles w = (w.peakWord : Multiset α) := rfl

@[simp, grind =] theorem pinnacles_nil : pinnacles ([] : List α) = 0 := rfl

@[simp, grind =] theorem pinnacles_singleton (a : α) : pinnacles [a] = 0 := by
  simp [pinnacles_def]

@[simp, grind =] theorem pinnacles_pair (a b : α) : pinnacles [a, b] = 0 := by
  simp [pinnacles_def]

@[simp, grind =] theorem mem_pinnacles_iff (w : List α) (v : α) :
    v ∈ pinnacles w ↔ v ∈ w.peakWord := Iff.rfl

@[simp, grind =] theorem pinnacles_reverse (w : List α) : pinnacles w.reverse = pinnacles w := by
  simp [pinnacles_def]

theorem pinnacles_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    pinnacles (w.map f) = (pinnacles w).map f := by
  simp [pinnacles_def, peakWord_map_of_strictMono hf]

theorem nodup_pinnacles {w : List α} (hw : w.Nodup) : (pinnacles w).Nodup :=
  Multiset.coe_nodup.mpr (_root_.List.nodup_peakWord hw)

/-- The pinnacle finset of `w`. -/
@[expose] def pinnacleFinset (w : List α) : Finset α := w.peakWord.toFinset

theorem pinnacleFinset_def (w : List α) : pinnacleFinset w = w.peakWord.toFinset := rfl

@[simp, grind =] theorem pinnacleFinset_nil : pinnacleFinset ([] : List α) = ∅ := rfl

@[simp, grind =] theorem pinnacleFinset_singleton (a : α) : pinnacleFinset [a] = ∅ := by
  simp [pinnacleFinset_def]

@[simp, grind =] theorem pinnacleFinset_pair (a b : α) : pinnacleFinset [a, b] = ∅ := by
  simp [pinnacleFinset_def]

@[simp, grind =] theorem mem_pinnacleFinset_iff (w : List α) (v : α) :
    v ∈ pinnacleFinset w ↔ v ∈ w.peakWord := _root_.List.mem_toFinset

@[simp, grind =] theorem pinnacles_toFinset (w : List α) :
    (pinnacles w).toFinset = pinnacleFinset w := rfl

theorem pinnacleFinset_subset_toFinset (w : List α) : pinnacleFinset w ⊆ w.toFinset := by
  intro v hv; rw [mem_pinnacleFinset_iff, _root_.List.mem_peakWord_iff] at hv
  rcases hv with ⟨k, hk, _, rfl⟩; exact _root_.List.mem_toFinset.mpr (_root_.List.getElem_mem hk)

@[simp, grind =] theorem pinnacleFinset_reverse (w : List α) :
    pinnacleFinset w.reverse = pinnacleFinset w := by ext v; simp

theorem pinnacleFinset_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    pinnacleFinset (w.map f) = (pinnacleFinset w).image f := by
  ext b; simp [peakWord_map_of_strictMono hf]

theorem mem_pinnacleFinset_iff_of_nodup {w : List α} (hw : w.Nodup) (v : α) :
    v ∈ pinnacleFinset w ↔ w.IsDescentTop v ∧ w.IsAscentTop v := by
  rw [mem_pinnacleFinset_iff, _root_.List.mem_peakWord_iff_of_nodup hw]

theorem card_pinnacleFinset_of_nodup {w : List α} (hw : w.Nodup) :
    (pinnacleFinset w).card = w.peakWord.length :=
  _root_.List.toFinset_card_of_nodup (_root_.List.nodup_peakWord hw)

/-- The vale multiset of `w`. -/
@[expose] def vales (w : List α) : Multiset α := (valeWord w : Multiset α)

theorem vales_def (w : List α) : vales w = (valeWord w : Multiset α) := rfl

@[simp, grind =] theorem vales_nil : vales ([] : List α) = 0 := rfl

@[simp, grind =] theorem vales_singleton (a : α) : vales [a] = 0 := by simp [vales_def]

@[simp, grind =] theorem vales_pair (a b : α) : vales [a, b] = 0 := by simp [vales_def]

@[simp, grind =] theorem mem_vales_iff (w : List α) (v : α) :
    v ∈ vales w ↔ v ∈ valeWord w := Iff.rfl

@[simp, grind =] theorem vales_reverse (w : List α) : vales w.reverse = vales w := by
  simp [vales_def]

theorem vales_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    vales (w.map f) = (vales w).map f := by simp [vales_def, valeWord_map_of_strictMono hf]

theorem nodup_vales {w : List α} (hw : w.Nodup) : (vales w).Nodup :=
  Multiset.coe_nodup.mpr (nodup_valeWord hw)

/-- The vale finset of `w`. -/
@[expose] def valeSet (w : List α) : Finset α := (valeWord w).toFinset

theorem valeSet_def (w : List α) : valeSet w = (valeWord w).toFinset := rfl

@[simp, grind =] theorem valeSet_nil : valeSet ([] : List α) = ∅ := rfl

@[simp, grind =] theorem valeSet_singleton (a : α) : valeSet [a] = ∅ := by simp [valeSet_def]

@[simp, grind =] theorem valeSet_pair (a b : α) : valeSet [a, b] = ∅ := by simp [valeSet_def]

@[simp, grind =] theorem mem_valeSet_iff (w : List α) (v : α) :
    v ∈ valeSet w ↔ v ∈ valeWord w := _root_.List.mem_toFinset

@[simp, grind =] theorem vales_toFinset (w : List α) : (vales w).toFinset = valeSet w := rfl

@[simp, grind =] theorem valeSet_reverse (w : List α) : valeSet w.reverse = valeSet w := by
  ext v; simp

theorem valeSet_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    valeSet (w.map f) = (valeSet w).image f := by ext b; simp [valeWord_map_of_strictMono hf]

theorem mem_valeSet_iff_of_nodup {w : List α} (hw : w.Nodup) (v : α) :
    v ∈ valeSet w ↔
      (∃ (k₁ : ℕ) (h₁ : k₁ + 1 < w.length), w[k₁ + 1] = v ∧ w[k₁ + 1] < w[k₁]) ∧
        (∃ (k₂ : ℕ) (h₂ : k₂ + 1 < w.length),
          w[k₂] = v ∧ w[k₂] < w[k₂ + 1]) := by
  rw [mem_valeSet_iff, mem_valeWord_iff]
  constructor
  · rintro ⟨k, _, ⟨h1, h2, hlt1, hlt2⟩, rfl⟩
    have hk : k - 1 + 1 = k := by omega
    exact ⟨⟨k - 1, by omega, by simp only [hk], by simpa only [hk] using hlt1⟩, ⟨k, h2, rfl, hlt2⟩⟩
  · rintro ⟨⟨k₁, hk₁, rfl, hdesc⟩, ⟨k₂, hk₂, heq, hasc⟩⟩
    have hidx : k₁ + 1 = k₂ := hw.getElem_inj_iff.mp heq.symm
    subst hidx
    exact ⟨k₁ + 1, by omega, ⟨Nat.succ_pos _, hk₂, by simpa only [Nat.add_sub_cancel] using hdesc,
      hasc⟩, rfl⟩

theorem card_valeSet_of_nodup {w : List α} (hw : w.Nodup) :
    (valeSet w).card = (valeWord w).length := _root_.List.toFinset_card_of_nodup (nodup_valeWord hw)

theorem disjoint_pinnacleFinset_valeSet_of_nodup {w : List α} (hw : w.Nodup) :
    _root_.Disjoint (pinnacleFinset w) (valeSet w) := by
  refine Finset.disjoint_left.mpr fun v hvp hvv ↦ ?_
  rw [mem_pinnacleFinset_iff, _root_.List.mem_peakWord_iff] at hvp
  rw [mem_valeSet_iff, mem_valeWord_iff] at hvv
  rcases hvp with ⟨k₁, hk₁, ⟨_, _, _, hlt₁⟩, rfl⟩
  rcases hvv with ⟨k₂, hk₂, ⟨_, _, _, hlt₂⟩, heq⟩
  have hidx : k₁ = k₂ := hw.getElem_inj_iff.mp heq.symm
  subst hidx; exact asymm hlt₁ hlt₂

end LinearWordStatistics

end PaperLib.List

namespace PaperLib.Equiv.Perm

/-- The peak value set of `ω : Equiv.Perm (Fin n)` agrees with
`PaperLib.List.pinnacleFinset ω.toWord`. -/
theorem peakValSet_eq_toWord_pinnacleFinset {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    ω.peakValSet = PaperLib.List.pinnacleFinset ω.toWord := by
  rw [← _root_.Equiv.Perm.toFinset_peakWord, _root_.Equiv.Perm.peakWord_eq_toWord_peakWord,
    PaperLib.List.pinnacleFinset_def]

end PaperLib.Equiv.Perm

namespace PaperLib.Combinatorics

/-- `PaperLib.Combinatorics.permOneBasedList ω` is the `(+ 1)` map of `ω.toWord`. -/
theorem permOneBasedList_eq_map_toWord {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    PaperLib.Combinatorics.permOneBasedList ω = ω.toWord.map (fun i : Fin n ↦ i.val + 1) := by
  rw [PaperLib.Combinatorics.permOneBasedList_def, _root_.Equiv.Perm.toWord_def,
    _root_.List.map_map]
  rfl

end PaperLib.Combinatorics

/-! ### Cyclic peaks, cyclic vales, and cyclic balance -/

namespace PaperLib.List

section CyclicWordStatistics

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Position `k` is a cyclic peak of `w` when `k < w.length` and `w[k]` exceeds both cyclic
neighbors. -/
@[expose] def IsCyclicPeakAt (w : List α) (k : ℕ) : Prop :=
  ∃ hk : k < w.length,
    w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) < w[k] ∧
      w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) < w[k]

theorem isCyclicPeakAt_def (w : List α) (k : ℕ) :
    IsCyclicPeakAt w k ↔
      ∃ hk : k < w.length,
        w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) < w[k] ∧
          w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) < w[k] := Iff.rfl

/-- Computable decidability of `PaperLib.List.IsCyclicPeakAt`. -/
instance instDecidableIsCyclicPeakAt (w : List α) (k : ℕ) :
    Decidable (IsCyclicPeakAt w k) :=
  if hk : k < w.length then
    decidable_of_iff
      (w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) < w[k] ∧
        w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) < w[k])
      ⟨fun h ↦ ⟨hk, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨hk', _⟩ ↦ hk hk'

@[simp] theorem not_isCyclicPeakAt_nil (k : ℕ) : ¬ IsCyclicPeakAt ([] : List α) k := by
  rintro ⟨hk, _⟩; simp at hk

@[simp] theorem not_isCyclicPeakAt_singleton (a : α) (k : ℕ) : ¬ IsCyclicPeakAt [a] k := by
  rintro ⟨hk, h1, _⟩; simp only [_root_.List.length_singleton] at hk
  have : k = 0 := by omega
  subst this; simp at h1

@[simp] theorem isCyclicPeakAt_pair_iff (a b : α) (k : ℕ) :
    IsCyclicPeakAt [a, b] k ↔ (k = 0 ∧ b < a) ∨ (k = 1 ∧ a < b) := by
  constructor
  · rintro ⟨hk, h1, _⟩
    simp only [_root_.List.length_cons, _root_.List.length_nil, Nat.reduceAdd] at hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl ⟨rfl, by simpa using h1⟩
    · exact Or.inr ⟨rfl, by simpa using h1⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact ⟨by simp, by simpa using h, by simpa using h⟩

theorem isCyclicPeakAt_rotate_iff (w : List α) (r k : ℕ) :
    IsCyclicPeakAt (w.rotate r) k ↔ k < w.length ∧ IsCyclicPeakAt w ((k + r) % w.length) := by
  by_cases hk : k < w.length
  · have hpos : 0 < w.length := Nat.zero_lt_of_lt hk
    have hprev : ((k + w.length - 1) % w.length + r) % w.length =
        ((k + r) % w.length + w.length - 1) % w.length := by
      rw [Nat.mod_add_mod, show k + w.length - 1 + r = k + r + (w.length - 1) by omega,
        show (k + r) % w.length + w.length - 1 = (k + r) % w.length + (w.length - 1) by omega,
        Nat.mod_add_mod]
    have hnext : ((k + 1) % w.length + r) % w.length = ((k + r) % w.length + 1) % w.length := by
      rw [Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mod_add_mod]
    simp only [isCyclicPeakAt_def, _root_.List.length_rotate, hk, Nat.mod_lt _ hpos, true_and,
      _root_.List.getElem_rotate, hprev, hnext]
  · simp [isCyclicPeakAt_def, hk]

theorem isCyclicPeakAt_reverse_iff (w : List α) {k : ℕ} (hk : k < w.length) :
    IsCyclicPeakAt w.reverse k ↔ IsCyclicPeakAt w (w.length - 1 - k) := by
  have hk' : w.length - 1 - k < w.length := by omega
  have h1 : w.length - 1 - (k + w.length - 1) % w.length = (w.length - 1 - k + 1) % w.length := by
    rcases k with _ | k'
    · rw [zero_add, Nat.sub_zero, Nat.mod_eq_of_lt (by omega), Nat.sub_self,
        show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
    · have hm : (k' + 1 + w.length - 1) % w.length = k' := by
        rw [show k' + 1 + w.length - 1 = w.length + k' by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : w.length - 1 - (k + 1) % w.length =
      (w.length - 1 - k + w.length - 1) % w.length := by
    by_cases hkn : k + 1 < w.length
    · rw [Nat.mod_eq_of_lt hkn,
        show w.length - 1 - k + w.length - 1 = w.length + (w.length - 1 - (k + 1)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [show k + 1 = w.length by omega, Nat.mod_self, Nat.sub_zero,
        show w.length - 1 - k + w.length - 1 = w.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  simp only [isCyclicPeakAt_def, _root_.List.length_reverse, hk, hk', exists_true_left,
    _root_.List.getElem_reverse, h1, h2]
  exact and_comm

theorem isCyclicPeakAt_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) (k : ℕ) :
    IsCyclicPeakAt (w.map f) k ↔ IsCyclicPeakAt w k := by
  simp only [isCyclicPeakAt_def, _root_.List.length_map]
  constructor <;> rintro ⟨hk, h1, h2⟩ <;> refine ⟨hk, ?_, ?_⟩
  · exact hf.lt_iff_lt.mp (by simpa [_root_.List.getElem_map] using h1)
  · exact hf.lt_iff_lt.mp (by simpa [_root_.List.getElem_map] using h2)
  · simpa [_root_.List.getElem_map] using hf h1
  · simpa [_root_.List.getElem_map] using hf h2

/-- Position `k` is a cyclic vale of `w` when `k < w.length` and `w[k]` is strictly smaller than
both cyclic neighbors. -/
@[expose] def IsCyclicValeAt (w : List α) (k : ℕ) : Prop :=
  ∃ hk : k < w.length,
    w[k] < w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) ∧
      w[k] < w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))

theorem isCyclicValeAt_def (w : List α) (k : ℕ) :
    IsCyclicValeAt w k ↔
      ∃ hk : k < w.length,
        w[k] < w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) ∧
          w[k] < w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) := Iff.rfl

/-- Computable decidability of `PaperLib.List.IsCyclicValeAt`. -/
instance instDecidableIsCyclicValeAt (w : List α) (k : ℕ) :
    Decidable (IsCyclicValeAt w k) :=
  if hk : k < w.length then
    decidable_of_iff
      (w[k] < w[(k + w.length - 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) ∧
        w[k] < w[(k + 1) % w.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)))
      ⟨fun h ↦ ⟨hk, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨hk', _⟩ ↦ hk hk'

theorem isCyclicValeAt_iff_isCyclicPeakAt_toDual (w : List α) (k : ℕ) :
    IsCyclicValeAt w k ↔ IsCyclicPeakAt (w.map OrderDual.toDual) k := by
  simp only [isCyclicValeAt_def, isCyclicPeakAt_def, _root_.List.length_map]
  constructor <;> rintro ⟨hk, h1, h2⟩ <;> exact ⟨hk, by simpa using h1, by simpa using h2⟩

@[simp] theorem not_isCyclicValeAt_nil (k : ℕ) : ¬ IsCyclicValeAt ([] : List α) k := by
  rw [isCyclicValeAt_iff_isCyclicPeakAt_toDual, _root_.List.map_nil]; simp

@[simp] theorem not_isCyclicValeAt_singleton (a : α) (k : ℕ) : ¬ IsCyclicValeAt [a] k := by
  rw [isCyclicValeAt_iff_isCyclicPeakAt_toDual, _root_.List.map_singleton]; simp

@[simp] theorem isCyclicValeAt_pair_iff (a b : α) (k : ℕ) :
    IsCyclicValeAt [a, b] k ↔ (k = 0 ∧ a < b) ∨ (k = 1 ∧ b < a) := by
  rw [isCyclicValeAt_iff_isCyclicPeakAt_toDual, _root_.List.map_cons, _root_.List.map_singleton,
    isCyclicPeakAt_pair_iff]; rfl

theorem isCyclicValeAt_rotate_iff (w : List α) (r k : ℕ) :
    IsCyclicValeAt (w.rotate r) k ↔ k < w.length ∧ IsCyclicValeAt w ((k + r) % w.length) := by
  rw [isCyclicValeAt_iff_isCyclicPeakAt_toDual, isCyclicValeAt_iff_isCyclicPeakAt_toDual,
    _root_.List.map_rotate, isCyclicPeakAt_rotate_iff, _root_.List.length_map]

theorem isCyclicValeAt_reverse_iff (w : List α) {k : ℕ} (hk : k < w.length) :
    IsCyclicValeAt w.reverse k ↔ IsCyclicValeAt w (w.length - 1 - k) := by
  rw [isCyclicValeAt_iff_isCyclicPeakAt_toDual, isCyclicValeAt_iff_isCyclicPeakAt_toDual,
    _root_.List.map_reverse,
    isCyclicPeakAt_reverse_iff (w.map OrderDual.toDual) (by simpa using hk),
    _root_.List.length_map]

theorem isCyclicValeAt_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) (k : ℕ) :
    IsCyclicValeAt (w.map f) k ↔ IsCyclicValeAt w k := by
  rw [isCyclicValeAt_iff_isCyclicPeakAt_toDual, isCyclicValeAt_iff_isCyclicPeakAt_toDual]
  let g : αᵒᵈ → βᵒᵈ := fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x))
  have hg : StrictMono g := fun _ _ hab ↦ hf hab
  have hmap : (w.map f).map OrderDual.toDual = (w.map OrderDual.toDual).map g := by
    simp [_root_.List.map_map, g]
  rw [hmap, isCyclicPeakAt_map_of_strictMono hg]

/-- The cyclic peak word of `w`. -/
@[expose] def cyclicPeakWord (w : List α) : List α :=
  ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsCyclicPeakAt w i.val))).map
    (fun i ↦ w[i.val])

theorem cyclicPeakWord_def (w : List α) :
    cyclicPeakWord w =
      ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsCyclicPeakAt w i.val))).map
        (fun i ↦ w[i.val]) := rfl

@[simp, grind =] theorem cyclicPeakWord_nil : cyclicPeakWord ([] : List α) = [] := rfl

@[simp, grind =] theorem cyclicPeakWord_singleton (a : α) : cyclicPeakWord [a] = [] := by
  simp [cyclicPeakWord_def, _root_.List.finRange_succ]

@[simp, grind =] theorem cyclicPeakWord_pair (a b : α) :
    cyclicPeakWord [a, b] = if a < b then [b] else if b < a then [a] else [] := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [cyclicPeakWord_def, _root_.List.finRange_succ, h, not_lt_of_gt]
  · simp [cyclicPeakWord_def, _root_.List.finRange_succ]
  · simp [cyclicPeakWord_def, _root_.List.finRange_succ, h, not_lt_of_gt]

theorem mem_cyclicPeakWord_iff (w : List α) (v : α) :
    v ∈ cyclicPeakWord w ↔ ∃ (k : ℕ) (hk : k < w.length), IsCyclicPeakAt w k ∧ w[k] = v := by
  simp only [cyclicPeakWord_def, _root_.List.mem_map, _root_.List.mem_filter,
    _root_.List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨i, hp, heq⟩ ↦ ⟨i.val, i.isLt, hp, heq⟩, fun ⟨k, hk, hp, heq⟩ ↦ ⟨⟨k, hk⟩, hp, heq⟩⟩

theorem nodup_cyclicPeakWord {w : List α} (hw : w.Nodup) : (cyclicPeakWord w).Nodup := by
  rw [cyclicPeakWord_def]
  exact ((_root_.List.nodup_finRange w.length).filter _).map fun _ _ hij ↦
    Fin.ext (hw.getElem_inj_iff.mp hij)

theorem isRotated_cyclicPeakWord_rotate (w : List α) (r : ℕ) :
    cyclicPeakWord (w.rotate r) ~r cyclicPeakWord w := by
  rw [cyclicPeakWord_def, cyclicPeakWord_def,
    finRange_filter_map_cast (_root_.List.length_rotate w r)]
  refine list_filter_map_rotate_congr w rfl _ _ r fun i ↦ ?_
  simp [i.isLt, isCyclicPeakAt_rotate_iff]

theorem isRotated_cyclicPeakWord_of_isRotated {w₁ w₂ : List α} (h : w₁ ~r w₂) :
    cyclicPeakWord w₁ ~r cyclicPeakWord w₂ := by
  rcases h with ⟨r, rfl⟩; exact (isRotated_cyclicPeakWord_rotate w₁ r).symm

@[simp, grind =] theorem cyclicPeakWord_reverse (w : List α) :
    cyclicPeakWord w.reverse = (cyclicPeakWord w).reverse := by
  rw [cyclicPeakWord_def, cyclicPeakWord_def,
    finRange_filter_map_cast (_root_.List.length_reverse (as := w)), ← _root_.List.map_reverse,
    ← _root_.List.filter_reverse, finRange_reverse_eq_map, _root_.List.filter_map,
    _root_.List.map_map]
  have hfilt :
      (_root_.List.finRange w.length).filter
          (fun i ↦ decide (IsCyclicPeakAt w.reverse
            (i.cast (_root_.List.length_reverse (as := w)).symm).val)) =
        (_root_.List.finRange w.length).filter (fun i ↦ decide (IsCyclicPeakAt w i.rev.val)) :=
    _root_.List.filter_congr fun i _ ↦ by
      simp only [Fin.val_cast, decide_eq_decide, Fin.val_rev]
      rw [isCyclicPeakAt_reverse_iff w i.isLt, Nat.sub_sub, Nat.add_comm 1 i.val]
  rw [hfilt]
  refine _root_.List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.val_cast, _root_.List.getElem_reverse, Fin.val_rev]
  congr 1; omega

theorem cyclicPeakWord_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    cyclicPeakWord (w.map f) = (cyclicPeakWord w).map f := by
  rw [cyclicPeakWord_def, cyclicPeakWord_def, finRange_filter_map_cast (_root_.List.length_map f)]
  exact list_filter_map_congr w.length _ _ _ _ f
    (fun i ↦ by simp [isCyclicPeakAt_map_of_strictMono hf]) (fun i ↦ by simp)

/-- The cyclic vale word of `w`. -/
@[expose] def cyclicValeWord (w : List α) : List α :=
  ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsCyclicValeAt w i.val))).map
    (fun i ↦ w[i.val])

theorem cyclicValeWord_def (w : List α) :
    cyclicValeWord w =
      ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsCyclicValeAt w i.val))).map
        (fun i ↦ w[i.val]) := rfl

theorem cyclicValeWord_eq_map_ofDual_cyclicPeakWord (w : List α) :
    cyclicValeWord w = (cyclicPeakWord (w.map OrderDual.toDual)).map OrderDual.ofDual := by
  rw [cyclicValeWord_def, cyclicPeakWord_def,
    finRange_filter_map_cast (_root_.List.length_map OrderDual.toDual)]
  exact list_filter_map_congr w.length _ _ _ _ OrderDual.ofDual
    (fun i ↦ by simp [isCyclicValeAt_iff_isCyclicPeakAt_toDual]) (fun i ↦ by simp)

@[simp, grind =] theorem cyclicValeWord_nil : cyclicValeWord ([] : List α) = [] := rfl

@[simp, grind =] theorem cyclicValeWord_singleton (a : α) : cyclicValeWord [a] = [] := by
  simp [cyclicValeWord_def, _root_.List.finRange_succ]

@[simp, grind =] theorem cyclicValeWord_pair (a b : α) :
    cyclicValeWord [a, b] = if a < b then [a] else if b < a then [b] else [] := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [cyclicValeWord_def, _root_.List.finRange_succ, h, not_lt_of_gt]
  · simp [cyclicValeWord_def, _root_.List.finRange_succ]
  · simp [cyclicValeWord_def, _root_.List.finRange_succ, h, not_lt_of_gt]

theorem mem_cyclicValeWord_iff (w : List α) (v : α) :
    v ∈ cyclicValeWord w ↔ ∃ (k : ℕ) (hk : k < w.length), IsCyclicValeAt w k ∧ w[k] = v := by
  simp only [cyclicValeWord_def, _root_.List.mem_map, _root_.List.mem_filter,
    _root_.List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨i, hv, heq⟩ ↦ ⟨i.val, i.isLt, hv, heq⟩, fun ⟨k, hk, hv, heq⟩ ↦ ⟨⟨k, hk⟩, hv, heq⟩⟩

theorem nodup_cyclicValeWord {w : List α} (hw : w.Nodup) : (cyclicValeWord w).Nodup := by
  rw [cyclicValeWord_eq_map_ofDual_cyclicPeakWord]
  exact (nodup_cyclicPeakWord (hw.map fun _ _ h ↦ OrderDual.toDual.injective h)).map
    OrderDual.ofDual.injective

theorem isRotated_cyclicValeWord_rotate (w : List α) (r : ℕ) :
    cyclicValeWord (w.rotate r) ~r cyclicValeWord w := by
  rw [cyclicValeWord_eq_map_ofDual_cyclicPeakWord, cyclicValeWord_eq_map_ofDual_cyclicPeakWord,
    _root_.List.map_rotate]
  exact (isRotated_cyclicPeakWord_rotate (w.map OrderDual.toDual) r).map OrderDual.ofDual

theorem isRotated_cyclicValeWord_of_isRotated {w₁ w₂ : List α} (h : w₁ ~r w₂) :
    cyclicValeWord w₁ ~r cyclicValeWord w₂ := by
  rcases h with ⟨r, rfl⟩; exact (isRotated_cyclicValeWord_rotate w₁ r).symm

@[simp, grind =] theorem cyclicValeWord_reverse (w : List α) :
    cyclicValeWord w.reverse = (cyclicValeWord w).reverse := by
  rw [cyclicValeWord_eq_map_ofDual_cyclicPeakWord, cyclicValeWord_eq_map_ofDual_cyclicPeakWord,
    _root_.List.map_reverse, cyclicPeakWord_reverse, _root_.List.map_reverse]

theorem cyclicValeWord_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    cyclicValeWord (w.map f) = (cyclicValeWord w).map f := by
  rw [cyclicValeWord_eq_map_ofDual_cyclicPeakWord, cyclicValeWord_eq_map_ofDual_cyclicPeakWord]
  let g : αᵒᵈ → βᵒᵈ := fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x))
  have hg : StrictMono g := fun _ _ hab ↦ hf hab
  have hmap : (w.map f).map OrderDual.toDual = (w.map OrderDual.toDual).map g := by
    simp [_root_.List.map_map, g]
  rw [hmap, cyclicPeakWord_map_of_strictMono hg, _root_.List.map_map]
  simp [_root_.List.map_map, g]

/-- The cyclic pinnacle multiset of `w`. -/
@[expose] def cyclicPinnacles (w : List α) : Multiset α := (cyclicPeakWord w : Multiset α)

theorem cyclicPinnacles_def (w : List α) :
    cyclicPinnacles w = (cyclicPeakWord w : Multiset α) := rfl

@[simp, grind =] theorem cyclicPinnacles_nil : cyclicPinnacles ([] : List α) = 0 := rfl

@[simp, grind =] theorem cyclicPinnacles_singleton (a : α) : cyclicPinnacles [a] = 0 := by
  simp [cyclicPinnacles_def]

@[simp, grind =] theorem cyclicPinnacles_pair (a b : α) :
    cyclicPinnacles [a, b] = if a < b then {b} else if b < a then {a} else 0 := by
  rw [cyclicPinnacles_def, cyclicPeakWord_pair]; split_ifs <;> rfl

@[simp, grind =] theorem mem_cyclicPinnacles_iff (w : List α) (v : α) :
    v ∈ cyclicPinnacles w ↔ v ∈ cyclicPeakWord w := Iff.rfl

@[simp, grind =] theorem cyclicPinnacles_rotate (w : List α) (r : ℕ) :
    cyclicPinnacles (w.rotate r) = cyclicPinnacles w :=
  Multiset.coe_eq_coe.mpr (isRotated_cyclicPeakWord_rotate w r).perm

theorem cyclicPinnacles_eq_of_isRotated {w₁ w₂ : List α} (h : w₁ ~r w₂) :
    cyclicPinnacles w₁ = cyclicPinnacles w₂ :=
  Multiset.coe_eq_coe.mpr (isRotated_cyclicPeakWord_of_isRotated h).perm

@[simp, grind =] theorem cyclicPinnacles_reverse (w : List α) :
    cyclicPinnacles w.reverse = cyclicPinnacles w := by simp [cyclicPinnacles_def]

theorem cyclicPinnacles_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    cyclicPinnacles (w.map f) = (cyclicPinnacles w).map f := by
  simp [cyclicPinnacles_def, cyclicPeakWord_map_of_strictMono hf]

/-- The cyclic pinnacle finset of `w`. -/
@[expose] def cyclicPinnacleSet (w : List α) : Finset α := (cyclicPeakWord w).toFinset

theorem cyclicPinnacleSet_def (w : List α) :
    cyclicPinnacleSet w = (cyclicPeakWord w).toFinset := rfl

@[simp, grind =] theorem cyclicPinnacleSet_nil : cyclicPinnacleSet ([] : List α) = ∅ := rfl

@[simp, grind =] theorem cyclicPinnacleSet_singleton (a : α) : cyclicPinnacleSet [a] = ∅ := by
  simp [cyclicPinnacleSet_def]

@[simp, grind =] theorem cyclicPinnacleSet_pair (a b : α) :
    cyclicPinnacleSet [a, b] = if a < b then {b} else if b < a then {a} else ∅ := by
  rw [cyclicPinnacleSet_def, cyclicPeakWord_pair]; split_ifs <;> simp

@[simp, grind =] theorem mem_cyclicPinnacleSet_iff (w : List α) (v : α) :
    v ∈ cyclicPinnacleSet w ↔ v ∈ cyclicPeakWord w := _root_.List.mem_toFinset

@[simp, grind =] theorem cyclicPinnacles_toFinset (w : List α) :
    (cyclicPinnacles w).toFinset = cyclicPinnacleSet w := rfl

@[simp, grind =] theorem cyclicPinnacleSet_rotate (w : List α) (r : ℕ) :
    cyclicPinnacleSet (w.rotate r) = cyclicPinnacleSet w := by
  ext v; simp [(isRotated_cyclicPeakWord_rotate w r).mem_iff]

theorem cyclicPinnacleSet_eq_of_isRotated {w₁ w₂ : List α} (h : w₁ ~r w₂) :
    cyclicPinnacleSet w₁ = cyclicPinnacleSet w₂ := by
  ext v; simp [(isRotated_cyclicPeakWord_of_isRotated h).mem_iff]

@[simp, grind =] theorem cyclicPinnacleSet_reverse (w : List α) :
    cyclicPinnacleSet w.reverse = cyclicPinnacleSet w := by ext v; simp

theorem cyclicPinnacleSet_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    cyclicPinnacleSet (w.map f) = (cyclicPinnacleSet w).image f := by
  ext b; simp [cyclicPeakWord_map_of_strictMono hf]

theorem card_cyclicPinnacleSet_of_nodup {w : List α} (hw : w.Nodup) :
    (cyclicPinnacleSet w).card = (cyclicPeakWord w).length :=
  _root_.List.toFinset_card_of_nodup (nodup_cyclicPeakWord hw)

/-- The cyclic vale multiset of `w`. -/
@[expose] def cyclicVales (w : List α) : Multiset α := (cyclicValeWord w : Multiset α)

theorem cyclicVales_def (w : List α) : cyclicVales w = (cyclicValeWord w : Multiset α) := rfl

@[simp, grind =] theorem cyclicVales_nil : cyclicVales ([] : List α) = 0 := rfl

@[simp, grind =] theorem cyclicVales_singleton (a : α) : cyclicVales [a] = 0 := by
  simp [cyclicVales_def]

@[simp, grind =] theorem cyclicVales_pair (a b : α) :
    cyclicVales [a, b] = if a < b then {a} else if b < a then {b} else 0 := by
  rw [cyclicVales_def, cyclicValeWord_pair]; split_ifs <;> rfl

@[simp, grind =] theorem mem_cyclicVales_iff (w : List α) (v : α) :
    v ∈ cyclicVales w ↔ v ∈ cyclicValeWord w := Iff.rfl

@[simp, grind =] theorem cyclicVales_rotate (w : List α) (r : ℕ) :
    cyclicVales (w.rotate r) = cyclicVales w :=
  Multiset.coe_eq_coe.mpr (isRotated_cyclicValeWord_rotate w r).perm

theorem cyclicVales_eq_of_isRotated {w₁ w₂ : List α} (h : w₁ ~r w₂) :
    cyclicVales w₁ = cyclicVales w₂ :=
  Multiset.coe_eq_coe.mpr (isRotated_cyclicValeWord_of_isRotated h).perm

@[simp, grind =] theorem cyclicVales_reverse (w : List α) :
    cyclicVales w.reverse = cyclicVales w := by simp [cyclicVales_def]

theorem cyclicVales_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    cyclicVales (w.map f) = (cyclicVales w).map f := by
  simp [cyclicVales_def, cyclicValeWord_map_of_strictMono hf]

/-- The cyclic vale finset of `w`. -/
@[expose] def cyclicValeSet (w : List α) : Finset α := (cyclicValeWord w).toFinset

theorem cyclicValeSet_def (w : List α) : cyclicValeSet w = (cyclicValeWord w).toFinset := rfl

@[simp, grind =] theorem cyclicValeSet_nil : cyclicValeSet ([] : List α) = ∅ := rfl

@[simp, grind =] theorem cyclicValeSet_singleton (a : α) : cyclicValeSet [a] = ∅ := by
  simp [cyclicValeSet_def]

@[simp, grind =] theorem cyclicValeSet_pair (a b : α) :
    cyclicValeSet [a, b] = if a < b then {a} else if b < a then {b} else ∅ := by
  rw [cyclicValeSet_def, cyclicValeWord_pair]; split_ifs <;> simp

@[simp, grind =] theorem mem_cyclicValeSet_iff (w : List α) (v : α) :
    v ∈ cyclicValeSet w ↔ v ∈ cyclicValeWord w := _root_.List.mem_toFinset

@[simp, grind =] theorem cyclicVales_toFinset (w : List α) :
    (cyclicVales w).toFinset = cyclicValeSet w := rfl

@[simp, grind =] theorem cyclicValeSet_rotate (w : List α) (r : ℕ) :
    cyclicValeSet (w.rotate r) = cyclicValeSet w := by
  ext v; simp [(isRotated_cyclicValeWord_rotate w r).mem_iff]

theorem cyclicValeSet_eq_of_isRotated {w₁ w₂ : List α} (h : w₁ ~r w₂) :
    cyclicValeSet w₁ = cyclicValeSet w₂ := by
  ext v; simp [(isRotated_cyclicValeWord_of_isRotated h).mem_iff]

@[simp, grind =] theorem cyclicValeSet_reverse (w : List α) :
    cyclicValeSet w.reverse = cyclicValeSet w := by ext v; simp

theorem cyclicValeSet_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    cyclicValeSet (w.map f) = (cyclicValeSet w).image f := by
  ext b; simp [cyclicValeWord_map_of_strictMono hf]

theorem card_cyclicValeSet_of_nodup {w : List α} (hw : w.Nodup) :
    (cyclicValeSet w).card = (cyclicValeWord w).length :=
  _root_.List.toFinset_card_of_nodup (nodup_cyclicValeWord hw)

theorem disjoint_cyclicPinnacleSet_cyclicValeSet_of_nodup {w : List α} (hw : w.Nodup) :
    _root_.Disjoint (cyclicPinnacleSet w) (cyclicValeSet w) := by
  refine Finset.disjoint_left.mpr fun v hvp hvv ↦ ?_
  rw [mem_cyclicPinnacleSet_iff, mem_cyclicPeakWord_iff] at hvp
  rw [mem_cyclicValeSet_iff, mem_cyclicValeWord_iff] at hvv
  rcases hvp with ⟨k₁, hk₁, ⟨_, _, hlt₁⟩, rfl⟩
  rcases hvv with ⟨k₂, hk₂, ⟨_, _, hlt₂⟩, heq⟩
  have hidx : k₁ = k₂ := hw.getElem_inj_iff.mp heq.symm
  subst hidx; exact asymm hlt₁ hlt₂

/-! #### Cyclic pinnacle-vale balance theorem -/

/-- **Cyclic pinnacle-vale balance**: if cyclically adjacent entries of `w` are distinct, the
number of cyclic peaks equals the number of cyclic vales. -/
theorem length_cyclicPeakWord_eq_length_cyclicValeWord (w : List α)
    (hadj : ∀ i : Fin w.length, w[i.val] ≠ w[(i.val + 1) % w.length]'(Nat.mod_lt _ i.pos)) :
    (cyclicPeakWord w).length = (cyclicValeWord w).length := by
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · have hnil : w = [] := _root_.List.eq_nil_of_length_eq_zero h0
    subst hnil; simp
  let n := w.length
  let prev : Fin n ≃ Fin n :=
    { toFun := fun i ↦ ⟨(i.val + n - 1) % n, Nat.mod_lt _ hpos⟩
      invFun := fun i ↦ ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, show i.val + n - 1 + 1 = i.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun i ↦ Fin.ext (by
        dsimp
        by_cases hi : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + n - 1 = i.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega)]; omega) }
  let asc : Fin n → ℤ := fun j ↦
    if w[j.val] < w[(j.val + 1) % n]'(Nat.mod_lt _ hpos) then 1 else 0
  have htele : ∑ i : Fin n, (asc (prev i) - asc i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp prev asc, sub_self]
  have hpoint : ∀ i : Fin n,
      asc (prev i) - asc i =
        (if decide (IsCyclicPeakAt w i.val) = true then (1 : ℤ) else 0) -
          (if decide (IsCyclicValeAt w i.val) = true then (1 : ℤ) else 0) := by
    intro i
    have hprev_succ : ((prev i).val + 1) % n = i.val := congrArg Fin.val (prev.left_inv i)
    have hne1 : w[(prev i).val] ≠ w[i.val] := by
      have h := hadj (prev i)
      simp only [show ((prev i).val + 1) % w.length = i.val from hprev_succ] at h
      exact h
    have hne2 : w[i.val] ≠ w[(i.val + 1) % n]'(Nat.mod_lt _ hpos) := hadj i
    have hp : IsCyclicPeakAt w i.val ↔
        w[(prev i).val] < w[i.val] ∧ w[(i.val + 1) % n]'(Nat.mod_lt _ hpos) < w[i.val] :=
      ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨i.isLt, h1, h2⟩⟩
    have hv : IsCyclicValeAt w i.val ↔
        w[i.val] < w[(prev i).val] ∧ w[i.val] < w[(i.val + 1) % n]'(Nat.mod_lt _ hpos) :=
      ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨i.isLt, h1, h2⟩⟩
    have hasc_p : asc (prev i) = if w[(prev i).val] < w[i.val] then 1 else 0 := by
      dsimp only [asc]; simp only [hprev_succ]
    rw [hasc_p]
    simp only [asc, decide_eq_true_eq, hp, hv]
    exact int_ite_balance hne1 hne2
  have hdiff : ((cyclicPeakWord w).length : ℤ) - ((cyclicValeWord w).length : ℤ) = 0 := by
    rw [cyclicPeakWord_def, cyclicValeWord_def, _root_.List.length_map, _root_.List.length_map,
      length_finRange_filter_eq_sum_ite, length_finRange_filter_eq_sum_ite,
      ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, _ = ∑ i : Fin n, (asc (prev i) - asc i) :=
          Finset.sum_congr rfl fun i _ ↦ (hpoint i).symm
      _ = 0 := htele
  omega

/-- Duplicate-free cyclic pinnacle-vale balance (including length `1`). -/
theorem length_cyclicPeakWord_eq_length_cyclicValeWord_of_nodup {w : List α} (hw : w.Nodup) :
    (cyclicPeakWord w).length = (cyclicValeWord w).length := by
  rcases Nat.lt_trichotomy w.length 1 with h0 | h1 | _
  · have hnil : w = [] := _root_.List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp
  · rcases _root_.List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩; simp
  · refine length_cyclicPeakWord_eq_length_cyclicValeWord w fun i heq ↦ ?_
    have hidx : i.val = (i.val + 1) % w.length := hw.getElem_inj_iff.mp heq
    by_cases hlt : i.val + 1 < w.length
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · rw [show i.val + 1 = w.length by omega, Nat.mod_self] at hidx; omega

theorem card_cyclicPinnacles_eq_card_cyclicVales (w : List α)
    (hadj : ∀ i : Fin w.length, w[i.val] ≠ w[(i.val + 1) % w.length]'(Nat.mod_lt _ i.pos)) :
    (cyclicPinnacles w).card = (cyclicVales w).card := by
  simpa [cyclicPinnacles_def, cyclicVales_def] using
    length_cyclicPeakWord_eq_length_cyclicValeWord w hadj

theorem card_cyclicPinnacles_eq_card_cyclicVales_of_nodup {w : List α} (hw : w.Nodup) :
    (cyclicPinnacles w).card = (cyclicVales w).card := by
  simpa [cyclicPinnacles_def, cyclicVales_def] using
    length_cyclicPeakWord_eq_length_cyclicValeWord_of_nodup hw

theorem card_cyclicPinnacleSet_eq_card_cyclicValeSet_of_nodup {w : List α} (hw : w.Nodup) :
    (cyclicPinnacleSet w).card = (cyclicValeSet w).card := by
  rw [card_cyclicPinnacleSet_of_nodup hw, card_cyclicValeSet_of_nodup hw]
  exact length_cyclicPeakWord_eq_length_cyclicValeWord_of_nodup hw

end CyclicWordStatistics

end PaperLib.List
