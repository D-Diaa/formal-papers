module

public import PaperLib.Combinatorics.Permutation.PinnacleSet.CyclicBalance
public import Mathlib.Data.List.Cycle
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Cycle Liftings, Top-Wrap Lemma, and Permutation Pinnacle Sets

Quotient liftings of cyclic pinnacle and vale statistics to `Cycle α`, the top-element wrapping
lemma for nonempty linearly ordered words (`w ≠ []`), 1-based permutation pinnacle sets
`PaperLib.Equiv.Perm.pinnacleSet`, enumerative parity
`PaperLib.Equiv.Perm.even_pinnacleCount_of_two_le`, admissible pinnacle sets
`PaperLib.Finset.IsAdmissiblePinnacleSet`, and size bounds (`1, 2 ∉ P`, `2 * |P| + 1 ≤ n`).

## Main declarations

- `PaperLib.Cycle.pinnacles`, `PaperLib.Cycle.pinnacleSet`, `PaperLib.Cycle.vales`,
  `PaperLib.Cycle.valeSet`, `PaperLib.Cycle.card_pinnacles_eq_card_vales_of_nodup`,
  `PaperLib.Cycle.card_pinnacleSet_eq_card_valeSet_of_nodup`: cyclic pinnacle/vale multisets and
  finsets lifted to Mathlib's `Cycle α`, with reversal, `StrictMono` image transport, and
  duplicate-free balance.
- `PaperLib.List.IsBoundaryValeAt`, `PaperLib.List.boundaryValeWord`,
  `PaperLib.List.boundaryVales`, `PaperLib.List.boundaryValeSet`,
  `PaperLib.List.cyclicPeakWord_cons_of_lt`, `PaperLib.List.cyclicPinnacles_cons_of_lt`,
  `PaperLib.List.cyclicPinnacleSet_cons_of_lt`, `PaperLib.List.cyclicValeWord_cons_of_lt`,
  `PaperLib.List.cyclicVales_cons_of_lt`, `PaperLib.List.cyclicValeSet_cons_of_lt`,
  `PaperLib.List.cyclicVales_le_cyclicVales_cons_of_lt`: top-element wrapping lemma for
  nonempty words (`w ≠ []`).
- `PaperLib.Equiv.Perm.pinnacleSet`, `PaperLib.Equiv.Perm.permsWithPinnacleSet`,
  `PaperLib.Equiv.Perm.pinnacleCount`, `PaperLib.Equiv.Perm.even_pinnacleCount_of_two_le`,
  `PaperLib.Equiv.Perm.pinnacleSet_mul_revPerm`,
  `PaperLib.Equiv.Perm.two_mul_card_pinnacleSet_add_one_le`,
  `PaperLib.Finset.IsAdmissiblePinnacleSet`,
  `PaperLib.Finset.two_mul_card_add_one_le_of_isAdmissible_nonempty`: 1-based permutation pinnacle
  sets, reversal parity for `2 ≤ n`, admissibility, and sharp cardinality/lower-value bounds.

## References

- R. Davis, S. A. Nelson, T. K. Petersen, and B. E. Tenner, *The pinnacle set of a permutation*,
  Discrete Mathematics (2018), DOI: 10.1016/j.disc.2018.08.011.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Advances in Mathematics (2007),
  DOI: 10.1016/j.aim.2006.05.016.
- T. K. Petersen, *Eulerian Numbers*, Birkhäuser Advanced Texts Basler Lehrbücher, Birkhäuser
  (2015), DOI: 10.1007/978-1-4939-3091-3.
- M. Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC (2022),
  DOI: 10.1201/9780429274107.
-/

public section

private lemma finRange_filter_map_cast' {α : Type*} {n m : ℕ} (h : n = m)
    (p : Fin n → Bool) (f : Fin n → α) :
    ((List.finRange n).filter p).map f =
      ((List.finRange m).filter (fun i ↦ p (i.cast h.symm))).map (fun i ↦ f (i.cast h.symm)) := by
  subst h; rfl

private lemma filter_sublist_of_imp' {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : List.Sublist (l.filter p) (l.filter q) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    by_cases hp : p a = true
    · have hq : q a = true := h a List.mem_cons_self hp
      simpa [hp, hq] using List.Sublist.cons_cons a iht
    · by_cases hq : q a = true
      · simpa [hp, hq] using List.Sublist.cons a iht
      · simpa [hp, hq] using iht

private lemma filter_map_finRange_cons {α : Type*} (top : α) (w : List α) (p : ℕ → Bool) :
    ((List.finRange (top :: w).length).filter (fun i ↦ p i.val)).map
        (fun i ↦ (top :: w)[i.val]) =
      (if p 0 = true then [top] else []) ++
        ((List.finRange w.length).filter (fun i ↦ p (i.val + 1))).map (fun i ↦ w[i.val]) := by
  rw [finRange_filter_map_cast' (List.length_cons (a := top) (as := w)),
    List.finRange_succ, List.filter_cons]
  simp only [Fin.val_cast, Fin.val_zero, List.filter_map]
  by_cases h0 : p 0 = true <;> simp [h0, Function.comp_def]

private lemma getElem_cons_pos {α : Type*} (x : α) (xs : List α) {k : ℕ} (hk0 : 0 < k)
    (hk : k - 1 < xs.length) :
    (x :: xs)[k]'(by simp; omega) = xs[k - 1] := by
  cases k with
  | zero => exact absurd hk0 (lt_irrefl 0)
  | succ m => simp

/-! ### Liftings to Mathlib `Cycle α` -/

namespace PaperLib.Cycle

section CyclePinnaclesAndVales

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The cyclic pinnacle multiset of a cycle `c : Cycle α`. -/
@[expose] def pinnacles (c : Cycle α) : Multiset α :=
  Quotient.liftOn' c PaperLib.List.cyclicPinnacles
    fun _ _ h ↦ PaperLib.List.cyclicPinnacles_eq_of_isRotated h

@[simp, grind =] theorem pinnacles_coe (l : List α) :
    pinnacles (l : Cycle α) = PaperLib.List.cyclicPinnacles l := rfl

@[simp, grind =] theorem pinnacles_nil : pinnacles (@_root_.Cycle.nil α) = 0 := rfl

@[simp, grind =] theorem pinnacles_reverse (c : Cycle α) : pinnacles c.reverse = pinnacles c :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicPinnacles_reverse l

theorem pinnacles_map_of_strictMono {f : α → β} (hf : StrictMono f) (c : Cycle α) :
    pinnacles (c.map f) = (pinnacles c).map f :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicPinnacles_map_of_strictMono hf l

/-- The cyclic pinnacle finset of a cycle `c : Cycle α`. -/
@[expose] def pinnacleSet (c : Cycle α) : Finset α :=
  Quotient.liftOn' c PaperLib.List.cyclicPinnacleSet
    fun _ _ h ↦ PaperLib.List.cyclicPinnacleSet_eq_of_isRotated h

@[simp, grind =] theorem pinnacleSet_coe (l : List α) :
    pinnacleSet (l : Cycle α) = PaperLib.List.cyclicPinnacleSet l := rfl

@[simp, grind =] theorem pinnacleSet_nil : pinnacleSet (@_root_.Cycle.nil α) = ∅ := rfl

@[simp, grind =] theorem pinnacleSet_reverse (c : Cycle α) :
    pinnacleSet c.reverse = pinnacleSet c :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicPinnacleSet_reverse l

@[simp, grind =] theorem pinnacles_toFinset (c : Cycle α) :
    (pinnacles c).toFinset = pinnacleSet c :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicPinnacles_toFinset l

@[simp, grind =] theorem mem_pinnacleSet_iff (c : Cycle α) (v : α) :
    v ∈ pinnacleSet c ↔ v ∈ pinnacles c := Quotient.inductionOn' c fun _ ↦ by simp

theorem pinnacleSet_map_of_strictMono {f : α → β} (hf : StrictMono f) (c : Cycle α) :
    pinnacleSet (c.map f) = (pinnacleSet c).image f :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicPinnacleSet_map_of_strictMono hf l

/-- The cyclic vale multiset of a cycle `c : Cycle α`. -/
@[expose] def vales (c : Cycle α) : Multiset α :=
  Quotient.liftOn' c PaperLib.List.cyclicVales
    fun _ _ h ↦ PaperLib.List.cyclicVales_eq_of_isRotated h

@[simp, grind =] theorem vales_coe (l : List α) :
    vales (l : Cycle α) = PaperLib.List.cyclicVales l := rfl

@[simp, grind =] theorem vales_nil : vales (@_root_.Cycle.nil α) = 0 := rfl

@[simp, grind =] theorem vales_reverse (c : Cycle α) : vales c.reverse = vales c :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicVales_reverse l

theorem vales_map_of_strictMono {f : α → β} (hf : StrictMono f) (c : Cycle α) :
    vales (c.map f) = (vales c).map f :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicVales_map_of_strictMono hf l

/-- The cyclic vale finset of a cycle `c : Cycle α`. -/
@[expose] def valeSet (c : Cycle α) : Finset α :=
  Quotient.liftOn' c PaperLib.List.cyclicValeSet
    fun _ _ h ↦ PaperLib.List.cyclicValeSet_eq_of_isRotated h

@[simp, grind =] theorem valeSet_coe (l : List α) :
    valeSet (l : Cycle α) = PaperLib.List.cyclicValeSet l := rfl

@[simp, grind =] theorem valeSet_nil : valeSet (@_root_.Cycle.nil α) = ∅ := rfl

@[simp, grind =] theorem valeSet_reverse (c : Cycle α) : valeSet c.reverse = valeSet c :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicValeSet_reverse l

@[simp, grind =] theorem vales_toFinset (c : Cycle α) : (vales c).toFinset = valeSet c :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicVales_toFinset l

@[simp, grind =] theorem mem_valeSet_iff (c : Cycle α) (v : α) :
    v ∈ valeSet c ↔ v ∈ vales c :=
  Quotient.inductionOn' c fun _ ↦ by simp

theorem valeSet_map_of_strictMono {f : α → β} (hf : StrictMono f) (c : Cycle α) :
    valeSet (c.map f) = (valeSet c).image f :=
  Quotient.inductionOn' c fun l ↦ PaperLib.List.cyclicValeSet_map_of_strictMono hf l

theorem card_pinnacles_eq_card_vales_of_nodup {c : Cycle α} (hc : c.Nodup) :
    (pinnacles c).card = (vales c).card := by
  induction c using Quotient.inductionOn' with | _ l
  exact PaperLib.List.card_cyclicPinnacles_eq_card_cyclicVales_of_nodup
    (_root_.Cycle.nodup_coe_iff.mp hc)

theorem card_pinnacleSet_eq_card_valeSet_of_nodup {c : Cycle α} (hc : c.Nodup) :
    (pinnacleSet c).card = (valeSet c).card := by
  induction c using Quotient.inductionOn' with | _ l
  exact PaperLib.List.card_cyclicPinnacleSet_eq_card_cyclicValeSet_of_nodup
    (_root_.Cycle.nodup_coe_iff.mp hc)

end CyclePinnaclesAndVales

end PaperLib.Cycle

/-! ### Boundary vales and the top-element wrapping lemma -/

namespace PaperLib.List

section TopWrap

variable {α : Type*} [LinearOrder α]

/-- Position `k` is a boundary-inclusive linear vale of `w` when `k < w.length` and `w[k]` is
smaller than any existing linear neighbor. -/
@[expose] def IsBoundaryValeAt (w : List α) (k : ℕ) : Prop :=
  ∃ hk : k < w.length,
    (k = 0 ∨ w[k] < w[k - 1]) ∧ ∀ hnext : k + 1 < w.length, w[k] < w[k + 1]

theorem isBoundaryValeAt_def (w : List α) (k : ℕ) :
    IsBoundaryValeAt w k ↔
      ∃ hk : k < w.length,
        (k = 0 ∨ w[k] < w[k - 1]) ∧ ∀ hnext : k + 1 < w.length, w[k] < w[k + 1] := Iff.rfl

/-- Computable decidability of `PaperLib.List.IsBoundaryValeAt`. -/
instance instDecidableIsBoundaryValeAt (w : List α) (k : ℕ) :
    Decidable (IsBoundaryValeAt w k) :=
  if hk : k < w.length then
    if hnext : k + 1 < w.length then
      decidable_of_iff ((k = 0 ∨ w[k] < w[k - 1]) ∧ w[k] < w[k + 1])
        ⟨fun h ↦ ⟨hk, h.1, fun _ ↦ h.2⟩, fun ⟨_, hl, hr⟩ ↦ ⟨hl, hr hnext⟩⟩
    else
      decidable_of_iff (k = 0 ∨ w[k] < w[k - 1])
        ⟨fun hl ↦ ⟨hk, hl, fun h ↦ absurd h hnext⟩, fun ⟨_, hl, _⟩ ↦ hl⟩
  else isFalse fun ⟨hk', _⟩ ↦ hk hk'

theorem isValeAt_imp_isBoundaryValeAt {w : List α} {k : ℕ} (h : IsValeAt w k) :
    IsBoundaryValeAt w k := by
  rw [isValeAt_def] at h
  rcases h with ⟨h1, h2, hlt1, hlt2⟩
  exact ⟨by omega, Or.inr hlt1, fun _ ↦ hlt2⟩

theorem isCyclicValeAt_imp_isBoundaryValeAt {w : List α} {k : ℕ} (h : IsCyclicValeAt w k) :
    IsBoundaryValeAt w k := by
  rw [isCyclicValeAt_def] at h
  rcases h with ⟨hk, h1, h2⟩
  refine ⟨hk, ?_, fun hnext ↦ by simpa [Nat.mod_eq_of_lt hnext] using h2⟩
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · right
    have hprev : (k + w.length - 1) % w.length = k - 1 := by
      rw [show k + w.length - 1 = w.length + (k - 1) by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    simpa only [hprev] using h1

/-- The boundary-inclusive linear vale word of `w`. -/
@[expose] def boundaryValeWord (w : List α) : List α :=
  ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsBoundaryValeAt w i.val))).map
    (fun i ↦ w[i.val])

theorem boundaryValeWord_def (w : List α) :
    boundaryValeWord w =
      ((_root_.List.finRange w.length).filter (fun i ↦ decide (IsBoundaryValeAt w i.val))).map
        (fun i ↦ w[i.val]) := rfl

/-- The boundary-inclusive linear vale multiset of `w`. -/
@[expose] def boundaryVales (w : List α) : Multiset α := (boundaryValeWord w : Multiset α)

theorem boundaryVales_def (w : List α) :
    boundaryVales w = (boundaryValeWord w : Multiset α) := rfl

/-- The boundary-inclusive linear vale finset of `w`. -/
@[expose] def boundaryValeSet (w : List α) : Finset α := (boundaryValeWord w).toFinset

theorem boundaryValeSet_def (w : List α) :
    boundaryValeSet w = (boundaryValeWord w).toFinset := rfl

theorem vales_le_boundaryVales (w : List α) : vales w ≤ boundaryVales w := by
  rw [vales_def, valeWord_def, boundaryVales_def, boundaryValeWord_def]
  exact Multiset.coe_le.mpr <| ((filter_sublist_of_imp' (_root_.List.finRange w.length)
    (fun i ↦ decide (IsValeAt w i.val)) (fun i ↦ decide (IsBoundaryValeAt w i.val))
    fun _ _ hi ↦ decide_eq_true (isValeAt_imp_isBoundaryValeAt (decide_eq_true_eq.mp hi))).map
      (fun i : Fin w.length ↦ w[i.val])).subperm

theorem cyclicVales_le_boundaryVales (w : List α) : cyclicVales w ≤ boundaryVales w := by
  rw [cyclicVales_def, cyclicValeWord_def, boundaryVales_def, boundaryValeWord_def]
  exact Multiset.coe_le.mpr <| ((filter_sublist_of_imp' (_root_.List.finRange w.length)
    (fun i ↦ decide (IsCyclicValeAt w i.val)) (fun i ↦ decide (IsBoundaryValeAt w i.val))
    fun _ _ hi ↦
      decide_eq_true (isCyclicValeAt_imp_isBoundaryValeAt (decide_eq_true_eq.mp hi))).map
      (fun i : Fin w.length ↦ w[i.val])).subperm

private lemma isCyclicPeakAt_cons_zero {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : IsCyclicPeakAt (top :: w) 0 := by
  have hpos : 0 < w.length := _root_.List.length_pos_of_ne_nil hw
  rw [isCyclicPeakAt_def]
  refine ⟨by simp, ?_, ?_⟩
  · have hprev : (0 + (top :: w).length - 1) % (top :: w).length = w.length := by
      simp [Nat.mod_eq_of_lt (Nat.lt_succ_self w.length)]
    simp only [hprev, _root_.List.getElem_cons_zero]
    rw [getElem_cons_pos top w hpos (Nat.sub_lt hpos Nat.one_pos)]
    exact htop _ (_root_.List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))
  · have hnext : (0 + 1) % (top :: w).length = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hpos)
    simp only [hnext, _root_.List.getElem_cons_succ, _root_.List.getElem_cons_zero]
    exact htop _ (_root_.List.getElem_mem hpos)

private lemma isCyclicPeakAt_cons_succ_iff {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) (k : ℕ) :
    IsCyclicPeakAt (top :: w) (k + 1) ↔ w.IsPeakAt k := by
  have hpos : 0 < w.length := _root_.List.length_pos_of_ne_nil hw
  rw [isCyclicPeakAt_def, _root_.List.isPeakAt_def]
  constructor
  · rintro ⟨hk, h1, h2⟩
    have hk' : k < w.length := by simpa using hk
    have hk0 : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      have hprev : (0 + 1 + (top :: w).length - 1) % (top :: w).length = 0 := by
        simp [Nat.mod_self]
      simp only [hprev, _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ] at h1
      exact asymm h1 (htop _ (_root_.List.getElem_mem hpos))
    have hknext : k + 1 < w.length := by
      by_contra hlast
      have hnext : (k + 1 + 1) % (top :: w).length = 0 := by
        simp [show k + 1 = w.length by omega, Nat.mod_self]
      simp only [hnext, _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ] at h2
      exact asymm h2 (htop _ (_root_.List.getElem_mem hk'))
    have hprev : (k + 1 + (top :: w).length - 1) % (top :: w).length = k := by
      simp only [_root_.List.length_cons,
        show k + 1 + (w.length + 1) - 1 = (w.length + 1) + k by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hnext : (k + 1 + 1) % (top :: w).length = k + 2 := Nat.mod_eq_of_lt (by simp; omega)
    simp only [hprev, hnext, _root_.List.getElem_cons_succ] at h1 h2
    rw [getElem_cons_pos top w hk0 (by omega)] at h1
    exact ⟨hk0, hknext, h1, h2⟩
  · rintro ⟨hk0, hknext, h1, h2⟩
    refine ⟨by simp; omega, ?_, ?_⟩
    · have hprev : (k + 1 + (top :: w).length - 1) % (top :: w).length = k := by
        simp only [_root_.List.length_cons,
          show k + 1 + (w.length + 1) - 1 = (w.length + 1) + k by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hprev, _root_.List.getElem_cons_succ]
      rw [getElem_cons_pos top w hk0 (by omega)]
      exact h1
    · have hnext : (k + 1 + 1) % (top :: w).length = k + 2 := Nat.mod_eq_of_lt (by simp; omega)
      simp only [hnext, _root_.List.getElem_cons_succ]; exact h2

/-- **Top-wrap lemma (cyclic peak word)**: for `w ≠ []` with all entries `< top`,
`cyclicPeakWord (top :: w) = top :: w.peakWord`. Fails for `w = []` (`cyclicPeakWord [top] = []`).
-/
theorem cyclicPeakWord_cons_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : cyclicPeakWord (top :: w) = top :: w.peakWord := by
  rw [cyclicPeakWord_def, _root_.List.peakWord_def,
    filter_map_finRange_cons top w (fun k ↦ decide (IsCyclicPeakAt (top :: w) k))]
  have h0 : decide (IsCyclicPeakAt (top :: w) 0) = true :=
    decide_eq_true (isCyclicPeakAt_cons_zero hw top htop)
  simp only [h0, ↓reduceIte, _root_.List.singleton_append]
  congr 1
  rw [_root_.List.filter_congr fun i _ ↦ ?_]
  simp only [decide_eq_decide]
  exact isCyclicPeakAt_cons_succ_iff hw top htop i.val

theorem cyclicPinnacles_cons_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : cyclicPinnacles (top :: w) = top ::ₘ pinnacles w := by
  rw [cyclicPinnacles_def, cyclicPeakWord_cons_of_lt hw top htop, pinnacles_def]; rfl

theorem cyclicPinnacleSet_cons_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : cyclicPinnacleSet (top :: w) = insert top (pinnacleFinset w) := by
  rw [cyclicPinnacleSet_def, cyclicPeakWord_cons_of_lt hw top htop, pinnacleFinset_def,
    _root_.List.toFinset_cons]

theorem not_isCyclicValeAt_cons_zero_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : ¬ IsCyclicValeAt (top :: w) 0 := by
  rw [isCyclicValeAt_def]
  rintro ⟨_, _, h2⟩
  have hpos : 0 < w.length := _root_.List.length_pos_of_ne_nil hw
  have hnext : (0 + 1) % (top :: w).length = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hpos)
  simp only [hnext, _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ] at h2
  exact asymm h2 (htop _ (_root_.List.getElem_mem hpos))

theorem isCyclicValeAt_cons_succ_iff {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) (k : ℕ) :
    IsCyclicValeAt (top :: w) (k + 1) ↔ IsBoundaryValeAt w k := by
  have hpos : 0 < w.length := _root_.List.length_pos_of_ne_nil hw
  rw [isCyclicValeAt_def, isBoundaryValeAt_def]
  constructor
  · rintro ⟨hk, h1, h2⟩
    have hk' : k < w.length := by simpa using hk
    refine ⟨hk', ?_, fun hnext ↦ ?_⟩
    · by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        have hprev : (k + 1 + (top :: w).length - 1) % (top :: w).length = k := by
          simp only [_root_.List.length_cons,
            show k + 1 + (w.length + 1) - 1 = (w.length + 1) + k by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [hprev, _root_.List.getElem_cons_succ] at h1
        rw [getElem_cons_pos top w (Nat.pos_of_ne_zero hk0) (by omega)] at h1
        exact h1
    · have hnext_eq : (k + 1 + 1) % (top :: w).length = k + 2 := Nat.mod_eq_of_lt (by simp; omega)
      simpa only [hnext_eq, _root_.List.getElem_cons_succ] using h2
  · rintro ⟨hk, hleft, hright⟩
    refine ⟨by simp [hk], ?_, ?_⟩
    · rcases hleft with rfl | hlt
      · have hprev : (0 + 1 + (top :: w).length - 1) % (top :: w).length = 0 := by
          simp [Nat.mod_self]
        simp only [hprev, _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ]
        exact htop _ (_root_.List.getElem_mem hpos)
      · by_cases hk0 : k = 0
        · subst hk0; exact absurd hlt (lt_irrefl _)
        · have hprev : (k + 1 + (top :: w).length - 1) % (top :: w).length = k := by
            simp only [_root_.List.length_cons,
              show k + 1 + (w.length + 1) - 1 = (w.length + 1) + k by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          simp only [hprev, _root_.List.getElem_cons_succ]
          rw [getElem_cons_pos top w (Nat.pos_of_ne_zero hk0) (by omega)]
          exact hlt
    · by_cases hnext : k + 1 < w.length
      · have hnext_eq : (k + 1 + 1) % (top :: w).length = k + 2 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hnext_eq, _root_.List.getElem_cons_succ]; exact hright hnext
      · have hnext_eq : (k + 1 + 1) % (top :: w).length = 0 := by
          simp [show k + 1 = w.length by omega, Nat.mod_self]
        simp only [hnext_eq, _root_.List.getElem_cons_zero, _root_.List.getElem_cons_succ]
        exact htop _ (_root_.List.getElem_mem hk)

theorem cyclicValeWord_cons_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : cyclicValeWord (top :: w) = boundaryValeWord w := by
  rw [cyclicValeWord_def, boundaryValeWord_def,
    filter_map_finRange_cons top w (fun k ↦ decide (IsCyclicValeAt (top :: w) k))]
  have h0 : decide (IsCyclicValeAt (top :: w) 0) = false :=
    decide_eq_false (not_isCyclicValeAt_cons_zero_of_lt hw top htop)
  simp only [h0, Bool.false_eq_true, ↓reduceIte, _root_.List.nil_append]
  congr 1
  rw [_root_.List.filter_congr fun i _ ↦ ?_]
  simp only [decide_eq_decide]
  exact isCyclicValeAt_cons_succ_iff hw top htop i.val

theorem cyclicVales_cons_of_lt {w : List α} (hw : w ≠ []) (top : α) (htop : ∀ x ∈ w, x < top) :
    cyclicVales (top :: w) = boundaryVales w := by
  rw [cyclicVales_def, cyclicValeWord_cons_of_lt hw top htop, boundaryVales_def]

theorem cyclicValeSet_cons_of_lt {w : List α} (hw : w ≠ []) (top : α) (htop : ∀ x ∈ w, x < top) :
    cyclicValeSet (top :: w) = boundaryValeSet w := by
  rw [cyclicValeSet_def, cyclicValeWord_cons_of_lt hw top htop, boundaryValeSet_def]

theorem vales_le_cyclicVales_cons_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : vales w ≤ cyclicVales (top :: w) := by
  rw [cyclicVales_cons_of_lt hw top htop]; exact vales_le_boundaryVales w

theorem cyclicVales_le_cyclicVales_cons_of_lt {w : List α} (hw : w ≠ []) (top : α)
    (htop : ∀ x ∈ w, x < top) : cyclicVales w ≤ cyclicVales (top :: w) := by
  rw [cyclicVales_cons_of_lt hw top htop]; exact cyclicVales_le_boundaryVales w

theorem card_boundaryVales_eq_card_pinnacles_add_one {w : List α} (hw : w ≠ []) (hnd : w.Nodup)
    (top : α) (htop : ∀ x ∈ w, x < top) : (boundaryVales w).card = (pinnacles w).card + 1 := by
  have hnd' : (top :: w).Nodup :=
    _root_.List.nodup_cons.mpr ⟨fun h ↦ lt_irrefl top (htop top h), hnd⟩
  rw [← cyclicVales_cons_of_lt hw top htop,
    ← card_cyclicPinnacles_eq_card_cyclicVales_of_nodup hnd',
    cyclicPinnacles_cons_of_lt hw top htop, Multiset.card_cons]

end TopWrap

end PaperLib.List

/-! ### Permutation pinnacle sets, parity, and admissibility -/

namespace PaperLib.Equiv.Perm

section PinnacleSets

/-- The 1-based pinnacle finset of `ω : Equiv.Perm (Fin n)` inside `{1, ..., n}`. -/
@[expose] def pinnacleSet {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) : Finset ℕ :=
  PaperLib.List.pinnacleFinset (PaperLib.Combinatorics.permOneBasedList ω)

theorem pinnacleSet_def {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    pinnacleSet ω = PaperLib.List.pinnacleFinset (PaperLib.Combinatorics.permOneBasedList ω) := rfl

theorem pinnacleSet_eq_permOneBasedList_pinnacleFinset {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    pinnacleSet ω = PaperLib.List.pinnacleFinset (PaperLib.Combinatorics.permOneBasedList ω) := rfl

theorem pinnacleSet_eq_peakValSet_image {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    pinnacleSet ω = ω.peakValSet.image (fun v : Fin n ↦ v.val + 1) := by
  rw [pinnacleSet_def, PaperLib.Combinatorics.permOneBasedList_eq_map_toWord,
    PaperLib.List.pinnacleFinset_map_of_strictMono (f := fun i : Fin n ↦ i.val + 1)
      (fun _ _ h ↦ Nat.succ_lt_succ h),
    ← peakValSet_eq_toWord_pinnacleFinset]

theorem mem_pinnacleSet_iff {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) (v : ℕ) :
    v ∈ pinnacleSet ω ↔ ∃ i : Fin n, ω.IsPeakAt i ∧ (ω i).val + 1 = v := by
  rw [pinnacleSet_eq_peakValSet_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (_root_.Equiv.Perm.mem_peakValSet_iff ω x).mp hx with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨ω i, (_root_.Equiv.Perm.mem_peakValSet_iff ω (ω i)).mpr ⟨i, hi, rfl⟩, rfl⟩

@[simp, grind =] theorem pinnacleSet_zero (ω : _root_.Equiv.Perm (Fin 0)) : pinnacleSet ω = ∅ := by
  ext v; simp [mem_pinnacleSet_iff]

@[simp, grind =] theorem pinnacleSet_one (ω : _root_.Equiv.Perm (Fin 1)) : pinnacleSet ω = ∅ := by
  ext v
  simp only [mem_pinnacleSet_iff, _root_.Equiv.Perm.isPeakAt_iff, Finset.notMem_empty, iff_false,
    not_exists]
  rintro i ⟨⟨_, _, _⟩, _⟩; omega

@[simp, grind =] theorem pinnacleSet_two (ω : _root_.Equiv.Perm (Fin 2)) : pinnacleSet ω = ∅ := by
  ext v
  simp only [mem_pinnacleSet_iff, _root_.Equiv.Perm.isPeakAt_iff, Finset.notMem_empty, iff_false,
    not_exists]
  rintro i ⟨⟨_, h2, _⟩, _⟩; omega

@[simp, grind =] theorem pinnacleSet_perm_one (n : ℕ) :
    pinnacleSet (1 : _root_.Equiv.Perm (Fin n)) = ∅ := by
  ext v
  simp only [mem_pinnacleSet_iff, _root_.Equiv.Perm.isPeakAt_iff, _root_.Equiv.Perm.coe_one, id_eq,
    Finset.notMem_empty, iff_false, not_exists]
  rintro i ⟨⟨_, _, _, hlt⟩, _⟩; change i.val + 1 < i.val at hlt; omega

@[simp, grind =] theorem pinnacleSet_mul_revPerm {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    pinnacleSet (ω * Fin.revPerm) = pinnacleSet ω := by
  rw [pinnacleSet_eq_peakValSet_image, _root_.Equiv.Perm.peakValSet_mul_revPerm,
    ← pinnacleSet_eq_peakValSet_image]

theorem three_le_of_mem_pinnacleSet {n : ℕ} {ω : _root_.Equiv.Perm (Fin n)} {v : ℕ}
    (hv : v ∈ pinnacleSet ω) : 3 ≤ v := by
  rcases (mem_pinnacleSet_iff ω v).mp hv with ⟨i, hi, rfl⟩
  rw [_root_.Equiv.Perm.isPeakAt_iff] at hi
  rcases hi with ⟨h1, h2, hlt1, hlt2⟩
  have hne : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) ≠ ⟨i.val + 1, h2⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hwne := ω.injective.ne hne
  change (ω ⟨i.val - 1, _⟩).val < (ω i).val at hlt1
  change (ω ⟨i.val + 1, h2⟩).val < (ω i).val at hlt2
  have hvne : (ω ⟨i.val - 1, _⟩).val ≠ (ω ⟨i.val + 1, h2⟩).val := fun h ↦ hwne (Fin.ext h)
  omega

theorem pinnacleSet_subset_Icc {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) :
    pinnacleSet ω ⊆ Finset.Icc 1 n := by
  intro v hv; rcases (mem_pinnacleSet_iff ω v).mp hv with ⟨i, _, rfl⟩
  exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (ω i).isLt⟩

theorem not_one_mem_pinnacleSet {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) : 1 ∉ pinnacleSet ω :=
  fun h ↦ by have := three_le_of_mem_pinnacleSet h; omega

theorem not_two_mem_pinnacleSet {n : ℕ} (ω : _root_.Equiv.Perm (Fin n)) : 2 ∉ pinnacleSet ω :=
  fun h ↦ by have := three_le_of_mem_pinnacleSet h; omega

theorem two_mul_card_pinnacleSet_add_one_le {n : ℕ} (hn : 0 < n) (ω : _root_.Equiv.Perm (Fin n)) :
    2 * (pinnacleSet ω).card + 1 ≤ n := by
  let w := PaperLib.Combinatorics.permOneBasedList ω
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w, hn])
  have hnd : w.Nodup := PaperLib.Combinatorics.permOneBasedList_nodup ω
  have htop : ∀ x ∈ w, x < n + 1 := fun x hx ↦ by
    have hr := List.mem_range'_1.mp ((PaperLib.Combinatorics.permOneBasedList_perm ω).subset hx)
    omega
  have htop_nd : ((n + 1) :: w).Nodup :=
    List.nodup_cons.mpr ⟨fun hmem ↦ Nat.lt_irrefl _ (htop _ hmem), hnd⟩
  have hcard_p : (PaperLib.List.cyclicPinnacleSet ((n + 1) :: w)).card =
      (pinnacleSet ω).card + 1 := by
    rw [PaperLib.List.cyclicPinnacleSet_cons_of_lt hne (n + 1) htop, ← pinnacleSet_def,
      Finset.card_insert_of_notMem]
    exact fun hmem ↦ Nat.lt_irrefl _
      (htop _ (List.mem_toFinset.mp (PaperLib.List.pinnacleFinset_subset_toFinset w hmem)))
  have hcard_v : (PaperLib.List.cyclicValeSet ((n + 1) :: w)).card =
      (PaperLib.List.cyclicPinnacleSet ((n + 1) :: w)).card :=
    (PaperLib.List.card_cyclicPinnacleSet_eq_card_cyclicValeSet_of_nodup htop_nd).symm
  have hdisj := PaperLib.List.disjoint_cyclicPinnacleSet_cyclicValeSet_of_nodup htop_nd
  have hsub1 : PaperLib.List.cyclicPinnacleSet ((n + 1) :: w) ⊆ ((n + 1) :: w).toFinset := by
    intro x hx
    rw [PaperLib.List.mem_cyclicPinnacleSet_iff, PaperLib.List.mem_cyclicPeakWord_iff] at hx
    rcases hx with ⟨k, hk, _, rfl⟩; exact List.mem_toFinset.mpr (List.getElem_mem hk)
  have hsub2 : PaperLib.List.cyclicValeSet ((n + 1) :: w) ⊆ ((n + 1) :: w).toFinset := by
    intro x hx
    rw [PaperLib.List.mem_cyclicValeSet_iff, PaperLib.List.mem_cyclicValeWord_iff] at hx
    rcases hx with ⟨k, hk, _, rfl⟩; exact List.mem_toFinset.mpr (List.getElem_mem hk)
  have hunion : (PaperLib.List.cyclicPinnacleSet ((n + 1) :: w)).card +
      (PaperLib.List.cyclicValeSet ((n + 1) :: w)).card ≤ ((n + 1) :: w).toFinset.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hlen : ((n + 1) :: w).toFinset.card = n + 1 := by
    rw [List.toFinset_card_of_nodup htop_nd]; simp [w]
  omega

/-- The finset of permutations in `Equiv.Perm (Fin n)` with pinnacle set `P`. -/
@[expose] def permsWithPinnacleSet (n : ℕ) (P : Finset ℕ) : Finset (_root_.Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun ω : _root_.Equiv.Perm (Fin n) ↦ pinnacleSet ω = P)

theorem permsWithPinnacleSet_def (n : ℕ) (P : Finset ℕ) :
    permsWithPinnacleSet n P =
      Finset.univ.filter (fun ω : _root_.Equiv.Perm (Fin n) ↦ pinnacleSet ω = P) :=
  rfl

@[simp, grind =] theorem mem_permsWithPinnacleSet_iff (n : ℕ) (P : Finset ℕ)
    (ω : _root_.Equiv.Perm (Fin n)) :
    ω ∈ permsWithPinnacleSet n P ↔ pinnacleSet ω = P := by simp [permsWithPinnacleSet_def]

/-- The number of permutations in `Equiv.Perm (Fin n)` having pinnacle set `P`. -/
@[expose] def pinnacleCount (n : ℕ) (P : Finset ℕ) : ℕ := (permsWithPinnacleSet n P).card

theorem pinnacleCount_def (n : ℕ) (P : Finset ℕ) :
    pinnacleCount n P = (permsWithPinnacleSet n P).card := rfl

/-- For `n ≥ 2`, `pinnacleCount n P` is even via the fixed-point-free reversal involution
`ω ↦ ω * Fin.revPerm`. -/
theorem even_pinnacleCount_of_two_le {n : ℕ} (hn : 2 ≤ n) (P : Finset ℕ) :
    Even (pinnacleCount n P) := by
  let z : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hzl : z ≠ l := fun h ↦ by have := congrArg Fin.val h; dsimp [z, l] at this; omega
  have hrev_z : Fin.revPerm z = l := Fin.ext (by simp [z, l])
  have hrev_l : Fin.revPerm l = z := Fin.ext (by simp [z, l]; omega)
  have hrev_sq : Fin.revPerm * Fin.revPerm = (1 : _root_.Equiv.Perm (Fin n)) := by
    ext i; simp [Fin.revPerm_apply]
  let A := (permsWithPinnacleSet n P).filter (fun ω : _root_.Equiv.Perm (Fin n) ↦ ω z < ω l)
  let B := (permsWithPinnacleSet n P).filter (fun ω : _root_.Equiv.Perm (Fin n) ↦ ω l < ω z)
  have hdisj : _root_.Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : A ∪ B = permsWithPinnacleSet n P := by
    ext ω
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_gt_of_ne (ω.injective.ne hzl) with hlt | hlt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hlt⟩
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun ω _ ↦ ω * Fin.revPerm) ?_ ?_ ?_
    · intro ω hω
      simp only [A, B, Finset.mem_filter, mem_permsWithPinnacleSet_iff,
        _root_.Equiv.Perm.mul_apply, hrev_z, hrev_l, pinnacleSet_mul_revPerm] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Fin.revPerm, ?_, by rw [mul_assoc, hrev_sq, mul_one]⟩
      simp only [A, B, Finset.mem_filter, mem_permsWithPinnacleSet_iff,
        _root_.Equiv.Perm.mul_apply, hrev_z, hrev_l, pinnacleSet_mul_revPerm] at hτ ⊢
      exact hτ
  refine ⟨A.card, ?_⟩
  rw [pinnacleCount_def, ← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]

end PinnacleSets

end PaperLib.Equiv.Perm

namespace PaperLib.Finset

/-- A finset `P : Finset ℕ` is an admissible pinnacle set for `n` when
`P = PaperLib.Equiv.Perm.pinnacleSet ω` for some `ω : Equiv.Perm (Fin n)`. -/
@[expose] def IsAdmissiblePinnacleSet (n : ℕ) (P : Finset ℕ) : Prop :=
  ∃ ω : _root_.Equiv.Perm (Fin n), PaperLib.Equiv.Perm.pinnacleSet ω = P

theorem isAdmissiblePinnacleSet_iff (n : ℕ) (P : Finset ℕ) :
    IsAdmissiblePinnacleSet n P ↔
      ∃ ω : _root_.Equiv.Perm (Fin n), PaperLib.Equiv.Perm.pinnacleSet ω = P := Iff.rfl

/-- Computable decidability of `PaperLib.Finset.IsAdmissiblePinnacleSet`. -/
instance instDecidableIsAdmissiblePinnacleSet (n : ℕ) (P : Finset ℕ) :
    Decidable (IsAdmissiblePinnacleSet n P) :=
  decidable_of_iff (0 < (PaperLib.Equiv.Perm.permsWithPinnacleSet n P).card)
    (by rw [_root_.Finset.card_pos]; simp [_root_.Finset.Nonempty, isAdmissiblePinnacleSet_iff])

theorem isAdmissiblePinnacleSet_empty (n : ℕ) : IsAdmissiblePinnacleSet n ∅ :=
  ⟨1, PaperLib.Equiv.Perm.pinnacleSet_perm_one n⟩

theorem subset_Icc_of_isAdmissiblePinnacleSet {n : ℕ} {P : Finset ℕ}
    (h : IsAdmissiblePinnacleSet n P) : P ⊆ _root_.Finset.Icc 1 n := by
  rcases h with ⟨ω, rfl⟩; exact PaperLib.Equiv.Perm.pinnacleSet_subset_Icc ω

theorem not_one_mem_of_isAdmissiblePinnacleSet {n : ℕ} {P : Finset ℕ}
    (h : IsAdmissiblePinnacleSet n P) : 1 ∉ P := by
  rcases h with ⟨ω, rfl⟩; exact PaperLib.Equiv.Perm.not_one_mem_pinnacleSet ω

theorem not_two_mem_of_isAdmissiblePinnacleSet {n : ℕ} {P : Finset ℕ}
    (h : IsAdmissiblePinnacleSet n P) : 2 ∉ P := by
  rcases h with ⟨ω, rfl⟩; exact PaperLib.Equiv.Perm.not_two_mem_pinnacleSet ω

theorem two_mul_card_add_one_le_of_isAdmissible_nonempty {n : ℕ} {P : Finset ℕ}
    (hadm : IsAdmissiblePinnacleSet n P) (hne : P.Nonempty) : 2 * P.card + 1 ≤ n := by
  rcases hadm with ⟨ω, rfl⟩
  rcases hne with ⟨v, hv⟩
  have hlt := (_root_.Finset.mem_Icc.mp (PaperLib.Equiv.Perm.pinnacleSet_subset_Icc ω hv)).2
  have h3 := PaperLib.Equiv.Perm.three_le_of_mem_pinnacleSet hv
  exact PaperLib.Equiv.Perm.two_mul_card_pinnacleSet_add_one_le (by omega) ω

end PaperLib.Finset

namespace PaperLib.Equiv.Perm

theorem pinnacleCount_pos_iff (n : ℕ) (P : Finset ℕ) :
    0 < pinnacleCount n P ↔ PaperLib.Finset.IsAdmissiblePinnacleSet n P := by
  rw [pinnacleCount_def, Finset.card_pos]
  simp [Finset.Nonempty, PaperLib.Finset.isAdmissiblePinnacleSet_iff]

theorem pinnacleCount_eq_zero_iff (n : ℕ) (P : Finset ℕ) :
    pinnacleCount n P = 0 ↔ ¬ PaperLib.Finset.IsAdmissiblePinnacleSet n P := by
  rw [← pinnacleCount_pos_iff]; omega

end PaperLib.Equiv.Perm

/-! ### Concrete non-vacuity, parity, and sharpness witnesses -/

namespace PaperLib.Combinatorics

section PinnacleSetWitnesses

/-- Concrete witnesses for permutation pinnacle sets (`n = 0`, `n = 1`, `n = 5`), admissibility
sharpness (`{1}` inadmissible, `2 * |{3, 5}| + 1 = 5`), parity (`Even (pinnacleCount 5 {3, 5})`),
the `w ≠ []` boundary of the top-wrap lemma (`[5]`), and balance failure without cyclic adjacent
distinctness (`[1, 1, 2]`). -/
private theorem pinnacleSet_basic_witnesses :
    PaperLib.Finset.IsAdmissiblePinnacleSet 0 ∅ ∧ PaperLib.Equiv.Perm.pinnacleCount 0 ∅ = 1 ∧
      PaperLib.Finset.IsAdmissiblePinnacleSet 1 ∅ ∧ PaperLib.Equiv.Perm.pinnacleCount 1 ∅ = 1 ∧
      ¬ PaperLib.Finset.IsAdmissiblePinnacleSet 1 {1} ∧
      PaperLib.Equiv.Perm.pinnacleSet
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 3 4) = {3, 5} ∧
      PaperLib.Finset.IsAdmissiblePinnacleSet 5 {3, 5} ∧
      0 < PaperLib.Equiv.Perm.pinnacleCount 5 {3, 5} ∧
      Even (PaperLib.Equiv.Perm.pinnacleCount 5 {3, 5}) ∧
      ¬ PaperLib.Finset.IsAdmissiblePinnacleSet 5 {1} ∧
      PaperLib.List.pinnacleFinset ([10, 30, 20] : List ℕ) = {30} ∧
      PaperLib.List.cyclicPinnacleSet ([5] : List ℕ) = ∅ ∧
      PaperLib.List.cyclicPinnacleSet ([5] : List ℕ) ≠
        insert 5 (PaperLib.List.pinnacleFinset ([] : List ℕ)) ∧
      PaperLib.List.cyclicPeakWord ([1, 1, 2] : List ℕ) = [2] ∧
      PaperLib.List.cyclicValeWord ([1, 1, 2] : List ℕ) = [] ∧
      (PaperLib.List.cyclicPeakWord ([1, 1, 2] : List ℕ)).length ≠
        (PaperLib.List.cyclicValeWord ([1, 1, 2] : List ℕ)).length := by
  have h5_pin : PaperLib.Equiv.Perm.pinnacleSet
      (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 3 4) = {3, 5} := by decide
  have h5_adm : PaperLib.Finset.IsAdmissiblePinnacleSet 5 {3, 5} := ⟨_, h5_pin⟩
  have h5_cnt : 0 < PaperLib.Equiv.Perm.pinnacleCount 5 {3, 5} :=
    (PaperLib.Equiv.Perm.pinnacleCount_pos_iff 5 {3, 5}).mpr h5_adm
  have hnot1 : ¬ PaperLib.Finset.IsAdmissiblePinnacleSet 5 {1} := fun h ↦
    PaperLib.Finset.not_one_mem_of_isAdmissiblePinnacleSet h (Finset.mem_singleton_self 1)
  refine ⟨PaperLib.Finset.isAdmissiblePinnacleSet_empty 0, by decide,
    PaperLib.Finset.isAdmissiblePinnacleSet_empty 1, by decide, by decide,
    h5_pin, h5_adm, h5_cnt, PaperLib.Equiv.Perm.even_pinnacleCount_of_two_le (by omega) {3, 5},
    hnot1, by decide, by decide, by decide, by decide, by decide, by decide⟩

end PinnacleSetWitnesses

end PaperLib.Combinatorics
