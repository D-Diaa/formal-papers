module

public import PaperLib.Combinatorics.Permutation.PinnacleSet.CyclicBalance
public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Order-Preserving Standardization and Computable Permutation Lists

Canonical order isomorphisms `PaperLib.Finset.orderIsoOfCardEq` and
`PaperLib.Finset.orderMapOfCardEq` between equal-cardinality finsets, the computable finset
`PaperLib.Finset.permLists` of duplicate-free realizations of `S` (bijecting via
`PaperLib.Finset.permListsEquivPerm` with `Equiv.Perm (Fin S.card)`), and order-preserving
standardization `PaperLib.List.standardizeTo` onto arbitrary finite linearly ordered sets
`S : Finset β`, preserving linear and cyclic peak/vale structures and transporting
`PaperLib.List.pinnacleFinset`.

## Main declarations

- `PaperLib.Finset.orderIsoOfCardEq`, `PaperLib.Finset.orderIsoOfCardEq_unique`,
  `PaperLib.Finset.orderIsoOfCardEq_trans`, `PaperLib.Finset.orderMapOfCardEq`: unique
  order-preserving bijection `S ≃o T` and embedding `S ↪o β` induced by `S.card = T.card`.
- `PaperLib.Finset.permLists`, `PaperLib.Finset.mem_permLists_iff`,
  `PaperLib.Finset.card_permLists`, `PaperLib.Finset.permListsEquivPerm`: computable finset of all
  duplicate-free lists over `S` with `(PaperLib.Finset.permLists S).card = (S.card)!` and canonical
  equivalence to `Equiv.Perm (Fin S.card)`.
- `PaperLib.List.standardizeTo`, `PaperLib.List.length_standardizeTo`,
  `PaperLib.List.nodup_standardizeTo`, `PaperLib.List.toFinset_standardizeTo`,
  `PaperLib.List.getElem_lt_iff_of_standardizeTo`,
  `PaperLib.List.eq_standardizeTo_of_orderPreserving`, `PaperLib.List.isPeakAt_standardizeTo_iff`,
  `PaperLib.List.isValeAt_standardizeTo_iff`, `PaperLib.List.isCyclicPeakAt_standardizeTo_iff`,
  `PaperLib.List.isCyclicValeAt_standardizeTo_iff`, `PaperLib.List.pinnacleFinset_standardizeTo`,
  `PaperLib.List.standardizeTo_standardizeTo`, `PaperLib.List.standardizeTo_Icc_permLists`:
  order-preserving standardization onto `S : Finset β` with left-to-right tie-breaking, uniqueness,
  idempotence, peak/vale transport, and alignment with `PaperLib.Combinatorics.permOneBasedList`.

## References

- R. Davis, S. A. Nelson, T. K. Petersen, and B. E. Tenner, *The pinnacle set of a permutation*,
  Discrete Mathematics (2018), DOI: 10.1016/j.disc.2018.08.011.
- R. P. Stanley, *Ordered structures and partitions*, Memoirs of the American Mathematical Society
  (1972), DOI: 10.1090/memo/0119.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge Studies in Advanced Mathematics 49,
  Cambridge University Press (1997), DOI: 10.1017/cbo9780511805967.
- S. Kitaev, *Patterns in Permutations and Words*, Springer (2011),
  DOI: 10.1007/978-3-642-17333-2.
-/

public section

namespace PaperLib.Finset

section OrderIsoOfCardEq

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- The unique order isomorphism `S ≃o T` between two equal-cardinality finsets. -/
@[expose] def orderIsoOfCardEq {S : Finset α} {T : Finset β} (h : S.card = T.card) : S ≃o T :=
  (S.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin h.symm)

theorem orderIsoOfCardEq_def {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    orderIsoOfCardEq h = (S.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin h.symm) := rfl

theorem orderIsoOfCardEq_unique {S : Finset α} {T : Finset β} (h : S.card = T.card) (e : S ≃o T) :
    e = orderIsoOfCardEq h := by
  have he : ((S.orderIsoOfFin rfl).trans e).toOrderEmbedding.trans (OrderEmbedding.subtype _) =
      T.orderEmbOfFin h.symm :=
    _root_.Finset.orderEmbOfFin_unique' h.symm fun k ↦ (e (S.orderIsoOfFin rfl k)).2
  ext x
  have hx := congrArg (fun f : Fin S.card ↪o β ↦ f ((S.orderIsoOfFin rfl).symm x)) he
  simpa [orderIsoOfCardEq_def] using hx

@[simp] theorem orderIsoOfCardEq_refl (S : Finset α) :
    orderIsoOfCardEq (rfl : S.card = S.card) = OrderIso.refl S :=
  (orderIsoOfCardEq_unique rfl (OrderIso.refl S)).symm

theorem orderIsoOfCardEq_symm {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    (orderIsoOfCardEq h).symm = orderIsoOfCardEq h.symm :=
  orderIsoOfCardEq_unique h.symm (orderIsoOfCardEq h).symm

theorem orderIsoOfCardEq_trans {S : Finset α} {T : Finset β} {U : Finset γ}
    (h₁ : S.card = T.card) (h₂ : T.card = U.card) :
    (orderIsoOfCardEq h₁).trans (orderIsoOfCardEq h₂) = orderIsoOfCardEq (h₁.trans h₂) :=
  orderIsoOfCardEq_unique (h₁.trans h₂) ((orderIsoOfCardEq h₁).trans (orderIsoOfCardEq h₂))

/-- The order-preserving embedding `S ↪o β` onto `T` induced by `S.card = T.card`. -/
@[expose] def orderMapOfCardEq {S : Finset α} {T : Finset β} (h : S.card = T.card) : S ↪o β :=
  (orderIsoOfCardEq h).toOrderEmbedding.trans (OrderEmbedding.subtype _)

theorem orderMapOfCardEq_def {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    orderMapOfCardEq h =
      (orderIsoOfCardEq h).toOrderEmbedding.trans (OrderEmbedding.subtype _) := rfl

@[simp] theorem orderMapOfCardEq_mem {S : Finset α} {T : Finset β} (h : S.card = T.card)
    (x : S) : orderMapOfCardEq h x ∈ T := (orderIsoOfCardEq h x).2

theorem orderMapOfCardEq_strictMono {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    StrictMono (orderMapOfCardEq h) := (orderMapOfCardEq h).strictMono

@[simp] theorem range_orderMapOfCardEq {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    Set.range (orderMapOfCardEq h) = T := by
  ext b
  simp only [orderMapOfCardEq_def, Set.mem_range, RelEmbedding.coe_trans,
    OrderEmbedding.coe_subtype, OrderIso.coe_toOrderEmbedding, Function.comp_apply,
    _root_.Finset.mem_coe]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (orderIsoOfCardEq h x).2,
    fun hb ↦ ⟨(orderIsoOfCardEq h).symm ⟨b, hb⟩, by simp⟩⟩

@[simp] theorem image_orderMapOfCardEq_attach {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    S.attach.image (orderMapOfCardEq h) = T := by
  ext b
  simp only [_root_.Finset.mem_image, _root_.Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ orderMapOfCardEq_mem h ⟨a, ha⟩, fun hb ↦
    ⟨((orderIsoOfCardEq h).symm ⟨b, hb⟩).1, ((orderIsoOfCardEq h).symm ⟨b, hb⟩).2,
      by simp [orderMapOfCardEq_def]⟩⟩

theorem map_orderMapOfCardEq_univ {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    _root_.Finset.univ.map (orderMapOfCardEq h).toEmbedding = T := by
  ext b
  simp only [_root_.Finset.mem_map, _root_.Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ orderMapOfCardEq_mem h x, fun hb ↦
    ⟨(orderIsoOfCardEq h).symm ⟨b, hb⟩, by simp [orderMapOfCardEq_def]⟩⟩

@[simp] theorem map_orderMapOfCardEq_attach {S : Finset α} {T : Finset β} (h : S.card = T.card) :
    S.attach.map (orderMapOfCardEq h).toEmbedding = T := by
  simpa only [_root_.Finset.univ_eq_attach] using map_orderMapOfCardEq_univ h

end OrderIsoOfCardEq

section PermLists

/-- The computable finset of all duplicate-free lists whose multiset of elements is `S`. -/
@[expose] def permLists {α : Type*} (S : Finset α) : Finset (List α) :=
  ⟨Multiset.lists S.val, Multiset.lists_nodup_finset S⟩

theorem permLists_def {α : Type*} (S : Finset α) :
    permLists S = ⟨Multiset.lists S.val, Multiset.lists_nodup_finset S⟩ := rfl

theorem mem_permLists_iff_coe {α : Type*} (S : Finset α) (w : List α) :
    w ∈ permLists S ↔ (w : Multiset α) = S.val := by
  rw [permLists_def, _root_.Finset.mem_mk, Multiset.mem_lists_iff, Multiset.quot_mk_to_coe,
    eq_comm]

@[simp, grind =] theorem mem_permLists_iff {α : Type*} [DecidableEq α] (S : Finset α)
    (w : List α) : w ∈ permLists S ↔ w.Nodup ∧ w.toFinset = S := by
  rw [mem_permLists_iff_coe]
  constructor
  · intro h
    have hnd : w.Nodup := Multiset.coe_nodup.mp (h ▸ S.nodup)
    exact ⟨hnd, _root_.Finset.val_inj.mp (by rw [_root_.List.toFinset_val, hnd.dedup, h])⟩
  · rintro ⟨hnd, rfl⟩
    rw [_root_.List.toFinset_val, hnd.dedup]

theorem length_of_mem_permLists {α : Type*} {S : Finset α} {w : List α} (hw : w ∈ permLists S) :
    w.length = S.card := by
  simpa using congrArg Multiset.card ((mem_permLists_iff_coe S w).mp hw)

theorem nodup_of_mem_permLists {α : Type*} {S : Finset α} {w : List α} (hw : w ∈ permLists S) :
    w.Nodup := Multiset.coe_nodup.mp (((mem_permLists_iff_coe S w).mp hw) ▸ S.nodup)

@[simp, grind =] theorem card_permLists {α : Type*} (S : Finset α) :
    (permLists S).card = Nat.factorial S.card := by
  rw [permLists_def, _root_.Finset.card_mk, _root_.Finset.card_def]
  induction S.val using Quotient.inductionOn with | _ l
  simp [_root_.List.length_permutations]

/-- Canonical bijection between `PaperLib.Finset.permLists S` and `Equiv.Perm (Fin S.card)`. -/
@[expose] def permListsEquivPerm {α : Type*} [LinearOrder α] (S : Finset α) :
    permLists S ≃ _root_.Equiv.Perm (Fin S.card) where
  toFun := fun w ↦ (finCongr (length_of_mem_permLists w.2)).permCongr w.1.stdPerm
  invFun := fun ω ↦
    ⟨_root_.List.ofFn (fun i : Fin S.card ↦ S.orderEmbOfFin rfl (ω i)), by
      rw [mem_permLists_iff]
      refine ⟨_root_.List.nodup_ofFn.mpr ((S.orderEmbOfFin rfl).injective.comp ω.injective), ?_⟩
      ext x
      simp only [_root_.List.mem_toFinset, _root_.List.mem_ofFn]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ _root_.Finset.orderEmbOfFin_mem S rfl _, fun hx ↦
        ⟨ω.symm ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩),
          by simp [← _root_.Finset.coe_orderIsoOfFin_apply]⟩⟩⟩
  left_inv := fun w ↦ Subtype.ext (by
    have hlen : w.1.length = S.card := length_of_mem_permLists w.2
    have hnd : w.1.Nodup := nodup_of_mem_permLists w.2
    have htf : w.1.toFinset = S := ((mem_permLists_iff S w.1).mp w.2).2
    let e : _root_.Equiv.Perm (Fin w.1.length) := _root_.Equiv.ofBijective
      (fun i : Fin w.1.length ↦ (finCongr hlen).symm ((S.orderIsoOfFin rfl).symm
        ⟨w.1[i.val], htf ▸ _root_.List.mem_toFinset.mpr (_root_.List.getElem_mem i.isLt)⟩))
      (Finite.injective_iff_bijective.mp fun i j hij ↦ by
        have hij' := congrArg (S.orderEmbOfFin rfl ∘ finCongr hlen) hij
        simp only [Function.comp_apply, _root_.Equiv.apply_symm_apply,
          ← _root_.Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply] at hij'
        exact Fin.ext (hnd.getElem_inj_iff.mp hij'))
    have he : e = w.1.stdPerm := _root_.List.eq_stdPerm_of_lt_iff fun i j ↦ by
      have hiff : e i < e j ↔ w.1[i.val] < w.1[j.val] := by simp [e]
      rw [hiff]
      exact ⟨Or.inl, fun h' ↦ h'.elim id fun ⟨heq, hij⟩ ↦
        absurd (Fin.ext (hnd.getElem_inj_iff.mp heq)) hij.ne⟩
    refine _root_.List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    simp only [_root_.List.getElem_ofFn, _root_.Equiv.permCongr_apply, finCongr_apply, ← he, e,
      ← _root_.Finset.coe_orderIsoOfFin_apply]
    simp)
  right_inv := fun ω ↦ by
    have hlen :
        (_root_.List.ofFn (fun i : Fin S.card ↦ S.orderEmbOfFin rfl (ω i))).length = S.card := by
      simp
    have hstd : (_root_.List.ofFn (fun i : Fin S.card ↦ S.orderEmbOfFin rfl (ω i))).stdPerm =
        (finCongr hlen).symm.permCongr ω := by
      symm; refine _root_.List.eq_stdPerm_of_lt_iff fun i j ↦ ?_
      simp only [_root_.Equiv.permCongr_apply, finCongr_apply, _root_.Equiv.symm_symm,
        _root_.List.get_ofFn]
      have hcast : ∀ a b : Fin S.card,
          (finCongr hlen).symm a < (finCongr hlen).symm b ↔ a < b := fun _ _ ↦ Iff.rfl
      rw [hcast, (S.orderEmbOfFin rfl).lt_iff_lt]
      refine ⟨Or.inl, fun h' ↦ h'.elim id fun ⟨heq, hij⟩ ↦ ?_⟩
      exact absurd ((finCongr hlen).injective
        (ω.injective ((S.orderEmbOfFin rfl).injective heq))) hij.ne
    ext i; simp [hstd]

@[simp, grind =] theorem permListsEquivPerm_apply {α : Type*} [LinearOrder α] (S : Finset α)
    (w : permLists S) :
    permListsEquivPerm S w =
      (finCongr (length_of_mem_permLists w.2)).permCongr w.1.stdPerm := rfl

@[simp, grind =] theorem permListsEquivPerm_symm_apply {α : Type*} [LinearOrder α] (S : Finset α)
    (ω : _root_.Equiv.Perm (Fin S.card)) :
    ((permListsEquivPerm S).symm ω).1 =
      _root_.List.ofFn (fun i : Fin S.card ↦ S.orderEmbOfFin rfl (ω i)) := rfl

end PermLists

end PaperLib.Finset

namespace PaperLib.List

section StandardizeTo

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Order-preserving standardization of `w : List α` onto `S : Finset β`, breaking ties
left-to-right via `w.stdPerm` when `w.length = S.card` and returning `[]` otherwise. -/
@[expose] def standardizeTo (w : List α) (S : Finset β) : List β :=
  if h : w.length = S.card then
    _root_.List.ofFn fun i : Fin w.length ↦ S.orderEmbOfFin h.symm (w.stdPerm i)
  else []

theorem standardizeTo_def (w : List α) (S : Finset β) :
    standardizeTo w S =
      if h : w.length = S.card then
        _root_.List.ofFn fun i : Fin w.length ↦ S.orderEmbOfFin h.symm (w.stdPerm i)
      else [] := rfl

@[simp, grind =] theorem standardizeTo_of_ne {w : List α} {S : Finset β} (h : w.length ≠ S.card) :
    standardizeTo w S = [] := by simp [standardizeTo_def, h]

theorem standardizeTo_of_eq {w : List α} {S : Finset β} (h : w.length = S.card) :
    standardizeTo w S =
      _root_.List.ofFn fun i : Fin w.length ↦ S.orderEmbOfFin h.symm (w.stdPerm i) := by
  simp [standardizeTo_def, h]

@[simp, grind =] theorem length_standardizeTo {w : List α} {S : Finset β} (h : w.length = S.card) :
    (standardizeTo w S).length = S.card := by
  rw [standardizeTo_of_eq h, _root_.List.length_ofFn, h]

theorem length_standardizeTo_eq_length {w : List α} {S : Finset β} (h : w.length = S.card) :
    (standardizeTo w S).length = w.length := (length_standardizeTo h).trans h.symm

@[simp] theorem getElem_standardizeTo {w : List α} {S : Finset β} (h : w.length = S.card)
    (i : ℕ) (hi : i < (standardizeTo w S).length) :
    (standardizeTo w S)[i] =
      S.orderEmbOfFin h.symm (w.stdPerm ⟨i, hi.trans_eq (length_standardizeTo_eq_length h)⟩) := by
  simp [standardizeTo_of_eq h]

theorem nodup_standardizeTo (w : List α) (S : Finset β) : (standardizeTo w S).Nodup := by
  by_cases h : w.length = S.card
  · rw [standardizeTo_of_eq h, _root_.List.nodup_ofFn]
    exact (S.orderEmbOfFin h.symm).injective.comp w.stdPerm.injective
  · simp [standardizeTo_of_ne h]

theorem mem_standardizeTo_iff {w : List α} {S : Finset β} (h : w.length = S.card) (b : β) :
    b ∈ standardizeTo w S ↔ b ∈ S := by
  rw [standardizeTo_of_eq h, _root_.List.mem_ofFn]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ _root_.Finset.orderEmbOfFin_mem S h.symm _, fun hb ↦
    ⟨w.stdPerm.symm ((S.orderIsoOfFin h.symm).symm ⟨b, hb⟩), ?_⟩⟩
  simp only [_root_.Equiv.apply_symm_apply]
  rw [← _root_.Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

@[simp, grind =] theorem toFinset_standardizeTo {w : List α} {S : Finset β}
    (h : w.length = S.card) : (standardizeTo w S).toFinset = S := by
  ext b; simp [mem_standardizeTo_iff h]

theorem standardizeTo_mem_permLists {w : List α} {S : Finset β} (h : w.length = S.card) :
    standardizeTo w S ∈ PaperLib.Finset.permLists S :=
  (PaperLib.Finset.mem_permLists_iff S _).mpr ⟨nodup_standardizeTo w S, toFinset_standardizeTo h⟩

theorem getElem_lt_iff_of_standardizeTo {w : List α} {S : Finset β} (h : w.length = S.card)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) :
    (standardizeTo w S)[i]'(by rw [length_standardizeTo_eq_length h]; exact hi) <
        (standardizeTo w S)[j]'(by rw [length_standardizeTo_eq_length h]; exact hj) ↔
      w[i] < w[j] ∨ (w[i] = w[j] ∧ i < j) := by
  rw [getElem_standardizeTo h, getElem_standardizeTo h, (S.orderEmbOfFin h.symm).lt_iff_lt,
    _root_.List.stdPerm_lt_iff]; rfl

theorem getElem_lt_iff_of_standardizeTo_of_nodup {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) {i j : ℕ} (hi : i < w.length) (hj : j < w.length) :
    (standardizeTo w S)[i]'(by rw [length_standardizeTo_eq_length h]; exact hi) <
        (standardizeTo w S)[j]'(by rw [length_standardizeTo_eq_length h]; exact hj) ↔
      w[i] < w[j] := by
  rw [getElem_lt_iff_of_standardizeTo h hi hj]
  exact ⟨fun h' ↦ h'.elim id fun ⟨heq, hij⟩ ↦ absurd (hw.getElem_inj_iff.mp heq) hij.ne, Or.inl⟩

theorem eq_standardizeTo_of_orderPreserving {w : List α} {u : List β} {S : Finset β}
    (hw : w.length = S.card) (hu : u.length = S.card) (hmem : ∀ b ∈ u, b ∈ S)
    (hord : ∀ i j : Fin w.length,
      u[i.val]'(i.isLt.trans_eq (hw.trans hu.symm)) <
          u[j.val]'(j.isLt.trans_eq (hw.trans hu.symm)) ↔
        w[i.val] < w[j.val] ∨ (w[i.val] = w[j.val] ∧ i < j)) :
    u = standardizeTo w S := by
  let σfun : Fin w.length → Fin w.length := fun i ↦
    (S.orderIsoOfFin hw.symm).symm ⟨u[i.val]'(i.isLt.trans_eq (hw.trans hu.symm)),
      hmem _ (_root_.List.getElem_mem _)⟩
  have hinj : Function.Injective σfun := by
    intro i j hij
    have hu_eq : u[i.val]'(i.isLt.trans_eq (hw.trans hu.symm)) =
        u[j.val]'(j.isLt.trans_eq (hw.trans hu.symm)) := by
      have := congrArg (fun k ↦ (S.orderEmbOfFin hw.symm) k) hij
      simpa [σfun, ← _root_.Finset.coe_orderIsoOfFin_apply] using this
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 := (hord i j).mpr (Or.inr ⟨by
        by_contra hnw
        rcases lt_or_gt_of_ne hnw with hw1 | hw2
        · exact (ne_of_lt ((hord i j).mpr (Or.inl hw1))) hu_eq
        · exact (ne_of_lt ((hord j i).mpr (Or.inl hw2))) hu_eq.symm, hlt⟩)
      exact (ne_of_lt h1) hu_eq
    · have h1 := (hord j i).mpr (Or.inr ⟨by
        by_contra hnw
        rcases lt_or_gt_of_ne hnw with hw1 | hw2
        · exact (ne_of_lt ((hord j i).mpr (Or.inl hw1))) hu_eq.symm
        · exact (ne_of_lt ((hord i j).mpr (Or.inl hw2))) hu_eq, hlt⟩)
      exact (ne_of_lt h1) hu_eq.symm
  let σ : _root_.Equiv.Perm (Fin w.length) :=
    _root_.Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hinj)
  have hσ : σ = w.stdPerm := _root_.List.eq_stdPerm_of_lt_iff fun i j ↦ by
    have hiff : σ i < σ j ↔ u[i.val]'(i.isLt.trans_eq (hw.trans hu.symm)) <
        u[j.val]'(j.isLt.trans_eq (hw.trans hu.symm)) := by simp [σ, σfun]
    exact hiff.trans (hord i j)
  refine _root_.List.ext_getElem (by rw [length_standardizeTo hw, hu]) fun i hi _ ↦ ?_
  rw [getElem_standardizeTo hw, ← hσ]
  simp [σ, σfun, ← _root_.Finset.coe_orderIsoOfFin_apply]

theorem eq_standardizeTo_of_orderPreserving_of_nodup {w : List α} (hnd : w.Nodup)
    {u : List β} {S : Finset β} (hw : w.length = S.card) (hu : u.length = S.card)
    (hmem : ∀ b ∈ u, b ∈ S)
    (hord : ∀ i j : Fin w.length,
      u[i.val]'(i.isLt.trans_eq (hw.trans hu.symm)) <
          u[j.val]'(j.isLt.trans_eq (hw.trans hu.symm)) ↔ w[i.val] < w[j.val]) :
    u = standardizeTo w S :=
  eq_standardizeTo_of_orderPreserving hw hu hmem fun i j ↦
    (hord i j).trans ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, hij⟩ ↦
      absurd (hnd.getElem_inj_iff.mp heq) (Fin.val_ne_of_ne hij.ne)⟩

@[simp] theorem standardizeTo_self_of_nodup {w : List α} (hw : w.Nodup) :
    standardizeTo w w.toFinset = w :=
  (eq_standardizeTo_of_orderPreserving_of_nodup hw (_root_.List.toFinset_card_of_nodup hw).symm
    (_root_.List.toFinset_card_of_nodup hw).symm (fun _ h ↦ _root_.List.mem_toFinset.mpr h)
    fun _ _ ↦ Iff.rfl).symm

theorem isPeakAt_standardizeTo_iff {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) (k : ℕ) : (standardizeTo w S).IsPeakAt k ↔ w.IsPeakAt k := by
  simp only [_root_.List.isPeakAt_def, length_standardizeTo_eq_length h]
  constructor <;> rintro ⟨h1, h2, a, b⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mp a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mp b
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mpr a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mpr b

theorem isValeAt_standardizeTo_iff {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) (k : ℕ) : IsValeAt (standardizeTo w S) k ↔ IsValeAt w k := by
  simp only [isValeAt_def, length_standardizeTo_eq_length h]
  constructor <;> rintro ⟨h1, h2, a, b⟩ <;> refine ⟨h1, h2, ?_, ?_⟩
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mp a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mp b
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mpr a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h (by omega) (by omega)).mpr b

theorem isCyclicPeakAt_standardizeTo_iff {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) (k : ℕ) :
    IsCyclicPeakAt (standardizeTo w S) k ↔ IsCyclicPeakAt w k := by
  rw [isCyclicPeakAt_def, isCyclicPeakAt_def]
  simp only [length_standardizeTo_eq_length h]
  refine ⟨fun ⟨hk, a, b⟩ ↦ ⟨hk, ?_, ?_⟩, fun ⟨hk, a, b⟩ ↦ ⟨hk, ?_, ?_⟩⟩
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) hk).mp a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) hk).mp b
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) hk).mpr a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) hk).mpr b

theorem isCyclicValeAt_standardizeTo_iff {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) (k : ℕ) :
    IsCyclicValeAt (standardizeTo w S) k ↔ IsCyclicValeAt w k := by
  rw [isCyclicValeAt_def, isCyclicValeAt_def]
  simp only [length_standardizeTo_eq_length h]
  refine ⟨fun ⟨hk, a, b⟩ ↦ ⟨hk, ?_, ?_⟩, fun ⟨hk, a, b⟩ ↦ ⟨hk, ?_, ?_⟩⟩
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h hk
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))).mp a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h hk
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))).mp b
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h hk
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))).mpr a
  · exact (getElem_lt_iff_of_standardizeTo_of_nodup hw h hk
      (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))).mpr b

theorem standardizeTo_eq_map_orderMapOfCardEq {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) :
    standardizeTo w S = w.attach.map
      (fun x ↦ PaperLib.Finset.orderMapOfCardEq ((_root_.List.toFinset_card_of_nodup hw).trans h)
        ⟨x.1, _root_.List.mem_toFinset.mpr x.2⟩) := by
  symm
  refine eq_standardizeTo_of_orderPreserving_of_nodup hw h (by simp [h]) ?_ ?_
  · intro b hb
    simp only [_root_.List.mem_map, _root_.List.mem_attach, true_and, Subtype.exists] at hb
    rcases hb with ⟨_, _, rfl⟩
    exact PaperLib.Finset.orderMapOfCardEq_mem _ _
  · intro i j; simp only [_root_.List.getElem_map, _root_.List.getElem_attach]
    exact (PaperLib.Finset.orderMapOfCardEq
      ((_root_.List.toFinset_card_of_nodup hw).trans h)).lt_iff_lt

theorem pinnacleFinset_standardizeTo {w : List α} (hw : w.Nodup) {S : Finset β}
    (h : w.length = S.card) :
    pinnacleFinset (standardizeTo w S) = (pinnacleFinset w).attach.image
      (fun x ↦ PaperLib.Finset.orderMapOfCardEq ((_root_.List.toFinset_card_of_nodup hw).trans h)
        ⟨x.1, pinnacleFinset_subset_toFinset w x.2⟩) := by
  have hmap := standardizeTo_eq_map_orderMapOfCardEq hw h
  have hget : ∀ (k : ℕ) (hk : k < w.length),
      (standardizeTo w S)[k]'(by rw [length_standardizeTo_eq_length h]; exact hk) =
        PaperLib.Finset.orderMapOfCardEq ((_root_.List.toFinset_card_of_nodup hw).trans h)
          ⟨w[k], _root_.List.mem_toFinset.mpr (_root_.List.getElem_mem hk)⟩ := fun k hk ↦
    (_root_.List.getElem_of_eq hmap _).trans (by simp)
  ext b
  simp only [_root_.Finset.mem_image, _root_.Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · intro hb
    rw [mem_pinnacleFinset_iff, _root_.List.mem_peakWord_iff] at hb
    rcases hb with ⟨k, hk, hpk, rfl⟩
    have hk' : k < w.length := by simpa [length_standardizeTo_eq_length h] using hk
    have hpk' := (isPeakAt_standardizeTo_iff hw h k).mp hpk
    have hmem : w[k] ∈ pinnacleFinset w :=
      (mem_pinnacleFinset_iff w w[k]).mpr
        ((_root_.List.mem_peakWord_iff w w[k]).mpr ⟨k, hk', hpk', rfl⟩)
    exact ⟨w[k], hmem, (hget k hk').symm⟩
  · rintro ⟨a, ha, rfl⟩
    rw [mem_pinnacleFinset_iff, _root_.List.mem_peakWord_iff] at ha
    rcases ha with ⟨k, hk, hpk, rfl⟩
    rw [mem_pinnacleFinset_iff, _root_.List.mem_peakWord_iff]
    exact ⟨k, by rw [length_standardizeTo_eq_length h]; exact hk,
      (isPeakAt_standardizeTo_iff hw h k).mpr hpk, hget k hk⟩

theorem standardizeTo_standardizeTo {w : List α} {S : Finset β} {T : Finset γ}
    (hS : w.length = S.card) : standardizeTo (standardizeTo w S) T = standardizeTo w T := by
  by_cases hT : w.length = T.card
  · symm
    refine eq_standardizeTo_of_orderPreserving
      ((length_standardizeTo_eq_length hS).trans hT) (length_standardizeTo hT)
      (fun c hc ↦ (mem_standardizeTo_iff hT c).mp hc) fun i j ↦ ?_
    have hi : i.val < w.length := i.isLt.trans_eq (length_standardizeTo_eq_length hS)
    have hj : j.val < w.length := j.isLt.trans_eq (length_standardizeTo_eq_length hS)
    have hS' : (standardizeTo w S).length = S.card := length_standardizeTo hS
    rw [getElem_lt_iff_of_standardizeTo hT hi hj,
      ← getElem_lt_iff_of_standardizeTo hS hi hj,
      ← getElem_lt_iff_of_standardizeTo_of_nodup (nodup_standardizeTo w S) hS' i.isLt j.isLt]
    exact (or_iff_left_of_imp fun ⟨heq, hij⟩ ↦
      absurd ((nodup_standardizeTo w S).getElem_inj_iff.mp heq) (Fin.val_ne_of_ne hij.ne)).symm
  · have hT' : (standardizeTo w S).length ≠ T.card := by
      rw [length_standardizeTo_eq_length hS]; exact hT
    rw [standardizeTo_of_ne hT, standardizeTo_of_ne hT']

private lemma card_Icc_one (n : ℕ) : (_root_.Finset.Icc 1 n).card = n := by
  rw [Nat.card_Icc]; omega

theorem standardizeTo_Icc_permLists {n : ℕ} {w : List α} (hw : w.length = n)
    (ω : _root_.Equiv.Perm (Fin n)) :
    standardizeTo w (_root_.Finset.Icc 1 n) ∈ PaperLib.Finset.permLists (_root_.Finset.Icc 1 n) ∧
      standardizeTo ω.toWord (_root_.Finset.Icc 1 n) =
        PaperLib.Combinatorics.permOneBasedList ω := by
  refine ⟨standardizeTo_mem_permLists (hw.trans (card_Icc_one n).symm), ?_⟩
  symm
  refine eq_standardizeTo_of_orderPreserving_of_nodup ω.nodup_toWord
    (ω.length_toWord.trans (card_Icc_one n).symm)
    ((PaperLib.Combinatorics.length_permOneBasedList ω).trans (card_Icc_one n).symm)
    (fun b hb ↦ by
      have hr := _root_.List.mem_range'_1.mp
        ((PaperLib.Combinatorics.permOneBasedList_perm ω).subset hb)
      exact _root_.Finset.mem_Icc.mpr ⟨hr.1, by omega⟩)
    fun i j ↦ ?_
  have hi : i.val < (PaperLib.Combinatorics.permOneBasedList ω).length := by
    rw [PaperLib.Combinatorics.length_permOneBasedList]; exact i.isLt.trans_eq ω.length_toWord
  have hj : j.val < (PaperLib.Combinatorics.permOneBasedList ω).length := by
    rw [PaperLib.Combinatorics.length_permOneBasedList]; exact j.isLt.trans_eq ω.length_toWord
  rw [PaperLib.Combinatorics.permOneBasedList_getElem ω i.val hi,
    PaperLib.Combinatorics.permOneBasedList_getElem ω j.val hj, _root_.Equiv.Perm.getElem_toWord,
    _root_.Equiv.Perm.getElem_toWord]
  simp

end StandardizeTo

end PaperLib.List

/-! ### Concrete standardization witness -/

namespace PaperLib.Combinatorics

section StandardizationWitness

private theorem standardizeTo_basic_witness :
    PaperLib.List.standardizeTo ([10, 30, 20] : List ℕ) (_root_.Finset.Icc 1 3) = [1, 3, 2] ∧
      PaperLib.List.standardizeTo ([10, 30, 20] : List ℕ) (_root_.Finset.Icc 1 3) ∈
        PaperLib.Finset.permLists (_root_.Finset.Icc 1 3) ∧
      PaperLib.List.pinnacleFinset
        (PaperLib.List.standardizeTo ([10, 30, 20] : List ℕ) (_root_.Finset.Icc 1 3)) = {3} := by
  have hstd : PaperLib.List.standardizeTo ([10, 30, 20] : List ℕ) (_root_.Finset.Icc 1 3) =
      [1, 3, 2] := by
    refine (PaperLib.List.eq_standardizeTo_of_orderPreserving_of_nodup (by decide) (by decide)
      (by decide) (by decide) ?_).symm
    intro i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hstd, ?_, ?_⟩
  · exact PaperLib.List.standardizeTo_mem_permLists (by decide)
  · rw [hstd]; decide

end StandardizationWitness

end PaperLib.Combinatorics
