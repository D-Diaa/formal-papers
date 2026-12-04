module

public import PaperLib.Combinatorics.Enumerative.ShuffleCompatibility.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# The Descent Set Criterion and Standardization

Foundational theory of word standardization, permutation realization of arbitrary descent sets,
shuffle-compatibility of the descent set, and the descent criterion for shuffle-compatible word
statistics over linearly ordered alphabets and positive-integer alphabets.

## Main definitions

- `PaperLib.List.IsPermOf`: duplicate-free list matching a finite set.
- `PaperLib.List.IsDescentStat`, `PaperLib.List.IsShuffleCompatible`: descent statistics and
  shuffle-compatible word statistics.
- `PaperLib.List.rankInWord`, `PaperLib.List.standardizeNat`, `PaperLib.List.standardizePNat`,
  `PaperLib.List.permOfDescentSet`: rank, standardization, and descent-set realization.

## Main results

- **Permutations of finite sets**: `PaperLib.List.IsPermOf` API (`isPermOf_def`, `isPermOf_iff`,
  `isPermOf_iff_toFinset`, `IsPermOf.nodup`, `IsPermOf.mem_iff`, `IsPermOf.length_eq`,
  `IsPermOf.ne_nil_of_nonempty`, `IsPermOf.disjoint`, `IsPermOf.map_injOn`,
  `IsPermOf.map_strictMono`, `isPermOf_Icc_pos`, `isPermOf_Icc_add_pos`, `IsPermOf.map_add`,
  `IsPermOf.disjoint_Icc_add`).
- **Descent & shuffle-compatibility API**: closure under composition and products,
  `PaperLib.List.IsShuffleCompatible.of_bijection`, and
  `PaperLib.List.IsDescentStat.isShuffleCompatible_of_descentSet_eq`.
- **Main theorems & classical statistics**: `PaperLib.List.descentSet_isShuffleCompatible`,
  `PaperLib.List.descentCriterion_nat`, `PaperLib.List.descentCriterion_pnat`,
  `PaperLib.List.isShuffleCompatible_of_fin_strictMono`,
  `PaperLib.List.isShuffleCompatible_of_strictMono`, and `PaperLib.List.IsDescentStat` theorems
  for classical statistics from `PaperLib.Combinatorics.Enumerative.ShuffleCompatibility.Basic`.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, CUP, 1997, `doi:10.1017/cbo9780511805967`.
- J. R. Stembridge, *Enriched $P$-Partitions*, Trans. Amer. Math. Soc. **349** (1997), 763–788,
  `doi:10.1090/s0002-9947-97-01804-7`.
- T. K. Petersen, *Eulerian Numbers*, Springer, 2015, `doi:10.1007/978-1-4939-3091-3`.
- I. M. Gessel and Y. Zhuang, *Shuffle-compatible permutation statistics*, Adv. Math. **332**
  (2018), 85–141, `doi:10.1016/j.aim.2018.05.003`.
- M. Bóna, *Combinatorics of Permutations*, CRC, 2022, `doi:10.1201/9780429274107`.
- L. Yang and S. H. F. Yan, *On a Conjecture Concerning Shuffle-Compatible Permutation Statistics*,
  Electron. J. Combin. **29** (2022), no. 3, `doi:10.37236/10953`.
-/

public section

namespace PaperLib.List

open _root_.List

/-! ### 1. Permutations of Finite Sets -/

section PermOf

variable {α : Type*}

/-- A list `u` is a permutation of a finite set `U` when `u` is duplicate-free and has the
exact same elements as `U`. -/
def IsPermOf (u : List α) (U : Finset α) : Prop :=
  u.Nodup ∧ ∀ x, x ∈ u ↔ x ∈ U

theorem isPermOf_def (u : List α) (U : Finset α) :
    IsPermOf u U = (u.Nodup ∧ ∀ x, x ∈ u ↔ x ∈ U) := by unfold IsPermOf; rfl

/-- Characterization of `PaperLib.List.IsPermOf` via duplicate-freeness and membership. -/
theorem isPermOf_iff (u : List α) (U : Finset α) :
    IsPermOf u U ↔ u.Nodup ∧ ∀ x, x ∈ u ↔ x ∈ U := by unfold IsPermOf; rfl

/-- Characterization of `PaperLib.List.IsPermOf` via `List.toFinset`. -/
theorem isPermOf_iff_toFinset [DecidableEq α] (u : List α) (U : Finset α) :
    IsPermOf u U ↔ u.Nodup ∧ u.toFinset = U := by
  rw [isPermOf_iff, Finset.ext_iff]; simp only [mem_toFinset]

/-- A permutation of a finite set is duplicate-free. -/
theorem IsPermOf.nodup {u : List α} {U : Finset α} (h : IsPermOf u U) : u.Nodup :=
  ((isPermOf_iff u U).mp h).1

/-- Membership in a permutation of `U` coincides with membership in `U`. -/
theorem IsPermOf.mem_iff {u : List α} {U : Finset α} (h : IsPermOf u U) (x : α) : x ∈ u ↔ x ∈ U :=
  ((isPermOf_iff u U).mp h).2 x

/-- The length of a permutation of `U` equals `U.card`. -/
theorem IsPermOf.length_eq {u : List α} {U : Finset α} (h : IsPermOf u U) : u.length = U.card := by
  classical
  rw [← _root_.List.toFinset_card_of_nodup h.nodup, ((isPermOf_iff_toFinset u U).mp h).2]

/-- A permutation of a nonempty finite set is nonempty. -/
theorem IsPermOf.ne_nil_of_nonempty {u : List α} {U : Finset α} (h : IsPermOf u U)
    (hU : U.Nonempty) : u ≠ [] := by
  rcases hU with ⟨x, hx⟩; exact ne_nil_of_mem ((h.mem_iff x).mpr hx)

/-- Permutations of disjoint finite sets are disjoint lists. -/
theorem IsPermOf.disjoint {u v : List α} {U V : Finset α} (hu : IsPermOf u U)
    (hv : IsPermOf v V) (hUV : _root_.Disjoint U V) : u.Disjoint v :=
  fun x hxu hxv ↦ Finset.disjoint_left.mp hUV ((hu.mem_iff x).mp hxu) ((hv.mem_iff x).mp hxv)

/-- Mapping a function injective on `U` sends a permutation of `U` to a permutation of
`U.image f`. -/
theorem IsPermOf.map_injOn {β : Type*} [DecidableEq β] {u : List α} {U : Finset α}
    (hu : IsPermOf u U) {f : α → β} (hf : Set.InjOn f U) :
    IsPermOf (u.map f) (U.image f) := by
  rw [isPermOf_iff]
  refine ⟨hu.nodup.map_on fun x hx y hy hxy ↦
    hf ((hu.mem_iff x).mp hx) ((hu.mem_iff y).mp hy) hxy, fun y ↦ ?_⟩
  simp only [mem_map, Finset.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, (hu.mem_iff x).mp hx, h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, (hu.mem_iff x).mpr hx, h⟩⟩

/-- Mapping a strictly monotone function sends a permutation of `U` to a permutation of
`U.image f`. -/
theorem IsPermOf.map_strictMono {β : Type*} [LinearOrder α] [LinearOrder β]
    {u : List α} {U : Finset α} (hu : IsPermOf u U) {f : α → β} (hf : StrictMono f) :
    IsPermOf (u.map f) (U.image f) :=
  hu.map_injOn hf.injective.injOn

/-- Every element of a permutation of `Finset.Icc 1 n` is positive. -/
theorem isPermOf_Icc_pos {n : ℕ} {u : List ℕ} (hu : IsPermOf u (Finset.Icc 1 n)) :
    ∀ x ∈ u, 0 < x := fun x hx ↦ by
  have := (Finset.mem_Icc).mp ((hu.mem_iff x).mp hx); omega

/-- Every element of a permutation of `Finset.Icc (n + 1) (n + m)` is positive. -/
theorem isPermOf_Icc_add_pos {n m : ℕ} {u : List ℕ}
    (hu : IsPermOf u (Finset.Icc (n + 1) (n + m))) : ∀ x ∈ u, 0 < x := fun x hx ↦ by
  have := (Finset.mem_Icc).mp ((hu.mem_iff x).mp hx); omega

/-- Shifting a permutation of `Finset.Icc a b` by `+ k` produces a permutation of
`Finset.Icc (a + k) (b + k)`. -/
theorem IsPermOf.map_add {a b : ℕ} (k : ℕ) {u : List ℕ} (hu : IsPermOf u (Finset.Icc a b)) :
    IsPermOf (u.map (· + k)) (Finset.Icc (a + k) (b + k)) := by
  have himg : (Finset.Icc a b).image (· + k) = Finset.Icc (a + k) (b + k) := by
    ext y; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨x, _, h⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨y - k, ⟨by omega, by omega⟩, by omega⟩⟩
  rw [← himg]
  exact hu.map_strictMono fun _ _ h ↦ Nat.add_lt_add_right h k

/-- Permutations of `Finset.Icc 1 n` and `Finset.Icc (n + 1) (n + m)` are disjoint. -/
theorem IsPermOf.disjoint_Icc_add {n m : ℕ} {π σ : List ℕ}
    (hπ : IsPermOf π (Finset.Icc 1 n)) (hσ : IsPermOf σ (Finset.Icc (n + 1) (n + m))) :
    π.Disjoint σ := by
  refine hπ.disjoint hσ (Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_)
  simp only [Finset.mem_Icc] at h1 h2; omega

end PermOf

/-! ### 2. Descent Statistics and Shuffle-Compatibility -/

section DescentStatsAndCompatibility

/-- A word statistic `st : List α → β` is a descent statistic if it depends only on the
length and descent set on duplicate-free words. -/
def IsDescentStat {α : Type*} [LinearOrder α] {β : Type*} (st : List α → β) : Prop :=
  ∀ ⦃u v : List α⦄, u.Nodup → v.Nodup → u.length = v.length →
    descentSet u = descentSet v → st u = st v

theorem isDescentStat_def {α : Type*} [LinearOrder α] {β : Type*} (st : List α → β) :
    IsDescentStat st = (∀ ⦃u v : List α⦄, u.Nodup → v.Nodup → u.length = v.length →
      descentSet u = descentSet v → st u = st v) := by unfold IsDescentStat; rfl

/-- Characterization of `PaperLib.List.IsDescentStat`. -/
theorem isDescentStat_iff {α : Type*} [LinearOrder α] {β : Type*} (st : List α → β) :
    IsDescentStat st ↔ ∀ ⦃u v : List α⦄, u.Nodup → v.Nodup → u.length = v.length →
      descentSet u = descentSet v → st u = st v := by unfold IsDescentStat; rfl

/-- Applying a descent statistic to equal-length duplicate-free words with equal descent sets
yields equal values. -/
theorem IsDescentStat.eq_of_descentSet_eq {α : Type*} [LinearOrder α] {β : Type*}
    {st : List α → β} (hst : IsDescentStat st) {u v : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hlen : u.length = v.length) (hdes : descentSet u = descentSet v) : st u = st v :=
  hst hu hv hlen hdes

/-- Post-composing a descent statistic with any function yields a descent statistic. -/
theorem IsDescentStat.comp {α : Type*} [LinearOrder α] {β γ : Type*} {st : List α → β}
    (f : β → γ) (hst : IsDescentStat st) : IsDescentStat (fun w ↦ f (st w)) :=
  fun _ _ hu hv hlen hdes ↦ congrArg f (hst hu hv hlen hdes)

/-- Pairing two descent statistics yields a descent statistic. -/
theorem IsDescentStat.prod {α : Type*} [LinearOrder α] {β γ : Type*} {st₁ : List α → β}
    {st₂ : List α → γ} (h₁ : IsDescentStat st₁) (h₂ : IsDescentStat st₂) :
    IsDescentStat (fun w ↦ (st₁ w, st₂ w)) := fun _ _ hu hv hlen hdes ↦
  Prod.ext (h₁ hu hv hlen hdes) (h₂ hu hv hlen hdes)

/-- A word statistic `st : List α → β` is shuffle-compatible if the multiset of `st`-values
over `PaperLib.List.shuffles u v` depends only on the lengths and `st`-values of `u` and `v` for
disjoint duplicate-free words. -/
def IsShuffleCompatible {α : Type*} {β : Type*} (st : List α → β) : Prop :=
  ∀ ⦃u u' v v' : List α⦄, u.Nodup → u'.Nodup → v.Nodup → v'.Nodup →
    u.Disjoint v → u'.Disjoint v' → u.length = u'.length → v.length = v'.length →
    st u = st u' → st v = st v' →
      ((shuffles u v).map st : Multiset β) = ((shuffles u' v').map st : Multiset β)

theorem isShuffleCompatible_def {α : Type*} {β : Type*} (st : List α → β) :
    IsShuffleCompatible st = (∀ ⦃u u' v v' : List α⦄, u.Nodup → u'.Nodup → v.Nodup → v'.Nodup →
      u.Disjoint v → u'.Disjoint v' → u.length = u'.length → v.length = v'.length →
      st u = st u' → st v = st v' →
        ((shuffles u v).map st : Multiset β) = ((shuffles u' v').map st : Multiset β)) := by
  unfold IsShuffleCompatible; rfl

/-- Characterization of `PaperLib.List.IsShuffleCompatible`. -/
theorem isShuffleCompatible_iff {α : Type*} {β : Type*} (st : List α → β) :
    IsShuffleCompatible st ↔ ∀ ⦃u u' v v' : List α⦄, u.Nodup → u'.Nodup → v.Nodup → v'.Nodup →
      u.Disjoint v → u'.Disjoint v' → u.length = u'.length → v.length = v'.length →
      st u = st u' → st v = st v' →
        ((shuffles u v).map st : Multiset β) = ((shuffles u' v').map st : Multiset β) := by
  unfold IsShuffleCompatible; rfl

/-- Post-composing a shuffle-compatible statistic with an injective function yields a
shuffle-compatible statistic. -/
theorem IsShuffleCompatible.comp {α : Type*} {β γ : Type*} {st : List α → β}
    {f : β → γ} (hf : Function.Injective f) (hst : IsShuffleCompatible st) :
    IsShuffleCompatible (fun w ↦ f (st w)) := by
  intro u u' v v' hu hu' hv hv' huv hu'v' hlenu hlenv hstu hstv
  have hmap := hst hu hu' hv hv' huv hu'v' hlenu hlenv (hf hstu) (hf hstv)
  simpa only [Multiset.map_coe, _root_.List.map_map, Function.comp_def] using
    congrArg (Multiset.map f) hmap

private lemma count_map_eq_length_filter {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (b : β) :
    (l.map f).count b = (l.filter (fun x ↦ decide (f x = b))).length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [map_cons, count_cons, filter_cons]
    by_cases h : f x = b <;> simp [h, ih, Nat.add_comm]

/-- A statistic-preserving bijection between two shuffle sets of disjoint pairs yields equal
multisets of statistic values. -/
theorem IsShuffleCompatible.of_bijection {α β : Type*} (st : List α → β)
    {u v u' v' : List α} (huv : u.Disjoint v) (hu'v' : u'.Disjoint v')
    (e : {w : List α // w ∈ shuffles u v} ≃ {w' : List α // w' ∈ shuffles u' v'})
    (he : ∀ w, st (e w).1 = st w.1) :
    ((shuffles u v).map st : Multiset β) = ((shuffles u' v').map st : Multiset β) := by
  classical
  have hperm : ((shuffles u v).attach.map (fun w ↦ (e w).1)).Perm (shuffles u' v') := by
    rw [_root_.List.perm_iff_count]; intro w'
    have hnod1 : ((shuffles u v).attach.map (fun w ↦ (e w).1)).Nodup :=
      (nodup_attach.mpr (nodup_shuffles huv)).map fun a b h ↦
        Subtype.ext (congrArg Subtype.val (e.injective (Subtype.ext h)))
    rw [hnod1.count, (nodup_shuffles hu'v').count]
    by_cases hw' : w' ∈ shuffles u' v'
    · have hmem : w' ∈ (shuffles u v).attach.map (fun w ↦ (e w).1) :=
        mem_map.mpr ⟨⟨(e.symm ⟨w', hw'⟩).1, (e.symm ⟨w', hw'⟩).2⟩, mem_attach _ _,
          congrArg Subtype.val (e.apply_symm_apply ⟨w', hw'⟩)⟩
      simp [hmem, hw']
    · have hnot : w' ∉ (shuffles u v).attach.map (fun w ↦ (e w).1) := by
        rw [mem_map]; rintro ⟨w, _, rfl⟩; exact hw' (e w).2
      simp [hnot, hw']
  have h1 : (shuffles u v).map st = (shuffles u v).attach.map (fun w ↦ st (e w).1) := by
    rw [← _root_.List.attach_map_val]; exact _root_.List.map_congr_left fun w _ ↦ (he w).symm
  rw [h1, show (fun w ↦ st (e w).1) = st ∘ (fun w ↦ (e w).1) from rfl, ← _root_.List.map_map]
  exact Multiset.coe_eq_coe.mpr (hperm.map st)

/-- If two disjoint duplicate-free pairs `(u, v)` and `(u', v')` of matching lengths have the
same multiset of descent sets over their shuffles, then every descent statistic has the same
multiset of values over their shuffles. -/
theorem IsDescentStat.isShuffleCompatible_of_descentSet_eq {α β : Type*} [LinearOrder α]
    {st : List α → β} (hst : IsDescentStat st) {u u' v v' : List α}
    (hu : u.Nodup) (hu' : u'.Nodup) (hv : v.Nodup) (hv' : v'.Nodup)
    (huv : u.Disjoint v) (hu'v' : u'.Disjoint v')
    (hlenu : u.length = u'.length) (hlenv : v.length = v'.length)
    (hmult : ((shuffles u v).map descentSet : Multiset (Finset ℕ)) =
      ((shuffles u' v').map descentSet : Multiset (Finset ℕ))) :
    ((shuffles u v).map st : Multiset β) = ((shuffles u' v').map st : Multiset β) := by
  classical
  let g : Finset ℕ → β := fun D ↦
    if h : ∃ w ∈ shuffles u v, descentSet w = D then st h.choose else st []
  have hg1 : ∀ w ∈ shuffles u v, st w = g (descentSet w) := fun w hw ↦ by
    have hex : ∃ w₀ ∈ shuffles u v, descentSet w₀ = descentSet w := ⟨w, hw, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hst (nodup_of_mem_shuffles hu hv huv hw)
      (nodup_of_mem_shuffles hu hv huv hex.choose_spec.1)
      ((length_mem_shuffles hw).trans (length_mem_shuffles hex.choose_spec.1).symm)
      hex.choose_spec.2.symm
  have hg2 : ∀ w' ∈ shuffles u' v', st w' = g (descentSet w') := fun w' hw' ↦ by
    have hmem : descentSet w' ∈ ((shuffles u v).map descentSet : Multiset (Finset ℕ)) := by
      rw [hmult]; exact Multiset.mem_coe.mpr (_root_.List.mem_map.mpr ⟨w', hw', rfl⟩)
    rcases _root_.List.mem_map.mp (Multiset.mem_coe.mp hmem) with ⟨w₀, hw₀, hdes₀⟩
    have hex : ∃ w₁ ∈ shuffles u v, descentSet w₁ = descentSet w' := ⟨w₀, hw₀, hdes₀⟩
    simp only [g, hex, ↓reduceDIte]
    exact hst (nodup_of_mem_shuffles hu' hv' hu'v' hw')
      (nodup_of_mem_shuffles hu hv huv hex.choose_spec.1)
      (by rw [length_mem_shuffles hw', length_mem_shuffles hex.choose_spec.1, hlenu, hlenv])
      hex.choose_spec.2.symm
  calc ((shuffles u v).map st : Multiset β)
      = ((shuffles u v).map (g ∘ descentSet) : Multiset β) := by
        congr 1; exact _root_.List.map_congr_left hg1
    _ = Multiset.map g ((shuffles u v).map descentSet : Multiset (Finset ℕ)) := by
        simp [_root_.List.map_map]
    _ = Multiset.map g ((shuffles u' v').map descentSet : Multiset (Finset ℕ)) := by rw [hmult]
    _ = ((shuffles u' v').map (g ∘ descentSet) : Multiset β) := by simp [_root_.List.map_map]
    _ = ((shuffles u' v').map st : Multiset β) := by
        congr 1; exact _root_.List.map_congr_left fun w hw ↦ (hg2 w hw).symm

end DescentStatsAndCompatibility

/-! ### 3. Standardization and Descent-Set Realization -/

section StandardizationAndRealization

section Standardization

variable {α : Type*} [LinearOrder α]

/-- The `1`-based rank of an element `a` in a word `w`, given by the number of entries of `w`
strictly smaller than `a` plus one. -/
@[expose] def rankInWord (w : List α) (a : α) : ℕ :=
  (w.filter (fun x ↦ decide (x < a))).length + 1

theorem rankInWord_def (w : List α) (a : α) :
    rankInWord w a = (w.filter (fun x ↦ decide (x < a))).length + 1 := rfl

/-- The rank of any element in a word is strictly positive. -/
theorem rankInWord_pos (w : List α) (a : α) : 0 < rankInWord w a := by
  rw [rankInWord_def]; exact Nat.succ_pos _

/-- The rank of any member of `w` is at most `w.length`. -/
theorem rankInWord_le {w : List α} {a : α} (ha : a ∈ w) : rankInWord w a ≤ w.length := by
  rw [rankInWord_def]
  induction w with
  | nil => simp at ha
  | cons x t ih =>
    rw [filter_cons, length_cons]
    rcases mem_cons.mp ha with rfl | hat
    · simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_le (length_filter_le _ _)
    · have hih := ih hat
      by_cases hxa : x < a
      · simp only [hxa, decide_true, ↓reduceIte, length_cons]; omega
      · simp only [hxa, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma length_filter_lt_le_of_le {w : List α} {a b : α} (hab : a ≤ b) :
    (w.filter (fun x ↦ decide (x < a))).length ≤
      (w.filter (fun x ↦ decide (x < b))).length := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rw [filter_cons, filter_cons]
    by_cases hxa : x < a
    · simp [hxa, lt_of_lt_of_le hxa hab, ih]
    · by_cases hxb : x < b <;> simp [hxa, hxb] <;> omega

/-- Strict order preservation of `PaperLib.List.rankInWord`: for any `a ∈ w` and `b`,
`rankInWord w a < rankInWord w b ↔ a < b` (without requiring duplicate-freeness). -/
theorem rankInWord_lt_iff {w : List α} {a b : α} (ha : a ∈ w) :
    rankInWord w a < rankInWord w b ↔ a < b := by
  rw [rankInWord_def, rankInWord_def, Nat.add_lt_add_iff_right]
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ by
    have := length_filter_lt_le_of_le (w := w) (le_of_not_gt hnot); omega, fun hab ↦ ?_⟩
  induction w with
  | nil => simp at ha
  | cons x t ih =>
    rw [filter_cons, filter_cons]
    rcases mem_cons.mp ha with rfl | hat
    · have := length_filter_lt_le_of_le (w := t) (le_of_lt hab); simp [hab]; omega
    · have hih := ih hat
      by_cases hxa : x < a
      · simp [hxa, lt_trans hxa hab, hih]
      · by_cases hxb : x < b <;> simp [hxa, hxb] <;> omega

/-- The natural-number standardization of a word `w`, replacing each entry by its `1`-based
rank in `w`. -/
@[expose] def standardizeNat (w : List α) : List ℕ :=
  w.map (rankInWord w)

theorem standardizeNat_def (w : List α) : standardizeNat w = w.map (rankInWord w) := rfl

/-- The standardization of the empty word is empty. -/
@[simp] theorem standardizeNat_nil : standardizeNat ([] : List α) = [] := by
  rw [standardizeNat_def, map_nil]

/-- Standardization preserves word length. -/
@[simp] theorem standardizeNat_length (w : List α) : (standardizeNat w).length = w.length := by
  rw [standardizeNat_def, length_map]

/-- Standardization of a duplicate-free word is duplicate-free. -/
theorem standardizeNat_nodup {w : List α} (hw : w.Nodup) : (standardizeNat w).Nodup := by
  rw [standardizeNat_def]
  refine hw.map_on fun a ha b hb heq ↦ ?_
  rcases lt_trichotomy a b with h | rfl | h
  · have := (rankInWord_lt_iff ha).mpr h; omega
  · rfl
  · have := (rankInWord_lt_iff hb).mpr h; omega

/-- The standardization of a duplicate-free word of length `n` is a permutation of
`Finset.Icc 1 n`. -/
theorem standardizeNat_isPermOf {w : List α} (hw : w.Nodup) :
    IsPermOf (standardizeNat w) (Finset.Icc 1 w.length) := by
  have hnod := standardizeNat_nodup hw
  have hsub : (standardizeNat w).toFinset ⊆ Finset.Icc 1 w.length := fun y hy ↦ by
    rw [_root_.List.mem_toFinset, standardizeNat_def, mem_map] at hy
    rcases hy with ⟨a, ha, rfl⟩
    exact Finset.mem_Icc.mpr ⟨rankInWord_pos w a, rankInWord_le ha⟩
  have hcard : (Finset.Icc 1 w.length).card ≤ (standardizeNat w).toFinset.card := by
    rw [_root_.List.toFinset_card_of_nodup hnod, standardizeNat_length, Nat.card_Icc]; omega
  rw [isPermOf_iff_toFinset]
  exact ⟨hnod, Finset.eq_of_subset_of_card_le hsub hcard⟩

/-- Standardization preserves the descent set of any word. -/
@[simp] theorem standardizeNat_descentSet (w : List α) :
    descentSet (standardizeNat w) = descentSet w := by
  ext i; simp only [mem_descentSet_iff, standardizeNat_length]
  have hget : ∀ (j : ℕ) (hj : j < w.length),
      (standardizeNat w)[j]'(by simpa using hj) = rankInWord w (w[j]'hj) :=
    fun j hj ↦ by simp only [standardizeNat_def, getElem_map]
  constructor
  · rintro ⟨hi, hlt⟩
    rw [hget (i + 1) hi, hget i (by omega)] at hlt
    exact ⟨hi, (rankInWord_lt_iff (getElem_mem hi)).mp hlt⟩
  · rintro ⟨hi, hlt⟩
    refine ⟨hi, ?_⟩; rw [hget (i + 1) hi, hget i (by omega)]
    exact (rankInWord_lt_iff (getElem_mem hi)).mpr hlt

/-- Shifting the standardization of a duplicate-free word `w` by `k` produces a permutation of
`Finset.Icc (k + 1) (k + w.length)`. -/
theorem standardizeNat_map_add_isPermOf {w : List α} (hw : w.Nodup) (k : ℕ) :
    IsPermOf ((standardizeNat w).map (· + k)) (Finset.Icc (k + 1) (k + w.length)) := by
  have h := (standardizeNat_isPermOf hw).map_add k
  rwa [Nat.add_comm 1 k, Nat.add_comm w.length k] at h

/-- The positive-integer standardization of a word `w`. -/
@[expose] def standardizePNat (w : List α) : List ℕ+ :=
  w.map fun a ↦ (⟨rankInWord w a, rankInWord_pos w a⟩ : ℕ+)

theorem standardizePNat_def (w : List α) :
    standardizePNat w = w.map fun a ↦ (⟨rankInWord w a, rankInWord_pos w a⟩ : ℕ+) := rfl

/-- The positive-integer standardization of the empty word is empty. -/
@[simp] theorem standardizePNat_nil : standardizePNat ([] : List α) = [] := by
  rw [standardizePNat_def]; exact map_nil

/-- Coercing `standardizePNat w` to `List ℕ` recovers `standardizeNat w`. -/
@[simp] theorem standardizePNat_map_coe (w : List α) :
    (standardizePNat w).map (fun x : ℕ+ ↦ (x : ℕ)) = standardizeNat w := by
  rw [standardizePNat_def, standardizeNat_def]; exact _root_.List.map_map

/-- Positive-integer standardization preserves word length. -/
@[simp] theorem standardizePNat_length (w : List α) : (standardizePNat w).length = w.length := by
  rw [standardizePNat_def]; exact length_map _

/-- Positive-integer standardization of a duplicate-free word is duplicate-free. -/
theorem standardizePNat_nodup {w : List α} (hw : w.Nodup) : (standardizePNat w).Nodup :=
  Nodup.of_map _ (by rw [standardizePNat_map_coe]; exact standardizeNat_nodup hw)

/-- The positive-integer standardization of a nonempty duplicate-free word `w` is a
permutation of `Finset.Icc (1 : ℕ+) ⟨w.length, _⟩`. -/
theorem standardizePNat_isPermOf {w : List α} (hw : w.Nodup) (hne : w ≠ []) :
    IsPermOf (standardizePNat w)
      (Finset.Icc (1 : ℕ+) ⟨w.length, _root_.List.length_pos_of_ne_nil hne⟩) := by
  have hnat := standardizeNat_isPermOf hw
  rw [isPermOf_iff]; refine ⟨standardizePNat_nodup hw, fun x ↦ ?_⟩
  have hxcoe : (x : ℕ) ∈ standardizeNat w ↔ x ∈ standardizePNat w := by
    rw [← standardizePNat_map_coe, mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ PNat.coe_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hxcoe, hnat.mem_iff (x : ℕ), Finset.mem_Icc]
  let n : ℕ+ := ⟨w.length, _root_.List.length_pos_of_ne_nil hne⟩
  change (1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ (n : ℕ)) ↔ x ∈ Finset.Icc (1 : ℕ+) n
  rw [Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(PNat.coe_le_coe 1 x).mp h1, (PNat.coe_le_coe x n).mp h2⟩,
    fun ⟨_, h2⟩ ↦ ⟨x.pos, (PNat.coe_le_coe x n).mpr h2⟩⟩

/-- Positive-integer standardization of a duplicate-free word of positive length `n : ℕ+` is a
permutation of `Finset.Icc (1 : ℕ+) n`. -/
theorem standardizePNat_isPermOf_eq {w : List α} (hw : w.Nodup) {n : ℕ+}
    (hn : w.length = n) : IsPermOf (standardizePNat w) (Finset.Icc (1 : ℕ+) n) := by
  have hne : w ≠ [] := fun heq ↦ absurd (heq ▸ hn).symm (Nat.ne_of_gt n.pos)
  have h := standardizePNat_isPermOf hw hne
  have heq : (⟨w.length, _root_.List.length_pos_of_ne_nil hne⟩ : ℕ+) = n := PNat.coe_injective hn
  rwa [heq] at h

/-- Positive-integer standardization preserves the descent set of any word. -/
@[simp] theorem standardizePNat_descentSet (w : List α) :
    descentSet (standardizePNat w) = descentSet w := by
  have hmono : StrictMono (fun x : ℕ+ ↦ (x : ℕ)) := fun a b h ↦ (PNat.coe_lt_coe a b).mpr h
  rw [← descentSet_map_of_strictMono hmono (standardizePNat w), standardizePNat_map_coe,
    standardizeNat_descentSet]

end Standardization

section DescentSetRealization

private lemma descentSet_append_of_lt {l₁ l₂ : List ℕ} (hlt : ∀ x ∈ l₁, ∀ y ∈ l₂, x < y) :
    ∀ i, i ∈ descentSet (l₁ ++ l₂) ↔
      i ∈ descentSet l₁ ∨ (l₁.length ≤ i ∧ i - l₁.length ∈ descentSet l₂) := by
  intro i; simp only [mem_descentSet_iff]; constructor
  · rintro ⟨hi, hdec⟩; rw [length_append] at hi
    by_cases h1 : i + 1 < l₁.length
    · refine Or.inl ⟨h1, ?_⟩
      simpa [getElem_append_left h1, getElem_append_left (by omega : i < l₁.length)] using hdec
    · by_cases h2 : i + 1 = l₁.length
      · have hil : i < l₁.length := by omega
        have hj2 : 0 < l₂.length := by omega
        have hlt_pair := hlt (l₁[i]'hil) (getElem_mem hil) (l₂[0]'hj2) (getElem_mem hj2)
        have hidx : i + 1 - l₁.length = 0 := by omega
        rw [getElem_append_left hil, getElem_append_right (by omega)] at hdec
        simp only [hidx] at hdec; exact absurd hdec (not_lt_of_gt hlt_pair)
      · have hle : l₁.length ≤ i := by omega
        refine Or.inr ⟨hle, by omega, ?_⟩
        rw [getElem_append_right hle, getElem_append_right (by omega)] at hdec
        simpa only [show i + 1 - l₁.length = i - l₁.length + 1 by omega] using hdec
  · rintro (⟨hi, hdec⟩ | ⟨hle, hj, hdec⟩)
    · refine ⟨by rw [length_append]; omega, ?_⟩
      simpa [getElem_append_left hi, getElem_append_left (by omega : i < l₁.length)] using hdec
    · refine ⟨by rw [length_append]; omega, ?_⟩
      rw [getElem_append_right hle, getElem_append_right (by omega)]
      simpa only [show i + 1 - l₁.length = i - l₁.length + 1 by omega] using hdec

private def permStep (D : Finset ℕ) (acc : List ℕ × List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  if i ∈ D then (acc.1, (i + 2) :: acc.2) else (acc.1 ++ acc.2, [i + 2])

/-- Explicit block-reversal permutation of `Finset.Icc 1 n` realizing any descent set
`D ⊆ Finset.range (n - 1)`. -/
@[expose] def permOfDescentSet (n : ℕ) (D : Finset ℕ) : List ℕ :=
  match n with
  | 0 => []
  | m + 1 =>
    let p := (_root_.List.range m).foldl
      (fun (acc : List ℕ × List ℕ) i ↦
        if i ∈ D then (acc.1, (i + 2) :: acc.2) else (acc.1 ++ acc.2, [i + 2]))
      ([], [1])
    p.1 ++ p.2

theorem permOfDescentSet_def (n : ℕ) (D : Finset ℕ) :
    permOfDescentSet n D =
      match n with
      | 0 => []
      | m + 1 =>
        let p := (_root_.List.range m).foldl
          (fun (acc : List ℕ × List ℕ) i ↦
            if i ∈ D then (acc.1, (i + 2) :: acc.2) else (acc.1 ++ acc.2, [i + 2]))
          ([], [1])
        p.1 ++ p.2 := by
  unfold permOfDescentSet; rfl

/-- Realizing a descent set on `0` letters yields the empty list. -/
@[simp] theorem permOfDescentSet_zero (D : Finset ℕ) : permOfDescentSet 0 D = [] := rfl

/-- Realizing a descent set on `1` letter yields `[1]`. -/
@[simp] theorem permOfDescentSet_one (D : Finset ℕ) : permOfDescentSet 1 D = [1] := rfl

private lemma descentSet_eq_range_of_pairwise_gt {l : List ℕ} (hp : l.Pairwise (· > ·)) :
    descentSet l = Finset.range (l.length - 1) := by
  ext i; rw [mem_descentSet_iff, Finset.mem_range]
  refine ⟨fun ⟨hi, _⟩ ↦ by omega, fun hi ↦ ⟨by omega, ?_⟩⟩
  exact _root_.List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) (by omega) (Nat.lt_succ_self i)

private lemma permOfDescentSet_foldl_inv (D : Finset ℕ) (k : ℕ) :
    let p := (_root_.List.range k).foldl (permStep D) ([], [1])
    IsPermOf (p.1 ++ p.2) (Finset.Icc 1 (k + 1)) ∧ p.2 ≠ [] ∧
      (∀ x ∈ p.1, ∀ y ∈ p.2, x < y) ∧ p.2.Pairwise (· > ·) ∧
      descentSet (p.1 ++ p.2) = D ∩ Finset.range k := by
  induction k with
  | zero =>
    simp only [_root_.List.range_zero, _root_.List.foldl_nil, _root_.List.nil_append,
      Finset.range_zero,
      Finset.inter_empty]
    refine ⟨?_, by simp, by simp, pairwise_singleton _ _, descentSet_singleton 1⟩
    rw [isPermOf_iff]
    exact ⟨nodup_singleton 1, fun x ↦ by rw [mem_singleton, Finset.mem_Icc]; omega⟩
  | succ k ih =>
    rcases ih with ⟨hperm, hne, hlt, hpair, hdes⟩
    set p := (_root_.List.range k).foldl (permStep D) ([], [1])
    have hstep : (_root_.List.range (k + 1)).foldl (permStep D) ([], [1]) = permStep D p k := by
      rw [_root_.List.range_succ, _root_.List.foldl_append, _root_.List.foldl_cons,
        _root_.List.foldl_nil]
    rw [hstep, permStep]
    have hbound : ∀ x ∈ p.1 ++ p.2, 1 ≤ x ∧ x ≤ k + 1 := fun x hx ↦
      Finset.mem_Icc.mp ((hperm.mem_iff x).mp hx)
    have hlen : p.1.length + p.2.length = k + 1 := by
      rw [← length_append, hperm.length_eq, Nat.card_Icc]; omega
    have hnotmem : k + 2 ∉ p.1 ++ p.2 := fun hmem ↦ by have hb := (hbound _ hmem).2; omega
    have hperm_app : IsPermOf ((p.1 ++ p.2) ++ [k + 2]) (Finset.Icc 1 (k + 2)) := by
      rw [isPermOf_iff]
      refine ⟨nodup_append.mpr ⟨hperm.nodup, nodup_singleton _, fun x hx y hy hxy ↦
        hnotmem ((hxy ▸ mem_singleton.mp hy) ▸ hx)⟩, fun x ↦ ?_⟩
      rw [mem_append, mem_singleton, hperm.mem_iff, Finset.mem_Icc, Finset.mem_Icc]; omega
    by_cases hk : k ∈ D
    · simp only [hk, ↓reduceIte]
      have hperm_list : (p.1 ++ (k + 2) :: p.2).Perm ((p.1 ++ p.2) ++ [k + 2]) := by
        rw [_root_.List.append_assoc]; refine Perm.append_left p.1 ?_
        rw [← _root_.List.singleton_append]; exact perm_append_comm
      have hperm' : IsPermOf (p.1 ++ (k + 2) :: p.2) (Finset.Icc 1 (k + 2)) := by
        rw [isPermOf_iff]
        exact ⟨hperm_list.nodup_iff.mpr hperm_app.nodup,
          fun x ↦ hperm_list.mem_iff.trans (hperm_app.mem_iff x)⟩
      have hlt' : ∀ x ∈ p.1, ∀ y ∈ (k + 2) :: p.2, x < y := fun x hx y hy ↦ by
        rcases mem_cons.mp hy with rfl | hyp
        · exact lt_of_le_of_lt (hbound x (mem_append_left p.2 hx)).2 (by omega)
        · exact hlt x hx y hyp
      have hpair' : ((k + 2) :: p.2).Pairwise (· > ·) := Pairwise.cons (fun y hy ↦
        lt_of_le_of_lt (hbound y (mem_append_right p.1 hy)).2 (by omega)) hpair
      have hdes' : descentSet (p.1 ++ (k + 2) :: p.2) = D ∩ Finset.range (k + 1) := by
        ext i
        have hp2_des := descentSet_eq_range_of_pairwise_gt hpair
        have hp2'_des : descentSet ((k + 2) :: p.2) = Finset.range p.2.length := by
          simpa [length_cons] using descentSet_eq_range_of_pairwise_gt hpair'
        have hdes_i := Finset.ext_iff.mp hdes i
        rw [descentSet_append_of_lt hlt, hp2_des, Finset.mem_range, Finset.mem_inter,
          Finset.mem_range] at hdes_i
        rw [descentSet_append_of_lt hlt', hp2'_des, Finset.mem_range, Finset.mem_inter,
          Finset.mem_range]
        have hpos2 : 0 < p.2.length := length_pos_of_ne_nil hne
        by_cases hik : i = k
        · subst hik; exact ⟨fun _ ↦ ⟨hk, Nat.lt_succ_self i⟩, fun _ ↦ Or.inr ⟨by omega, by omega⟩⟩
        · have hsub_eq :
              (i ∈ descentSet p.1 ∨ p.1.length ≤ i ∧ i - p.1.length < p.2.length) ↔
              (i ∈ descentSet p.1 ∨ p.1.length ≤ i ∧ i - p.1.length < p.2.length - 1) :=
            ⟨fun h ↦ h.elim Or.inl fun ⟨h1, _h2⟩ ↦ Or.inr ⟨h1, by omega⟩,
             fun h ↦ h.elim Or.inl fun ⟨h1, _h2⟩ ↦ Or.inr ⟨h1, by omega⟩⟩
          rw [hsub_eq, hdes_i]
          exact ⟨fun ⟨h1, _h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, _h2⟩ ↦ ⟨h1, by omega⟩⟩
      exact ⟨hperm', cons_ne_nil _ _, hlt', hpair', hdes'⟩
    · simp only [hk, ↓reduceIte]
      have hlt' : ∀ x ∈ p.1 ++ p.2, ∀ y ∈ [k + 2], x < y := fun x hx y hy ↦ by
        rw [mem_singleton.mp hy]; exact lt_of_le_of_lt (hbound x hx).2 (by omega)
      have hdes' : descentSet ((p.1 ++ p.2) ++ [k + 2]) = D ∩ Finset.range (k + 1) := by
        ext i; rw [descentSet_append_of_lt hlt', descentSet_singleton]
        simp only [Finset.notMem_empty, and_false, or_false, hdes, Finset.mem_inter,
          Finset.mem_range]
        exact ⟨fun ⟨h1, _h2⟩ ↦ ⟨h1, by omega⟩,
          fun ⟨h1, _h2⟩ ↦ ⟨h1, by have : i ≠ k := fun heq ↦ hk (heq ▸ h1); omega⟩⟩
      exact ⟨hperm_app, cons_ne_nil _ _, hlt', pairwise_singleton _ _, hdes'⟩

/-- `permOfDescentSet n D` is a permutation of `Finset.Icc 1 n`. -/
theorem permOfDescentSet_isPermOf (n : ℕ) (D : Finset ℕ) :
    IsPermOf (permOfDescentSet n D) (Finset.Icc 1 n) := by
  cases n with
  | zero =>
    rw [permOfDescentSet_zero, isPermOf_iff]
    refine ⟨nodup_nil, fun x ↦ ?_⟩
    rw [Finset.mem_Icc]; simp only [not_mem_nil, false_iff, not_and, not_le]; intro; omega
  | succ m => exact (permOfDescentSet_foldl_inv D m).1

/-- `permOfDescentSet n D` has length `n`. -/
@[simp] theorem permOfDescentSet_length (n : ℕ) (D : Finset ℕ) :
    (permOfDescentSet n D).length = n := by
  rw [(permOfDescentSet_isPermOf n D).length_eq, Nat.card_Icc]; omega

/-- Whenever `D ⊆ Finset.range (n - 1)`, the permutation `permOfDescentSet n D` has descent
set `D`. -/
theorem permOfDescentSet_descentSet {n : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Finset.range (n - 1)) : descentSet (permOfDescentSet n D) = D := by
  cases n with
  | zero =>
    rw [permOfDescentSet_zero, descentSet_nil]
    exact (Finset.subset_empty.mp (by simpa using hD)).symm
  | succ m =>
    have hinv := (permOfDescentSet_foldl_inv D m).2.2.2.2
    have hdef : permOfDescentSet (m + 1) D =
        ((_root_.List.range m).foldl (permStep D) ([], [1])).1 ++
          ((_root_.List.range m).foldl (permStep D) ([], [1])).2 := rfl
    rw [hdef, hinv]; exact Finset.inter_eq_left.mpr (by simpa using hD)

end DescentSetRealization

end StandardizationAndRealization

/-! ### 4. Shuffle-Compatibility of the Descent Set and the Descent Criterion -/

section DescentCriterionProofs

private lemma pairwise_le_iff_descentSet_eq_empty {α : Type*} [LinearOrder α] (w : List α) :
    w.Pairwise (· ≤ ·) ↔ descentSet w = ∅ := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rcases t with _ | ⟨b, s⟩
    · simp
    · rw [pairwise_cons, ih]; constructor
      · rintro ⟨hle, hdes⟩; ext i; simp only [Finset.notMem_empty, iff_false]
        rcases i with _ | j
        · rw [zero_mem_descentSet_cons_cons]; exact not_lt_of_ge (hle b mem_cons_self)
        · rw [succ_mem_descentSet_cons, hdes]; simp
      · intro hno
        have hab : a ≤ b := by_contra fun hlt ↦ by
          have h0 : 0 ∈ descentSet (a :: b :: s) :=
            (zero_mem_descentSet_cons_cons a b s).mpr (lt_of_not_ge hlt)
          rw [hno] at h0; simp at h0
        have hdes : descentSet (b :: s) = ∅ := by
          ext j; simp only [Finset.notMem_empty, iff_false]; intro hj
          have hj1 : j + 1 ∈ descentSet (a :: b :: s) :=
            (succ_mem_descentSet_cons a (b :: s) j).mpr hj
          rw [hno] at hj1; simp at hj1
        refine ⟨fun y hy ↦ ?_, hdes⟩
        rcases mem_cons.mp hy with rfl | hys
        · exact hab
        · exact le_trans hab ((pairwise_cons.mp (ih.mpr hdes)).1 y hys)

private lemma length_filter_descentSet_empty_lt {α : Type*} [LinearOrder α]
    {a b : α} {u v : List α} (hab : a < b)
    (hpu : (a :: u).Pairwise (· ≤ ·)) (hpv : (b :: v).Pairwise (· ≤ ·))
    (hih : ((shuffles u (b :: v)).filter (fun w ↦ decide (descentSet w = ∅))).length = 1) :
    ((shuffles (a :: u) (b :: v)).filter (fun w ↦ decide (descentSet w = ∅))).length = 1 := by
  rw [shuffles_cons_cons, filter_append, length_append]
  have hright : ((shuffles (a :: u) v).map (b :: ·)).filter
      (fun w ↦ decide (descentSet w = ∅)) = [] := by
    rw [filter_eq_nil_iff]; intro w hw
    rcases mem_map.mp hw with ⟨w', hw', rfl⟩
    simp only [decide_eq_true_eq]; intro hw_emp
    have hpw := (pairwise_le_iff_descentSet_eq_empty _).mpr hw_emp
    exact absurd ((pairwise_cons.mp hpw).1 a ((sublist_left_of_mem_shuffles hw').mem mem_cons_self))
      (not_le_of_gt hab)
  have hleft_congr : ∀ w' ∈ shuffles u (b :: v),
      decide (descentSet (a :: w') = ∅) = decide (descentSet w' = ∅) := fun w' hw' ↦
    Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]; constructor
      · intro haw'; ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
        have hi' := (succ_mem_descentSet_cons a w' i).mpr hi; rw [haw'] at hi'; simp at hi'
      · intro hw'_emp; apply (pairwise_le_iff_descentSet_eq_empty (a :: w')).mp
        refine pairwise_cons.mpr ⟨fun x hx ↦ ?_,
          (pairwise_le_iff_descentSet_eq_empty w').mpr hw'_emp⟩
        rcases mem_append.mp ((perm_append_of_mem_shuffles hw').mem_iff.mp hx) with hxu | hxbv
        · exact (pairwise_cons.mp hpu).1 x hxu
        · rcases mem_cons.mp hxbv with rfl | hxv
          · exact le_of_lt hab
          · exact le_trans (le_of_lt hab) ((pairwise_cons.mp hpv).1 x hxv))
  have hleft : (((shuffles u (b :: v)).map (a :: ·)).filter
      (fun w ↦ decide (descentSet w = ∅))).length = 1 := by
    rw [filter_map, length_map]
    have hfilt : filter ((fun w ↦ decide (descentSet w = ∅)) ∘ fun x ↦ a :: x)
        (shuffles u (b :: v)) =
        filter (fun w ↦ decide (descentSet w = ∅)) (shuffles u (b :: v)) :=
      filter_congr hleft_congr
    rw [hfilt, hih]
  rw [hright, length_nil, Nat.add_zero, hleft]

private lemma length_filter_descentSet_empty {α : Type*} [LinearOrder α] :
    ∀ (u v : List α), u.Disjoint v →
      ((shuffles u v).filter (fun w ↦ decide (descentSet w = ∅))).length =
        if descentSet u = ∅ ∧ descentSet v = ∅ then 1 else 0
  | [], v, _ => by
    rw [shuffles_nil_left, filter_cons, filter_nil]
    by_cases hv : descentSet v = ∅ <;> simp [hv]
  | a :: u, [], _ => by
    rw [shuffles_nil_right, filter_cons, filter_nil]
    by_cases hu : descentSet (a :: u) = ∅ <;> simp [hu]
  | a :: u, b :: v, huv => by
    by_cases hcond : descentSet (a :: u) = ∅ ∧ descentSet (b :: v) = ∅
    · rcases hcond with ⟨hu_emp, hv_emp⟩; simp only [hu_emp, hv_emp, and_self, ↓reduceIte]
      have hpu := (pairwise_le_iff_descentSet_eq_empty _).mpr hu_emp
      have hpv := (pairwise_le_iff_descentSet_eq_empty _).mpr hv_emp
      have hu_emp' := (pairwise_le_iff_descentSet_eq_empty u).mp (pairwise_cons.mp hpu).2
      have hv_emp' := (pairwise_le_iff_descentSet_eq_empty v).mp (pairwise_cons.mp hpv).2
      have hne_ab : a ≠ b := fun heq ↦ huv mem_cons_self (heq ▸ mem_cons_self)
      rcases lt_or_gt_of_ne hne_ab with hab | hba
      · refine length_filter_descentSet_empty_lt hab hpu hpv ?_
        rw [length_filter_descentSet_empty u (b :: v)
          (fun x hx1 hx2 ↦ huv (mem_cons_of_mem a hx1) hx2)]
        simp [hu_emp', hv_emp]
      · rw [((shuffles_perm_comm (a :: u) (b :: v)).filter _).length_eq]
        refine length_filter_descentSet_empty_lt hba hpv hpu ?_
        rw [length_filter_descentSet_empty v (a :: u)
          (fun x hx1 hx2 ↦ huv hx2 (mem_cons_of_mem b hx1))]
        simp [hv_emp', hu_emp]
    · simp only [hcond, ↓reduceIte, length_eq_zero_iff, filter_eq_nil_iff, decide_eq_true_eq]
      intro w hw hw_emp
      have hpw := (pairwise_le_iff_descentSet_eq_empty w).mpr hw_emp
      exact hcond ⟨(pairwise_le_iff_descentSet_eq_empty _).mp
        (hpw.sublist (sublist_left_of_mem_shuffles hw)),
        (pairwise_le_iff_descentSet_eq_empty _).mp
        (hpw.sublist (sublist_right_of_mem_shuffles hw))⟩
termination_by u v _ => u.length + v.length
decreasing_by all_goals (simp only [length_cons]; omega)

private lemma length_add_le_of_sublist_of_disjoint {α : Type*} :
    ∀ {w u v : List α}, u <+ w → v <+ w → u.Disjoint v → u.length + v.length ≤ w.length
  | [], _, _, hu, hv, _ => by
    obtain rfl := eq_nil_of_sublist_nil hu; obtain rfl := eq_nil_of_sublist_nil hv; simp
  | c :: _, _, _, hu, hv, huv => by
    cases hu with
    | cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        have := length_add_le_of_sublist_of_disjoint hu' hv' huv
        simp only [length_cons]; omega
      | cons_cons _ hv' =>
        have := length_add_le_of_sublist_of_disjoint hu' hv'
          (fun x h1 h2 ↦ huv h1 (mem_cons_of_mem c h2))
        simp only [length_cons]; omega
    | cons_cons _ hu' =>
      cases hv with
      | cons _ hv' =>
        have := length_add_le_of_sublist_of_disjoint hu' hv'
          (fun x h1 h2 ↦ huv (mem_cons_of_mem c h1) h2)
        simp only [length_cons]; omega
      | cons_cons _ _ => exact absurd mem_cons_self (huv mem_cons_self)

private lemma exists_append_of_sublist_append {α : Type*} :
    ∀ {w₁ w₂ u : List α}, u <+ w₁ ++ w₂ → ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁ <+ w₁ ∧ u₂ <+ w₂
  | [], _, u, hu => ⟨[], u, rfl, Sublist.refl [], hu⟩
  | x :: w₁, w₂, u, hu => by
    rw [cons_append] at hu
    cases hu with
    | cons _ h =>
      rcases exists_append_of_sublist_append h with ⟨u₁, u₂, rfl, h1, h2⟩
      exact ⟨u₁, u₂, rfl, Sublist.cons x h1, h2⟩
    | cons_cons _ h =>
      rcases exists_append_of_sublist_append h with ⟨u₁, u₂, rfl, h1, h2⟩
      exact ⟨x :: u₁, u₂, rfl, Sublist.cons_cons x h1, h2⟩

private def splitShuffles {α : Type*} (u v : List α) (r : ℕ) : List (List α) :=
  ((_root_.List.range (r + 1)).filter (fun p ↦ decide (p ≤ u.length ∧ r - p ≤ v.length))).flatMap
    fun p ↦ (shuffles (u.take p) (v.take (r - p))).flatMap fun w₁ ↦
      (shuffles (u.drop p) (v.drop (r - p))).map fun w₂ ↦ w₁ ++ w₂

private lemma perm_of_nodup_of_mem_iff {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  classical
  rw [_root_.List.perm_iff_count]; intro x; simp only [h1.count, h2.count, hmem x]

private lemma length_filter_mem_of_perm_disjoint {α : Type*} [DecidableEq α]
    {u v w₁ : List α} (huv : u.Disjoint v) {p q : ℕ}
    (hperm : w₁.Perm (u.take p ++ v.take q)) :
    (w₁.filter (fun x ↦ decide (x ∈ u))).length = (u.take p).length := by
  rw [(hperm.filter (fun x ↦ decide (x ∈ u))).length_eq, filter_append]
  have h1 : (u.take p).filter (fun x ↦ decide (x ∈ u)) = u.take p :=
    filter_eq_self.mpr fun x hx ↦ decide_eq_true (mem_of_mem_take hx)
  have h2 : (v.take q).filter (fun x ↦ decide (x ∈ u)) = [] :=
    filter_eq_nil_iff.mpr fun x hx ↦ by
      simp only [decide_eq_true_eq]; exact fun hxu ↦ huv hxu (mem_of_mem_take hx)
  rw [h1, h2, append_nil]

private lemma shuffles_perm_splitShuffles {α : Type*} {u v : List α} (huv : u.Disjoint v)
    {r : ℕ} (hr : r ≤ u.length + v.length) : (shuffles u v).Perm (splitShuffles u v r) := by
  classical
  have hdis_take : ∀ p q, (u.take p).Disjoint (v.take q) := fun p q x h1 h2 ↦
    huv (mem_of_mem_take h1) (mem_of_mem_take h2)
  have hdis_drop : ∀ p q, (u.drop p).Disjoint (v.drop q) := fun p q x h1 h2 ↦
    huv (mem_of_mem_drop h1) (mem_of_mem_drop h2)
  have hlen_w1 : ∀ {p} {w₁ : List α}, p ≤ r → p ≤ u.length → r - p ≤ v.length →
      w₁ ∈ shuffles (u.take p) (v.take (r - p)) → w₁.length = r := fun hpr hpu hpv hw₁ ↦ by
    rw [length_mem_shuffles hw₁, length_take_of_le hpu, length_take_of_le hpv]; omega
  have hnod_split : (splitShuffles u v r).Nodup := by
    rw [splitShuffles, nodup_flatMap]; refine ⟨fun p hp ↦ ?_, ?_⟩
    · simp only [mem_filter, mem_range, decide_eq_true_eq] at hp
      have hpr : p ≤ r := Nat.lt_succ_iff.mp hp.1
      rw [nodup_flatMap]
      refine ⟨fun w₁ _ ↦ (nodup_shuffles (hdis_drop p (r - p))).map (append_right_injective w₁),
        (nodup_shuffles (hdis_take p (r - p))).pairwise_of_forall_ne fun w₁ hw₁ w₁' hw₁' hne ↦ ?_⟩
      dsimp only [Function.onFun]; rw [_root_.List.disjoint_iff_ne]
      intro x hx y hy hxy
      rcases mem_map.mp hx with ⟨w₂, _, rfl⟩; rcases mem_map.mp hy with ⟨w₂', _, rfl⟩
      have htake := congrArg (_root_.List.take r) hxy
      rw [take_left' (hlen_w1 hpr hp.2.1 hp.2.2 hw₁),
        take_left' (hlen_w1 hpr hp.2.1 hp.2.2 hw₁')] at htake
      exact hne htake
    · refine ((nodup_range (n := r + 1)).filter _).pairwise_of_forall_ne
        fun p₁ hp₁ p₂ hp₂ hne ↦ ?_
      simp only [mem_filter, mem_range, decide_eq_true_eq] at hp₁ hp₂
      have hp₁r : p₁ ≤ r := Nat.lt_succ_iff.mp hp₁.1
      have hp₂r : p₂ ≤ r := Nat.lt_succ_iff.mp hp₂.1
      dsimp only [Function.onFun]; rw [_root_.List.disjoint_iff_ne]
      intro w hw y hy hwy; subst hwy; rw [mem_flatMap] at hw hy
      rcases hw with ⟨w₁, hw₁, hw_map⟩; rcases mem_map.mp hw_map with ⟨w₂, _, rfl⟩
      rcases hy with ⟨w₁', hw₁', hy_map⟩; rcases mem_map.mp hy_map with ⟨w₂', _, hEq⟩
      have htake := congrArg (_root_.List.take r) hEq
      rw [take_left' (hlen_w1 hp₁r hp₁.2.1 hp₁.2.2 hw₁),
        take_left' (hlen_w1 hp₂r hp₂.2.1 hp₂.2.2 hw₁')] at htake
      have hf1 := length_filter_mem_of_perm_disjoint huv (perm_append_of_mem_shuffles hw₁)
      have hf2 := length_filter_mem_of_perm_disjoint huv (perm_append_of_mem_shuffles hw₁')
      rw [htake] at hf2
      rw [hf1, length_take_of_le hp₁.2.1, length_take_of_le hp₂.2.1] at hf2
      exact hne hf2
  refine perm_of_nodup_of_mem_iff (nodup_shuffles huv) hnod_split
    fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hlen_w := length_mem_shuffles hw
    have hu_sub : u <+ w.take r ++ w.drop r := by
      rw [take_append_drop]; exact sublist_left_of_mem_shuffles hw
    have hv_sub : v <+ w.take r ++ w.drop r := by
      rw [take_append_drop]; exact sublist_right_of_mem_shuffles hw
    rcases exists_append_of_sublist_append hu_sub with ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩
    rcases exists_append_of_sublist_append hv_sub with ⟨v₁, v₂, hv_eq, hv₁, hv₂⟩
    have hle1 := length_add_le_of_sublist_of_disjoint hu₁ hv₁ fun x h1 h2 ↦
      huv (hu_eq ▸ mem_append_left u₂ h1) (hv_eq ▸ mem_append_left v₂ h2)
    have hle2 := length_add_le_of_sublist_of_disjoint hu₂ hv₂ fun x h1 h2 ↦
      huv (hu_eq ▸ mem_append_right u₁ h1) (hv_eq ▸ mem_append_right v₁ h2)
    have hsum_u : u₁.length + u₂.length = u.length := by rw [← length_append, ← hu_eq]
    have hsum_v : v₁.length + v₂.length = v.length := by rw [← length_append, ← hv_eq]
    have hpq : u₁.length + v₁.length = r := by
      have : (w.take r).length = r := length_take_of_le (by omega)
      have : (w.drop r).length = u.length + v.length - r := by rw [length_drop, hlen_w]
      omega
    have hw1_mem : w.take r ∈ shuffles (u.take u₁.length) (v.take (r - u₁.length)) :=
      (mem_shuffles_iff (hdis_take _ _) _).mpr ⟨by rw [hu_eq, take_left]; exact hu₁,
        by rw [hv_eq, show r - u₁.length = v₁.length by omega, take_left]; exact hv₁,
        by rw [length_take_of_le (by omega), length_take_of_le (by omega),
          length_take_of_le (by omega)]; omega⟩
    have hw2_mem : w.drop r ∈ shuffles (u.drop u₁.length) (v.drop (r - u₁.length)) :=
      (mem_shuffles_iff (hdis_drop _ _) _).mpr ⟨by rw [hu_eq, drop_left]; exact hu₂,
        by rw [hv_eq, show r - u₁.length = v₁.length by omega, drop_left]; exact hv₂,
        by rw [length_drop, length_drop, length_drop, hlen_w]; omega⟩
    rw [splitShuffles, mem_flatMap]
    exact ⟨u₁.length,
      mem_filter.mpr ⟨mem_range.mpr (by omega), decide_eq_true ⟨by omega, by omega⟩⟩,
      mem_flatMap.mpr ⟨w.take r, hw1_mem, mem_map.mpr ⟨w.drop r, hw2_mem, take_append_drop r w⟩⟩⟩
  · rw [splitShuffles, mem_flatMap] at hw
    rcases hw with ⟨p, hp, hw'⟩; simp only [mem_filter, mem_range, decide_eq_true_eq] at hp
    rcases mem_flatMap.mp hw' with ⟨w₁, hw₁, hw''⟩; rcases mem_map.mp hw'' with ⟨w₂, hw₂, rfl⟩
    refine (mem_shuffles_iff huv _).mpr ⟨?_, ?_, ?_⟩
    · rw [← take_append_drop p u]
      exact (sublist_left_of_mem_shuffles hw₁).append (sublist_left_of_mem_shuffles hw₂)
    · rw [← take_append_drop (r - p) v]
      exact (sublist_right_of_mem_shuffles hw₁).append (sublist_right_of_mem_shuffles hw₂)
    · rw [length_append, length_mem_shuffles hw₁, length_mem_shuffles hw₂,
        length_take_of_le hp.2.1, length_take_of_le hp.2.2, length_drop, length_drop]; omega

private lemma length_filter_flatMap_pair {A B C : Type*} (l₁ : List A) (l₂ : List B)
    (g : A → B → C) (P : C → Bool) (P₁ : A → Bool) (P₂ : B → Bool)
    (hP : ∀ a ∈ l₁, ∀ b ∈ l₂, P (g a b) = (P₁ a && P₂ b)) :
    ((l₁.flatMap (fun a ↦ l₂.map (g a))).filter P).length =
      (l₁.filter P₁).length * (l₂.filter P₂).length := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    rw [flatMap_cons, filter_append, length_append, filter_cons]
    have hhead : ((l₂.map (g a)).filter P).length =
        if P₁ a then (l₂.filter P₂).length else 0 := by
      rw [filter_map, length_map]
      by_cases ha : P₁ a
      · have hcongr : l₂.filter (P ∘ g a) = l₂.filter P₂ := filter_congr fun b hb ↦ by
          simp only [Function.comp_def, hP a mem_cons_self b hb, ha, Bool.true_and]
        simp [ha, hcongr]
      · have hnil : l₂.filter (P ∘ g a) = [] := filter_eq_nil_iff.mpr fun b hb ↦ by
          have ha_f : P₁ a = false := Bool.eq_false_iff.mpr ha
          simp only [Function.comp_def, hP a mem_cons_self b hb, ha_f, Bool.false_and,
            Bool.false_eq_true, not_false_eq_true]
        simp [ha, hnil]
    rw [hhead, ih (fun a' ha' b hb ↦ hP a' (mem_cons_of_mem a ha') b hb)]
    by_cases ha : P₁ a <;> simp [ha, Nat.add_mul, Nat.add_comm]

private lemma length_filter_splitShuffles {α : Type*} (u v : List α) (r : ℕ)
    (P P₁ P₂ : List α → Bool)
    (hP : ∀ p ≤ u.length, r - p ≤ v.length → p + (r - p) = r →
      ∀ w₁ ∈ shuffles (u.take p) (v.take (r - p)),
      ∀ w₂ ∈ shuffles (u.drop p) (v.drop (r - p)), P (w₁ ++ w₂) = (P₁ w₁ && P₂ w₂)) :
    ((splitShuffles u v r).filter P).length =
      (((_root_.List.range (r + 1)).filter (fun p ↦ decide (p ≤ u.length ∧ r - p ≤ v.length))).map
        (fun p ↦ ((shuffles (u.take p) (v.take (r - p))).filter P₁).length *
          ((shuffles (u.drop p) (v.drop (r - p))).filter P₂).length)).sum := by
  rw [splitShuffles]
  have hgen : ∀ (ps : List ℕ), (∀ p ∈ ps, p ≤ r ∧ p ≤ u.length ∧ r - p ≤ v.length) →
      ((ps.flatMap fun p ↦ (shuffles (u.take p) (v.take (r - p))).flatMap fun w₁ ↦
        (shuffles (u.drop p) (v.drop (r - p))).map fun w₂ ↦ w₁ ++ w₂).filter P).length =
      (ps.map fun p ↦ ((shuffles (u.take p) (v.take (r - p))).filter P₁).length *
        ((shuffles (u.drop p) (v.drop (r - p))).filter P₂).length).sum := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p t ih =>
      have hp := hps p mem_cons_self
      rw [flatMap_cons, filter_append, length_append, map_cons, sum_cons,
        length_filter_flatMap_pair _ _ (fun w₁ w₂ ↦ w₁ ++ w₂) P P₁ P₂
          (hP p hp.2.1 hp.2.2 (by omega)),
        ih (fun p' hp' ↦ hps p' (mem_cons_of_mem p hp'))]
  refine hgen _ fun p hp ↦ ?_
  simp only [mem_filter, mem_range, decide_eq_true_eq] at hp; exact ⟨by omega, hp.2.1, hp.2.2⟩

private lemma descentSet_take {α : Type*} [LinearOrder α] (u : List α) (p : ℕ) :
    descentSet (u.take p) = (descentSet u).filter (· + 1 < p) := by
  ext i; simp only [mem_descentSet_iff, Finset.mem_filter, length_take]
  exact ⟨fun ⟨hi, hdec⟩ ↦ ⟨⟨lt_of_lt_of_le hi (Nat.min_le_right _ _),
    by simpa [getElem_take] using hdec⟩, lt_of_lt_of_le hi (Nat.min_le_left _ _)⟩,
    fun ⟨⟨hiu, hdec⟩, hip⟩ ↦ ⟨lt_min hip hiu, by simpa [getElem_take] using hdec⟩⟩

private lemma descentSet_drop {α : Type*} [LinearOrder α] (u : List α) (p : ℕ) :
    descentSet (u.drop p) = ((descentSet u).filter (p ≤ ·)).image (· - p) := by
  ext j; simp only [mem_descentSet_iff, Finset.mem_image, Finset.mem_filter, length_drop]
  constructor
  · rintro ⟨hj, hdec⟩
    refine ⟨p + j, ⟨⟨by omega, ?_⟩, by omega⟩, by omega⟩
    have _hj1 : p + j + 1 < u.length := by omega
    simpa [getElem_drop, Nat.add_assoc] using hdec
  · rintro ⟨i, ⟨⟨hiu, hdec⟩, hpi⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have _hi1 : p + (i - p) + 1 < u.length := by omega
    simpa [getElem_drop, show p + (i - p) = i by omega,
      show p + (i - p + 1) = i + 1 by omega] using hdec

private lemma descentSet_append_subset_iff {α : Type*} [LinearOrder α]
    {S S' : Finset ℕ} {k : ℕ} {w₁ w₂ : List α}
    (hlen : w₁.length = k + 1) (hkS : k ∈ S)
    (hmin : ∀ i ∈ S, i < k → False) (hS' : ∀ j, j ∈ S' ↔ k + 1 + j ∈ S) :
    descentSet (w₁ ++ w₂) ⊆ S ↔ descentSet w₁ = ∅ ∧ descentSet w₂ ⊆ S' := by
  constructor
  · intro hsub; refine ⟨?_, fun j hj ↦ ?_⟩
    · ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
      rcases (mem_descentSet_iff w₁ i).mp hi with ⟨hi1, hdec⟩
      have hdec' : (w₁ ++ w₂)[i + 1]'(by rw [length_append]; omega) <
          (w₁ ++ w₂)[i]'(by rw [length_append]; omega) := by
        simpa [getElem_append_left hi1, getElem_append_left (by omega : i < w₁.length)] using hdec
      exact hmin i (hsub ((mem_descentSet_iff _ i).mpr ⟨by rw [length_append]; omega, hdec'⟩))
        (by omega)
    · rcases (mem_descentSet_iff w₂ j).mp hj with ⟨hj1, hdec⟩
      have hi_lt : k + 1 + j + 1 < (w₁ ++ w₂).length := by rw [length_append, hlen]; omega
      have hdec' : (w₁ ++ w₂)[k + 1 + j + 1] < (w₁ ++ w₂)[k + 1 + j] := by
        rw [getElem_append_right (by omega), getElem_append_right (by omega)]
        simpa only [hlen, show k + 1 + j + 1 - (k + 1) = j + 1 by omega,
          show k + 1 + j - (k + 1) = j by omega] using hdec
      exact (hS' j).mpr (hsub ((mem_descentSet_iff _ _).mpr ⟨hi_lt, hdec'⟩))
  · rintro ⟨hw1, hw2⟩ i hi
    rcases (mem_descentSet_iff _ i).mp hi with ⟨hi1, hdec⟩; rw [length_append, hlen] at hi1
    rcases lt_trichotomy i k with hik | rfl | hik
    · rw [getElem_append_left (by omega), getElem_append_left (by omega)] at hdec
      have hiw1 : i ∈ descentSet w₁ := (mem_descentSet_iff _ i).mpr ⟨by omega, hdec⟩
      rw [hw1] at hiw1; simp at hiw1
    · exact hkS
    · set j := i - (k + 1); have hij : i = k + 1 + j := by omega
      rw [getElem_append_right (by omega), getElem_append_right (by omega)] at hdec
      have h1 : i + 1 - w₁.length = j + 1 := by omega
      have h2 : i - w₁.length = j := by omega
      simp only [h1, h2] at hdec; rw [hij]
      exact (hS' j).mp (hw2 ((mem_descentSet_iff _ j).mpr ⟨by omega, hdec⟩))

private lemma length_filter_descentSet_subset_eq {α : Type*} [LinearOrder α] :
    ∀ N : ℕ, ∀ (u u' v v' : List α) (S : Finset ℕ),
      u.length + v.length = N → u.Disjoint v → u'.Disjoint v' →
      u.length = u'.length → v.length = v'.length →
      descentSet u = descentSet u' → descentSet v = descentSet v' →
      ((shuffles u v).filter (fun w ↦ decide (descentSet w ⊆ S))).length =
        ((shuffles u' v').filter (fun w' ↦ decide (descentSet w' ⊆ S))).length := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u u' v v' S hN huv hu'v' hlenu hlenv hdesu hdesv
    let R : Finset ℕ := S ∩ Finset.range (N - 1)
    by_cases hR : R = ∅
    · have hcongr : ∀ {x y : List α}, x.length + y.length = N →
          (shuffles x y).filter (fun w ↦ decide (descentSet w ⊆ S)) =
          (shuffles x y).filter (fun w ↦ decide (descentSet w = ∅)) := fun hxy ↦
        filter_congr fun w hw ↦ Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq]
          refine ⟨fun hsub ↦ ?_, fun hemp ↦ hemp ▸ Finset.empty_subset S⟩
          ext i; simp only [Finset.notMem_empty, iff_false]; intro hi
          have hi_lt := succ_lt_length_of_mem_descentSet hi
          rw [length_mem_shuffles hw, hxy] at hi_lt
          have hiR : i ∈ R := Finset.mem_inter.mpr ⟨hsub hi, Finset.mem_range.mpr (by omega)⟩
          rw [hR] at hiR; simp at hiR)
      rw [hcongr hN, hcongr (by omega), length_filter_descentSet_empty u v huv,
        length_filter_descentSet_empty u' v' hu'v', hdesu, hdesv]
    · have hR_ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
      let k := R.min' hR_ne
      have hkR : k ∈ R := Finset.min'_mem R hR_ne
      have hkS : k ∈ S := (Finset.mem_inter.mp hkR).1
      have hkN : k < N - 1 := Finset.mem_range.mp (Finset.mem_inter.mp hkR).2
      let r := k + 1
      have hmin : ∀ i ∈ S, i < k → False := fun i hiS hik ↦
        absurd (Finset.min'_le R i (Finset.mem_inter.mpr ⟨hiS, Finset.mem_range.mpr (by omega)⟩))
          (not_le_of_gt hik)
      let S' : Finset ℕ := (S.filter (r ≤ ·)).image (· - r)
      have hS' : ∀ j, j ∈ S' ↔ k + 1 + j ∈ S := fun j ↦ by
        simp only [S', Finset.mem_image, Finset.mem_filter, r]
        exact ⟨fun ⟨x, ⟨hxS, _⟩, hx⟩ ↦ by rwa [show k + 1 + j = x by omega],
          fun hjS ↦ ⟨k + 1 + j, ⟨hjS, by omega⟩, by omega⟩⟩
      have hP : ∀ {x y : List α}, ∀ p ≤ x.length, r - p ≤ y.length → p + (r - p) = r →
          ∀ w₁ ∈ shuffles (x.take p) (y.take (r - p)),
          ∀ w₂ ∈ shuffles (x.drop p) (y.drop (r - p)),
            decide (descentSet (w₁ ++ w₂) ⊆ S) =
              (decide (descentSet w₁ = ∅) && decide (descentSet w₂ ⊆ S')) :=
        fun {x y} p hpx hpy hpr w₁ hw₁ w₂ _ ↦ Bool.eq_iff_iff.mpr (by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact descentSet_append_subset_iff
            (by rw [length_mem_shuffles hw₁, length_take_of_le hpx, length_take_of_le hpy, hpr])
            hkS hmin hS')
      rw [((shuffles_perm_splitShuffles huv (r := r) (by omega)).filter _).length_eq,
        ((shuffles_perm_splitShuffles hu'v' (r := r) (by omega)).filter _).length_eq,
        length_filter_splitShuffles u v r _ _ _ hP,
        length_filter_splitShuffles u' v' r _ _ _ hP]
      have hfilt_eq :
          (_root_.List.range (r + 1)).filter (fun p ↦ decide (p ≤ u.length ∧ r - p ≤ v.length)) =
          (_root_.List.range (r + 1)).filter
            (fun p ↦ decide (p ≤ u'.length ∧ r - p ≤ v'.length)) := by
        simp [hlenu, hlenv]
      rw [← hfilt_eq]; congr 1; refine _root_.List.map_congr_left fun p hp ↦ ?_
      simp only [mem_filter, mem_range, decide_eq_true_eq] at hp
      have hd1 : (u.take p).Disjoint (v.take (r - p)) := fun x h1 h2 ↦
        huv (mem_of_mem_take h1) (mem_of_mem_take h2)
      have hd1' : (u'.take p).Disjoint (v'.take (r - p)) := fun x h1 h2 ↦
        hu'v' (mem_of_mem_take h1) (mem_of_mem_take h2)
      have hd2 : (u.drop p).Disjoint (v.drop (r - p)) := fun x h1 h2 ↦
        huv (mem_of_mem_drop h1) (mem_of_mem_drop h2)
      have hd2' : (u'.drop p).Disjoint (v'.drop (r - p)) := fun x h1 h2 ↦
        hu'v' (mem_of_mem_drop h1) (mem_of_mem_drop h2)
      have hfirst : ((shuffles (u.take p) (v.take (r - p))).filter
          (fun w ↦ decide (descentSet w = ∅))).length =
          ((shuffles (u'.take p) (v'.take (r - p))).filter
          (fun w ↦ decide (descentSet w = ∅))).length := by
        rw [length_filter_descentSet_empty _ _ hd1, length_filter_descentSet_empty _ _ hd1',
          descentSet_take, descentSet_take, descentSet_take, descentSet_take, hdesu, hdesv]
      have hsecond := ih ((u.drop p).length + (v.drop (r - p)).length)
        (by rw [length_drop, length_drop]; omega)
        (u.drop p) (u'.drop p) (v.drop (r - p)) (v'.drop (r - p)) S' rfl hd2 hd2'
        (by rw [length_drop, length_drop, hlenu]) (by rw [length_drop, length_drop, hlenv])
        (by rw [descentSet_drop, descentSet_drop, hdesu])
        (by rw [descentSet_drop, descentSet_drop, hdesv])
      rw [hfirst, hsecond]

private lemma length_filter_subset_eq_sum_powerset {α : Type*} (l : List α)
    (φ : α → Finset ℕ) (S : Finset ℕ) :
    (l.filter (fun w ↦ decide (φ w ⊆ S))).length =
      ∑ D ∈ S.powerset, (l.filter (fun w ↦ decide (φ w = D))).length := by
  induction l with
  | nil => simp
  | cons w t ih =>
    rw [filter_cons]
    by_cases hw : φ w ⊆ S
    · have hwP : φ w ∈ S.powerset := Finset.mem_powerset.mpr hw
      have hstep : ∑ D ∈ S.powerset, ((w :: t).filter (fun x ↦ decide (φ x = D))).length =
          ∑ D ∈ S.powerset, ((if φ w = D then 1 else 0) +
            (t.filter (fun x ↦ decide (φ x = D))).length) :=
        Finset.sum_congr rfl fun D _ ↦ by
          rw [filter_cons]; by_cases hD : φ w = D <;> simp [hD, Nat.add_comm]
      rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hwP hnot)]
      simp [hw, ih, Nat.add_comm]
    · have hstep : ∑ D ∈ S.powerset, ((w :: t).filter (fun x ↦ decide (φ x = D))).length =
          ∑ D ∈ S.powerset, (t.filter (fun x ↦ decide (φ x = D))).length :=
        Finset.sum_congr rfl fun D hD ↦ by
          have hne : φ w ≠ D := fun heq ↦ hw (heq ▸ Finset.mem_powerset.mp hD)
          simp [hne]
      simp [hw, ih, hstep]

private lemma length_filter_descentSet_eq {α : Type*} [LinearOrder α]
    {u u' v v' : List α} (huv : u.Disjoint v) (hu'v' : u'.Disjoint v')
    (hlenu : u.length = u'.length) (hlenv : v.length = v'.length)
    (hdesu : descentSet u = descentSet u') (hdesv : descentSet v = descentSet v') :
    ∀ D : Finset ℕ,
      ((shuffles u v).filter (fun w ↦ decide (descentSet w = D))).length =
        ((shuffles u' v').filter (fun w' ↦ decide (descentSet w' = D))).length := by
  have hstrong : ∀ k : ℕ, ∀ S : Finset ℕ, S.card = k →
      ((shuffles u v).filter (fun w ↦ decide (descentSet w = S))).length =
        ((shuffles u' v').filter (fun w' ↦ decide (descentSet w' = S))).length := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard
      have hg := length_filter_descentSet_subset_eq (u.length + v.length) u u' v v' S rfl
        huv hu'v' hlenu hlenv hdesu hdesv
      rw [length_filter_subset_eq_sum_powerset, length_filter_subset_eq_sum_powerset] at hg
      have hS_pow : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl S)
      rw [← Finset.add_sum_erase _ _ hS_pow, ← Finset.add_sum_erase _ _ hS_pow] at hg
      have hsum_eq :
          ∑ D ∈ S.powerset.erase S,
            ((shuffles u v).filter (fun w ↦ decide (descentSet w = D))).length =
          ∑ D ∈ S.powerset.erase S,
            ((shuffles u' v').filter (fun w' ↦ decide (descentSet w' = D))).length :=
        Finset.sum_congr rfl fun D hD ↦ ih D.card
          (by rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD), Finset.ne_of_mem_erase hD⟩))
          D rfl
      rw [hsum_eq] at hg; exact Nat.add_right_cancel hg
  exact fun D ↦ hstrong D.card D rfl

/-- **Baker-Jarvis--Sagan Theorem 4.2**: `PaperLib.List.descentSet` is shuffle-compatible on
arbitrary linearly ordered alphabets. -/
theorem descentSet_isShuffleCompatible {α : Type*} [LinearOrder α] :
    IsShuffleCompatible (α := α) descentSet := by
  intro u u' v v' _ _ _ _ huv hu'v' hlenu hlenv hdesu hdesv; ext D
  simp only [Multiset.coe_count, count_map_eq_length_filter]
  exact length_filter_descentSet_eq huv hu'v' hlenu hlenv hdesu hdesv D

/-- **Descent Criterion (on `ℕ`)**: A descent statistic `st : List ℕ → β` is shuffle-compatible
if and only if its shuffle distribution is preserved whenever replacing `π` by `π'` with
`st π = st π'` on standard permutations of `Finset.Icc 1 n` shuffled with a permutation of
`Finset.Icc (n + 1) (n + m)` (`1 ≤ n`, `1 ≤ m`). -/
theorem descentCriterion_nat {β : Type*} {st : List ℕ → β} (hst : IsDescentStat st) :
    IsShuffleCompatible st ↔
      ∀ ⦃n m : ℕ⦄, 1 ≤ n → 1 ≤ m → ∀ ⦃π π' σ : List ℕ⦄,
        IsPermOf π (Finset.Icc 1 n) → IsPermOf π' (Finset.Icc 1 n) →
          IsPermOf σ (Finset.Icc (n + 1) (n + m)) → st π = st π' →
            ((shuffles π σ).map st : Multiset β) =
              ((shuffles π' σ).map st : Multiset β) := by
  constructor
  · intro hsc n m _ _ π π' σ hπ hπ' hσ hst_eq
    exact hsc hπ.nodup hπ'.nodup hσ.nodup hσ.nodup
      (hπ.disjoint_Icc_add hσ) (hπ'.disjoint_Icc_add hσ)
      (by rw [hπ.length_eq, hπ'.length_eq]) rfl hst_eq rfl
  · intro hcrit u u' v v' hu hu' hv hv' huv hu'v' hlenu hlenv hstu hstv
    by_cases hnu : u.length = 0
    · obtain rfl := length_eq_zero_iff.mp hnu
      obtain rfl := length_eq_zero_iff.mp (hlenu ▸ hnu); simp [hstv]
    · by_cases hnv : v.length = 0
      · obtain rfl := length_eq_zero_iff.mp hnv
        obtain rfl := length_eq_zero_iff.mp (hlenv ▸ hnv); simp [hstu]
      · set n := u.length; set m := v.length
        have hn : 1 ≤ n := Nat.pos_of_ne_zero hnu
        have hm : 1 ≤ m := Nat.pos_of_ne_zero hnv
        let π := standardizeNat u; let π' := standardizeNat u'
        let σ := (standardizeNat v).map (· + n); let σ' := (standardizeNat v').map (· + n)
        let τ := standardizeNat v; let τ' := standardizeNat v'
        let ρ := (standardizeNat u').map (· + m)
        have hπ : IsPermOf π (Finset.Icc 1 n) := standardizeNat_isPermOf hu
        have hπ' : IsPermOf π' (Finset.Icc 1 n) := by
          simpa [π', n, hlenu] using standardizeNat_isPermOf hu'
        have hσ : IsPermOf σ (Finset.Icc (n + 1) (n + m)) := standardizeNat_map_add_isPermOf hv n
        have hσ' : IsPermOf σ' (Finset.Icc (n + 1) (n + m)) := by
          simpa [σ', m, hlenv] using standardizeNat_map_add_isPermOf hv' n
        have hτ : IsPermOf τ (Finset.Icc 1 m) := standardizeNat_isPermOf hv
        have hτ' : IsPermOf τ' (Finset.Icc 1 m) := by
          simpa [τ', m, hlenv] using standardizeNat_isPermOf hv'
        have hρ : IsPermOf ρ (Finset.Icc (m + 1) (m + n)) := by
          simpa [ρ, n, hlenu] using standardizeNat_map_add_isPermOf hu' m
        have hadd_mono : ∀ k : ℕ, StrictMono (· + k : ℕ → ℕ) :=
          fun k _ _ h ↦ Nat.add_lt_add_right h k
        have hst_bridge : ∀ {x y x' y' : List ℕ}, x.Nodup → x'.Nodup → y.Nodup → y'.Nodup →
            x.Disjoint y → x'.Disjoint y' → x.length = x'.length → y.length = y'.length →
            descentSet x = descentSet x' → descentSet y = descentSet y' →
            ((shuffles x y).map st : Multiset β) = ((shuffles x' y').map st : Multiset β) :=
          fun hx hx' hy hy' hxy hxy' hlx hly hdx hdy ↦
            hst.isShuffleCompatible_of_descentSet_eq hx hx' hy hy' hxy hxy' hlx hly
              (descentSet_isShuffleCompatible hx hx' hy hy' hxy hxy' hlx hly hdx hdy)
        have heq_1 := hst_bridge hu hπ.nodup hv hσ.nodup huv (hπ.disjoint_Icc_add hσ)
          (standardizeNat_length u).symm (by simp [σ]) (standardizeNat_descentSet u).symm
          (by simp [σ, descentSet_map_of_strictMono (hadd_mono n)])
        have heq_2 := hcrit hn hm hπ hπ' hσ (by
          rw [hst hπ.nodup hu (standardizeNat_length u) (standardizeNat_descentSet u),
            hst hπ'.nodup hu' (standardizeNat_length u') (standardizeNat_descentSet u'), hstu])
        have heq_3 : ((shuffles π' σ).map st : Multiset β) =
            ((shuffles σ π').map st : Multiset β) :=
          Multiset.coe_eq_coe.mpr ((shuffles_perm_comm π' σ).map st)
        have heq_4 := hst_bridge hσ.nodup hτ.nodup hπ'.nodup hρ.nodup
          (hπ'.disjoint_Icc_add hσ).symm (hτ.disjoint_Icc_add hρ)
          (by simp [σ, τ]) (by simp [π', ρ])
          (by simp [σ, τ, descentSet_map_of_strictMono (hadd_mono n)])
          (by simp [π', ρ, descentSet_map_of_strictMono (hadd_mono m)])
        have heq_5 := hcrit hm hn hτ hτ' hρ (by
          rw [hst hτ.nodup hv (standardizeNat_length v) (standardizeNat_descentSet v),
            hst hτ'.nodup hv' (standardizeNat_length v') (standardizeNat_descentSet v'), hstv])
        have heq_6 := hst_bridge hτ'.nodup hσ'.nodup hρ.nodup hπ'.nodup
          (hτ'.disjoint_Icc_add hρ) (hπ'.disjoint_Icc_add hσ').symm
          (by simp [τ', σ']) (by simp [ρ, π'])
          (by simp [τ', σ', descentSet_map_of_strictMono (hadd_mono n)])
          (by simp [ρ, π', descentSet_map_of_strictMono (hadd_mono m)])
        have heq_7 : ((shuffles σ' π').map st : Multiset β) =
            ((shuffles π' σ').map st : Multiset β) :=
          Multiset.coe_eq_coe.mpr ((shuffles_perm_comm σ' π').map st)
        have heq_8 := hst_bridge hπ'.nodup hu' hσ'.nodup hv'
          (hπ'.disjoint_Icc_add hσ') hu'v' (standardizeNat_length u') (by simp [σ'])
          (standardizeNat_descentSet u') (by simp [σ', descentSet_map_of_strictMono (hadd_mono n)])
        exact heq_1.trans (heq_2.trans (heq_3.trans
          (heq_4.trans (heq_5.trans (heq_6.trans (heq_7.trans heq_8))))))

/-- **Descent Criterion (on `ℕ+`)**: Characterization of shuffle-compatibility for descent
statistics on `List ℕ+` using standard permutations of `Finset.Icc (1 : ℕ+) n` and
`Finset.Icc (n + 1) (n + m)`. -/
theorem descentCriterion_pnat {β : Type*} {st : List ℕ+ → β} (hst : IsDescentStat st) :
    IsShuffleCompatible st ↔
      ∀ ⦃n m : ℕ+⦄ ⦃π π' σ : List ℕ+⦄,
        IsPermOf π (Finset.Icc 1 n) → IsPermOf π' (Finset.Icc 1 n) →
          IsPermOf σ (Finset.Icc (n + 1) (n + m)) → st π = st π' →
            ((shuffles π σ).map st : Multiset β) =
              ((shuffles π' σ).map st : Multiset β) := by
  have hpnat_disj : ∀ ⦃n m : ℕ+⦄ ⦃π σ : List ℕ+⦄,
      IsPermOf π (Finset.Icc 1 n) → IsPermOf σ (Finset.Icc (n + 1) (n + m)) → π.Disjoint σ := by
    intro n m π σ hπ hσ
    refine hπ.disjoint hσ (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_)
    simp only [Finset.mem_Icc] at hx1 hx2
    exact lt_irrefl x (lt_of_le_of_lt hx1.2 (lt_of_lt_of_le (PNat.lt_add_right n 1) hx2.1))
  constructor
  · intro hsc n m π π' σ hπ hπ' hσ hst_eq
    exact hsc hπ.nodup hπ'.nodup hσ.nodup hσ.nodup
      (hpnat_disj hπ hσ) (hpnat_disj hπ' hσ) (by rw [hπ.length_eq, hπ'.length_eq]) rfl hst_eq rfl
  · intro hcrit
    let toNat : ℕ+ → ℕ := fun x ↦ (x : ℕ)
    let st₀ : List ℕ → β := fun w ↦ st (standardizePNat w)
    have hst₀ : IsDescentStat st₀ := fun u v hu hv hlen hdes ↦
      hst (standardizePNat_nodup hu) (standardizePNat_nodup hv) (by simpa using hlen)
        (by simpa using hdes)
    have hcoe_mono : StrictMono toNat := fun a b h ↦ (PNat.coe_lt_coe a b).mpr h
    have hst₀_coe : ∀ {w : List ℕ+}, w.Nodup → st₀ (w.map toNat) = st w := fun hw ↦
      hst (standardizePNat_nodup (hw.map hcoe_mono.injective)) hw (by simp)
        (by simp [descentSet_map_of_strictMono hcoe_mono])
    have hback : ∀ {x y : List ℕ+}, x.Nodup → y.Nodup → x.Disjoint y →
        ((shuffles (x.map toNat) (y.map toNat)).map st₀ : Multiset β) =
          ((shuffles x y).map st : Multiset β) := fun {x y} hx hy hxy ↦ by
      rw [← shuffles_map toNat x y, _root_.List.map_map]
      exact congrArg _
        (_root_.List.map_congr_left fun w hw ↦ hst₀_coe (nodup_of_mem_shuffles hx hy hxy hw))
    have hlift_perm : ∀ {a b : ℕ} (_ : 0 < a) {l : List ℕ},
        IsPermOf l (Finset.Icc a b) → ∃ lp : List ℕ+, lp.map toNat = l := by
      intro a b ha l hl
      have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦
        lt_of_lt_of_le ha (Finset.mem_Icc.mp ((hl.mem_iff x).mp hx)).1
      clear hl; induction l with
      | nil => exact ⟨[], rfl⟩
      | cons x t ih =>
        obtain ⟨tp, htp⟩ := ih fun y hy ↦ hpos y (mem_cons_of_mem x hy)
        let xp : ℕ+ := ⟨x, hpos x mem_cons_self⟩
        exact ⟨xp :: tp, by rw [map_cons, htp]; rfl⟩
    have hisPerm_coe : ∀ {a b : ℕ+} {l : List ℕ+},
        IsPermOf (l.map toNat) (Finset.Icc (a : ℕ) (b : ℕ)) → IsPermOf l (Finset.Icc a b) := by
      intro a b l hl; rw [isPermOf_iff]; refine ⟨Nodup.of_map _ hl.nodup, fun x ↦ ?_⟩
      have hx_mem : (x : ℕ) ∈ l.map toNat ↔ x ∈ l :=
        ⟨fun hx ↦ by rcases mem_map.mp hx with ⟨y, hy, hyx⟩; exact PNat.coe_injective hyx ▸ hy,
         fun hx ↦ mem_map.mpr ⟨x, hx, rfl⟩⟩
      rw [← hx_mem, hl.mem_iff (x : ℕ)]; simp only [Finset.mem_Icc, PNat.coe_le_coe]
    have hnat : IsShuffleCompatible st₀ := by
      refine (descentCriterion_nat hst₀).mpr fun n m hn hm π π' σ hπ hπ' hσ hst_eq ↦ ?_
      rcases hlift_perm Nat.zero_lt_one hπ with ⟨πp, rfl⟩
      rcases hlift_perm Nat.zero_lt_one hπ' with ⟨π'p, rfl⟩
      rcases hlift_perm (Nat.succ_pos n) hσ with ⟨σp, rfl⟩
      let Np : ℕ+ := ⟨n, hn⟩; let Mp : ℕ+ := ⟨m, hm⟩
      have hπp : IsPermOf πp (Finset.Icc (1 : ℕ+) Np) := hisPerm_coe hπ
      have hπ'p : IsPermOf π'p (Finset.Icc (1 : ℕ+) Np) := hisPerm_coe hπ'
      have hσp : IsPermOf σp (Finset.Icc (Np + 1) (Np + Mp)) := hisPerm_coe hσ
      rw [hback hπp.nodup hσp.nodup (hpnat_disj hπp hσp),
        hback hπ'p.nodup hσp.nodup (hpnat_disj hπ'p hσp)]
      exact hcrit hπp hπ'p hσp (by rw [← hst₀_coe hπp.nodup, ← hst₀_coe hπ'p.nodup, hst_eq])
    intro u u' v v' hu hu' hv hv' huv hu'v' hlenu hlenv hstu hstv
    have hdis_coe : ∀ {x y : List ℕ+}, x.Disjoint y →
        (x.map toNat).Disjoint (y.map toNat) := fun hxy a ha1 ha2 ↦ by
      rcases mem_map.mp ha1 with ⟨b, hb, rfl⟩; rcases mem_map.mp ha2 with ⟨c, hc, hbc⟩
      exact hxy hb (PNat.coe_injective hbc.symm ▸ hc)
    have hnat_eq := hnat (hu.map hcoe_mono.injective) (hu'.map hcoe_mono.injective)
      (hv.map hcoe_mono.injective) (hv'.map hcoe_mono.injective)
      (hdis_coe huv) (hdis_coe hu'v') (by simpa using hlenu) (by simpa using hlenv)
      (by rw [hst₀_coe hu, hst₀_coe hu', hstu]) (by rw [hst₀_coe hv, hst₀_coe hv', hstv])
    rwa [hback hu hv huv, hback hu' hv' hu'v'] at hnat_eq

/-- Universe-polymorphic order-embedding reduction for shuffle-compatibility: if `st : List α → β`
agrees with `st₀ : List ℕ → β` along every strictly monotone map `Fin k → α` and `st₀` is
shuffle-compatible on `ℕ`, then `st` is shuffle-compatible on `α`. -/
theorem isShuffleCompatible_of_fin_strictMono {α : Type*} [LinearOrder α] {β : Type*}
    (st : List α → β) (st₀ : List ℕ → β)
    (hmono : ∀ ⦃k : ℕ⦄ {f : Fin k → α}, StrictMono f →
      ∀ w : List (Fin k), st (w.map f) = st₀ (w.map Fin.val))
    (hnat : IsShuffleCompatible (α := ℕ) st₀) :
    IsShuffleCompatible (α := α) st := by
  intro u u' v v' hu hu' hv hv' huv hu'v' hlenu hlenv hstu hstv; classical
  have hlift : ∀ (x y : List α), x.Nodup → y.Nodup → x.Disjoint y →
      ∃ x₀ y₀ : List ℕ, x₀.Nodup ∧ y₀.Nodup ∧ x₀.Disjoint y₀ ∧
        x₀.length = x.length ∧ y₀.length = y.length ∧ st₀ x₀ = st x ∧ st₀ y₀ = st y ∧
        ((shuffles x₀ y₀).map st₀ : Multiset β) = ((shuffles x y).map st : Multiset β) := by
    intro x y hx hy hxy
    let S : Finset α := (x ++ y).toFinset
    let φ : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
    let eα : Fin S.card → α := fun i ↦ (φ i).1
    have heα : StrictMono eα := fun _ _ h ↦ φ.strictMono h
    let xF := x.pmap (fun a ha ↦ φ.symm ⟨a, ha⟩) fun a ha ↦ mem_toFinset.mpr (mem_append_left y ha)
    let yF := y.pmap (fun a ha ↦ φ.symm ⟨a, ha⟩) fun a ha ↦ mem_toFinset.mpr (mem_append_right x ha)
    have hxF_map : xF.map eα = x := by rw [_root_.List.map_pmap]; simp [eα]
    have hyF_map : yF.map eα = y := by rw [_root_.List.map_pmap]; simp [eα]
    have hxF : xF.Nodup := Nodup.of_map eα (hxF_map ▸ hx)
    have hyF : yF.Nodup := Nodup.of_map eα (hyF_map ▸ hy)
    have hxyF : xF.Disjoint yF := fun a h1 h2 ↦
      hxy (hxF_map ▸ mem_map.mpr ⟨a, h1, rfl⟩) (hyF_map ▸ mem_map.mpr ⟨a, h2, rfl⟩)
    refine ⟨xF.map Fin.val, yF.map Fin.val, hxF.map Fin.val_injective, hyF.map Fin.val_injective,
      fun a h1 h2 ↦ ?_, by simp [xF], by simp [yF],
      by rw [← hmono heα xF, hxF_map], by rw [← hmono heα yF, hyF_map], ?_⟩
    · rcases mem_map.mp h1 with ⟨b, hb, rfl⟩; rcases mem_map.mp h2 with ⟨c, hc, hbc⟩
      exact hxyF hb (Fin.val_injective hbc.symm ▸ hc)
    · rw [← shuffles_map Fin.val xF yF, _root_.List.map_map]
      conv_rhs => rw [← hxF_map, ← hyF_map, ← shuffles_map eα xF yF, _root_.List.map_map]
      exact congrArg _ (_root_.List.map_congr_left fun w _ ↦ (hmono heα w).symm)
  rcases hlift u v hu hv huv with ⟨u₀, v₀, hu₀, hv₀, huv₀, hlu, hlv, hsu, hsv, hm1⟩
  rcases hlift u' v' hu' hv' hu'v' with ⟨u'₀, v'₀, hu'₀, hv'₀, hu'v'₀, hlu', hlv', hsu', hsv', hm2⟩
  have hnat_eq := hnat hu₀ hu'₀ hv₀ hv'₀ huv₀ hu'v'₀
    (by omega) (by omega) (by rw [hsu, hsu', hstu]) (by rw [hsv, hsv', hstv])
  rw [← hm1, ← hm2, hnat_eq]

/-- Any word statistic invariant under strictly monotone alphabet embeddings is shuffle-compatible
over all linearly ordered alphabets in `Type` whenever it is shuffle-compatible over `ℕ`. -/
theorem isShuffleCompatible_of_strictMono {β : Type*}
    (st : ∀ ⦃α : Type⦄ [LinearOrder α], List α → β)
    (hmono : ∀ ⦃α γ : Type⦄ [LinearOrder α] [LinearOrder γ] {f : α → γ},
      StrictMono f → ∀ w, st (w.map f) = st w)
    (hnat : IsShuffleCompatible (α := ℕ) (fun w ↦ st w)) :
    ∀ ⦃α : Type⦄ [LinearOrder α], IsShuffleCompatible (α := α) (fun w ↦ st w) :=
  fun _ _ ↦ isShuffleCompatible_of_fin_strictMono (fun w ↦ st w) (fun w ↦ st w)
    (fun _ _ hf w ↦ (hmono hf w).trans (hmono Fin.val_strictMono w).symm) hnat

end DescentCriterionProofs

/-! ### 5. Classical Descent Statistics, Sharpness, and Concrete Witnesses -/

section ClassicalDescentStatistics

variable {α : Type*} [LinearOrder α]

/-- `PaperLib.List.descentSet` is a descent statistic. -/
theorem descentSet_isDescentStat : IsDescentStat (α := α) descentSet :=
  fun _ _ _ _ _ hdes ↦ hdes

/-- `PaperLib.List.descentCount` is a descent statistic. -/
theorem descentCount_isDescentStat : IsDescentStat (α := α) descentCount :=
  fun _ _ _ _ _ hdes ↦ by rw [descentCount_def, descentCount_def, hdes]

/-- `PaperLib.List.majorIndex` is a descent statistic. -/
theorem majorIndex_isDescentStat : IsDescentStat (α := α) majorIndex :=
  fun _ _ _ _ _ hdes ↦ by rw [majorIndex_def, majorIndex_def, hdes]

/-- `PaperLib.List.peakSet` is a descent statistic. -/
theorem peakSet_isDescentStat : IsDescentStat (α := α) peakSet :=
  fun _ _ hu hv _ hdes ↦ peakSet_eq_of_descentSet_eq hu hv hdes

/-- `PaperLib.List.peakCount` is a descent statistic. -/
theorem peakCount_isDescentStat : IsDescentStat (α := α) peakCount :=
  fun _ _ hu hv _ hdes ↦ peakCount_eq_of_descentSet_eq hu hv hdes

/-- `PaperLib.List.extPeakCount` is a descent statistic. -/
theorem extPeakCount_isDescentStat : IsDescentStat (α := α) extPeakCount :=
  fun _ _ hu hv hlen hdes ↦ extPeakCount_eq_of_descentSet_eq hu hv hlen hdes

/-- `PaperLib.List.birunLengths` is a descent statistic. -/
theorem birunLengths_isDescentStat : IsDescentStat (α := α) birunLengths :=
  fun _ _ hu hv hlen hdes ↦ birunLengths_eq_of_descentSet_eq hu hv hlen hdes

/-- `PaperLib.List.birunCount` is a descent statistic. -/
theorem birunCount_isDescentStat : IsDescentStat (α := α) birunCount :=
  fun _ _ hu hv hlen hdes ↦ birunCount_eq_of_descentSet_eq hu hv hlen hdes

/-- `PaperLib.List.upDownRunCount` is a descent statistic. -/
theorem upDownRunCount_isDescentStat : IsDescentStat (α := α) upDownRunCount :=
  fun _ _ hu hv hlen hdes ↦ upDownRunCount_eq_of_descentSet_eq hu hv hlen hdes

/-- `PaperLib.List.chiPlus` is a descent statistic. -/
theorem chiPlus_isDescentStat : IsDescentStat (α := α) chiPlus :=
  fun _ _ _ _ _ hdes ↦ chiPlus_eq_of_descentSet_eq hdes

/-- `PaperLib.List.chiMinus` is a descent statistic. -/
theorem chiMinus_isDescentStat : IsDescentStat (α := α) chiMinus :=
  fun _ _ hu hv hlen hdes ↦ chiMinus_eq_of_descentSet_eq hu hv hlen hdes

end ClassicalDescentStatistics

section Witnesses

/- Sharpness witnesses: `birunCount` is not shuffle-compatible, equal length cannot be dropped
in `upDownRunCount` descent invariance, and `List.sum` is not a descent statistic. -/
example :
    ¬ IsShuffleCompatible (α := ℕ) birunCount ∧
      (([2, 1] : List ℕ).Nodup ∧ ([2, 1, 3] : List ℕ).Nodup ∧
        descentSet ([2, 1] : List ℕ) = descentSet ([2, 1, 3] : List ℕ) ∧
        upDownRunCount ([2, 1] : List ℕ) ≠ upDownRunCount ([2, 1, 3] : List ℕ)) ∧
      ¬ IsDescentStat (α := ℕ) (_root_.List.sum : List ℕ → ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsc
    have heq := hsc (u := ([1, 2] : List ℕ)) (u' := [2, 1]) (v := [3, 4]) (v' := [3, 4])
      (by decide) (by decide) (by decide) (by decide) (by simp [_root_.List.Disjoint])
      (by simp [_root_.List.Disjoint]) rfl rfl (by decide) rfl
    have hmem1 : (1 : ℕ) ∈ ((shuffles ([1, 2] : List ℕ) [3, 4]).map birunCount : Multiset ℕ) := by
      decide
    rw [heq] at hmem1
    exact (by decide :
      (1 : ℕ) ∉ ((shuffles ([2, 1] : List ℕ) [3, 4]).map birunCount : Multiset ℕ)) hmem1
  · refine ⟨by decide, by decide, by decide, ?_⟩
    rw [upDownRunCount_nat_eq (by decide), upDownRunCount_nat_eq (by decide)]; decide
  · intro hds
    have heq := hds (u := ([1, 2] : List ℕ)) (v := [2, 3]) (by decide) (by decide) rfl (by decide)
    exact (by decide : ([1, 2] : List ℕ).sum ≠ ([2, 3] : List ℕ).sum) heq

/- Concrete evaluation witnesses for `descentSet`/`descentCount` shuffle-compatibility,
standardization, and descent-set realization. -/
example :
    ((shuffles ([3, 1] : List ℕ) [2, 4]).map descentSet : Multiset (Finset ℕ)) =
      ((shuffles ([2, 1] : List ℕ) [3, 4]).map descentSet : Multiset (Finset ℕ)) ∧
    ((shuffles ([3, 1] : List ℕ) [2, 4]).map descentCount : Multiset ℕ) =
      ((shuffles ([2, 1] : List ℕ) [3, 4]).map descentCount : Multiset ℕ) ∧
    standardizeNat ([30, 10, 20] : List ℕ) = [3, 1, 2] ∧
    IsPermOf (permOfDescentSet 5 {1, 3}) (Finset.Icc 1 5) ∧
    descentSet (permOfDescentSet 5 {1, 3}) = {1, 3} := by
  have hdes : ((shuffles ([3, 1] : List ℕ) [2, 4]).map descentSet : Multiset (Finset ℕ)) =
      ((shuffles ([2, 1] : List ℕ) [3, 4]).map descentSet : Multiset (Finset ℕ)) :=
    descentSet_isShuffleCompatible (α := ℕ) (by decide) (by decide) (by decide) (by decide)
      (by simp [_root_.List.Disjoint]) (by simp [_root_.List.Disjoint]) rfl rfl
      (by decide) (by decide)
  exact ⟨hdes,
    descentCount_isDescentStat.isShuffleCompatible_of_descentSet_eq
      (by decide) (by decide) (by decide) (by decide) (by simp [_root_.List.Disjoint])
      (by simp [_root_.List.Disjoint]) rfl rfl hdes,
    by decide, permOfDescentSet_isPermOf 5 {1, 3}, permOfDescentSet_descentSet (by decide)⟩

end Witnesses

end PaperLib.List
