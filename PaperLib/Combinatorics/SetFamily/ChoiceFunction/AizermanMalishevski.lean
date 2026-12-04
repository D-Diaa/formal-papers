module

public import PaperLib.Combinatorics.SetFamily.ChoiceFunction.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Extension.Linear

/-!
# Respecting Linear Orders and the Aizerman–Malishevski Representation Theorem

This module develops respecting linear orders for finite choice functions and proves the
Aizerman–Malishevski representation theorem (Aizerman–Malishevski, 1981): a finite choice
operator that is contracting, path-independent (Plott), and nonempty on nonempty menus is the
pointwise union of maximal-element choice functions of finitely many linear orders that respect the
choice function, and conversely every nonempty finite union of linear-order maximal-element choice
functions is a nonempty Plott choice function.

Given a ground set `E : Finset α` and an operator `f : Finset α → Finset α`:
- `PaperLib.Finset.RespectsChoice E f r` expresses that `r : α → α → Prop` is a linear order on `α`
  whose `r`-maximum on every nonempty menu `A ⊆ E` belongs to `f A` (equivalently,
  `maximalChoice r A ⊆ f A` for all `A ⊆ E`).
- `PaperLib.Finset.exists_respectsChoice_with_max` constructs, for any nonempty Plott choice
  function `f` on `E`, any `A₀ ⊆ E`, and any chosen alternative `a₀ ∈ f A₀`, a respecting linear
  order `r` on `α` such that `a₀` is `r`-maximal in `A₀`.
- `PaperLib.Finset.exists_fin_isLinearChoice_biUnion_eq` establishes the Aizerman–Malishevski
  representation theorem via finitely many respecting linear orders indexed by `Fin ℓ` (`0 < ℓ`).
- `PaperLib.Finset.isPlottChoice_and_isNonempty_iff_exists_fin_biUnion_linear` gives the
  bidirectional characterization combining Aizerman–Malishevski with
  `PaperLib.Finset.IsPlottChoice.biUnion` and `PaperLib.Finset.IsNonemptyChoiceOp.biUnion`.
- `PaperLib.Finset.exists_topKChoice_two_fin3_biUnion_linear` exhibits an explicit representation of
  `topKChoice 2` on `Finset.univ : Finset (Fin 3)` as the union of three distinct respecting
  linear orders.

## Main definitions

- `PaperLib.Finset.RespectsChoice`: predicate for a linear order on `α` whose maxima on every
  nonempty menu `A ⊆ E` lie in `f A`.

## Main results

- `PaperLib.Finset.respectsChoice_iff_forall_maximalChoice_subset`,
  `PaperLib.Finset.RespectsChoice.pair_strictPart_of_notMem`: equivalence with
  `maximalChoice r A ⊆ f A` and revealed strict pairwise dominance.
- `PaperLib.Finset.exists_respectsChoice_with_max`, `PaperLib.Finset.exists_respectsChoice`:
  existence of respecting linear orders realizing any chosen alternative `a₀ ∈ f A₀` as the
  `r`-maximum of `A₀`.
- `PaperLib.Finset.exists_fin_isLinearChoice_biUnion_eq`,
  `PaperLib.Finset.isPlottChoice_and_isNonempty_iff_exists_fin_biUnion_linear`,
  `PaperLib.Finset.isPlottChoice_and_isNonempty_iff_exists_fin_biUnion_isLinearChoice`: the
  Aizerman–Malishevski representation theorem and bidirectional characterizations of nonempty Plott
  choice functions.
- `PaperLib.Finset.exists_topKChoice_two_fin3_biUnion_linear`: explicit representation of
  `topKChoice 2` on `Fin 3` by three distinct respecting linear orders.

## References

- M. A. Aizerman and A. V. Malishevski, *General theory of best variants choice: Some aspects*,
  IEEE Trans. Automat. Control **26** (1981), 1030–1040, `doi:10.1109/tac.1981.1102777`.
- C. R. Plott, *Path independence, rationality, and social choice*, Econometrica **41** (1973),
  1075–1091, `doi:10.2307/1914037`.
- G. Kalai, A. Rubinstein, and R. Spiegler, *Rationalizing choice functions by multiple rationales*,
  Econometrica **70** (2002), 2481–2488, `doi:10.1111/1468-0262.00382`.
- V. I. Danilov and G. A. Koshevoy, *Mathematics of Plott choice functions*, Math. Soc. Sci. **49**
  (2005), 245–272, `doi:10.1016/j.mathsocsci.2004.09.001`.
-/

public section

namespace PaperLib.Finset

open _root_.Finset

variable {α : Type*}

/-! ### Respecting Linear Orders -/

section RespectingLinearOrders

/-- A binary relation `r : α → α → Prop` *respects* a choice operator `f : Finset α → Finset α`
on a ground set `E : Finset α` if `r` is a linear order on `α` and for every nonempty menu
`A ⊆ E`, the `r`-greatest element of `A` is chosen in `f A`. -/
def RespectsChoice (E : Finset α) (f : Finset α → Finset α) (r : α → α → Prop) : Prop :=
  IsLinearOrder α r ∧
    ∀ ⦃A : Finset α⦄, A ⊆ E → A.Nonempty → ∃ m ∈ A, (∀ a ∈ A, r a m) ∧ m ∈ f A

/-- Definitional equality for `PaperLib.Finset.RespectsChoice`. -/
theorem respectsChoice_def (E : Finset α) (f : Finset α → Finset α) (r : α → α → Prop) :
    RespectsChoice E f r =
      (IsLinearOrder α r ∧
        ∀ ⦃A : Finset α⦄, A ⊆ E → A.Nonempty → ∃ m ∈ A, (∀ a ∈ A, r a m) ∧ m ∈ f A) := by
  rfl

/-- Characterization of `PaperLib.Finset.RespectsChoice`. -/
@[grind =]
theorem respectsChoice_iff {E : Finset α} {f : Finset α → Finset α} {r : α → α → Prop} :
    RespectsChoice E f r ↔
      IsLinearOrder α r ∧
        ∀ ⦃A : Finset α⦄, A ⊆ E → A.Nonempty → ∃ m ∈ A, (∀ a ∈ A, r a m) ∧ m ∈ f A := by
  rfl

/-- A relation satisfying `PaperLib.Finset.RespectsChoice E f r` is a linear order on `α`. -/
theorem RespectsChoice.isLinearOrder {E : Finset α} {f : Finset α → Finset α}
    {r : α → α → Prop} (hr : RespectsChoice E f r) : IsLinearOrder α r :=
  hr.1

/-- Any choice operator admitted by a respecting linear order is nonempty on nonempty menus of
`E`. -/
theorem RespectsChoice.isNonemptyChoiceOp {E : Finset α} {f : Finset α → Finset α}
    {r : α → α → Prop} (hr : RespectsChoice E f r) : IsNonemptyChoiceOp E f :=
  isNonemptyChoiceOp_iff.mpr fun _ hAE hA ↦
    let ⟨m, _, _, hm⟩ := hr.2 hAE hA
    ⟨m, hm⟩

/-- Monotonicity of `PaperLib.Finset.RespectsChoice` under shrinking the ground set. -/
theorem RespectsChoice.mono {E E' : Finset α} {f : Finset α → Finset α} {r : α → α → Prop}
    (hE : E' ⊆ E) (hr : RespectsChoice E f r) : RespectsChoice E' f r :=
  ⟨hr.1, fun _ hAE' hA ↦ hr.2 (hAE'.trans hE) hA⟩

/-- If `r` respects `f` on `E`, then for every `A ⊆ E`, `maximalChoice r A ⊆ f A`. -/
theorem RespectsChoice.maximalChoice_subset {E : Finset α} {f : Finset α → Finset α}
    {r : α → α → Prop} (hr : RespectsChoice E f r) {A : Finset α} (hAE : A ⊆ E) :
    maximalChoice r A ⊆ f A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [maximalChoice_empty]
    exact empty_subset _
  · have hlin : IsLinearOrder α r := hr.1
    rcases hr.2 hAE hA with ⟨m, hmA, hm_dom, hm_f⟩
    intro x hx
    rcases mem_maximalChoice_iff.mp hx with ⟨hxA, hx_max⟩
    have hxm : r x m := hm_dom x hxA
    have hmx : r m x := hx_max m hmA hxm
    have heq : x = m := hlin.antisymm x m hxm hmx
    exact heq ▸ hm_f

/-- A linear order `r` respects `f` on `E` if and only if `maximalChoice r A ⊆ f A` for all
`A ⊆ E`. -/
theorem respectsChoice_iff_forall_maximalChoice_subset {E : Finset α} {f : Finset α → Finset α}
    {r : α → α → Prop} :
    RespectsChoice E f r ↔
      IsLinearOrder α r ∧ ∀ ⦃A : Finset α⦄, A ⊆ E → maximalChoice r A ⊆ f A := by
  refine ⟨fun hr ↦ ⟨hr.1, fun _ hAE ↦ hr.maximalChoice_subset hAE⟩, fun ⟨hlin, hsub⟩ ↦ ?_⟩
  refine ⟨hlin, fun A hAE hA ↦ ?_⟩
  obtain ⟨m, ⟨hm_max, hm_dom⟩, _⟩ := existsUnique_mem_maximalChoice_of_isLinearOrder r hA
  exact ⟨m, maximalChoice_subset r A hm_max, hm_dom, hsub hAE hm_max⟩

/-- If `r` respects `f` on `E` and `a` is rejected from the pair `{a, d} ⊆ E`, then `d` is
strictly preferred to `a` under `r`. -/
theorem RespectsChoice.pair_strictPart_of_notMem [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} {r : α → α → Prop} (hr : RespectsChoice E f r) {a d : α}
    (ha : a ∈ E) (hd : d ∈ E) (hnot : a ∉ f {a, d}) : Order.StrictPart r a d := by
  have hlin : IsLinearOrder α r := hr.1
  have hsub : ({a, d} : Finset α) ⊆ E := insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hd⟩
  have hne : ({a, d} : Finset α).Nonempty := ⟨a, mem_insert_self a {d}⟩
  rcases hr.2 hsub hne with ⟨m, hm, hm_dom, hm_f⟩
  have hmd : m = d := by
    rcases mem_insert.mp hm with rfl | hmd
    · exact False.elim (hnot hm_f)
    · exact mem_singleton.mp hmd
  subst hmd
  have had : r a m := hm_dom a (mem_insert_self a {m})
  have hnda : ¬ r m a := by
    intro hda
    have heq : a = m := hlin.antisymm a m had hda
    exact hnot (heq ▸ hm_f)
  exact Order.strictPart_iff.mpr ⟨had, hnda⟩

/-- If `r` respects `f` on `E` and `a ∈ E`, then `a ∈ f {a}`. -/
theorem RespectsChoice.singleton_mem {E : Finset α} {f : Finset α → Finset α}
    {r : α → α → Prop} (hr : RespectsChoice E f r) {a : α} (ha : a ∈ E) : a ∈ f {a} := by
  rcases hr.2 (singleton_subset_iff.mpr ha) (singleton_nonempty a) with ⟨m, hm, _, hm_f⟩
  rw [mem_singleton.mp hm] at hm_f
  exact hm_f

/-- Any linear order vacuously respects any choice operator on the empty ground set. -/
theorem respectsChoice_empty_of_isLinearOrder {f : Finset α → Finset α} {r : α → α → Prop}
    (hr : IsLinearOrder α r) : RespectsChoice ∅ f r :=
  ⟨hr, fun A hAE hA ↦ by
    rw [subset_empty.mp hAE] at hA
    exact False.elim (not_nonempty_empty hA)⟩

/-- `PaperLib.Finset.RespectsChoice` depends only on the values of `f` on subsets of `E`. -/
theorem respectsChoice_congr {E : Finset α} {f g : Finset α → Finset α} {r : α → α → Prop}
    (hfg : ∀ ⦃A : Finset α⦄, A ⊆ E → f A = g A) :
    RespectsChoice E f r ↔ RespectsChoice E g r := by
  simp only [respectsChoice_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun A hAE ↦ forall_congr' fun _ ↦ ?_
  rw [hfg hAE]

/-- Every linear order `r` respects its own `maximalChoice r` operator on any ground set `E`. -/
theorem respectsChoice_maximalChoice_self (E : Finset α) {r : α → α → Prop}
    (hr : IsLinearOrder α r) : RespectsChoice E (maximalChoice r) r :=
  respectsChoice_iff_forall_maximalChoice_subset.mpr ⟨hr, fun _ _ ↦ Subset.rfl⟩

end RespectingLinearOrders

/-! ### Existence of Respecting Linear Orders -/

section RespectingExtension

private theorem exists_choiceChain [DecidableEq α] {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) (hf_ne : IsNonemptyChoiceOp E f) {A₀ : Finset α} (hA₀ : A₀ ⊆ E)
    {a₀ : α} (ha₀ : a₀ ∈ f A₀) :
    ∀ n : ℕ, ∀ R : Finset α, R.card = n → R ⊆ E → (a₀ ∈ R → A₀ ⊆ R) →
      ∃ L : List α, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ R) ∧
        (∀ ⦃A : Finset α⦄, A ⊆ R → A.Nonempty →
          ∃ m ∈ A, m ∈ f A ∧ ∀ a ∈ A, L.idxOf m ≤ L.idxOf a) ∧
        (a₀ ∈ R → ∀ x ∈ A₀, L.idxOf a₀ ≤ L.idxOf x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hcard hRE hA₀R
    cases n with
    | zero =>
      have hR : R = ∅ := card_eq_zero.mp hcard
      subst hR
      refine ⟨[], List.nodup_nil, fun x ↦ by simp, fun A hA hAne ↦ ?_, fun haR ↦ ?_⟩
      · rw [subset_empty.mp hA] at hAne
        exact False.elim (not_nonempty_empty hAne)
      · exact False.elim (notMem_empty a₀ haR)
    | succ k =>
      have ha₀A₀ : a₀ ∈ A₀ := hf.apply_subset hA₀ ha₀
      by_cases haR : a₀ ∈ R
      · have hA₀R' : A₀ ⊆ R := hA₀R haR
        by_cases hex : ∃ x ∈ f R, x ∉ A₀
        · rcases hex with ⟨x, hxfR, hxA₀⟩
          have hxR : x ∈ R := hf.apply_subset hRE hxfR
          have hcard' : (R.erase x).card = k := by
            have hcard_er := card_erase_add_one hxR
            omega
          have hA₀R_erase : a₀ ∈ R.erase x → A₀ ⊆ R.erase x :=
            fun _ y hy ↦ mem_erase.mpr ⟨fun hyx ↦ hxA₀ (hyx ▸ hy), hA₀R' hy⟩
          rcases ih k (Nat.lt_succ_self k) (R.erase x) hcard'
              ((erase_subset x R).trans hRE) hA₀R_erase with
            ⟨L', hL'_nd, hL'_mem, hL'_ch, hL'_max⟩
          refine ⟨x :: L', List.nodup_cons.mpr ⟨fun hxL ↦ ?_, hL'_nd⟩, fun z ↦ ?_,
            fun A hAR hAne ↦ ?_, fun _ y hy ↦ ?_⟩
          · exact notMem_erase x R ((hL'_mem x).mp hxL)
          · rw [List.mem_cons, hL'_mem z, mem_erase]
            exact ⟨fun h ↦ h.elim (fun hzx ↦ hzx ▸ hxR) And.right,
              fun hz ↦ by_cases (fun hzx : z = x ↦ Or.inl hzx) fun hzx ↦ Or.inr ⟨hzx, hz⟩⟩
          · by_cases hxA : x ∈ A
            · refine ⟨x, hxA, hf.isHereditaryOp.mem_of_subset hRE hAR hxfR hxA, fun a _ ↦ ?_⟩
              simp [List.idxOf_cons_self]
            · have hAR' : A ⊆ R.erase x :=
                fun y hy ↦ mem_erase.mpr ⟨fun hyx ↦ hxA (hyx ▸ hy), hAR hy⟩
              rcases hL'_ch hAR' hAne with ⟨m, hmA, hmfA, hm_idx⟩
              refine ⟨m, hmA, hmfA, fun a haA ↦ ?_⟩
              have hmx : m ≠ x := fun h ↦ hxA (h ▸ hmA)
              have hax : a ≠ x := fun h ↦ hxA (h ▸ haA)
              simp only [List.idxOf_cons, beq_iff_eq, hmx.symm, hax.symm, ↓reduceIte]
              exact Nat.succ_le_succ (hm_idx a haA)
          · have ha₀x : a₀ ≠ x := fun h ↦ hxA₀ (h ▸ ha₀A₀)
            have hyx : y ≠ x := fun h ↦ hxA₀ (h ▸ hy)
            have ha₀_er : a₀ ∈ R.erase x := mem_erase.mpr ⟨ha₀x, haR⟩
            simp only [List.idxOf_cons, beq_iff_eq, ha₀x.symm, hyx.symm, ↓reduceIte]
            exact Nat.succ_le_succ (hL'_max ha₀_er y hy)
        · have hfR_sub : f R ⊆ A₀ := by
            intro x hxfR
            by_contra hxA₀
            exact hex ⟨x, hxfR, hxA₀⟩
          have hfR_eq : f R = f A₀ := hf.outcast hRE hfR_sub hA₀R'
          have ha₀fR : a₀ ∈ f R := hfR_eq ▸ ha₀
          have hcard' : (R.erase a₀).card = k := by
            have hcard_er := card_erase_add_one haR
            omega
          have hA₀R_erase : a₀ ∈ R.erase a₀ → A₀ ⊆ R.erase a₀ :=
            fun ha_er ↦ False.elim ((notMem_erase a₀ R) ha_er)
          rcases ih k (Nat.lt_succ_self k) (R.erase a₀) hcard'
              ((erase_subset a₀ R).trans hRE) hA₀R_erase with
            ⟨L', hL'_nd, hL'_mem, hL'_ch, _⟩
          refine ⟨a₀ :: L', List.nodup_cons.mpr ⟨fun haL ↦ ?_, hL'_nd⟩, fun z ↦ ?_,
            fun A hAR hAne ↦ ?_, fun _ y _ ↦ ?_⟩
          · exact notMem_erase a₀ R ((hL'_mem a₀).mp haL)
          · rw [List.mem_cons, hL'_mem z, mem_erase]
            exact ⟨fun h ↦ h.elim (fun hza ↦ hza ▸ haR) And.right,
              fun hz ↦ by_cases (fun hza : z = a₀ ↦ Or.inl hza) fun hza ↦ Or.inr ⟨hza, hz⟩⟩
          · by_cases haA : a₀ ∈ A
            · refine ⟨a₀, haA, hf.isHereditaryOp.mem_of_subset hRE hAR ha₀fR haA, fun a _ ↦ ?_⟩
              simp [List.idxOf_cons_self]
            · have hAR' : A ⊆ R.erase a₀ :=
                fun y hy ↦ mem_erase.mpr ⟨fun hya ↦ haA (hya ▸ hy), hAR hy⟩
              rcases hL'_ch hAR' hAne with ⟨m, hmA, hmfA, hm_idx⟩
              refine ⟨m, hmA, hmfA, fun a haA' ↦ ?_⟩
              have hma : m ≠ a₀ := fun h ↦ haA (h ▸ hmA)
              have haa : a ≠ a₀ := fun h ↦ haA (h ▸ haA')
              simp only [List.idxOf_cons, beq_iff_eq, hma.symm, haa.symm, ↓reduceIte]
              exact Nat.succ_le_succ (hm_idx a haA')
          · simp [List.idxOf_cons_self]
      · have hR_ne : R.Nonempty := card_pos.mp (hcard ▸ Nat.succ_pos k)
        rcases hf_ne.apply_nonempty hRE hR_ne with ⟨x, hxfR⟩
        have hxR : x ∈ R := hf.apply_subset hRE hxfR
        have hcard' : (R.erase x).card = k := by
          have hcard_er := card_erase_add_one hxR
          omega
        have hA₀R_erase : a₀ ∈ R.erase x → A₀ ⊆ R.erase x :=
          fun ha_er ↦ False.elim (haR (erase_subset _ _ ha_er))
        rcases ih k (Nat.lt_succ_self k) (R.erase x) hcard'
            ((erase_subset x R).trans hRE) hA₀R_erase with
          ⟨L', hL'_nd, hL'_mem, hL'_ch, _⟩
        refine ⟨x :: L', List.nodup_cons.mpr ⟨fun hxL ↦ ?_, hL'_nd⟩, fun z ↦ ?_,
          fun A hAR hAne ↦ ?_, fun ha_in ↦ False.elim (haR ha_in)⟩
        · exact notMem_erase x R ((hL'_mem x).mp hxL)
        · rw [List.mem_cons, hL'_mem z, mem_erase]
          exact ⟨fun h ↦ h.elim (fun hzx ↦ hzx ▸ hxR) And.right,
            fun hz ↦ by_cases (fun hzx : z = x ↦ Or.inl hzx) fun hzx ↦ Or.inr ⟨hzx, hz⟩⟩
        · by_cases hxA : x ∈ A
          · refine ⟨x, hxA, hf.isHereditaryOp.mem_of_subset hRE hAR hxfR hxA, fun a _ ↦ ?_⟩
            simp [List.idxOf_cons_self]
          · have hAR' : A ⊆ R.erase x := fun y hy ↦ mem_erase.mpr ⟨fun hyx ↦ hxA (hyx ▸ hy), hAR hy⟩
            rcases hL'_ch hAR' hAne with ⟨m, hmA, hmfA, hm_idx⟩
            refine ⟨m, hmA, hmfA, fun a haA ↦ ?_⟩
            have hmx : m ≠ x := fun h ↦ hxA (h ▸ hmA)
            have hax : a ≠ x := fun h ↦ hxA (h ▸ haA)
            simp only [List.idxOf_cons, beq_iff_eq, hmx.symm, hax.symm, ↓reduceIte]
            exact Nat.succ_le_succ (hm_idx a haA)

/-- Given a nonempty Plott choice function `f` on `E`, a menu `A₀ ⊆ E`, and a chosen element
`a₀ ∈ f A₀`, there exists a linear order `r` on `α` that respects `f` on `E` and places `a₀` at the
maximum of `A₀`. -/
theorem exists_respectsChoice_with_max [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) (hf_ne : IsNonemptyChoiceOp E f)
    {A₀ : Finset α} (hA₀ : A₀ ⊆ E) {a₀ : α} (ha₀ : a₀ ∈ f A₀) :
    ∃ r : α → α → Prop, RespectsChoice E f r ∧ ∀ x ∈ A₀, r x a₀ := by
  classical
  have ha₀E : a₀ ∈ E := hf.subset_ground hA₀ ha₀
  rcases exists_choiceChain hf hf_ne hA₀ ha₀ E.card E rfl Subset.rfl (fun _ ↦ hA₀) with
    ⟨L, _, hL_mem, hL_ch, hL_max⟩
  have hpo : IsPartialOrder α (· = ·) :=
    { refl := Eq.refl
      trans := fun _ _ _ ↦ Eq.trans
      antisymm := fun _ _ h _ ↦ h }
  obtain ⟨r₀, hr₀, _⟩ := extend_partialOrder (· = · : α → α → Prop)
  let r : α → α → Prop := fun x y ↦
    if x ∈ E then
      if y ∈ E then L.idxOf y ≤ L.idxOf x else False
    else
      if y ∈ E then True else r₀ x y
  have hlin : IsLinearOrder α r :=
    { refl := fun x ↦ by
        by_cases hx : x ∈ E <;> simp only [r, hx, ite_true, ite_false]
        · exact le_rfl
        · exact hr₀.refl x
      trans := fun x y z hxy hyz ↦ by
        by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> by_cases hz : z ∈ E <;>
          simp only [r, hx, hy, hz, ite_true, ite_false] at hxy hyz ⊢
        · exact hyz.trans hxy
        · exact hr₀.trans x y z hxy hyz
      antisymm := fun x y hxy hyx ↦ by
        by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;>
          simp only [r, hx, hy, ite_true, ite_false] at hxy hyx
        · have heq_idx : L.idxOf x = L.idxOf y := le_antisymm hyx hxy
          have hxL : x ∈ L := (hL_mem x).mpr hx
          have hyL : y ∈ L := (hL_mem y).mpr hy
          have hx_lt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hxL
          have hy_lt : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hyL
          calc
            x = L[L.idxOf x] := (List.getElem_idxOf hx_lt).symm
            _ = L[L.idxOf y] := by simp [heq_idx]
            _ = y := List.getElem_idxOf hy_lt
        · exact hr₀.antisymm x y hxy hyx
      total := fun x y ↦ by
        by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;>
          simp only [r, hx, hy, ite_true, ite_false]
        · exact le_total _ _
        · exact Or.inr trivial
        · exact Or.inl trivial
        · exact hr₀.total x y }
  refine ⟨r, ⟨hlin, fun A hAE hAne ↦ ?_⟩, fun x hxA₀ ↦ ?_⟩
  · rcases hL_ch hAE hAne with ⟨m, hmA, hmfA, hm_idx⟩
    refine ⟨m, hmA, fun a haA ↦ ?_, hmfA⟩
    simp only [r, hAE haA, hAE hmA, ite_true]
    exact hm_idx a haA
  · simp only [r, hA₀ hxA₀, ha₀E, ite_true]
    exact hL_max ha₀E x hxA₀

/-- Every nonempty Plott choice function `f` on `E` admits at least one respecting linear order on
`α`. -/
theorem exists_respectsChoice [DecidableEq α] {E : Finset α} {f : Finset α → Finset α}
    (hf : IsPlottChoice E f) (hf_ne : IsNonemptyChoiceOp E f) :
    ∃ r : α → α → Prop, RespectsChoice E f r := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have hpo : IsPartialOrder α (· = ·) :=
      { refl := Eq.refl
        trans := fun _ _ _ ↦ Eq.trans
        antisymm := fun _ _ h _ ↦ h }
    obtain ⟨r, hr, _⟩ := extend_partialOrder (· = · : α → α → Prop)
    exact ⟨r, respectsChoice_empty_of_isLinearOrder hr⟩
  · rcases hf_ne.apply_nonempty Subset.rfl hE with ⟨a₀, ha₀⟩
    rcases exists_respectsChoice_with_max hf hf_ne Subset.rfl ha₀ with ⟨r, hr, _⟩
    exact ⟨r, hr⟩

end RespectingExtension

/-! ### The Aizerman–Malishevski Representation Theorem -/

section AizermanMalishevski

/-- Congruence of `PaperLib.Finset.IsPlottChoice` under pointwise agreement on subsets of `E`. -/
theorem IsPlottChoice.congr [DecidableEq α] {E : Finset α} {f g : Finset α → Finset α}
    (hg : IsPlottChoice E g) (hfg : ∀ ⦃A : Finset α⦄, A ⊆ E → f A = g A) :
    IsPlottChoice E f := by
  refine isPlottChoice_iff.mpr ⟨fun X hXE ↦ ?_, fun A B hAE hBE ↦ ?_⟩
  · rw [hfg hXE]
    exact hg.apply_subset hXE
  · have hfA_sub : f A ⊆ E := by
      rw [hfg hAE]
      exact hg.subset_ground hAE
    rw [hfg (union_subset hAE hBE), hfg (union_subset hfA_sub hBE), hfg hAE]
    exact hg.union_apply_left hAE hBE

/-- Congruence of `PaperLib.Finset.IsNonemptyChoiceOp` under pointwise agreement on subsets of
`E`. -/
theorem IsNonemptyChoiceOp.congr {E : Finset α} {f g : Finset α → Finset α}
    (hg : IsNonemptyChoiceOp E g) (hfg : ∀ ⦃A : Finset α⦄, A ⊆ E → f A = g A) :
    IsNonemptyChoiceOp E f :=
  isNonemptyChoiceOp_iff.mpr fun _ hAE hA ↦ by
    rw [hfg hAE]
    exact hg.apply_nonempty hAE hA

/-- **Aizerman–Malishevski Representation Theorem**: every nonempty Plott choice function `f` on
a finite ground set `E` can be expressed on subsets `A ⊆ E` as the pointwise union of
maximal-element choice functions of finitely many linear orders `r k` (`k : Fin ℓ`, `0 < ℓ`), each
of which respects `f` on `E`. -/
theorem exists_fin_isLinearChoice_biUnion_eq [DecidableEq α] {E : Finset α}
    {f : Finset α → Finset α} (hf : IsPlottChoice E f) (hf_ne : IsNonemptyChoiceOp E f) :
    ∃ (ℓ : ℕ) (r : Fin ℓ → α → α → Prop),
      0 < ℓ ∧ (∀ k, IsLinearOrder α (r k)) ∧ (∀ k, RespectsChoice E f (r k)) ∧
        ∀ ⦃A : Finset α⦄, A ⊆ E →
          f A = biUnionChoice Finset.univ (fun k ↦ maximalChoice (r k)) A := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have hpo : IsPartialOrder α (· = ·) :=
      { refl := Eq.refl
        trans := fun _ _ _ ↦ Eq.trans
        antisymm := fun _ _ h _ ↦ h }
    obtain ⟨r₀, hr₀, _⟩ := extend_partialOrder (· = · : α → α → Prop)
    refine ⟨1, fun _ ↦ r₀, Nat.one_pos, fun _ ↦ hr₀,
      fun _ ↦ respectsChoice_empty_of_isLinearOrder hr₀, fun A hA ↦ ?_⟩
    rw [subset_empty.mp hA, hf.apply_empty, biUnionChoice_apply]
    simp [maximalChoice_empty]
  · let P : Finset (Finset α × α) := (E.powerset ×ˢ E).filter (fun p ↦ p.2 ∈ f p.1)
    have hP_mem : ∀ p : Finset α × α, p ∈ P ↔ p.1 ⊆ E ∧ p.2 ∈ f p.1 := by
      intro p
      simp only [P, mem_filter, mem_product, mem_powerset]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hf.subset_ground h1 h3⟩, h3⟩⟩
    rcases hf_ne.apply_nonempty Subset.rfl hE with ⟨a₀, ha₀⟩
    have hP_ne : P.Nonempty := ⟨(E, a₀), (hP_mem (E, a₀)).mpr ⟨Subset.rfl, ha₀⟩⟩
    have hP_pos : 0 < P.card := card_pos.mpr hP_ne
    let e : P ≃ Fin P.card := P.equivFin
    have h_ex : ∀ p : P, ∃ r : α → α → Prop, RespectsChoice E f r ∧ ∀ x ∈ p.1.1, r x p.1.2 := by
      intro p
      obtain ⟨hp1, hp2⟩ := (hP_mem p.1).mp p.2
      exact exists_respectsChoice_with_max hf hf_ne hp1 hp2
    let R_P : P → α → α → Prop := fun p ↦ Classical.choose (h_ex p)
    have hR_P : ∀ p : P, RespectsChoice E f (R_P p) ∧ ∀ x ∈ p.1.1, R_P p x p.1.2 :=
      fun p ↦ Classical.choose_spec (h_ex p)
    let r : Fin P.card → α → α → Prop := fun k ↦ R_P (e.symm k)
    refine ⟨P.card, r, hP_pos, fun k ↦ (hR_P (e.symm k)).1.isLinearOrder,
      fun k ↦ (hR_P (e.symm k)).1, fun A hAE ↦ ?_⟩
    refine Subset.antisymm ?_ ?_
    · intro a ha
      have haP : (A, a) ∈ P := (hP_mem (A, a)).mpr ⟨hAE, ha⟩
      let k : Fin P.card := e ⟨(A, a), haP⟩
      have h_resp : RespectsChoice E f (r k) := (hR_P (e.symm k)).1
      have h_max : ∀ x ∈ A, r k x a := by
        have hspec := (hR_P ⟨(A, a), haP⟩).2
        simpa [r, k, Equiv.symm_apply_apply] using hspec
      have haA : a ∈ A := hf.apply_subset hAE ha
      have hlin : IsLinearOrder α (r k) := h_resp.isLinearOrder
      have hpref : Order.IsPreferenceRel (r k) := Order.IsPreferenceRel.of_stdTotal_of_isTrans (r k)
      have ha_max : a ∈ maximalChoice (r k) A :=
        (mem_maximalChoice_iff_of_isPreferenceRel hpref).mpr ⟨haA, h_max⟩
      rw [biUnionChoice_apply]
      exact mem_biUnion.mpr ⟨k, mem_univ k, ha_max⟩
    · rw [biUnionChoice_apply]
      exact biUnion_subset.mpr fun k _ ↦ (hR_P (e.symm k)).1.maximalChoice_subset hAE

/-- Any finite nonempty indexed union of `maximalChoice` operators of linear orders is a nonempty
Plott choice function on `E`. -/
theorem isPlottChoice_and_isNonempty_biUnion_maximalChoice [DecidableEq α] (E : Finset α)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {r : Fin ℓ → α → α → Prop} (hr : ∀ k, IsLinearOrder α (r k)) :
    IsPlottChoice E (biUnionChoice Finset.univ (fun k ↦ maximalChoice (r k))) ∧
      IsNonemptyChoiceOp E (biUnionChoice Finset.univ (fun k ↦ maximalChoice (r k))) := by
  have hlin : ∀ k, IsLinearChoice E (maximalChoice (r k)) :=
    fun k ↦ isLinearChoice_iff.mpr ⟨r k, hr k, fun _ _ ↦ rfl⟩
  have huniv : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, mem_univ _⟩
  exact ⟨IsPlottChoice.biUnion fun k _ ↦ (hlin k).isPlottChoice,
    IsNonemptyChoiceOp.biUnion huniv fun k _ ↦ (hlin k).isNonemptyChoiceOp⟩

/-- **Aizerman–Malishevski Bidirectional Characterization**: an operator `f : Finset α → Finset α`
is a nonempty Plott choice function on `E` if and only if on subsets of `E` it agrees with a
nonempty finite union of maximal-element choice functions of linear orders on `α`. -/
theorem isPlottChoice_and_isNonempty_iff_exists_fin_biUnion_linear [DecidableEq α]
    {E : Finset α} {f : Finset α → Finset α} :
    IsPlottChoice E f ∧ IsNonemptyChoiceOp E f ↔
      ∃ (ℓ : ℕ) (r : Fin ℓ → α → α → Prop),
        0 < ℓ ∧ (∀ k, IsLinearOrder α (r k)) ∧
          ∀ ⦃A : Finset α⦄, A ⊆ E →
            f A = biUnionChoice Finset.univ (fun k ↦ maximalChoice (r k)) A := by
  refine ⟨fun ⟨hf, hf_ne⟩ ↦ ?_, fun ⟨ℓ, r, hℓ, hr, hfeq⟩ ↦ ?_⟩
  · rcases exists_fin_isLinearChoice_biUnion_eq hf hf_ne with ⟨ℓ, r, hℓ, hr, _, hfeq⟩
    exact ⟨ℓ, r, hℓ, hr, hfeq⟩
  · obtain ⟨hp, hne⟩ := isPlottChoice_and_isNonempty_biUnion_maximalChoice E hℓ hr
    exact ⟨hp.congr hfeq, hne.congr hfeq⟩

/-- Equivalent bidirectional formulation of the Aizerman–Malishevski theorem in terms of
`PaperLib.Finset.IsLinearChoice`. -/
theorem isPlottChoice_and_isNonempty_iff_exists_fin_biUnion_isLinearChoice [DecidableEq α]
    {E : Finset α} {f : Finset α → Finset α} :
    IsPlottChoice E f ∧ IsNonemptyChoiceOp E f ↔
      ∃ (ℓ : ℕ) (F : Fin ℓ → Finset α → Finset α),
        0 < ℓ ∧ (∀ k, IsLinearChoice E (F k)) ∧
          ∀ ⦃A : Finset α⦄, A ⊆ E → f A = biUnionChoice Finset.univ F A := by
  refine ⟨fun ⟨hf, hf_ne⟩ ↦ ?_, fun ⟨ℓ, F, hℓ, hF, hfeq⟩ ↦ ?_⟩
  · rcases exists_fin_isLinearChoice_biUnion_eq hf hf_ne with ⟨ℓ, r, hℓ, hr, _, hfeq⟩
    refine ⟨ℓ, fun k ↦ maximalChoice (r k), hℓ, fun k ↦ ?_, hfeq⟩
    exact isLinearChoice_iff.mpr ⟨r k, hr k, fun _ _ ↦ rfl⟩
  · have huniv : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, mem_univ _⟩
    have hp : IsPlottChoice E (biUnionChoice Finset.univ F) :=
      IsPlottChoice.biUnion fun k _ ↦ (hF k).isPlottChoice
    have hne : IsNonemptyChoiceOp E (biUnionChoice Finset.univ F) :=
      IsNonemptyChoiceOp.biUnion huniv fun k _ ↦ (hF k).isNonemptyChoiceOp
    exact ⟨hp.congr hfeq, hne.congr hfeq⟩

end AizermanMalishevski

/-! ### Concrete Witness on `Fin 3` -/

section ConcreteWitnesses

private def topKTwoRank : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 2
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, 2 => 0
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 2

private lemma topKTwoRank_injective (k : Fin 3) : Function.Injective (topKTwoRank k) := by
  intro x y hxy
  fin_cases k <;> fin_cases x <;> fin_cases y <;> simp_all [topKTwoRank]

private def topKTwoOrder (k : Fin 3) (x y : Fin 3) : Prop :=
  topKTwoRank k x ≤ topKTwoRank k y

private lemma isLinearOrder_topKTwoOrder (k : Fin 3) : IsLinearOrder (Fin 3) (topKTwoOrder k) :=
  { refl := fun _ ↦ le_rfl
    trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
    antisymm := fun _ _ hxy hyx ↦ topKTwoRank_injective k (le_antisymm hxy hyx)
    total := fun x y ↦ le_total (topKTwoRank k x) (topKTwoRank k y) }

private lemma topKTwoOrder_injective : Function.Injective topKTwoOrder := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · have h := congrFun (congrFun hij 1) 0
    simp [topKTwoOrder, topKTwoRank] at h
  · have h := congrFun (congrFun hij 1) 0
    simp [topKTwoOrder, topKTwoRank] at h
  · have h := congrFun (congrFun hij 1) 0
    simp [topKTwoOrder, topKTwoRank] at h
  · rfl
  · have h := congrFun (congrFun hij 2) 0
    simp [topKTwoOrder, topKTwoRank] at h
  · have h := congrFun (congrFun hij 1) 0
    simp [topKTwoOrder, topKTwoRank] at h
  · have h := congrFun (congrFun hij 2) 0
    simp [topKTwoOrder, topKTwoRank] at h
  · rfl

private lemma maximalChoice_topKTwoOrder_subset (k : Fin 3) (A : Finset (Fin 3)) :
    maximalChoice (topKTwoOrder k) A ⊆ topKChoice 2 A := by
  intro a ha
  rcases mem_maximalChoice_iff.mp ha with ⟨haA, ha_max⟩
  refine mem_topKChoice_iff.mpr ⟨haA, ?_⟩
  fin_cases a <;> dsimp
  · have hnot_both : ¬ ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) := by
      rintro ⟨h1A, h2A⟩
      fin_cases k
      · have h02 : topKTwoOrder 0 0 2 := by simp [topKTwoOrder, topKTwoRank]
        have h20 : topKTwoOrder 0 2 0 := ha_max 2 h2A h02
        simp [topKTwoOrder, topKTwoRank] at h20
      · have h01 : topKTwoOrder 1 0 1 := by simp [topKTwoOrder, topKTwoRank]
        have h10 : topKTwoOrder 1 1 0 := ha_max 1 h1A h01
        simp [topKTwoOrder, topKTwoRank] at h10
      · have h02 : topKTwoOrder 2 0 2 := by simp [topKTwoOrder, topKTwoRank]
        have h20 : topKTwoOrder 2 2 0 := ha_max 2 h2A h02
        simp [topKTwoOrder, topKTwoRank] at h20
    have hcard_le : (A.filter (fun x : Fin 3 ↦ (0 : Fin 3) < x)).card ≤ 1 := by
      by_cases h1A : (1 : Fin 3) ∈ A
      · have h2A : (2 : Fin 3) ∉ A := fun h2 ↦ hnot_both ⟨h1A, h2⟩
        have hsub : A.filter (fun x : Fin 3 ↦ (0 : Fin 3) < x) ⊆ ({1} : Finset (Fin 3)) := by
          intro x hx
          rcases mem_filter.mp hx with ⟨hxA, hx0⟩
          fin_cases x <;> dsimp at hx0 ⊢
          · exact False.elim (lt_irrefl _ hx0)
          · exact mem_singleton_self 1
          · exact False.elim (h2A hxA)
        exact (card_le_card hsub).trans (by simp)
      · have hsub : A.filter (fun x : Fin 3 ↦ (0 : Fin 3) < x) ⊆ ({2} : Finset (Fin 3)) := by
          intro x hx
          rcases mem_filter.mp hx with ⟨hxA, hx0⟩
          fin_cases x <;> dsimp at hx0 ⊢
          · exact False.elim (lt_irrefl _ hx0)
          · exact False.elim (h1A hxA)
          · exact mem_singleton_self 2
        exact (card_le_card hsub).trans (by simp)
    exact lt_of_le_of_lt hcard_le (by decide)
  · have hsub : A.filter (fun x : Fin 3 ↦ (1 : Fin 3) < x) ⊆ ({2} : Finset (Fin 3)) := by
      intro x hx
      rcases mem_filter.mp hx with ⟨_, hx1⟩
      fin_cases x <;> dsimp at hx1 ⊢
      · exact False.elim (by revert hx1; decide)
      · exact False.elim (by revert hx1; decide)
      · exact mem_singleton_self 2
    exact lt_of_le_of_lt (card_le_card hsub) (by decide)
  · have hempty : A.filter (fun x : Fin 3 ↦ (2 : Fin 3) < x) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hx2 : (2 : Fin 3) < x := (mem_filter.mp hx).2
      fin_cases x <;> dsimp at hx2 <;> exact absurd hx2 (by decide)
    rw [hempty, card_empty]
    decide

private lemma topKChoice_two_eq_biUnion_topKTwoOrder (A : Finset (Fin 3)) :
    topKChoice 2 A = biUnionChoice Finset.univ (fun k ↦ maximalChoice (topKTwoOrder k)) A := by
  refine Subset.antisymm ?_ ?_
  · intro a ha
    rcases mem_topKChoice_iff.mp ha with ⟨haA, ha_card⟩
    rw [biUnionChoice_apply]
    fin_cases a <;> dsimp at haA ha_card ⊢
    · have hnot_both : ¬ ((1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A) := by
        rintro ⟨h1A, h2A⟩
        have hsub : ({1, 2} : Finset (Fin 3)) ⊆ A.filter (fun x : Fin 3 ↦ (0 : Fin 3) < x) := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_filter.mpr ⟨h1A, by decide⟩
          · rw [mem_singleton.mp hx']
            exact mem_filter.mpr ⟨h2A, by decide⟩
        have h2 : 2 ≤ (A.filter (fun x : Fin 3 ↦ (0 : Fin 3) < x)).card :=
          (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (card_le_card hsub)
        exact absurd ha_card (not_lt_of_ge h2)
      by_cases h2A : (2 : Fin 3) ∈ A
      · have h1A : (1 : Fin 3) ∉ A := fun h1 ↦ hnot_both ⟨h1, h2A⟩
        refine mem_biUnion.mpr ⟨1, mem_univ 1, mem_maximalChoice_iff.mpr ⟨haA, fun b hb _ ↦ ?_⟩⟩
        fin_cases b <;> dsimp
        · simp [topKTwoOrder, topKTwoRank]
        · exact False.elim (h1A hb)
        · simp [topKTwoOrder, topKTwoRank]
      · refine mem_biUnion.mpr ⟨0, mem_univ 0, mem_maximalChoice_iff.mpr ⟨haA, fun b hb _ ↦ ?_⟩⟩
        fin_cases b <;> dsimp
        · simp [topKTwoOrder, topKTwoRank]
        · simp [topKTwoOrder, topKTwoRank]
        · exact False.elim (h2A hb)
    · refine mem_biUnion.mpr ⟨1, mem_univ 1, mem_maximalChoice_iff.mpr ⟨haA, fun b _ _ ↦ ?_⟩⟩
      fin_cases b <;> simp [topKTwoOrder, topKTwoRank]
    · refine mem_biUnion.mpr ⟨0, mem_univ 0, mem_maximalChoice_iff.mpr ⟨haA, fun b _ _ ↦ ?_⟩⟩
      fin_cases b <;> simp [topKTwoOrder, topKTwoRank]
  · rw [biUnionChoice_apply]
    exact biUnion_subset.mpr fun k _ ↦ maximalChoice_topKTwoOrder_subset k A

/-- On `Fin 3`, the nonempty Plott choice function `topKChoice 2` (which is not weak-order
rationalizable) admits an explicit Aizerman–Malishevski representation as the union of
maximal-element choice functions of three distinct linear orders, each respecting `topKChoice 2` on
`Finset.univ`. -/
theorem exists_topKChoice_two_fin3_biUnion_linear :
    ∃ r : Fin 3 → Fin 3 → Fin 3 → Prop,
      Function.Injective r ∧
      (∀ k, IsLinearOrder (Fin 3) (r k)) ∧
      (∀ k, RespectsChoice (Finset.univ : Finset (Fin 3)) (topKChoice 2) (r k)) ∧
      ∀ A : Finset (Fin 3),
        topKChoice 2 A = biUnionChoice Finset.univ (fun k ↦ maximalChoice (r k)) A :=
  ⟨topKTwoOrder, topKTwoOrder_injective, isLinearOrder_topKTwoOrder, fun k ↦
    respectsChoice_iff_forall_maximalChoice_subset.mpr
      ⟨isLinearOrder_topKTwoOrder k, fun A _ ↦ maximalChoice_topKTwoOrder_subset k A⟩,
    topKChoice_two_eq_biUnion_topKTwoOrder⟩

end ConcreteWitnesses

end PaperLib.Finset
