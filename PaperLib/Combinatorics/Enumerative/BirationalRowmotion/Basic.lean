module

public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.WithBotTop

import Mathlib.Data.Fintype.WithTopBot
import PaperLib.Order.Extension.LinearExtensionTransitivity

/-!
# Noncommutative Birational Rowmotion Foundations

This module develops the foundational definitions and basic properties of noncommutative birational
rowmotion over an associative unital semiring or ring $\mathbb{K}$ (following Grinberg and Roby
(2023), *Birational rowmotion on a rectangle over a noncommutative ring*), proved under standard
Lean axioms:

1. List-based linear extensions of finite posets
   (`PaperLib.Combinatorics.BirationalRowmotion.IsLinExtList`,
   `PaperLib.Combinatorics.BirationalRowmotion.LinExtAdj`), bridging to `Equiv.IsLinearExtension`
   and `Order.linExtAdjacent_transitive` from
   `PaperLib.Order.Extension.LinearExtensionTransitivity`.
2. The extended poset `WithBotTop P` ($\widehat{P} = \{0\} \oplus P \oplus \{1\}$), covering
   characterizations, `PaperLib.Combinatorics.BirationalRowmotion.lowerCovers` /
   `PaperLib.Combinatorics.BirationalRowmotion.upperCovers`, and `OrderIso` equivariance via
   `PaperLib.Combinatorics.BirationalRowmotion.withBotTopOrderIso`.
3. Partial inverses (`PaperLib.Combinatorics.BirationalRowmotion.invOfIsUnit`,
   `PaperLib.Combinatorics.BirationalRowmotion.invOpt`) in monoids, semirings, and rings,
   including product, list-product, and harmonic-sum identities.
4. Kleisli composition (`PaperLib.Combinatorics.BirationalRowmotion.pcomp`,
   `PaperLib.Combinatorics.BirationalRowmotion.pcompList`) and iteration
   (`PaperLib.Combinatorics.BirationalRowmotion.piterate`) of partial maps.
5. Noncommutative order toggles (`PaperLib.Combinatorics.BirationalRowmotion.toggleVal`,
   `PaperLib.Combinatorics.BirationalRowmotion.toggle`), locality/commutativity, and `OrderIso`
   transport.
6. Noncommutative birational rowmotion (`PaperLib.Combinatorics.BirationalRowmotion.rowmotionList`,
   `PaperLib.Combinatorics.BirationalRowmotion.rowmotion`), well-definedness, implicit formula,
   boundary invariance, invertibility criteria, and `OrderIso` transport.

## Main definitions

- `PaperLib.Combinatorics.BirationalRowmotion.IsLinExtList`,
  `PaperLib.Combinatorics.BirationalRowmotion.LinExtAdj`: list-based linear extensions and the
  adjacent incomparable swap relation.
- `PaperLib.Combinatorics.BirationalRowmotion.lowerCovers`,
  `PaperLib.Combinatorics.BirationalRowmotion.upperCovers`,
  `PaperLib.Combinatorics.BirationalRowmotion.withBotTopOrderIso`: covering neighborhoods in
  `WithBotTop P` and order-isomorphism lifting.
- `PaperLib.Combinatorics.BirationalRowmotion.invOfIsUnit`,
  `PaperLib.Combinatorics.BirationalRowmotion.invOpt`: partial inverses in monoids and
  semirings.
- `PaperLib.Combinatorics.BirationalRowmotion.pcomp`,
  `PaperLib.Combinatorics.BirationalRowmotion.pcompList`,
  `PaperLib.Combinatorics.BirationalRowmotion.piterate`: Kleisli composition and iteration of
  `Option`-valued partial maps.
- `PaperLib.Combinatorics.BirationalRowmotion.toggleVal`,
  `PaperLib.Combinatorics.BirationalRowmotion.toggle`: noncommutative birational toggles $T_v$.
- `PaperLib.Combinatorics.BirationalRowmotion.rowmotionList`,
  `PaperLib.Combinatorics.BirationalRowmotion.rowmotion`: noncommutative birational rowmotion $R$.

## Main results

- `PaperLib.Combinatorics.BirationalRowmotion.exists_isLinExtList`,
  `PaperLib.Combinatorics.BirationalRowmotion.isLinExtList_switch`,
  `PaperLib.Combinatorics.BirationalRowmotion.eqvGen_linExtAdj_of_isLinExtList`: existence of
  list linear extensions, adjacent incomparable swaps, and connectivity.
- `PaperLib.Combinatorics.BirationalRowmotion.bot_covBy_coe_iff`,
  `PaperLib.Combinatorics.BirationalRowmotion.coe_covBy_top_iff`,
  `PaperLib.Combinatorics.BirationalRowmotion.bot_covBy_top_iff`,
  `PaperLib.Combinatorics.BirationalRowmotion.coe_covBy_coe_iff`,
  `PaperLib.Combinatorics.BirationalRowmotion.map_lowerCovers`,
  `PaperLib.Combinatorics.BirationalRowmotion.map_upperCovers`: covering characterizations in
  `WithBotTop P` and order-isomorphism transport.
- `PaperLib.Combinatorics.BirationalRowmotion.invOfIsUnit_mul_rev`,
  `PaperLib.Combinatorics.BirationalRowmotion.isUnit_listProd`,
  `PaperLib.Combinatorics.BirationalRowmotion.invOfIsUnit_listProd`,
  `PaperLib.Combinatorics.BirationalRowmotion.isUnit_invOfIsUnit_add_invOfIsUnit`,
  `PaperLib.Combinatorics.BirationalRowmotion.invOfIsUnit_add_invOfIsUnit`,
  `PaperLib.Combinatorics.BirationalRowmotion.mul_invOfIsUnit_add_mul_comm`: partial-inverse
  identities in monoids, semirings, and rings.
- `PaperLib.Combinatorics.BirationalRowmotion.toggle_commute_of_not_covBy`,
  `PaperLib.Combinatorics.BirationalRowmotion.toggle_commute_of_incomp`,
  `PaperLib.Combinatorics.BirationalRowmotion.toggleVal_comp_withBotTop`,
  `PaperLib.Combinatorics.BirationalRowmotion.toggle_comp_withBotTop`: toggle commutation and
  equivariance.
- `PaperLib.Combinatorics.BirationalRowmotion.rowmotionList_eq_of_isLinExtList`,
  `PaperLib.Combinatorics.BirationalRowmotion.rowmotion_apply_coe`,
  `PaperLib.Combinatorics.BirationalRowmotion.rowmotion_apply_bot`,
  `PaperLib.Combinatorics.BirationalRowmotion.rowmotion_apply_top`,
  `PaperLib.Combinatorics.BirationalRowmotion.piterate_rowmotion_apply_bot`,
  `PaperLib.Combinatorics.BirationalRowmotion.piterate_rowmotion_apply_top`,
  `PaperLib.Combinatorics.BirationalRowmotion.isUnit_bot_top_of_piterate_rowmotion_two`,
  `PaperLib.Combinatorics.BirationalRowmotion.isUnit_rowmotion_apply`,
  `PaperLib.Combinatorics.BirationalRowmotion.rowmotion_comp_withBotTop`,
  `PaperLib.Combinatorics.BirationalRowmotion.piterate_rowmotion_comp_withBotTop`: well-definedness,
  implicit recurrence, boundary fixity, unit propagation, and equivariance of birational rowmotion.

## References

- D. Grinberg and T. Roby, *Iterative properties of birational rowmotion I: generalities and
  skeletal posets*, *Electron. J. Combin.* **23** (2016), no. 1, DOI `10.37236/4334`.
- D. Grinberg and T. Roby, *Iterative properties of birational rowmotion II: rectangles and
  triangles*, *Electron. J. Combin.* **22** (2015), no. 3, DOI `10.37236/4335`.
- D. Grinberg and T. Roby, *Birational rowmotion on a rectangle over a noncommutative ring*,
  *Combinatorial Theory* **3** (2023), no. 3, DOI `10.5070/c63362790`.
- J. Striker and N. Williams, *Promotion and rowmotion*, *European J. Combin.* (2012),
  DOI `10.1016/j.ejc.2012.05.003`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press (1997),
  ISBN `9780521553094`, DOI `10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.Combinatorics.BirationalRowmotion

/-! ### Section 1: Finite posets and list-based linear extensions -/

section LinearExtensionList

section

variable {P : Type*} [PartialOrder P]

/-- A list `L : List P` is a linear extension of a poset `P` if it contains every element of `P`
without duplicates and respects the poset order (`i ≤ j → ¬ L[j] < L[i]`). -/
@[expose] def IsLinExtList (L : List P) : Prop :=
  L.Nodup ∧ (∀ x : P, x ∈ L) ∧ ∀ ⦃i j : Fin L.length⦄, i ≤ j → ¬ L[j] < L[i]

/-- Definitional unfolding of `IsLinExtList`. -/
lemma isLinExtList_def {L : List P} :
    IsLinExtList L ↔
      L.Nodup ∧ (∀ x : P, x ∈ L) ∧ ∀ ⦃i j : Fin L.length⦄, i ≤ j → ¬ L[j] < L[i] := Iff.rfl

/-- Characterization of `IsLinExtList` via `Nodup`, completeness, and `L[i] < L[j] → i < j`. -/
lemma isLinExtList_iff_lt {L : List P} :
    IsLinExtList L ↔
      L.Nodup ∧ (∀ x : P, x ∈ L) ∧ ∀ ⦃i j : Fin L.length⦄, L[i] < L[j] → i < j := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i j hij ↦ not_le.mp fun hji ↦ h hji hij, fun h i j hij hlt ↦ not_lt.mpr hij (h hlt)⟩

/-- Characterization of `IsLinExtList` via `List.Pairwise (fun a b ↦ ¬ b < a)`. -/
lemma isLinExtList_iff_pairwise {L : List P} :
    IsLinExtList L ↔ L.Nodup ∧ (∀ x : P, x ∈ L) ∧ L.Pairwise (fun a b : P ↦ ¬ b < a) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [List.pairwise_iff_getElem]
  refine ⟨fun h i j hi hj hij ↦ h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij.le, fun h i j hij hlt ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt_idx
  · exact lt_irrefl _ hlt
  · exact h i.1 j.1 i.2 j.2 hlt_idx hlt

/-- Characterization of `IsLinExtList` via `L[i] ≤ L[j] → i ≤ j`. -/
lemma isLinExtList_iff_le {L : List P} :
    IsLinExtList L ↔
      L.Nodup ∧ (∀ x : P, x ∈ L) ∧ ∀ ⦃i j : Fin L.length⦄, L[i] ≤ L[j] → i ≤ j := by
  refine and_congr_right fun hnd ↦ and_congr_right fun hmem ↦
    ⟨fun h i j hij ↦ ?_, fun h i j hij hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le hij with heq | hlt
    · exact (Fin.ext (hnd.getElem_inj_iff.mp heq)).le
    · exact ((isLinExtList_iff_lt.mp ⟨hnd, hmem, h⟩).2.2 hlt).le
  · exact not_lt.mpr hij (lt_of_le_of_ne (h hlt.le) fun heq ↦ hlt.ne (by rw [heq]))

lemma IsLinExtList.nodup {L : List P} (h : IsLinExtList L) : L.Nodup := h.1

lemma IsLinExtList.mem {L : List P} (h : IsLinExtList L) (x : P) : x ∈ L := h.2.1 x

lemma IsLinExtList.not_lt_of_le {L : List P} (h : IsLinExtList L) {i j : Fin L.length}
    (hij : i ≤ j) : ¬ L[j] < L[i] := h.2.2 hij

lemma IsLinExtList.lt_of_lt {L : List P} (h : IsLinExtList L) {i j : Fin L.length}
    (hij : L[i] < L[j]) : i < j := (isLinExtList_iff_lt.mp h).2.2 hij

/-- An `Equiv.IsLinearExtension` `Fin n ≃ P` produces a list linear extension `List.ofFn e`. -/
theorem isLinExtList_of_equiv {n : ℕ} {e : Fin n ≃ P} (he : e.IsLinearExtension) :
    IsLinExtList (List.ofFn e) := by
  refine ⟨List.nodup_ofFn.mpr e.injective, fun x ↦ List.mem_ofFn.mpr ⟨e.symm x, by simp⟩, ?_⟩
  intro i j hij hlt
  simp only [Fin.getElem_fin, List.getElem_ofFn] at hlt
  exact (not_le.mpr (he.lt_of_lt hlt)) hij

/-- Every list linear extension `L : List P` arises as `List.ofFn e` for an
`Equiv.IsLinearExtension`. -/
theorem equiv_isLinearExtension_of_isLinExtList {L : List P} (hL : IsLinExtList L) :
    ∃ e : Fin L.length ≃ P, e.IsLinearExtension ∧ List.ofFn e = L := by
  refine ⟨Equiv.ofBijective (fun i ↦ L[i]) ?_, ?_, ?_⟩
  · refine ⟨fun i j hij ↦ Fin.ext (hL.nodup.getElem_inj_iff.mp hij), fun x ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hL.mem x); exact ⟨⟨i, hi⟩, rfl⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · exact (Fin.ext (hL.nodup.getElem_inj_iff.mp heq)).le
    · exact (hL.lt_of_lt hlt).le
  · apply List.ext_getElem (by simp); intro i _ _; simp

/-- Transporting a list linear extension along an order isomorphism `e : P ≃o Q`. -/
theorem isLinExtList_map {Q : Type*} [PartialOrder Q] (e : P ≃o Q) {L : List P}
    (hL : IsLinExtList L) : IsLinExtList (L.map e) := by
  refine ⟨hL.nodup.map e.injective, fun y ↦ List.mem_map.mpr ⟨e.symm y, hL.mem _, by simp⟩, ?_⟩
  intro i j hij hlt
  simp only [Fin.getElem_fin, List.getElem_map] at hlt
  rw [e.lt_iff_lt] at hlt
  exact hL.not_lt_of_le (i := ⟨i.1, by simpa using i.2⟩) (j := ⟨j.1, by simpa using j.2⟩) hij hlt

end

/-- Existence of a linear extension list for any finite poset, bridging to
`Equiv.exists_isLinearExtension_natCard`. -/
theorem exists_isLinExtList (P : Type*) [PartialOrder P] [Finite P] :
    ∃ L : List P, IsLinExtList L := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard P
  exact ⟨List.ofFn e, isLinExtList_of_equiv he⟩

private lemma list_ofFn_eq_take_drop {P : Type*} {n : ℕ} (e : Fin n ≃ P) {i : Fin n}
    (hi : i.1 + 1 < n) :
    List.ofFn e =
      (List.ofFn e).take i.1 ++ e i :: e ⟨i.1 + 1, hi⟩ :: (List.ofFn e).drop (i.1 + 2) := by
  conv_lhs => rw [← List.take_append_drop i.1 (List.ofFn e)]
  congr 1
  rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp; omega)]
  simp

private lemma list_ofFn_swap_adj {P : Type*} {n : ℕ} (e : Fin n ≃ P) {i : Fin n}
    (hi : i.1 + 1 < n) :
    List.ofFn ((Equiv.swap i ⟨i.1 + 1, hi⟩).trans e) =
      (List.ofFn e).take i.1 ++ e ⟨i.1 + 1, hi⟩ :: e i :: (List.ofFn e).drop (i.1 + 2) := by
  set pre := (List.ofFn e).take i.1; set post := (List.ofFn e).drop (i.1 + 2)
  have hpre : pre.length = i.1 := by simp [pre]
  have hpost : post.length = n - (i.1 + 2) := by simp [post]
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append,
      List.length_cons, hpre, hpost]; omega)
  intro k hk₁ hk₂
  simp only [List.getElem_ofFn, Equiv.trans_apply]
  have hk_lt : k < n := by simpa using hk₁
  by_cases hlt : k < i.1
  · have hsw : Equiv.swap i ⟨i.1 + 1, hi⟩ ⟨k, hk_lt⟩ = ⟨k, hk_lt⟩ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))
    rw [hsw, List.getElem_append_left (by omega)]; simp [pre]
  · rw [List.getElem_append_right (by omega)]
    by_cases heq0 : k = i.1
    · subst heq0; rw [Equiv.swap_apply_left]
      exact (by simp [hpre] : (e ⟨i.1 + 1, hi⟩ :: e i :: post)[i.1 - pre.length]'(by
          simp only [List.length_cons, hpre, hpost]; omega) = e ⟨i.1 + 1, hi⟩).symm
    · by_cases heq1 : k = i.1 + 1
      · subst heq1; rw [Equiv.swap_apply_right]
        exact (by simp [hpre] : (e ⟨i.1 + 1, hi⟩ :: e i :: post)[i.1 + 1 - pre.length]'(by
            simp only [List.length_cons, hpre, hpost]; omega) = e i).symm
      · have hsw : Equiv.swap i ⟨i.1 + 1, hi⟩ ⟨k, hk_lt⟩ = ⟨k, hk_lt⟩ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; exact heq0))
            (Fin.ne_of_val_ne (by dsimp; exact heq1))
        rw [hsw]
        rcases Nat.exists_eq_add_of_le (by omega : i.1 + 2 ≤ k) with ⟨m, rfl⟩
        have hsub : i.1 + 2 + m - pre.length = m + 2 := by omega
        have hget : (e ⟨i.1 + 1, hi⟩ :: e i :: post)[i.1 + 2 + m - pre.length]'(by
            simp only [List.length_cons, hpre, hpost]; omega) =
            post[m]'(by rw [hpost]; omega) := by simp [hsub]
        rw [hget]; simp only [post, List.getElem_drop, List.getElem_ofFn]

/-- Swapping two adjacent incomparable elements in a linear extension produces a linear extension,
derived via `Equiv.IsLinearExtension.swap_adjacent`. -/
theorem isLinExtList_switch {P : Type*} [PartialOrder P] {pre post : List P} {v w : P}
    (hL : IsLinExtList (pre ++ v :: w :: post)) (hvw : ¬ v ≤ w) (hwv : ¬ w ≤ v) :
    IsLinExtList (pre ++ w :: v :: post) := by
  obtain ⟨e, he, hof⟩ := equiv_isLinearExtension_of_isLinExtList hL
  let n := (pre ++ v :: w :: post).length
  let i : Fin n := ⟨pre.length, by simp [n]⟩
  have hi : i.1 + 1 < n := by simp [n, i]
  have hei : e i = v := by
    have h := congr_arg (·[pre.length]?) hof
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp),
      List.getElem_ofFn, List.getElem_append_right le_rfl] at h
    simpa [i] using h
  have hej : e ⟨i.1 + 1, hi⟩ = w := by
    have h := congr_arg (·[pre.length + 1]?) hof
    rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      List.getElem_ofFn, List.getElem_append_right (by omega)] at h
    simpa [i] using h
  have hL' := isLinExtList_of_equiv (he.swap_adjacent i hi (by rw [hei, hej]; exact ⟨hvw, hwv⟩))
  have hof' := list_ofFn_swap_adj e hi; rw [hof, hei, hej] at hof'
  have htake : (pre ++ v :: w :: post).take i.1 = pre := by simp [i]
  have hdrop : (pre ++ v :: w :: post).drop (i.1 + 2) = post := by
    have hlen : i.1 + 2 = (pre ++ [v, w]).length := by simp [i]
    rw [hlen]; simp
  rw [htake, hdrop] at hof'; rwa [hof'] at hL'

/-- Adjacent incomparable swap relation on linear extensions of `P`. -/
inductive LinExtAdj (P : Type*) [PartialOrder P] : List P → List P → Prop
  | swap (pre post : List P) (v w : P) (hL : IsLinExtList (pre ++ v :: w :: post))
      (hvw : ¬ v ≤ w) (hwv : ¬ w ≤ v) :
      LinExtAdj P (pre ++ v :: w :: post) (pre ++ w :: v :: post)

lemma LinExtAdj.isLinExtList_left {P : Type*} [PartialOrder P] {L₁ L₂ : List P}
    (h : LinExtAdj P L₁ L₂) : IsLinExtList L₁ := by
  cases h with | swap _ _ _ _ hL _ _ => exact hL

lemma LinExtAdj.isLinExtList_right {P : Type*} [PartialOrder P] {L₁ L₂ : List P}
    (h : LinExtAdj P L₁ L₂) : IsLinExtList L₂ := by
  cases h with | swap _ _ _ _ hL hvw hwv => exact isLinExtList_switch hL hvw hwv

private lemma eqvGen_linExtAdj_of_linExtTransEquiv {P : Type*} [PartialOrder P] {n : ℕ}
    {x₁ x₂ : {e : Fin n ≃ P // e.IsLinearExtension}}
    (h : Relation.EqvGen Order.LinExtAdjacentStep x₁ x₂) :
    Relation.EqvGen (LinExtAdj P) (List.ofFn x₁.1) (List.ofFn x₂.1) := by
  induction h with
  | rel a b hab =>
    rw [Order.linExtAdjacentStep_def] at hab
    rcases hab with ⟨i, hi, hinc, heq⟩
    have h1 := list_ofFn_eq_take_drop a.1 hi
    have h2 : List.ofFn b.1 = (List.ofFn a.1).take i.1 ++
        a.1 ⟨i.1 + 1, hi⟩ :: a.1 i :: (List.ofFn a.1).drop (i.1 + 2) := by
      rw [heq]; exact list_ofFn_swap_adj a.1 hi
    rw [h1, h2]
    exact Relation.EqvGen.rel _ _ (LinExtAdj.swap _ _ _ _
      (by rw [← h1]; exact isLinExtList_of_equiv a.2) hinc.1 hinc.2)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- Transitivity of adjacent incomparable swaps, derived from `Order.linExtAdjacent_transitive`.
-/
theorem eqvGen_linExtAdj_of_isLinExtList {P : Type*} [PartialOrder P] {L₁ L₂ : List P}
    (h₁ : IsLinExtList L₁) (h₂ : IsLinExtList L₂) :
    Relation.EqvGen (LinExtAdj P) L₁ L₂ := by
  obtain ⟨e₁, he₁, hof₁⟩ := equiv_isLinearExtension_of_isLinExtList h₁
  obtain ⟨e₂, he₂, hof₂⟩ := equiv_isLinearExtension_of_isLinExtList h₂
  have hlen : L₁.length = L₂.length := by simpa using Nat.card_congr (e₁.trans e₂.symm)
  let e₂' : Fin L₁.length ≃ P := (finCongr hlen).trans e₂
  have he₂' : e₂'.IsLinearExtension := fun a b hab ↦ Fin.le_def.mp (he₂ hab)
  have hof₂' : List.ofFn e₂' = L₂ := by
    rw [← hof₂]
    apply List.ext_getElem (by simp [hlen])
    intro k hk₁ hk₂
    simp [e₂']
  have htr : Order.LinExtTransEquiv ⟨e₁, he₁⟩ ⟨e₂', he₂'⟩ :=
    Order.linExtAdjacent_transitive ⟨e₁, he₁⟩ ⟨e₂', he₂'⟩
  rw [Order.linExtTransEquiv_def] at htr
  simpa [hof₁, hof₂'] using eqvGen_linExtAdj_of_linExtTransEquiv htr

end LinearExtensionList

/-! ### Section 2: Extended poset `WithBotTop P` and covering neighborhoods -/

section ExtendedPoset

variable {P : Type*} [PartialOrder P]

/-- Characterization of `⊥ ⋖ (p : WithBotTop P)`. -/
theorem bot_covBy_coe_iff (p : P) : (⊥ : WithBotTop P) ⋖ (p : WithBotTop P) ↔ IsMin p := by
  refine ⟨fun h q hqp ↦ ?_, fun hp ↦ ⟨WithBot.bot_lt_coe _, fun z hbz hzp ↦ ?_⟩⟩
  · by_contra hnq
    exact h.2 (WithBot.bot_lt_coe _) (WithBotTop.coe_lt_coe.mpr (lt_of_le_not_ge hqp hnq))
  · induction z using WithBotTop.rec with
    | bot => exact lt_irrefl _ hbz
    | coe q => exact hp.not_lt (WithBotTop.coe_lt_coe.mp hzp)
    | top => exact not_lt_of_ge le_top hzp

/-- Characterization of `(p : WithBotTop P) ⋖ ⊤`. -/
theorem coe_covBy_top_iff (p : P) : (p : WithBotTop P) ⋖ (⊤ : WithBotTop P) ↔ IsMax p := by
  refine ⟨fun h q hpq ↦ ?_,
    fun hp ↦ ⟨WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top p), fun z hpz hzt ↦ ?_⟩⟩
  · by_contra hnq
    exact h.2 (WithBotTop.coe_lt_coe.mpr (lt_of_le_not_ge hpq hnq))
      (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top q))
  · induction z using WithBotTop.rec with
    | bot => exact not_lt_of_ge bot_le hpz
    | coe q => exact hp.not_lt (WithBotTop.coe_lt_coe.mp hpz)
    | top => exact lt_irrefl _ hzt

/-- Characterization of `⊥ ⋖ ⊤` in `WithBotTop P`. -/
theorem bot_covBy_top_iff : (⊥ : WithBotTop P) ⋖ (⊤ : WithBotTop P) ↔ IsEmpty P := by
  refine ⟨fun h ↦ ⟨fun p ↦
    h.2 (WithBot.bot_lt_coe _) (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top p))⟩,
    fun h ↦ ⟨bot_lt_top, fun z hbz hzt ↦ ?_⟩⟩
  induction z using WithBotTop.rec with
  | bot => exact lt_irrefl _ hbz
  | coe p => exact h.false p
  | top => exact lt_irrefl _ hzt

/-- Covering inside `WithBotTop P` agrees with covering in `P`. -/
theorem coe_covBy_coe_iff (p q : P) : (p : WithBotTop P) ⋖ (q : WithBotTop P) ↔ p ⋖ q := by
  refine ⟨fun h ↦ ⟨WithBotTop.coe_lt_coe.mp h.1,
      fun r hpr hrq ↦ h.2 (WithBotTop.coe_lt_coe.mpr hpr) (WithBotTop.coe_lt_coe.mpr hrq)⟩,
    fun h ↦ ⟨WithBotTop.coe_lt_coe.mpr h.1, fun z hpz hzq ↦ ?_⟩⟩
  induction z using WithBotTop.rec with
  | bot => exact not_lt_of_ge bot_le hpz
  | coe r => exact h.2 (WithBotTop.coe_lt_coe.mp hpz) (WithBotTop.coe_lt_coe.mp hzq)
  | top => exact not_lt_of_ge le_top hzq

/-- Finite set of elements `u : WithBotTop P` covered by `v` (`u ⋖ v`). -/
noncomputable def lowerCovers [Finite P] (v : WithBotTop P) : Finset (WithBotTop P) :=
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (α := WithBotTop P) (· ⋖ ·) := Classical.decRel _
  Finset.univ.filter (· ⋖ v)

/-- Finite set of elements `u : WithBotTop P` covering `v` (`v ⋖ u`). -/
noncomputable def upperCovers [Finite P] (v : WithBotTop P) : Finset (WithBotTop P) :=
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (α := WithBotTop P) (· ⋖ ·) := Classical.decRel _
  Finset.univ.filter (v ⋖ ·)

lemma lowerCovers_eq_filter [Finite P] [Fintype (WithBotTop P)]
    [DecidableRel (α := WithBotTop P) (· ⋖ ·)] (v : WithBotTop P) :
    lowerCovers v = Finset.univ.filter (· ⋖ v) := by
  ext u; let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (α := WithBotTop P) (· ⋖ ·) := Classical.decRel _
  simp [lowerCovers]

lemma upperCovers_eq_filter [Finite P] [Fintype (WithBotTop P)]
    [DecidableRel (α := WithBotTop P) (· ⋖ ·)] (v : WithBotTop P) :
    upperCovers v = Finset.univ.filter (v ⋖ ·) := by
  ext u; let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (α := WithBotTop P) (· ⋖ ·) := Classical.decRel _
  simp [upperCovers]

@[simp, grind =]
lemma mem_lowerCovers_iff [Finite P] {u v : WithBotTop P} : u ∈ lowerCovers v ↔ u ⋖ v := by
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (α := WithBotTop P) (· ⋖ ·) := Classical.decRel _
  simp [lowerCovers]

@[simp, grind =]
lemma mem_upperCovers_iff [Finite P] {u v : WithBotTop P} : u ∈ upperCovers v ↔ v ⋖ u := by
  let _ : Fintype P := Fintype.ofFinite P
  let _ : DecidableRel (α := WithBotTop P) (· ⋖ ·) := Classical.decRel _
  simp [upperCovers]

/-- The bottom element `⊥ : WithBotTop P` has no lower covers. -/
@[simp, grind =]
lemma lowerCovers_bot [Finite P] : lowerCovers (⊥ : WithBotTop P) = ∅ := by
  ext u; simp [mem_lowerCovers_iff, not_covBy_bot]

/-- The top element `⊤ : WithBotTop P` has no upper covers. -/
@[simp, grind =]
lemma upperCovers_top [Finite P] : upperCovers (⊤ : WithBotTop P) = ∅ := by
  ext u; simp [mem_upperCovers_iff, not_top_covBy]

/-- If `p : P` is minimal, its sole lower cover in `WithBotTop P` is `⊥`. -/
lemma lowerCovers_coe_of_isMin [Finite P] {p : P} (hp : IsMin p) :
    lowerCovers (p : WithBotTop P) = {⊥} := by
  ext u; rw [mem_lowerCovers_iff, Finset.mem_singleton]
  induction u using WithBotTop.rec with
  | bot => simp [bot_covBy_coe_iff, hp]
  | coe q =>
    simp only [coe_covBy_coe_iff, WithBotTop.coe_ne_bot, iff_false]
    exact fun h ↦ hp.not_lt h.lt
  | top =>
    simp only [WithBotTop.top_ne_bot, iff_false]
    exact fun h ↦ not_lt_of_ge le_top h.lt

/-- If `p : P` is maximal, its sole upper cover in `WithBotTop P` is `⊤`. -/
lemma upperCovers_coe_of_isMax [Finite P] {p : P} (hp : IsMax p) :
    upperCovers (p : WithBotTop P) = {⊤} := by
  ext u; rw [mem_upperCovers_iff, Finset.mem_singleton]
  induction u using WithBotTop.rec with
  | bot =>
    simp only [WithBotTop.top_ne_bot.symm, iff_false]
    exact fun h ↦ not_lt_of_ge bot_le h.lt
  | coe q =>
    simp only [coe_covBy_coe_iff, WithBotTop.coe_ne_top, iff_false]
    exact fun h ↦ hp.not_lt h.lt
  | top => simp [coe_covBy_top_iff, hp]

section WithBotTopIso

variable {P Q R : Type*} [LE P] [LE Q] [LE R]

/-- Lift an order isomorphism `e : P ≃o Q` to `WithBotTop P ≃o WithBotTop Q`. -/
@[expose] def withBotTopOrderIso (e : P ≃o Q) : WithBotTop P ≃o WithBotTop Q :=
  e.withTopCongr.withBotCongr

@[simp] lemma withBotTopOrderIso_bot (e : P ≃o Q) : withBotTopOrderIso e ⊥ = ⊥ := rfl

@[simp] lemma withBotTopOrderIso_coe (e : P ≃o Q) (p : P) :
    withBotTopOrderIso e (p : WithBotTop P) = e p := rfl

@[simp] lemma withBotTopOrderIso_top (e : P ≃o Q) : withBotTopOrderIso e ⊤ = ⊤ := rfl

@[simp] lemma withBotTopOrderIso_symm (e : P ≃o Q) :
    (withBotTopOrderIso e).symm = withBotTopOrderIso e.symm := by simp [withBotTopOrderIso]

@[simp] lemma withBotTopOrderIso_refl (P : Type*) [LE P] :
    withBotTopOrderIso (OrderIso.refl P) = OrderIso.refl (WithBotTop P) := by
  simp [withBotTopOrderIso]

lemma withBotTopOrderIso_trans (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    withBotTopOrderIso (e₁.trans e₂) =
      (withBotTopOrderIso e₁).trans (withBotTopOrderIso e₂) := by simp [withBotTopOrderIso]

end WithBotTopIso

/-- Transport `lowerCovers` along an order isomorphism `e : P ≃o Q`. -/
lemma map_lowerCovers {Q : Type*} [PartialOrder Q] [Finite P] [Finite Q]
    (e : P ≃o Q) (v : WithBotTop P) :
    (lowerCovers v).map (withBotTopOrderIso e).toEquiv.toEmbedding =
      lowerCovers (withBotTopOrderIso e v) := by
  ext u
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, mem_lowerCovers_iff]
  refine ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ (apply_covBy_apply_iff (withBotTopOrderIso e)).mpr hw,
    fun hu ↦ ⟨(withBotTopOrderIso e).symm u, ?_, (withBotTopOrderIso e).apply_symm_apply u⟩⟩
  rw [← apply_covBy_apply_iff (withBotTopOrderIso e), (withBotTopOrderIso e).apply_symm_apply]
  exact hu

/-- Transport `upperCovers` along an order isomorphism `e : P ≃o Q`. -/
lemma map_upperCovers {Q : Type*} [PartialOrder Q] [Finite P] [Finite Q]
    (e : P ≃o Q) (v : WithBotTop P) :
    (upperCovers v).map (withBotTopOrderIso e).toEquiv.toEmbedding =
      upperCovers (withBotTopOrderIso e v) := by
  ext u
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, mem_upperCovers_iff]
  refine ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ (apply_covBy_apply_iff (withBotTopOrderIso e)).mpr hw,
    fun hu ↦ ⟨(withBotTopOrderIso e).symm u, ?_, (withBotTopOrderIso e).apply_symm_apply u⟩⟩
  rw [← apply_covBy_apply_iff (withBotTopOrderIso e), (withBotTopOrderIso e).apply_symm_apply]
  exact hu

/-- Transport a sum over `lowerCovers` along `withBotTopOrderIso e`. -/
lemma sum_lowerCovers_withBotTopOrderIso {Q K : Type*} [PartialOrder Q] [Finite P] [Finite Q]
    [AddCommMonoid K] (e : P ≃o Q) (f : WithBotTop Q → K) (v : WithBotTop P) :
    (∑ u ∈ lowerCovers v, f (withBotTopOrderIso e u)) =
      ∑ u ∈ lowerCovers (withBotTopOrderIso e v), f u := by
  rw [← map_lowerCovers e v, Finset.sum_map]
  rfl

end ExtendedPoset

/-! ### Section 3: Partial inverses in monoids and rings -/

section PartialInverses

section Monoid

variable {K : Type*} [Monoid K]

/-- Multiplicative inverse of an element `a : K` witnessed by `h : IsUnit a`. -/
noncomputable def invOfIsUnit {a : K} (h : IsUnit a) : K :=
  ((h.unit⁻¹ : Kˣ) : K)

lemma invOfIsUnit_def {a : K} (h : IsUnit a) : invOfIsUnit h = ((h.unit⁻¹ : Kˣ) : K) := by rfl

@[simp, grind =]
lemma invOfIsUnit_mul {a : K} (h : IsUnit a) : invOfIsUnit h * a = 1 := h.val_inv_mul

@[simp, grind =]
lemma mul_invOfIsUnit {a : K} (h : IsUnit a) : a * invOfIsUnit h = 1 := h.mul_val_inv

@[simp]
lemma isUnit_invOfIsUnit {a : K} (h : IsUnit a) : IsUnit (invOfIsUnit h) := h.unit⁻¹.isUnit

@[simp]
lemma invOfIsUnit_eq_iff {a b : K} (h : IsUnit a) : invOfIsUnit h = b ↔ a * b = 1 :=
  ⟨fun h' ↦ by rw [← h', mul_invOfIsUnit],
   fun h' ↦ by rw [← mul_one (invOfIsUnit h), ← h', ← mul_assoc, invOfIsUnit_mul, one_mul]⟩

lemma invOfIsUnit_eq_iff_left {a b : K} (h : IsUnit a) : invOfIsUnit h = b ↔ b * a = 1 :=
  ⟨fun h' ↦ by rw [← h', invOfIsUnit_mul],
   fun h' ↦ by rw [← one_mul (invOfIsUnit h), ← h', mul_assoc, mul_invOfIsUnit, mul_one]⟩

@[simp, grind =]
lemma invOfIsUnit_one (h : IsUnit (1 : K)) : invOfIsUnit h = 1 := by
  rw [invOfIsUnit_eq_iff, one_mul]

@[simp, grind =]
lemma invOfIsUnit_inv {a : K} (h : IsUnit a) : invOfIsUnit (isUnit_invOfIsUnit h) = a := by
  rw [invOfIsUnit_eq_iff, invOfIsUnit_mul]

@[simp]
lemma invOfIsUnit_mul_invOfIsUnit {a b : K} (ha : IsUnit a) (hb : IsUnit b) :
    invOfIsUnit ha * invOfIsUnit hb = invOfIsUnit (hb.mul ha) := by
  symm; rw [invOfIsUnit_eq_iff, mul_assoc, ← mul_assoc a, mul_invOfIsUnit, one_mul, mul_invOfIsUnit]

@[simp]
lemma invOfIsUnit_mul_cancel_left {a : K} (h : IsUnit a) (b : K) :
    invOfIsUnit h * (a * b) = b := by rw [← mul_assoc, invOfIsUnit_mul, one_mul]

@[simp]
lemma mul_invOfIsUnit_cancel_left {a : K} (h : IsUnit a) (b : K) :
    a * (invOfIsUnit h * b) = b := by rw [← mul_assoc, mul_invOfIsUnit, one_mul]

@[simp]
lemma invOfIsUnit_mul_cancel_right {b : K} (h : IsUnit b) (a : K) :
    a * invOfIsUnit h * b = a := by rw [mul_assoc, invOfIsUnit_mul, mul_one]

@[simp]
lemma mul_invOfIsUnit_cancel_right {b : K} (h : IsUnit b) (a : K) :
    a * b * invOfIsUnit h = a := by rw [mul_assoc, mul_invOfIsUnit, mul_one]

/-- Inverse of an `Option K` element, returning `none` if `x = none` or the element is not a unit.
-/
noncomputable def invOpt (x : Option K) : Option K :=
  let _ := Classical.propDecidable
  x.bind fun a ↦ if h : IsUnit a then some (invOfIsUnit h) else none

@[simp, grind =] lemma invOpt_none : invOpt (none : Option K) = none := by rfl

@[simp, grind =]
lemma invOpt_some_of_isUnit {a : K} (h : IsUnit a) :
    invOpt (some a) = some (invOfIsUnit h) := by let _ := Classical.propDecidable; simp [invOpt, h]

@[simp, grind =]
lemma invOpt_some_of_not_isUnit {a : K} (h : ¬ IsUnit a) :
    invOpt (some a) = none := by let _ := Classical.propDecidable; simp [invOpt, h]

lemma invOpt_eq_some_iff {x : Option K} {b : K} :
    invOpt x = some b ↔ ∃ a, x = some a ∧ ∃ h : IsUnit a, invOfIsUnit h = b := by
  cases x with | none => simp | some a => by_cases ha : IsUnit a <;> simp [ha]

lemma invOpt_ne_none_iff {x : Option K} : invOpt x ≠ none ↔ ∃ a, x = some a ∧ IsUnit a := by
  cases x with | none => simp | some a => by_cases ha : IsUnit a <;> simp [ha]

lemma invOpt_eq_none_iff {x : Option K} :
    invOpt x = none ↔ x = none ∨ ∃ a, x = some a ∧ ¬ IsUnit a := by
  cases x with | none => simp | some a => by_cases ha : IsUnit a <;> simp [ha]

lemma invOpt_some_getD_zero [Zero K] {a : K} (h : IsUnit a) :
    (invOpt (some a)).getD 0 = invOfIsUnit h := by simp [h]

/-- Inverse of a product of two units: `inv (a * b) = inv b * inv a`. -/
theorem invOfIsUnit_mul_rev {a b : K} (ha : IsUnit a) (hb : IsUnit b) :
    invOfIsUnit (ha.mul hb) = invOfIsUnit hb * invOfIsUnit ha :=
  (invOfIsUnit_mul_invOfIsUnit hb ha).symm

/-- A product of a list of units is a unit. -/
theorem isUnit_listProd {l : List K} (hl : ∀ x ∈ l, IsUnit x) : IsUnit l.prod := by
  induction l with
  | nil => exact isUnit_one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hl a List.mem_cons_self).mul (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

/-- The inverse of a list product of units equals the reverse product of their inverses. -/
theorem invOfIsUnit_listProd {l : List K} (hl : ∀ x ∈ l, IsUnit x) :
    invOfIsUnit (isUnit_listProd hl) =
      (l.reverse.map fun x ↦ (invOpt (some x)).getD 1).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : IsUnit a := hl a List.mem_cons_self
    have hl' : ∀ x ∈ l, IsUnit x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    rw [List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
    have hopt : (invOpt (some a)).getD 1 = invOfIsUnit ha := by simp [ha]
    rw [hopt, ← ih hl', invOfIsUnit_mul_invOfIsUnit (isUnit_listProd hl') ha]; congr 1

end Monoid

section SemiringInverses

variable {K : Type*} [Semiring K]

/-- If `a`, `b`, and `a + b` are units, then `a⁻¹ + b⁻¹` is a unit. -/
theorem isUnit_invOfIsUnit_add_invOfIsUnit {a b : K} (ha : IsUnit a) (hb : IsUnit b)
    (hab : IsUnit (a + b)) : IsUnit (invOfIsUnit ha + invOfIsUnit hb) := by
  let x := invOfIsUnit ha + invOfIsUnit hb; let y := a * invOfIsUnit hab * b
  have hxa : x * a = invOfIsUnit hb * (a + b) := by
    dsimp [x]; rw [add_mul, invOfIsUnit_mul, mul_add, invOfIsUnit_mul, add_comm 1]
  have hbx : b * x = (a + b) * invOfIsUnit ha := by
    dsimp [x]; rw [mul_add, mul_invOfIsUnit, add_mul, mul_invOfIsUnit, add_comm 1]
  refine isUnit_iff_exists.mpr ⟨y, ?_, ?_⟩
  · dsimp [y]
    rw [← mul_assoc, ← mul_assoc, hxa, mul_assoc (invOfIsUnit hb), mul_invOfIsUnit, mul_one,
      invOfIsUnit_mul]
  · dsimp [y]
    rw [mul_assoc, mul_assoc, hbx, ← mul_assoc (invOfIsUnit hab), invOfIsUnit_mul, one_mul,
      mul_invOfIsUnit]

/-- Harmonic-sum inverse identity `(a⁻¹ + b⁻¹)⁻¹ = a * (a + b)⁻¹ * b`. -/
theorem invOfIsUnit_add_invOfIsUnit {a b : K} (ha : IsUnit a) (hb : IsUnit b)
    (hab : IsUnit (a + b)) :
    invOfIsUnit (isUnit_invOfIsUnit_add_invOfIsUnit ha hb hab) = a * invOfIsUnit hab * b := by
  rw [invOfIsUnit_eq_iff]
  have hxa : (invOfIsUnit ha + invOfIsUnit hb) * a = invOfIsUnit hb * (a + b) := by
    rw [add_mul, invOfIsUnit_mul, mul_add, invOfIsUnit_mul, add_comm 1]
  rw [← mul_assoc, ← mul_assoc, hxa, mul_assoc (invOfIsUnit hb), mul_invOfIsUnit, mul_one,
    invOfIsUnit_mul]

end SemiringInverses

section RingInverses

variable {K : Type*} [Ring K]

/-- Symmetry `a * (a + b)⁻¹ * b = b * (a + b)⁻¹ * a`. -/
theorem mul_invOfIsUnit_add_mul_comm {a b : K} (hab : IsUnit (a + b)) :
    a * invOfIsUnit hab * b = b * invOfIsUnit hab * a := by
  have h1 : a * invOfIsUnit hab * a + a * invOfIsUnit hab * b = a := by
    rw [← mul_add, mul_assoc, invOfIsUnit_mul, mul_one]
  have h2 : a * invOfIsUnit hab * a + b * invOfIsUnit hab * a = a := by
    rw [← add_mul, ← add_mul, mul_invOfIsUnit, one_mul]
  exact add_left_cancel (h1.trans h2.symm)

end RingInverses

end PartialInverses

/-! ### Section 4: Partial maps and Kleisli composition -/

section PartialMaps

variable {α β γ δ : Type*}

/-- Composition of `Option`-valued partial maps: `(pcomp g f) x = (f x).bind g`. -/
@[expose] def pcomp (g : β → Option γ) (f : α → Option β) (x : α) : Option γ :=
  (f x).bind g

lemma pcomp_def (g : β → Option γ) (f : α → Option β) :
    pcomp g f = fun x ↦ (f x).bind g := rfl

@[simp, grind =]
lemma pcomp_apply (g : β → Option γ) (f : α → Option β) (x : α) :
    pcomp g f x = (f x).bind g := rfl

lemma pcomp_apply_none {g : β → Option γ} {f : α → Option β} {x : α} (hx : f x = none) :
    pcomp g f x = none := by simp [pcomp, hx]

lemma pcomp_apply_some {g : β → Option γ} {f : α → Option β} {x : α} {y : β}
    (hx : f x = some y) : pcomp g f x = g y := by simp [pcomp, hx]

lemma pcomp_eq_some_iff {g : β → Option γ} {f : α → Option β} {x : α} {z : γ} :
    pcomp g f x = some z ↔ ∃ y, f x = some y ∧ g y = some z := Option.bind_eq_some_iff

lemma pcomp_ne_none_iff {g : β → Option γ} {f : α → Option β} {x : α} :
    pcomp g f x ≠ none ↔ ∃ y, f x = some y ∧ g y ≠ none := by
  cases hx : f x <;> simp [pcomp, hx]

lemma pcomp_eq_none_iff {g : β → Option γ} {f : α → Option β} {x : α} :
    pcomp g f x = none ↔ f x = none ∨ ∃ y, f x = some y ∧ g y = none := by
  cases hx : f x <;> simp [pcomp, hx]

@[simp, grind =]
lemma pcomp_id_left (f : α → Option β) : pcomp some f = f := by funext x; simp [pcomp]

@[simp, grind =]
lemma pcomp_id_right (g : β → Option γ) : pcomp g some = g := rfl

lemma pcomp_assoc (h : γ → Option δ) (g : β → Option γ) (f : α → Option β) :
    pcomp h (pcomp g f) = pcomp (pcomp h g) f := by
  funext x; simp only [pcomp, Option.bind_assoc]; rfl

/-- Right-folded composition of a list of partial endomaps `[f₁, ..., fₘ]` as
`f₁ ∘ ... ∘ fₘ`. -/
@[expose] def pcompList (fs : List (α → Option α)) : α → Option α := fs.foldr pcomp some

@[simp, grind =] lemma pcompList_nil : pcompList ([] : List (α → Option α)) = some := rfl

@[simp, grind =] lemma pcompList_cons (f : α → Option α) (fs : List (α → Option α)) :
    pcompList (f :: fs) = pcomp f (pcompList fs) := rfl

lemma pcompList_append (fs gs : List (α → Option α)) :
    pcompList (fs ++ gs) = pcomp (pcompList fs) (pcompList gs) := by
  induction fs with | nil => simp | cons f fs ih => simp [ih, pcomp_assoc]

/-- Iteration `f^k` of an `Option`-valued partial endomap. -/
@[expose] def piterate (f : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | n + 1, x => pcomp f (piterate f n) x

@[simp, grind =] lemma piterate_zero (f : α → Option α) (x : α) : piterate f 0 x = some x := rfl

lemma piterate_zero_eq (f : α → Option α) : piterate f 0 = some := rfl

@[simp, grind =] lemma piterate_succ (f : α → Option α) (n : ℕ) (x : α) :
    piterate f (n + 1) x = pcomp f (piterate f n) x := rfl

lemma piterate_succ_eq (f : α → Option α) (n : ℕ) :
    piterate f (n + 1) = pcomp f (piterate f n) := rfl

@[simp, grind =] lemma piterate_one (f : α → Option α) (x : α) : piterate f 1 x = f x := by
  simp [piterate, pcomp]

lemma piterate_one_eq (f : α → Option α) : piterate f 1 = f := by funext x; exact piterate_one f x

lemma piterate_add (f : α → Option α) (m n : ℕ) :
    piterate f (m + n) = pcomp (piterate f m) (piterate f n) := by
  induction m with
  | zero => simp [piterate_zero_eq]
  | succ m ih => rw [Nat.succ_add, piterate_succ_eq, ih, piterate_succ_eq, pcomp_assoc]

lemma piterate_succ' (f : α → Option α) (n : ℕ) :
    piterate f (n + 1) = pcomp (piterate f n) f := by
  induction n with
  | zero => simp [piterate_zero_eq, piterate_one_eq]
  | succ n ih =>
    calc piterate f (n + 2) = pcomp f (piterate f (n + 1)) := piterate_succ_eq f (n + 1)
      _ = pcomp f (pcomp (piterate f n) f) := by rw [ih]
      _ = pcomp (pcomp f (piterate f n)) f := pcomp_assoc f (piterate f n) f
      _ = pcomp (piterate f (n + 1)) f := by rw [← piterate_succ_eq]

/-- If `k ≤ l` and `piterate f l x ≠ none`, then `piterate f k x ≠ none`. -/
theorem piterate_ne_none_of_le {f : α → Option α} {k l : ℕ} (hkl : k ≤ l) {x : α}
    (hl : piterate f l x ≠ none) : piterate f k x ≠ none := by
  intro hk; rw [(Nat.sub_add_cancel hkl).symm, piterate_add, pcomp_apply, hk] at hl; exact hl rfl

/-- If `k ≤ l` and `piterate f k x = none`, then `piterate f l x = none`. -/
theorem piterate_eq_none_of_eq_none {f : α → Option α} {k l : ℕ} (hkl : k ≤ l) {x : α}
    (hk : piterate f k x = none) : piterate f l x = none :=
  by_contra fun hl ↦ piterate_ne_none_of_le hkl hl hk

end PartialMaps

/-! ### Section 5: Noncommutative order toggles -/

section Toggles

variable {P K : Type*} [PartialOrder P] [Finite P] [Semiring K]

/-- New label `X_v(f)` at `v : P` for the toggle `T_v f`, returning `none` if any required inverse
fails to exist. -/
noncomputable def toggleVal (v : P) (f : WithBotTop P → K) : Option K :=
  let _ := Classical.propDecidable
  if hv : IsUnit (f (v : WithBotTop P)) then
    if _ : ∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f u) then
      if hs : IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0) then
        some ((∑ u ∈ lowerCovers (v : WithBotTop P), f u) * invOfIsUnit hv * invOfIsUnit hs)
      else none
    else none
  else none

/-- Definitional unfolding of `toggleVal`. -/
lemma toggleVal_def (v : P) (f : WithBotTop P → K) :
    toggleVal v f =
      let _ := Classical.propDecidable
      if hv : IsUnit (f (v : WithBotTop P)) then
        if _ : ∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f u) then
          if hs : IsUnit
              (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0) then
            some ((∑ u ∈ lowerCovers (v : WithBotTop P), f u) * invOfIsUnit hv * invOfIsUnit hs)
          else none
        else none
      else none := by rfl

/-- The birational `v`-toggle `T_v` acting on `WithBotTop P → K`. -/
noncomputable def toggle (v : P) (f : WithBotTop P → K) : Option (WithBotTop P → K) :=
  let _ := Classical.decEq (WithBotTop P)
  (toggleVal v f).map (Function.update f (v : WithBotTop P))

/-- Definitional unfolding of `toggle`. -/
lemma toggle_def (v : P) (f : WithBotTop P → K) :
    toggle v f =
      let _ := Classical.decEq (WithBotTop P)
      (toggleVal v f).map (Function.update f (v : WithBotTop P)) := by rfl

lemma toggleVal_eq_some_iff {v : P} {f : WithBotTop P → K} {c : K} :
    toggleVal v f = some c ↔
      (∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f u)) ∧
      ∃ (hv : IsUnit (f (v : WithBotTop P)))
        (hs : IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0)),
        c = (∑ u ∈ lowerCovers (v : WithBotTop P), f u) * invOfIsUnit hv * invOfIsUnit hs := by
  unfold toggleVal; dsimp only
  split_ifs with hv hu hs
  · simp only [Option.some.injEq]
    exact ⟨fun h ↦ ⟨hu, hv, hs, h.symm⟩, fun ⟨_, _, _, h⟩ ↦ h.symm⟩
  · simp only [false_iff, not_and, not_exists]; exact fun _ _ hhs _ ↦ hs hhs
  · simp only [false_iff, not_and]; exact fun h _ ↦ hu h
  · simp only [false_iff, not_and, not_exists]; exact fun _ hhv _ _ ↦ hv hhv

lemma toggleVal_ne_none_iff {v : P} {f : WithBotTop P → K} :
    toggleVal v f ≠ none ↔
      IsUnit (f (v : WithBotTop P)) ∧
      (∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f u)) ∧
      IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0) := by
  rw [Option.ne_none_iff_exists']
  exact ⟨fun ⟨_, hc⟩ ↦ let ⟨hu, hv, hs, _⟩ := toggleVal_eq_some_iff.mp hc; ⟨hv, hu, hs⟩,
    fun ⟨hv, hu, hs⟩ ↦ ⟨_, toggleVal_eq_some_iff.mpr ⟨hu, hv, hs, rfl⟩⟩⟩

lemma toggleVal_eq_none_iff {v : P} {f : WithBotTop P → K} :
    toggleVal v f = none ↔
      ¬ IsUnit (f (v : WithBotTop P)) ∨
      (∃ u ∈ upperCovers (v : WithBotTop P), ¬ IsUnit (f u)) ∨
      ¬ IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0) := by
  rw [← not_iff_not, not_or, not_or, not_exists]
  simpa only [ne_eq, not_not, not_and] using toggleVal_ne_none_iff

lemma toggle_eq_some_iff {v : P} {f g : WithBotTop P → K} :
    toggle v f = some g ↔
      ∃ c : K, toggleVal v f = some c ∧
        g (v : WithBotTop P) = c ∧ ∀ w, w ≠ (v : WithBotTop P) → g w = f w := by
  let _ := Classical.decEq (WithBotTop P)
  unfold toggle
  rw [Option.map_eq_some_iff]
  refine ⟨fun ⟨c, hc, hgf⟩ ↦ ⟨c, hc, by rw [← hgf, Function.update_self],
      fun w hw ↦ by rw [← hgf, Function.update_of_ne hw]⟩,
    fun ⟨c, hc, hself, hne⟩ ↦ ⟨c, hc, funext fun w ↦ by
      by_cases hw : w = (v : WithBotTop P)
      · subst hw; simp [hself]
      · simp [hw, hne w hw]⟩⟩

lemma toggle_ne_none_iff {v : P} {f : WithBotTop P → K} :
    toggle v f ≠ none ↔ toggleVal v f ≠ none := by unfold toggle; cases toggleVal v f <;> simp

lemma toggle_eq_none_iff {v : P} {f : WithBotTop P → K} :
    toggle v f = none ↔ toggleVal v f = none := not_iff_not.mp toggle_ne_none_iff

/-- Unchanged labels outside `v` after `toggle v`. -/
theorem toggle_apply_of_ne {v : P} {f g : WithBotTop P → K} (h : toggle v f = some g)
    {w : WithBotTop P} (hw : w ≠ (v : WithBotTop P)) : g w = f w :=
  (toggle_eq_some_iff.mp h).choose_spec.2.2 w hw

lemma isUnit_self_of_toggle_eq_some {v : P} {f g : WithBotTop P → K} (h : toggle v f = some g) :
    IsUnit (f (v : WithBotTop P)) :=
  (toggleVal_eq_some_iff.mp (toggle_eq_some_iff.mp h).choose_spec.1).2.1

lemma isUnit_upper_of_toggle_eq_some {v : P} {f g : WithBotTop P → K} (h : toggle v f = some g)
    {u : WithBotTop P} (hu : u ∈ upperCovers (v : WithBotTop P)) : IsUnit (f u) :=
  (toggleVal_eq_some_iff.mp (toggle_eq_some_iff.mp h).choose_spec.1).1 u hu

lemma isUnit_upperSum_of_toggle_eq_some {v : P} {f g : WithBotTop P → K} (h : toggle v f = some g) :
    IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0) :=
  (toggleVal_eq_some_iff.mp (toggle_eq_some_iff.mp h).choose_spec.1).2.2.1

/-- Explicit formula at `v` after `toggle v`. -/
theorem toggle_apply_self {v : P} {f g : WithBotTop P → K} (h : toggle v f = some g) :
    g (v : WithBotTop P) =
      (∑ u ∈ lowerCovers (v : WithBotTop P), f u) *
        invOfIsUnit (isUnit_self_of_toggle_eq_some h) *
        invOfIsUnit (isUnit_upperSum_of_toggle_eq_some h) := by
  obtain ⟨_, hc, hself, _⟩ := toggle_eq_some_iff.mp h
  obtain ⟨_, _, _, rfl⟩ := toggleVal_eq_some_iff.mp hc
  exact hself

lemma toggle_apply_self_of_isUnit {v : P} {f g : WithBotTop P → K} (h : toggle v f = some g)
    (hv : IsUnit (f (v : WithBotTop P)))
    (hs : IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0)) :
    g (v : WithBotTop P) =
      (∑ u ∈ lowerCovers (v : WithBotTop P), f u) * invOfIsUnit hv * invOfIsUnit hs :=
  toggle_apply_self h

lemma toggle_ne_none_of_isUnit {v : P} {f : WithBotTop P → K}
    (hv : IsUnit (f (v : WithBotTop P)))
    (hu : ∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f u))
    (hs : IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f u))).getD 0)) :
    toggle v f ≠ none := toggle_ne_none_iff.mpr (toggleVal_ne_none_iff.mpr ⟨hv, hu, hs⟩)

private lemma toggleVal_congr {v : P} {f₁ f₂ : WithBotTop P → K}
    (hv : f₁ (v : WithBotTop P) = f₂ (v : WithBotTop P))
    (hlow : ∀ u ∈ lowerCovers (v : WithBotTop P), f₁ u = f₂ u)
    (hup : ∀ u ∈ upperCovers (v : WithBotTop P), f₁ u = f₂ u) :
    toggleVal v f₁ = toggleVal v f₂ := by
  let _ := Classical.propDecidable
  have hsum_up : (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f₁ u))).getD 0) =
      ∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (f₂ u))).getD 0 :=
    Finset.sum_congr rfl fun u hu ↦ by rw [hup u hu]
  have hsum_low : (∑ u ∈ lowerCovers (v : WithBotTop P), f₁ u) =
      ∑ u ∈ lowerCovers (v : WithBotTop P), f₂ u := Finset.sum_congr rfl hlow
  have h_all_up : (∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f₁ u)) ↔
      ∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f₂ u) :=
    forall₂_congr fun u hu ↦ by rw [hup u hu]
  unfold toggleVal; dsimp only; simp only [hv, hsum_up, hsum_low]
  split_ifs <;> first
    | rfl | exact absurd (h_all_up.mp ‹_›) ‹_› | exact absurd (h_all_up.mpr ‹_›) ‹_›

private lemma toggleVal_toggle_eq {v w : P} (hvw_ne : v ≠ w)
    (hn1 : ¬ v ⋖ w) (hn2 : ¬ w ⋖ v) {f f' : WithBotTop P → K} (hf' : toggle w f = some f') :
    toggleVal v f' = toggleVal v f := by
  refine toggleVal_congr (toggle_apply_of_ne hf' (WithBotTop.coe_injective.ne hvw_ne))
    (fun u hu ↦ toggle_apply_of_ne hf' fun h_eq ↦ hn2 ?_)
    (fun u hu ↦ toggle_apply_of_ne hf' fun h_eq ↦ hn1 ?_)
  · rw [mem_lowerCovers_iff] at hu; rw [h_eq] at hu; exact (coe_covBy_coe_iff w v).mp hu
  · rw [mem_upperCovers_iff] at hu; rw [h_eq] at hu; exact (coe_covBy_coe_iff v w).mp hu

/-- Noncommutative toggles at `v` and `w` commute whenever neither covers the other. -/
theorem toggle_commute_of_not_covBy {v w : P} (hn1 : ¬ v ⋖ w) (hn2 : ¬ w ⋖ v) :
    pcomp (toggle (K := K) v) (toggle w) = pcomp (toggle w) (toggle v) := by
  by_cases hvw_ne : v = w
  · subst hvw_ne; rfl
  funext f; simp only [pcomp_apply]
  cases hwf : toggle w f with
  | none =>
    cases hvf : toggle v f with
    | none => rfl
    | some fv =>
      have htv := toggleVal_toggle_eq (Ne.symm hvw_ne) hn2 hn1 hvf
      exact (toggle_eq_none_iff.mpr (htv.trans (toggle_eq_none_iff.mp hwf))).symm
  | some fw =>
    cases hvf : toggle v f with
    | none =>
      have htv := toggleVal_toggle_eq hvw_ne hn1 hn2 hwf
      exact toggle_eq_none_iff.mpr (htv.trans (toggle_eq_none_iff.mp hvf))
    | some fv =>
      obtain ⟨cw, hcw, hw_self, hw_ne⟩ := toggle_eq_some_iff.mp hwf
      obtain ⟨cv, hcv, hv_self, hv_ne⟩ := toggle_eq_some_iff.mp hvf
      have htv_w : toggleVal v fw = some cv := (toggleVal_toggle_eq hvw_ne hn1 hn2 hwf).trans hcv
      have htv_v : toggleVal w fv = some cw :=
        (toggleVal_toggle_eq (Ne.symm hvw_ne) hn2 hn1 hvf).trans hcw
      have hne_coe : (v : WithBotTop P) ≠ (w : WithBotTop P) := WithBotTop.coe_injective.ne hvw_ne
      let _ := Classical.decEq (WithBotTop P)
      have h_lhs : Option.bind (some fw) (toggle v) =
          some (Function.update fw (v : WithBotTop P) cv) := by simp [Option.bind, toggle, htv_w]
      have h_rhs : Option.bind (some fv) (toggle w) =
          some (Function.update fv (w : WithBotTop P) cw) := by simp [Option.bind, toggle, htv_v]
      rw [h_lhs, h_rhs]; congr 1; funext x
      by_cases hxv : x = (v : WithBotTop P)
      · subst hxv; simp [Function.update_self, Function.update_of_ne hne_coe, hv_self]
      · by_cases hxw : x = (w : WithBotTop P)
        · subst hxw; simp [Function.update_self, Function.update_of_ne hne_coe.symm, hw_self]
        · simp [Function.update_of_ne hxv, Function.update_of_ne hxw, hw_ne x hxw, hv_ne x hxv]

/-- Toggles at incomparable elements commute. -/
theorem toggle_commute_of_incomp {v w : P} (hvw : ¬ v ≤ w) (hwv : ¬ w ≤ v) :
    pcomp (toggle (K := K) v) (toggle w) = pcomp (toggle w) (toggle v) :=
  toggle_commute_of_not_covBy (fun h ↦ hvw h.le) (fun h ↦ hwv h.le)

/-- Transport a sum of upper-cover inverses along `withBotTopOrderIso e`. -/
lemma sum_upperCovers_withBotTopOrderIso {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (f : WithBotTop Q → K) (v : WithBotTop P) :
    (∑ u ∈ upperCovers v, (invOpt (some (f (withBotTopOrderIso e u)))).getD 0) =
      ∑ u ∈ upperCovers (withBotTopOrderIso e v), (invOpt (some (f u))).getD 0 := by
  rw [← map_upperCovers e v, Finset.sum_map]
  rfl

/-- Equivariance of `toggleVal` under order isomorphisms `e : P ≃o Q`. -/
theorem toggleVal_comp_withBotTop {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (v : P) (f : WithBotTop Q → K) :
    toggleVal v (f ∘ withBotTopOrderIso e) = toggleVal (e v) f := by
  have hall :
      (∀ u ∈ upperCovers (v : WithBotTop P), IsUnit (f (withBotTopOrderIso e u))) ↔
        ∀ u ∈ upperCovers ((e v : Q) : WithBotTop Q), IsUnit (f u) := by
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ h _ ?_⟩
    · rw [← withBotTopOrderIso_coe e v, ← map_upperCovers e (v : WithBotTop P),
        Finset.mem_map] at hu
      rcases hu with ⟨w, hw, rfl⟩; exact h w hw
    · rw [← withBotTopOrderIso_coe e v, ← map_upperCovers e (v : WithBotTop P)]
      exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
  have hsum_up :
      (∑ u ∈ upperCovers (v : WithBotTop P),
        (invOpt (some (f (withBotTopOrderIso e u)))).getD 0) =
      ∑ u ∈ upperCovers ((e v : Q) : WithBotTop Q), (invOpt (some (f u))).getD 0 := by
    rw [← withBotTopOrderIso_coe e v]; exact sum_upperCovers_withBotTopOrderIso e f _
  have hsum_low :
      (∑ u ∈ lowerCovers (v : WithBotTop P), f (withBotTopOrderIso e u)) =
        ∑ u ∈ lowerCovers ((e v : Q) : WithBotTop Q), f u := by
    rw [← withBotTopOrderIso_coe e v]; exact sum_lowerCovers_withBotTopOrderIso e f _
  cases h : toggleVal (e v) f with
  | none =>
    rw [toggleVal_eq_none_iff] at h ⊢
    dsimp only [Function.comp_apply]; rw [withBotTopOrderIso_coe, hsum_up]
    rcases h with hv | ⟨u, hu, hnu⟩ | hs
    · exact Or.inl hv
    · rw [← withBotTopOrderIso_coe e v, ← map_upperCovers e (v : WithBotTop P),
        Finset.mem_map] at hu
      rcases hu with ⟨w, hw, rfl⟩; exact Or.inr (Or.inl ⟨w, hw, hnu⟩)
    · exact Or.inr (Or.inr hs)
  | some c =>
    obtain ⟨hu, hv, hs, rfl⟩ := toggleVal_eq_some_iff.mp h
    rw [toggleVal_eq_some_iff]
    refine ⟨hall.mpr hu, by simpa [withBotTopOrderIso_coe] using hv,
      by simpa [hsum_up] using hs, ?_⟩
    have hinv_v : invOfIsUnit (by simpa [withBotTopOrderIso_coe] using hv :
        IsUnit ((f ∘ withBotTopOrderIso e) (v : WithBotTop P))) = invOfIsUnit hv := by
      rw [invOfIsUnit_eq_iff]; simp [Function.comp_apply]
    have hinv_s : invOfIsUnit (by simpa [hsum_up] using hs :
        IsUnit (∑ u ∈ upperCovers (v : WithBotTop P),
          (invOpt (some ((f ∘ withBotTopOrderIso e) u))).getD 0)) = invOfIsUnit hs := by
      rw [invOfIsUnit_eq_iff]; simp only [Function.comp_apply]; rw [hsum_up, mul_invOfIsUnit]
    rw [hinv_v, hinv_s]; simp only [Function.comp_apply, hsum_low]

/-- Equivariance of `toggle` under order isomorphisms `e : P ≃o Q`. -/
theorem toggle_comp_withBotTop {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (v : P) (f : WithBotTop Q → K) :
    toggle v (f ∘ withBotTopOrderIso e) = (toggle (e v) f).map (· ∘ withBotTopOrderIso e) := by
  let _ := Classical.decEq (WithBotTop P); let _ := Classical.decEq (WithBotTop Q)
  unfold toggle; rw [toggleVal_comp_withBotTop, Option.map_map]
  cases toggleVal (e v) f with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Function.comp_def, Option.some.injEq]; funext x
    by_cases hx : x = (v : WithBotTop P)
    · subst hx; simp [Function.update_self]
    · have hex : withBotTopOrderIso e x ≠ ((e v : Q) : WithBotTop Q) := by
        rw [← withBotTopOrderIso_coe e v]; exact (withBotTopOrderIso e).injective.ne hx
      simp [Function.update_of_ne hx, Function.update_of_ne hex]

end Toggles

/-! ### Section 6: Birational rowmotion, implicit formula, and invertibility -/

section Rowmotion

variable {P K : Type*} [PartialOrder P] [Finite P] [Semiring K]

/-- Composition of toggles along a list `L : List P`, applied right-to-left
(`T_{v₁} ∘ ... ∘ T_{vₘ}`). -/
noncomputable def rowmotionList (L : List P) :
    (WithBotTop P → K) → Option (WithBotTop P → K) :=
  L.foldr (fun v acc ↦ pcomp (toggle v) acc) some

@[simp, grind =]
lemma rowmotionList_nil : rowmotionList ([] : List P) (K := K) = some := by rfl

@[simp, grind =]
lemma rowmotionList_cons (v : P) (L : List P) :
    rowmotionList (v :: L) (K := K) = pcomp (toggle v) (rowmotionList L) := by rfl

lemma rowmotionList_eq_pcompList (L : List P) :
    rowmotionList L (K := K) = pcompList (L.map toggle) := by
  induction L with | nil => rfl | cons v L ih => simp [rowmotionList_cons, ih]

lemma rowmotionList_append (L₁ L₂ : List P) :
    rowmotionList (L₁ ++ L₂) (K := K) = pcomp (rowmotionList L₁) (rowmotionList L₂) := by
  simp only [rowmotionList_eq_pcompList, List.map_append, pcompList_append]

private lemma rowmotionList_eq_of_linExtAdj {L₁ L₂ : List P} (h : LinExtAdj P L₁ L₂) :
    rowmotionList L₁ (K := K) = rowmotionList L₂ := by
  cases h with
  | swap pre post v w _ hvw hwv =>
    simp only [rowmotionList_append, rowmotionList_cons]
    rw [pcomp_assoc (toggle v), toggle_commute_of_incomp hvw hwv, ← pcomp_assoc]

/-- Invariance of `rowmotionList` under equivalence-closure of adjacent incomparable swaps. -/
theorem rowmotionList_eq_of_eqvGen {L₁ L₂ : List P}
    (h : Relation.EqvGen (LinExtAdj P) L₁ L₂) :
    rowmotionList L₁ (K := K) = rowmotionList L₂ := by
  induction h with
  | rel _ _ hxy => exact rowmotionList_eq_of_linExtAdj hxy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Independence of `rowmotionList L` from the choice of linear extension `L`. -/
theorem rowmotionList_eq_of_isLinExtList {L₁ L₂ : List P}
    (h₁ : IsLinExtList L₁) (h₂ : IsLinExtList L₂) :
    rowmotionList L₁ (K := K) = rowmotionList L₂ :=
  rowmotionList_eq_of_eqvGen (eqvGen_linExtAdj_of_isLinExtList h₁ h₂)

/-- Noncommutative birational rowmotion `R` on `P`-labelings valued in `K`. -/
noncomputable def rowmotion : (WithBotTop P → K) → Option (WithBotTop P → K) :=
  rowmotionList (Classical.choose (exists_isLinExtList P))

theorem rowmotion_eq_rowmotionList {L : List P} (hL : IsLinExtList L) :
    rowmotion (K := K) = rowmotionList L :=
  rowmotionList_eq_of_isLinExtList (Classical.choose_spec (exists_isLinExtList P)) hL

private lemma rowmotionList_apply_of_not_mem {L : List P} {x : WithBotTop P}
    (hx : ∀ v ∈ L, (v : WithBotTop P) ≠ x) {f g : WithBotTop P → K}
    (h : rowmotionList L f = some g) : g x = f x := by
  induction L generalizing g with
  | nil => simp only [rowmotionList_nil, Option.some.injEq] at h; subst h; rfl
  | cons v L ih =>
    simp only [rowmotionList_cons, pcomp_eq_some_iff] at h
    obtain ⟨f', hf', htoggle⟩ := h
    rw [toggle_apply_of_ne htoggle (hx v List.mem_cons_self).symm,
      ih (fun w hw ↦ hx w (List.mem_cons_of_mem v hw)) hf']

/-- Rowmotion fixes the bottom label `f ⊥`. -/
theorem rowmotion_apply_bot {f g : WithBotTop P → K} (h : rowmotion f = some g) :
    g ⊥ = f ⊥ := by
  obtain ⟨L, hL⟩ := exists_isLinExtList P
  rw [rowmotion_eq_rowmotionList hL] at h
  exact rowmotionList_apply_of_not_mem (fun v _ ↦ WithBotTop.coe_ne_bot v) h

/-- Rowmotion fixes the top label `f ⊤`. -/
theorem rowmotion_apply_top {f g : WithBotTop P → K} (h : rowmotion f = some g) :
    g ⊤ = f ⊤ := by
  obtain ⟨L, hL⟩ := exists_isLinExtList P
  rw [rowmotion_eq_rowmotionList hL] at h
  exact rowmotionList_apply_of_not_mem (fun v _ ↦ WithBotTop.coe_ne_top v) h

/-- Iterated rowmotion fixes the bottom label `f ⊥`. -/
theorem piterate_rowmotion_apply_bot :
    ∀ (l : ℕ) {f g : WithBotTop P → K}, piterate rowmotion l f = some g → g ⊥ = f ⊥
  | 0, _, _, h => by simp only [piterate_zero, Option.some.injEq] at h; subst h; rfl
  | l + 1, _, _, h => by
    simp only [piterate_succ, pcomp_eq_some_iff] at h
    obtain ⟨_, hf', hg⟩ := h
    rw [rowmotion_apply_bot hg, piterate_rowmotion_apply_bot l hf']

/-- Iterated rowmotion fixes the top label `f ⊤`. -/
theorem piterate_rowmotion_apply_top :
    ∀ (l : ℕ) {f g : WithBotTop P → K}, piterate rowmotion l f = some g → g ⊤ = f ⊤
  | 0, _, _, h => by simp only [piterate_zero, Option.some.injEq] at h; subst h; rfl
  | l + 1, _, _, h => by
    simp only [piterate_succ, pcomp_eq_some_iff] at h
    obtain ⟨_, hf', hg⟩ := h
    rw [rowmotion_apply_top hg, piterate_rowmotion_apply_top l hf']

private lemma rowmotion_split_at (v : P) {f g : WithBotTop P → K} (h : rowmotion f = some g) :
    ∃ (fA fB : WithBotTop P → K),
      toggle v fA = some fB ∧ fA (v : WithBotTop P) = f (v : WithBotTop P) ∧
      g (v : WithBotTop P) = fB (v : WithBotTop P) ∧
      (∀ u ∈ lowerCovers (v : WithBotTop P), fA u = f u) ∧
      (∀ u ∈ upperCovers (v : WithBotTop P), fA u = g u) := by
  obtain ⟨L, hL⟩ := exists_isLinExtList P
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hL.mem v)
  rw [rowmotion_eq_rowmotionList hL, rowmotionList_append, rowmotionList_cons,
    pcomp_eq_some_iff] at h
  obtain ⟨fB, hfB, hpre⟩ := h
  rw [pcomp_eq_some_iff] at hfB
  obtain ⟨fA, hfA, htoggle⟩ := hfB
  have hnd := hL.nodup; rw [List.nodup_append, List.nodup_cons] at hnd
  have hv_pre : v ∉ pre := fun hv ↦ hnd.2.2 v hv v List.mem_cons_self rfl
  refine ⟨fA, fB, htoggle,
    rowmotionList_apply_of_not_mem
      (fun w hw heq ↦ hnd.2.1.1 (by rwa [← WithBotTop.coe_injective heq])) hfA,
    rowmotionList_apply_of_not_mem
      (fun w hw heq ↦ hv_pre (by rwa [← WithBotTop.coe_injective heq])) hpre, ?_, ?_⟩
  · intro u hu; rw [mem_lowerCovers_iff] at hu
    refine rowmotionList_apply_of_not_mem (fun w hw heq ↦ ?_) hfA
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hpv : pre.length < (pre ++ v :: post).length := by simp
    have hi' : pre.length + 1 + i < (pre ++ v :: post).length := by simp; omega
    refine hL.not_lt_of_le (i := ⟨pre.length, hpv⟩) (j := ⟨pre.length + 1 + i, hi'⟩)
      (Fin.le_def.mpr (by simp; omega)) ?_
    simpa [List.getElem_append_right (by omega : pre.length ≤ pre.length + 1 + i),
      show pre.length + 1 + i - pre.length = i + 1 by omega] using
      ((coe_covBy_coe_iff _ _).mp (heq ▸ hu)).lt
  · intro u hu; rw [mem_upperCovers_iff] at hu
    have h_gb : g u = fB u := by
      refine rowmotionList_apply_of_not_mem (fun w hw heq ↦ ?_) hpre
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < (pre ++ v :: post).length := by simp; omega
      have hpv : pre.length < (pre ++ v :: post).length := by simp
      refine hL.not_lt_of_le (i := ⟨i, hi'⟩) (j := ⟨pre.length, hpv⟩)
        (Fin.le_def.mpr (by simp; omega)) ?_
      simpa [List.getElem_append_left hi] using ((coe_covBy_coe_iff _ _).mp (heq ▸ hu)).lt
    rw [h_gb, toggle_apply_of_ne htoggle hu.lt.ne']

/-- If `rowmotion f = some g`, every interior label `f v` (`v : P`) is a unit. -/
theorem isUnit_apply_of_rowmotion_eq_some {f g : WithBotTop P → K} (h : rowmotion f = some g)
    (v : P) : IsUnit (f (v : WithBotTop P)) := by
  obtain ⟨_, _, htoggle, hA_self, _, _, _⟩ := rowmotion_split_at v h
  rw [← hA_self]; exact isUnit_self_of_toggle_eq_some htoggle

/-- If `rowmotion f = some g`, every upper-cover label `g u` (`u ∈ upperCovers v`) is a unit. -/
theorem isUnit_upper_of_rowmotion_eq_some {f g : WithBotTop P → K} (h : rowmotion f = some g)
    {v : P} {u : WithBotTop P} (hu : u ∈ upperCovers (v : WithBotTop P)) : IsUnit (g u) := by
  obtain ⟨_, _, htoggle, _, _, _, hA_up⟩ := rowmotion_split_at v h
  rw [← hA_up u hu]; exact isUnit_upper_of_toggle_eq_some htoggle hu

/-- If `rowmotion f = some g`, the sum `∑ u ∈ upperCovers v, (g u)⁻¹` is a unit. -/
theorem isUnit_upperSum_of_rowmotion_eq_some {f g : WithBotTop P → K} (h : rowmotion f = some g)
    (v : P) : IsUnit (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (g u))).getD 0) := by
  obtain ⟨fA, _, htoggle, _, _, _, hA_up⟩ := rowmotion_split_at v h
  rw [show (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (g u))).getD 0) =
      ∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (fA u))).getD 0 from
    Finset.sum_congr rfl fun u hu ↦ by rw [hA_up u hu]]
  exact isUnit_upperSum_of_toggle_eq_some htoggle

/-- Implicit formula for birational rowmotion:
`(Rf)(v) = (∑ u ⋖ v, f u) * (f v)⁻¹ * (∑ u ⋗ v, ((Rf)(u))⁻¹)⁻¹`. -/
theorem rowmotion_apply_coe {f g : WithBotTop P → K} (h : rowmotion f = some g) (v : P) :
    g (v : WithBotTop P) =
      (∑ u ∈ lowerCovers (v : WithBotTop P), f u) *
        invOfIsUnit (isUnit_apply_of_rowmotion_eq_some h v) *
        invOfIsUnit (isUnit_upperSum_of_rowmotion_eq_some h v) := by
  obtain ⟨fA, fB, htoggle, hA_self, hB_self, hA_low, hA_up⟩ := rowmotion_split_at v h
  have hup : (∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (fA u))).getD 0) =
      ∑ u ∈ upperCovers (v : WithBotTop P), (invOpt (some (g u))).getD 0 :=
    Finset.sum_congr rfl fun u hu ↦ by rw [hA_up u hu]
  rw [hB_self, toggle_apply_self htoggle, Finset.sum_congr rfl hA_low]
  rw [show invOfIsUnit (isUnit_self_of_toggle_eq_some htoggle) =
      invOfIsUnit (isUnit_apply_of_rowmotion_eq_some h v) from by
        rw [invOfIsUnit_eq_iff, hA_self, mul_invOfIsUnit]]
  rw [show invOfIsUnit (isUnit_upperSum_of_toggle_eq_some htoggle) =
      invOfIsUnit (isUnit_upperSum_of_rowmotion_eq_some h v) from by
        rw [invOfIsUnit_eq_iff, hup, mul_invOfIsUnit]]

/-- If `rowmotion f ≠ none`, every interior label `f v` (`v : P`) is a unit. -/
theorem isUnit_apply_of_rowmotion_ne_none {f : WithBotTop P → K} (hf : rowmotion f ≠ none)
    (v : P) : IsUnit (f (v : WithBotTop P)) :=
  isUnit_apply_of_rowmotion_eq_some (Option.ne_none_iff_exists'.mp hf).choose_spec v

/-- If `P` is nonempty and `rowmotion f ≠ none`, then `f ⊤` is a unit. -/
theorem isUnit_top_of_rowmotion_ne_none [Nonempty P] {f : WithBotTop P → K}
    (hf : rowmotion f ≠ none) : IsUnit (f ⊤) := by
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hf
  obtain ⟨y, hy⟩ := Order.exists_isMax_of_finite P
  rw [← rowmotion_apply_top hg]
  exact isUnit_upper_of_rowmotion_eq_some hg
    (mem_upperCovers_iff.mpr ((coe_covBy_top_iff y).mpr hy))

/-- If `P` is nonempty and `piterate rowmotion 2 f ≠ none`, then both `f ⊥` and `f ⊤` are units.
-/
theorem isUnit_bot_top_of_piterate_rowmotion_two [Nonempty P] {f : WithBotTop P → K}
    (hf : piterate rowmotion 2 f ≠ none) : IsUnit (f ⊥) ∧ IsUnit (f ⊤) := by
  have hf1 : rowmotion f ≠ none := by simpa using piterate_ne_none_of_le (by omega : 1 ≤ 2) hf
  refine ⟨?_, isUnit_top_of_rowmotion_ne_none hf1⟩
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hf1
  have hg_ne : rowmotion g ≠ none := fun hnone ↦ hf (by simp [piterate_succ, pcomp, hg, hnone])
  obtain ⟨x, hx⟩ := Order.exists_isMin_of_finite P
  have himp := rowmotion_apply_coe hg x
  rw [lowerCovers_coe_of_isMin hx, Finset.sum_singleton] at himp
  have hfbot : f ⊥ = g (x : WithBotTop P) *
      (∑ u ∈ upperCovers (x : WithBotTop P), (invOpt (some (g u))).getD 0) *
      f (x : WithBotTop P) := by rw [himp]; simp [mul_assoc]
  rw [hfbot]
  exact ((isUnit_apply_of_rowmotion_ne_none hg_ne x).mul
    (isUnit_upperSum_of_rowmotion_eq_some hg x)).mul (isUnit_apply_of_rowmotion_eq_some hg x)

/-- If `rowmotion f = some g` and `v : P` is not minimal, then `g v` is a unit. -/
theorem isUnit_apply_of_not_isMin {f g : WithBotTop P → K} (hf : rowmotion f = some g)
    {v : P} (hv : ¬ IsMin v) : IsUnit (g (v : WithBotTop P)) := by
  obtain ⟨w, hw⟩ := exists_covBy_of_wellFoundedGT hv
  exact isUnit_upper_of_rowmotion_eq_some hf
    (mem_upperCovers_iff.mpr ((coe_covBy_coe_iff w v).mpr hw))

/-- If `P` is nonempty, `rowmotion f = some g`, and `f ⊥` is a unit, then `g x` is a unit for
every `x : WithBotTop P`. -/
theorem isUnit_rowmotion_apply [Nonempty P] {f g : WithBotTop P → K} (hf : rowmotion f = some g)
    (hbot : IsUnit (f ⊥)) (x : WithBotTop P) : IsUnit (g x) := by
  induction x using WithBotTop.rec with
  | bot => rw [rowmotion_apply_bot hf]; exact hbot
  | coe v =>
    by_cases hv : IsMin v
    · have himp := rowmotion_apply_coe hf v
      rw [lowerCovers_coe_of_isMin hv, Finset.sum_singleton] at himp
      rw [himp]; exact (hbot.mul (isUnit_invOfIsUnit _)).mul (isUnit_invOfIsUnit _)
    · exact isUnit_apply_of_not_isMin hf hv
  | top => rw [rowmotion_apply_top hf]; exact isUnit_top_of_rowmotion_ne_none (by simp [hf])

/-- Equivariance of `rowmotionList` under order isomorphisms `e : P ≃o Q`. -/
lemma rowmotionList_comp_withBotTop {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (L : List P) (f : WithBotTop Q → K) :
    rowmotionList L (f ∘ withBotTopOrderIso e) =
      (rowmotionList (L.map e) f).map (· ∘ withBotTopOrderIso e) := by
  induction L generalizing f with
  | nil => simp [rowmotionList_nil]
  | cons v L ih =>
    simp only [rowmotionList_cons, List.map_cons, pcomp_apply, ih]
    cases hL : rowmotionList (L.map e) f with
    | none => rfl | some g => exact toggle_comp_withBotTop e v g

/-- Equivariance of birational `rowmotion` under order isomorphisms `e : P ≃o Q`. -/
theorem rowmotion_comp_withBotTop {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (f : WithBotTop Q → K) :
    rowmotion (f ∘ withBotTopOrderIso e) = (rowmotion f).map (· ∘ withBotTopOrderIso e) := by
  obtain ⟨L, hL⟩ := exists_isLinExtList P
  rw [rowmotion_eq_rowmotionList hL, rowmotion_eq_rowmotionList (isLinExtList_map e hL),
    rowmotionList_comp_withBotTop]

/-- Equivariance of iterated birational `rowmotion` under order isomorphisms `e : P ≃o Q`. -/
theorem piterate_rowmotion_comp_withBotTop {Q : Type*} [PartialOrder Q] [Finite Q]
    (e : P ≃o Q) (n : ℕ) (f : WithBotTop Q → K) :
    piterate rowmotion n (f ∘ withBotTopOrderIso e) =
      (piterate rowmotion n f).map (· ∘ withBotTopOrderIso e) := by
  induction n generalizing f with
  | zero => simp [piterate_zero]
  | succ n ih =>
    simp only [piterate_succ, pcomp_apply, ih]
    cases h : piterate rowmotion n f with
    | none => rfl | some g => exact rowmotion_comp_withBotTop e g

end Rowmotion

end PaperLib.Combinatorics.BirationalRowmotion
