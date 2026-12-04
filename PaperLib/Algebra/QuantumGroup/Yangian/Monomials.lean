/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Representation
public import PaperLib.Algebra.QuantumGroup.Yangian.RootSystem
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Sum.Order

import TauCeti.Algebra.Lie.Presentation.Serre

/-!
# PBW Monomials, Base Cases, and Sharpness Counterexamples for Yangians

This file defines Levendorskii's PBW generator index type `PbwGenIndex`, canonical block linear
order `PbwGenIndex.stdLinearOrder`, indexed PBW generators `pbwGen`, and ordered PBW monomials
`pbwMonomial`.

Under standard Lean axioms it proves the empty-index PBW basis (`pbwBasisOfIsEmpty`), ordered PBW
spanning for
`YangianSl2` (`sl2OrderedPbwSpan_eq_top`), and hypothesis-sharpness counterexamples on
`(CartanMatrix.A 2, ![1, 2])` refuting PBW linear independence
(`not_linearIndependent_pbwMonomial_a2_nonsymmetrizing`) and Verma nonvanishing
(`vermaGen_eq_zero_a2_nonsymmetrizing`) when the symmetrizability condition is omitted.

## Main declarations

* `Yangian.PbwGenIndex`, `Yangian.PbwGenIndex.stdLinearOrder`, `Yangian.pbwGen`,
  `Yangian.pbwMonomial`: PBW generator indices, canonical block linear order, root-vector PBW
  generators, and ordered PBW monomials.
* `Yangian.pbwMonomial_add_of_lt`, `Yangian.pbwMonomial_mul_hGen_of_support_hGen`,
  `Yangian.pbwMonomial_mem_subPos`, `Yangian.pbwMonomial_mem_subNeg`,
  `Yangian.pbwMonomial_mem_subZero`: structural multiplication and triangular-subalgebra lemmas.
* `Yangian.pbwBasisOfIsEmpty`, `Yangian.sl2OrderedPbwSpan_eq_top`: standard Lean axioms PBW base
  cases.
* `Yangian.isFiniteCartan_a2`, `Yangian.not_linearIndependent_pbwMonomial_a2_nonsymmetrizing`,
  `Yangian.vermaGen_eq_zero_a2_nonsymmetrizing`: sharpness counterexamples (under standard Lean
  axioms) without
  symmetrizability.
-/

public section

namespace Yangian

open Matrix

/-! ### PBW Generator Indices and Ordered PBW Monomials -/

section PbwMonomials

/-- Index type for Levendorskii's PBW generators: positive root vectors `.xPos α r`, negative root
vectors `.xNeg α r`, and Cartan generators `.hGen i r`. -/
inductive PbwGenIndex (R ι : Type*)
  | xPos (α : R) (r : ℕ)
  | xNeg (α : R) (r : ℕ)
  | hGen (i : ι) (r : ℕ)
  deriving DecidableEq

/-- Tag embedding `PbwGenIndex R ι` into the lexicographic product
`Fin 3 ×ₗ ((R ⊕ₗ ι) ×ₗ ℕ)` with block order `.xNeg < .hGen < .xPos` and increasing degree `r`. -/
def PbwGenIndex.stdTag {R ι : Type*} : PbwGenIndex R ι → Fin 3 ×ₗ ((R ⊕ₗ ι) ×ₗ ℕ)
  | .xNeg α r => toLex (0, toLex (toLex (Sum.inl α), r))
  | .hGen i r => toLex (1, toLex (toLex (Sum.inr i), r))
  | .xPos α r => toLex (2, toLex (toLex (Sum.inl α), r))

theorem PbwGenIndex.stdTag_injective {R ι : Type*} :
    Function.Injective (PbwGenIndex.stdTag (R := R) (ι := ι)) := by
  intro x y h
  cases x <;> cases y <;> dsimp only [PbwGenIndex.stdTag] at h
  all_goals
    have h1 := Prod.mk.inj (toLex.injective h)
    try exact absurd h1.1 (by decide)
  all_goals
    have h2 := Prod.mk.inj (toLex.injective h1.2)
    have h3 := toLex.injective h2.1
    cases h3; cases h2.2; rfl

/-- Standard block linear order on `PbwGenIndex R ι` induced by `LinearOrder R` and
`LinearOrder ι`, placing `.xNeg < .hGen < .xPos` and ordering same-root/vertex generators by `r`. -/
@[instance_reducible]
def PbwGenIndex.stdLinearOrder (R ι : Type*) [LinearOrder R] [LinearOrder ι] :
    LinearOrder (PbwGenIndex R ι) :=
  LinearOrder.lift' PbwGenIndex.stdTag PbwGenIndex.stdTag_injective

theorem PbwGenIndex.stdLinearOrder_lt_iff {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (x y : PbwGenIndex R ι) :
    (PbwGenIndex.stdLinearOrder R ι).lt x y ↔ PbwGenIndex.stdTag x < PbwGenIndex.stdTag y := by
  rfl

theorem PbwGenIndex.stdLinearOrder_xNeg_lt_hGen {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (α : R) (r : ℕ) (i : ι) (s : ℕ) :
    (PbwGenIndex.stdLinearOrder R ι).lt (.xNeg α r) (.hGen i s) := by
  rw [PbwGenIndex.stdLinearOrder_lt_iff, PbwGenIndex.stdTag, PbwGenIndex.stdTag]
  exact Prod.Lex.left _ _ (by decide)

theorem PbwGenIndex.stdLinearOrder_xNeg_lt_xPos {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (α : R) (r : ℕ) (β : R) (s : ℕ) :
    (PbwGenIndex.stdLinearOrder R ι).lt (.xNeg α r) (.xPos β s) := by
  rw [PbwGenIndex.stdLinearOrder_lt_iff, PbwGenIndex.stdTag, PbwGenIndex.stdTag]
  exact Prod.Lex.left _ _ (by decide)

theorem PbwGenIndex.stdLinearOrder_hGen_lt_xPos {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (i : ι) (r : ℕ) (α : R) (s : ℕ) :
    (PbwGenIndex.stdLinearOrder R ι).lt (.hGen i r) (.xPos α s) := by
  rw [PbwGenIndex.stdLinearOrder_lt_iff, PbwGenIndex.stdTag, PbwGenIndex.stdTag]
  exact Prod.Lex.left _ _ (by decide)

theorem PbwGenIndex.stdLinearOrder_xNeg_lt_xNeg {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (α : R) {r s : ℕ} (hrs : r < s) :
    (PbwGenIndex.stdLinearOrder R ι).lt (.xNeg α r) (.xNeg α s) := by
  rw [PbwGenIndex.stdLinearOrder_lt_iff, PbwGenIndex.stdTag, PbwGenIndex.stdTag]
  exact Prod.Lex.right _ (Prod.Lex.right _ hrs)

theorem PbwGenIndex.stdLinearOrder_hGen_lt_hGen {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (i : ι) {r s : ℕ} (hrs : r < s) :
    (PbwGenIndex.stdLinearOrder R ι).lt (.hGen i r) (.hGen i s) := by
  rw [PbwGenIndex.stdLinearOrder_lt_iff, PbwGenIndex.stdTag, PbwGenIndex.stdTag]
  exact Prod.Lex.right _ (Prod.Lex.right _ hrs)

theorem PbwGenIndex.stdLinearOrder_xPos_lt_xPos {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (α : R) {r s : ℕ} (hrs : r < s) :
    (PbwGenIndex.stdLinearOrder R ι).lt (.xPos α r) (.xPos α s) := by
  rw [PbwGenIndex.stdLinearOrder_lt_iff, PbwGenIndex.stdTag, PbwGenIndex.stdTag]
  exact Prod.Lex.right _ (Prod.Lex.right _ hrs)

/-- Evaluation of a PBW generator index in `Yangian A d` for chosen raising/lowering root-vector
decompositions `Lpos, Lneg : R → ℕ → List (ι × ℕ)`. -/
def pbwGen {R ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (Lpos Lneg : R → ℕ → List (ι × ℕ)) : PbwGenIndex R ι → Yangian A d
  | .xPos α r => rootBracketPos A d (Lpos α r)
  | .xNeg α r => rootBracketNeg A d (Lneg α r)
  | .hGen i r => hGen A d i r

@[simp] theorem pbwGen_xPos {R ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (Lpos Lneg : R → ℕ → List (ι × ℕ)) (α : R) (r : ℕ) :
    pbwGen A d Lpos Lneg (.xPos α r) = rootBracketPos A d (Lpos α r) := by rfl

@[simp] theorem pbwGen_xNeg {R ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (Lpos Lneg : R → ℕ → List (ι × ℕ)) (α : R) (r : ℕ) :
    pbwGen A d Lpos Lneg (.xNeg α r) = rootBracketNeg A d (Lneg α r) := by rfl

@[simp] theorem pbwGen_hGen {R ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (Lpos Lneg : R → ℕ → List (ι × ℕ)) (i : ι) (r : ℕ) :
    pbwGen A d Lpos Lneg (.hGen i r) = hGen A d i r := by rfl

/-- Ordered PBW monomial in `Yangian A d` associated to a finitely supported exponent function
`m : PbwGenIndex R ι →₀ ℕ` with respect to `[LinearOrder (PbwGenIndex R ι)]`. -/
def pbwMonomial {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    (m : PbwGenIndex R ι →₀ ℕ) : Yangian A d :=
  ((m.support.sort (· ≤ ·)).map fun g ↦ pbwGen A d Lpos Lneg g ^ m g).prod

theorem pbwMonomial_def {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    (m : PbwGenIndex R ι →₀ ℕ) :
    pbwMonomial A d Lpos Lneg m =
      ((m.support.sort (· ≤ ·)).map fun g ↦ pbwGen A d Lpos Lneg g ^ m g).prod := by rfl

@[simp] theorem pbwMonomial_zero {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ)) :
    pbwMonomial A d Lpos Lneg 0 = 1 := by
  simp [pbwMonomial]

@[simp] theorem pbwMonomial_single {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    (g : PbwGenIndex R ι) (n : ℕ) :
    pbwMonomial A d Lpos Lneg (Finsupp.single g n) = pbwGen A d Lpos Lneg g ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hsupp : (Finsupp.single g n).support = {g} := by
      ext x
      by_cases hx : x = g
      · subst hx; simp [hn]
      · simp [hx, Finsupp.single_eq_of_ne hx]
    simp [pbwMonomial, hsupp]

/-- Multiplicativity of `pbwMonomial` when every generator in `m₁.support` strictly precedes every
generator in `m₂.support`. -/
theorem pbwMonomial_add_of_lt {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {m₁ m₂ : PbwGenIndex R ι →₀ ℕ}
    (hlt : ∀ g₁ ∈ m₁.support, ∀ g₂ ∈ m₂.support, g₁ < g₂) :
    pbwMonomial A d Lpos Lneg (m₁ + m₂) =
      pbwMonomial A d Lpos Lneg m₁ * pbwMonomial A d Lpos Lneg m₂ := by
  have hdisj : Disjoint m₁.support m₂.support :=
    Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ (lt_irrefl g (hlt g hg₁ g hg₂)).elim
  have hsupp : (m₁ + m₂).support = m₁.support ∪ m₂.support :=
    Finsupp.support_add_eq hdisj
  let l₁ := m₁.support.sort (· ≤ ·)
  let l₂ := m₂.support.sort (· ≤ ·)
  have hnodup : (l₁ ++ l₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact lt_irrefl a (hlt a ((Finset.mem_sort _).mp ha) a ((Finset.mem_sort _).mp hb))
  have hpair : (l₁ ++ l₂).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb ↦ ?_⟩
    exact (hlt a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)).le
  have htoFinset : (l₁ ++ l₂).toFinset = m₁.support ∪ m₂.support := by
    ext g; simp [l₁, l₂]
  have hsort : (m₁.support ∪ m₂.support).sort (· ≤ ·) = l₁ ++ l₂ := by
    rw [← htoFinset]
    exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rw [pbwMonomial_def, pbwMonomial_def, pbwMonomial_def, hsupp, hsort, List.map_append,
    List.prod_append]
  congr 2
  · refine List.map_congr_left fun g hg ↦ ?_
    have hg₂ : m₂ g = 0 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp hdisj ((Finset.mem_sort _).mp hg))
    simp [hg₂]
  · refine List.map_congr_left fun g hg ↦ ?_
    have hg₁ : m₁ g = 0 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp hdisj ((Finset.mem_sort _).mp hg))
    simp [hg₁]

/-- Multiplying a pure-Cartan `pbwMonomial` by `hGen A d i r` shifts its exponent by
`Finsupp.single (.hGen i r) 1`. -/
theorem pbwMonomial_mul_hGen_of_support_hGen {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {m : PbwGenIndex R ι →₀ ℕ} (hm : ∀ g ∈ m.support, ∃ j s, g = .hGen j s)
    (i : ι) (r : ℕ) :
    pbwMonomial A d Lpos Lneg m * hGen A d i r =
      pbwMonomial A d Lpos Lneg (m + Finsupp.single (.hGen i r) 1) := by
  let g₀ : PbwGenIndex R ι := .hGen i r
  have hcomm : ∀ g ∈ m.support, Commute (pbwGen A d Lpos Lneg g) (hGen A d i r) := by
    intro g hg
    obtain ⟨j, s, rfl⟩ := hm g hg
    exact hGen_mul_hGen j i s r
  by_cases hg₀ : g₀ ∈ m.support
  · have hsupp : (m + Finsupp.single g₀ 1).support = m.support := by
      ext g
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
      by_cases hg : g = g₀
      · subst hg
        have hm0 : m g₀ ≠ 0 := Finsupp.mem_support_iff.mp hg₀
        simp [hm0]
      · simp [Finsupp.single_eq_of_ne hg]
    rw [pbwMonomial_def, pbwMonomial_def, hsupp]
    have hlmem : g₀ ∈ m.support.sort (· ≤ ·) := (Finset.mem_sort _).mpr hg₀
    have hnodup : (m.support.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hcommL : ∀ g ∈ m.support.sort (· ≤ ·),
        Commute (pbwGen A d Lpos Lneg g) (hGen A d i r) :=
      fun g hg ↦ hcomm g ((Finset.mem_sort _).mp hg)
    revert hlmem hnodup hcommL
    generalize m.support.sort (· ≤ ·) = l
    intro hlmem hnodup hcommL
    induction l with
    | nil => cases hlmem
    | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hlmem with rfl | hrest
      · simp only [List.map_cons, List.prod_cons, Finsupp.add_apply]
        have hcommRest : Commute
            ((rest.map fun g ↦ pbwGen A d Lpos Lneg g ^ m g).prod) (hGen A d i r) :=
          Commute.list_prod_left _ _ fun y hy ↦ by
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
            exact (hcommL g (List.mem_cons_of_mem _ hg)).pow_left _
        have hmapRest : (rest.map fun g ↦
            pbwGen A d Lpos Lneg g ^ (m g + Finsupp.single g₀ 1 g)) =
            rest.map fun g ↦ pbwGen A d Lpos Lneg g ^ m g :=
          List.map_congr_left fun g hg ↦ by
            have hne : g ≠ g₀ := fun heq ↦ hnodup.1 (heq ▸ hg)
            simp [Finsupp.single_eq_of_ne hne]
        rw [hmapRest, mul_assoc, hcommRest.eq, ← mul_assoc]
        dsimp only [g₀]
        rw [Finsupp.single_eq_same, pbwGen_hGen, ← pow_succ]
      · simp only [List.map_cons, List.prod_cons]
        have hne : a ≠ g₀ := fun heq ↦ hnodup.1 (heq ▸ hrest)
        rw [mul_assoc, ih hrest hnodup.2 (fun g hg ↦ hcommL g (List.mem_cons_of_mem _ hg))]
        simp [g₀, Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
  · have hsupp : (m + Finsupp.single g₀ 1).support = insert g₀ m.support := by
      ext g
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases hg : g = g₀
      · subst hg; simp [Finsupp.notMem_support_iff.mp hg₀]
      · simp [hg, Finsupp.single_eq_of_ne hg]
    let l := m.support.sort (· ≤ ·)
    let l₁ := l.filter (· < g₀)
    let l₂ := l.filter (g₀ < ·)
    have hl_eq : l = l₁ ++ l₂ := by
      have hpair : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hnotmem : g₀ ∉ l := mt (Finset.mem_sort _).mp hg₀
      clear_value l; clear hsupp
      induction l with
      | nil => rfl
      | cons a rest ih =>
        rw [List.pairwise_cons] at hpair
        have ha_ne : a ≠ g₀ := fun heq ↦ hnotmem (heq ▸ List.mem_cons_self)
        have hrest_not : g₀ ∉ rest := fun hm' ↦ hnotmem (List.mem_cons_of_mem _ hm')
        rcases lt_or_gt_of_ne ha_ne with hlt | hgt
        · simp only [l₁, l₂, List.filter_cons, decide_eq_true hlt,
            decide_eq_false (not_lt.mpr hlt.le), Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact congr_arg (a :: ·) (ih hpair.2 hrest_not)
        · have hall : ∀ b ∈ rest, g₀ < b := fun b hb ↦ lt_of_lt_of_le hgt (hpair.1 b hb)
          have hf1 : rest.filter (· < g₀) = [] :=
            List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [not_lt.mpr (hall b hb).le]
          have hf2 : rest.filter (g₀ < ·) = rest :=
            List.filter_eq_self.mpr fun b hb ↦ decide_eq_true (hall b hb)
          simp [l₁, l₂, decide_eq_false (not_lt.mpr hgt.le), decide_eq_true hgt, hf1, hf2]
    have hsort_ins : (insert g₀ m.support).sort (· ≤ ·) = l₁ ++ g₀ :: l₂ := by
      have hnodup : (l₁ ++ g₀ :: l₂).Nodup := by
        have hlnodup : l.Nodup := Finset.sort_nodup _ _
        rw [hl_eq, List.nodup_append] at hlnodup
        rw [List.nodup_append, List.nodup_cons]
        refine ⟨hlnodup.1, ⟨fun hm' ↦ hg₀ ((Finset.mem_sort _).mp (List.mem_of_mem_filter hm')),
          hlnodup.2.1⟩, fun a ha b hb hab ↦ ?_⟩
        subst hab
        rcases List.mem_cons.mp hb with rfl | hb₂
        · exact hg₀ ((Finset.mem_sort _).mp (List.mem_of_mem_filter ha))
        · exact hlnodup.2.2 a ha a hb₂ rfl
      have hpair : (l₁ ++ g₀ :: l₂).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨(Finset.pairwise_sort _ _).filter _, ⟨fun b hb ↦ ?_,
          (Finset.pairwise_sort _ _).filter _⟩, fun a ha b hb ↦ ?_⟩
        · exact (of_decide_eq_true (List.mem_filter.mp hb).2).le
        · have ha' : a < g₀ := of_decide_eq_true (List.mem_filter.mp ha).2
          rcases List.mem_cons.mp hb with rfl | hb₂
          · exact ha'.le
          · exact (ha'.trans (of_decide_eq_true (List.mem_filter.mp hb₂).2)).le
      have htoFinset : (l₁ ++ g₀ :: l₂).toFinset = insert g₀ m.support := by
        ext g
        simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
          List.mem_toFinset]
        by_cases hgg : g = g₀
        · subst hgg; simp
        · simp only [hgg, false_or]
          have hlmem : g ∈ l ↔ g ∈ m.support := Finset.mem_sort _
          rw [← hlmem, hl_eq, List.mem_append]
      rw [← htoFinset]
      exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
    rw [pbwMonomial_def, pbwMonomial_def, hsupp, hsort_ins]
    change (l.map fun g ↦ pbwGen A d Lpos Lneg g ^ m g).prod * hGen A d i r = _
    rw [hl_eq, List.map_append, List.prod_append, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons]
    have hcomm2 : Commute ((l₂.map fun g ↦ pbwGen A d Lpos Lneg g ^ m g).prod) (hGen A d i r) :=
      Commute.list_prod_left _ _ fun y hy ↦ by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
        exact (hcomm g ((Finset.mem_sort _).mp (List.mem_of_mem_filter hg))).pow_left _
    have hm1 : (l₁.map fun g ↦ pbwGen A d Lpos Lneg g ^
        ((m + Finsupp.single g₀ 1 : PbwGenIndex R ι →₀ ℕ) g)) =
        l₁.map fun g ↦ pbwGen A d Lpos Lneg g ^ m g :=
      List.map_congr_left fun g hg ↦ by
        have hlt : g < g₀ := of_decide_eq_true (List.mem_filter.mp hg).2
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hlt.ne]
    have hm2 : (l₂.map fun g ↦ pbwGen A d Lpos Lneg g ^
        ((m + Finsupp.single g₀ 1 : PbwGenIndex R ι →₀ ℕ) g)) =
        l₂.map fun g ↦ pbwGen A d Lpos Lneg g ^ m g :=
      List.map_congr_left fun g hg ↦ by
        have hgt : g₀ < g := of_decide_eq_true (List.mem_filter.mp hg).2
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hgt.ne']
    have hm0 : ((m + Finsupp.single g₀ 1 : PbwGenIndex R ι →₀ ℕ) g₀) = 1 := by
      simp [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hg₀]
    rw [hm1, hm2, hm0, pow_one, mul_assoc, hcomm2.eq]
    simp [g₀]

theorem rootBracketPos_mem_subPos {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    ∀ L : List (ι × ℕ), rootBracketPos A d L ∈ subPos A d
  | [] => by rw [rootBracketPos_nil]; exact (subPos A d).zero_mem
  | [(i, r)] => by rw [rootBracketPos_singleton]; exact xPos_mem_subPos i r
  | (i, r) :: p :: rest => by
      rw [rootBracketPos_cons_cons]
      have hx : xPos A d i r ∈ subPos A d := xPos_mem_subPos i r
      have hrest := rootBracketPos_mem_subPos A d (p :: rest)
      exact (subPos A d).sub_mem ((subPos A d).mul_mem hx hrest) ((subPos A d).mul_mem hrest hx)

theorem rootBracketNeg_mem_subNeg {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    ∀ L : List (ι × ℕ), rootBracketNeg A d L ∈ subNeg A d
  | [] => by rw [rootBracketNeg_nil]; exact (subNeg A d).zero_mem
  | [(i, r)] => by rw [rootBracketNeg_singleton]; exact xNeg_mem_subNeg i r
  | (i, r) :: p :: rest => by
      rw [rootBracketNeg_cons_cons]
      have hx : xNeg A d i r ∈ subNeg A d := xNeg_mem_subNeg i r
      have hrest := rootBracketNeg_mem_subNeg A d (p :: rest)
      exact (subNeg A d).sub_mem ((subNeg A d).mul_mem hx hrest) ((subNeg A d).mul_mem hrest hx)

/-- Pure `.xPos` PBW monomials lie in `subPos A d`. -/
theorem pbwMonomial_mem_subPos {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {m : PbwGenIndex R ι →₀ ℕ} (hm : ∀ g ∈ m.support, ∃ α r, g = .xPos α r) :
    pbwMonomial A d Lpos Lneg m ∈ subPos A d := by
  rw [pbwMonomial_def]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨α, r, rfl⟩ := hm g ((Finset.mem_sort _).mp hg)
  exact (subPos A d).pow_mem (rootBracketPos_mem_subPos A d (Lpos α r)) _

/-- Pure `.xNeg` PBW monomials lie in `subNeg A d`. -/
theorem pbwMonomial_mem_subNeg {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {m : PbwGenIndex R ι →₀ ℕ} (hm : ∀ g ∈ m.support, ∃ α r, g = .xNeg α r) :
    pbwMonomial A d Lpos Lneg m ∈ subNeg A d := by
  rw [pbwMonomial_def]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨α, r, rfl⟩ := hm g ((Finset.mem_sort _).mp hg)
  exact (subNeg A d).pow_mem (rootBracketNeg_mem_subNeg A d (Lneg α r)) _

/-- Pure `.hGen` PBW monomials lie in `subZero A d`. -/
theorem pbwMonomial_mem_subZero {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {m : PbwGenIndex R ι →₀ ℕ} (hm : ∀ g ∈ m.support, ∃ i r, g = .hGen i r) :
    pbwMonomial A d Lpos Lneg m ∈ subZero A d := by
  rw [pbwMonomial_def]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, r, rfl⟩ := hm g ((Finset.mem_sort _).mp hg)
  exact (subZero A d).pow_mem (hGen_mem_subZero i r) _

end PbwMonomials

/-! ### PBW Base Cases (under standard Lean axioms)-/

section PbwBaseCases

/-- When `IsEmpty ι`, `Yangian A d` is canonically `ℂ`-isomorphic to `ℂ`. -/
noncomputable def algEquivComplexOfIsEmpty {ι : Type*} [IsEmpty ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) : Yangian A d ≃ₐ[ℂ] ℂ :=
  AlgEquiv.ofAlgHom
    (lift (fun i ↦ (IsEmpty.false i).elim) (fun i ↦ (IsEmpty.false i).elim)
      (fun i ↦ (IsEmpty.false i).elim)
      (fun i ↦ (IsEmpty.false i).elim) (fun i ↦ (IsEmpty.false i).elim)
      (fun i ↦ (IsEmpty.false i).elim) (fun i ↦ (IsEmpty.false i).elim)
      (fun i ↦ (IsEmpty.false i).elim) (fun i ↦ (IsEmpty.false i).elim)
      (fun {i} ↦ (IsEmpty.false i).elim) (fun i ↦ (IsEmpty.false i).elim)
      (fun i ↦ (IsEmpty.false i).elim) (fun {i} ↦ (IsEmpty.false i).elim)
      (fun {i} ↦ (IsEmpty.false i).elim))
    (Algebra.ofId ℂ (Yangian A d))
    (AlgHom.ext fun c ↦ by simp)
    (hom_ext (fun i ↦ (IsEmpty.false i).elim) (fun i ↦ (IsEmpty.false i).elim)
      (fun i ↦ (IsEmpty.false i).elim))

/-- Base case (under standard Lean axioms) of Levendorskii's PBW theorem when `IsEmpty ι`: the
  ordered PBW monomials
(consisting solely of the empty product `1`) form a `ℂ`-basis of `Yangian A d`. -/
noncomputable def pbwBasisOfIsEmpty {ι : Type*} [DecidableEq ι] [IsEmpty ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ)
    [LinearOrder (PbwGenIndex (PosRoot A) ι)]
    (Lpos Lneg : PosRoot A → ℕ → List (ι × ℕ)) :
    Module.Basis (PbwGenIndex (PosRoot A) ι →₀ ℕ) ℂ (Yangian A d) := by
  have hemptyPos : IsEmpty (PosRoot A) :=
    ⟨fun α ↦ (isPosRoot_iff.mp α.2).1 (Finsupp.ext fun i ↦ (IsEmpty.false i).elim)⟩
  have _ : IsEmpty (PbwGenIndex (PosRoot A) ι) :=
    ⟨fun g ↦ match g with
      | .xPos α _ => hemptyPos.false α
      | .xNeg α _ => hemptyPos.false α
      | .hGen i _ => IsEmpty.false i⟩
  refine Module.Basis.mk (v := pbwMonomial A d Lpos Lneg) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ m : PbwGenIndex (PosRoot A) ι →₀ ℕ, c m • pbwMonomial A d Lpos Lneg m =
        c 0 • 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]; simp
    rw [h0] at hc
    have hc' := congr_arg (algEquivComplexOfIsEmpty A d) hc
    simp only [map_smul, map_one, smul_eq_mul, mul_one, map_zero] at hc'
    intro m
    rw [Subsingleton.elim m 0]
    exact hc'
  · intro x _
    have hx : x = (algEquivComplexOfIsEmpty A d x) • pbwMonomial A d Lpos Lneg 0 := by
      apply (algEquivComplexOfIsEmpty A d).injective
      simp
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

private theorem sl2_same_comm_telescoping {x : ℕ → YangianSl2} {α : ℂ}
    (hstep : ∀ r s : ℕ,
      (x (r + 1) * x s - x s * x (r + 1)) - (x r * x (s + 1) - x (s + 1) * x r) =
        α • (x r * x s + x s * x r))
    {a b n : ℕ} (hab : a + b = n + 1) :
    x a * x b - x b * x a =
      -(α / 2) • ∑ k ∈ Finset.range (n + 1), (x k * x (n - k) + x (n - k) * x k) +
        α • ∑ k ∈ Finset.range a, (x k * x (n - k) + x (n - k) * x k) := by
  let c : ℕ → YangianSl2 := fun k ↦ x k * x (n + 1 - k) - x (n + 1 - k) * x k
  let s : ℕ → YangianSl2 := fun k ↦ x k * x (n - k) + x (n - k) * x k
  have hteles : ∀ m ≤ n + 1, c m - c 0 = α • ∑ k ∈ Finset.range m, s k := fun m _ ↦ by
    rw [← Finset.sum_range_sub c m, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simpa only [c, s, show n + 1 - (k + 1) = n - k by omega,
      show n + 1 - k = (n - k) + 1 by omega] using hstep k (n - k)
  have hc0 : c 0 = -(α / 2) • ∑ k ∈ Finset.range (n + 1), s k := by
    have htot := hteles (n + 1) le_rfl
    rw [show c (n + 1) = -c 0 by simp only [c, Nat.sub_self, Nat.sub_zero, neg_sub]] at htot
    have htwo : (-2 : ℂ) • c 0 = α • ∑ k ∈ Finset.range (n + 1), s k :=
      (by module : (-2 : ℂ) • c 0 = -c 0 - c 0).trans htot
    calc c 0 = (-2 : ℂ)⁻¹ • ((-2 : ℂ) • c 0) := by
            rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      _ = -(α / 2) • ∑ k ∈ Finset.range (n + 1), s k := by rw [htwo, smul_smul]; congr 1; ring
  calc x a * x b - x b * x a = c a := by rw [show b = n + 1 - a by omega]
    _ = c 0 + (c a - c 0) := by abel
    _ = _ := by rw [hteles a (by omega), hc0]

private def listInversions : List ℕ → ℕ
  | [] => 0
  | r :: rest => (rest.filter (· < r)).length + listInversions rest

private theorem filter_lt_perm {u v : List ℕ} (h : u.Perm v) (r : ℕ) :
    (u.filter (· < r)).length = (v.filter (· < r)).length :=
  (h.filter _).length_eq

private theorem listInversions_swap_gt :
    ∀ (u : List ℕ) (a b : ℕ) (v : List ℕ), b < a →
      listInversions (u ++ b :: a :: v) < listInversions (u ++ a :: b :: v)
  | [], a, b, v, hba => by
      simp only [List.nil_append, listInversions, List.filter_cons, decide_eq_true hba,
        decide_eq_false (not_lt.mpr hba.le), Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
  | c :: rest, a, b, v, hba => by
      have ih := listInversions_swap_gt rest a b v hba
      have hperm : (rest ++ b :: a :: v).Perm (rest ++ a :: b :: v) :=
        List.Perm.append_left rest (List.Perm.swap a b v)
      simp only [List.cons_append, listInversions, filter_lt_perm hperm c]
      omega

private theorem exists_adj_gt_of_not_pairwise :
    ∀ l : List ℕ, ¬ l.Pairwise (· ≤ ·) → ∃ u a b v, b < a ∧ l = u ++ a :: b :: v
  | [], h => (h .nil).elim
  | [_], h => (h (List.pairwise_singleton _ _)).elim
  | a :: b :: rest, h => by
      by_cases hab : a ≤ b
      · have hrest : ¬ (b :: rest).Pairwise (· ≤ ·) := fun hp ↦
          h (List.pairwise_cons.mpr ⟨fun c hc ↦ by
            rcases List.mem_cons.mp hc with rfl | hcr
            · exact hab
            · exact hab.trans ((List.pairwise_cons.mp hp).1 c hcr), hp⟩)
        obtain ⟨u, x, y, v, hxy, heq⟩ := exists_adj_gt_of_not_pairwise (b :: rest) hrest
        exact ⟨a :: u, x, y, v, hxy, by rw [List.cons_append, heq]⟩
      · exact ⟨[], a, b, rest, not_le.mp hab, rfl⟩

private theorem sorted_list_prod_mem_finsupp_span (x : ℕ → YangianSl2) :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
      (l.map x).prod ∈ Submodule.span ℂ
        (Set.range fun m : ℕ →₀ ℕ ↦ ((m.support.sort (· ≤ ·)).map fun r ↦ x r ^ m r).prod) := by
  have hmem : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) → ∃ m : ℕ →₀ ℕ,
      (∀ r ∈ m.support, r ∈ l) ∧
      ((m.support.sort (· ≤ ·)).map fun r ↦ x r ^ m r).prod = (l.map x).prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, fun r hr ↦ by simp at hr, by simp⟩
    | cons a rest ih =>
      intro hp
      rw [List.pairwise_cons] at hp
      obtain ⟨m, hml, hprod⟩ := ih hp.2
      let m' : ℕ →₀ ℕ := Finsupp.single a 1 + m
      refine ⟨m', fun r hr ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_add hr) with ha | hm
        · have hra : r = a := by simpa using Finsupp.support_single_subset ha
          exact hra ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hml r hm)
      · by_cases ha : a ∈ m.support
        · have hsupp : m'.support = m.support := by
            ext r; simp only [m', Finsupp.mem_support_iff, Finsupp.add_apply]
            by_cases hra : r = a
            · subst hra
              have hm0 : m r ≠ 0 := Finsupp.mem_support_iff.mp ha
              omega
            · simp [Finsupp.single_eq_of_ne hra]
          have hsort_ne : m.support.sort (· ≤ ·) ≠ [] := by
            intro hnil
            have := (Finset.mem_sort (· ≤ ·)).mpr ha
            rw [hnil] at this; cases this
          rcases List.exists_cons_of_ne_nil hsort_ne with ⟨b, tail, hbt⟩
          have hba : b = a := by
            have hb_mem : b ∈ m.support := (Finset.mem_sort (· ≤ ·)).mp (hbt ▸ List.mem_cons_self)
            have hab_le : a ≤ b := hp.1 b (hml b hb_mem)
            have hpair_s := Finset.pairwise_sort m.support (· ≤ ·)
            rw [hbt, List.pairwise_cons] at hpair_s
            have ha_mem : a ∈ b :: tail := hbt ▸ (Finset.mem_sort (· ≤ ·)).mpr ha
            rcases List.mem_cons.mp ha_mem with rfl | hat
            · rfl
            · exact le_antisymm (hpair_s.1 a hat) hab_le
          subst hba
          have hnodup : (b :: tail).Nodup := hbt ▸ Finset.sort_nodup m.support (· ≤ ·)
          rw [List.nodup_cons] at hnodup
          rw [hsupp, hbt, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← hprod,
            hbt, List.map_cons, List.prod_cons]
          have htail : (tail.map fun r ↦ x r ^ m' r) = tail.map fun r ↦ x r ^ m r :=
            List.map_congr_left fun r hr ↦ by
              have hne : r ≠ b := fun heq ↦ hnodup.1 (heq ▸ hr)
              simp [m', Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
          rw [htail, ← mul_assoc, ← pow_succ']
          simp [m', Finsupp.add_apply, add_comm 1 (m b)]
        · have hsupp : m'.support = insert a m.support := by
            ext r; simp only [m', Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
            by_cases hra : r = a
            · subst hra; simp [Finsupp.notMem_support_iff.mp ha]
            · simp [hra, Finsupp.single_eq_of_ne hra]
          have hsort : (insert a m.support).sort (· ≤ ·) = a :: m.support.sort (· ≤ ·) :=
            Finset.sort_insert (· ≤ ·) (fun b hb ↦ hp.1 b (hml b hb)) ha
          have hnodup : (a :: m.support.sort (· ≤ ·)).Nodup :=
            hsort ▸ Finset.sort_nodup (insert a m.support) (· ≤ ·)
          rw [List.nodup_cons] at hnodup
          rw [hsupp, hsort, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← hprod]
          have htail : ((m.support.sort (· ≤ ·)).map fun r ↦ x r ^ m' r) =
              (m.support.sort (· ≤ ·)).map fun r ↦ x r ^ m r :=
            List.map_congr_left fun r hr ↦ by
              have hne : r ≠ a := fun heq ↦ hnodup.1 (heq ▸ hr)
              simp [m', Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
          have hma : m' a = 1 := by simp [m', Finsupp.add_apply, Finsupp.notMem_support_iff.mp ha]
          rw [htail, hma, pow_one]
  intro l hp
  obtain ⟨m, -, hprod⟩ := hmem l hp
  exact Submodule.subset_span ⟨m, hprod⟩

private theorem ordered_subalgebra_span (x : ℕ → YangianSl2) {α : ℂ}
    (hstep : ∀ r s : ℕ,
      (x (r + 1) * x s - x s * x (r + 1)) - (x r * x (s + 1) - x (s + 1) * x r) =
        α • (x r * x s + x s * x r)) :
    (Algebra.adjoin ℂ (Set.range x)).toSubmodule ≤
      Submodule.span ℂ
        (Set.range fun m : ℕ →₀ ℕ ↦ ((m.support.sort (· ≤ ·)).map fun r ↦ x r ^ m r).prod) := by
  let M := Submodule.span ℂ
    (Set.range fun m : ℕ →₀ ℕ ↦ ((m.support.sort (· ≤ ·)).map fun r ↦ x r ^ m r).prod)
  have hprod_mem : ∀ (D : ℕ) (I : ℕ) (l : List ℕ),
      l.sum ≤ D → listInversions l ≤ I → (l.map x).prod ∈ M := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ihD =>
      intro I
      induction I using Nat.strong_induction_on with
      | ind I ihI =>
        intro l hD hI
        by_cases hp : l.Pairwise (· ≤ ·)
        · exact sorted_list_prod_mem_finsupp_span x l hp
        · obtain ⟨u, a, b, v, hba, rfl⟩ := exists_adj_gt_of_not_pairwise l hp
          obtain ⟨n, hn⟩ : ∃ n, a + b = n + 1 := ⟨a + b - 1, by omega⟩
          have hcomm := sl2_same_comm_telescoping hstep hn
          have hrew : ((u ++ a :: b :: v).map x).prod =
              ((u ++ b :: a :: v).map x).prod +
                (u.map x).prod * (x a * x b - x b * x a) * (v.map x).prod := by
            simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
            noncomm_ring
          rw [hrew]
          refine M.add_mem ?_ ?_
          · have hsum_perm : (u ++ b :: a :: v).sum ≤ D := by
              have hp' : (u ++ b :: a :: v).Perm (u ++ a :: b :: v) :=
                List.Perm.append_left u (List.Perm.swap a b v)
              rwa [hp'.sum_eq]
            have hinv_lt := lt_of_lt_of_le (listInversions_swap_gt u a b v hba) hI
            exact ihI (listInversions (u ++ b :: a :: v)) hinv_lt _ hsum_perm le_rfl
          · rw [hcomm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc]
            have hquad : ∀ k ≤ n,
                (u.map x).prod * (x k * x (n - k) + x (n - k) * x k) * (v.map x).prod ∈ M := by
              intro k hk
              rw [mul_add, add_mul]
              have hD_lt : u.sum + v.sum + n < D := by
                simp only [List.sum_append, List.sum_cons] at hD; omega
              have h1 : (u.map x).prod * (x k * x (n - k)) * (v.map x).prod =
                  ((u ++ k :: (n - k) :: v).map x).prod := by simp [mul_assoc]
              have h2 : (u.map x).prod * (x (n - k) * x k) * (v.map x).prod =
                  ((u ++ (n - k) :: k :: v).map x).prod := by simp [mul_assoc]
              rw [h1, h2]
              exact M.add_mem
                (ihD (u.sum + v.sum + n) hD_lt _ _
                  (by simp only [List.sum_append, List.sum_cons]; omega) le_rfl)
                (ihD (u.sum + v.sum + n) hD_lt _ _
                  (by simp only [List.sum_append, List.sum_cons]; omega) le_rfl)
            refine M.add_mem (M.smul_mem _ ?_) (M.smul_mem _ ?_)
            · rw [Finset.mul_sum, Finset.sum_mul]
              exact M.sum_mem fun k hk ↦ hquad k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
            · rw [Finset.mul_sum, Finset.sum_mul]
              exact M.sum_mem fun k hk ↦
                hquad k (by have := Finset.mem_range.mp hk; omega)
  intro y hy
  have hlist : y ∈ Submodule.span ℂ {z | ∃ l : List ℕ, z = (l.map x).prod} := by
    let S_alg : Subalgebra ℂ YangianSl2 :=
      { carrier := Submodule.span ℂ {z | ∃ l : List ℕ, z = (l.map x).prod}
        mul_mem' := fun {a b} ha hb ↦ by
          refine Submodule.span_induction
            (p := fun u _ ↦ u * b ∈ Submodule.span ℂ {z | ∃ l : List ℕ, z = (l.map x).prod})
            ?_ (by simp)
            (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
            (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) ha
          rintro _ ⟨l₁, rfl⟩
          refine Submodule.span_induction
            (p := fun v _ ↦ (l₁.map x).prod * v ∈
              Submodule.span ℂ {z | ∃ l : List ℕ, z = (l.map x).prod})
            ?_ (by simp)
            (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
            (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hb
          rintro _ ⟨l₂, rfl⟩
          exact Submodule.subset_span ⟨l₁ ++ l₂, by simp⟩
        one_mem' := Submodule.subset_span ⟨[], by simp⟩
        add_mem' := Submodule.add_mem _
        zero_mem' := Submodule.zero_mem _
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨[], by simp⟩) }
    have hadj : Algebra.adjoin ℂ (Set.range x) ≤ S_alg := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨[r], by simp⟩
    exact hadj hy
  refine Submodule.span_induction (p := fun z _ ↦ z ∈ M) ?_ M.zero_mem
    (fun _ _ _ _ ↦ M.add_mem) (fun c _ _ ↦ M.smul_mem c) hlist
  rintro _ ⟨l, rfl⟩
  exact hprod_mem l.sum (listInversions l) l le_rfl le_rfl

/-- Standard Lean axioms PBW spanning theorem for `YangianSl2`: ordered triples of `(sl2F, sl2H,
  sl2E)`
monomials span `YangianSl2` over `ℂ`. -/
theorem sl2OrderedPbwSpan_eq_top :
    Submodule.span ℂ
      {y : YangianSl2 | ∃ (mF mH mE : ℕ →₀ ℕ),
        y = ((mF.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ mF r).prod *
            ((mH.support.sort (· ≤ ·)).map fun r ↦ sl2H r ^ mH r).prod *
            ((mE.support.sort (· ≤ ·)).map fun r ↦ sl2E r ^ mE r).prod} = ⊤ := by
  let S := Submodule.span ℂ
    {y : YangianSl2 | ∃ (mF mH mE : ℕ →₀ ℕ),
      y = ((mF.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ mF r).prod *
          ((mH.support.sort (· ≤ ·)).map fun r ↦ sl2H r ^ mH r).prod *
          ((mE.support.sort (· ≤ ·)).map fun r ↦ sl2E r ^ mE r).prod}
  rw [eq_top_iff, ← triangular_span sl2Cartan sl2Symm, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
  have ha' : a ∈ Submodule.span ℂ
      (Set.range fun m : ℕ →₀ ℕ ↦ ((m.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ m r).prod) := by
    refine ordered_subalgebra_span sl2F (α := -1) (fun r s ↦ ?_) ?_
    · rw [sl2F_succ_comm_sl2F r s]; module
    · have hsub : subNeg sl2Cartan sl2Symm = Algebra.adjoin ℂ (Set.range sl2F) := by
        rw [subNeg_def]; congr 1; ext z; constructor
        · rintro ⟨⟨⟩, r, rfl⟩; exact ⟨r, sl2F_def r⟩
        · rintro ⟨r, rfl⟩; exact ⟨(), r, sl2F_def r⟩
      rwa [← hsub]
  have hb' : b ∈ Submodule.span ℂ
      (Set.range fun m : ℕ →₀ ℕ ↦ ((m.support.sort (· ≤ ·)).map fun r ↦ sl2H r ^ m r).prod) := by
    refine ordered_subalgebra_span sl2H (α := 0) (fun r s ↦ ?_) ?_
    · simp [sl2H_comm r (s + 1), sl2H_comm (r + 1) s]
    · have hsub : subZero sl2Cartan sl2Symm = Algebra.adjoin ℂ (Set.range sl2H) := by
        rw [subZero_def]; congr 1; ext z; constructor
        · rintro ⟨⟨⟩, r, rfl⟩; exact ⟨r, sl2H_def r⟩
        · rintro ⟨r, rfl⟩; exact ⟨(), r, sl2H_def r⟩
      rwa [← hsub]
  have hc' : c ∈ Submodule.span ℂ
      (Set.range fun m : ℕ →₀ ℕ ↦ ((m.support.sort (· ≤ ·)).map fun r ↦ sl2E r ^ m r).prod) := by
    refine ordered_subalgebra_span sl2E (α := 1) (fun r s ↦ ?_) ?_
    · simpa using sl2E_succ_comm_sl2E r s
    · have hsub : subPos sl2Cartan sl2Symm = Algebra.adjoin ℂ (Set.range sl2E) := by
        rw [subPos_def]; congr 1; ext z; constructor
        · rintro ⟨⟨⟩, r, rfl⟩; exact ⟨r, sl2E_def r⟩
        · rintro ⟨r, rfl⟩; exact ⟨(), r, sl2E_def r⟩
      rwa [← hsub]
  refine Submodule.span_induction (p := fun u _ ↦ u * b * c ∈ S) ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [add_mul, add_mul]; exact S.add_mem hu hv)
    (fun z _ _ hu ↦ by rw [smul_mul_assoc, smul_mul_assoc]; exact S.smul_mem z hu) ha'
  rintro _ ⟨mF, rfl⟩
  refine Submodule.span_induction
    (p := fun v _ ↦ ((mF.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ mF r).prod * v * c ∈ S)
    ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [mul_add, add_mul]; exact S.add_mem hu hv)
    (fun z _ _ hu ↦ by rw [mul_smul_comm, smul_mul_assoc]; exact S.smul_mem z hu) hb'
  rintro _ ⟨mH, rfl⟩
  refine Submodule.span_induction
    (p := fun w _ ↦
      ((mF.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ mF r).prod *
        ((mH.support.sort (· ≤ ·)).map fun r ↦ sl2H r ^ mH r).prod * w ∈ S)
    ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
    (fun z _ _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem z hu) hc'
  rintro _ ⟨mE, rfl⟩
  exact Submodule.subset_span ⟨mF, mH, mE, rfl⟩

end PbwBaseCases

/-! ### Sharpness Counterexamples (under standard Lean axioms) Without Symmetrizability -/

section SharpnessCounterexamples

/-- The type-$A_2$ Cartan matrix `CartanMatrix.A 2` is a finite-type Cartan matrix. -/
theorem isFiniteCartan_a2 : (CartanMatrix.A 2).IsFiniteCartan where
  diag i := by fin_cases i <;> decide
  offDiag_nonpos i j hij := CartanMatrix.A_apply_le_zero_of_ne 2 i j hij
  zero_comm i j := by fin_cases i <;> fin_cases j <;> decide
  exists_posDef := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    rw [Matrix.diagonal_one, one_mul, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨CartanMatrix.A_isSymm 2, fun v hv ↦ ?_⟩
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      apply hv; ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hexp : star v ⬝ᵥ CartanMatrix.A 2 *ᵥ v =
        v 0 ^ 2 + (v 0 - v 1) ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two]
      change v 0 * (CartanMatrix.A 2 0 0 * v 0 + CartanMatrix.A 2 0 1 * v 1) +
          v 1 * (CartanMatrix.A 2 1 0 * v 0 + CartanMatrix.A 2 1 1 * v 1) = _
      have h00 : CartanMatrix.A 2 0 0 = 2 := by decide
      have h01 : CartanMatrix.A 2 0 1 = -1 := by decide
      have h10 : CartanMatrix.A 2 1 0 = -1 := by decide
      have h11 : CartanMatrix.A 2 1 1 = 2 := by decide
      rw [h00, h01, h10, h11]; ring
    rw [hexp]
    rcases hv_ne with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      positivity
    · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      positivity

/-- Non-symmetrizing nonzero scalars `d = ![1, 2]` on `Fin 2`. -/
def nonsymmetrizingA2Scalars : Fin 2 → ℂ
  | 0 => 1
  | 1 => 2

theorem nonsymmetrizingA2Scalars_ne_zero (i : Fin 2) : nonsymmetrizingA2Scalars i ≠ 0 := by
  fin_cases i <;> simp [nonsymmetrizingA2Scalars]

private theorem xPos_anticomm_zero_a2_nonsymmetrizing :
    xPos (CartanMatrix.A 2) nonsymmetrizingA2Scalars 0 0 *
        xPos (CartanMatrix.A 2) nonsymmetrizingA2Scalars 1 0 +
      xPos (CartanMatrix.A 2) nonsymmetrizingA2Scalars 1 0 *
        xPos (CartanMatrix.A 2) nonsymmetrizingA2Scalars 0 0 = 0 := by
  let A := CartanMatrix.A 2
  let d := nonsymmetrizingA2Scalars
  have h01 := xPos_succ_comm_xPos (A := A) (d := d) 0 1 0 0
  have h10 := xPos_succ_comm_xPos (A := A) (d := d) 1 0 0 0
  have hLHS :
      ((xPos A d 0 1 * xPos A d 1 0 - xPos A d 1 0 * xPos A d 0 1) -
        (xPos A d 0 0 * xPos A d 1 1 - xPos A d 1 1 * xPos A d 0 0)) -
      ((xPos A d 1 1 * xPos A d 0 0 - xPos A d 0 0 * xPos A d 1 1) -
        (xPos A d 1 0 * xPos A d 0 1 - xPos A d 0 1 * xPos A d 1 0)) = 0 := by abel
  rw [h01, h10] at hLHS
  have hA01 : A 0 1 = -1 := by decide
  have hA10 : A 1 0 = -1 := by decide
  have hd0 : d 0 = 1 := rfl
  have hd1 : d 1 = 2 := rfl
  rw [hA01, hA10, hd0, hd1, add_comm (xPos A d 1 0 * xPos A d 0 0), ← sub_smul] at hLHS
  have hcoeff : ((1 / 2 : ℂ) * 1 * ((-1 : ℤ) : ℂ) - (1 / 2 : ℂ) * 2 * ((-1 : ℤ) : ℂ)) =
      (1 / 2 : ℂ) := by norm_num
  rw [hcoeff] at hLHS
  have hmul := congr_arg ((2 : ℂ) • ·) hLHS
  simpa [smul_smul] using hmul

private theorem xNeg_anticomm_zero_a2_nonsymmetrizing :
    xNeg (CartanMatrix.A 2) nonsymmetrizingA2Scalars 0 0 *
        xNeg (CartanMatrix.A 2) nonsymmetrizingA2Scalars 1 0 +
      xNeg (CartanMatrix.A 2) nonsymmetrizingA2Scalars 1 0 *
        xNeg (CartanMatrix.A 2) nonsymmetrizingA2Scalars 0 0 = 0 := by
  have h := congr_arg (chevalleyInvolution (CartanMatrix.A 2) nonsymmetrizingA2Scalars)
    xPos_anticomm_zero_a2_nonsymmetrizing
  simpa using h

/-- Sharpness counterexample (under standard Lean axioms) for `levendorskii_pbw`: when the
  symmetrizability hypothesis
`∀ i j, d i * A i j = d j * A j i` is omitted (`A = CartanMatrix.A 2`, `d = ![1, 2]`), even though
`A.IsFiniteCartan` and `∀ i, d i ≠ 0` hold, there exist admissible simple-root decompositions and
a linear order on `PbwGenIndex (PosRoot (CartanMatrix.A 2)) (Fin 2)` for which `pbwMonomial` is
**not** linearly independent over `ℂ`. -/
theorem not_linearIndependent_pbwMonomial_a2_nonsymmetrizing :
    ∃ (w : PosRoot (CartanMatrix.A 2) → List (Fin 2)),
      (∀ α, IsRootWord (CartanMatrix.A 2) α.1 (w α)) ∧
      ∃ (_ : LinearOrder (PbwGenIndex (PosRoot (CartanMatrix.A 2)) (Fin 2))),
        ¬ LinearIndependent ℂ
          (pbwMonomial (CartanMatrix.A 2) nonsymmetrizingA2Scalars
            (fun α r ↦ match w α with
              | [] => []
              | i :: rest => (i, r) :: rest.map (fun j ↦ (j, 0)))
            (fun α r ↦ match w α with
              | [] => []
              | i :: rest => (i, r) :: rest.map (fun j ↦ (j, 0)))) := by
  classical
  let A := CartanMatrix.A 2
  let d := nonsymmetrizingA2Scalars
  have hw0 : IsRootWord A (Finsupp.single 0 1) [0] := isRootWord_singleton isFiniteCartan_a2 0
  have hw1 : IsRootWord A (Finsupp.single 1 1) [1] := isRootWord_singleton isFiniteCartan_a2 1
  have hw01 : IsRootWord A (Finsupp.single 0 1 + Finsupp.single 1 1) [0, 1] := by
    rw [isRootWord_iff]
    refine ⟨by simp, ?_⟩
    intro hbr
    have hact := congr_arg (fun z ↦ ⁅z, TauCeti.serreF ℂ A 1⁆) hbr
    simp only [lieRootBracketPos_cons_cons, lieRootBracketPos_singleton, zero_lie] at hact
    have hrel := (TauCeti.isSerreSystem_serre ℂ A).lie_lie_E_E_F_of_ne (i := 0) (j := 1)
      (by decide)
    rw [hrel] at hact
    have hA10 : A 1 0 = -1 := by decide
    rw [hA10, neg_one_zsmul, neg_neg] at hact
    exact serreE_ne_zero isFiniteCartan_a2 0 hact
  let α₀ : PosRoot A := ⟨Finsupp.single 0 1, hw0.isPosRoot⟩
  let α₁ : PosRoot A := ⟨Finsupp.single 1 1, hw1.isPosRoot⟩
  let α₀₁ : PosRoot A := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, hw01.isPosRoot⟩
  have hα0_ne_1 : α₀ ≠ α₁ := fun h ↦ by
    have := DFunLike.congr_fun (congr_arg Subtype.val h) 0
    simp [α₀, α₁] at this
  have hα0_ne_01 : α₀ ≠ α₀₁ := fun h ↦ by
    have := DFunLike.congr_fun (congr_arg Subtype.val h) 1
    simp [α₀, α₀₁] at this
  have hα1_ne_01 : α₁ ≠ α₀₁ := fun h ↦ by
    have := DFunLike.congr_fun (congr_arg Subtype.val h) 0
    simp [α₁, α₀₁] at this
  let w : PosRoot A → List (Fin 2) := fun α ↦
    if α = α₀ then [0]
    else if α = α₁ then [1]
    else if α = α₀₁ then [0, 1]
    else Classical.choose (PosRoot.exists_isRootWord isFiniteCartan_a2 α)
  have hw_spec : ∀ α, IsRootWord A α.1 (w α) := fun α ↦ by
    dsimp only [w]
    split_ifs with h0 h1 h01
    · subst h0; exact hw0
    · subst h1; exact hw1
    · subst h01; exact hw01
    · exact Classical.choose_spec (PosRoot.exists_isRootWord isFiniteCartan_a2 α)
  have _ : Finite (PosRoot A) := finite_posRoot isFiniteCartan_a2
  let _ : Fintype (PosRoot A) := Fintype.ofFinite (PosRoot A)
  let ePos : PosRoot A ≃ Fin (Fintype.card (PosRoot A)) := Fintype.equivFin (PosRoot A)
  let ordPos : LinearOrder (PosRoot A) := LinearOrder.lift' ePos ePos.injective
  let ordIdx : LinearOrder (PbwGenIndex (PosRoot A) (Fin 2)) :=
    @PbwGenIndex.stdLinearOrder (PosRoot A) (Fin 2) ordPos inferInstance
  refine ⟨w, hw_spec, ordIdx, ?_⟩
  let Lfn : PosRoot A → ℕ → List (Fin 2 × ℕ) := fun α r ↦
    match w α with
    | [] => []
    | i :: rest => (i, r) :: rest.map (fun j ↦ (j, 0))
  let g₀ : PbwGenIndex (PosRoot A) (Fin 2) := .xPos α₀ 0
  let g₁ : PbwGenIndex (PosRoot A) (Fin 2) := .xPos α₁ 0
  let g₀₁ : PbwGenIndex (PosRoot A) (Fin 2) := .xPos α₀₁ 0
  let m₁ : PbwGenIndex (PosRoot A) (Fin 2) →₀ ℕ := Finsupp.single g₀ 1 + Finsupp.single g₁ 1
  let m₂ : PbwGenIndex (PosRoot A) (Fin 2) →₀ ℕ := Finsupp.single g₀₁ 1
  have hm_ne : m₁ ≠ m₂ := fun h ↦ by
    have hval := DFunLike.congr_fun h g₀₁
    have hg0 : g₀ ≠ g₀₁ := fun hc ↦ hα0_ne_01 (PbwGenIndex.xPos.inj hc).1
    have hg1 : g₁ ≠ g₀₁ := fun hc ↦ hα1_ne_01 (PbwGenIndex.xPos.inj hc).1
    simp [m₁, m₂, Finsupp.add_apply, Finsupp.single_eq_of_ne hg0.symm,
      Finsupp.single_eq_of_ne hg1.symm] at hval
  have hg_ne : g₀ ≠ g₁ := fun hc ↦ hα0_ne_1 (PbwGenIndex.xPos.inj hc).1
  have hgen0 : pbwGen A d Lfn Lfn g₀ = xPos A d 0 0 := by
    simp [pbwGen, g₀, Lfn, w]
  have hgen1 : pbwGen A d Lfn Lfn g₁ = xPos A d 1 0 := by
    simp [pbwGen, g₁, Lfn, w, Ne.symm hα0_ne_1]
  have hgen01 : pbwGen A d Lfn Lfn g₀₁ =
      xPos A d 0 0 * xPos A d 1 0 - xPos A d 1 0 * xPos A d 0 0 := by
    simp [pbwGen, g₀₁, Lfn, w, Ne.symm hα0_ne_01, Ne.symm hα1_ne_01]
  have hm2_val : @pbwMonomial _ _ ordIdx A d Lfn Lfn m₂ =
      xPos A d 0 0 * xPos A d 1 0 - xPos A d 1 0 * xPos A d 0 0 := by
    rw [@pbwMonomial_single _ _ ordIdx, pow_one, hgen01]
  intro hli
  rcases @lt_or_gt_of_ne (PbwGenIndex (PosRoot A) (Fin 2)) ordIdx _ _ hg_ne with hlt | hgt
  · have hm1_val : @pbwMonomial _ _ ordIdx A d Lfn Lfn m₁ = xPos A d 0 0 * xPos A d 1 0 := by
      have hlt' : ∀ a ∈ (Finsupp.single g₀ 1).support, ∀ b ∈ (Finsupp.single g₁ 1).support,
          @LT.lt _ ordIdx.toLT a b := by
        intro a ha b hb
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha),
          Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
        exact hlt
      rw [@pbwMonomial_add_of_lt _ _ ordIdx A d Lfn Lfn _ _ hlt',
        @pbwMonomial_single _ _ ordIdx, @pbwMonomial_single _ _ ordIdx, pow_one, pow_one,
        hgen0, hgen1]
    have hrel : (2 : ℂ) • @pbwMonomial _ _ ordIdx A d Lfn Lfn m₁ +
        (-1 : ℂ) • @pbwMonomial _ _ ordIdx A d Lfn Lfn m₂ = 0 := by
      rw [hm1_val, hm2_val]
      calc (2 : ℂ) • (xPos A d 0 0 * xPos A d 1 0) +
              (-1 : ℂ) • (xPos A d 0 0 * xPos A d 1 0 - xPos A d 1 0 * xPos A d 0 0)
          = xPos A d 0 0 * xPos A d 1 0 + xPos A d 1 0 * xPos A d 0 0 := by module
        _ = 0 := xPos_anticomm_zero_a2_nonsymmetrizing
    let coeff : (PbwGenIndex (PosRoot A) (Fin 2) →₀ ℕ) →₀ ℂ :=
      Finsupp.single m₁ 2 + Finsupp.single m₂ (-1)
    have hcomb : Finsupp.linearCombination ℂ (@pbwMonomial _ _ ordIdx A d Lfn Lfn) coeff = 0 := by
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hrel]
    dsimp only [A, d, Lfn] at hcomb
    have hc0 := DFunLike.congr_fun (linearIndependent_iff.mp hli coeff hcomb) m₁
    simp [coeff, Finsupp.add_apply, Finsupp.single_eq_of_ne hm_ne] at hc0
  · have hm1_val : @pbwMonomial _ _ ordIdx A d Lfn Lfn m₁ = xPos A d 1 0 * xPos A d 0 0 := by
      have hcomm_add : m₁ = Finsupp.single g₁ 1 + Finsupp.single g₀ 1 := add_comm _ _
      have hlt' : ∀ a ∈ (Finsupp.single g₁ 1).support, ∀ b ∈ (Finsupp.single g₀ 1).support,
          @LT.lt _ ordIdx.toLT a b := by
        intro a ha b hb
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha),
          Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
        exact hgt
      rw [hcomm_add, @pbwMonomial_add_of_lt _ _ ordIdx A d Lfn Lfn _ _ hlt',
        @pbwMonomial_single _ _ ordIdx, @pbwMonomial_single _ _ ordIdx, pow_one, pow_one,
        hgen1, hgen0]
    have hrel : (2 : ℂ) • @pbwMonomial _ _ ordIdx A d Lfn Lfn m₁ +
        (1 : ℂ) • @pbwMonomial _ _ ordIdx A d Lfn Lfn m₂ = 0 := by
      rw [hm1_val, hm2_val]
      calc (2 : ℂ) • (xPos A d 1 0 * xPos A d 0 0) +
              (1 : ℂ) • (xPos A d 0 0 * xPos A d 1 0 - xPos A d 1 0 * xPos A d 0 0)
          = xPos A d 0 0 * xPos A d 1 0 + xPos A d 1 0 * xPos A d 0 0 := by module
        _ = 0 := xPos_anticomm_zero_a2_nonsymmetrizing
    let coeff : (PbwGenIndex (PosRoot A) (Fin 2) →₀ ℕ) →₀ ℂ :=
      Finsupp.single m₁ 2 + Finsupp.single m₂ 1
    have hcomb : Finsupp.linearCombination ℂ (@pbwMonomial _ _ ordIdx A d Lfn Lfn) coeff = 0 := by
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hrel]
    dsimp only [A, d, Lfn] at hcomb
    have hc0 := DFunLike.congr_fun (linearIndependent_iff.mp hli coeff hcomb) m₁
    simp [coeff, Finsupp.add_apply, Finsupp.single_eq_of_ne hm_ne] at hc0

/-- Sharpness counterexample (under standard Lean axioms) for Verma nonvanishing: without
  symmetrizability
(`A = CartanMatrix.A 2`, `d = ![1, 2]`), the Verma generator `vermaGen A d μ` collapses to `0` for
`μ i r = if r = 0 then (if i = 0 then 2 else 1) else 0`. -/
theorem vermaGen_eq_zero_a2_nonsymmetrizing :
    let μ : Fin 2 → ℕ → ℂ := fun i r ↦ if r = 0 then (if i = 0 then 2 else 1) else 0
    vermaGen (CartanMatrix.A 2) nonsymmetrizingA2Scalars μ = 0 := by
  intro μ
  let A := CartanMatrix.A 2
  let d := nonsymmetrizingA2Scalars
  have hanti : xNeg A d 1 0 * xNeg A d 0 0 = -(xNeg A d 0 0 * xNeg A d 1 0) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact xNeg_anticomm_zero_a2_nonsymmetrizing)
  have hserre := serre_xNeg (A := A) (d := d) (i := 0) (j := 1) (by decide) (fun _ ↦ 0) 0
  have hm : (1 - A 0 1).toNat = 2 := by decide
  revert hserre; generalize (1 - A 0 1).toNat = m at hm; subst hm; intro hserre
  have hperm_sum :
      (∑ σ : Equiv.Perm (Fin 2),
        nestedComm (List.ofFn fun k : Fin 2 ↦ xNeg A d 0 ((fun _ : Fin 2 ↦ 0) (σ k)))
          (xNeg A d 1 0)) =
        (2 : ℂ) • nestedComm [xNeg A d 0 0, xNeg A d 0 0] (xNeg A d 1 0) := by
    change (∑ _ : Equiv.Perm (Fin 2), nestedComm [xNeg A d 0 0, xNeg A d 0 0] (xNeg A d 1 0)) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    change (2 : ℕ) • _ = (2 : ℂ) • _
    rw [two_smul, two_smul]
  rw [hperm_sum] at hserre
  have hexp : nestedComm [xNeg A d 0 0, xNeg A d 0 0] (xNeg A d 1 0) =
      (4 : ℂ) • (xNeg A d 0 0 * xNeg A d 0 0 * xNeg A d 1 0) := by
    let a := xNeg A d 0 0
    let b := xNeg A d 1 0
    have hab : a * b - b * a = a * b + a * b := by
      dsimp only [a, b]; rw [hanti, sub_neg_eq_add]
    have haba : (a * b) * a = -(a * a * b) := by
      dsimp only [a, b]; rw [mul_assoc, hanti, mul_neg, mul_assoc]
    have haab : a * (a * b) = a * a * b := (mul_assoc a a b).symm
    change nestedComm [a, a] b = (4 : ℂ) • (a * a * b)
    rw [nestedComm_cons, nestedComm_cons, nestedComm_nil, hab, mul_add, add_mul, haab, haba]
    module
  rw [hexp, smul_smul] at hserre
  have hprod0 : xNeg A d 0 0 * xNeg A d 0 0 * xNeg A d 1 0 = 0 := by
    have h8 := congr_arg ((8⁻¹ : ℂ) • ·) hserre
    simpa [smul_smul] using h8
  have hcomm1 : xPos A d 1 0 * xNeg A d 0 0 = xNeg A d 0 0 * xPos A d 1 0 :=
    sub_eq_zero.mp (xPos_comm_xNeg_ne (A := A) (d := d) (by decide) 0 0)
  have hh1 : xPos A d 1 0 * xNeg A d 1 0 - xNeg A d 1 0 * xPos A d 1 0 = hGen A d 1 0 := by
    simpa using xPos_comm_xNeg_same (A := A) (d := d) 1 0 0
  have hxh0 : xNeg A d 0 0 * xNeg A d 0 0 * hGen A d 1 0 =
      xPos A d 1 0 * (xNeg A d 0 0 * xNeg A d 0 0 * xNeg A d 1 0) -
        (xNeg A d 0 0 * xNeg A d 0 0 * xNeg A d 1 0) * xPos A d 1 0 := by
    have he1 : xPos A d 1 0 * (xNeg A d 0 0 * xNeg A d 0 0 * xNeg A d 1 0) =
        xNeg A d 0 0 * xNeg A d 0 0 * (xPos A d 1 0 * xNeg A d 1 0) := by
      have hc : Commute (xPos A d 1 0) (xNeg A d 0 0) := hcomm1
      have hc2 : Commute (xPos A d 1 0) (xNeg A d 0 0 * xNeg A d 0 0) := hc.mul_right hc
      rw [← mul_assoc (xPos A d 1 0), hc2.eq, mul_assoc]
    rw [← hh1, mul_sub, he1, mul_assoc (xNeg A d 0 0 * xNeg A d 0 0) (xNeg A d 1 0) (xPos A d 1 0)]
  rw [hprod0, mul_zero, zero_mul, sub_self] at hxh0
  let v := vermaGen A d μ
  have hv_h1 : (xNeg A d 0 0 * xNeg A d 0 0) • v = 0 := by
    have hμ10 : μ 1 0 = 1 := by norm_num [μ]
    have hv1 : hGen A d 1 0 • v = v := by
      dsimp only [v]; rw [hGen_smul_vermaGen, hμ10, one_smul]
    calc (xNeg A d 0 0 * xNeg A d 0 0) • v
        = (xNeg A d 0 0 * xNeg A d 0 0) • (hGen A d 1 0 • v) := by rw [hv1]
      _ = (xNeg A d 0 0 * xNeg A d 0 0 * hGen A d 1 0) • v := (mul_smul _ _ _).symm
      _ = 0 := by rw [hxh0, zero_smul]
  have hv_e0 : xPos A d 0 0 • v = 0 := xPos_smul_vermaGen A d μ 0 0
  have hv_h0 : hGen A d 0 0 • v = (2 : ℂ) • v := by
    have hμ00 : μ 0 0 = 2 := by norm_num [μ]
    dsimp only [v]; rw [hGen_smul_vermaGen, hμ00]
  have hef0 : xPos A d 0 0 * xNeg A d 0 0 = xNeg A d 0 0 * xPos A d 0 0 + hGen A d 0 0 :=
    eq_add_of_sub_eq' (by simpa using xPos_comm_xNeg_same (A := A) (d := d) 0 0 0)
  have hhf0 : hGen A d 0 0 * xNeg A d 0 0 = xNeg A d 0 0 * hGen A d 0 0 - (2 : ℂ) • xNeg A d 0 0 :=
    by
      have hr := hGen_zero_comm_xNeg (A := A) (d := d) 0 0 0
      have hA00 : A 0 0 = 2 := by decide
      have hd0 : d 0 = 1 := rfl
      rw [hA00, hd0, one_mul, Int.cast_ofNat, neg_smul, sub_eq_iff_eq_add] at hr
      rw [hr]; abel
  have hstep1 : xPos A d 0 0 • (xNeg A d 0 0 • v) = (2 : ℂ) • v := by
    rw [← mul_smul, hef0, add_smul, mul_smul, hv_e0, smul_zero, zero_add, hv_h0]
  have hh_fv : hGen A d 0 0 • (xNeg A d 0 0 • v) = 0 := by
    rw [← mul_smul, hhf0, sub_smul, mul_smul, hv_h0, smul_comm (xNeg A d 0 0) (2 : ℂ) v,
      smul_assoc (2 : ℂ) (xNeg A d 0 0) v, sub_self]
  have hstep2 : xPos A d 0 0 • ((xNeg A d 0 0 * xNeg A d 0 0) • v) =
      (2 : ℂ) • (xNeg A d 0 0 • v) := by
    rw [mul_smul (xNeg A d 0 0) (xNeg A d 0 0) v, ← mul_smul, hef0, add_smul, mul_smul,
      hstep1, hh_fv, add_zero, smul_comm (xNeg A d 0 0) (2 : ℂ) v]
  have hstep3 : xPos A d 0 0 • (xPos A d 0 0 • ((xNeg A d 0 0 * xNeg A d 0 0) • v)) =
      (4 : ℂ) • v := by
    rw [hstep2, smul_comm, hstep1, smul_smul]; norm_num
  rw [hv_h1, smul_zero, smul_zero] at hstep3
  have h4 := congr_arg ((4⁻¹ : ℂ) • ·) hstep3.symm
  simpa [v, smul_smul] using h4

end SharpnessCounterexamples

end Yangian
