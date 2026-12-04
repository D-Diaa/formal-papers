module

public import PaperLib.RingTheory.GradedResolution.LinearQuotientsDepth
public import PaperLib.RingTheory.MvPolynomial.PolymatroidalLocalization

import PaperLib.RingTheory.Depth.Grade
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Basic

/-!
# Linear Quotients, Depth Formulas, and Component Invariants of Polymatroidal Ideals

Over a commutative semiring `R` (or field `k`) and finite ordered variable index `V`, this module
develops the Conca–Herzog reverse-lexicographical linear-quotients theory, Chiang-Hsieh matroidal
depth formula, and Herzog–Vladoiu linear relation component invariants for polymatroidal ideals:

1. **Reverse-lexicographical order and colon sets**: `MvPolynomial.revlexRel` and
   `MvPolynomial.revlexColonSet I α`.
2. **Conca–Herzog linear quotients (`[CH 5.2]`) and depth bounds**: `revlexRel`-ordered minimal
   exponents form a linear-quotients sequence with explicit colon sets `revlexColonSet I α`,
   yielding exact `idealOfVars`-depth formulas, support upper bounds, and power-antitonicity
   `t ↦ depth (R / I ^ t)`.
3. **Chiang-Hsieh depth formula (`[C 2.5]`)**: for matroidal ideals, `revlexColonSet I α` avoids
   `α.support`, giving `d - 1 ≤ depth (R / I)` and equality when `I` is fully supported.
4. **Linear relation component invariants and Herzog–Vladoiu (`[HV]`)**: component degree sums
   `MvPolynomial.IsPolymatroidalIdeal.connectedComponentDeg`, component-count bounds,
   `s(I) - 1 ≤ depth (R / I ^ t)`, prime-ideal product/infimum decompositions at component count
   `d`, and persistent depth `depth (R / I ^ t) = d - 1`.
5. **Depth-drop witness**: `MvPolynomial.matroidalDepthDropWitnessIdeal` in
   `MvPolynomial (Fin 4) ℚ` satisfies `depth (R / I ^ 2) < depth (R / I)`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MvPolynomial.revlexRel`, `_def`, `_iff`, `_irrefl`, `_trans`, `_asymm`, `_trichotomous`,
  `_single_add_tsub`; `MvPolynomial.revlexColonSet`, `_def`, `MvPolynomial.mem_revlexColonSet_iff`.
* `MvPolynomial.IsPolymatroidalIdeal.exists_hasLinearQuotientsSeq_revlex`, `hasLinearQuotients`,
  `depth_idealOfVars_quotient_eq_of_revlexColonSet`,
  `depth_idealOfVars_quotient_le_of_revlexColonSet`,
  `le_depth_idealOfVars_quotient_of_revlexColonSet`,
  `depth_idealOfVars_quotient_le_card_support_sub_one`, `revlexColonSet_subset_pow_add`,
  `depth_idealOfVars_quotient_pow_antitone`.
* `MvPolynomial.IsMatroidalIdeal.revlexColonSet_subset_compl_support`,
  `le_depth_idealOfVars_quotient_sub_one`, `depth_idealOfVars_quotient_eq_sub_one`.
* `MvPolynomial.IsPolymatroidalIdeal.sum_component_eq`, `connectedComponentDeg`, `_def`,
  `sum_connectedComponent_eq_connectedComponentDeg`, `sum_connectedComponentDeg`,
  `connectedComponentDeg_pos`, `card_connectedComponent_le`, `linearRelationComponentCount_le`,
  `le_coordVarIdeal_of_connectedComponent`, `card_connectedComponent_sub_one_le_depth_pow`.
* `MvPolynomial.IsMatroidalIdeal.eq_prod_coordVarIdeal_of_card_connectedComponent_eq`,
  `eq_iInf_coordVarIdeal_of_card_connectedComponent_eq`,
  `depth_pow_eq_sub_one_of_card_connectedComponent_eq`.
* `MvPolynomial.matroidalDepthDropWitnessIdeal`, `_def`,
  `MvPolynomial.isMatroidalIdeal_matroidalDepthDropWitnessIdeal`,
  `MvPolynomial.isFullSupported_matroidalDepthDropWitnessIdeal`,
  `MvPolynomial.depth_matroidalDepthDropWitnessIdeal_sq_lt`.
-/

public section

open scoped BigOperators

universe u v

namespace MvPolynomial

/-! ### 1. Reverse-lexicographical order and colon sets -/

section RevlexOrder

variable {V : Type*} [LinearOrder V]

/-- **Reverse-lexicographical strict order** on `V →₀ ℕ`: `u < v` iff at the largest coordinate
`i` where `u` and `v` differ, `u i < v i`. -/
@[expose] def revlexRel (u v : V →₀ ℕ) : Prop :=
  ∃ i : V, (∀ t : V, i < t → u t = v t) ∧ u i < v i

/-- Definitional unfolding of `MvPolynomial.revlexRel`. -/
lemma revlexRel_def (u v : V →₀ ℕ) :
    revlexRel u v = ∃ i : V, (∀ t : V, i < t → u t = v t) ∧ u i < v i := rfl

/-- Characterization of `MvPolynomial.revlexRel`. -/
@[simp, grind =]
theorem revlexRel_iff {u v : V →₀ ℕ} :
    revlexRel u v ↔ ∃ i : V, (∀ t : V, i < t → u t = v t) ∧ u i < v i := Iff.rfl

/-- `revlexRel` is irreflexive. -/
theorem revlexRel_irrefl (u : V →₀ ℕ) : ¬ revlexRel u u := by
  rintro ⟨_, _, hi⟩; exact lt_irrefl _ hi

/-- `revlexRel` is transitive. -/
theorem revlexRel_trans {u v w : V →₀ ℕ} (huv : revlexRel u v) (hvw : revlexRel v w) :
    revlexRel u w := by
  obtain ⟨i, hi_eq, hi_lt⟩ := huv
  obtain ⟨j, hj_eq, hj_lt⟩ := hvw
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨j, fun t ht ↦ (hi_eq t (hij.trans ht)).trans (hj_eq t ht), hi_eq j hij ▸ hj_lt⟩
  · exact ⟨i, fun t ht ↦ (hi_eq t ht).trans (hj_eq t ht), hi_lt.trans hj_lt⟩
  · exact ⟨i, fun t ht ↦ (hi_eq t ht).trans (hj_eq t (hji.trans ht)), hj_eq i hji ▸ hi_lt⟩

/-- `revlexRel` is asymmetric. -/
theorem revlexRel_asymm {u v : V →₀ ℕ} (huv : revlexRel u v) : ¬ revlexRel v u :=
  fun hvu ↦ revlexRel_irrefl u (revlexRel_trans huv hvu)

/-- `revlexRel` satisfies trichotomy on `V →₀ ℕ`. -/
theorem revlexRel_trichotomous (u v : V →₀ ℕ) :
    revlexRel u v ∨ u = v ∨ revlexRel v u := by
  classical
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · let S : Finset V := (u.support ∪ v.support).filter fun t : V ↦ u t ≠ v t
    have memS : ∀ {t : V}, u t ≠ v t → t ∈ S := fun {t} ht ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, ht⟩
      by_cases hu0 : u t = 0
      · exact Or.inr (Finsupp.mem_support_iff.mpr fun hv0 ↦ ht (hu0.trans hv0.symm))
      · exact Or.inl (Finsupp.mem_support_iff.mpr hu0)
    have hSne : S.Nonempty := by
      have hex : ∃ t : V, u t ≠ v t := by
        by_contra hall; push Not at hall; exact huv (Finsupp.ext hall)
      obtain ⟨t, ht⟩ := hex; exact ⟨t, memS ht⟩
    let i : V := S.max' hSne
    have hine : u i ≠ v i := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hagree : ∀ t : V, i < t → u t = v t := fun t ht ↦ by
      by_contra hne; exact not_lt_of_ge (Finset.le_max' S t (memS hne)) ht
    rcases lt_or_gt_of_ne hine with hlt | hgt
    · exact Or.inl ⟨i, hagree, hlt⟩
    · exact Or.inr (Or.inr ⟨i, fun t ht ↦ (hagree t ht).symm, hgt⟩)

/-- Decrementing coordinate `b` and incrementing a smaller coordinate `r < b` strictly
decreases an exponent vector in `revlexRel`. -/
theorem revlexRel_single_add_tsub {u : V →₀ ℕ} {r b : V} (hrb : r < b) (hb : 1 ≤ u b) :
    revlexRel (u - Finsupp.single b 1 + Finsupp.single r 1) u := by
  refine ⟨b, fun t ht ↦ ?_, ?_⟩
  · simp [ne_of_gt ht, ne_of_gt (hrb.trans ht)]
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (ne_of_gt hrb), add_zero]
    omega

end RevlexOrder

section RevlexColonSet

variable {V R : Type*} [CommSemiring R] [Fintype V] [LinearOrder V]

/-- The reverse-lexicographical colon variable finset at minimal exponent `α`: variables `r`
for which some `b > r` with `1 ≤ α b` has
`α - single b 1 + single r 1 ∈ minimalMonomialExponents I`. -/
@[expose] noncomputable def revlexColonSet (I : Ideal (MvPolynomial V R)) (α : V →₀ ℕ) :
    Finset V :=
  @Finset.filter V
    (fun r : V ↦ ∃ b : V, r < b ∧ 1 ≤ α b ∧
      α - Finsupp.single b 1 + Finsupp.single r 1 ∈ minimalMonomialExponents I)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `MvPolynomial.revlexColonSet`. -/
lemma revlexColonSet_def (I : Ideal (MvPolynomial V R)) (α : V →₀ ℕ) :
    revlexColonSet I α =
      @Finset.filter V
        (fun r : V ↦ ∃ b : V, r < b ∧ 1 ≤ α b ∧
          α - Finsupp.single b 1 + Finsupp.single r 1 ∈ minimalMonomialExponents I)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `MvPolynomial.revlexColonSet`. -/
@[simp, grind =]
theorem mem_revlexColonSet_iff {I : Ideal (MvPolynomial V R)} {α : V →₀ ℕ} {r : V} :
    r ∈ revlexColonSet I α ↔
      ∃ b : V, r < b ∧ 1 ≤ α b ∧
        α - Finsupp.single b 1 + Finsupp.single r 1 ∈ minimalMonomialExponents I := by
  rw [revlexColonSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

end RevlexColonSet

/-! ### 2. Conca–Herzog linear quotients and depth bounds (`[CH 5.2]`) -/

section LinearQuotientsRevlex

private lemma one_le_degree_of_mem_minExp_ne_top {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hne_top : I ≠ ⊤) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) : 1 ≤ d := by
  by_contra h0
  have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (by have := hd.2 α hα; omega)
  exact hne_top (Ideal.eq_top_of_isUnit_mem I (by simpa [hα0] using hα.prop) isUnit_one)

private lemma mem_span_monomial_image_iff_le {V R : Type*} [CommSemiring R] [Nontrivial R]
    (B : Set (V →₀ ℕ)) (γ : V →₀ ℕ) :
    monomial γ (1 : R) ∈ Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' B) ↔
      ∃ α ∈ B, α ≤ γ := by
  classical
  rw [mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp

private lemma mem_coordVarIdeal_monomial_one_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    (S : Set V) (γ : V →₀ ℕ) :
    monomial γ (1 : R) ∈ coordVarIdeal R S ↔ ∃ v ∈ S, γ v ≠ 0 := by
  classical
  rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right one_ne_zero]
  simp

/-- **Conca–Herzog Theorem (`[CH, Thm 5.2]`)**: ordering the minimal generators of a
polymatroidal ideal `I` strictly by `revlexRel` yields a linear-quotients sequence whose `j`-th
colon set is `revlexColonSet I (f j)`. -/
theorem IsPolymatroidalIdeal.exists_hasLinearQuotientsSeq_revlex {V R : Type*} [CommSemiring R]
    [Nontrivial R] [Fintype V] [LinearOrder V] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) :
    ∃ (q : ℕ) (f : Fin q → V →₀ ℕ),
      HasLinearQuotientsSeq I f (fun j ↦ revlexColonSet I (f j)) ∧
        Set.range f = minimalMonomialExponents I ∧
        ∀ i j : Fin q, i < j → revlexRel (f i) (f j) := by
  classical
  let r : (V →₀ ℕ) → (V →₀ ℕ) → Prop := fun u v ↦ revlexRel u v ∨ u = v
  have : IsTrans (V →₀ ℕ) r := ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (revlexRel_trans hab hbc)
      · exact Or.inl hab
    · exact hbc⟩
  have : Std.Antisymm r := ⟨fun _ _ hab hba ↦ by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact absurd hba (revlexRel_asymm hab)
      · rfl
    · rfl⟩
  have : Std.Total r := ⟨fun a b ↦ by
    rcases revlexRel_trichotomous a b with hab | rfl | hba
    · exact Or.inl (Or.inl hab)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl hba)⟩
  let L : List (V →₀ ℕ) := (minimalMonomialFinset I).sort r
  let f : Fin L.length → V →₀ ℕ := fun j ↦ L[j]
  have hrange : Set.range f = minimalMonomialExponents I := by
    ext α
    simp only [Set.mem_range, f]
    constructor
    · rintro ⟨j, rfl⟩
      exact mem_minimalMonomialFinset_iff.mp ((Finset.mem_sort r).mp (List.getElem_mem j.isLt))
    · intro hα
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
        ((Finset.mem_sort r).mpr (mem_minimalMonomialFinset_iff.mpr hα))
      exact ⟨⟨j, hj⟩, rfl⟩
  have hstrict : ∀ i j : Fin L.length, i < j → revlexRel (f i) (f j) := fun i j hij ↦ by
    rcases List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ r) i.1 j.1 i.isLt j.isLt hij
      with hlt | heq
    · exact hlt
    · exact absurd ((Finset.sort_nodup _ r).getElem_inj_iff.mp heq) (Nat.ne_of_lt hij)
  have hIspan : I = Ideal.span (Set.range fun j : Fin L.length ↦ monomial (f j) (1 : R)) := by
    rw [hI.isMonomialIdeal.eq_span_minimalMonomialExponents, ← hrange, ← Set.range_comp]; rfl
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  have hdeg : ∀ j : Fin L.length, (f j).degree = d := fun j ↦
    hd.2 (f j) (hrange ▸ Set.mem_range_self j)
  have hcol : ∀ j : Fin L.length,
      (Ideal.span {monomial (f i) (1 : R) | (i : Fin L.length) (_ : i < j)}).colon
          ({monomial (f j) (1 : R)} : Set (MvPolynomial V R)) =
        coordVarIdeal R (revlexColonSet I (f j) : Set V) := fun j ↦ by
    let B : Set (V →₀ ℕ) := {f i | (i : Fin L.length) (_ : i < j)}
    have hPB : Ideal.span {monomial (f i) (1 : R) | (i : Fin L.length) (_ : i < j)} =
        Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' B) := by
      congr 1; ext p; simp only [Set.mem_image, Set.mem_ofPred_eq, B]
      exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨f i, ⟨i, hi, rfl⟩, hp⟩,
        fun ⟨_, ⟨i, hi, rfl⟩, hp⟩ ↦ ⟨i, hi, hp⟩⟩
    have hPmon : IsMonomialIdeal
        (Ideal.span {monomial (f i) (1 : R) | (i : Fin L.length) (_ : i < j)}) :=
      hPB ▸ isMonomialIdeal_span_monomial_image B
    refine ((hPmon.isMonomialIdeal_colon_singleton_monomial (f j)).ext_iff
      (isMonomialIdeal_coordVarIdeal R _)).mpr fun γ ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul, hPB,
      mem_span_monomial_image_iff_le, mem_coordVarIdeal_monomial_one_iff]
    constructor
    · rintro ⟨_, ⟨i, hij, rfl⟩, hle⟩
      obtain ⟨b, hb_eq, hb_lt⟩ := hstrict i j hij
      obtain ⟨r, hr_lt, hr_min⟩ := ((isPolymatroidalIdeal_iff I).mp hI).2
        (f j) (hrange ▸ Set.mem_range_self j) (f i) (hrange ▸ Set.mem_range_self i) b hb_lt
      have hrb : r < b := by
        rcases lt_trichotomy r b with h | rfl | h
        · exact h
        · omega
        · have := hb_eq r h; omega
      have hle_r := (Finsupp.le_def).mp hle r
      simp only [Finsupp.add_apply] at hle_r
      exact ⟨r, Finset.mem_coe.mpr (mem_revlexColonSet_iff.mpr ⟨b, hrb, by omega, hr_min⟩),
        by omega⟩
    · rintro ⟨r, hr, hγr⟩
      obtain ⟨b, hrb, hjb, hβ_min⟩ := mem_revlexColonSet_iff.mp (Finset.mem_coe.mp hr)
      obtain ⟨i, hi_eq⟩ : (f j - Finsupp.single b 1 + Finsupp.single r 1) ∈ Set.range f :=
        hrange ▸ hβ_min
      have hlt_rel : revlexRel (f i) (f j) := hi_eq ▸ revlexRel_single_add_tsub hrb hjb
      have hij : i < j := by
        rcases lt_trichotomy i j with h | rfl | h
        · exact h
        · exact absurd hlt_rel (revlexRel_irrefl _)
        · exact absurd (hstrict j i h) (revlexRel_asymm hlt_rel)
      refine ⟨f i, ⟨i, hij, rfl⟩, (Finsupp.le_def).mpr fun v ↦ ?_⟩
      rw [hi_eq]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      have hγpos : 1 ≤ γ r := Nat.pos_of_ne_zero hγr
      split_ifs <;> subst_vars <;> omega
  refine ⟨L.length, f, hasLinearQuotientsSeq_of_monomialList f _ hIspan hdeg hcol, hrange, hstrict⟩

/-- Every polymatroidal ideal on a finite variable set over `[Nontrivial R]` has linear
quotients. -/
theorem IsPolymatroidalIdeal.hasLinearQuotients {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Finite V] {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) :
    HasLinearQuotients I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  obtain ⟨_, _, hlq, _⟩ := hI.exists_hasLinearQuotientsSeq_revlex
  exact hlq.hasLinearQuotients

/-- **Conca–Herzog–Takayama Depth Formula**: for a nonzero proper polymatroidal ideal `I`,
`depth_𝔪 (k[X_V] ⧸ I) = |V| - max_{α ∈ G(I)} |revlexColonSet I α| - 1`. -/
theorem IsPolymatroidalIdeal.depth_idealOfVars_quotient_eq_of_revlexColonSet {V : Type v}
    {k : Type u} [Field k] [Fintype V] [LinearOrder V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hne_bot : I ≠ ⊥) (hne_top : I ≠ ⊤) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) =
      ((Fintype.card V -
        (minimalMonomialFinset I).sup (fun α ↦ (revlexColonSet I α).card) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨q, f, hlq, hrange, _⟩ := hI.exists_hasLinearQuotientsSeq_revlex
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  have hq : 0 < q := hlq.card_pos_of_ne_bot hne_bot
  have hdeg : ∀ j : Fin q, (f j).degree = d := fun j ↦
    hd.2 (f j) (hrange ▸ Set.mem_range_self j)
  have hd1 : 1 ≤ d :=
    one_le_degree_of_mem_minExp_ne_top hne_top hd (hrange ▸ Set.mem_range_self (⟨0, hq⟩ : Fin q))
  have hsup : (minimalMonomialFinset I).sup (fun α ↦ (revlexColonSet I α).card) =
      linearQuotientsMaxColonCard (fun j ↦ revlexColonSet I (f j)) := by
    have himg : (Finset.univ : Finset (Fin q)).image f = minimalMonomialFinset I := by
      ext α
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_minimalMonomialFinset_iff,
        ← hrange, Set.mem_range]
    rw [← himg, Finset.sup_image, linearQuotientsMaxColonCard_def]; rfl
  rw [hsup]
  exact depth_idealOfVars_quotient_eq_of_hasLinearQuotientsSeq hlq hq hdeg hd1

/-- Upper depth bound from the reverse-lexicographical colon set of any minimal exponent. -/
theorem IsPolymatroidalIdeal.depth_idealOfVars_quotient_le_of_revlexColonSet {V : Type v}
    {k : Type u} [Field k] [Fintype V] [LinearOrder V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hne_top : I ≠ ⊤) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) {c : ℕ} (hc : c ≤ (revlexColonSet I α).card) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) ≤
      ((Fintype.card V - c - 1 : ℕ) : ℕ∞) := by
  obtain ⟨q, f, hlq, hrange, _⟩ := hI.exists_hasLinearQuotientsSeq_revlex
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  obtain ⟨j, rfl⟩ : α ∈ Set.range f := hrange ▸ hα
  exact depth_idealOfVars_quotient_le_of_hasLinearQuotientsSeq hlq
    (fun i ↦ hd.2 (f i) (hrange ▸ Set.mem_range_self i))
    (one_le_degree_of_mem_minExp_ne_top hne_top hd hα) hc

/-- Lower depth bound from a uniform upper bound on reverse-lexicographical colon sets. -/
theorem IsPolymatroidalIdeal.le_depth_idealOfVars_quotient_of_revlexColonSet {V : Type v}
    {k : Type u} [Field k] [Fintype V] [LinearOrder V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) {c : ℕ}
    (hc : ∀ α ∈ minimalMonomialExponents I, (revlexColonSet I α).card ≤ c) :
    ((Fintype.card V - c - 1 : ℕ) : ℕ∞) ≤
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) := by
  obtain ⟨q, f, hlq, hrange, _⟩ := hI.exists_hasLinearQuotientsSeq_revlex
  obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
  exact le_depth_idealOfVars_quotient_of_hasLinearQuotientsSeq hlq
    (fun j ↦ hd.2 (f j) (hrange ▸ Set.mem_range_self j))
    (fun j ↦ hc (f j) (hrange ▸ Set.mem_range_self j))

/-- For a fully supported proper polymatroidal ideal `I` and any `α ∈ minimalMonomialExponents I`,
`depth_𝔪 (k[X_V] ⧸ I) ≤ |α.support| - 1`. -/
theorem IsPolymatroidalIdeal.depth_idealOfVars_quotient_le_card_support_sub_one {V : Type v}
    {k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) (hne_top : I ≠ ⊤)
    {α : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) ≤
      ((α.support.card - 1 : ℕ) : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let φ : V → Bool ×ₗ Fin (Fintype.card V) := fun v ↦ toLex (decide (v ∈ α.support), e v)
  have hφ : Function.Injective φ := fun _ _ huv ↦
    e.injective (Prod.ext_iff.mp (toLex.injective huv)).2
  let _ : LinearOrder V := LinearOrder.lift' φ hφ
  have hsub : Finset.univ \ α.support ⊆ revlexColonSet I α := fun r hr ↦ by
    have hr_not : r ∉ α.support := (Finset.mem_sdiff.mp hr).2
    have hαr : α r = 0 := Finsupp.notMem_support_iff.mp hr_not
    obtain ⟨β, hβ, hrβ⟩ := mem_idealVarSupport_iff.mp ((isFullSupported_iff I).mp hfull r)
    have hpos_βr : 0 < β r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrβ)
    obtain ⟨b, hb_lt, _, hstep⟩ := hI.symmetric_exchange hβ hα (by omega : α r < β r)
    have hb_supp : b ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
    have hrb : r < b := by
      change φ r < φ b
      simp only [φ]
      exact Prod.Lex.lt_iff.mpr (Or.inl (by simp [hr_not, hb_supp]))
    exact mem_revlexColonSet_iff.mpr ⟨b, hrb, by omega, hstep⟩
  have hcard : Fintype.card V - α.support.card ≤ (revlexColonSet I α).card := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ α.support)]
    exact Finset.card_le_card hsub
  have hle := hI.depth_idealOfVars_quotient_le_of_revlexColonSet hne_top hα hcard
  have hsupp_le : α.support.card ≤ Fintype.card V := Finset.card_le_univ α.support
  have hdiff : Fintype.card V - (Fintype.card V - α.support.card) - 1 = α.support.card - 1 := by
    omega
  rwa [hdiff] at hle

/-- Colon-set monotonicity along powers of a polymatroidal ideal. -/
theorem IsPolymatroidalIdeal.revlexColonSet_subset_pow_add {V R : Type*} [CommSemiring R]
    [Nontrivial R] [Fintype V] [LinearOrder V] {I : Ideal (MvPolynomial V R)}
    (hI : IsPolymatroidalIdeal I) {t : ℕ} {α β : V →₀ ℕ}
    (_hα : α ∈ minimalMonomialExponents (I ^ t)) (hβ : β ∈ minimalMonomialExponents I) :
    revlexColonSet (I ^ t) α ⊆ revlexColonSet (I ^ (t + 1)) (α + β) := by
  intro r hr
  obtain ⟨b, hrb, _, hstep⟩ := mem_revlexColonSet_iff.mp hr
  obtain ⟨_, hd₁⟩ := (hI.pow t).exists_isGeneratedInSingleDegree
  obtain ⟨_, hd₂⟩ := hI.exists_isGeneratedInSingleDegree
  refine mem_revlexColonSet_iff.mpr ⟨b, hrb, by simp only [Finsupp.add_apply]; omega, ?_⟩
  rw [pow_succ, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd₁ hd₂]
  refine ⟨α - Finsupp.single b 1 + Finsupp.single r 1, hstep, β, hβ, ?_⟩
  ext v
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

/-- **Depth antitonicity along powers**: `t ↦ depth_𝔪 (k[X_V] ⧸ I ^ t)` is antitone for any
polymatroidal ideal `I`. -/
theorem IsPolymatroidalIdeal.depth_idealOfVars_quotient_pow_antitone {V : Type v} {k : Type u}
    [Field k] [Finite V] {I : Ideal (MvPolynomial V k)} (hI : IsPolymatroidalIdeal I) :
    Antitone fun t : ℕ ↦
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine antitone_nat_of_succ_le fun t ↦ ?_
  cases t with
  | zero =>
    have : Subsingleton (MvPolynomial V k ⧸ (⊤ : Ideal (MvPolynomial V k))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    conv_rhs => rw [pow_zero, Ideal.one_eq_top, Ideal.depth_eq_top_of_subsingleton]
    exact le_top
  | succ n =>
    by_cases hne_bot : I = ⊥
    · subst hne_bot
      rw [Ideal.bot_pow (Nat.succ_ne_zero _), Ideal.bot_pow (Nat.succ_ne_zero _)]
    · by_cases hne_top : I = ⊤
      · subst hne_top
        rw [Ideal.top_pow, Ideal.top_pow]
      · have hne_bot_pow : ∀ m : ℕ, I ^ m ≠ ⊥ := fun m hm ↦ by
          apply hne_bot
          rw [Submodule.eq_bot_iff]
          by_contra hnot; push Not at hnot
          obtain ⟨x, hxI, hx0⟩ := hnot
          exact pow_ne_zero m hx0 (Ideal.mem_bot.mp (hm ▸ Ideal.pow_mem_pow hxI m))
        have hne_top_pow : ∀ {m : ℕ}, 1 ≤ m → I ^ m ≠ ⊤ := fun {m} hm htop ↦
          hne_top (top_unique (htop ▸ Ideal.pow_le_self (by omega : m ≠ 0)))
        let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
        let _ : LinearOrder V := LinearOrder.lift' e e.injective
        obtain ⟨α₀, hα₀⟩ :=
          (hI.pow (n + 1)).minimalMonomialExponents_nonempty (hne_bot_pow (n + 1))
        obtain ⟨α, hα_fin, hα_sup⟩ := Finset.exists_mem_eq_sup (minimalMonomialFinset (I ^ (n + 1)))
          ⟨α₀, mem_minimalMonomialFinset_iff.mpr hα₀⟩
          fun γ : V →₀ ℕ ↦ (revlexColonSet (I ^ (n + 1)) γ).card
        have hα : α ∈ minimalMonomialExponents (I ^ (n + 1)) :=
          mem_minimalMonomialFinset_iff.mp hα_fin
        obtain ⟨β, hβ⟩ := hI.minimalMonomialExponents_nonempty hne_bot
        obtain ⟨_, hd₁⟩ := (hI.pow (n + 1)).exists_isGeneratedInSingleDegree
        obtain ⟨_, hd₂⟩ := hI.exists_isGeneratedInSingleDegree
        have hαβ : α + β ∈ minimalMonomialExponents (I ^ (n + 2)) := by
          rw [pow_succ, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd₁ hd₂]
          exact ⟨α, hα, β, hβ, rfl⟩
        have hle := (hI.pow (n + 2)).depth_idealOfVars_quotient_le_of_revlexColonSet
          (hne_top_pow (by omega)) hαβ
          (Finset.card_le_card (hI.revlexColonSet_subset_pow_add hα hβ))
        have heq := (hI.pow (n + 1)).depth_idealOfVars_quotient_eq_of_revlexColonSet
          (hne_bot_pow (n + 1)) (hne_top_pow (by omega))
        rwa [← hα_sup, ← heq] at hle

end LinearQuotientsRevlex

/-! ### 3. Chiang-Hsieh depth formula (`[C 2.5]`) -/

section ChiangHsieh

private lemma card_support_eq_degree_of_isMatroidalIdeal {V R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial V R)} (hI : IsMatroidalIdeal I) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) : α.support.card = d := by
  have h1 : ∀ v ∈ α.support, α v = 1 := fun v hv ↦ by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have := hI.le_one_of_mem_minimalMonomialExponents hα v; omega
  rw [← hd.2 α hα, Finsupp.degree_apply, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
    mul_one]

/-- For a matroidal ideal `I`, `revlexColonSet I α` is disjoint from `α.support`. -/
theorem IsMatroidalIdeal.revlexColonSet_subset_compl_support {V R : Type*} [CommSemiring R]
    [Nontrivial R] [Fintype V] [LinearOrder V] {I : Ideal (MvPolynomial V R)}
    (hI : IsMatroidalIdeal I) {α : V →₀ ℕ} (_hα : α ∈ minimalMonomialExponents I) :
    revlexColonSet I α ⊆ Finset.univ \ α.support := by
  intro r hr
  obtain ⟨b, hrb, _, hstep⟩ := mem_revlexColonSet_iff.mp hr
  have hle := hI.le_one_of_mem_minimalMonomialExponents hstep r
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (ne_of_lt hrb), tsub_zero] at hle
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, Finsupp.notMem_support_iff.mpr (by omega)⟩

/-- Lower bound `d - 1 ≤ depth_𝔪 (k[X_V] ⧸ I)` for any nonzero proper matroidal ideal `I` of
degree `d`. -/
theorem IsMatroidalIdeal.le_depth_idealOfVars_quotient_sub_one {V : Type v} {k : Type u} [Field k]
    [Finite V] {I : Ideal (MvPolynomial V k)} (hI : IsMatroidalIdeal I) (hne_bot : I ≠ ⊥)
    (_hne_top : I ≠ ⊤) {d : ℕ} (hd : IsGeneratedInSingleDegree I d) :
    ((d - 1 : ℕ) : ℕ∞) ≤
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  obtain ⟨α₀, hα₀⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hne_bot
  have hd_le : d ≤ Fintype.card V := by
    rw [← card_support_eq_degree_of_isMatroidalIdeal hI hd hα₀]
    exact Finset.card_le_univ α₀.support
  have hc : ∀ α ∈ minimalMonomialExponents I, (revlexColonSet I α).card ≤ Fintype.card V - d :=
    fun α hα ↦ by
      calc (revlexColonSet I α).card
          ≤ (Finset.univ \ α.support).card :=
            Finset.card_le_card (hI.revlexColonSet_subset_compl_support hα)
        _ = Fintype.card V - α.support.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        _ = Fintype.card V - d := by rw [card_support_eq_degree_of_isMatroidalIdeal hI hd hα]
  have hle := hI.isPolymatroidalIdeal.le_depth_idealOfVars_quotient_of_revlexColonSet hc
  have hdiff : Fintype.card V - (Fintype.card V - d) - 1 = d - 1 := by omega
  rwa [hdiff] at hle

/-- **Chiang-Hsieh Depth Formula (`[C, Thm 2.5]`)**: for a fully supported proper matroidal ideal
`I` of degree `d`, `depth_𝔪 (k[X_V] ⧸ I) = d - 1`. -/
theorem IsMatroidalIdeal.depth_idealOfVars_quotient_eq_sub_one {V : Type v} {k : Type u} [Field k]
    [Finite V] [Nonempty V] {I : Ideal (MvPolynomial V k)} (hI : IsMatroidalIdeal I)
    (hfull : IsFullSupported I) (hne_top : I ≠ ⊤) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I)) =
      ((d - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (hI.le_depth_idealOfVars_quotient_sub_one hfull.ne_bot hne_top hd)
  obtain ⟨α, hα⟩ := hI.isPolymatroidalIdeal.minimalMonomialExponents_nonempty hfull.ne_bot
  have hle := hI.isPolymatroidalIdeal.depth_idealOfVars_quotient_le_card_support_sub_one
    hfull hne_top hα
  rwa [card_support_eq_degree_of_isMatroidalIdeal hI hd hα] at hle

end ChiangHsieh

/-! ### 4. Linear relation component invariants and Herzog–Vladoiu (`[HV]`) -/

section LinearRelationComponents

private noncomputable def finsuppNatDist {V : Type*} [Fintype V] (α β : V →₀ ℕ) : ℕ :=
  ∑ v : V, ((α v : ℤ) - (β v : ℤ)).natAbs

private lemma finsuppNatDist_elemStep {V : Type*} [Fintype V] (α β : V →₀ ℕ) {i j : V}
    (hi : β i < α i) (hj : α j < β j) :
    finsuppNatDist (α - Finsupp.single i 1 + Finsupp.single j 1) β + 2 =
      finsuppNatDist α β := by
  classical
  let α' : V →₀ ℕ := α - Finsupp.single i 1 + Finsupp.single j 1
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [finsuppNatDist, finsuppNatDist,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : ∑ v ∈ (Finset.univ.erase i).erase j, ((α' v : ℤ) - (β v : ℤ)).natAbs =
      ∑ v ∈ (Finset.univ.erase i).erase j, ((α v : ℤ) - (β v : ℤ)).natAbs :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
      have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp [α', hvi, hvj]
  have hα'i : α' i = α i - 1 := by simp [α', hij]
  have hα'j : α' j = α j + 1 := by simp [α', hij.symm]
  rw [hrest, hα'i, hα'j]
  omega

private lemma sum_step_add_single {V : Type*} (S : Finset V) (α : V →₀ ℕ) {i j : V}
    (hi : 1 ≤ α i) :
    (∑ v ∈ S, (α - Finsupp.single i 1 + Finsupp.single j 1 : V →₀ ℕ) v) +
        (∑ v ∈ S, (Finsupp.single i 1 : V →₀ ℕ) v) =
      (∑ v ∈ S, α v) + (∑ v ∈ S, (Finsupp.single j 1 : V →₀ ℕ) v) := by
  have hadd : (α - Finsupp.single i 1 + Finsupp.single j 1) + Finsupp.single i 1 =
      α + Finsupp.single j 1 := by
    rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
  simpa only [Finsupp.add_apply, Finset.sum_add_distrib] using
    congrArg (fun f : V →₀ ℕ ↦ ∑ v ∈ S, f v) hadd

private lemma sum_single_mem {V : Type*} {S : Finset V} {x : V} (hx : x ∈ S) :
    ∑ v ∈ S, (Finsupp.single x 1 : V →₀ ℕ) v = 1 := by
  classical
  rw [Finset.sum_eq_single x (fun v _ hv ↦ Finsupp.single_eq_of_ne hv) (fun h ↦ absurd hx h),
    Finsupp.single_eq_same]

private lemma sum_single_notMem {V : Type*} {S : Finset V} {x : V} (hx : x ∉ S) :
    ∑ v ∈ S, (Finsupp.single x 1 : V →₀ ℕ) v = 0 :=
  Finset.sum_eq_zero fun _ hv ↦ Finsupp.single_eq_of_ne (fun h ↦ hx (h ▸ hv))

/-- For any polymatroidal ideal `I`, the sum of coordinates of a minimal monomial exponent over
a connected component `C` of `linearRelationGraph I` is independent of the chosen minimal
exponent. -/
theorem IsPolymatroidalIdeal.sum_component_eq {V R : Type*} [CommSemiring R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (C : (linearRelationGraph I).ConnectedComponent) {α β : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) (hβ : β ∈ minimalMonomialExponents I) :
    (∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ, α v) =
      ∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ, β v := by
  classical
  let S : Finset V := @Finset.filter V
    (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C) (Classical.decPred _) Finset.univ
  suffices h : ∀ (n : ℕ) (α : V →₀ ℕ), α ∈ minimalMonomialExponents I →
      finsuppNatDist α β = n → ∑ v ∈ S, α v = ∑ v ∈ S, β v from h _ α hα rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α hα hdist
    by_cases hαβ : α = β
    · subst hαβ; rfl
    · obtain ⟨d, hd⟩ := hI.exists_isGeneratedInSingleDegree
      have hsum_eq : ∑ v : V, α v = ∑ v : V, β v := by
        rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, hd.2 α hα, hd.2 β hβ]
      have hex_lt : ∃ i : V, β i < α i := by
        by_contra hall; push Not at hall
        exact hαβ <| Finsupp.ext fun v ↦ by
          by_contra hne
          have := Finset.sum_lt_sum (s := Finset.univ) (fun w _ ↦ hall w)
            ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hall v) hne⟩
          omega
      obtain ⟨i, hi⟩ := hex_lt
      obtain ⟨j, hj, hα'⟩ := ((isPolymatroidalIdeal_iff I).mp hI).2 α hα β hβ i hi
      let α' : V →₀ ℕ := α - Finsupp.single i 1 + Finsupp.single j 1
      have hij : i ≠ j := fun h ↦ by subst h; omega
      have hadj : (linearRelationGraph I).Adj i j := by
        refine linearRelationGraph_adj.mpr ⟨hij, α', hα', α, hα, ?_⟩
        rw [add_right_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]
      have hcomp_eq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      have hstep_sum : ∑ v ∈ S, α' v = ∑ v ∈ S, α v := by
        have hadd := sum_step_add_single S α (j := j) (by omega : 1 ≤ α i)
        change (∑ v ∈ S, α' v) + _ = _ at hadd
        by_cases hiC : (linearRelationGraph I).connectedComponentMk i = C
        · have hiS : i ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
            ⟨Finset.mem_univ i, hiC⟩
          have hjS : j ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
            ⟨Finset.mem_univ j, hcomp_eq.symm.trans hiC⟩
          rw [sum_single_mem hiS, sum_single_mem hjS] at hadd; omega
        · have hiS : i ∉ S := fun h ↦ hiC ((@Finset.mem_filter _ _ (Classical.decPred _)).mp h).2
          have hjS : j ∉ S := fun h ↦
            hiC (hcomp_eq.trans ((@Finset.mem_filter _ _ (Classical.decPred _)).mp h).2)
          rw [sum_single_notMem hiS, sum_single_notMem hjS] at hadd; omega
      have hdec := finsuppNatDist_elemStep α β hi hj
      rw [hdist] at hdec
      exact hstep_sum.symm.trans (ih (finsuppNatDist α' β) (by dsimp [α']; omega) α' hα' rfl)

/-- The invariant degree `connectedComponentDeg I C` of a polymatroidal ideal `I` on a
connected component `C` of `linearRelationGraph I` (`0` when `I = ⊥` or `I` is not
polymatroidal). -/
@[expose] noncomputable def IsPolymatroidalIdeal.connectedComponentDeg {V R : Type*}
    [CommSemiring R] [Fintype V] (I : Ideal (MvPolynomial V R))
    (C : (linearRelationGraph I).ConnectedComponent) : ℕ :=
  @dite ℕ (IsPolymatroidalIdeal I ∧ I ≠ ⊥) (Classical.propDecidable _)
    (fun h ↦
      ∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
          (Classical.decPred _) Finset.univ,
        (h.1.minimalMonomialExponents_nonempty h.2).some v)
    (fun _ ↦ 0)

/-- Definitional unfolding of `MvPolynomial.IsPolymatroidalIdeal.connectedComponentDeg`. -/
lemma IsPolymatroidalIdeal.connectedComponentDeg_def {V R : Type*} [CommSemiring R] [Fintype V]
    (I : Ideal (MvPolynomial V R)) (C : (linearRelationGraph I).ConnectedComponent) :
    IsPolymatroidalIdeal.connectedComponentDeg I C =
      @dite ℕ (IsPolymatroidalIdeal I ∧ I ≠ ⊥) (Classical.propDecidable _)
        (fun h ↦
          ∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
              (Classical.decPred _) Finset.univ,
            (h.1.minimalMonomialExponents_nonempty h.2).some v)
        (fun _ ↦ 0) := rfl

/-- For any `α ∈ minimalMonomialExponents I`, the sum of `α` over component `C` equals
`connectedComponentDeg I C`. -/
theorem IsPolymatroidalIdeal.sum_connectedComponent_eq_connectedComponentDeg {V R : Type*}
    [CommSemiring R] [Fintype V] {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (C : (linearRelationGraph I).ConnectedComponent) {α : V →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents I) :
    (∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ, α v) =
      IsPolymatroidalIdeal.connectedComponentDeg I C := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · have hItop : I = ⊤ := Subsingleton.elim I ⊤
    have hα0 : α = 0 := by
      have h0 : (0 : V →₀ ℕ) ∈ monomialUpperSet I :=
        mem_monomialUpperSet_iff.mpr (hItop ▸ Submodule.mem_top)
      exact (hα.eq_of_le h0 bot_le).symm
    have hIbot : I = ⊥ := Subsingleton.elim I ⊥
    rw [IsPolymatroidalIdeal.connectedComponentDeg_def,
      dite_eq_right (fun h : IsPolymatroidalIdeal I ∧ I ≠ ⊥ ↦ absurd hIbot h.2), hα0]
    simp
  · have hne : I ≠ ⊥ := fun hbot ↦ by
      have hmem : monomial α (1 : R) ∈ (⊥ : Ideal (MvPolynomial V R)) := hbot ▸ hα.prop
      rw [Ideal.mem_bot, monomial_eq_zero] at hmem
      exact one_ne_zero hmem
    rw [IsPolymatroidalIdeal.connectedComponentDeg_def, dite_eq_left (⟨hI, hne⟩ : _)]
    exact hI.sum_component_eq C hα (hI.minimalMonomialExponents_nonempty hne).some_mem

/-- The component degrees of a nonzero polymatroidal ideal generated in degree `d` sum to `d`. -/
theorem IsPolymatroidalIdeal.sum_connectedComponentDeg {V R : Type*} [CommSemiring R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsPolymatroidalIdeal I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) :
    ∑ C : (linearRelationGraph I).ConnectedComponent,
        IsPolymatroidalIdeal.connectedComponentDeg I C = d := by
  classical
  obtain ⟨α, hα⟩ := hI.minimalMonomialExponents_nonempty hne_bot
  have hsum :
      ∑ C : (linearRelationGraph I).ConnectedComponent,
          IsPolymatroidalIdeal.connectedComponentDeg I C =
        ∑ C : (linearRelationGraph I).ConnectedComponent,
          ∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
              (Classical.decPred _) Finset.univ, α v :=
    Finset.sum_congr rfl fun C _ ↦ (hI.sum_connectedComponent_eq_connectedComponentDeg C hα).symm
  rw [hsum]
  have hfib := @Finset.sum_fiberwise _ _ _ _ (Classical.decEq _) _
    (Finset.univ : Finset V) (linearRelationGraph I).connectedComponentMk (fun v ↦ α v)
  change (∑ C : (linearRelationGraph I).ConnectedComponent,
      ∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
          (Classical.decPred _) Finset.univ, α v) = d
  erw [hfib]
  rw [← Finsupp.degree_eq_sum, hd.2 α hα]

/-- For a fully supported polymatroidal ideal `I`, every component degree is positive. -/
theorem IsPolymatroidalIdeal.connectedComponentDeg_pos {V R : Type*} [CommSemiring R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I)
    (C : (linearRelationGraph I).ConnectedComponent) :
    0 < IsPolymatroidalIdeal.connectedComponentDeg I C := by
  classical
  obtain ⟨v, hv⟩ := C.exists_rep
  have hvC : (linearRelationGraph I).connectedComponentMk v = C := hv
  obtain ⟨α, hα, hv_supp⟩ := mem_idealVarSupport_iff.mp ((isFullSupported_iff I).mp hfull v)
  rw [← hI.sum_connectedComponent_eq_connectedComponentDeg C hα]
  have hv_mem : v ∈ @Finset.filter V (fun w : V ↦
      (linearRelationGraph I).connectedComponentMk w = C) (Classical.decPred _) Finset.univ :=
    (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ v, hvC⟩
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_supp))
    (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) hv_mem)

/-- For a fully supported polymatroidal ideal `I` of degree `d`, the number of connected
components of `linearRelationGraph I` is at most `d`. -/
theorem IsPolymatroidalIdeal.card_connectedComponent_le {V R : Type*} [CommSemiring R] [Finite V]
    {I : Ideal (MvPolynomial V R)} [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d) :
    Fintype.card (linearRelationGraph I).ConnectedComponent ≤ d := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : Nonempty V
  · rw [← hI.sum_connectedComponentDeg hfull.ne_bot hd, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun C _ ↦ hI.connectedComponentDeg_pos hfull C
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [Fintype.card_eq_zero]; exact Nat.zero_le d

private lemma walk_induce_vertices {V R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) :
    ∀ {u v : V}, (linearRelationGraph I).Walk u v →
      ∀ (hu : u ∈ linearRelationVertices I) (hv : v ∈ linearRelationVertices I),
        ((linearRelationGraph I).induce (linearRelationVertices I)).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, hu, hv => by
    have : (⟨_, hu⟩ : linearRelationVertices I) = ⟨_, hv⟩ := Subtype.ext rfl; rw [this]
  | _, _, .cons hxy q, _, hv =>
    SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hxy))
      (walk_induce_vertices I q (mem_linearRelationVertices_iff.mpr ⟨_, hxy.symm⟩) hv)

/-- For a fully supported polymatroidal ideal `I` of degree `d`, the active linear-relation
component count `linearRelationComponentCount I` is at most `d`. -/
theorem IsPolymatroidalIdeal.linearRelationComponentCount_le {V R : Type*} [CommSemiring R]
    [Finite V] {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (hfull : IsFullSupported I) {d : ℕ} (hd : IsGeneratedInSingleDegree I d) :
    linearRelationComponentCount I ≤ d := by
  let φ : (linearRelationGraph I).induce (linearRelationVertices I) →g linearRelationGraph I :=
    ⟨Subtype.val, id⟩
  have hinj : Function.Injective (SimpleGraph.ConnectedComponent.map φ) := by
    refine SimpleGraph.ConnectedComponent.ind₂ fun u v huv ↦ ?_
    simp only [SimpleGraph.ConnectedComponent.map_mk, φ, SimpleGraph.ConnectedComponent.eq] at huv
    obtain ⟨w⟩ := huv
    exact SimpleGraph.ConnectedComponent.sound (walk_induce_vertices I w u.2 v.2)
  let _ : Fintype (linearRelationGraph I).ConnectedComponent := Fintype.ofFinite _
  rw [linearRelationComponentCount_def]
  calc Nat.card ((linearRelationGraph I).induce (linearRelationVertices I)).ConnectedComponent
      ≤ Nat.card (linearRelationGraph I).ConnectedComponent := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card (linearRelationGraph I).ConnectedComponent := Nat.card_eq_fintype_card
    _ ≤ d := hI.card_connectedComponent_le hfull hd

/-- Every fully supported polymatroidal ideal `I` is contained in the coordinate variable prime
ideal of each connected component of `linearRelationGraph I`. -/
theorem IsPolymatroidalIdeal.le_coordVarIdeal_of_connectedComponent {V R : Type*} [CommSemiring R]
    [Finite V] {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (hfull : IsFullSupported I) (C : (linearRelationGraph I).ConnectedComponent) :
    I ≤ coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  conv_lhs => rw [hI.isMonomialIdeal.eq_span_minimalMonomialExponents]
  rw [Ideal.span_le]
  rintro _ ⟨α, hα, rfl⟩
  dsimp only
  let S : Finset V := @Finset.filter V
    (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C) (Classical.decPred _) Finset.univ
  have hpos : 0 < ∑ v ∈ S, α v := by
    rw [hI.sum_connectedComponent_eq_connectedComponentDeg C hα]
    exact hI.connectedComponentDeg_pos hfull C
  have hex : ∃ v ∈ S, 0 < α v := by
    by_contra hall; push Not at hall
    have h0 : ∑ v ∈ S, α v = 0 := Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hall v hv)
    omega
  obtain ⟨v, hv_mem, hv_pos⟩ := hex
  have hmul : monomial α (1 : R) = monomial (α - Finsupp.single v 1) (1 : R) * X v := by
    rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv_pos)]
  rw [SetLike.mem_coe, hmul]
  refine Ideal.mul_mem_left _ _ ?_
  rw [coordVarIdeal_def]
  exact Ideal.subset_span ⟨v, ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hv_mem).2, rfl⟩

private lemma sum_connectedComponent_pow {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (C : (linearRelationGraph I).ConnectedComponent) :
    ∀ (t : ℕ) {γ : V →₀ ℕ}, γ ∈ minimalMonomialExponents (I ^ t) →
      (∑ v ∈ @Finset.filter V (fun v ↦ (linearRelationGraph I).connectedComponentMk v = C)
          (Classical.decPred _) Finset.univ, γ v) =
        t * IsPolymatroidalIdeal.connectedComponentDeg I C
  | 0, γ, hγ => by
    rw [pow_zero, Ideal.one_eq_top] at hγ
    have h0 : (0 : V →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial V R)) :=
      mem_monomialUpperSet_iff.mpr Submodule.mem_top
    simp [(hγ.eq_of_le h0 (bot_le : (0 : V →₀ ℕ) ≤ γ)).symm]
  | t + 1, γ, hγ => by
    obtain ⟨_, hd₁⟩ := (hI.pow t).exists_isGeneratedInSingleDegree
    obtain ⟨_, hd₂⟩ := hI.exists_isGeneratedInSingleDegree
    rw [pow_succ, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hd₁ hd₂] at hγ
    obtain ⟨α, hα, β, hβ, rfl⟩ := hγ
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    rw [sum_connectedComponent_pow hI C t hα,
      hI.sum_connectedComponent_eq_connectedComponentDeg C hβ, Nat.succ_mul]

/-- **Herzog–Vladoiu Component Depth Lower Bound (`[HV]`)**: for any nonzero polymatroidal ideal
`I` and any `t : ℕ`, `|ConnectedComponent (linearRelationGraph I)| - 1 ≤ depth_𝔪 (k[X_V] ⧸ I ^ t)`.
-/
theorem IsPolymatroidalIdeal.card_connectedComponent_sub_one_le_depth_pow {V : Type v} {k : Type u}
    [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsPolymatroidalIdeal I) (_hne_bot : I ≠ ⊥) (t : ℕ) :
    ((Fintype.card (linearRelationGraph I).ConnectedComponent - 1 : ℕ) : ℕ∞) ≤
      (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t)) := by
  let _ : Fintype V := Fintype.ofFinite V
  cases t with
  | zero =>
    have : Subsingleton (MvPolynomial V k ⧸ (⊤ : Ideal (MvPolynomial V k))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    conv_rhs => rw [pow_zero, Ideal.one_eq_top, Ideal.depth_eq_top_of_subsingleton]
    exact le_top
  | succ n =>
    classical
    let e : V ≃ Fin (Fintype.card V) := (Fintype.truncEquivFin V).out
    let _ : LinearOrder V := LinearOrder.lift' e e.injective
    let S : (linearRelationGraph I).ConnectedComponent → Finset V := fun C ↦
      @Finset.filter V (fun v : V ↦ (linearRelationGraph I).connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ
    have hSne : ∀ C, (S C).Nonempty := fun C ↦ by
      obtain ⟨v, rfl⟩ := C.exists_rep
      exact ⟨v, (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ v, rfl⟩⟩
    let maxVert : (linearRelationGraph I).ConnectedComponent → V := fun C ↦ (S C).max' (hSne C)
    have hmax_mem : ∀ C, maxVert C ∈ S C := fun C ↦ Finset.max'_mem (S C) (hSne C)
    have hinj : Function.Injective maxVert := fun C₁ C₂ h ↦ by
      have h1 := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp (hmax_mem C₁)).2
      have h2 := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp (hmax_mem C₂)).2
      rw [← h1, h, h2]
    let M : Finset V := Finset.univ.image maxVert
    have hMcard : M.card = Fintype.card (linearRelationGraph I).ConnectedComponent := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hc : ∀ γ ∈ minimalMonomialExponents (I ^ (n + 1)),
        (revlexColonSet (I ^ (n + 1)) γ).card ≤
          Fintype.card V - Fintype.card (linearRelationGraph I).ConnectedComponent :=
      fun γ hγ ↦ by
        have hsub : revlexColonSet (I ^ (n + 1)) γ ⊆ Finset.univ \ M := fun r hr ↦ by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun hrM ↦ ?_⟩
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hrM
          obtain ⟨b, hrb, _, hγ'⟩ := mem_revlexColonSet_iff.mp hr
          have hb_not : b ∉ S C := fun hbS ↦ not_lt_of_ge (Finset.le_max' (S C) b hbS) hrb
          have h1 := sum_connectedComponent_pow hI C (n + 1) hγ'
          have h2 := sum_connectedComponent_pow hI C (n + 1) hγ
          have h3 : ∀ v ∈ S C, (γ - Finsupp.single b 1 + Finsupp.single (maxVert C) 1 : V →₀ ℕ) v =
              γ v + (Finsupp.single (maxVert C) 1 : V →₀ ℕ) v := fun v hv ↦ by
            have hvb : v ≠ b := fun h ↦ hb_not (h ▸ hv)
            simp [hvb]
          have h4 := Finset.sum_congr rfl h3
          rw [Finset.sum_add_distrib, sum_single_mem (hmax_mem C)] at h4
          change ∑ v ∈ S C, (γ - Finsupp.single b 1 + Finsupp.single (maxVert C) 1 : V →₀ ℕ) v =
              (∑ v ∈ S C, γ v) + 1 at h4
          change ∑ v ∈ S C, (γ - Finsupp.single b 1 + Finsupp.single (maxVert C) 1 : V →₀ ℕ) v = _
            at h1
          change ∑ v ∈ S C, γ v = _ at h2
          rw [h1, h2] at h4
          omega
        calc (revlexColonSet (I ^ (n + 1)) γ).card
            ≤ (Finset.univ \ M).card := Finset.card_le_card hsub
          _ = Fintype.card V - M.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
          _ = Fintype.card V - Fintype.card (linearRelationGraph I).ConnectedComponent := by
              rw [hMcard]
    have hle := (hI.pow (n + 1)).le_depth_idealOfVars_quotient_of_revlexColonSet hc
    have hM_le : Fintype.card (linearRelationGraph I).ConnectedComponent ≤ Fintype.card V := by
      rw [← hMcard]; exact Finset.card_le_univ M
    have hdiff : Fintype.card V -
        (Fintype.card V - Fintype.card (linearRelationGraph I).ConnectedComponent) - 1 =
        Fintype.card (linearRelationGraph I).ConnectedComponent - 1 := by omega
    rwa [hdiff] at hle

private lemma componentDeg_eq_one_of_card_eq {V R : Type*} [CommSemiring R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d) :
    ∀ C : (linearRelationGraph I).ConnectedComponent,
      IsPolymatroidalIdeal.connectedComponentDeg I C = 1 := by
  have hsum := hI.sum_connectedComponentDeg hne_bot hd
  rw [← hcard, ← Finset.card_univ, Finset.card_eq_sum_ones] at hsum
  have h_eq := (Finset.sum_eq_sum_iff_of_le (fun C _ ↦ hI.connectedComponentDeg_pos hfull C)).mp
    hsum.symm
  exact fun C ↦ (h_eq C (Finset.mem_univ C)).symm

private lemma mem_minExp_step_adj {V R : Type*} [CommSemiring R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (hdeg1 : ∀ C : (linearRelationGraph I).ConnectedComponent,
      IsPolymatroidalIdeal.connectedComponentDeg I C = 1)
    {α : V →₀ ℕ} (hα : α ∈ minimalMonomialExponents I) {x y : V}
    (hadj : (linearRelationGraph I).Adj x y) (hx : 1 ≤ α x) :
    α - Finsupp.single x 1 + Finsupp.single y 1 ∈ minimalMonomialExponents I := by
  classical
  let C := (linearRelationGraph I).connectedComponentMk x
  let S : Finset V := @Finset.filter V
    (fun v : V ↦ (linearRelationGraph I).connectedComponentMk v = C)
    (Classical.decPred _) Finset.univ
  obtain ⟨hxy, β₁, hβ₁, β₂, _, heq⟩ := linearRelationGraph_adj.mp hadj
  have hyC : (linearRelationGraph I).connectedComponentMk y = C :=
    (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
  have hxS : x ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ x, rfl⟩
  have hyS : y ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ y, hyC⟩
  have heqy := congrFun (congrArg DFunLike.coe heq) y
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hxy.symm,
    add_zero] at heqy
  have hβ₁_sum : ∑ v ∈ S, β₁ v = 1 :=
    (hI.sum_connectedComponent_eq_connectedComponentDeg C hβ₁).trans (hdeg1 C)
  have hβ₁_le : β₁ x + β₁ y ≤ 1 := by
    rw [← hβ₁_sum]; exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hxS hyS hxy
  have hβ₁x : β₁ x = 0 := by omega
  obtain ⟨j, haj, hα', _⟩ := hI.symmetric_exchange hα hβ₁ (by omega : β₁ x < α x)
  have hjS : j ∈ S := by
    by_contra hj_not
    have h1 := (hI.sum_connectedComponent_eq_connectedComponentDeg C hα).trans (hdeg1 C)
    have h2 := (hI.sum_connectedComponent_eq_connectedComponentDeg C hα').trans (hdeg1 C)
    have hadd := sum_step_add_single S α (j := j) hx
    rw [sum_single_mem hxS, sum_single_notMem hj_not] at hadd
    change ∑ v ∈ S, α v = 1 at h1
    change ∑ v ∈ S, (α - Finsupp.single x 1 + Finsupp.single j 1 : V →₀ ℕ) v = 1 at h2
    omega
  have hjy : j = y := by
    by_contra hne
    have h_le := Finset.add_le_sum (f := β₁) (fun _ _ ↦ Nat.zero_le _) hjS hyS hne
    omega
  rwa [hjy] at hα'

private lemma mem_minExp_step_walk {V R : Type*} [CommSemiring R] [Fintype V]
    {I : Ideal (MvPolynomial V R)} (hI : IsPolymatroidalIdeal I)
    (hdeg1 : ∀ C : (linearRelationGraph I).ConnectedComponent,
      IsPolymatroidalIdeal.connectedComponentDeg I C = 1) :
    ∀ {u v : V}, (linearRelationGraph I).Walk u v → ∀ {α : V →₀ ℕ},
      α ∈ minimalMonomialExponents I → 1 ≤ α u →
      α - Finsupp.single u 1 + Finsupp.single v 1 ∈ minimalMonomialExponents I
  | _, _, .nil, _, hα, hu => by rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hu)]
  | u, _, @SimpleGraph.Walk.cons _ _ _ z _ hadj q, α, hα, hu => by
    have hα₁ := mem_minExp_step_adj hI hdeg1 hα hadj hu
    have hy1 : 1 ≤ (α - Finsupp.single u 1 + Finsupp.single z 1 : V →₀ ℕ) z := by
      simp [hadj.ne.symm]
    have hα₂ := mem_minExp_step_walk hI hdeg1 q hα₁ hy1
    have heq : (α - Finsupp.single u 1 + Finsupp.single z 1) - Finsupp.single z 1 =
        α - Finsupp.single u 1 := add_tsub_cancel_right _ _
    rwa [heq] at hα₂

private lemma sum_single_le_of_forall {V C : Type*} [Fintype C] (w : C → V)
    (hwinj : Function.Injective w) {α : V →₀ ℕ} (hpos : ∀ c : C, 1 ≤ α (w c)) :
    (∑ c : C, Finsupp.single (w c) 1) ≤ α :=
  (Finsupp.le_def).mpr fun v ↦ by
    classical
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hv : ∃ c : C, w c = v
    · obtain ⟨c₀, rfl⟩ := hv
      rw [Finset.sum_eq_single c₀
        (fun c _ hc ↦ Finsupp.single_eq_of_ne (fun h ↦ hc (hwinj h.symm)))
        (fun h ↦ absurd (Finset.mem_univ c₀) h), Finsupp.single_eq_same]
      exact hpos c₀
    · rw [Finset.sum_eq_zero fun c _ ↦ Finsupp.single_eq_of_ne fun h ↦ hv ⟨c, h.symm⟩]
      exact Nat.zero_le _

private lemma iInf_coordVarIdeal_le_of_card_eq {V R : Type*} [CommSemiring R] [Nontrivial R]
    [Finite V] {I : Ideal (MvPolynomial V R)} [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsPolymatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d) :
    (⨅ C : (linearRelationGraph I).ConnectedComponent,
      coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C}) ≤ I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg1 := componentDeg_eq_one_of_card_eq hI hfull hne_bot hd hcard
  have hmon : IsMonomialIdeal (⨅ C : (linearRelationGraph I).ConnectedComponent,
      coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C}) :=
    isMonomialIdeal_iInf fun C ↦ isMonomialIdeal_coordVarIdeal R _
  rw [← hmon.monomialUpperSet_subset_iff]
  intro γ hγ
  rw [SetLike.mem_coe, mem_monomialUpperSet_iff, Ideal.mem_iInf] at hγ
  have hex_w : ∀ C : (linearRelationGraph I).ConnectedComponent,
      ∃ v : V, (linearRelationGraph I).connectedComponentMk v = C ∧ 1 ≤ γ v := fun C ↦ by
    obtain ⟨v, hvC, hγv⟩ := (mem_coordVarIdeal_monomial_one_iff _ γ).mp (hγ C)
    exact ⟨v, hvC, Nat.pos_of_ne_zero hγv⟩
  choose w hw_comp hw_pos using hex_w
  have hwinj : Function.Injective w := fun C₁ C₂ h ↦ by rw [← hw_comp C₁, h, hw_comp C₂]
  obtain ⟨α₀, hα₀⟩ := hI.minimalMonomialExponents_nonempty hne_bot
  have hchoose : ∀ T : Finset (linearRelationGraph I).ConnectedComponent,
      ∃ α ∈ minimalMonomialExponents I, ∀ C ∈ T, 1 ≤ α (w C) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => exact ⟨α₀, hα₀, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert C T' hCT ih =>
      obtain ⟨α, hα, hT'⟩ := ih
      let S : Finset V := @Finset.filter V
        (fun v : V ↦ (linearRelationGraph I).connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ
      have hsum : ∑ v ∈ S, α v = 1 :=
        (hI.sum_connectedComponent_eq_connectedComponentDeg C hα).trans (hdeg1 C)
      have hex_u : ∃ u ∈ S, 0 < α u := by
        by_contra hall; push Not at hall
        have h0 : ∑ v ∈ S, α v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hall v hv)
        omega
      obtain ⟨u, hu_mem, hu_pos⟩ := hex_u
      have huC := ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hu_mem).2
      obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact (huC.trans (hw_comp C).symm)
      refine ⟨α - Finsupp.single u 1 + Finsupp.single (w C) 1,
        mem_minExp_step_walk hI hdeg1 walk hα hu_pos, fun D hD ↦ ?_⟩
      rcases Finset.mem_insert.mp hD with rfl | hDT'
      · by_cases hwu : w D = u
        · rw [hwu, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hu_pos)]; exact hu_pos
        · simp [hwu]
      · have hDC : D ≠ C := fun h ↦ hCT (h ▸ hDT')
        have hwDu : w D ≠ u := fun h ↦ hDC ((hw_comp D).symm.trans (h ▸ huC))
        have hwDC : w D ≠ w C := fun h ↦ hDC (hwinj h)
        simpa [hwDu, hwDC] using hT' D hDT'
  obtain ⟨α, hα, hα_all⟩ := hchoose Finset.univ
  have hsum_w : (∑ C : (linearRelationGraph I).ConnectedComponent,
      Finsupp.single (w C) 1).degree = d := by
    rw [map_sum]; simp [Finsupp.degree_single, hcard]
  obtain ⟨δ, hδ⟩ := exists_add_of_le
    (sum_single_le_of_forall w hwinj (fun C ↦ hα_all C (Finset.mem_univ C)))
  have hdegδ : δ.degree = 0 := by
    have := congrArg Finsupp.degree hδ
    rw [map_add, hsum_w, hd.2 α hα] at this; omega
  rw [(Finsupp.degree_eq_zero_iff δ).mp hdegδ, add_zero] at hδ
  exact mem_monomialUpperSet_iff.mpr
    (monomial_one_mem_of_le (hδ ▸ sum_single_le_of_forall w hwinj hw_pos) hα.prop)

/-- **Herzog–Vladoiu Ideal Product Decomposition (`[HV]`)**: when the number of connected
components of `linearRelationGraph I` equals the generating degree `d` of a nonzero fully
supported matroidal ideal `I`, `I` splits as the product of the coordinate variable prime ideals
of its connected components. -/
theorem IsMatroidalIdeal.eq_prod_coordVarIdeal_of_card_connectedComponent_eq {V R : Type*}
    [CommSemiring R] [Nontrivial R] [Finite V] {I : Ideal (MvPolynomial V R)}
    [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d) :
    I = ∏ C : (linearRelationGraph I).ConnectedComponent,
      coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : (linearRelationGraph I).ConnectedComponent → Ideal (MvPolynomial V R) := fun C ↦
    coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C}
  have hdeg1 := componentDeg_eq_one_of_card_eq hI.isPolymatroidalIdeal hfull hne_bot hd hcard
  have hgen_mem : ∀ α ∈ minimalMonomialExponents I,
      monomial α (1 : R) ∈ ∏ C : (linearRelationGraph I).ConnectedComponent, P C := fun α hα ↦ by
    have hex_in : ∀ C : (linearRelationGraph I).ConnectedComponent,
        ∃ v : V, (linearRelationGraph I).connectedComponentMk v = C ∧ 1 ≤ α v := fun C ↦ by
      let S : Finset V := @Finset.filter V
        (fun v : V ↦ (linearRelationGraph I).connectedComponentMk v = C)
        (Classical.decPred _) Finset.univ
      have hsum : ∑ v ∈ S, α v = 1 :=
        (hI.isPolymatroidalIdeal.sum_connectedComponent_eq_connectedComponentDeg C hα).trans
          (hdeg1 C)
      have hex : ∃ v ∈ S, 0 < α v := by
        by_contra hall; push Not at hall
        have h0 : ∑ v ∈ S, α v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hall v hv)
        omega
      obtain ⟨v, hv, hpos⟩ := hex
      exact ⟨v, ((@Finset.mem_filter _ _ (Classical.decPred _)).mp hv).2, hpos⟩
    choose w hw_comp hw_pos using hex_in
    have hwinj : Function.Injective w := fun C₁ C₂ h ↦ by rw [← hw_comp C₁, h, hw_comp C₂]
    have hprod_mem : ∀ s : Finset (linearRelationGraph I).ConnectedComponent,
        (∏ C ∈ s, X (w C) : MvPolynomial V R) ∈ ∏ C ∈ s, P C := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [Ideal.one_eq_top]
      | insert C s' hC ih =>
        rw [Finset.prod_insert hC, Finset.prod_insert hC]
        refine Ideal.mul_mem_mul ?_ ih
        change X (w C) ∈ coordVarIdeal R _
        rw [coordVarIdeal_def]
        exact Ideal.subset_span ⟨w C, hw_comp C, rfl⟩
    have hprod_X : ∀ s : Finset (linearRelationGraph I).ConnectedComponent,
        (∏ C ∈ s, X (w C) : MvPolynomial V R) =
          monomial (∑ C ∈ s, Finsupp.single (w C) 1) (1 : R) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, Finset.sum_empty, one_def]
      | insert C s' hC ih =>
        rw [Finset.prod_insert hC, Finset.sum_insert hC, ih, X, monomial_mul_monomial, mul_one]
    refine monomial_one_mem_of_le (sum_single_le_of_forall w hwinj hw_pos) ?_
    rw [← hprod_X Finset.univ]
    exact hprod_mem Finset.univ
  have hI_le_prod : I ≤ ∏ C : (linearRelationGraph I).ConnectedComponent, P C := by
    conv_lhs => rw [hI.isPolymatroidalIdeal.isMonomialIdeal.eq_span_minimalMonomialExponents]
    exact Ideal.span_le.mpr fun _ ⟨α, hα, hEq⟩ ↦ hEq ▸ hgen_mem α hα
  have hprod_le_iInf : (∏ C : (linearRelationGraph I).ConnectedComponent, P C) ≤
      ⨅ C : (linearRelationGraph I).ConnectedComponent, P C := by
    refine le_iInf fun C₀ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ P (Finset.mem_univ C₀)]
    exact Ideal.mul_le_inf.trans inf_le_left
  exact le_antisymm hI_le_prod (hprod_le_iInf.trans
    (iInf_coordVarIdeal_le_of_card_eq hI.isPolymatroidalIdeal hfull hne_bot hd hcard))

/-- **Herzog–Vladoiu Ideal Intersection Decomposition (`[HV]`)**: under the hypotheses of
`eq_prod_coordVarIdeal_of_card_connectedComponent_eq`, `I` equals the intersection of the
coordinate variable prime ideals of its connected components. -/
theorem IsMatroidalIdeal.eq_iInf_coordVarIdeal_of_card_connectedComponent_eq {V R : Type*}
    [CommSemiring R] [Nontrivial R] [Finite V] {I : Ideal (MvPolynomial V R)}
    [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hne_bot : I ≠ ⊥) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d) :
    I = ⨅ C : (linearRelationGraph I).ConnectedComponent,
      coordVarIdeal R {v : V | (linearRelationGraph I).connectedComponentMk v = C} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact le_antisymm
    (le_iInf fun C ↦ hI.isPolymatroidalIdeal.le_coordVarIdeal_of_connectedComponent hfull C)
    (iInf_coordVarIdeal_le_of_card_eq hI.isPolymatroidalIdeal hfull hne_bot hd hcard)

/-- **Herzog–Vladoiu Constant Power Depth (`[HV]`)**: when the component count equals `d`,
every positive power `I ^ t` (`1 ≤ t`) satisfies `depth_𝔪 (k[X_V] ⧸ I ^ t) = d - 1`. -/
theorem IsMatroidalIdeal.depth_pow_eq_sub_one_of_card_connectedComponent_eq {V : Type v}
    {k : Type u} [Field k] [Finite V] [Nonempty V] {I : Ideal (MvPolynomial V k)}
    [Fintype (linearRelationGraph I).ConnectedComponent]
    (hI : IsMatroidalIdeal I) (hfull : IsFullSupported I) (hne_top : I ≠ ⊤) {d : ℕ}
    (hd : IsGeneratedInSingleDegree I d)
    (hcard : Fintype.card (linearRelationGraph I).ConnectedComponent = d)
    {t : ℕ} (ht : 1 ≤ t) :
    (idealOfVars V k).depth (ModuleCat.of (MvPolynomial V k) (MvPolynomial V k ⧸ I ^ t)) =
      ((d - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hanti := hI.isPolymatroidalIdeal.depth_idealOfVars_quotient_pow_antitone ht
    dsimp only at hanti
    rwa [pow_one, hI.depth_idealOfVars_quotient_eq_sub_one hfull hne_top hd] at hanti
  · have hlow := hI.isPolymatroidalIdeal.card_connectedComponent_sub_one_le_depth_pow
      hfull.ne_bot t
    rwa [hcard] at hlow

end LinearRelationComponents

/-! ### 5. Matroidal depth-drop witness over `ℚ` -/

section Witness

private lemma X_mul_X_eq_monomial' {V R : Type*} [CommSemiring R] (i j : V) :
    X i * X j = monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : R) := by
  rw [X, X, monomial_mul_monomial, mul_one]

/-- The complete-graph squarefree quadratic ideal
`(X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3, X 0 * X 1, X 2 * X 3) ⊆ ℚ[X_0, X_1, X_2, X_3]`,
which is matroidal with `depth (R / I) = 1` yet `depth (R / I ^ 2) = 0`. -/
@[expose] noncomputable def matroidalDepthDropWitnessIdeal : Ideal (MvPolynomial (Fin 4) ℚ) :=
  Ideal.span {X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3, X 0 * X 1, X 2 * X 3}

/-- Definitional unfolding of `MvPolynomial.matroidalDepthDropWitnessIdeal`. -/
lemma matroidalDepthDropWitnessIdeal_def :
    matroidalDepthDropWitnessIdeal =
      Ideal.span {X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3, X 0 * X 1, X 2 * X 3} := rfl

private noncomputable def dropWitnessSet : Set (Fin 4 →₀ ℕ) :=
  {α : Fin 4 →₀ ℕ | α.degree = 2 ∧ ∀ i : Fin 4, α i ≤ 1}

private lemma single_add_single_mem_dropWitness {a b : Fin 4} (hab : a ≠ b) :
    Finsupp.single a 1 + Finsupp.single b 1 ∈ dropWitnessSet :=
  ⟨by simp [map_add, Finsupp.degree_single], fun i ↦ by
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> subst_vars <;> omega⟩

private lemma mem_dropWitnessSet_cases {α : Fin 4 →₀ ℕ} (hα : α ∈ dropWitnessSet) :
    α = Finsupp.single 0 1 + Finsupp.single 2 1 ∨
      α = Finsupp.single 0 1 + Finsupp.single 3 1 ∨
      α = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
      α = Finsupp.single 1 1 + Finsupp.single 3 1 ∨
      α = Finsupp.single 0 1 + Finsupp.single 1 1 ∨
      α = Finsupp.single 2 1 + Finsupp.single 3 1 := by
  rcases hα with ⟨hdeg, hle⟩
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  interval_cases ha0 : α 0 <;> interval_cases ha1 : α 1 <;>
    interval_cases ha2 : α 2 <;> interval_cases ha3 : α 3 <;> try omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext k; fin_cases k <;> simp [*])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> simp [*]))))
  · exact Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> simp [*])))
  · exact Or.inr (Or.inl (by ext k; fin_cases k <;> simp [*]))
  · exact Or.inl (by ext k; fin_cases k <;> simp [*])
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> simp [*])))))

private lemma span_dropWitness :
    matroidalDepthDropWitnessIdeal =
      Ideal.span ((fun α : Fin 4 →₀ ℕ ↦ monomial α (1 : ℚ)) '' dropWitnessSet) := by
  rw [matroidalDepthDropWitnessIdeal_def]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, single_add_single_mem_dropWitness (by decide : (0 : Fin 4) ≠ 2),
        (X_mul_X_eq_monomial' 0 2).symm⟩
    · exact ⟨_, single_add_single_mem_dropWitness (by decide : (0 : Fin 4) ≠ 3),
        (X_mul_X_eq_monomial' 0 3).symm⟩
    · exact ⟨_, single_add_single_mem_dropWitness (by decide : (1 : Fin 4) ≠ 2),
        (X_mul_X_eq_monomial' 1 2).symm⟩
    · exact ⟨_, single_add_single_mem_dropWitness (by decide : (1 : Fin 4) ≠ 3),
        (X_mul_X_eq_monomial' 1 3).symm⟩
    · exact ⟨_, single_add_single_mem_dropWitness (by decide : (0 : Fin 4) ≠ 1),
        (X_mul_X_eq_monomial' 0 1).symm⟩
    · exact ⟨_, single_add_single_mem_dropWitness (by decide : (2 : Fin 4) ≠ 3),
        (X_mul_X_eq_monomial' 2 3).symm⟩
  · rintro ⟨α, hα, rfl⟩
    rcases mem_dropWitnessSet_cases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (X_mul_X_eq_monomial' 0 2).symm
    · exact Or.inr (Or.inl (X_mul_X_eq_monomial' 0 3).symm)
    · exact Or.inr (Or.inr (Or.inl (X_mul_X_eq_monomial' 1 2).symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (X_mul_X_eq_monomial' 1 3).symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (X_mul_X_eq_monomial' 0 1).symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (X_mul_X_eq_monomial' 2 3).symm))))

private lemma minExp_dropWitness :
    minimalMonomialExponents matroidalDepthDropWitnessIdeal = dropWitnessSet :=
  minimalMonomialExponents_eq_of_span_same_degree (d := 2) span_dropWitness fun _ h ↦ h.1

/-- `matroidalDepthDropWitnessIdeal` is a matroidal ideal. -/
theorem isMatroidalIdeal_matroidalDepthDropWitnessIdeal :
    IsMatroidalIdeal matroidalDepthDropWitnessIdeal := by
  have hsq : IsSquarefreeMonomialIdeal matroidalDepthDropWitnessIdeal := by
    refine isSquarefreeMonomialIdeal_iff.mpr
      ⟨{{0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 1}, {2, 3}}, ?_⟩
    rw [matroidalDepthDropWitnessIdeal_def]
    simp only [Set.image_insert_eq, Set.image_singleton, squarefreeMonomial_eq_monomial,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      X_mul_X_eq_monomial']
  refine (isMatroidalIdeal_iff _).mpr ⟨(isPolymatroidalIdeal_iff _).mpr
    ⟨⟨2, hsq.isMonomialIdeal, fun α hα ↦ by rw [minExp_dropWitness] at hα; exact hα.1⟩,
      fun α hα β hβ i hi ↦ ?_⟩, hsq⟩
  rw [minExp_dropWitness] at hα hβ ⊢
  have hex_j : ∃ j : Fin 4, α j < β j := by
    by_contra hall; push Not at hall
    have hsum_α : ∑ v : Fin 4, α v = 2 := by rw [← Finsupp.degree_eq_sum]; exact hα.1
    have hsum_β : ∑ v : Fin 4, β v = 2 := by rw [← Finsupp.degree_eq_sum]; exact hβ.1
    have := Finset.sum_lt_sum (s := Finset.univ) (fun v _ ↦ hall v) ⟨i, Finset.mem_univ i, hi⟩
    omega
  obtain ⟨j, hj⟩ := hex_j
  have hαi : α i = 1 := by have := hα.2 i; omega
  have hαj : α j = 0 := by have := hβ.2 j; omega
  have hij : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨j, hj, ?_, fun v ↦ ?_⟩
  · rw [map_add, Finsupp.degree_single]
    have hsub := congrArg Finsupp.degree
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega : 1 ≤ α i)))
    rw [map_add, Finsupp.degree_single, hα.1] at hsub; omega
  · rcases eq_or_ne v i with rfl | hvi
    · simp [hij, hαi]
    · rcases eq_or_ne v j with rfl | hvj
      · simp [hij.symm, hαj]
      · simpa [hvi, hvj] using hα.2 v

/-- `matroidalDepthDropWitnessIdeal` is fully supported on `Fin 4`. -/
theorem isFullSupported_matroidalDepthDropWitnessIdeal :
    IsFullSupported matroidalDepthDropWitnessIdeal := by
  refine (isFullSupported_iff _).mpr fun v ↦ ?_
  rw [mem_idealVarSupport_iff, minExp_dropWitness]
  fin_cases v
  · exact ⟨_, single_add_single_mem_dropWitness (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.mem_support_iff.mpr (by simp)⟩
  · exact ⟨_, single_add_single_mem_dropWitness (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.mem_support_iff.mpr (by simp)⟩
  · exact ⟨_, single_add_single_mem_dropWitness (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.mem_support_iff.mpr (by simp)⟩
  · exact ⟨_, single_add_single_mem_dropWitness (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.mem_support_iff.mpr (by simp)⟩

/-- Strict depth drop for the square of `matroidalDepthDropWitnessIdeal`:
`depth_𝔪 (ℚ[X_0, X_1, X_2, X_3] ⧸ I ^ 2) < depth_𝔪 (ℚ[X_0, X_1, X_2, X_3] ⧸ I)`. -/
theorem depth_matroidalDepthDropWitnessIdeal_sq_lt :
    (idealOfVars (Fin 4) ℚ).depth
        (ModuleCat.of (MvPolynomial (Fin 4) ℚ)
          (MvPolynomial (Fin 4) ℚ ⧸ matroidalDepthDropWitnessIdeal ^ 2)) <
      (idealOfVars (Fin 4) ℚ).depth
        (ModuleCat.of (MvPolynomial (Fin 4) ℚ)
          (MvPolynomial (Fin 4) ℚ ⧸ matroidalDepthDropWitnessIdeal)) := by
  let I := matroidalDepthDropWitnessIdeal
  have hI_mat := isMatroidalIdeal_matroidalDepthDropWitnessIdeal
  have hI_full := isFullSupported_matroidalDepthDropWitnessIdeal
  have hdeg : IsGeneratedInSingleDegree I 2 :=
    ⟨hI_mat.isPolymatroidalIdeal.isMonomialIdeal, fun α hα ↦ by
      rw [minExp_dropWitness] at hα; exact hα.1⟩
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    have hle : I ≤ idealOfVars (Fin 4) ℚ := by
      dsimp only [I]; rw [matroidalDepthDropWitnessIdeal_def, Ideal.span_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    have h1 : (C (1 : ℚ) : MvPolynomial (Fin 4) ℚ) ∈ idealOfVars (Fin 4) ℚ ^ 1 := by
      rw [pow_one, map_one]; exact hle (htop ▸ Submodule.mem_top)
    rw [C_mem_pow_idealOfVars_iff] at h1
    simp at h1
  have hI2_ne_top : I ^ 2 ≠ ⊤ := fun htop ↦
    hI_ne_top (top_unique (htop ▸ Ideal.pow_le_self (by decide : 2 ≠ 0)))
  have hdep1 : (idealOfVars (Fin 4) ℚ).depth
      (ModuleCat.of (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ ⧸ I)) = 1 := by
    rw [hI_mat.depth_idealOfVars_quotient_eq_sub_one hI_full hI_ne_top hdeg]; rfl
  have hmin2 : minimalMonomialExponents (I ^ 2) =
      Set.image2 (· + ·) dropWitnessSet dropWitnessSet := by
    rw [sq, minimalMonomialExponents_mul_of_isGeneratedInSingleDegree hdeg hdeg, minExp_dropWitness]
  let γ : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 2
  have hγ : γ ∈ minimalMonomialExponents (I ^ 2) := by
    rw [hmin2]
    exact ⟨_, single_add_single_mem_dropWitness (by decide : (1 : Fin 4) ≠ 3),
      _, single_add_single_mem_dropWitness (by decide : (2 : Fin 4) ≠ 3),
      by ext k; fin_cases k <;> simp [γ]⟩
  have h0_col : (0 : Fin 4) ∈ revlexColonSet (I ^ 2) γ :=
    mem_revlexColonSet_iff.mpr ⟨3, by decide, by simp [γ], hmin2 ▸
      ⟨_, single_add_single_mem_dropWitness (by decide : (0 : Fin 4) ≠ 1),
        _, single_add_single_mem_dropWitness (by decide : (2 : Fin 4) ≠ 3),
        by ext k; fin_cases k <;> simp [γ]⟩⟩
  have h1_col : (1 : Fin 4) ∈ revlexColonSet (I ^ 2) γ :=
    mem_revlexColonSet_iff.mpr ⟨3, by decide, by simp [γ], hmin2 ▸
      ⟨_, single_add_single_mem_dropWitness (by decide : (1 : Fin 4) ≠ 2),
        _, single_add_single_mem_dropWitness (by decide : (1 : Fin 4) ≠ 3),
        by ext k; fin_cases k <;> simp [γ]⟩⟩
  have h2_col : (2 : Fin 4) ∈ revlexColonSet (I ^ 2) γ :=
    mem_revlexColonSet_iff.mpr ⟨3, by decide, by simp [γ], hmin2 ▸
      ⟨_, single_add_single_mem_dropWitness (by decide : (1 : Fin 4) ≠ 2),
        _, single_add_single_mem_dropWitness (by decide : (2 : Fin 4) ≠ 3),
        by ext k; fin_cases k <;> simp [γ]⟩⟩
  have hcard_col : 3 ≤ (revlexColonSet (I ^ 2) γ).card := by
    have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ revlexColonSet (I ^ 2) γ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0_col
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1_col
        · rw [Finset.mem_singleton.mp hx]; exact h2_col
    simpa using Finset.card_le_card hsub
  have hdep2 := (hI_mat.isPolymatroidalIdeal.pow 2).depth_idealOfVars_quotient_le_of_revlexColonSet
    hI2_ne_top hγ hcard_col
  rw [Fintype.card_fin] at hdep2
  rw [hdep1]
  exact lt_of_le_of_lt hdep2 (by decide : ((4 - 3 - 1 : ℕ) : ℕ∞) < 1)

end Witness

end MvPolynomial
