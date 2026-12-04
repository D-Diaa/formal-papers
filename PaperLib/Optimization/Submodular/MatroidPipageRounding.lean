module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.Combinatorial.MultilinearCalculus
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Optimization.Combinatorial.PipageRounding
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Constructive Deterministic Matroid Pipage Rounding

This module develops deterministic pipage rounding on arbitrary finite matroid base polyhedra and
matroid independent-set polytopes:

## Main definitions

* `PaperLib.Optimization.Submodular.matroidTightSubspace`: linear span of indicator vectors of
  tight rank sets and tight coordinate bounds (`0` or `1`) at a fractional point `x : E → ℝ`.
* `PaperLib.Optimization.Submodular.matroidPipageStep`: one deterministic swap step along a
  minimum-cardinality tight set containing fractional coordinates, choosing the endpoint of the
  maximal feasible bidirectional swap that does not decrease the multilinear extension.
* `PaperLib.Optimization.Submodular.matroidPipageRound`: constructive deterministic rounding from
  the matroid base polyhedron `basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))` to a matroid base in
  at most `Fintype.card E` steps.
* `PaperLib.Optimization.Submodular.matroidRaiseCoord`,
  `PaperLib.Optimization.Submodular.matroidRaiseToBase`: coordinatewise raising from the matroid
  independent-set polytope `polymatroid (fun S ↦ (M.finsetRk S : ℝ))` to
  `basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`.
* `PaperLib.Optimization.Submodular.matroidPipageRoundPolytope`: deterministic rounding from the
  matroid independent-set polytope to a matroid base.
* `PaperLib.Optimization.Submodular.cardPipageRound`: uniform-matroid specialization for
  cardinality-constrained submodular maximization.

## Main results

* `PaperLib.Optimization.Submodular.matroidPipageStep_mem_basePolyhedron`,
  `PaperLib.Optimization.Submodular.le_multilinearExtension_matroidPipageStep`,
  `PaperLib.Optimization.Submodular.finrank_matroidTightSubspace_lt_matroidPipageStep`:
  feasibility preservation, multilinear-extension monotonicity, and strict dimension growth of the
  tight-constraint subspace at each non-integral pipage step.
* `PaperLib.Optimization.Submodular.matroidPipageRound_isBase_and_le`: deterministic pipage
  rounding on `basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))` returns a base `B` with
  `Optimization.multilinearExtension f x ≤ f B`.
* `PaperLib.Optimization.Submodular.matroidRaiseToBase_mem_basePolyhedron_and_le`,
  `PaperLib.Optimization.Submodular.matroidPipageRoundPolytope_isBase_and_le`: coordinatewise
  raising and deterministic rounding on the matroid independent-set polytope without normalization.
* `PaperLib.Optimization.Submodular.cardPipageRound_card_le_and_le`,
  `PaperLib.Optimization.Submodular.cardExactPipageRound_card_eq_and_le`: cardinality-constrained
  specializations via `Matroid.unifOn`.

## References

* Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák, *Maximizing a Monotone Submodular
  Function Subject to a Matroid Constraint*, SIAM J. Comput. 40(6):1740–1766 (2011),
  DOI `10.1137/080733991`.
-/

public section

namespace PaperLib.Optimization.Submodular

/-! ### Constructive Deterministic Matroid Pipage Rounding -/

/-- The subspace of `E → ℝ` spanned by indicator vectors of rank-tight subsets of `M` and tight
coordinate bounds (`x e = 0` or `x e = 1`) at a point `x : E → ℝ`. -/
noncomputable def matroidTightSubspace {E : Type*} (M : Matroid E) (x : E → ℝ) :
    Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ
    ({v : E → ℝ | ∃ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S ∧
        v = (S : Set E).indicator 1} ∪
     {v : E → ℝ | ∃ e : E, (x e = 0 ∨ x e = 1) ∧ v = ({e} : Set E).indicator 1})

private def hasFracTightPair {E : Type*} (M : Matroid E) (x : E → ℝ) : Prop :=
  ∃ T : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x T ∧
    (∀ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S →
      (∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1) → T.card ≤ S.card) ∧
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ x a ≠ 0 ∧ x a ≠ 1 ∧ x b ≠ 0 ∧ x b ≠ 1

private lemma mem_Icc_of_mem_matroidBasePolyhedron {E : Type*} [Fintype E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    ∀ e : E, x e ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hmono : Monotone (fun S : Finset E ↦ (M.finsetRk S : ℝ)) :=
    fun _ _ hST ↦ Nat.cast_le.mpr (M.finsetRk_mono hST)
  have hx_poly : x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ)) :=
    basePolyhedron_subset_polymatroid_of_monotone hmono hx
  have hmem := mem_polymatroid_iff.mp hx_poly
  intro e
  refine ⟨hmem.1 e, ?_⟩
  have hsing := apply_le_singleton_of_mem_extendedPolymatroid hmem.2 e
  have hrk : (M.finsetRk {e} : ℝ) ≤ 1 := by exact_mod_cast M.finsetRk_singleton_le e
  exact hsing.trans hrk

private lemma isBase_filter_eq_one_of_mem_matroidBasePolyhedron {E : Type*} [Fintype E]
    (M : Matroid E) {y : E → ℝ}
    (hy : y ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    (hy_int : ∀ e : E, y e = 0 ∨ y e = 1) :
    M.IsBase ((Finset.univ.filter fun e ↦ y e = 1 : Finset E) : Set E) := by
  let B : Finset E := Finset.univ.filter fun e ↦ y e = 1
  have hbase := mem_basePolyhedron_iff.mp hy
  have hext := mem_extendedPolymatroid_iff.mp hbase.1
  have hsumB : ∑ e ∈ B, y e = (B.card : ℝ) := by
    have hcongr : ∑ e ∈ B, y e = ∑ _e ∈ B, (1 : ℝ) :=
      Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.mp he).2
    rw [hcongr]
    simp
  have hB_le_rk : B.card ≤ M.finsetRk B := by
    have h1 : (B.card : ℝ) ≤ (M.finsetRk B : ℝ) := hsumB ▸ hext B
    exact_mod_cast h1
  have hindep : M.Indep (B : Set E) :=
    (M.indep_coe_finset_iff_finsetRk_eq_card B).mpr
      (le_antisymm (M.finsetRk_le_card B) hB_le_rk)
  have hsum_univ : ∑ e : E, y e = (B.card : ℝ) := by
    have hrewrite : ∑ e : E, y e = ∑ e : E, if y e = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases hy_int e with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hrewrite, Finset.sum_boole]
  have hcard_eq : B.card = M.finsetRk Finset.univ := by
    have h1 : (B.card : ℝ) = (M.finsetRk Finset.univ : ℝ) := hsum_univ.symm.trans hbase.2
    exact_mod_cast h1
  exact M.isBase_coe_finset_iff.mpr ⟨hindep, hcard_eq⟩

private lemma exists_hasFracTightPair {E : Type*} [Fintype E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    (hfrac : ∃ e : E, x e ≠ 0 ∧ x e ≠ 1) :
    hasFracTightPair M x := by
  classical
  let C : Finset (Finset E) :=
    Finset.univ.filter fun S : Finset E ↦
      IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S ∧ ∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1
  have huniv_tight : IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x Finset.univ :=
    isTightSet_univ_of_mem_basePolyhedron hx
  have hC_ne : C.Nonempty := by
    obtain ⟨e, he⟩ := hfrac
    exact ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_tight, e,
      Finset.mem_univ e, he⟩⟩
  obtain ⟨T, hTC, hTmin⟩ := Finset.exists_min_image C Finset.card hC_ne
  obtain ⟨_, hTtight, a, haT, ha0, ha1⟩ := Finset.mem_filter.mp hTC
  have hTmin' : ∀ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S →
      (∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1) → T.card ≤ S.card := fun S hSt hSf ↦
    hTmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSt, hSf⟩)
  suffices ∃ b ∈ T, a ≠ b ∧ x b ≠ 0 ∧ x b ≠ 1 by
    obtain ⟨b, hbT, hab, hb0, hb1⟩ := this
    exact ⟨T, hTtight, hTmin', a, haT, b, hbT, hab, ha0, ha1, hb0, hb1⟩
  by_contra hno
  push Not at hno
  have hall_int : ∀ e ∈ T.erase a, x e = 0 ∨ x e = 1 := by
    intro e he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have hea : a ≠ e := (Finset.ne_of_mem_erase he).symm
    by_cases h0 : x e = 0
    · exact Or.inl h0
    · exact Or.inr (hno e heT hea h0)
  let ones : Finset E := (T.erase a).filter fun e ↦ x e = 1
  have hsum_erase : ∑ e ∈ T.erase a, x e = (ones.card : ℝ) := by
    have hrewrite : ∑ e ∈ T.erase a, x e = ∑ e ∈ T.erase a, if x e = 1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rcases hall_int e he with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hrewrite, Finset.sum_boole]
  have hsumT : x a + (ones.card : ℝ) = (M.finsetRk T : ℝ) := by
    have h1 := isTightSet_iff.mp hTtight
    rw [← Finset.add_sum_erase _ _ haT, hsum_erase] at h1
    exact h1
  have ha_bounds := mem_Icc_of_mem_matroidBasePolyhedron M hx a
  have ha_gt0 : 0 < x a := lt_of_le_of_ne ha_bounds.1 (Ne.symm ha0)
  have ha_lt1 : x a < 1 := lt_of_le_of_ne ha_bounds.2 ha1
  have hlt1 : (ones.card : ℝ) < (M.finsetRk T : ℝ) := by linarith
  have hlt2 : (M.finsetRk T : ℝ) < (ones.card : ℝ) + 1 := by linarith
  have hnat1 : ones.card < M.finsetRk T := by exact_mod_cast hlt1
  have hnat2 : M.finsetRk T < ones.card + 1 := by exact_mod_cast hlt2
  omega

private noncomputable def pipagePlusDelta {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (x : E → ℝ) (a b : E) (hab : a ≠ b) : ℝ :=
  let sep : Finset (Finset E) := Finset.univ.filter fun A : Finset E ↦ a ∈ A ∧ b ∉ A
  have hne : sep.Nonempty := ⟨{a}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self a, by simp [hab.symm]⟩⟩
  let s : ℝ := (sep.image fun A ↦ (M.finsetRk A : ℝ) - ∑ e ∈ A, x e).min' (hne.image _)
  min (min (1 - x a) (x b)) s

private noncomputable def pipageMinusDelta {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (x : E → ℝ) (a b : E) (hab : a ≠ b) : ℝ :=
  pipagePlusDelta M x b a hab.symm

/-- One deterministic matroid pipage rounding step. If `x` has no fractional coordinate in a
minimal tight set with a distinct fractional partner, `x` is returned unchanged; otherwise a
minimum-cardinality tight set `T` containing a fractional coordinate and two distinct fractional
coordinates `a, b ∈ T` are selected, and the step moves to whichever maximal feasible bidirectional
swap endpoint `x + δ₊ • (eₐ - e_b)` or `x - δ₋ • (eₐ - e_b)` achieves the larger multilinear
extension value. -/
noncomputable def matroidPipageStep {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) (x : E → ℝ) : E → ℝ := by
  classical
  exact if h : hasFracTightPair M x then
    let T := Classical.choose h
    let hT := Classical.choose_spec h
    let a := Classical.choose hT.2.2
    let ha := Classical.choose_spec hT.2.2
    let b := Classical.choose ha.2
    let hb := Classical.choose_spec ha.2
    let hab : a ≠ b := hb.2.1
    let d : E → ℝ := Pi.single a 1 - Pi.single b 1
    let δp : ℝ := pipagePlusDelta M x a b hab
    let δm : ℝ := pipageMinusDelta M x a b hab
    let xp : E → ℝ := x + δp • d
    let xm : E → ℝ := x - δm • d
    if Optimization.multilinearExtension f xm ≤ Optimization.multilinearExtension f xp then
      xp
    else
      xm
  else
    x

private lemma sum_swapVec {E : Type*} [DecidableEq E] (a b : E) (A : Finset E) :
    ∑ e ∈ A, ((Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) : E → ℝ) e) =
      (if a ∈ A then (1 : ℝ) else 0) - (if b ∈ A then (1 : ℝ) else 0) := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  congr 1 <;> simp

private lemma not_tight_separating {E : Type*} [Fintype E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    {T : Finset E} (hTtight : IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x T)
    (hTmin : ∀ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S →
      (∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1) → T.card ≤ S.card)
    {a b : E} (haT : a ∈ T) (hbT : b ∈ T) (ha0 : x a ≠ 0) (ha1 : x a ≠ 1)
    {A : Finset E} (haA : a ∈ A) (hbA : b ∉ A) :
    ¬ IsTightSet (fun S ↦ (M.finsetRk S : ℝ)) x A := by
  classical
  intro hAtight
  have hx_ext : x ∈ extendedPolymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ)) :=
    basePolyhedron_subset_extendedPolymatroid _ hx
  have hinter_tight : IsTightSet (fun S ↦ (M.finsetRk S : ℝ)) x (A ∩ T) :=
    hAtight.inter (M.isSubmodular_cast_finsetRk) hx_ext hTtight
  have hinter_frac : ∃ e ∈ A ∩ T, x e ≠ 0 ∧ x e ≠ 1 :=
    ⟨a, Finset.mem_inter.mpr ⟨haA, haT⟩, ha0, ha1⟩
  have hle := hTmin (A ∩ T) hinter_tight hinter_frac
  have hssub : A ∩ T ⊂ T := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_right, fun heq ↦ hbA (Finset.mem_inter.mp (heq ▸ hbT)).1⟩
  exact absurd (Finset.card_lt_card hssub) (not_lt.mpr hle)

private lemma pipagePlusDelta_pos {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    {T : Finset E} (hTtight : IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x T)
    (hTmin : ∀ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S →
      (∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1) → T.card ≤ S.card)
    {a b : E} (haT : a ∈ T) (hbT : b ∈ T) (hab : a ≠ b)
    (ha0 : x a ≠ 0) (ha1 : x a ≠ 1) (hb0 : x b ≠ 0) :
    0 < pipagePlusDelta M x a b hab := by
  have ha_icc := mem_Icc_of_mem_matroidBasePolyhedron M hx a
  have hb_icc := mem_Icc_of_mem_matroidBasePolyhedron M hx b
  have h1 : 0 < 1 - x a := sub_pos.mpr (lt_of_le_of_ne ha_icc.2 ha1)
  have h2 : 0 < x b := lt_of_le_of_ne hb_icc.1 (Ne.symm hb0)
  unfold pipagePlusDelta
  refine lt_min (lt_min h1 h2) ?_
  rw [Finset.lt_min'_iff]
  intro y hy
  obtain ⟨A, hAsep, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_, haA, hbA⟩ := Finset.mem_filter.mp hAsep
  have hle : ∑ e ∈ A, x e ≤ (M.finsetRk A : ℝ) :=
    mem_extendedPolymatroid_iff.mp (mem_basePolyhedron_iff.mp hx).1 A
  have hne : ∑ e ∈ A, x e ≠ (M.finsetRk A : ℝ) := fun heq ↦
    not_tight_separating M hx hTtight hTmin haT hbT ha0 ha1 haA hbA (isTightSet_iff.mpr heq)
  exact sub_pos.mpr (lt_of_le_of_ne hle hne)

private lemma pipagePlus_mem_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    {a b : E} (hab : a ≠ b) (hδ_nonneg : 0 ≤ pipagePlusDelta M x a b hab) :
    x + pipagePlusDelta M x a b hab • (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ)) ∈
      basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) := by
  set δ := pipagePlusDelta M x a b hab
  set d : E → ℝ := Pi.single a 1 - Pi.single b 1
  have hbase := mem_basePolyhedron_iff.mp hx
  have hext := mem_extendedPolymatroid_iff.mp hbase.1
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  refine ⟨fun A ↦ ?_, ?_⟩
  · have hsum : ∑ e ∈ A, (x + δ • d) e =
        (∑ e ∈ A, x e) + δ * ((if a ∈ A then (1 : ℝ) else 0) - (if b ∈ A then (1 : ℝ) else 0)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, d, sum_swapVec]
    rw [hsum]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · simp only [ha, hb, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact hext A
    · simp only [ha, hb, ↓reduceIte, sub_zero, mul_one]
      have hδ_le : δ ≤ (M.finsetRk A : ℝ) - ∑ e ∈ A, x e := by
        refine (min_le_right _ _).trans (Finset.min'_le _ _ ?_)
        exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩, rfl⟩
      linarith
    · simp only [ha, hb, ↓reduceIte, zero_sub, mul_neg, mul_one]
      linarith [hext A]
    · simp only [ha, hb, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact hext A
  · have hsum : ∑ e : E, (x + δ • d) e = (∑ e : E, x e) +
        δ * ((if a ∈ (Finset.univ : Finset E) then (1 : ℝ) else 0) -
          (if b ∈ (Finset.univ : Finset E) then (1 : ℝ) else 0)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, d, sum_swapVec]
    rw [hsum]
    simp [hbase.2]

private lemma pipagePlus_subspace_lt {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    {T : Finset E} (hTtight : IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x T)
    (hTmin : ∀ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S →
      (∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1) → T.card ≤ S.card)
    {a b : E} (haT : a ∈ T) (hbT : b ∈ T) (hab : a ≠ b)
    (ha0 : x a ≠ 0) (ha1 : x a ≠ 1) (hb0 : x b ≠ 0) (hb1 : x b ≠ 1) :
    matroidTightSubspace M x <
      matroidTightSubspace M
        (x + pipagePlusDelta M x a b hab • (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ))) := by
  set δ := pipagePlusDelta M x a b hab
  set d : E → ℝ := Pi.single a 1 - Pi.single b 1
  set y : E → ℝ := x + δ • d
  have hle : matroidTightSubspace M x ≤ matroidTightSubspace M y := by
    unfold matroidTightSubspace
    refine Submodule.span_mono ?_
    rintro v (⟨S, hStight, rfl⟩ | ⟨e, he01, rfl⟩)
    · refine Or.inl ⟨S, ?_, rfl⟩
      have hab_iff : a ∈ S ↔ b ∈ S := by
        constructor
        · intro haS
          by_contra hbS
          exact not_tight_separating M hx hTtight hTmin haT hbT ha0 ha1 haS hbS hStight
        · intro hbS
          by_contra haS
          exact not_tight_separating M hx hTtight hTmin hbT haT hb0 hb1 hbS haS hStight
      rw [isTightSet_iff]
      have hsum : ∑ e ∈ S, y e = (∑ e ∈ S, x e) +
          δ * ((if a ∈ S then (1 : ℝ) else 0) - (if b ∈ S then (1 : ℝ) else 0)) := by
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, d, sum_swapVec]
      rw [hsum, isTightSet_iff.mp hStight]
      by_cases haS : a ∈ S
      · have hbS : b ∈ S := hab_iff.mp haS
        simp [haS, hbS]
      · have hbS : b ∉ S := fun h ↦ haS (hab_iff.mpr h)
        simp [haS, hbS]
    · refine Or.inr ⟨e, ?_, rfl⟩
      have hea : e ≠ a := fun h ↦ he01.elim (fun h0 ↦ ha0 (h ▸ h0)) (fun h1 ↦ ha1 (h ▸ h1))
      have heb : e ≠ b := fun h ↦ he01.elim (fun h0 ↦ hb0 (h ▸ h0)) (fun h1 ↦ hb1 (h ▸ h1))
      have hye : y e = x e := by simp [y, d, Pi.single_eq_of_ne hea, Pi.single_eq_of_ne heb]
      rwa [hye]
  let φ : (E → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) a -
      LinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) b
  have hker : matroidTightSubspace M x ≤ LinearMap.ker φ := by
    unfold matroidTightSubspace
    rw [Submodule.span_le]
    rintro v (⟨S, hStight, rfl⟩ | ⟨e, he01, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hab_iff : a ∈ S ↔ b ∈ S := by
        constructor
        · intro haS
          by_contra hbS
          exact not_tight_separating M hx hTtight hTmin haT hbT ha0 ha1 haS hbS hStight
        · intro hbS
          by_contra haS
          exact not_tight_separating M hx hTtight hTmin hbT haT hb0 hb1 hbS haS hStight
      change (S : Set E).indicator (1 : E → ℝ) a - (S : Set E).indicator (1 : E → ℝ) b = 0
      by_cases haS : a ∈ S
      · have hbS : b ∈ S := hab_iff.mp haS
        simp [haS, hbS]
      · have hbS : b ∉ S := fun h ↦ haS (hab_iff.mpr h)
        simp [haS, hbS]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hea : a ≠ e := by rintro rfl; exact he01.elim ha0 ha1
      have heb : b ≠ e := by rintro rfl; exact he01.elim hb0 hb1
      change ({e} : Set E).indicator (1 : E → ℝ) a - ({e} : Set E).indicator (1 : E → ℝ) b = 0
      simp [hea, heb]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hnew : ∃ w ∈ matroidTightSubspace M y, φ w ≠ 0 := by
    let sep : Finset (Finset E) := Finset.univ.filter fun A : Finset E ↦ a ∈ A ∧ b ∉ A
    have hne : sep.Nonempty := ⟨{a}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_singleton_self a, by simp [hab.symm]⟩⟩
    let s : ℝ := (sep.image fun A ↦ (M.finsetRk A : ℝ) - ∑ e ∈ A, x e).min' (hne.image _)
    have hδ_cases : δ = 1 - x a ∨ δ = x b ∨ δ = s := by
      have h1 : δ = min (1 - x a) (x b) ∨ δ = s := min_choice _ _
      rcases h1 with h1 | h1
      · rcases min_choice (1 - x a) (x b) with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (Or.inl (h1.trans h2))
      · exact Or.inr (Or.inr h1)
    rcases hδ_cases with hda | hdb | hds
    · refine ⟨({a} : Set E).indicator 1, Submodule.subset_span (Or.inr ⟨a, Or.inr ?_, rfl⟩), ?_⟩
      · simp [y, d, Pi.single_eq_same, Pi.single_eq_of_ne hab, hda]
      · change ({a} : Set E).indicator (1 : E → ℝ) a - ({a} : Set E).indicator (1 : E → ℝ) b ≠ 0
        simp [hab.symm]
    · refine ⟨({b} : Set E).indicator 1, Submodule.subset_span (Or.inr ⟨b, Or.inl ?_, rfl⟩), ?_⟩
      · simp [y, d, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, hdb]
      · change ({b} : Set E).indicator (1 : E → ℝ) a - ({b} : Set E).indicator (1 : E → ℝ) b ≠ 0
        simp [hab]
    · have hs_mem := Finset.min'_mem
        (sep.image fun A ↦ (M.finsetRk A : ℝ) - ∑ e ∈ A, x e) (hne.image _)
      obtain ⟨A, hAsep, hAs⟩ := Finset.mem_image.mp hs_mem
      obtain ⟨_, haA, hbA⟩ := Finset.mem_filter.mp hAsep
      refine ⟨(A : Set E).indicator 1, Submodule.subset_span (Or.inl ⟨A, ?_, rfl⟩), ?_⟩
      · rw [isTightSet_iff]
        have hsum : ∑ e ∈ A, y e = (∑ e ∈ A, x e) +
            δ * ((if a ∈ A then (1 : ℝ) else 0) - (if b ∈ A then (1 : ℝ) else 0)) := by
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, d, sum_swapVec]
        rw [hsum]
        simp only [haA, hbA, ↓reduceIte, sub_zero, mul_one, hds]
        linarith [show s = (M.finsetRk A : ℝ) - ∑ e ∈ A, x e from hAs.symm]
      · change (A : Set E).indicator (1 : E → ℝ) a - (A : Set E).indicator (1 : E → ℝ) b ≠ 0
        simp [haA, hbA]
  obtain ⟨w, hw, hφw⟩ := hnew
  exact hφw (LinearMap.mem_ker.mp (hker (heq ▸ hw)))

private lemma pipageMinus_eq_pipagePlus {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (x : E → ℝ) {a b : E} (hab : a ≠ b) :
    x - pipageMinusDelta M x a b hab • (Pi.single a (1 : ℝ) - Pi.single b 1) =
      x + pipagePlusDelta M x b a hab.symm • (Pi.single b (1 : ℝ) - Pi.single a 1) := by
  unfold pipageMinusDelta
  ext e
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma matroidPipageStep_spec {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) {x : E → ℝ} (h : hasFracTightPair M x) :
    ∃ T : Finset E, ∃ a ∈ T, ∃ b ∈ T, ∃ hab : a ≠ b,
      IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x T ∧
      (∀ S : Finset E, IsTightSet (fun A ↦ (M.finsetRk A : ℝ)) x S →
        (∃ e ∈ S, x e ≠ 0 ∧ x e ≠ 1) → T.card ≤ S.card) ∧
      x a ≠ 0 ∧ x a ≠ 1 ∧ x b ≠ 0 ∧ x b ≠ 1 ∧
      matroidPipageStep f M x =
        if Optimization.multilinearExtension f
            (x - pipageMinusDelta M x a b hab • (Pi.single a 1 - Pi.single b 1)) ≤
          Optimization.multilinearExtension f
            (x + pipagePlusDelta M x a b hab • (Pi.single a 1 - Pi.single b 1)) then
          x + pipagePlusDelta M x a b hab • (Pi.single a 1 - Pi.single b 1)
        else
          x - pipageMinusDelta M x a b hab • (Pi.single a 1 - Pi.single b 1) := by
  classical
  let T := Classical.choose h
  let hT := Classical.choose_spec h
  let a := Classical.choose hT.2.2
  let ha := Classical.choose_spec hT.2.2
  let b := Classical.choose ha.2
  let hb := Classical.choose_spec ha.2
  refine ⟨T, a, ha.1, b, hb.1, hb.2.1, hT.1, hT.2.1,
    hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ?_⟩
  unfold matroidPipageStep
  simp only [h, ↓reduceDIte]
  rfl

/-- Any `{0, 1}`-valued vector is a fixed point of `matroidPipageStep`. -/
@[simp] theorem matroidPipageStep_of_zero_one {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) {x : E → ℝ} (h01 : ∀ e : E, x e = 0 ∨ x e = 1) :
    matroidPipageStep f M x = x := by
  classical
  have hnot : ¬ hasFracTightPair M x := by
    rintro ⟨_, _, _, a, _, _, _, _, ha0, ha1, _⟩
    exact (h01 a).elim ha0 ha1
  unfold matroidPipageStep
  simp [hnot]

/-- Each deterministic matroid pipage step preserves membership in the matroid base polyhedron
`basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`. -/
theorem matroidPipageStep_mem_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    matroidPipageStep f M x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) := by
  by_cases h : hasFracTightPair M x
  · obtain ⟨T, a, haT, b, hbT, hab, hTtight, hTmin, ha0, ha1, hb0, hb1, hstep⟩ :=
      matroidPipageStep_spec f M h
    rw [hstep]
    split_ifs
    · have hδ := pipagePlusDelta_pos M hx hTtight hTmin haT hbT hab ha0 ha1 hb0
      exact pipagePlus_mem_basePolyhedron M hx hab hδ.le
    · have hδ := pipagePlusDelta_pos M hx hTtight hTmin hbT haT hab.symm hb0 hb1 ha0
      rw [pipageMinus_eq_pipagePlus M x hab]
      exact pipagePlus_mem_basePolyhedron M hx hab.symm hδ.le
  · classical
    unfold matroidPipageStep
    simpa [h] using hx

/-- Each deterministic matroid pipage step does not decrease the multilinear extension of a
submodular function `f : Finset E → ℝ`. -/
theorem le_multilinearExtension_matroidPipageStep {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    Optimization.multilinearExtension f x ≤
      Optimization.multilinearExtension f (matroidPipageStep f M x) := by
  by_cases h : hasFracTightPair M x
  · obtain ⟨T, a, haT, b, hbT, hab, hTtight, hTmin, ha0, ha1, hb0, hb1, hstep⟩ :=
      matroidPipageStep_spec f M h
    rw [hstep]
    set d : E → ℝ := Pi.single a 1 - Pi.single b 1
    set δp : ℝ := pipagePlusDelta M x a b hab
    set δm : ℝ := pipageMinusDelta M x a b hab
    have hδp : 0 < δp := pipagePlusDelta_pos M hx hTtight hTmin haT hbT hab ha0 ha1 hb0
    have hδm : 0 < δm := pipagePlusDelta_pos M hx hTtight hTmin hbT haT hab.symm hb0 hb1 ha0
    have hconv := hf.convexOn_multilinearExtension_swap
      (mem_Icc_of_mem_matroidBasePolyhedron M hx) hab
    have hden : 0 < δp + δm := by linarith
    let p : ℝ := δp / (δp + δm)
    let q : ℝ := δm / (δp + δm)
    have hp : 0 ≤ p := div_nonneg hδp.le hden.le
    have hq : 0 ≤ q := div_nonneg hδm.le hden.le
    have hpq : p + q = 1 := by simp [p, q, ← add_div, div_self hden.ne']
    have h0 : p • (-δm) + q • δp = 0 := by
      simp only [smul_eq_mul, p, q]
      field_simp [hden.ne']
      ring
    have hineq := hconv.2 (Set.mem_univ (-δm)) (Set.mem_univ δp) hp hq hpq
    rw [h0] at hineq
    dsimp only at hineq
    rw [zero_smul, add_zero] at hineq
    have hneg : x + (-δm) • d = x - δm • d := by rw [neg_smul, sub_eq_add_neg]
    rw [hneg] at hineq
    simp only [smul_eq_mul] at hineq
    split_ifs with hcmp
    · have : p * Optimization.multilinearExtension f (x - δm • d) +
          q * Optimization.multilinearExtension f (x + δp • d) ≤
          (p + q) * Optimization.multilinearExtension f (x + δp • d) := by nlinarith
      rw [hpq, one_mul] at this
      exact hineq.trans this
    · have hle' : Optimization.multilinearExtension f (x + δp • d) ≤
          Optimization.multilinearExtension f (x - δm • d) := le_of_not_ge hcmp
      have : p * Optimization.multilinearExtension f (x - δm • d) +
          q * Optimization.multilinearExtension f (x + δp • d) ≤
          (p + q) * Optimization.multilinearExtension f (x - δm • d) := by nlinarith
      rw [hpq, one_mul] at this
      exact hineq.trans this
  · classical
    unfold matroidPipageStep
    simp [h]

/-- At every fractional point `x ∈ basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`, one deterministic
matroid pipage step strictly increases the dimension of `matroidTightSubspace M`. -/
theorem finrank_matroidTightSubspace_lt_matroidPipageStep {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)))
    (hfrac : ∃ e : E, x e ≠ 0 ∧ x e ≠ 1) :
    Module.finrank ℝ (matroidTightSubspace M x) <
      Module.finrank ℝ (matroidTightSubspace M (matroidPipageStep f M x)) := by
  have h : hasFracTightPair M x := exists_hasFracTightPair M hx hfrac
  obtain ⟨T, a, haT, b, hbT, hab, hTtight, hTmin, ha0, ha1, hb0, hb1, hstep⟩ :=
    matroidPipageStep_spec f M h
  refine Submodule.finrank_lt_finrank_of_lt ?_
  rw [hstep]
  split_ifs
  · exact pipagePlus_subspace_lt M hx hTtight hTmin haT hbT hab ha0 ha1 hb0 hb1
  · rw [pipageMinus_eq_pipagePlus M x hab]
    exact pipagePlus_subspace_lt M hx hTtight hTmin hbT haT hab.symm hb0 hb1 ha0 ha1

private lemma matroidPipageStep_iterate_mem_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) (k : ℕ) :
    (matroidPipageStep f M)^[k] x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact matroidPipageStep_mem_basePolyhedron f M ih

private lemma le_multilinearExtension_matroidPipageStep_iterate {E : Type*} [Fintype E]
    [DecidableEq E] (M : Matroid E) {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) (k : ℕ) :
    Optimization.multilinearExtension f x ≤
      Optimization.multilinearExtension f ((matroidPipageStep f M)^[k] x) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_multilinearExtension_matroidPipageStep M hf
      (matroidPipageStep_iterate_mem_basePolyhedron f M hx k))

/-- After `Fintype.card E` iterations of `matroidPipageStep`, every starting point
`x ∈ basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))` reaches a `{0, 1}`-valued vector. -/
theorem matroidPipageStep_iterate_integral {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    ∀ e : E, (matroidPipageStep f M)^[Fintype.card E] x e = 0 ∨
      (matroidPipageStep f M)^[Fintype.card E] x e = 1 := by
  by_contra hnot
  push Not at hnot
  have hfrac_le : ∀ j ≤ Fintype.card E,
      ∃ e : E, (matroidPipageStep f M)^[j] x e ≠ 0 ∧ (matroidPipageStep f M)^[j] x e ≠ 1 := by
    intro j hj
    by_contra hj_int
    push Not at hj_int
    have hj_all : ∀ e : E, (matroidPipageStep f M)^[j] x e = 0 ∨
        (matroidPipageStep f M)^[j] x e = 1 := by
      intro e
      by_cases h0 : (matroidPipageStep f M)^[j] x e = 0
      · exact Or.inl h0
      · exact Or.inr (hj_int e h0)
    have hfix : ∀ m : ℕ, (matroidPipageStep f M)^[j + m] x = (matroidPipageStep f M)^[j] x := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
        exact matroidPipageStep_of_zero_one f M hj_all
    have hcard_eq := hfix (Fintype.card E - j)
    rw [Nat.add_sub_cancel' hj] at hcard_eq
    obtain ⟨e, he0, he1⟩ := hnot
    rw [hcard_eq] at he0 he1
    exact (hj_all e).elim he0 he1
  have hrank : ∀ j ≤ Fintype.card E + 1,
      j ≤ Module.finrank ℝ (matroidTightSubspace M ((matroidPipageStep f M)^[j] x)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj' : j ≤ Fintype.card E := Nat.le_of_succ_le_succ hj
      have hlt := finrank_matroidTightSubspace_lt_matroidPipageStep f M
        (matroidPipageStep_iterate_mem_basePolyhedron f M hx j) (hfrac_le j hj')
      rw [← Function.iterate_succ_apply' (matroidPipageStep f M) j x] at hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hj')) hlt)
  have hbig := hrank (Fintype.card E + 1) le_rfl
  have hbound : Module.finrank ℝ
      (matroidTightSubspace M ((matroidPipageStep f M)^[Fintype.card E + 1] x)) ≤
      Fintype.card E := by
    calc Module.finrank ℝ
          (matroidTightSubspace M ((matroidPipageStep f M)^[Fintype.card E + 1] x))
        ≤ Module.finrank ℝ (E → ℝ) := Submodule.finrank_le _
      _ = Fintype.card E := Module.finrank_pi ℝ
  omega

/-- Deterministic matroid pipage rounding on `basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`: returns
the support of the integral endpoint obtained after `Fintype.card E` deterministic swap steps. -/
noncomputable def matroidPipageRound {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) (x : E → ℝ) : Finset E :=
  Finset.univ.filter fun e ↦ (matroidPipageStep f M)^[Fintype.card E] x e = 1

/-- Applying `matroidPipageRound` to the `{0, 1}` indicator vector of any finset `B` recovers
`B`. -/
@[simp] theorem matroidPipageRound_indicator {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) (B : Finset E) :
    matroidPipageRound f M (fun e ↦ if e ∈ B then (1 : ℝ) else 0) = B := by
  have h01 : ∀ e : E, (if e ∈ B then (1 : ℝ) else 0) = 0 ∨
      (if e ∈ B then (1 : ℝ) else 0) = 1 := fun e ↦ by
    by_cases he : e ∈ B <;> simp [he]
  have hfix : ∀ k : ℕ, (matroidPipageStep f M)^[k] (fun e ↦ if e ∈ B then (1 : ℝ) else 0) =
      fun e ↦ if e ∈ B then (1 : ℝ) else 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact matroidPipageStep_of_zero_one f M h01
  ext e
  simp [matroidPipageRound, hfix]

/-- **Deterministic Matroid Pipage Rounding on the Base Polyhedron**: for any finite matroid `M`,
submodular function `f : Finset E → ℝ`, and `x ∈ basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`,
`matroidPipageRound f M x` is a base of `M` whose value is at least
`Optimization.multilinearExtension f x`. -/
theorem matroidPipageRound_isBase_and_le {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    M.IsBase (matroidPipageRound f M x : Set E) ∧
      Optimization.multilinearExtension f x ≤ f (matroidPipageRound f M x) := by
  set y : E → ℝ := (matroidPipageStep f M)^[Fintype.card E] x
  have hy_mem : y ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) :=
    matroidPipageStep_iterate_mem_basePolyhedron f M hx (Fintype.card E)
  have hy_int : ∀ e : E, y e = 0 ∨ y e = 1 := matroidPipageStep_iterate_integral f M hx
  have hbase : M.IsBase (matroidPipageRound f M x : Set E) :=
    isBase_filter_eq_one_of_mem_matroidBasePolyhedron M hy_mem hy_int
  have hy_ind : y = fun e ↦ if e ∈ matroidPipageRound f M x then (1 : ℝ) else 0 := by
    ext e
    by_cases h1 : y e = 1
    · simp [matroidPipageRound, y, h1]
    · have h0 : y e = 0 := (hy_int e).resolve_right h1
      simp [matroidPipageRound, y, h0]
  have hval : Optimization.multilinearExtension f x ≤ f (matroidPipageRound f M x) := by
    have hle := le_multilinearExtension_matroidPipageStep_iterate M hf hx (Fintype.card E)
    calc Optimization.multilinearExtension f x
        ≤ Optimization.multilinearExtension f y := hle
      _ = Optimization.multilinearExtension f
            (fun e ↦ if e ∈ matroidPipageRound f M x then (1 : ℝ) else 0) := by rw [← hy_ind]
      _ = f (matroidPipageRound f M x) := Optimization.multilinearExtension_indicator f _
  exact ⟨hbase, hval⟩

/-- Coordinatewise raising of `x : E → ℝ` at coordinate `e : E` up to the minimum rank slack over
all subsets `A : Finset E` containing `e`. -/
noncomputable def matroidRaiseCoord {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (e : E) (x : E → ℝ) : E → ℝ :=
  let containing : Finset (Finset E) := Finset.univ.filter fun A : Finset E ↦ e ∈ A
  have hne : containing.Nonempty := ⟨{e}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self e⟩⟩
  let δ : ℝ :=
    (containing.image fun A ↦ (M.finsetRk A : ℝ) - ∑ u ∈ A, x u).min' (hne.image _)
  Function.update x e (x e + δ)

/-- Sequential coordinatewise raising from the matroid independent-set polytope to
`basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`. -/
noncomputable def matroidRaiseToBase {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (x : E → ℝ) : E → ℝ :=
  (Finset.univ : Finset E).toList.foldl (fun y e ↦ matroidRaiseCoord M e y) x

private lemma matroidRaiseCoord_props {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (e : E) {x : E → ℝ}
    (hx : x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    matroidRaiseCoord M e x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ)) ∧
      x ≤ matroidRaiseCoord M e x ∧
      ∃ A : Finset E, e ∈ A ∧
        IsTightSet (fun S : Finset E ↦ (M.finsetRk S : ℝ)) (matroidRaiseCoord M e x) A := by
  let containing : Finset (Finset E) := Finset.univ.filter fun A : Finset E ↦ e ∈ A
  have hne : containing.Nonempty := ⟨{e}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self e⟩⟩
  let δ : ℝ :=
    (containing.image fun A ↦ (M.finsetRk A : ℝ) - ∑ u ∈ A, x u).min' (hne.image _)
  have hmem := mem_polymatroid_iff.mp hx
  have hext := mem_extendedPolymatroid_iff.mp hmem.2
  have hδ_nonneg : 0 ≤ δ := by
    rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hy
    linarith [hext A]
  have hle : x ≤ matroidRaiseCoord M e x := by
    intro u
    change x u ≤ Function.update x e (x e + δ) u
    by_cases hu : u = e
    · subst hu; simp [hδ_nonneg]
    · simp [Function.update_of_ne hu]
  have hsum_upd : ∀ S : Finset E,
      ∑ u ∈ S, matroidRaiseCoord M e x u =
        (∑ u ∈ S, x u) + if e ∈ S then δ else 0 := by
    intro S
    change ∑ u ∈ S, Function.update x e (x e + δ) u = _
    by_cases heS : e ∈ S
    · rw [← Finset.add_sum_erase _ _ heS, ← Finset.add_sum_erase _ _ heS, Function.update_self]
      have hcongr : ∑ u ∈ S.erase e, Function.update x e (x e + δ) u = ∑ u ∈ S.erase e, x u :=
        Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
      rw [hcongr]
      simp only [heS, ↓reduceIte]
      ring
    · have hcongr : ∑ u ∈ S, Function.update x e (x e + δ) u = ∑ u ∈ S, x u :=
        Finset.sum_congr rfl fun u hu ↦
          Function.update_of_ne (by rintro rfl; exact heS hu) _ _
      rw [hcongr]
      simp only [heS, ↓reduceIte, add_zero]
  have hpoly : matroidRaiseCoord M e x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ)) := by
    rw [mem_polymatroid_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun u ↦ (hmem.1 u).trans (hle u), fun S ↦ ?_⟩
    rw [hsum_upd S]
    by_cases heS : e ∈ S
    · simp only [heS, ↓reduceIte]
      have hδ_le : δ ≤ (M.finsetRk S : ℝ) - ∑ u ∈ S, x u :=
        Finset.min'_le _ _ (Finset.mem_image.mpr
          ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heS⟩, rfl⟩)
      linarith
    · simp only [heS, ↓reduceIte, add_zero]
      exact hext S
  have htight : ∃ A : Finset E, e ∈ A ∧
      IsTightSet (fun S : Finset E ↦ (M.finsetRk S : ℝ)) (matroidRaiseCoord M e x) A := by
    have hmin_mem := Finset.min'_mem
      (containing.image fun A ↦ (M.finsetRk A : ℝ) - ∑ u ∈ A, x u) (hne.image _)
    obtain ⟨A, hAcont, hAeq⟩ := Finset.mem_image.mp hmin_mem
    have heA : e ∈ A := (Finset.mem_filter.mp hAcont).2
    refine ⟨A, heA, isTightSet_iff.mpr ?_⟩
    rw [hsum_upd A]
    simp only [heA, ↓reduceIte]
    linarith [show δ = (M.finsetRk A : ℝ) - ∑ u ∈ A, x u from hAeq.symm]
  exact ⟨hpoly, hle, htight⟩

private lemma foldl_matroidRaiseCoord_props {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (l : List E) :
    ∀ {x : E → ℝ}, x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ)) →
      l.foldl (fun y e ↦ matroidRaiseCoord M e y) x ∈
          polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ)) ∧
        x ≤ l.foldl (fun y e ↦ matroidRaiseCoord M e y) x ∧
        ∀ e ∈ l, ∃ A : Finset E, e ∈ A ∧
          IsTightSet (fun S : Finset E ↦ (M.finsetRk S : ℝ))
            (l.foldl (fun y e ↦ matroidRaiseCoord M e y) x) A := by
  induction l with
  | nil =>
    intro x hx
    exact ⟨hx, le_rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
  | cons a tl ih =>
    intro x hx
    simp only [List.foldl_cons]
    obtain ⟨hx1_poly, hx_le_x1, A, haA, hAtight⟩ := matroidRaiseCoord_props M a hx
    obtain ⟨hy_poly, hx1_le_y, htl⟩ := ih hx1_poly
    refine ⟨hy_poly, hx_le_x1.trans hx1_le_y, fun e he ↦ ?_⟩
    rcases List.mem_cons.mp he with rfl | hetl
    · refine ⟨A, haA, isTightSet_iff.mpr ?_⟩
      have h1 : ∑ u ∈ A, matroidRaiseCoord M e x u ≤
          ∑ u ∈ A, tl.foldl (fun y u ↦ matroidRaiseCoord M u y) (matroidRaiseCoord M e x) u :=
        Finset.sum_le_sum fun u _ ↦ hx1_le_y u
      have h2 : ∑ u ∈ A,
          tl.foldl (fun y u ↦ matroidRaiseCoord M u y) (matroidRaiseCoord M e x) u ≤
          (M.finsetRk A : ℝ) :=
        mem_extendedPolymatroid_iff.mp (mem_polymatroid_iff.mp hy_poly).2 A
      linarith [isTightSet_iff.mp hAtight]
    · exact htl e hetl

/-- Coordinatewise raising sends every point `x` of the matroid independent-set polytope to a
point `y ∈ basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))` satisfying `x ≤ y`. -/
theorem matroidRaiseToBase_mem_basePolyhedron_and_le {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    matroidRaiseToBase M x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) ∧
      x ≤ matroidRaiseToBase M x := by
  classical
  obtain ⟨hy_poly, hxy, hall⟩ := foldl_matroidRaiseCoord_props M (Finset.univ : Finset E).toList hx
  have heach : ∀ e : E, ∃ A : Finset E, e ∈ A ∧
      IsTightSet (fun S : Finset E ↦ (M.finsetRk S : ℝ)) (matroidRaiseToBase M x) A := fun e ↦
    hall e (Finset.mem_toList.mpr (Finset.mem_univ e))
  choose A hAe hAtight using heach
  have hunion : Finset.univ.biUnion A = Finset.univ := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨e, hAe e⟩
  have h0 : (M.finsetRk ∅ : ℝ) = 0 := by simp [M.finsetRk_empty]
  have huniv_tight : IsTightSet (fun S : Finset E ↦ (M.finsetRk S : ℝ))
      (matroidRaiseToBase M x) Finset.univ := by
    rw [← hunion]
    exact isTightSet_biUnion h0 (M.isSubmodular_cast_finsetRk)
      (polymatroid_subset_extendedPolymatroid _ hy_poly) Finset.univ A fun e _ ↦ hAtight e
  have hy_base : matroidRaiseToBase M x ∈
      basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ)) := by
    rw [mem_basePolyhedron_iff]
    exact ⟨polymatroid_subset_extendedPolymatroid _ hy_poly, isTightSet_iff.mp huniv_tight⟩
  exact ⟨hy_base, hxy⟩

/-- Raising any coordinate of a point already in
`basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))` leaves it unchanged. -/
@[simp] theorem matroidRaiseCoord_of_mem_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) (e : E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    matroidRaiseCoord M e x = x := by
  have hbase := mem_basePolyhedron_iff.mp hx
  have hext := mem_extendedPolymatroid_iff.mp hbase.1
  let containing : Finset (Finset E) := Finset.univ.filter fun A : Finset E ↦ e ∈ A
  have hne : containing.Nonempty := ⟨{e}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self e⟩⟩
  let δ : ℝ :=
    (containing.image fun A ↦ (M.finsetRk A : ℝ) - ∑ u ∈ A, x u).min' (hne.image _)
  have hδ0 : δ = 0 := by
    refine le_antisymm ?_ ?_
    · have huniv : Finset.univ ∈ containing :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ e⟩
      have hle : δ ≤ (M.finsetRk Finset.univ : ℝ) - ∑ u : E, x u :=
        Finset.min'_le (containing.image fun A ↦ (M.finsetRk A : ℝ) - ∑ u ∈ A, x u) _
          (Finset.mem_image.mpr ⟨Finset.univ, huniv, rfl⟩)
      linarith [hbase.2]
    · rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hy
      linarith [hext A]
  change Function.update x e (x e + δ) = x
  simp [hδ0]

/-- Sequential raising leaves every point already in
`basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))` unchanged. -/
@[simp] theorem matroidRaiseToBase_of_mem_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    matroidRaiseToBase M x = x := by
  unfold matroidRaiseToBase
  have hfold : ∀ l : List E, l.foldl (fun y e ↦ matroidRaiseCoord M e y) x = x := by
    intro l
    induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldl_cons, matroidRaiseCoord_of_mem_basePolyhedron M a hx, ih]
  exact hfold _

/-- Deterministic matroid pipage rounding on the matroid independent-set polytope: first raises
`x` coordinatewise to `basePolyhedron (fun S ↦ (M.finsetRk S : ℝ))`, then runs deterministic
pipage rounding. -/
noncomputable def matroidPipageRoundPolytope {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (M : Matroid E) (x : E → ℝ) : Finset E :=
  matroidPipageRound f M (matroidRaiseToBase M x)

/-- **Deterministic Matroid Pipage Rounding on the Independent-Set Polytope**: for any finite
matroid `M`, monotone submodular `f : Finset E → ℝ`, and
`x ∈ polymatroid (fun S ↦ (M.finsetRk S : ℝ))`, `matroidPipageRoundPolytope f M x` is a base
(hence independent) of `M` whose value is at least `Optimization.multilinearExtension f x`. -/
theorem matroidPipageRoundPolytope_isBase_and_le {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {f : Finset E → ℝ} (hmono : Monotone f) (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : x ∈ polymatroid (fun S : Finset E ↦ (M.finsetRk S : ℝ))) :
    M.IsBase (matroidPipageRoundPolytope f M x : Set E) ∧
      M.Indep (matroidPipageRoundPolytope f M x : Set E) ∧
      Optimization.multilinearExtension f x ≤ f (matroidPipageRoundPolytope f M x) := by
  obtain ⟨hy_base, hxy⟩ := matroidRaiseToBase_mem_basePolyhedron_and_le M hx
  have hx_box : ∀ e : E, x e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    have hmem := mem_polymatroid_iff.mp hx
    have hle1 : x e ≤ 1 := by
      have hsing := apply_le_singleton_of_mem_extendedPolymatroid hmem.2 e
      have hrk : (M.finsetRk {e} : ℝ) ≤ 1 := by exact_mod_cast M.finsetRk_singleton_le e
      exact hsing.trans hrk
    exact ⟨hmem.1 e, hle1⟩
  have hmono_ext : Optimization.multilinearExtension f x ≤
      Optimization.multilinearExtension f (matroidRaiseToBase M x) :=
    Optimization.multilinearExtension_monotone_of_monotone hmono hx_box
      (mem_Icc_of_mem_matroidBasePolyhedron M hy_base) hxy
  obtain ⟨hbase, hround⟩ := matroidPipageRound_isBase_and_le M hf hy_base
  exact ⟨hbase, hbase.indep, hmono_ext.trans hround⟩

/-- Deterministic cardinality-constrained pipage rounding via the uniform matroid
`Matroid.unifOn Set.univ r`. -/
noncomputable def cardPipageRound {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (r : ℕ) (x : E → ℝ) : Finset E :=
  matroidPipageRoundPolytope f (Matroid.unifOn Set.univ r) x

private lemma finsetRk_unifOn_univ {E : Type*} (r : ℕ) (S : Finset E) :
    (Matroid.unifOn (Set.univ : Set E) r).finsetRk S = min S.card r := by
  rw [Matroid.finsetRk_def, Matroid.unifOn_eRk_eq, Set.inter_univ, Set.encard_coe_eq_coe_finsetCard]
  rcases le_total S.card r with h | h
  · have h' : (S.card : ℕ∞) ≤ (r : ℕ∞) := Nat.cast_le.mpr h
    rw [min_eq_left h', min_eq_left h, ENat.toNat_natCast]
  · have h' : (r : ℕ∞) ≤ (S.card : ℕ∞) := Nat.cast_le.mpr h
    rw [min_eq_right h', min_eq_right h, ENat.toNat_natCast]

/-- **Deterministic Cardinality-Constrained Pipage Rounding (`≤ r`)**: for monotone submodular
`f : Finset E → ℝ` and `x ∈ [0, 1]^E` with `∑ e, x e ≤ r`, `cardPipageRound f r x` has
cardinality at most `r` and value at least `Optimization.multilinearExtension f x`. -/
theorem cardPipageRound_card_le_and_le {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hmono : Monotone f) (hf : TauCeti.IsSubmodular f)
    {r : ℕ} {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ e : E, x e ≤ (r : ℝ)) :
    (cardPipageRound f r x).card ≤ r ∧
      Optimization.multilinearExtension f x ≤ f (cardPipageRound f r x) := by
  have hx_poly : x ∈ polymatroid
      (fun S : Finset E ↦ ((Matroid.unifOn (Set.univ : Set E) r).finsetRk S : ℝ)) := by
    rw [mem_polymatroid_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun e ↦ (hx e).1, fun S ↦ ?_⟩
    rw [finsetRk_unifOn_univ, Nat.cast_min]
    refine le_min ?_ ?_
    · calc ∑ e ∈ S, x e ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hx e).2
        _ = (S.card : ℝ) := by simp
    · exact (Finset.sum_le_univ_sum_of_nonneg fun e ↦ (hx e).1).trans hsum
  obtain ⟨_, hind, hle⟩ := matroidPipageRoundPolytope_isBase_and_le
    (Matroid.unifOn Set.univ r) hmono hf hx_poly
  have hcard : (cardPipageRound f r x).card ≤ r := by
    have h1 := (Matroid.unifOn_indep_iff.mp hind).2
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    exact Nat.cast_le.mp h1
  exact ⟨hcard, hle⟩

/-- **Deterministic Exact-Cardinality Pipage Rounding (`= r`)**: for submodular `f : Finset E → ℝ`
and `x ∈ [0, 1]^E` with `∑ e, x e = r`, `matroidPipageRound f (Matroid.unifOn Set.univ r) x` has
exact cardinality `r` and value at least `Optimization.multilinearExtension f x`. -/
theorem cardExactPipageRound_card_eq_and_le {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {r : ℕ} {x : E → ℝ} (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ e : E, x e = (r : ℝ)) :
    (matroidPipageRound f (Matroid.unifOn Set.univ r) x).card = r ∧
      Optimization.multilinearExtension f x ≤
        f (matroidPipageRound f (Matroid.unifOn Set.univ r) x) := by
  have hr_le : r ≤ Fintype.card E := by
    have h1 : (r : ℝ) ≤ (Fintype.card E : ℝ) := by
      calc (r : ℝ) = ∑ e : E, x e := hsum.symm
        _ ≤ ∑ _e : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hx e).2
        _ = (Fintype.card E : ℝ) := by simp
    exact_mod_cast h1
  have hx_base : x ∈ basePolyhedron
      (fun S : Finset E ↦ ((Matroid.unifOn (Set.univ : Set E) r).finsetRk S : ℝ)) := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun S ↦ ?_, ?_⟩
    · rw [finsetRk_unifOn_univ, Nat.cast_min]
      refine le_min ?_ ?_
      · calc ∑ e ∈ S, x e ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hx e).2
          _ = (S.card : ℝ) := by simp
      · exact (Finset.sum_le_univ_sum_of_nonneg fun e ↦ (hx e).1).trans hsum.le
    · rw [finsetRk_unifOn_univ, Finset.card_univ, min_eq_right hr_le, hsum]
  obtain ⟨hbase, hle⟩ := matroidPipageRound_isBase_and_le (Matroid.unifOn Set.univ r) hf hx_base
  have hcard : (matroidPipageRound f (Matroid.unifOn Set.univ r) x).card = r := by
    have hle_encard : (r : ℕ∞) ≤ (Set.univ : Set E).encard := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      exact Nat.cast_le.mpr hr_le
    have h1 := ((Matroid.unifOn_isBase_iff_of_le hle_encard).mp hbase).2
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    exact Nat.cast_inj.mp h1
  exact ⟨hcard, hle⟩

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for deterministic pipage rounding on a non-uniform partition matroid on
`Fin 4` with two rank-`1` blocks `{0, 1}` and `{2, 3}` and point `(1/2, 1/2, 1/2, 1/2)`. -/
example :
    let M : Matroid (Fin 4) :=
      (Matroid.unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum
        (Matroid.unifOn ({2, 3} : Set (Fin 4)) 1)
        (by rw [Matroid.unifOn_ground, Matroid.unifOn_ground, Set.disjoint_left]; decide)
    let f : Finset (Fin 4) → ℝ := fun S ↦ (S.card : ℝ)
    let x : Fin 4 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    M.IsBase (matroidPipageRound f M x : Set (Fin 4)) ∧
      Optimization.multilinearExtension f x ≤ f (matroidPipageRound f M x) := by
  intro M f x
  have hf : TauCeti.IsSubmodular f := (TauCeti.isSubmodular_def _).mpr fun S T ↦ by
    change ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ)
    exact_mod_cast (Finset.card_union_add_card_inter S T).le
  have hx : x ∈ basePolyhedron (fun S : Finset (Fin 4) ↦ (M.finsetRk S : ℝ)) := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    have hrk : ∀ A : Finset (Fin 4),
        (M.finsetRk A : ℝ) =
          min ((A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1).card : ℝ) 1 +
            min ((A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3).card : ℝ) 1 := by
      intro A
      rw [Matroid.finsetRk_def]
      change ((((Matroid.unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum
        (Matroid.unifOn ({2, 3} : Set (Fin 4)) 1) _).eRk (A : Set (Fin 4))).toNat : ℝ) = _
      rw [Matroid.disjointSum_eRk, Matroid.unifOn_eRk_eq, Matroid.unifOn_eRk_eq]
      have h1 : ((A : Set (Fin 4)) ∩ {0, 1}) =
          ((A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1 : Finset (Fin 4)) : Set (Fin 4)) := by
        ext i; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      have h2 : ((A : Set (Fin 4)) ∩ {2, 3}) =
          ((A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3 : Finset (Fin 4)) : Set (Fin 4)) := by
        ext i; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [h1, h2, Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
      set c1 := (A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1).card
      set c2 := (A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3).card
      have hc1 : min (c1 : ℕ∞) (1 : ℕ) = ((min c1 1 : ℕ) : ℕ∞) := by
        rcases le_total c1 1 with h | h
        · rw [min_eq_left (Nat.cast_le.mpr h), min_eq_left h]
        · rw [min_eq_right (Nat.cast_le.mpr h), min_eq_right h]
      have hc2 : min (c2 : ℕ∞) (1 : ℕ) = ((min c2 1 : ℕ) : ℕ∞) := by
        rcases le_total c2 1 with h | h
        · rw [min_eq_left (Nat.cast_le.mpr h), min_eq_left h]
        · rw [min_eq_right (Nat.cast_le.mpr h), min_eq_right h]
      rw [hc1, hc2, ← Nat.cast_add, ENat.toNat_natCast, Nat.cast_add, Nat.cast_min, Nat.cast_min]
      simp
    refine ⟨fun A ↦ ?_, ?_⟩
    · rw [hrk A]
      have hpart : A = (A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1) ∪
          (A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        fin_cases i <;> simp
      have hdj : Disjoint (A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1)
          (A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        fin_cases i <;> simp at hi1 hi2
      have hcard1 : (A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1).card ≤ 2 := by
        have hsub : (A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1) ⊆ ({0, 1} : Finset (Fin 4)) := by
          intro i hi; simp only [Finset.mem_filter] at hi; rcases hi.2 with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans (by decide)
      have hcard2 : (A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3).card ≤ 2 := by
        have hsub : (A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3) ⊆ ({2, 3} : Finset (Fin 4)) := by
          intro i hi; simp only [Finset.mem_filter] at hi; rcases hi.2 with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans (by decide)
      have hsumA : ∑ e ∈ A, x e =
          ((A.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1).card : ℝ) * (1 / 2 : ℝ) +
          ((A.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3).card : ℝ) * (1 / 2 : ℝ) := by
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdj]
        simp [x]
      rw [hsumA]
      have hbound : ∀ k : ℕ, k ≤ 2 → (k : ℝ) * (1 / 2 : ℝ) ≤ min (k : ℝ) 1 := by
        intro k hk
        interval_cases k <;> norm_num
      linarith [hbound _ hcard1, hbound _ hcard2]
    · rw [hrk Finset.univ]
      have h1 : (Finset.univ.filter fun i : Fin 4 ↦ i = 0 ∨ i = 1).card = 2 := by decide
      have h2 : (Finset.univ.filter fun i : Fin 4 ↦ i = 2 ∨ i = 3).card = 2 := by decide
      rw [h1, h2]
      norm_num [x, Fin.sum_univ_four]
  exact matroidPipageRound_isBase_and_le M hf hx

end PaperLib.Optimization.Submodular
