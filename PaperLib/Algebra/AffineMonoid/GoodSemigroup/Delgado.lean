module

public import PaperLib.Algebra.AffineMonoid.GoodSemigroup.Maximal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Projections and Delgado's Recursive Determination of Good Value Sets

This module develops coordinate projections of good value sets, good semigroups, and good semigroup
ideals, and proves Delgado's recursive combinatorial characterization of a good value set in
`ι → ℤ` (for `2 ≤ Fintype.card ι`) in terms of its codimension-one projections and its relative
maximal points.

## Main declarations

- `GoodSemigroup.proj`, `GoodSemigroup.proj_def`, `GoodSemigroup.mem_proj_iff`,
  `GoodSemigroup.restrict_mem_proj`, `GoodSemigroup.proj_mono`, `GoodSemigroup.proj_translate`,
  `GoodSemigroup.IsGoodValueSet.proj`, `GoodSemigroup.IsGoodSemigroup.proj`,
  `GoodSemigroup.IsGoodSemigroupIdeal.proj`: coordinate projection onto a subset `J : Finset ι`
  and permanence of good value sets, good semigroups, and good semigroup ideals.
- `GoodSemigroup.IsGoodValueSet.exists_isRelativeMaximal_of_notMem`: if `α ∉ E` projects into
  every codimension-one projection of a good value set `E` (with `2 ≤ Fintype.card ι`), then
  there exists a relative maximal point `β` of `E` with `α ∈ fiber Set.univ β`.
- `GoodSemigroup.IsGoodValueSet.mem_iff_delgado`,
  `GoodSemigroup.IsGoodValueSet.mem_iff_delgado_forall_proper_proj`,
  `GoodSemigroup.IsGoodValueSet.eq_of_proj_eq_of_isRelativeMaximal_iff`: Delgado's recursive
  membership criterion for a good value set `E ⊆ ι → ℤ` with `2 ≤ Fintype.card ι`, its
  equivalent formulation over all proper nonempty projections, and uniqueness from codimension-one
  projections and relative maximal points.
- `GoodSemigroup.threeBranchRelativeMaxSemigroup`,
  `GoodSemigroup.isGoodSemigroup_threeBranchRelativeMaxSemigroup`,
  `GoodSemigroup.isRelativeMaximal_one_threeBranchRelativeMaxSemigroup`,
  `GoodSemigroup.not_mem_threeBranchRelativeMaxSemigroup_and_mem_proj`,
  `GoodSemigroup.not_mem_twoBranchSemigroup_and_mem_proj`: concrete witnesses in dimensions `2`
  and `3`, including a three-branch good semigroup with a genuine relative maximal point showing
  that the relative-maximal exclusion in Delgado's criterion is strictly needed.
-/

@[expose] public section

namespace GoodSemigroup

section Projection

variable {ι : Type*}

/-- Coordinate projection of a subset `E ⊆ ι → ℤ` onto the coordinates indexed by `J : Finset ι`. -/
def proj (J : Finset ι) (E : Set (ι → ℤ)) : Set (J → ℤ) :=
  (fun x (j : J) ↦ x j.1) '' E

theorem proj_def (J : Finset ι) (E : Set (ι → ℤ)) :
    proj J E = (fun x (j : J) ↦ x j.1) '' E :=
  rfl

@[simp]
theorem mem_proj_iff {J : Finset ι} {E : Set (ι → ℤ)} {y : J → ℤ} :
    y ∈ proj J E ↔ ∃ x ∈ E, ∀ j : J, x j.1 = y j := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun _ ↦ rfl⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, funext hxy⟩

theorem restrict_mem_proj {J : Finset ι} {E : Set (ι → ℤ)} {x : ι → ℤ} (hx : x ∈ E) :
    (fun j : J ↦ x j.1) ∈ proj J E :=
  ⟨x, hx, rfl⟩

theorem proj_mono {J : Finset ι} {E₁ E₂ : Set (ι → ℤ)} (h : E₁ ⊆ E₂) :
    proj J E₁ ⊆ proj J E₂ :=
  Set.image_mono h

theorem proj_translate (J : Finset ι) (v : ι → ℤ) (E : Set (ι → ℤ)) :
    proj J (translate v E) = translate (fun j : J ↦ v j.1) (proj J E) := by
  ext y
  simp only [mem_proj_iff, mem_translate_iff, Pi.sub_apply]
  constructor
  · rintro ⟨x, hxE, hxy⟩
    exact ⟨x - v, hxE, fun j ↦ by simp only [Pi.sub_apply, hxy j]⟩
  · rintro ⟨x, hxE, hxy⟩
    refine ⟨v + x, by simpa using hxE, fun j ↦ ?_⟩
    have := hxy j; simp only [Pi.add_apply]; omega

/-- Every projection of a good value set onto a finite subset of coordinates is a good value set. -/
theorem IsGoodValueSet.proj {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) (J : Finset ι) :
    IsGoodValueSet (GoodSemigroup.proj J E) := by
  classical
  obtain ⟨α, β, hβ0, hβ, hα⟩ := hE.exists_bounds
  refine ⟨⟨fun j : J ↦ α j.1, fun j : J ↦ β j.1, fun j ↦ hβ0 j.1, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    refine mem_proj_iff.mpr ⟨fun k ↦ if hk : k ∈ J then y ⟨k, hk⟩ else β k, ?_, ?_⟩
    · exact hβ fun k ↦ by
        dsimp only
        split_ifs with hk
        · exact hy ⟨k, hk⟩
        · exact le_rfl
    · intro j
      simp [j.2]
  · rintro y hy j
    obtain ⟨x, hxE, hxy⟩ := mem_proj_iff.mp hy
    exact hxy j ▸ hα hxE j.1
  · intro a ha b hb
    obtain ⟨x, hxE, hxa⟩ := mem_proj_iff.mp ha
    obtain ⟨y, hyE, hyb⟩ := mem_proj_iff.mp hb
    refine mem_proj_iff.mpr ⟨x ⊓ y, hE.inf_mem hxE hyE, fun j ↦ ?_⟩
    simp only [Pi.inf_apply, hxa j, hyb j]
  · intro a ha b hb hne i hi
    obtain ⟨x, hxE, hxa⟩ := mem_proj_iff.mp ha
    obtain ⟨y, hyE, hyb⟩ := mem_proj_iff.mp hb
    have hxy_ne : x ≠ y := by
      intro hxy
      apply hne
      ext j
      rw [← hxa j, ← hyb j, hxy]
    have hxy_i : x i.1 = y i.1 := by rw [hxa i, hyb i, hi]
    obtain ⟨z, hzE, hzi, hzj, hzeq⟩ := hE.exists_gt_of_eq hxE hyE hxy_ne hxy_i
    refine ⟨fun j : J ↦ z j.1, restrict_mem_proj hzE, by simpa [hxa i] using hzi,
      fun j hj ↦ ?_, fun j hj hab ↦ ?_⟩
    · have hj' : j.1 ≠ i.1 := fun h ↦ hj (Subtype.ext h)
      simpa [hxa j, hyb j] using hzj j.1 hj'
    · have hj' : j.1 ≠ i.1 := fun h ↦ hj (Subtype.ext h)
      have hxy_j : x j.1 ≠ y j.1 := by rwa [hxa j, hyb j]
      simpa [hxa j, hyb j] using hzeq j.1 hj' hxy_j

/-- Every projection of a good semigroup onto a finite subset of coordinates is a good semigroup. -/
theorem IsGoodSemigroup.proj {S : Set (ι → ℤ)} (hS : IsGoodSemigroup S) (J : Finset ι) :
    IsGoodSemigroup (GoodSemigroup.proj J S) := by
  refine ⟨hS.isGoodValueSet.proj J, ?_, ?_⟩
  · exact mem_proj_iff.mpr ⟨0, hS.zero_mem, fun _ ↦ rfl⟩
  · intro a ha b hb
    obtain ⟨x, hxS, hxa⟩ := mem_proj_iff.mp ha
    obtain ⟨y, hyS, hyb⟩ := mem_proj_iff.mp hb
    refine mem_proj_iff.mpr ⟨x + y, hS.add_mem hxS hyS, fun j ↦ ?_⟩
    simp only [Pi.add_apply, hxa j, hyb j]

/-- Every projection of a good semigroup ideal onto a finite subset of coordinates is a good
semigroup ideal over the projected semigroup. -/
theorem IsGoodSemigroupIdeal.proj {S E : Set (ι → ℤ)} (hSE : IsGoodSemigroupIdeal S E)
    (J : Finset ι) : IsGoodSemigroupIdeal (GoodSemigroup.proj J S) (GoodSemigroup.proj J E) := by
  refine ⟨hSE.isGoodSemigroup.proj J, hSE.isGoodValueSet.proj J, ?_⟩
  intro a ha b hb
  obtain ⟨s, hsS, hsa⟩ := mem_proj_iff.mp ha
  obtain ⟨x, hxE, hxb⟩ := mem_proj_iff.mp hb
  refine mem_proj_iff.mpr ⟨s + x, hSE.add_mem hsS hxE, fun j ↦ ?_⟩
  simp only [Pi.add_apply, hsa j, hxb j]

end Projection

section Delgado

variable {ι : Type*}

private theorem finset_inf'_mem_of_good {E : Set (ι → ℤ)} (hE : IsGoodValueSet E)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → (ι → ℤ)} (hf : ∀ k ∈ s, f k ∈ E) :
    s.inf' hs f ∈ E :=
  Finset.inf'_induction hs f (fun _ ha _ hb ↦ hE.inf_mem ha hb) hf

private theorem eval_finset_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → (ι → ℤ)) (j : ι) :
    (s.inf' hs f) j = s.inf' hs (fun k ↦ f k j) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp
  | cons k t hk ht _ => simp

/-- If every two-element open fiber `{i, k}` (`k ≠ i`) of `β` in a good value set `E` is nonempty,
then `openFiber J E β` is nonempty for every subset `J` of cardinality at least `2`. -/
private theorem openFiber_nonempty_of_pair_fibers [DecidableEq ι] {E : Set (ι → ℤ)}
    (hE : IsGoodValueSet E) {β : ι → ℤ} (i : ι)
    (hpair : ∀ k ≠ i, (openFiber {i, k} E β).Nonempty)
    {J : Finset ι} (hJcard : 2 ≤ J.card) :
    (openFiber J E β).Nonempty := by
  have hpair_all : ∀ a b : ι, a ≠ b → (openFiber {a, b} E β).Nonempty := by
    intro a b hab
    by_cases hai : a = i
    · subst hai
      exact hpair b hab.symm
    · by_cases hbi : b = i
      · subst hbi
        simpa [Finset.pair_comm] using hpair a hai
      · obtain ⟨x, hxE, hxeq, hxgt⟩ := hpair a hai
        obtain ⟨y, hyE, hyeq, hygt⟩ := hpair b hbi
        have hxi : x i = β i := hxeq i (by simp)
        have hxa : x a = β a := hxeq a (by simp)
        have hxb : β b < x b := hxgt b (by simp [hbi, hab.symm])
        have hyi : y i = β i := hyeq i (by simp)
        have hyb : y b = β b := hyeq b (by simp)
        have hya : β a < y a := hygt a (by simp [hai, hab])
        have hxy_ne : x ≠ y := fun h ↦ ne_of_lt hya (by rw [← h, hxa])
        obtain ⟨z, hzE, hzi, hzj, hzeq⟩ := hE.exists_gt_of_eq hxE hyE hxy_ne (hxi.trans hyi.symm)
        refine ⟨z, mem_openFiber_iff.mpr ⟨hzE, ?_, ?_⟩⟩
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · rw [hzeq j hai (by rw [hxa]; exact ne_of_lt hya), hxa, min_eq_left (le_of_lt hya)]
          · rw [hzeq j hbi (by rw [hyb]; exact ne_of_gt hxb), hyb, min_eq_right (le_of_lt hxb)]
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          by_cases hji : j = i
          · exact hji ▸ (hxi ▸ hzi)
          · have hxj : β j < x j := hxgt j (by simp [hji, hj.1])
            have hyj : β j < y j := hygt j (by simp [hji, hj.2])
            exact lt_of_lt_of_le (lt_min hxj hyj) (hzj j hji)
  obtain ⟨a, haJ, b, hbJ, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  let s : Finset ι := J.erase a
  have hs : s.Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hbJ⟩⟩
  have hf_ex : ∀ k ∈ s, ∃ x ∈ openFiber {a, k} E β, True := fun k hk ↦
    let ⟨x, hx⟩ := hpair_all a k (Finset.ne_of_mem_erase hk).symm; ⟨x, hx, trivial⟩
  let f : ι → (ι → ℤ) := fun k ↦
    if hk : k ∈ s then Classical.choose (hf_ex k hk) else 0
  have hf : ∀ k ∈ s, f k ∈ openFiber {a, k} E β := fun k hk ↦ by
    have := (Classical.choose_spec (hf_ex k hk)).1
    simpa only [f, dite_eq_left, hk] using this
  let y : ι → ℤ := s.inf' hs f
  have hyE : y ∈ E := finset_inf'_mem_of_good hE hs fun k hk ↦ (mem_openFiber_iff.mp (hf k hk)).1
  refine ⟨y, mem_openFiber_iff.mpr ⟨hyE, ?_, ?_⟩⟩
  · intro j hj
    dsimp only [y]
    rw [eval_finset_inf']
    by_cases hja : j = a
    · subst hja
      apply le_antisymm
      · exact le_trans (Finset.inf'_le (fun k ↦ f k j) hs.choose_spec)
          (le_of_eq ((mem_openFiber_iff.mp (hf _ hs.choose_spec)).2.1 j (by simp)))
      · refine Finset.le_inf' hs _ fun k hk ↦ ?_
        exact le_of_eq ((mem_openFiber_iff.mp (hf k hk)).2.1 j (by simp)).symm
    · have hjs : j ∈ s := Finset.mem_erase.mpr ⟨hja, hj⟩
      apply le_antisymm
      · exact le_trans (Finset.inf'_le (fun k ↦ f k j) hjs)
          (le_of_eq ((mem_openFiber_iff.mp (hf j hjs)).2.1 j (by simp)))
      · refine Finset.le_inf' hs _ fun k hk ↦ ?_
        by_cases hjk : j = k
        · subst hjk
          exact le_of_eq ((mem_openFiber_iff.mp (hf j hk)).2.1 j (by simp)).symm
        · exact le_of_lt ((mem_openFiber_iff.mp (hf k hk)).2.2 j (by simp [hja, hjk]))
  · intro j hj
    dsimp only [y]
    rw [eval_finset_inf']
    refine (Finset.lt_inf'_iff hs).mpr fun k hk ↦ ?_
    have hja : j ≠ a := fun h ↦ hj (h ▸ haJ)
    have hjk : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_of_mem_erase hk)
    exact (mem_openFiber_iff.mp (hf k hk)).2.2 j (by simp [hja, hjk])

/-- Key structural lemma for Delgado's recursive determination theorem: if `E ⊆ ι → ℤ` is a good
value set with `2 ≤ Fintype.card ι`, `α ∉ E`, and every codimension-one projection of `α` lies in
the corresponding projection of `E`, then there exists a relative maximal point `β` of `E` such
that `α ∈ fiber Set.univ β` (i.e., `α i = β i` for some `i` and `β j < α j` for all `j ≠ i`). -/
theorem IsGoodValueSet.exists_isRelativeMaximal_of_notMem [Fintype ι] [DecidableEq ι]
    {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) (hcard : 2 ≤ Fintype.card ι) {α : ι → ℤ}
    (hα : α ∉ E)
    (hproj : ∀ k : ι,
      (fun j : (Finset.univ.erase k) ↦ α j.1) ∈ GoodSemigroup.proj (Finset.univ.erase k) E) :
    ∃ β : ι → ℤ, IsRelativeMaximal E β ∧ α ∈ fiber Set.univ β := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, hi_empty⟩ : ∃ i : ι, coordClosedFiber i E α = ∅ := by
    by_contra hall
    push Not at hall
    exact hα (hE.mem_of_forall_coordClosedFiber_nonempty hall)
  have hx_ex : ∀ k : ι, k ≠ i → ∃ x ∈ E, (∀ j ≠ k, x j = α j) ∧ x k < α k := by
    intro k hki
    obtain ⟨x, hxE, hxeq⟩ := mem_proj_iff.mp (hproj k)
    have hx_other : ∀ j ≠ k, x j = α j := fun j hjk ↦
      hxeq ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
    have hxk_lt : x k < α k := by
      by_contra hge
      push Not at hge
      have hmem : x ∈ coordClosedFiber i E α := mem_coordClosedFiber_iff.mpr
        ⟨hxE, hx_other i hki.symm, fun j _ ↦ by
          by_cases hjk : j = k
          · exact hjk ▸ hge
          · exact le_of_eq (hx_other j hjk).symm⟩
      exact hi_empty.subset hmem
    exact ⟨x, hxE, hx_other, hxk_lt⟩
  let xfam : ι → (ι → ℤ) := fun k ↦
    if hk : k ≠ i then Classical.choose (hx_ex k hk) else 0
  have hxfam : ∀ k (hk : k ≠ i),
      xfam k ∈ E ∧ (∀ j ≠ k, xfam k j = α j) ∧ xfam k k < α k := fun k hk ↦ by
    have := Classical.choose_spec (hx_ex k hk)
    simpa [xfam, hk] using this
  let L : ι → ℤ := fun j ↦ min (α j - 1) (hE.minElem j - 1)
  let B : Set (ι → ℤ) :=
    {γ | γ i = α i ∧ (∀ j ≠ i, L j ≤ γ j ∧ γ j ≤ α j - 1) ∧ coordOpenFiber i E γ = ∅}
  let γ₀ : ι → ℤ := fun j ↦ if j = i then α i else α j - 1
  have hγ₀B : γ₀ ∈ B := by
    refine ⟨by simp [γ₀], fun j hj ↦ ?_, ?_⟩
    · simp only [γ₀, hj, ↓reduceIte, L]; exact ⟨min_le_left _ _, le_rfl⟩
    · ext x
      simp only [mem_coordOpenFiber_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxE, hxi, hxgt⟩
      have hmem : x ∈ coordClosedFiber i E α := mem_coordClosedFiber_iff.mpr
        ⟨hxE, by simpa [γ₀] using hxi, fun j hj ↦ by
          have := hxgt j hj; simp only [γ₀, hj, ↓reduceIte] at this; omega⟩
      exact hi_empty.subset hmem
  have hBfin : B.Finite := by
    have hbox : (Set.pi Set.univ fun j ↦ if j = i then {α i} else Set.Icc (L j) (α j - 1)).Finite :=
      Set.Finite.pi fun j ↦ by
        split_ifs
        · exact Set.finite_singleton _
        · exact Set.finite_Icc _ _
    refine hbox.subset fun γ hγ j _ ↦ ?_
    dsimp only; split_ifs with hji
    · subst hji; exact hγ.1
    · exact hγ.2.1 j hji
  obtain ⟨β, hβB, hβmin⟩ := Set.exists_min_image B (fun γ ↦ ∑ j : ι, γ j) hBfin ⟨γ₀, hγ₀B⟩
  have hβ_ge_xfam : ∀ k (hk : k ≠ i), xfam k k ≤ β k := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have hmem : xfam k ∈ coordOpenFiber i E β := mem_coordOpenFiber_iff.mpr
      ⟨(hxfam k hk).1, by rw [(hxfam k hk).2.1 i hk.symm, hβB.1], fun j hji ↦ by
        by_cases hjk : j = k
        · exact hjk ▸ hlt
        · rw [(hxfam k hk).2.1 j hjk]; have := (hβB.2.1 j hji).2; omega⟩
    exact hβB.2.2.subset hmem
  have hpair : ∀ k ≠ i, (openFiber {i, k} E β).Nonempty := by
    intro k hki
    have hmk_le : hE.minElem k ≤ β k :=
      le_trans (hE.minElem_le (hxfam k hki).1 k) (hβ_ge_xfam k hki)
    let β' : ι → ℤ := β - basisVec k
    have hβ'i : β' i = α i := by simp [β', basisVec_apply_of_ne hki.symm, hβB.1]
    have hβ'box : ∀ j ≠ i, L j ≤ β' j ∧ β' j ≤ α j - 1 := fun j hji ↦ by
      by_cases hjk : j = k
      · subst hjk
        have hupper := (hβB.2.1 j hji).2
        simp only [β', Pi.sub_apply, basisVec_apply_self, L]
        exact ⟨le_trans (min_le_right _ _) (by omega), by omega⟩
      · simp only [β', Pi.sub_apply, basisVec_apply_of_ne hjk, sub_zero]
        exact hβB.2.1 j hji
    have hsum_lt : ∑ j : ι, β' j < ∑ j : ι, β j := by
      have hbasis : ∑ j : ι, basisVec k j = 1 := by
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ basisVec_apply_of_ne hjk)
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        exact basisVec_apply_self k
      have hdiff : ∑ j : ι, β' j = (∑ j : ι, β j) - 1 := by
        simp only [β', Pi.sub_apply, Finset.sum_sub_distrib, hbasis]
      omega
    have hne : (coordOpenFiber i E β').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact not_lt_of_ge (hβmin β' ⟨hβ'i, hβ'box, hempty⟩) hsum_lt
    obtain ⟨y, hyE, hyi, hygt⟩ := hne.imp fun y hy ↦ mem_coordOpenFiber_iff.mp hy
    have hyi_eq : y i = β i := by rw [hyi, hβ'i, hβB.1]
    have hyk_ge : β k ≤ y k := by
      have := hygt k hki; simp only [β', Pi.sub_apply, basisVec_apply_self] at this; omega
    have hyk_eq : y k = β k := by
      by_contra hne_k
      have hyk_gt : β k < y k := lt_of_le_of_ne hyk_ge (Ne.symm hne_k)
      have hy_in : y ∈ coordOpenFiber i E β := mem_coordOpenFiber_iff.mpr
        ⟨hyE, hyi_eq, fun j hji ↦ by
          by_cases hjk : j = k
          · exact hjk ▸ hyk_gt
          · have := hygt j hji; simpa [β', basisVec_apply_of_ne hjk] using this⟩
      exact hβB.2.2.subset hy_in
    refine ⟨y, mem_openFiber_iff.mpr ⟨hyE, ?_, ?_⟩⟩
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hyi_eq
      · exact hyk_eq
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have := hygt j hj.1
      simpa [β', basisVec_apply_of_ne hj.2] using this
  have hge2 : ∀ J : Finset ι, 2 ≤ J.card → (openFiber J E β).Nonempty := fun J hJcard ↦
    openFiber_nonempty_of_pair_fibers hE i hpair hJcard
  have hβE : β ∈ E := openFiber_univ_nonempty_iff.mp (hge2 Finset.univ (by simpa using hcard))
  have hβfiber : fiber E β = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
    intro k hxk
    by_cases hki : k = i
    · subst hki; exact hβB.2.2.subset hxk
    · obtain ⟨hxE, hxk_eq, hxk_gt⟩ := mem_coordOpenFiber_iff.mp hxk
      obtain ⟨y, hyE, hyeq, hygt⟩ := hpair k hki
      have hyi : y i = β i := hyeq i (by simp)
      have hyk : y k = β k := hyeq k (by simp)
      have hxy_i : y i < x i := hyi.symm ▸ hxk_gt i (Ne.symm hki)
      obtain ⟨z, hzE, hzk, hzge, hzeq⟩ := hE.exists_gt_of_eq hxE hyE
        (fun h ↦ ne_of_lt hxy_i (congrFun h i).symm) (hxk_eq.trans hyk.symm)
      have hz_in : z ∈ coordOpenFiber i E β := mem_coordOpenFiber_iff.mpr
        ⟨hzE, by rw [hzeq i (Ne.symm hki) (ne_of_gt hxy_i), min_eq_right (le_of_lt hxy_i), hyi],
          fun j hji ↦ by
            by_cases hjk : j = k
            · exact hjk ▸ (hxk_eq ▸ hzk)
            · have hyj : β j < y j := hygt j (by simp [hji, hjk])
              exact lt_of_lt_of_le (lt_min (hxk_gt j hjk) hyj) (hzge j hjk)⟩
      exact hβB.2.2.subset hz_in
  refine ⟨β, (isRelativeMaximal_def E β).mpr ⟨(isMaximalPoint_def E β).mpr ⟨hβE, hβfiber⟩, hge2⟩,
    mem_fiber_iff.mpr ⟨i, mem_coordOpenFiber_iff.mpr
      ⟨Set.mem_univ α, hβB.1.symm, fun j hji ↦ by have := (hβB.2.1 j hji).2; omega⟩⟩⟩

/-- Delgado's recursive combinatorial characterization of a good value set `E ⊆ ι → ℤ` with
`2 ≤ Fintype.card ι`: an element `α : ι → ℤ` belongs to `E` if and only if every codimension-one
projection of `α` lies in the corresponding projection of `E` and `α` does not lie in the ambient
total fiber `fiber Set.univ β` of any relative maximal point `β` of `E`. -/
theorem IsGoodValueSet.mem_iff_delgado [Fintype ι] [DecidableEq ι]
    {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) (hcard : 2 ≤ Fintype.card ι) (α : ι → ℤ) :
    α ∈ E ↔
      (∀ k : ι,
        (fun j : (Finset.univ.erase k) ↦ α j.1) ∈ GoodSemigroup.proj (Finset.univ.erase k) E) ∧
        ∀ β : ι → ℤ, IsRelativeMaximal E β → α ∉ fiber Set.univ β := by
  constructor
  · intro hα
    refine ⟨fun k ↦ restrict_mem_proj hα, fun β hβ hfib ↦ ?_⟩
    obtain ⟨i, hfib_i⟩ := mem_fiber_iff.mp hfib
    obtain ⟨_, hαi, hαgt⟩ := mem_coordOpenFiber_iff.mp hfib_i
    have hmem : α ∈ fiber E β := mem_fiber_iff.mpr ⟨i, mem_coordOpenFiber_iff.mpr ⟨hα, hαi, hαgt⟩⟩
    exact ((isRelativeMaximal_def E β).mp hβ).1.fiber_eq_empty.subset hmem
  · rintro ⟨hproj, hno⟩
    by_contra hα
    obtain ⟨β, hβrel, hαfib⟩ := hE.exists_isRelativeMaximal_of_notMem hcard hα hproj
    exact hno β hβrel hαfib

/-- Two good value sets in `ι → ℤ` (`2 ≤ Fintype.card ι`) with the same codimension-one
projections and the same relative maximal points are equal. -/
theorem IsGoodValueSet.eq_of_proj_eq_of_isRelativeMaximal_iff [Fintype ι] [DecidableEq ι]
    {E₁ E₂ : Set (ι → ℤ)} (hE₁ : IsGoodValueSet E₁) (hE₂ : IsGoodValueSet E₂)
    (hcard : 2 ≤ Fintype.card ι)
    (hproj : ∀ k : ι,
      GoodSemigroup.proj (Finset.univ.erase k) E₁ = GoodSemigroup.proj (Finset.univ.erase k) E₂)
    (hrel : ∀ β : ι → ℤ, IsRelativeMaximal E₁ β ↔ IsRelativeMaximal E₂ β) :
    E₁ = E₂ := by
  ext α
  rw [hE₁.mem_iff_delgado hcard, hE₂.mem_iff_delgado hcard]
  simp only [hproj, hrel]

/-- Equivalent form of Delgado's criterion quantifying over all proper nonempty subsets `J ⊂ univ`:
`α ∈ E` if and only if `(fun j : J ↦ α j.1) ∈ proj J E` for every proper nonempty `J` and `α` does
not lie in `fiber Set.univ β` for any relative maximal point `β` of `E`. -/
theorem IsGoodValueSet.mem_iff_delgado_forall_proper_proj [Fintype ι]
    {E : Set (ι → ℤ)} (hE : IsGoodValueSet E) (hcard : 2 ≤ Fintype.card ι) (α : ι → ℤ) :
    α ∈ E ↔
      (∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ →
        (fun j : J ↦ α j.1) ∈ GoodSemigroup.proj J E) ∧
        ∀ β : ι → ℤ, IsRelativeMaximal E β → α ∉ fiber Set.univ β := by
  classical
  rw [hE.mem_iff_delgado hcard]
  refine and_congr_left fun _ ↦ ⟨fun h J _ hJne ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨k, hkJ⟩ : ∃ k : ι, k ∉ J := by
      by_contra hall; push Not at hall
      exact hJne (Finset.eq_univ_of_forall hall)
    obtain ⟨x, hxE, hxeq⟩ := mem_proj_iff.mp (h k)
    refine mem_proj_iff.mpr ⟨x, hxE, fun j ↦ ?_⟩
    have hjk : j.1 ≠ k := fun hEq ↦ hkJ (hEq ▸ j.2)
    exact hxeq ⟨j.1, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j.1⟩⟩
  · refine h (Finset.univ.erase k) ?_ ?_
    · have : 1 ≤ (Finset.univ.erase k).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]; omega
      exact Finset.card_pos.mp this
    · intro heq
      have hmem : k ∈ Finset.univ.erase k := heq.symm ▸ Finset.mem_univ k
      exact Finset.notMem_erase k Finset.univ hmem

end Delgado

section Witnesses

/-- Concrete three-branch good semigroup arising from the ordinary triple point
`k[[x, y]] / (x y (x - y))`:
`{(0, 0, 0), (1, 1, 1)}` together with the three rays `{(1, 1, n) | n ≥ 2}`, `{(1, n, 1) | n ≥ 2}`,
`{(n, 1, 1) | n ≥ 2}` and the conductor orthant `{x | ∀ i, 2 ≤ x i}`. -/
def threeBranchRelativeMaxSemigroup : Set (Fin 3 → ℤ) :=
  {x | x = 0 ∨ (∀ i, 2 ≤ x i) ∨
    ((∀ i, 1 ≤ x i) ∧ ∃ k : Fin 3, ∀ j ≠ k, x j = 1)}

theorem mem_threeBranchRelativeMaxSemigroup_iff {x : Fin 3 → ℤ} :
    x ∈ threeBranchRelativeMaxSemigroup ↔
      x = 0 ∨ (∀ i, 2 ≤ x i) ∨ ((∀ i, 1 ≤ x i) ∧ ∃ k : Fin 3, ∀ j ≠ k, x j = 1) :=
  Iff.rfl

/-- `threeBranchRelativeMaxSemigroup` is a good semigroup in `Fin 3 → ℤ`. -/
theorem isGoodSemigroup_threeBranchRelativeMaxSemigroup :
    IsGoodSemigroup threeBranchRelativeMaxSemigroup := by
  refine ⟨⟨⟨0, fun _ ↦ 2, fun _ ↦ zero_le_two, ?_, ?_⟩, ?_, ?_⟩, Or.inl rfl, ?_⟩
  · intro x hx
    exact Or.inr (Or.inl hx)
  · rintro x (rfl | hx | ⟨hx, _⟩) i
    · exact le_rfl
    · have := hx i; simp only [Pi.zero_apply]; omega
    · have := hx i; simp only [Pi.zero_apply]; omega
  · rintro a ha b hb
    rcases ha with rfl | ha | ⟨ha1, ka, hka⟩
    · left
      ext i
      simp only [Pi.inf_apply, Pi.zero_apply]
      rcases hb with rfl | hb | ⟨hb1, _⟩
      · simp
      · have := hb i; omega
      · have := hb1 i; omega
    · rcases hb with rfl | hb | ⟨hb1, kb, hkb⟩
      · exact Or.inl (by ext i; have := ha i; simp only [Pi.inf_apply, Pi.zero_apply]; omega)
      · exact Or.inr (Or.inl fun i ↦ le_min (ha i) (hb i))
      · refine Or.inr (Or.inr ⟨fun i ↦ le_min (by have := ha i; omega) (hb1 i), kb, fun j hj ↦ ?_⟩)
        have := ha j; have := hkb j hj; simp only [Pi.inf_apply]; omega
    · rcases hb with rfl | hb | ⟨hb1, kb, hkb⟩
      · exact Or.inl (by ext i; have := ha1 i; simp only [Pi.inf_apply, Pi.zero_apply]; omega)
      · refine Or.inr (Or.inr ⟨fun i ↦ le_min (ha1 i) (by have := hb i; omega), ka, fun j hj ↦ ?_⟩)
        have := hb j; have := hka j hj; simp only [Pi.inf_apply]; omega
      · refine Or.inr (Or.inr ⟨fun i ↦ le_min (ha1 i) (hb1 i), ka, fun j hj ↦ ?_⟩)
        have := hb1 j; have := hka j hj; simp only [Pi.inf_apply]; omega
  · rintro a ha b hb hne i hi
    have ha_pos : a ≠ 0 := by
      rintro rfl
      rcases hb with rfl | hb | ⟨hb1, _⟩
      · exact hne rfl
      · have := hb i; simp only [Pi.zero_apply] at hi; omega
      · have := hb1 i; simp only [Pi.zero_apply] at hi; omega
    have hb_pos : b ≠ 0 := by
      rintro rfl
      rcases ha with rfl | ha | ⟨ha1, _⟩
      · exact hne rfl
      · have := ha i; simp only [Pi.zero_apply] at hi; omega
      · have := ha1 i; simp only [Pi.zero_apply] at hi; omega
    have ha1 : ∀ j, 1 ≤ a j := by
      rcases ha with rfl | ha | ⟨ha1, _⟩
      · exact absurd rfl ha_pos
      · exact fun j ↦ by have := ha j; omega
      · exact ha1
    have hb1 : ∀ j, 1 ≤ b j := by
      rcases hb with rfl | hb | ⟨hb1, _⟩
      · exact absurd rfl hb_pos
      · exact fun j ↦ by have := hb j; omega
      · exact hb1
    by_cases hai : 2 ≤ a i
    · refine ⟨fun j ↦ if j = i then a i + 1 else min (a j) (b j), ?_, by simp,
        fun j hj ↦ by simp [hj], fun j hj _ ↦ by simp [hj]⟩
      by_cases hall : ∀ j ≠ i, 2 ≤ min (a j) (b j)
      · refine Or.inr (Or.inl fun j ↦ ?_)
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]; omega
        · simp only [hji, ↓reduceIte]; exact hall j hji
      · push Not at hall
        obtain ⟨j₀, hj₀i, hj₀lt⟩ := hall
        have hm_j₀ : min (a j₀) (b j₀) = 1 := by
          have := ha1 j₀; have := hb1 j₀; omega
        have hboth_one : ∀ j ≠ i, min (a j) (b j) = 1 := by
          rcases min_cases (a j₀) (b j₀) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have haj₀ : a j₀ = 1 := hmin.symm.trans hm_j₀
            rcases ha with rfl | ha2 | ⟨_, ka, hka⟩
            · exact absurd rfl ha_pos
            · have := ha2 j₀; omega
            · have hkai : ka = i := by
                by_contra hne_ka
                have := hka i (Ne.symm hne_ka); omega
              subst hkai
              intro j hji
              have := hka j hji; have := hb1 j; omega
          · have hbj₀ : b j₀ = 1 := hmin.symm.trans hm_j₀
            rcases hb with rfl | hb2 | ⟨_, kb, hkb⟩
            · exact absurd rfl hb_pos
            · have := hb2 j₀; omega
            · have hkbi : kb = i := by
                by_contra hne_kb
                have := hkb i (Ne.symm hne_kb); omega
              subst hkbi
              intro j hji
              have := hkb j hji; have := ha1 j; omega
        refine Or.inr (Or.inr ⟨fun j ↦ ?_, i, fun j hj ↦ by simp [hj, hboth_one j hj]⟩)
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]; omega
        · simp only [hji, ↓reduceIte, hboth_one j hji, le_rfl]
    · have hai1 : a i = 1 := by have := ha1 i; omega
      have hbi1 : b i = 1 := hi.symm.trans hai1
      obtain ⟨ka, hka⟩ : ∃ k : Fin 3, ∀ j ≠ k, a j = 1 := by
        rcases ha with rfl | ha2 | ⟨_, ka, hka⟩
        · exact absurd rfl ha_pos
        · have := ha2 i; omega
        · exact ⟨ka, hka⟩
      obtain ⟨kb, hkb⟩ : ∃ k : Fin 3, ∀ j ≠ k, b j = 1 := by
        rcases hb with rfl | hb2 | ⟨_, kb, hkb⟩
        · exact absurd rfl hb_pos
        · have := hb2 i; omega
        · exact ⟨kb, hkb⟩
      by_cases hsame : ∃ k ≠ i, 2 ≤ min (a k) (b k)
      · obtain ⟨k, hki, hk2⟩ := hsame
        refine ⟨fun j ↦ if j = k then min (a k) (b k) else 2, Or.inr (Or.inl fun j ↦ ?_),
          by simp [hki.symm, hai1], fun j hji ↦ ?_, fun j hji habj ↦ ?_⟩
        · dsimp only; split_ifs; exacts [hk2, le_rfl]
        · dsimp only; split_ifs with hjk
          · exact hjk ▸ le_rfl
          · have hkai : ka = k := by
              by_contra hne_k; have := hka k (Ne.symm hne_k); omega
            have hkbi : kb = k := by
              by_contra hne_k; have := hkb k (Ne.symm hne_k); omega
            have haj : a j = 1 := hka j (hkai ▸ hjk)
            have hbj : b j = 1 := hkb j (hkbi ▸ hjk)
            omega
        · dsimp only; split_ifs with hjk
          · exact hjk ▸ rfl
          · exfalso
            have hkai : ka = k := by
              by_contra hne_k; have := hka k (Ne.symm hne_k); omega
            have hkbi : kb = k := by
              by_contra hne_k; have := hkb k (Ne.symm hne_k); omega
            exact habj ((hka j (hkai ▸ hjk)).trans (hkb j (hkbi ▸ hjk)).symm)
      · push Not at hsame
        have hmin1 : ∀ j ≠ i, min (a j) (b j) = 1 := fun j hji ↦ by
          have := hsame j hji; have := ha1 j; have := hb1 j; omega
        refine ⟨fun j ↦ if j = i then 2 else 1,
          Or.inr (Or.inr ⟨fun j ↦ by dsimp only; split_ifs <;> omega, i, fun j hj ↦ by simp [hj]⟩),
          by simp [hai1], fun j hj ↦ by simp [hj, hmin1 j hj],
          fun j hj _ ↦ by simp [hj, hmin1 j hj]⟩
  · rintro a ha b hb
    rcases ha with rfl | ha | ⟨ha1, ka, hka⟩
    · simpa using hb
    · rcases hb with rfl | hb | ⟨hb1, _⟩
      · simpa using (mem_threeBranchRelativeMaxSemigroup_iff.mpr (Or.inr (Or.inl ha)))
      · exact Or.inr (Or.inl fun i ↦ by have := ha i; have := hb i; dsimp; omega)
      · exact Or.inr (Or.inl fun i ↦ by have := ha i; have := hb1 i; dsimp; omega)
    · rcases hb with rfl | hb | ⟨hb1, _⟩
      · simpa using
          (mem_threeBranchRelativeMaxSemigroup_iff.mpr (Or.inr (Or.inr ⟨ha1, ka, hka⟩)))
      · exact Or.inr (Or.inl fun i ↦ by have := ha1 i; have := hb i; dsimp; omega)
      · exact Or.inr (Or.inl fun i ↦ by have := ha1 i; have := hb1 i; dsimp; omega)

/-- `(1, 1, 1)` is a relative maximal point of `threeBranchRelativeMaxSemigroup`. -/
theorem isRelativeMaximal_one_threeBranchRelativeMaxSemigroup :
    IsRelativeMaximal threeBranchRelativeMaxSemigroup 1 := by
  have h1mem : (1 : Fin 3 → ℤ) ∈ threeBranchRelativeMaxSemigroup :=
    Or.inr (Or.inr ⟨fun _ ↦ le_rfl, 0, fun _ _ ↦ rfl⟩)
  rw [isRelativeMaximal_def, isMaximalPoint_def]
  refine ⟨⟨h1mem, ?_⟩, ?_⟩
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false, mem_fiber_iff, not_exists]
    intro i hx
    obtain ⟨hxS, hxi, hxgt⟩ := mem_coordOpenFiber_iff.mp hx
    have hxi1 : x i = 1 := by simpa using hxi
    rcases mem_threeBranchRelativeMaxSemigroup_iff.mp hxS with rfl | hx2 | ⟨_, k, hk⟩
    · simp at hxi1
    · have := hx2 i; omega
    · obtain ⟨j, hji, hjk⟩ : ∃ j : Fin 3, j ≠ i ∧ j ≠ k := by
        fin_cases i <;> fin_cases k
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      have hxj1 : x j = 1 := hk j hjk
      have hxjgt : 1 < x j := by simpa using hxgt j hji
      omega
  · intro J hJcard
    by_cases hJ3 : J.card = 3
    · have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ3)
      rw [hJuniv, openFiber_univ_nonempty_iff]
      exact h1mem
    · have hJ2 : J.card = 2 := by
        have := Finset.card_le_univ J; simp only [Fintype.card_fin] at this; omega
      obtain ⟨k, hkJ⟩ : ∃ k : Fin 3, k ∉ J := by
        by_contra hall; push Not at hall
        have hEq := Finset.eq_univ_of_forall hall
        rw [hEq, Finset.card_univ, Fintype.card_fin] at hJ2
        omega
      let x : Fin 3 → ℤ := fun j ↦ if j = k then 2 else 1
      have hxS : x ∈ threeBranchRelativeMaxSemigroup :=
        Or.inr (Or.inr ⟨fun j ↦ by dsimp [x]; split_ifs <;> omega, k, fun j hj ↦ by simp [x, hj]⟩)
      refine ⟨x, mem_openFiber_iff.mpr ⟨hxS, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
      · have hjk : j ≠ k := fun h ↦ hkJ (h ▸ hj)
        simp [x, hjk]
      · have hjk : j = k := by
          by_contra hne
          have hsub : insert j (insert k J) ⊆ Finset.univ := Finset.subset_univ _
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne, hj]),
            Finset.card_insert_of_notMem hkJ, Finset.card_univ, Fintype.card_fin] at hcard_le
          omega
        subst hjk; simp [x]

/-- The vector `(1, 2, 2)` does not belong to `threeBranchRelativeMaxSemigroup`, yet every
codimension-one projection of `(1, 2, 2)` belongs to the corresponding projection of
`threeBranchRelativeMaxSemigroup`; by Delgado's criterion it is excluded by the relative maximal
point `(1, 1, 1)`. -/
theorem not_mem_threeBranchRelativeMaxSemigroup_and_mem_proj :
    let α : Fin 3 → ℤ := fun j ↦ if j = 0 then 1 else 2
    α ∉ threeBranchRelativeMaxSemigroup ∧
      ∀ k : Fin 3,
        (fun j : (Finset.univ.erase k) ↦ α j.1) ∈
          proj (Finset.univ.erase k) threeBranchRelativeMaxSemigroup := by
  intro α
  refine ⟨?_, ?_⟩
  · intro hα
    rcases mem_threeBranchRelativeMaxSemigroup_iff.mp hα with h0 | h2 | ⟨_, k, hk⟩
    · have := congrFun h0 0; simp [α] at this
    · have := h2 0; simp [α] at this
    · fin_cases k
      · have := hk 1 (by decide); simp [α] at this
      · have := hk 2 (by decide); simp [α] at this
      · have := hk 1 (by decide); simp [α] at this
  · intro k
    fin_cases k
    · refine mem_proj_iff.mpr ⟨fun _ ↦ 2, Or.inr (Or.inl fun _ ↦ le_rfl), fun j ↦ ?_⟩
      have hj0 : j.1 ≠ 0 := Finset.ne_of_mem_erase j.2
      simp [α, hj0]
    · refine mem_proj_iff.mpr ⟨fun j ↦ if j = 2 then 2 else 1,
        Or.inr (Or.inr ⟨fun j ↦ by dsimp; split_ifs <;> omega, 2, fun j hj ↦ by simp [hj]⟩),
        fun j ↦ ?_⟩
      have hj1 : j.1 ≠ 1 := Finset.ne_of_mem_erase j.2
      rcases j with ⟨j, _⟩
      fin_cases j <;> simp_all [α]
    · refine mem_proj_iff.mpr ⟨fun j ↦ if j = 1 then 2 else 1,
        Or.inr (Or.inr ⟨fun j ↦ by dsimp; split_ifs <;> omega, 1, fun j hj ↦ by simp [hj]⟩),
        fun j ↦ ?_⟩
      have hj2 : j.1 ≠ 2 := Finset.ne_of_mem_erase j.2
      rcases j with ⟨j, _⟩
      fin_cases j <;> simp_all [α]

/-- In `twoBranchSemigroup`, `(0, 2)` is not a member yet both of its coordinate projections lie in
the projected semigroups (excluded by the relative maximal point `(0, 0)`). -/
theorem not_mem_twoBranchSemigroup_and_mem_proj :
    let α : Fin 2 → ℤ := fun j ↦ if j = 0 then 0 else 2
    α ∉ twoBranchSemigroup ∧
      ∀ k : Fin 2,
        (fun j : (Finset.univ.erase k) ↦ α j.1) ∈
          proj (Finset.univ.erase k) twoBranchSemigroup := by
  intro α
  refine ⟨?_, ?_⟩
  · intro hα
    rcases mem_twoBranchSemigroup_iff.mp hα with h0 | h2
    · have := congrFun h0 1; simp [α] at this
    · have := h2 0; simp [α] at this
  · intro k
    fin_cases k
    · refine mem_proj_iff.mpr ⟨fun _ ↦ 2, Or.inr fun _ ↦ le_rfl, fun j ↦ ?_⟩
      have hj0 : j.1 ≠ 0 := Finset.ne_of_mem_erase j.2
      simp [α, hj0]
    · refine mem_proj_iff.mpr ⟨0, Or.inl rfl, fun j ↦ ?_⟩
      have hj1 : j.1 ≠ 1 := Finset.ne_of_mem_erase j.2
      rcases j with ⟨j, _⟩
      fin_cases j <;> simp_all [α]

end Witnesses

end GoodSemigroup
