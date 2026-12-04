module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Data.Finset.Union

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Constructions

/-!
# Rado's Matroid Transversal Theorem and Avoidance Dual

This module proves Rado's theorem characterizing when a finite indexed family of finite sets
admits a system of distinct representatives whose image is independent in a matroid `M : Matroid α`,
together with its dual co-nullity avoidance form and the recovery of Hall's marriage theorem on
the free matroid.

## Main declarations

- `Matroid.exists_injective_indep_range_of_all_card_le_rk`,
  `Matroid.exists_injective_indep_range_iff`: Rado's theorem for finite families of finsets in
  any matroid `M : Matroid α`.
- `Matroid.exists_injective_indep_range_notMem_iff`: Rado's avoidance theorem on a finite ground
  set in terms of the dual matroid's nullity (`M✶.nullity`).
- `Matroid.exists_injective_mem_iff_of_rado`,
  `Matroid.exists_injective_notMem_iff`: recovery of Hall's marriage theorem and its complement
  avoidance form from Rado's theorem on the free matroid.
-/

@[expose] public section

open Set Finset Function

namespace Matroid

/-! ### 1. Rado's Matroid Transversal Theorem -/

section Rado

variable {α ι : Type*}

private lemma exists_injective_indep_range_aux [Fintype ι]
    (M : Matroid α) (m : ℕ) :
    ∀ (A : ι → Finset α),
      (∑ i : ι, (A i).card) ≤ m →
      M.IsRkFinite (⋃ i : ι, (A i : Set α)) →
      (∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α))) →
      ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f) := by
  classical
  induction m with
  | zero =>
    intro A hm _ hrado
    have hemp : IsEmpty ι := by
      refine ⟨fun i ↦ ?_⟩
      have h1 : 1 ≤ (A i).card := by
        have := hrado {i}
        simp only [Finset.card_singleton, Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at this
        exact this.trans ((M.rk_le_ncard (A i).finite_toSet).trans_eq (Set.ncard_coe_finset _))
      have hle : (A i).card ≤ ∑ j : ι, (A j).card :=
        Finset.single_le_sum (f := fun j ↦ (A j).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, by
      rw [Set.range_eq_empty]
      exact M.empty_indep⟩
  | succ m ih =>
    intro A hm hfin hrado
    by_cases hsmall : ∀ i : ι, (A i).card ≤ 1
    · have hsingleton : ∀ i : ι, ∃ x, A i = {x} := by
        intro i
        have h1 : 1 ≤ (A i).card := by
          have := hrado {i}
          simp only [Finset.card_singleton, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
            at this
          exact this.trans ((M.rk_le_ncard (A i).finite_toSet).trans_eq (Set.ncard_coe_finset _))
        exact Finset.card_eq_one.mp (le_antisymm (hsmall i) h1)
      choose f hf using hsingleton
      have hsub_union : ∀ J : Finset ι, (⋃ i ∈ J, (A i : Set α)) = (J.image f : Set α) := by
        intro J
        ext x
        simp only [hf, Finset.coe_singleton, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
          Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx.symm⟩, fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx.symm⟩⟩
      have hcard_range : ∀ J : Finset ι, J.card ≤ (J.image f).card := by
        intro J
        calc
          J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α)) := hrado J
          _ = M.rk (J.image f : Set α) := by rw [hsub_union]
          _ ≤ ((J.image f : Set α)).ncard := M.rk_le_ncard (J.image f).finite_toSet
          _ = (J.image f).card := Set.ncard_coe_finset _
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have h2 := hcard_range {i, j}
        have hpair : ({i, j} : Finset ι).card = 2 := Finset.card_pair hne
        have himg : (({i, j} : Finset ι).image f).card ≤ 1 := by
          rw [Finset.image_insert, Finset.image_singleton, hij, Finset.insert_eq_of_mem
            (Finset.mem_singleton_self _), Finset.card_singleton]
        omega
      have hind : M.Indep (Set.range f) := by
        have hrange_eq : Set.range f = (Finset.univ.image f : Set α) := by
          ext x
          simp
        have hfin_range : (Set.range f).Finite := by
          rw [hrange_eq]
          exact (Finset.univ.image f).finite_toSet
        have hsub_ground : Set.range f ⊆ M.E := by
          rintro _ ⟨i, rfl⟩
          have hrk1 : 1 ≤ M.rk {f i} := by
            have := hrado {i}
            simpa [hf i] using this
          by_contra hnotE
          have hzero : M.rk {f i} = 0 := by
            rw [← rk_inter_ground, Set.singleton_inter_of_notMem hnotE, rk_empty]
          omega
        rw [← nullity_eq_zero_iff_indep hsub_ground hfin_range]
        have hrk_add := M.rk_add_nullity (X := Set.range f)
          (by rwa [Set.inter_eq_self_of_subset_left hsub_ground])
        rw [Set.inter_eq_self_of_subset_left hsub_ground] at hrk_add
        have hncard : (Set.range f).ncard = Fintype.card ι := by
          rw [hrange_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
            Finset.card_univ]
        have hrk_ge : Fintype.card ι ≤ M.rk (Set.range f) := by
          have := hrado Finset.univ
          rw [hsub_union, ← hrange_eq, Finset.card_univ] at this
          exact this
        omega
      exact ⟨f, hinj, fun i ↦ by simp [hf i], hind⟩
    · push Not at hsmall
      obtain ⟨i₀, hi₀⟩ := hsmall
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hi₀
      let A₁ : ι → Finset α := Function.update A i₀ ((A i₀).erase a)
      let A₂ : ι → Finset α := Function.update A i₀ ((A i₀).erase b)
      have hA₁_sub : ∀ i, A₁ i ⊆ A i := by
        intro i
        by_cases h : i = i₀
        · subst h; simp [A₁, Finset.erase_subset]
        · simp [A₁, h]
      have hA₂_sub : ∀ i, A₂ i ⊆ A i := by
        intro i
        by_cases h : i = i₀
        · subst h; simp [A₂, Finset.erase_subset]
        · simp [A₂, h]
      have hsum₁ : (∑ i : ι, (A₁ i).card) ≤ m := by
        have hlt : (∑ i : ι, (A₁ i).card) < ∑ i : ι, (A i).card := by
          apply Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (hA₁_sub i))
          refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
          simp only [A₁, Function.update_self, Finset.card_erase_of_mem ha]
          omega
        omega
      have hsum₂ : (∑ i : ι, (A₂ i).card) ≤ m := by
        have hlt : (∑ i : ι, (A₂ i).card) < ∑ i : ι, (A i).card := by
          apply Finset.sum_lt_sum (fun i _ ↦ Finset.card_le_card (hA₂_sub i))
          refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
          simp only [A₂, Function.update_self, Finset.card_erase_of_mem hb]
          omega
        omega
      have hfin₁ : M.IsRkFinite (⋃ i : ι, (A₁ i : Set α)) :=
        hfin.subset (Set.iUnion_mono fun i ↦ Finset.coe_subset.mpr (hA₁_sub i))
      have hfin₂ : M.IsRkFinite (⋃ i : ι, (A₂ i : Set α)) :=
        hfin.subset (Set.iUnion_mono fun i ↦ Finset.coe_subset.mpr (hA₂_sub i))
      by_cases hrado₁ : ∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A₁ i : Set α))
      · obtain ⟨f, hinj, hmem, hind⟩ := ih A₁ hsum₁ hfin₁ hrado₁
        exact ⟨f, hinj, fun i ↦ hA₁_sub i (hmem i), hind⟩
      · by_cases hrado₂ : ∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A₂ i : Set α))
        · obtain ⟨f, hinj, hmem, hind⟩ := ih A₂ hsum₂ hfin₂ hrado₂
          exact ⟨f, hinj, fun i ↦ hA₂_sub i (hmem i), hind⟩
        · push Not at hrado₁ hrado₂
          obtain ⟨J₁, hJ₁⟩ := hrado₁
          obtain ⟨J₂, hJ₂⟩ := hrado₂
          have hi₀J₁ : i₀ ∈ J₁ := by
            by_contra hnot
            have heq : (⋃ i ∈ J₁, (A₁ i : Set α)) = ⋃ i ∈ J₁, (A i : Set α) := by
              refine Set.iUnion₂_congr fun i hi ↦ ?_
              have hne : i ≠ i₀ := fun h ↦ hnot (h ▸ hi)
              simp [A₁, hne]
            have := hrado J₁
            rw [← heq] at this
            omega
          have hi₀J₂ : i₀ ∈ J₂ := by
            by_contra hnot
            have heq : (⋃ i ∈ J₂, (A₂ i : Set α)) = ⋃ i ∈ J₂, (A i : Set α) := by
              refine Set.iUnion₂_congr fun i hi ↦ ?_
              have hne : i ≠ i₀ := fun h ↦ hnot (h ▸ hi)
              simp [A₂, hne]
            have := hrado J₂
            rw [← heq] at this
            omega
          let U₁ : Set α := ⋃ i ∈ J₁, (A₁ i : Set α)
          let U₂ : Set α := ⋃ i ∈ J₂, (A₂ i : Set α)
          change M.rk U₁ < J₁.card at hJ₁
          change M.rk U₂ < J₂.card at hJ₂
          have hfinU₁ : M.IsRkFinite U₁ :=
            hfin₁.subset (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion (fun j ↦ (A₁ j : Set α)) i)
          have hfinU₂ : M.IsRkFinite U₂ :=
            hfin₂.subset (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion (fun j ↦ (A₂ j : Set α)) i)
          have hunion_eq : (⋃ i ∈ J₁ ∪ J₂, (A i : Set α)) = U₁ ∪ U₂ := by
            ext x
            simp only [Finset.mem_union, Set.mem_iUnion, exists_prop, Finset.mem_coe,
              Set.mem_union, U₁, U₂]
            constructor
            · rintro ⟨i, hi | hi, hxi⟩
              · by_cases h : i = i₀
                · subst h
                  by_cases hxa : x = a
                  · right
                    refine ⟨i, hi₀J₂, ?_⟩
                    rw [hxa]
                    simp only [A₂, Function.update_self]
                    exact Finset.mem_erase.mpr ⟨hab, ha⟩
                  · left
                    refine ⟨i, hi, ?_⟩
                    simp only [A₁, Function.update_self]
                    exact Finset.mem_erase.mpr ⟨hxa, hxi⟩
                · left
                  exact ⟨i, hi, by simp [A₁, h, hxi]⟩
              · by_cases h : i = i₀
                · subst h
                  by_cases hxb : x = b
                  · left
                    refine ⟨i, hi₀J₁, ?_⟩
                    rw [hxb]
                    simp only [A₁, Function.update_self]
                    exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
                  · right
                    refine ⟨i, hi, ?_⟩
                    simp only [A₂, Function.update_self]
                    exact Finset.mem_erase.mpr ⟨hxb, hxi⟩
                · right
                  exact ⟨i, hi, by simp [A₂, h, hxi]⟩
            · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
              · exact ⟨i, Or.inl hi, hA₁_sub i hxi⟩
              · exact ⟨i, Or.inr hi, hA₂_sub i hxi⟩
          have hinter_sub : (⋃ i ∈ (J₁ ∩ J₂).erase i₀, (A i : Set α)) ⊆ U₁ ∩ U₂ := by
            rintro x ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, hxi⟩
            obtain ⟨hne, hi12⟩ := Finset.mem_erase.mp hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_inter.mp hi12
            refine ⟨Set.mem_iUnion₂.mpr ⟨i, hi1, ?_⟩, Set.mem_iUnion₂.mpr ⟨i, hi2, ?_⟩⟩
            · simpa [A₁, hne] using hxi
            · simpa [A₂, hne] using hxi
          have hsubmod := rk_inter_add_rk_union_le hfinU₁ hfinU₂
          have hrk_union : (J₁ ∪ J₂).card ≤ M.rk (U₁ ∪ U₂) := by
            rw [← hunion_eq]
            exact hrado (J₁ ∪ J₂)
          have hrk_inter : ((J₁ ∩ J₂).erase i₀).card ≤ M.rk (U₁ ∩ U₂) :=
            (hrado ((J₁ ∩ J₂).erase i₀)).trans
              (rk_mono_of_isRkFinite (hfinU₁.inter_right) hinter_sub)
          have hcards : ((J₁ ∩ J₂).erase i₀).card + (J₁ ∪ J₂).card + 1 = J₁.card + J₂.card := by
            have hi12 : i₀ ∈ J₁ ∩ J₂ := Finset.mem_inter.mpr ⟨hi₀J₁, hi₀J₂⟩
            have h1 := Finset.card_erase_add_one hi12
            have h2 := Finset.card_union_add_card_inter J₁ J₂
            omega
          omega

/-- **Rado's Matroid Transversal Theorem**: a finite indexed family `A : ι → Finset α` admits an
injective system of representatives `f : ι → α` (`f i ∈ A i`) whose range is independent in a
matroid `M` if and only if `M.rk (⋃ i ∈ J, A i) ≥ J.card` for every `J : Finset ι`. -/
theorem exists_injective_indep_range_iff [Finite ι]
    (M : Matroid α) (A : ι → Finset α)
    (hfin : M.IsRkFinite (⋃ i : ι, (A i : Set α))) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f)) ↔
      ∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α)) := by
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_, exists_injective_indep_range_aux M (∑ i : ι, (A i).card) A le_rfl hfin⟩
  rintro ⟨f, hinj, hmem, hind⟩ J
  have hsub : f '' (J : Set ι) ⊆ ⋃ i ∈ J, (A i : Set α) := by
    rintro _ ⟨i, hi, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Finset.mem_coe.mpr (hmem i)⟩
  have hindJ : M.Indep (f '' (J : Set ι)) := hind.subset (Set.image_subset_range f J)
  have hcard : (f '' (J : Set ι)).ncard = J.card := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  calc
    J.card = M.rk (f '' (J : Set ι)) := by rw [hindJ.rk_eq_ncard, hcard]
    _ ≤ M.rk (⋃ i ∈ J, (A i : Set α)) :=
      rk_mono_of_isRkFinite
        (hfin.subset (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion (fun j ↦ (A j : Set α)) i))
        hsub

/-- Sufficient direction of Rado's theorem: if `J.card ≤ M.rk (⋃ i ∈ J, A i)` for every
`J : Finset ι`, then `A` has an `M`-independent injective system of representatives. -/
theorem exists_injective_indep_range_of_all_card_le_rk [Finite ι]
    (M : Matroid α) (A : ι → Finset α)
    (hfin : M.IsRkFinite (⋃ i : ι, (A i : Set α)))
    (hrado : ∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α))) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f) :=
  (exists_injective_indep_range_iff M A hfin).mpr hrado

end Rado

/-! ### 2. Avoidance Dual and Hall's Marriage Theorem -/

section AvoidanceAndHall

variable {α ι : Type*}

/-- **Rado's Avoidance Theorem**: on a finite matroid `M` (`[M.Finite]`) with ground set `M.E`,
a finite family of subsets `X : ι → Set α` admits an injective avoiding transversal
`f : ι → M.E` (`(f i : α) ∉ X i`) whose image is independent in `M` if and only if
`M✶.nullity (M.E ∩ ⋂ i ∈ J, X i) + J.card ≤ M✶.nullity M.E` for every `J : Finset ι`. -/
theorem exists_injective_indep_range_notMem_iff [Finite ι]
    (M : Matroid α) [M.Finite] (X : ι → Set α) :
    (∃ f : ι → M.E, Function.Injective f ∧ (∀ i, (f i : α) ∉ X i) ∧
      M.Indep (Set.range (Subtype.val ∘ f))) ↔
      ∀ J : Finset ι, M✶.nullity (M.E ∩ ⋂ i ∈ J, X i) + J.card ≤ M✶.nullity M.E := by
  classical
  let Efin : Finset α := M.ground_finite.toFinset
  have hEfin : (Efin : Set α) = M.E := Set.Finite.coe_toFinset _
  let A : ι → Finset α := fun i ↦ Efin.filter (fun x ↦ x ∉ X i)
  have hA_union : ∀ J : Finset ι,
      (⋃ i ∈ J, (A i : Set α)) = M.E \ (M.E ∩ ⋂ i ∈ J, X i) := by
    intro J
    ext x
    simp only [A, Finset.coe_filter, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨i, hiJ, hxE, hxXi⟩
      have hxME : x ∈ M.E := hEfin ▸ hxE
      exact ⟨hxME, fun ⟨_, hall⟩ ↦ hxXi (hall i hiJ)⟩
    · rintro ⟨hxME, hnot⟩
      have hex : ∃ i ∈ J, x ∉ X i := by
        by_contra hall
        push Not at hall
        exact hnot ⟨hxME, hall⟩
      obtain ⟨i, hiJ, hxXi⟩ := hex
      have hxE : x ∈ Efin := by rwa [← Finset.mem_coe, hEfin]
      exact ⟨i, hiJ, hxE, hxXi⟩
  have hdual_all : ∀ Y ⊆ M.E, M.rk (M.E \ Y) + M✶.nullity Y = M✶.nullity M.E := by
    intro Y hY
    have h1 := M.dual_nullity_eq_corank_compl hY
    have h2 := M.dual_nullity_eq_corank_compl (subset_refl M.E)
    rw [Set.sdiff_self, corank_empty] at h2
    rw [h1, h2, corank_def]
    have hle : M.rk (M.E \ Y) ≤ M.rank := M.rk_le_rank _
    omega
  have hr := exists_injective_indep_range_iff M A (M.isRkFinite_set _)
  have hrhs : (∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (A i : Set α))) ↔
      ∀ J : Finset ι, M✶.nullity (M.E ∩ ⋂ i ∈ J, X i) + J.card ≤ M✶.nullity M.E := by
    refine forall_congr' fun J ↦ ?_
    rw [hA_union]
    have hd := hdual_all (M.E ∩ ⋂ i ∈ J, X i) Set.inter_subset_left
    omega
  rw [← hrhs, ← hr]
  constructor
  · rintro ⟨f, hinj, hmem, hind⟩
    refine ⟨fun i ↦ (f i : α), Subtype.val_injective.comp hinj, fun i ↦ ?_, hind⟩
    simp only [A, Finset.mem_filter]
    exact ⟨M.ground_finite.mem_toFinset.mpr (f i).2, hmem i⟩
  · rintro ⟨f, hinj, hmem, hind⟩
    have hfE : ∀ i, f i ∈ M.E := fun i ↦ by
      have hm := hmem i
      simp only [A, Finset.mem_filter] at hm
      exact M.ground_finite.mem_toFinset.mp hm.1
    refine ⟨fun i ↦ ⟨f i, hfE i⟩, fun i j h ↦ hinj (congrArg Subtype.val h), fun i ↦ ?_, hind⟩
    have hm := hmem i
    simp only [A, Finset.mem_filter] at hm
    exact hm.2

/-- **Hall's Marriage Theorem** recovered from Rado's theorem on the free matroid
`freeOn Set.univ`. -/
theorem exists_injective_mem_iff_of_rado [Finite ι] [DecidableEq α] (A : ι → Finset α) :
    (∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ A i) ↔
      ∀ J : Finset ι, J.card ≤ (J.biUnion A).card := by
  let M0 := freeOn (Set.univ : Set α)
  have hfin : M0.IsRkFinite (⋃ i : ι, (A i : Set α)) :=
    M0.isRkFinite_of_finite (Set.finite_iUnion fun i ↦ (A i).finite_toSet)
  have h := exists_injective_indep_range_iff M0 A hfin
  simp only [M0, freeOn_indep_iff, Set.subset_univ, and_true] at h
  convert h using 3 with J
  have hcoe : ((J.biUnion A : Finset α) : Set α) = ⋃ i ∈ J, (A i : Set α) := by
    ext x
    simp
  have hind : (freeOn (Set.univ : Set α)).Indep ((J.biUnion A : Finset α) : Set α) :=
    freeOn_indep_iff.mpr (Set.subset_univ _)
  rw [← hcoe, hind.rk_eq_ncard, Set.ncard_coe_finset]

/-- **Hall's Avoidance Theorem**: a finite family of subsets `X : ι → Set α` of a finite ambient
set `S : Finset α` admits an injective avoiding transversal `f : ι → S` (`(f i : α) ∉ X i`) if
and only if `((S : Set α) ∩ ⋂ i ∈ J, X i).ncard + J.card ≤ S.card` for every `J : Finset ι`. -/
theorem exists_injective_notMem_iff [Finite ι]
    (S : Finset α) (X : ι → Set α) :
    (∃ f : ι → S, Function.Injective f ∧ ∀ i, (f i : α) ∉ X i) ↔
      ∀ J : Finset ι, ((S : Set α) ∩ ⋂ i ∈ J, X i).ncard + J.card ≤ S.card := by
  classical
  let A : ι → Finset S := fun i ↦ Finset.univ.filter (fun s : S ↦ (s : α) ∉ X i)
  have hhall := exists_injective_mem_iff_of_rado A
  have hmem_iff : (∃ f : ι → S, Function.Injective f ∧ ∀ i, (f i : α) ∉ X i) ↔
      ∃ f : ι → S, Function.Injective f ∧ ∀ i, f i ∈ A i := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hmem_iff, hhall]
  refine forall_congr' fun J ↦ ?_
  have hcompl :
      (J.biUnion A).card + (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)).card =
        S.card := by
    have hdisj : Disjoint (J.biUnion A)
        (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨i, hiJ, hsA⟩ := Finset.mem_biUnion.mp hs1
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hsA hs2
      exact hsA (hs2 i hiJ)
    have hunion : (J.biUnion A) ∪ (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)) =
        Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_biUnion, A, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases hall : ∀ i ∈ J, (s : α) ∈ X i
      · exact Or.inr hall
      · push Not at hall
        obtain ⟨i, hiJ, hnot⟩ := hall
        exact Or.inl ⟨i, hiJ, hnot⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
  have hfilter_eq : (Finset.univ.filter (fun s : S ↦ ∀ i ∈ J, (s : α) ∈ X i)).card =
      ((S : Set α) ∩ ⋂ i ∈ J, X i).ncard := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right, Set.mem_inter_iff, Set.mem_iInter]
    exact exists_prop
  omega

end AvoidanceAndHall

end Matroid
