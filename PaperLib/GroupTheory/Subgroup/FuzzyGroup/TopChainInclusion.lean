module

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.TopChainRecursion
public import Mathlib.Order.Atoms

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Inclusion--Exclusion Recurrences for Top-Ended Subgroup Chains

For a finite group $G$, let $h(G) := \mathrm{PaperLib.Subgroup.topChainCard}\,G$ denote the number
of top-ended chains of subgroups of $G$ terminating at $\top = G$. Building on the fundamental
recursion and sublattice sum identity in
`PaperLib.GroupTheory.Subgroup.FuzzyGroup.TopChainRecursion`, this module establishes the
maximal-subgroup (`IsCoatom`) inclusion--exclusion recurrences.

## Main declarations

* `PaperLib.Subgroup.topChainCard_eq_of_equal_pairwise_coatoms`: inclusion--exclusion recurrence
  when all maximal subgroups share a single common pairwise intersection $I < \top$.
* `PaperLib.Subgroup.topChainCard_eq_of_three_coatoms`: specialized three-maximal-subgroup
  identity $h(G) + 4 h(I) = 2(h(M_1) + h(M_2) + h(M_3))$.
* `PaperLib.Subgroup.topChainCard_eq_two_mul_inclusionExclusion`: general inclusion--exclusion
  formula for $h(G)$ over all nonempty subsets of maximal subgroups of a nontrivial finite group
  $G$.
-/

public section

namespace PaperLib

namespace Subgroup

section InclusionExclusion

open scoped TopChain

variable {G : Type*} [Group G]

/-- Inclusion--exclusion recurrence when all maximal subgroups $M_i$ ($i \in \iota$, $\iota$
nonempty finite) have identical pairwise intersections $M_i \sqcap M_j = I < \top$:
$h(G) + 2(|\iota| - 1) h(I) = 2 \sum_{i \in \iota} h(M_i)$. -/
theorem topChainCard_eq_of_equal_pairwise_coatoms [Finite G]
    {ι : Type*} [Fintype ι] [Nonempty ι] (M : ι → Subgroup G) (I : Subgroup G)
    (hM_lt : ∀ i, M i < ⊤) (hI_lt : I < ⊤)
    (hcover : ∀ H : Subgroup G, H < ⊤ → ∃ i, H ≤ M i)
    (hinter : ∀ i j, i ≠ j → M i ⊓ M j = I) :
    topChainCard G + 2 * (Fintype.card ι - 1) * topChainCard I =
      2 * ∑ i : ι, topChainCard (M i) := by
  classical
  let UG := (Set.toFinite (Set.univ : Set (Subgroup G))).toFinset
  have hpoint : ∀ H : Subgroup G,
      (if H < ⊤ then 1 else 0) + (Fintype.card ι - 1) * (if H ≤ I then 1 else 0) =
        ∑ i : ι, (if H ≤ M i then 1 else 0) := by
    intro H
    by_cases hH : H = ⊤
    · subst hH
      have hI_not : ¬ ((⊤ : Subgroup G) ≤ I) := not_le_of_gt hI_lt
      have hM_not : ∀ i, ¬ ((⊤ : Subgroup G) ≤ M i) := fun i ↦ not_le_of_gt (hM_lt i)
      simp [hI_not, hM_not]
    · have hlt : H < ⊤ := lt_top_iff_ne_top.mpr hH
      simp only [hlt, ↓reduceIte]
      set S := Finset.univ.filter (fun i : ι ↦ H ≤ M i)
      have hS_eq : ∑ i : ι, (if H ≤ M i then 1 else 0) = S.card := by simp [S]
      rw [hS_eq]
      obtain ⟨i₀, hi₀⟩ := hcover H hlt
      have hS_pos : 1 ≤ S.card :=
        Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
      by_cases hcard1 : Fintype.card ι = 1
      · have hSle : S.card ≤ 1 := hcard1 ▸ Finset.card_le_univ S
        simp only [hcard1, Nat.sub_self, zero_mul, add_zero]
        omega
      · have hcardpos : 0 < Fintype.card ι := Fintype.card_pos
        have hcard2 : 2 ≤ Fintype.card ι := by omega
        by_cases hHI : H ≤ I
        · have hall : S = Finset.univ := by
            ext i
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
            exact hHI.trans ((hinter i j hj.symm) ▸ inf_le_left)
          have hScard : S.card = Fintype.card ι := by rw [hall, Finset.card_univ]
          simp only [hHI, ↓reduceIte, mul_one, hScard]
          omega
        · have hSle1 : S.card ≤ 1 := by
            by_contra hgt
            obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
            have hiM := (Finset.mem_filter.mp hi).2
            have hjM := (Finset.mem_filter.mp hj).2
            exact hHI (hinter i j hij ▸ le_inf hiM hjM)
          simp only [hHI, ↓reduceIte, mul_zero, add_zero]
          omega
  have hsum : ∑ H ∈ UG,
      ((if H < ⊤ then 1 else 0) + (Fintype.card ι - 1) * (if H ≤ I then 1 else 0)) *
        topChainCard H =
      ∑ H ∈ UG, (∑ i : ι, (if H ≤ M i then 1 else 0)) * topChainCard H :=
    Finset.sum_congr rfl fun H _ ↦ congrArg (· * topChainCard H) (hpoint H)
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul,
    ite_mul, one_mul, zero_mul] at hsum
  have hsum_lt : ∑ H ∈ UG, (if H < ⊤ then topChainCard H else 0) = topChainCard G - 1 := by
    rw [← Finset.sum_filter (fun H : Subgroup G ↦ H < ⊤)]
    have hbij : ∑ H ∈ UG.filter (· < (⊤ : Subgroup G)), topChainCard H =
        ∑ H ∈ (Set.toFinite (Set.univ : Set {H : Subgroup G // H < ⊤})).toFinset,
          topChainCard (H : Subgroup G) := by
      refine Finset.sum_bij
        (fun H hH ↦ (⟨H, (Finset.mem_filter.mp hH).2⟩ : {H : Subgroup G // H < ⊤}))
        (fun _ _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun H _ ↦ ⟨H.1, Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), H.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, topChainCard_eq_one_add_sum]
    omega
  have hsum_I : ∑ H ∈ UG, (if H ≤ I then topChainCard H else 0) = 2 * topChainCard I - 1 := by
    rw [← Finset.sum_filter (fun H : Subgroup G ↦ H ≤ I)]
    exact sum_topChainCard_le I
  have hsum_M : ∀ i : ι, ∑ H ∈ UG, (if H ≤ M i then topChainCard H else 0) =
      2 * topChainCard (M i) - 1 := fun i ↦ by
    rw [← Finset.sum_filter (fun H : Subgroup G ↦ H ≤ M i)]
    exact sum_topChainCard_le (M i)
  rw [hsum_lt, hsum_I, Finset.sum_comm] at hsum
  simp only [hsum_M] at hsum
  have hposG := topChainCard_pos (G := G)
  have hposI := topChainCard_pos (G := I)
  have hposM : ∀ i : ι, 1 ≤ topChainCard (M i) := fun _ ↦ topChainCard_pos
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsum_add : ∑ i : ι, (2 * topChainCard (M i) - 1) + Fintype.card ι =
      2 * ∑ i : ι, topChainCard (M i) := by
    have hcard_sum : Fintype.card ι = ∑ _ : ι, 1 := by simp
    rw [hcard_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hposM i
    omega
  have hlin : (Fintype.card ι - 1) * (2 * topChainCard I - 1) + (Fintype.card ι - 1) =
      2 * (Fintype.card ι - 1) * topChainCard I := by
    have hsub : 2 * topChainCard I - 1 + 1 = 2 * topChainCard I := by omega
    calc (Fintype.card ι - 1) * (2 * topChainCard I - 1) + (Fintype.card ι - 1)
        = (Fintype.card ι - 1) * (2 * topChainCard I - 1 + 1) := by ring
      _ = (Fintype.card ι - 1) * (2 * topChainCard I) := by rw [hsub]
      _ = 2 * (Fintype.card ι - 1) * topChainCard I := by ring
  omega

/-- Specialized $3$-maximal-subgroup identity: if a finite group $G$ has three maximal subgroups
$M_1, M_2, M_3$ covering all proper subgroups with common pairwise intersection $I < \top$, then
$h(G) + 4 h(I) = 2(h(M_1) + h(M_2) + h(M_3))$. -/
theorem topChainCard_eq_of_three_coatoms [Finite G]
    (M₁ M₂ M₃ I : Subgroup G)
    (hM₁ : M₁ < ⊤) (hM₂ : M₂ < ⊤) (hM₃ : M₃ < ⊤) (hI : I < ⊤)
    (hcover : ∀ H : Subgroup G, H < ⊤ → H ≤ M₁ ∨ H ≤ M₂ ∨ H ≤ M₃)
    (h12 : M₁ ⊓ M₂ = I) (h13 : M₁ ⊓ M₃ = I) (h23 : M₂ ⊓ M₃ = I) :
    topChainCard G + 4 * topChainCard I =
      2 * (topChainCard M₁ + topChainCard M₂ + topChainCard M₃) := by
  let M : Fin 3 → Subgroup G := ![M₁, M₂, M₃]
  have h := topChainCard_eq_of_equal_pairwise_coatoms M I
    (fun i ↦ by fin_cases i <;> assumption)
    hI
    (fun H hH ↦ by
      rcases hcover H hH with h1 | h2 | h3
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact ⟨2, h3⟩)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [M, inf_comm])
  have hsum3 : ∑ i : Fin 3, topChainCard (M i) =
      topChainCard M₁ + topChainCard M₂ + topChainCard M₃ := by
    simp only [M, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, add_assoc]
    rfl
  have hcard3 : 2 * (Fintype.card (Fin 3) - 1) = 4 := by simp
  rw [hsum3, hcard3] at h
  exact h

private lemma sum_powerset_nonempty_neg_one_pow {α : Type*} (T : Finset α)
    (hT : T.Nonempty) :
    ∑ S ∈ T.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - 1) = 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hT
  let toggle : Finset α → Finset α := fun S ↦ if x₀ ∈ S then S.erase x₀ else insert x₀ S
  have htoggle_mem : ∀ S ∈ T.powerset, toggle S ∈ T.powerset := by
    intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    dsimp only [toggle]
    split_ifs with hx
    · exact (Finset.erase_subset _ _).trans hS
    · exact Finset.insert_subset hx₀ hS
  have htoggle_invol : ∀ S ∈ T.powerset, toggle (toggle S) = S := by
    intro S _
    dsimp only [toggle]
    split_ifs with h₁ h₂ h₂
    · exact False.elim ((Finset.notMem_erase x₀ S) h₂)
    · exact Finset.insert_erase h₁
    · exact Finset.erase_insert h₁
    · exact False.elim (h₂ (Finset.mem_insert_self x₀ S))
  have hsum_zero : ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card = 0 := by
    have heq : ∑ S ∈ T.powerset, (-1 : ℤ) ^ (toggle S).card =
        ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card :=
      Finset.sum_bij (fun S _ ↦ toggle S) htoggle_mem
        (fun S₁ h₁ S₂ h₂ h ↦ by
          have := congrArg toggle h
          rwa [htoggle_invol S₁ h₁, htoggle_invol S₂ h₂] at this)
        (fun S hS ↦ ⟨toggle S, htoggle_mem S hS, htoggle_invol S hS⟩)
        (fun _ _ ↦ rfl)
    have hneg_term : ∀ S ∈ T.powerset, (-1 : ℤ) ^ (toggle S).card = -((-1 : ℤ) ^ S.card) := by
      intro S _
      dsimp only [toggle]
      split_ifs with hx
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hx⟩
        rw [Finset.card_erase_of_mem hx]
        conv_rhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
        ring
      · rw [Finset.card_insert_of_notMem hx, pow_succ]
        ring
    rw [Finset.sum_congr rfl hneg_term, Finset.sum_neg_distrib] at heq
    omega
  have hsplit : ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card =
      1 + ∑ S ∈ T.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ S.card := by
    have hunion : T.powerset = insert ∅ (T.powerset.filter Finset.Nonempty) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_filter,
        Finset.nonempty_iff_ne_empty]
      constructor
      · intro hST
        by_cases hS0 : S = ∅
        · exact Or.inl hS0
        · exact Or.inr ⟨hST, hS0⟩
      · rintro (rfl | ⟨hST, _⟩)
        · exact Finset.empty_subset T
        · exact hST
    conv_lhs => rw [hunion]
    rw [Finset.sum_insert (by simp)]
    simp
  have hneg : ∑ S ∈ T.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ S.card =
      -(∑ S ∈ T.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
    conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
    ring
  omega

/-- General Inclusion--Exclusion formula for the number of top-ended subgroup chains of a
nontrivial finite group $G$ in terms of its maximal subgroups (`IsCoatom`). -/
theorem topChainCard_eq_two_mul_inclusionExclusion [Finite G] [Nontrivial G]
    {ι : Type*} [Fintype ι] (M : ι → Subgroup G)
    (hM : ∀ M' : Subgroup G, IsCoatom M' ↔ ∃ i, M i = M') :
    (topChainCard G : ℤ) =
      2 * ∑ S ∈ Finset.univ.filter Finset.Nonempty,
        (-1 : ℤ) ^ (S.card - 1) * (topChainCard (⨅ i ∈ S, M i : Subgroup G) : ℤ) := by
  classical
  let UG := (Set.toFinite (Set.univ : Set (Subgroup G))).toFinset
  have hM_lt : ∀ i, M i < ⊤ := fun i ↦ ((hM (M i)).mpr ⟨i, rfl⟩).lt_top
  have hcover : ∀ H : Subgroup G, H < ⊤ → ∃ i, H ≤ M i := by
    intro H hH
    obtain ⟨M', hM'_mem, hM'_max⟩ :=
      Finset.exists_max_image (UG.filter (fun K : Subgroup G ↦ H ≤ K ∧ K < ⊤))
        (fun K : Subgroup G ↦ Nat.card K)
        ⟨H, Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), le_rfl, hH⟩⟩
    have hHM' : H ≤ M' := (Finset.mem_filter.mp hM'_mem).2.1
    have hM'lt : M' < ⊤ := (Finset.mem_filter.mp hM'_mem).2.2
    have hcoat : IsCoatom M' := by
      refine ⟨hM'lt.ne, fun K hK ↦ ?_⟩
      by_contra hKtop
      have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKtop
      have hKmem : K ∈ UG := (Set.Finite.mem_toFinset _).mpr (Set.mem_univ K)
      have hKfilt : K ∈ UG.filter (fun L : Subgroup G ↦ H ≤ L ∧ L < ⊤) :=
        Finset.mem_filter.mpr ⟨hKmem, hHM'.trans hK.le, hKlt⟩
      have hle_card : Nat.card K ≤ Nat.card M' := hM'_max K hKfilt
      have hlt_card : Nat.card M' < Nat.card K := Subgroup.card_lt_of_lt hK
      omega
    obtain ⟨i, rfl⟩ := (hM M').mp hcoat
    exact ⟨i, hHM'⟩
  have hne_iota : Nonempty ι := by
    obtain ⟨i, _⟩ := hcover ⊥ bot_lt_top
    exact ⟨i⟩
  have hpoint : ∀ H : Subgroup G,
      (if H < ⊤ then (1 : ℤ) else 0) =
        ∑ S ∈ Finset.univ.filter Finset.Nonempty,
          (-1 : ℤ) ^ (S.card - 1) * (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then 1 else 0) := by
    intro H
    by_cases hH : H = ⊤
    · subst hH
      simp only [lt_self_iff_false, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hS).2
      have hinf_lt : (⨅ i ∈ S, M i : Subgroup G) < ⊤ :=
        lt_of_le_of_lt (biInf_le (fun i ↦ M i) hi₀) (hM_lt i₀)
      have hnot : ¬ ((⊤ : Subgroup G) ≤ (⨅ i ∈ S, M i : Subgroup G)) := not_le_of_gt hinf_lt
      simp [hnot]
    · have hlt : H < ⊤ := lt_top_iff_ne_top.mpr hH
      simp only [hlt, ↓reduceIte]
      set SH := Finset.univ.filter (fun i : ι ↦ H ≤ M i)
      have hSH_ne : SH.Nonempty := by
        obtain ⟨i, hi⟩ := hcover H hlt
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hsub_iff : ∀ S : Finset ι, H ≤ (⨅ i ∈ S, M i : Subgroup G) ↔ S ⊆ SH := by
        intro S
        simp only [le_iInf_iff, Finset.subset_iff, SH, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrewrite :
          ∑ S ∈ Finset.univ.filter Finset.Nonempty,
            (-1 : ℤ) ^ (S.card - 1) * (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then 1 else 0) =
          ∑ S ∈ SH.powerset.filter Finset.Nonempty, (-1 : ℤ) ^ (S.card - 1) := by
        symm
        refine Finset.sum_subset_zero_on_sdiff
          (fun S hS ↦ ?_) (fun S hS ↦ ?_) (fun S hS ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
          exact ⟨Finset.mem_univ _, hS.2⟩
        · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset, not_and] at hS
          have hne : S.Nonempty := hS.1.2
          have hnot_sub : ¬ S ⊆ SH := fun hsub ↦ hS.2 hsub hne
          rw [hsub_iff]
          simp [hnot_sub]
        · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
          rw [hsub_iff]
          simp [hS.1]
      rw [hrewrite]
      exact (sum_powerset_nonempty_neg_one_pow SH hSH_ne).symm
  have hsum : ∑ H ∈ UG,
      (if H < ⊤ then (1 : ℤ) else 0) * (topChainCard H : ℤ) =
      ∑ H ∈ UG,
        (∑ S ∈ Finset.univ.filter Finset.Nonempty,
          (-1 : ℤ) ^ (S.card - 1) * (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then 1 else 0)) *
        (topChainCard H : ℤ) :=
    Finset.sum_congr rfl fun H _ ↦ congrArg (· * (topChainCard H : ℤ)) (hpoint H)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_mul] at hsum
  rw [Finset.sum_comm] at hsum
  have hsum_lt : ∑ H ∈ UG, (if H < ⊤ then (topChainCard H : ℤ) else 0) =
      (topChainCard G : ℤ) - 1 := by
    have hnat : ∑ H ∈ UG, (if H < ⊤ then topChainCard H else 0) = topChainCard G - 1 := by
      rw [← Finset.sum_filter (fun H : Subgroup G ↦ H < ⊤)]
      have hbij : ∑ H ∈ UG.filter (· < (⊤ : Subgroup G)), topChainCard H =
          ∑ H ∈ (Set.toFinite (Set.univ : Set {H : Subgroup G // H < ⊤})).toFinset,
            topChainCard (H : Subgroup G) := by
        refine Finset.sum_bij
          (fun H hH ↦ (⟨H, (Finset.mem_filter.mp hH).2⟩ : {H : Subgroup G // H < ⊤}))
          (fun _ _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _))
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun H _ ↦ ⟨H.1, Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), H.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, topChainCard_eq_one_add_sum]
      omega
    have hpos := topChainCard_pos (G := G)
    have hcast : (∑ H ∈ UG, (if H < ⊤ then (topChainCard H : ℤ) else 0)) =
        ((∑ H ∈ UG, (if H < ⊤ then topChainCard H else 0) : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, hnat]
    omega
  have hsum_S : ∀ S : Finset ι,
      ∑ H ∈ UG, ((-1 : ℤ) ^ (S.card - 1) * (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then 1 else 0)) *
        (topChainCard H : ℤ) =
        (-1 : ℤ) ^ (S.card - 1) * (2 * (topChainCard (⨅ i ∈ S, M i : Subgroup G) : ℤ) - 1) := by
    intro S
    have hpull : ∑ H ∈ UG,
        ((-1 : ℤ) ^ (S.card - 1) * (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then 1 else 0)) *
        (topChainCard H : ℤ) =
        (-1 : ℤ) ^ (S.card - 1) *
          ∑ H ∈ UG, (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then (topChainCard H : ℤ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      split_ifs <;> ring
    rw [hpull]
    congr 1
    have hnat : ∑ H ∈ UG, (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then topChainCard H else 0) =
        2 * topChainCard (⨅ i ∈ S, M i : Subgroup G) - 1 := by
      rw [← Finset.sum_filter (fun H : Subgroup G ↦ H ≤ (⨅ i ∈ S, M i : Subgroup G))]
      exact sum_topChainCard_le (⨅ i ∈ S, M i : Subgroup G)
    have hpos := topChainCard_pos (G := (⨅ i ∈ S, M i : Subgroup G))
    have hcast : (∑ H ∈ UG,
        (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then (topChainCard H : ℤ) else 0)) =
        ((∑ H ∈ UG,
          (if H ≤ (⨅ i ∈ S, M i : Subgroup G) then topChainCard H else 0) : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, hnat]
    omega
  rw [hsum_lt] at hsum
  simp_rw [hsum_S] at hsum
  have halt_one : ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
      (-1 : ℤ) ^ (S.card - 1) = 1 := by
    have h := sum_powerset_nonempty_neg_one_pow (Finset.univ : Finset ι) Finset.univ_nonempty
    rw [Finset.powerset_univ] at h
    exact h
  have hdist : ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
      (-1 : ℤ) ^ (S.card - 1) * (2 * (topChainCard (⨅ i ∈ S, M i : Subgroup G) : ℤ) - 1) =
      2 * (∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : ℤ) ^ (S.card - 1) * (topChainCard (⨅ i ∈ S, M i : Subgroup G) : ℤ)) -
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        (-1 : ℤ) ^ (S.card - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [hdist, halt_one] at hsum
  omega

end InclusionExclusion

end Subgroup

end PaperLib
