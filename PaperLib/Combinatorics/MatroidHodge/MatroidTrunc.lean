module

public import PaperLib.Combinatorics.MatroidHodge.BergmanFan

import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Bergman Classes, Matroid Truncation, and Cap-Product Identity

Defines the canonical nef hyperplane class `Matroid.bergmanAlpha` and strictly convex ample class
`Matroid.bergmanEta` on the Bergman fan `Matroid.bergmanFan M`, constructs matroid truncation
`Matroid.truncateTo`, defines the truncation subfan pullback `Matroid.truncPull`, and proves the
truncation cap-product identity `deg_{Σ_M}(α_M · x) = deg_{Σ_{T(M)}}(i^*(x))` and
`deg_{Σ_M}(α_M^d) = 1`.

## Main declarations
- `Matroid.bergmanAlphaAt`, `Matroid.bergmanAlpha`, `Matroid.isNef_bergmanAlpha`.
- `Matroid.bergmanEta`, `Matroid.isAmple_bergmanEta`.
- `Matroid.truncateTo`, `Matroid.truncateTo_rk`, `Matroid.truncateTo_rank`,
  `Matroid.truncateTo_isFlat_iff`, `Matroid.truncateTo_delete`, `Matroid.truncateTo_contractElem`.
- `Matroid.truncPull`, `Matroid.balancedDeg_bergmanAlpha_mul_eq_trunc`,
  `Matroid.balancedDeg_bergmanAlpha_pow`.
-/

@[expose] public section

open BigOperators Finset

namespace Matroid

/-! ### 1. Canonical Nef Class `bergmanAlpha` and Ample Class `bergmanEta` -/

section CanonicalClasses

variable {α : Type} [Finite α] [DecidableEq α]

/-- Representative of the canonical Bergman hyperplane class `α_M` supported on flats containing
a fixed ground element `e`. -/
noncomputable def bergmanAlphaAt (M : Matroid α) [M.Loopless] (e : α) :
    (bergmanFan M).piece 1 :=
  ⟨∑ F : BergmanRay M, (if e ∈ F.val then (1 : ℝ) else 0) • (bergmanFan M).rayClass F,
    Submodule.sum_mem _ fun F _ ↦ (bergmanFan M).piece 1 |>.smul_mem _
      ((bergmanFan M).rayClass_mem_one F)⟩

lemma bergmanAlphaAt_val (M : Matroid α) [M.Loopless] (e : α) :
    (bergmanAlphaAt M e : (bergmanFan M).ChowRing) =
      ∑ F : BergmanRay M, (if e ∈ F.val then (1 : ℝ) else 0) • (bergmanFan M).rayClass F :=
  rfl

/-- `bergmanAlphaAt M e` is independent of the choice of `e ∈ M.E`. -/
theorem bergmanAlphaAt_eq (M : Matroid α) [M.Loopless]
    {e₁ e₂ : α} (h₁ : e₁ ∈ M.E) (h₂ : e₂ ∈ M.E) :
    bergmanAlphaAt M e₁ = bergmanAlphaAt M e₂ := by
  apply Subtype.ext
  let c : α → ℝ := fun i ↦ (if i = e₁ then 1 else 0) - (if i = e₂ then 1 else 0)
  have hf_mem : (fun F : BergmanRay M ↦ ∑ i ∈ F.val, c i) ∈ (bergmanFan M).linForms :=
    ⟨c, by simp [c, mem_groundFinset.mpr h₁, mem_groundFinset.mpr h₂], fun _ ↦ rfl⟩
  have hsum0 := (bergmanFan M).sum_smul_rayClass_eq_zero hf_mem
  have hdiff : (bergmanAlphaAt M e₁ : (bergmanFan M).ChowRing) -
      (bergmanAlphaAt M e₂ : (bergmanFan M).ChowRing) = 0 := by
    rw [bergmanAlphaAt_val, bergmanAlphaAt_val, ← Finset.sum_sub_distrib, ← hsum0]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', sub_smul]
  exact sub_eq_zero.mp hdiff

/-- The canonical Bergman hyperplane class `α_M ∈ A^1(Σ_M)`. -/
noncomputable def bergmanAlpha (M : Matroid α) [M.Loopless] [M.Nonempty] :
    (bergmanFan M).piece 1 :=
  bergmanAlphaAt M M.ground_nonempty.choose

lemma bergmanAlpha_eq_at (M : Matroid α) [M.Loopless] [M.Nonempty]
    {e : α} (he : e ∈ M.E) :
    bergmanAlpha M = bergmanAlphaAt M e :=
  bergmanAlphaAt_eq M M.ground_nonempty.choose_spec he

/-- The canonical hyperplane class `bergmanAlpha M` is nef on `bergmanFan M`. -/
theorem isNef_bergmanAlpha (M : Matroid α) [M.Loopless] [M.Nonempty] :
    (bergmanFan M).IsNef (bergmanAlpha M) := by
  intro τ hτ
  rw [mem_bergmanFan_cones_iff] at hτ
  by_cases hne : τ.Nonempty
  · obtain ⟨Fmax, hFmax, hmax⟩ := exists_max_of_isFlatChain hτ hne
    obtain ⟨e, heE, heF⟩ := Finset.exists_of_ssubset Fmax.val_ssubset_groundFinset
    refine ⟨fun F ↦ if e ∈ F.val then 1 else 0, ?_, ?_, ?_⟩
    · rw [bergmanAlpha_eq_at M (mem_groundFinset.mp heE), bergmanAlphaAt_val]
    · intro F hF
      have heF' : e ∉ F.val := fun h ↦ heF (hmax F hF h)
      simp [heF']
    · intro F _ _
      dsimp only; split_ifs <;> norm_num
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨e, he⟩ := M.ground_nonempty
    refine ⟨fun F ↦ if e ∈ F.val then 1 else 0, ?_, ?_, ?_⟩
    · rw [bergmanAlpha_eq_at M he, bergmanAlphaAt_val]
    · intro F hF; exact absurd hF (Finset.notMem_empty F)
    · intro F _ _
      dsimp only; split_ifs <;> norm_num

/-- The canonical strictly convex (ample) divisor class `η_M = ∑_F |F| (|E| - |F|) x_F`
on the Bergman fan `bergmanFan M`. -/
noncomputable def bergmanEta (M : Matroid α) [M.Loopless] :
    (bergmanFan M).piece 1 :=
  ⟨∑ F : BergmanRay M,
      ((F.val.card : ℝ) * (((groundFinset M).card : ℝ) - (F.val.card : ℝ))) •
        (bergmanFan M).rayClass F,
    Submodule.sum_mem _ fun F _ ↦ (bergmanFan M).piece 1 |>.smul_mem _
      ((bergmanFan M).rayClass_mem_one F)⟩

lemma bergmanEta_val (M : Matroid α) [M.Loopless] :
    (bergmanEta M : (bergmanFan M).ChowRing) =
      ∑ F : BergmanRay M,
        ((F.val.card : ℝ) * (((groundFinset M).card : ℝ) - (F.val.card : ℝ))) •
          (bergmanFan M).rayClass F :=
  rfl

/-- `bergmanEta M` is strictly convex (`IsAmple`) on `bergmanFan M`. -/
theorem isAmple_bergmanEta (M : Matroid α) [M.Loopless] :
    (bergmanFan M).IsAmple (bergmanEta M) := by
  classical
  intro τ hτ
  rw [mem_bergmanFan_cones_iff] at hτ
  let n : ℝ := ((groundFinset M).card : ℝ)
  let S : Finset (Finset α) := insert ∅ (insert (groundFinset M) (τ.image BergmanRay.val))
  have hS_chain : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A := by
    intro A hA B hB
    simp only [S, Finset.mem_insert, Finset.mem_image] at hA hB
    rcases hA with rfl | rfl | ⟨F, hF, rfl⟩
    · exact Or.inl (Finset.empty_subset _)
    · rcases hB with rfl | rfl | ⟨G, _, rfl⟩
      · exact Or.inr (Finset.empty_subset _)
      · exact Or.inl Subset.rfl
      · exact Or.inr G.val_subset_groundFinset
    · rcases hB with rfl | rfl | ⟨G, hG, rfl⟩
      · exact Or.inr (Finset.empty_subset _)
      · exact Or.inl F.val_subset_groundFinset
      · exact hτ F hF G hG
  have hS_sub_of_card : ∀ A ∈ S, ∀ B ∈ S, A.card ≤ B.card → A ⊆ B := fun A hA B hB hle ↦ by
    rcases hS_chain A hA B hB with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h hle).symm.subset
  have hex_lo : ∀ i ∈ groundFinset M,
      ∃ A ∈ S, i ∉ A ∧ ∀ X ∈ S, i ∉ X → X ⊆ A := fun i _ ↦ by
    let Snot := S.filter fun X ↦ i ∉ X
    have hne : Snot.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp [S], Finset.notMem_empty i⟩⟩
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image Snot Finset.card hne
    obtain ⟨hAS, hiA⟩ := Finset.mem_filter.mp hA
    exact ⟨A, hAS, hiA, fun X hXS hiX ↦
      hS_sub_of_card X hXS A hAS (hmax X (Finset.mem_filter.mpr ⟨hXS, hiX⟩))⟩
  have hex_hi : ∀ i ∈ groundFinset M,
      ∃ B ∈ S, i ∈ B ∧ ∀ X ∈ S, i ∈ X → B ⊆ X := fun i hi ↦ by
    let Shas := S.filter fun X ↦ i ∈ X
    have hne : Shas.Nonempty := ⟨groundFinset M, Finset.mem_filter.mpr ⟨by simp [S], hi⟩⟩
    obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image Shas Finset.card hne
    obtain ⟨hBS, hiB⟩ := Finset.mem_filter.mp hB
    exact ⟨B, hBS, hiB, fun X hXS hiX ↦
      hS_sub_of_card B hBS X hXS (hmin X (Finset.mem_filter.mpr ⟨hXS, hiX⟩))⟩
  let lo : α → Finset α := fun i ↦ if hi : i ∈ groundFinset M then (hex_lo i hi).choose else ∅
  let hiF : α → Finset α := fun i ↦ if hi : i ∈ groundFinset M then (hex_hi i hi).choose else ∅
  have hlo_spec : ∀ {i} (hi : i ∈ groundFinset M),
      lo i ∈ S ∧ i ∉ lo i ∧ ∀ X ∈ S, i ∉ X → X ⊆ lo i := fun {i} hi ↦ by
    simpa only [lo, hi, ↓reduceDIte] using (hex_lo i hi).choose_spec
  have hhi_spec : ∀ {i} (hi : i ∈ groundFinset M),
      hiF i ∈ S ∧ i ∈ hiF i ∧ ∀ X ∈ S, i ∈ X → hiF i ⊆ X := fun {i} hi ↦ by
    simpa only [hiF, hi, ↓reduceDIte] using (hex_hi i hi).choose_spec
  let c : α → ℝ := fun i ↦ n - ((lo i).card : ℝ) - ((hiF i).card : ℝ)
  have htel : ∀ A ∈ S, ∑ i ∈ A, c i = (A.card : ℝ) * (n - (A.card : ℝ)) := by
    suffices h : ∀ k (A : Finset α), A ∈ S → A.card = k →
        ∑ i ∈ A, c i = (A.card : ℝ) * (n - (A.card : ℝ)) from
      fun A hA ↦ h A.card A hA rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A hAS hAcard
      by_cases hA0 : A = ∅
      · subst hA0; simp
      · let Slt := S.filter fun X ↦ X.card < A.card
        have hne : Slt.Nonempty := ⟨∅, Finset.mem_filter.mpr
          ⟨by simp [S], Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)⟩⟩
        obtain ⟨P, hP, hPmax⟩ := Finset.exists_max_image Slt Finset.card hne
        obtain ⟨hPS, hPlt⟩ := Finset.mem_filter.mp hP
        have hPA : P ⊆ A := hS_sub_of_card P hPS A hAS hPlt.le
        have hAsubE : A ⊆ groundFinset M := by
          simp only [S, Finset.mem_insert, Finset.mem_image] at hAS
          rcases hAS with rfl | rfl | ⟨F, _, rfl⟩
          · exact Finset.empty_subset _
          · exact Subset.rfl
          · exact F.val_subset_groundFinset
        have hci : ∀ i ∈ A \ P, c i = n - (P.card : ℝ) - (A.card : ℝ) := fun i hi ↦ by
          obtain ⟨hiA, hiP⟩ := Finset.mem_sdiff.mp hi
          have hiE : i ∈ groundFinset M := hAsubE hiA
          obtain ⟨hloS, hilo, hlomax⟩ := hlo_spec hiE
          obtain ⟨hhiS, hihi, hhimin⟩ := hhi_spec hiE
          have hlo_eq : lo i = P := by
            refine Finset.Subset.antisymm ?_ (hlomax P hPS hiP)
            have hlo_sub_A : lo i ⊆ A := by
              rcases hS_chain (lo i) hloS A hAS with h | h
              · exact h
              · exact absurd (h hiA) hilo
            have hlo_lt : (lo i).card < A.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hlo_sub_A, fun hEq ↦ hilo (hEq ▸ hiA)⟩)
            exact hS_sub_of_card (lo i) hloS P hPS
              (hPmax (lo i) (Finset.mem_filter.mpr ⟨hloS, hlo_lt⟩))
          have hhi_eq : hiF i = A := by
            refine Finset.Subset.antisymm (hhimin A hAS hiA) ?_
            rcases hS_chain A hAS (hiF i) hhiS with h | h
            · exact h
            · by_contra hnot
              have hlt : (hiF i).card < A.card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨h, fun hEq ↦ hnot hEq.symm.subset⟩)
              have hsubP : hiF i ⊆ P := hS_sub_of_card (hiF i) hhiS P hPS
                (hPmax (hiF i) (Finset.mem_filter.mpr ⟨hhiS, hlt⟩))
              exact hiP (hsubP hihi)
          simp only [c, hlo_eq, hhi_eq]
        rw [← Finset.sum_sdiff hPA, ih P.card (by omega) P hPS rfl,
          Finset.sum_congr rfl hci, Finset.sum_const, nsmul_eq_mul,
          Finset.card_sdiff_of_subset hPA, Nat.cast_sub (Finset.card_le_card hPA)]
        ring
  have hc_sum : ∑ i ∈ groundFinset M, c i = 0 := by
    have hE := htel (groundFinset M) (by simp [S])
    simpa [n] using hE
  have hf_mem : (fun F : BergmanRay M ↦ ∑ i ∈ F.val, c i) ∈ (bergmanFan M).linForms :=
    ⟨c, hc_sum, fun _ ↦ rfl⟩
  let d : BergmanRay M → ℝ := fun F ↦
    (F.val.card : ℝ) * (n - (F.val.card : ℝ)) - ∑ i ∈ F.val, c i
  refine ⟨d, ?_, ?_, ?_⟩
  · have hsum0 := (bergmanFan M).sum_smul_rayClass_eq_zero hf_mem
    rw [bergmanEta_val, ← sub_zero (∑ F : BergmanRay M, _), ← hsum0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun F _ ↦ (sub_smul _ _ _).symm
  · intro F hF
    have hFS : F.val ∈ S := by
      simp only [S, Finset.mem_insert, Finset.mem_image]
      exact Or.inr (Or.inr ⟨F, hF, rfl⟩)
    simp only [d, htel F.val hFS, sub_self]
  · intro W hWnot hWins
    rw [mem_bergmanFan_cones_iff] at hWins
    have hW_not_S : W.val ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_image]
      rintro (h0 | hE | ⟨F, hF, hEq⟩)
      · exact W.nonempty.ne_empty h0
      · exact W.val_ssubset_groundFinset.2 hE.symm.subset
      · exact hWnot (BergmanRay.ext hEq.symm ▸ hF)
    have hW_cmp : ∀ X ∈ S, X ⊆ W.val ∨ W.val ⊆ X := fun X hX ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_image] at hX
      rcases hX with rfl | rfl | ⟨F, hF, rfl⟩
      · exact Or.inl (Finset.empty_subset _)
      · exact Or.inr W.val_subset_groundFinset
      · exact hWins F (Finset.mem_insert_of_mem hF) W (Finset.mem_insert_self W τ)
    let Ssub := S.filter fun X ↦ X ⊆ W.val
    let Ssup := S.filter fun X ↦ W.val ⊆ X
    have hsub_ne : Ssub.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨by simp [S], Finset.empty_subset _⟩⟩
    have hsup_ne : Ssup.Nonempty :=
      ⟨groundFinset M, Finset.mem_filter.mpr ⟨by simp [S], W.val_subset_groundFinset⟩⟩
    obtain ⟨A, hA, hAmax⟩ := Finset.exists_max_image Ssub Finset.card hsub_ne
    obtain ⟨B, hB, hBmin⟩ := Finset.exists_min_image Ssup Finset.card hsup_ne
    obtain ⟨hAS, hAW⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBS, hWB⟩ := Finset.mem_filter.mp hB
    have hAW_lt : A.card < W.val.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hAW, fun hEq ↦ hW_not_S (hEq ▸ hAS)⟩)
    have hWB_lt : W.val.card < B.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hWB, fun hEq ↦ hW_not_S (hEq.symm ▸ hBS)⟩)
    have hci : ∀ i ∈ W.val \ A, c i = n - (A.card : ℝ) - (B.card : ℝ) := fun i hi ↦ by
      obtain ⟨hiW, hiA⟩ := Finset.mem_sdiff.mp hi
      have hiE : i ∈ groundFinset M := W.val_subset_groundFinset hiW
      obtain ⟨hloS, hilo, hlomax⟩ := hlo_spec hiE
      obtain ⟨hhiS, hihi, hhimin⟩ := hhi_spec hiE
      have hlo_eq : lo i = A := by
        refine Finset.Subset.antisymm ?_ (hlomax A hAS hiA)
        have hlo_sub_W : lo i ⊆ W.val := (hW_cmp (lo i) hloS).resolve_right fun h ↦ hilo (h hiW)
        exact hS_sub_of_card (lo i) hloS A hAS
          (hAmax (lo i) (Finset.mem_filter.mpr ⟨hloS, hlo_sub_W⟩))
      have hhi_eq : hiF i = B := by
        refine Finset.Subset.antisymm (hhimin B hBS (hWB hiW)) ?_
        have hW_sub_hi : W.val ⊆ hiF i := by
          rcases hW_cmp (hiF i) hhiS with h | h
          · have hsubA : hiF i ⊆ A := hS_sub_of_card (hiF i) hhiS A hAS
              (hAmax (hiF i) (Finset.mem_filter.mpr ⟨hhiS, h⟩))
            exact absurd (hsubA hihi) hiA
          · exact h
        exact hS_sub_of_card B hBS (hiF i) hhiS
          (hBmin (hiF i) (Finset.mem_filter.mpr ⟨hhiS, hW_sub_hi⟩))
      simp only [c, hlo_eq, hhi_eq]
    have hsumW : ∑ i ∈ W.val, c i = (A.card : ℝ) * (n - (A.card : ℝ)) +
        ((W.val.card : ℝ) - (A.card : ℝ)) * (n - (A.card : ℝ) - (B.card : ℝ)) := by
      rw [← Finset.sum_sdiff hAW, htel A hAS, Finset.sum_congr rfl hci, Finset.sum_const,
        nsmul_eq_mul, Finset.card_sdiff_of_subset hAW, Nat.cast_sub (Finset.card_le_card hAW)]
      ring
    have hd_eq : d W = ((W.val.card : ℝ) - (A.card : ℝ)) * ((B.card : ℝ) - (W.val.card : ℝ)) := by
      simp only [d, hsumW]; ring
    rw [hd_eq]
    have h1 : (0 : ℝ) < (W.val.card : ℝ) - (A.card : ℝ) := by
      have : (A.card : ℝ) < (W.val.card : ℝ) := Nat.cast_lt.mpr hAW_lt; linarith
    have h2 : (0 : ℝ) < (B.card : ℝ) - (W.val.card : ℝ) := by
      have : (W.val.card : ℝ) < (B.card : ℝ) := Nat.cast_lt.mpr hWB_lt; linarith
    exact mul_pos h1 h2

end CanonicalClasses

/-! ### 2. Matroid Truncation `truncateTo` -/

section Truncation

variable {α : Type} [Finite α]

/-- Truncation of a finite matroid `M` to rank at most `k`: independent sets are the independent
sets of `M` of cardinality at most `k`. -/
noncomputable def truncateTo (M : Matroid α) (k : ℕ) : Matroid α :=
  (IndepMatroid.ofFinite M.ground_finite (fun I ↦ M.Indep I ∧ I.ncard ≤ k)
    ⟨M.empty_indep, by simp⟩
    (fun I J hJ hIJ ↦ ⟨hJ.1.subset hIJ,
      (Set.ncard_le_ncard hIJ (M.ground_finite.subset hJ.1.subset_ground)).trans hJ.2⟩)
    (fun I J hI hJ hlt ↦ by
      have hIfin : I.Finite := M.ground_finite.subset hI.1.subset_ground
      have hJfin : J.Finite := M.ground_finite.subset hJ.1.subset_ground
      have henc : I.encard < J.encard := by
        rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq]
        exact Nat.cast_lt.mpr hlt
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ := hI.1.exists_insert_of_encard_lt hJ.1 henc
      refine ⟨e, heJ, heI, hins, ?_⟩
      rw [Set.ncard_insert_of_notMem heI hIfin]
      omega)
    (fun _ hI ↦ hI.1.subset_ground)).matroid

@[simp] lemma truncateTo_E (M : Matroid α) (k : ℕ) :
    (M.truncateTo k).E = M.E := rfl

@[simp] lemma truncateTo_indep_iff (M : Matroid α) (k : ℕ) {I : Set α} :
    (M.truncateTo k).Indep I ↔ M.Indep I ∧ I.ncard ≤ k := Iff.rfl

lemma truncateTo_nonempty (M : Matroid α) [M.Nonempty] (k : ℕ) :
    (M.truncateTo k).Nonempty :=
  ⟨by rw [truncateTo_E]; exact M.ground_nonempty⟩

lemma truncateTo_loopless (M : Matroid α) [M.Loopless] {k : ℕ} (hk : 1 ≤ k) :
    (M.truncateTo k).Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro e he
  rw [truncateTo_E] at he
  rw [← indep_singleton, truncateTo_indep_iff, indep_singleton, Set.ncard_singleton]
  exact ⟨(loopless_iff_forall_isNonloop.mp ‹M.Loopless›) e he, hk⟩

theorem truncateTo_rk (M : Matroid α) (k : ℕ) (X : Set α) :
    (M.truncateTo k).rk X = min (M.rk X) k := by
  apply le_antisymm
  · obtain ⟨I, hI⟩ := (M.truncateTo k).exists_isBasis' X
    have hIrk : (M.truncateTo k).rk X = I.ncard := hI.rk_eq_ncard
    rw [hIrk]
    have hIind : M.Indep I ∧ I.ncard ≤ k := (truncateTo_indep_iff M k).mp hI.indep
    refine le_min ?_ hIind.2
    rw [← hIind.1.rk_eq_ncard]
    exact M.rk_mono hI.subset
  · obtain ⟨J, hJ⟩ := M.exists_isBasis' X
    have hJrk : M.rk X = J.ncard := hJ.rk_eq_ncard
    have hJfin : J.Finite := M.ground_finite.subset hJ.indep.subset_ground
    have hle : min (M.rk X) k ≤ hJfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← hJrk]
      exact min_le_left _ _
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
    have hs_subJ : (s : Set α) ⊆ J := by
      intro x hx; exact (Set.Finite.mem_toFinset hJfin).mp (hs_sub hx)
    have hs_ind : (M.truncateTo k).Indep (s : Set α) :=
      (truncateTo_indep_iff M k).mpr ⟨hJ.indep.subset hs_subJ, by
        rw [Set.ncard_coe_finset, hs_card]; exact min_le_right _ _⟩
    have h1 : (M.truncateTo k).rk (s : Set α) = min (M.rk X) k := by
      rw [hs_ind.rk_eq_ncard, Set.ncard_coe_finset, hs_card]
    rw [← h1]
    exact (M.truncateTo k).rk_mono (hs_subJ.trans hJ.subset)

theorem truncateTo_rank (M : Matroid α) (k : ℕ) :
    (M.truncateTo k).rank = min M.rank k := by
  rw [← rk_ground (M.truncateTo k), truncateTo_E, truncateTo_rk, rk_ground]

theorem truncateTo_isFlat_iff (M : Matroid α) (k : ℕ) {F : Set α} :
    (M.truncateTo k).IsFlat F ↔ F = M.E ∨ (M.IsFlat F ∧ M.rk F < k) := by
  constructor
  · intro hF
    have hFE : F ⊆ M.E := hF.subset_ground
    by_cases hEq : F = M.E
    · exact Or.inl hEq
    · right
      obtain ⟨e₀, he₀E, he₀F⟩ := Set.exists_of_ssubset ⟨hFE, fun h ↦ hEq (hFE.antisymm h)⟩
      have hlt₀ : (M.truncateTo k).rk F < (M.truncateTo k).rk (insert e₀ F) :=
        rk_lt_rk_of_isFlat_ssubset hF (Set.insert_subset he₀E hFE) (Set.ssubset_insert he₀F)
      rw [truncateTo_rk, truncateTo_rk] at hlt₀
      have hFk : M.rk F < k := by omega
      refine ⟨?_, hFk⟩
      rw [isFlat_iff_closure_eq]
      refine Set.Subset.antisymm ?_ (M.subset_closure F hFE)
      intro x hx
      by_contra hxF
      have hxE : x ∈ M.E := M.closure_subset_ground F hx
      have hlt := rk_lt_rk_of_isFlat_ssubset hF (Set.insert_subset hxE hFE) (Set.ssubset_insert hxF)
      rw [truncateTo_rk, truncateTo_rk] at hlt
      have hreq := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) hxE).mp hx
      rw [hreq] at hlt
      exact lt_irrefl _ hlt
  · rintro (rfl | ⟨hF, hFk⟩)
    · simpa [truncateTo_E] using (M.truncateTo k).ground_isFlat
    · rw [isFlat_iff_closure_eq]
      refine Set.Subset.antisymm ?_ ((M.truncateTo k).subset_closure F hF.subset_ground)
      intro x hx
      by_contra hxF
      have hxE : x ∈ M.E := (M.truncateTo k).closure_subset_ground F hx
      have hreq := ((M.truncateTo k).mem_closure_iff_rk_insert_eq
        ((M.truncateTo k).isRkFinite_set F) hxE).mp hx
      rw [truncateTo_rk, truncateTo_rk, rk_insert_eq_add_one_of_isFlat hF hxE hxF] at hreq
      omega

theorem truncateTo_eq_self (M : Matroid α) {k : ℕ} (hk : M.rank ≤ k) :
    M.truncateTo k = M := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [truncateTo_indep_iff, and_iff_left_iff_imp]
  intro hI
  rw [← hI.rk_eq_ncard]
  exact (M.rk_le_rank I).trans hk

theorem truncateTo_truncateTo (M : Matroid α) (k₁ k₂ : ℕ) :
    (M.truncateTo k₁).truncateTo k₂ = M.truncateTo (min k₁ k₂) := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  simp only [truncateTo_indep_iff, le_min_iff, and_assoc]

theorem truncateTo_delete (M : Matroid α) (k : ℕ) (D : Set α) :
    (M.truncateTo k) ＼ D = (M ＼ D).truncateTo k := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  simp only [delete_indep_iff, truncateTo_indep_iff]
  tauto

theorem truncateTo_contractElem (M : Matroid α) {e : α} (he : M.IsNonloop e)
    {k : ℕ} (hk : 1 ≤ k) :
    (M.truncateTo k) ／ {e} = (M ／ {e}).truncateTo (k - 1) := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  have heT : (M.truncateTo k).Indep {e} :=
    (truncateTo_indep_iff M k).mpr ⟨he.indep, by simpa using hk⟩
  rw [heT.contract_indep_iff, truncateTo_indep_iff, truncateTo_indep_iff,
    he.indep.contract_indep_iff]
  constructor
  · rintro ⟨hdj, hI, hcard⟩
    have hIfin : I.Finite := M.ground_finite.subset (Set.subset_union_left.trans hI.subset_ground)
    have heI : e ∉ I := by simpa using hdj
    rw [Set.union_singleton, Set.ncard_insert_of_notMem heI hIfin] at hcard
    exact ⟨⟨hdj, hI⟩, by omega⟩
  · rintro ⟨⟨hdj, hI⟩, hcard⟩
    have hIfin : I.Finite := M.ground_finite.subset (Set.subset_union_left.trans hI.subset_ground)
    have heI : e ∉ I := by simpa using hdj
    refine ⟨hdj, hI, ?_⟩
    rw [Set.union_singleton, Set.ncard_insert_of_notMem heI hIfin]
    omega

end Truncation

/-! ### 3. Truncation Pullback and Cap-Product Identity -/

section TruncationCapProduct

variable {α : Type} [Finite α] [DecidableEq α]

/-- Subfan pullback `i^* : A^*(Σ_M) →ₐ[ℝ] A^*(Σ_{T(M)})` sending rays of rank `< M.rank - 1`
to themselves and coatoms (hyperplanes) of `M` to `0`. -/
noncomputable def truncPull (M : Matroid α) [M.Loopless] [M.Nonempty] (hr : 2 ≤ M.rank) :
    let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
    (bergmanFan M).ChowRing →ₐ[ℝ] (bergmanFan (M.truncateTo (M.rank - 1))).ChowRing :=
  let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
  let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
  let T := M.truncateTo (M.rank - 1)
  let φ : BergmanRay M → (bergmanFan T).ChowRing := fun F ↦
    if h : M.rk (F.val : Set α) < M.rank - 1 then
      (bergmanFan T).rayClass ⟨F.val, (truncateTo_isFlat_iff M _).mpr (Or.inr ⟨F.isFlat, h⟩),
        F.nonempty, by simpa [T, truncateTo_E] using F.ssubset_ground⟩
    else 0
  (bergmanFan M).liftChowHom φ
    (fun τ hτ ↦ by
      by_cases hall : ∀ F ∈ τ, M.rk (F.val : Set α) < M.rank - 1
      · let τT : Finset (BergmanRay T) :=
          τ.attach.image fun F ↦ ⟨F.1.val,
            (truncateTo_isFlat_iff M _).mpr (Or.inr ⟨F.1.isFlat, hall F.1 F.2⟩),
            F.1.nonempty, by simpa [T, truncateTo_E] using F.1.ssubset_ground⟩
        have hnotT : τT ∉ (bergmanFan T).cones := by
          rw [mem_bergmanFan_cones_iff]
          intro hch
          apply hτ
          rw [mem_bergmanFan_cones_iff]
          intro A hA B hB
          let AT : BergmanRay T := ⟨A.val,
            (truncateTo_isFlat_iff M _).mpr (Or.inr ⟨A.isFlat, hall A hA⟩),
            A.nonempty, by simpa [T, truncateTo_E] using A.ssubset_ground⟩
          let BT : BergmanRay T := ⟨B.val,
            (truncateTo_isFlat_iff M _).mpr (Or.inr ⟨B.isFlat, hall B hB⟩),
            B.nonempty, by simpa [T, truncateTo_E] using B.ssubset_ground⟩
          exact hch AT (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩)
            BT (Finset.mem_image.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, rfl⟩)
        have hprod : (∏ F ∈ τ, φ F) = (bergmanFan T).coneMonomial τT := by
          rw [SimplicialFan.coneMonomial_def, Finset.prod_image]
          · rw [← Finset.prod_attach τ φ]
            refine Finset.prod_congr rfl fun F _ ↦ ?_
            simp only [φ, hall F.1 F.2, ↓reduceDIte]
          · intro x _ y _ hEq
            exact Subtype.ext (BergmanRay.ext (congrArg (BergmanRay.val (M := T)) hEq))
        exact hprod.trans ((bergmanFan T).coneMonomial_eq_zero_of_notMem hnotT)
      · push Not at hall
        obtain ⟨F, hF, hge⟩ := hall
        exact Finset.prod_eq_zero hF (by
          simp [φ, show ¬(M.rk (F.val : Set α) < M.rank - 1) by omega]))
    (fun f hf ↦ by
      obtain ⟨c, hc_sum, hfc⟩ := (mem_bergmanFan_linForms_iff M).mp hf
      have hgE : groundFinset T = groundFinset M := by
        ext x; simp only [mem_groundFinset, T, truncateTo_E]
      have hfT : (fun G : BergmanRay T ↦ ∑ i ∈ G.val, c i) ∈ (bergmanFan T).linForms :=
        ⟨c, by rw [hgE]; exact hc_sum, fun _ ↦ rfl⟩
      have hsum0 := (bergmanFan T).sum_smul_rayClass_eq_zero hfT
      rw [← hsum0]
      let S_lt := Finset.univ.filter fun F : BergmanRay M ↦ M.rk (F.val : Set α) < M.rank - 1
      have h1 : (∑ F : BergmanRay M, f F • φ F) = ∑ F ∈ S_lt, f F • φ F := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun F _ hF ↦ ?_
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hF
        simp [φ, hF]
      rw [h1]
      refine Finset.sum_bij
        (fun F hF ↦ ⟨F.val,
          (truncateTo_isFlat_iff M _).mpr
            (Or.inr ⟨F.isFlat, (Finset.mem_filter.mp hF).2⟩),
          F.nonempty, by simpa [T, truncateTo_E] using F.ssubset_ground⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ BergmanRay.ext (congrArg (BergmanRay.val (M := T)) h))
        (fun G _ ↦ by
          have hGflat : M.IsFlat (G.val : Set α) ∧ M.rk (G.val : Set α) < M.rank - 1 := by
            rcases (truncateTo_isFlat_iff M (M.rank - 1)).mp G.isFlat with hEq | hpair
            · exact absurd hEq G.ssubset_ground.ne
            · exact hpair
          let F : BergmanRay M := ⟨G.val, hGflat.1, G.nonempty,
            by simpa [T, truncateTo_E] using G.ssubset_ground⟩
          exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hGflat.2⟩, BergmanRay.ext rfl⟩)
        (fun F hF ↦ by
          have hlt := (Finset.mem_filter.mp hF).2
          simp only [φ, hlt, ↓reduceDIte, hfc F]))

lemma truncPull_rayClass_of_lt (M : Matroid α) [M.Loopless] [M.Nonempty] (hr : 2 ≤ M.rank)
    (F : BergmanRay M) (hF : M.rk (F.val : Set α) < M.rank - 1) :
    let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
    truncPull M hr ((bergmanFan M).rayClass F) =
      (bergmanFan (M.truncateTo (M.rank - 1))).rayClass
        ⟨F.val, (truncateTo_isFlat_iff M _).mpr (Or.inr ⟨F.isFlat, hF⟩),
          F.nonempty, by simpa [truncateTo_E] using F.ssubset_ground⟩ := by
  dsimp only
  unfold truncPull
  dsimp only
  rw [SimplicialFan.liftChowHom_rayClass]
  simp only [hF, ↓reduceDIte]

lemma truncPull_rayClass_of_not_lt (M : Matroid α) [M.Loopless] [M.Nonempty] (hr : 2 ≤ M.rank)
    (F : BergmanRay M) (hF : ¬ M.rk (F.val : Set α) < M.rank - 1) :
    let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
    truncPull M hr ((bergmanFan M).rayClass F) = 0 := by
  dsimp only
  unfold truncPull
  dsimp only
  rw [SimplicialFan.liftChowHom_rayClass]
  simp only [hF, ↓reduceDIte]

lemma truncPull_mem_piece (M : Matroid α) [M.Loopless] [M.Nonempty] (hr : 2 ≤ M.rank)
    {k : ℕ} {x : (bergmanFan M).ChowRing} (hx : x ∈ (bergmanFan M).piece k) :
    let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
    truncPull M hr x ∈ (bergmanFan (M.truncateTo (M.rank - 1))).piece k := by
  dsimp only
  unfold truncPull
  dsimp only
  let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
  let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
  refine (bergmanFan M).liftChowHom_mem_piece (bergmanFan (M.truncateTo (M.rank - 1)))
    _ _ _ (fun F ↦ ?_) hx
  split_ifs
  · exact (bergmanFan _).rayClass_mem_one _
  · exact ((bergmanFan _).piece 1).zero_mem

private lemma balancedDeg_bergmanAlpha_mul_coneMonomial (M : Matroid α) [M.Loopless] [M.Nonempty]
    (hr : 2 ≤ M.rank) (τ : Finset (BergmanRay M)) (hτ : τ ∈ (bergmanFan M).cones)
    (hcard : τ.card = (bergmanFan M).dim - 1) :
    let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
    have hτ_mem : (bergmanFan M).coneMonomial τ ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) :=
      hcard ▸ (bergmanFan M).coneMonomial_mem_piece τ
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨(bergmanAlpha M).1 * (bergmanFan M).coneMonomial τ, by
          have h := SetLike.GradedMul.mul_mem (bergmanAlpha M).2 hτ_mem
          rwa [Nat.add_sub_of_le (by rw [bergmanFan_dim]; omega)] at h⟩ =
      (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _)
        ⟨truncPull M hr ((bergmanFan M).coneMonomial τ), Eq.mp (congrArg
          (fun n ↦ truncPull M hr ((bergmanFan M).coneMonomial τ) ∈
            (bergmanFan (M.truncateTo (M.rank - 1))).piece n)
          (by rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank]; omega))
          (truncPull_mem_piece M hr hτ_mem)⟩ := by
  dsimp only
  let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
  let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
  have hdimT : (bergmanFan (M.truncateTo (M.rank - 1))).dim = (bergmanFan M).dim - 1 := by
    rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank]; omega
  have hτ_mem : (bergmanFan M).coneMonomial τ ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) :=
    hcard ▸ (bergmanFan M).coneMonomial_mem_piece τ
  have hLHS_mem : (bergmanAlpha M).1 * (bergmanFan M).coneMonomial τ ∈
      (bergmanFan M).piece (bergmanFan M).dim := by
    have h := SetLike.GradedMul.mul_mem (bergmanAlpha M).2 hτ_mem
    rwa [Nat.add_sub_of_le (by rw [bergmanFan_dim]; omega)] at h
  have hRHS_mem : truncPull M hr ((bergmanFan M).coneMonomial τ) ∈
      (bergmanFan (M.truncateTo (M.rank - 1))).piece
        (bergmanFan (M.truncateTo (M.rank - 1))).dim :=
    Eq.mp (congrArg
      (fun n ↦ truncPull M hr ((bergmanFan M).coneMonomial τ) ∈
        (bergmanFan (M.truncateTo (M.rank - 1))).piece n)
      hdimT.symm) (truncPull_mem_piece M hr hτ_mem)
  rw [mem_bergmanFan_cones_iff] at hτ
  by_cases hcoatom : ∃ H ∈ τ, ¬ M.rk (H.val : Set α) < M.rank - 1
  · obtain ⟨H, hHτ, hHge⟩ := hcoatom
    have hHrk : M.rk (H.val : Set α) = M.rank - 1 := by have := H.rk_lt_rank; omega
    have hR0 : truncPull M hr ((bergmanFan M).coneMonomial τ) = 0 := by
      rw [SimplicialFan.coneMonomial_def, map_prod]
      exact Finset.prod_eq_zero hHτ (truncPull_rayClass_of_not_lt M hr H hHge)
    obtain ⟨e, heE, heH⟩ := Finset.exists_of_ssubset H.val_ssubset_groundFinset
    have hL0 : (bergmanAlpha M).1 * (bergmanFan M).coneMonomial τ = 0 := by
      rw [bergmanAlpha_eq_at M (mem_groundFinset.mp heE), bergmanAlphaAt_val, Finset.sum_mul]
      refine Finset.sum_eq_zero fun F _ ↦ ?_
      by_cases heF : e ∈ F.val
      · simp only [heF, ↓reduceIte, one_smul]
        have hnot2 : ({F, H} : Finset (BergmanRay M)) ∉ (bergmanFan M).cones := by
          rw [mem_bergmanFan_cones_iff]
          intro hch
          rcases hch F (by simp) H (by simp) with hFH | hHF
          · exact heH (hFH heF)
          · have hss : (H.val : Set α) ⊂ (F.val : Set α) :=
              ⟨Finset.coe_subset.mpr hHF, fun h ↦ heH (Finset.coe_subset.mp h heF)⟩
            have hlt := rk_lt_rk_of_isFlat_ssubset H.isFlat F.subset_ground hss
            have := F.rk_lt_rank
            omega
        have hFH0 : (bergmanFan M).rayClass F * (bergmanFan M).rayClass H = 0 := by
          have hne : F ≠ H := fun h ↦ heH (h ▸ heF)
          have := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot2
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_pair hne] at this
        rw [SimplicialFan.coneMonomial_def, ← Finset.mul_prod_erase _ _ hHτ, ← mul_assoc,
          hFH0, zero_mul]
      · simp [heF]
    have hLHS : (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨(bergmanAlpha M).1 * (bergmanFan M).coneMonomial τ, hLHS_mem⟩ = 0 := by
      trans (bergmanFan M).balancedDeg (isBalanced_bergmanFan M) 0
      · congr 1; exact Subtype.ext hL0
      · exact map_zero _
    have hRHS : (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _)
        ⟨truncPull M hr ((bergmanFan M).coneMonomial τ), hRHS_mem⟩ = 0 := by
      trans (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _) 0
      · congr 1; exact Subtype.ext hR0
      · exact map_zero _
    rw [hLHS, hRHS]
  · push Not at hcoatom
    let liftRay : {F : BergmanRay M // F ∈ τ} → BergmanRay (M.truncateTo (M.rank - 1)) :=
      fun F ↦ ⟨F.1.val,
        (truncateTo_isFlat_iff M (M.rank - 1)).mpr (Or.inr ⟨F.1.isFlat, hcoatom F.1 F.2⟩),
        F.1.nonempty, by rw [truncateTo_E]; exact F.1.ssubset_ground⟩
    have hlift_inj : Set.InjOn liftRay (τ.attach : Set {F : BergmanRay M // F ∈ τ}) :=
      fun x _ y _ h ↦ Subtype.ext (BergmanRay.ext
        (congrArg (BergmanRay.val (M := M.truncateTo (M.rank - 1))) h))
    let τT : Finset (BergmanRay (M.truncateTo (M.rank - 1))) := τ.attach.image liftRay
    have hτT_cones : τT ∈ (bergmanFan (M.truncateTo (M.rank - 1))).cones := by
      rw [mem_bergmanFan_cones_iff]
      intro A hA B hB
      obtain ⟨⟨F₁, hF₁⟩, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨⟨F₂, hF₂⟩, _, rfl⟩ := Finset.mem_image.mp hB
      exact hτ F₁ hF₁ F₂ hF₂
    have hτT_card : τT.card = (bergmanFan (M.truncateTo (M.rank - 1))).dim := by
      rw [Finset.card_image_of_injOn hlift_inj, Finset.card_attach, hcard, hdimT]
    have hR1 : truncPull M hr ((bergmanFan M).coneMonomial τ) =
        (bergmanFan (M.truncateTo (M.rank - 1))).coneMonomial τT := by
      rw [SimplicialFan.coneMonomial_def, map_prod, SimplicialFan.coneMonomial_def,
        Finset.prod_image hlift_inj, ← Finset.prod_attach τ]
      refine Finset.prod_congr rfl fun F _ ↦ truncPull_rayClass_of_lt M hr F.1 (hcoatom F.1 F.2)
    have hRHS : (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _)
        ⟨truncPull M hr ((bergmanFan M).coneMonomial τ), hRHS_mem⟩ = 1 := by
      trans (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _)
          ⟨(bergmanFan (M.truncateTo (M.rank - 1))).coneMonomial τT,
            hτT_card ▸ (bergmanFan (M.truncateTo (M.rank - 1))).coneMonomial_mem_piece τT⟩
      · congr 1; exact Subtype.ext hR1
      · exact (bergmanFan _).balancedDeg_coneMonomial (isBalanced_bergmanFan _) hτT_cones hτT_card
    have hexG : ∃ G : Finset α, M.IsFlat (G : Set α) ∧ M.rk (G : Set α) = M.rank - 2 ∧
        (∀ F ∈ τ, F.val ⊆ G) ∧ (G = ∅ ∨ ∃ F ∈ τ, F.val = G) := by
      by_cases hne : τ.Nonempty
      · obtain ⟨Fmax, hFmax, hmax⟩ := exists_max_of_isFlatChain hτ hne
        have hinj : Set.InjOn (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) τ :=
          fun A hA B hB hEq ↦ isFlatChain_eq_of_rk_eq hτ hA hB hEq
        have hsub : τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) ⊆
            Finset.Ico 1 (M.rank - 1) := by
          intro k hk
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_Ico.mpr ⟨F.rk_pos, hcoatom F hF⟩
        have hcardEq : (τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α))).card =
            (Finset.Ico 1 (M.rank - 1)).card := by
          rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, hcard, bergmanFan_dim]
        have himgEq := Finset.eq_of_subset_of_card_le hsub hcardEq.ge
        have hmem_top : M.rank - 2 ∈ τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) := by
          rw [himgEq, Finset.mem_Ico]
          have hpos := Fmax.rk_pos
          have hlt := hcoatom Fmax hFmax
          omega
        obtain ⟨Ftop, hFtop, hFtop_rk⟩ := Finset.mem_image.mp hmem_top
        have hle1 : M.rk (Ftop.val : Set α) ≤ M.rk (Fmax.val : Set α) :=
          M.rk_mono (Finset.coe_subset.mpr (hmax Ftop hFtop))
        have hlt2 := hcoatom Fmax hFmax
        exact ⟨Fmax.val, Fmax.isFlat, by omega, hmax, Or.inr ⟨Fmax, hFmax, rfl⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp only [Finset.card_empty, bergmanFan_dim] at hcard
        exact ⟨∅, by simpa using isFlat_empty_of_loopless M, by simp; omega,
          fun _ h ↦ absurd h (Finset.notMem_empty _), Or.inl rfl⟩
    obtain ⟨G, hG_flat, hG_rk, hG_max, hG_src⟩ := hexG
    have hGss : G ⊂ groundFinset M := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun i hi ↦ mem_groundFinset.mpr (hG_flat.subset_ground hi), fun hEq ↦ ?_⟩
      have : M.rk (G : Set α) = M.rank := by rw [hEq, coe_groundFinset, rk_ground]
      omega
    obtain ⟨e, heE, heG⟩ := Finset.exists_of_ssubset hGss
    have heE' : e ∈ M.E := mem_groundFinset.mp heE
    let H₀_set : Set α := M.closure (insert e (G : Set α))
    have hH₀_rk : M.rk H₀_set = M.rank - 1 := by
      rw [rk_closure_eq, rk_insert_eq_add_one_of_isFlat hG_flat heE' (by simpa using heG)]; omega
    let H₀_fin : Finset α := (Set.toFinite H₀_set).toFinset
    have hH₀_coe : (H₀_fin : Set α) = H₀_set := Set.Finite.coe_toFinset _
    have heH₀ : e ∈ H₀_fin := by
      rw [← Finset.mem_coe, hH₀_coe]
      exact M.mem_closure_of_mem (Set.mem_insert e _)
        (Set.insert_subset heE' hG_flat.subset_ground)
    have hGH₀ : G ⊆ H₀_fin := by
      rw [← Finset.coe_subset, hH₀_coe]
      exact (Set.subset_insert e _).trans
        (M.subset_closure _ (Set.insert_subset heE' hG_flat.subset_ground))
    have hH₀_ss : (H₀_fin : Set α) ⊂ M.E := by
      rw [hH₀_coe]
      refine ⟨M.closure_subset_ground _, fun hEq ↦ ?_⟩
      have hH₀E : H₀_set = M.E := Set.Subset.antisymm (M.closure_subset_ground _) hEq
      have h1 := hH₀_rk
      rw [hH₀E, rk_ground] at h1
      omega
    let H₀ : BergmanRay M := ⟨H₀_fin, hH₀_coe.symm ▸ M.isFlat_closure _, ⟨e, heH₀⟩, hH₀_ss⟩
    have hH₀_not : H₀ ∉ τ := fun hmem ↦ heG (hG_max H₀ hmem heH₀)
    have hH₀_cones : insert H₀ τ ∈ (bergmanFan M).cones := by
      rw [mem_bergmanFan_cones_iff]
      intro A hA B hB
      rcases Finset.mem_insert.mp hA with rfl | hAτ
      · rcases Finset.mem_insert.mp hB with rfl | hBτ
        · exact Or.inl Subset.rfl
        · exact Or.inr ((hG_max B hBτ).trans hGH₀)
      · rcases Finset.mem_insert.mp hB with rfl | hBτ
        · exact Or.inl ((hG_max A hAτ).trans hGH₀)
        · exact hτ A hAτ B hBτ
    have hH₀_card : (insert H₀ τ).card = (bergmanFan M).dim := by
      rw [Finset.card_insert_of_notMem hH₀_not, hcard, bergmanFan_dim]; omega
    have hL1 : (bergmanAlpha M).1 * (bergmanFan M).coneMonomial τ =
        (bergmanFan M).coneMonomial (insert H₀ τ) := by
      rw [bergmanAlpha_eq_at M heE', bergmanAlphaAt_val, Finset.sum_mul,
        Finset.sum_eq_single H₀]
      · simp only [H₀, heH₀, ↓reduceIte, one_smul, SimplicialFan.coneMonomial_def,
          Finset.prod_insert hH₀_not]
      · intro F _ hFne
        by_cases heF : e ∈ F.val
        · simp only [heF, ↓reduceIte, one_smul]
          have hFnot : F ∉ τ := fun hmem ↦ heG (hG_max F hmem heF)
          have hnot_cone : insert F τ ∉ (bergmanFan M).cones := by
            rw [mem_bergmanFan_cones_iff]
            intro hch
            have hGF : G ⊆ F.val := by
              rcases hG_src with rfl | ⟨Ftop, hFtop, rfl⟩
              · exact Finset.empty_subset _
              · rcases hch Ftop (Finset.mem_insert_of_mem hFtop) F (Finset.mem_insert_self F τ) with
                  h | h
                · exact h
                · exact absurd (h heF) heG
            have hH₀F : H₀_set ⊆ (F.val : Set α) := by
              rw [← F.isFlat.closure]
              exact M.closure_subset_closure (Set.insert_subset heF (Finset.coe_subset.mpr hGF))
            have hlt1 : M.rk H₀_set ≤ M.rk (F.val : Set α) := M.rk_mono hH₀F
            have hlt2 := F.rk_lt_rank
            have hEqF := eq_of_isFlat_subset_of_rk_eq (M.isFlat_closure _) F.isFlat hH₀F
              (show M.rk H₀_set = M.rk (F.val : Set α) by omega)
            exact hFne (BergmanRay.ext (Finset.coe_injective (hEqF.symm.trans hH₀_coe.symm)))
          have h0 := (bergmanFan M).coneMonomial_eq_zero_of_notMem hnot_cone
          rwa [SimplicialFan.coneMonomial_def, Finset.prod_insert hFnot] at h0
        · simp [heF]
      · intro h; exact absurd (Finset.mem_univ H₀) h
    have hLHS : (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨(bergmanAlpha M).1 * (bergmanFan M).coneMonomial τ, hLHS_mem⟩ = 1 := by
      trans (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
          ⟨(bergmanFan M).coneMonomial (insert H₀ τ),
            hH₀_card ▸ (bergmanFan M).coneMonomial_mem_piece (insert H₀ τ)⟩
      · congr 1; exact Subtype.ext hL1
      · exact (bergmanFan M).balancedDeg_coneMonomial (isBalanced_bergmanFan M) hH₀_cones hH₀_card
    rw [hLHS, hRHS]

/-- **Truncation Cap-Product Identity**: for `2 ≤ M.rank` and every codimension-`1` class
`x ∈ A^{d - 1}(Σ_M)`, `deg_{Σ_M}(α_M · x) = deg_{Σ_{T(M)}}(truncPull(x))`. -/
theorem balancedDeg_bergmanAlpha_mul_eq_trunc (M : Matroid α) [M.Loopless] [M.Nonempty]
    (hr : 2 ≤ M.rank) (x : (bergmanFan M).piece ((bergmanFan M).dim - 1)) :
    let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
    let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨(bergmanAlpha M).1 * x.1, by
          have h := SetLike.GradedMul.mul_mem (bergmanAlpha M).2 x.2
          rwa [Nat.add_sub_of_le (by rw [bergmanFan_dim]; omega)] at h⟩ =
      (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _)
        ⟨truncPull M hr x.1, Eq.mp (congrArg
          (fun n ↦ truncPull M hr x.1 ∈ (bergmanFan (M.truncateTo (M.rank - 1))).piece n)
          (by rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank]; omega))
          (truncPull_mem_piece M hr x.2)⟩ := by
  dsimp only
  let _ : (M.truncateTo (M.rank - 1)).Loopless := truncateTo_loopless M (by omega)
  let _ : (M.truncateTo (M.rank - 1)).Nonempty := truncateTo_nonempty M (M.rank - 1)
  let φ₁ : (bergmanFan M).piece ((bergmanFan M).dim - 1) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
        ⟨(bergmanAlpha M).1 * y.1, by
          have h := SetLike.GradedMul.mul_mem (bergmanAlpha M).2 y.2
          rwa [Nat.add_sub_of_le (by rw [bergmanFan_dim]; omega)] at h⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul]; congr 1; apply Subtype.ext
        change (bergmanAlpha M).1 * (r • y.1) = r • ((bergmanAlpha M).1 * y.1)
        rw [mul_smul_comm] }
  let φ₂ : (bergmanFan M).piece ((bergmanFan M).dim - 1) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦
        (bergmanFan (M.truncateTo (M.rank - 1))).balancedDeg (isBalanced_bergmanFan _)
          ⟨truncPull M hr y.1, Eq.mp (congrArg
            (fun n ↦ truncPull M hr y.1 ∈ (bergmanFan (M.truncateTo (M.rank - 1))).piece n)
            (by rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank]; omega))
            (truncPull_mem_piece M hr y.2)⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change truncPull M hr (y₁.1 + y₂.1) = _
        rw [map_add]; rfl
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul]; congr 1; apply Subtype.ext
        change truncPull M hr (r • y.1) = _
        rw [map_smul]; rfl }
  suffices hEq : φ₁ x = φ₂ x from hEq
  have hspan := (bergmanFan M).piece_eq_span_coneMonomial ((bergmanFan M).dim - 1)
  have hmem : x.1 ∈ Submodule.span ℝ {z | ∃ τ ∈ (bergmanFan M).cones,
      τ.card = (bergmanFan M).dim - 1 ∧ z = (bergmanFan M).coneMonomial τ} := by
    rw [← hspan]; exact x.2
  refine Submodule.span_induction
    (p := fun y (hy : y ∈ Submodule.span ℝ _) ↦
      φ₁ ⟨y, hspan.symm ▸ hy⟩ = φ₂ ⟨y, hspan.symm ▸ hy⟩)
    (fun y hy ↦ ?_)
    (by
      change φ₁ 0 = φ₂ 0
      rw [map_zero, map_zero])
    (fun a b ha hb iha ihb ↦ by
      have ha' : a ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) := hspan.symm ▸ ha
      have hb' : b ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) := hspan.symm ▸ hb
      change φ₁ (⟨a, ha'⟩ + ⟨b, hb'⟩) = φ₂ (⟨a, ha'⟩ + ⟨b, hb'⟩)
      rw [map_add, map_add, iha, ihb])
    (fun r a ha iha ↦ by
      have ha' : a ∈ (bergmanFan M).piece ((bergmanFan M).dim - 1) := hspan.symm ▸ ha
      change φ₁ (r • ⟨a, ha'⟩) = φ₂ (r • ⟨a, ha'⟩)
      rw [map_smul, map_smul, iha])
    hmem
  obtain ⟨τ, hτ, hcard, rfl⟩ := hy
  exact balancedDeg_bergmanAlpha_mul_coneMonomial M hr τ hτ hcard

/-- Top-degree power of `bergmanAlpha M` has balanced degree `1`. -/
theorem balancedDeg_bergmanAlpha_pow (M : Matroid α) [M.Loopless] [M.Nonempty] :
    (bergmanFan M).balancedDeg (isBalanced_bergmanFan M)
      ⟨(bergmanAlpha M).1 ^ (bergmanFan M).dim,
        GradedAlgebra.pow_mem_of_mem_one (bergmanFan M).piece (bergmanAlpha M).2 _⟩ = 1 := by
  suffices h : ∀ r (N : Matroid α) [N.Loopless] [N.Nonempty], N.rank = r →
      (bergmanFan N).balancedDeg (isBalanced_bergmanFan N)
        ⟨(bergmanAlpha N).1 ^ (bergmanFan N).dim,
          GradedAlgebra.pow_mem_of_mem_one (bergmanFan N).piece (bergmanAlpha N).2 _⟩ = 1 from
    h M.rank M rfl
  intro r
  induction r with
  | zero =>
    intro N _ _ hr
    have := one_le_rank_of_loopless_nonempty N
    omega
  | succ m ih =>
    intro N _ _ hr
    cases m with
    | zero =>
      have hd0 : (bergmanFan N).dim = 0 := by rw [bergmanFan_dim, hr]
      have h1 := (bergmanFan N).balancedDeg_coneMonomial (isBalanced_bergmanFan N)
        (bergmanFan N).empty_mem (by rw [hd0, Finset.card_empty])
      convert h1 using 2
      apply Subtype.ext
      change (bergmanAlpha N).1 ^ (bergmanFan N).dim = (bergmanFan N).coneMonomial ∅
      rw [hd0, pow_zero, SimplicialFan.coneMonomial_def, Finset.prod_empty]
    | succ k =>
      have hr2 : 2 ≤ N.rank := by omega
      let _ : (N.truncateTo (N.rank - 1)).Loopless := truncateTo_loopless N (by omega)
      let _ : (N.truncateTo (N.rank - 1)).Nonempty := truncateTo_nonempty N (N.rank - 1)
      let T := N.truncateTo (N.rank - 1)
      have hpow_pred : (bergmanAlpha N).1 ^ ((bergmanFan N).dim - 1) ∈
          (bergmanFan N).piece ((bergmanFan N).dim - 1) :=
        GradedAlgebra.pow_mem_of_mem_one (bergmanFan N).piece (bergmanAlpha N).2 _
      have hcap := balancedDeg_bergmanAlpha_mul_eq_trunc N hr2
        ⟨(bergmanAlpha N).1 ^ ((bergmanFan N).dim - 1), hpow_pred⟩
      have hprod_mem : (bergmanAlpha N).1 * (bergmanAlpha N).1 ^ ((bergmanFan N).dim - 1) ∈
          (bergmanFan N).piece (bergmanFan N).dim := by
        have h := SetLike.GradedMul.mul_mem (bergmanAlpha N).2 hpow_pred
        rwa [Nat.add_sub_of_le (by rw [bergmanFan_dim]; omega)] at h
      have hLHS : (bergmanFan N).balancedDeg (isBalanced_bergmanFan N)
          ⟨(bergmanAlpha N).1 ^ (bergmanFan N).dim,
            GradedAlgebra.pow_mem_of_mem_one (bergmanFan N).piece (bergmanAlpha N).2 _⟩ =
          (bergmanFan N).balancedDeg (isBalanced_bergmanFan N)
            ⟨(bergmanAlpha N).1 * (bergmanAlpha N).1 ^ ((bergmanFan N).dim - 1), hprod_mem⟩ := by
        congr 1; apply Subtype.ext
        change (bergmanAlpha N).1 ^ (bergmanFan N).dim =
          (bergmanAlpha N).1 * (bergmanAlpha N).1 ^ ((bergmanFan N).dim - 1)
        have hd : (bergmanFan N).dim = ((bergmanFan N).dim - 1) + 1 := by
          rw [bergmanFan_dim, hr]; omega
        conv_lhs => rw [hd, pow_succ']
      rw [hLHS, hcap]
      obtain ⟨e, he⟩ := N.ground_nonempty
      have hpull_alpha : truncPull N hr2 (bergmanAlpha N).1 = (bergmanAlpha T).1 := by
        rw [bergmanAlpha_eq_at N he, bergmanAlpha_eq_at T (by simpa [T, truncateTo_E] using he),
          bergmanAlphaAt_val, bergmanAlphaAt_val, map_sum]
        let S_lt := Finset.univ.filter fun F : BergmanRay N ↦ N.rk (F.val : Set α) < N.rank - 1
        have h1 : (∑ F : BergmanRay N,
            truncPull N hr2 ((if e ∈ F.val then (1 : ℝ) else 0) • (bergmanFan N).rayClass F)) =
            ∑ F ∈ S_lt,
              (if e ∈ F.val then (1 : ℝ) else 0) • truncPull N hr2 ((bergmanFan N).rayClass F) := by
          rw [← Finset.sum_subset (Finset.subset_univ S_lt)]
          · exact Finset.sum_congr rfl fun F _ ↦ map_smul _ _ _
          · intro F _ hF
            simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hF
            rw [map_smul, truncPull_rayClass_of_not_lt N hr2 F hF, smul_zero]
        rw [h1]
        refine Finset.sum_bij
          (fun F hF ↦ ⟨F.val,
            (truncateTo_isFlat_iff N _).mpr (Or.inr ⟨F.isFlat, (Finset.mem_filter.mp hF).2⟩),
            F.nonempty, by simpa [T, truncateTo_E] using F.ssubset_ground⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ BergmanRay.ext (congrArg (BergmanRay.val (M := T)) h))
          (fun G _ ↦ by
            have hGflat : N.IsFlat (G.val : Set α) ∧ N.rk (G.val : Set α) < N.rank - 1 := by
              rcases (truncateTo_isFlat_iff N (N.rank - 1)).mp G.isFlat with hEq | hpair
              · exact absurd hEq G.ssubset_ground.ne
              · exact hpair
            let F : BergmanRay N := ⟨G.val, hGflat.1, G.nonempty,
              by simpa [T, truncateTo_E] using G.ssubset_ground⟩
            exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hGflat.2⟩, BergmanRay.ext rfl⟩)
          (fun F hF ↦ by
            rw [truncPull_rayClass_of_lt N hr2 F (Finset.mem_filter.mp hF).2])
      have hih := ih T (by simp [T, truncateTo_rank, hr])
      convert hih using 2
      apply Subtype.ext
      change truncPull N hr2 ((bergmanAlpha N).1 ^ ((bergmanFan N).dim - 1)) =
        (bergmanAlpha T).1 ^ (bergmanFan T).dim
      rw [map_pow, hpull_alpha]
      congr 1
      rw [bergmanFan_dim, bergmanFan_dim, truncateTo_rank, hr]
      omega

end TruncationCapProduct

end Matroid
