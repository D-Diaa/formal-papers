module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import PaperLib.Combinatorics.SetFamily.SunflowerShift

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Upward-Shift Matching, Frankl's 1987 Bound, and the Erdős–Kleitman Function

Matching bounds via upward shifting and left-compression, Frankl's 1987 uniform matching
inequality, and the non-uniform Erdős–Kleitman / Frankl–Kupavskii extremal framework under standard
Lean axioms:

1. **Upward-shift monotonicity**: `upwardShift ℱ F G` (for `F ∈ ℱ`, `F ⊆ G`) and `IsUpShifted`
   cannot increase `setMatchingNum`, yielding simultaneous `IsUpperSet` and `IsLeftCompressed`
   normalization preserving cardinality and not increasing `setMatchingNum`.
2. **Frankl's 1987 uniform matching inequality**: if `1 ≤ k`, `k * s ≤ Fintype.card α`, `ℱ` is
   `k`-uniform, and `setMatchingNum ℱ < s`, then
   `#ℱ ≤ (s - 1) * (Fintype.card α - 1).choose (k - 1)`.
3. **Erdős–Kleitman extremal function & Frankl–Kupavskii family**: defines `erdosKleitmanExtremal`,
   `franklKupavskiiFamily`, and `FranklKupavskiiMatchingConjecture`, proving `IsUpperSet`,
   `IsLeftCompressed`, and `setMatchingNum (franklKupavskiiFamily s m ℓ) < s`.
4. **Concrete witnesses**: sharpness on `Fin 6` and exact value `e(4, 3) = 12` on `Fin 4`.
-/

public section

namespace Finset

/-! ### 1. Upward-shift monotonicity of `setMatchingNum` -/

section UpwardShiftMatching

/-- Every set matching `M'` in `upwardShift ℱ F G` (for `F ∈ ℱ` and `F ⊆ G`) gives rise to a set
matching `M` in `ℱ` of equal cardinality `#M = #M'`. -/
theorem exists_isSetMatching_card_eq_of_upwardShift {α : Type*} [DecidableEq α]
    {ℱ M' : Finset (Finset α)} {F G : Finset α} (hF : F ∈ ℱ) (hFG : F ⊆ G)
    (hM' : IsSetMatching M' (upwardShift ℱ F G)) :
    ∃ M, IsSetMatching M ℱ ∧ #M = #M' := by
  by_cases hFG_eq : F = G
  · subst hFG_eq
    have heq : upwardShift ℱ F F = ℱ := by rw [upwardShift_def, insert_erase hF]
    exact ⟨M', heq ▸ hM', rfl⟩
  · have hsub_ne : ∀ A ∈ M', A ≠ G → A ∈ ℱ := fun A hAM' hAG ↦
      ((mem_upwardShift.mp (hM'.1 hAM')).resolve_left hAG).2
    by_cases hGM' : G ∈ M'
    · have hF_not : F ∉ M'.erase G := fun hFM ↦ by
        obtain ⟨hFG', hFM'⟩ := mem_erase.mp hFM
        rcases mem_upwardShift.mp (hM'.1 hFM') with rfl | ⟨hFF, _⟩
        · exact hFG' rfl
        · exact hFF rfl
      refine ⟨insert F (M'.erase G), ?_, ?_⟩
      · rw [isSetMatching_iff]
        refine ⟨insert_subset hF fun A hA ↦
          hsub_ne A (mem_of_mem_erase hA) (ne_of_mem_erase hA), fun X hX Y hY hXY ↦ ?_⟩
        rcases mem_insert.mp hX with rfl | hXer
        · rcases mem_insert.mp hY with rfl | hYer
          · exact (hXY rfl).elim
          · exact (hM'.2 hGM' (mem_of_mem_erase hYer) (ne_of_mem_erase hYer).symm).mono_left hFG
        · rcases mem_insert.mp hY with rfl | hYer
          · exact (hM'.2 (mem_of_mem_erase hXer) hGM' (ne_of_mem_erase hXer)).mono_right hFG
          · exact hM'.2 (mem_of_mem_erase hXer) (mem_of_mem_erase hYer) hXY
      · rw [card_insert_of_notMem hF_not, card_erase_add_one hGM']
    · exact ⟨M', isSetMatching_iff.mpr ⟨fun A hA ↦ hsub_ne A hA fun h ↦ hGM' (h ▸ hA),
        fun X hX Y hY hXY ↦ hM'.2 hX hY hXY⟩, rfl⟩

/-- Replacing `F ∈ ℱ` by a superset `G ⊇ F` does not increase `setMatchingNum`. -/
theorem setMatchingNum_upwardShift_le {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {F G : Finset α} (hF : F ∈ ℱ) (hFG : F ⊆ G) :
    setMatchingNum (upwardShift ℱ F G) ≤ setMatchingNum ℱ := by
  rw [setMatchingNum_le_iff]
  intro M' hM'
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_of_upwardShift hF hFG hM'
  exact hcard ▸ le_setMatchingNum_of_isSetMatching hM

/-- A single upward-shift step `IsUpwardShiftStep ℱ ℱ'` does not increase `setMatchingNum`. -/
theorem setMatchingNum_le_of_isUpwardShiftStep {α : Type*} [DecidableEq α]
    {ℱ ℱ' : Finset (Finset α)} (h : IsUpwardShiftStep ℱ ℱ') :
    setMatchingNum ℱ' ≤ setMatchingNum ℱ := by
  rw [isUpwardShiftStep_iff] at h
  rcases h with ⟨F, G, hF, _, hFG, rfl⟩
  exact setMatchingNum_upwardShift_le hF hFG.subset

/-- Iterated upward shifting `IsUpShifted ℱ ℱ'` does not increase `setMatchingNum`. -/
theorem IsUpShifted.setMatchingNum_le {α : Type*} [DecidableEq α]
    {ℱ ℱ' : Finset (Finset α)} (h : IsUpShifted ℱ ℱ') :
    setMatchingNum ℱ' ≤ setMatchingNum ℱ :=
  h.preserve (P := fun 𝒜 ↦ setMatchingNum 𝒜 ≤ setMatchingNum ℱ) le_rfl
    fun _ _ ih hs ↦ (setMatchingNum_le_of_isUpwardShiftStep hs).trans ih

/-- On any finite linearly ordered ground type `α`, every family `ℱ` admits an upward-closed and
left-compressed family `ℱ'` of equal cardinality `#ℱ' = #ℱ` with
`setMatchingNum ℱ' ≤ setMatchingNum ℱ`. -/
theorem exists_isUpperSet_and_isLeftCompressed_setMatchingNum_le
    {α : Type*} [LinearOrder α] [Finite α] (ℱ : Finset (Finset α)) :
    ∃ ℱ' : Finset (Finset α),
      setMatchingNum ℱ' ≤ setMatchingNum ℱ ∧ #ℱ' = #ℱ ∧
      IsUpperSet (ℱ' : Set (Finset α)) ∧ IsLeftCompressed ℱ' :=
  exists_isUpperSet_and_isLeftCompressed_of_invariant
    (P := fun 𝒜 ↦ setMatchingNum 𝒜 ≤ setMatchingNum ℱ) le_rfl
    (fun _ ih i j _ ↦ (setMatchingNum_coordShift_le i j _).trans ih)
    (fun _ _ ih hs ↦ (setMatchingNum_le_of_isUpwardShiftStep hs).trans ih)

end UpwardShiftMatching

/-! ### 2. Frankl's 1987 uniform matching inequality -/

section FranklMatching

private lemma exists_perm_map_eq {n : ℕ} {A B : Finset (Fin n)} (hcard : #A = #B) :
    ∃ σ : Equiv.Perm (Fin n), A.map σ.toEmbedding = B := by
  classical
  let e₁ : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : {x : Fin n // x ∉ A} ≃ {x : Fin n // x ∉ B} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, hcard])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨σ, ?_⟩
  ext y; simp only [mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hyB ↦ ⟨(e₁.symm ⟨y, hyB⟩).1, (e₁.symm ⟨y, hyB⟩).2, ?_⟩⟩
  · rintro ⟨x, hxA, rfl⟩
    have hsym : (Equiv.sumCompl (· ∈ A)).symm x = Sum.inl ⟨x, hxA⟩ :=
      (Equiv.sumCompl (· ∈ A)).injective (by simp)
    change Equiv.sumCompl (· ∈ B) ((e₁.sumCongr e₂) ((Equiv.sumCompl (· ∈ A)).symm x)) ∈ B
    rw [hsym]; exact (e₁ ⟨x, hxA⟩).2
  · have hsym : (Equiv.sumCompl (· ∈ A)).symm (e₁.symm ⟨y, hyB⟩).1 =
        Sum.inl (e₁.symm ⟨y, hyB⟩) := (Equiv.sumCompl (· ∈ A)).injective (by simp)
    change Equiv.sumCompl (· ∈ B)
      ((e₁.sumCongr e₂) ((Equiv.sumCompl (· ∈ A)).symm (e₁.symm ⟨y, hyB⟩).1)) = y
    rw [hsym]; simp

private lemma card_perm_map_eq {n : ℕ} {S₀ A B : Finset (Fin n)} (hA : #A = #S₀)
    (hB : #B = #S₀) :
    #{π : Equiv.Perm (Fin n) | A.map π.toEmbedding = B} =
      #{π : Equiv.Perm (Fin n) | S₀.map π.toEmbedding = S₀} := by
  classical
  obtain ⟨τ, hτ⟩ := exists_perm_map_eq hA.symm
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq hB.symm
  have hiff : ∀ π : Equiv.Perm (Fin n),
      A.map π.toEmbedding = B ↔ S₀.map (σ⁻¹ * π * τ).toEmbedding = S₀ := fun π ↦ by
    have hmap : S₀.map (σ⁻¹ * π * τ).toEmbedding =
        (A.map π.toEmbedding).map σ⁻¹.toEmbedding := by
      ext y; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, ← hτ]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨π (τ x), ⟨τ x, ⟨x, hx, rfl⟩, rfl⟩, h⟩,
        fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
    have hS₀ : B.map σ⁻¹.toEmbedding = S₀ := by rw [← hσ, map_map]; ext y; simp
    rw [hmap, ← hS₀]
    exact ⟨fun h ↦ by rw [h], fun h ↦ map_injective σ⁻¹.toEmbedding h⟩
  refine card_bij (fun π _ ↦ σ⁻¹ * π * τ)
    (fun π hπ ↦ mem_filter.mpr ⟨mem_univ _, (hiff π).mp (mem_filter.mp hπ).2⟩)
    (fun π₁ _ π₂ _ hEq ↦ by simpa [mul_assoc] using congrArg (fun g ↦ σ * g * τ⁻¹) hEq)
    (fun π' hπ' ↦ ⟨σ * π' * τ⁻¹, mem_filter.mpr ⟨mem_univ _, (hiff _).mpr
      (by simpa [mul_assoc] using (mem_filter.mp hπ').2)⟩, by simp [mul_assoc]⟩)

private lemma frankl_matching_base {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {ℱ : Finset (Finset (Fin (k * s)))} (hsz : (ℱ : Set (Finset (Fin (k * s)))).Sized k)
    (hν : setMatchingNum ℱ < s) :
    #ℱ ≤ (s - 1) * (k * s - 1).choose (k - 1) := by
  classical
  let n := k * s
  have hlt_blk : ∀ (i : Fin s) (j : Fin k), i.val * k + j.val < n := fun i j ↦ by
    have h1 : (i.val + 1) * k ≤ s * k := Nat.mul_le_mul_right k i.isLt
    have h2 : (i.val + 1) * k = i.val * k + k := by ring
    have h3 : s * k = n := Nat.mul_comm s k
    omega
  let blk : Fin s → Finset (Fin n) := fun i ↦ (univ : Finset (Fin k)).map
    ⟨fun j ↦ ⟨i.val * k + j.val, hlt_blk i j⟩,
      fun a b hab ↦ by ext; have := congrArg Fin.val hab; dsimp at this; omega⟩
  have hblk_card : ∀ i : Fin s, #(blk i) = k := fun i ↦ by simp [blk]
  have hblk_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (blk i₁) (blk i₂) := fun i₁ i₂ hne ↦ by
    rw [disjoint_left]; intro x hx₁ hx₂
    simp only [blk, mem_map, mem_univ, true_and] at hx₁ hx₂
    obtain ⟨j₁, hj₁⟩ := hx₁; obtain ⟨j₂, hj₂⟩ := hx₂
    have hval : i₁.val * k + j₁.val = i₂.val * k + j₂.val :=
      (congrArg Fin.val hj₁).trans (congrArg Fin.val hj₂).symm
    have hord : ∀ {a b : Fin s} {u v : Fin k},
        a.val < b.val → a.val * k + u.val < b.val * k + v.val := fun {a b u v} hab ↦ by
      have h1 : (a.val + 1) * k ≤ b.val * k := Nat.mul_le_mul_right k hab
      have h2 : (a.val + 1) * k = a.val * k + k := by ring
      omega
    rcases lt_trichotomy i₁.val i₂.val with h | h | h
    · exact absurd hval (hord h).ne
    · exact hne (Fin.ext h)
    · exact absurd hval.symm (hord h).ne
  let S₀ : Finset (Fin n) := blk ⟨0, hs⟩
  have hS₀ : #S₀ = k := hblk_card ⟨0, hs⟩
  let c : ℕ := #{π : Equiv.Perm (Fin n) | S₀.map π.toEmbedding = S₀}
  have hc_pos : 0 < c := card_pos.mpr
    ⟨1, mem_filter.mpr ⟨mem_univ _, by change S₀.map (Equiv.refl _).toEmbedding = S₀; simp⟩⟩
  have htotal : Fintype.card (Equiv.Perm (Fin n)) = n.choose k * c := by
    have hpart := card_eq_sum_card_fiberwise
      (s := (univ : Finset (Equiv.Perm (Fin n)))) (t := (univ : Finset (Fin n)).powersetCard k)
      (f := fun π : Equiv.Perm (Fin n) ↦ S₀.map π.toEmbedding)
      (fun π _ ↦ mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, by simp [hS₀]⟩))
    rw [card_univ] at hpart; rw [hpart]
    calc ∑ F ∈ (univ : Finset (Fin n)).powersetCard k,
          #{π ∈ (univ : Finset (Equiv.Perm (Fin n))) | S₀.map π.toEmbedding = F}
        = ∑ _F ∈ (univ : Finset (Fin n)).powersetCard k, c := sum_congr rfl fun F hF ↦
            by simpa [c] using card_perm_map_eq rfl ((mem_powersetCard.mp hF).2.trans hS₀.symm)
      _ = n.choose k * c := by simp [card_powersetCard, card_univ, Fintype.card_fin]
  have hcol : ∀ i : Fin s,
      #{π : Equiv.Perm (Fin n) | (blk i).map π.toEmbedding ∈ ℱ} = #ℱ * c := fun i ↦ by
    have hpart := card_eq_sum_card_fiberwise
      (s := (univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ (blk i).map π.toEmbedding ∈ ℱ)
      (t := ℱ) (f := fun π : Equiv.Perm (Fin n) ↦ (blk i).map π.toEmbedding)
      (fun π hπ ↦ mem_coe.mpr (mem_filter.mp (mem_coe.mp hπ)).2)
    rw [hpart]
    calc ∑ F ∈ ℱ, #{π ∈ (univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π ↦ (blk i).map π.toEmbedding ∈ ℱ) | (blk i).map π.toEmbedding = F}
        = ∑ F ∈ ℱ, #{π : Equiv.Perm (Fin n) | (blk i).map π.toEmbedding = F} :=
          sum_congr rfl fun F hF ↦ by
            congr 1; ext π; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hF, h⟩⟩
      _ = ∑ _F ∈ ℱ, c := sum_congr rfl fun F hF ↦
            card_perm_map_eq ((hblk_card i).trans hS₀.symm) ((hsz hF).trans hS₀.symm)
      _ = #ℱ * c := by simp
  have hrow : ∀ π : Equiv.Perm (Fin n),
      #{i : Fin s | (blk i).map π.toEmbedding ∈ ℱ} ≤ s - 1 := fun π ↦ by
    let I := (univ : Finset (Fin s)).filter fun i ↦ (blk i).map π.toEmbedding ∈ ℱ
    have hinj : Set.InjOn (fun i : Fin s ↦ (blk i).map π.toEmbedding) (I : Set (Fin s)) := by
      intro i₁ _ i₂ _ hEq; by_contra hne
      have hdisj := (disjoint_map π.toEmbedding).mpr (hblk_disj i₁ i₂ hne)
      change (blk i₁).map π.toEmbedding = (blk i₂).map π.toEmbedding at hEq
      rw [hEq, disjoint_self, bot_eq_empty] at hdisj
      have := congrArg card hdisj; rw [card_map, hblk_card, card_empty] at this; omega
    have hM : IsSetMatching (I.image fun i ↦ (blk i).map π.toEmbedding) ℱ :=
      isSetMatching_iff.mpr ⟨image_subset_iff.mpr fun i hi ↦ (mem_filter.mp hi).2,
        fun A hA B hB hAB ↦ by
          obtain ⟨i₁, _, rfl⟩ := mem_image.mp hA; obtain ⟨i₂, _, rfl⟩ := mem_image.mp hB
          exact (disjoint_map π.toEmbedding).mpr (hblk_disj i₁ i₂ fun h ↦
            hAB (congrArg (fun i ↦ (blk i).map π.toEmbedding) h))⟩
    have hle := le_setMatchingNum_of_isSetMatching hM
    rw [card_image_of_injOn hinj] at hle
    exact Nat.le_sub_one_of_lt (hle.trans_lt hν)
  have hsum_le : s * (#ℱ * c) ≤ (s - 1) * (n.choose k * c) := calc
    s * (#ℱ * c)
        = ∑ _i : Fin s, #ℱ * c := by simp
    _ = ∑ i : Fin s, ∑ π : Equiv.Perm (Fin n),
          if (blk i).map π.toEmbedding ∈ ℱ then 1 else 0 :=
        sum_congr rfl fun i _ ↦ by rw [← hcol i, card_filter]
    _ = ∑ π : Equiv.Perm (Fin n), #{i : Fin s | (blk i).map π.toEmbedding ∈ ℱ} := by
        rw [sum_comm]; exact sum_congr rfl fun π _ ↦ (card_filter _ _).symm
    _ ≤ ∑ _π : Equiv.Perm (Fin n), (s - 1) := sum_le_sum fun π _ ↦ hrow π
    _ = (s - 1) * (n.choose k * c) := by simp [htotal, Nat.mul_comm]
  have hdiv_c : s * #ℱ ≤ (s - 1) * n.choose k := Nat.le_of_mul_le_mul_right (by
    calc (s * #ℱ) * c = s * (#ℱ * c) := by ring
      _ ≤ (s - 1) * (n.choose k * c) := hsum_le
      _ = ((s - 1) * n.choose k) * c := by ring) hc_pos
  have hbinom : n.choose k = s * (n - 1).choose (k - 1) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (Nat.mul_pos hk hs)
    have hmul := Nat.add_one_mul_choose_eq n' k'
    have h1 : n' + 1 = n := hn'.symm
    have h2 : n' = n - 1 := by omega
    rw [h1, h2] at hmul
    have h3 : k' + 1 - 1 = k' := by omega
    rw [h3]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k') (by
      calc (k' + 1) * n.choose (k' + 1) = n.choose (k' + 1) * (k' + 1) := Nat.mul_comm _ _
        _ = n * (n - 1).choose k' := hmul.symm
        _ = (k' + 1) * (s * (n - 1).choose k') := by dsimp [n]; ring)
  rw [hbinom] at hdiv_c
  exact Nat.le_of_mul_le_mul_left (by
    calc s * #ℱ ≤ (s - 1) * (s * (n - 1).choose (k - 1)) := hdiv_c
      _ = s * ((s - 1) * (n - 1).choose (k - 1)) := by ring) hs

private lemma setMatchingNum_finTraceNotMemLast_lt {n s : ℕ}
    {ℱ : Finset (Finset (Fin (n + 1)))} (hν : setMatchingNum ℱ < s) :
    setMatchingNum (finTraceNotMemLast ℱ) < s := by
  refine lt_of_le_of_lt (setMatchingNum_le_iff.mpr fun M₀ hM₀ ↦ ?_) hν
  let M : Finset (Finset (Fin (n + 1))) := M₀.image (Finset.map Fin.castSuccEmb)
  have hM : IsSetMatching M ℱ := isSetMatching_iff.mpr
    ⟨fun A hA ↦ by obtain ⟨B, hBM₀, rfl⟩ := mem_image.mp hA
                   exact mem_finTraceNotMemLast.mp (hM₀.1 hBM₀),
      fun A hA B hB hAB ↦ by
        obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hA; obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB
        exact (disjoint_map Fin.castSuccEmb).mpr (hM₀.2 hA₀ hB₀ fun h ↦
          hAB (congrArg (Finset.map Fin.castSuccEmb) h))⟩
  calc #M₀ = #M := (card_image_of_injective _ (map_injective Fin.castSuccEmb)).symm
    _ ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hM

private lemma setMatchingNum_finTraceMemLast_lt {n k s : ℕ} (hk : 1 ≤ k) (hm : k * s ≤ n)
    {ℱ : Finset (Finset (Fin (n + 1)))} (hsz : (ℱ : Set (Finset (Fin (n + 1)))).Sized k)
    (hlc : IsLeftCompressed ℱ) (hν : setMatchingNum ℱ < s) :
    setMatchingNum (finTraceMemLast ℱ) < s := by
  by_contra hnot
  obtain ⟨Mfull, hMfull, hMfull_card⟩ :=
    exists_isSetMatching_card_eq_setMatchingNum (finTraceMemLast ℱ)
  obtain ⟨M₁, hM₁sub, hM₁card⟩ := exists_subset_card_eq (by omega : s ≤ #Mfull)
  have hM₁ : IsSetMatching M₁ (finTraceMemLast ℱ) := hMfull.subset hM₁sub
  have hsz₁ : (finTraceMemLast ℱ : Set (Finset (Fin n))).Sized (k - 1) :=
    sized_finTraceMemLast hsz
  let U : Finset (Fin n) := M₁.biUnion id
  have hU_card : #U = s * (k - 1) := by
    rw [card_biUnion (fun A hA B hB hne ↦ hM₁.2 hA hB hne)]
    calc ∑ A ∈ M₁, #A = ∑ _A ∈ M₁, (k - 1) := sum_congr rfl fun A hA ↦ hsz₁ (hM₁.1 hA)
      _ = s * (k - 1) := by simp [hM₁card]
  have hs_le_comp : s ≤ #(univ \ U) := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : s * (k' + 1 - 1) + s = (k' + 1) * s := by
      have hk1 : k' + 1 - 1 = k' := by omega
      rw [hk1]; ring
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hs_le_comp
  let e : ↥M₁ ≃ ↥T := Fintype.equivOfCardEq (by simp [hM₁card, hTcard])
  let f : ↥M₁ → Finset (Fin (n + 1)) :=
    fun A ↦ insert (Fin.castSuccEmb (e A).1) (A.1.map Fin.castSuccEmb)
  have hv_notU : ∀ A : ↥M₁, (e A).1 ∉ U := fun A hmem ↦ (mem_sdiff.mp (hTsub (e A).2)).2 hmem
  have hf_mem : ∀ A : ↥M₁, f A ∈ ℱ := fun A ↦ by
    have hins := mem_finTraceMemLast.mp (hM₁.1 A.2)
    have hnot_mem : Fin.castSuccEmb (e A).1 ∉ insert (Fin.last n) (A.1.map Fin.castSuccEmb) := by
      rw [mem_insert, not_or]; refine ⟨Fin.castSucc_ne_last _, fun hm ↦ ?_⟩
      obtain ⟨x, hxA, hxeq⟩ := mem_map.mp hm
      exact hv_notU A (mem_biUnion.mpr ⟨A.1, A.2, (Fin.castSuccEmb.injective hxeq) ▸ hxA⟩)
    have her : (insert (Fin.last n) (A.1.map Fin.castSuccEmb)).erase (Fin.last n) =
        A.1.map Fin.castSuccEmb := erase_insert fun hm ↦ by
      obtain ⟨x, _, hxeq⟩ := mem_map.mp hm; exact Fin.castSucc_ne_last x hxeq
    have hsh := hlc.insert_erase_mem (Fin.castSucc_lt_last (e A).1) hins (mem_insert_self _ _)
      hnot_mem
    rwa [her] at hsh
  have hf_disj : ∀ A B : ↥M₁, A ≠ B → Disjoint (f A) (f B) := fun A B hAB ↦ by
    have hene : (e A).1 ≠ (e B).1 := fun h ↦ hAB (e.injective (Subtype.ext h))
    have hA_notB : Fin.castSuccEmb (e A).1 ∉ B.1.map Fin.castSuccEmb := fun hm ↦ by
      obtain ⟨x, hxB, hxeq⟩ := mem_map.mp hm
      exact hv_notU A (mem_biUnion.mpr ⟨B.1, B.2, (Fin.castSuccEmb.injective hxeq) ▸ hxB⟩)
    have hB_notA : Fin.castSuccEmb (e B).1 ∉ A.1.map Fin.castSuccEmb := fun hm ↦ by
      obtain ⟨x, hxA, hxeq⟩ := mem_map.mp hm
      exact hv_notU B (mem_biUnion.mpr ⟨A.1, A.2, (Fin.castSuccEmb.injective hxeq) ▸ hxA⟩)
    rw [disjoint_insert_left, mem_insert, not_or, disjoint_insert_right]
    exact ⟨⟨fun h ↦ hene (Fin.castSuccEmb.injective h), hA_notB⟩, hB_notA,
      (disjoint_map Fin.castSuccEmb).mpr (hM₁.2 A.2 B.2 (Subtype.coe_ne_coe.mpr hAB))⟩
  have hf_inj : Function.Injective f := fun A B hEq ↦ by_contra fun hne ↦ by
    have hdisj := hf_disj A B hne
    rw [hEq, disjoint_self, bot_eq_empty] at hdisj; exact insert_ne_empty _ _ hdisj
  have hM' : IsSetMatching (M₁.attach.image f) ℱ := isSetMatching_iff.mpr
    ⟨image_subset_iff.mpr fun A _ ↦ hf_mem A, fun X hX Y hY hXY ↦ by
      obtain ⟨A, _, rfl⟩ := mem_image.mp hX; obtain ⟨B, _, rfl⟩ := mem_image.mp hY
      exact hf_disj A B fun h ↦ hXY (congrArg f h)⟩
  have hle := le_setMatchingNum_of_isSetMatching hM'
  rw [card_image_of_injective _ hf_inj, card_attach, hM₁card] at hle; omega

private lemma card_le_mul_choose_of_setMatchingNum_lt_fin :
    ∀ (n k s : ℕ) {ℱ : Finset (Finset (Fin n))},
      1 ≤ k → k * s ≤ n → (ℱ : Set (Finset (Fin n))).Sized k →
      setMatchingNum ℱ < s →
      #ℱ ≤ (s - 1) * (n - 1).choose (k - 1)
  | n, k, s, ℱ, hk, hn, hsz, hν => by
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · omega
    rcases eq_or_lt_of_le (by omega : 1 ≤ s) with rfl | hs2
    · have h0 : setMatchingNum ℱ = 0 := by omega
      rw [setMatchingNum_eq_zero_iff] at h0; simp [h0]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hM : IsSetMatching ℱ ℱ := isSetMatching_iff.mpr ⟨Subset.rfl, fun A hA B hB hne ↦ by
        obtain ⟨a, rfl⟩ := card_eq_one.mp (hsz hA); obtain ⟨b, rfl⟩ := card_eq_one.mp (hsz hB)
        rw [disjoint_singleton]; exact fun hab ↦ hne (hab ▸ rfl)⟩
      have := le_setMatchingNum_of_isSetMatching hM
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.mul_one]; omega
    · rcases eq_or_lt_of_le hn with hbase | hlt
      · subst hbase; exact frankl_matching_base hk hs_pos hsz hν
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : k * s ≤ m := by omega
        obtain ⟨ℱ', hlc, hsz', hcard', hν'⟩ := exists_isLeftCompressed_sized_setMatchingNum_le hsz
        have hνlt : setMatchingNum ℱ' < s := lt_of_le_of_lt hν' hν
        have hsplit := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℱ'
        have ih0 := card_le_mul_choose_of_setMatchingNum_lt_fin m k s hk hm
          (sized_finTraceNotMemLast hsz') (setMatchingNum_finTraceNotMemLast_lt hνlt)
        have ih1 := card_le_mul_choose_of_setMatchingNum_lt_fin m (k - 1) s (by omega)
          (le_trans (Nat.mul_le_mul_right s (Nat.sub_le k 1)) hm)
          (sized_finTraceMemLast hsz') (setMatchingNum_finTraceMemLast_lt hk hm hsz' hlc hνlt)
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.mul_pos hk hs_pos).trans_le hm)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
        have h1 : k' + 2 - 1 = k' + 1 := by omega
        have h2 : k' + 1 - 1 = k' := by omega
        have h3 : m' + 1 - 1 = m' := by omega
        have h4 : m' + 1 + 1 - 1 = m' + 1 := by omega
        rw [h1, h3] at ih0; rw [h1, h2, h3] at ih1
        rw [h1, h4, Nat.choose_succ_succ' m' k', Nat.mul_add]; omega

/-- **Frankl's 1987 Uniform Matching Inequality**: for any finite ground type `α`, if `1 ≤ k`,
`k * s ≤ Fintype.card α`, `ℱ : Finset (Finset α)` is `k`-uniform, and `setMatchingNum ℱ < s`,
then `#ℱ ≤ (s - 1) * (Fintype.card α - 1).choose (k - 1)`. -/
theorem card_le_mul_choose_of_setMatchingNum_lt {α : Type*} [Fintype α] {k s : ℕ}
    {ℱ : Finset (Finset α)} (hk : 1 ≤ k) (hn : k * s ≤ Fintype.card α)
    (hsz : (ℱ : Set (Finset α)).Sized k) (hν : setMatchingNum ℱ < s) :
    #ℱ ≤ (s - 1) * (Fintype.card α - 1).choose (k - 1) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let 𝒢 : Finset (Finset (Fin (Fintype.card α))) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin (Fintype.card α)))).Sized k := fun B hB ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    simpa [card_map] using hsz hA
  have hν𝒢 : setMatchingNum 𝒢 < s := by rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := (card_image_of_injective _ (map_injective e.toEmbedding)).symm
    _ ≤ (s - 1) * (Fintype.card α - 1).choose (k - 1) :=
        card_le_mul_choose_of_setMatchingNum_lt_fin (Fintype.card α) k s hk hn hsz𝒢 hν𝒢

end FranklMatching

/-! ### 3. Non-uniform Erdős–Kleitman extremal function and Frankl–Kupavskii family -/

section ErdosKleitmanAndFranklKupavskii

/-- The non-uniform Erdős–Kleitman extremal matching function `e(n, s)`: the maximum cardinality
of a set family `ℱ ⊆ Finset (Fin n)` satisfying `setMatchingNum ℱ < s`. -/
noncomputable def erdosKleitmanExtremal (n s : ℕ) : ℕ := by
  classical
  exact ((univ : Finset (Finset (Fin n))).powerset.filter
    (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ < s)).sup card

/-- Definitional unfolding of `Finset.erdosKleitmanExtremal`. -/
theorem erdosKleitmanExtremal_def (n s : ℕ)
    [DecidablePred fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ < s] :
    erdosKleitmanExtremal n s =
      ((univ : Finset (Finset (Fin n))).powerset.filter
        (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ < s)).sup card := by
  unfold erdosKleitmanExtremal
  congr

/-- Any family `ℱ` on `Fin n` with `setMatchingNum ℱ < s` satisfies
`#ℱ ≤ erdosKleitmanExtremal n s`. -/
theorem card_le_erdosKleitmanExtremal_fin {n s : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hν : setMatchingNum ℱ < s) : #ℱ ≤ erdosKleitmanExtremal n s := by
  classical
  rw [erdosKleitmanExtremal_def]
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hν⟩)

/-- Any family `ℱ` on an arbitrary finite ground type `α` of cardinality `n` with
`setMatchingNum ℱ < s` satisfies `#ℱ ≤ erdosKleitmanExtremal n s`. -/
theorem card_le_erdosKleitmanExtremal {α : Type*} [Fintype α] {n s : ℕ}
    (hn : Fintype.card α = n) {ℱ : Finset (Finset α)} (hν : setMatchingNum ℱ < s) :
    #ℱ ≤ erdosKleitmanExtremal n s := by
  classical
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let 𝒢 : Finset (Finset (Fin n)) := ℱ.image (Finset.map e.toEmbedding)
  have hν𝒢 : setMatchingNum 𝒢 < s := by rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := (card_image_of_injective _ (map_injective e.toEmbedding)).symm
    _ ≤ erdosKleitmanExtremal n s := card_le_erdosKleitmanExtremal_fin hν𝒢

/-- Whenever `1 ≤ s`, there exists a family `ℱ` on `Fin n` with `setMatchingNum ℱ < s` attaining
`#ℱ = erdosKleitmanExtremal n s`. -/
theorem exists_eq_erdosKleitmanExtremal (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ ℱ : Finset (Finset (Fin n)), setMatchingNum ℱ < s ∧ #ℱ = erdosKleitmanExtremal n s := by
  classical
  have hne : ((univ : Finset (Finset (Fin n))).powerset.filter
      (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ < s)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp; omega⟩⟩
  obtain ⟨ℱ, hℱ, hmax⟩ := exists_mem_eq_sup _ hne card
  rw [erdosKleitmanExtremal_def]
  exact ⟨ℱ, (mem_filter.mp hℱ).2, hmax.symm⟩

/-- Whenever `1 ≤ s`, there exists an upward-closed (`IsUpperSet`) and left-compressed
(`IsLeftCompressed`) family `ℱ` on `Fin n` with `setMatchingNum ℱ < s` attaining
`#ℱ = erdosKleitmanExtremal n s`. -/
theorem exists_isUpperSet_and_isLeftCompressed_eq_erdosKleitmanExtremal (n : ℕ) {s : ℕ}
    (hs : 1 ≤ s) :
    ∃ ℱ : Finset (Finset (Fin n)),
      setMatchingNum ℱ < s ∧ #ℱ = erdosKleitmanExtremal n s ∧
      IsUpperSet (ℱ : Set (Finset (Fin n))) ∧ IsLeftCompressed ℱ := by
  obtain ⟨ℱ₀, hν₀, hcard₀⟩ := exists_eq_erdosKleitmanExtremal n hs
  obtain ⟨ℱ, hν, hcard, hus, hlc⟩ := exists_isUpperSet_and_isLeftCompressed_setMatchingNum_le ℱ₀
  exact ⟨ℱ, lt_of_le_of_lt hν hν₀, hcard.trans hcard₀, hus, hlc⟩

/-- The Frankl–Kupavskii candidate extremal family `ℱ(s, m, ℓ)` on `Fin (s * m + s - ℓ)`:
all subsets `P` satisfying `m + 1 ≤ #P + #(P ∩ finInitialSegment (s * m + s - ℓ) (ℓ - 1))`. -/
def franklKupavskiiFamily (s m ℓ : ℕ) : Finset (Finset (Fin (s * m + s - ℓ))) :=
  (univ : Finset (Finset (Fin (s * m + s - ℓ)))).filter fun P ↦
    m + 1 ≤ #P + #(P ∩ finInitialSegment (s * m + s - ℓ) (ℓ - 1))

/-- Definitional unfolding of `Finset.franklKupavskiiFamily`. -/
theorem franklKupavskiiFamily_def (s m ℓ : ℕ) :
    franklKupavskiiFamily s m ℓ =
      (univ : Finset (Finset (Fin (s * m + s - ℓ)))).filter fun P ↦
        m + 1 ≤ #P + #(P ∩ finInitialSegment (s * m + s - ℓ) (ℓ - 1)) := by
  unfold franklKupavskiiFamily
  rfl

/-- Membership characterization for `Finset.franklKupavskiiFamily`. -/
@[simp, grind =]
theorem mem_franklKupavskiiFamily {s m ℓ : ℕ} {P : Finset (Fin (s * m + s - ℓ))} :
    P ∈ franklKupavskiiFamily s m ℓ ↔
      m + 1 ≤ #P + #(P ∩ finInitialSegment (s * m + s - ℓ) (ℓ - 1)) := by
  simp [franklKupavskiiFamily_def]

/-- `franklKupavskiiFamily s m ℓ` is upward-closed (`IsUpperSet`). -/
theorem isUpperSet_franklKupavskiiFamily (s m ℓ : ℕ) :
    IsUpperSet (franklKupavskiiFamily s m ℓ : Set (Finset (Fin (s * m + s - ℓ)))) := by
  rw [coe_isUpperSet_iff]
  intro P Q hP hPQ
  rw [mem_franklKupavskiiFamily] at hP ⊢
  exact hP.trans (Nat.add_le_add (card_le_card hPQ)
    (card_le_card (inter_subset_inter_right hPQ)))

/-- `franklKupavskiiFamily s m ℓ` is left-compressed (`IsLeftCompressed`). -/
theorem isLeftCompressed_franklKupavskiiFamily (s m ℓ : ℕ) :
    IsLeftCompressed (franklKupavskiiFamily s m ℓ) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij P hP hj hi
  rw [mem_franklKupavskiiFamily] at hP ⊢
  let I := finInitialSegment (s * m + s - ℓ) (ℓ - 1)
  have hcard : #(insert i (P.erase j)) = #P := by
    rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_add_one hj]
  have hinter : #(P ∩ I) ≤ #(insert i (P.erase j) ∩ I) := by
    by_cases hjI : j ∈ I
    · have hiI : i ∈ I := mem_finInitialSegment.mpr (lt_trans hij (mem_finInitialSegment.mp hjI))
      have heq : insert i (P.erase j) ∩ I = insert i ((P ∩ I).erase j) := by
        ext x; simp only [mem_inter, mem_insert, mem_erase]
        exact ⟨fun ⟨hx, hxI⟩ ↦ hx.elim Or.inl fun ⟨hxj, hxP⟩ ↦ Or.inr ⟨hxj, hxP, hxI⟩,
          fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hiI⟩)
            fun ⟨hxj, hxP, hxI⟩ ↦ ⟨Or.inr ⟨hxj, hxP⟩, hxI⟩⟩
      rw [heq, card_insert_of_notMem (fun hm ↦ hi (mem_inter.mp (mem_of_mem_erase hm)).1),
        card_erase_add_one (mem_inter.mpr ⟨hj, hjI⟩)]
    · refine card_le_card fun x hx ↦ ?_
      obtain ⟨hxP, hxI⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hjI (h ▸ hxI), hxP⟩), hxI⟩
  dsimp only [I] at hinter; omega

/-- Whenever `1 ≤ ℓ`, `ℓ ≤ s`, and `1 ≤ m`, the matching number of `franklKupavskiiFamily s m ℓ`
is strictly less than `s` (by the dual vertex-weight argument). -/
theorem setMatchingNum_franklKupavskiiFamily_lt {s m ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓs : ℓ ≤ s)
    (hm : 1 ≤ m) :
    setMatchingNum (franklKupavskiiFamily s m ℓ) < s := by
  have hs_pos : 1 ≤ s := hℓ₁.trans hℓs
  let n := s * m + s - ℓ
  let I := finInitialSegment n (ℓ - 1)
  let w : Fin n → ℕ := fun x ↦ 1 + if x ∈ I then 1 else 0
  have hP_wt : ∀ P : Finset (Fin n), #P + #(P ∩ I) = ∑ x ∈ P, w x := fun P ↦ by
    dsimp only [w]
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
    congr 2
  have hI_le_n : ℓ - 1 ≤ n := by have := Nat.le_mul_of_pos_right s hm; dsimp [n]; omega
  have htot_wt : ∑ x : Fin n, w x = s * (m + 1) - 1 := by
    have h1 := hP_wt (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin, univ_inter, card_finInitialSegment_of_le hI_le_n] at h1
    have := Nat.le_mul_of_pos_right s hm; have : s * (m + 1) = s * m + s := by ring
    dsimp [n] at h1 ⊢; omega
  by_contra hnot
  obtain ⟨Mfull, hMfull, hMfull_card⟩ :=
    exists_isSetMatching_card_eq_setMatchingNum (franklKupavskiiFamily s m ℓ)
  obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq (by omega : s ≤ #Mfull)
  have hM : IsSetMatching M (franklKupavskiiFamily s m ℓ) := hMfull.subset hMsub
  have hM_wt : s * (m + 1) ≤ ∑ x : Fin n, w x := calc
    s * (m + 1) = #M * (m + 1) := by rw [hMcard]
    _ = ∑ _P ∈ M, (m + 1) := by simp
    _ ≤ ∑ P ∈ M, ∑ x ∈ P, w x := sum_le_sum fun P hPM ↦ by
        rw [← hP_wt P]; exact mem_franklKupavskiiFamily.mp (hM.1 hPM)
    _ = ∑ x ∈ M.biUnion id, w x := (sum_biUnion fun A hA B hB hne ↦ hM.2 hA hB hne).symm
    _ ≤ ∑ x : Fin n, w x := sum_le_sum_of_subset (subset_univ _)
  rw [htot_wt] at hM_wt
  have hpos : 0 < s * (m + 1) := Nat.mul_pos hs_pos (Nat.succ_pos m)
  omega

/-- The Frankl–Kupavskii family yields the lower bound
`#(franklKupavskiiFamily s m ℓ) ≤ erdosKleitmanExtremal (s * m + s - ℓ) s`. -/
theorem card_franklKupavskiiFamily_le_erdosKleitmanExtremal {s m ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ)
    (hℓs : ℓ ≤ s) (hm : 1 ≤ m) :
    #(franklKupavskiiFamily s m ℓ) ≤ erdosKleitmanExtremal (s * m + s - ℓ) s :=
  card_le_erdosKleitmanExtremal_fin (setMatchingNum_franklKupavskiiFamily_lt hℓ₁ hℓs hm)

/-- **Frankl–Kupavskii Matching Conjecture** (2021): for every `s ≥ 2`, `m ≥ 1`, and
`1 ≤ ℓ ≤ ⌈s / 2⌉` (equivalently `2 * ℓ ≤ s + 1`),
`erdosKleitmanExtremal (s * m + s - ℓ) s = #(franklKupavskiiFamily s m ℓ)`. -/
def FranklKupavskiiMatchingConjecture : Prop :=
  ∀ ⦃s m ℓ : ℕ⦄, 2 ≤ s → 1 ≤ m → 1 ≤ ℓ → 2 * ℓ ≤ s + 1 →
    erdosKleitmanExtremal (s * m + s - ℓ) s = #(franklKupavskiiFamily s m ℓ)

/-- Definitional unfolding of `Finset.FranklKupavskiiMatchingConjecture`. -/
theorem franklKupavskiiMatchingConjecture_def :
    FranklKupavskiiMatchingConjecture ↔
      ∀ ⦃s m ℓ : ℕ⦄, 2 ≤ s → 1 ≤ m → 1 ≤ ℓ → 2 * ℓ ≤ s + 1 →
        erdosKleitmanExtremal (s * m + s - ℓ) s = #(franklKupavskiiFamily s m ℓ) := Iff.rfl

/-- Characterization of `Finset.FranklKupavskiiMatchingConjecture` as the matching upper bound
`erdosKleitmanExtremal (s * m + s - ℓ) s ≤ #(franklKupavskiiFamily s m ℓ)`. -/
@[simp]
theorem franklKupavskiiMatchingConjecture_iff :
    FranklKupavskiiMatchingConjecture ↔
      ∀ ⦃s m ℓ : ℕ⦄, 2 ≤ s → 1 ≤ m → 1 ≤ ℓ → 2 * ℓ ≤ s + 1 →
        erdosKleitmanExtremal (s * m + s - ℓ) s ≤ #(franklKupavskiiFamily s m ℓ) :=
  ⟨fun h s m ℓ hs hm hℓ h2ℓ ↦ (h hs hm hℓ h2ℓ).le, fun h s m ℓ hs hm hℓ h2ℓ ↦
    le_antisymm (h hs hm hℓ h2ℓ)
      (card_franklKupavskiiFamily_le_erdosKleitmanExtremal hℓ (by omega) hm)⟩

end ErdosKleitmanAndFranklKupavskii

/-! ### 4. Concrete nontrivial witnesses -/

section Witnesses

private lemma isSetMatching_triple {α : Type*} [DecidableEq α] {A B C : Finset α}
    {ℱ : Finset (Finset α)} (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hC : C ∈ ℱ)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    IsSetMatching ({A, B, C} : Finset (Finset α)) ℱ := by
  rw [isSetMatching_def]
  refine ⟨insert_subset hA (insert_subset hB (singleton_subset_iff.mpr hC)), ?_⟩
  rw [coe_insert, coe_insert, coe_singleton]
  refine (Set.pairwiseDisjoint_singleton C id).insert (fun _ hx _ ↦ ?_) |>.insert
    fun _ hx _ ↦ ?_
  · exact (Set.mem_singleton_iff.mp hx) ▸ hBC
  · rcases hx with rfl | hx
    · exact hAB
    · exact (Set.mem_singleton_iff.mp hx) ▸ hAC

private lemma erdosKleitmanExtremal_four_three_le : erdosKleitmanExtremal 4 3 ≤ 12 := by
  obtain ⟨ℱ, hν, hcard⟩ := exists_eq_erdosKleitmanExtremal 4 (by decide : 1 ≤ 3)
  rw [← hcard]
  by_cases h0 : ∅ ∈ ℱ
  · let ℱ' := ℱ.erase ∅
    have hint : (ℱ' : Set (Finset (Fin 4))).Intersecting := fun A hA B hB hdisj ↦ by
      obtain ⟨hAne, hAℱ⟩ := mem_erase.mp (mem_coe.mp hA)
      obtain ⟨hBne, hBℱ⟩ := mem_erase.mp (mem_coe.mp hB)
      have hAB : A ≠ B := fun h ↦ hAne (disjoint_self.mp (h ▸ hdisj))
      have hM := isSetMatching_triple h0 hAℱ hBℱ (disjoint_empty_left A)
        (disjoint_empty_left B) hdisj
      have hcardM : #({∅, A, B} : Finset (Finset (Fin 4))) = 3 := by
        rw [card_insert_of_notMem, card_pair hAB]; simp [hAne.symm, hBne.symm]
      have hle := le_setMatchingNum_of_isSetMatching hM; rw [hcardM] at hle; omega
    have hcard_le : 2 * #ℱ' ≤ 2 ^ Fintype.card (Fin 4) := hint.card_le
    rw [Fintype.card_fin] at hcard_le
    have hℱ_eq : #ℱ = #ℱ' + 1 := by
      rw [← insert_erase h0, card_insert_of_notMem (notMem_erase _ _)]
    omega
  · let ℱ₁ := ℱ.filter fun A ↦ #A = 1
    let ℱ₂ := ℱ.filter fun A ↦ 2 ≤ #A
    have hpart : #ℱ = #ℱ₁ + #ℱ₂ := by
      have hdisj : Disjoint ℱ₁ ℱ₂ := disjoint_left.mpr fun A h₁ h₂ ↦ by
        have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega
      have hunion : ℱ₁ ∪ ℱ₂ = ℱ := by
        ext A; simp only [mem_union, mem_filter, ℱ₁, ℱ₂]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hA ↦ ?_⟩
        have hpos : 1 ≤ #A := card_pos.mpr (nonempty_iff_ne_empty.mpr fun h ↦ h0 (h ▸ hA))
        rcases eq_or_lt_of_le hpos with h1 | h2
        · exact Or.inl ⟨hA, h1.symm⟩
        · exact Or.inr ⟨hA, h2⟩
      rw [← hunion, card_union_of_disjoint hdisj]
    have hℱ₁_le : #ℱ₁ ≤ 2 := by
      have hM : IsSetMatching ℱ₁ ℱ := isSetMatching_iff.mpr
        ⟨filter_subset _ _, fun A hA B hB hne ↦ by
          obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
          obtain ⟨b, rfl⟩ := card_eq_one.mp (mem_filter.mp hB).2
          rw [disjoint_singleton]; exact fun h ↦ hne (h ▸ rfl)⟩
      have := le_setMatchingNum_of_isSetMatching hM; omega
    let U₂ : Finset (Finset (Fin 4)) := univ.filter fun A : Finset (Fin 4) ↦ 2 ≤ #A
    have hU₂_card : #U₂ = 11 := by decide
    have hℱ₂_sub : ℱ₂ ⊆ U₂ := fun A hA ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2⟩
    rcases Nat.lt_or_ge #ℱ₁ 2 with h1 | h2
    · have := (card_le_card hℱ₂_sub).trans_eq hU₂_card; omega
    · obtain ⟨A, B, hAB, hpair⟩ := card_eq_two.mp (by omega : #ℱ₁ = 2)
      have hA_mem : A ∈ ℱ₁ := hpair.symm ▸ mem_insert_self A {B}
      have hB_mem : B ∈ ℱ₁ := hpair.symm ▸ mem_insert_of_mem (mem_singleton_self B)
      have hdisjAB : Disjoint A B := by
        obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_filter.mp hA_mem).2
        obtain ⟨b, rfl⟩ := card_eq_one.mp (mem_filter.mp hB_mem).2
        rw [disjoint_singleton]; exact fun h ↦ hAB (h ▸ rfl)
      let C : Finset (Fin 4) := univ \ (A ∪ B)
      have hC_card : #C = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_union_of_disjoint hdisjAB, (mem_filter.mp hA_mem).2, (mem_filter.mp hB_mem).2]
      have hC_not : C ∉ ℱ₂ := fun hC ↦ by
        have hCA : C ≠ A := fun h ↦ by rw [h, (mem_filter.mp hA_mem).2] at hC_card; omega
        have hCB : C ≠ B := fun h ↦ by rw [h, (mem_filter.mp hB_mem).2] at hC_card; omega
        have hM := isSetMatching_triple (mem_filter.mp hA_mem).1 (mem_filter.mp hB_mem).1
          (mem_filter.mp hC).1 hdisjAB (disjoint_sdiff_self_right.mono_left subset_union_left)
          (disjoint_sdiff_self_right.mono_left subset_union_right)
        have hcardM : #({A, B, C} : Finset (Finset (Fin 4))) = 3 := by
          rw [card_insert_of_notMem, card_pair hCB.symm]; simp [hAB, hCA.symm]
        have hle := le_setMatchingNum_of_isSetMatching hM; rw [hcardM] at hle; omega
      have hle₂ : #ℱ₂ ≤ 10 := calc
        #ℱ₂ ≤ #(U₂.erase C) := card_le_card fun X hX ↦
            mem_erase.mpr ⟨fun h ↦ hC_not (h ▸ hX), hℱ₂_sub hX⟩
        _ = #U₂ - 1 := card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by omega⟩)
        _ = 10 := by rw [hU₂_card]
      omega

/-- Concrete `[Nontrivial]` witnesses on `Fin 6` and `Fin 4`:
1. On `Fin 6`, `finMatchingStar 6 2 1` is `2`-uniform with `setMatchingNum < 2`, attaining equality
   `#(finMatchingStar 6 2 1) = (2 - 1) * (6 - 1).choose (2 - 1) = 5` in Frankl's bound.
2. On `Fin 4`, `franklKupavskiiFamily 3 1 2` is upward-closed and left-compressed, has
   `setMatchingNum < 3`, and attains `erdosKleitmanExtremal (3 * 1 + 3 - 2) 3 = 12`. -/
theorem exists_nontrivial_erdosKleitmanMatching_witnesses :
    Nontrivial (Fin 6) ∧
      (finMatchingStar 6 2 1 : Set (Finset (Fin 6))).Sized 2 ∧
      setMatchingNum (finMatchingStar 6 2 1) < 2 ∧
      #(finMatchingStar 6 2 1) = (2 - 1) * (Fintype.card (Fin 6) - 1).choose (2 - 1) ∧
      Nontrivial (Fin 4) ∧
      IsUpperSet (franklKupavskiiFamily 3 1 2 : Set (Finset (Fin 4))) ∧
      IsLeftCompressed (franklKupavskiiFamily 3 1 2) ∧
      setMatchingNum (franklKupavskiiFamily 3 1 2) < 3 ∧
      #(franklKupavskiiFamily 3 1 2) = 12 ∧
      erdosKleitmanExtremal (3 * 1 + 3 - 2) 3 = #(franklKupavskiiFamily 3 1 2) := by
  have hlt6 : setMatchingNum (finMatchingStar 6 2 1) < 2 :=
    Nat.lt_succ_of_le (setMatchingNum_finMatchingStar_le 6 2 1)
  have hcard6 : #(finMatchingStar 6 2 1) =
      (2 - 1) * (Fintype.card (Fin 6) - 1).choose (2 - 1) := by
    rw [card_finMatchingStar]
    decide
  have hcard4 : #(franklKupavskiiFamily 3 1 2) = 12 := by
    rw [franklKupavskiiFamily_def]
    decide
  have hekm4 : erdosKleitmanExtremal (3 * 1 + 3 - 2) 3 = #(franklKupavskiiFamily 3 1 2) := by
    refine le_antisymm ?_ (card_franklKupavskiiFamily_le_erdosKleitmanExtremal
      (by decide) (by decide) (by decide))
    rw [hcard4]
    exact erdosKleitmanExtremal_four_three_le
  exact ⟨inferInstance, sized_finMatchingStar 6 2 1, hlt6, hcard6, inferInstance,
    isUpperSet_franklKupavskiiFamily 3 1 2, isLeftCompressed_franklKupavskiiFamily 3 1 2,
    setMatchingNum_franklKupavskiiFamily_lt (by decide) (by decide) (by decide), hcard4, hekm4⟩

end Witnesses

end Finset
