module

public import PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Two-Row Normalization of `10 × 10` Intercalate Matrices in `Fin 16`

Every `10 × 10` intercalate matrix with entries in `Fin 16` admits two distinct rows sharing an even
number `2k ∈ {6, 8, 10}` of colors equal to the global maximum over all pairs of distinct rows, and
can be normalized via row, column, and color permutations so that row `0` is `(0, 1, ..., 9)` and
row `1` consists of `k` swapped pairs `(1, 0, 3, 2, ..., 2k - 1, 2k - 2)` followed by
`(10, ..., 19 - 2k)`.

## Main declarations

* `Matrix.exists_canonical_two_rows_ten_sixteen`: normalizes the first two rows and global pairwise
  row-intersection bound `2k ∈ {6, 8, 10}` of any `10 × 10` intercalate matrix over `Fin 16`.

## Source notes

None.
-/

public section

namespace Matrix

section TwoRowNormalization

private def rowInter (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (i₁ i₂ : Fin 10) : ℕ :=
  (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card

private theorem rowInter_submatrix (M : Matrix (Fin 10) (Fin 10) (Fin 16))
    (p q : Equiv.Perm (Fin 10)) (i₁ i₂ : Fin 10) :
    rowInter (M.submatrix p q) i₁ i₂ = rowInter M (p i₁) (p i₂) := by
  dsimp [rowInter]
  have himg : ∀ i : Fin 10, Finset.univ.image ((M.submatrix p q) i) =
      Finset.univ.image (M (p i)) := fun i ↦ by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Matrix.submatrix_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨q j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨q.symm j, by simp [hj]⟩⟩
  rw [himg i₁, himg i₂]

private theorem rowInter_map (M : Matrix (Fin 10) (Fin 10) (Fin 16))
    (σ : Equiv.Perm (Fin 16)) (i₁ i₂ : Fin 10) :
    rowInter (M.map σ) i₁ i₂ = rowInter M i₁ i₂ := by
  dsimp [rowInter]
  have himg : (Finset.univ.image ((M.map σ) i₁) ∩ Finset.univ.image ((M.map σ) i₂)) =
      (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).image σ := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Matrix.map_apply]
    constructor
    · rintro ⟨⟨j₁, h₁⟩, ⟨j₂, h₂⟩⟩
      exact ⟨M i₁ j₁, ⟨⟨j₁, rfl⟩, ⟨j₂, σ.injective (h₂.trans h₁.symm)⟩⟩, h₁⟩
    · rintro ⟨d, ⟨⟨j₁, rfl⟩, ⟨j₂, h₂⟩⟩, rfl⟩
      exact ⟨⟨j₁, rfl⟩, ⟨j₂, congrArg σ h₂⟩⟩
  rw [himg, Finset.card_image_of_injective _ σ.injective]

private theorem rowInter_le_ten {M : Matrix (Fin 10) (Fin 10) (Fin 16)} (hM : M.IsIntercalate)
    (i₁ i₂ : Fin 10) : rowInter M i₁ i₂ ≤ 10 := by
  dsimp [rowInter]
  calc
    (Finset.univ.image (M i₁) ∩ Finset.univ.image (M i₂)).card
      ≤ (Finset.univ.image (M i₁)).card := Finset.card_le_card Finset.inter_subset_left
    _ = 10 := by
      rw [Finset.card_image_of_injective _ (hM.inj_row i₁), Finset.card_univ]
      rfl

private theorem quad_bound (m : ℕ) (hm : m ≤ 10) : 13 * m ≤ m * m + 42 := by
  match m with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => omega
  | 6 => omega
  | 7 => omega
  | 8 => omega
  | 9 => omega
  | 10 => omega
  | _ + 11 => omega

private theorem exists_pair_rowInter_ge_six {N : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hI : N.IsIntercalate) :
    ∃ i₁ i₂ : Fin 10, i₁ ≠ i₂ ∧ 6 ≤ rowInter N i₁ i₂ := by
  by_contra hnot
  have hall : ∀ i₁ i₂ : Fin 10, i₁ ≠ i₂ → rowInter N i₁ i₂ ≤ 5 := fun i₁ i₂ hne ↦ by
    by_contra hgt
    exact hnot ⟨i₁, i₂, hne, by omega⟩
  let ind (i : Fin 10) (c : Fin 16) : ℕ := if c ∈ Finset.univ.image (N i) then 1 else 0
  have hrow_sum : ∀ i : Fin 10, Finset.univ.sum (fun c : Fin 16 ↦ ind i c) = 10 := fun i ↦ by
    have hfilt : Finset.univ.filter (fun c : Fin 16 ↦ c ∈ Finset.univ.image (N i)) =
        Finset.univ.image (N i) := by
      ext c
      simp
    have h1 : (Finset.univ.filter (fun c : Fin 16 ↦ c ∈ Finset.univ.image (N i))).card =
        Finset.univ.sum (fun c : Fin 16 ↦ ind i c) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← h1, hfilt, Finset.card_image_of_injective _ (hI.inj_row i), Finset.card_univ]
    rfl
  let occ (c : Fin 16) : ℕ := Finset.univ.sum (fun i : Fin 10 ↦ ind i c)
  have hocc_le : ∀ c : Fin 16, occ c ≤ 10 := fun c ↦ by
    calc
      occ c ≤ Finset.univ.sum (fun _ : Fin 10 ↦ 1) := Finset.sum_le_sum fun i _ ↦ by
        dsimp [ind]
        by_cases h : c ∈ Finset.univ.image (N i)
        · simp [h]
        · simp [h]
      _ = 10 := by simp
  have hsum_occ : Finset.univ.sum occ = 100 := by
    dsimp [occ]
    rw [Finset.sum_comm]
    simp only [hrow_sum]
    simp
  have hocc_sq : ∀ c : Fin 16, occ c * occ c =
      Finset.univ.sum (fun i₁ : Fin 10 ↦ Finset.univ.sum (fun i₂ : Fin 10 ↦
        if c ∈ Finset.univ.image (N i₁) ∩ Finset.univ.image (N i₂) then 1 else 0)) := fun c ↦ by
    dsimp [occ]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    dsimp [ind]
    simp only [Finset.mem_inter]
    by_cases h1 : c ∈ Finset.univ.image (N i₁)
    · by_cases h2 : c ∈ Finset.univ.image (N i₂)
      · simp [h1, h2]
      · simp [h1, h2]
    · by_cases h2 : c ∈ Finset.univ.image (N i₂)
      · simp [h1, h2]
      · simp [h1, h2]
  have hinter_sum : ∀ i₁ i₂ : Fin 10,
      Finset.univ.sum (fun c : Fin 16 ↦
        if c ∈ Finset.univ.image (N i₁) ∩ Finset.univ.image (N i₂) then 1 else 0) =
      rowInter N i₁ i₂ := fun i₁ i₂ ↦ by
    dsimp [rowInter]
    have hfilt : Finset.univ.filter
        (fun c : Fin 16 ↦ c ∈ Finset.univ.image (N i₁) ∩ Finset.univ.image (N i₂)) =
        Finset.univ.image (N i₁) ∩ Finset.univ.image (N i₂) := by
      ext c
      simp
    have h1 : (Finset.univ.filter
        (fun c : Fin 16 ↦ c ∈ Finset.univ.image (N i₁) ∩ Finset.univ.image (N i₂))).card =
        Finset.univ.sum (fun c : Fin 16 ↦
          if c ∈ Finset.univ.image (N i₁) ∩ Finset.univ.image (N i₂) then 1 else 0) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← h1, hfilt]
  have htot_eq : Finset.univ.sum (fun c : Fin 16 ↦ occ c * occ c) =
      Finset.univ.sum (fun i₁ : Fin 10 ↦ Finset.univ.sum (fun i₂ : Fin 10 ↦ rowInter N i₁ i₂)) := by
    simp only [hocc_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i₂ _ ↦ hinter_sum i₁ i₂
  have hlb : Finset.univ.sum (fun c : Fin 16 ↦ 13 * occ c) ≤
      Finset.univ.sum (fun c : Fin 16 ↦ (occ c * occ c + 42)) :=
    Finset.sum_le_sum fun c _ ↦ quad_bound (occ c) (hocc_le c)
  rw [← Finset.mul_sum, hsum_occ, Finset.sum_add_distrib] at hlb
  have hc42 : Finset.univ.sum (fun _ : Fin 16 ↦ (42 : ℕ)) = 672 := by simp
  rw [hc42, htot_eq] at hlb
  have hub : Finset.univ.sum (fun i₁ : Fin 10 ↦ Finset.univ.sum (fun i₂ : Fin 10 ↦
      rowInter N i₁ i₂)) ≤
      Finset.univ.sum (fun i₁ : Fin 10 ↦ Finset.univ.sum (fun i₂ : Fin 10 ↦
        if i₁ = i₂ then 10 else 5)) :=
    Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ by
      by_cases h : i₁ = i₂
      · subst h
        simp only [↓reduceIte]
        exact rowInter_le_ten hI i₁ i₁
      · simp only [h, ↓reduceIte]
        exact hall i₁ i₂ h
  have hc550 : Finset.univ.sum (fun i₁ : Fin 10 ↦ Finset.univ.sum (fun i₂ : Fin 10 ↦
      if i₁ = i₂ then (10 : ℕ) else 5)) = 550 := by
    have hinner : ∀ i₁ : Fin 10, Finset.univ.sum (fun i₂ : Fin 10 ↦
        if i₁ = i₂ then (10 : ℕ) else 5) = 55 := fun i₁ ↦ by
      have hsplit : (fun i₂ : Fin 10 ↦ if i₁ = i₂ then (10 : ℕ) else 5) =
          fun i₂ : Fin 10 ↦ 5 + if i₁ = i₂ then 5 else 0 := by
        funext i₂
        by_cases h : i₁ = i₂
        · simp [h]
        · simp [h]
      rw [hsplit, Finset.sum_add_distrib]
      simp
    simp [hinner]
  rw [hc550] at hub
  omega

private theorem exists_max_rowInter {N : Matrix (Fin 10) (Fin 10) (Fin 16)}
    (hI : N.IsIntercalate) :
    ∃ (k : ℕ) (i₀ i₁ : Fin 10),
      (k = 3 ∨ k = 4 ∨ k = 5) ∧ i₀ ≠ i₁ ∧ rowInter N i₀ i₁ = 2 * k ∧
      ∀ i i' : Fin 10, i ≠ i' → rowInter N i i' ≤ 2 * k := by
  by_cases h10 : ∃ i₀ i₁ : Fin 10, i₀ ≠ i₁ ∧ rowInter N i₀ i₁ = 10
  · obtain ⟨i₀, i₁, hne, heq⟩ := h10
    exact ⟨5, i₀, i₁, Or.inr (Or.inr rfl), hne, heq, fun i i' _ ↦ rowInter_le_ten hI i i'⟩
  · have hle8 : ∀ i i' : Fin 10, i ≠ i' → rowInter N i i' ≤ 8 := fun i i' hne ↦ by
      have hle10 := rowInter_le_ten hI i i'
      obtain ⟨m, hm⟩ := hI.even_card_rowInter hne
      change rowInter N i i' = m + m at hm
      have hne10 : rowInter N i i' ≠ 10 := fun h ↦ h10 ⟨i, i', hne, h⟩
      omega
    by_cases h8 : ∃ i₀ i₁ : Fin 10, i₀ ≠ i₁ ∧ rowInter N i₀ i₁ = 8
    · obtain ⟨i₀, i₁, hne, heq⟩ := h8
      exact ⟨4, i₀, i₁, Or.inr (Or.inl rfl), hne, heq, hle8⟩
    · have hle6 : ∀ i i' : Fin 10, i ≠ i' → rowInter N i i' ≤ 6 := fun i i' hne ↦ by
        have hb := hle8 i i' hne
        obtain ⟨m, hm⟩ := hI.even_card_rowInter hne
        change rowInter N i i' = m + m at hm
        have hne8 : rowInter N i i' ≠ 8 := fun h ↦ h8 ⟨i, i', hne, h⟩
        omega
      obtain ⟨i₀, i₁, hne, hge6⟩ := exists_pair_rowInter_ge_six hI
      have hle := hle6 i₀ i₁ hne
      exact ⟨3, i₀, i₁, Or.inl rfl, hne, by omega, hle6⟩

private theorem exists_invol_enum {m : ℕ} (s : Finset (Fin 10)) (hs : s.card = 2 * m)
    (τ : Fin 10 → Fin 10) (hmem : ∀ x ∈ s, τ x ∈ s)
    (hinv : ∀ x ∈ s, τ (τ x) = x) (hne : ∀ x ∈ s, τ x ≠ x) :
    ∃ f : Fin (2 * m) → Fin 10, Function.Injective f ∧ (∀ idx, f idx ∈ s) ∧
      ∀ t (ht : t < m), f ⟨2 * t + 1, by omega⟩ = τ (f ⟨2 * t, by omega⟩) := by
  induction m generalizing s with
  | zero =>
    exact ⟨fun idx ↦ Fin.elim0 idx, fun idx ↦ Fin.elim0 idx, fun idx ↦ Fin.elim0 idx,
      fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | succ m ih =>
    have hpos : 0 < s.card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    let s' := (s.erase b).erase (τ b)
    have htb_mem : τ b ∈ s := hmem b hb
    have htb_ne : τ b ≠ b := hne b hb
    have htb_erase : τ b ∈ s.erase b := Finset.mem_erase.mpr ⟨htb_ne, htb_mem⟩
    have hs'_card : s'.card = 2 * m := by
      have h1 : (s.erase b).card + 1 = s.card := Finset.card_erase_add_one hb
      have h2 : s'.card + 1 = (s.erase b).card := Finset.card_erase_add_one htb_erase
      omega
    have hs'_mem : ∀ x ∈ s', τ x ∈ s' := fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hx_tb, hx_er⟩
      rcases Finset.mem_erase.mp hx_er with ⟨hx_b, hx_s⟩
      refine Finset.mem_erase.mpr ⟨fun htx ↦ hx_b ?_, Finset.mem_erase.mpr
        ⟨fun htx ↦ hx_tb ?_, hmem x hx_s⟩⟩
      · have h1 := congrArg τ htx
        rwa [hinv x hx_s, hinv b hb] at h1
      · have h1 := congrArg τ htx
        rwa [hinv x hx_s] at h1
    obtain ⟨f', hf'_inj, hf'_mem, hf'_pair⟩ := ih s' hs'_card hs'_mem
      (fun x hx ↦ hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      (fun x hx ↦ hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    let f : Fin (2 * (m + 1)) → Fin 10 := fun idx ↦
      if h : idx.val < 2 * m then f' ⟨idx.val, h⟩
      else if idx.val = 2 * m then b else τ b
    refine ⟨f, fun i₁ i₂ heq ↦ ?_, fun idx ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only [f] at heq
      by_cases h1 : i₁.val < 2 * m
      · by_cases h2 : i₂.val < 2 * m
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (by simpa using congrArg Fin.val (hf'_inj heq))
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hm1 := hf'_mem ⟨i₁.val, h1⟩
          rcases Finset.mem_erase.mp hm1 with ⟨hne_tb, her⟩
          rcases Finset.mem_erase.mp her with ⟨hne_b, _⟩
          by_cases he2 : i₂.val = 2 * m
          · simp only [he2, ↓reduceIte] at heq
            exact absurd heq hne_b
          · simp only [he2, ↓reduceIte] at heq
            exact absurd heq hne_tb
      · by_cases h2 : i₂.val < 2 * m
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hm2 := hf'_mem ⟨i₂.val, h2⟩
          rcases Finset.mem_erase.mp hm2 with ⟨hne_tb, her⟩
          rcases Finset.mem_erase.mp her with ⟨hne_b, _⟩
          by_cases he1 : i₁.val = 2 * m
          · simp only [he1, ↓reduceIte] at heq
            exact absurd heq.symm hne_b
          · simp only [he1, ↓reduceIte] at heq
            exact absurd heq.symm hne_tb
        · simp only [h1, h2, ↓reduceDIte] at heq
          by_cases he1 : i₁.val = 2 * m
          · by_cases he2 : i₂.val = 2 * m
            · exact Fin.ext (by omega)
            · simp only [he1, he2, ↓reduceIte] at heq
              exact absurd heq.symm htb_ne
          · by_cases he2 : i₂.val = 2 * m
            · simp only [he1, he2, ↓reduceIte] at heq
              exact absurd heq htb_ne
            · exact Fin.ext (by omega)
    · dsimp only [f]
      by_cases h1 : idx.val < 2 * m
      · simp only [h1, ↓reduceDIte]
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hf'_mem ⟨idx.val, h1⟩))
      · simp only [h1, ↓reduceDIte]
        by_cases he : idx.val = 2 * m
        · simp only [he, ↓reduceIte]
          exact hb
        · simp only [he, ↓reduceIte]
          exact htb_mem
    · dsimp only [f]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · have h1 : 2 * t + 1 < 2 * m := by omega
        have h0 : 2 * t < 2 * m := by omega
        simp only [h1, h0, ↓reduceDIte]
        exact hf'_pair t hlt
      · subst heq
        have h1 : ¬ (2 * t + 1 < 2 * t) := by omega
        have h0 : ¬ (2 * t < 2 * t) := by omega
        have he1 : 2 * t + 1 ≠ 2 * t := by omega
        simp only [h1, h0, ↓reduceDIte, he1, ↓reduceIte]

private theorem enum_finset_fin {n : ℕ} (s : Finset (Fin n)) :
    ∃ g : Fin s.card → Fin n, Function.Injective g ∧ ∀ idx, g idx ∈ s := by
  let L : List (Fin n) := s.toList
  have hnodup : L.Nodup := s.nodup_toList
  have hlen : L.length = s.card := s.length_toList
  refine ⟨fun idx ↦ L[idx.val]'(by omega), fun i₁ i₂ heq ↦ ?_, fun idx ↦ ?_⟩
  · have hinj := List.nodup_iff_injective_get.mp hnodup
    have hget : L.get ⟨i₁.val, by omega⟩ = L.get ⟨i₂.val, by omega⟩ := heq
    exact Fin.ext (by simpa using congrArg Fin.val (hinj hget))
  · exact s.mem_toList.mp (List.getElem_mem _)

private theorem exists_two_rows_raw
    (N : Matrix (Fin 10) (Fin 10) (Fin 16)) (hI : N.IsIntercalate) :
    ∃ (k : ℕ) (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      (k = 3 ∨ k = 4 ∨ k = 5) ∧
      (∀ i₁ i₂ : Fin 10, i₁ ≠ i₂ →
        (Finset.univ.image (((N.submatrix p q).map σ) i₁) ∩
          Finset.univ.image (((N.submatrix p q).map σ) i₂)).card ≤ 2 * k) ∧
      (∀ j : Fin 10, (((N.submatrix p q).map σ) 0 j).val = j.val) ∧
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j : Fin 10 ↦
          (((N.submatrix p q).map σ) 1 j).val) =
        if k = 3 then [1, 0, 3, 2, 5, 4, 10, 11, 12, 13]
        else if k = 4 then [1, 0, 3, 2, 5, 4, 7, 6, 10, 11]
        else [1, 0, 3, 2, 5, 4, 7, 6, 9, 8] := by
  obtain ⟨k, i₀, i₁, hk, hi₀₁, hmax_eq, hmax_le⟩ := exists_max_rowInter hI
  let s₀ : Equiv.Perm (Fin 10) := Equiv.swap 0 i₀
  let s₁ : Equiv.Perm (Fin 10) := Equiv.swap 1 (s₀ i₁)
  let p₁ : Equiv.Perm (Fin 10) := s₁.symm.trans s₀.symm
  have hs₀_ne : s₀ i₁ ≠ 0 := fun h ↦
    hi₀₁ (s₀.injective (h.trans (Equiv.swap_apply_right 0 i₀).symm)).symm
  have hp₁_0 : p₁ 0 = i₀ := by
    change s₀.symm (s₁.symm 0) = i₀
    have h01 : (0 : Fin 10) ≠ 1 := fun h ↦ by
      have := congrArg Fin.val h
      omega
    rw [Equiv.symm_swap, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne h01 hs₀_ne.symm, Equiv.swap_apply_left]
  have hp₁_1 : p₁ 1 = i₁ := by
    change s₀.symm (s₁.symm 1) = i₁
    rw [Equiv.symm_swap, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_self]
  let M₁ := N.submatrix p₁ (Equiv.refl _)
  have hM₁ : M₁.IsIntercalate := hI.submatrix p₁.injective (Equiv.refl _).injective
  have hM₁_01 : rowInter M₁ 0 1 = 2 * k := by
    rw [rowInter_submatrix, hp₁_0, hp₁_1, hmax_eq]
  let J : Finset (Fin 10) := Finset.univ.filter fun j ↦ M₁ 0 j ∈ Finset.univ.image (M₁ 1)
  have hJ_card : J.card = 2 * k := by
    rw [← hM₁_01]
    dsimp [rowInter]
    refine Finset.card_bij (fun j _ ↦ M₁ 0 j) ?_ (fun j₁ _ j₂ _ h ↦ hM₁.inj_row 0 h) ?_
    · intro j hj
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), (Finset.mem_filter.mp hj).2⟩
    · intro c hc
      rcases Finset.mem_inter.mp hc with ⟨hc₁, hc₂⟩
      rcases Finset.mem_image.mp hc₁ with ⟨j, _, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc₂⟩, rfl⟩
  let τ : Fin 10 → Fin 10 := fun j ↦ if h : ∃ j', M₁ 0 j = M₁ 1 j' then h.choose else j
  have hτ_eq : ∀ j ∈ J, M₁ 1 (τ j) = M₁ 0 j := fun j hj ↦ by
    have hex : ∃ j', M₁ 0 j = M₁ 1 j' := by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨j', _, hj'⟩
      exact ⟨j', hj'.symm⟩
    change M₁ 1 (if h : ∃ j', M₁ 0 j = M₁ 1 j' then h.choose else j) = M₁ 0 j
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec.symm
  have hτ_mem : ∀ j ∈ J, τ j ∈ J := fun j hj ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hM₁.intercalate (hτ_eq j hj)⟩⟩
  have hτ_inv : ∀ j ∈ J, τ (τ j) = j := fun j hj ↦
    hM₁.inj_row 1 ((hτ_eq (τ j) (hτ_mem j hj)).trans (hM₁.intercalate (hτ_eq j hj)).symm)
  have hτ_ne : ∀ j ∈ J, τ j ≠ j := fun j hj hfix ↦ by
    have h1 := hτ_eq j hj
    rw [hfix] at h1
    exact nomatch hM₁.inj_col j h1
  obtain ⟨fJ, hfJ_inj, hfJ_mem, hfJ_pair⟩ :=
    exists_invol_enum J hJ_card τ hτ_mem hτ_inv hτ_ne
  obtain ⟨gJc, hgJc_inj, hgJc_mem⟩ := enum_finset_fin (Jᶜ)
  have hJc_card : (Jᶜ).card = 10 - 2 * k := by
    rw [Finset.card_compl, Fintype.card_fin, hJ_card]
  let q₁_fn : Fin 10 → Fin 10 := fun j ↦
    if hj : j.val < 2 * k then fJ ⟨j.val, hj⟩
    else gJc ⟨j.val - 2 * k, by omega⟩
  have hq₁_inj : Function.Injective q₁_fn := fun j₁ j₂ heq ↦ by
    dsimp only [q₁_fn] at heq
    by_cases h1 : j₁.val < 2 * k
    · by_cases h2 : j₂.val < 2 * k
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hfJ_inj heq))
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hm1 := hfJ_mem ⟨j₁.val, h1⟩
        have hm2 := Finset.mem_compl.mp (hgJc_mem ⟨j₂.val - 2 * k, by omega⟩)
        exact absurd (heq ▸ hm1) hm2
    · by_cases h2 : j₂.val < 2 * k
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hm2 := hfJ_mem ⟨j₂.val, h2⟩
        have hm1 := Finset.mem_compl.mp (hgJc_mem ⟨j₁.val - 2 * k, by omega⟩)
        exact absurd (heq.symm ▸ hm2) hm1
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hidx : j₁.val - 2 * k = j₂.val - 2 * k := by
          simpa using congrArg Fin.val (hgJc_inj heq)
        exact Fin.ext (by omega)
  let q₁ : Equiv.Perm (Fin 10) :=
    Equiv.ofBijective q₁_fn (Finite.injective_iff_bijective.mp hq₁_inj)
  let M₂ := M₁.submatrix (Equiv.refl _) q₁
  have hM₂ : M₂.IsIntercalate := hM₁.submatrix (Equiv.refl _).injective q₁.injective
  have hM₂_pair : ∀ t (ht : t < k),
      M₂ 1 ⟨2 * t, by omega⟩ = M₂ 0 ⟨2 * t + 1, by omega⟩ ∧
      M₂ 1 ⟨2 * t + 1, by omega⟩ = M₂ 0 ⟨2 * t, by omega⟩ := fun t ht ↦ by
    have h0 : 2 * t < 2 * k := by omega
    have h1 : 2 * t + 1 < 2 * k := by omega
    have hq0 : q₁ ⟨2 * t, by omega⟩ = fJ ⟨2 * t, h0⟩ := by
      change q₁_fn ⟨2 * t, _⟩ = _
      dsimp only [q₁_fn]
      simp only [h0, ↓reduceDIte]
    have hq1 : q₁ ⟨2 * t + 1, by omega⟩ = fJ ⟨2 * t + 1, h1⟩ := by
      change q₁_fn ⟨2 * t + 1, _⟩ = _
      dsimp only [q₁_fn]
      simp only [h1, ↓reduceDIte]
    have hp := hfJ_pair t ht
    have hm0 := hfJ_mem ⟨2 * t, h0⟩
    constructor
    · change M₁ 1 (q₁ ⟨2 * t, _⟩) = M₁ 0 (q₁ ⟨2 * t + 1, _⟩)
      rw [hq0, hq1, hp]
      exact hM₁.intercalate (hτ_eq _ hm0)
    · change M₁ 1 (q₁ ⟨2 * t + 1, _⟩) = M₁ 0 (q₁ ⟨2 * t, _⟩)
      rw [hq1, hq0, hp]
      exact hτ_eq _ hm0
  have hM₂_disj : ∀ j : Fin 10, 2 * k ≤ j.val → M₂ 1 j ∉ Finset.univ.image (M₂ 0) :=
    fun j hj hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨j₀, _, hj₀⟩
      have h_in_J : q₁ j₀ ∈ J :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨q₁ j, Finset.mem_univ _, hj₀.symm⟩⟩
      have hj₀_lt : j₀.val < 2 * k := by
        by_contra hge
        have hq₀ : q₁ j₀ = gJc ⟨j₀.val - 2 * k, by omega⟩ := by
          change q₁_fn j₀ = _
          dsimp only [q₁_fn]
          simp only [hge, ↓reduceDIte]
        exact Finset.mem_compl.mp (hgJc_mem _) (hq₀ ▸ h_in_J)
      let t := j₀.val / 2
      have ht : t < k := by
        dsimp [t]
        omega
      rcases hM₂_pair t ht with ⟨hp0, hp1⟩
      by_cases hev : j₀.val % 2 = 0
      · have hj₀_eq : j₀ = ⟨2 * t, by omega⟩ := Fin.ext (by
          dsimp [t]
          omega)
        rw [hj₀_eq, ← hp1] at hj₀
        have heq : 2 * t + 1 = j.val := by simpa using congrArg Fin.val (hM₂.inj_row 1 hj₀)
        dsimp [t] at heq
        omega
      · have hj₀_eq : j₀ = ⟨2 * t + 1, by omega⟩ := Fin.ext (by
          dsimp [t]
          omega)
        rw [hj₀_eq, ← hp0] at hj₀
        have heq : 2 * t = j.val := by simpa using congrArg Fin.val (hM₂.inj_row 1 hj₀)
        dsimp [t] at heq
        omega
  let c_fn : Fin (20 - 2 * k) → Fin 16 := fun idx ↦
    if h : idx.val < 10 then M₂ 0 ⟨idx.val, h⟩
    else M₂ 1 ⟨2 * k + (idx.val - 10), by omega⟩
  have hc_inj : Function.Injective c_fn := fun a b heq ↦ by
    dsimp only [c_fn] at heq
    by_cases ha : a.val < 10
    · by_cases hb : b.val < 10
      · simp only [ha, hb, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hM₂.inj_row 0 heq))
      · simp only [ha, hb, ↓reduceDIte] at heq
        exact absurd (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, heq⟩)
          (hM₂_disj ⟨2 * k + (b.val - 10), by omega⟩ (by
            dsimp
            omega))
    · by_cases hb : b.val < 10
      · simp only [ha, hb, ↓reduceDIte] at heq
        exact absurd (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, heq.symm⟩)
          (hM₂_disj ⟨2 * k + (a.val - 10), by omega⟩ (by
            dsimp
            omega))
      · simp only [ha, hb, ↓reduceDIte] at heq
        have hidx : 2 * k + (a.val - 10) = 2 * k + (b.val - 10) := by
          simpa using congrArg Fin.val (hM₂.inj_row 1 heq)
        exact Fin.ext (by omega)
  let Cset : Finset (Fin 16) := Finset.univ.image c_fn
  have hCset_card : Cset.card = 20 - 2 * k := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨gU, hgU_inj, hgU_mem⟩ := enum_finset_fin (Csetᶜ)
  have hUc_card : (Csetᶜ).card = 16 - (20 - 2 * k) := by
    rw [Finset.card_compl, Fintype.card_fin, hCset_card]
  let σ_symm_fn : Fin 16 → Fin 16 := fun c ↦
    if hc : c.val < 20 - 2 * k then c_fn ⟨c.val, hc⟩
    else gU ⟨c.val - (20 - 2 * k), by omega⟩
  have hσ_inj : Function.Injective σ_symm_fn := fun c₁ c₂ heq ↦ by
    dsimp only [σ_symm_fn] at heq
    by_cases h1 : c₁.val < 20 - 2 * k
    · by_cases h2 : c₂.val < 20 - 2 * k
      · simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hc_inj heq))
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hm1 : c_fn ⟨c₁.val, h1⟩ ∈ Cset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hm2 := Finset.mem_compl.mp (hgU_mem ⟨c₂.val - (20 - 2 * k), by omega⟩)
        exact absurd (heq ▸ hm1) hm2
    · by_cases h2 : c₂.val < 20 - 2 * k
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hm2 : c_fn ⟨c₂.val, h2⟩ ∈ Cset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hm1 := Finset.mem_compl.mp (hgU_mem ⟨c₁.val - (20 - 2 * k), by omega⟩)
        exact absurd (heq.symm ▸ hm2) hm1
      · simp only [h1, h2, ↓reduceDIte] at heq
        have hidx : c₁.val - (20 - 2 * k) = c₂.val - (20 - 2 * k) := by
          simpa using congrArg Fin.val (hgU_inj heq)
        exact Fin.ext (by omega)
  let σ_symm : Equiv.Perm (Fin 16) :=
    Equiv.ofBijective σ_symm_fn (Finite.injective_iff_bijective.mp hσ_inj)
  let σ₁ := σ_symm.symm
  have hσ₁_app : ∀ (m : ℕ) (hm16 : m < 16) (hm : m < 20 - 2 * k),
      σ₁ (c_fn ⟨m, hm⟩) = ⟨m, hm16⟩ := fun m hm16 hm ↦
    σ_symm.injective (by
      rw [σ_symm.apply_symm_apply]
      change c_fn ⟨m, hm⟩ = σ_symm_fn ⟨m, hm16⟩
      dsimp only [σ_symm_fn]
      simp only [hm, ↓reduceDIte])
  have hr1_val : ∀ j : Fin 10, (σ₁ (M₂ 1 j)).val =
      if j.val < 2 * k then (if j.val % 2 = 0 then j.val + 1 else j.val - 1)
      else 10 + (j.val - 2 * k) := fun j ↦ by
    by_cases hj : j.val < 2 * k
    · simp only [hj, ↓reduceIte]
      let t := j.val / 2
      have ht : t < k := by
        dsimp [t]
        omega
      rcases hM₂_pair t ht with ⟨hp0, hp1⟩
      by_cases hev : j.val % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hjeq : j = ⟨2 * t, by omega⟩ := Fin.ext (by
          dsimp [t]
          omega)
        rw [hjeq, hp0]
        have hlt10 : 2 * t + 1 < 10 := by omega
        have h1 := hσ₁_app (2 * t + 1) (by omega) (by omega)
        dsimp only [c_fn] at h1
        simp only [hlt10, ↓reduceDIte] at h1
        rw [h1]
      · simp only [hev, ↓reduceIte]
        have hjeq : j = ⟨2 * t + 1, by omega⟩ := Fin.ext (by
          dsimp [t]
          omega)
        rw [hjeq, hp1]
        have hlt10 : 2 * t < 10 := by omega
        have h1 := hσ₁_app (2 * t) (by omega) (by omega)
        dsimp only [c_fn] at h1
        simp only [hlt10, ↓reduceDIte] at h1
        rw [h1]
        rfl
    · simp only [hj, ↓reduceIte]
      let idx := 10 + (j.val - 2 * k)
      have hidx_lt : idx < 20 - 2 * k := by
        dsimp [idx]
        omega
      have hnot10 : ¬ (idx < 10) := by
        dsimp [idx]
        omega
      have h1 := hσ₁_app idx (by
        dsimp [idx]
        omega) hidx_lt
      dsimp only [c_fn] at h1
      simp only [hnot10, ↓reduceDIte] at h1
      have hjeq : (⟨2 * k + (idx - 10), by
          dsimp [idx]
          omega⟩ : Fin 10) = j := Fin.ext (by
        dsimp [idx]
        omega)
      rw [hjeq] at h1
      rw [h1]
  refine ⟨k, p₁, q₁, σ₁, hk, fun i i' hne ↦ ?_, fun j ↦ ?_, ?_⟩
  · change rowInter ((N.submatrix p₁ q₁).map σ₁) i i' ≤ 2 * k
    rw [rowInter_map, rowInter_submatrix]
    exact hmax_le (p₁ i) (p₁ i') (p₁.injective.ne hne)
  · have hm : j.val < 20 - 2 * k := by omega
    have h1 := hσ₁_app j.val (by omega) hm
    dsimp only [c_fn] at h1
    simp only [j.isLt, ↓reduceDIte] at h1
    change (σ₁ (M₂ 0 j)).val = j.val
    rw [h1]
  · dsimp only [List.map]
    have hsub : ∀ j : Fin 10, ((N.submatrix p₁ q₁).map σ₁) 1 j = σ₁ (M₂ 1 j) := fun _ ↦ rfl
    simp only [hsub, hr1_val]
    rcases hk with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl

private theorem exists_canonTail_perm_aux (minU : ℕ) (r : Fin 10 → Fin 16)
    (hr : Function.Injective r) :
    ∀ n : ℕ, n ≤ 10 →
      ∃ (σ : Equiv.Perm (Fin 16)) (nextU : ℕ),
        (∀ c : Fin 16, c.val < minU → σ c = c) ∧ minU ≤ nextU ∧
        (∀ j : Fin 10, j.val < n → minU ≤ (σ (r j)).val → (σ (r j)).val < nextU) ∧
        (∀ m : ℕ, minU ≤ m → m < nextU → ∃ j : Fin 10, j.val < n ∧ (σ (r j)).val = m) ∧
        (∀ j : Fin 10, j.val < n → minU ≤ (σ (r j)).val →
          (σ (r j)).val = minU ∨
            ∃ j' : Fin 10, j'.val < j.val ∧ (σ (r j)).val = (σ (r j')).val + 1) := by
  intro n hn
  induction n with
  | zero =>
    exact ⟨Equiv.refl _, minU, fun _ _ ↦ rfl, le_rfl,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ h1 h2 ↦ absurd h1 (not_le_of_gt h2),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, nextU, hfix, hmin, hub, hsurj, hord⟩ := ih (by omega)
    let j₀ : Fin 10 := ⟨n, by omega⟩
    let v : Fin 16 := σ (r j₀)
    by_cases hv : v.val < minU
    · refine ⟨σ, nextU, hfix, hmin, fun j hj hge ↦ ?_, fun m hm1 hm2 ↦ ?_, fun j hj hge ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hub j hlt hge
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          omega
      · obtain ⟨j, hj, hjeq⟩ := hsurj m hm1 hm2
        exact ⟨j, by omega, hjeq⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hord j hlt hge
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          omega
    · have hge_next : nextU ≤ v.val := by
        by_contra hlt_n
        obtain ⟨j', hj'n, hj'eq⟩ := hsurj v.val (by omega) (by omega)
        have hval := congrArg Fin.val (hr (σ.injective (Fin.ext hj'eq)))
        dsimp [j₀] at hval
        omega
      let u : Fin 16 := ⟨nextU, lt_of_le_of_lt hge_next v.isLt⟩
      let sw : Equiv.Perm (Fin 16) := Equiv.swap v u
      let σ' : Equiv.Perm (Fin 16) := σ.trans sw
      have hsw_fix : ∀ x : Fin 16, x.val < nextU → sw x = x := fun x hx ↦
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by
            have := congrArg Fin.val h
            omega)
          (fun h ↦ by
            have := congrArg Fin.val h
            dsimp [u] at this
            omega)
      have hσ'_prev : ∀ j : Fin 10, j.val < n → σ' (r j) = σ (r j) := fun j hj ↦ by
        change sw (σ (r j)) = σ (r j)
        apply hsw_fix
        by_cases hm : minU ≤ (σ (r j)).val
        · exact hub j hj hm
        · omega
      have hσ'_j₀ : σ' (r j₀) = u := Equiv.swap_apply_left v u
      refine ⟨σ', nextU + 1, fun c hc ↦ ?_, by omega, fun j hj hge ↦ ?_,
        fun m hm1 hm2 ↦ ?_, fun j hj hge ↦ ?_⟩
      · change sw (σ c) = c
        rw [hfix c hc]
        exact hsw_fix c (by omega)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [hσ'_prev j hlt] at hge ⊢
          exact lt_trans (hub j hlt hge) (Nat.lt_succ_self _)
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          rw [hσ'_j₀]
          exact Nat.lt_succ_self _
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
        · obtain ⟨j, hj, hjeq⟩ := hsurj m hm1 hlt
          exact ⟨j, by omega, by rw [hσ'_prev j hj, hjeq]⟩
        · exact ⟨j₀, Nat.lt_succ_self _, by rw [hσ'_j₀]⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [hσ'_prev j hlt] at hge ⊢
          rcases hord j hlt hge with h0 | ⟨j', hj'lt, hj'eq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨j', hj'lt, by rw [hσ'_prev j' (lt_trans hj'lt hlt), hj'eq]⟩
        · have hjeq : j = j₀ := Fin.ext heq
          subst hjeq
          rw [hσ'_j₀]
          by_cases heq_min : nextU = minU
          · exact Or.inl heq_min
          · obtain ⟨j', hj'n, hj'eq⟩ := hsurj (nextU - 1) (by omega) (by omega)
            refine Or.inr ⟨j', hj'n, ?_⟩
            rw [hσ'_prev j' hj'n, hj'eq]
            dsimp [u]
            omega

private theorem mem_fin10_list (j : Fin 10) :
    j ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨
      j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 := by omega
  rcases hj with h | h | h | h | h | h | h | h | h | h
  · rw [show j = 0 from Fin.ext h]
    simp
  · rw [show j = 1 from Fin.ext h]
    simp
  · rw [show j = 2 from Fin.ext h]
    simp
  · rw [show j = 3 from Fin.ext h]
    simp
  · rw [show j = 4 from Fin.ext h]
    simp
  · rw [show j = 5 from Fin.ext h]
    simp
  · rw [show j = 6 from Fin.ext h]
    simp
  · rw [show j = 7 from Fin.ext h]
    simp
  · rw [show j = 8 from Fin.ext h]
    simp
  · rw [show j = 9 from Fin.ext h]
    simp

/-- Every `10 × 10` intercalate matrix with entries in `Fin 16` can be normalized via row, column,
and color permutations so that its maximal pairwise row intersection is `2k ∈ {6, 8, 10}`, row `0`
is `(0, 1, ..., 9)`, row `1` consists of `k` swapped adjacent pairs followed by
`(10, ..., 19 - 2k)`, and row `2` satisfies `M 2 0 < M 2 1` with unused colors `≥ 20 - 2k`
appearing in increasing consecutive order. -/
theorem exists_canonical_two_rows_ten_sixteen
    (N : Matrix (Fin 10) (Fin 10) (Fin 16)) (hI : N.IsIntercalate) :
    ∃ (k : ℕ) (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      (k = 3 ∨ k = 4 ∨ k = 5) ∧
      (∀ i₁ i₂ : Fin 10, i₁ ≠ i₂ →
        (Finset.univ.image (((N.submatrix p q).map σ) i₁) ∩
          Finset.univ.image (((N.submatrix p q).map σ) i₂)).card ≤ 2 * k) ∧
      (∀ j : Fin 10, (((N.submatrix p q).map σ) 0 j).val = j.val) ∧
      (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j : Fin 10 ↦
          (((N.submatrix p q).map σ) 1 j).val) =
        if k = 3 then [1, 0, 3, 2, 5, 4, 10, 11, 12, 13]
        else if k = 4 then [1, 0, 3, 2, 5, 4, 7, 6, 10, 11]
        else [1, 0, 3, 2, 5, 4, 7, 6, 9, 8]) ∧
      (((N.submatrix p q).map σ) 2 0).val < (((N.submatrix p q).map σ) 2 1).val ∧
      ∀ j : Fin 10, 20 - 2 * k ≤ (((N.submatrix p q).map σ) 2 j).val →
        (((N.submatrix p q).map σ) 2 j).val = 20 - 2 * k ∨
          ∃ j' : Fin 10, j'.val < j.val ∧
            (((N.submatrix p q).map σ) 2 j).val = (((N.submatrix p q).map σ) 2 j').val + 1 := by
  obtain ⟨k, p₁, q₁, σ₁, hk, hmax, hr0, hr1⟩ := exists_two_rows_raw N hI
  let M := (N.submatrix p₁ q₁).map σ₁
  have hM : M.IsIntercalate := (hI.submatrix p₁.injective q₁.injective).map σ₁.injective
  have hr1_lt : ∀ j : Fin 10, (M 1 j).val < 20 - 2 * k := fun j ↦ by
    have hmem : (M 1 j).val ∈
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map fun j' : Fin 10 ↦ (M 1 j').val) :=
      List.mem_map_of_mem (mem_fin10_list j)
    rw [hr1] at hmem
    rcases hk with rfl | rfl | rfl
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    · simp only [Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    · simp only [Nat.reduceEqDiff, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
  obtain ⟨σ_u1, _, hfix1, _, _, _, hord1⟩ :=
    exists_canonTail_perm_aux (20 - 2 * k) (M 2) (hM.inj_row 2) 10 le_rfl
  let Ma := M.map σ_u1
  have hMa : Ma.IsIntercalate := hM.map σ_u1.injective
  have hr0a : ∀ j : Fin 10, (Ma 0 j).val = j.val := fun j ↦ by
    change (σ_u1 (M 0 j)).val = j.val
    rw [hfix1 (M 0 j) (by
      rw [hr0 j]
      omega), hr0 j]
  have hr1a_eq : ∀ j : Fin 10, Ma 1 j = M 1 j := fun j ↦ hfix1 (M 1 j) (hr1_lt j)
  by_cases hlt : (Ma 2 0).val < (Ma 2 1).val
  · refine ⟨k, p₁, q₁, σ₁.trans σ_u1, hk, fun i i' hne ↦ ?_, hr0a, ?_, hlt,
      fun j hge ↦ hord1 j j.isLt hge⟩
    · change rowInter (M.map σ_u1) i i' ≤ 2 * k
      rw [rowInter_map]
      exact hmax i i' hne
    · have hm : ∀ j : Fin 10, ((N.submatrix p₁ q₁).map (σ₁.trans σ_u1)) 1 j = M 1 j := hr1a_eq
      dsimp only [List.map] at hr1 ⊢
      simp only [hm]
      exact hr1
  · have hne01 : Ma 2 0 ≠ Ma 2 1 := fun h ↦ nomatch hMa.inj_row 2 h
    have hgt : (Ma 2 1).val < (Ma 2 0).val :=
      (lt_or_gt_of_ne (Fin.val_ne_of_ne hne01)).resolve_left hlt
    have hc1_lt : (Ma 2 1).val < 20 - 2 * k := by
      by_contra hge
      have hgt' : (Ma 2 1).val < (σ_u1 (M 2 0)).val := hgt
      rcases hord1 0 (by omega) (by omega) with heq | ⟨_, hj', _⟩
      · omega
      · exact absurd hj' (Nat.not_lt_zero _)
    have h0_eq : ∀ j : Fin 10, Ma 0 j = ⟨j.val, by omega⟩ := fun j ↦ Fin.ext (hr0a j)
    have h10_1 : Ma 1 0 = 1 ∧ Ma 1 1 = 0 := by
      rw [hr1a_eq 0, hr1a_eq 1]
      have h0 := congrArg (fun L : List ℕ ↦ L[0]?) hr1
      have h1 := congrArg (fun L : List ℕ ↦ L[1]?) hr1
      rcases hk with rfl | rfl | rfl
      · exact ⟨Fin.ext (by simpa [M] using h0), by simpa [M] using h1⟩
      · exact ⟨Fin.ext (by simpa [M] using h0), by simpa [M] using h1⟩
      · exact ⟨Fin.ext (by simpa [M] using h0), by simpa [M] using h1⟩
    have h20_ne0 : Ma 2 0 ≠ 0 := fun h ↦ nomatch hMa.inj_col 0 (h.trans (h0_eq 0).symm)
    have h20_ne1 : Ma 2 0 ≠ 1 := fun h ↦ nomatch hMa.inj_col 0 (h.trans h10_1.1.symm)
    have h21_ne1 : Ma 2 1 ≠ 1 := fun h ↦ nomatch hMa.inj_col 1 (h.trans (h0_eq 1).symm)
    have h21_ne0 : Ma 2 1 ≠ 0 := fun h ↦ nomatch hMa.inj_col 1 (h.trans h10_1.2.symm)
    let Mb := (Ma.submatrix (Equiv.refl _) (Equiv.swap 0 1)).map (Equiv.swap 0 1)
    have hMb : Mb.IsIntercalate :=
      (hMa.submatrix (Equiv.refl _).injective (Equiv.swap 0 1).injective).map
        (Equiv.swap 0 1).injective
    have hr0b : ∀ j : Fin 10, (Mb 0 j).val = j.val := fun j ↦ by
      change (Equiv.swap (0 : Fin 16) 1 (Ma 0 (Equiv.swap (0 : Fin 10) 1 j))).val = j.val
      by_cases hj0 : j = 0
      · subst hj0
        rw [Equiv.swap_apply_left, h0_eq 1]
        rfl
      · by_cases hj1 : j = 1
        · subst hj1
          rw [Equiv.swap_apply_right, h0_eq 0]
          rfl
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1, Equiv.swap_apply_of_ne_of_ne, hr0a j]
          · exact fun hc ↦ hj0 (Fin.ext ((hr0a j).symm.trans (congrArg Fin.val hc)))
          · exact fun hc ↦ hj1 (Fin.ext ((hr0a j).symm.trans (congrArg Fin.val hc)))
    have hr1b : ∀ j : Fin 10, Mb 1 j = M 1 j := fun j ↦ by
      change Equiv.swap (0 : Fin 16) 1 (Ma 1 (Equiv.swap (0 : Fin 10) 1 j)) = M 1 j
      rw [hr1a_eq]
      have f0 : M 1 0 = 1 := (hr1a_eq 0).symm.trans h10_1.1
      have f1 : M 1 1 = 0 := (hr1a_eq 1).symm.trans h10_1.2
      by_cases hj0 : j = 0
      · subst hj0
        rw [Equiv.swap_apply_left, f1, Equiv.swap_apply_left, f0]
      · by_cases hj1 : j = 1
        · subst hj1
          rw [Equiv.swap_apply_right, f0, Equiv.swap_apply_right, f1]
        · rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          exact Equiv.swap_apply_of_ne_of_ne
            (fun hc ↦ hj1 (hM.inj_row 1 (hc.trans f1.symm)))
            (fun hc ↦ hj0 (hM.inj_row 1 (hc.trans f0.symm)))
    have hMb20 : Mb 2 0 = Ma 2 1 := by
      change Equiv.swap 0 1 (Ma 2 (Equiv.swap 0 1 0)) = Ma 2 1
      rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne h21_ne0 h21_ne1
    have hMb21 : Mb 2 1 = Ma 2 0 := by
      change Equiv.swap 0 1 (Ma 2 (Equiv.swap 0 1 1)) = Ma 2 0
      rw [Equiv.swap_apply_right]
      exact Equiv.swap_apply_of_ne_of_ne h20_ne0 h20_ne1
    obtain ⟨σ_u2, _, hfix2, _, _, _, hord2⟩ :=
      exists_canonTail_perm_aux (20 - 2 * k) (Mb 2) (hMb.inj_row 2) 10 le_rfl
    let q_tot := (Equiv.swap (0 : Fin 10) 1).trans q₁
    let σ_tot := ((σ₁.trans σ_u1).trans (Equiv.swap 0 1)).trans σ_u2
    have hmat : (N.submatrix p₁ q_tot).map σ_tot = Mb.map σ_u2 := rfl
    refine ⟨k, p₁, q_tot, σ_tot, hk, fun i i' hne ↦ ?_, fun j ↦ ?_, ?_, ?_,
      fun j hge ↦ by
        rw [hmat] at hge ⊢
        exact hord2 j j.isLt hge⟩
    · change rowInter ((N.submatrix p₁ q_tot).map σ_tot) i i' ≤ 2 * k
      rw [hmat, rowInter_map, rowInter_map, rowInter_submatrix, rowInter_map]
      exact hmax i i' hne
    · rw [hmat]
      change (σ_u2 (Mb 0 j)).val = j.val
      rw [hfix2 (Mb 0 j) (by
        rw [hr0b j]
        omega), hr0b j]
    · have hm : ∀ j : Fin 10, ((N.submatrix p₁ q_tot).map σ_tot) 1 j = M 1 j := fun j ↦ by
        rw [hmat]
        change σ_u2 (Mb 1 j) = M 1 j
        rw [hr1b j]
        exact hfix2 (M 1 j) (hr1_lt j)
      dsimp only [List.map] at hr1 ⊢
      simp only [hm]
      exact hr1
    · rw [hmat]
      change (σ_u2 (Mb 2 0)).val < (σ_u2 (Mb 2 1)).val
      rw [hMb20, hMb21, hfix2 (Ma 2 1) hc1_lt]
      by_cases hc0_lt : (Ma 2 0).val < 20 - 2 * k
      · rw [hfix2 (Ma 2 0) hc0_lt]
        exact hgt
      · have hge2 : 20 - 2 * k ≤ (σ_u2 (Ma 2 0)).val := by
          by_contra hlt2
          have heq := σ_u2.injective (hfix2 (σ_u2 (Ma 2 0)) (by omega))
          omega
        omega

end TwoRowNormalization

end Matrix

end
