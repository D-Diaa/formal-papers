module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularDecomp

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Bounded-Order Full Thick te-Interlaces

This module classifies all full-dimensional thick te-interlaces of order `1 ≤ d ≤ 6` up to
signed-permutation equivalence:

* `Matrix.isSignedPermEquiv_thickInterlaceFour_or_Six`: every full thick te-interlace
  `H : Matrix (Fin d) (Fin d) ℤ` with `1 ≤ d ≤ 6` is signed-permutation equivalent to
  `thickInterlaceFour` (`H_4`) or `thickInterlaceSix` (`H_6`).
-/

@[expose] public section

namespace Matrix

open scoped BigOperators

/-! ### Determinant and complement-equivalence helpers -/

private lemma det_submatrix_natAbs_of_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (er ec : m ≃ n) :
    (A.submatrix er ec).det.natAbs = A.det.natAbs := by
  have hfac : A.submatrix er ec = (A.submatrix er er).submatrix id (ec.trans er.symm) := by
    ext i j; simp
  have hcol : ((A.submatrix er er).submatrix id (ec.trans er.symm)).det =
      (Equiv.Perm.sign (ec.trans er.symm) : ℤ) * (A.submatrix er er).det := by
    rw [← det_transpose, transpose_submatrix, det_permute, det_transpose]; simp
  rw [hfac, hcol, det_submatrix_equiv_self er A, Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ec.trans er.symm)) with h | h <;> simp [h]

private lemma det_eq_zero_of_vecMul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℤ} {w : n → ℤ} (hw : w ≠ 0) (h0 : w ᵥ* B = 0) : B.det = 0 := by
  have hmul : B.det • w = 0 := by
    calc B.det • w = w ᵥ* (B.det • (1 : Matrix n n ℤ)) := by rw [vecMul_smul, vecMul_one]
      _ = w ᵥ* (B * B.adjugate) := by rw [mul_adjugate]
      _ = (w ᵥ* B) ᵥ* B.adjugate := by rw [vecMul_vecMul]
      _ = 0 := by rw [h0, zero_vecMul]
  have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  have hwi : B.det * w i = 0 := by simpa using congrFun hmul i
  exact (mul_eq_zero.mp hwi).resolve_right hi

private lemma rowComplement_apply {m n : Type*} [DecidableEq m] (B : Matrix m n ℤ) (i r : m)
    (j : n) : rowComplement B i r j = if r = i then B i j else (B r j - B i j) ^ 2 := rfl

private lemma colComplement_apply {m n : Type*} [DecidableEq n] (B : Matrix m n ℤ) (j : n)
    (i : m) (c : n) :
    colComplement B j i c = if c = j then B i j else (B i c - B i j) ^ 2 := rfl

private lemma isBinaryMatrix_of_compEquiv {m n : Type*} [DecidableEq m] [DecidableEq n]
    {B B' : Matrix m n ℤ} (hB : B.IsBinaryMatrix) (heq : B.IsComplementEquiv B') :
    B'.IsBinaryMatrix := by
  induction heq with
  | refl => exact hB
  | tail _ hstep ih =>
    cases hstep with
    | row i =>
      intro r j; rw [rowComplement_apply]; split_ifs
      · exact ih i j
      · rcases ih r j with h1 | h1 <;> rcases ih i j with h2 | h2 <;> simp [h1, h2]
    | col j =>
      intro i c; rw [colComplement_apply]; split_ifs
      · exact ih i j
      · rcases ih i c with h1 | h1 <;> rcases ih i j with h2 | h2 <;> simp [h1, h2]

private lemma borderedCoreMatrix_rowComp_eq {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.IsBinaryMatrix) (i : Fin m) (r c : Fin (m + 1)) :
    borderedCoreMatrix (rowComplement B i) r c =
      borderedCoreMatrix B (Equiv.swap 0 i.succ r) c *
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun j ↦ 1 - 2 * B i j) c := by
  cases r using Fin.cases with
  | zero =>
    cases c using Fin.cases with
    | zero => simp
    | succ c' =>
      simp only [borderedCoreMatrix_zero_left, Equiv.swap_apply_left, borderedCoreMatrix_succ_succ,
        Fin.cases_succ]
      rcases hB i c' with h | h <;> simp [h]
  | succ r' =>
    by_cases hri : r' = i
    · subst hri
      cases c using Fin.cases with
      | zero => simp
      | succ c' => simp [rowComplement_apply]
    · simp only [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r')
        (fun h ↦ hri (Fin.succ_injective _ h))]
      cases c using Fin.cases with
      | zero => simp
      | succ c' =>
        simp only [borderedCoreMatrix_succ_succ, rowComplement_apply, hri, ↓reduceIte,
          Fin.cases_succ]
        rcases hB r' c' with h1 | h1 <;> rcases hB i c' with h2 | h2 <;> simp [h1, h2]

private lemma borderedCoreMatrix_signedPerm_of_compEquiv {m : ℕ}
    {B B' : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsBinaryMatrix) (heq : B.IsComplementEquiv B') :
    (borderedCoreMatrix B').IsSignedPermEquiv (borderedCoreMatrix B) := by
  have hfc : ∀ {u : Fin m → ℤ}, (∀ k, u k = 0 ∨ u k = 1) → ∀ x : Fin (m + 1),
      Fin.cases (motive := fun _ ↦ ℤ) 1 (fun k ↦ 1 - 2 * u k) x = 1 ∨
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun k ↦ 1 - 2 * u k) x = -1 := fun hu x ↦ by
    cases x using Fin.cases with
    | zero => exact Or.inl rfl
    | succ k => rcases hu k with h | h <;> simp [h]
  induction heq with
  | refl => exact IsSignedPermEquiv.refl _
  | @tail b _ hprev hstep ih =>
    have hbin := isBinaryMatrix_of_compEquiv hB hprev
    cases hstep with
    | row i =>
      exact IsSignedPermEquiv.trans ⟨Equiv.swap 0 i.succ, .refl _, fun _ ↦ 1,
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun j ↦ 1 - 2 * b i j), fun _ ↦ Or.inl rfl,
        hfc (hbin i), fun r c ↦ by simpa using borderedCoreMatrix_rowComp_eq hbin i r c⟩ ih
    | col j =>
      have hcol : ∀ r c, borderedCoreMatrix (colComplement b j) r c =
          Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ 1 - 2 * b i j) r *
            borderedCoreMatrix b r (Equiv.swap 0 j.succ c) := fun r c ↦ by
        have h1 := borderedCoreMatrix_rowComp_eq (show bᵀ.IsBinaryMatrix from fun x y ↦ hbin y x)
          j c r
        have htr : ∀ M : Matrix (Fin m) (Fin m) ℤ,
            (borderedCoreMatrix M)ᵀ = borderedCoreMatrix Mᵀ := fun M ↦ by
          ext x y; cases x using Fin.cases <;> cases y using Fin.cases <;> rfl
        have hct : colComplement b j = (rowComplement bᵀ j)ᵀ := rfl
        rw [hct, ← htr, transpose_apply, h1, ← htr, transpose_apply, mul_comm]; rfl
      exact IsSignedPermEquiv.trans ⟨.refl _, Equiv.swap 0 j.succ,
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ 1 - 2 * b i j), fun _ ↦ 1,
        hfc (fun i ↦ hbin i j), fun _ ↦ Or.inl rfl, fun r c ↦ by simpa using hcol r c⟩ ih

private lemma isComplementMinimallyNonTU_of_compEquiv {m : ℕ}
    {B B' : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsComplementMinimallyNonTU)
    (heq : B.IsComplementEquiv B') : B'.IsComplementMinimallyNonTU := by
  have hH := (borderedCoreMatrix_isFullThickTeInterlace_iff B).mpr hB
  have hH' := (borderedCoreMatrix_signedPerm_of_compEquiv hB.1 heq).isFullThickTeInterlace hH
  exact (borderedCoreMatrix_isFullThickTeInterlace_iff B').mp hH'

private def liftFin0 {m : ℕ} (e : Fin m ≃ Fin m) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun := Fin.cases 0 (fun i ↦ (e i).succ)
  invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private lemma borderedCoreMatrix_signedPerm_of_perm {m : ℕ}
    {B C : Matrix (Fin m) (Fin m) ℤ} (er ec : Fin m ≃ Fin m)
    (h : B = C.submatrix er ec) :
    (borderedCoreMatrix B).IsSignedPermEquiv (borderedCoreMatrix C) := by
  refine ⟨liftFin0 er, liftFin0 ec, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    fun i j ↦ ?_⟩
  cases i using Fin.cases with
  | zero => cases j using Fin.cases <;> simp [liftFin0]
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [liftFin0]
    | succ j' =>
      simp only [liftFin0, Equiv.coe_fn_mk, Fin.cases_succ, borderedCoreMatrix_succ_succ,
        one_mul, mul_one, h, submatrix_apply]

/-! ### Camion consequences and binary row/column-sum helpers -/

private lemma compMinNonTU_props {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.IsComplementMinimallyNonTU) :
    B.IsBinaryMatrix ∧ B.det.natAbs = 2 ∧
      (∀ i, 2 ∣ ∑ j, B i j) ∧ (∀ j, 2 ∣ ∑ i, B i j) ∧
      (∀ i, 2 ≤ ∑ j, B i j) ∧ (∀ j, 2 ≤ ∑ i, B i j) := by
  have h01 : ∀ i j, (B i j).natAbs ≤ 1 := fun i j ↦ by
    rcases hB.1 i j with h | h <;> simp [h]
  have hprop : ∀ k < m, ∀ f g : Fin k → Fin m, (B.submatrix f g).det.natAbs ≤ 1 := by
    intro k hkm f g
    have hns : ¬ Function.Surjective f := fun hs ↦ by
      have := Fintype.card_le_of_surjective f hs; simp at this; omega
    rw [Function.Surjective] at hns; push Not at hns; obtain ⟨i₀, hi₀⟩ := hns
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp ((hB.2.2 B .refl).1 i₀) k
      (fun a ↦ ⟨f a, hi₀ a⟩) g
    change (s : ℤ) = (B.submatrix f g).det at hs
    rw [← hs]; cases s <;> decide
  have hge2 : 2 ≤ B.det.natAbs := by
    have hntu := hB.2.1
    rw [isTotallyUnimodular_iff] at hntu; push Not at hntu
    obtain ⟨k, f, g, hfg⟩ := hntu
    have hna2 : 2 ≤ (B.submatrix f g).det.natAbs := by
      by_contra hlt; push Not at hlt
      have hcases : (B.submatrix f g).det = 0 ∨ (B.submatrix f g).det = 1 ∨
          (B.submatrix f g).det = -1 := by omega
      rcases hcases with h | h | h
      · exact hfg ⟨0, by simpa using h.symm⟩
      · exact hfg ⟨1, by simpa using h.symm⟩
      · exact hfg ⟨-1, by simpa using h.symm⟩
    have hne : (B.submatrix f g).det ≠ 0 := by omega
    have hfinj : Function.Injective f := fun a b hab ↦ by
      by_contra hneab
      exact hne (det_zero_of_row_eq hneab (funext fun c ↦ by simp [hab]))
    have hginj : Function.Injective g := fun a b hab ↦ by
      by_contra hneab
      exact hne (det_zero_of_column_eq hneab (fun r ↦ by simp [hab]))
    have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective f hfinj
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · have hfb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
      have hgb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩
      have heq := det_submatrix_natAbs_of_equiv B
        (Equiv.ofBijective f hfb) (Equiv.ofBijective g hgb)
      change (B.submatrix f g).det.natAbs = B.det.natAbs at heq
      omega
    · exact absurd (hprop k hlt f g) (by omega)
  obtain ⟨hdet2, _, hrow, hcol⟩ := camion_pmZeroOne h01 hge2 hprop
  have hnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by rcases hB.1 i j with h | h <;> omega
  have hdet_ne : B.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hrow_ge : ∀ i, 2 ≤ ∑ j, B i j := fun i ↦ by
    have hnz : ∃ j, B i j ≠ 0 := by
      by_contra h; push Not at h; exact hdet_ne (det_eq_zero_of_row_eq_zero i h)
    obtain ⟨j₀, hj₀⟩ := hnz
    have hj1 : 1 ≤ B i j₀ := by rcases hB.1 i j₀ with h | h <;> omega
    have hpos : 1 ≤ ∑ j, B i j :=
      le_trans hj1 (Finset.single_le_sum (fun j _ ↦ hnn i j) (Finset.mem_univ j₀))
    obtain ⟨q, hq⟩ := hrow i; omega
  have hcol_ge : ∀ j, 2 ≤ ∑ i, B i j := fun j ↦ by
    have hnz : ∃ i, B i j ≠ 0 := by
      by_contra h; push Not at h; exact hdet_ne (det_eq_zero_of_column_eq_zero j h)
    obtain ⟨i₀, hi₀⟩ := hnz
    have hi1 : 1 ≤ B i₀ j := by rcases hB.1 i₀ j with h | h <;> omega
    have hpos : 1 ≤ ∑ i, B i j :=
      le_trans hi1 (Finset.single_le_sum (fun i _ ↦ hnn i j) (Finset.mem_univ i₀))
    obtain ⟨q, hq⟩ := hcol j; omega
  exact ⟨hB.1, hdet2, hrow, hcol, hrow_ge, hcol_ge⟩

private lemma binary_sum_le_card {m : ℕ} {u : Fin m → ℤ} (hu : ∀ i, u i = 0 ∨ u i = 1) :
    ∑ i, u i ≤ m := by
  calc ∑ i : Fin m, u i ≤ ∑ _i : Fin m, (1 : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ by rcases hu i with h | h <;> omega
    _ = m := by simp

private lemma binary_sum_eq_card_iff {m : ℕ} {u : Fin m → ℤ} (hu : ∀ i, u i = 0 ∨ u i = 1) :
    ∑ i, u i = m ↔ ∀ i, u i = 1 := by
  constructor
  · intro hsum i
    rcases hu i with h0 | h1
    · exfalso
      have hrest : ∑ k ∈ Finset.univ.erase i, u k ≤ (m : ℤ) - 1 := by
        calc ∑ k ∈ Finset.univ.erase i, u k ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℤ) :=
              Finset.sum_le_sum fun k _ ↦ by rcases hu k with h | h <;> omega
          _ = (m : ℤ) - 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
              have := i.isLt; simp; omega
      have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
      omega
    · exact h1
  · intro hall; simp [hall]

private lemma binary_sum_eq_two_exists_pair {m : ℕ} {u : Fin m → ℤ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hsum : ∑ i, u i = 2) :
    ∃ a b : Fin m, a ≠ b ∧ u a = 1 ∧ u b = 1 ∧ ∀ c, c ≠ a → c ≠ b → u c = 0 := by
  have h1 : ∃ a, u a = 1 := by
    by_contra h; push Not at h
    have hz : ∀ i, u i = 0 := fun i ↦ (hu i).resolve_right (h i)
    simp [hz] at hsum
  obtain ⟨a, ha⟩ := h1
  have hsum' : ∑ k ∈ Finset.univ.erase a, u k = 1 := by
    have := Finset.add_sum_erase Finset.univ u (Finset.mem_univ a); omega
  have h2 : ∃ b ∈ Finset.univ.erase a, u b = 1 := by
    by_contra h; push Not at h
    have hz : ∀ k ∈ Finset.univ.erase a, u k = 0 := fun k hk ↦ (hu k).resolve_right (h k hk)
    rw [Finset.sum_eq_zero hz] at hsum'; omega
  obtain ⟨b, hbmem, hb⟩ := h2
  have hab : a ≠ b := (Finset.mem_erase.mp hbmem).1.symm
  have hrest0 : ∑ k ∈ (Finset.univ.erase a).erase b, u k = 0 := by
    have := Finset.add_sum_erase (Finset.univ.erase a) u hbmem; omega
  refine ⟨a, b, hab, ha, hb, fun c hca hcb ↦ ?_⟩
  have hcmem : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩⟩
  have hnn : ∀ k ∈ (Finset.univ.erase a).erase b, 0 ≤ u k := fun k _ ↦ by
    rcases hu k with h | h <;> omega
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrest0 c hcmem

private lemma binary_sum_eq_two_other {m : ℕ} {u : Fin m → ℤ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hsum : ∑ i, u i = 2) {a : Fin m} (ha : u a = 1) :
    ∃ b : Fin m, b ≠ a ∧ u b = 1 ∧ ∀ c, c ≠ a → c ≠ b → u c = 0 := by
  obtain ⟨x, y, hxy, hx, hy, h0⟩ := binary_sum_eq_two_exists_pair hu hsum
  by_cases hax : a = x
  · subst hax; exact ⟨y, hxy.symm, hy, h0⟩
  · by_cases hay : a = y
    · subst hay; exact ⟨x, hxy, hx, fun c h1 h2 ↦ h0 c h2 h1⟩
    · have := h0 a hax hay; omega

/-! ### Exact classification for `m = 3, 4, 5` -/

private lemma compMinNonTU_fin3 {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : B.IsComplementMinimallyNonTU) :
    (borderedCoreMatrix B).IsSignedPermEquiv thickInterlaceFour := by
  obtain ⟨hbin, _, hrow_even, hcol_even, hrow_ge, hcol_ge⟩ := compMinNonTU_props hB
  have hrow2 : ∀ i, ∑ j, B i j = 2 := fun i ↦ by
    have hle := binary_sum_le_card (hbin i); obtain ⟨q, hq⟩ := hrow_even i
    have := hrow_ge i; omega
  have hcol2 : ∀ j, ∑ i, B i j = 2 := fun j ↦ by
    have hle := binary_sum_le_card (fun i ↦ hbin i j); obtain ⟨q, hq⟩ := hcol_even j
    have := hcol_ge j; omega
  have huniq_zero : ∀ i, ∃! j, B i j = 0 := fun i ↦ by
    have hex : ∃ j, B i j = 0 := by
      by_contra h; push Not at h
      have h1 : ∀ j, B i j = 1 := fun j ↦ (hbin i j).resolve_left (h j)
      have := (binary_sum_eq_card_iff (hbin i)).mpr h1; have := hrow2 i; omega
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
    by_contra hne
    have hsum : ∑ k : Fin 3, B i k ≤ 1 := by
      calc ∑ k : Fin 3, B i k =
            B i j₀ + (B i j + ∑ k ∈ (Finset.univ.erase j₀).erase j, B i k) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
        _ ≤ 0 + (0 + ∑ _k ∈ (Finset.univ.erase j₀).erase j, (1 : ℤ)) := by
            rw [hj₀, hj]
            have hle' := Finset.sum_le_sum (s := (Finset.univ.erase j₀).erase j)
              fun k _ ↦ (by rcases hbin i k with h | h <;> omega : B i k ≤ 1)
            linarith
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
              ⟨hne, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, Fintype.card_fin]; norm_num
    have := hrow2 i; omega
  choose z hz0 hz_uniq using huniq_zero
  have hz_inj : Function.Injective z := fun i₁ i₂ h ↦ by
    by_contra hne
    have hsum : ∑ i : Fin 3, B i (z i₁) ≤ 1 := by
      calc ∑ i : Fin 3, B i (z i₁) =
            B i₁ (z i₁) + (B i₂ (z i₁) + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, B i (z i₁)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩)]
        _ ≤ 0 + (0 + ∑ _i ∈ (Finset.univ.erase i₁).erase i₂, (1 : ℤ)) := by
            rw [hz0 i₁, h, hz0 i₂]
            have hle' := Finset.sum_le_sum (s := (Finset.univ.erase i₁).erase i₂)
              fun i _ ↦ (by rcases hbin i (z i₂) with h' | h' <;> omega : B i (z i₂) ≤ 1)
            linarith
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
              ⟨Ne.symm hne, Finset.mem_univ i₂⟩), Finset.card_erase_of_mem (Finset.mem_univ i₁),
              Finset.card_univ, Fintype.card_fin]; norm_num
    have := hcol2 (z i₁); omega
  let ez : Fin 3 ≃ Fin 3 :=
    Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hz_inj, rfl⟩)
  let z3 : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
      invFun := fun j ↦ ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun j ↦ by fin_cases j <;> decide }
  let ec : Fin 3 ≃ Fin 3 := ez.symm.trans z3
  refine borderedCoreMatrix_signedPerm_of_perm (.refl _) ec ?_
  ext i j
  have hB0 : B i j = 0 ↔ j = ez i :=
    ⟨fun h ↦ hz_uniq i j h, fun h ↦ h ▸ hz0 i⟩
  have hC0 : oddCycleCoreThree i (ec j) = 0 ↔ j = ez i := by
    have h1 : ∀ a b : Fin 3, oddCycleCoreThree a b = 0 ↔ b = z3 a := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> decide
    rw [h1 i (ec j)]; simp only [ec, Equiv.trans_apply, z3.injective.eq_iff]
    exact ⟨fun h ↦ by rw [← h, Equiv.apply_symm_apply], fun h ↦ by rw [h, Equiv.symm_apply_apply]⟩
  have hCbin : oddCycleCoreThree i (ec j) = 0 ∨ oddCycleCoreThree i (ec j) = 1 := by
    fin_cases i <;> generalize ec j = b <;> fin_cases b <;> decide
  rcases hbin i j with h0 | h1
  · simp only [submatrix_apply, Equiv.refl_apply, h0]
    exact (hC0.mpr (hB0.mp h0)).symm
  · simp only [submatrix_apply, Equiv.refl_apply, h1]
    have hne : oddCycleCoreThree i (ec j) ≠ 0 := fun hc ↦ by
      have := hB0.mpr (hC0.mp hc); omega
    exact (hCbin.resolve_left hne).symm

private lemma not_compMinNonTU_fin4 {B : Matrix (Fin 4) (Fin 4) ℤ}
    (hB : B.IsComplementMinimallyNonTU) : False := by
  obtain ⟨hbin, hdet2, hrow_even, hcol_even, hrow_ge, hcol_ge⟩ := compMinNonTU_props hB
  have hdet_ne : B.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  by_cases hrow4 : ∃ i₀ : Fin 4, ∑ j, B i₀ j = 4
  · obtain ⟨i₀, hi₀⟩ := hrow4
    have hall1 : ∀ j, B i₀ j = 1 := (binary_sum_eq_card_iff (hbin i₀)).mp hi₀
    let B' := rowComplement B i₀
    have hB' : B'.IsComplementMinimallyNonTU :=
      isComplementMinimallyNonTU_of_compEquiv hB (.single (.row B i₀))
    obtain ⟨_, _, _, hcol'_even, _, _⟩ := compMinNonTU_props hB'
    have hsum' : ∑ i : Fin 4, B' i 0 = 5 - ∑ i : Fin 4, B i 0 := by
      have h1 : ∀ i : Fin 4, B' i 0 = if i = i₀ then 1 else 1 - B i 0 := fun i ↦ by
        simp only [B', rowComplement_apply, hall1 0]
        split_ifs
        · rfl
        · rcases hbin i 0 with h | h <;> simp [h]
      calc ∑ i : Fin 4, B' i 0 = B' i₀ 0 + ∑ i ∈ Finset.univ.erase i₀, B' i 0 :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        _ = 1 + ∑ i ∈ Finset.univ.erase i₀, (1 - B i 0) := by
            simp only [h1 i₀, ↓reduceIte]
            congr 1; refine Finset.sum_congr rfl fun i hi ↦ by
              simp only [h1 i, (Finset.mem_erase.mp hi).1, ↓reduceIte]
        _ = 1 + (3 - ∑ i ∈ Finset.univ.erase i₀, B i 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            norm_num
        _ = 5 - ∑ i : Fin 4, B i 0 := by
            have := Finset.add_sum_erase Finset.univ (fun i ↦ B i 0) (Finset.mem_univ i₀)
            rw [hall1 0] at this; omega
    obtain ⟨q, hq⟩ := hcol_even 0
    obtain ⟨q', hq'⟩ := hcol'_even 0
    omega
  · push Not at hrow4
    have hrow2 : ∀ i : Fin 4, ∑ j, B i j = 2 := fun i ↦ by
      have hle := binary_sum_le_card (hbin i); obtain ⟨q, hq⟩ := hrow_even i
      have := hrow_ge i; have := hrow4 i; omega
    have htot : ∑ j : Fin 4, ∑ i : Fin 4, B i j = 8 := by
      rw [Finset.sum_comm]; simp [hrow2]
    have hcol2 : ∀ j : Fin 4, ∑ i, B i j = 2 := fun j ↦ by
      have hge := hcol_ge j
      have hrest : 6 ≤ ∑ k ∈ Finset.univ.erase j, ∑ i, B i k := by
        calc (6 : ℤ) = ∑ _k ∈ Finset.univ.erase j, (2 : ℤ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin]; norm_num
          _ ≤ ∑ k ∈ Finset.univ.erase j, ∑ i, B i k :=
              Finset.sum_le_sum fun k _ ↦ hcol_ge k
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ ∑ i, B i k) (Finset.mem_univ j)
      omega
    obtain ⟨c₁, c₂, hc12, h0c1, h0c2, h0other⟩ := binary_sum_eq_two_exists_pair (hbin 0) (hrow2 0)
    obtain ⟨r₁, hr10, hr1c1, hr1other⟩ :=
      binary_sum_eq_two_other (fun i ↦ hbin i c₁) (hcol2 c₁) h0c1
    obtain ⟨r₂, hr20, hr2c2, hr2other⟩ :=
      binary_sum_eq_two_other (fun i ↦ hbin i c₂) (hcol2 c₂) h0c2
    by_cases hr12 : r₁ = r₂
    · subst hr12
      have hreq : B r₁ = B 0 := by
        obtain ⟨x, hx1, hxr1, hx0⟩ := binary_sum_eq_two_other (hbin r₁) (hrow2 r₁) hr1c1
        have hxc2 : c₂ = x := by
          by_contra hne; have := hx0 c₂ hc12.symm hne; omega
        ext j
        by_cases hj1 : j = c₁; · simp [hj1, hr1c1, h0c1]
        by_cases hj2 : j = c₂; · simp [hj2, hr2c2, h0c2]
        rw [hx0 j hj1 (hxc2 ▸ hj2), h0other j hj1 hj2]
      exact hdet_ne (det_zero_of_row_eq hr10 hreq)
    · have hex3 : ∃ r₃ : Fin 4, r₃ ≠ 0 ∧ r₃ ≠ r₁ ∧ r₃ ≠ r₂ := by
        have hcard : (({0, r₁, r₂} : Finset (Fin 4))).card ≤ 3 := by
          calc ({0, r₁, r₂} : Finset (Fin 4)).card ≤ ({r₁, r₂} : Finset (Fin 4)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({r₂} : Finset (Fin 4)).card + 1 + 1 := by linarith [Finset.card_insert_le r₁ {r₂}]
            _ = 3 := by simp
        obtain ⟨r₃, hr3⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by rw [Finset.card_univ, Fintype.card_fin]; omega : ({0, r₁, r₂} : Finset (Fin 4)).card <
            (Finset.univ : Finset (Fin 4)).card)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr3
        exact ⟨r₃, hr3.2.1, hr3.2.2.1, hr3.2.2.2⟩
      obtain ⟨r₃, hr30, hr31, hr32⟩ := hex3
      have hr3c1 : B r₃ c₁ = 0 := hr1other r₃ hr30 hr31
      have hr3c2 : B r₃ c₂ = 0 := hr2other r₃ hr30 hr32
      have hr3other : ∀ j, j ≠ c₁ → j ≠ c₂ → B r₃ j = 1 := fun j hj1 hj2 ↦ by
        have hsum_rem : ∑ k ∈ (Finset.univ.erase c₁).erase c₂, B r₃ k = 2 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ B r₃ k) (Finset.mem_univ c₁)
          have h2 := Finset.add_sum_erase (Finset.univ.erase c₁) (fun k ↦ B r₃ k)
            (Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c₂⟩)
          have := hrow2 r₃; omega
        have hcard2 : ((Finset.univ.erase c₁).erase c₂ : Finset (Fin 4)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c₂⟩),
            Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ, Fintype.card_fin]
        rcases hbin r₃ j with h0 | h1
        · exfalso
          have hjmem : j ∈ (Finset.univ.erase c₁).erase c₂ :=
            Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
          have hrem1 : ∑ k ∈ ((Finset.univ.erase c₁).erase c₂).erase j, B r₃ k ≤ 1 := by
            calc ∑ k ∈ ((Finset.univ.erase c₁).erase c₂).erase j, B r₃ k
                ≤ ∑ _k ∈ ((Finset.univ.erase c₁).erase c₂).erase j, (1 : ℤ) :=
                  Finset.sum_le_sum fun k _ ↦ by rcases hbin r₃ k with h | h <;> omega
              _ = 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hjmem, hcard2]; norm_num
          have := Finset.add_sum_erase ((Finset.univ.erase c₁).erase c₂) (fun k ↦ B r₃ k) hjmem
          omega
        · exact h1
      let w : Fin 4 → ℤ := fun i ↦ if i = 0 ∨ i = r₃ then 1 else -1
      have hw0 : w ≠ 0 := fun h ↦ by have := congrFun h 0; simp [w] at this
      have hwB : w ᵥ* B = 0 := by
        ext j
        have hsum_w : (w ᵥ* B) j = 2 * (B 0 j + B r₃ j) - ∑ i : Fin 4, B i j := by
          simp only [vecMul, dotProduct]
          have hpt : ∀ i : Fin 4, w i * B i j = (if i = 0 ∨ i = r₃ then 2 * B i j else 0) - B i j :=
            fun i ↦ by dsimp only [w]; split_ifs <;> ring
          simp_rw [hpt, Finset.sum_sub_distrib]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr30, Finset.mem_univ r₃⟩)]
          have hzero : ∑ i ∈ (Finset.univ.erase (0 : Fin 4)).erase r₃,
              (if i = 0 ∨ i = r₃ then 2 * B i j else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne3 := (Finset.mem_erase.mp hi).1
              have hne0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
              simp [hne0, hne3]
          rw [hzero]; simp; ring
        rw [hsum_w, hcol2 j]
        by_cases hj1 : j = c₁; · simp [hj1, h0c1, hr3c1]
        by_cases hj2 : j = c₂; · simp [hj2, h0c2, hr3c2]
        rw [h0other j hj1 hj2, hr3other j hj1 hj2]; norm_num
      exact hdet_ne (det_eq_zero_of_vecMul_eq_zero hw0 hwB)

private lemma compMinNonTU_fin5 {B : Matrix (Fin 5) (Fin 5) ℤ}
    (hB : B.IsComplementMinimallyNonTU) :
    (borderedCoreMatrix B).IsSignedPermEquiv thickInterlaceSix := by
  classical
  let totalSum : Matrix (Fin 5) (Fin 5) ℤ → ℕ := fun M ↦ ∑ i, ∑ j, (M i j).toNat
  have hsum_cast : ∀ M : Matrix (Fin 5) (Fin 5) ℤ, M.IsBinaryMatrix →
      ((totalSum M : ℕ) : ℤ) = ∑ i, ∑ j, M i j := fun M hM ↦ by
    simp only [totalSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hM i j with h | h <;> simp [h]
  have hex : ∃ s, ∃ M, B.IsComplementEquiv M ∧ totalSum M = s := ⟨totalSum B, B, .refl, rfl⟩
  obtain ⟨M, hBM, hMsum⟩ := Nat.find_spec hex
  have hmin : ∀ M', B.IsComplementEquiv M' → totalSum M ≤ totalSum M' :=
    fun M' hM' ↦ hMsum ▸ Nat.find_min' hex ⟨M', hM', rfl⟩
  have hM : M.IsComplementMinimallyNonTU := isComplementMinimallyNonTU_of_compEquiv hB hBM
  obtain ⟨hbin, hdet2, hrow_even, hcol_even, hrow_ge, hcol_ge⟩ := compMinNonTU_props hM
  have hdet_ne : M.det ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  let R : Fin 5 → ℤ := fun i ↦ ∑ j, M i j
  let C : Fin 5 → ℤ := fun j ↦ ∑ i, M i j
  have hR_24 : ∀ i, R i = 2 ∨ R i = 4 := fun i ↦ by
    have hle := binary_sum_le_card (hbin i); obtain ⟨q, hq⟩ := hrow_even i
    have := hrow_ge i; dsimp only [R]; omega
  have hC_24 : ∀ j, C j = 2 ∨ C j = 4 := fun j ↦ by
    have hle := binary_sum_le_card (fun i ↦ hbin i j); obtain ⟨q, hq⟩ := hcol_even j
    have := hcol_ge j; dsimp only [C]; omega
  have hrowComp_delta : ∀ r : Fin 5, 0 ≤ ∑ j : Fin 5, M r j * (6 - 2 * C j) := fun r ↦ by
    let M' := rowComplement M r
    have hM'bin : M'.IsBinaryMatrix :=
      isBinaryMatrix_of_compEquiv hbin (.single (.row M r))
    have hleZ : ∑ i : Fin 5, ∑ j : Fin 5, M i j ≤ ∑ i : Fin 5, ∑ j : Fin 5, M' i j := by
      rw [← hsum_cast M hbin, ← hsum_cast M' hM'bin]
      exact_mod_cast hmin M' (hBM.trans (.single (.row M r)))
    have hcol_M' : ∀ j : Fin 5, ∑ i : Fin 5, M' i j = C j + M r j * (6 - 2 * C j) := fun j ↦ by
      rcases hbin r j with h0 | h1
      · have heq : ∀ i, M' i j = M i j := fun i ↦ by
          simp only [M', rowComplement_apply, h0]; split_ifs with hir
          · subst hir; exact h0.symm
          · rcases hbin i j with h | h <;> simp [h]
        simp [heq, h0, C]
      · have heq : ∀ i, M' i j = if i = r then 1 else 1 - M i j := fun i ↦ by
          simp only [M', rowComplement_apply, h1]; split_ifs
          · rfl
          · rcases hbin i j with h | h <;> simp [h]
        have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ M i j) (Finset.mem_univ r)
        have hsplit' := Finset.add_sum_erase Finset.univ (fun i ↦ M' i j) (Finset.mem_univ r)
        have hsum_er : ∑ i ∈ Finset.univ.erase r, M' i j =
            4 - ∑ i ∈ Finset.univ.erase r, M i j := by
          calc ∑ i ∈ Finset.univ.erase r, M' i j
              = ∑ i ∈ Finset.univ.erase r, (1 - M i j) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  simp only [heq i, (Finset.mem_erase.mp hi).1, ↓reduceIte]
            _ = 4 - ∑ i ∈ Finset.univ.erase r, M i j := by
                rw [Finset.sum_sub_distrib, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
                norm_num
        have hMr' : M' r j = 1 := by simp [heq r]
        rw [hMr', hsum_er] at hsplit'
        dsimp only [C]; rw [h1, one_mul]; omega
    have hleZ' : ∑ j : Fin 5, ∑ i : Fin 5, M i j ≤ ∑ j : Fin 5, ∑ i : Fin 5, M' i j := by
      have h1 : ∑ i : Fin 5, ∑ j : Fin 5, M i j = ∑ j : Fin 5, ∑ i : Fin 5, M i j :=
        Finset.sum_comm
      have h2 : ∑ i : Fin 5, ∑ j : Fin 5, M' i j = ∑ j : Fin 5, ∑ i : Fin 5, M' i j :=
        Finset.sum_comm
      linarith
    simp_rw [hcol_M', Finset.sum_add_distrib] at hleZ'
    have hCsum : ∑ j : Fin 5, ∑ i : Fin 5, M i j = ∑ j : Fin 5, C j := rfl
    linarith
  have hsum_C : 0 ≤ ∑ j : Fin 5, C j * (6 - 2 * C j) := by
    have h1 := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 5))) fun r _ ↦ hrowComp_delta r
    rw [Finset.sum_comm] at h1
    simpa only [← Finset.sum_mul, C] using h1
  let S4 : Finset (Fin 5) := Finset.univ.filter (fun j ↦ C j = 4)
  let R4 : Finset (Fin 5) := Finset.univ.filter (fun i ↦ R i = 4)
  have hS4_sum : ∑ j : Fin 5, C j * (6 - 2 * C j) = 20 - 12 * (S4.card : ℤ) := by
    have hterm : ∀ j : Fin 5, C j * (6 - 2 * C j) = 4 - (if C j = 4 then 12 else 0) := fun j ↦ by
      rcases hC_24 j with h | h <;> simp [h]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change (5 : ℕ) • (4 : ℤ) - (S4.card : ℤ) * 12 = 20 - 12 * (S4.card : ℤ)
    norm_num; ring
  have hS4_le1 : S4.card ≤ 1 := by omega
  have hR4_eq_S4 : R4.card = S4.card := by
    have hRtot : ∑ i : Fin 5, R i = 10 + 2 * (R4.card : ℤ) := by
      have ht : ∀ i : Fin 5, R i = 2 + if R i = 4 then 2 else 0 := fun i ↦ by
        rcases hR_24 i with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ ht i]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      change (5 : ℕ) • (2 : ℤ) + (R4.card : ℤ) * 2 = 10 + 2 * (R4.card : ℤ)
      norm_num; ring
    have hCtot : ∑ j : Fin 5, C j = 10 + 2 * (S4.card : ℤ) := by
      have ht : ∀ j : Fin 5, C j = 2 + if C j = 4 then 2 else 0 := fun j ↦ by
        rcases hC_24 j with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun j _ ↦ ht j]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      change (5 : ℕ) • (2 : ℤ) + (S4.card : ℤ) * 2 = 10 + 2 * (S4.card : ℤ)
      norm_num; ring
    have hcomm : ∑ i : Fin 5, R i = ∑ j : Fin 5, C j := Finset.sum_comm
    omega
  have hM_perm : (borderedCoreMatrix M).IsSignedPermEquiv thickInterlaceSix := by
    rcases (by omega : S4.card = 1 ∨ S4.card = 0) with hcard1 | hcard0
    · exfalso
      obtain ⟨j₀, hj₀S⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨i₀, hi₀R⟩ := Finset.card_eq_one.mp (hR4_eq_S4.trans hcard1)
      have hmem_j0 : j₀ ∈ S4 := hj₀S ▸ Finset.mem_singleton_self j₀
      have hmem_i0 : i₀ ∈ R4 := hi₀R ▸ Finset.mem_singleton_self i₀
      have hCj0 : C j₀ = 4 := (Finset.mem_filter.mp hmem_j0).2
      have hC_ne : ∀ j, j ≠ j₀ → C j = 2 := fun j hne ↦ by
        have hnot : j ∉ S4 := by rw [hj₀S]; exact Finset.notMem_singleton.mpr hne
        exact (hC_24 j).resolve_right
          (fun h4 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h4⟩))
      have hRi0 : R i₀ = 4 := (Finset.mem_filter.mp hmem_i0).2
      have hR_ne : ∀ i, i ≠ i₀ → R i = 2 := fun i hne ↦ by
        have hnot : i ∉ R4 := by rw [hi₀R]; exact Finset.notMem_singleton.mpr hne
        exact (hR_24 i).resolve_right
          (fun h4 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h4⟩))
      rcases hbin i₀ j₀ with h0 | h1
      · -- Case `M i₀ j₀ = 0`: `4 ∣ M.det`, contradicting `|det M| = 2`.
        have hrow_i0 : ∀ j, j ≠ j₀ → M i₀ j = 1 := fun j hne ↦ by
          rcases hbin i₀ j with h0' | h1'
          · exfalso
            have hle : ∑ k ∈ (Finset.univ.erase j₀).erase j, M i₀ k ≤ 3 := by
              calc ∑ k ∈ (Finset.univ.erase j₀).erase j, M i₀ k
                  ≤ ∑ _k ∈ (Finset.univ.erase j₀).erase j, (1 : ℤ) :=
                    Finset.sum_le_sum fun k _ ↦ by rcases hbin i₀ k with h | h <;> omega
                _ = 3 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
                      ⟨hne, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ j₀),
                      Finset.card_univ, Fintype.card_fin]; norm_num
            have hs1 := Finset.add_sum_erase Finset.univ (fun k ↦ M i₀ k) (Finset.mem_univ j₀)
            have hs2 := Finset.add_sum_erase (Finset.univ.erase j₀) (fun k ↦ M i₀ k)
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            dsimp only [R] at hRi0; omega
          · exact h1'
        let w : Fin 5 → ℤ := fun i ↦ if i = i₀ then -1 else 1
        have hwM : w ᵥ* M = (4 : ℤ) • Pi.single j₀ (1 : ℤ) := by
          ext j
          have hsum_w : (w ᵥ* M) j = C j - 2 * M i₀ j := by
            simp only [vecMul, dotProduct, C]
            have hpt : ∀ i : Fin 5, w i * M i j = M i j - if i = i₀ then 2 * M i j else 0 :=
              fun i ↦ by dsimp only [w]; split_ifs <;> ring
            simp_rw [hpt]
            simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum_w]
          by_cases hj : j = j₀
          · subst hj; simp [hCj0, h0]
          · simp [hj, hC_ne j hj, hrow_i0 j hj]
        have hmul : M.det • w = (4 : ℤ) • (Pi.single j₀ (1 : ℤ) ᵥ* M.adjugate) := by
          calc M.det • w = w ᵥ* (M.det • (1 : Matrix (Fin 5) (Fin 5) ℤ)) := by
                rw [vecMul_smul, vecMul_one]
            _ = (w ᵥ* M) ᵥ* M.adjugate := by rw [← mul_adjugate, vecMul_vecMul]
            _ = (4 : ℤ) • (Pi.single j₀ (1 : ℤ) ᵥ* M.adjugate) := by rw [hwM, smul_vecMul]
        have hi0_eq := congrFun hmul i₀
        simp only [Pi.smul_apply, smul_eq_mul, w, ↓reduceIte, mul_neg_one] at hi0_eq
        omega
      · -- Case `M i₀ j₀ = 1`: linear dependence ⇒ `M.det = 0`.
        have hex_j1 : ∃ j₁ : Fin 5, j₁ ≠ j₀ ∧ M i₀ j₁ = 0 := by
          by_contra h; push Not at h
          have hall : ∀ j, M i₀ j = 1 := fun j ↦
            if hj : j = j₀ then hj ▸ h1 else (hbin i₀ j).resolve_left (h j hj)
          have := (binary_sum_eq_card_iff (hbin i₀)).mpr hall; dsimp only [R] at hRi0; omega
        obtain ⟨j₁, hj10, hj1_zero⟩ := hex_j1
        have hrow_i0 : ∀ j, j ≠ j₁ → M i₀ j = 1 := fun j hne ↦ by
          rcases hbin i₀ j with h0' | h1'
          · exfalso
            have hle : ∑ k ∈ (Finset.univ.erase j₁).erase j, M i₀ k ≤ 3 := by
              calc ∑ k ∈ (Finset.univ.erase j₁).erase j, M i₀ k
                  ≤ ∑ _k ∈ (Finset.univ.erase j₁).erase j, (1 : ℤ) :=
                    Finset.sum_le_sum fun k _ ↦ by rcases hbin i₀ k with h | h <;> omega
                _ = 3 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
                      ⟨hne, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ j₁),
                      Finset.card_univ, Fintype.card_fin]; norm_num
            have hs1 := Finset.add_sum_erase Finset.univ (fun k ↦ M i₀ k) (Finset.mem_univ j₁)
            have hs2 := Finset.add_sum_erase (Finset.univ.erase j₁) (fun k ↦ M i₀ k)
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            dsimp only [R] at hRi0; omega
          · exact h1'
        have hex_i1 : ∃ i₁ : Fin 5, i₁ ≠ i₀ ∧ M i₁ j₀ = 0 := by
          by_contra h; push Not at h
          have hall : ∀ i, M i j₀ = 1 := fun i ↦
            if hi : i = i₀ then hi ▸ h1 else (hbin i j₀).resolve_left (h i hi)
          have := (binary_sum_eq_card_iff (fun i ↦ hbin i j₀)).mpr hall
          dsimp only [C] at hCj0; omega
        obtain ⟨i₁, hi10, hi1_zero⟩ := hex_i1
        have hcol_j0 : ∀ i, i ≠ i₁ → M i j₀ = 1 := fun i hne ↦ by
          rcases hbin i j₀ with h0' | h1'
          · exfalso
            have hle : ∑ k ∈ (Finset.univ.erase i₁).erase i, M k j₀ ≤ 3 := by
              calc ∑ k ∈ (Finset.univ.erase i₁).erase i, M k j₀
                  ≤ ∑ _k ∈ (Finset.univ.erase i₁).erase i, (1 : ℤ) :=
                    Finset.sum_le_sum fun k _ ↦ by rcases hbin k j₀ with h | h <;> omega
                _ = 3 := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr
                      ⟨hne, Finset.mem_univ i⟩), Finset.card_erase_of_mem (Finset.mem_univ i₁),
                      Finset.card_univ, Fintype.card_fin]; norm_num
            have hs1 := Finset.add_sum_erase Finset.univ (fun k ↦ M k j₀) (Finset.mem_univ i₁)
            have hs2 := Finset.add_sum_erase (Finset.univ.erase i₁) (fun k ↦ M k j₀)
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
            dsimp only [C] at hCj0; omega
          · exact h1'
        obtain ⟨a, b, hab, ha1, hb1, _⟩ :=
          binary_sum_eq_two_exists_pair (fun i ↦ hbin i j₁) (hC_ne j₁ hj10)
        have ha_ne0 : a ≠ i₀ := fun h ↦ by subst h; omega
        have hb_ne0 : b ≠ i₀ := fun h ↦ by subst h; omega
        rcases hbin i₁ j₁ with hi1j1 | hi1j1
        · have ha_ne1 : a ≠ i₁ := fun h ↦ by subst h; omega
          have hb_ne1 : b ≠ i₁ := fun h ↦ by subst h; omega
          have haj0 : M a j₀ = 1 := hcol_j0 a ha_ne1
          have hbj0 : M b j₀ = 1 := hcol_j0 b hb_ne1
          have hreq : M a = M b := by
            obtain ⟨x, hx0, hxa, hxa0⟩ := binary_sum_eq_two_other (hbin a) (hR_ne a ha_ne0) haj0
            have hx_eq : j₁ = x := by by_contra hne; have := hxa0 j₁ hj10 hne; omega
            obtain ⟨y, hy0, hyb, hyb0⟩ := binary_sum_eq_two_other (hbin b) (hR_ne b hb_ne0) hbj0
            have hy_eq : j₁ = y := by by_contra hne; have := hyb0 j₁ hj10 hne; omega
            ext j
            by_cases hj : j = j₀; · simp [hj, haj0, hbj0]
            by_cases hj' : j = j₁; · simp [hj', ha1, hb1]
            rw [hxa0 j hj (hx_eq ▸ hj'), hyb0 j hj (hy_eq ▸ hj')]
          exact hdet_ne (det_zero_of_row_eq hab hreq)
        · obtain ⟨i₂, hi21, hi2j1, _⟩ :=
            binary_sum_eq_two_other (fun i ↦ hbin i j₁) (hC_ne j₁ hj10) hi1j1
          have hi20 : i₂ ≠ i₀ := fun h ↦ by subst h; omega
          have hi2j0 : M i₂ j₀ = 1 := hcol_j0 i₂ hi21
          obtain ⟨y, hy0, _, hy0_other⟩ :=
            binary_sum_eq_two_other (hbin i₂) (hR_ne i₂ hi20) hi2j0
          have hy_eq : j₁ = y := by by_contra hne; have := hy0_other j₁ hj10 hne; omega
          let w : Fin 5 → ℤ := fun i ↦ if i = i₀ ∨ i = i₂ then 1 else -1
          have hw0 : w ≠ 0 := fun h ↦ by have := congrFun h i₀; simp [w] at this
          have hwM : w ᵥ* M = 0 := by
            ext j
            have hsum_w : (w ᵥ* M) j = 2 * (M i₀ j + M i₂ j) - C j := by
              simp only [vecMul, dotProduct, C]
              have hpt : ∀ i : Fin 5,
                  w i * M i j = (if i = i₀ ∨ i = i₂ then 2 * M i j else 0) - M i j :=
                fun i ↦ by dsimp only [w]; split_ifs <;> ring
              simp_rw [hpt, Finset.sum_sub_distrib]
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi20, Finset.mem_univ i₂⟩)]
              have hz : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
                  (if i = i₀ ∨ i = i₂ then 2 * M i j else 0) = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by
                  have hne2 := (Finset.mem_erase.mp hi).1
                  have hne0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
                  simp [hne0, hne2]
              rw [hz]; simp; ring
            rw [hsum_w]
            by_cases hj : j = j₀; · rw [hj]; simp [h1, hi2j0, hCj0]
            by_cases hj' : j = j₁; · rw [hj']; simp [hj1_zero, hi2j1, hC_ne j₁ hj10]
            rw [hrow_i0 j hj', hy0_other j hj (hy_eq ▸ hj'), hC_ne j hj]; norm_num
          exact hdet_ne (det_eq_zero_of_vecMul_eq_zero hw0 hwM)
    · -- Case `S4.card = 0`: all row/col sums are 2 ⇒ 5-cycle `oddCycleCoreFive`.
      have hC2 : ∀ j : Fin 5, C j = 2 := fun j ↦
        (hC_24 j).resolve_right fun h4 ↦ by
          have : j ∈ S4 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h4⟩
          rw [Finset.card_eq_zero.mp hcard0] at this; exact Finset.notMem_empty _ this
      have hR2 : ∀ i : Fin 5, R i = 2 := fun i ↦
        (hR_24 i).resolve_right fun h4 ↦ by
          have : i ∈ R4 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h4⟩
          rw [Finset.card_eq_zero.mp (hR4_eq_S4.trans hcard0)] at this
          exact Finset.notMem_empty _ this
      let r0 : Fin 5 := 0
      obtain ⟨c0, c1, hc01, hr0c0, hr0c1, hr0_0⟩ := binary_sum_eq_two_exists_pair (hbin r0) (hR2 r0)
      obtain ⟨r1, hr10, hr1c1, hc1_0⟩ := binary_sum_eq_two_other (fun i ↦ hbin i c1) (hC2 c1) hr0c1
      obtain ⟨c2, hc21, hr1c2, hr1_0⟩ := binary_sum_eq_two_other (hbin r1) (hR2 r1) hr1c1
      have hc20 : c2 ≠ c0 := fun h ↦ by
        subst c2
        refine hdet_ne (det_zero_of_row_eq hr10 (funext fun j ↦ ?_))
        by_cases hj0 : j = c0; · rw [hj0, hr1c2, hr0c0]
        by_cases hj1 : j = c1; · rw [hj1, hr1c1, hr0c1]
        rw [hr1_0 j hj1 hj0, hr0_0 j hj0 hj1]
      obtain ⟨r2, hr21, hr2c2, hc2_0⟩ := binary_sum_eq_two_other (fun i ↦ hbin i c2) (hC2 c2) hr1c2
      have hr20 : r2 ≠ r0 := fun h ↦ by subst h; have := hr0_0 c2 hc20 hc21; omega
      obtain ⟨c3, hc32, hr2c3, hr2_0⟩ := binary_sum_eq_two_other (hbin r2) (hR2 r2) hr2c2
      have hc31 : c3 ≠ c1 := fun h ↦ by subst h; have := hc1_0 r2 hr20 hr21; omega
      have hc30 : c3 ≠ c0 := fun h ↦ by
        subst c3
        have hrem_card : (Finset.univ \ ({r0, r1, r2} : Finset (Fin 5))).card = 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have h3 : ({r0, r1, r2} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hr21.symm]
            · simp [hr10.symm, hr20.symm]
          omega
        obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hrem_card
        have ha_mem : a ∈ Finset.univ \ ({r0, r1, r2} : Finset (Fin 5)) :=
          hset ▸ Finset.mem_insert_self a {b}
        have hb_mem : b ∈ Finset.univ \ ({r0, r1, r2} : Finset (Fin 5)) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have ha_ne : a ≠ r0 ∧ a ≠ r1 ∧ a ≠ r2 := by simpa [Finset.mem_sdiff] using ha_mem
        have hb_ne : b ≠ r0 ∧ b ≠ r1 ∧ b ≠ r2 := by simpa [Finset.mem_sdiff] using hb_mem
        have hc0_0 : ∀ i, i ≠ r0 → i ≠ r2 → M i c0 = 0 := by
          obtain ⟨x, hx0, hxc0, hx0'⟩ := binary_sum_eq_two_other (fun i ↦ hbin i c0) (hC2 c0) hr0c0
          have hx2 : r2 = x := by by_contra hne; have := hx0' r2 hr20 hne; omega
          exact fun i hi0 hi2 ↦ hx0' i hi0 (hx2 ▸ hi2)
        have hzero3 : ∀ r, r ≠ r0 → r ≠ r1 → r ≠ r2 →
            M r c0 = 0 ∧ M r c1 = 0 ∧ M r c2 = 0 := fun r h0 h1 h2 ↦
          ⟨hc0_0 r h0 h2, hc1_0 r h0 h1, hc2_0 r h1 h2⟩
        have hall1 : ∀ r, r ≠ r0 → r ≠ r1 → r ≠ r2 →
            ∀ j, j ≠ c0 → j ≠ c1 → j ≠ c2 → M r j = 1 := fun r h0 h1 h2 j hj0 hj1 hj2 ↦ by
          obtain ⟨z0, z1, z2⟩ := hzero3 r h0 h1 h2
          let U : Finset (Fin 5) := ((Finset.univ.erase c0).erase c1).erase c2
          have hUcard : U.card = 2 := by
            rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
              Finset.card_univ, Fintype.card_fin]
            · exact Finset.mem_univ _
            · exact Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨hc21, Finset.mem_erase.mpr ⟨hc20, Finset.mem_univ _⟩⟩
          have hUsum : ∑ k ∈ U, M r k = 2 := by
            have hs0 := Finset.add_sum_erase Finset.univ (fun k ↦ M r k) (Finset.mem_univ c0)
            have hs1 := Finset.add_sum_erase (Finset.univ.erase c0) (fun k ↦ M r k)
              (Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ c1⟩)
            have hs2 := Finset.add_sum_erase ((Finset.univ.erase c0).erase c1) (fun k ↦ M r k)
              (Finset.mem_erase.mpr ⟨hc21, Finset.mem_erase.mpr ⟨hc20, Finset.mem_univ c2⟩⟩)
            have := hR2 r; dsimp only [R, U] at this ⊢; omega
          rcases hbin r j with h0' | h1'
          · exfalso
            have hjU : j ∈ U := Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr
              ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩⟩
            have hle1 : ∑ k ∈ U.erase j, M r k ≤ 1 := by
              calc ∑ k ∈ U.erase j, M r k ≤ ∑ _k ∈ U.erase j, (1 : ℤ) :=
                    Finset.sum_le_sum fun k _ ↦ by rcases hbin r k with h' | h' <;> omega
                _ = 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hjU, hUcard]; norm_num
            have := Finset.add_sum_erase U (fun k ↦ M r k) hjU; omega
          · exact h1'
        refine hdet_ne (det_zero_of_row_eq hab (funext fun j ↦ ?_))
        by_cases hj0 : j = c0
        · rw [hj0, (hzero3 a ha_ne.1 ha_ne.2.1 ha_ne.2.2).1,
            (hzero3 b hb_ne.1 hb_ne.2.1 hb_ne.2.2).1]
        by_cases hj1 : j = c1
        · rw [hj1, (hzero3 a ha_ne.1 ha_ne.2.1 ha_ne.2.2).2.1,
            (hzero3 b hb_ne.1 hb_ne.2.1 hb_ne.2.2).2.1]
        by_cases hj2 : j = c2
        · rw [hj2, (hzero3 a ha_ne.1 ha_ne.2.1 ha_ne.2.2).2.2,
            (hzero3 b hb_ne.1 hb_ne.2.1 hb_ne.2.2).2.2]
        rw [hall1 a ha_ne.1 ha_ne.2.1 ha_ne.2.2 j hj0 hj1 hj2,
          hall1 b hb_ne.1 hb_ne.2.1 hb_ne.2.2 j hj0 hj1 hj2]
      obtain ⟨r3, hr32, hr3c3, hc3_0⟩ := binary_sum_eq_two_other (fun i ↦ hbin i c3) (hC2 c3) hr2c3
      have hr30 : r3 ≠ r0 := fun h ↦ by subst h; have := hr0_0 c3 hc30 hc31; omega
      have hr31 : r3 ≠ r1 := fun h ↦ by subst h; have := hr1_0 c3 hc31 hc32; omega
      obtain ⟨c4, hc43, hr3c4, hr3_0⟩ := binary_sum_eq_two_other (hbin r3) (hR2 r3) hr3c3
      have hc41 : c4 ≠ c1 := fun h ↦ by subst h; have := hc1_0 r3 hr30 hr31; omega
      have hc42 : c4 ≠ c2 := fun h ↦ by subst h; have := hc2_0 r3 hr31 hr32; omega
      have hc40 : c4 ≠ c0 := fun h ↦ by
        subst c4
        let w : Fin 5 → ℤ := fun i ↦
          if i = r0 then 1 else if i = r1 then -1 else if i = r2 then 1 else if i = r3 then -1
          else 0
        have hw0 : w ≠ 0 := fun hz ↦ by have := congrFun hz r0; simp [w] at this
        have hwM : w ᵥ* M = 0 := by
          ext j
          simp only [vecMul, dotProduct, Pi.zero_apply]
          have hsum4 : ∑ i : Fin 5, w i * M i j =
              M r0 j - M r1 j + M r2 j - M r3 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr10, Finset.mem_univ r1⟩),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
                ⟨hr21, Finset.mem_erase.mpr ⟨hr20, Finset.mem_univ r2⟩⟩),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
                ⟨hr32, Finset.mem_erase.mpr ⟨hr31, Finset.mem_erase.mpr
                  ⟨hr30, Finset.mem_univ r3⟩⟩⟩)]
            have hrem0 : ∑ i ∈ (((Finset.univ.erase r0).erase r1).erase r2).erase r3,
                w i * M i j = 0 := Finset.sum_eq_zero fun i hi ↦ by
              have h3 := (Finset.mem_erase.mp hi).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
              have h1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase hi))).1
              have h0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).1
              simp [w, h0, h1, h2, h3]
            rw [hrem0]
            simp only [w, ↓reduceIte, hr10, hr20, hr21, hr30, hr31, hr32]; ring
          rw [hsum4]
          by_cases hj0 : j = c0
          · rw [hj0, hr0c0, hr1_0 c0 hc01 hc20.symm, hr2_0 c0 hc20.symm hc30.symm, hr3c4]; norm_num
          by_cases hj1 : j = c1
          · rw [hj1, hr0c1, hr1c1, hr2_0 c1 hc21.symm hc31.symm, hr3_0 c1 hc31.symm hc01.symm]
            norm_num
          by_cases hj2 : j = c2
          · rw [hj2, hr0_0 c2 hc20 hc21, hr1c2, hr2c2, hr3_0 c2 hc32.symm hc20]; norm_num
          by_cases hj3 : j = c3
          · rw [hj3, hr0_0 c3 hc30 hc31, hr1_0 c3 hc31 hc32, hr2c3, hr3c3]; norm_num
          rw [hr0_0 j hj0 hj1, hr1_0 j hj1 hj2, hr2_0 j hj2 hj3, hr3_0 j hj3 hj0]; norm_num
        exact hdet_ne (det_eq_zero_of_vecMul_eq_zero hw0 hwM)
      obtain ⟨r4, hr43, hr4c4, hc4_0⟩ := binary_sum_eq_two_other (fun i ↦ hbin i c4) (hC2 c4) hr3c4
      have hr40 : r4 ≠ r0 := fun h ↦ by subst h; have := hr0_0 c4 hc40 hc41; omega
      have hr41 : r4 ≠ r1 := fun h ↦ by subst h; have := hr1_0 c4 hc41 hc42; omega
      have hr42 : r4 ≠ r2 := fun h ↦ by subst h; have := hr2_0 c4 hc42 hc43; omega
      have hr4c0 : M r4 c0 = 1 := by
        obtain ⟨x, hx0, hxc0, _⟩ := binary_sum_eq_two_other (fun i ↦ hbin i c0) (hC2 c0) hr0c0
        have hx1 : x ≠ r1 := fun h ↦ by subst h; have := hr1_0 c0 hc01 hc20.symm; omega
        have hx2 : x ≠ r2 := fun h ↦ by subst h; have := hr2_0 c0 hc20.symm hc30.symm; omega
        have hx3 : x ≠ r3 := fun h ↦ by subst h; have := hr3_0 c0 hc30.symm hc40.symm; omega
        have hxr4 : x = r4 := by
          have hcard4 : ({r0, r1, r2, r3} : Finset (Fin 5)).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hr32.symm]
            · simp [hr21.symm, hr31.symm]
            · simp [hr10.symm, hr20.symm, hr30.symm]
          have hcompl : (Finset.univ \ ({r0, r1, r2, r3} : Finset (Fin 5))).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard4]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcompl
          have hxu : x = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, by simp [hx0, hx1, hx2, hx3]⟩)
          have hr4u : r4 = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ r4, by simp [hr40, hr41, hr42, hr43]⟩)
          exact hxu.trans hr4u.symm
        exact hxr4 ▸ hxc0
      let fr : Fin 5 → Fin 5 := fun
        | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4
      let fc : Fin 5 → Fin 5 := fun
        | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
      have hfr_inj : Function.Injective fr := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> dsimp only [fr] at h
        all_goals first
          | rfl | exact absurd h hr10.symm | exact absurd h hr20.symm
          | exact absurd h hr30.symm | exact absurd h hr40.symm | exact absurd h hr10
          | exact absurd h hr21.symm | exact absurd h hr31.symm | exact absurd h hr41.symm
          | exact absurd h hr20 | exact absurd h hr21 | exact absurd h hr32.symm
          | exact absurd h hr42.symm | exact absurd h hr30 | exact absurd h hr31
          | exact absurd h hr32 | exact absurd h hr43.symm | exact absurd h hr40
          | exact absurd h hr41 | exact absurd h hr42 | exact absurd h hr43
      have hfc_inj : Function.Injective fc := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> dsimp only [fc] at h
        all_goals first
          | rfl | exact absurd h hc01 | exact absurd h hc20.symm
          | exact absurd h hc30.symm | exact absurd h hc40.symm | exact absurd h hc01.symm
          | exact absurd h hc21.symm | exact absurd h hc31.symm | exact absurd h hc41.symm
          | exact absurd h hc20 | exact absurd h hc21 | exact absurd h hc32.symm
          | exact absurd h hc42.symm | exact absurd h hc30 | exact absurd h hc31
          | exact absurd h hc32 | exact absurd h hc43.symm | exact absurd h hc40
          | exact absurd h hc41 | exact absurd h hc42 | exact absurd h hc43
      let er : Fin 5 ≃ Fin 5 :=
        Equiv.ofBijective fr ((Fintype.bijective_iff_injective_and_card fr).mpr ⟨hfr_inj, rfl⟩)
      let ec : Fin 5 ≃ Fin 5 :=
        Equiv.ofBijective fc ((Fintype.bijective_iff_injective_and_card fc).mpr ⟨hfc_inj, rfl⟩)
      have hr4_0 : ∀ j, j ≠ c4 → j ≠ c0 → M r4 j = 0 := by
        obtain ⟨x, hx4, _, hx0⟩ := binary_sum_eq_two_other (hbin r4) (hR2 r4) hr4c4
        have hx_eq : c0 = x := by by_contra hne; have := hx0 c0 hc40.symm hne; omega
        exact fun j hj4 hj0 ↦ hx0 j hj4 (hx_eq ▸ hj0)
      have hsub_eq : M.submatrix er ec = oddCycleCoreFive := by
        ext a b
        have hstep : ∀ (i : Fin 5) (a₁ a₂ : Fin 5), M i (ec a₁) = 1 → M i (ec a₂) = 1 →
            (∀ c, c ≠ ec a₁ → c ≠ ec a₂ → M i c = 0) →
            M i (ec b) = if b = a₁ ∨ b = a₂ then 1 else 0 := fun i a₁ a₂ h1 h2 h0 ↦ by
          by_cases hb1 : b = a₁; · subst hb1; simp [h1]
          by_cases hb2 : b = a₂; · subst hb2; simp [h2]
          simp only [hb1, hb2, or_self, ↓reduceIte]
          exact h0 (ec b) (fun h ↦ hb1 (ec.injective h)) (fun h ↦ hb2 (ec.injective h))
        fin_cases a
        · change M r0 (ec b) = oddCycleCoreFive 0 b
          rw [hstep r0 0 1 hr0c0 hr0c1 hr0_0]; fin_cases b <;> decide
        · change M r1 (ec b) = oddCycleCoreFive 1 b
          rw [hstep r1 1 2 hr1c1 hr1c2 hr1_0]; fin_cases b <;> decide
        · change M r2 (ec b) = oddCycleCoreFive 2 b
          rw [hstep r2 2 3 hr2c2 hr2c3 hr2_0]; fin_cases b <;> decide
        · change M r3 (ec b) = oddCycleCoreFive 3 b
          rw [hstep r3 3 4 hr3c3 hr3c4 hr3_0]; fin_cases b <;> decide
        · change M r4 (ec b) = oddCycleCoreFive 4 b
          rw [hstep r4 4 0 hr4c4 hr4c0 hr4_0]; fin_cases b <;> decide
      have hM_eq : M = oddCycleCoreFive.submatrix er.symm ec.symm := by
        ext i j
        have := congrFun (congrFun hsub_eq (er.symm i)) (ec.symm j)
        simpa using this
      exact borderedCoreMatrix_signedPerm_of_perm er.symm ec.symm hM_eq
  exact ((borderedCoreMatrix_signedPerm_of_compEquiv hB.1 hBM).symm).trans hM_perm

/-- Every full thick te-interlace of order `1 ≤ d ≤ 6` is signed-permutation equivalent to
`thickInterlaceFour` (`H_4`) or `thickInterlaceSix` (`H_6`). -/
theorem isSignedPermEquiv_thickInterlaceFour_or_Six {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6)
    {H : Matrix (Fin d) (Fin d) ℤ} (hH : H.IsFullThickTeInterlace) :
    H.IsSignedPermEquiv thickInterlaceFour ∨ H.IsSignedPermEquiv thickInterlaceSix := by
  rcases d with _ | m; · omega
  obtain ⟨B, _, hsp⟩ := exists_isBinaryMatrix_isSignedPermEquiv_borderedCoreMatrix hH.1
  have hB : B.IsComplementMinimallyNonTU :=
    (borderedCoreMatrix_isFullThickTeInterlace_iff B).mp (hsp.symm.isFullThickTeInterlace hH)
  have hm5 : m ≤ 5 := by omega
  interval_cases m
  · obtain ⟨_, hdet2, _, _, _, _⟩ := compMinNonTU_props hB; simp at hdet2
  · obtain ⟨hbin, hdet2, _, _, _, _⟩ := compMinNonTU_props hB
    rw [det_fin_one] at hdet2; rcases hbin 0 0 with h | h <;> simp [h] at hdet2
  · obtain ⟨hbin, hdet2, _, _, _, _⟩ := compMinNonTU_props hB
    rw [det_fin_two] at hdet2
    rcases hbin 0 0 with h00 | h00 <;> rcases hbin 0 1 with h01 | h01 <;>
      rcases hbin 1 0 with h10 | h10 <;> rcases hbin 1 1 with h11 | h11 <;>
      simp [h00, h01, h10, h11] at hdet2
  · exact Or.inl (hsp.trans (compMinNonTU_fin3 hB))
  · exact (not_compMinNonTU_fin4 hB).elim
  · exact Or.inr (hsp.trans (compMinNonTU_fin5 hB))

end Matrix
