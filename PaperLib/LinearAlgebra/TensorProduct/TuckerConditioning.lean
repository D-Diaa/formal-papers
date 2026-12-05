/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ProcrustesPerturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator

import PaperLib.Analysis.Matrix.SparsityNorm
import PaperLib.Analysis.Matrix.SymmetricDavisKahan

/-!
# Tucker Conditioning and Mode Incoherence

Cyclic 3-mode index equivalences (`Matrix.modeCyclicNext`, `Matrix.modeCyclicPrev`,
`Matrix.cyclicOtherModesEquiv`, `Matrix.orderedOtherModesEquiv`), Tucker modewise and global
minimum singular values and condition numbers (`Matrix.modeMinSingularValue`,
`Matrix.tuckerMinSingularValue`, `Matrix.tuckerCondNum`) with orthogonal invariance under
multilinear contraction, and mode/Tucker incoherence parameters (`Matrix.modeIncoherence`,
`Matrix.tuckerIncoherence`) inside `namespace Matrix`.

## Main declarations

* `Matrix.modeCyclicNext`, `Matrix.modeCyclicPrev`, `Matrix.cyclicOtherModesEquiv`,
  `Matrix.orderedOtherModesEquiv`: cyclic and order-preserving equivalences between `Fin 2` and
  `{j : Fin 3 // j ≠ k}`.
* `Matrix.modeMinSingularValue`, `Matrix.tuckerMinSingularValue`, `Matrix.tuckerCondNum`:
  modewise and global minimum target singular values and Tucker condition numbers, with
  nonnegativity, `1 ≤ tuckerCondNum`, and invariance under orthonormal multilinear contraction.
* `Matrix.modeIncoherence`, `Matrix.tuckerIncoherence`: row-norm mode and Tucker incoherence
  parameters, right orthogonal invariance, and `1 ≤ modeIncoherence`, `1 ≤ tuckerIncoherence`.
* `Matrix.tucker_cond_incoherence_fin_three_witness`: explicit `Fin 3` witness with positive
  minimum singular value, condition number `2`, and Tucker incoherence `√2`.
-/

public section

namespace Matrix

/-! ### 1. Cyclic 3-Mode Index Equivalences -/

section CyclicModes

/-- Cyclic successor mode on `Fin 3` (`k + 1`). -/
def modeCyclicNext (k : Fin 3) : Fin 3 := k + 1

/-- Definitional expansion of `Matrix.modeCyclicNext`. -/
theorem modeCyclicNext_def (k : Fin 3) : modeCyclicNext k = k + 1 := by rfl

/-- Cyclic predecessor mode on `Fin 3` (`k + 2`). -/
def modeCyclicPrev (k : Fin 3) : Fin 3 := k + 2

/-- Definitional expansion of `Matrix.modeCyclicPrev`. -/
theorem modeCyclicPrev_def (k : Fin 3) : modeCyclicPrev k = k + 2 := by rfl

@[simp] theorem modeCyclicNext_zero : modeCyclicNext 0 = 1 := by rfl

@[simp] theorem modeCyclicNext_one : modeCyclicNext 1 = 2 := by rfl

@[simp] theorem modeCyclicNext_two : modeCyclicNext 2 = 0 := by rfl

@[simp] theorem modeCyclicPrev_zero : modeCyclicPrev 0 = 2 := by rfl

@[simp] theorem modeCyclicPrev_one : modeCyclicPrev 1 = 0 := by rfl

@[simp] theorem modeCyclicPrev_two : modeCyclicPrev 2 = 1 := by rfl

/-- `modeCyclicNext k ≠ k` on `Fin 3`. -/
theorem modeCyclicNext_ne (k : Fin 3) : modeCyclicNext k ≠ k := by fin_cases k <;> decide

/-- `modeCyclicPrev k ≠ k` on `Fin 3`. -/
theorem modeCyclicPrev_ne (k : Fin 3) : modeCyclicPrev k ≠ k := by fin_cases k <;> decide

/-- `modeCyclicNext k ≠ modeCyclicPrev k` on `Fin 3`. -/
theorem modeCyclicNext_ne_modeCyclicPrev (k : Fin 3) :
    modeCyclicNext k ≠ modeCyclicPrev k := by fin_cases k <;> decide

@[simp] theorem modeCyclicPrev_modeCyclicNext (k : Fin 3) :
    modeCyclicPrev (modeCyclicNext k) = k := by fin_cases k <;> decide

@[simp] theorem modeCyclicNext_modeCyclicPrev (k : Fin 3) :
    modeCyclicNext (modeCyclicPrev k) = k := by fin_cases k <;> decide

/-- Cyclic equivalence `Fin 2 ≃ {j : Fin 3 // j ≠ k}` sending `0 ↦ modeCyclicNext k` and
`1 ↦ modeCyclicPrev k`. -/
def cyclicOtherModesEquiv (k : Fin 3) : Fin 2 ≃ {j : Fin 3 // j ≠ k} where
  toFun t := if t = 0 then ⟨modeCyclicNext k, modeCyclicNext_ne k⟩
    else ⟨modeCyclicPrev k, modeCyclicPrev_ne k⟩
  invFun j := if j.1 = modeCyclicNext k then 0 else 1
  left_inv t := by fin_cases k <;> fin_cases t <;> decide
  right_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases k <;> fin_cases j <;>
      first | exact absurd rfl hj | exact Subtype.ext (by decide +revert)

/-- Definitional expansion of `Matrix.cyclicOtherModesEquiv`. -/
theorem cyclicOtherModesEquiv_def (k : Fin 3) :
    cyclicOtherModesEquiv k =
      { toFun := fun t ↦ if t = 0 then ⟨modeCyclicNext k, modeCyclicNext_ne k⟩
          else ⟨modeCyclicPrev k, modeCyclicPrev_ne k⟩
        invFun := fun j ↦ if j.1 = modeCyclicNext k then 0 else 1
        left_inv := fun t ↦ by fin_cases k <;> fin_cases t <;> decide
        right_inv := fun j ↦ by
          rcases j with ⟨j, hj⟩
          fin_cases k <;> fin_cases j <;>
            first | exact absurd rfl hj | exact Subtype.ext (by decide +revert) } := by rfl

@[simp] theorem cyclicOtherModesEquiv_zero (k : Fin 3) :
    (cyclicOtherModesEquiv k 0).1 = modeCyclicNext k := by simp [cyclicOtherModesEquiv_def]

@[simp] theorem cyclicOtherModesEquiv_one (k : Fin 3) :
    (cyclicOtherModesEquiv k 1).1 = modeCyclicPrev k := by simp [cyclicOtherModesEquiv_def]

@[simp] theorem cyclicOtherModesEquiv_symm_next (k : Fin 3) :
    (cyclicOtherModesEquiv k).symm ⟨modeCyclicNext k, modeCyclicNext_ne k⟩ = 0 := by
  simp [cyclicOtherModesEquiv_def]

@[simp] theorem cyclicOtherModesEquiv_symm_prev (k : Fin 3) :
    (cyclicOtherModesEquiv k).symm ⟨modeCyclicPrev k, modeCyclicPrev_ne k⟩ = 1 := by
  simp [cyclicOtherModesEquiv_def, (modeCyclicNext_ne_modeCyclicPrev k).symm]

/-- Order-preserving equivalence `Fin 2 ≃ {j : Fin 3 // j ≠ k}` via `Fin.succAbove`. -/
def orderedOtherModesEquiv (k : Fin 3) : Fin 2 ≃ {j : Fin 3 // j ≠ k} where
  toFun t := ⟨k.succAbove t, k.succAbove_ne t⟩
  invFun j :=
    if h : (j.1 : ℕ) < k.1 then ⟨(j.1 : ℕ), lt_of_lt_of_le h (Nat.le_of_lt_succ k.2)⟩
    else ⟨(j.1 : ℕ) - 1, by have := Fin.val_ne_of_ne j.2; omega⟩
  left_inv t := by fin_cases k <;> fin_cases t <;> decide
  right_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases k <;> fin_cases j <;>
      first | exact absurd rfl hj | exact Subtype.ext (by decide +revert)

/-- Definitional expansion of `Matrix.orderedOtherModesEquiv`. -/
theorem orderedOtherModesEquiv_def (k : Fin 3) :
    orderedOtherModesEquiv k =
      { toFun := fun t ↦ ⟨k.succAbove t, k.succAbove_ne t⟩
        invFun := fun j ↦
          if h : (j.1 : ℕ) < k.1 then ⟨(j.1 : ℕ), lt_of_lt_of_le h (Nat.le_of_lt_succ k.2)⟩
          else ⟨(j.1 : ℕ) - 1, by have := Fin.val_ne_of_ne j.2; omega⟩
        left_inv := fun t ↦ by fin_cases k <;> fin_cases t <;> decide
        right_inv := fun j ↦ by
          rcases j with ⟨j, hj⟩
          fin_cases k <;> fin_cases j <;>
            first | exact absurd rfl hj | exact Subtype.ext (by decide +revert) } := by rfl

@[simp] theorem orderedOtherModesEquiv_apply (k : Fin 3) (t : Fin 2) :
    (orderedOtherModesEquiv k t).1 = k.succAbove t := by rfl

@[simp] theorem orderedOtherModesEquiv_symm_apply (k : Fin 3) (j : {j : Fin 3 // j ≠ k}) :
    k.succAbove ((orderedOtherModesEquiv k).symm j) = j.1 := by
  simpa only [orderedOtherModesEquiv_apply] using
    congrArg Subtype.val ((orderedOtherModesEquiv k).apply_symm_apply j)

/-- `Matrix.orderedOtherModesEquiv` is strictly monotone into `Fin 3`. -/
theorem lt_of_lt_orderedOtherModesEquiv (k : Fin 3) {t₁ t₂ : Fin 2} (ht : t₁ < t₂) :
    (orderedOtherModesEquiv k t₁).1 < (orderedOtherModesEquiv k t₂).1 := by
  simpa only [orderedOtherModesEquiv_apply] using Fin.strictMono_succAbove k ht

end CyclicModes

/-! ### 2. Tucker Minimum Singular Values and Condition Numbers -/

section Conditioning

/-- Mode-`k` minimum target singular value `σ_{r_k - 1}(modeUnfold k T)` (equal to `0` if
`r k = 0`). -/
noncomputable def modeMinSingularValue {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) : ℝ :=
  if r k = 0 then 0 else (modeUnfold k T).singularValue (r k - 1)

/-- Definitional expansion of `Matrix.modeMinSingularValue`. -/
theorem modeMinSingularValue_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    modeMinSingularValue T r k =
      if r k = 0 then 0 else (modeUnfold k T).singularValue (r k - 1) := by rfl

/-- Nonnegativity of `Matrix.modeMinSingularValue`. -/
theorem modeMinSingularValue_nonneg {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    0 ≤ modeMinSingularValue T r k := by
  rw [modeMinSingularValue_def]; split_ifs
  · exact le_rfl
  · exact Matrix.singularValue_nonneg _ _

@[simp] theorem modeMinSingularValue_of_eq_zero {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} {k : Fin d} (hr : r k = 0) :
    modeMinSingularValue T r k = 0 := by
  simp only [modeMinSingularValue_def, hr, ↓reduceIte]

/-- Expansion of `Matrix.modeMinSingularValue` when `r k ≠ 0`. -/
theorem modeMinSingularValue_of_ne_zero {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) {r : Fin d → ℕ} {k : Fin d} (hr : r k ≠ 0) :
    modeMinSingularValue T r k = (modeUnfold k T).singularValue (r k - 1) := by
  simp only [modeMinSingularValue_def, hr, ↓reduceIte]

/-- Global minimum target mode singular value `min_k modeMinSingularValue T r k` (equal to `0`
when `d = 0`). -/
noncomputable def tuckerMinSingularValue {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) : ℝ :=
  if h : 0 < d then
    Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (modeMinSingularValue T r)
  else 0

/-- Definitional expansion of `Matrix.tuckerMinSingularValue`. -/
theorem tuckerMinSingularValue_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    tuckerMinSingularValue T r =
      if h : 0 < d then
        Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (modeMinSingularValue T r)
      else 0 := by rfl

@[simp] theorem tuckerMinSingularValue_zero {n : Fin 0 → ℕ}
    (T : ((k : Fin 0) → Fin (n k)) → ℝ) (r : Fin 0 → ℕ) :
    tuckerMinSingularValue T r = 0 := by
  simp only [tuckerMinSingularValue_def, lt_irrefl 0, ↓reduceDIte]

/-- Nonnegativity of `Matrix.tuckerMinSingularValue`. -/
theorem tuckerMinSingularValue_nonneg {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    0 ≤ tuckerMinSingularValue T r := by
  rw [tuckerMinSingularValue_def]; split_ifs with h
  · exact Finset.le_inf' _ _ fun k _ ↦ modeMinSingularValue_nonneg T r k
  · exact le_rfl

/-- `Matrix.tuckerMinSingularValue T r ≤ modeMinSingularValue T r k` for every mode `k`. -/
theorem tuckerMinSingularValue_le {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d) :
    tuckerMinSingularValue T r ≤ modeMinSingularValue T r k := by
  simp only [tuckerMinSingularValue_def, Fin.pos k, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Universal lower-bound characterization of `Matrix.tuckerMinSingularValue` for `0 < d`. -/
theorem le_tuckerMinSingularValue_iff {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (c : ℝ) :
    c ≤ tuckerMinSingularValue T r ↔ ∀ k : Fin d, c ≤ modeMinSingularValue T r k := by
  simp only [tuckerMinSingularValue_def, hd, ↓reduceDIte]
  exact ⟨fun h k ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ k)),
    fun h ↦ Finset.le_inf' _ _ fun k _ ↦ h k⟩

private lemma singularValue_modeUnfold_multilinearContract {d : ℕ} {n m : Fin d → ℕ}
    {Q : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) ℝ}
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (k : Fin d) (j : ℕ) :
    (modeUnfold k (multilinearContract Q T)).singularValue j =
      (modeUnfold k T).singularValue j := by
  rw [modeUnfold_multilinearContract]
  have hK : (modeKronOp (fun p : {p : Fin d // p ≠ k} ↦ Q p.1)).IsOrthonormalCols :=
    IsOrthonormalCols.modeKronOp fun p ↦ hQ p.1
  rw [hK.singularValue_mul_transpose_right, (hQ k).singularValue_mul_left]

/-- Multilinear contraction by orthonormal-column mode factors preserves
`Matrix.tuckerMinSingularValue`. -/
theorem tuckerMinSingularValue_multilinearContract {d : ℕ} {n m : Fin d → ℕ}
    {Q : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) ℝ}
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    tuckerMinSingularValue (multilinearContract Q T) r = tuckerMinSingularValue T r := by
  rw [tuckerMinSingularValue_def, tuckerMinSingularValue_def]
  split_ifs with hd
  · congr 1; funext k
    simp only [modeMinSingularValue_def, singularValue_modeUnfold_multilinearContract hQ]
  · rfl

/-- Tucker condition number `sup_k (spectralNorm (modeUnfold k T) / σ_{r_k - 1}(modeUnfold k T))`
(with `0` at modes where `r k = 0` or when `d = 0`). -/
noncomputable def tuckerCondNum {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun k ↦
      if r k = 0 then 0
      else spectralNorm (modeUnfold k T) / (modeUnfold k T).singularValue (r k - 1)
  else 0

/-- Definitional expansion of `Matrix.tuckerCondNum`. -/
theorem tuckerCondNum_def {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    tuckerCondNum T r =
      if h : 0 < d then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun k ↦
          if r k = 0 then 0
          else spectralNorm (modeUnfold k T) / (modeUnfold k T).singularValue (r k - 1)
      else 0 := by rfl

@[simp] theorem tuckerCondNum_zero {n : Fin 0 → ℕ}
    (T : ((k : Fin 0) → Fin (n k)) → ℝ) (r : Fin 0 → ℕ) :
    tuckerCondNum T r = 0 := by
  simp only [tuckerCondNum_def, lt_irrefl 0, ↓reduceDIte]

/-- Nonnegativity of `Matrix.tuckerCondNum`. -/
theorem tuckerCondNum_nonneg {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    0 ≤ tuckerCondNum T r := by
  rw [tuckerCondNum_def]; split_ifs with h
  · obtain ⟨k⟩ := Fin.pos_iff_nonempty.mp h
    refine le_trans ?_ (Finset.le_sup' (f := fun k ↦ if r k = 0 then 0
      else spectralNorm (modeUnfold k T) / (modeUnfold k T).singularValue (r k - 1))
      (Finset.mem_univ k))
    split_ifs
    · exact le_rfl
    · exact div_nonneg (spectralNorm_nonneg _) (Matrix.singularValue_nonneg _ _)
  · exact le_rfl

/-- Modewise lower bound for `Matrix.tuckerCondNum`. -/
theorem le_tuckerCondNum {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) {k : Fin d} (hr : r k ≠ 0) :
    spectralNorm (modeUnfold k T) / (modeUnfold k T).singularValue (r k - 1) ≤
      tuckerCondNum T r := by
  simp only [tuckerCondNum_def, Fin.pos k, ↓reduceDIte]
  have hle := Finset.le_sup' (f := fun k ↦ if r k = 0 then 0
    else spectralNorm (modeUnfold k T) / (modeUnfold k T).singularValue (r k - 1))
    (Finset.mem_univ k)
  simpa only [hr, ↓reduceIte] using hle

/-- If `0 < d` and `0 < tuckerMinSingularValue T r`, then `1 ≤ tuckerCondNum T r`. -/
theorem one_le_tuckerCondNum {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ)
    (hpos : 0 < tuckerMinSingularValue T r) : 1 ≤ tuckerCondNum T r := by
  let k₀ : Fin d := ⟨0, hd⟩
  have hk_pos : 0 < modeMinSingularValue T r k₀ :=
    lt_of_lt_of_le hpos (tuckerMinSingularValue_le T r k₀)
  have hr0 : r k₀ ≠ 0 := by
    intro h0; rw [modeMinSingularValue_of_eq_zero T h0] at hk_pos; exact lt_irrefl 0 hk_pos
  rw [modeMinSingularValue_of_ne_zero T hr0] at hk_pos
  have hge : (modeUnfold k₀ T).singularValue (r k₀ - 1) ≤ spectralNorm (modeUnfold k₀ T) := by
    rw [← singularValue_zero_eq_spectralNorm]
    exact (modeUnfold k₀ T).singularValue_antitone (Nat.zero_le _)
  exact ((one_le_div hk_pos).mpr hge).trans (le_tuckerCondNum T r hr0)

/-- Modewise unfolding spectral norm bound: if `0 < modeMinSingularValue T r k`, then
`spectralNorm (modeUnfold k T) ≤ tuckerCondNum T r * modeMinSingularValue T r k`. -/
theorem spectralNorm_modeUnfold_le_tuckerCondNum_mul {d : ℕ} {n : Fin d → ℕ}
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) (k : Fin d)
    (hk : 0 < modeMinSingularValue T r k) :
    spectralNorm (modeUnfold k T) ≤ tuckerCondNum T r * modeMinSingularValue T r k := by
  have hr0 : r k ≠ 0 := by
    intro h0; rw [modeMinSingularValue_of_eq_zero T h0] at hk; exact lt_irrefl 0 hk
  rw [modeMinSingularValue_of_ne_zero T hr0] at hk ⊢
  exact (div_le_iff₀ hk).mp (le_tuckerCondNum T r hr0)

/-- Multilinear contraction by orthonormal-column mode factors preserves `Matrix.tuckerCondNum`.
-/
theorem tuckerCondNum_multilinearContract {d : ℕ} {n m : Fin d → ℕ}
    {Q : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) ℝ}
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (T : ((k : Fin d) → Fin (n k)) → ℝ) (r : Fin d → ℕ) :
    tuckerCondNum (multilinearContract Q T) r = tuckerCondNum T r := by
  rw [tuckerCondNum_def, tuckerCondNum_def]
  split_ifs with hd
  · congr 1; funext k
    simp only [← singularValue_zero_eq_spectralNorm,
      singularValue_modeUnfold_multilinearContract hQ]
  · rfl

end Conditioning

/-! ### 3. Mode and Tucker Incoherence Parameters -/

section Incoherence

/-- Mode incoherence parameter `√(|m| / r) * U.maxRowEuclideanNorm` of `U : Matrix m (Fin r) ℝ`.
-/
noncomputable def modeIncoherence {m : Type*} [Fintype m] {r : ℕ}
    (U : Matrix m (Fin r) ℝ) : ℝ :=
  Real.sqrt ((Fintype.card m : ℝ) / r) * U.maxRowEuclideanNorm

/-- Definitional expansion of `Matrix.modeIncoherence`. -/
theorem modeIncoherence_def {m : Type*} [Fintype m] {r : ℕ} (U : Matrix m (Fin r) ℝ) :
    modeIncoherence U = Real.sqrt ((Fintype.card m : ℝ) / r) * U.maxRowEuclideanNorm := by rfl

/-- Nonnegativity of `Matrix.modeIncoherence`. -/
theorem modeIncoherence_nonneg {m : Type*} [Fintype m] {r : ℕ} (U : Matrix m (Fin r) ℝ) :
    0 ≤ modeIncoherence U :=
  mul_nonneg (Real.sqrt_nonneg _) U.maxRowEuclideanNorm_nonneg

@[simp] theorem modeIncoherence_zero_right {m : Type*} [Fintype m] (U : Matrix m (Fin 0) ℝ) :
    modeIncoherence U = 0 := by
  simp [modeIncoherence_def]

@[simp] theorem modeIncoherence_of_isEmpty {m : Type*} [Fintype m] [IsEmpty m] {r : ℕ}
    (U : Matrix m (Fin r) ℝ) : modeIncoherence U = 0 := by
  simp [modeIncoherence_def]

/-- Right orthogonal invariance of `Matrix.modeIncoherence`. -/
theorem modeIncoherence_mul_orthogonal {m : Type*} [Fintype m] {r : ℕ}
    (U : Matrix m (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    modeIncoherence (U * Q) = modeIncoherence U := by
  rw [modeIncoherence_def, modeIncoherence_def,
    maxRowEuclideanNorm_mul_of_transpose_mul_self U hQ]

/-- Expressing `U.maxRowEuclideanNorm` via `Matrix.modeIncoherence` when `0 < r`. -/
theorem maxRowEuclideanNorm_eq_modeIncoherence {m : Type*} [Fintype m] {r : ℕ} (hr : 0 < r)
    (U : Matrix m (Fin r) ℝ) :
    U.maxRowEuclideanNorm =
      Real.sqrt ((r : ℝ) / Fintype.card m) * modeIncoherence U := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm_pos
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    simp
  · rw [modeIncoherence_def, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hprod : (r : ℝ) / Fintype.card m * (Fintype.card m / r) = 1 := by
      field_simp
    rw [hprod, Real.sqrt_one, one_mul]

/-- Lower bound `1 ≤ modeIncoherence U` whenever `U : Matrix m (Fin r) ℝ` has orthonormal columns
with `0 < r` and `0 < Fintype.card m`. -/
theorem one_le_modeIncoherence {m : Type*} [Fintype m] {r : ℕ} (hr : 0 < r)
    (hm : 0 < Fintype.card m) {U : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols) :
    1 ≤ modeIncoherence U := by
  have hsum_eq : ∑ i : m, ∑ j : Fin r, ‖U i j‖ ^ 2 = (r : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin r, ∑ i : m, ‖U i j‖ ^ 2
        = ∑ j : Fin r, (Uᵀ * U) j j := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          simp [sq]
      _ = ∑ _j : Fin r, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [isOrthonormalCols_iff.mp hU, Matrix.one_apply_eq]
      _ = (r : ℝ) := by simp
  have hsum_le : ∑ i : m, ∑ j : Fin r, ‖U i j‖ ^ 2 ≤
      (Fintype.card m : ℝ) * U.maxRowEuclideanNorm ^ 2 := by
    calc ∑ i : m, ∑ j : Fin r, ‖U i j‖ ^ 2
        ≤ ∑ _i : m, U.maxRowEuclideanNorm ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ U.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
      _ = (Fintype.card m : ℝ) * U.maxRowEuclideanNorm ^ 2 := by simp
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmpos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hsq : (1 : ℝ) ^ 2 ≤ modeIncoherence U ^ 2 := by
    rw [one_pow, modeIncoherence_def, mul_pow, Real.sq_sqrt (by positivity),
      div_mul_eq_mul_div, le_div_iff₀ hrpos, one_mul]
    exact hsum_eq ▸ hsum_le
  exact (pow_le_pow_iff_left₀ zero_le_one (modeIncoherence_nonneg U) two_ne_zero).mp hsq

/-- Global Tucker incoherence `sup_k modeIncoherence (U k)` (equal to `0` when `d = 0`). -/
noncomputable def tuckerIncoherence {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) : ℝ :=
  if h : 0 < d then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun k ↦ modeIncoherence (U k)
  else 0

/-- Definitional expansion of `Matrix.tuckerIncoherence`. -/
theorem tuckerIncoherence_def {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    tuckerIncoherence U =
      if h : 0 < d then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun k ↦ modeIncoherence (U k)
      else 0 := by rfl

@[simp] theorem tuckerIncoherence_zero {n r : Fin 0 → ℕ}
    (U : (k : Fin 0) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    tuckerIncoherence U = 0 := by
  simp only [tuckerIncoherence_def, lt_irrefl 0, ↓reduceDIte]

/-- Nonnegativity of `Matrix.tuckerIncoherence`. -/
theorem tuckerIncoherence_nonneg {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    0 ≤ tuckerIncoherence U := by
  rw [tuckerIncoherence_def]; split_ifs with h
  · obtain ⟨k⟩ := Fin.pos_iff_nonempty.mp h
    exact (modeIncoherence_nonneg (U k)).trans (Finset.le_sup' (fun j ↦ modeIncoherence (U j))
      (Finset.mem_univ k))
  · exact le_rfl

/-- Every mode incoherence `modeIncoherence (U k)` is bounded by `tuckerIncoherence U`. -/
theorem modeIncoherence_le_tuckerIncoherence {d : ℕ} {n r : Fin d → ℕ}
    (U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (k : Fin d) :
    modeIncoherence (U k) ≤ tuckerIncoherence U := by
  simp only [tuckerIncoherence_def, Fin.pos k, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ modeIncoherence (U j)) (Finset.mem_univ k)

/-- Lower bound `1 ≤ tuckerIncoherence U` when `0 < d`, every factor has orthonormal columns, and
all target ranks satisfy `0 < r k`. -/
theorem one_le_tuckerIncoherence {d : ℕ} (hd : 0 < d) {n r : Fin d → ℕ}
    {U : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ}
    (hU : ∀ k : Fin d, (U k).IsOrthonormalCols) (hr : ∀ k : Fin d, 0 < r k) :
    1 ≤ tuckerIncoherence U := by
  let k₀ : Fin d := ⟨0, hd⟩
  have hn_pos : 0 < Fintype.card (Fin (n k₀)) := by
    have hle := (hU k₀).card_le
    rw [Fintype.card_fin] at hle
    exact lt_of_lt_of_le (hr k₀) hle
  exact (one_le_modeIncoherence (hr k₀) hn_pos (hU k₀)).trans
    (modeIncoherence_le_tuckerIncoherence U k₀)

end Incoherence

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

/-- **Non-vacuity witness on `Fin 3`**: for the `2 × 2 × 2` rank-2 diagonal tensor
`T = 2 e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁`, every mode unfolding has singular values `2` and `1`, yielding
`tuckerMinSingularValue T r = 1` and `tuckerCondNum T r = 2` for `r = ![2, 2, 2]`; and the
rank-1 canonical basis family `U _ = [1, 0]ᵀ` has orthonormal columns with
`tuckerIncoherence U = √2`. -/
theorem tucker_cond_incoherence_fin_three_witness :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let r : Fin 3 → ℕ := fun _ ↦ 2
    let r₁ : Fin 3 → ℕ := fun _ ↦ 1
    let T : ((k : Fin 3) → Fin (n k)) → ℝ := fun θ ↦
      if θ = (fun _ ↦ 0) then 2 else if θ = (fun _ ↦ 1) then 1 else 0
    let U : (k : Fin 3) → Matrix (Fin (n k)) (Fin (r₁ k)) ℝ := fun _ ↦
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    tuckerMinSingularValue T r = 1 ∧
      tuckerCondNum T r = 2 ∧
      (∀ k : Fin 3, (U k).IsOrthonormalCols) ∧
      tuckerIncoherence U = Real.sqrt 2 := by
  intro n r r₁ T U
  have hgram (k : Fin 3) :
      modeUnfold k T * (modeUnfold k T)ᵀ = Matrix.diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single (fun _ ↦ (0 : Fin 2))]
      · simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, T]; norm_num
      · intro rest _ hne
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
        have h1 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 0 := fun heq ↦ ha (by
          have := congrFun heq a.1
          simpa only [a.2, ↓reduceDIte] using this)
        have h2 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 1 := fun heq ↦ by
          have := congrFun heq k
          simp at this
        simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, T, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ (by decide)]
      refine Finset.sum_eq_zero fun rest _ ↦ ?_
      let m₀ : {m : Fin 3 // m ≠ k} := ⟨modeCyclicNext k, modeCyclicNext_ne k⟩
      have ha : (modeUnfold k T 0 rest = 0) ∨ ((modeUnfold k T)ᵀ rest 1 = 0) := by
        by_cases hr0 : rest m₀ = 0
        · right
          have hne0 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 0 := fun heq ↦ by have := congrFun heq k; simp at this
          have hne1 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 1 := fun heq ↦ by
            have := congrFun heq m₀.1
            simp only [m₀, modeCyclicNext_ne k, ↓reduceDIte, hr0] at this
            exact absurd this (by decide)
          simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, T, hne0, hne1]
        · left
          have hne0 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 0 := fun heq ↦ hr0 (by
            have := congrFun heq m₀.1
            simpa only [m₀, modeCyclicNext_ne k, ↓reduceDIte] using this)
          have hne1 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 1 := fun heq ↦ by have := congrFun heq k; simp at this
          simp [Matrix.modeUnfold_apply, T, hne0, hne1]
      change modeUnfold k T 0 rest * (modeUnfold k T)ᵀ rest 1 = 0
      rcases ha with h | h
      · rw [h, zero_mul]
      · rw [h, mul_zero]
    · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ (by decide)]
      refine Finset.sum_eq_zero fun rest _ ↦ ?_
      let m₀ : {m : Fin 3 // m ≠ k} := ⟨modeCyclicNext k, modeCyclicNext_ne k⟩
      have ha : (modeUnfold k T 1 rest = 0) ∨ ((modeUnfold k T)ᵀ rest 0 = 0) := by
        by_cases hr0 : rest m₀ = 0
        · left
          have hne0 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 0 := fun heq ↦ by have := congrFun heq k; simp at this
          have hne1 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 1 := fun heq ↦ by
            have := congrFun heq m₀.1
            simp only [m₀, modeCyclicNext_ne k, ↓reduceDIte, hr0] at this
            exact absurd this (by decide)
          simp [Matrix.modeUnfold_apply, T, hne0, hne1]
        · right
          have hne0 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 0 := fun heq ↦ hr0 (by
            have := congrFun heq m₀.1
            simpa only [m₀, modeCyclicNext_ne k, ↓reduceDIte] using this)
          have hne1 : (fun m : Fin 3 ↦ if h : m = k then (0 : Fin 2) else rest ⟨m, h⟩) ≠
              fun _ ↦ 1 := fun heq ↦ by have := congrFun heq k; simp at this
          simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, T, hne0, hne1]
      change modeUnfold k T 1 rest * (modeUnfold k T)ᵀ rest 0 = 0
      rcases ha with h | h
      · rw [h, zero_mul]
      · rw [h, mul_zero]
    · rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single (fun _ ↦ (1 : Fin 2))]
      · have h01 : (fun _ : Fin 3 ↦ (1 : Fin 2)) ≠ fun _ ↦ 0 := fun heq ↦ by
          have := congrFun heq 0; simp at this
        simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, T, h01]
      · intro rest _ hne
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
        have h1 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 0 := fun heq ↦ by
          have := congrFun heq k; simp at this
        have h2 : (fun m : Fin 3 ↦ if h : m = k then (1 : Fin 2) else rest ⟨m, h⟩) ≠
            fun _ ↦ 1 := fun heq ↦ ha (by
          have := congrFun heq a.1
          simpa only [a.2, ↓reduceDIte] using this)
        simp [Matrix.transpose_apply, Matrix.modeUnfold_apply, T, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsv (k : Fin 3) :
      (modeUnfold k T).singularValue 0 = 2 ∧ (modeUnfold k T).singularValue 1 = 1 := by
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    have hD : D.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hMM : (modeUnfold k T * (modeUnfold k T)ᵀ).IsHermitian := by
      rw [hgram k]; exact hD
    let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    have heig : ∀ i : Fin 2, D.toEuclideanLin (e i) = (![4, 1] i : ℝ) • e i := fun i ↦ by
      ext j; fin_cases i <;> fin_cases j <;>
        simp [D, e, Matrix.toLpLin_apply]
    have hanti : Antitone (![4, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    have hfun := (isSymmetric_toEuclideanLin_iff.mpr hD).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace e hanti heig
    have h0sq : (modeUnfold k T).singularValue 0 ^ 2 = 4 := by
      rw [sq_singularValue_eq_eigenvalues₀_mul_transpose_self _ hMM (by decide)]
      have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
        (congrArg Matrix.toEuclideanLin (hgram k))
        (isSymmetric_toEuclideanLin_iff.mpr hMM) (isSymmetric_toEuclideanLin_iff.mpr hD)
        finrank_euclideanSpace
      change (isSymmetric_toEuclideanLin_iff.mpr hMM).eigenvalues finrank_euclideanSpace 0 = 4
      exact ((congrFun hcongr 0).trans (congrFun hfun 0)).trans (by simp)
    have h1sq : (modeUnfold k T).singularValue 1 ^ 2 = 1 := by
      rw [sq_singularValue_eq_eigenvalues₀_mul_transpose_self _ hMM (by decide)]
      have hcongr := LinearMap.IsSymmetric.eigenvalues_congr
        (congrArg Matrix.toEuclideanLin (hgram k))
        (isSymmetric_toEuclideanLin_iff.mpr hMM) (isSymmetric_toEuclideanLin_iff.mpr hD)
        finrank_euclideanSpace
      change (isSymmetric_toEuclideanLin_iff.mpr hMM).eigenvalues finrank_euclideanSpace 1 = 1
      exact ((congrFun hcongr 1).trans (congrFun hfun 1)).trans (by simp)
    exact ⟨(sq_eq_sq₀ (Matrix.singularValue_nonneg _ _) (by norm_num)).mp
        (h0sq.trans (by norm_num)),
      (sq_eq_sq₀ (Matrix.singularValue_nonneg _ _) zero_le_one).mp
        (h1sq.trans (one_pow 2).symm)⟩
  have hmin : tuckerMinSingularValue T r = 1 := by
    simp only [tuckerMinSingularValue_def, show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    have hfn : modeMinSingularValue T r = fun _ : Fin 3 ↦ (1 : ℝ) := by
      funext k; rw [modeMinSingularValue_of_ne_zero T (by simp [r]),
        show r k - 1 = 1 from rfl, (hsv k).2]
    rw [hfn]
    exact Finset.inf'_const _ 1
  have hcond : tuckerCondNum T r = 2 := by
    simp only [tuckerCondNum_def, show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    have hfn : (fun k : Fin 3 ↦ if r k = 0 then 0 else
        spectralNorm (modeUnfold k T) / (modeUnfold k T).singularValue (r k - 1)) =
        fun _ ↦ (2 : ℝ) := by
      funext k
      simp [r, ← singularValue_zero_eq_spectralNorm, (hsv k).1, (hsv k).2]
    rw [hfn]
    exact Finset.sup'_const _ 2
  have hUorth (k : Fin 3) : (U k).IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply]
  have hUrow (k : Fin 3) : (U k).maxRowEuclideanNorm = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ zero_le_one]
      intro i; rw [rowL2Norm_def, Real.sqrt_le_one]
      fin_cases i <;> simp [U]
    · have hle := (U k).rowL2Norm_le_maxRowEuclideanNorm 0
      simpa [U, rowL2Norm_def, Fin.sum_univ_one] using hle
  have hUincoh : tuckerIncoherence U = Real.sqrt 2 := by
    simp only [tuckerIncoherence_def, show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    have hfn : (fun k : Fin 3 ↦ modeIncoherence (U k)) = fun _ ↦ Real.sqrt 2 := by
      funext k
      rw [modeIncoherence_def, hUrow k, mul_one]
      simp [n, r₁]
    rw [hfn]
    exact Finset.sup'_const _ (Real.sqrt 2)
  exact ⟨hmin, hcond, hUorth, hUincoh⟩

end Witnesses

end Matrix
