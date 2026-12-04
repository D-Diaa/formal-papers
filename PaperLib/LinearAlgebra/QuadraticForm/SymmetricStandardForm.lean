module

public import PaperLib.LinearAlgebra.QuadraticForm.FiniteNormalForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Standard Forms of Symmetric Matrices over Odd Finite Fields

Develops quadratic evaluations, exact ranks, hyperbolic/elliptic/parabolic type characterizations,
full congruence equivalences to `Matrix.standardHyperbolicMatrix`,
`Matrix.standardEllipticMatrix`, and `Matrix.standardParabolicMatrix`, and square-class uniqueness
of the parabolic leading scalar over finite fields of odd characteristic.

## Main declarations

* `Matrix.dotProduct_standardHyperbolicMatrix_mulVec`,
  `Matrix.dotProduct_standardEllipticMatrix_mulVec`,
  `Matrix.dotProduct_standardParabolicMatrix_mulVec`: quadratic form evaluations on standard forms.
* `Matrix.rank_standardHyperbolicMatrix`,
  `Matrix.isHyperbolicSymm_standardHyperbolicMatrix`,
  `Matrix.rank_standardEllipticMatrix`,
  `Matrix.isEllipticSymm_standardEllipticMatrix`,
  `Matrix.rank_standardParabolicMatrix`,
  `Matrix.isParabolicSymm_standardParabolicMatrix`: ranks and types of the standard forms.
* `Matrix.IsHyperbolicSymm.exists_isUnit_congr_standardHyperbolic`,
  `Matrix.IsEllipticSymm.exists_isUnit_congr_standardElliptic`,
  `Matrix.IsParabolicSymm.exists_isUnit_congr_standardParabolic`: full congruence equivalences
  to standard parabolic, hyperbolic, and elliptic forms.
* `Matrix.isSquare_mul_of_congr_standardParabolic_canonicalDiag`,
  `Matrix.isSquare_mul_of_congr_standardParabolic`: square-class invariance of the parabolic
  leading scalar.
-/

public section

namespace Matrix

section StandardBlockDiag

variable {F : Type*}

private def pairBlockCond (offset t r c : ℕ) : Prop :=
  (offset ≤ r ∧ r < offset + 2 * t) ∧
  (offset ≤ c ∧ c < offset + 2 * t) ∧
  (r - offset) / 2 = (c - offset) / 2

private instance instDecidablePairBlockCond (offset t r c : ℕ) :
    Decidable (pairBlockCond offset t r c) :=
  inferInstanceAs (Decidable ((offset ≤ r ∧ r < offset + 2 * t) ∧
    (offset ≤ c ∧ c < offset + 2 * t) ∧ (r - offset) / 2 = (c - offset) / 2))

private lemma pairBlockCond_symm {offset t r c : ℕ} (h : pairBlockCond offset t r c) :
    pairBlockCond offset t c r :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private lemma pairBlockCond_iff_comm {offset t r c : ℕ} :
    pairBlockCond offset t r c ↔ pairBlockCond offset t c r :=
  ⟨pairBlockCond_symm, pairBlockCond_symm⟩

/-- Blockwise `2 × 2` matrix with blocks `[[1, 1], [1, -1]]` on index pairs
`(offset + 2k, offset + 2k + 1)` (`k < t`) and identity elsewhere. -/
private noncomputable def pairDiagMatrix [Field F] (m offset t : ℕ) :
    Matrix (Fin m) (Fin m) F :=
  of fun r c ↦
    if pairBlockCond offset t r c then
      if ((r : ℕ) - offset) % 2 = 1 ∧ ((c : ℕ) - offset) % 2 = 1 then -1 else 1
    else if r = c then 1 else 0

private noncomputable def pairDiagInvMatrix [Field F] (m offset t : ℕ) :
    Matrix (Fin m) (Fin m) F :=
  of fun r c ↦
    if pairBlockCond offset t r c then
      if ((r : ℕ) - offset) % 2 = 1 ∧ ((c : ℕ) - offset) % 2 = 1 then -(2 : F)⁻¹ else (2 : F)⁻¹
    else if r = c then 1 else 0

private lemma pairDiagMatrix_apply_of_cond [Field F] {m offset t : ℕ} {r c : Fin m}
    (h : pairBlockCond offset t r c) :
    pairDiagMatrix (F := F) m offset t r c =
      if ((r : ℕ) - offset) % 2 = 1 ∧ ((c : ℕ) - offset) % 2 = 1 then -1 else 1 := by
  simp [pairDiagMatrix, h]

private lemma pairDiagMatrix_apply_of_not_cond [Field F] {m offset t : ℕ} {r c : Fin m}
    (h : ¬ pairBlockCond offset t r c) :
    pairDiagMatrix (F := F) m offset t r c = if r = c then 1 else 0 := by
  simp [pairDiagMatrix, h]

private lemma pairDiagInvMatrix_apply_of_cond [Field F] {m offset t : ℕ} {r c : Fin m}
    (h : pairBlockCond offset t r c) :
    pairDiagInvMatrix (F := F) m offset t r c =
      if ((r : ℕ) - offset) % 2 = 1 ∧ ((c : ℕ) - offset) % 2 = 1
      then -(2 : F)⁻¹ else (2 : F)⁻¹ := by
  simp [pairDiagInvMatrix, h]

private lemma pairDiagInvMatrix_apply_of_not_cond [Field F] {m offset t : ℕ} {r c : Fin m}
    (h : ¬ pairBlockCond offset t r c) :
    pairDiagInvMatrix (F := F) m offset t r c = if r = c then 1 else 0 := by
  simp [pairDiagInvMatrix, h]

private lemma pairDiagMatrix_transpose [Field F] (m offset t : ℕ) :
    (pairDiagMatrix (F := F) m offset t)ᵀ = pairDiagMatrix m offset t := by
  ext r c
  simp only [transpose_apply, pairDiagMatrix, of_apply]
  by_cases h : pairBlockCond offset t c r
  · have h' : pairBlockCond offset t r c := pairBlockCond_symm h
    simp only [h, h', ↓reduceIte]
    congr 1
    exact propext and_comm
  · have h' : ¬ pairBlockCond offset t r c := fun h0 ↦ h (pairBlockCond_symm h0)
    simp only [h, h', ↓reduceIte, eq_comm]

private lemma pairDiagInvMatrix_transpose [Field F] (m offset t : ℕ) :
    (pairDiagInvMatrix (F := F) m offset t)ᵀ = pairDiagInvMatrix m offset t := by
  ext r c
  simp only [transpose_apply, pairDiagInvMatrix, of_apply]
  by_cases h : pairBlockCond offset t c r
  · have h' : pairBlockCond offset t r c := pairBlockCond_symm h
    simp only [h, h', ↓reduceIte]
    congr 1
    exact propext and_comm
  · have h' : ¬ pairBlockCond offset t r c := fun h0 ↦ h (pairBlockCond_symm h0)
    simp only [h, h', ↓reduceIte, eq_comm]

private lemma isUnit_pairDiagMatrix [Field F] [Invertible (2 : F)] {m offset t : ℕ}
    (hle : offset + 2 * t ≤ m) : IsUnit (pairDiagMatrix (F := F) m offset t) := by
  classical
  have h2 : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
    field_simp [h2ne]; ring
  have hPQ : pairDiagMatrix (F := F) m offset t * pairDiagInvMatrix (F := F) m offset t = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : offset ≤ (r : ℕ) ∧ (r : ℕ) < offset + 2 * t
    · let b : ℕ := ((r : ℕ) - offset) / 2
      let i₀ : Fin m := ⟨offset + 2 * b, by omega⟩
      let i₁ : Fin m := ⟨offset + 2 * b + 1, by omega⟩
      have hne : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
      have hsum : (∑ k : Fin m, pairDiagMatrix (F := F) m offset t r k *
            pairDiagInvMatrix (F := F) m offset t k c) =
          pairDiagMatrix m offset t r i₀ * pairDiagInvMatrix m offset t i₀ c +
            pairDiagMatrix m offset t r i₁ * pairDiagInvMatrix m offset t i₁ c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem, Finset.sum_eq_zero, add_zero]
        intro k hk
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hnot : ¬ pairBlockCond offset t r k := by
          rintro ⟨_, hk_in, hk_div⟩
          have : (k : ℕ) = offset + 2 * b ∨ (k : ℕ) = offset + 2 * b + 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        have hrk : r ≠ k := by
          intro h; subst h
          have : (r : ℕ) = offset + 2 * b ∨ (r : ℕ) = offset + 2 * b + 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        rw [pairDiagMatrix_apply_of_not_cond hnot]
        simp [hrk]
      rw [hsum]
      have hi₀_in : offset ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < offset + 2 * t := by dsimp [i₀]; omega
      have hi₁_in : offset ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) < offset + 2 * t := by dsimp [i₁]; omega
      have hi₀_div : ((i₀ : ℕ) - offset) / 2 = b := by dsimp [i₀]; omega
      have hi₁_div : ((i₁ : ℕ) - offset) / 2 = b := by dsimp [i₁]; omega
      have hi₀_mod : ((i₀ : ℕ) - offset) % 2 = 0 := by dsimp [i₀]; omega
      have hi₁_mod : ((i₁ : ℕ) - offset) % 2 = 1 := by dsimp [i₁]; omega
      have h00 : pairBlockCond offset t i₀ i₀ := ⟨hi₀_in, hi₀_in, rfl⟩
      have h01 : pairBlockCond offset t i₀ i₁ := ⟨hi₀_in, hi₁_in, hi₀_div.trans hi₁_div.symm⟩
      have h10 : pairBlockCond offset t i₁ i₀ := ⟨hi₁_in, hi₀_in, hi₁_div.trans hi₀_div.symm⟩
      have h11 : pairBlockCond offset t i₁ i₁ := ⟨hi₁_in, hi₁_in, rfl⟩
      by_cases hc : (offset ≤ (c : ℕ) ∧ (c : ℕ) < offset + 2 * t) ∧
          b = ((c : ℕ) - offset) / 2
      · have hr_cases : r = i₀ ∨ r = i₁ := by
          have : (r : ℕ) = offset + 2 * b ∨ (r : ℕ) = offset + 2 * b + 1 := by omega
          exact this.imp Fin.ext Fin.ext
        have hc_cases : c = i₀ ∨ c = i₁ := by
          have : (c : ℕ) = offset + 2 * b ∨ (c : ℕ) = offset + 2 * b + 1 := by omega
          exact this.imp Fin.ext Fin.ext
        rcases hr_cases with hr_eq | hr_eq <;> rcases hc_cases with hc_eq | hc_eq
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h00, pairDiagMatrix_apply_of_cond h01,
            pairDiagInvMatrix_apply_of_cond h00, pairDiagInvMatrix_apply_of_cond h10]
          simp [hi₀_mod, hi₁_mod, h2]
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h00, pairDiagMatrix_apply_of_cond h01,
            pairDiagInvMatrix_apply_of_cond h01, pairDiagInvMatrix_apply_of_cond h11]
          simp [hi₀_mod, hi₁_mod, hne]
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h10, pairDiagMatrix_apply_of_cond h11,
            pairDiagInvMatrix_apply_of_cond h00, pairDiagInvMatrix_apply_of_cond h10]
          simp [hi₀_mod, hi₁_mod, hne.symm]
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h10, pairDiagMatrix_apply_of_cond h11,
            pairDiagInvMatrix_apply_of_cond h01, pairDiagInvMatrix_apply_of_cond h11]
          simp [hi₀_mod, hi₁_mod, h2]
      · have hrc : r ≠ c := fun h ↦ by subst h; exact hc ⟨hr, rfl⟩
        have hnc0 : ¬ pairBlockCond offset t i₀ c := fun h ↦ hc ⟨h.2.1, by rw [← hi₀_div, h.2.2]⟩
        have hnc1 : ¬ pairBlockCond offset t i₁ c := fun h ↦ hc ⟨h.2.1, by rw [← hi₁_div, h.2.2]⟩
        have hi₀c : i₀ ≠ c := fun h ↦ by subst h; exact hc ⟨hi₀_in, hi₀_div.symm⟩
        have hi₁c : i₁ ≠ c := fun h ↦ by subst h; exact hc ⟨hi₁_in, hi₁_div.symm⟩
        rw [pairDiagInvMatrix_apply_of_not_cond hnc0, pairDiagInvMatrix_apply_of_not_cond hnc1]
        simp [hi₀c, hi₁c, hrc]
    · have hnotr : ∀ k : Fin m, ¬ pairBlockCond offset t r k := fun k h ↦ hr h.1
      rw [Finset.sum_eq_single r
        (fun k _ hkr ↦ by
          rw [pairDiagMatrix_apply_of_not_cond (hnotr k)]
          simp [hkr.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      rw [pairDiagMatrix_apply_of_not_cond (hnotr r), pairDiagInvMatrix_apply_of_not_cond (hnotr c)]
      simp
  have hQP : pairDiagInvMatrix (F := F) m offset t * pairDiagMatrix (F := F) m offset t = 1 := by
    calc
      pairDiagInvMatrix (F := F) m offset t * pairDiagMatrix (F := F) m offset t
          = (pairDiagInvMatrix (F := F) m offset t)ᵀ * (pairDiagMatrix (F := F) m offset t)ᵀ := by
        rw [pairDiagInvMatrix_transpose, pairDiagMatrix_transpose]
      _ = (pairDiagMatrix (F := F) m offset t * pairDiagInvMatrix (F := F) m offset t)ᵀ := by
        rw [transpose_mul]
      _ = 1 := by rw [hPQ, transpose_one]
  exact ⟨⟨pairDiagMatrix m offset t, pairDiagInvMatrix m offset t, hPQ, hQP⟩, rfl⟩

private lemma pairDiagMatrix_congr_block [Field F] [Invertible (2 : F)] {m offset t : ℕ}
    (hle : offset + 2 * t ≤ m) (d₀ : Fin m → F)
    (hd₀ : ∀ i : Fin m, offset ≤ (i : ℕ) → (i : ℕ) < offset + 2 * t → d₀ i = 0) :
    let H : Matrix (Fin m) (Fin m) F :=
      diagonal d₀ + of fun i j : Fin m ↦
        if pairBlockCond offset t i j ∧ i ≠ j then (2 : F)⁻¹ else 0
    (pairDiagMatrix m offset t)ᵀ * H * pairDiagMatrix m offset t =
      diagonal fun i : Fin m ↦
        if offset ≤ (i : ℕ) ∧ (i : ℕ) < offset + 2 * t then
          if ((i : ℕ) - offset) % 2 = 0 then 1 else -1
        else d₀ i := by
  classical
  intro H
  have h2 : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
    field_simp [h2ne]; ring
  have hPH : ∀ r c : Fin m, (pairDiagMatrix (F := F) m offset t * H) r c =
      if pairBlockCond offset t r c then
        if ((r : ℕ) - offset) % 2 = 1 ∧ ((c : ℕ) - offset) % 2 = 0 then -(2 : F)⁻¹
        else (2 : F)⁻¹
      else if ¬ (offset ≤ (r : ℕ) ∧ (r : ℕ) < offset + 2 * t) ∧ r = c then d₀ r else 0 := by
    intro r c
    rw [Matrix.mul_apply]
    by_cases hr : offset ≤ (r : ℕ) ∧ (r : ℕ) < offset + 2 * t
    · let b := ((r : ℕ) - offset) / 2
      let i₀ : Fin m := ⟨offset + 2 * b, by omega⟩
      let i₁ : Fin m := ⟨offset + 2 * b + 1, by omega⟩
      have hne : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
      have hi₀_in : offset ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < offset + 2 * t := by dsimp [i₀]; omega
      have hi₁_in : offset ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) < offset + 2 * t := by dsimp [i₁]; omega
      have hi₀_div : ((i₀ : ℕ) - offset) / 2 = b := by dsimp [i₀]; omega
      have hi₁_div : ((i₁ : ℕ) - offset) / 2 = b := by dsimp [i₁]; omega
      have hi₀_mod : ((i₀ : ℕ) - offset) % 2 = 0 := by dsimp [i₀]; omega
      have hi₁_mod : ((i₁ : ℕ) - offset) % 2 = 1 := by dsimp [i₁]; omega
      have h00 : pairBlockCond offset t i₀ i₀ := ⟨hi₀_in, hi₀_in, rfl⟩
      have h01 : pairBlockCond offset t i₀ i₁ := ⟨hi₀_in, hi₁_in, hi₀_div.trans hi₁_div.symm⟩
      have h10 : pairBlockCond offset t i₁ i₀ := ⟨hi₁_in, hi₀_in, hi₁_div.trans hi₀_div.symm⟩
      have h11 : pairBlockCond offset t i₁ i₁ := ⟨hi₁_in, hi₁_in, rfl⟩
      have hsum : (∑ k : Fin m, pairDiagMatrix (F := F) m offset t r k * H k c) =
          pairDiagMatrix m offset t r i₀ * H i₀ c + pairDiagMatrix m offset t r i₁ * H i₁ c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem, Finset.sum_eq_zero, add_zero]
        intro k hk
        have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hnot : ¬ pairBlockCond offset t r k := by
          rintro ⟨_, hk_in, hk_div⟩
          have : (k : ℕ) = offset + 2 * b ∨ (k : ℕ) = offset + 2 * b + 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        have hrk : r ≠ k := by
          intro h; subst h
          have : (r : ℕ) = offset + 2 * b ∨ (r : ℕ) = offset + 2 * b + 1 := by omega
          rcases this with h0 | h1
          · exact hk0 (Fin.ext h0)
          · exact hk1 (Fin.ext h1)
        rw [pairDiagMatrix_apply_of_not_cond hnot]
        simp [hrk]
      rw [hsum]
      have hd_i₀ : d₀ i₀ = 0 := hd₀ i₀ hi₀_in.1 hi₀_in.2
      have hd_i₁ : d₀ i₁ = 0 := hd₀ i₁ hi₁_in.1 hi₁_in.2
      by_cases hrc : pairBlockCond offset t r c
      · simp only [hrc, ↓reduceIte]
        have hr_cases : r = i₀ ∨ r = i₁ := by
          have : (r : ℕ) = offset + 2 * b ∨ (r : ℕ) = offset + 2 * b + 1 := by omega
          exact this.imp Fin.ext Fin.ext
        have hc_cases : c = i₀ ∨ c = i₁ := by
          have hcb : b = ((c : ℕ) - offset) / 2 := hrc.2.2
          have hc_in := hrc.2.1
          have : (c : ℕ) = offset + 2 * b ∨ (c : ℕ) = offset + 2 * b + 1 := by omega
          exact this.imp Fin.ext Fin.ext
        rcases hr_cases with hr_eq | hr_eq <;> rcases hc_cases with hc_eq | hc_eq
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h00, pairDiagMatrix_apply_of_cond h01]
          have hHi₀ : H i₀ i₀ = 0 := by simp [H, hd_i₀]
          have hHi₁ : H i₁ i₀ = (2 : F)⁻¹ := by simp [H, h10, hne.symm]
          simp [hi₀_mod, hi₁_mod, hHi₀, hHi₁]
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h00, pairDiagMatrix_apply_of_cond h01]
          have hHi₀ : H i₀ i₁ = (2 : F)⁻¹ := by simp [H, h01, hne]
          have hHi₁ : H i₁ i₁ = 0 := by simp [H, hd_i₁]
          simp [hi₀_mod, hi₁_mod, hHi₀, hHi₁]
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h10, pairDiagMatrix_apply_of_cond h11]
          have hHi₀ : H i₀ i₀ = 0 := by simp [H, hd_i₀]
          have hHi₁ : H i₁ i₀ = (2 : F)⁻¹ := by simp [H, h10, hne.symm]
          simp [hi₀_mod, hi₁_mod, hHi₀, hHi₁]
        · rw [hr_eq, hc_eq, pairDiagMatrix_apply_of_cond h10, pairDiagMatrix_apply_of_cond h11]
          have hHi₀ : H i₀ i₁ = (2 : F)⁻¹ := by simp [H, h01, hne]
          have hHi₁ : H i₁ i₁ = 0 := by simp [H, hd_i₁]
          simp [hi₀_mod, hi₁_mod, hHi₀, hHi₁]
      · simp only [hrc, hr, ↓reduceIte]
        have hnc0 : ¬ pairBlockCond offset t i₀ c :=
          fun h ↦ hrc ⟨hr, h.2.1, by change b = _; rw [← hi₀_div]; exact h.2.2⟩
        have hnc1 : ¬ pairBlockCond offset t i₁ c :=
          fun h ↦ hrc ⟨hr, h.2.1, by change b = _; rw [← hi₁_div]; exact h.2.2⟩
        have hi₀c : i₀ ≠ c :=
          fun h ↦ by subst h; exact hrc ⟨hr, hi₀_in, hi₀_div.symm⟩
        have hi₁c : i₁ ≠ c :=
          fun h ↦ by subst h; exact hrc ⟨hr, hi₁_in, hi₁_div.symm⟩
        have hHi₀ : H i₀ c = 0 := by simp [H, hi₀c, hnc0]
        have hHi₁ : H i₁ c = 0 := by simp [H, hi₁c, hnc1]
        simp [hHi₀, hHi₁]
    · have hnotr : ∀ k : Fin m, ¬ pairBlockCond offset t r k := fun k h ↦ hr h.1
      simp only [hnotr c, hr, not_false_eq_true, true_and, ↓reduceIte]
      rw [Finset.sum_eq_single r
        (fun k _ hkr ↦ by
          rw [pairDiagMatrix_apply_of_not_cond (hnotr k)]
          simp [hkr.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      rw [pairDiagMatrix_apply_of_not_cond (hnotr r)]
      simp only [↓reduceIte, one_mul]
      by_cases hrc : r = c
      · subst hrc; simp [H, hnotr r]
      · simp [H, hnotr c, hrc]
  rw [pairDiagMatrix_transpose]
  ext r c
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hr : offset ≤ (r : ℕ) ∧ (r : ℕ) < offset + 2 * t
  · let b := ((r : ℕ) - offset) / 2
    let i₀ : Fin m := ⟨offset + 2 * b, by omega⟩
    let i₁ : Fin m := ⟨offset + 2 * b + 1, by omega⟩
    have hne : i₀ ≠ i₁ := by simp [Fin.ext_iff, i₀, i₁]
    have hi₀_in : offset ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < offset + 2 * t := by dsimp [i₀]; omega
    have hi₁_in : offset ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) < offset + 2 * t := by dsimp [i₁]; omega
    have hi₀_div : ((i₀ : ℕ) - offset) / 2 = b := by dsimp [i₀]; omega
    have hi₁_div : ((i₁ : ℕ) - offset) / 2 = b := by dsimp [i₁]; omega
    have hi₀_mod : ((i₀ : ℕ) - offset) % 2 = 0 := by dsimp [i₀]; omega
    have hi₁_mod : ((i₁ : ℕ) - offset) % 2 = 1 := by dsimp [i₁]; omega
    have h00 : pairBlockCond offset t i₀ i₀ := ⟨hi₀_in, hi₀_in, rfl⟩
    have h01 : pairBlockCond offset t i₀ i₁ := ⟨hi₀_in, hi₁_in, hi₀_div.trans hi₁_div.symm⟩
    have h10 : pairBlockCond offset t i₁ i₀ := ⟨hi₁_in, hi₀_in, hi₁_div.trans hi₀_div.symm⟩
    have h11 : pairBlockCond offset t i₁ i₁ := ⟨hi₁_in, hi₁_in, rfl⟩
    have hsum : (∑ k : Fin m, (pairDiagMatrix (F := F) m offset t * H) r k *
          pairDiagMatrix m offset t k c) =
        (pairDiagMatrix (F := F) m offset t * H) r i₀ * pairDiagMatrix m offset t i₀ c +
          (pairDiagMatrix (F := F) m offset t * H) r i₁ * pairDiagMatrix m offset t i₁ c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem, Finset.sum_eq_zero, add_zero]
      intro k hk
      have hk1 : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hnot : ¬ pairBlockCond offset t r k := by
        rintro ⟨_, hk_in, hk_div⟩
        have : (k : ℕ) = offset + 2 * b ∨ (k : ℕ) = offset + 2 * b + 1 := by omega
        rcases this with h0 | h1
        · exact hk0 (Fin.ext h0)
        · exact hk1 (Fin.ext h1)
      rw [hPH r k]
      simp [hnot, hr]
    rw [hsum]
    by_cases hrc : pairBlockCond offset t r c
    · have hr_cases : r = i₀ ∨ r = i₁ := by
        have : (r : ℕ) = offset + 2 * b ∨ (r : ℕ) = offset + 2 * b + 1 := by omega
        exact this.imp Fin.ext Fin.ext
      have hc_cases : c = i₀ ∨ c = i₁ := by
        have hcb : b = ((c : ℕ) - offset) / 2 := hrc.2.2
        have hc_in := hrc.2.1
        have : (c : ℕ) = offset + 2 * b ∨ (c : ℕ) = offset + 2 * b + 1 := by omega
        exact this.imp Fin.ext Fin.ext
      rcases hr_cases with hr_eq | hr_eq <;> rcases hc_cases with hc_eq | hc_eq
      · rw [hr_eq, hc_eq, hPH i₀ i₀, hPH i₀ i₁,
          pairDiagMatrix_apply_of_cond h00, pairDiagMatrix_apply_of_cond h10]
        simp [h00, h01, hi₀_in, hi₀_mod, hi₁_mod, h2]
      · rw [hr_eq, hc_eq, hPH i₀ i₀, hPH i₀ i₁,
          pairDiagMatrix_apply_of_cond h01, pairDiagMatrix_apply_of_cond h11]
        simp [h00, h01, hi₀_mod, hi₁_mod, hne]
      · rw [hr_eq, hc_eq, hPH i₁ i₀, hPH i₁ i₁,
          pairDiagMatrix_apply_of_cond h00, pairDiagMatrix_apply_of_cond h10]
        simp [h10, h11, hi₀_mod, hi₁_mod, hne.symm]
      · rw [hr_eq, hc_eq, hPH i₁ i₀, hPH i₁ i₁,
          pairDiagMatrix_apply_of_cond h01, pairDiagMatrix_apply_of_cond h11]
        simp [h10, h11, hi₁_in, hi₀_mod, hi₁_mod]
        linear_combination -h2
    · have hne_rc : r ≠ c := fun h ↦ by subst h; exact hrc ⟨hr, hr, rfl⟩
      have hnc0 : ¬ pairBlockCond offset t i₀ c :=
        fun h ↦ hrc ⟨hr, h.2.1, by change b = _; rw [← hi₀_div]; exact h.2.2⟩
      have hnc1 : ¬ pairBlockCond offset t i₁ c :=
        fun h ↦ hrc ⟨hr, h.2.1, by change b = _; rw [← hi₁_div]; exact h.2.2⟩
      have hi₀c : i₀ ≠ c := fun h ↦ by subst h; exact hrc ⟨hr, hi₀_in, hi₀_div.symm⟩
      have hi₁c : i₁ ≠ c := fun h ↦ by subst h; exact hrc ⟨hr, hi₁_in, hi₁_div.symm⟩
      rw [pairDiagMatrix_apply_of_not_cond hnc0, pairDiagMatrix_apply_of_not_cond hnc1]
      simp [hi₀c, hi₁c, hne_rc]
  · have hnotr : ∀ k : Fin m, ¬ pairBlockCond offset t r k := fun k h ↦ hr h.1
    rw [Finset.sum_eq_single r
      (fun k _ hkr ↦ by
        rw [hPH r k]
        simp [hnotr k, hkr.symm])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [hPH r r, pairDiagMatrix_apply_of_not_cond (hnotr c)]
    simp only [hnotr r, hr, not_false_eq_true, true_and, ↓reduceIte]
    by_cases hrc : r = c <;> simp [hrc]

private lemma standardHyperbolicMatrix_eq_block [Field F] {m t : ℕ} :
    standardHyperbolicMatrix (F := F) m t =
      diagonal (0 : Fin m → F) + of fun i j : Fin m ↦
        if pairBlockCond 0 t i j ∧ i ≠ j then (2 : F)⁻¹ else 0 := by
  ext i j
  rw [standardHyperbolicMatrix_apply]
  simp only [Matrix.add_apply, Matrix.of_apply, diagonal_apply]
  have hz : (if i = j then (0 : Fin m → F) i else 0) = 0 := by split_ifs <;> rfl
  rw [hz, zero_add]
  refine if_congr ?_ rfl rfl
  simp only [pairBlockCond, Nat.zero_le, Nat.sub_zero, zero_add, true_and]
  constructor
  · rintro ⟨hi, hj, hmod⟩
    exact ⟨⟨hi, hj, by omega⟩, fun heq ↦ by subst heq; omega⟩
  · rintro ⟨⟨hi, hj, hdiv⟩, hne⟩
    have hne' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
    exact ⟨hi, hj, by omega⟩

private lemma standardEllipticMatrix_eq_block [Field F] {m t : ℕ} (ht : 1 ≤ t) (a : F) :
    standardEllipticMatrix (F := F) m t a =
      diagonal (fun i : Fin m ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -a else 0) +
        of fun i j : Fin m ↦
          if pairBlockCond 2 (t - 1) i j ∧ i ≠ j then (2 : F)⁻¹ else 0 := by
  have ht0 : t ≠ 0 := Nat.ne_of_gt ht
  ext i j
  rw [standardEllipticMatrix_apply]
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply, ht0, ↓reduceIte]
  by_cases h00 : (i : ℕ) = 0 ∧ (j : ℕ) = 0
  · have hij : i = j := Fin.ext (by omega)
    simp [h00.2, hij, pairBlockCond]
  · by_cases h11 : (i : ℕ) = 1 ∧ (j : ℕ) = 1
    · have hij : i = j := Fin.ext (by omega)
      simp [h11.2, hij, pairBlockCond]
    · by_cases hij : i = j
      · subst hij
        have hi0 : (i : ℕ) ≠ 0 := fun h ↦ h00 ⟨h, h⟩
        have hi1 : (i : ℕ) ≠ 1 := fun h ↦ h11 ⟨h, h⟩
        simp [hi0, hi1]
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        simp only [h00, h11, hij, ↓reduceIte, zero_add]
        refine if_congr ?_ rfl rfl
        simp only [pairBlockCond, hij, ne_eq, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hi, hi2, hj, hj2, hmod⟩
          exact ⟨⟨hi, by omega⟩, ⟨hj, by omega⟩, by omega⟩
        · rintro ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, hdiv⟩
          exact ⟨hi1, by omega, hj1, by omega, by omega⟩

private lemma standardParabolicMatrix_eq_block [Field F] (m t : ℕ) (c : F) :
    standardParabolicMatrix (F := F) m t c =
      diagonal (fun i : Fin m ↦ if (i : ℕ) = 0 then c else 0) +
        of fun i j : Fin m ↦
          if pairBlockCond 1 t i j ∧ i ≠ j then (2 : F)⁻¹ else 0 := by
  ext i j
  rw [standardParabolicMatrix_apply]
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h00 : (i : ℕ) = 0 ∧ (j : ℕ) = 0
  · have hij : i = j := Fin.ext (by omega)
    simp [h00.2, hij, pairBlockCond]
  · by_cases hij : i = j
    · subst hij
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ h00 ⟨h, h⟩
      simp [hi0]
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp only [h00, hij, ↓reduceIte, zero_add]
      refine if_congr ?_ rfl rfl
      simp only [pairBlockCond, hij, ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hi1, hi2, hj1, hj2, hmod⟩
        exact ⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩, by omega⟩
      · rintro ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, hdiv⟩
        exact ⟨hi1, by omega, hj1, by omega, by omega⟩

private lemma dotProduct_pairBlock_mulVec [Field F] [Invertible (2 : F)] {m offset t : ℕ}
    (hle : offset + 2 * t ≤ m) (x : Fin m → F) :
    x ⬝ᵥ ((of fun i j : Fin m ↦
        if pairBlockCond offset t i j ∧ i ≠ j then (2 : F)⁻¹ else 0) *ᵥ x) =
      ∑ k : Fin t, x ⟨offset + 2 * k.1, by have := k.isLt; omega⟩ *
        x ⟨offset + 2 * k.1 + 1, by have := k.isLt; omega⟩ := by
  have h2 : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
    field_simp [h2ne]; ring
  rw [dotProduct]
  set B : Matrix (Fin m) (Fin m) F := of fun i j : Fin m ↦
    if pairBlockCond offset t i j ∧ i ≠ j then (2 : F)⁻¹ else 0
  have hsum : ∀ i : Fin m, x i * (B *ᵥ x) i =
      if offset ≤ (i : ℕ) ∧ (i : ℕ) < offset + 2 * t then
        (2 : F)⁻¹ * (x i * x ⟨if ((i : ℕ) - offset) % 2 = 0
          then min ((i : ℕ) + 1) (m - 1) else (i : ℕ) - 1,
          by have := i.isLt; split_ifs <;> omega⟩)
      else 0 := by
    intro i
    rw [mulVec, dotProduct]
    by_cases hi : offset ≤ (i : ℕ) ∧ (i : ℕ) < offset + 2 * t
    · simp only [hi, and_self, ↓reduceIte]
      let j₀ : Fin m := ⟨if ((i : ℕ) - offset) % 2 = 0
        then min ((i : ℕ) + 1) (m - 1) else (i : ℕ) - 1,
        by have := i.isLt; split_ifs <;> omega⟩
      have hterm : ∑ j : Fin m, B i j * x j = (2 : F)⁻¹ * x j₀ := by
        rw [Finset.sum_eq_single j₀]
        · have hj₀ : offset ≤ (j₀ : ℕ) ∧ (j₀ : ℕ) < offset + 2 * t := by
            dsimp [j₀]; split_ifs <;> omega
          have hdiv : ((i : ℕ) - offset) / 2 = ((j₀ : ℕ) - offset) / 2 := by
            dsimp [j₀]; split_ifs <;> omega
          have hne : i ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [j₀] at this; split_ifs at this <;> omega
          simp [B, pairBlockCond, hi, hj₀, hdiv, hne]
        · intro j _ hne
          have hne' : (j : ℕ) ≠ (j₀ : ℕ) := fun h ↦ hne (Fin.ext h)
          have hnot : ¬ (pairBlockCond offset t i j ∧ i ≠ j) := by
            rintro ⟨⟨_, hj_in, hdiv⟩, hij⟩
            have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
            apply hne'
            dsimp [j₀]
            split_ifs <;> omega
          simp [B, hnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hterm]; ring
    · simp only [hi, ↓reduceIte]
      have h0 : ∑ j : Fin m, B i j * x j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : ¬ (pairBlockCond offset t i j ∧ i ≠ j) := fun h ↦ hi h.1.1
          simp [B, Matrix.of_apply, hnot]
      rw [h0, mul_zero]
  simp_rw [hsum]
  rw [← Finset.sum_filter (p := fun i : Fin m ↦ offset ≤ (i : ℕ) ∧ (i : ℕ) < offset + 2 * t)]
  let f : Fin t × Fin 2 → Fin m :=
    fun p ↦ ⟨offset + 2 * p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩
  have hbij : Finset.univ.filter (fun i : Fin m ↦
      offset ≤ (i : ℕ) ∧ (i : ℕ) < offset + 2 * t) = Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro ⟨hi1, hi2⟩
      refine ⟨(⟨((i : ℕ) - offset) / 2, by omega⟩,
        ⟨((i : ℕ) - offset) % 2, Nat.mod_lt _ (by decide)⟩), Fin.ext (by dsimp; omega)⟩
    · rintro ⟨⟨k, b⟩, rfl⟩
      dsimp; have := k.isLt; have := b.isLt; omega
  have hinj : Function.Injective f := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
    have hv := congrArg Fin.val heq
    dsimp [f] at hv
    have hb₁ := b₁.isLt; have hb₂ := b₂.isLt
    ext <;> dsimp <;> omega
  rw [hbij, Finset.sum_image (fun x _ y _ h ↦ hinj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  dsimp [f]
  have hk := k.isLt
  have hmod0 : (offset + 2 * k.1 - offset) % 2 = 0 := by omega
  have hmod1 : ¬ ((offset + 2 * k.1 + 1 - offset) % 2 = 0) := by omega
  simp only [hmod0, hmod1, ↓reduceIte]
  have hf1 : (⟨min (offset + 2 * k.1 + 1) (m - 1), by omega⟩ : Fin m) =
      ⟨offset + 2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hf1]
  linear_combination (x ⟨offset + 2 * k.1, by omega⟩ * x ⟨offset + 2 * k.1 + 1, by omega⟩) * h2

end StandardBlockDiag

section StandardEvalAndCongr

variable {F : Type*}

/-- Quadratic evaluation of `standardHyperbolicMatrix m t` (`2 * t ≤ m`). -/
theorem dotProduct_standardHyperbolicMatrix_mulVec [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht : 2 * t ≤ m) (x : Fin m → F) :
    x ⬝ᵥ (standardHyperbolicMatrix m t *ᵥ x) =
      ∑ k : Fin t, x ⟨2 * k.1, by have := k.isLt; omega⟩ *
        x ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ := by
  rw [standardHyperbolicMatrix_eq_block, add_mulVec, dotProduct_add]
  have hdiag0 : x ⬝ᵥ (diagonal (0 : Fin m → F) *ᵥ x) = 0 := by
    simp [dotProduct]
  rw [hdiag0, zero_add, dotProduct_pairBlock_mulVec (offset := 0) (by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  have h0 : (⟨0 + 2 * k.1, by omega⟩ : Fin m) = ⟨2 * k.1, by omega⟩ := Fin.ext (by simp)
  have h1 : (⟨0 + 2 * k.1 + 1, by omega⟩ : Fin m) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by simp)
  rw [h0, h1]

/-- Quadratic evaluation of `standardEllipticMatrix m t a` (`1 ≤ t`, `2 * t ≤ m`). -/
theorem dotProduct_standardEllipticMatrix_mulVec [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ m) (a : F) (x : Fin m → F) :
    x ⬝ᵥ (standardEllipticMatrix m t a *ᵥ x) =
      x ⟨0, by omega⟩ ^ 2 - a * x ⟨1, by omega⟩ ^ 2 +
        ∑ k : Fin (t - 1),
          x ⟨2 * (k.1 + 1), by have := k.isLt; omega⟩ *
            x ⟨2 * (k.1 + 1) + 1, by have := k.isLt; omega⟩ := by
  rw [standardEllipticMatrix_eq_block ht1 a, add_mulVec, dotProduct_add]
  have hdiag_val : x ⬝ᵥ (diagonal (fun i : Fin m ↦
        if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -a else 0) *ᵥ x) =
      x ⟨0, by omega⟩ ^ 2 - a * x ⟨1, by omega⟩ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
    have hmem1 : (⟨1, by omega⟩ : Fin m) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem1, Finset.sum_eq_zero, add_zero]
    · simp; ring
    · intro i hi
      have hi1 : i ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hv1 : (i : ℕ) ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      simp [hv0, hv1]
  rw [hdiag_val, dotProduct_pairBlock_mulVec (offset := 2) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  have h0 : (⟨2 + 2 * k.1, by omega⟩ : Fin m) = ⟨2 * (k.1 + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h1 : (⟨2 + 2 * k.1 + 1, by omega⟩ : Fin m) = ⟨2 * (k.1 + 1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h0, h1]

/-- Quadratic evaluation of `standardParabolicMatrix m t c` (`2 * t + 1 ≤ m`). -/
theorem dotProduct_standardParabolicMatrix_mulVec [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht : 2 * t + 1 ≤ m) (c : F) (x : Fin m → F) :
    x ⬝ᵥ (standardParabolicMatrix m t c *ᵥ x) =
      c * x ⟨0, by omega⟩ ^ 2 +
        ∑ k : Fin t, x ⟨2 * k.1 + 1, by have := k.isLt; omega⟩ *
          x ⟨2 * k.1 + 2, by have := k.isLt; omega⟩ := by
  rw [standardParabolicMatrix_eq_block m t c, add_mulVec, dotProduct_add]
  have hdiag_val : x ⬝ᵥ (diagonal (fun i : Fin m ↦ if (i : ℕ) = 0 then c else 0) *ᵥ x) =
      c * x ⟨0, by omega⟩ ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp; ring
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdiag_val, dotProduct_pairBlock_mulVec (offset := 1) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := k.isLt
  have h0 : (⟨1 + 2 * k.1, by omega⟩ : Fin m) = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have h1 : (⟨1 + 2 * k.1 + 1, by omega⟩ : Fin m) = ⟨2 * k.1 + 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [h0, h1]

private lemma prod_pair_signs {F : Type*} [CommRing F] (t : ℕ) :
    (∏ i : Fin (2 * t), (if (i : ℕ) % 2 = 0 then (1 : F) else -1)) = (-1 : F) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    let e : Fin (2 * (t + 1)) ≃ Fin (2 * t) ⊕ Fin 2 :=
      { toFun := fun i ↦ if h : (i : ℕ) < 2 * t then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i - 2 * t, by have := i.isLt; omega⟩
        invFun := fun s ↦ s.elim (fun (i : Fin (2 * t)) ↦ ⟨i.1, by have := i.isLt; omega⟩)
          (fun (j : Fin 2) ↦ ⟨2 * t + j.1, by have := j.isLt; omega⟩)
        left_inv := fun i ↦ by
          dsimp
          split_ifs with h
          · rfl
          · exact Fin.ext (by dsimp; omega)
        right_inv := fun s ↦ by
          rcases s with i | j
          · simp
          · dsimp
            split_ifs with h
            · omega
            · exact congrArg Sum.inr (Fin.ext (by simp)) }
    rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
    have hL : (∏ i : Fin (2 * t),
        (if (e.symm (Sum.inl i) : ℕ) % 2 = 0 then (1 : F) else -1)) = (-1 : F) ^ t := by
      have hinl : ∀ i : Fin (2 * t), (e.symm (Sum.inl i) : ℕ) = i.1 := fun _ ↦ rfl
      simp_rw [hinl]
      exact ih
    have hR : (∏ j : Fin 2,
        (if (e.symm (Sum.inr j) : ℕ) % 2 = 0 then (1 : F) else -1)) = (-1 : F) := by
      rw [Fin.prod_univ_two]
      have h0 : (e.symm (Sum.inr 0) : ℕ) % 2 = 0 := by dsimp [e]; omega
      have h1 : ¬ ((e.symm (Sum.inr 1) : ℕ) % 2 = 0) := by dsimp [e]; omega
      simp [h0, h1]
    rw [hL, hR, pow_succ]

private lemma congr_diagonal_canonicalDiagVec_of_isSquare_div [Field F] {m r : ℕ}
    (_hr0 : 0 < r) (_hr : r ≤ m) {δ₁ δ₂ : F} (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0)
    (hsq : IsSquare (δ₂ / δ₁)) :
    ∃ R : Matrix (Fin m) (Fin m) F, IsUnit R ∧
      Rᵀ * diagonal (canonicalDiagVec m r δ₁) * R = diagonal (canonicalDiagVec m r δ₂) := by
  obtain ⟨b, hb⟩ := hsq
  have hmul : b * b * δ₁ = δ₂ := by
    rw [← hb]
    field_simp [hδ₁]
  have hb0 : b ≠ 0 := by
    intro h0
    subst h0
    simp only [mul_zero, zero_mul] at hmul
    exact hδ₂ hmul.symm
  let R : Matrix (Fin m) (Fin m) F :=
    diagonal fun i : Fin m ↦ if (i : ℕ) + 1 = r then b else 1
  let Rinv : Matrix (Fin m) (Fin m) F :=
    diagonal fun i : Fin m ↦ if (i : ℕ) + 1 = r then b⁻¹ else 1
  have hunit : IsUnit R := by
    refine ⟨⟨R, Rinv, ?_, ?_⟩, rfl⟩ <;>
    · ext i j
      simp only [R, Rinv, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
      split_ifs with h1 h2 <;> simp [hb0]
  refine ⟨R, hunit, ?_⟩
  ext i j
  simp only [R, diagonal_transpose, diagonal_mul_diagonal, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [canonicalDiagVec_def, canonicalDiagVec_def]
    by_cases hi1 : (i : ℕ) + 1 < r
    · simp [hi1, show (i : ℕ) + 1 ≠ r by omega]
    · by_cases hi2 : (i : ℕ) + 1 = r
      · simp [hi2]; linear_combination hmul
      · simp [hi1, hi2]
  · simp [hij]

private lemma isUnit_congr_inv' [CommRing F] {m : ℕ} {A B P : Matrix (Fin m) (Fin m) F}
    (hP : IsUnit P) (h : Pᵀ * A * P = B) :
    ∃ Q : Matrix (Fin m) (Fin m) F, IsUnit Q ∧ Qᵀ * B * Q = A := by
  obtain ⟨u, rfl⟩ := hP
  let Q : Matrix (Fin m) (Fin m) F := (u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ)
  have hL : Qᵀ * (u : Matrix _ _ _)ᵀ = 1 := by
    rw [← transpose_mul, show (u : Matrix _ _ _) * Q = 1 from Units.mul_inv u, transpose_one]
  have hR : (u : Matrix _ _ _) * Q = 1 := Units.mul_inv u
  refine ⟨Q, u⁻¹.isUnit, ?_⟩
  calc
    Qᵀ * B * Q = Qᵀ * ((u : Matrix _ _ _)ᵀ * A * (u : Matrix _ _ _)) * Q := by rw [← h]
    _ = (Qᵀ * (u : Matrix _ _ _)ᵀ) * A * ((u : Matrix _ _ _) * Q) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hL, hR, one_mul, mul_one]

private lemma rank_diagonal_of_lt [Field F] {m r : ℕ} (hr : r ≤ m) (d : Fin m → F)
    (hnz : ∀ i : Fin m, (i : ℕ) < r → d i ≠ 0) (hz : ∀ i : Fin m, r ≤ (i : ℕ) → d i = 0) :
    (diagonal d).rank = r := by
  classical
  rw [rank_diagonal]
  have heq : {i : Fin m // d i ≠ 0} ≃ Fin r :=
    { toFun := fun i ↦ ⟨i.1, Nat.lt_of_not_ge fun hge ↦ i.2 (hz i.1 hge)⟩
      invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩, hnz ⟨j.1, lt_of_lt_of_le j.2 hr⟩ j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- Rank of `standardHyperbolicMatrix m t` (`2 * t ≤ m`). -/
theorem rank_standardHyperbolicMatrix [Field F] [Invertible (2 : F)] {m t : ℕ} (ht : 2 * t ≤ m) :
    (standardHyperbolicMatrix (F := F) m t).rank = 2 * t := by
  let P := pairDiagMatrix (F := F) m 0 t
  have hP : IsUnit P := isUnit_pairDiagMatrix (by omega)
  let d : Fin m → F := fun i ↦
    if 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + 2 * t then
      if ((i : ℕ) - 0) % 2 = 0 then 1 else -1
    else 0
  have hcongr : Pᵀ * standardHyperbolicMatrix m t * P = diagonal d := by
    rw [standardHyperbolicMatrix_eq_block]
    exact pairDiagMatrix_congr_block (by omega) 0 (fun _ _ _ ↦ rfl)
  rw [← rank_congr_of_isUnit hP, hcongr]
  refine rank_diagonal_of_lt ht d ?_ ?_
  · intro i hi
    dsimp [d]
    simp only [Nat.zero_le, zero_add, true_and, hi, ↓reduceIte]
    split_ifs <;> simp
  · intro i hi
    dsimp [d]
    have hnot : ¬ ((i : ℕ) < 2 * t) := by omega
    simp [hnot]

/-- `standardHyperbolicMatrix m t` is hyperbolic whenever `2 * t ≤ m`. -/
theorem isHyperbolicSymm_standardHyperbolicMatrix [Field F] [Finite F] [Invertible (2 : F)]
    {m t : ℕ} (ht : 2 * t ≤ m) :
    IsHyperbolicSymm (standardHyperbolicMatrix (F := F) m t) := by
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : standardHyperbolicMatrix (F := F) m 0 = 0 := by
      ext i j; rw [standardHyperbolicMatrix_apply]; simp
    rw [h0]
    exact isHyperbolicSymm_zero
  · have hpos : 0 < 2 * t := by omega
    let P := pairDiagMatrix (F := F) m 0 t
    have hP : IsUnit P := isUnit_pairDiagMatrix (by omega)
    let d : Fin m → F := fun i ↦
      if 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + 2 * t then
        if ((i : ℕ) - 0) % 2 = 0 then 1 else -1
      else 0
    have hcongr : Pᵀ * standardHyperbolicMatrix m t * P = diagonal d := by
      rw [standardHyperbolicMatrix_eq_block]
      exact pairDiagMatrix_congr_block (by omega) 0 (fun _ _ _ ↦ rfl)
    have hrank : (diagonal d).rank = 2 * t := by
      rw [← hcongr, rank_congr_of_isUnit hP, rank_standardHyperbolicMatrix ht]
    obtain ⟨Q, δ, hδ, hQ, hQcongr⟩ := (isSymm_diagonal d).exists_isUnit_congr_canonicalDiag
    rw [hrank] at hQcongr
    have hsupp : ∀ i j : Fin m, 2 * t ≤ (i : ℕ) ∨ 2 * t ≤ (j : ℕ) → (diagonal d) i j = 0 := by
      intro i j hij
      by_cases heq : i = j
      · subst heq
        have hnot : ¬ ((i : ℕ) < 2 * t) := by rcases hij with h | h <;> omega
        simp [d, hnot]
      · simp [heq]
    obtain ⟨c, hc⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hpos ht hsupp hQcongr
    have hdet : ((diagonal d).submatrix (Fin.castLE ht) (Fin.castLE ht)).det = (-1 : F) ^ t := by
      have hsub : (diagonal d).submatrix (Fin.castLE ht) (Fin.castLE ht) =
          diagonal fun i : Fin (2 * t) ↦ if (i : ℕ) % 2 = 0 then (1 : F) else -1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [d, i.isLt]
        · have hne : Fin.castLE ht i ≠ Fin.castLE ht j :=
            fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
          simp [hij, hne]
      rw [hsub, det_diagonal, prod_pair_signs]
    rw [hdet] at hc
    have hsq : IsSquare ((-1 : F) ^ ((diagonal d).rank / 2) * δ) := by
      rw [hrank, Nat.mul_div_right _ (by decide), ← hc]
      refine ⟨c * (-1 : F) ^ t, ?_⟩
      calc
        (-1 : F) ^ t * (c ^ 2 * (-1 : F) ^ t) = c ^ 2 * ((-1 : F) ^ t * (-1 : F) ^ t) := by ring
        _ = (c * (-1 : F) ^ t) * (c * (-1 : F) ^ t) := by ring
    have hhyp_d : IsHyperbolicSymm (diagonal d) :=
      isHyperbolicSymm_of_congr_canonicalDiag (isSymm_diagonal d)
        (by rw [hrank]; exact ⟨t, by ring⟩) hδ hQ (by rw [hrank]; exact hQcongr) hsq
    exact (isHyperbolicSymm_congr_iff hP).mp (hcongr ▸ hhyp_d)

/-- Rank of `standardEllipticMatrix m t a` (`1 ≤ t`, `2 * t ≤ m`, `a ≠ 0`). -/
theorem rank_standardEllipticMatrix [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ m) {a : F} (ha : a ≠ 0) :
    (standardEllipticMatrix (F := F) m t a).rank = 2 * t := by
  let P := pairDiagMatrix (F := F) m 2 (t - 1)
  have hP : IsUnit P := isUnit_pairDiagMatrix (by omega)
  let d₀ : Fin m → F := fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -a else 0
  let d : Fin m → F := fun i ↦
    if 2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 + 2 * (t - 1) then
      if ((i : ℕ) - 2) % 2 = 0 then 1 else -1
    else d₀ i
  have hcongr : Pᵀ * standardEllipticMatrix m t a * P = diagonal d := by
    rw [standardEllipticMatrix_eq_block ht1 a]
    exact pairDiagMatrix_congr_block (by omega) d₀ (fun i h1 _ ↦ by
      dsimp [d₀]
      have h0 : (i : ℕ) ≠ 0 := by omega
      have h1' : (i : ℕ) ≠ 1 := by omega
      simp [h0, h1'])
  rw [← rank_congr_of_isUnit hP, hcongr]
  refine rank_diagonal_of_lt ht2 d ?_ ?_
  · intro i hi
    by_cases h1 : 2 ≤ (i : ℕ)
    · have h2 : (i : ℕ) < 2 + 2 * (t - 1) := by omega
      simp [d, h1, h2]
      split_ifs <;> simp
    · by_cases h0 : (i : ℕ) = 0
      · simp [d, d₀, h0]
      · have h1' : (i : ℕ) = 1 := by omega
        simp [d, d₀, h1', ha]
  · intro i hi
    dsimp [d, d₀]
    have hnot : ¬ (2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 + 2 * (t - 1)) := by omega
    have h0 : (i : ℕ) ≠ 0 := by omega
    have h1 : (i : ℕ) ≠ 1 := by omega
    simp [hnot, h0, h1]

/-- `standardEllipticMatrix m t a` is elliptic whenever `1 ≤ t`, `2 * t ≤ m`, and `¬ IsSquare a`. -/
theorem isEllipticSymm_standardEllipticMatrix [Field F] [Finite F] [Invertible (2 : F)] {m t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ m) {a : F} (ha : ¬ IsSquare a) :
    IsEllipticSymm (standardEllipticMatrix (F := F) m t a) := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ ⟨0, by ring⟩)
  have hpos : 0 < 2 * t := by omega
  let P := pairDiagMatrix (F := F) m 2 (t - 1)
  have hP : IsUnit P := isUnit_pairDiagMatrix (by omega)
  let d₀ : Fin m → F := fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -a else 0
  let d : Fin m → F := fun i ↦
    if 2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 + 2 * (t - 1) then
      if ((i : ℕ) - 2) % 2 = 0 then 1 else -1
    else d₀ i
  have hcongr : Pᵀ * standardEllipticMatrix m t a * P = diagonal d := by
    rw [standardEllipticMatrix_eq_block ht1 a]
    exact pairDiagMatrix_congr_block (by omega) d₀ (fun i h1 _ ↦ by
      dsimp [d₀]
      have h0 : (i : ℕ) ≠ 0 := by omega
      have h1' : (i : ℕ) ≠ 1 := by omega
      simp [h0, h1'])
  have hrank : (diagonal d).rank = 2 * t := by
    rw [← hcongr, rank_congr_of_isUnit hP, rank_standardEllipticMatrix ht1 ht2 ha0]
  obtain ⟨Q, δ, hδ, hQ, hQcongr⟩ := (isSymm_diagonal d).exists_isUnit_congr_canonicalDiag
  rw [hrank] at hQcongr
  have hsupp : ∀ i j : Fin m, 2 * t ≤ (i : ℕ) ∨ 2 * t ≤ (j : ℕ) → (diagonal d) i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq
      have hnot : ¬ (2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 + 2 * (t - 1)) := by rcases hij with h | h <;> omega
      have h0 : (i : ℕ) ≠ 0 := by rcases hij with h | h <;> omega
      have h1 : (i : ℕ) ≠ 1 := by rcases hij with h | h <;> omega
      simp [d, d₀, hnot, h0, h1]
    · simp [heq]
  obtain ⟨c, hc⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hpos ht2 hsupp hQcongr
  have hdet :
      ((diagonal d).submatrix (Fin.castLE ht2) (Fin.castLE ht2)).det = (-1 : F) ^ t * a := by
    have hsub : (diagonal d).submatrix (Fin.castLE ht2) (Fin.castLE ht2) =
        diagonal fun i : Fin (2 * t) ↦ d (Fin.castLE ht2 i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castLE ht2 i ≠ Fin.castLE ht2 j :=
          fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        simp [hij, hne]
    rw [hsub, det_diagonal]
    let e : Fin (2 + 2 * (t - 1)) ≃ Fin (2 * t) := finCongr (by omega)
    rw [← Equiv.prod_comp e, Fin.prod_univ_add, Fin.prod_univ_two]
    have h0 : d (Fin.castLE ht2 (e (Fin.castAdd (2 * (t - 1)) 0))) = 1 := by
      simp [e, d, d₀]
    have h1 : d (Fin.castLE ht2 (e (Fin.castAdd (2 * (t - 1)) 1))) = -a := by
      simp [e, d, d₀]
    have htail : (∏ j : Fin (2 * (t - 1)), d (Fin.castLE ht2 (e (Fin.natAdd 2 j)))) =
        (-1 : F) ^ (t - 1) := by
      have hfn : ∀ j : Fin (2 * (t - 1)),
          d (Fin.castLE ht2 (e (Fin.natAdd 2 j))) = if (j : ℕ) % 2 = 0 then (1 : F) else -1 := by
        intro j
        have hj := j.isLt
        have hev : (e (Fin.natAdd 2 j) : ℕ) = 2 + j.1 := by simp [e]
        have hlo : 2 ≤ 2 + (j : ℕ) := by omega
        have hhi : 2 + (j : ℕ) < 2 + 2 * (t - 1) := by omega
        dsimp [d]
        simp [hev, hlo, hhi]
      simp_rw [hfn]
      exact prod_pair_signs (t - 1)
    rw [h0, h1, htail]
    conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  rw [hdet] at hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide), zero_mul] at hc
    exact hδ hc.symm
  have hnsq : ¬ IsSquare ((-1 : F) ^ ((diagonal d).rank / 2) * δ) := by
    intro ⟨w, hw⟩
    rw [hrank, Nat.mul_div_right _ (by decide)] at hw
    apply ha
    refine ⟨w * (c * (-1 : F) ^ t)⁻¹, ?_⟩
    have hc1 : c * (-1 : F) ^ t ≠ 0 := mul_ne_zero hc0 (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero))
    have hmul : (-1 : F) ^ t * δ = (c * (-1 : F) ^ t) ^ 2 * a := by
      rw [← hc]; ring
    rw [hw] at hmul
    have hmul' : a = (w * (c * (-1 : F) ^ t)⁻¹) * (w * (c * (-1 : F) ^ t)⁻¹) := by
      calc
        a = ((c * (-1 : F) ^ t)⁻¹) ^ 2 * ((c * (-1 : F) ^ t) ^ 2 * a) := by
          field_simp [hc1]
        _ = ((c * (-1 : F) ^ t)⁻¹) ^ 2 * (w * w) := by rw [← hmul]
        _ = (w * (c * (-1 : F) ^ t)⁻¹) * (w * (c * (-1 : F) ^ t)⁻¹) := by ring
    exact hmul'
  have hell_d : IsEllipticSymm (diagonal d) :=
    isEllipticSymm_of_congr_canonicalDiag (isSymm_diagonal d)
      (by rw [hrank]; exact ⟨t, by ring⟩) (by rw [hrank]; omega) hδ hQ
      (by rw [hrank]; exact hQcongr) hnsq
  exact (isEllipticSymm_congr_iff hP).mp (hcongr ▸ hell_d)

/-- Rank of `standardParabolicMatrix m t c` (`2 * t + 1 ≤ m`, `c ≠ 0`). -/
theorem rank_standardParabolicMatrix [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht : 2 * t + 1 ≤ m) {c : F} (hc : c ≠ 0) :
    (standardParabolicMatrix (F := F) m t c).rank = 2 * t + 1 := by
  let P := pairDiagMatrix (F := F) m 1 t
  have hP : IsUnit P := isUnit_pairDiagMatrix (by omega)
  let d₀ : Fin m → F := fun i ↦ if (i : ℕ) = 0 then c else 0
  let d : Fin m → F := fun i ↦
    if 1 ≤ (i : ℕ) ∧ (i : ℕ) < 1 + 2 * t then
      if ((i : ℕ) - 1) % 2 = 0 then 1 else -1
    else d₀ i
  have hcongr : Pᵀ * standardParabolicMatrix m t c * P = diagonal d := by
    rw [standardParabolicMatrix_eq_block m t c]
    exact pairDiagMatrix_congr_block (by omega) d₀ (fun i h1 _ ↦ by
      dsimp [d₀]
      have h0 : (i : ℕ) ≠ 0 := by omega
      simp [h0])
  rw [← rank_congr_of_isUnit hP, hcongr]
  refine rank_diagonal_of_lt ht d ?_ ?_
  · intro i hi
    by_cases h1 : 1 ≤ (i : ℕ)
    · have h2 : (i : ℕ) < 1 + 2 * t := by omega
      simp [d, h1, h2]
      split_ifs <;> simp
    · have h0 : (i : ℕ) = 0 := by omega
      simp [d, d₀, h0, hc]
  · intro i hi
    dsimp [d, d₀]
    have hnot : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < 1 + 2 * t) := by omega
    have h0 : (i : ℕ) ≠ 0 := by omega
    simp [hnot, h0]

/-- `standardParabolicMatrix m t c` is parabolic whenever `2 * t + 1 ≤ m` and `c ≠ 0`. -/
theorem isParabolicSymm_standardParabolicMatrix [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht : 2 * t + 1 ≤ m) {c : F} (hc : c ≠ 0) :
    IsParabolicSymm (standardParabolicMatrix (F := F) m t c) :=
  (isParabolicSymm_def _).mpr ⟨isSymm_standardParabolicMatrix m t c,
    by rw [rank_standardParabolicMatrix ht hc]; exact ⟨t, by ring⟩⟩

/-- Every hyperbolic symmetric matrix over an odd finite field is congruent to
`standardHyperbolicMatrix m (A.rank / 2)`. -/
theorem IsHyperbolicSymm.exists_isUnit_congr_standardHyperbolic [Field F] [Finite F]
    [Invertible (2 : F)] {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : IsHyperbolicSymm A) :
    ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P ∧
      Pᵀ * A * P = standardHyperbolicMatrix m (A.rank / 2) := by
  rcases hA.even_rank with ⟨t, ht⟩
  have hrank : A.rank = 2 * t := by omega
  have hdiv : A.rank / 2 = t := by omega
  rw [hdiv]
  have h2t : 2 * t ≤ m := by
    have : A.rank ≤ m := by simpa using A.rank_le_width
    omega
  by_cases ht0 : t = 0
  · subst ht0
    have hr0 : A.rank = 0 := hrank
    have hA0 : A = 0 := by
      have _ : Subsingleton (LinearMap.range A.mulVecLin) :=
        (Module.finrank_zero_iff (R := F)).mp hr0
      ext i j
      have hv : (⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ :
          LinearMap.range A.mulVecLin) = 0 := Subsingleton.elim _ 0
      simpa [mulVec_single] using congrFun (congrArg Subtype.val hv) i
    have hH0 : standardHyperbolicMatrix (F := F) m 0 = 0 := by
      ext i j; rw [standardHyperbolicMatrix_apply]; simp
    rw [hA0, hH0]
    exact ⟨1, isUnit_one, by simp⟩
  · have hpos : 0 < 2 * t := by omega
    obtain ⟨P, δ, hδ, hP, hcongr⟩ := hA.isSymm.exists_isUnit_congr_canonicalDiag
    rw [hrank] at hcongr
    have hsqA : IsSquare ((-1 : F) ^ t * δ) := by
      have h1 := ((isHyperbolicSymm_def A).mp hA).2.2 P δ hδ hP (by rw [hrank]; exact hcongr)
      rw [hrank, Nat.mul_div_right _ (by decide)] at h1
      exact h1.resolve_left (by omega)
    let H := standardHyperbolicMatrix (F := F) m t
    have hH : IsHyperbolicSymm H := isHyperbolicSymm_standardHyperbolicMatrix h2t
    obtain ⟨Q, δH, hδH, hQ, hQcongr⟩ := hH.isSymm.exists_isUnit_congr_canonicalDiag
    have hrH : H.rank = 2 * t := rank_standardHyperbolicMatrix h2t
    rw [hrH] at hQcongr
    have hsqH : IsSquare ((-1 : F) ^ t * δH) := by
      have h1 := ((isHyperbolicSymm_def H).mp hH).2.2 Q δH hδH hQ (by rw [hrH]; exact hQcongr)
      rw [hrH, Nat.mul_div_right _ (by decide)] at h1
      exact h1.resolve_left (by omega)
    have hsq_div : IsSquare (δH / δ) := by
      obtain ⟨u, hu⟩ := hsqA
      obtain ⟨v, hv⟩ := hsqH
      have hneg : (-1 : F) ^ t ≠ 0 := pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hu
        exact mul_ne_zero hneg hδ hu
      refine ⟨v * u⁻¹, ?_⟩
      calc
        δH / δ = ((-1 : F) ^ t * δH) / ((-1 : F) ^ t * δ) := by field_simp [hneg, hδ]
        _ = (v * v) / (u * u) := by rw [← hv, ← hu]
        _ = (v * u⁻¹) * (v * u⁻¹) := by field_simp [hu0]
    obtain ⟨R, hR, hRcongr⟩ :=
      congr_diagonal_canonicalDiagVec_of_isSquare_div hpos h2t hδ hδH hsq_div
    obtain ⟨Q', hQ', hQ'congr⟩ := isUnit_congr_inv' hQ hQcongr
    refine ⟨P * R * Q', (hP.mul hR).mul hQ', ?_⟩
    calc
      (P * R * Q')ᵀ * A * (P * R * Q')
          = Q'ᵀ * (Rᵀ * (Pᵀ * A * P) * R) * Q' := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = Q'ᵀ * (Rᵀ * diagonal (canonicalDiagVec m (2 * t) δ) * R) * Q' := by rw [hcongr]
      _ = Q'ᵀ * diagonal (canonicalDiagVec m (2 * t) δH) * Q' := by rw [hRcongr]
      _ = H := hQ'congr

/-- Every elliptic symmetric matrix over an odd finite field is congruent to
`standardEllipticMatrix m (A.rank / 2) a` for any non-square `a`. -/
theorem IsEllipticSymm.exists_isUnit_congr_standardElliptic [Field F] [Finite F]
    [Invertible (2 : F)] {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : IsEllipticSymm A)
    {a : F} (ha : ¬ IsSquare a) :
    ∃ P : Matrix (Fin m) (Fin m) F, IsUnit P ∧
      Pᵀ * A * P = standardEllipticMatrix m (A.rank / 2) a := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ ⟨0, by ring⟩)
  rcases hA.even_rank with ⟨t, ht⟩
  have hrank : A.rank = 2 * t := by omega
  have hdiv : A.rank / 2 = t := by omega
  rw [hdiv]
  have ht1 : 1 ≤ t := by have := hA.rank_ne_zero; omega
  have ht2 : 2 * t ≤ m := by
    have : A.rank ≤ m := by simpa using A.rank_le_width
    omega
  have hpos : 0 < 2 * t := by omega
  obtain ⟨P, δ, hδ, hP, hcongr⟩ := hA.isSymm.exists_isUnit_congr_canonicalDiag
  rw [hrank] at hcongr
  have hnsqA : ¬ IsSquare ((-1 : F) ^ t * δ) := by
    have h1 := ((isEllipticSymm_def A).mp hA).2.2.2 P δ hδ hP (by rw [hrank]; exact hcongr)
    rwa [hrank, Nat.mul_div_right _ (by decide)] at h1
  let E := standardEllipticMatrix (F := F) m t a
  have hE : IsEllipticSymm E := isEllipticSymm_standardEllipticMatrix ht1 ht2 ha
  obtain ⟨Q, δE, hδE, hQ, hQcongr⟩ := hE.isSymm.exists_isUnit_congr_canonicalDiag
  have hrE : E.rank = 2 * t := rank_standardEllipticMatrix ht1 ht2 ha0
  rw [hrE] at hQcongr
  have hnsqE : ¬ IsSquare ((-1 : F) ^ t * δE) := by
    have h1 := ((isEllipticSymm_def E).mp hE).2.2.2 Q δE hδE hQ (by rw [hrE]; exact hQcongr)
    rwa [hrE, Nat.mul_div_right _ (by decide)] at h1
  have hneg : (-1 : F) ^ t ≠ 0 := pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)
  have hsq_mul : IsSquare (((-1 : F) ^ t * δE) * ((-1 : F) ^ t * δ)) := by
    rw [isSquare_mul_iff_of_ne_zero (mul_ne_zero hneg hδE) (mul_ne_zero hneg hδ)]
    exact iff_of_false hnsqE hnsqA
  have hsq_div : IsSquare (δE / δ) := by
    obtain ⟨w, hw⟩ := hsq_mul
    refine ⟨w * ((-1 : F) ^ t * δ)⁻¹, ?_⟩
    have h1 : δE / δ = (((-1 : F) ^ t * δE) * ((-1 : F) ^ t * δ)) /
        ((-1 : F) ^ t * δ) ^ 2 := by
      field_simp [hneg, hδ]
    rw [h1, hw]
    field_simp [hneg, hδ]
  obtain ⟨R, hR, hRcongr⟩ :=
    congr_diagonal_canonicalDiagVec_of_isSquare_div hpos ht2 hδ hδE hsq_div
  obtain ⟨Q', hQ', hQ'congr⟩ := isUnit_congr_inv' hQ hQcongr
  refine ⟨P * R * Q', (hP.mul hR).mul hQ', ?_⟩
  calc
    (P * R * Q')ᵀ * A * (P * R * Q')
        = Q'ᵀ * (Rᵀ * (Pᵀ * A * P) * R) * Q' := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = Q'ᵀ * (Rᵀ * diagonal (canonicalDiagVec m (2 * t) δ) * R) * Q' := by rw [hcongr]
    _ = Q'ᵀ * diagonal (canonicalDiagVec m (2 * t) δE) * Q' := by rw [hRcongr]
    _ = E := hQ'congr

private lemma standardParabolicMatrix_det_sq_class [Field F] [Invertible (2 : F)] {m t : ℕ}
    (ht : 2 * t + 1 ≤ m) {c δ : F} {Q : Matrix (Fin m) (Fin m) F}
    (hQcongr :
      Qᵀ * standardParabolicMatrix m t c * Q = diagonal (canonicalDiagVec m (2 * t + 1) δ)) :
    IsSquare ((-1 : F) ^ t * c * δ) := by
  let P := pairDiagMatrix (F := F) m 1 t
  have hP : IsUnit P := isUnit_pairDiagMatrix (by omega)
  let d₀ : Fin m → F := fun i ↦ if (i : ℕ) = 0 then c else 0
  let d : Fin m → F := fun i ↦
    if 1 ≤ (i : ℕ) ∧ (i : ℕ) < 1 + 2 * t then
      if ((i : ℕ) - 1) % 2 = 0 then 1 else -1
    else d₀ i
  have hcongr : Pᵀ * standardParabolicMatrix m t c * P = diagonal d := by
    rw [standardParabolicMatrix_eq_block m t c]
    exact pairDiagMatrix_congr_block (by omega) d₀ (fun i h1 _ ↦ by
      dsimp [d₀]
      have h0 : (i : ℕ) ≠ 0 := by omega
      simp [h0])
  obtain ⟨P', hP', hP'congr⟩ := isUnit_congr_inv' hP hcongr
  have hPQ : (P' * Q)ᵀ * diagonal d * (P' * Q) = diagonal (canonicalDiagVec m (2 * t + 1) δ) := by
    calc
      (P' * Q)ᵀ * diagonal d * (P' * Q)
          = Qᵀ * (P'ᵀ * diagonal d * P') * Q := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * standardParabolicMatrix m t c * Q := by rw [hP'congr]
      _ = diagonal (canonicalDiagVec m (2 * t + 1) δ) := hQcongr
  have hsupp : ∀ i j : Fin m, 2 * t + 1 ≤ (i : ℕ) ∨ 2 * t + 1 ≤ (j : ℕ) → (diagonal d) i j = 0 := by
    intro i j hij
    by_cases heq : i = j
    · subst heq
      have hnot : ¬ (1 ≤ (i : ℕ) ∧ (i : ℕ) < 1 + 2 * t) := by rcases hij with h | h <;> omega
      have h0 : (i : ℕ) ≠ 0 := by rcases hij with h | h <;> omega
      simp [d, d₀, hnot, h0]
    · simp [heq]
  have hpos : 0 < 2 * t + 1 := Nat.succ_pos _
  obtain ⟨s, hs⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hpos ht hsupp hPQ
  have hdet : ((diagonal d).submatrix (Fin.castLE ht) (Fin.castLE ht)).det = (-1 : F) ^ t * c := by
    have hsub : (diagonal d).submatrix (Fin.castLE ht) (Fin.castLE ht) =
        diagonal fun i : Fin (2 * t + 1) ↦ d (Fin.castLE ht i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : Fin.castLE ht i ≠ Fin.castLE ht j :=
          fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        simp [hij, hne]
    rw [hsub, det_diagonal]
    let e : Fin (1 + 2 * t) ≃ Fin (2 * t + 1) := finCongr (by omega)
    rw [← Equiv.prod_comp e, Fin.prod_univ_add, Fin.prod_univ_one]
    have h0 : d (Fin.castLE ht (e (Fin.castAdd (2 * t) 0))) = c := by simp [e, d, d₀]
    have htail : (∏ j : Fin (2 * t), d (Fin.castLE ht (e (Fin.natAdd 1 j)))) = (-1 : F) ^ t := by
      have hfn : ∀ j : Fin (2 * t),
          d (Fin.castLE ht (e (Fin.natAdd 1 j))) = if (j : ℕ) % 2 = 0 then (1 : F) else -1 := by
        intro j
        have hj := j.isLt
        have hev : (e (Fin.natAdd 1 j) : ℕ) = 1 + j.1 := by simp [e, Nat.add_comm]
        have hlo : 1 ≤ 1 + (j : ℕ) := by omega
        have hhi : 1 + (j : ℕ) < 1 + 2 * t := by omega
        dsimp [d]
        simp [hev, hlo, hhi]
      simp_rw [hfn]
      exact prod_pair_signs t
    rw [h0, htail, mul_comm]
  rw [hdet] at hs
  refine ⟨s * ((-1 : F) ^ t * c), ?_⟩
  calc
    (-1 : F) ^ t * c * δ = ((-1 : F) ^ t * c) * (s ^ 2 * ((-1 : F) ^ t * c)) := by rw [← hs]
    _ = (s * ((-1 : F) ^ t * c)) * (s * ((-1 : F) ^ t * c)) := by ring

/-- Every parabolic symmetric matrix over an odd finite field is congruent to
`standardParabolicMatrix m (A.rank / 2) c` for some `c ≠ 0`. -/
theorem IsParabolicSymm.exists_isUnit_congr_standardParabolic [Field F] [Finite F]
    [Invertible (2 : F)] {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : IsParabolicSymm A) :
    ∃ (P : Matrix (Fin m) (Fin m) F) (c : F), c ≠ 0 ∧ IsUnit P ∧
      Pᵀ * A * P = standardParabolicMatrix m (A.rank / 2) c := by
  rcases hA.odd_rank with ⟨t, ht⟩
  have hdiv : A.rank / 2 = t := by omega
  rw [hdiv]
  have h2t : 2 * t + 1 ≤ m := by
    have : A.rank ≤ m := by simpa using A.rank_le_width
    omega
  have hpos : 0 < 2 * t + 1 := Nat.succ_pos _
  obtain ⟨P, δ, hδ, hP, hcongr⟩ := hA.isSymm.exists_isUnit_congr_canonicalDiag
  rw [ht] at hcongr
  have hneg : (-1 : F) ^ t ≠ 0 := pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)
  let c : F := (-1 : F) ^ t * δ
  have hc : c ≠ 0 := mul_ne_zero hneg hδ
  let S := standardParabolicMatrix (F := F) m t c
  have hS : IsParabolicSymm S := isParabolicSymm_standardParabolicMatrix h2t hc
  obtain ⟨Q, δS, hδS, hQ, hQcongr⟩ := hS.isSymm.exists_isUnit_congr_canonicalDiag
  have hrS : S.rank = 2 * t + 1 := rank_standardParabolicMatrix h2t hc
  rw [hrS] at hQcongr
  have hsq_cδS : IsSquare ((-1 : F) ^ t * c * δS) :=
    standardParabolicMatrix_det_sq_class h2t hQcongr
  have hsq_div : IsSquare (δS / δ) := by
    have hmul : (-1 : F) ^ t * c * δS = ((-1 : F) ^ t) ^ 2 * (δ * δS) := by
      dsimp [c]; ring
    rw [hmul] at hsq_cδS
    obtain ⟨w, hw⟩ := hsq_cδS
    refine ⟨w * ((-1 : F) ^ t * δ)⁻¹, ?_⟩
    calc
      δS / δ = (((-1 : F) ^ t) ^ 2 * (δ * δS)) / ((-1 : F) ^ t * δ) ^ 2 := by
        field_simp [hneg, hδ]
      _ = (w * w) / ((-1 : F) ^ t * δ) ^ 2 := by rw [← hw]
      _ = (w * ((-1 : F) ^ t * δ)⁻¹) * (w * ((-1 : F) ^ t * δ)⁻¹) := by field_simp [hneg, hδ]
  obtain ⟨R, hR, hRcongr⟩ :=
    congr_diagonal_canonicalDiagVec_of_isSquare_div hpos h2t hδ hδS hsq_div
  obtain ⟨Q', hQ', hQ'congr⟩ := isUnit_congr_inv' hQ hQcongr
  refine ⟨P * R * Q', c, hc, (hP.mul hR).mul hQ', ?_⟩
  calc
    (P * R * Q')ᵀ * A * (P * R * Q')
        = Q'ᵀ * (Rᵀ * (Pᵀ * A * P) * R) * Q' := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = Q'ᵀ * (Rᵀ * diagonal (canonicalDiagVec m (2 * t + 1) δ) * R) * Q' := by rw [hcongr]
    _ = Q'ᵀ * diagonal (canonicalDiagVec m (2 * t + 1) δS) * Q' := by rw [hRcongr]
    _ = S := hQ'congr

/-- Square-class relation between `standardParabolicMatrix m t c` and canonical diagonal form. -/
theorem isSquare_mul_of_congr_standardParabolic_canonicalDiag [Field F] [Invertible (2 : F)]
    {m t : ℕ} (ht : 2 * t + 1 ≤ m) {A P₁ P₂ : Matrix (Fin m) (Fin m) F}
    {c δ : F} (hP₁ : IsUnit P₁)
    (h1 : P₁ᵀ * A * P₁ = standardParabolicMatrix m t c)
    (h2 : P₂ᵀ * A * P₂ = diagonal (canonicalDiagVec m (2 * t + 1) δ)) :
    IsSquare ((-1 : F) ^ t * δ * c) := by
  obtain ⟨Q₁, _, hQ₁⟩ := isUnit_congr_inv' hP₁ h1
  have hcongr : (Q₁ * P₂)ᵀ * standardParabolicMatrix m t c * (Q₁ * P₂) =
      diagonal (canonicalDiagVec m (2 * t + 1) δ) := by
    calc
      (Q₁ * P₂)ᵀ * standardParabolicMatrix m t c * (Q₁ * P₂)
          = P₂ᵀ * (Q₁ᵀ * standardParabolicMatrix m t c * Q₁) * P₂ := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = P₂ᵀ * A * P₂ := by rw [hQ₁]
      _ = diagonal (canonicalDiagVec m (2 * t + 1) δ) := h2
  have hsq := standardParabolicMatrix_det_sq_class ht hcongr
  rwa [show (-1 : F) ^ t * δ * c = (-1 : F) ^ t * c * δ by ring]

/-- Uniqueness up to squares of the leading scalar in `standardParabolicMatrix m t c`. -/
theorem isSquare_mul_of_congr_standardParabolic [Field F] [Finite F] [Invertible (2 : F)]
    {m t : ℕ} (ht : 2 * t + 1 ≤ m) {A P₁ P₂ : Matrix (Fin m) (Fin m) F} {c₁ c₂ : F}
    (hP₁ : IsUnit P₁) (hP₂ : IsUnit P₂)
    (h1 : P₁ᵀ * A * P₁ = standardParabolicMatrix m t c₁)
    (h2 : P₂ᵀ * A * P₂ = standardParabolicMatrix m t c₂) :
    IsSquare (c₁ * c₂) := by
  by_cases hc₁ : c₁ = 0
  · subst hc₁; simp
  have hAsymm : A.IsSymm := by
    obtain ⟨Q₁, _, hQ₁⟩ := isUnit_congr_inv' hP₁ h1
    rw [← hQ₁, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_standardParabolicMatrix m t c₁).eq, Matrix.mul_assoc]
  obtain ⟨P, δ, hδ, _, hPcongr⟩ := hAsymm.exists_isUnit_congr_canonicalDiag
  have hrA : A.rank = 2 * t + 1 := by
    rw [← rank_congr_of_isUnit hP₁, h1, rank_standardParabolicMatrix ht hc₁]
  rw [hrA] at hPcongr
  have hsq1 := isSquare_mul_of_congr_standardParabolic_canonicalDiag ht hP₁ h1 hPcongr
  have hsq2 := isSquare_mul_of_congr_standardParabolic_canonicalDiag ht hP₂ h2 hPcongr
  obtain ⟨w₁, hw₁⟩ := hsq1
  obtain ⟨w₂, hw₂⟩ := hsq2
  have hne : (-1 : F) ^ t * δ ≠ 0 :=
    mul_ne_zero (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero)) hδ
  refine ⟨(w₁ * w₂) * ((-1 : F) ^ t * δ)⁻¹, ?_⟩
  have hsq : ((-1 : F) ^ t * δ) ^ 2 * (c₁ * c₂) = (w₁ * w₂) * (w₁ * w₂) := by
    calc
      ((-1 : F) ^ t * δ) ^ 2 * (c₁ * c₂)
          = ((-1 : F) ^ t * δ * c₁) * ((-1 : F) ^ t * δ * c₂) := by ring
      _ = (w₁ * w₁) * (w₂ * w₂) := by rw [← hw₁, ← hw₂]
      _ = (w₁ * w₂) * (w₁ * w₂) := by ring
  calc
    c₁ * c₂ = (((-1 : F) ^ t * δ)⁻¹) ^ 2 * (((-1 : F) ^ t * δ) ^ 2 * (c₁ * c₂)) := by
      field_simp [hne]
    _ = (((-1 : F) ^ t * δ)⁻¹) ^ 2 * ((w₁ * w₂) * (w₁ * w₂)) := by rw [hsq]
    _ = (w₁ * w₂ * ((-1 : F) ^ t * δ)⁻¹) * (w₁ * w₂ * ((-1 : F) ^ t * δ)⁻¹) := by ring

end StandardEvalAndCongr

end Matrix
