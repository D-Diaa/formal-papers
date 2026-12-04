module

public import PaperLib.Probability.RandomMatrixUniversality.EntryResidualBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm

/-!
# Pointwise Good-Event and Cancellation Bounds for Entrywise Residual Moments

Under standard Lean axioms, pointwise bounds feeding into `LocalSemicircleMoments`:
- `diag_iteratedDeriv_good_le`: diagonal `ℓ`-th derivative bound (`2 ≤ ℓ`) on the good event
- `offDiag_sum_iteratedDeriv_good_le`: off-diagonal `k ≠ a` sum bound (`2 ≤ ℓ`) on the good event
- `entry_offDiag_cancel_eq`, `entry_offDiag_cancel_good_le`, `entry_offDiag_cancel_bad_le`:
  the `ℓ = 1` off-diagonal Ward cancellation identity and its good/bad pointwise estimates
- `entry_diag_deriv_good_le`, `entry_diag_deriv_bad_le`:
  the `ℓ = 1` diagonal derivative good/bad pointwise estimates
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexERG (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

section EntryGoodBounds

variable {N : ℕ}

private lemma global_resPowQ_deriv_mul_le (_hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    (hNη : 1 ≤ (N : ℝ) * z.im) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {a b k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p : ℕ} (hp : 1 ≤ p) :
    let M_gl : ℝ := max 1 z.im⁻¹
    let Cz_gl : ℝ := ‖z‖ + M_gl
    ‖(A - z • 1)⁻¹ k b‖ * ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) 0‖ ≤
      (2 * p : ℝ) * 2 ^ (4 * p + 1) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
  intro M_gl Cz_gl
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ Cz_gl := by linarith [norm_nonneg z]
  have hG_gl (u v : Fin N) : ‖(A - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im hA hz u v).trans (le_max_right _ _)
  have hCz_gl : ‖z + normTrace A z‖ ≤ Cz_gl :=
    (norm_add_le _ _).trans (by
      linarith [(norm_normTrace_le_inv_im hA hz).trans (le_max_right (1 : ℝ) z.im⁻¹)])
  have hR_gl : ‖entryResidual A z a b‖ ≤ 2 * Cz_gl * M_gl := by
    rw [entryResidual_def]
    have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have h2 : ‖(z + normTrace A z) * (A - z • 1)⁻¹ a b‖ ≤ Cz_gl * M_gl := by
      rw [norm_mul]; exact mul_le_mul hCz_gl (hG_gl a b) (norm_nonneg _) (by linarith)
    have h3 : (1 : ℝ) ≤ Cz_gl * M_gl := by nlinarith
    exact (norm_add_le _ _).trans (by linarith)
  have hdQ := norm_deriv_resPowQ_le hA (elem_isHermitian hB) hz.ne' a b hp
  have hdR := norm_iteratedDeriv_entryResidual_succ_le hA (elem_isHermitian hB) hz hNη hMgl1
    hCzgl1 (fun _ _ hu hv ↦ elem_supp hB hu hv) (elem_norm_apply_le_one hB a k)
    (elem_norm_apply_le_one hB k a) 0 0 (by simpa using hG_gl) (by simpa using hCz_gl) a b
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, zero_add] at hdR
  have hCzM : Cz_gl + M_gl ≤ 2 * Cz_gl := by dsimp only [Cz_gl]; linarith [norm_nonneg z]
  have hdR8 : ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖ ≤ 8 * Cz_gl * M_gl ^ 2 := by
    nlinarith [sq_nonneg M_gl]
  have hpow_le : (2 * Cz_gl * M_gl) ^ (2 * p - 2) * (8 * Cz_gl * M_gl ^ 2) * M_gl ≤
      2 ^ (4 * p + 1) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
    rw [mul_pow, mul_pow]
    have h2p : (2 : ℝ) ^ (2 * p - 2) * 8 ≤ 2 ^ (4 * p + 1) := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hCzp : Cz_gl ^ (2 * p - 2) * Cz_gl ≤ Cz_gl ^ (2 * p) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hCzgl1 (by omega)
    have hMp : M_gl ^ (2 * p - 2) * M_gl ^ 2 * M_gl ≤ M_gl ^ (6 * p + 4) := by
      rw [← pow_add, ← pow_succ]; exact pow_le_pow_right₀ hMgl1 (by omega)
    calc (2 ^ (2 * p - 2) * Cz_gl ^ (2 * p - 2) * M_gl ^ (2 * p - 2)) *
          (8 * Cz_gl * M_gl ^ 2) * M_gl
        = (2 ^ (2 * p - 2) * 8) * (Cz_gl ^ (2 * p - 2) * Cz_gl) *
            (M_gl ^ (2 * p - 2) * M_gl ^ 2 * M_gl) := by ring
      _ ≤ 2 ^ (4 * p + 1) * Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4) := by gcongr
      _ = 2 ^ (4 * p + 1) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by ring
  calc ‖(A - z • 1)⁻¹ k b‖ * ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) 0‖
      ≤ M_gl * ((2 * p : ℝ) * (2 * Cz_gl * M_gl) ^ (2 * p - 2) * (8 * Cz_gl * M_gl ^ 2)) :=
        mul_le_mul (hG_gl k b) (hdQ.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hR_gl _) (by positivity)) hdR8 (norm_nonneg _)
          (by positivity))) (norm_nonneg _) (by linarith)
    _ = (2 * p : ℝ) * ((2 * Cz_gl * M_gl) ^ (2 * p - 2) * (8 * Cz_gl * M_gl ^ 2) * M_gl) := by ring
    _ ≤ (2 * p : ℝ) * (2 ^ (4 * p + 1) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4))) := by gcongr
    _ = (2 * p : ℝ) * 2 ^ (4 * p + 1) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by ring

private lemma global_resMulQ_mul_diag_le {z : ℂ} (hz : 0 < z.im)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (a b : Fin N) {p : ℕ} (hp : 1 ≤ p) :
    let M_gl : ℝ := max 1 z.im⁻¹
    let Cz_gl : ℝ := ‖z‖ + M_gl
    ‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ a b‖ * ‖entryResidual A z a b‖ ^ (2 * p - 1) ≤
      2 ^ (2 * p) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
  intro M_gl Cz_gl
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ Cz_gl := by linarith [norm_nonneg z]
  have hG_gl (u v : Fin N) : ‖(A - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im hA hz u v).trans (le_max_right _ _)
  have hCz_gl : ‖z + normTrace A z‖ ≤ Cz_gl :=
    (norm_add_le _ _).trans (by
      linarith [(norm_normTrace_le_inv_im hA hz).trans (le_max_right (1 : ℝ) z.im⁻¹)])
  have hR_gl : ‖entryResidual A z a b‖ ≤ 2 * Cz_gl * M_gl := by
    rw [entryResidual_def]
    have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have h2 : ‖(z + normTrace A z) * (A - z • 1)⁻¹ a b‖ ≤ Cz_gl * M_gl := by
      rw [norm_mul]; exact mul_le_mul hCz_gl (hG_gl a b) (norm_nonneg _) (by linarith)
    have h3 : (1 : ℝ) ≤ Cz_gl * M_gl := by nlinarith
    exact (norm_add_le _ _).trans (by linarith)
  have hpow : (2 * Cz_gl * M_gl) ^ (2 * p - 1) =
      2 ^ (2 * p - 1) * Cz_gl ^ (2 * p - 1) * M_gl ^ (2 * p - 1) := by rw [mul_pow, mul_pow]
  have h2p : (2 : ℝ) ^ (2 * p - 1) ≤ 2 ^ (2 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hCzp : Cz_gl ^ (2 * p - 1) ≤ Cz_gl ^ (2 * p) := pow_le_pow_right₀ hCzgl1 (by omega)
  have hMp : M_gl ^ (2 * p + 1) ≤ M_gl ^ (6 * p + 4) := pow_le_pow_right₀ hMgl1 (by omega)
  calc ‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ a b‖ * ‖entryResidual A z a b‖ ^ (2 * p - 1)
      ≤ M_gl * M_gl * (2 * Cz_gl * M_gl) ^ (2 * p - 1) := by
        gcongr
        · exact hG_gl a a
        · exact hG_gl a b
    _ = 2 ^ (2 * p - 1) * Cz_gl ^ (2 * p - 1) * M_gl ^ (2 * p + 1) := by
        rw [hpow]; have : (2 * p - 1) + 2 = 2 * p + 1 := by omega
        rw [← this, pow_add]; ring
    _ ≤ 2 ^ (2 * p) * Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4) := by gcongr
    _ = 2 ^ (2 * p) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by ring

/-- Pointwise good-event bound for all diagonal `ℓ`-th derivatives (`2 ≤ ℓ`) of `resMulQ` with
arbitrary Young absorption parameter `δ ∈ (0, 1]`. -/
theorem diag_iteratedDeriv_good_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (_hI0 : 0 ≤ I0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hCzt : ‖z + normTrace A z‖ ≤ Cz)
    (a b : Fin N) {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b a p (A + t • Matrix.symmElementary a a)) 0‖ *
        (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ *
        (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
          (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
  have hB : Matrix.symmElementary a a = Matrix.symmElementary a a ∨
      Matrix.symmElementary a a = Matrix.skewHermitianElementary a a := Or.inl rfl
  have hBh := Matrix.isHermitian_symmElementary a a
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hMsq : M0 * (Real.sqrt N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hNpos).mpr hM0_sq
  have hΨ_nn : 0 ≤ entryMomScale N z.im M0 I0 Cz :=
    entryMomScale_nonneg N (by linarith) (by linarith)
  have hΨ_ge : (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) ≤ entryMomScale N z.im M0 I0 Cz := by
    rw [entryMomScale_def, div_eq_mul_inv M0]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
  have hprod : (fun t : ℝ ↦ resMulQ z a b a p (A + t • Matrix.symmElementary a a)) =
      fun t ↦ ∏ i : Fin (2 * p), resFactor z a b a p i (A + t • Matrix.symmElementary a a) :=
    funext fun t ↦ resMulQ_eq_prod hp _
  have hcd (i : Fin (2 * p)) : ContDiff ℝ (ℓ : ℕ∞)
      (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) := by
    simpa only [hermPart_eq_self hA] using
      (contDiff_resFactor hBh hz.ne' a b a p i A).of_le (by norm_cast; exact le_top)
  rw [hprod, iteratedDeriv_finset_prod ℓ hcd 0]
  have hterm (σ : Fin ℓ → Fin (2 * p)) :
      ‖∏ i : Fin (2 * p), iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0‖ *
        (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
      (ℓ.factorial : ℝ) * 4 ^ ℓ * (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
        (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin ℓ ↦ σ u = i).card
    have hsum_c : ∑ i : Fin (2 * p), c i = ℓ := by
      simp only [c, Finset.card_filter]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    let act : Finset (Fin (2 * p)) := (Finset.univ.erase i0).filter fun i ↦ 0 < c i
    let inact : Finset (Fin (2 * p)) := (Finset.univ.erase i0).filter fun i ↦ ¬(0 < c i)
    set j := act.card
    have hj_le_ℓ : j ≤ ℓ := by
      have : j = ∑ _i ∈ act, 1 := by simp [j]
      rw [this]
      exact (Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2).trans
        ((Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _).trans_eq hsum_c)
    have hj_le_2p : j ≤ 2 * p - 1 := by
      calc j ≤ (Finset.univ.erase i0).card := Finset.card_filter_le _ _
        _ = 2 * p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hinact_card : inact.card = 2 * p - (j + 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i0)
        (p := fun i : Fin (2 * p) ↦ 0 < c i)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at htot
      change j + inact.card = 2 * p - 1 at htot
      omega
    have hh (t : ℝ) : hermPart (A + t • Matrix.symmElementary a a) =
        A + t • Matrix.symmElementary a a :=
      hermPart_eq_self (hA.add (hBh.smul (by simp [IsSelfAdjoint])))
    have h0_bd : ‖iteratedDeriv (c i0)
          (fun t : ℝ ↦ resFactor z a b a p i0 (A + t • Matrix.symmElementary a a)) 0‖ ≤
        ((c i0).factorial : ℝ) * 4 ^ c i0 * M0 ^ (c i0 + 1) := by
      have h := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA hBh hz.ne'
        (M := M0) (by linarith) (fun _ _ hu hv ↦ elem_supp hB hu hv)
        (elem_norm_apply_le_one hB a a) (elem_norm_apply_le_one hB a a)
        (c i0) 0 (by simpa using hG) a b
      have h24 : (2 : ℝ) ^ c i0 ≤ 4 ^ c i0 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      simpa only [resFactor_def, hh, i0, ↓reduceIte] using h.trans (by gcongr)
    have hact_bd (i : Fin (2 * p)) (hi : i ∈ act) :
        ‖iteratedDeriv (c i)
          (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0‖ ≤
        ((c i).factorial : ℝ) * 4 ^ c i * (Cz + M0) * M0 ^ (c i + 1) := by
      have hi0 : i.1 ≠ 0 :=
        fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1) (Fin.ext h)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.mp hi).2.ne'
      have hR := norm_iteratedDeriv_entryResidual_succ_le hA hBh hz hNη hM0 hCz
        (fun _ _ hu hv ↦ elem_supp hB hu hv) (elem_norm_apply_le_one hB a a)
        (elem_norm_apply_le_one hB a a) m 0 (by simpa using hG) (by simpa using hCzt) a b
      rw [hm]; simp only [resFactor_def, hh, hi0, ↓reduceIte]
      split_ifs
      · exact hR
      · rw [iteratedDeriv_star ((contDiff_entryResidual hA hBh hz.ne' a b).of_le
          (by norm_cast; exact le_top)), norm_star]
        exact hR
    have hinact_bd (i : Fin (2 * p)) (hi : i ∈ inact) :
        ‖iteratedDeriv (c i)
          (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0‖ =
        ‖entryResidual A z a b‖ := by
      have hi0 : i.1 ≠ 0 :=
        fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1) (Fin.ext h)
      have hci : c i = 0 := by have := (Finset.mem_filter.mp hi).2; omega
      rw [hci, iteratedDeriv_zero]
      simp only [resFactor_def, hi0, ↓reduceIte, zero_smul, add_zero, hermPart_eq_self hA]
      split_ifs <;> simp
    have hsum_act : c i0 + ∑ i ∈ act, c i = ℓ := by
      rw [← hsum_c, ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i0),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
      have hz0 : ∑ i ∈ inact, c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; omega
      change c i0 + ∑ i ∈ act, c i = c i0 + ((∑ i ∈ act, c i) + ∑ i ∈ inact, c i)
      rw [hz0, add_zero]
    have hfac_prod : ((c i0).factorial : ℝ) * ∏ i ∈ act, ((c i).factorial : ℝ) ≤
        (ℓ.factorial : ℝ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul]
      have hmem : i0 ∉ act := fun h ↦ Finset.notMem_erase i0 _ (Finset.mem_filter.mp h).1
      have hle := prod_factorial_le_factorial_sum (insert i0 act) c
      rw [Finset.prod_insert hmem, Finset.sum_insert hmem, hsum_act] at hle
      exact_mod_cast hle
    have hpow4 : (4 : ℝ) ^ c i0 * ∏ i ∈ act, (4 : ℝ) ^ c i = 4 ^ ℓ := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_act]
    have hpowM : M0 ^ (c i0 + 1) * ∏ i ∈ act, M0 ^ (c i + 1) = M0 ^ (ℓ + 1 + j) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← pow_add]
      change M0 ^ (c i0 + 1 + ((∑ i ∈ act, c i) + j)) = M0 ^ (ℓ + 1 + j)
      congr 1; omega
    have hscale : (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
        entryMomScale N z.im M0 I0 Cz ^ (j + 1) := by
      have hexp1 : M0 ^ (ℓ + 1 + j) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) =
          (M0 * (Real.sqrt N)⁻¹) ^ (ℓ - j) * M0 ^ (2 * j + 1) * (Real.sqrt N)⁻¹ ^ (j + 1) := by
        rw [mul_pow]
        have h1 : (ℓ - j) + (2 * j + 1) = ℓ + 1 + j := by omega
        have h2 : (ℓ - j) + (j + 1) = ℓ + 1 := by omega
        calc M0 ^ (ℓ + 1 + j) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)
            = M0 ^ ((ℓ - j) + (2 * j + 1)) * (Real.sqrt N)⁻¹ ^ ((ℓ - j) + (j + 1)) := by
              rw [h1, h2]
          _ = M0 ^ (ℓ - j) * (Real.sqrt N)⁻¹ ^ (ℓ - j) * M0 ^ (2 * j + 1) *
                (Real.sqrt N)⁻¹ ^ (j + 1) := by rw [pow_add, pow_add]; ring
      have hM_up : M0 ^ (2 * j + 1) ≤ M0 ^ (3 * (j + 1)) :=
        pow_le_pow_right₀ hM0 (by omega)
      have hCz_up : (Cz + M0) ^ j ≤ (Cz + M0) ^ (j + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ j)
      calc (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)
          = (Cz + M0) ^ j * ((M0 * (Real.sqrt N)⁻¹) ^ (ℓ - j) * M0 ^ (2 * j + 1) *
              (Real.sqrt N)⁻¹ ^ (j + 1)) := by rw [mul_assoc, hexp1]
        _ ≤ (Cz + M0) ^ (j + 1) * (1 * M0 ^ (3 * (j + 1)) * (Real.sqrt N)⁻¹ ^ (j + 1)) := by
            gcongr; exact pow_le_one₀ (by positivity) hMsq
        _ = ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ (j + 1) := by
            rw [one_mul, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
        _ ≤ entryMomScale N z.im M0 I0 Cz ^ (j + 1) :=
            pow_le_pow_left₀ (by positivity) hΨ_ge (j + 1)
    let g : Fin (2 * p) → ℝ := fun i ↦
      ‖iteratedDeriv (c i)
        (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0‖
    have hprod_split : ‖∏ i : Fin (2 * p), iteratedDeriv (c i)
          (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0‖ ≤
        (ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
          ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
      rw [norm_prod]
      change ∏ i : Fin (2 * p), g i ≤ _
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0),
        ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
      change g i0 * ((∏ i ∈ act, g i) * (∏ i ∈ inact, g i)) ≤ _
      have hact_p : ∏ i ∈ act, g i ≤
          (∏ i ∈ act, ((c i).factorial : ℝ)) * (∏ i ∈ act, (4 : ℝ) ^ c i) *
            (Cz + M0) ^ j * (∏ i ∈ act, M0 ^ (c i + 1)) := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hact_bd).trans_eq ?_
        simp only [Finset.prod_mul_distrib, Finset.prod_const, j]
      have hinact_p : ∏ i ∈ inact, g i = ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
        rw [Finset.prod_congr rfl hinact_bd, Finset.prod_const, hinact_card]
      rw [hinact_p]
      have hg0 : g i0 ≤ ((c i0).factorial : ℝ) * 4 ^ c i0 * M0 ^ (c i0 + 1) := h0_bd
      calc g i0 * ((∏ i ∈ act, g i) * ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)))
          ≤ (((c i0).factorial : ℝ) * 4 ^ c i0 * M0 ^ (c i0 + 1)) *
              (((∏ i ∈ act, ((c i).factorial : ℝ)) * (∏ i ∈ act, (4 : ℝ) ^ c i) *
                (Cz + M0) ^ j * (∏ i ∈ act, M0 ^ (c i + 1))) *
                ‖entryResidual A z a b‖ ^ (2 * p - (j + 1))) := by gcongr
        _ = (((c i0).factorial : ℝ) * ∏ i ∈ act, ((c i).factorial : ℝ)) *
              ((4 : ℝ) ^ c i0 * ∏ i ∈ act, (4 : ℝ) ^ c i) * (Cz + M0) ^ j *
              (M0 ^ (c i0 + 1) * ∏ i ∈ act, M0 ^ (c i + 1)) *
              ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by ring
        _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
              ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by rw [hpow4, hpowM]; gcongr
    have hyoung := pow_sub_mul_pow_le (u := ‖entryResidual A z a b‖)
      (a := entryMomScale N z.im M0 I0 Cz) (k := j + 1) (m := 2 * p)
      (norm_nonneg _) hΨ_nn (by omega) (by omega) hδ0 hδ1
    calc ‖∏ i : Fin (2 * p), iteratedDeriv (c i)
            (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0‖ *
            (Real.sqrt N)⁻¹ ^ (ℓ + 1)
        ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * ((Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
            (Real.sqrt N)⁻¹ ^ (ℓ + 1)) * ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) :=
          (mul_le_mul_of_nonneg_right hprod_split (by positivity)).trans_eq (by ring)
      _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * entryMomScale N z.im M0 I0 Cz ^ (j + 1) *
            ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by gcongr
      _ = (ℓ.factorial : ℝ) * 4 ^ ℓ * (‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
            entryMomScale N z.im M0 I0 Cz ^ (j + 1)) := by ring
      _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
            (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
  let T : (Fin ℓ → Fin (2 * p)) → ℂ := fun σ ↦ ∏ i : Fin (2 * p),
    iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
      (fun t : ℝ ↦ resFactor z a b a p i (A + t • Matrix.symmElementary a a)) 0
  change ‖∑ σ : Fin ℓ → Fin (2 * p), T σ‖ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤ _
  calc ‖∑ σ : Fin ℓ → Fin (2 * p), T σ‖ * (Real.sqrt N)⁻¹ ^ (ℓ + 1)
      ≤ (∑ σ : Fin ℓ → Fin (2 * p), ‖T σ‖) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ σ : Fin ℓ → Fin (2 * p), ‖T σ‖ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _σ : Fin ℓ → Fin (2 * p), (ℓ.factorial : ℝ) * 4 ^ ℓ *
          (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
            (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ *
          (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
            (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Pointwise good-event bound for the sum over `k ≠ a` of `ℓ`-th derivatives (`2 ≤ ℓ`) of
`resMulQ`, covering Cases A (`j + 2 ≤ ℓ`), B1 (`ℓ = j + 1, c₀ = 0`), B2 (`ℓ = j + 1, c₀ = 1`),
and C (`ℓ = j, c₀ = 0`) uniformly via Ward sums and `pow_sub_mul_pow_le`. -/
theorem offDiag_sum_iteratedDeriv_good_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hCzt : ‖z + normTrace A z‖ ≤ Cz) (a b : Fin N) {p : ℕ} (hp : 1 ≤ p) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (B : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ k, k ≠ a →
      B k = Matrix.symmElementary a k ∨ B k = Matrix.skewHermitianElementary a k) :
    (∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (A + t • B k)) 0‖) *
        (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ *
        (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
          (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hMsq : M0 * (Real.sqrt N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hsNpos).mpr hM0_sq
  have hΨ_nn : 0 ≤ entryMomScale N z.im M0 I0 Cz :=
    entryMomScale_nonneg N (by linarith) (by linarith)
  have hΨ_m : (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) ≤ entryMomScale N z.im M0 I0 Cz := by
    rw [entryMomScale_def, div_eq_mul_inv M0]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
  have hΨ_w : (Cz + M0) * M0 ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) ≤
      entryMomScale N z.im M0 I0 Cz := by
    rw [entryMomScale_def]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hBh (k : Fin N) (hk : k ≠ a) : (B k).IsHermitian := elem_isHermitian (hB k hk)
  have hle_sum : ∑ k ∈ Finset.univ.erase a,
      ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (A + t • B k)) 0‖ ≤
      ∑ σ : Fin ℓ → Fin (2 * p), ∑ k ∈ Finset.univ.erase a,
        ∏ i : Fin (2 * p), ‖iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun t : ℝ ↦ resFactor z a b k p i (A + t • B k)) 0‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.ne_of_mem_erase hk
    have hprod : (fun t : ℝ ↦ resMulQ z a b k p (A + t • B k)) =
        fun t ↦ ∏ i : Fin (2 * p), resFactor z a b k p i (A + t • B k) :=
      funext fun t ↦ resMulQ_eq_prod hp _
    have hcd (i : Fin (2 * p)) : ContDiff ℝ (ℓ : ℕ∞)
        (fun t : ℝ ↦ resFactor z a b k p i (A + t • B k)) := by
      simpa only [hermPart_eq_self hA] using
        (contDiff_resFactor (hBh k hk') hz.ne' a b k p i A).of_le (by norm_cast; exact le_top)
    rw [hprod, iteratedDeriv_finset_prod ℓ hcd 0]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun σ _ ↦ norm_prod _ _)
  have hterm (σ : Fin ℓ → Fin (2 * p)) :
      (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p),
        ‖iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun t : ℝ ↦ resFactor z a b k p i (A + t • B k)) 0‖) *
        (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
      (ℓ.factorial : ℝ) * 4 ^ ℓ * (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
        (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin ℓ ↦ σ u = i).card
    have hsum_c : ∑ i : Fin (2 * p), c i = ℓ := by
      simp only [c, Finset.card_filter]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    let act : Finset (Fin (2 * p)) := (Finset.univ.erase i0).filter fun i ↦ 0 < c i
    let inact : Finset (Fin (2 * p)) := (Finset.univ.erase i0).filter fun i ↦ ¬(0 < c i)
    set j := act.card
    have hsum_act : c i0 + ∑ i ∈ act, c i = ℓ := by
      rw [← hsum_c, ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i0),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
      have hz0 : ∑ i ∈ inact, c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; omega
      change c i0 + ∑ i ∈ act, c i = c i0 + ((∑ i ∈ act, c i) + ∑ i ∈ inact, c i)
      rw [hz0, add_zero]
    have hj_le_sum : j ≤ ∑ i ∈ act, c i := by
      have : j = ∑ _i ∈ act, 1 := by simp [j]
      rw [this]; exact Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hcj_le : c i0 + j ≤ ℓ := by omega
    have hj_le_2p : j ≤ 2 * p - 1 := by
      calc j ≤ (Finset.univ.erase i0).card := Finset.card_filter_le _ _
        _ = 2 * p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hinact_card : inact.card = 2 * p - (j + 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i0)
        (p := fun i : Fin (2 * p) ↦ 0 < c i)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at htot
      change j + inact.card = 2 * p - 1 at htot
      omega
    have hh (k : Fin N) (hk : k ≠ a) (t : ℝ) : hermPart (A + t • B k) = A + t • B k :=
      hermPart_eq_self (hA.add ((hBh k hk).smul (by simp [IsSelfAdjoint])))
    let g (k : Fin N) (i : Fin (2 * p)) : ℝ :=
      ‖iteratedDeriv (c i) (fun t : ℝ ↦ resFactor z a b k p i (A + t • B k)) 0‖
    have h0_bd (k : Fin N) (hk : k ≠ a) :
        g k i0 ≤ ((c i0).factorial : ℝ) * 4 ^ c i0 * M0 ^ (c i0 + 1) := by
      have h := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA (hBh k hk) hz.ne'
        (M := M0) (by linarith) (fun _ _ hu hv ↦ elem_supp (hB k hk) hu hv)
        (elem_norm_apply_le_one (hB k hk) a k) (elem_norm_apply_le_one (hB k hk) k a)
        (c i0) 0 (by simpa using hG) k b
      have h24 : (2 : ℝ) ^ c i0 ≤ 4 ^ c i0 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      simpa only [g, resFactor_def, hh k hk, i0, ↓reduceIte] using h.trans (by gcongr)
    have hact_bd (k : Fin N) (hk : k ≠ a) (i : Fin (2 * p)) (hi : i ∈ act) :
        g k i ≤ ((c i).factorial : ℝ) * 4 ^ c i * (Cz + M0) * M0 ^ (c i + 1) := by
      have hi0 : i.1 ≠ 0 :=
        fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1) (Fin.ext h)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.mp hi).2.ne'
      have hR := norm_iteratedDeriv_entryResidual_succ_le hA (hBh k hk) hz hNη hM0 hCz
        (fun _ _ hu hv ↦ elem_supp (hB k hk) hu hv) (elem_norm_apply_le_one (hB k hk) a k)
        (elem_norm_apply_le_one (hB k hk) k a) m 0 (by simpa using hG) (by simpa using hCzt) a b
      dsimp only [g]; rw [hm]; simp only [resFactor_def, hh k hk, hi0, ↓reduceIte]
      split_ifs
      · exact hR
      · rw [iteratedDeriv_star ((contDiff_entryResidual hA (hBh k hk) hz.ne' a b).of_le
          (by norm_cast; exact le_top)), norm_star]
        exact hR
    have hinact_bd (k : Fin N) (hk : k ≠ a) (i : Fin (2 * p)) (hi : i ∈ inact) :
        g k i = ‖entryResidual A z a b‖ := by
      have hi0 : i.1 ≠ 0 :=
        fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1) (Fin.ext h)
      have hci : c i = 0 := by have := (Finset.mem_filter.mp hi).2; omega
      dsimp only [g]; rw [hci, iteratedDeriv_zero]
      simp only [resFactor_def, hi0, ↓reduceIte, zero_smul, add_zero, hermPart_eq_self hA]
      split_ifs <;> simp
    have hfac_prod : ((c i0).factorial : ℝ) * ∏ i ∈ act, ((c i).factorial : ℝ) ≤
        (ℓ.factorial : ℝ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul]
      have hmem : i0 ∉ act := fun h ↦ Finset.notMem_erase i0 _ (Finset.mem_filter.mp h).1
      have hle := prod_factorial_le_factorial_sum (insert i0 act) c
      rw [Finset.prod_insert hmem, Finset.sum_insert hmem, hsum_act] at hle
      exact_mod_cast hle
    have hpow4 : (4 : ℝ) ^ c i0 * ∏ i ∈ act, (4 : ℝ) ^ c i = 4 ^ ℓ := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, hsum_act]
    have hmain : (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p), g k i) *
        (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤
        (ℓ.factorial : ℝ) * 4 ^ ℓ * entryMomScale N z.im M0 I0 Cz ^ (j + 1) *
          ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
      by_cases hCaseA : j + 2 ≤ ℓ
      · -- Case A: `j + 2 ≤ ℓ` (no Ward sum needed; covers `ℓ = 2, j = 0` automatically!)
        have hpowM : M0 ^ (c i0 + 1) * ∏ i ∈ act, M0 ^ (c i + 1) = M0 ^ (ℓ + 1 + j) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, mul_one, ← pow_add]
          change M0 ^ (c i0 + 1 + ((∑ i ∈ act, c i) + j)) = M0 ^ (ℓ + 1 + j)
          congr 1; omega
        have hk_bd (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
            ∏ i : Fin (2 * p), g k i ≤
              (ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
                ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
          have hk' := Finset.ne_of_mem_erase hk
          rw [← Finset.mul_prod_erase Finset.univ (g k) (Finset.mem_univ i0),
            ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
          change g k i0 * ((∏ i ∈ act, g k i) * (∏ i ∈ inact, g k i)) ≤ _
          have hact_p : ∏ i ∈ act, g k i ≤
              (∏ i ∈ act, ((c i).factorial : ℝ)) * (∏ i ∈ act, (4 : ℝ) ^ c i) *
                (Cz + M0) ^ j * (∏ i ∈ act, M0 ^ (c i + 1)) := by
            refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (hact_bd k hk')).trans_eq ?_
            simp only [Finset.prod_mul_distrib, Finset.prod_const, j]
          have hinact_p : ∏ i ∈ inact, g k i = ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
            rw [Finset.prod_congr rfl (hinact_bd k hk'), Finset.prod_const, hinact_card]
          rw [hinact_p]
          have hg0 := h0_bd k hk'
          calc g k i0 * ((∏ i ∈ act, g k i) * ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)))
              ≤ (((c i0).factorial : ℝ) * 4 ^ c i0 * M0 ^ (c i0 + 1)) *
                  (((∏ i ∈ act, ((c i).factorial : ℝ)) * (∏ i ∈ act, (4 : ℝ) ^ c i) *
                    (Cz + M0) ^ j * (∏ i ∈ act, M0 ^ (c i + 1))) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1))) := by gcongr
            _ = (((c i0).factorial : ℝ) * ∏ i ∈ act, ((c i).factorial : ℝ)) *
                  ((4 : ℝ) ^ c i0 * ∏ i ∈ act, (4 : ℝ) ^ c i) * (Cz + M0) ^ j *
                  (M0 ^ (c i0 + 1) * ∏ i ∈ act, M0 ^ (c i + 1)) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by ring
            _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
                rw [hpow4, hpowM]; gcongr
        have hN_pow := mul_inv_sqrt_pow_eq hN (show ℓ + 1 = 2 + (ℓ - 1) by omega)
        have hscale : (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
            ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) ≤ entryMomScale N z.im M0 I0 Cz ^ (j + 1) := by
          rw [hN_pow]
          have h1 : (ℓ - j - 2) + (2 * j + 3) = ℓ + 1 + j := by omega
          have h2 : (ℓ - j - 2) + (j + 1) = ℓ - 1 := by omega
          have hexp : M0 ^ (ℓ + 1 + j) * (Real.sqrt N)⁻¹ ^ (ℓ - 1) =
              (M0 * (Real.sqrt N)⁻¹) ^ (ℓ - j - 2) * M0 ^ (2 * j + 3) *
                (Real.sqrt N)⁻¹ ^ (j + 1) := by
            rw [← h1, ← h2, pow_add, pow_add, mul_pow]; ring
          have hM_up : M0 ^ (2 * j + 3) ≤ M0 ^ (3 * (j + 1)) :=
            pow_le_pow_right₀ hM0 (by omega)
          have hCz_up : (Cz + M0) ^ j ≤ (Cz + M0) ^ (j + 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_succ j)
          calc (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) * (Real.sqrt N)⁻¹ ^ (ℓ - 1)
              = (Cz + M0) ^ j * ((M0 * (Real.sqrt N)⁻¹) ^ (ℓ - j - 2) * M0 ^ (2 * j + 3) *
                  (Real.sqrt N)⁻¹ ^ (j + 1)) := by rw [mul_assoc, hexp]
            _ ≤ (Cz + M0) ^ (j + 1) * (1 * M0 ^ (3 * (j + 1)) * (Real.sqrt N)⁻¹ ^ (j + 1)) := by
                gcongr; exact pow_le_one₀ (by positivity) hMsq
            _ = ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ (j + 1) := by
                rw [one_mul, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
            _ ≤ entryMomScale N z.im M0 I0 Cz ^ (j + 1) :=
                pow_le_pow_left₀ (by positivity) hΨ_m (j + 1)
        have hcard : ((Finset.univ.erase a).card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
        calc (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p), g k i) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)
            ≤ (((Finset.univ.erase a).card : ℝ) *
                ((ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)))) *
                (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
              gcongr
              exact (Finset.sum_le_sum hk_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ ((N : ℝ) * ((ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)))) *
                (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by gcongr
          _ = (ℓ.factorial : ℝ) * 4 ^ ℓ *
                ((Cz + M0) ^ j * M0 ^ (ℓ + 1 + j) * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1))) *
                ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by ring
          _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * entryMomScale N z.im M0 I0 Cz ^ (j + 1) *
                ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by gcongr
      · -- Remaining cases: `ℓ = j + 1` (Case B) or `ℓ = j` (Case C)
        by_cases hCaseB : ℓ = j + 1
        · by_cases hc0 : c i0 = 0
          · -- Subcase B1 (`c i0 = 0`, keep `‖G_{kb}‖` in the `k`-sum)
            have hpowM : ∏ i ∈ act, M0 ^ (c i + 1) = M0 ^ (2 * j + 1) := by
              rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
                nsmul_eq_mul, mul_one]
              change M0 ^ ((∑ i ∈ act, c i) + j) = M0 ^ (2 * j + 1)
              congr 1; omega
            have hfac_act : ∏ i ∈ act, ((c i).factorial : ℝ) ≤ (ℓ.factorial : ℝ) := by
              simpa [hc0] using hfac_prod
            have h4_act : ∏ i ∈ act, (4 : ℝ) ^ c i = 4 ^ ℓ := by simpa [hc0] using hpow4
            have hk_bd (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
                ∏ i : Fin (2 * p), g k i ≤
                  (ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (2 * j + 1) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) * ‖(A - z • 1)⁻¹ k b‖ := by
              have hk' := Finset.ne_of_mem_erase hk
              rw [← Finset.mul_prod_erase Finset.univ (g k) (Finset.mem_univ i0),
                ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
              change g k i0 * ((∏ i ∈ act, g k i) * (∏ i ∈ inact, g k i)) ≤ _
              have h0eq : g k i0 = ‖(A - z • 1)⁻¹ k b‖ := by
                dsimp only [g]; rw [hc0, iteratedDeriv_zero]
                simp [resFactor_def, i0, hermPart_eq_self hA]
              have hact_p : ∏ i ∈ act, g k i ≤
                  (ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (2 * j + 1) := by
                refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (hact_bd k hk')).trans ?_
                simp only [Finset.prod_mul_distrib, Finset.prod_const, j, h4_act, hpowM]; gcongr
              have hinact_p : ∏ i ∈ inact, g k i =
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
                rw [Finset.prod_congr rfl (hinact_bd k hk'), Finset.prod_const, hinact_card]
              rw [h0eq, hinact_p]
              exact (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hact_p (by positivity))
                (norm_nonneg _)).trans_eq (by ring)
            have hGsum : ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ ≤
                (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ norm_nonneg _).trans (sum_norm_resolvent_col_le hA hN hz hI0 hI b)
            have hN_pow := mul_inv_sqrt_pow_eq hN (show ℓ + 1 = 2 + j by omega)
            have hscale : (Cz + M0) ^ j * M0 ^ (2 * j + 1) *
                (Real.sqrt (I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ j) ≤
                entryMomScale N z.im M0 I0 Cz ^ (j + 1) := by
              have hM_up : M0 ^ (2 * j + 1) ≤ M0 ^ 2 * M0 ^ (3 * j) := by
                rw [← pow_add]; exact pow_le_pow_right₀ hM0 (by omega)
              have hCz_up : (Cz + M0) ^ j ≤ (Cz + M0) * (Cz + M0) ^ j :=
                le_mul_of_one_le_left (by positivity) (by linarith)
              calc (Cz + M0) ^ j * M0 ^ (2 * j + 1) *
                    (Real.sqrt (I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ j)
                  ≤ ((Cz + M0) * (Cz + M0) ^ j) * (M0 ^ 2 * M0 ^ (3 * j)) *
                      (Real.sqrt (I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ j) := by gcongr
                _ = ((Cz + M0) * M0 ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) *
                      ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ j := by
                    rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
                _ ≤ entryMomScale N z.im M0 I0 Cz * entryMomScale N z.im M0 I0 Cz ^ j :=
                    mul_le_mul hΨ_w (pow_le_pow_left₀ (by positivity) hΨ_m j)
                      (by positivity) hΨ_nn
                _ = entryMomScale N z.im M0 I0 Cz ^ (j + 1) := (pow_succ' _ _).symm
            calc (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p), g k i) *
                    (Real.sqrt N)⁻¹ ^ (ℓ + 1)
                ≤ ((ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (2 * j + 1) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                    ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖) *
                    (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
                  gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum hk_bd
              _ ≤ ((ℓ.factorial : ℝ) * 4 ^ ℓ * (Cz + M0) ^ j * M0 ^ (2 * j + 1) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                    ((N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)))) *
                    (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by gcongr
              _ = (ℓ.factorial : ℝ) * 4 ^ ℓ *
                    ((Cz + M0) ^ j * M0 ^ (2 * j + 1) *
                      (Real.sqrt (I0 / ((N : ℝ) * z.im)) *
                        ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)))) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by ring
              _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * entryMomScale N z.im M0 I0 Cz ^ (j + 1) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by rw [hN_pow]; gcongr
          · -- Subcase B2 (`c i0 = 1`, `ℓ = j + 1`, all `i ∈ act` have `c i = 1`, `j ≥ 1`)
            have hc0_eq : c i0 = 1 := by omega
            obtain ⟨r1, hr1⟩ : act.Nonempty := Finset.card_pos.mp (by omega)
            have hall_one (i : Fin (2 * p)) (hi : i ∈ act) : c i = 1 := by
              have hci1 : 1 ≤ c i := (Finset.mem_filter.mp hi).2
              have hrest : j - 1 ≤ ∑ u ∈ act.erase i, c u := by
                have hc : (act.erase i).card = j - 1 := Finset.card_erase_of_mem hi
                rw [← hc, show (act.erase i).card = ∑ _u ∈ act.erase i, 1 by simp]
                exact Finset.sum_le_sum fun u hu ↦
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
              have hsplit := Finset.add_sum_erase act c hi; omega
            have hcard_er : (act.erase r1).card = j - 1 := Finset.card_erase_of_mem hr1
            have hk_bd (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
                ∏ i : Fin (2 * p), g k i ≤
                  2 * 4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * j) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                    ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖ := by
              have hk' := Finset.ne_of_mem_erase hk
              rw [← Finset.mul_prod_erase Finset.univ (g k) (Finset.mem_univ i0),
                ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
              change g k i0 * ((∏ i ∈ act, g k i) * (∏ i ∈ inact, g k i)) ≤ _
              rw [← Finset.mul_prod_erase act (g k) hr1]
              set dR : ℝ := ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖
              have h0_1 : g k i0 ≤ 2 * M0 ^ 2 := by
                have h := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA (hBh k hk')
                  hz.ne' (M := M0) (by linarith) (fun _ _ hu hv ↦ elem_supp (hB k hk') hu hv)
                  (elem_norm_apply_le_one (hB k hk') a k)
                  (elem_norm_apply_le_one (hB k hk') k a) 1 0 (by simpa using hG) k b
                simpa [g, resFactor_def, hh k hk', i0, hc0_eq] using h
              have hr1_eq : g k r1 = dR := by
                have hi0 : r1.1 ≠ 0 := fun h ↦
                  (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr1).1) (Fin.ext h)
                dsimp only [g, dR]; rw [hall_one r1 hr1, iteratedDeriv_one]
                simp only [resFactor_def, hh k hk', hi0, ↓reduceIte]
                split_ifs
                · rfl
                · rw [← iteratedDeriv_one, iteratedDeriv_star
                    ((contDiff_entryResidual hA (hBh k hk') hz.ne' a b).of_le
                      (by norm_cast)), norm_star, iteratedDeriv_one]
              have her_p : ∏ i ∈ act.erase r1, g k i ≤ (4 * (Cz + M0) * M0 ^ 2) ^ (j - 1) := by
                refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_).trans_eq
                  (by rw [Finset.prod_const, hcard_er])
                have hi_act := Finset.mem_of_mem_erase hi
                have h := hact_bd k hk' i hi_act
                rw [hall_one i hi_act, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h
                exact h
              have hinact_p : ∏ i ∈ inact, g k i =
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
                rw [Finset.prod_congr rfl (hinact_bd k hk'), Finset.prod_const, hinact_card]
              rw [hr1_eq, hinact_p]
              have hMp : M0 ^ 2 * (M0 ^ 2) ^ (j - 1) = M0 ^ (2 * j) := by
                rw [← pow_mul, ← pow_add]; congr 1; omega
              calc g k i0 * ((dR * ∏ i ∈ act.erase r1, g k i) *
                      ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)))
                  ≤ (2 * M0 ^ 2) * ((dR * (4 * (Cz + M0) * M0 ^ 2) ^ (j - 1)) *
                      ‖entryResidual A z a b‖ ^ (2 * p - (j + 1))) := by gcongr
                _ = 2 * 4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * (M0 ^ 2 * (M0 ^ 2) ^ (j - 1)) *
                      ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) * dR := by
                    rw [mul_pow, mul_pow]; ring
                _ = 2 * 4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * j) *
                      ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) * dR := by rw [hMp]
            have hDsum := sum_norm_deriv_entryResidual_ward_le hA hN hz hNη (by linarith) hI0
              (by linarith) hG hI hCzt a b B hB
            have hN_pow := mul_inv_sqrt_pow_eq hN (show ℓ + 1 = 2 + j by omega)
            have hconst : (2 : ℝ) * 4 ^ (j - 1) * 4 ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ := by
              have h1 : (4 : ℝ) ^ (j - 1) * 4 = 4 ^ j := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              have h2 : (2 : ℝ) * 4 ^ j ≤ 4 ^ ℓ := by
                rw [hCaseB, pow_succ]; linarith [pow_pos (show (0 : ℝ) < 4 by norm_num) j]
              have h3 : (1 : ℝ) ≤ (ℓ.factorial : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos ℓ)
              calc (2 : ℝ) * 4 ^ (j - 1) * 4 = 2 * (4 ^ (j - 1) * 4) := by ring
                _ = 2 * 4 ^ j := by rw [h1]
                _ ≤ 4 ^ ℓ := h2
                _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ := le_mul_of_one_le_left (by positivity) h3
            have hscale : (Cz + M0) ^ (j - 1) * (Cz + 1) * M0 ^ (2 * j + 1) *
                (Real.sqrt (I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ j) ≤
                entryMomScale N z.im M0 I0 Cz ^ (j + 1) := by
              have hCz_up : (Cz + M0) ^ (j - 1) * (Cz + 1) ≤ (Cz + M0) * (Cz + M0) ^ j := by
                calc (Cz + M0) ^ (j - 1) * (Cz + 1)
                    ≤ (Cz + M0) ^ (j - 1) * (Cz + M0) := by gcongr
                  _ = (Cz + M0) ^ j := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                  _ ≤ (Cz + M0) * (Cz + M0) ^ j := le_mul_of_one_le_left (by positivity)
                      (by linarith)
              have hM_up : M0 ^ (2 * j + 1) ≤ M0 ^ 2 * M0 ^ (3 * j) := by
                rw [← pow_add]; exact pow_le_pow_right₀ hM0 (by omega)
              calc (Cz + M0) ^ (j - 1) * (Cz + 1) * M0 ^ (2 * j + 1) *
                    (Real.sqrt (I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ j)
                  ≤ ((Cz + M0) * (Cz + M0) ^ j) * (M0 ^ 2 * M0 ^ (3 * j)) *
                      (Real.sqrt (I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ j) := by gcongr
                _ = ((Cz + M0) * M0 ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) *
                      ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ j := by
                    rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
                _ ≤ entryMomScale N z.im M0 I0 Cz * entryMomScale N z.im M0 I0 Cz ^ j :=
                    mul_le_mul hΨ_w (pow_le_pow_left₀ (by positivity) hΨ_m j)
                      (by positivity) hΨ_nn
                _ = entryMomScale N z.im M0 I0 Cz ^ (j + 1) := (pow_succ' _ _).symm
            calc (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p), g k i) *
                    (Real.sqrt N)⁻¹ ^ (ℓ + 1)
                ≤ (2 * 4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * j) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                    ∑ k ∈ Finset.univ.erase a,
                      ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖) *
                    (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
                  gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum hk_bd
              _ ≤ (2 * 4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * j) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                    (4 * (Cz + 1) * M0 * (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)))) *
                    (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by gcongr
              _ = (2 * 4 ^ (j - 1) * 4) *
                    ((Cz + M0) ^ (j - 1) * (Cz + 1) * M0 ^ (2 * j + 1) *
                      (Real.sqrt (I0 / ((N : ℝ) * z.im)) *
                        ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)))) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by ring
              _ ≤ ((ℓ.factorial : ℝ) * 4 ^ ℓ) * entryMomScale N z.im M0 I0 Cz ^ (j + 1) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by rw [hN_pow]; gcongr
        · -- Case C (`ℓ = j`, so `j ≥ 2`, `c i0 = 0`, all `i ∈ act` have `c i = 1`)
          have hℓj : ℓ = j := by omega
          have hc0_eq : c i0 = 0 := by omega
          obtain ⟨r1, hr1⟩ : act.Nonempty := Finset.card_pos.mp (by omega)
          have hall_one (i : Fin (2 * p)) (hi : i ∈ act) : c i = 1 := by
            have hci1 : 1 ≤ c i := (Finset.mem_filter.mp hi).2
            have hrest : j - 1 ≤ ∑ u ∈ act.erase i, c u := by
              have hc : (act.erase i).card = j - 1 := Finset.card_erase_of_mem hi
              rw [← hc, show (act.erase i).card = ∑ _u ∈ act.erase i, 1 by simp]
              exact Finset.sum_le_sum fun u hu ↦
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
            have hsplit := Finset.add_sum_erase act c hi; omega
          have hcard_er : (act.erase r1).card = j - 1 := Finset.card_erase_of_mem hr1
          have hk_bd (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
              ∏ i : Fin (2 * p), g k i ≤
                4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * (j - 1)) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                  (‖(A - z • 1)⁻¹ k b‖ *
                    ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖) := by
            have hk' := Finset.ne_of_mem_erase hk
            rw [← Finset.mul_prod_erase Finset.univ (g k) (Finset.mem_univ i0),
              ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
            change g k i0 * ((∏ i ∈ act, g k i) * (∏ i ∈ inact, g k i)) ≤ _
            rw [← Finset.mul_prod_erase act (g k) hr1]
            set dR : ℝ := ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖
            have h0eq : g k i0 = ‖(A - z • 1)⁻¹ k b‖ := by
              dsimp only [g]; rw [hc0_eq, iteratedDeriv_zero]
              simp [resFactor_def, i0, hermPart_eq_self hA]
            have hr1_eq : g k r1 = dR := by
              have hi0 : r1.1 ≠ 0 := fun h ↦
                (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr1).1) (Fin.ext h)
              dsimp only [g, dR]; rw [hall_one r1 hr1, iteratedDeriv_one]
              simp only [resFactor_def, hh k hk', hi0, ↓reduceIte]
              split_ifs
              · rfl
              · rw [← iteratedDeriv_one, iteratedDeriv_star
                  ((contDiff_entryResidual hA (hBh k hk') hz.ne' a b).of_le
                    (by norm_cast)), norm_star, iteratedDeriv_one]
            have her_p : ∏ i ∈ act.erase r1, g k i ≤ (4 * (Cz + M0) * M0 ^ 2) ^ (j - 1) := by
              refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_).trans_eq
                (by rw [Finset.prod_const, hcard_er])
              have hi_act := Finset.mem_of_mem_erase hi
              have h := hact_bd k hk' i hi_act
              rw [hall_one i hi_act, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h
              exact h
            have hinact_p : ∏ i ∈ inact, g k i =
                ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by
              rw [Finset.prod_congr rfl (hinact_bd k hk'), Finset.prod_const, hinact_card]
            rw [h0eq, hr1_eq, hinact_p]
            calc ‖(A - z • 1)⁻¹ k b‖ * ((dR * ∏ i ∈ act.erase r1, g k i) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)))
                ≤ ‖(A - z • 1)⁻¹ k b‖ * ((dR * (4 * (Cz + M0) * M0 ^ 2) ^ (j - 1)) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1))) := by gcongr
              _ = 4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * (j - 1)) *
                    ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                    (‖(A - z • 1)⁻¹ k b‖ * dR) := by
                  rw [mul_pow, mul_pow, ← pow_mul]; ring
          have hGDsum := sum_norm_resolvent_mul_deriv_entryResidual_ward_le hA hN hz hNη
            (by linarith) hI0 (by linarith) hG hI hCzt a b B hB
          have hN_pow := mul_inv_sqrt_pow_eq hN (show ℓ + 1 = 2 + (j - 1) by omega)
          have hconst : (4 : ℝ) ^ (j - 1) * 4 ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), ← hℓj]
            exact le_mul_of_one_le_left (by positivity)
              (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos ℓ))
          have hscale : (Cz + M0) ^ (j - 1) * (Cz + 1) * (M0 ^ (2 * (j - 1)) * M0) *
              ((I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ (j - 1)) ≤
              entryMomScale N z.im M0 I0 Cz ^ (j + 1) := by
            have hCz_up : (Cz + M0) ^ (j - 1) * (Cz + 1) ≤ (Cz + M0) ^ 2 * (Cz + M0) ^ (j - 1) := by
              calc (Cz + M0) ^ (j - 1) * (Cz + 1)
                  ≤ (Cz + M0) ^ (j - 1) * (Cz + M0) := by gcongr
                _ ≤ (Cz + M0) ^ (j - 1) * ((Cz + M0) * (Cz + M0)) :=
                    mul_le_mul_of_nonneg_left
                      (le_mul_of_one_le_left (by linarith) (by linarith)) (by positivity)
                _ = (Cz + M0) ^ 2 * (Cz + M0) ^ (j - 1) := by ring
            have hM_up : M0 ^ (2 * (j - 1)) * M0 ≤ M0 ^ 4 * M0 ^ (3 * (j - 1)) := by
              rw [← pow_succ, ← pow_add]; exact pow_le_pow_right₀ hM0 (by omega)
            have hsqI : I0 / ((N : ℝ) * z.im) = Real.sqrt (I0 / ((N : ℝ) * z.im)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)).symm
            have hj2 : 2 + (j - 1) = j + 1 := by omega
            calc (Cz + M0) ^ (j - 1) * (Cz + 1) * (M0 ^ (2 * (j - 1)) * M0) *
                  ((I0 / ((N : ℝ) * z.im)) * (Real.sqrt N)⁻¹ ^ (j - 1))
                ≤ ((Cz + M0) ^ 2 * (Cz + M0) ^ (j - 1)) * (M0 ^ 4 * M0 ^ (3 * (j - 1))) *
                    (Real.sqrt (I0 / ((N : ℝ) * z.im)) ^ 2 * (Real.sqrt N)⁻¹ ^ (j - 1)) := by
                  rw [← hsqI]; gcongr
              _ = ((Cz + M0) * M0 ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 *
                    ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ (j - 1) := by
                  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
              _ ≤ entryMomScale N z.im M0 I0 Cz ^ 2 *
                    entryMomScale N z.im M0 I0 Cz ^ (j - 1) :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) hΨ_w 2)
                    (pow_le_pow_left₀ (by positivity) hΨ_m (j - 1)) (by positivity) (by positivity)
              _ = entryMomScale N z.im M0 I0 Cz ^ (j + 1) := by rw [← pow_add, hj2]
          calc (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p), g k i) *
                  (Real.sqrt N)⁻¹ ^ (ℓ + 1)
              ≤ (4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * (j - 1)) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                  ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
                    ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖) *
                  (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
                gcongr; rw [Finset.mul_sum]; exact Finset.sum_le_sum hk_bd
            _ ≤ (4 ^ (j - 1) * (Cz + M0) ^ (j - 1) * M0 ^ (2 * (j - 1)) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
                  (4 * (Cz + 1) * M0 * (N : ℝ) * (I0 / ((N : ℝ) * z.im)))) *
                  (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by gcongr
            _ = (4 ^ (j - 1) * 4) *
                  ((Cz + M0) ^ (j - 1) * (Cz + 1) * (M0 ^ (2 * (j - 1)) * M0) *
                    ((I0 / ((N : ℝ) * z.im)) * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)))) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by ring
            _ ≤ ((ℓ.factorial : ℝ) * 4 ^ ℓ) * entryMomScale N z.im M0 I0 Cz ^ (j + 1) *
                  ‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) := by rw [hN_pow]; gcongr
    have hyoung := pow_sub_mul_pow_le (u := ‖entryResidual A z a b‖)
      (a := entryMomScale N z.im M0 I0 Cz) (k := j + 1) (m := 2 * p)
      (norm_nonneg _) hΨ_nn (by omega) (by omega) hδ0 hδ1
    calc (∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p), g k i) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)
        ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * (‖entryResidual A z a b‖ ^ (2 * p - (j + 1)) *
            entryMomScale N z.im M0 I0 Cz ^ (j + 1)) := hmain.trans_eq (by ring)
      _ ≤ (ℓ.factorial : ℝ) * 4 ^ ℓ * (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
            (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
  let S : (Fin ℓ → Fin (2 * p)) → ℝ := fun σ ↦ ∑ k ∈ Finset.univ.erase a, ∏ i : Fin (2 * p),
    ‖iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
      (fun t : ℝ ↦ resFactor z a b k p i (A + t • B k)) 0‖
  calc (∑ k ∈ Finset.univ.erase a,
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (A + t • B k)) 0‖) *
          (Real.sqrt N)⁻¹ ^ (ℓ + 1)
      ≤ (∑ σ : Fin ℓ → Fin (2 * p), S σ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) :=
        mul_le_mul_of_nonneg_right hle_sum (by positivity)
    _ = ∑ σ : Fin ℓ → Fin (2 * p), S σ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _σ : Fin ℓ → Fin (2 * p), (ℓ.factorial : ℝ) * 4 ^ ℓ *
          (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
            (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ *
          (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
            (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Algebraic `ℓ = 1` off-diagonal Ward cancellation identity: the `k ≠ a` Gaussian derivative sum
plus `m_N * G_{ab} * Q_{ab}` collapses to the `k = a` diagonal residual plus the `Q`-derivative
sum. -/
theorem entry_offDiag_cancel_eq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : z.im ≠ 0) (a b : Fin N) (p : ℕ) :
    (∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) *
      (deriv (fun t : ℝ ↦ resMulQ z a b k p (A + t • Matrix.symmElementary a k)) 0 +
        Complex.I * deriv (fun t : ℝ ↦ resMulQ z a b k p
          (A + t • Matrix.skewHermitianElementary a k)) 0)) +
      normTrace A z * resMulQ z a b a p A =
    ((N : ℂ)⁻¹) * (A - z • 1)⁻¹ a a * resMulQ z a b a p A +
    ∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
      (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
        Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
          (A + t • Matrix.skewHermitianElementary a k)) 0) := by
  have hterm_eq (k : Fin N) (hk : k ∈ Finset.univ.erase a) :
      ((2 * (N : ℝ))⁻¹ : ℂ) *
        (deriv (fun t : ℝ ↦ resMulQ z a b k p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resMulQ z a b k p
            (A + t • Matrix.skewHermitianElementary a k)) 0) =
      -((N : ℂ)⁻¹ * (A - z • 1)⁻¹ k k * resMulQ z a b a p A) +
      ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
        (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0) := by
    have hak : a ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [deriv_resMulQ_eq hA (Matrix.isHermitian_symmElementary a k) hz a b k p,
      deriv_resMulQ_eq hA (Matrix.isHermitian_skewHermitianElementary a k) hz a b k p]
    have hward := deriv_symmElementary_add_I_mul_skewHermitianElementary hA hz hak k b
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set dGS : ℂ := deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary a k - z • 1)⁻¹ k b) 0
    set dGSk : ℂ :=
      deriv (fun t : ℝ ↦ (A + t • Matrix.skewHermitianElementary a k - z • 1)⁻¹ k b) 0
    set dQS : ℂ := deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0
    set dQSk : ℂ :=
      deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.skewHermitianElementary a k)) 0
    have hfac : dGS * resPowQ z a b p A + Complex.I * (dGSk * resPowQ z a b p A) =
        (-2 * (A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a b) * resPowQ z a b p A := by
      rw [← mul_assoc, ← add_mul]; congr 1
      simpa [dGS, dGSk, Matrix.perturbedResolvent_def, mul_assoc] using hward
    calc ((2 * (N : ℝ))⁻¹ : ℂ) *
          ((dGS * resPowQ z a b p A + (A - z • 1)⁻¹ k b * dQS) +
            Complex.I * (dGSk * resPowQ z a b p A + (A - z • 1)⁻¹ k b * dQSk))
        = ((2 * (N : ℝ))⁻¹ : ℂ) *
            ((dGS * resPowQ z a b p A + Complex.I * (dGSk * resPowQ z a b p A)) +
            (A - z • 1)⁻¹ k b * (dQS + Complex.I * dQSk)) := by ring
      _ = ((2 * (N : ℝ))⁻¹ : ℂ) *
            ((-2 * (A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a b) * resPowQ z a b p A +
            (A - z • 1)⁻¹ k b * (dQS + Complex.I * dQSk)) := by rw [hfac]
      _ = -((N : ℂ)⁻¹ * (A - z • 1)⁻¹ k k * resMulQ z a b a p A) +
          ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b * (dQS + Complex.I * dQSk) := by
          simp only [resMulQ_def, hermPart_eq_self hA, Complex.ofReal_natCast]
          field_simp [hN0]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
  have hcancel : (∑ k ∈ Finset.univ.erase a,
        -((N : ℂ)⁻¹ * (A - z • 1)⁻¹ k k * resMulQ z a b a p A)) +
      normTrace A z * resMulQ z a b a p A =
      (N : ℂ)⁻¹ * (A - z • 1)⁻¹ a a * resMulQ z a b a p A := by
    rw [normTrace_def, Matrix.trace]
    change (∑ k ∈ Finset.univ.erase a, -((N : ℂ)⁻¹ * (A - z • 1)⁻¹ k k * resMulQ z a b a p A)) +
      (N : ℂ)⁻¹ * (∑ k : Fin N, (A - z • 1)⁻¹ k k) * resMulQ z a b a p A = _
    rw [← Finset.sum_erase_add Finset.univ (fun k ↦ (A - z • 1)⁻¹ k k) (Finset.mem_univ a),
      mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    simp only [Finset.sum_neg_distrib]; ring
  linear_combination hcancel

/-- Good-event pointwise bound for the cancelled `ℓ = 1` off-diagonal expression. -/
theorem entry_offDiag_cancel_good_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hCzt : ‖z + normTrace A z‖ ≤ Cz) (a b : Fin N) {p : ℕ} (hp : 1 ≤ p) :
    ‖((N : ℂ)⁻¹) * (A - z • 1)⁻¹ a a * resMulQ z a b a p A +
      ∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
        (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
      (1 + 4 * (2 * p : ℝ)) * (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
        (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
  set Ψ := entryMomScale N z.im M0 I0 Cz
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hMsq : M0 * (Real.sqrt N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hsNpos).mpr hM0_sq
  have hΨ_nn : 0 ≤ Ψ := entryMomScale_nonneg N (by linarith) (by linarith)
  have hΨ_m : (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) ≤ Ψ := by
    dsimp only [Ψ]; rw [entryMomScale_def, div_eq_mul_inv M0]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
  have hΨ_w : (Cz + M0) * M0 ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) ≤ Ψ := by
    dsimp only [Ψ]; rw [entryMomScale_def]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖(N : ℂ)⁻¹ * (A - z • 1)⁻¹ a a * resMulQ z a b a p A‖ ≤
      1 * (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    rw [resMulQ_def, hermPart_eq_self hA, norm_mul, norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast, norm_resPowQ, hermPart_eq_self hA]
    have hM2N : (N : ℝ)⁻¹ * M0 * M0 ≤ Ψ := by
      have h1 : (N : ℝ)⁻¹ * M0 * M0 = (M0 * (Real.sqrt N)⁻¹) * (M0 * (Real.sqrt N)⁻¹) := by
        have hinv : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
        rw [← hinv]; ring
      calc (N : ℝ)⁻¹ * M0 * M0 = (M0 * (Real.sqrt N)⁻¹) * (M0 * (Real.sqrt N)⁻¹) := h1
        _ ≤ 1 * (M0 * (Real.sqrt N)⁻¹) := mul_le_mul_of_nonneg_right hMsq (by positivity)
        _ ≤ (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) := by
            rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
        _ ≤ Ψ := hΨ_m
    have hy := pow_sub_mul_pow_le (u := ‖entryResidual A z a b‖) (a := Ψ)
      (k := 1) (m := 2 * p) (norm_nonneg _) hΨ_nn le_rfl (by omega) hδ0 hδ1
    calc (N : ℝ)⁻¹ * ‖(A - z • 1)⁻¹ a a‖ * (‖(A - z • 1)⁻¹ a b‖ *
          ‖entryResidual A z a b‖ ^ (2 * p - 1))
        ≤ (N : ℝ)⁻¹ * M0 * (M0 * ‖entryResidual A z a b‖ ^ (2 * p - 1)) := by
          gcongr
          · exact hG a a
          · exact hG a b
      _ = ((N : ℝ)⁻¹ * M0 * M0) * ‖entryResidual A z a b‖ ^ (2 * p - 1) := by ring
      _ ≤ Ψ * ‖entryResidual A z a b‖ ^ (2 * p - 1) := by gcongr
      _ = ‖entryResidual A z a b‖ ^ (2 * p - 1) * Ψ ^ 1 := by ring
      _ ≤ 1 * (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
          rw [one_mul]; exact hy
  have ht2 : ‖∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
        (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
      4 * (2 * p : ℝ) * (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    have hS := sum_norm_resolvent_mul_deriv_entryResidual_ward_le hA hN hz hNη
      (by linarith) hI0 (by linarith) hG hI hCzt a b
      (fun k ↦ Matrix.symmElementary a k) (fun _ _ ↦ Or.inl rfl)
    have hSk := sum_norm_resolvent_mul_deriv_entryResidual_ward_le hA hN hz hNη
      (by linarith) hI0 (by linarith) hG hI hCzt a b
      (fun k ↦ Matrix.skewHermitianElementary a k) (fun _ _ ↦ Or.inr rfl)
    have hsum_le : ‖∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
          (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
              (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
        (2 * (N : ℝ))⁻¹ * ((2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2)) *
          (∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
              ‖deriv (fun t : ℝ ↦ entryResidual (A + t • Matrix.symmElementary a k) z a b) 0‖ +
           ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
              ‖deriv (fun t : ℝ ↦
                entryResidual (A + t • Matrix.skewHermitianElementary a k) z a b) 0‖) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_natCast]
      have hdS := norm_deriv_resPowQ_le hA (Matrix.isHermitian_symmElementary a k) hz.ne' a b hp
      have hdSk := norm_deriv_resPowQ_le hA (Matrix.isHermitian_skewHermitianElementary a k)
        hz.ne' a b hp
      set dRS : ℝ :=
        ‖deriv (fun t : ℝ ↦ entryResidual (A + t • Matrix.symmElementary a k) z a b) 0‖
      set dRSk : ℝ :=
        ‖deriv (fun t : ℝ ↦ entryResidual (A + t • Matrix.skewHermitianElementary a k) z a b) 0‖
      set dQsum : ℝ :=
        ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0‖
      have hadd : dQsum ≤ (2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2) * (dRS + dRSk) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]; linarith
      calc (2 * (N : ℝ))⁻¹ * ‖(A - z • 1)⁻¹ k b‖ * dQsum
          ≤ (2 * (N : ℝ))⁻¹ * ‖(A - z • 1)⁻¹ k b‖ *
              ((2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2) * (dRS + dRSk)) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = (2 * (N : ℝ))⁻¹ * ((2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2)) *
              (‖(A - z • 1)⁻¹ k b‖ * dRS + ‖(A - z • 1)⁻¹ k b‖ * dRSk) := by ring
    have hΨ2 : (Cz + 1) * M0 * (I0 / ((N : ℝ) * z.im)) ≤ Ψ ^ 2 := by
      have hsqI : I0 / ((N : ℝ) * z.im) = Real.sqrt (I0 / ((N : ℝ) * z.im)) ^ 2 :=
        (Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)).symm
      have hCzM : (Cz + 1) * M0 ≤ ((Cz + M0) * M0 ^ 2) ^ 2 := by
        have h1 : Cz + 1 ≤ Cz + M0 := by linarith
        have h2 : Cz + M0 ≤ (Cz + M0) ^ 2 := by nlinarith
        have h3 : M0 ≤ M0 ^ 4 := by
          calc M0 = M0 ^ 1 := (pow_one M0).symm
            _ ≤ M0 ^ 4 := pow_le_pow_right₀ hM0 (by norm_num)
        have h4 : (Cz + M0) ^ 2 * M0 ^ 4 = ((Cz + M0) * M0 ^ 2) ^ 2 := by ring
        rw [← h4]; exact mul_le_mul (h1.trans h2) h3 (by linarith) (by positivity)
      calc (Cz + 1) * M0 * (I0 / ((N : ℝ) * z.im))
          ≤ ((Cz + M0) * M0 ^ 2) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) ^ 2 := by
            rw [← hsqI]; exact mul_le_mul_of_nonneg_right hCzM (div_nonneg hI0 (by positivity))
        _ = ((Cz + M0) * M0 ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ Ψ ^ 2 := pow_le_pow_left₀ (by positivity) hΨ_w 2
    have hy := pow_sub_mul_pow_le (u := ‖entryResidual A z a b‖) (a := Ψ)
      (k := 2) (m := 2 * p) (norm_nonneg _) hΨ_nn (by norm_num) (by omega) hδ0 hδ1
    refine hsum_le.trans ?_
    calc (2 * (N : ℝ))⁻¹ * ((2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2)) *
          (∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
              ‖deriv (fun t : ℝ ↦ entryResidual (A + t • Matrix.symmElementary a k) z a b) 0‖ +
           ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
              ‖deriv (fun t : ℝ ↦
                entryResidual (A + t • Matrix.skewHermitianElementary a k) z a b) 0‖)
        ≤ (2 * (N : ℝ))⁻¹ * ((2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2)) *
            (4 * (Cz + 1) * M0 * (N : ℝ) * (I0 / ((N : ℝ) * z.im)) +
             4 * (Cz + 1) * M0 * (N : ℝ) * (I0 / ((N : ℝ) * z.im))) :=
          mul_le_mul_of_nonneg_left (add_le_add hS hSk) (by positivity)
      _ = 4 * (2 * p : ℝ) * ((Cz + 1) * M0 * (I0 / ((N : ℝ) * z.im))) *
            ‖entryResidual A z a b‖ ^ (2 * p - 2) := by field_simp [hNpos.ne']; ring
      _ ≤ 4 * (2 * p : ℝ) * Ψ ^ 2 * ‖entryResidual A z a b‖ ^ (2 * p - 2) := by gcongr
      _ = 4 * (2 * p : ℝ) * (‖entryResidual A z a b‖ ^ (2 * p - 2) * Ψ ^ 2) := by ring
      _ ≤ 4 * (2 * p : ℝ) *
            (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

/-- Global (bad-event) pointwise bound for the cancelled `ℓ = 1` off-diagonal expression. -/
theorem entry_offDiag_cancel_bad_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) (a b : Fin N)
    {p : ℕ} (hp : 1 ≤ p) :
    let M_gl : ℝ := max 1 z.im⁻¹
    let Cz_gl : ℝ := ‖z‖ + M_gl
    ‖((N : ℂ)⁻¹) * (A - z • 1)⁻¹ a a * resMulQ z a b a p A +
      ∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
        (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
      (2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
  intro M_gl Cz_gl
  set BAD : ℝ := Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖(N : ℂ)⁻¹ * (A - z • 1)⁻¹ a a * resMulQ z a b a p A‖ ≤ 2 ^ (2 * p) * BAD := by
    rw [resMulQ_def, hermPart_eq_self hA, norm_mul, norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast, norm_resPowQ, hermPart_eq_self hA]
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    calc (N : ℝ)⁻¹ * ‖(A - z • 1)⁻¹ a a‖ * (‖(A - z • 1)⁻¹ a b‖ *
            ‖entryResidual A z a b‖ ^ (2 * p - 1))
        = (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ a b‖ *
            ‖entryResidual A z a b‖ ^ (2 * p - 1)) := by ring
      _ ≤ 1 * (2 ^ (2 * p) * BAD) :=
          mul_le_mul hinv (global_resMulQ_mul_diag_le hz hA a b hp) (by positivity) zero_le_one
      _ = 2 ^ (2 * p) * BAD := one_mul _
  have ht2 : ‖∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
        (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
      (2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (k : Fin N) (_hk : k ∈ Finset.univ.erase a) :
        ‖((2 * (N : ℝ))⁻¹ : ℂ) * (A - z • 1)⁻¹ k b *
          (deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
              (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
          (N : ℝ)⁻¹ * ((2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD) := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_natCast]
      have h1 := global_resPowQ_deriv_mul_le hN hz hNη hA (a := a) (b := b) (k := k) (Or.inl rfl) hp
      have h2 := global_resPowQ_deriv_mul_le hN hz hNη hA (a := a) (b := b) (k := k) (Or.inr rfl) hp
      set dQS : ℝ := ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0‖
      set dQSk : ℝ :=
        ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.skewHermitianElementary a k)) 0‖
      set dQsum : ℝ :=
        ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ resPowQ z a b p
            (A + t • Matrix.skewHermitianElementary a k)) 0‖
      have hadd : dQsum ≤ dQS + dQSk := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_I, one_mul]
      calc (2 * (N : ℝ))⁻¹ * ‖(A - z • 1)⁻¹ k b‖ * dQsum
          ≤ (2 * (N : ℝ))⁻¹ * (‖(A - z • 1)⁻¹ k b‖ * dQS + ‖(A - z • 1)⁻¹ k b‖ * dQSk) := by
            rw [mul_assoc, ← mul_add]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd (norm_nonneg _))
              (by positivity)
        _ ≤ (2 * (N : ℝ))⁻¹ * ((2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD +
              (2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
        _ = (N : ℝ)⁻¹ * ((2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD) := by field_simp [hNpos.ne']; ring
    have hcard : ((Finset.univ.erase a).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have hBAD_nn : 0 ≤ BAD := by dsimp only [BAD, Cz_gl, M_gl]; positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.erase a).card : ℝ) * ((N : ℝ)⁻¹ * ((2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD))
        ≤ (N : ℝ) * ((N : ℝ)⁻¹ * ((2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD)) := by gcongr
      _ = (2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD := by field_simp [hNpos.ne']
  linarith

/-- Good-event pointwise bound for the `ℓ = 1` diagonal derivative of `resMulQ`. -/
theorem entry_diag_deriv_good_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (_hI0 : 0 ≤ I0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hCzt : ‖z + normTrace A z‖ ≤ Cz)
    (a b : Fin N) {p : ℕ} (hp : 1 ≤ p) :
    ‖deriv (fun t : ℝ ↦ resMulQ z a b a p (A + t • Matrix.symmElementary a a)) 0‖ ≤
      (N : ℝ) * (1 + 4 * (2 * p : ℝ)) * (δ * ‖entryResidual A z a b‖ ^ (2 * p) +
        (δ⁻¹ * entryMomScale N z.im M0 I0 Cz) ^ (2 * p)) := by
  set Ψ := entryMomScale N z.im M0 I0 Cz
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hMsq : M0 * (Real.sqrt N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hsNpos).mpr hM0_sq
  have hΨ_nn : 0 ≤ Ψ := entryMomScale_nonneg N (by linarith) (by linarith)
  have hΨ_m : (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) ≤ Ψ := by
    dsimp only [Ψ]; rw [entryMomScale_def, div_eq_mul_inv M0]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (by positivity)
  have hB : Matrix.symmElementary a a = Matrix.symmElementary a a ∨
      Matrix.symmElementary a a = Matrix.skewHermitianElementary a a := Or.inl rfl
  rw [deriv_resMulQ_eq hA (Matrix.isHermitian_symmElementary a a) hz.ne' a b a p]
  have hdG : deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary a a - z • 1)⁻¹ a b) 0 =
      -((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a b) := by
    simpa [Matrix.perturbedResolvent_def] using
      deriv_perturbedResolvent_symmElementary_self hA hz.ne' a a b
  rw [hdG]
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖-((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a b) * resPowQ z a b p A‖ ≤
      (N : ℝ) * (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    rw [norm_mul, norm_neg, norm_mul, norm_resPowQ, hermPart_eq_self hA]
    have hM2N : M0 ^ 2 ≤ (N : ℝ) * Ψ := by
      have h1 : M0 ^ 2 / (N : ℝ) ≤ Ψ := by
        have hinv : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
        have heq : M0 ^ 2 / (N : ℝ) = (M0 * (Real.sqrt N)⁻¹) * (M0 * (Real.sqrt N)⁻¹) := by
          rw [div_eq_mul_inv, ← hinv]; ring
        rw [heq]
        calc (M0 * (Real.sqrt N)⁻¹) * (M0 * (Real.sqrt N)⁻¹)
            ≤ 1 * (M0 * (Real.sqrt N)⁻¹) := mul_le_mul_of_nonneg_right hMsq (by positivity)
          _ ≤ (Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹) := by
              rw [one_mul]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
          _ ≤ Ψ := hΨ_m
      have h1' := (div_le_iff₀ hNpos).mp h1
      linarith
    have hy := pow_sub_mul_pow_le (u := ‖entryResidual A z a b‖) (a := Ψ)
      (k := 1) (m := 2 * p) (norm_nonneg _) hΨ_nn le_rfl (by omega) hδ0 hδ1
    calc ‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ a b‖ * ‖entryResidual A z a b‖ ^ (2 * p - 1)
        ≤ M0 * M0 * ‖entryResidual A z a b‖ ^ (2 * p - 1) := by
          gcongr
          · exact hG a a
          · exact hG a b
      _ = M0 ^ 2 * ‖entryResidual A z a b‖ ^ (2 * p - 1) := by ring
      _ ≤ ((N : ℝ) * Ψ) * ‖entryResidual A z a b‖ ^ (2 * p - 1) := by gcongr
      _ = (N : ℝ) * (‖entryResidual A z a b‖ ^ (2 * p - 1) * Ψ ^ 1) := by ring
      _ ≤ (N : ℝ) * (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hy hNpos.le
  have ht2 : ‖(A - z • 1)⁻¹ a b *
        deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a a)) 0‖ ≤
      (N : ℝ) * (4 * (2 * p : ℝ)) *
        (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    rw [norm_mul]
    have hdQ := norm_deriv_resPowQ_le hA (Matrix.isHermitian_symmElementary a a) hz.ne' a b hp
    have hdR := norm_iteratedDeriv_entryResidual_succ_le hA
      (Matrix.isHermitian_symmElementary a a) hz hNη hM0 hCz
      (fun _ _ hu hv ↦ elem_supp hB hu hv) (elem_norm_apply_le_one hB a a)
      (elem_norm_apply_le_one hB a a) 0 0 (by simpa using hG) (by simpa using hCzt) a b
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, zero_add] at hdR
    have hM3 : (Cz + M0) * M0 ^ 3 ≤ (N : ℝ) * Ψ ^ 2 := by
      have h1 : (Cz + M0) * M0 ^ 3 / (N : ℝ) ≤ Ψ ^ 2 := by
        have hinv : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hNpos.le]
        have heq : (Cz + M0) * M0 ^ 3 / (N : ℝ) =
            (Cz + M0) * M0 * (M0 * (Real.sqrt N)⁻¹) ^ 2 := by
          rw [mul_pow, hinv, div_eq_mul_inv]; ring
        have hle : (Cz + M0) * M0 ≤ ((Cz + M0) * M0 ^ 2) ^ 2 := by
          have h2 : Cz + M0 ≤ (Cz + M0) ^ 2 := by nlinarith
          have h3 : M0 ≤ M0 ^ 4 := by
            calc M0 = M0 ^ 1 := (pow_one M0).symm
              _ ≤ M0 ^ 4 := pow_le_pow_right₀ hM0 (by norm_num)
          have h4 : (Cz + M0) ^ 2 * M0 ^ 4 = ((Cz + M0) * M0 ^ 2) ^ 2 := by ring
          rw [← h4]; exact mul_le_mul h2 h3 (by linarith) (by positivity)
        calc (Cz + M0) * M0 ^ 3 / (N : ℝ)
            = (Cz + M0) * M0 * (M0 * (Real.sqrt N)⁻¹) ^ 2 := heq
          _ ≤ ((Cz + M0) * M0 ^ 2) ^ 2 * (M0 * (Real.sqrt N)⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = ((Cz + M0) * M0 ^ 2 * (M0 * (Real.sqrt N)⁻¹)) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ Ψ ^ 2 := pow_le_pow_left₀ (by positivity) hΨ_m 2
      have h1' := (div_le_iff₀ hNpos).mp h1
      linarith
    have hy := pow_sub_mul_pow_le (u := ‖entryResidual A z a b‖) (a := Ψ)
      (k := 2) (m := 2 * p) (norm_nonneg _) hΨ_nn (by norm_num) (by omega) hδ0 hδ1
    set dQ : ℝ := ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a a)) 0‖
    calc ‖(A - z • 1)⁻¹ a b‖ * dQ
        ≤ M0 * ((2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2) * (4 * (Cz + M0) * M0 ^ 2)) :=
          mul_le_mul (hG a b) (hdQ.trans (mul_le_mul_of_nonneg_left hdR (by positivity)))
            (norm_nonneg _) (by linarith)
      _ = 4 * (2 * p : ℝ) * ((Cz + M0) * M0 ^ 3) * ‖entryResidual A z a b‖ ^ (2 * p - 2) := by ring
      _ ≤ 4 * (2 * p : ℝ) * ((N : ℝ) * Ψ ^ 2) * ‖entryResidual A z a b‖ ^ (2 * p - 2) := by gcongr
      _ = (N : ℝ) * (4 * (2 * p : ℝ)) * (‖entryResidual A z a b‖ ^ (2 * p - 2) * Ψ ^ 2) := by ring
      _ ≤ (N : ℝ) * (4 * (2 * p : ℝ)) *
            (δ * ‖entryResidual A z a b‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

/-- Global (bad-event) pointwise bound for the `ℓ = 1` diagonal derivative of `resMulQ`. -/
theorem entry_diag_deriv_bad_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) (a b : Fin N)
    {p : ℕ} (hp : 1 ≤ p) :
    let M_gl : ℝ := max 1 z.im⁻¹
    let Cz_gl : ℝ := ‖z‖ + M_gl
    ‖deriv (fun t : ℝ ↦ resMulQ z a b a p (A + t • Matrix.symmElementary a a)) 0‖ ≤
      (N : ℝ) * ((2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) *
        (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4))) := by
  intro M_gl Cz_gl
  set BAD : ℝ := Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [deriv_resMulQ_eq hA (Matrix.isHermitian_symmElementary a a) hz.ne' a b a p]
  have hdG : deriv (fun t : ℝ ↦ (A + t • Matrix.symmElementary a a - z • 1)⁻¹ a b) 0 =
      -((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a b) := by
    simpa [Matrix.perturbedResolvent_def] using
      deriv_perturbedResolvent_symmElementary_self hA hz.ne' a a b
  rw [hdG]
  refine (norm_add_le _ _).trans ?_
  have ht1 : ‖-((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a b) * resPowQ z a b p A‖ ≤
      2 ^ (2 * p) * BAD := by
    rw [norm_mul, norm_neg, norm_mul, norm_resPowQ, hermPart_eq_self hA]
    exact global_resMulQ_mul_diag_le hz hA a b hp
  have ht2 : ‖(A - z • 1)⁻¹ a b *
        deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • Matrix.symmElementary a a)) 0‖ ≤
      (2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD := by
    rw [norm_mul]
    exact global_resPowQ_deriv_mul_le hN hz hNη hA (a := a) (b := b) (k := a) (Or.inl rfl) hp
  have hBAD_nn : 0 ≤ BAD := by dsimp only [BAD, Cz_gl, M_gl]; positivity
  calc _ ≤ 2 ^ (2 * p) * BAD + (2 * p : ℝ) * 2 ^ (4 * p + 1) * BAD := add_le_add ht1 ht2
    _ ≤ (N : ℝ) * ((2 ^ (2 * p) + (2 * p : ℝ) * 2 ^ (4 * p + 1)) * BAD) :=
        (le_mul_of_one_le_left (by positivity) h1N).trans_eq (by ring)

end EntryGoodBounds

end ProbabilityTheory
