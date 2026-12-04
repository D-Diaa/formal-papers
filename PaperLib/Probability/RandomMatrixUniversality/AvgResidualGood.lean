module

public import PaperLib.Probability.RandomMatrixUniversality.AvgResidualBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm

/-!
# Good-Event and Global Bounds for Averaged Semicircle Moments

Under standard Lean axioms, good-event absorption bounds (`ℓ = 1`, `ℓ = 2`, `ℓ ≥ 3`, diagonal and
off-diagonal),
`ℓ = 1` cancellation identities, and global bad-event majorants for the averaged semicircle
residual test function `avgMulQ`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexARG (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 3: Higher-Order and `ℓ = 2` Good-Event Absorption Bounds -/
section AvgGoodEvent

variable {N : ℕ}

/-- Per-`σ` good-event bound for higher derivatives of `avgMulQ` along `S_{ak}` or `Sk_{ak}`. -/
private lemma norm_prod_iteratedDeriv_avgFactor_sigma_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 B0 : ℝ} (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0)
    (hB0t : ‖2 * normTrace A z + z‖ ≤ B0) {a k : Fin N}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p ℓ : ℕ} (hp : 1 ≤ p) (σ : Fin ℓ → Fin (2 * p)) :
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin ℓ ↦ σ u = i).card
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    let j := ((Finset.univ.erase i0).filter fun i ↦ 0 < c i).card
    let a_s := (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
    ∏ i : Fin (2 * p),
        ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) 0‖ ≤
      (ℓ.factorial : ℝ) * 8 ^ ℓ * M0 ^ (ℓ + 1) * a_s ^ j *
        ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by
  intro c i0 j a_s
  have ⟨hBh, hsupp, hB1, hB2⟩ := elem_rankTwo_props hB
  have hh (t : ℝ) : hermPart (A + t • B) = A + t • B :=
    hermPart_eq_self (hA.add (hBh.smul (by simp [IsSelfAdjoint])))
  have hsum_c : ∑ i : Fin (2 * p), c i = ℓ := by
    have := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin (2 * p)))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [c] using this.symm
  set act := (Finset.univ.erase i0).filter fun i ↦ 0 < c i
  set inact := (Finset.univ.erase i0).filter fun i ↦ ¬(0 < c i)
  have hj_eq : j = act.card := rfl
  have hact_sum : c i0 + ∑ i ∈ act, c i = ℓ := by
    rw [← hsum_c, ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i0)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
    have h0 : ∑ i ∈ inact, c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2; omega
    rw [h0, add_zero]
  have hinact_card : inact.card = 2 * p - (j + 1) := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i0)
      (p := fun i ↦ 0 < c i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at htot
    change j + inact.card = 2 * p - 1 at htot; omega
  have hj_le : j ≤ ℓ := by
    have h1 : j = ∑ _i ∈ act, 1 := by rw [hj_eq]; simp
    have h2 : ∑ _i ∈ act, 1 ≤ ∑ i ∈ act, c i :=
      Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    omega
  have h0_bd : ‖iteratedDeriv (c i0) (fun t : ℝ ↦ avgFactor z a k p i0 (A + t • B)) 0‖ ≤
      ((c i0).factorial : ℝ) * 2 ^ (c i0) * M0 ^ (c i0 + 1) := by
    simp only [avgFactor_def, hh, i0, ↓reduceIte]
    exact norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA hBh hz.ne' (by linarith)
      hsupp hB1 hB2 (c i0) 0 (by simpa using hG) k a
  have hact_bd (i : Fin (2 * p)) (hi : i ∈ act) :
      ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) 0‖ ≤
        2 * ((c i).factorial : ℝ) * 4 ^ (c i) * a_s * M0 ^ (c i) := by
    have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1 (Fin.ext h)
    have hpos : 0 < c i := (Finset.mem_filter.mp hi).2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
    have hR : ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgResidual (A + t • B) z) 0‖ ≤
        2 * ((c i).factorial : ℝ) * 4 ^ (c i) * a_s * M0 ^ (c i) := by
      rw [hm]
      exact (norm_iteratedDeriv_avgResidual_succ_le hA hBh hz hNη hM0 hB0 hsupp hB1 hB2 m 0
        (by simpa using hG) (by simpa using hB0t)).trans_eq (by dsimp only [a_s]; ring)
    simp only [avgFactor_def, hh, hne, ↓reduceIte]
    split_ifs
    · exact hR
    · rw [iteratedDeriv_star ((contDiff_avgResidual hA hBh hz.ne').of_le
        (by norm_cast; exact le_top)), norm_star]
      exact hR
  have hinact_bd (i : Fin (2 * p)) (hi : i ∈ inact) :
      ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) 0‖ =
        ‖avgResidual A z‖ := by
    have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1 (Fin.ext h)
    have h0 : c i = 0 := by have := (Finset.mem_filter.mp hi).2; omega
    rw [h0, iteratedDeriv_zero]
    simp only [avgFactor_def, zero_smul, add_zero, hermPart_eq_self hA, hne, ↓reduceIte]
    split_ifs <;> simp
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
  have hact_prod : ∏ i ∈ act,
      ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) 0‖ ≤
      2 ^ j * (∏ i ∈ act, ((c i).factorial : ℝ)) * 4 ^ (∑ i ∈ act, c i) * a_s ^ j *
        M0 ^ (∑ i ∈ act, c i) := by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hact_bd).trans_eq ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hj_eq]
  have hinact_prod : ∏ i ∈ inact,
      ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) 0‖ =
      ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by
    rw [Finset.prod_congr rfl hinact_bd, Finset.prod_const, hinact_card]
  have hfac : ((c i0).factorial : ℝ) * (∏ i ∈ act, ((c i).factorial : ℝ)) ≤ (ℓ.factorial : ℝ) := by
    have h1 : (c i0).factorial * (∏ i ∈ act, (c i).factorial) ≤
        (c i0 + ∑ i ∈ act, c i).factorial :=
      (Nat.mul_le_mul_left _ (prod_factorial_le_factorial_sum act c)).trans
        (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))
    rw [hact_sum] at h1; exact_mod_cast h1
  have h8p : (2 : ℝ) ^ (c i0) * 2 ^ j * 4 ^ (∑ i ∈ act, c i) ≤ 8 ^ ℓ := by
    have h4c : (2 : ℝ) ^ (c i0) ≤ 4 ^ (c i0) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hj_le
    calc (2 : ℝ) ^ (c i0) * 2 ^ j * 4 ^ (∑ i ∈ act, c i)
        ≤ 4 ^ (c i0) * 2 ^ ℓ * 4 ^ (∑ i ∈ act, c i) := by gcongr
      _ = 2 ^ ℓ * (4 ^ (c i0) * 4 ^ (∑ i ∈ act, c i)) := by ring
      _ = 2 ^ ℓ * 4 ^ ℓ := by rw [← pow_add, hact_sum]
      _ = 8 ^ ℓ := by rw [← mul_pow]; norm_num
  have hMp : M0 ^ (c i0 + 1) * M0 ^ (∑ i ∈ act, c i) = M0 ^ (ℓ + 1) := by
    rw [← pow_add]; congr 1; omega
  have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
    (by positivity)
  rw [hinact_prod]
  calc _ ≤ (((c i0).factorial : ℝ) * 2 ^ (c i0) * M0 ^ (c i0 + 1)) *
          ((2 ^ j * (∏ i ∈ act, ((c i).factorial : ℝ)) * 4 ^ (∑ i ∈ act, c i) * a_s ^ j *
            M0 ^ (∑ i ∈ act, c i)) * ‖avgResidual A z‖ ^ (2 * p - (j + 1))) := by gcongr
    _ = (((c i0).factorial : ℝ) * (∏ i ∈ act, ((c i).factorial : ℝ))) *
          ((2 : ℝ) ^ (c i0) * 2 ^ j * 4 ^ (∑ i ∈ act, c i)) *
          (M0 ^ (c i0 + 1) * M0 ^ (∑ i ∈ act, c i)) * a_s ^ j *
          ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by ring
    _ ≤ (ℓ.factorial : ℝ) * 8 ^ ℓ * M0 ^ (ℓ + 1) * a_s ^ j *
          ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by rw [hMp]; gcongr

/-- Unified pointwise good-event absorption bound for `‖∂^ℓ avgMulQ‖ * (√N)⁻¹^m` (`2 ≤ m`,
`ℓ ≤ m + 1`, `m ≤ ℓ + 1`), covering both `ℓ ≥ 2` diagonal (`m = ℓ + 1`) and `ℓ ≥ 3`
off-diagonal (`m = ℓ - 1`). -/
lemma good_pointwise_higher_le {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) {M0 B0 I0 Cz δ : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hB0t : ‖2 * normTrace A z + z‖ ≤ B0)
    {a k : Fin N} (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p ℓ m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m) (hℓm : ℓ ≤ m + 1) (hmℓ : m ≤ ℓ + 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (A + t • B)) 0‖ * (Real.sqrt N)⁻¹ ^ m ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ *
        (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) := by
  have ⟨hBh, _⟩ := elem_rankTwo_props hB
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  have hprod : (fun t : ℝ ↦ avgMulQ z a k p (A + t • B)) =
      fun t ↦ ∏ i : Fin (2 * p), avgFactor z a k p i (A + t • B) :=
    funext fun t ↦ avgMulQ_eq_prod hp _
  have hcd (i : Fin (2 * p)) :
      ContDiff ℝ (ℓ : ℕ∞) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) := by
    simpa only [hermPart_eq_self hA] using
      (contDiff_avgFactor hBh hz.ne' a k p i A).of_le (by norm_cast; exact le_top)
  rw [hprod, iteratedDeriv_finset_prod ℓ hcd 0]
  have hterm (σ : Fin ℓ → Fin (2 * p)) :
      ‖∏ i : Fin (2 * p), iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun t : ℝ ↦ avgFactor z a k p i (A + t • B)) 0‖ * (Real.sqrt N)⁻¹ ^ m ≤
        (ℓ.factorial : ℝ) * 8 ^ ℓ * (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin ℓ ↦ σ u = i).card
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    set j := ((Finset.univ.erase i0).filter fun i ↦ 0 < c i).card
    set a_s := (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
    have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
      (by positivity)
    have hj_le2p : j + 1 ≤ 2 * p := by
      have h1 : j ≤ (Finset.univ.erase i0).card := Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hj_leℓ : j ≤ ℓ := by
      have hsum_c : ∑ i : Fin (2 * p), c i = ℓ := by
        have := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ)
          (t := (Finset.univ : Finset (Fin (2 * p)))) (fun _ _ ↦ Finset.mem_univ _)
        simpa [c] using this.symm
      have h1 : j ≤ ∑ i ∈ (Finset.univ.erase i0).filter fun i ↦ 0 < c i, c i := by
        rw [show j = ∑ _i ∈ (Finset.univ.erase i0).filter fun i ↦ 0 < c i, 1 by simp [j]]
        exact Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
        (fun _ _ _ ↦ Nat.zero_le _)).trans_eq hsum_c)
    have hsig := norm_prod_iteratedDeriv_avgFactor_sigma_le (a := a) (k := k) (B := B)
      hA hz hNη hM0 hB0 hG hB0t hB hp σ
    have hsc := scale_b_pow_a_pow_le hN hz hM0 hB0 (I0 := I0) hCz hM0_sq ha_le (m := m) (j := j)
      hm (by omega)
    have hba : M0 ^ (ℓ + 1) * a_s ^ j * (Real.sqrt N)⁻¹ ^ m ≤ Ψ ^ (j + 1) := by
      have hexp : ℓ + 1 = (ℓ + 1 - m) + m := by omega
      have hrew : M0 ^ (ℓ + 1) * a_s ^ j * (Real.sqrt N)⁻¹ ^ m =
          M0 ^ (ℓ + 1 - m) * (M0 / Real.sqrt N) ^ m * a_s ^ j := by
        rw [div_eq_mul_inv, mul_pow]
        conv_lhs => rw [hexp, pow_add]
        ring
      rw [hrew]
      have hM_up : M0 ^ (ℓ + 1 - m) ≤ M0 ^ 2 := pow_le_pow_right₀ hM0 (by omega)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM_up (by positivity)) (by positivity)).trans hsc
    have hy := pow_sub_mul_pow_le (u := ‖avgResidual A z‖) (a := Ψ) (k := j + 1) (m := 2 * p)
      (norm_nonneg _) hΨ_nn (by omega) hj_le2p hδ0 hδ1
    rw [norm_prod]
    calc (∏ i, _) * (Real.sqrt N)⁻¹ ^ m
        ≤ ((ℓ.factorial : ℝ) * 8 ^ ℓ * M0 ^ (ℓ + 1) * a_s ^ j *
            ‖avgResidual A z‖ ^ (2 * p - (j + 1))) * (Real.sqrt N)⁻¹ ^ m := by gcongr
      _ = (ℓ.factorial : ℝ) * 8 ^ ℓ * (‖avgResidual A z‖ ^ (2 * p - (j + 1)) *
            (M0 ^ (ℓ + 1) * a_s ^ j * (Real.sqrt N)⁻¹ ^ m)) := by ring
      _ ≤ (ℓ.factorial : ℝ) * 8 ^ ℓ * (‖avgResidual A z‖ ^ (2 * p - (j + 1)) * Ψ ^ (j + 1)) := by
          gcongr
      _ ≤ (ℓ.factorial : ℝ) * 8 ^ ℓ * (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
          gcongr
  calc ‖∑ σ : Fin ℓ → Fin (2 * p), _‖ * (Real.sqrt N)⁻¹ ^ m
      ≤ (∑ σ : Fin ℓ → Fin (2 * p), ‖_‖) * (Real.sqrt N)⁻¹ ^ m :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ σ : Fin ℓ → Fin (2 * p), ‖_‖ * (Real.sqrt N)⁻¹ ^ m := Finset.sum_mul _ _ _
    _ ≤ ∑ _σ : Fin ℓ → Fin (2 * p), (ℓ.factorial : ℝ) * 8 ^ ℓ *
          (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ *
          (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

private lemma inv_N_mul_inv_sqrtN_cube_mul_sq {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * (N : ℝ) ^ 2 = (Real.sqrt N)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2 : (Real.sqrt N)⁻¹ ^ 2 * (N : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
  calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * (N : ℝ) ^ 2
      = ((N : ℝ)⁻¹ * (N : ℝ)) * (((Real.sqrt N)⁻¹ ^ 2 * (N : ℝ)) * (Real.sqrt N)⁻¹) := by ring
    _ = 1 * (1 * (Real.sqrt N)⁻¹) := by rw [inv_mul_cancel₀ hNpos.ne', h2]
    _ = (Real.sqrt N)⁻¹ := by ring

private lemma sum_erase_norm_resolvent_ka_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ} (hI0 : 0 ≤ I0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) :
    ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k a‖ ≤
      (N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k a‖ ≤
      ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ :=
    Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ norm_nonneg _
  rw [Finset.sum_comm] at h1; exact h1.trans (sum_sum_norm_resolvent_le hA hN hz hI0 hI)

private lemma avgMomScale_sq_ge_j1 {N : ℕ} {η M0 B0 I0 Cz : ℝ} (hη : 0 < η) (hM0 : 1 ≤ M0)
    (hB0 : 0 ≤ B0) (hCz : 0 ≤ Cz) :
    let a_s := (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)
    M0 ^ 2 * (a_s * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) ≤
      avgMomScale N η M0 B0 I0 Cz ^ 2 := by
  intro a_s
  have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
    (by positivity)
  have ⟨_, _, _, hΨ4, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0)
    (Cz := Cz) hη (by linarith) hCz
  have hsq : (M0 ^ 2 * Real.sqrt (a_s * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η))))) ^
      2 = M0 ^ 4 * (a_s * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  calc M0 ^ 2 * (a_s * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η))))
      ≤ M0 ^ 4 * (a_s * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM0 (by norm_num)) (by positivity)
    _ = _ := hsq.symm
    _ ≤ avgMomScale N η M0 B0 I0 Cz ^ 2 := pow_le_pow_left₀ (by positivity) hΨ4 2

private lemma good_offDiag_l2_j0 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {M0 B0 I0 Cz : ℝ} (hM0 : 1 ≤ M0) (hI0 : 0 ≤ I0)
    (hCz : 0 ≤ Cz) (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ a k, a ≠ k →
      B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv 2 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ ≤
      128 * avgMomScale N z.im M0 B0 I0 Cz := by
  have ⟨_, _, hΨ3, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0)
    (Cz := Cz) hz (by linarith) hCz
  have hGka := sum_erase_norm_resolvent_ka_le hA hN hz hI0 hI
  have hGak : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ a k‖ ≤
      (N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (sum_sum_norm_resolvent_le hA hN hz hI0 hI)
  have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖iteratedDeriv 2 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ ≤
      12 * M0 ^ 2 * (N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
    have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv 2 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ ≤
        4 * M0 ^ 2 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          (2 * ‖(A - z • 1)⁻¹ k a‖ + ‖(A - z • 1)⁻¹ a k‖) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦
        (norm_iteratedDeriv_two_resolvent_apply_ward_le hA hz.ne' (Finset.ne_of_mem_erase hk).symm
          (hB a k (Finset.ne_of_mem_erase hk).symm) (by linarith) hG a).trans_eq (by ring)
    have h2 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        (2 * ‖(A - z • 1)⁻¹ k a‖ + ‖(A - z • 1)⁻¹ a k‖) ≤
        3 * ((N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _
      ≤ (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 *
          (12 * M0 ^ 2 * (N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 12 * (M0 ^ 2 * ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * (N : ℝ) ^ 2 *
          Real.sqrt (I0 / ((N : ℝ) * z.im)))) := by ring
    _ ≤ 128 * avgMomScale N z.im M0 B0 I0 Cz := by
        rw [inv_N_mul_inv_sqrtN_cube_mul_sq hN]
        exact mul_le_mul (by norm_num) hΨ3 (by positivity) (by norm_num)

private lemma good_offDiag_l2_j1_c0 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) {M0 B0 I0 Cz : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) (hB0t : ‖2 * normTrace A z + z‖ ≤ B0)
    (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ a k, a ≠ k →
      B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖(A - z • 1)⁻¹ k a‖ * ‖iteratedDeriv 2 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
      128 * avgMomScale N z.im M0 B0 I0 Cz ^ 2 := by
  set a_s := (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
  have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
    (by positivity)
  have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖(A - z • 1)⁻¹ k a‖ * ‖iteratedDeriv 2 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
      64 * a_s * M0 ^ 2 * ((N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im))) := by
    have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖(A - z • 1)⁻¹ k a‖ * ‖iteratedDeriv 2 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
        64 * a_s * M0 ^ 2 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k a‖ := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
      have ⟨hBh, hsupp, hB1, hB2⟩ := elem_rankTwo_props (hB a k (Finset.ne_of_mem_erase hk).symm)
      have hdR : ‖iteratedDeriv 2 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
          64 * a_s * M0 ^ 2 :=
        (norm_iteratedDeriv_avgResidual_succ_le hA hBh hz hNη hM0 hB0 hsupp hB1 hB2 1 0
          (by simpa using hG) (by simpa using hB0t)).trans_eq
            (by dsimp only [a_s]; norm_num [Nat.factorial]; ring)
      exact (mul_le_mul_of_nonneg_left hdR (norm_nonneg _)).trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_erase_norm_resolvent_ka_le hA hN hz hI0 hI)
      (by positivity))
  calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _
      ≤ (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 *
          (64 * a_s * M0 ^ 2 * ((N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 64 * (M0 ^ 2 * (a_s * ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * (N : ℝ) ^ 2 *
          Real.sqrt (I0 / ((N : ℝ) * z.im))))) := by ring
    _ ≤ 128 * avgMomScale N z.im M0 B0 I0 Cz ^ 2 := by
        rw [inv_N_mul_inv_sqrtN_cube_mul_sq hN]
        exact mul_le_mul (by norm_num) (avgMomScale_sq_ge_j1 hz hM0 hB0 hCz)
          (by positivity) (by norm_num)

private lemma good_offDiag_l2_j1_c1 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {M0 B0 I0 Cz : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) (hB0t : ‖2 * normTrace A z + z‖ ≤ B0)
    (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ a k, a ≠ k →
      B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv 1 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ *
          ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
      128 * avgMomScale N z.im M0 B0 I0 Cz ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set a_s := (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
  have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
    (by positivity)
  have hG2sum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ + ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) ≤
      2 * ((N : ℝ) ^ 2 / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
    have hsub1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ ≤
        ((N : ℝ) ^ 2 / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
      have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ ≤
          ∑ a : Fin N, ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ norm_nonneg _
      rw [Finset.sum_comm] at h1; exact h1.trans (sum_sum_norm_G2_le hA hN hz hI0 hI)
    have hsub2 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ≤
        ((N : ℝ) ^ 2 / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im)) :=
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ ↦ norm_nonneg _).trans (sum_sum_norm_G2_le hA hN hz hI0 hI)
    simp_rw [Finset.sum_add_distrib]; linarith
  have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖iteratedDeriv 1 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ *
        ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
      2 * M0 ^ 2 * B0 * (N : ℝ)⁻¹ *
        (2 * ((N : ℝ) ^ 2 / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im))) := by
    have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv 1 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ *
          ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤
        2 * M0 ^ 2 * B0 * (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ + ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
      have hak : a ≠ k := (Finset.ne_of_mem_erase hk).symm
      have ⟨hBh, hsupp, hB1, hB2⟩ := elem_rankTwo_props (hB a k hak)
      have hdG : ‖iteratedDeriv 1 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ ≤ 2 * M0 ^ 2 :=
        (norm_iteratedDeriv_resolvent_apply_le_of_entry_bound (M := M0) hA hBh hz.ne'
          (by linarith) hsupp hB1 hB2 1 0 (by simpa using hG) k a).trans_eq (by simp)
      have hdR := norm_deriv_avgResidual_ward_le hA hz.ne' hak (hB a k hak) hB0 hB0t
      rw [iteratedDeriv_one (f := fun t : ℝ ↦ avgResidual (A + t • B a k) z)]
      exact (mul_le_mul hdG hdR (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_left hG2sum (by positivity))
  have hB0_le_a : B0 / ((N : ℝ) * z.im) ≤ a_s :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _
      ≤ (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * (2 * M0 ^ 2 * B0 * (N : ℝ)⁻¹ *
          (2 * ((N : ℝ) ^ 2 / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * (M0 ^ 2 * ((B0 / ((N : ℝ) * z.im)) *
          ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * (N : ℝ) ^ 2 *
            Real.sqrt (I0 / ((N : ℝ) * z.im))))) := by field_simp [hNpos.ne', hz.ne']; ring
    _ = 4 * (M0 ^ 2 * ((B0 / ((N : ℝ) * z.im)) *
          ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * z.im))))) := by
        rw [inv_N_mul_inv_sqrtN_cube_mul_sq hN]
    _ ≤ 4 * (M0 ^ 2 * (a_s * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * z.im))))) := by gcongr
    _ ≤ 128 * avgMomScale N z.im M0 B0 I0 Cz ^ 2 :=
        mul_le_mul (by norm_num) (avgMomScale_sq_ge_j1 hz hM0 hB0 hCz) (by positivity) (by norm_num)

private lemma good_offDiag_l2_j2 {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) {M0 B0 I0 Cz : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz)
    (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hB0t : ‖2 * normTrace A z + z‖ ≤ B0)
    (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ a k, a ≠ k →
      B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖(A - z • 1)⁻¹ k a‖ *
          (‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ *
            ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖) ≤
      128 * avgMomScale N z.im M0 B0 I0 Cz ^ 3 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  set a_s := (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) hCz
  have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
    (by positivity)
  have ⟨hΨ1, _, _, _, hΨ5, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0)
    (Cz := Cz) hz (by linarith) hCz
  have hM2 : (1 : ℝ) ≤ M0 ^ 2 := one_le_pow₀ hM0
  have hGG2 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k a‖ *
      (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ + ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) ≤
      2 * (N : ℝ) * I0 / z.im ^ 2 :=
    (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ by positivity).trans (sum_sum_norm_resolvent_mul_G2_le hA hz hI0 hI)
  have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖(A - z • 1)⁻¹ k a‖ *
        (‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ *
          ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖) ≤
      8 * a_s * M0 * B0 * (N : ℝ)⁻¹ * (2 * (N : ℝ) * I0 / z.im ^ 2) := by
    have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖(A - z • 1)⁻¹ k a‖ *
          (‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ *
            ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖) ≤
        8 * a_s * M0 * B0 * (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ‖(A - z • 1)⁻¹ k a‖ *
            (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ + ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
      have hak : a ≠ k := (Finset.ne_of_mem_erase hk).symm
      have ⟨hBh, hsupp, hB1, hB2⟩ := elem_rankTwo_props (hB a k hak)
      have hdR1 := norm_deriv_avgResidual_ward_le hA hz.ne' hak (hB a k hak) hB0 hB0t
      have hdR2 : ‖deriv (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ ≤ 8 * a_s * M0 := by
        rw [← iteratedDeriv_one]
        exact (norm_iteratedDeriv_avgResidual_succ_le hA hBh hz hNη hM0 hB0 hsupp hB1 hB2 0 0
          (by simpa using hG) (by simpa using hB0t)).trans_eq (by dsimp only [a_s]; simp; ring)
      rw [iteratedDeriv_one]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hdR1 hdR2 (norm_nonneg _) (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_left hGG2 (by positivity))
  have hba_le : M0 / Real.sqrt N * a_s ≤ Ψ := by
    have ha_sq : a_s ≤ Real.sqrt a_s := by
      have h1 : Real.sqrt a_s ≤ 1 := by simpa using Real.sqrt_le_sqrt ha_le
      calc a_s = Real.sqrt a_s * Real.sqrt a_s := (Real.mul_self_sqrt ha_nn).symm
        _ ≤ 1 * Real.sqrt a_s := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt a_s := one_mul _
    exact (mul_le_mul_of_nonneg_left ha_sq (by positivity)).trans
      ((le_mul_of_one_le_left (by positivity) hM2).trans hΨ5)
  have hBI_sq : B0 * I0 / ((N : ℝ) * z.im) ^ 2 ≤ Ψ ^ 2 := by
    rw [show B0 * I0 / ((N : ℝ) * z.im) ^ 2 = (Real.sqrt (B0 * I0) / ((N : ℝ) * z.im)) ^ 2 by
      rw [div_pow, Real.sq_sqrt (mul_nonneg hB0 hI0)]]
    exact pow_le_pow_left₀ (by positivity)
      ((le_mul_of_one_le_left (by positivity) hM2).trans hΨ1) 2
  have h3 : (Real.sqrt N)⁻¹ ^ 3 = (Real.sqrt N)⁻¹ * (N : ℝ)⁻¹ := by
    rw [pow_succ', inv_pow, Real.sq_sqrt hNpos.le]
  calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _
      ≤ (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 *
          (8 * a_s * M0 * B0 * (N : ℝ)⁻¹ * (2 * (N : ℝ) * I0 / z.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 16 * ((M0 / Real.sqrt N * a_s) * (B0 * I0 / ((N : ℝ) * z.im) ^ 2)) := by
        rw [h3, div_eq_mul_inv M0]; field_simp [hNpos.ne', hsNpos.ne', hz.ne']; ring
    _ ≤ 128 * (Ψ * Ψ ^ 2) :=
        mul_le_mul (by norm_num) (mul_le_mul hba_le hBI_sq (by positivity) hΨ_nn)
          (by positivity) (by norm_num)
    _ = 128 * Ψ ^ 3 := by ring

/-- Good-event bound on the `ℓ = 2` off-diagonal third-cumulant sum. -/
lemma good_offDiag_l2_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) {M0 B0 I0 Cz δ : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz)
    (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hB0t : ‖2 * normTrace A z + z‖ ≤ B0) {p : ℕ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ a k, a ≠ k →
      B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 *
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ‖iteratedDeriv 2 (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ ≤
      (2 * p : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * 8 ^ 2 *
        (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) := by
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) hCz
  let F (σ : Fin 2 → Fin (2 * p)) (a k : Fin N) : ℝ :=
    ∏ i : Fin (2 * p), ‖iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
      (fun t : ℝ ↦ avgFactor z a k p i (A + t • B a k)) 0‖
  have hexpand : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖iteratedDeriv 2 (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ ≤
      ∑ σ : Fin 2 → Fin (2 * p), ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, F σ a k := by
    have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv 2 (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ ≤
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ σ : Fin 2 → Fin (2 * p), F σ a k :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦ by
        have ⟨hBh, _⟩ := elem_rankTwo_props (hB a k (Finset.ne_of_mem_erase hk).symm)
        have hprod : (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) =
            fun t ↦ ∏ i : Fin (2 * p), avgFactor z a k p i (A + t • B a k) :=
          funext fun t ↦ avgMulQ_eq_prod hp _
        have hcd (i : Fin (2 * p)) :
            ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B a k)) := by
          simpa only [hermPart_eq_self hA] using
            (contDiff_avgFactor hBh hz.ne' a k p i A).of_le (by norm_cast)
        rw [hprod, iteratedDeriv_finset_prod 2 hcd 0]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ by rw [norm_prod])
    refine h1.trans_eq ?_
    trans ∑ a : Fin N, ∑ σ : Fin 2 → Fin (2 * p), ∑ k ∈ Finset.univ.erase a, F σ a k
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  have hterm (σ : Fin 2 → Fin (2 * p)) :
      (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, F σ a k ≤
        ((2 : ℕ).factorial : ℝ) * 8 ^ 2 *
          (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin 2 ↦ σ u = i).card
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    set act := (Finset.univ.erase i0).filter fun i ↦ 0 < c i
    set inact := (Finset.univ.erase i0).filter fun i ↦ ¬(0 < c i)
    set j := act.card
    have hsum_c : ∑ i : Fin (2 * p), c i = 2 := by
      have := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (2 * p)))) (fun _ _ ↦ Finset.mem_univ _)
      simpa [c] using this.symm
    have hact_sum : c i0 + ∑ i ∈ act, c i = 2 := by
      have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i0)
      have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i) c
      have h0 : ∑ i ∈ inact, c i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; omega
      change (∑ i ∈ act, c i) + (∑ i ∈ inact, c i) = ∑ i ∈ Finset.univ.erase i0, c i at h2
      omega
    have hinact_card : inact.card = 2 * p - (j + 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i0)
        (p := fun i ↦ 0 < c i)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at htot
      change j + inact.card = 2 * p - 1 at htot; omega
    have hj_le2p : j + 1 ≤ 2 * p := by
      have h1 : j ≤ (Finset.univ.erase i0).card := Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hj_le2 : j ≤ 2 := by
      have h1 : j = ∑ _i ∈ act, 1 := by simp [j]
      have h2 : ∑ _i ∈ act, 1 ≤ ∑ i ∈ act, c i :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      omega
    have hfac_G (a k : Fin N) (hk : k ∈ Finset.univ.erase a) (m : ℕ) (hm : c i0 = m) :
        ‖iteratedDeriv (c i0) (fun t : ℝ ↦ avgFactor z a k p i0 (A + t • B a k)) 0‖ =
          ‖iteratedDeriv m (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ := by
      have ⟨hBh, _⟩ := elem_rankTwo_props (hB a k (Finset.ne_of_mem_erase hk).symm)
      have hh (t : ℝ) : hermPart (A + t • B a k) = A + t • B a k :=
        hermPart_eq_self (hA.add (hBh.smul (by simp [IsSelfAdjoint])))
      rw [hm]; simp only [avgFactor_def, hh, i0, ↓reduceIte]
    have hfac_R (a k : Fin N) (hk : k ∈ Finset.univ.erase a) (i : Fin (2 * p))
        (hi : i ∈ act) (m : ℕ) (hm : c i = m) :
        ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B a k)) 0‖ =
          ‖iteratedDeriv m (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ := by
      have ⟨hBh, _⟩ := elem_rankTwo_props (hB a k (Finset.ne_of_mem_erase hk).symm)
      have hh (t : ℝ) : hermPart (A + t • B a k) = A + t • B a k :=
        hermPart_eq_self (hA.add (hBh.smul (by simp [IsSelfAdjoint])))
      have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1 (Fin.ext h)
      rw [hm]; simp only [avgFactor_def, hh, hne, ↓reduceIte]
      split_ifs
      · rfl
      · rw [iteratedDeriv_star ((contDiff_avgResidual hA hBh hz.ne').of_le
          (by norm_cast; exact le_top)), norm_star]
    let P (a k : Fin N) : ℝ :=
      ‖iteratedDeriv (c i0) (fun t : ℝ ↦ avgFactor z a k p i0 (A + t • B a k)) 0‖ *
        ∏ i ∈ act, ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B a k)) 0‖
    have hsplit (a k : Fin N) : F σ a k = P a k * ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by
      dsimp only [F, P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i0) (fun i ↦ 0 < c i)]
      change _ * ((∏ i ∈ act, _) * (∏ i ∈ inact, _)) = _
      have hin : ∏ i ∈ inact,
          ‖iteratedDeriv (c i) (fun t : ℝ ↦ avgFactor z a k p i (A + t • B a k)) 0‖ =
          ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by
        refine (Finset.prod_congr rfl fun i hi ↦ ?_).trans (by rw [Finset.prod_const, hinact_card])
        have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp hi).1 (Fin.ext h)
        have h0 : c i = 0 := by have := (Finset.mem_filter.mp hi).2; omega
        rw [h0, iteratedDeriv_zero]
        simp only [avgFactor_def, zero_smul, add_zero, hermPart_eq_self hA, hne, ↓reduceIte]
        split_ifs <;> simp
      rw [hin, mul_assoc]
    have hmain : (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 *
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, P a k ≤ 128 * Ψ ^ (j + 1) := by
      rcases hj_case : j with _ | _ | _ | j'
      · have hact_emp : act = ∅ := Finset.card_eq_zero.mp hj_case
        have hc0 : c i0 = 2 := by
          rw [hact_emp, Finset.sum_empty, add_zero] at hact_sum; exact hact_sum
        rw [show ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, P a k =
            ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              ‖iteratedDeriv 2 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ from
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ by
            simp only [P, hact_emp, Finset.prod_empty, mul_one, hfac_G a k hk 2 hc0],
          zero_add, pow_one]
        exact good_offDiag_l2_j0 hA hN hz hM0 hI0 hCz hG hI B hB
      · obtain ⟨r1, hr1_eq⟩ := Finset.card_eq_one.mp hj_case
        have hr1_mem : r1 ∈ act := by rw [hr1_eq]; simp
        have hcr1_pos : 0 < c r1 := (Finset.mem_filter.mp hr1_mem).2
        have hc01 : c i0 + c r1 = 2 := by
          rw [hr1_eq, Finset.sum_singleton] at hact_sum; exact hact_sum
        by_cases hc0 : c i0 = 0
        · rw [show ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, P a k =
              ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
                ‖(A - z • 1)⁻¹ k a‖ *
                  ‖iteratedDeriv 2 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ from
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ by
              simp only [P, hr1_eq, Finset.prod_singleton, hfac_G a k hk 0 hc0, iteratedDeriv_zero,
                zero_smul, add_zero, hfac_R a k hk r1 hr1_mem 2 (by omega)]]
          exact good_offDiag_l2_j1_c0 hA hN hz hNη hM0 hB0 hI0 hCz hG hI hB0t B hB
        · rw [show ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, P a k =
              ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
                ‖iteratedDeriv 1 (fun t : ℝ ↦ (A + t • B a k - z • 1)⁻¹ k a) 0‖ *
                  ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ from
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ by
              simp only [P, hr1_eq, Finset.prod_singleton, hfac_G a k hk 1 (by omega),
                hfac_R a k hk r1 hr1_mem 1 (by omega)]]
          exact good_offDiag_l2_j1_c1 hA hN hz hM0 hB0 hI0 hCz hG hI hB0t B hB
      · obtain ⟨r1, r2, hr12, hact_eq⟩ := Finset.card_eq_two.mp hj_case
        have hr1_mem : r1 ∈ act := by rw [hact_eq]; simp
        have hr2_mem : r2 ∈ act := by rw [hact_eq]; simp
        have hcr1_pos : 0 < c r1 := (Finset.mem_filter.mp hr1_mem).2
        have hcr2_pos : 0 < c r2 := (Finset.mem_filter.mp hr2_mem).2
        have hsum12 : c i0 + (c r1 + c r2) = 2 := by
          rw [hact_eq, Finset.sum_pair hr12] at hact_sum; exact hact_sum
        rw [show ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, P a k =
            ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k a‖ *
              (‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖ *
                ‖iteratedDeriv 1 (fun t : ℝ ↦ avgResidual (A + t • B a k) z) 0‖) from
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ by
            simp only [P, hact_eq, Finset.prod_pair hr12, hfac_G a k hk 0 (by omega),
              iteratedDeriv_zero, zero_smul, add_zero, hfac_R a k hk r1 hr1_mem 1 (by omega),
              hfac_R a k hk r2 hr2_mem 1 (by omega)]]
        exact good_offDiag_l2_j2 hA hN hz hNη hM0 hB0 hI0 hCz ha_le hG hI hB0t B hB
      · omega
    have hy := pow_sub_mul_pow_le (u := ‖avgResidual A z‖) (a := Ψ) (k := j + 1) (m := 2 * p)
      (norm_nonneg _) hΨ_nn (by omega) hj_le2p hδ0 hδ1
    have hpull : (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, F σ a k =
        ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, P a k) *
          ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by simp_rw [hsplit, ← Finset.sum_mul]; ring
    rw [hpull, show ((2 : ℕ).factorial : ℝ) * 8 ^ 2 = 128 by norm_num]
    calc _ ≤ (128 * Ψ ^ (j + 1)) * ‖avgResidual A z‖ ^ (2 * p - (j + 1)) := by gcongr
      _ = 128 * (‖avgResidual A z‖ ^ (2 * p - (j + 1)) * Ψ ^ (j + 1)) := by ring
      _ ≤ 128 * (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by gcongr
  calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _
      ≤ (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 * ∑ σ : Fin 2 → Fin (2 * p),
          ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, F σ a k :=
        mul_le_mul_of_nonneg_left hexpand (by positivity)
    _ = ∑ σ : Fin 2 → Fin (2 * p), (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ 3 *
          ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, F σ a k := Finset.mul_sum _ _ _
    _ ≤ ∑ _σ : Fin 2 → Fin (2 * p), ((2 : ℕ).factorial : ℝ) * 8 ^ 2 *
          (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (2 * p : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) * 8 ^ 2 *
          (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

end AvgGoodEvent

/-! ### Section 2: `ℓ = 1`, `ℓ ≥ 3`, Cancellation, and Global Bad-Event Majorants -/
section AvgLocalGoodAndGlobal

variable {N : ℕ}

lemma inv_N_mul_sq_mul_inv_sqrtN_pow (hN : 1 ≤ N) {m : ℕ} (hm : 2 ≤ m) :
    (N : ℝ)⁻¹ * (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ m = (Real.sqrt N)⁻¹ ^ (m - 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2 : (Real.sqrt N)⁻¹ ^ 2 * (N : ℝ) = 1 := by
    rw [inv_pow, Real.sq_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
  have hm' : (Real.sqrt N)⁻¹ ^ m = (Real.sqrt N)⁻¹ ^ 2 * (Real.sqrt N)⁻¹ ^ (m - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hm']
  calc (N : ℝ)⁻¹ * (N : ℝ) ^ 2 * ((Real.sqrt N)⁻¹ ^ 2 * (Real.sqrt N)⁻¹ ^ (m - 2))
      = ((N : ℝ)⁻¹ * (N : ℝ)) * (((Real.sqrt N)⁻¹ ^ 2 * (N : ℝ)) * (Real.sqrt N)⁻¹ ^ (m - 2)) :=
        by ring
    _ = 1 * (1 * (Real.sqrt N)⁻¹ ^ (m - 2)) := by rw [inv_mul_cancel₀ hNpos.ne', h2]
    _ = (Real.sqrt N)⁻¹ ^ (m - 2) := by ring

lemma sum_sum_erase_le_sq_mul {f : Fin N → Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a, ∀ k ∈ Finset.univ.erase a, f a k ≤ C) :
    ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, f a k ≤ (N : ℝ) ^ 2 * C := by
  have hcard (a : Fin N) : ((Finset.univ.erase a).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (Fintype.card_fin N)
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦ hf a k hk).trans ?_
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  calc ∑ a : Fin N, ((Finset.univ.erase a).card : ℝ) * C
      ≤ ∑ _a : Fin N, (N : ℝ) * C :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hcard a) hC
    _ = (N : ℝ) ^ 2 * C := by simp [Finset.sum_const]; ring

/-- Good-event bound on the `ℓ = 1` off-diagonal `Q`-derivative sum. -/
lemma good_offDiag_l1_Q_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {M0 B0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0)
    (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hB0t : ‖2 * normTrace A z + z‖ ≤ B0) {p : ℕ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        (A - z • 1)⁻¹ k a *
          (deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I *
              deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
      4 * (p : ℝ) *
        (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) hCz
  have ⟨hΨ1, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0) (Cz := Cz) hz
    (by linarith) hCz
  have hsum_le : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖(A - z • 1)⁻¹ k a *
          (deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I *
              deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
      2 * (2 * p : ℝ) * ‖avgResidual A z‖ ^ (2 * p - 2) * B0 * (N : ℝ)⁻¹ *
        (2 * (N : ℝ) * I0 / z.im ^ 2) := by
    have h1 : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖(A - z • 1)⁻¹ k a *
          (deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I *
              deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
        2 * (2 * p : ℝ) * ‖avgResidual A z‖ ^ (2 * p - 2) * B0 * (N : ℝ)⁻¹ *
          ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k a‖ *
            (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ + ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
      have hak : a ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hdS := (norm_deriv_avgPowQ_le hA (Matrix.isHermitian_symmElementary a k) hz.ne' p).trans
        (mul_le_mul_of_nonneg_left
          (norm_deriv_avgResidual_ward_le hA hz.ne' hak (Or.inl rfl) hB0 hB0t) (by positivity))
      have hdSk := (norm_deriv_avgPowQ_le hA (Matrix.isHermitian_skewHermitianElementary a k)
          hz.ne' p).trans
        (mul_le_mul_of_nonneg_left
          (norm_deriv_avgResidual_ward_le hA hz.ne' hak (Or.inr rfl) hB0 hB0t) (by positivity))
      rw [norm_mul]
      have hadd : ‖deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I *
              deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.skewHermitianElementary a k)) 0‖ ≤
          2 * ((2 * p : ℝ) * ‖avgResidual A z‖ ^ (2 * p - 2) *
            (B0 * (N : ℝ)⁻¹ *
              (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
                ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖))) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]; linarith
      exact (mul_le_mul_of_nonneg_left hadd (norm_nonneg _)).trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity).trans
          (sum_sum_norm_resolvent_mul_G2_le hA hz hI0 hI)) (by positivity))
  have hΨ_sq : B0 * I0 / ((N : ℝ) * z.im) ^ 2 ≤ Ψ ^ 2 := by
    rw [show B0 * I0 / ((N : ℝ) * z.im) ^ 2 = (Real.sqrt (B0 * I0) / ((N : ℝ) * z.im)) ^ 2 by
      rw [div_pow, Real.sq_sqrt (mul_nonneg hB0 hI0)]]
    exact pow_le_pow_left₀ (by positivity)
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM0)).trans hΨ1) 2
  have hy := pow_sub_mul_pow_le (u := ‖avgResidual A z‖) (a := Ψ) (k := 2) (m := 2 * p)
    (norm_nonneg _) hΨ_nn (by omega) (by omega) hδ0 hδ1
  calc ‖((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _‖
      ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ))⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖_‖ := by
        rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_mul, Complex.norm_natCast,
          Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ))⁻¹ * (2 * (2 * p : ℝ) * ‖avgResidual A z‖ ^ (2 * p - 2) * B0 *
          (N : ℝ)⁻¹ * (2 * (N : ℝ) * I0 / z.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * (p : ℝ) * (‖avgResidual A z‖ ^ (2 * p - 2) * (B0 * I0 / ((N : ℝ) * z.im) ^ 2)) := by
        field_simp [hNpos.ne', hz.ne']; ring
    _ ≤ 4 * (p : ℝ) * (‖avgResidual A z‖ ^ (2 * p - 2) * Ψ ^ 2) := by gcongr
    _ ≤ 4 * (p : ℝ) * (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by gcongr

/-- Good-event bound on the `ℓ = 1` diagonal derivative term at index `a`. -/
lemma good_diag_l1_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) {M0 B0 I0 Cz δ : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hCz : 1 ≤ Cz) (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0)
    (hB0t : ‖2 * normTrace A z + z‖ ≤ B0) {p : ℕ} (hp : 1 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (a : Fin N) :
    (N : ℝ)⁻¹ *
        ‖deriv (fun t : ℝ ↦ avgMulQ z a a p (A + t • Matrix.symmElementary a a)) 0‖ ≤
      (1 + 16 * (p : ℝ)) *
        (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set S := Matrix.symmElementary a a
  have ⟨hSh, hsupp, hS1, hS2⟩ := elem_rankTwo_props (a := a) (k := a) (B := S) (Or.inl rfl)
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  have ⟨_, hΨ2, _, _, hΨ5, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0)
    (Cz := Cz) hz (by linarith) (by linarith)
  have hM2 : (1 : ℝ) ≤ M0 ^ 2 := one_le_pow₀ hM0
  have hh (t : ℝ) : hermPart (A + t • S) = A + t • S :=
    hermPart_eq_self (hA.add (hSh.smul (by simp [IsSelfAdjoint])))
  have hdG : DifferentiableAt ℝ (fun t : ℝ ↦ (A + t • S - z • 1)⁻¹ a a) 0 :=
    ((by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply hA hSh hz.ne' a a :
        ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp)).differentiableAt
  have hdQ : DifferentiableAt ℝ (fun t : ℝ ↦ avgPowQ z p (A + t • S)) 0 := by
    have heq : (fun t : ℝ ↦ avgPowQ z p (A + t • S)) = fun t ↦ ∏ i : Fin (2 * p - 1),
        if i.1 + 1 < p then avgResidual (A + t • S) z else star (avgResidual (A + t • S) z) :=
      funext fun t ↦ by rw [avgPowQ_def, hh]
    rw [heq]
    refine (contDiff_prod (n := (⊤ : ℕ∞)) fun i _ ↦ ?_).differentiable (by simp) |>.differentiableAt
    split_ifs
    · exact contDiff_avgResidual hA hSh hz.ne'
    · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp (contDiff_avgResidual hA hSh hz.ne')
  have hprod : deriv (fun t : ℝ ↦ avgMulQ z a a p (A + t • S)) 0 =
      deriv (fun t : ℝ ↦ (A + t • S - z • 1)⁻¹ a a) 0 * avgPowQ z p A +
      (A - z • 1)⁻¹ a a * deriv (fun t : ℝ ↦ avgPowQ z p (A + t • S)) 0 := by
    have heq : (fun t : ℝ ↦ avgMulQ z a a p (A + t • S)) =
        fun t ↦ (A + t • S - z • 1)⁻¹ a a * avgPowQ z p (A + t • S) :=
      funext fun t ↦ by rw [avgMulQ_def, hh]
    rw [heq, deriv_fun_mul hdG hdQ]; simp
  have ht1 : (N : ℝ)⁻¹ * ‖deriv (fun t : ℝ ↦ (A + t • S - z • 1)⁻¹ a a) 0 * avgPowQ z p A‖ ≤
      δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    rw [deriv_perturbedResolvent_symmElementary_self hA hz.ne' a a a, norm_mul, norm_neg, norm_mul,
      norm_avgPowQ, hermPart_eq_self hA]
    have hM_le : (N : ℝ)⁻¹ * (M0 * M0) ≤ Ψ := by
      rw [show (N : ℝ)⁻¹ * (M0 * M0) = M0 ^ 2 / (N : ℝ) by ring]
      exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg M0) hCz) hNpos.le).trans
        ((le_mul_of_one_le_left (by positivity) hM2).trans hΨ2)
    have hy1 := pow_sub_mul_pow_le (u := ‖avgResidual A z‖) (a := Ψ) (k := 1) (m := 2 * p)
      (norm_nonneg _) hΨ_nn le_rfl (by omega) hδ0 hδ1
    calc (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ a a‖ * ‖(A - z • 1)⁻¹ a a‖ * ‖avgResidual A z‖ ^ (2 * p - 1))
        ≤ (N : ℝ)⁻¹ * (M0 * M0 * ‖avgResidual A z‖ ^ (2 * p - 1)) := by gcongr <;> exact hG a a
      _ = ‖avgResidual A z‖ ^ (2 * p - 1) * ((N : ℝ)⁻¹ * (M0 * M0)) := by ring
      _ ≤ ‖avgResidual A z‖ ^ (2 * p - 1) * Ψ ^ 1 := by rw [pow_one]; gcongr
      _ ≤ δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := hy1
  have ht2 : (N : ℝ)⁻¹ * ‖(A - z • 1)⁻¹ a a * deriv (fun t : ℝ ↦ avgPowQ z p (A + t • S)) 0‖ ≤
      16 * (p : ℝ) * (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by
    set a_s := (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
    have ha_nn : 0 ≤ a_s := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
      (by positivity)
    have hdR : ‖deriv (fun t : ℝ ↦ avgResidual (A + t • S) z) 0‖ ≤ 8 * a_s * M0 := by
      rw [← iteratedDeriv_one]
      exact (norm_iteratedDeriv_avgResidual_succ_le hA hSh hz hNη hM0 hB0 hsupp hS1 hS2 0 0
        (by simpa using hG) (by simpa using hB0t)).trans_eq (by dsimp only [a_s]; simp; ring)
    have hdQ_le := (norm_deriv_avgPowQ_le hA hSh hz.ne' p).trans
      (mul_le_mul_of_nonneg_left hdR (by positivity))
    have hba_sq : (N : ℝ)⁻¹ * (M0 ^ 2 * a_s) ≤ Ψ ^ 2 := by
      rw [show (N : ℝ)⁻¹ * (M0 ^ 2 * a_s) = (M0 / Real.sqrt N * Real.sqrt a_s) ^ 2 by
        rw [mul_pow, div_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt ha_nn]; ring]
      exact pow_le_pow_left₀ (by positivity)
        ((le_mul_of_one_le_left (by positivity) hM2).trans hΨ5) 2
    have hy2 := pow_sub_mul_pow_le (u := ‖avgResidual A z‖) (a := Ψ) (k := 2) (m := 2 * p)
      (norm_nonneg _) hΨ_nn (by omega) (by omega) hδ0 hδ1
    rw [norm_mul]
    calc (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ a a‖ * ‖deriv (fun t : ℝ ↦ avgPowQ z p (A + t • S)) 0‖)
        ≤ (N : ℝ)⁻¹ * (M0 * ((2 * p : ℝ) * ‖avgResidual A z‖ ^ (2 * p - 2) * (8 * a_s * M0))) := by
          gcongr; exact hG a a
      _ = 16 * (p : ℝ) * (‖avgResidual A z‖ ^ (2 * p - 2) * ((N : ℝ)⁻¹ * (M0 ^ 2 * a_s))) := by
          ring
      _ ≤ 16 * (p : ℝ) * (‖avgResidual A z‖ ^ (2 * p - 2) * Ψ ^ 2) := by gcongr
      _ ≤ 16 * (p : ℝ) * (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) := by gcongr
  rw [hprod]
  have htri : (N : ℝ)⁻¹ * ‖deriv (fun t : ℝ ↦ (A + t • S - z • 1)⁻¹ a a) 0 * avgPowQ z p A +
      (A - z • 1)⁻¹ a a * deriv (fun t : ℝ ↦ avgPowQ z p (A + t • S)) 0‖ ≤
      (N : ℝ)⁻¹ * ‖deriv (fun t : ℝ ↦ (A + t • S - z • 1)⁻¹ a a) 0 * avgPowQ z p A‖ +
      (N : ℝ)⁻¹ * ‖(A - z • 1)⁻¹ a a * deriv (fun t : ℝ ↦ avgPowQ z p (A + t • S)) 0‖ :=
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq (mul_add _ _ _)
  exact (htri.trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-- Good-event bound on off-diagonal higher-order terms with `ℓ ≥ 3`. -/
lemma good_offDiag_ge3_le {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im) {M0 B0 I0 Cz δ : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hB0t : ‖2 * normTrace A z + z‖ ≤ B0)
    {p ℓ : ℕ} (hp : 1 ≤ p) (hℓ : 3 ≤ ℓ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ a k, a ≠ k →
      B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
    (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) *
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ *
        (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  set K := (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ *
    (δ * ‖avgResidual A z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p))
  have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ *
        (Real.sqrt N)⁻¹ ^ (ℓ - 1) ≤ (N : ℝ) ^ 2 * K :=
    sum_sum_erase_le_sq_mul (by positivity) fun a k hk ↦
      good_pointwise_higher_le hA hN hz hNη hM0 hB0 hCz hM0_sq ha_le hG hB0t
        (hB a k (Finset.ne_of_mem_erase hk).symm) hp (by omega) (by omega) (by omega) hδ0 hδ1
  have hrew : (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) *
      ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ =
      ((N : ℝ) ^ 2)⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (A + t • B a k)) 0‖ *
          (Real.sqrt N)⁻¹ ^ (ℓ - 1) := by
    simp_rw [← Finset.sum_mul]
    have hpow := inv_N_mul_sq_mul_inv_sqrtN_pow hN (m := ℓ + 1) (by omega)
    rw [show ℓ + 1 - 2 = ℓ - 1 by omega] at hpow
    have hinv : ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ - 1) =
        (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by rw [← hpow]; field_simp [hNpos.ne']
    rw [mul_comm _ ((Real.sqrt N)⁻¹ ^ (ℓ - 1)), ← mul_assoc, hinv]
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hNpos.ne'])

/-- Pointwise `ℓ = 1` off-diagonal product-rule identity splitting the `G`-derivative cancellation
from the `Q`-derivative term. -/
lemma avgMulQ_offDiag_l1_split {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {a k : Fin N} (hak : a ≠ k) (p : ℕ) :
    deriv (fun t : ℝ ↦ avgMulQ z a k p (A + t • Matrix.symmElementary a k)) 0 +
        Complex.I *
          deriv (fun t : ℝ ↦ avgMulQ z a k p (A + t • Matrix.skewHermitianElementary a k)) 0 =
      -2 * ((A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) * avgPowQ z p A +
        (A - z • 1)⁻¹ k a *
          (deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.symmElementary a k)) 0 +
            Complex.I *
              deriv (fun t : ℝ ↦ avgPowQ z p (A + t • Matrix.skewHermitianElementary a k)) 0) := by
  have hprod (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) :
      deriv (fun t : ℝ ↦ avgMulQ z a k p (A + t • B)) 0 =
        deriv (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ k a) 0 * avgPowQ z p A +
        (A - z • 1)⁻¹ k a * deriv (fun t : ℝ ↦ avgPowQ z p (A + t • B)) 0 := by
    have hh (t : ℝ) : hermPart (A + t • B) = A + t • B :=
      hermPart_eq_self (hA.add (hB.smul (by simp [IsSelfAdjoint])))
    have hdG : DifferentiableAt ℝ (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ k a) 0 :=
      ((by simpa [Matrix.perturbedResolvent_def] using
        Matrix.contDiff_perturbedResolvent_apply hA hB hz k a :
          ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp)).differentiableAt
    have hdQ : DifferentiableAt ℝ (fun t : ℝ ↦ avgPowQ z p (A + t • B)) 0 := by
      have heq : (fun t : ℝ ↦ avgPowQ z p (A + t • B)) = fun t ↦ ∏ i : Fin (2 * p - 1),
          if i.1 + 1 < p then avgResidual (A + t • B) z else star (avgResidual (A + t • B) z) :=
        funext fun t ↦ by rw [avgPowQ_def, hh]
      rw [heq]
      refine (contDiff_prod (n := (⊤ : ℕ∞)) fun i _ ↦ ?_).differentiable (by simp)
        |>.differentiableAt
      split_ifs
      · exact contDiff_avgResidual hA hB hz
      · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp (contDiff_avgResidual hA hB hz)
    have heq : (fun t : ℝ ↦ avgMulQ z a k p (A + t • B)) =
        fun t ↦ (A + t • B - z • 1)⁻¹ k a * avgPowQ z p (A + t • B) :=
      funext fun t ↦ by rw [avgMulQ_def, hh]
    rw [heq, deriv_fun_mul hdG hdQ]; simp
  rw [hprod _ (Matrix.isHermitian_symmElementary a k),
    hprod _ (Matrix.isHermitian_skewHermitianElementary a k),
    deriv_perturbedResolvent_symmElementary_of_ne hA hz hak k a,
    deriv_perturbedResolvent_skewHermitianElementary_of_ne hA hz hak k a]
  linear_combination -(avgPowQ z p A * ((A - z • 1)⁻¹ k a * (A - z • 1)⁻¹ k a -
    (A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a)) * Complex.I_mul_I

/-- Cancellation identity showing the off-diagonal `G`-derivative sum cancels `m_N² Q` up to the
`O(N⁻¹)` diagonal defect `N⁻² (∑_a G_{aa}²) Q`. -/
lemma avgResidual_l1_cancel_eq (A : Matrix (Fin N) (Fin N) ℂ) (hN : 1 ≤ N)
    (z : ℂ) (p : ℕ) :
    ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) *
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          (-2 * ((A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) * avgPowQ z p A) +
      normTrace A z * normTrace A z * avgPowQ z p A =
      ((N : ℂ)⁻¹) ^ 2 * (∑ a : Fin N, (A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a a) * avgPowQ z p A := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      ((A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) =
      (∑ k : Fin N, (A - z • 1)⁻¹ k k) * (∑ a : Fin N, (A - z • 1)⁻¹ a a) -
      ∑ a : Fin N, (A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a a := by
    have hsplit (a : Fin N) :
        ∑ k ∈ Finset.univ.erase a, (A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a =
          (∑ k : Fin N, (A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) -
          (A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ a a :=
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ
        (fun k ↦ (A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) (Finset.mem_univ a))
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hpull : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      (-2 * ((A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) * avgPowQ z p A) =
      (-2 * avgPowQ z p A) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ((A - z • 1)⁻¹ k k * (A - z • 1)⁻¹ a a) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, hsum, show ∑ a : Fin N, (A - z • 1)⁻¹ a a = (A - z • 1)⁻¹.trace from rfl,
    normTrace_def]
  field_simp [hN0]; ring

/-- Uniform indicator majorant for the `L`-th derivative of `avgMulQ` along `(cos θ * s) • B`. -/
lemma norm_iteratedDeriv_avgMulQ_comp_cos_le {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 Cz R θ : ℝ} (hM0 : 1 ≤ M0) (hCz_ge : ‖z‖ + M0 ≤ Cz) (hR_small : 16 * R * M0 ≤ 1)
    {a k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p L : ℕ} (hp : 1 ≤ p) (y : Matrix (Fin N) (Fin N) ℂ) {t : ℝ} (ht : |t| ≤ R) :
    let M_gl : ℝ := max 1 z.im⁻¹
    let K_good : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
      (Cz + 4 * M0) ^ (2 * p - 1) * (4 * M0) ^ (L + 2 * p)
    let K_bad : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
      (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (L + 2 * p)
    ‖iteratedDeriv L (fun s : ℝ ↦ avgMulQ z a k p (hermPart y + (Real.cos θ * s) • B)) t‖ ≤
      K_good + (goodHermSet N z (2 * M0))ᶜ.indicator (fun _ ↦ K_bad) y := by
  intro M_gl K_good K_bad
  have ⟨hBh, hsupp, hB1, hB2⟩ := elem_rankTwo_props hB
  have hcomp := iteratedDeriv_comp_real_mul L
    (fun u : ℝ ↦ avgMulQ z a k p (hermPart y + u • B)) (Real.cos θ) t
  have hcos_le : |Real.cos θ ^ L| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hnorm_le :
      ‖iteratedDeriv L (fun s : ℝ ↦ avgMulQ z a k p (hermPart y + (Real.cos θ * s) • B)) t‖ ≤
        ‖iteratedDeriv L (fun u : ℝ ↦ avgMulQ z a k p (hermPart y + u • B)) (Real.cos θ * t)‖ := by
    rw [hcomp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hcos_le
  have hKg_nn : 0 ≤ K_good := by
    have : 0 ≤ Cz := by linarith [norm_nonneg z]
    dsimp only [K_good]; positivity
  by_cases hy : y ∈ goodHermSet N z (2 * M0)
  · rw [Set.indicator_of_notMem (by simpa using hy), add_zero]
    have hct : |Real.cos θ * t| ≤ R := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans ht
    have hmem4 : hermPart y + (Real.cos θ * t) • B ∈ goodHermSet N z (4 * M0) := by
      have hsc : 4 * |Real.cos θ * t| * (2 * M0) ≤ 1 / 2 := by nlinarith
      have h := goodHermSet_add_smul_of_mem hz.ne' hB (by linarith : (0 : ℝ) < 2 * M0) hsc hy
      rwa [show 2 * (2 * M0) = 4 * M0 by ring] at h
    rw [mem_goodHermSet_of_isHermitian
      ((isHermitian_hermPart y).add (hBh.smul (by simp [IsSelfAdjoint])))] at hmem4
    exact hnorm_le.trans (norm_iteratedDeriv_avgMulQ_le (isHermitian_hermPart y) hBh hz hNη
      (by linarith : 1 ≤ 4 * M0) (by linarith : ‖z‖ ≤ Cz) hsupp hB1 hB2 (Real.cos θ * t) hmem4
      a k hp L)
  · rw [Set.indicator_of_mem hy]
    have hG_gl (u v : Fin N) : ‖(hermPart y + (Real.cos θ * t) • B - z • 1)⁻¹ u v‖ ≤ M_gl :=
      (norm_resolvent_apply_le_inv_im
        ((isHermitian_hermPart y).add (hBh.smul (by simp [IsSelfAdjoint]))) hz u v).trans
        (le_max_right _ _)
    have hbad := norm_iteratedDeriv_avgMulQ_le (isHermitian_hermPart y) hBh hz hNη
      (le_max_left _ _) (le_rfl : ‖z‖ ≤ ‖z‖) hsupp hB1 hB2 (Real.cos θ * t) hG_gl a k hp L
    exact (hnorm_le.trans hbad).trans (le_add_of_nonneg_left hKg_nn)

/-- Global bad-event bound on `iteratedDeriv ℓ` of `avgMulQ` for `ℓ ≤ 4 * p + 4`. -/
lemma norm_iteratedDeriv_avgMulQ_bad_le {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {a k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p ℓ : ℕ} (hp : 1 ≤ p) (hℓL : ℓ ≤ 4 * p + 4) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    let M_gl : ℝ := max 1 z.im⁻¹
    ‖iteratedDeriv ℓ (fun s : ℝ ↦ avgMulQ z a k p (hermPart Y + s • B)) t‖ ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) *
        ((‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
  intro M_gl
  have ⟨hBh, hsupp, hB1, hB2⟩ := elem_rankTwo_props hB
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ ‖z‖ + M_gl := by linarith [norm_nonneg z]
  have hGt (u v : Fin N) : ‖(hermPart Y + t • B - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im
      ((isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))) hz u v).trans
      (le_max_right _ _)
  have h1 := norm_iteratedDeriv_avgMulQ_le (isHermitian_hermPart Y) hBh hz hNη hMgl1
    (le_rfl : ‖z‖ ≤ ‖z‖) hsupp hB1 hB2 t hGt a k hp ℓ
  have h6 : (6 : ℝ) ^ (2 * p - 1) ≤ 6 ^ (2 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : (‖z‖ + M_gl) ^ (2 * p - 1) ≤ (‖z‖ + M_gl) ^ (2 * p) :=
    pow_le_pow_right₀ hCzgl1 (by omega)
  have hM : M_gl ^ (ℓ + 2 * p) ≤ M_gl ^ (6 * p + 4) := pow_le_pow_right₀ hMgl1 (by omega)
  calc ‖iteratedDeriv ℓ (fun s : ℝ ↦ avgMulQ z a k p (hermPart Y + s • B)) t‖
      ≤ (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p - 1) *
          (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (ℓ + 2 * p) := h1
    _ ≤ (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) *
          (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4) := by gcongr
    _ = _ := by ring

/-- Global bound `‖avgResidual (hermPart Y) z‖ ≤ 6 * (‖z‖ + M_gl) * M_gl`. -/
lemma norm_avgResidual_global_le {z : ℂ} (hz : 0 < z.im) (Y : Matrix (Fin N) (Fin N) ℂ) :
    let M_gl : ℝ := max 1 z.im⁻¹
    ‖avgResidual (hermPart Y) z‖ ≤ 6 * (‖z‖ + M_gl) * M_gl := by
  intro M_gl
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hm : ‖normTrace (hermPart Y) z‖ ≤ M_gl :=
    (norm_normTrace_le_inv_im (isHermitian_hermPart Y) hz).trans (le_max_right _ _)
  rw [avgResidual_def]
  have h1 : ‖normTrace (hermPart Y) z * normTrace (hermPart Y) z‖ ≤ M_gl ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul hm hm (norm_nonneg _) (by linarith)
  have h2 : ‖z * normTrace (hermPart Y) z‖ ≤ ‖z‖ * M_gl := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hm (norm_nonneg z)
  have h3 : (1 : ℝ) ≤ (‖z‖ + M_gl) * M_gl := by nlinarith [norm_nonneg z]
  calc ‖normTrace (hermPart Y) z * normTrace (hermPart Y) z + z * normTrace (hermPart Y) z + 1‖
      ≤ ‖normTrace (hermPart Y) z * normTrace (hermPart Y) z + z * normTrace (hermPart Y) z‖ +
          ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖normTrace (hermPart Y) z * normTrace (hermPart Y) z‖ +
          ‖z * normTrace (hermPart Y) z‖ + 1 := by
        rw [norm_one]; linarith [norm_add_le (normTrace (hermPart Y) z * normTrace (hermPart Y) z)
          (z * normTrace (hermPart Y) z)]
    _ ≤ 6 * (‖z‖ + M_gl) * M_gl := by nlinarith

/-- Absorption of the good and bad `L = 4p + 4` remainder prefactors into `Ψ^{2p}` and `BAD`. -/
lemma avg_rem_absorb_le (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    {M0 B0 I0 Cz : ℝ} (hM0 : 1 ≤ M0) (hCz_ge : ‖z‖ + M0 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    {p : ℕ} (hp : 1 ≤ p) :
    let L : ℕ := 4 * p + 4
    let M_gl : ℝ := max 1 z.im⁻¹
    let K_good : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
      (Cz + 4 * M0) ^ (2 * p - 1) * (4 * M0) ^ (L + 2 * p)
    let K_bad : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
      (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (L + 2 * p)
    let C_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
      4 ^ (6 * p + 4)
    K_good * (Real.sqrt N)⁻¹ ^ (L - 1) ≤ C_rem * (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) ∧
    K_bad * (Real.sqrt N)⁻¹ ^ (L - 1) ≤ C_rem * ((‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
  intro L M_gl K_good K_bad C_rem
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hCz1 : 1 ≤ Cz := by linarith [norm_nonneg z]
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ ‖z‖ + M_gl := by linarith [norm_nonneg z]
  have hinv_sN_le1 : (Real.sqrt N)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)))
  have hMsq : M0 * (Real.sqrt N)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hsNpos).mpr hM0_sq
  have h6 : (6 : ℝ) ^ (2 * p - 1) ≤ 6 ^ (2 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL1 : L - 1 = 4 * p + 3 := by omega
  have hL2p : L + 2 * p = 6 * p + 4 := by omega
  constructor
  · have ⟨_, hΨ2, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0)
      (Cz := Cz) hz (by linarith) (by linarith)
    have hCz5 : (Cz + 4 * M0) ^ (2 * p - 1) ≤ 5 ^ (2 * p) * Cz ^ (2 * p) := by
      calc (Cz + 4 * M0) ^ (2 * p - 1) ≤ (5 * Cz) ^ (2 * p - 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) _
        _ ≤ (5 * Cz) ^ (2 * p) := pow_le_pow_right₀ (by linarith) (by omega)
        _ = 5 ^ (2 * p) * Cz ^ (2 * p) := mul_pow _ _ _
    have hMpow : M0 ^ (6 * p + 4) * (Real.sqrt N)⁻¹ ^ (4 * p + 3) ≤
        M0 ^ (8 * p) * (N : ℝ)⁻¹ ^ (2 * p) := by
      have h1 : (M0 * (Real.sqrt N)⁻¹) ^ (4 * p + 3) ≤ (M0 * (Real.sqrt N)⁻¹) ^ (4 * p) :=
        pow_le_pow_of_le_one (by positivity) hMsq (by omega)
      have h2 : M0 ^ (2 * p + 1) * (M0 * (Real.sqrt N)⁻¹) ^ (4 * p) =
          M0 ^ (6 * p + 1) * (N : ℝ)⁻¹ ^ (2 * p) := by
        rw [mul_pow, show 4 * p = 2 * (2 * p) by omega, pow_mul ((Real.sqrt N)⁻¹) 2 (2 * p),
          inv_pow, Real.sq_sqrt hNpos.le, ← mul_assoc, ← pow_add]; congr 2; omega
      have h3 : M0 ^ (6 * p + 1) ≤ M0 ^ (8 * p) := pow_le_pow_right₀ hM0 (by omega)
      calc M0 ^ (6 * p + 4) * (Real.sqrt N)⁻¹ ^ (4 * p + 3)
          = M0 ^ (2 * p + 1) * (M0 * (Real.sqrt N)⁻¹) ^ (4 * p + 3) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ M0 ^ (2 * p + 1) * (M0 * (Real.sqrt N)⁻¹) ^ (4 * p) := by gcongr
        _ = M0 ^ (6 * p + 1) * (N : ℝ)⁻¹ ^ (2 * p) := h2
        _ ≤ M0 ^ (8 * p) * (N : ℝ)⁻¹ ^ (2 * p) := by gcongr
    have hΨpow : Cz ^ (2 * p) * (M0 ^ (8 * p) * (N : ℝ)⁻¹ ^ (2 * p)) ≤
        (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) := by
      rw [show Cz ^ (2 * p) * (M0 ^ (8 * p) * (N : ℝ)⁻¹ ^ (2 * p)) =
          (M0 ^ 2 * (Cz * M0 ^ 2 / (N : ℝ))) ^ (2 * p) by
        rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, ← pow_mul]; ring]
      exact pow_le_pow_left₀ (by positivity) hΨ2 _
    dsimp only [K_good, C_rem]
    rw [hL1, hL2p, mul_pow (4 : ℝ) M0 (6 * p + 4)]
    have hCrem_nn : 0 ≤ (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
        4 ^ (6 * p + 4) := by positivity
    calc (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
            (Cz + 4 * M0) ^ (2 * p - 1) * (4 ^ (6 * p + 4) * M0 ^ (6 * p + 4)) *
            (Real.sqrt N)⁻¹ ^ (4 * p + 3)
        ≤ (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) *
            (5 ^ (2 * p) * Cz ^ (2 * p)) * (4 ^ (6 * p + 4) * M0 ^ (6 * p + 4)) *
            (Real.sqrt N)⁻¹ ^ (4 * p + 3) := by gcongr
      _ = ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
            4 ^ (6 * p + 4)) *
            (Cz ^ (2 * p) * (M0 ^ (6 * p + 4) * (Real.sqrt N)⁻¹ ^ (4 * p + 3))) := by ring
      _ ≤ ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
            4 ^ (6 * p + 4)) *
            (Cz ^ (2 * p) * (M0 ^ (8 * p) * (N : ℝ)⁻¹ ^ (2 * p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMpow (by positivity)) hCrem_nn
      _ ≤ ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
            4 ^ (6 * p + 4)) * (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) :=
          mul_le_mul_of_nonneg_left hΨpow hCrem_nn
  · have hC : (‖z‖ + M_gl) ^ (2 * p - 1) ≤ (‖z‖ + M_gl) ^ (2 * p) :=
      pow_le_pow_right₀ hCzgl1 (by omega)
    have hpow1 : (Real.sqrt N)⁻¹ ^ (L - 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_sN_le1
    have h54 : (1 : ℝ) ≤ 5 ^ (2 * p) * 4 ^ (6 * p + 4) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    dsimp only [K_bad, C_rem]; rw [hL2p]
    calc (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
            (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (6 * p + 4) * (Real.sqrt N)⁻¹ ^ (L - 1)
        ≤ (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) *
            (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4) * 1 := by gcongr
      _ = ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 1) *
            ((‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)) := by ring
      _ ≤ ((2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) *
            (5 ^ (2 * p) * 4 ^ (6 * p + 4))) * ((‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)) := by
          gcongr
      _ = _ := by ring

end AvgLocalGoodAndGlobal

end ProbabilityTheory
