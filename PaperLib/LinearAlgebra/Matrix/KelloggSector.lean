/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Kellogg's Eigenvalue Sector Theorem for P-Matrices and P₀-Matrices

Building on `Matrix.IsPMatrix` and `Matrix.IsP0Matrix`
(`PaperLib.LinearAlgebra.Matrix.PZeroMatrix`), this module proves Kellogg's (1972) eigenvalue
sector theorem for finite real P-matrices and P₀-matrices, together with ordered-field eigenvalue
positivity/nonnegativity corollaries and `2 × 2` sector-sharpness examples:

1. **Kellogg's eigenvalue sector theorem**: complex eigenvalues `μ` of real `n × n` P-matrices
   satisfy `μ ≠ 0` and `|μ.arg| ≤ π - π / n` (with strict inequality `|μ.arg| < π - π / n` when
   `μ.im ≠ 0` or `n ≥ 2`, and `0 < μ.re` when `μ.im = 0`), while nonzero complex eigenvalues
   `μ ≠ 0` of real `n × n` P₀-matrices satisfy `|μ.arg| ≤ π - π / n` (stated for `mulVec`
   eigenpairs, roots of `(A.map (algebraMap ℝ ℂ)).charpoly`, and `Module.End.HasEigenvalue`).
2. **Ordered-field eigenvalues**: every eigenvalue `r` in a linearly ordered field `R` of a
   P-matrix satisfies `0 < r`, and every eigenvalue `r` of a P₀-matrix satisfies `0 ≤ r`.
3. **Sector-sharpness examples**: `Matrix.of ![![0, -1], ![1, 0]]` is a non-symmetric P₀-matrix
   whose eigenvalue `Complex.I` attains equality `|Complex.I.arg| = π - π / 2` for `n = 2`, while
   `Matrix.of ![![0, 1], ![1, 0]]` has nonnegative entries yet eigenvalue `-1` violating Kellogg's
   sector bound.

## Main results

- `Matrix.IsPMatrix.eigenvalue_ne_zero`, `Matrix.IsPMatrix.eigenvalue_re_pos_of_im_eq_zero`,
  `Matrix.IsPMatrix.ne_zero_of_isRoot_charpoly`: nonvanishing and real-eigenvalue positivity for
  real P-matrices.
- `Matrix.IsPMatrix.abs_arg_eigenvalue_lt_pi_sub_pi_div_of_im_ne_zero`,
  `Matrix.IsPMatrix.abs_arg_eigenvalue_lt_pi_sub_pi_div`,
  `Matrix.IsPMatrix.abs_arg_eigenvalue_le_pi_sub_pi_div`,
  `Matrix.IsP0Matrix.abs_arg_eigenvalue_le_pi_sub_pi_div`: Kellogg's eigenvalue sector theorem for
  `mulVec` eigenpairs of real P-matrices and P₀-matrices.
- `Matrix.IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_isRoot_charpoly_of_im_ne_zero`,
  `Matrix.IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_isRoot_charpoly`,
  `Matrix.IsPMatrix.abs_arg_le_pi_sub_pi_div_of_isRoot_charpoly`,
  `Matrix.IsP0Matrix.abs_arg_le_pi_sub_pi_div_of_isRoot_charpoly`: characteristic-polynomial
  versions of Kellogg's sector theorem.
- `Matrix.IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_hasEigenvalue_of_im_ne_zero`,
  `Matrix.IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_hasEigenvalue`,
  `Matrix.IsPMatrix.abs_arg_le_pi_sub_pi_div_of_hasEigenvalue`,
  `Matrix.IsP0Matrix.abs_arg_le_pi_sub_pi_div_of_hasEigenvalue`: `Module.End.HasEigenvalue`
  versions of Kellogg's sector theorem.
- `Matrix.IsPMatrix.eigenvalue_pos`, `Matrix.IsPMatrix.pos_of_isRoot_charpoly`,
  `Matrix.IsP0Matrix.eigenvalue_nonneg`, `Matrix.IsP0Matrix.nonneg_of_isRoot_charpoly`,
  `Matrix.IsP0Matrix.nonneg_of_hasEigenvalue`: ordered-field eigenvalue positivity and
  nonnegativity.
- `Matrix.exists_isP0Matrix_not_isPMatrix_kellogg_sharp_twoByTwo`,
  `Matrix.exists_not_isP0Matrix_kellogg_violated_twoByTwo`: concrete `2 × 2` sharpness and
  counterexample witnesses.

## References

- R. B. Kellogg, *On complex eigenvalues of M and P matrices*, Numerische Mathematik 19 (1972),
  170–175, `doi:10.1007/bf01402527`.
- D. Hershkowitz and A. Berman, *Localization of the spectra of P- and P₀-matrices*, Linear
  Algebra and its Applications 52–53 (1983), 383–397, `doi:10.1016/0024-3795(83)80025-1`.
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 2.5.9, `doi:10.1017/cbo9780511840371`, ISBN 978-0-521-46713-1.
- A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `doi:10.1137/1.9781611971262`, ISBN 978-0-89871-321-3.

## Tags

Kellogg theorem, eigenvalue sector, P-matrix, P0-matrix, Fiedler-Ptak, matrix spectrum
-/

public section

namespace Matrix

/-! ### Kellogg's eigenvalue sector theorem -/

section Kellogg

private lemma re_map_algebraMap_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (z : ι → ℂ)
    (i : ι) : ((A.map (algebraMap ℝ ℂ) *ᵥ z) i).re = (A *ᵥ fun k ↦ (z k).re) i := by
  simp only [mulVec, dotProduct, map_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Complex.re_ofReal_mul (A i k) (z k)

private lemma im_map_algebraMap_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (z : ι → ℂ)
    (i : ι) : ((A.map (algebraMap ℝ ℂ) *ᵥ z) i).im = (A *ᵥ fun k ↦ (z k).im) i := by
  simp only [mulVec, dotProduct, map_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Complex.im_ofReal_mul (A i k) (z k)

private lemma map_algebraMap_add_smul_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℂ} {z : ι → ℂ} (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (c : ℝ) :
    (A + c • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) *ᵥ z = (μ + (c : ℂ)) • z := by
  have hmap : (A + c • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) + (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext r k
    by_cases hrk : r = k <;> simp [hrk]
  rw [hmap, add_mulVec, smul_mulVec, one_mulVec, heig, add_smul]

private lemma map_algebraMap_sub_smul_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℂ} {z : ι → ℂ} (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (c : ℝ) :
    (A - c • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) *ᵥ z = (μ - (c : ℂ)) • z := by
  simpa [sub_eq_add_neg, neg_smul] using map_algebraMap_add_smul_one_mulVec heig (-c)

private lemma cos_add_int_mul_pi_mul (x y : ℝ) (m : ℤ) :
    Real.cos (x + m * Real.pi) * Real.cos (y + m * Real.pi) = Real.cos x * Real.cos y := by
  rw [Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi, mul_mul_mul_comm, ← mul_zpow]
  norm_num

private lemma cos_mul_cos_sub_nonneg_of_mem_Ico {β ψ : ℝ} (hβ0 : 0 ≤ β) (hβpi : β < Real.pi)
    (hψ0 : 0 < ψ) (hψ2 : ψ < Real.pi / 2) (hno : ¬ (Real.pi / 2 < β ∧ β < Real.pi / 2 + ψ)) :
    0 ≤ Real.cos β * Real.cos (β - ψ) := by
  rcases le_or_gt β (Real.pi / 2) with hle | hgt
  · exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  · have hge : Real.pi / 2 + ψ ≤ β := le_of_not_gt fun hlt ↦ hno ⟨hgt, hlt⟩
    rw [show Real.cos β = -Real.cos (Real.pi - β) by rw [Real.cos_pi_sub, neg_neg],
      show Real.cos (β - ψ) = -Real.cos (Real.pi - (β - ψ)) by rw [Real.cos_pi_sub, neg_neg],
      neg_mul_neg]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

private lemma sum_fin_succ_sub (m : ℕ) (s : Fin (m + 1) → ℝ) :
    (∑ r : Fin m, (s r.succ - s r.castSucc)) = s (Fin.last m) - s 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin m, (s i.castSucc.succ - s i.castSucc.castSucc)) =
      ∑ i : Fin m, (s i.succ.castSucc - s i.castSucc.castSucc) from
        Finset.sum_congr rfl fun _ _ ↦ rfl, ih (fun r ↦ s r.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma exists_cyclic_gap_avoiding_shifts {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i < Real.pi) {ψ : ℝ} (hψ : ψ < Real.pi / Fintype.card ι) :
    ∃ φ : ℝ, ∀ i : ι, ∀ k : ℤ, ¬ (c i + k * Real.pi < φ ∧ φ < c i + k * Real.pi + ψ) := by
  -- Step 1: Sort the representatives `c i ∈ [0, π)` and form the `n` cyclic gaps summing to `π`.
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let f : Fin (m + 1) → ℝ := fun r ↦ c (e r)
  let σ : Equiv.Perm (Fin (m + 1)) := Tuple.sort f
  let s : Fin (m + 1) → ℝ := f ∘ σ
  have hs_mono : Monotone s := Tuple.monotone_sort f
  have hs_bounds : ∀ r, 0 ≤ s r ∧ s r < Real.pi := fun r ↦ hc (e (σ r))
  let g : Fin (m + 1) → ℝ :=
    Fin.lastCases (s 0 + Real.pi - s (Fin.last m)) (fun r : Fin m ↦ s r.succ - s r.castSucc)
  have hsum_g : ∑ r : Fin (m + 1), g r = Real.pi := by
    rw [Fin.sum_univ_castSucc]
    simp only [g, Fin.lastCases_castSucc, Fin.lastCases_last, sum_fin_succ_sub]
    ring
  -- Step 2: By averaging, some cyclic gap strictly exceeds `ψ`; set `φ = s r₀ + ψ`.
  have hex_gap : ∃ r₀ : Fin (m + 1), ψ < g r₀ := by
    by_contra hall
    push Not at hall
    have hle := Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hall r
    rw [hsum_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    rw [hm] at hψ
    exact not_lt_of_ge hle ((lt_div_iff₀' (by exact_mod_cast Nat.succ_pos m)).mp hψ)
  obtain ⟨r₀, hr₀⟩ := hex_gap
  refine ⟨s r₀ + ψ, fun i k ⟨hlt1, hlt2⟩ ↦ ?_⟩
  let r : Fin (m + 1) := σ.symm (e.symm i)
  rw [show c i = s r by simp [s, f, r]] at hlt1 hlt2
  refine Fin.lastCases (motive := fun x ↦ ψ < g x → s x < s r + k * Real.pi →
      s r + k * Real.pi < s x + ψ → False)
      (fun hgap h1 h2 ↦ ?_) (fun (r₁ : Fin m) hgap h1 h2 ↦ ?_) r₀ hr₀ (by linarith) hlt1
  · simp only [g, Fin.lastCases_last] at hgap
    have hk1 : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith [hs_mono (Fin.le_last r)])
      Real.pi_pos.le
    have hk2 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (a := Real.pi)
      (by linarith [hs_mono (Fin.zero_le r)]) Real.pi_pos.le
    have hk1' : 0 < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    omega
  · simp only [g, Fin.lastCases_castSucc] at hgap
    have hk1 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right (a := Real.pi)
      (by linarith [(hs_bounds r).2, (hs_bounds r₁.castSucc).1]) Real.pi_pos.le
    have hk2 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (a := Real.pi)
      (by linarith [(hs_bounds r).1, (hs_bounds r₁.succ).2]) Real.pi_pos.le
    have hk1' : -1 < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    have h_lt1 : r₁.castSucc < r := lt_of_not_ge fun hge ↦ not_lt_of_ge (hs_mono hge) h1
    have h_lt2 : r < r₁.succ := lt_of_not_ge fun hge ↦ not_lt_of_ge (hs_mono hge) (by linarith)
    rw [Fin.lt_def, Fin.val_castSucc] at h_lt1
    rw [Fin.lt_def, Fin.val_succ] at h_lt2
    omega

private lemma re_rot_mul_re_mul_rot {μ z : ℂ} {φ ψ : ℝ} (harg : μ.arg = Real.pi - ψ) :
    (Complex.exp (φ * Complex.I) * z).re * (μ * (Complex.exp (φ * Complex.I) * z)).re =
      -(‖μ‖ * ‖z‖ ^ 2) * (Real.cos (φ + z.arg) * Real.cos (φ + z.arg - ψ)) := by
  let θ : ℝ := z.arg
  have hz_pol : z = ‖z‖ * Complex.exp (θ * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have hμ_pol : μ = ‖μ‖ * Complex.exp (((Real.pi - ψ : ℝ) : ℂ) * Complex.I) := by
    rw [← harg]
    exact (Complex.norm_mul_exp_arg_mul_I μ).symm
  have hrot : (Complex.exp (φ * Complex.I) * z).re = ‖z‖ * Real.cos (φ + θ) := calc
    (Complex.exp (φ * Complex.I) * z).re =
        (Complex.exp (φ * Complex.I) * (‖z‖ * Complex.exp (θ * Complex.I))).re := by
      conv_lhs => rw [hz_pol]
    _ = ((‖z‖ : ℂ) * Complex.exp (((φ + θ : ℝ) : ℂ) * Complex.I)).re := by
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    _ = ‖z‖ * Real.cos (φ + θ) := by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hμrot : (μ * (Complex.exp (φ * Complex.I) * z)).re =
      -‖μ‖ * ‖z‖ * Real.cos (φ + θ - ψ) := calc
    (μ * (Complex.exp (φ * Complex.I) * z)).re =
        ((‖μ‖ : ℂ) * Complex.exp (((Real.pi - ψ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (φ * Complex.I) * (‖z‖ * Complex.exp (θ * Complex.I)))).re := by
      conv_lhs => rw [hz_pol, hμ_pol]
    _ = (((‖μ‖ * ‖z‖ : ℝ) : ℂ) *
          Complex.exp (((φ + θ - ψ + Real.pi : ℝ) : ℂ) * Complex.I)).re := by
      congr 1
      push_cast
      calc
        (‖μ‖ : ℂ) * Complex.exp ((Real.pi - ψ) * Complex.I) *
            (Complex.exp (φ * Complex.I) * (‖z‖ * Complex.exp (θ * Complex.I))) =
          (‖μ‖ * ‖z‖ : ℂ) * (Complex.exp ((Real.pi - ψ) * Complex.I) *
            (Complex.exp (φ * Complex.I) * Complex.exp (θ * Complex.I))) := by ring
        _ = _ := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
    _ = -‖μ‖ * ‖z‖ * Real.cos (φ + θ - ψ) := by
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi]
      ring
  rw [hrot, hμrot]
  ring

private lemma not_isPMatrix_of_eigenvalue_arg_eq_pi_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0)
    (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (him : μ.im ≠ 0) {ψ : ℝ}
    (hψ0 : 0 < ψ) (hψ : ψ < Real.pi / Fintype.card ι) (harg : μ.arg = Real.pi - ψ) : False := by
  -- Step 1: A real matrix with a non-real eigenvalue has dimension `≥ 2`, so `ψ < π / 2`.
  have hcard2 : 2 ≤ Fintype.card ι := by
    by_contra hle1
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    have hrow : (A.map (algebraMap ℝ ℂ) *ᵥ z) i₀ = (A i₀ i₀ : ℂ) * z i₀ := by
      simp only [mulVec, dotProduct, map_apply]
      rw [Finset.sum_eq_single i₀ (fun j _ hne ↦ absurd (Subsingleton.elim j i₀) hne)
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
      rfl
    have heq := congrFun heig i₀
    rw [hrow, Pi.smul_apply, smul_eq_mul] at heq
    rw [mul_right_cancel₀ hi₀ heq.symm, Complex.ofReal_im] at him
    exact him rfl
  have hψ2 : ψ < Real.pi / 2 :=
    hψ.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hcard2))
  -- Step 2: Rotate `z` by a gap-avoiding angle `φ` and take its real part `w ≠ 0`.
  let c : ι → ℝ := fun j ↦ Real.pi * Int.fract ((Real.pi / 2 - (z j).arg) / Real.pi)
  obtain ⟨φ, hφ⟩ := exists_cyclic_gap_avoiding_shifts c (fun _ ↦
    ⟨mul_nonneg Real.pi_pos.le (Int.fract_nonneg _),
      mul_lt_of_lt_one_right Real.pi_pos (Int.fract_lt_one _)⟩) hψ
  let u : ι → ℂ := Complex.exp (φ * Complex.I) • z
  have hu_eig : A.map (algebraMap ℝ ℂ) *ᵥ u = μ • u := by
    dsimp only [u]
    rw [mulVec_smul, heig, smul_comm]
  let w : ι → ℝ := fun j ↦ (u j).re
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hu_re : ∀ j, (u j).re = 0 := fun j ↦ congrFun hw0 j
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
    have huj₀_im : (u j₀).im ≠ 0 := fun him0 ↦
      mul_ne_zero (Complex.exp_ne_zero _) hj₀ (Complex.ext (hu_re j₀) him0)
    have hre_eq := congrArg Complex.re (congrFun hu_eig j₀)
    rw [re_map_algebraMap_mulVec, show (fun k ↦ (u k).re) = 0 from funext hu_re, mulVec_zero,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re, hu_re j₀, mul_zero, zero_sub]
      at hre_eq
    exact mul_ne_zero him huj₀_im (neg_eq_zero.mp hre_eq.symm)
  -- Step 3: Show `w j * (A *ᵥ w) j ≤ 0` for every `j`, contradicting Fiedler–Pták for `A`.
  have hnonpos : ∀ j, w j * (A *ᵥ w) j ≤ 0 := fun j ↦ by
    have hAw : (A *ᵥ w) j = (μ * u j).re := by
      have hre := re_map_algebraMap_mulVec A u j
      rw [congrFun hu_eig j] at hre
      exact hre.symm
    rw [hAw]
    change (Complex.exp (φ * Complex.I) * z j).re *
      (μ * (Complex.exp (φ * Complex.I) * z j)).re ≤ 0
    rw [re_rot_mul_re_mul_rot harg]
    let θ : ℝ := (z j).arg
    let k₀ : ℤ := ⌊(Real.pi / 2 - θ) / Real.pi⌋
    have hcj_eq : Real.pi / 2 - θ = c j + k₀ * Real.pi := by
      dsimp only [c, k₀]
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.pi_ne_zero]
      ring
    let β : ℝ := Real.pi * Int.fract ((φ + θ) / Real.pi)
    let m : ℤ := ⌊(φ + θ) / Real.pi⌋
    have hβ_eq : φ + θ = β + m * Real.pi := by
      dsimp only [β, m]
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.pi_ne_zero]
      ring
    rw [hβ_eq, show β + m * Real.pi - ψ = (β - ψ) + m * Real.pi by ring,
      cos_add_int_mul_pi_mul β (β - ψ) m]
    refine mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (sq_nonneg _)))
      (cos_mul_cos_sub_nonneg_of_mem_Ico (mul_nonneg Real.pi_pos.le (Int.fract_nonneg _))
        (mul_lt_of_lt_one_right Real.pi_pos (Int.fract_lt_one _)) hψ0 hψ2 fun ⟨hb1, hb2⟩ ↦ ?_)
    have hrel : β = φ + Real.pi / 2 - c j - (k₀ + m : ℤ) * Real.pi := by
      push_cast
      linarith [hcj_eq, hβ_eq]
    exact hφ j (k₀ + m) ⟨by linarith [hb1, hrel], by linarith [hb2, hrel]⟩
  obtain ⟨j, hj⟩ := hA.exists_mul_mulVec_pos hw_ne
  exact not_lt_of_ge (hnonpos j) hj

private lemma arg_lt_arg_sub_ofReal_of_im_pos {z : ℂ} (hz : 0 < z.im) {δ : ℝ} (hδ : 0 < δ) :
    z.arg < (z - (δ : ℂ)).arg := by
  let w : ℂ := z - (δ : ℂ)
  have hw_im : w.im = z.im := by simp [w]
  have hz_arg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have hw_arg_pos : 0 < w.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (hw_im ▸ hz.le)) fun h0 ↦
      (hw_im ▸ hz).ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  have hsin_id : ‖z‖ * ‖w‖ * Real.sin (w.arg - z.arg) = δ * z.im := by
    rw [Real.sin_sub]
    calc
      ‖z‖ * ‖w‖ * (Real.sin w.arg * Real.cos z.arg - Real.cos w.arg * Real.sin z.arg) =
          (‖z‖ * Real.cos z.arg) * (‖w‖ * Real.sin w.arg) -
            (‖w‖ * Real.cos w.arg) * (‖z‖ * Real.sin z.arg) := by ring
      _ = z.re * w.im - w.re * z.im := by
        rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
          Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      _ = δ * z.im := by simp [w]; ring
  have hsin_pos : 0 < Real.sin (w.arg - z.arg) :=
    pos_of_mul_pos_right (hsin_id.symm ▸ mul_pos hδ hz)
      (mul_nonneg (norm_nonneg z) (norm_nonneg w))
  by_contra hle
  push Not at hle
  exact not_lt_of_ge
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hle) (by linarith)) hsin_pos

private lemma abs_arg_lt_abs_arg_sub_ofReal_of_im_ne_zero {μ : ℂ} (him : μ.im ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) : |μ.arg| < |(μ - (δ : ℂ)).arg| := by
  rcases lt_or_gt_of_ne him with him_neg | him_pos
  · have him_δ : (μ - (δ : ℂ)).im ≠ 0 := by simpa using him
    have him_conj_pos : 0 < (starRingEnd ℂ μ).im := by simp [him_neg]
    have hlt_conj := arg_lt_arg_sub_ofReal_of_im_pos him_conj_pos hδ
    have hne_pi1 : μ.arg ≠ Real.pi := fun h ↦ him (Complex.arg_eq_pi_iff.mp h).2
    have hne_pi2 : (μ - (δ : ℂ)).arg ≠ Real.pi := fun h ↦ him_δ (Complex.arg_eq_pi_iff.mp h).2
    have habs1 : |(starRingEnd ℂ μ).arg| = |μ.arg| := by
      rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi1, abs_neg]
    have habs2 : |(starRingEnd ℂ (μ - (δ : ℂ))).arg| = |(μ - (δ : ℂ)).arg| := by
      rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hne_pi2, abs_neg]
    rw [show starRingEnd ℂ μ - (δ : ℂ) = starRingEnd ℂ (μ - (δ : ℂ)) by simp] at hlt_conj
    have hpos1 : 0 ≤ (starRingEnd ℂ μ).arg := Complex.arg_nonneg_iff.mpr him_conj_pos.le
    rw [← habs1, ← habs2, abs_of_nonneg hpos1, abs_of_nonneg (hpos1.trans hlt_conj.le)]
    exact hlt_conj
  · have hlt := arg_lt_arg_sub_ofReal_of_im_pos him_pos hδ
    have hpos1 : 0 ≤ μ.arg := Complex.arg_nonneg_iff.mpr him_pos.le
    rwa [abs_of_nonneg hpos1, abs_of_nonneg (hpos1.trans hlt.le)]

private lemma exists_pos_sub_smul_one_isPMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    ∃ δ : ℝ, 0 < δ ∧ (A - δ • (1 : Matrix ι ι ℝ)).IsPMatrix := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hev : ∀ᶠ t : ℝ in nhds 0,
      ∀ s ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
        0 < (A + t • (1 : Matrix ι ι ℝ)).principalMinor s := by
    rw [Finset.eventually_all]
    intro s hs
    have hcont : Continuous fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).principalMinor s := by
      simp_rw [principalMinor_def]
      exact (continuous_matrix fun _ _ ↦
        continuous_const.add (continuous_id.mul continuous_const)).matrix_det
    have hmem : (A + (0 : ℝ) • (1 : Matrix ι ι ℝ)).principalMinor s ∈ Set.Ioi (0 : ℝ) := by
      simpa using hA.principalMinor_pos (Finset.mem_filter.mp hs).2
    exact hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hmem)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr_pos, hr⟩
  refine ⟨r / 2, half_pos hr_pos, fun s hs ↦ ?_⟩
  rw [show A - (r / 2) • (1 : Matrix ι ι ℝ) = A + (-(r / 2)) • (1 : Matrix ι ι ℝ) by
    rw [neg_smul, sub_eq_add_neg]]
  refine hr (y := -(r / 2)) ?_ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos)]
  exact half_lt_self hr_pos

private lemma map_algebraMap_mulVec_conj {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {μ : ℂ}
    {z : ι → ℂ} (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) :
    A.map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ starRingEnd ℂ (z i)) =
      (starRingEnd ℂ μ) • (fun i ↦ starRingEnd ℂ (z i)) := by
  ext i
  simpa [mulVec, dotProduct, map_sum, map_mul] using
    congrArg (starRingEnd ℂ) (congrFun heig i)

private lemma isRoot_charpoly_iff_exists_mulVec {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (M : Matrix ι ι K) (μ : K) :
    M.charpoly.IsRoot μ ↔ ∃ z : ι → K, z ≠ 0 ∧ M *ᵥ z = μ • z := by
  rw [Polynomial.IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  have hdiag : (diagonal fun _ : ι ↦ μ) *ᵥ z = μ • z := funext fun i ↦ mulVec_diagonal _ z i
  rw [sub_mulVec, scalar_apply, hdiag, sub_eq_zero, eq_comm]

section KelloggFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Every complex eigenvalue `μ` of a finite real P-matrix `A` is nonzero. -/
theorem IsPMatrix.eigenvalue_ne_zero (hA : A.IsPMatrix) {μ : ℂ} {z : ι → ℂ} (hz : z ≠ 0)
    (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) : μ ≠ 0 := by
  rintro rfl
  rw [zero_smul] at heig
  have hdet : (A.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hA.det_ne_zero ((algebraMap ℝ ℂ).injective (by simpa using h0))
  exact hz (mulVec_injective_of_det_ne_zero hdet (by simpa using heig))

/-- Any complex eigenvalue `μ` of a real P-matrix `A` with `μ.im = 0` satisfies `0 < μ.re`. -/
theorem IsPMatrix.eigenvalue_re_pos_of_im_eq_zero (hA : A.IsPMatrix) {μ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (him : μ.im = 0) : 0 < μ.re := by
  have hμ_real : μ = (μ.re : ℂ) := Complex.ext rfl him
  have hex_real : ∃ w : ι → ℝ, w ≠ 0 ∧ A *ᵥ w = μ.re • w := by
    by_cases hre : (fun k ↦ (z k).re) ≠ 0
    · refine ⟨fun k ↦ (z k).re, hre, funext fun i ↦ ?_⟩
      have hi := congrArg Complex.re (congrFun heig i)
      rwa [re_map_algebraMap_mulVec, hμ_real, Pi.smul_apply, smul_eq_mul,
        Complex.re_ofReal_mul] at hi
    · push Not at hre
      refine ⟨fun k ↦ (z k).im, fun him0 ↦
        hz (funext fun k ↦ Complex.ext (congrFun hre k) (congrFun him0 k)), funext fun i ↦ ?_⟩
      have hi := congrArg Complex.im (congrFun heig i)
      rwa [im_map_algebraMap_mulVec, hμ_real, Pi.smul_apply, smul_eq_mul,
        Complex.im_ofReal_mul] at hi
  obtain ⟨w, hw_ne, hw_eig⟩ := hex_real
  obtain ⟨i, hi_pos⟩ := hA.exists_mul_mulVec_pos hw_ne
  rw [hw_eig, Pi.smul_apply, smul_eq_mul,
    show w i * (μ.re * w i) = μ.re * (w i * w i) by ring] at hi_pos
  exact pos_of_mul_pos_left hi_pos (mul_self_nonneg (w i))

/-- Every root `μ : ℂ` of `(A.map (algebraMap ℝ ℂ)).charpoly` for a real P-matrix `A` is nonzero. -/
theorem IsPMatrix.ne_zero_of_isRoot_charpoly (hA : A.IsPMatrix) {μ : ℂ}
    (hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ ≠ 0 := by
  obtain ⟨z, hz, heig⟩ := (isRoot_charpoly_iff_exists_mulVec _ _).mp hroot
  exact hA.eigenvalue_ne_zero hz heig

end KelloggFintype

section KelloggSector

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ}

private lemma abs_arg_eigenvalue_le_pi_sub_pi_div_of_im_ne_zero (hA : A.IsPMatrix) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (him : μ.im ≠ 0) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  by_contra hgt
  push Not at hgt
  let ψ : ℝ := Real.pi - |μ.arg|
  have harg_ne_pi : μ.arg ≠ Real.pi := fun hpi ↦ him (Complex.arg_eq_pi_iff.mp hpi).2
  have habs_lt_pi : |μ.arg| < Real.pi := by
    rcases le_or_gt 0 μ.arg with h0 | hneg
    · rw [abs_of_nonneg h0]
      exact lt_of_le_of_ne (Complex.arg_le_pi μ) harg_ne_pi
    · rw [abs_of_neg hneg]
      linarith [Complex.neg_pi_lt_arg μ]
  have hψ0 : 0 < ψ := sub_pos.mpr habs_lt_pi
  have hψ_lt : ψ < Real.pi / Fintype.card ι := by dsimp [ψ]; linarith
  rcases le_or_gt 0 μ.arg with h0 | hneg
  · exact not_isPMatrix_of_eigenvalue_arg_eq_pi_sub hA hz heig him hψ0 hψ_lt
      (by dsimp [ψ]; rw [abs_of_nonneg h0]; ring)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hz' : (fun j ↦ starRingEnd ℂ (z j)) ≠ 0 :=
      fun h0 ↦ hi (RingHom.injective (starRingEnd ℂ) (by simpa using congrFun h0 i))
    have harg_conj : (starRingEnd ℂ μ).arg = Real.pi - ψ := by
      rw [Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h harg_ne_pi]
      dsimp [ψ]
      rw [abs_of_neg hneg]
      ring
    exact not_isPMatrix_of_eigenvalue_arg_eq_pi_sub hA hz' (map_algebraMap_mulVec_conj heig)
      (by simp [him]) hψ0 hψ_lt harg_conj

/-- **Kellogg's eigenvalue sector theorem (strict non-real P-matrix form)**: every non-real complex
eigenvalue `μ` of an `n × n` real P-matrix satisfies `|μ.arg| < π - π / n`. -/
theorem IsPMatrix.abs_arg_eigenvalue_lt_pi_sub_pi_div_of_im_ne_zero (hA : A.IsPMatrix) {μ : ℂ}
    {z : ι → ℂ} (hz : z ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (him : μ.im ≠ 0) :
    |μ.arg| < Real.pi - Real.pi / Fintype.card ι := by
  refine lt_of_le_of_ne (abs_arg_eigenvalue_le_pi_sub_pi_div_of_im_ne_zero hA hz heig him)
    fun heq ↦ ?_
  obtain ⟨δ, hδ_pos, hAδ⟩ := exists_pos_sub_smul_one_isPMatrix hA
  have heig_δ := map_algebraMap_sub_smul_one_mulVec heig δ
  have hle_δ :=
    abs_arg_eigenvalue_le_pi_sub_pi_div_of_im_ne_zero hAδ hz heig_δ (by simpa using him)
  have hlt_abs := abs_arg_lt_abs_arg_sub_ofReal_of_im_ne_zero him hδ_pos
  linarith

/-- **Kellogg's eigenvalue sector theorem (P-matrix form)**: every complex eigenvalue `μ` of an
`n × n` real P-matrix satisfies `|μ.arg| ≤ π - π / n`. -/
theorem IsPMatrix.abs_arg_eigenvalue_le_pi_sub_pi_div (hA : A.IsPMatrix) {μ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  by_cases him : μ.im = 0
  · rw [Complex.arg_eq_zero_iff.mpr ⟨(hA.eigenvalue_re_pos_of_im_eq_zero hz heig him).le, him⟩,
      abs_zero, sub_nonneg]
    exact div_le_self Real.pi_pos.le (by exact_mod_cast Fintype.card_pos (α := ι))
  · exact (hA.abs_arg_eigenvalue_lt_pi_sub_pi_div_of_im_ne_zero hz heig him).le

/-- **Kellogg's eigenvalue sector theorem (P₀-matrix form)**: every nonzero complex eigenvalue `μ`
of an `n × n` real P₀-matrix satisfies `|μ.arg| ≤ π - π / n`. -/
theorem IsP0Matrix.abs_arg_eigenvalue_le_pi_sub_pi_div (hA : A.IsP0Matrix) {μ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (hμ : μ ≠ 0) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  have heig_shift := map_algebraMap_add_smul_one_mulVec heig
  have harg_ne_pi : μ.arg ≠ Real.pi := fun hpi ↦ by
    rcases Complex.arg_eq_pi_iff.mp hpi with ⟨hre_neg, him0⟩
    let ε : ℝ := -μ.re / 2
    have hP : (A + ε • (1 : Matrix ι ι ℝ)).IsPMatrix :=
      (isP0Matrix_iff_forall_add_smul_one_isPMatrix.mp hA) ε (by dsimp [ε]; linarith)
    have hre_pos := hP.eigenvalue_re_pos_of_im_eq_zero hz (heig_shift ε) (by simp [him0])
    simp only [Complex.add_re, Complex.ofReal_re, ε] at hre_pos
    linarith
  have hslit : μ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr ⟨harg_ne_pi, hμ⟩
  let g : ℝ → ℂ := fun ε ↦ μ + (ε : ℂ)
  have hg_cont : Continuous g := continuous_const.add Complex.continuous_ofReal
  have hcont_abs : ContinuousAt (fun w : ℂ ↦ |w.arg|) μ :=
    continuous_abs.continuousAt.comp (Complex.continuousAt_arg hslit)
  have hcomp : ContinuousAt ((fun w : ℂ ↦ |w.arg|) ∘ g) 0 :=
    ContinuousAt.comp (by simpa [g] using hcont_abs) hg_cont.continuousAt
  have htend :
      Filter.Tendsto (fun ε : ℝ ↦ |(g ε).arg|) (nhdsWithin 0 (Set.Ioi 0)) (nhds |μ.arg|) := by
    simpa [Function.comp_def, g] using hcomp.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
  exact ((isP0Matrix_iff_forall_add_smul_one_isPMatrix.mp hA) ε
    hε).abs_arg_eigenvalue_le_pi_sub_pi_div hz (heig_shift ε)

/-- Strict Kellogg sector bound for non-real roots of `(A.map (algebraMap ℝ ℂ)).charpoly`. -/
theorem IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_isRoot_charpoly_of_im_ne_zero (hA : A.IsPMatrix)
    {μ : ℂ} (hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) (him : μ.im ≠ 0) :
    |μ.arg| < Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz, heig⟩ := (isRoot_charpoly_iff_exists_mulVec _ _).mp hroot
  exact hA.abs_arg_eigenvalue_lt_pi_sub_pi_div_of_im_ne_zero hz heig him

/-- Kellogg sector bound for roots of `(A.map (algebraMap ℝ ℂ)).charpoly` of a real P-matrix. -/
theorem IsPMatrix.abs_arg_le_pi_sub_pi_div_of_isRoot_charpoly (hA : A.IsPMatrix) {μ : ℂ}
    (hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz, heig⟩ := (isRoot_charpoly_iff_exists_mulVec _ _).mp hroot
  exact hA.abs_arg_eigenvalue_le_pi_sub_pi_div hz heig

/-- Kellogg sector bound for nonzero roots of `(A.map (algebraMap ℝ ℂ)).charpoly` of a P₀-matrix. -/
theorem IsP0Matrix.abs_arg_le_pi_sub_pi_div_of_isRoot_charpoly (hA : A.IsP0Matrix) {μ : ℂ}
    (hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) (hμ : μ ≠ 0) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz, heig⟩ := (isRoot_charpoly_iff_exists_mulVec _ _).mp hroot
  exact hA.abs_arg_eigenvalue_le_pi_sub_pi_div hz heig hμ

/-- Strict Kellogg sector bound for non-real `Module.End.HasEigenvalue` of a real P-matrix. -/
theorem IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_hasEigenvalue_of_im_ne_zero (hA : A.IsPMatrix)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toLin' μ) (him : μ.im ≠ 0) :
    |μ.arg| < Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  exact hA.abs_arg_eigenvalue_lt_pi_sub_pi_div_of_im_ne_zero hz.2
    (by simpa [toLin'_apply] using hz.apply_eq_smul) him

/-- Kellogg sector bound for `Module.End.HasEigenvalue` of a real P-matrix. -/
theorem IsPMatrix.abs_arg_le_pi_sub_pi_div_of_hasEigenvalue (hA : A.IsPMatrix) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toLin' μ) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  exact hA.abs_arg_eigenvalue_le_pi_sub_pi_div hz.2
    (by simpa [toLin'_apply] using hz.apply_eq_smul)

/-- Kellogg sector bound for nonzero `Module.End.HasEigenvalue` of a real P₀-matrix. -/
theorem IsP0Matrix.abs_arg_le_pi_sub_pi_div_of_hasEigenvalue (hA : A.IsP0Matrix) {μ : ℂ}
    (heig : Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toLin' μ) (hμ : μ ≠ 0) :
    |μ.arg| ≤ Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz⟩ := heig.exists_hasEigenvector
  exact hA.abs_arg_eigenvalue_le_pi_sub_pi_div hz.2
    (by simpa [toLin'_apply] using hz.apply_eq_smul) hμ

end KelloggSector

section KelloggSectorNontrivial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {A : Matrix ι ι ℝ}

/-- **Kellogg's eigenvalue sector theorem (strict P-matrix form)**: for `[Nontrivial ι]`,
every complex eigenvalue `μ` of an `n × n` real P-matrix satisfies `|μ.arg| < π - π / n`. -/
theorem IsPMatrix.abs_arg_eigenvalue_lt_pi_sub_pi_div (hA : A.IsPMatrix) {μ : ℂ} {z : ι → ℂ}
    (hz : z ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ z = μ • z) :
    |μ.arg| < Real.pi - Real.pi / Fintype.card ι := by
  by_cases him : μ.im = 0
  · rw [Complex.arg_eq_zero_iff.mpr ⟨(hA.eigenvalue_re_pos_of_im_eq_zero hz heig him).le, him⟩,
      abs_zero, sub_pos]
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card
    exact div_lt_self Real.pi_pos (by exact_mod_cast hcard)
  · exact hA.abs_arg_eigenvalue_lt_pi_sub_pi_div_of_im_ne_zero hz heig him

/-- Strict Kellogg sector bound for roots of `(A.map (algebraMap ℝ ℂ)).charpoly` of a real P-matrix
with `[Nontrivial ι]`. -/
theorem IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_isRoot_charpoly (hA : A.IsPMatrix) {μ : ℂ}
    (hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    |μ.arg| < Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz, heig⟩ := (isRoot_charpoly_iff_exists_mulVec _ _).mp hroot
  exact hA.abs_arg_eigenvalue_lt_pi_sub_pi_div hz heig

/-- Strict Kellogg sector bound for `Module.End.HasEigenvalue` of a real P-matrix with
`[Nontrivial ι]`. -/
theorem IsPMatrix.abs_arg_lt_pi_sub_pi_div_of_hasEigenvalue (hA : A.IsPMatrix) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toLin' μ) :
    |μ.arg| < Real.pi - Real.pi / Fintype.card ι := by
  obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
  exact hA.abs_arg_eigenvalue_lt_pi_sub_pi_div hz.2
    (by simpa [toLin'_apply] using hz.apply_eq_smul)

end KelloggSectorNontrivial

section KelloggOrdered

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {A : Matrix ι ι R}

private lemma exists_ne_zero_and_mul_mulVec_nonneg_field (hA : A.IsP0Matrix) {x : ι → R}
    (hx : x ≠ 0) : ∃ i : ι, x i ≠ 0 ∧ 0 ≤ x i * (A *ᵥ x) i := by
  by_contra hno
  push Not at hno
  let s : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let q : ι → R := fun i ↦ -(A *ᵥ x) i / x i
  have hq_pos : ∀ i ∈ s, 0 < q i := fun i hi ↦ by
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [show q i = -(x i * (A *ᵥ x) i) / (x i * x i) by simp only [q]; field_simp [hxi]]
    exact div_pos (neg_pos.mpr (hno i hxi)) (mul_self_pos.mpr hxi)
  have hm_pos : 0 < s.inf' hs q := (Finset.lt_inf'_iff hs).mpr hq_pos
  let ε : R := s.inf' hs q / 2
  obtain ⟨i, hi_pos⟩ := (hA.add_diagonal_isPMatrix (d := fun _ ↦ ε)
    fun _ ↦ half_pos hm_pos).exists_mul_mulVec_pos hx
  have hxi : x i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hi_pos
    exact lt_irrefl 0 hi_pos
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
  have hmul_lt : ε * (x i * x i) < -(x i * (A *ᵥ x) i) := by
    have h1 := mul_lt_mul_of_pos_right ((half_lt_self hm_pos).trans_le (Finset.inf'_le q his))
      (mul_self_pos.mpr hxi)
    rwa [show q i * (x i * x i) = -(x i * (A *ᵥ x) i) by simp only [q]; field_simp [hxi]] at h1
  rw [show x i * ((A + diagonal (fun _ ↦ ε)) *ᵥ x) i = x i * (A *ᵥ x) i + ε * (x i * x i) by
    simp [add_mulVec]; ring] at hi_pos
  have h := add_lt_add_left hmul_lt (x i * (A *ᵥ x) i)
  rw [neg_add_cancel, add_comm] at h
  exact lt_asymm hi_pos h

/-- Every eigenvalue `r` (`A *ᵥ x = r • x`, `x ≠ 0`) of a P-matrix over a linearly ordered field is
strictly positive. -/
theorem IsPMatrix.eigenvalue_pos (hA : A.IsPMatrix) {r : R} {x : ι → R} (hx : x ≠ 0)
    (heig : A *ᵥ x = r • x) : 0 < r := by
  obtain ⟨i, hi⟩ := hA.exists_mul_mulVec_pos hx
  rw [heig, Pi.smul_apply, smul_eq_mul, show x i * (r * x i) = r * (x i * x i) by ring] at hi
  exact pos_of_mul_pos_left hi (mul_self_nonneg (x i))

/-- Every root of `A.charpoly` for a P-matrix over a linearly ordered field is strictly positive. -/
theorem IsPMatrix.pos_of_isRoot_charpoly (hA : A.IsPMatrix) {r : R} (hroot : A.charpoly.IsRoot r) :
    0 < r := by
  obtain ⟨x, hx, heig⟩ := (isRoot_charpoly_iff_exists_mulVec A r).mp hroot
  exact hA.eigenvalue_pos hx heig

/-- Every eigenvalue `r` (`A *ᵥ x = r • x`, `x ≠ 0`) of a P₀-matrix over a linearly ordered field
is nonnegative. -/
theorem IsP0Matrix.eigenvalue_nonneg (hA : A.IsP0Matrix) {r : R} {x : ι → R} (hx : x ≠ 0)
    (heig : A *ᵥ x = r • x) : 0 ≤ r := by
  obtain ⟨i, hxi, hle⟩ := exists_ne_zero_and_mul_mulVec_nonneg_field hA hx
  rw [heig, Pi.smul_apply, smul_eq_mul, show x i * (r * x i) = r * (x i * x i) by ring] at hle
  exact nonneg_of_mul_nonneg_left hle (mul_self_pos.mpr hxi)

/-- Every root of `A.charpoly` for a P₀-matrix over a linearly ordered field is nonnegative. -/
theorem IsP0Matrix.nonneg_of_isRoot_charpoly (hA : A.IsP0Matrix) {r : R}
    (hroot : A.charpoly.IsRoot r) : 0 ≤ r := by
  obtain ⟨x, hx, heig⟩ := (isRoot_charpoly_iff_exists_mulVec A r).mp hroot
  exact hA.eigenvalue_nonneg hx heig

/-- Every `Module.End.HasEigenvalue A.toLin' r` of a P₀-matrix over a linearly ordered field is
nonnegative. -/
theorem IsP0Matrix.nonneg_of_hasEigenvalue (hA : A.IsP0Matrix) {r : R}
    (hr : Module.End.HasEigenvalue A.toLin' r) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
  exact hA.eigenvalue_nonneg hx.2 (by simpa [toLin'_apply] using hx.apply_eq_smul)

end KelloggOrdered

end Kellogg

/-! ### Sector-sharpness witnesses -/

section Witnesses

/-- Kellogg-sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`: `Matrix.of ![![0, -1], ![1, 0]]` is a
non-symmetric P₀-matrix that is not a P-matrix, and its complex eigenvalue `Complex.I` achieves
equality `|Complex.I.arg| = Real.pi - Real.pi / Fintype.card (Fin 2)`. -/
theorem exists_isP0Matrix_not_isPMatrix_kellogg_sharp_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsP0Matrix ∧ ¬ A.IsPMatrix ∧ ¬ A.IsSymm ∧
        (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot Complex.I ∧
        |Complex.I.arg| = Real.pi - Real.pi / Fintype.card (Fin 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  have hP0 : A.IsP0Matrix :=
    isP0Matrix_of_forall_exists_ne_zero_and_mul_mulVec_nonneg fun x hx ↦ by
      have hsum : x 0 * (A *ᵥ x) 0 + x 1 * (A *ᵥ x) 1 = 0 := by
        simp [A, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hx0, zero_mul, zero_add] at hsum
        exact ⟨1, hx1, hsum.ge⟩
      · by_cases hx1 : x 1 = 0
        · rw [hx1, zero_mul, add_zero] at hsum
          exact ⟨0, hx0, hsum.ge⟩
        · rcases le_total 0 (x 0 * (A *ᵥ x) 0) with h0 | h0
          · exact ⟨0, hx0, h0⟩
          · exact ⟨1, hx1, by linarith⟩
  have hnP : ¬ A.IsPMatrix := fun hP ↦ by
    have h0 := hP.diag_pos 0
    norm_num [A] at h0
  have hns : ¬ A.IsSymm := fun hs ↦ by
    have h01 := congr_fun₂ hs 0 1
    norm_num [A] at h01
  have hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot Complex.I := by
    rw [isRoot_charpoly_iff_exists_mulVec]
    refine ⟨![1, -Complex.I], fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 0), ?_⟩
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have harg : |Complex.I.arg| = Real.pi - Real.pi / Fintype.card (Fin 2) := by
    rw [Complex.arg_I, abs_of_pos Real.pi_div_two_pos, Fintype.card_fin]
    push_cast
    ring
  exact ⟨A, hP0, hnP, hns, hroot, harg⟩

/-- Nonnegative-entry non-P₀ witness on `Matrix (Fin 2) (Fin 2) ℝ`: `Matrix.of ![![0, 1], ![1, 0]]`
has `det = -1` and complex eigenvalue `-1` violating Kellogg's sector bound. -/
theorem exists_not_isP0Matrix_kellogg_violated_twoByTwo :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 ≤ C i i) ∧ C.det = -1 ∧ ¬ C.IsP0Matrix ∧
        (C.map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) ∧
        Real.pi - Real.pi / Fintype.card (Fin 2) < |(-1 : ℂ).arg| := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hentry : ∀ i j : Fin 2, 0 ≤ C i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [C]
  have hdet : C.det = -1 := by
    rw [det_fin_two]
    norm_num [C]
  have hnP0 : ¬ C.IsP0Matrix := fun hP0 ↦ by linarith [hP0.det_nonneg]
  have hroot : (C.map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) := by
    rw [isRoot_charpoly_iff_exists_mulVec]
    refine ⟨![1, -1], fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 0), ?_⟩
    ext i
    fin_cases i <;> simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  have harg : Real.pi - Real.pi / Fintype.card (Fin 2) < |(-1 : ℂ).arg| := by
    rw [Complex.arg_neg_one, abs_of_pos Real.pi_pos, Fintype.card_fin]
    push_cast
    linarith [Real.pi_pos]
  exact ⟨C, hentry, fun i ↦ hentry i i, hdet, hnP0, hroot, harg⟩

end Witnesses

end Matrix
