/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.LocalResolvent
public import PaperLib.Probability.RandomMatrixUniversality.SubgaussianMatrix

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Matrix

/-!
# Entrywise Local Semicircle Law for Sub-Gaussian Wigner Matrices

Downward vertical grid bootstrap under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) proving the entrywise local semicircle law
`‖(A - z • 1)⁻¹ a b - δ_{ab} m_{sc}(z)‖ ≤ m ^ (-β)` uniformly on a spectral box
`|Re z| ≤ C_E m ^ γ + C_0`, `m ^ (-1 + α) ≤ Im z ≤ η_max` together with the Euclidean
operator-norm bound `‖A‖ ≤ 12 m ^ (κ / 2)`, with arbitrary polynomial failure probability
`m ^ (-D)`, for sub-Gaussian Hermitian Wigner matrices with variance proxy `K ≤ m ^ (-1 + κ)`.

## Main results

* `PaperLib.ProbabilityTheory.exists_entrywise_local_semicircle_law`: general parameterized
  probabilistic entrywise local semicircle law and operator-norm bound for any exponents
  `κ ≥ 0`, `α ∈ (0, 1]`, `β > 0`, `0 ≤ γ < β` satisfying `4 * β < α - 2 * κ`.
* `PaperLib.ProbabilityTheory.exists_localResolventBound_prob`: specialization yielding
  `ProbabilityTheory.HasLocalResolventBound` on the standard dyadic parameter window.

## References

* T. Tao and V. Vu, *Random matrices: Universality of local eigenvalue statistics*,
  Acta Math. 206 (2011), 127–204, §3. DOI: `10.1007/s11511-011-0061-3`.
* L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
  Adv. Math. 229 (2012), 1435–1515, §3. DOI: `10.1016/j.aim.2011.12.010`.
* L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *Spectral statistics of Erdős–Rényi graphs I:
  Local semicircle law*, Ann. Probab. 41 (2013), 2279–2375. DOI: `10.1214/11-aop734`.
* L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  28, AMS, 2017. DOI: `10.1090/cln/028`.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS, 2012.
  DOI: `10.1090/gsm/132`.
-/

noncomputable section

open Complex MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace PaperLib.ProbabilityTheory

/-! ### Probabilistic entrywise local semicircle law via downward grid bootstrap -/

section Bootstrap

private abbrev mSc (z : ℂ) : ℂ :=
  MeasureTheory.resolventTransform (TauCeti.Probability.semicircleReal 0 1) z

private abbrev minorMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ :=
  A.submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m) ((↑) : {a : Fin m // a ≠ i} → Fin m)

private abbrev colVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    {a : Fin m // a ≠ i} → ℂ :=
  fun k ↦ A k.1 i

private lemma card_subtype_ne {m : ℕ} (i : Fin m) :
    Fintype.card {a : Fin m // a ≠ i} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private lemma rpow_mul_self_eq {x a : ℝ} (hx : 0 < x) : x ^ a * x = x ^ (a + 1) :=
  (Real.rpow_add_one hx.ne' a).symm

private lemma self_mul_rpow_eq {x a : ℝ} (hx : 0 < x) : x * x ^ a = x ^ (1 + a) := by
  rw [mul_comm, rpow_mul_self_eq hx, add_comm]

private lemma rpow_sq_eq {x a : ℝ} (hx : 0 ≤ x) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast (x ^ a) 2, ← Real.rpow_mul hx, mul_comm]; norm_num

private lemma rpow_div_rpow_eq {x a b : ℝ} (hx : 0 < x) : x ^ a / x ^ b = x ^ (a - b) :=
  (Real.rpow_sub hx a b).symm

private lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun M : Matrix ι ι ℂ ↦ M⁻¹) := by
  have heq : (fun M : Matrix ι ι ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

private lemma isSubgaussianWignerMatrix_mono_K {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {K K' : ℝ≥0} {c_v : ℝ} {A : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hA : IsSubgaussianWignerMatrix A P K c_v) (hK : K ≤ K') :
    IsSubgaussianWignerMatrix A P K' c_v := by
  rw [isSubgaussianWignerMatrix_def] at hA ⊢
  refine ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, fun i j hij ↦ ?_, fun i j hij ↦ ?_, hA.2.2.2.2.2.2⟩
  · exact ⟨(hA.2.2.2.2.1 i j hij).integrable_exp_mul, fun t ↦
      ((hA.2.2.2.2.1 i j hij).mgf_le t).trans (Real.exp_le_exp.mpr (by
        have hle : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK
        gcongr))⟩
  · exact ⟨(hA.2.2.2.2.2.1 i j hij).integrable_exp_mul, fun t ↦
      ((hA.2.2.2.2.2.1 i j hij).mgf_le t).trans (Real.exp_le_exp.mpr (by
        have hle : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK
        gcongr))⟩

private lemma norm_minor_diag_le_three {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {Λ : ℝ}
    (hR : ∀ a b : Fin m, ‖(A - z • 1)⁻¹ a b - (if a = b then mSc z else 0)‖ ≤ Λ)
    (hΛ_half : Λ ≤ ‖mSc z‖ / 2) (hΛ_sq : Λ ^ 2 ≤ ‖mSc z‖ / 2)
    (i : Fin m) (j : {a : Fin m // a ≠ i}) :
    ‖(minorMat A i - z • 1)⁻¹ j j‖ ≤ 3 := by
  set R := (A - z • 1)⁻¹
  set R' := (minorMat A i - z • 1)⁻¹
  have hΛ_nn : 0 ≤ Λ := (norm_nonneg _).trans (hR i i)
  have hRii_ge : ‖mSc z‖ / 2 ≤ ‖R i i‖ := by
    have h1 := norm_sub_norm_le (mSc z) (R i i)
    have h2 : ‖mSc z - R i i‖ ≤ Λ := by
      rw [norm_sub_rev]; simpa only [↓reduceIte] using hR i i
    linarith
  have hRii_pos : 0 < ‖R i i‖ :=
    lt_of_lt_of_le (half_pos (norm_pos_iff.mpr (resolventTransform_semicircleReal_ne_zero hz)))
      hRii_ge
  have hRii_ne : R i i ≠ 0 := norm_pos_iff.mp hRii_pos
  have hRjj_le : ‖R j.1 j.1‖ ≤ 2 := by
    have h1 : ‖R j.1 j.1 - mSc z‖ ≤ Λ := by simpa only [↓reduceIte] using hR j.1 j.1
    have htri : ‖R j.1 j.1‖ ≤ ‖R j.1 j.1 - mSc z‖ + ‖mSc z‖ := by
      simpa [sub_add_cancel] using norm_add_le (R j.1 j.1 - mSc z) (mSc z)
    linarith [norm_resolventTransform_semicircleReal_lt_one hz]
  have hRji_le : ‖R j.1 i‖ ≤ Λ := by simpa only [j.2, ↓reduceIte, sub_zero] using hR j.1 i
  have hRij_le : ‖R i j.1‖ ≤ Λ := by simpa only [j.2.symm, ↓reduceIte, sub_zero] using hR i j.1
  have hminor := hA.inv_sub_smul_one_apply_minor hz.ne' i j j
  have hoff_ji : R j.1 i = -(R i i * (R' *ᵥ colVec A i) j) :=
    hA.inv_sub_smul_one_apply_offDiag_eq_minor hz.ne' i j
  have hoff_ij : R i j.1 = -(R i i * (star (colVec A i) ᵥ* R') j) := by
    have hconj : R i j.1 = star ((A - conj z • 1)⁻¹ j.1 i) := by
      have h1 := congrFun (congrFun (hA.conjTranspose_inv_sub_smul_one z) j.1) i
      simpa [R, Matrix.conjTranspose_apply] using congrArg star h1
    have hcz : (conj z).im ≠ 0 := by simp [hz.ne']
    have hoff_c := hA.inv_sub_smul_one_apply_offDiag_eq_minor hcz i j
    have hRii_c : star ((A - conj z • 1)⁻¹ i i) = R i i := by
      have h1 := congrFun (congrFun (hA.conjTranspose_inv_sub_smul_one z) i) i
      simpa [R, Matrix.conjTranspose_apply] using (congrArg star h1).symm
    have hR'_c : (minorMat A i - conj z • 1)⁻¹ = R'ᴴ :=
      ((hA.submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m)).conjTranspose_inv_sub_smul_one z).symm
    rw [hconj, hoff_c, star_neg, star_mul', hRii_c, hR'_c]
    congr 1; congr 1
    change star (∑ k : {a : Fin m // a ≠ i}, R'ᴴ j k * A k.1 i) =
      ∑ k : {a : Fin m // a ≠ i}, star (A k.1 i) * R' k j
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [star_mul', Matrix.conjTranspose_apply, star_star, mul_comm]
  have hprod : R j.1 i * R i j.1 = R i i * (R i i *
      ((R' *ᵥ colVec A i) j * (star (colVec A i) ᵥ* R') j)) := by
    rw [hoff_ji, hoff_ij]; ring
  have hsub_eq : R' j j = R j.1 j.1 - R j.1 i * R i j.1 / R i i := by
    have h1 : R j.1 j.1 - R' j j = R j.1 i * R i j.1 / R i i := by
      rw [hprod, mul_div_cancel_left₀ _ hRii_ne]; linear_combination hminor
    linear_combination -h1
  have hdiv_le : ‖R j.1 i * R i j.1 / R i i‖ ≤ 1 := by
    rw [norm_div, norm_mul, div_le_one hRii_pos]
    calc ‖R j.1 i‖ * ‖R i j.1‖ ≤ Λ * Λ := by gcongr
      _ = Λ ^ 2 := (sq Λ).symm
      _ ≤ ‖mSc z‖ / 2 := hΛ_sq
      _ ≤ ‖R i i‖ := hRii_ge
  rw [hsub_eq]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma norm_schurFluctuation_le_of_bounds {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (v : Fin m → ℝ) {c_v t : ℝ} (i : Fin m)
    (hdiag : ‖A i i‖ ≤ t)
    (hmin_diag : ∀ k : {a : Fin m // a ≠ i}, ‖(minorMat A i - z • 1)⁻¹ k k‖ ≤ 3)
    (hquad : ‖star (colVec A i) ⬝ᵥ ((minorMat A i - z • 1)⁻¹ *ᵥ colVec A i) -
        ∑ k : {a : Fin m // a ≠ i}, (minorMat A i - z • 1)⁻¹ k k * (v k.1 : ℂ)‖ ≤ t)
    (hvar : ∑ j ∈ Finset.univ.erase i, |v j - (m : ℝ)⁻¹| ≤ c_v / m)
    (hcv_le : 3 * (c_v / m) ≤ t) (hmz_le : ((m : ℝ) * z.im)⁻¹ ≤ t) :
    ‖A.schurFluctuation 1 z i‖ ≤ 4 * t := by
  set R' := (minorMat A i - z • 1)⁻¹
  set aCol := colVec A i
  set mA : ℂ := (m : ℂ)⁻¹ * (A - z • 1)⁻¹.trace
  set mA' : ℂ := (m : ℂ)⁻¹ * R'.trace
  have htr_sum : ∑ k : {a : Fin m // a ≠ i}, R' k k * ((m : ℝ)⁻¹ : ℂ) = mA' := by
    rw [← Finset.sum_mul, mul_comm]; simp [mA', Matrix.trace]
  have hvar_sum : ‖∑ k : {a : Fin m // a ≠ i}, R' k k * ((v k.1 : ℂ) - ((m : ℝ)⁻¹ : ℂ))‖ ≤
      3 * (c_v / m) := by
    calc ‖∑ k : {a : Fin m // a ≠ i}, R' k k * ((v k.1 : ℂ) - ((m : ℝ)⁻¹ : ℂ))‖
        ≤ ∑ k : {a : Fin m // a ≠ i}, ‖R' k k‖ * ‖((v k.1 - (m : ℝ)⁻¹ : ℝ) : ℂ)‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [norm_mul, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast]
      _ ≤ ∑ k : {a : Fin m // a ≠ i}, 3 * |v k.1 - (m : ℝ)⁻¹| := Finset.sum_le_sum fun k _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hmin_diag k) (abs_nonneg _)
      _ = 3 * ∑ j ∈ Finset.univ.erase i, |v j - (m : ℝ)⁻¹| := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun (k : {a : Fin m // a ≠ i}) _ ↦ k.1)
              (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
      _ ≤ 3 * (c_v / m) := by gcongr
  have htr_diff : ‖mA' - mA‖ ≤ ((m : ℝ) * z.im)⁻¹ := by
    simpa [mA', mA, R', Fintype.card_fin] using hA.norm_normalized_minor_trace_sub_le hz i
  have hdecomp : A.schurFluctuation 1 z i =
      A i i - (star aCol ⬝ᵥ (R' *ᵥ aCol) - ∑ k, R' k k * (v k.1 : ℂ)) -
      (∑ k, R' k k * ((v k.1 : ℂ) - ((m : ℝ)⁻¹ : ℂ))) - (mA' - mA) := by
    rw [Matrix.schurFluctuation_def]
    simp only [NNReal.coe_one, ofReal_one, one_mul, Fintype.card_fin]
    have hsplit : ∑ k : {a : Fin m // a ≠ i}, R' k k * ((v k.1 : ℂ) - ((m : ℝ)⁻¹ : ℂ)) =
        (∑ k : {a : Fin m // a ≠ i}, R' k k * (v k.1 : ℂ)) - mA' := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, htr_sum]
    rw [hsplit]
    change A i i - (star aCol ⬝ᵥ (R' *ᵥ aCol) - mA) = _
    ring
  rw [hdecomp]
  have h1 := norm_sub_le (A i i - (star aCol ⬝ᵥ (R' *ᵥ aCol) - ∑ k, R' k k * (v k.1 : ℂ)) -
      ∑ k, R' k k * ((v k.1 : ℂ) - ((m : ℝ)⁻¹ : ℂ))) (mA' - mA)
  have h2 := norm_sub_le (A i i - (star aCol ⬝ᵥ (R' *ᵥ aCol) - ∑ k, R' k k * (v k.1 : ℂ)))
      (∑ k, R' k k * ((v k.1 : ℂ) - ((m : ℝ)⁻¹ : ℂ)))
  have h3 := norm_sub_le (A i i) (star aCol ⬝ᵥ (R' *ᵥ aCol) - ∑ k, R' k k * (v k.1 : ℂ))
  linarith

private lemma norm_semicircleResidual_le_of_diag_le_two {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {t : ℝ}
    (ht : 0 ≤ t) (hRii : ∀ i : Fin m, ‖(A - z • 1)⁻¹ i i‖ ≤ 2)
    (heps : ∀ i : Fin m, ‖A.schurFluctuation 1 z i‖ ≤ t) :
    ‖semicircleResidual 0 1 z (((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)‖ ≤ 2 * t := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  have heq := hA.semicircleResidual_normalized_trace_eq 1 hz.ne'
  simp only [Fintype.card_fin] at heq
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ i : Fin (m' + 1), A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i‖ ≤
      ((m' + 1 : ℕ) : ℝ) * (2 * t) := by
    calc ‖∑ i : Fin (m' + 1), A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i‖
        ≤ ∑ i : Fin (m' + 1), ‖A.schurFluctuation 1 z i‖ * ‖(A - z • 1)⁻¹ i i‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ _i : Fin (m' + 1), (t * 2) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (heps i) (hRii i) (norm_nonneg _) ht
      _ = ((m' + 1 : ℕ) : ℝ) * (2 * t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm_pos : (0 : ℝ) < (m' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m')
  calc ((m' + 1 : ℕ) : ℝ)⁻¹ * ‖∑ i : Fin (m' + 1), A.schurFluctuation 1 z i * (A - z • 1)⁻¹ i i‖
      ≤ ((m' + 1 : ℕ) : ℝ)⁻¹ * (((m' + 1 : ℕ) : ℝ) * (2 * t)) := by gcongr
    _ = 2 * t := by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

private lemma exp_neg_rpow_le_rpow {C₀ σ D : ℝ} (hC₀ : 0 ≤ C₀) (hσ : 0 < σ) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      C₀ * (m : ℝ) ^ 9 * Real.exp (-((m : ℝ) ^ σ / 16384)) ≤ (m : ℝ) ^ (-D) := by
  let p : ℕ := Nat.ceil ((D + 10) / σ)
  have hp_ge : D + 10 ≤ (p : ℝ) * σ := (div_le_iff₀ hσ).mp (Nat.le_ceil _)
  let C : ℕ := Nat.ceil (C₀ * (Nat.factorial p : ℝ) * (16384 : ℝ) ^ p) + 2
  refine ⟨C, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by
    have : 2 ≤ m := le_trans (Nat.le_add_left 2 _) hm
    exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by
    have : 1 ≤ m := le_trans (by dsimp only [C]; omega) hm
    exact_mod_cast this
  set x : ℝ := (m : ℝ) ^ σ / 16384
  have hx_pos : 0 < x := by positivity
  have hexp_neg : Real.exp (-x) ≤ (Nat.factorial p : ℝ) / x ^ p := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos p),
      one_mul, mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mp
      (Real.pow_div_factorial_le_exp x hx_pos.le p)
  have hx_pow : x ^ p = (m : ℝ) ^ ((p : ℝ) * σ) / (16384 : ℝ) ^ p := by
    rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ σ) p, ← Real.rpow_mul hm_pos.le, mul_comm]
  have hstep1 : Real.exp (-x) ≤
      (Nat.factorial p : ℝ) * (16384 : ℝ) ^ p * (m : ℝ) ^ (-(D + 10)) := by
    refine hexp_neg.trans ?_
    rw [hx_pow, div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)) (by positivity)
  have hC_le : C₀ * (Nat.factorial p : ℝ) * (16384 : ℝ) ^ p ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_trans (Nat.le_add_right _ 2) hm))
  calc C₀ * (m : ℝ) ^ 9 * Real.exp (-x)
      ≤ C₀ * (m : ℝ) ^ 9 * ((Nat.factorial p : ℝ) * (16384 : ℝ) ^ p * (m : ℝ) ^ (-(D + 10))) := by
        gcongr
    _ = (C₀ * (Nat.factorial p : ℝ) * (16384 : ℝ) ^ p) *
          ((m : ℝ) ^ ((9 : ℕ) : ℝ) * (m : ℝ) ^ (-(D + 10))) := by
        rw [Real.rpow_natCast]; ring
    _ ≤ (m : ℝ) * ((m : ℝ) ^ ((9 : ℕ) : ℝ) * (m : ℝ) ^ (-(D + 10))) := by gcongr
    _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (9 - (D + 10)) := by
        rw [Real.rpow_one, ← Real.rpow_add hm_pos]; push_cast; ring_nf
    _ = (m : ℝ) ^ (-D) := by rw [← Real.rpow_add hm_pos]; congr 1; ring

private lemma rpow_ge_const_eventually {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → B ≤ (m : ℝ) ^ α := by
  let B' := max B 1
  let m₀ : ℕ := Nat.ceil (B' ^ α⁻¹) + 1
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hB'_pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hm_ge : B' ^ α⁻¹ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_trans (Nat.le_add_right _ 1) hm))
  calc B ≤ B' := le_max_left B 1
    _ = (B' ^ α⁻¹) ^ α := by
        rw [← Real.rpow_mul hB'_pos.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    _ ≤ (m : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hB'_pos.le _) hm_ge hα.le

/-- Non-asymptotic pointwise concentration bound for diagonal entries, leave-one-out quadratic
forms, and leave-one-out linear forms of a sub-Gaussian Hermitian Wigner matrix at an arbitrary
spectral parameter `z` with `0 < z.im` and arbitrary thresholds `t_d, t_c ≥ 0`. -/
private lemma prob_bad_point_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m) {c_v t_d t_c : ℝ}
    (htd : 0 ≤ t_d) (htc : 0 ≤ t_c)
    {K : ℝ≥0} (hK_pos : 0 < (K : ℝ)) {A : Ω → Matrix (Fin m) (Fin m) ℂ}
    (hA : IsSubgaussianWignerMatrix A P K c_v) {z : ℂ} (hη_pos : 0 < z.im) :
    let Gmin (i : Fin m) : Set (Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ) :=
      {B | B.IsHermitian ∧ ∀ a, ‖(B - z • 1)⁻¹ a a‖ ≤ 3}
    let badDiag := ⋃ i : Fin m, {ω | t_d ≤ ‖A ω i i‖}
    let badQuad := ⋃ i : Fin m, {ω |
      minorMat (A ω) i ∈ Gmin i ∧
      t_c ≤ ‖star (colVec (A ω) i) ⬝ᵥ ((minorMat (A ω) i - z • 1)⁻¹ *ᵥ colVec (A ω) i) -
        ∑ k : {a : Fin m // a ≠ i},
          (minorMat (A ω) i - z • 1)⁻¹ k k * ((∫ ω', ‖A ω' k.1 i‖ ^ 2 ∂P : ℝ) : ℂ)‖}
    let badLin := ⋃ i : Fin m, ⋃ j : {a : Fin m // a ≠ i}, {ω |
      minorMat (A ω) i ∈ Gmin i ∧
      t_c ≤ ‖((minorMat (A ω) i - z • 1)⁻¹ *ᵥ colVec (A ω) i) j‖}
    P.real (badDiag ∪ badQuad ∪ badLin) ≤
      2 * (m : ℝ) * Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) +
      4 * (m : ℝ) * Real.exp
        (-(t_c ^ 2 * z.im) / (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c)) +
      4 * (m : ℝ) ^ 2 * Real.exp (-(t_c ^ 2 * z.im) / (12 * (K : ℝ))) := by
  intro Gmin badDiag badQuad badLin
  have hA_def := (isSubgaussianWignerMatrix_def A P K c_v).mp hA
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hGmin_meas (i : Fin m) : MeasurableSet (Gmin i) := by
    have hHerm : MeasurableSet {B : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ |
        B.IsHermitian} := by
      have heq : {B : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ | B.IsHermitian} =
          ⋂ a, ⋂ b, {B | star (B b a) = B a b} := by
        ext B; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h a b ↦ h.apply a b, fun h ↦ by ext a b; exact h a b⟩
      rw [heq]
      refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
      exact measurableSet_eq_fun (continuous_star.measurable.comp
        ((measurable_pi_apply a).comp (measurable_pi_apply b)))
        ((measurable_pi_apply b).comp (measurable_pi_apply a))
    have hInv : Measurable fun B : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ↦
        (B - z • 1)⁻¹ := measurable_matrix_inv.comp (measurable_id.sub measurable_const)
    have hBnd : MeasurableSet {B : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ |
        ∀ a, ‖(B - z • 1)⁻¹ a a‖ ≤ 3} := by
      have heq : {B : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ |
          ∀ a, ‖(B - z • 1)⁻¹ a a‖ ≤ 3} = ⋂ a, {B | ‖(B - z • 1)⁻¹ a a‖ ≤ 3} := by ext B; simp
      rw [heq]
      refine MeasurableSet.iInter fun a ↦
        measurableSet_le (continuous_norm.measurable.comp
          ((measurable_pi_apply a).comp ((measurable_pi_apply a).comp hInv))) measurable_const
    exact hHerm.inter hBnd
  have hMin_meas (i : Fin m) : Measurable (fun ω ↦ minorMat (A ω) i) :=
    Matrix.measurable_iff.mpr fun a b ↦ hA_def.2.1 a.1 b.1
  have hCol_meas (i : Fin m) : Measurable (fun ω ↦ colVec (A ω) i) :=
    measurable_pi_iff.mpr fun k ↦ hA_def.2.1 k.1 i
  -- Diagonal bound
  have hDiag_i (i : Fin m) : P.real {ω | t_d ≤ ‖A ω i i‖} ≤
      2 * Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) := by
    have him0 (ω : Ω) : (A ω i i).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using (hA_def.1 ω).apply i i)
    have hnorm_eq (ω : Ω) : ‖A ω i i‖ = |(A ω i i).re| := by
      rw [Complex.norm_def, Complex.normSq_apply, him0 ω]; simp [Real.sqrt_mul_self_eq_abs]
    have hsub : {ω | t_d ≤ ‖A ω i i‖} ⊆
        {ω | t_d ≤ (A ω i i).re} ∪ {ω | t_d ≤ (-(fun ω ↦ (A ω i i).re)) ω} := by
      intro ω hω; simpa only [mem_ofPred_eq, hnorm_eq ω, mem_union, Pi.neg_apply, le_abs] using hω
    have hsg := hA.entry_hasSubgaussianMGF_re i i
    calc P.real {ω | t_d ≤ ‖A ω i i‖}
        ≤ P.real {ω | t_d ≤ (A ω i i).re} + P.real {ω | t_d ≤ (-(fun ω ↦ (A ω i i).re)) ω} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) + Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) :=
          add_le_add (hsg.measure_ge_le htd) (hsg.neg.measure_ge_le htd)
      _ = 2 * Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) := by ring
  -- Quadratic form bound
  have hQuad_i (i : Fin m) :
      P.real {ω | minorMat (A ω) i ∈ Gmin i ∧
        t_c ≤ ‖star (colVec (A ω) i) ⬝ᵥ ((minorMat (A ω) i - z • 1)⁻¹ *ᵥ colVec (A ω) i) -
          ∑ k : {a : Fin m // a ≠ i},
            (minorMat (A ω) i - z • 1)⁻¹ k k * ((∫ ω', ‖A ω' k.1 i‖ ^ 2 ∂P : ℝ) : ℂ)‖} ≤
        4 * Real.exp
          (-(t_c ^ 2 * z.im) / (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c)) := by
    let v : {a : Fin m // a ≠ i} → ℝ := fun k ↦ ∫ ω', ‖A ω' k.1 i‖ ^ 2 ∂P
    let S := {p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
        ({a : Fin m // a ≠ i} → ℂ) |
      t_c ≤ ‖star p.2 ⬝ᵥ ((p.1 - z • 1)⁻¹ *ᵥ p.2) -
        ∑ k : {a : Fin m // a ≠ i}, (p.1 - z • 1)⁻¹ k k * (v k : ℂ)‖}
    have hS : MeasurableSet S := by
      have hInv : Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
          ({a : Fin m // a ≠ i} → ℂ) ↦ (p.1 - z • 1)⁻¹) :=
        measurable_matrix_inv.comp (measurable_fst.sub measurable_const)
      have hQuad_m : Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
          ({a : Fin m // a ≠ i} → ℂ) ↦ star p.2 ⬝ᵥ ((p.1 - z • 1)⁻¹ *ᵥ p.2)) := by
        change Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
            ({a : Fin m // a ≠ i} → ℂ) ↦
          ∑ a, star (p.2 a) * ∑ b, (p.1 - z • 1)⁻¹ a b * p.2 b)
        refine Finset.measurable_sum _ fun a _ ↦ ?_
        have h1 : Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
            ({a : Fin m // a ≠ i} → ℂ) ↦ star (p.2 a)) :=
          continuous_star.measurable.comp ((measurable_pi_apply a).comp measurable_snd)
        exact h1.mul (Finset.measurable_sum _ fun b _ ↦
          ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp hInv)).mul
            ((measurable_pi_apply b).comp measurable_snd))
      have hTr_m : Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
          ({a : Fin m // a ≠ i} → ℂ) ↦
          ∑ k : {a : Fin m // a ≠ i}, (p.1 - z • 1)⁻¹ k k * (v k : ℂ)) :=
        Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp ((measurable_pi_apply k).comp hInv)).mul measurable_const
      exact measurableSet_le measurable_const (continuous_norm.measurable.comp (hQuad_m.sub hTr_m))
    refine indepFun_measureReal_and_le (hMin_meas i) (hCol_meas i) (hA.indepFun_minor_col i) hS
      (hGmin_meas i) (by positivity) fun B hB ↦ ?_
    have hHW := measureReal_norm_quadForm_sub_ge_le_of_subgaussian
      (B := (B - z • 1)⁻¹) (X := fun (k : {a : Fin m // a ≠ i}) ω ↦ A ω k.1 i)
      (hA.col_iIndepFun i) (hA.col_indepFun_re_im i)
      (fun k ↦ hA.entry_hasSubgaussianMGF_re k.1 i)
      (fun k ↦ hA.entry_hasSubgaussianMGF_im k.1 i) htc
    refine hHW.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hHS : ∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2 ≤
        3 * (m : ℝ) / z.im := by
      have hrow (a : {a : Fin m // a ≠ i}) :
          ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2 ≤ 3 / z.im := by
        have hward := hB.1.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hη_pos.ne') a
        simp only [RCLike.im_eq_complex_im] at hward; rw [hward]
        exact div_le_div_of_nonneg_right
          ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hB.2 a))) hη_pos.le
      calc ∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2
          ≤ ∑ _a : {a : Fin m // a ≠ i}, (3 / z.im) := Finset.sum_le_sum fun a _ ↦ hrow a
        _ = (Fintype.card {a : Fin m // a ≠ i} : ℝ) * (3 / z.im) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (3 / z.im) := by
            gcongr
            have hcard : Fintype.card {a : Fin m // a ≠ i} ≤ m := by rw [card_subtype_ne]; omega
            exact_mod_cast hcard
        _ = 3 * (m : ℝ) / z.im := by ring
    have hOp : ‖(B - z • 1)⁻¹‖ ≤ (z.im)⁻¹ := by
      simpa [abs_of_pos hη_pos] using
        hB.1.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hη_pos.ne')
    have hDen_le : 4 * (1024 * (K : ℝ) ^ 2 *
          (∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2) +
        8 * (K : ℝ) * ‖(B - z • 1)⁻¹‖ * t_c) ≤
        (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c) / z.im := by
      have hS1 : 1024 * (K : ℝ) ^ 2 *
          (∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2) ≤
          1024 * (K : ℝ) ^ 2 * (3 * (m : ℝ) / z.im) := by gcongr
      have hS2 : 8 * (K : ℝ) * ‖(B - z • 1)⁻¹‖ * t_c ≤ 8 * (K : ℝ) * (z.im)⁻¹ * t_c := by gcongr
      have hEq : 4 * (1024 * (K : ℝ) ^ 2 * (3 * (m : ℝ) / z.im) +
          8 * (K : ℝ) * (z.im)⁻¹ * t_c) =
          (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c) / z.im := by
        field_simp; ring
      linarith
    have hDen_pos : 0 < 4 * (1024 * (K : ℝ) ^ 2 *
          (∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2) +
        8 * (K : ℝ) * ‖(B - z • 1)⁻¹‖ * t_c) := by
      have hcard : 0 < Fintype.card {a : Fin m // a ≠ i} := by rw [card_subtype_ne]; omega
      obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp hcard
      have hrow_pos : 0 < ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ k₀ b‖ ^ 2 := by
        have hward := hB.1.sum_norm_inv_sub_smul_one_apply_sq
          (z := z) (by simpa using hη_pos.ne') k₀
        have him_pos := hB.1.im_inv_sub_smul_one_apply_self_pos (z := z) (by simpa using hη_pos) k₀
        simp only [RCLike.im_eq_complex_im] at hward him_pos
        rw [hward]; exact div_pos him_pos hη_pos
      have hF_pos : 0 < ∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i},
          ‖(B - z • 1)⁻¹ a b‖ ^ 2 :=
        lt_of_lt_of_le hrow_pos (Finset.single_le_sum (f := fun a ↦
          ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
      have h2_nn : 0 ≤ 8 * (K : ℝ) * ‖(B - z • 1)⁻¹‖ * t_c := by positivity
      positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    calc t_c ^ 2 * z.im / (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c)
        = t_c ^ 2 / ((12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c) / z.im) := by
          field_simp
      _ ≤ t_c ^ 2 / (4 * (1024 * (K : ℝ) ^ 2 *
          (∑ a : {a : Fin m // a ≠ i}, ∑ b : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ a b‖ ^ 2) +
          8 * (K : ℝ) * ‖(B - z • 1)⁻¹‖ * t_c)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hDen_pos hDen_le
  -- Linear form bound
  have hLin_ij (i : Fin m) (j : {a : Fin m // a ≠ i}) :
      P.real {ω | minorMat (A ω) i ∈ Gmin i ∧
        t_c ≤ ‖((minorMat (A ω) i - z • 1)⁻¹ *ᵥ colVec (A ω) i) j‖} ≤
        4 * Real.exp (-(t_c ^ 2 * z.im) / (12 * (K : ℝ))) := by
    let S := {p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
        ({a : Fin m // a ≠ i} → ℂ) | t_c ≤ ‖((p.1 - z • 1)⁻¹ *ᵥ p.2) j‖}
    have hS : MeasurableSet S := by
      have hInv : Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
          ({a : Fin m // a ≠ i} → ℂ) ↦ (p.1 - z • 1)⁻¹) :=
        measurable_matrix_inv.comp (measurable_fst.sub measurable_const)
      have hLin_m : Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
          ({a : Fin m // a ≠ i} → ℂ) ↦ ((p.1 - z • 1)⁻¹ *ᵥ p.2) j) := by
        change Measurable (fun p : Matrix {a : Fin m // a ≠ i} {a : Fin m // a ≠ i} ℂ ×
            ({a : Fin m // a ≠ i} → ℂ) ↦ ∑ k, (p.1 - z • 1)⁻¹ j k * p.2 k)
        exact Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hInv)).mul
            ((measurable_pi_apply k).comp measurable_snd)
      exact measurableSet_le measurable_const (continuous_norm.measurable.comp hLin_m)
    refine indepFun_measureReal_and_le (hMin_meas i) (hCol_meas i) (hA.indepFun_minor_col i) hS
      (hGmin_meas i) (by positivity) fun B hB ↦ ?_
    have hL := measureReal_norm_sum_mul_ge_le_of_subgaussian
      (v := fun k : {a : Fin m // a ≠ i} ↦ (B - z • 1)⁻¹ j k)
      (X := fun (k : {a : Fin m // a ≠ i}) ω ↦ A ω k.1 i)
      (hA.col_iIndepFun i) (hA.col_indepFun_re_im i)
      (fun k ↦ hA.entry_hasSubgaussianMGF_re k.1 i)
      (fun k ↦ hA.entry_hasSubgaussianMGF_im k.1 i) htc
    refine hL.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hrow : ∑ k : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ j k‖ ^ 2 ≤ 3 / z.im := by
      have hward := hB.1.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hη_pos.ne') j
      simp only [RCLike.im_eq_complex_im] at hward; rw [hward]
      exact div_le_div_of_nonneg_right
        ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hB.2 j))) hη_pos.le
    have hrow_pos : 0 < ∑ k : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ j k‖ ^ 2 := by
      have hward := hB.1.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hη_pos.ne') j
      have him_pos := hB.1.im_inv_sub_smul_one_apply_self_pos (z := z) (by simpa using hη_pos) j
      simp only [RCLike.im_eq_complex_im] at hward him_pos
      rw [hward]; exact div_pos him_pos hη_pos
    have hDen_le : 4 * (K : ℝ) * ∑ k : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ j k‖ ^ 2 ≤
        12 * (K : ℝ) / z.im :=
      (mul_le_mul_of_nonneg_left hrow (by positivity)).trans_eq (by ring)
    rw [neg_div, neg_div, neg_le_neg_iff]
    calc t_c ^ 2 * z.im / (12 * (K : ℝ))
        = t_c ^ 2 / (12 * (K : ℝ) / z.im) := by field_simp
      _ ≤ t_c ^ 2 / (4 * (K : ℝ) * ∑ k : {a : Fin m // a ≠ i}, ‖(B - z • 1)⁻¹ j k‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDen_le
  -- Combine all three union bounds
  have h1 : P.real badDiag ≤ 2 * (m : ℝ) * Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) := by
    calc P.real badDiag
        ≤ ∑ i : Fin m, P.real {ω | t_d ≤ ‖A ω i i‖} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin m, (2 * Real.exp (-t_d ^ 2 / (2 * (K : ℝ)))) :=
          Finset.sum_le_sum fun i _ ↦ hDiag_i i
      _ = 2 * (m : ℝ) * Real.exp (-t_d ^ 2 / (2 * (K : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : P.real badQuad ≤ 4 * (m : ℝ) * Real.exp
      (-(t_c ^ 2 * z.im) / (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c)) := by
    calc P.real badQuad
        ≤ ∑ i : Fin m, P.real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin m, (4 * Real.exp
            (-(t_c ^ 2 * z.im) / (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c))) :=
          Finset.sum_le_sum fun i _ ↦ hQuad_i i
      _ = 4 * (m : ℝ) * Real.exp
            (-(t_c ^ 2 * z.im) / (12288 * (K : ℝ) ^ 2 * (m : ℝ) + 32 * (K : ℝ) * t_c)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h3 : P.real badLin ≤ 4 * (m : ℝ) ^ 2 * Real.exp (-(t_c ^ 2 * z.im) / (12 * (K : ℝ))) := by
    calc P.real badLin
        ≤ ∑ i : Fin m, P.real (⋃ j : {a : Fin m // a ≠ i}, _) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin m, ∑ j : {a : Fin m // a ≠ i}, P.real _ :=
          Finset.sum_le_sum fun i _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin m, ∑ _j : {a : Fin m // a ≠ i},
            (4 * Real.exp (-(t_c ^ 2 * z.im) / (12 * (K : ℝ)))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hLin_ij i j
      _ ≤ ∑ _i : Fin m, (m : ℝ) * (4 * Real.exp (-(t_c ^ 2 * z.im) / (12 * (K : ℝ)))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card {a : Fin m // a ≠ i} : ℝ) ≤ m := by
            have : Fintype.card {a : Fin m // a ≠ i} ≤ m := by rw [card_subtype_ne]; omega
            exact_mod_cast this
          gcongr
      _ = 4 * (m : ℝ) ^ 2 * Real.exp (-(t_c ^ 2 * z.im) / (12 * (K : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h12 : P.real (badDiag ∪ badQuad) ≤ P.real badDiag + P.real badQuad :=
    measureReal_union_le badDiag badQuad
  exact (measureReal_union_le _ _).trans (by linarith)

private def GoodAtPoint {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → Fin m → ℝ)
    (t : ℝ) (z : ℂ) : Prop :=
  (∀ i : Fin m, ‖A i i‖ ≤ t) ∧
  ∀ i : Fin m, (∀ a : {a : Fin m // a ≠ i}, ‖(minorMat A i - z • 1)⁻¹ a a‖ ≤ 3) →
    ‖star (colVec A i) ⬝ᵥ ((minorMat A i - z • 1)⁻¹ *ᵥ colVec A i) -
      ∑ k : {a : Fin m // a ≠ i}, (minorMat A i - z • 1)⁻¹ k k * (v i k.1 : ℂ)‖ ≤ t ∧
    ∀ k : {a : Fin m // a ≠ i}, ‖((minorMat A i - z • 1)⁻¹ *ᵥ colVec A i) k‖ ≤ t

private def StepInv {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (θ β : ℝ) (z : ℂ) : Prop :=
  let δ₀ : ℝ := 8 * (m : ℝ) ^ (-θ)
  ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤ 5 * Real.sqrt δ₀ ∧
  (4 * Real.sqrt δ₀ < ‖semicircleStabilityDenom 0 1 z‖ →
    ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤
      2 * δ₀ / ‖semicircleStabilityDenom 0 1 z‖) ∧
  ∀ a b : Fin m,
    ‖(A - z • 1)⁻¹ a b - (if a = b then mSc z else 0)‖ ≤ (m : ℝ) ^ (-β) / 2

private lemma sqrt_eight_rpow_bounds {m : ℕ} (hm : 4 ≤ m) {θ : ℝ} :
    2 * (m : ℝ) ^ (-(θ / 2)) ≤ Real.sqrt (8 * (m : ℝ) ^ (-θ)) ∧
    Real.sqrt (8 * (m : ℝ) ^ (-θ)) ≤ 3 * (m : ℝ) ^ (-(θ / 2)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsq : ((m : ℝ) ^ (-(θ / 2))) ^ 2 = (m : ℝ) ^ (-θ) := by
    rw [rpow_sq_eq hm_pos.le]; congr 1; ring
  have hpos : 0 < (m : ℝ) ^ (-θ) := Real.rpow_pos_of_pos hm_pos _
  refine ⟨(Real.le_sqrt (by positivity) (by positivity)).mpr ?_,
    (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩⟩ <;> (rw [mul_pow, hsq]; linarith)

private lemma bootstrap_schur_le {m : ℕ} (hm : 4 ≤ m) {α θ c_v : ℝ}
    (hθ_le : θ ≤ α) (hm_cv : 3 * c_v ≤ (m : ℝ) ^ (1 - θ))
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (v : Fin m → Fin m → ℝ)
    (hvar : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |v i j - (m : ℝ)⁻¹| ≤ c_v / m)
    {z : ℂ} (hη : (m : ℝ) ^ (-1 + α) ≤ z.im) (hgood : GoodAtPoint A v ((m : ℝ) ^ (-θ)) z)
    (hmin : ∀ i : Fin m, ∀ a : {a : Fin m // a ≠ i}, ‖(minorMat A i - z • 1)⁻¹ a a‖ ≤ 3) :
    ∀ i : Fin m, ‖A.schurFluctuation 1 z i‖ ≤ 4 * (m : ℝ) ^ (-θ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hz : 0 < z.im := (Real.rpow_pos_of_pos hm_pos _).trans_le hη
  have hcv : 3 * (c_v / m) ≤ (m : ℝ) ^ (-θ) := by
    rw [mul_div_assoc', div_le_iff₀ hm_pos]
    refine hm_cv.trans_eq ?_; rw [rpow_mul_self_eq hm_pos]; congr 1; ring
  have hmz : ((m : ℝ) * z.im)⁻¹ ≤ (m : ℝ) ^ (-θ) := by
    calc ((m : ℝ) * z.im)⁻¹ ≤ ((m : ℝ) * (m : ℝ) ^ (-1 + α))⁻¹ := by gcongr
      _ = (m : ℝ) ^ (-α) := by
          rw [self_mul_rpow_eq hm_pos, ← Real.rpow_neg hm_pos.le]; congr 1; ring
      _ ≤ (m : ℝ) ^ (-θ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  intro i
  exact norm_schurFluctuation_le_of_bounds hA hz (v i) i
    (hgood.1 i) (hmin i) ((hgood.2 i (hmin i)).1) (hvar i) hcv hmz

private lemma bootstrap_entrywise_of_trace {m : ℕ} (hm : 4 ≤ m) {α β θ c_v : ℝ}
    (hβ : 0 < β) (hθ_le : θ ≤ α) (hβ_lt : 2 * β < θ)
    (hm_ζ : (256 : ℝ) ≤ (m : ℝ) ^ (θ / 2 - β)) (hm_cv : 3 * c_v ≤ (m : ℝ) ^ (1 - θ))
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (v : Fin m → Fin m → ℝ)
    (hvar : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |v i j - (m : ℝ)⁻¹| ≤ c_v / m)
    {z : ℂ} (hη : (m : ℝ) ^ (-1 + α) ≤ z.im) (hgood : GoodAtPoint A v ((m : ℝ) ^ (-θ)) z)
    (hmin : ∀ i : Fin m, ∀ a : {a : Fin m // a ≠ i}, ‖(minorMat A i - z • 1)⁻¹ a a‖ ≤ 3)
    (hmA_bound : ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤
      5 * Real.sqrt (8 * (m : ℝ) ^ (-θ))) :
    ∀ a b : Fin m,
      ‖(A - z • 1)⁻¹ a b - (if a = b then mSc z else 0)‖ ≤ (m : ℝ) ^ (-β) / 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hz : 0 < z.im := (Real.rpow_pos_of_pos hm_pos _).trans_le hη
  have hΛ_pos : 0 < (m : ℝ) ^ (-β) := Real.rpow_pos_of_pos hm_pos _
  have hΛ_le1 : (m : ℝ) ^ (-β) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
  have hm_neg_ζ : (m : ℝ) ^ (-(θ / 2 - β)) ≤ 1 / 256 := by
    rw [Real.rpow_neg hm_pos.le, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hm_ζ
  have hm_half_eq : (m : ℝ) ^ (-(θ / 2)) = (m : ℝ) ^ (-(θ / 2 - β)) * (m : ℝ) ^ (-β) := by
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hm_half_le_Λ : 38 * (m : ℝ) ^ (-(θ / 2)) ≤ (m : ℝ) ^ (-β) / 2 := by
    rw [hm_half_eq]; nlinarith
  have hm_half_le_half : 19 * (m : ℝ) ^ (-(θ / 2)) ≤ 1 / 2 := by
    have : (m : ℝ) ^ (-(θ / 2)) ≤ 1 / 256 := by rw [hm_half_eq]; nlinarith
    linarith
  have htc_le_half : (m : ℝ) ^ (-θ) ≤ (m : ℝ) ^ (-(θ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have hsqrt_le := (sqrt_eight_rpow_bounds hm (θ := θ)).2
  have heps := bootstrap_schur_le hm hθ_le hm_cv hA v hvar hη hgood hmin
  have hdiag_le (i : Fin m) : ‖(A - z • 1)⁻¹ i i - mSc z‖ ≤ (m : ℝ) ^ (-β) / 2 := by
    have hsmall : ‖((Fintype.card (Fin m) : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ +
          ‖A.schurFluctuation 1 z i‖ ≤ 19 * (m : ℝ) ^ (-(θ / 2)) := by
      simp only [Fintype.card_fin]; linarith [heps i, hsqrt_le, htc_le_half]
    linarith [hA.norm_inv_sub_smul_one_apply_self_sub_semicircle_le hz i
      (hsmall.trans hm_half_le_half)]
  intro a b
  by_cases hab : a = b
  · subst hab; simpa only [↓reduceIte] using hdiag_le a
  · simp only [hab, ↓reduceIte, sub_zero]
    have hRbb_le : ‖(A - z • 1)⁻¹ b b‖ ≤ 2 := by
      have htri : ‖(A - z • 1)⁻¹ b b‖ ≤ ‖(A - z • 1)⁻¹ b b - mSc z‖ + ‖mSc z‖ := by
        simpa [sub_add_cancel] using norm_add_le ((A - z • 1)⁻¹ b b - mSc z) (mSc z)
      linarith [hdiag_le b, norm_resolventTransform_semicircleReal_lt_one hz]
    rw [hA.inv_sub_smul_one_apply_offDiag_eq_minor hz.ne' b ⟨a, hab⟩, norm_neg, norm_mul]
    have hlin := (hgood.2 b (hmin b)).2 ⟨a, hab⟩
    calc ‖(A - z • 1)⁻¹ b b‖ * ‖((minorMat A b - z • 1)⁻¹ *ᵥ colVec A b) ⟨a, hab⟩‖
        ≤ 2 * (m : ℝ) ^ (-θ) := mul_le_mul hRbb_le hlin (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (m : ℝ) ^ (-(θ / 2)) := by gcongr
      _ ≤ (m : ℝ) ^ (-β) / 2 := by linarith [Real.rpow_nonneg hm_pos.le (-(θ / 2))]

private lemma bootstrap_base_step {m : ℕ} (hm : 4 ≤ m) {α β θ η_top c_v : ℝ}
    (hα_le : α ≤ 1) (hβ : 0 < β) (hθ_le : θ ≤ α) (hβ_lt : 2 * β < θ) (hη_top : 2 ≤ η_top)
    (hm_ζ : (256 : ℝ) ≤ (m : ℝ) ^ (θ / 2 - β)) (hm_cv : 3 * c_v ≤ (m : ℝ) ^ (1 - θ))
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (v : Fin m → Fin m → ℝ)
    (hvar : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |v i j - (m : ℝ)⁻¹| ≤ c_v / m)
    {E : ℝ} (hgood : GoodAtPoint A v ((m : ℝ) ^ (-θ)) ((E : ℂ) + (η_top : ℂ) * Complex.I)) :
    StepInv A θ β ((E : ℂ) + (η_top : ℂ) * Complex.I) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set z : ℂ := (E : ℂ) + (η_top : ℂ) * Complex.I
  set δ₀ : ℝ := 8 * (m : ℝ) ^ (-θ)
  have hz_im : z.im = η_top := by simp [z]
  have hz : 0 < z.im := by rw [hz_im]; linarith
  have hη : (m : ℝ) ^ (-1 + α) ≤ z.im := by
    have h1 : (m : ℝ) ^ (-1 + α) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
    linarith
  have hinv_ηtop : η_top⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hη_top
  have hmin (i : Fin m) (a : {a : Fin m // a ≠ i}) : ‖(minorMat A i - z • 1)⁻¹ a a‖ ≤ 3 := by
    have hop := (hA.submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m)).l2_opNorm_inv_sub_smul_one_le
      (z := z) (by simpa using hz.ne')
    rw [RCLike.im_eq_complex_im, hz_im, abs_of_pos (by linarith : (0 : ℝ) < η_top)] at hop
    exact ((Matrix.norm_apply_le_l2_opNorm _ a a).trans hop).trans (by linarith)
  have hRii (i : Fin m) : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 := by
    have hop := hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
    rw [RCLike.im_eq_complex_im, hz_im, abs_of_pos (by linarith : (0 : ℝ) < η_top)] at hop
    exact ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hop).trans (by linarith)
  have heps := bootstrap_schur_le hm hθ_le hm_cv hA v hvar hη hgood hmin
  have hres : ‖semicircleResidual 0 1 z (((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace)‖ ≤ δ₀ :=
    (norm_semicircleResidual_le_of_diag_le_two (by omega) hA hz (by positivity) hRii heps).trans_eq
      (by dsimp only [δ₀]; ring)
  have hmA_im : 0 ≤ (((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace).im := by
    rw [show (((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace) =
        (((m : ℝ)⁻¹ : ℝ) : ℂ) * (A - z • 1)⁻¹.trace by simp, Complex.im_ofReal_mul]
    refine mul_nonneg (inv_nonneg.mpr hm_pos.le) ?_
    change 0 ≤ (∑ i : Fin m, (A - z • 1)⁻¹ i i).im
    rw [Complex.im_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simpa [RCLike.im_eq_complex_im] using
      (hA.im_inv_sub_smul_one_apply_self_pos (z := z) (by simpa using hz) i).le
  have hstab1 : ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤ δ₀ / 2 := by
    have h1 := norm_sub_resolventTransform_semicircleReal_le_div_im (a := 0) (v := 1) hz hmA_im
    rw [hz_im] at h1
    exact h1.trans ((div_le_div_of_nonneg_right hres (by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hη_top))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le_sqrt : δ₀ ≤ Real.sqrt δ₀ := by
    have hm_neg_ζ : (m : ℝ) ^ (-(θ / 2 - β)) ≤ 1 / 256 := by
      rw [Real.rpow_neg hm_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hm_ζ
    have hδ1 : δ₀ ≤ 1 := by
      have : (m : ℝ) ^ (-θ) ≤ (m : ℝ) ^ (-(θ / 2 - β)) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
      dsimp only [δ₀]; linarith
    exact (Real.le_sqrt hδ₀_pos.le hδ₀_pos.le).mpr (by nlinarith)
  have hbound1 : ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤ 5 * Real.sqrt δ₀ := by linarith
  have hbound2 : 4 * Real.sqrt δ₀ < ‖semicircleStabilityDenom 0 1 z‖ →
      ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤
        2 * δ₀ / ‖semicircleStabilityDenom 0 1 z‖ := fun hD ↦ by
    have hhalf : ((1 : ℝ≥0) : ℝ) * ‖((m : ℂ)⁻¹) * (A - z • 1)⁻¹.trace - mSc z‖ ≤
        ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
      simp only [NNReal.coe_one, one_mul]; linarith
    exact (norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz
      hhalf).trans (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _))
  exact ⟨hbound1, hbound2,
    bootstrap_entrywise_of_trace hm hβ hθ_le hβ_lt hm_ζ hm_cv hA v hvar hη hgood hmin hbound1⟩

private lemma bootstrap_ind_step {m : ℕ} (hm : 4 ≤ m) {α β γ θ C_E C_0 η_top c_v : ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hθ_le : θ ≤ α) (hβ_lt : 2 * β < θ)
    (hC0 : 0 ≤ C_0) (hη_top : 2 ≤ η_top)
    (hm_ζ : (256 : ℝ) ≤ (m : ℝ) ^ (θ / 2 - β))
    (hm_box : 2 * (C_E + C_0 + η_top + 1) ≤ (m : ℝ) ^ (β - γ))
    (hm_cv : 3 * c_v ≤ (m : ℝ) ^ (1 - θ))
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (v : Fin m → Fin m → ℝ)
    (hvar : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |v i j - (m : ℝ)⁻¹| ≤ c_v / m)
    {E η₁ η₂ : ℝ} (hE : |E| ≤ C_E * (m : ℝ) ^ γ + C_0)
    (hη₂_ge : (m : ℝ) ^ (-1 + α) ≤ η₂) (hη_le : η₂ ≤ η₁) (hη₁_le : η₁ ≤ η_top)
    (hη_diff : η₁ - η₂ ≤ ((m : ℝ) ^ 3)⁻¹)
    (hPrev : StepInv A θ β ((E : ℂ) + (η₁ : ℂ) * Complex.I))
    (hgood : GoodAtPoint A v ((m : ℝ) ^ (-θ)) ((E : ℂ) + (η₂ : ℂ) * Complex.I)) :
    StepInv A θ β ((E : ℂ) + (η₂ : ℂ) * Complex.I) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_ge4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  set η₀ : ℝ := (m : ℝ) ^ (-1 + α)
  set δ₀ : ℝ := 8 * (m : ℝ) ^ (-θ)
  set Λ : ℝ := (m : ℝ) ^ (-β)
  set z₁ : ℂ := (E : ℂ) + (η₁ : ℂ) * Complex.I
  set z₂ : ℂ := (E : ℂ) + (η₂ : ℂ) * Complex.I
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hm_pos _
  have hη₁_ge : η₀ ≤ η₁ := hη₂_ge.trans hη_le
  have hη₁_pos : 0 < η₁ := hη₀_pos.trans_le hη₁_ge
  have hη₂_pos : 0 < η₂ := hη₀_pos.trans_le hη₂_ge
  have hz₁_im : z₁.im = η₁ := by simp [z₁]
  have hz₂_im : z₂.im = η₂ := by simp [z₂]
  have hz₁ : 0 < z₁.im := by rw [hz₁_im]; exact hη₁_pos
  have hz₂ : 0 < z₂.im := by rw [hz₂_im]; exact hη₂_pos
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hΛ_le1 : Λ ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
  have hlip_small : 2 * (m : ℝ) ^ (-1 - 2 * α) ≤ (m : ℝ) ^ (-(θ / 2)) / 2 := by
    have h1 : (m : ℝ) ^ (-1 - 2 * α) = (m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-2 * α) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have h2 : (m : ℝ) ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm_ge4
    have h3 : (m : ℝ) ^ (-2 * α) ≤ (m : ℝ) ^ (-(θ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    rw [h1]
    linarith [mul_le_mul h2 h3 (Real.rpow_nonneg hm_pos.le _) (by norm_num)]
  have hm_half_le_Λ : 38 * (m : ℝ) ^ (-(θ / 2)) ≤ Λ / 2 := by
    have hm_neg_ζ : (m : ℝ) ^ (-(θ / 2 - β)) ≤ 1 / 256 := by
      rw [Real.rpow_neg hm_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hm_ζ
    have h5 : (m : ℝ) ^ (-(θ / 2)) = (m : ℝ) ^ (-(θ / 2 - β)) * Λ := by
      dsimp only [Λ]; rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [h5]; nlinarith [Real.rpow_pos_of_pos hm_pos (-β)]
  have hz_dist : ‖z₂ - z₁‖ ≤ ((m : ℝ) ^ 3)⁻¹ := by
    have hsub : z₂ - z₁ = ((η₂ - η₁ : ℝ) : ℂ) * Complex.I := by
      dsimp only [z₁, z₂]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonpos (by linarith)]
    linarith
  have hinv_η_prod : η₂⁻¹ * ((m : ℝ) ^ 3)⁻¹ * η₁⁻¹ ≤ (m : ℝ) ^ (-1 - 2 * α) := by
    calc η₂⁻¹ * ((m : ℝ) ^ 3)⁻¹ * η₁⁻¹
        ≤ η₀⁻¹ * ((m : ℝ) ^ 3)⁻¹ * η₀⁻¹ := by gcongr
      _ = (m : ℝ) ^ (-1 - 2 * α) := by
          dsimp only [η₀]
          rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast (m : ℝ) 3,
            ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
          congr 1; push_cast; ring
  have hR_lip (a b : Fin m) :
      ‖(A - z₂ • 1)⁻¹ a b - (A - z₁ • 1)⁻¹ a b‖ ≤ (m : ℝ) ^ (-1 - 2 * α) := by
    have h1 := (Matrix.norm_apply_le_l2_opNorm ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) a b).trans
      (hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter (z := z₂) (w := z₁)
        (by simpa using hz₂.ne') (by simpa using hz₁.ne'))
    simp only [Matrix.sub_apply, RCLike.im_eq_complex_im, hz₁_im, hz₂_im,
      abs_of_pos (hη₀_pos.trans_le hη₁_ge), abs_of_pos (hη₀_pos.trans_le hη₂_ge)] at h1
    exact h1.trans ((by gcongr : η₂⁻¹ * ‖z₂ - z₁‖ * η₁⁻¹ ≤
      η₂⁻¹ * ((m : ℝ) ^ 3)⁻¹ * η₁⁻¹).trans hinv_η_prod)
  have hmSc_lip : ‖mSc z₂ - mSc z₁‖ ≤ (m : ℝ) ^ (-1 - 2 * α) := by
    have h1 := norm_resolventTransform_sub_le (μ := TauCeti.Probability.semicircleReal 0 1)
      hz₂.ne' hz₁.ne'
    rw [probReal_univ, mul_one, hz₁_im, hz₂_im,
      abs_of_pos (hη₀_pos.trans_le hη₁_ge), abs_of_pos (hη₀_pos.trans_le hη₂_ge)] at h1
    refine h1.trans ?_
    rw [show ‖z₂ - z₁‖ / (η₂ * η₁) = η₂⁻¹ * ‖z₂ - z₁‖ * η₁⁻¹ by ring]
    exact (by gcongr : η₂⁻¹ * ‖z₂ - z₁‖ * η₁⁻¹ ≤
      η₂⁻¹ * ((m : ℝ) ^ 3)⁻¹ * η₁⁻¹).trans hinv_η_prod
  have hmA_lip : ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - ((m : ℂ)⁻¹) * (A - z₁ • 1)⁻¹.trace‖ ≤
      (m : ℝ) ^ (-1 - 2 * α) := by
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    change (m : ℝ)⁻¹ * ‖∑ i : Fin m, (A - z₂ • 1)⁻¹ i i - ∑ i : Fin m, (A - z₁ • 1)⁻¹ i i‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((A - z₂ • 1)⁻¹ i i - (A - z₁ • 1)⁻¹ i i)‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖(A - z₂ • 1)⁻¹ i i - (A - z₁ • 1)⁻¹ i i‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (m : ℝ) ^ (-1 - 2 * α) := by
            gcongr with i _; exact hR_lip i i
      _ = (m : ℝ) ^ (-1 - 2 * α) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  -- Crude entrywise bound ≤ Λ at z₂
  have hR2_crude (a b : Fin m) :
      ‖(A - z₂ • 1)⁻¹ a b - (if a = b then mSc z₂ else 0)‖ ≤ Λ := by
    have htri : ‖(A - z₂ • 1)⁻¹ a b - (if a = b then mSc z₂ else 0)‖ ≤
        ‖(A - z₂ • 1)⁻¹ a b - (A - z₁ • 1)⁻¹ a b‖ +
        ‖(A - z₁ • 1)⁻¹ a b - (if a = b then mSc z₁ else 0)‖ +
        ‖(if a = b then mSc z₁ else 0) - (if a = b then mSc z₂ else 0)‖ := by
      have h1 := norm_add_le
        ((A - z₂ • 1)⁻¹ a b - (A - z₁ • 1)⁻¹ a b)
        ((A - z₁ • 1)⁻¹ a b - (if a = b then mSc z₂ else 0))
      have h2 := norm_add_le
        ((A - z₁ • 1)⁻¹ a b - (if a = b then mSc z₁ else 0))
        ((if a = b then mSc z₁ else 0) - (if a = b then mSc z₂ else 0))
      rw [sub_add_sub_cancel] at h1 h2; linarith
    have h3 : ‖(if a = b then mSc z₁ else 0) - (if a = b then mSc z₂ else 0)‖ ≤
        (m : ℝ) ^ (-1 - 2 * α) := by
      split_ifs
      · rw [norm_sub_rev]; exact hmSc_lip
      · simp only [sub_self, norm_zero]; positivity
    have h4 : 2 * (m : ℝ) ^ (-1 - 2 * α) ≤ Λ / 2 := by
      linarith [hlip_small, hm_half_le_Λ, Real.rpow_nonneg hm_pos.le (-(θ / 2))]
    linarith [hPrev.2.2 a b, hR_lip a b]
  -- Minor diagonal ≤ 3 at z₂
  have hmSc2_low : Λ ≤ ‖mSc z₂‖ / 2 := by
    have hz2_le : ‖z₂‖ ≤ C_E * (m : ℝ) ^ γ + C_0 + η_top := by
      have h1 : ‖z₂‖ ≤ ‖(E : ℂ)‖ + ‖(η₂ : ℂ) * Complex.I‖ := norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos (hη₀_pos.trans_le hη₂_ge)] at h1
      linarith
    have hmγ_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ γ :=
      (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hm_ge1 hγ)
    have hden : 2 * (‖z₂‖ + 1) ≤ (m : ℝ) ^ β := by
      have hC_le : C_0 + η_top + 1 ≤ (C_0 + η_top + 1) * (m : ℝ) ^ γ :=
        le_mul_of_one_le_right (by linarith) hmγ_ge1
      have h1 : 2 * (‖z₂‖ + 1) ≤ 2 * (C_E + C_0 + η_top + 1) * (m : ℝ) ^ γ := by linarith
      calc 2 * (‖z₂‖ + 1) ≤ 2 * (C_E + C_0 + η_top + 1) * (m : ℝ) ^ γ := h1
        _ ≤ (m : ℝ) ^ (β - γ) * (m : ℝ) ^ γ := by gcongr
        _ = (m : ℝ) ^ β := by rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hinv := inv_norm_add_one_le_norm_resolventTransform_semicircleReal hz₂
    have h3 : Λ ≤ (2 * (‖z₂‖ + 1))⁻¹ := by
      dsimp only [Λ]; rw [Real.rpow_neg hm_pos.le]; exact inv_anti₀ (by positivity) hden
    rw [mul_inv, inv_eq_one_div (2 : ℝ)] at h3; linarith
  have hΛ_sq_le : Λ ^ 2 ≤ ‖mSc z₂‖ / 2 := by
    have hΛ_nn : 0 ≤ Λ := Real.rpow_nonneg hm_pos.le _
    exact ((sq Λ).symm ▸ mul_le_of_le_one_left hΛ_nn hΛ_le1).trans hmSc2_low
  have hmin2 (i : Fin m) (a : {a : Fin m // a ≠ i}) : ‖(minorMat A i - z₂ • 1)⁻¹ a a‖ ≤ 3 :=
    norm_minor_diag_le_three hA hz₂ hR2_crude hmSc2_low hΛ_sq_le i a
  have hRii2 (i : Fin m) : ‖(A - z₂ • 1)⁻¹ i i‖ ≤ 2 := by
    have h1 : ‖(A - z₂ • 1)⁻¹ i i - mSc z₂‖ ≤ Λ := by simpa only [↓reduceIte] using hR2_crude i i
    have htri : ‖(A - z₂ • 1)⁻¹ i i‖ ≤ ‖(A - z₂ • 1)⁻¹ i i - mSc z₂‖ + ‖mSc z₂‖ := by
      simpa [sub_add_cancel] using norm_add_le ((A - z₂ • 1)⁻¹ i i - mSc z₂) (mSc z₂)
    linarith [norm_resolventTransform_semicircleReal_lt_one hz₂]
  have heps2 := bootstrap_schur_le hm hθ_le hm_cv hA v hvar (by rw [hz₂_im]; exact hη₂_ge)
    hgood hmin2
  have hres2 : ‖semicircleResidual 0 1 z₂ (((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace)‖ ≤ δ₀ :=
    (norm_semicircleResidual_le_of_diag_le_two (by omega) hA hz₂ (by positivity)
      hRii2 heps2).trans_eq (by dsimp only [δ₀]; ring)
  have hsqrt_ge := (sqrt_eight_rpow_bounds hm (θ := θ)).1
  have hmA2_bounds :
      ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤ 5 * Real.sqrt δ₀ ∧
      (4 * Real.sqrt δ₀ < ‖semicircleStabilityDenom 0 1 z₂‖ →
        ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤
          2 * δ₀ / ‖semicircleStabilityDenom 0 1 z₂‖) := by
    by_cases hD : 4 * Real.sqrt δ₀ < ‖semicircleStabilityDenom 0 1 z₂‖
    · have hD_mono : ‖semicircleStabilityDenom 0 1 z₂‖ ≤ ‖semicircleStabilityDenom 0 1 z₁‖ :=
        norm_semicircleStabilityDenom_mono_im (hη₀_pos.trans_le hη₂_ge) hη_le
      have hPrev_div := hPrev.2.1 (hD.trans_le hD_mono)
      have hD_pos : 0 < ‖semicircleStabilityDenom 0 1 z₂‖ := norm_semicircleStabilityDenom_pos hz₂
      have hdiv_le : 2 * δ₀ / ‖semicircleStabilityDenom 0 1 z₁‖ ≤
          2 * δ₀ / ‖semicircleStabilityDenom 0 1 z₂‖ :=
        div_le_div_of_nonneg_left (by positivity) hD_pos hD_mono
      have hcrude_mA : ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤
          2 * δ₀ / ‖semicircleStabilityDenom 0 1 z₂‖ + 2 * (m : ℝ) ^ (-1 - 2 * α) := by
        have htri : ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤
            ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - ((m : ℂ)⁻¹) * (A - z₁ • 1)⁻¹.trace‖ +
            ‖((m : ℂ)⁻¹) * (A - z₁ • 1)⁻¹.trace - mSc z₁‖ + ‖mSc z₁ - mSc z₂‖ := by
          have h1 := norm_add_le
            (((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - ((m : ℂ)⁻¹) * (A - z₁ • 1)⁻¹.trace)
            (((m : ℂ)⁻¹) * (A - z₁ • 1)⁻¹.trace - mSc z₂)
          have h2 := norm_add_le
            (((m : ℂ)⁻¹) * (A - z₁ • 1)⁻¹.trace - mSc z₁) (mSc z₁ - mSc z₂)
          rw [sub_add_sub_cancel] at h1 h2; linarith
        rw [norm_sub_rev (mSc z₁)] at htri; linarith
      have h2δ_lt : 2 * δ₀ / ‖semicircleStabilityDenom 0 1 z₂‖ ≤ Real.sqrt δ₀ / 2 := by
        rw [div_le_iff₀ hD_pos]
        have hsq : Real.sqrt δ₀ * Real.sqrt δ₀ = δ₀ := Real.mul_self_sqrt hδ₀_pos.le
        have hmul := mul_le_mul_of_nonneg_left hD.le (show 0 ≤ Real.sqrt δ₀ / 2 by positivity)
        linarith
      have hhalf : ((1 : ℝ≥0) : ℝ) * ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤
          ‖semicircleStabilityDenom 0 1 z₂‖ / 2 := by
        simp only [NNReal.coe_one, one_mul]; linarith
      have hsharp := (norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1)
        hz₂ hhalf).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hres2 (by norm_num)) hD_pos.le)
      exact ⟨by linarith [Real.sqrt_nonneg δ₀], fun _ ↦ hsharp⟩
    · push Not at hD
      have hmin_r := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz₂
        (((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace)
      simp only [NNReal.coe_one, div_one] at hmin_r
      have hmin_le : min
          ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖
          ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - semicircleUnstableRoot 0 1 z₂‖ ≤
          Real.sqrt δ₀ := hmin_r.trans (Real.sqrt_le_sqrt hres2)
      have h5 : ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤ 5 * Real.sqrt δ₀ := by
        rcases le_or_gt
            ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖
            ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - semicircleUnstableRoot 0 1 z₂‖ with hle | hgt
        · rw [min_eq_left hle] at hmin_le; linarith [Real.sqrt_nonneg δ₀]
        · rw [min_eq_right hgt.le] at hmin_le
          have htri : ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - mSc z₂‖ ≤
              ‖((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - semicircleUnstableRoot 0 1 z₂‖ +
              ‖semicircleUnstableRoot 0 1 z₂ - mSc z₂‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              (((m : ℂ)⁻¹) * (A - z₂ • 1)⁻¹.trace - semicircleUnstableRoot 0 1 z₂)
              (semicircleUnstableRoot 0 1 z₂ - mSc z₂)
          rw [norm_sub_rev (semicircleUnstableRoot 0 1 z₂),
            resolventTransform_sub_semicircleUnstableRoot_eq hz₂] at htri
          linarith
      exact ⟨h5, fun hcontra ↦ absurd hcontra (not_lt.mpr hD)⟩
  exact ⟨hmA2_bounds.1, hmA2_bounds.2,
    bootstrap_entrywise_of_trace hm hβ hθ_le hβ_lt hm_ζ hm_cv hA v hvar
      (by rw [hz₂_im]; exact hη₂_ge) hgood hmin2 hmA2_bounds.1⟩

private lemma bootstrap_vertical_line {m : ℕ} (hm : 4 ≤ m) {α β γ θ C_E C_0 η_top c_v : ℝ}
    (hα_le : α ≤ 1) (hβ : 0 < β) (hγ : 0 ≤ γ) (hθ_le : θ ≤ α) (hβ_lt : 2 * β < θ)
    (hC0 : 0 ≤ C_0) (hη_top : 2 ≤ η_top)
    (hm_ζ : (256 : ℝ) ≤ (m : ℝ) ^ (θ / 2 - β))
    (hm_box : 2 * (C_E + C_0 + η_top + 1) ≤ (m : ℝ) ^ (β - γ))
    (hm_cv : 3 * c_v ≤ (m : ℝ) ^ (1 - θ))
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (v : Fin m → Fin m → ℝ)
    (hvar : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |v i j - (m : ℝ)⁻¹| ≤ c_v / m)
    {E : ℝ} (hE : |E| ≤ C_E * (m : ℝ) ^ γ + C_0)
    (hgood : ∀ j : Fin (Nat.ceil (η_top * (m : ℝ) ^ 3) + 1),
      GoodAtPoint A v ((m : ℝ) ^ (-θ)) ((E : ℂ) +
        ((max ((m : ℝ) ^ (-1 + α)) (η_top - (j.val : ℝ) * ((m : ℝ) ^ 3)⁻¹) : ℝ) : ℂ) *
          Complex.I)) :
    ∀ j : Fin (Nat.ceil (η_top * (m : ℝ) ^ 3) + 1),
      let η : ℝ := max ((m : ℝ) ^ (-1 + α)) (η_top - (j.val : ℝ) * ((m : ℝ) ^ 3)⁻¹)
      let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
      ∀ a b : Fin m,
        ‖(A - z • 1)⁻¹ a b - (if a = b then mSc z else 0)‖ ≤ (m : ℝ) ^ (-β) / 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set η₀ : ℝ := (m : ℝ) ^ (-1 + α)
  have hη₀_le1 : η₀ ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_zero _)
  suffices hIH : ∀ j : ℕ, (hj : j < Nat.ceil (η_top * (m : ℝ) ^ 3) + 1) →
      StepInv A θ β ((E : ℂ) +
        ((max η₀ (η_top - (j : ℝ) * ((m : ℝ) ^ 3)⁻¹) : ℝ) : ℂ) * Complex.I) from
    fun j ↦ (hIH j.val j.isLt).2.2
  intro j
  induction j with
  | zero =>
    intro hj
    have hη_eq : max η₀ (η_top - ((0 : ℕ) : ℝ) * ((m : ℝ) ^ 3)⁻¹) = η_top := by
      simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right_iff]; linarith
    simpa only [hη_eq] using bootstrap_base_step hm hα_le hβ hθ_le hβ_lt hη_top hm_ζ hm_cv
      hA v hvar (by simpa only [hη_eq] using hgood ⟨0, hj⟩)
  | succ j ih =>
    intro hj
    set η₁ : ℝ := max η₀ (η_top - (j : ℝ) * ((m : ℝ) ^ 3)⁻¹)
    set η₂ : ℝ := max η₀ (η_top - ((j + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 3)⁻¹)
    have hη_le : η₂ ≤ η₁ := max_le_max_left η₀ (by
      push_cast; nlinarith [inv_nonneg.mpr (pow_nonneg hm_pos.le 3)])
    have hη₁_le : η₁ ≤ η_top := max_le (by linarith) (by
      have : 0 ≤ (j : ℝ) * ((m : ℝ) ^ 3)⁻¹ := by positivity
      linarith)
    have hη_diff : η₁ - η₂ ≤ ((m : ℝ) ^ 3)⁻¹ := by
      have h1 : (η_top - (j : ℝ) * ((m : ℝ) ^ 3)⁻¹) -
          (η_top - ((j + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 3)⁻¹) = ((m : ℝ) ^ 3)⁻¹ := by push_cast; ring
      have h2 : η₁ ≤ η₂ + ((m : ℝ) ^ 3)⁻¹ := max_le
        (by linarith [le_max_left η₀ (η_top - ((j + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 3)⁻¹),
            inv_nonneg.mpr (pow_nonneg hm_pos.le 3)])
        (by linarith [le_max_right η₀ (η_top - ((j + 1 : ℕ) : ℝ) * ((m : ℝ) ^ 3)⁻¹)])
      linarith
    exact bootstrap_ind_step hm hβ hγ hθ_le hβ_lt hC0 hη_top hm_ζ hm_box hm_cv
      hA v hvar hE (le_max_left _ _) hη_le hη₁_le hη_diff (ih (by omega)) (hgood ⟨j + 1, hj⟩)

private lemma localResolventBound_of_grid {m : ℕ} (hm : 4 ≤ m) {α β γ θ C_E C_0 η_top : ℝ}
    (hβ : 0 < β) (hθ_le : θ ≤ α) (hβ_lt : 2 * β < θ)
    (hm_ζ : (256 : ℝ) ≤ (m : ℝ) ^ (θ / 2 - β))
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    (hgrid : ∀ k : Fin (2 * Nat.ceil ((C_E * (m : ℝ) ^ γ + C_0) * (m : ℝ) ^ 3) + 1),
      ∀ j : Fin (Nat.ceil (η_top * (m : ℝ) ^ 3) + 1),
        let M : ℝ := C_E * (m : ℝ) ^ γ + C_0
        let E : ℝ := min M (-M + (k.val : ℝ) * ((m : ℝ) ^ 3)⁻¹)
        let η : ℝ := max ((m : ℝ) ^ (-1 + α)) (η_top - (j.val : ℝ) * ((m : ℝ) ^ 3)⁻¹)
        let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
        ∀ a b : Fin m,
          ‖(A - z • 1)⁻¹ a b - (if a = b then mSc z else 0)‖ ≤ (m : ℝ) ^ (-β) / 2) :
    ∀ E η : ℝ, |E| ≤ C_E * (m : ℝ) ^ γ + C_0 → (m : ℝ) ^ (-1 + α) ≤ η → η ≤ η_top →
      ∀ a b : Fin m,
        ‖(A - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
          (if a = b then mSc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖ ≤ (m : ℝ) ^ (-β) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_ge4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  set M : ℝ := C_E * (m : ℝ) ^ γ + C_0
  set η₀ : ℝ := (m : ℝ) ^ (-1 + α)
  set K_E : ℕ := Nat.ceil (M * (m : ℝ) ^ 3)
  set K_η : ℕ := Nat.ceil (η_top * (m : ℝ) ^ 3)
  have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hm_pos _
  intro E η hE hη1 hη2 a b
  have hE_abs := abs_le.mp hE
  let kNat : ℕ := Nat.floor ((E + M) * (m : ℝ) ^ 3)
  have hk_lt : kNat < 2 * K_E + 1 := by
    have h1 : (kNat : ℝ) ≤ 2 * (K_E : ℝ) := by
      calc (kNat : ℝ) ≤ (E + M) * (m : ℝ) ^ 3 :=
            Nat.floor_le (mul_nonneg (by linarith) (pow_nonneg hm_pos.le 3))
        _ ≤ (2 * M) * (m : ℝ) ^ 3 := by gcongr; linarith
        _ = 2 * (M * (m : ℝ) ^ 3) := by ring
        _ ≤ 2 * (K_E : ℝ) := by gcongr; exact Nat.le_ceil _
    have h2 : kNat ≤ 2 * K_E := by exact_mod_cast h1
    omega
  set E_g : ℝ := min M (-M + (kNat : ℝ) * ((m : ℝ) ^ 3)⁻¹)
  have hE_dist : |E - E_g| ≤ ((m : ℝ) ^ 3)⁻¹ := by
    have hmul1 : (kNat : ℝ) * ((m : ℝ) ^ 3)⁻¹ ≤ E + M :=
      (mul_inv_le_iff₀ (pow_pos hm_pos 3)).mpr
        (Nat.floor_le (mul_nonneg (by linarith) (pow_nonneg hm_pos.le 3)))
    have hmul2 : E + M < ((kNat : ℝ) + 1) * ((m : ℝ) ^ 3)⁻¹ :=
      (lt_mul_inv_iff₀ (pow_pos hm_pos 3)).mpr (Nat.lt_floor_add_one _)
    rw [show E_g = -M + (kNat : ℝ) * ((m : ℝ) ^ 3)⁻¹ from min_eq_right (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  let jNat : ℕ := Nat.floor ((η_top - η) * (m : ℝ) ^ 3)
  have hj_lt : jNat < K_η + 1 := by
    have h1 : (jNat : ℝ) ≤ (K_η : ℝ) := by
      calc (jNat : ℝ) ≤ (η_top - η) * (m : ℝ) ^ 3 :=
            Nat.floor_le (mul_nonneg (by linarith) (pow_nonneg hm_pos.le 3))
        _ ≤ η_top * (m : ℝ) ^ 3 := by gcongr; linarith
        _ ≤ (K_η : ℝ) := Nat.le_ceil _
    have h2 : jNat ≤ K_η := by exact_mod_cast h1
    omega
  set η_g : ℝ := max η₀ (η_top - (jNat : ℝ) * ((m : ℝ) ^ 3)⁻¹)
  have hη_g_ge : η₀ ≤ η_g := le_max_left _ _
  have hη_pos : 0 < η := hη₀_pos.trans_le hη1
  have hηg_pos : 0 < η_g := hη₀_pos.trans_le hη_g_ge
  have hη_dist : |η - η_g| ≤ ((m : ℝ) ^ 3)⁻¹ := by
    have hmul1 : (jNat : ℝ) * ((m : ℝ) ^ 3)⁻¹ ≤ η_top - η :=
      (mul_inv_le_iff₀ (pow_pos hm_pos 3)).mpr
        (Nat.floor_le (mul_nonneg (by linarith) (pow_nonneg hm_pos.le 3)))
    have hmul2 : η_top - η < ((jNat : ℝ) + 1) * ((m : ℝ) ^ 3)⁻¹ :=
      (lt_mul_inv_iff₀ (pow_pos hm_pos 3)).mpr (Nat.lt_floor_add_one _)
    rw [show η_g = η_top - (jNat : ℝ) * ((m : ℝ) ^ 3)⁻¹ from max_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  set z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
  set z_g : ℂ := (E_g : ℂ) + (η_g : ℂ) * Complex.I
  have hz_im : z.im = η := by simp [z]
  have hzg_im : z_g.im = η_g := by simp [z_g]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hη_pos
  have hzg_pos : 0 < z_g.im := by rw [hzg_im]; exact hηg_pos
  have hz_dist : ‖z - z_g‖ ≤ 2 * ((m : ℝ) ^ 3)⁻¹ := by
    rw [show z - z_g = ((E - E_g : ℝ) : ℂ) + ((η - η_g : ℝ) : ℂ) * Complex.I by
      dsimp only [z, z_g]; push_cast; ring]
    calc ‖((E - E_g : ℝ) : ℂ) + ((η - η_g : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((E - E_g : ℝ) : ℂ)‖ + ‖((η - η_g : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |E - E_g| + |η - η_g| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]
      _ ≤ 2 * ((m : ℝ) ^ 3)⁻¹ := by linarith
  have hinv_prod : η⁻¹ * (2 * ((m : ℝ) ^ 3)⁻¹) * η_g⁻¹ ≤ 2 * (m : ℝ) ^ (-1 - 2 * α) := by
    calc η⁻¹ * (2 * ((m : ℝ) ^ 3)⁻¹) * η_g⁻¹
        ≤ η₀⁻¹ * (2 * ((m : ℝ) ^ 3)⁻¹) * η₀⁻¹ := by gcongr
      _ = 2 * (η₀⁻¹ * ((m : ℝ) ^ 3)⁻¹ * η₀⁻¹) := by ring
      _ = 2 * (m : ℝ) ^ (-1 - 2 * α) := by
          dsimp only [η₀]
          rw [← Real.rpow_neg hm_pos.le, ← Real.rpow_natCast (m : ℝ) 3,
            ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
          congr 2; push_cast; ring
  have hR_lip : ‖(A - z • 1)⁻¹ a b - (A - z_g • 1)⁻¹ a b‖ ≤ 2 * (m : ℝ) ^ (-1 - 2 * α) := by
    have h1 := (Matrix.norm_apply_le_l2_opNorm ((A - z • 1)⁻¹ - (A - z_g • 1)⁻¹) a b).trans
      (hA.norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_parameter (z := z) (w := z_g)
        (by simpa using hz_pos.ne') (by simpa using hzg_pos.ne'))
    simp only [Matrix.sub_apply, RCLike.im_eq_complex_im, hz_im, hzg_im,
      abs_of_pos (hη₀_pos.trans_le hη1), abs_of_pos (hη₀_pos.trans_le hη_g_ge)] at h1
    exact h1.trans ((by gcongr : η⁻¹ * ‖z - z_g‖ * η_g⁻¹ ≤
      η⁻¹ * (2 * ((m : ℝ) ^ 3)⁻¹) * η_g⁻¹).trans hinv_prod)
  have hmSc_lip : ‖mSc z - mSc z_g‖ ≤ 2 * (m : ℝ) ^ (-1 - 2 * α) := by
    have h1 := norm_resolventTransform_sub_le (μ := TauCeti.Probability.semicircleReal 0 1)
      hz_pos.ne' hzg_pos.ne'
    rw [probReal_univ, mul_one, hz_im, hzg_im,
      abs_of_pos (hη₀_pos.trans_le hη1), abs_of_pos (hη₀_pos.trans_le hη_g_ge)] at h1
    refine h1.trans ?_
    rw [show ‖z - z_g‖ / (η * η_g) = η⁻¹ * ‖z - z_g‖ * η_g⁻¹ by ring]
    exact (by gcongr : η⁻¹ * ‖z - z_g‖ * η_g⁻¹ ≤
      η⁻¹ * (2 * ((m : ℝ) ^ 3)⁻¹) * η_g⁻¹).trans hinv_prod
  have hgrid_pt := hgrid ⟨kNat, hk_lt⟩ ⟨jNat, hj_lt⟩ a b
  have h4_le : 4 * (m : ℝ) ^ (-1 - 2 * α) ≤ (m : ℝ) ^ (-β) / 2 := by
    have h1 : (m : ℝ) ^ (-1 - 2 * α) = (m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-2 * α) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have h2 : (m : ℝ) ^ (-1 : ℝ) ≤ 1 / 4 := by
      rw [Real.rpow_neg_one, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm_ge4
    have h3 : (m : ℝ) ^ (-2 * α) ≤ (m : ℝ) ^ (-(θ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have h4 : (m : ℝ) ^ (-(θ / 2)) = (m : ℝ) ^ (-(θ / 2 - β)) * (m : ℝ) ^ (-β) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    have h5 : (m : ℝ) ^ (-(θ / 2 - β)) ≤ 1 / 256 := by
      rw [Real.rpow_neg hm_pos.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hm_ζ
    rw [h1]
    have h6 : (m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ (-2 * α) ≤ (1 / 4) * (m : ℝ) ^ (-(θ / 2)) :=
      mul_le_mul h2 h3 (Real.rpow_nonneg hm_pos.le _) (by norm_num)
    rw [h4] at h6; nlinarith [Real.rpow_nonneg hm_pos.le (-β)]
  have htri : ‖(A - z • 1)⁻¹ a b - (if a = b then mSc z else 0)‖ ≤
      ‖(A - z • 1)⁻¹ a b - (A - z_g • 1)⁻¹ a b‖ +
      ‖(A - z_g • 1)⁻¹ a b - (if a = b then mSc z_g else 0)‖ +
      ‖(if a = b then mSc z_g else 0) - (if a = b then mSc z else 0)‖ := by
    have h1 := norm_add_le
      ((A - z • 1)⁻¹ a b - (A - z_g • 1)⁻¹ a b)
      ((A - z_g • 1)⁻¹ a b - (if a = b then mSc z else 0))
    have h2 := norm_add_le
      ((A - z_g • 1)⁻¹ a b - (if a = b then mSc z_g else 0))
      ((if a = b then mSc z_g else 0) - (if a = b then mSc z else 0))
    rw [sub_add_sub_cancel] at h1 h2; linarith
  have hsc_diff : ‖(if a = b then mSc z_g else 0) - (if a = b then mSc z else 0)‖ ≤
      2 * (m : ℝ) ^ (-1 - 2 * α) := by
    split_ifs
    · rw [norm_sub_rev]; exact hmSc_lip
    · simp only [sub_self, norm_zero]; positivity
  linarith

/-- **Probabilistic entrywise local semicircle law on a general spectral box**:
for any sub-Gaussian variance-proxy exponent `κ ≥ 0`, imaginary-scale exponent `α ∈ (0, 1]`,
entrywise error exponent `β > 0` satisfying `4 * β < α - 2 * κ`, spectral-box growth exponent
`0 ≤ γ < β`, spectral-box parameters `C_E, C_0 ≥ 0` and `η_max > 0`, row-variance defect `c_v`,
and polynomial decay exponent `D`, there exists `m₀ : ℕ` such that for every `m ≥ m₀` and every
sub-Gaussian Hermitian Wigner matrix `A` on `Fin m` with variance proxy `K ≤ m ^ (-1 + κ)`, both
1. the uniform entrywise local semicircle bound
   `‖(A - (E + i η) • 1)⁻¹ a b - δ_{ab} m_sc(E + i η)‖ ≤ m ^ (-β)` on
   `|E| ≤ C_E * m ^ γ + C_0`, `m ^ (-1 + α) ≤ η ≤ η_max`, and
2. the operator-norm bound `‖A‖ ≤ 12 * m ^ (κ / 2)`
hold simultaneously with failure probability at most `m ^ (-D)`. -/
public theorem exists_entrywise_local_semicircle_law
    {κ α β γ C_E C_0 η_max c_v D : ℝ}
    (hκ : 0 ≤ κ) (hα_le : α ≤ 1)
    (hβ : 0 < β) (hβ_lt : 4 * β < α - 2 * κ)
    (hγ : 0 ≤ γ) (hγ_lt : γ < β)
    (hCE : 0 ≤ C_E) (hC0 : 0 ≤ C_0) (hη_max : 0 < η_max) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {K : ℝ≥0} {A : Ω → Matrix (Fin m) (Fin m) ℂ},
        (K : ℝ) ≤ (m : ℝ) ^ (-1 + κ) →
        IsSubgaussianWignerMatrix A P K c_v →
        P.real {ω | ¬ ((∀ E η : ℝ, |E| ≤ C_E * (m : ℝ) ^ γ + C_0 →
              (m : ℝ) ^ (-1 + α) ≤ η → η ≤ η_max →
              ∀ a b : Fin m,
                ‖(A ω - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
                  (if a = b then
                    MeasureTheory.resolventTransform
                      (TauCeti.Probability.semicircleReal 0 1)
                      ((E : ℂ) + (η : ℂ) * Complex.I)
                  else 0)‖ ≤ (m : ℝ) ^ (-β)) ∧
            ‖A ω‖ ≤ 12 * (m : ℝ) ^ (κ / 2))} ≤
          (m : ℝ) ^ (-D) := by
  let θ : ℝ := β + (α - 2 * κ) / 4
  let σ : ℝ := (α - 2 * κ - 4 * β) / 2
  let η_top : ℝ := max η_max 2
  let C_M : ℝ := C_E + C_0 + 1
  let C_tot : ℝ := 2 + 10 * (2 * C_M + 3) * (η_top + 2)
  have hη_top : 2 ≤ η_top := le_max_right _ _
  have hη_le_top : η_max ≤ η_top := le_max_left _ _
  have hβ_lt_θ : 2 * β < θ := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ_le_α : θ ≤ α := by dsimp only [θ]; linarith
  have hσ_pos : 0 < σ := by dsimp only [σ]; linarith
  have hσ_eq : α - 2 * κ - 2 * θ = σ := by dsimp only [θ, σ]; ring
  have hσ_le1 : σ ≤ 1 := by dsimp only [σ]; linarith
  have hC_tot_nn : 0 ≤ C_tot := by dsimp only [C_tot, C_M]; positivity
  obtain ⟨m₁, hm₁⟩ := rpow_ge_const_eventually (by linarith : 0 < θ / 2 - β) 256
  obtain ⟨m₂, hm₂⟩ := rpow_ge_const_eventually (by dsimp only [θ]; linarith : 0 < 1 - θ) (3 * c_v)
  obtain ⟨m₃, hm₃⟩ := rpow_ge_const_eventually (by linarith : 0 < β - γ)
    (2 * (C_E + C_0 + η_top + 1))
  obtain ⟨m₄, hm₄⟩ := exp_neg_rpow_le_rpow hC_tot_nn hσ_pos (D := D)
  refine ⟨max 4 (max m₁ (max m₂ (max m₃ m₄))), fun m hm Ω _ P _ K A hK_le hA ↦ ?_⟩
  have hA_def := (isSubgaussianWignerMatrix_def A P K c_v).mp hA
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ζ : (256 : ℝ) ≤ (m : ℝ) ^ (θ / 2 - β) := hm₁ m (by omega)
  have hm_cv : 3 * c_v ≤ (m : ℝ) ^ (1 - θ) := hm₂ m (by omega)
  have hm_box : 2 * (C_E + C_0 + η_top + 1) ≤ (m : ℝ) ^ (β - γ) := hm₃ m (by omega)
  have hm_exp := hm₄ m (by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  let K' : ℝ≥0 := NNReal.mk ((m : ℝ) ^ (-1 + κ)) (Real.rpow_nonneg hm_pos.le _)
  have hA' : IsSubgaussianWignerMatrix A P K' c_v :=
    isSubgaussianWignerMatrix_mono_K hA (NNReal.coe_le_coe.mp hK_le)
  have hK'_eq : (K' : ℝ) = (m : ℝ) ^ (-1 + κ) := rfl
  have hK'_pos : 0 < (K' : ℝ) := by rw [hK'_eq]; exact Real.rpow_pos_of_pos hm_pos _
  set M : ℝ := C_E * (m : ℝ) ^ γ + C_0
  set η₀ : ℝ := (m : ℝ) ^ (-1 + α)
  set t_c : ℝ := (m : ℝ) ^ (-θ)
  set K_E : ℕ := Nat.ceil (M * (m : ℝ) ^ 3)
  set K_η : ℕ := Nat.ceil (η_top * (m : ℝ) ^ 3)
  let E_grid (k : Fin (2 * K_E + 1)) : ℝ := min M (-M + (k.val : ℝ) * ((m : ℝ) ^ 3)⁻¹)
  let η_grid (j : Fin (K_η + 1)) : ℝ := max η₀ (η_top - (j.val : ℝ) * ((m : ℝ) ^ 3)⁻¹)
  let z_grid (k : Fin (2 * K_E + 1)) (j : Fin (K_η + 1)) : ℂ :=
    (E_grid k : ℂ) + (η_grid j : ℂ) * Complex.I
  let badPt (z : ℂ) : Set Ω :=
    (⋃ i : Fin m, {ω | t_c ≤ ‖A ω i i‖}) ∪
    (⋃ i : Fin m, {ω |
      (minorMat (A ω) i).IsHermitian ∧
      (∀ a : {a : Fin m // a ≠ i}, ‖(minorMat (A ω) i - z • 1)⁻¹ a a‖ ≤ 3) ∧
      t_c ≤ ‖star (colVec (A ω) i) ⬝ᵥ ((minorMat (A ω) i - z • 1)⁻¹ *ᵥ colVec (A ω) i) -
        ∑ k : {a : Fin m // a ≠ i},
          (minorMat (A ω) i - z • 1)⁻¹ k k * ((∫ ω', ‖A ω' k.1 i‖ ^ 2 ∂P : ℝ) : ℂ)‖}) ∪
    (⋃ i : Fin m, ⋃ j : {a : Fin m // a ≠ i}, {ω |
      (minorMat (A ω) i).IsHermitian ∧
      (∀ a : {a : Fin m // a ≠ i}, ‖(minorMat (A ω) i - z • 1)⁻¹ a a‖ ≤ 3) ∧
      t_c ≤ ‖((minorMat (A ω) i - z • 1)⁻¹ *ᵥ colVec (A ω) i) j‖})
  let badOp : Set Ω := {ω | 12 * (m : ℝ) ^ (κ / 2) < ‖A ω‖}
  let badAll : Set Ω := badOp ∪ ⋃ k : Fin (2 * K_E + 1), ⋃ j : Fin (K_η + 1),
    badPt (z_grid k j)
  -- Inclusion: failure event ⊆ badAll
  have hsub : {ω | ¬ ((∀ E η : ℝ, |E| ≤ M → η₀ ≤ η → η ≤ η_max →
        ∀ a b : Fin m,
          ‖(A ω - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
            (if a = b then mSc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖ ≤ (m : ℝ) ^ (-β)) ∧
      ‖A ω‖ ≤ 12 * (m : ℝ) ^ (κ / 2))} ⊆ badAll := by
    intro ω hω
    by_contra hnot
    simp only [badAll, mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨hOp_ok, hGrid_ok⟩ := hnot
    simp only [badOp, mem_ofPred_eq, not_lt] at hOp_ok
    have hloc_top := localResolventBound_of_grid hm4 hβ hθ_le_α hβ_lt_θ hm_ζ
      (hA_def.1 ω) fun k j ↦ by
        have hM_nn : 0 ≤ M := by positivity
        have hEk : |E_grid k| ≤ M := abs_le.mpr ⟨le_min (by linarith) (by
          have : 0 ≤ (k.val : ℝ) * ((m : ℝ) ^ 3)⁻¹ := by positivity
          linarith), min_le_left _ _⟩
        have hvar_sym (i : Fin m) : ∑ j ∈ Finset.univ.erase i,
            |∫ ω', ‖A ω' j i‖ ^ 2 ∂P - (m : ℝ)⁻¹| ≤ c_v / m := by
          have heq : ∑ j ∈ Finset.univ.erase i, |∫ ω', ‖A ω' j i‖ ^ 2 ∂P - (m : ℝ)⁻¹| =
              ∑ j ∈ Finset.univ.erase i, |∫ ω', ‖A ω' i j‖ ^ 2 ∂P - (m : ℝ)⁻¹| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 2
            refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
            have hsym : A ω' j i = star (A ω' i j) := by
              simpa [Matrix.conjTranspose_apply] using
                (congrFun (congrFun (hA_def.1 ω').eq j) i).symm
            dsimp only; rw [hsym, norm_star]
          rw [heq]; exact hA_def.2.2.2.2.2.2 i
        refine bootstrap_vertical_line hm4 hα_le hβ hγ hθ_le_α hβ_lt_θ hC0 hη_top
          hm_ζ hm_box hm_cv (hA_def.1 ω) (fun i j ↦ ∫ ω', ‖A ω' j i‖ ^ 2 ∂P) hvar_sym hEk
          (fun j' ↦ ?_) j
        have hpt := hGrid_ok k j'
        simp only [badPt, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and,
          not_le] at hpt
        refine ⟨fun i ↦ (hpt.1.1 i).le, fun i hmin ↦ ⟨?_, fun l ↦ ?_⟩⟩
        · exact (hpt.1.2 i ((hA_def.1 ω).submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m)) hmin).le
        · exact (hpt.2 i l ((hA_def.1 ω).submatrix ((↑) : {a : Fin m // a ≠ i} → Fin m)) hmin).le
    exact hω ⟨fun E η hE hη1 hη2 ↦ hloc_top E η hE hη1 (hη2.trans hη_le_top), hOp_ok⟩
  -- Operator norm tail bound
  have hbadOp : P.real badOp ≤ 2 * Real.exp (-(m : ℝ)) := by
    have hsqrt_eq : 12 * Real.sqrt ((K' : ℝ) * (m : ℝ)) = 12 * (m : ℝ) ^ (κ / 2) := by
      have hprod : (K' : ℝ) * (m : ℝ) = (m : ℝ) ^ κ := by
        rw [hK'_eq, rpow_mul_self_eq hm_pos]; congr 1; ring
      rw [hprod]; congr 1
      refine (Real.sqrt_eq_iff_eq_sq (Real.rpow_nonneg hm_pos.le _)
        (Real.rpow_nonneg hm_pos.le _)).mpr ?_
      rw [rpow_sq_eq hm_pos.le]; congr 1; ring
    have hsubOp : badOp ⊆ {ω | 12 * Real.sqrt ((K' : ℝ) * (m : ℝ)) < ‖A ω‖} := by rw [hsqrt_eq]
    exact (measureReal_mono hsubOp).trans (hA'.measureReal_l2_opNorm_gt_le)
  -- Per-grid-point tail bound via general `prob_bad_point_le`
  have hbadPt (k : Fin (2 * K_E + 1)) (j : Fin (K_η + 1)) :
      P.real (badPt (z_grid k j)) ≤
        10 * (m : ℝ) ^ 2 * Real.exp (-((m : ℝ) ^ σ / 16384)) := by
    have hη_ge : η₀ ≤ (z_grid k j).im := by simp [z_grid, η_grid]
    have hη_pos : 0 < (z_grid k j).im := (Real.rpow_pos_of_pos hm_pos _).trans_le hη_ge
    have hbase := prob_bad_point_le (by omega) (by positivity : 0 ≤ t_c) (by positivity : 0 ≤ t_c)
      hK'_pos hA' hη_pos
    have htc_sq : t_c ^ 2 = (m : ℝ) ^ (-2 * θ) := by
      dsimp only [t_c]; rw [rpow_sq_eq hm_pos.le]; congr 1; ring
    have hexp_d : Real.exp (-t_c ^ 2 / (2 * (K' : ℝ))) ≤
        Real.exp (-((m : ℝ) ^ σ / 16384)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff, htc_sq, hK'_eq, mul_comm (2 : ℝ), div_mul_eq_div_div,
        rpow_div_rpow_eq hm_pos]
      have hpow : (m : ℝ) ^ σ ≤ (m : ℝ) ^ (-2 * θ - (-1 + κ)) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith [hσ_eq])
      linarith [Real.rpow_nonneg hm_pos.le σ]
    have hexp_q : Real.exp (-(t_c ^ 2 * (z_grid k j).im) /
          (12288 * (K' : ℝ) ^ 2 * (m : ℝ) + 32 * (K' : ℝ) * t_c)) ≤
        Real.exp (-((m : ℝ) ^ σ / 16384)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_le_neg_iff]
      have hden_le : 12288 * (K' : ℝ) ^ 2 * (m : ℝ) + 32 * (K' : ℝ) * t_c ≤
          16384 * (m : ℝ) ^ (-1 + 2 * κ) := by
        have h1 : (K' : ℝ) ^ 2 * (m : ℝ) = (m : ℝ) ^ (-1 + 2 * κ) := by
          rw [hK'_eq, rpow_sq_eq hm_pos.le, rpow_mul_self_eq hm_pos]; congr 1; ring
        have h2 : (K' : ℝ) * t_c ≤ (m : ℝ) ^ (-1 + 2 * κ) := by
          rw [hK'_eq]; dsimp only [t_c]; rw [← Real.rpow_add hm_pos]
          exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        linarith [Real.rpow_nonneg hm_pos.le (-1 + 2 * κ)]
      have hnum_ge : (m : ℝ) ^ (-2 * θ + (-1 + α)) ≤ t_c ^ 2 * (z_grid k j).im := by
        rw [htc_sq, Real.rpow_add hm_pos]
        exact mul_le_mul_of_nonneg_left hη_ge (Real.rpow_nonneg hm_pos.le _)
      calc (m : ℝ) ^ σ / 16384
          = (m : ℝ) ^ (-2 * θ + (-1 + α)) / (16384 * (m : ℝ) ^ (-1 + 2 * κ)) := by
            rw [mul_comm (16384 : ℝ), div_mul_eq_div_div, rpow_div_rpow_eq hm_pos]
            congr 2; linarith [hσ_eq]
        _ ≤ (t_c ^ 2 * (z_grid k j).im) /
              (12288 * (K' : ℝ) ^ 2 * (m : ℝ) + 32 * (K' : ℝ) * t_c) :=
            div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
    have hexp_l : Real.exp (-(t_c ^ 2 * (z_grid k j).im) / (12 * (K' : ℝ))) ≤
        Real.exp (-((m : ℝ) ^ σ / 16384)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_le_neg_iff]
      have hnum_ge : (m : ℝ) ^ (-2 * θ + (-1 + α)) ≤ t_c ^ 2 * (z_grid k j).im := by
        rw [htc_sq, Real.rpow_add hm_pos]
        exact mul_le_mul_of_nonneg_left hη_ge (Real.rpow_nonneg hm_pos.le _)
      have h1 : (m : ℝ) ^ σ / 16384 ≤ (m : ℝ) ^ (-2 * θ + (-1 + α) - (-1 + κ)) / 12 := by
        have hpow : (m : ℝ) ^ σ ≤ (m : ℝ) ^ (-2 * θ + (-1 + α) - (-1 + κ)) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith [hσ_eq])
        linarith [Real.rpow_nonneg hm_pos.le σ]
      refine h1.trans ?_
      rw [← rpow_div_rpow_eq hm_pos, div_div, mul_comm ((m : ℝ) ^ (-1 + κ)) 12, ← hK'_eq]
      exact div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hbase' : P.real (badPt (z_grid k j)) ≤
        2 * (m : ℝ) * Real.exp (-t_c ^ 2 / (2 * (K' : ℝ))) +
        4 * (m : ℝ) * Real.exp (-(t_c ^ 2 * (z_grid k j).im) /
          (12288 * (K' : ℝ) ^ 2 * (m : ℝ) + 32 * (K' : ℝ) * t_c)) +
        4 * (m : ℝ) ^ 2 * Real.exp (-(t_c ^ 2 * (z_grid k j).im) / (12 * (K' : ℝ))) := by
      simpa [badPt, and_assoc] using hbase
    have hsum1 : 2 * (m : ℝ) * Real.exp (-t_c ^ 2 / (2 * (K' : ℝ))) ≤
        2 * (m : ℝ) ^ 2 * Real.exp (-((m : ℝ) ^ σ / 16384)) :=
      (mul_le_mul_of_nonneg_left hexp_d (by positivity)).trans (by gcongr)
    have hsum2 : 4 * (m : ℝ) * Real.exp (-(t_c ^ 2 * (z_grid k j).im) /
          (12288 * (K' : ℝ) ^ 2 * (m : ℝ) + 32 * (K' : ℝ) * t_c)) ≤
        4 * (m : ℝ) ^ 2 * Real.exp (-((m : ℝ) ^ σ / 16384)) :=
      (mul_le_mul_of_nonneg_left hexp_q (by positivity)).trans (by gcongr)
    have hsum3 : 4 * (m : ℝ) ^ 2 * Real.exp (-(t_c ^ 2 * (z_grid k j).im) / (12 * (K' : ℝ))) ≤
        4 * (m : ℝ) ^ 2 * Real.exp (-((m : ℝ) ^ σ / 16384)) := by gcongr
    linarith
  -- Grid cardinality bound
  have hgrid_card : ((2 * K_E + 1 : ℕ) : ℝ) * ((K_η + 1 : ℕ) : ℝ) ≤
      (2 * C_M + 3) * (η_top + 2) * (m : ℝ) ^ 7 := by
    have hM_le : M ≤ C_M * (m : ℝ) := by
      have h1 : (m : ℝ) ^ γ ≤ (m : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)).trans_eq (Real.rpow_one _)
      have h2 : C_E * (m : ℝ) ^ γ ≤ C_E * (m : ℝ) := mul_le_mul_of_nonneg_left h1 hCE
      have h3 : C_0 ≤ C_0 * (m : ℝ) := le_mul_of_one_le_right hC0 hm_ge1
      dsimp only [M, C_M]; linarith
    have hKE_le : (K_E : ℝ) ≤ C_M * (m : ℝ) ^ 4 + 1 := by
      have h1 : (K_E : ℝ) < M * (m : ℝ) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : M * (m : ℝ) ^ 3 ≤ C_M * (m : ℝ) ^ 4 :=
        (mul_le_mul_of_nonneg_right hM_le (by positivity)).trans_eq (by ring)
      linarith
    have hKη_le : (K_η : ℝ) ≤ η_top * (m : ℝ) ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h1 : ((2 * K_E + 1 : ℕ) : ℝ) ≤ (2 * C_M + 3) * (m : ℝ) ^ 4 := by
      push_cast
      have hm4_ge : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_ge1
      have : (2 * C_M + 3) * (m : ℝ) ^ 4 = 2 * C_M * (m : ℝ) ^ 4 + 3 * (m : ℝ) ^ 4 := by ring
      linarith
    have h2 : ((K_η + 1 : ℕ) : ℝ) ≤ (η_top + 2) * (m : ℝ) ^ 3 := by
      push_cast
      have hm3_ge : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm_ge1
      have : (η_top + 2) * (m : ℝ) ^ 3 = η_top * (m : ℝ) ^ 3 + 2 * (m : ℝ) ^ 3 := by ring
      linarith
    calc ((2 * K_E + 1 : ℕ) : ℝ) * ((K_η + 1 : ℕ) : ℝ)
        ≤ ((2 * C_M + 3) * (m : ℝ) ^ 4) * ((η_top + 2) * (m : ℝ) ^ 3) := by gcongr
      _ = (2 * C_M + 3) * (η_top + 2) * (m : ℝ) ^ 7 := by ring
  have hexp_cmp : Real.exp (-(m : ℝ)) ≤ Real.exp (-((m : ℝ) ^ σ / 16384)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : (m : ℝ) ^ σ ≤ (m : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hm_ge1 hσ_le1).trans_eq (Real.rpow_one _)
    linarith [Real.rpow_nonneg hm_pos.le σ]
  calc P.real {ω | ¬ ((∀ E η : ℝ, |E| ≤ M → η₀ ≤ η → η ≤ η_max →
          ∀ a b : Fin m,
            ‖(A ω - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
              (if a = b then mSc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖ ≤ (m : ℝ) ^ (-β)) ∧
        ‖A ω‖ ≤ 12 * (m : ℝ) ^ (κ / 2))}
      ≤ P.real badAll := measureReal_mono hsub
    _ ≤ P.real badOp + P.real (⋃ k : Fin (2 * K_E + 1), ⋃ j : Fin (K_η + 1),
          badPt (z_grid k j)) := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(m : ℝ)) +
        ∑ k : Fin (2 * K_E + 1), ∑ j : Fin (K_η + 1), P.real (badPt (z_grid k j)) := by
          gcongr
          exact (measureReal_iUnion_fintype_le _).trans
            (Finset.sum_le_sum fun k _ ↦ measureReal_iUnion_fintype_le _)
    _ ≤ 2 * Real.exp (-((m : ℝ) ^ σ / 16384)) +
        ∑ _k : Fin (2 * K_E + 1), ∑ _j : Fin (K_η + 1),
          (10 * (m : ℝ) ^ 2 * Real.exp (-((m : ℝ) ^ σ / 16384))) := by
          gcongr with k _ j _; exact hbadPt k j
    _ = (2 + ((2 * K_E + 1 : ℕ) : ℝ) * ((K_η + 1 : ℕ) : ℝ) * (10 * (m : ℝ) ^ 2)) *
          Real.exp (-((m : ℝ) ^ σ / 16384)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (2 + ((2 * C_M + 3) * (η_top + 2) * (m : ℝ) ^ 7) * (10 * (m : ℝ) ^ 2)) *
          Real.exp (-((m : ℝ) ^ σ / 16384)) := by gcongr
    _ ≤ C_tot * (m : ℝ) ^ 9 * Real.exp (-((m : ℝ) ^ σ / 16384)) := by
          have hm9 : (1 : ℝ) ≤ (m : ℝ) ^ 9 := one_le_pow₀ hm_ge1
          have hfac : 2 + (2 * C_M + 3) * (η_top + 2) * (m : ℝ) ^ 7 * (10 * (m : ℝ) ^ 2) ≤
              C_tot * (m : ℝ) ^ 9 := by
            dsimp only [C_tot]
            have : (2 * C_M + 3) * (η_top + 2) * (m : ℝ) ^ 7 * (10 * (m : ℝ) ^ 2) =
                10 * (2 * C_M + 3) * (η_top + 2) * (m : ℝ) ^ 9 := by ring
            linarith
          gcongr
    _ ≤ (m : ℝ) ^ (-D) := hm_exp

/-- **Probabilistic entrywise local semicircle law (dyadic parameter window)**:
specialization of `PaperLib.ProbabilityTheory.exists_entrywise_local_semicircle_law` for
`0 < ε ≤ 1 / 100`, row-variance defect `c_v`, and decay exponent `D`, yielding
`ProbabilityTheory.HasLocalResolventBound A ε (12 * m ^ (2 * ε) + 4) (m ^ (-4 * ε))` and
`‖A‖ ≤ 12 * m ^ (2 * ε)` simultaneously with failure probability at most `m ^ (-D)`. -/
public theorem exists_localResolventBound_prob {ε c_v D : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {K : ℝ≥0} {A : Ω → Matrix (Fin m) (Fin m) ℂ},
        (K : ℝ) ≤ (m : ℝ) ^ (-1 + 3 * ε) →
        IsSubgaussianWignerMatrix A P K c_v →
        P.real {ω | ¬ (HasLocalResolventBound (A ω) ε (12 * (m : ℝ) ^ (2 * ε) + 4)
              ((m : ℝ) ^ (-4 * ε)) ∧ ‖A ω‖ ≤ 12 * (m : ℝ) ^ (2 * ε))} ≤
          (m : ℝ) ^ (-D) := by
  obtain ⟨m₀, hm₀⟩ := exists_entrywise_local_semicircle_law
    (κ := 3 * ε) (α := 30 * ε) (β := 4 * ε) (γ := 2 * ε)
    (C_E := 12) (C_0 := 4) (η_max := 2) (c_v := c_v) (D := D)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max 1 m₀, fun m hm Ω _ P _ K A hK hA ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left 1 m₀) hm)
  have hbase := hm₀ m (le_trans (le_max_right 1 m₀) hm) hK hA
  have hsub : {ω | ¬ (HasLocalResolventBound (A ω) ε (12 * (m : ℝ) ^ (2 * ε) + 4)
        ((m : ℝ) ^ (-4 * ε)) ∧ ‖A ω‖ ≤ 12 * (m : ℝ) ^ (2 * ε))} ⊆
      {ω | ¬ ((∀ E η : ℝ, |E| ≤ 12 * (m : ℝ) ^ (2 * ε) + 4 →
          (m : ℝ) ^ (-1 + 30 * ε) ≤ η → η ≤ 2 →
          ∀ a b : Fin m,
            ‖(A ω - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
              (if a = b then mSc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖ ≤
              (m : ℝ) ^ (-(4 * ε))) ∧
        ‖A ω‖ ≤ 12 * (m : ℝ) ^ (3 * ε / 2))} := by
    intro ω hω hgood
    refine hω ⟨(hasLocalResolventBound_def _ _ _ _).mpr
      ⟨((isSubgaussianWignerMatrix_def A P K c_v).mp hA).1 ω, fun E η hE hη1 hη2 a b ↦ ?_⟩, ?_⟩
    · simpa only [show -4 * ε = -(4 * ε) by ring] using hgood.1 E η hE hη1 hη2 a b
    · exact hgood.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by norm_num))
  exact (measureReal_mono hsub).trans hbase

/-! Non-vacuity check in the classical constant-box `κ = 0, γ = 0` regime. -/
example :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀ ≤ m →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {K : ℝ≥0} {A : Ω → Matrix (Fin m) (Fin m) ℂ},
        (K : ℝ) ≤ (m : ℝ) ^ (-1 + (0 : ℝ)) →
        IsSubgaussianWignerMatrix A P K 0 →
        P.real {ω | ¬ ((∀ E η : ℝ, |E| ≤ 0 * (m : ℝ) ^ (0 : ℝ) + 4 →
              (m : ℝ) ^ (-1 + (1 / 2 : ℝ)) ≤ η → η ≤ 2 →
              ∀ a b : Fin m,
                ‖(A ω - ((E : ℂ) + (η : ℂ) * Complex.I) • 1)⁻¹ a b -
                  (if a = b then
                    MeasureTheory.resolventTransform
                      (TauCeti.Probability.semicircleReal 0 1)
                      ((E : ℂ) + (η : ℂ) * Complex.I)
                  else 0)‖ ≤ (m : ℝ) ^ (-(1 / 16 : ℝ))) ∧
            ‖A ω‖ ≤ 12 * (m : ℝ) ^ ((0 : ℝ) / 2))} ≤
          (m : ℝ) ^ (-(2 : ℝ)) :=
  exists_entrywise_local_semicircle_law (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Bootstrap

end PaperLib.ProbabilityTheory
