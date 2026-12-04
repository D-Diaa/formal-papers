module

public import PaperLib.Analysis.Spectral.JacobiOperator.Transfer

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Combes–Thomas Resolvent Exponential Decay and Periodic Block Inclusion

Combes–Thomas exponential off-diagonal decay of the resolvent kernel for bounded whole-line
discrete Schrödinger operators `JacobiOperator.discreteSchrodinger V` outside their real
spectrum, together with the periodic double-block spectral inclusion criterion and the
membership of $0$ in the spectrum of the free discrete Laplacian.

## Main declarations

- `JacobiOperator.exists_combesThomas_bound_discreteSchrodinger`:
  Combes–Thomas exponential off-diagonal decay of the resolvent kernel
  $\langle \delta_n, (H_V - E I)^{-1} \delta_m \rangle$ for real
  $E \notin \mathrm{Spec}_{\mathbb{R}}(H_V)$.
- `JacobiOperator.pair_ne_zero_of_formalDiff_eq`: nonvanishing on consecutive sites for nonzero
  formal solutions of $\tau_{1, b} u = E u$.
- `JacobiOperator.mem_spectrum_discreteSchrodinger_of_periodicBlocks`:
  spectral inclusion $E \in \mathrm{Spec}_{\mathbb{R}}(H_V)$ when arbitrarily long double blocks
  $[a - L, a + L)$ of $V$ match $L$-periodic potentials $V_{\mathrm{per}}$ with
  $|\mathrm{tr}\, M^{(L)}(E; 1, V_{\mathrm{per}})| \le 2$.
- `JacobiOperator.zero_mem_spectrum_discreteSchrodinger_zero`:
  $0 \in \mathrm{Spec}_{\mathbb{R}}(H_0)$ for the free discrete Laplacian.
-/

public section

noncomputable section

open Complex Filter Set
open scoped ENNReal NNReal InnerProductSpace

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

namespace JacobiOperator

private abbrev basisVec (n : ℤ) : ℓ²ℤ := lp.single 2 n (1 : ℂ)

/-! ### Combes–Thomas Resolvent Exponential Decay -/

private lemma algebraMap_real_eq_smul_id (E : ℝ) :
    algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E = (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ := by
  ext ψ n
  simp only [ContinuousLinearMap.algebraMap_apply, smul_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma abs_exp_sub_one_le {η t : ℝ} (ht : |t| ≤ η) :
    |Real.exp t - 1| ≤ Real.exp η - 1 := by
  have hle := abs_le.mp ht
  have h1 : Real.exp t ≤ Real.exp η := Real.exp_le_exp.mpr hle.2
  have h2 : Real.exp (-η) ≤ Real.exp t := Real.exp_le_exp.mpr hle.1
  have h3 : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
    have hsq : 0 ≤ (Real.exp η - 1) ^ 2 := sq_nonneg _
    have hmul : Real.exp η * (Real.exp η - 1 - (1 - Real.exp (-η))) = (Real.exp η - 1) ^ 2 := by
      have hprod : Real.exp η * Real.exp (-η) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination hprod
    have hpos : 0 < Real.exp η := Real.exp_pos η
    have hdiff : 0 ≤ Real.exp η - 1 - (1 - Real.exp (-η)) := by nlinarith
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hca, min_eq_left hbc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right hca, min_eq_right hcb]

private lemma conj_resolvent_bound {Aop Rx D Di P : ℓ²ℤ →L[ℂ] ℓ²ℤ} {K : ℝ} (hK : 0 < K)
    (hRx_le : ‖Rx‖ ≤ K) (hRxA : Rx * Aop = 1) (hARx : Aop * Rx = 1)
    (hDDi : D * Di = 1) (hDiD : Di * D = 1)
    (hP_def : P = D * Aop * Di - Aop) (hP_le : ‖P‖ ≤ (2 * K)⁻¹) :
    ‖D * Rx * Di‖ ≤ 2 * K := by
  let t : ℓ²ℤ →L[ℂ] ℓ²ℤ := -(Rx * P)
  have ht_le : ‖t‖ ≤ 1 / 2 := by
    rw [norm_neg]
    calc ‖Rx * P‖ ≤ ‖Rx‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le Rx P
      _ ≤ K * (2 * K)⁻¹ := mul_le_mul hRx_le hP_le (norm_nonneg P) hK.le
      _ = 1 / 2 := by rw [← div_eq_mul_inv, div_eq_iff (by positivity : (2 * K : ℝ) ≠ 0)]; ring
  let u := Units.oneSub t (lt_of_le_of_lt ht_le (by norm_num))
  have hu_inv_le : ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ ≤ 2 := by
    have hu_eq : (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) = 1 + t * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) := by
      have hmul : (1 - t) * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) = 1 := by simp [u]
      rw [sub_mul, one_mul] at hmul
      exact eq_add_of_sub_eq hmul
    have hnorm : ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ ≤
        1 + (1 / 2) * ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ := by
      calc ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖
          = ‖(1 : ℓ²ℤ →L[ℂ] ℓ²ℤ) + t * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ := congrArg norm hu_eq
        _ ≤ ‖(1 : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ + ‖t * (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ := norm_add_le _ _
        _ ≤ 1 + ‖t‖ * ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 + (1 / 2) * ‖(↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ)‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_le (norm_nonneg _))
    linarith
  have hconj_eq : D * Rx * Di = (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx := by
    let B : ℓ²ℤ →L[ℂ] ℓ²ℤ := D * Aop * Di
    have hB_left : (D * Rx * Di) * B = 1 := by
      calc (D * Rx * Di) * (D * Aop * Di)
          = D * Rx * (Di * D) * Aop * Di := by simp only [mul_assoc]
        _ = D * (Rx * Aop) * Di := by rw [hDiD, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hRxA, mul_one, hDDi]
    have hB_fac : B = Aop * (u : ℓ²ℤ →L[ℂ] ℓ²ℤ) := by
      have hu_val : (u : ℓ²ℤ →L[ℂ] ℓ²ℤ) = 1 + Rx * P := by simp [u, t]
      rw [hu_val, mul_add, mul_one, ← mul_assoc, hARx, one_mul, hP_def]
      simp [B]
    have hB_right : B * ((↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx) = 1 := by
      rw [hB_fac, mul_assoc Aop, ← mul_assoc (u : ℓ²ℤ →L[ℂ] ℓ²ℤ), u.mul_inv, one_mul, hARx]
    calc D * Rx * Di = (D * Rx * Di) * (B * ((↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx)) := by
          rw [hB_right, mul_one]
      _ = ((D * Rx * Di) * B) * ((↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx) := by simp only [mul_assoc]
      _ = (↑(u⁻¹) : ℓ²ℤ →L[ℂ] ℓ²ℤ) * Rx := by rw [hB_left, one_mul]
  rw [hconj_eq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hu_inv_le hRx_le (norm_nonneg Rx) (by norm_num))

private def expDiffSeq (φ : ℤ → ℝ) (η : ℝ) (hη : 0 < η) (s : ℤ)
    (hs : ∀ k : ℤ, |φ k - φ (k + s)| ≤ 1) : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ⟨fun k ↦ ((Real.exp (η * (φ k - φ (k + s))) - 1 : ℝ) : ℂ), memℓp_infty ⟨Real.exp η - 1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine abs_exp_sub_one_le ?_
    rw [abs_mul, abs_of_pos hη]
    simpa using mul_le_mul_of_nonneg_left (hs k) hη.le⟩⟩

private lemma norm_expDiffSeq_le (φ : ℤ → ℝ) (η : ℝ) (hη : 0 < η) (s : ℤ)
    (hs : ∀ k : ℤ, |φ k - φ (k + s)| ≤ 1) :
    ‖expDiffSeq φ η hη s hs‖ ≤ Real.exp η - 1 :=
  lp.norm_le_of_forall_le (by linarith [Real.one_le_exp hη.le]) fun k ↦ by
    change ‖((Real.exp (η * (φ k - φ (k + s))) - 1 : ℝ) : ℂ)‖ ≤ Real.exp η - 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine abs_exp_sub_one_le ?_
    rw [abs_mul, abs_of_pos hη]
    simpa using mul_le_mul_of_nonneg_left (hs k) hη.le

private lemma combes_thomas_pointwise (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℝ) {K : ℝ} (hK : 0 < K)
    (hunit : IsUnit (discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ))
    (hRx_le :
      ‖Ring.inverse (discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ)‖ ≤ K)
    (m n : ℤ) :
    let η := Real.log (1 + (4 * K)⁻¹)
    ‖(Ring.inverse (discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ)
      (basisVec m)) n‖ ≤ 2 * K * Real.exp (-η * |(n - m : ℝ)|) := by
  intro η
  have hexpη : Real.exp η = 1 + (4 * K)⁻¹ := Real.exp_log (by positivity)
  have hη : 0 < η :=
    Real.log_pos (by linarith [inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) hK)])
  let H := discreteSchrodinger V
  let Aop := H - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
  let Rx := Ring.inverse Aop
  have hRxA : Rx * Aop = 1 := Ring.inverse_mul_cancel Aop hunit
  have hARx : Aop * Rx = 1 := Ring.mul_inverse_cancel Aop hunit
  let L : ℕ := (n - m).natAbs
  let φ : ℤ → ℝ := fun k ↦ min |(k - m : ℝ)| (L : ℝ)
  have hφ_nn : ∀ k, 0 ≤ φ k := fun k ↦ le_min (abs_nonneg _) (Nat.cast_nonneg L)
  have hφ_le : ∀ k, φ k ≤ (L : ℝ) := fun k ↦ min_le_right _ _
  have hφ_m : φ m = 0 := by
    simp only [φ, sub_self, abs_zero]
    exact min_eq_left (Nat.cast_nonneg L)
  have hφ_n : φ n = |(n - m : ℝ)| := by
    have hL : (L : ℝ) = |(n - m : ℝ)| := by
      dsimp [L]; rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [φ, hL, min_self]
  have hφ_step : ∀ s : ℤ, |s| ≤ 1 → ∀ k : ℤ, |φ k - φ (k + s)| ≤ 1 := fun s hs k ↦ by
    calc |φ k - φ (k + s)|
        ≤ abs (|(k - m : ℝ)| - |((k + s : ℤ) - m : ℝ)|) := by
          simpa [φ] using abs_min_sub_min_le |(k - m : ℝ)| |((k + s : ℤ) - m : ℝ)| (L : ℝ)
      _ ≤ |(k - m : ℝ) - ((k + s : ℤ) - m : ℝ)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(s : ℝ)| := by push_cast; rw [show (k : ℝ) - m - (k + s - m) = -s by ring, abs_neg]
      _ ≤ 1 := by exact_mod_cast hs
  let dE : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun k ↦ (Real.exp (η * φ k) : ℂ), memℓp_infty ⟨Real.exp (η * L), by
      rintro _ ⟨k, rfl⟩; dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφ_le k) hη.le)⟩⟩
  let dEi : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨fun k ↦ (Real.exp (-(η * φ k)) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩; dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le (hφ_nn k)))⟩⟩
  let dPlus := expDiffSeq φ η hη 1 (hφ_step 1 (by decide))
  let dMinus := expDiffSeq φ η hη (-1) (hφ_step (-1) (by decide))
  let D : ℓ²ℤ →L[ℂ] ℓ²ℤ := lp.diagonalCLM (p := 2) dE
  let Di : ℓ²ℤ →L[ℂ] ℓ²ℤ := lp.diagonalCLM (p := 2) dEi
  let S : ℓ²ℤ →L[ℂ] ℓ²ℤ := bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Si : ℓ²ℤ →L[ℂ] ℓ²ℤ := bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hDDi : D * Di = 1 := by
    ext ψ k; simp only [D, Di, mul_apply_eq_comp, one_apply_eq_self, lp.diagonalCLM_apply]
    change (Real.exp (η * φ k) : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k) = ψ k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hDiD : Di * D = 1 := by
    ext ψ k; simp only [D, Di, mul_apply_eq_comp, one_apply_eq_self, lp.diagonalCLM_apply]
    change (Real.exp (-(η * φ k)) : ℂ) * ((Real.exp (η * φ k) : ℂ) * ψ k) = ψ k
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  let P : ℓ²ℤ →L[ℂ] ℓ²ℤ := D * Aop * Di - Aop
  have hP_eq : P = lp.diagonalCLM (p := 2) dPlus * S + lp.diagonalCLM (p := 2) dMinus * Si := by
    ext ψ k
    have hexp_p : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ (k + 1))) : ℂ) =
        (Real.exp (η * (φ k - φ (k + 1))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_m : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ (k - 1))) : ℂ) =
        (Real.exp (η * (φ k - φ (k - 1))) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hexp_0 : (Real.exp (η * φ k) : ℂ) * (Real.exp (-(η * φ k)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    simp only [P, D, Di, Aop, H, S, Si, sub_apply, add_apply, mul_apply_eq_comp, smul_apply,
      ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.diagonalCLM_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      bilateralShift_apply, bilateralShift_symm_apply, discreteSchrodinger_apply]
    change (Real.exp (η * φ k) : ℂ) *
        ((Real.exp (-(η * φ (k + 1))) : ℂ) * ψ (k + 1) +
          (V k : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k) +
          (Real.exp (-(η * φ (k - 1))) : ℂ) * ψ (k - 1) -
          (E : ℂ) * ((Real.exp (-(η * φ k)) : ℂ) * ψ k)) -
        (ψ (k + 1) + (V k : ℂ) * ψ k + ψ (k - 1) - (E : ℂ) * ψ k) =
      ((Real.exp (η * (φ k - φ (k + 1))) - 1 : ℝ) : ℂ) * ψ (k + 1) +
        ((Real.exp (η * (φ k - φ (k + (-1)))) - 1 : ℝ) : ℂ) * ψ (k - 1)
    rw [show k + (-1 : ℤ) = k - 1 by ring, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination ψ (k + 1) * hexp_p + ψ (k - 1) * hexp_m +
      ((V k : ℂ) - (E : ℂ)) * ψ k * hexp_0
  have hP_le : ‖P‖ ≤ (2 * K)⁻¹ := by
    rw [hP_eq]
    have hS_le : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound S zero_le_one fun ψ ↦ by simp [S]
    have hSi_le : ‖Si‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound Si zero_le_one fun ψ ↦ by simp [Si]
    have h1 := norm_add_le (lp.diagonalCLM (p := 2) dPlus * S) (lp.diagonalCLM (p := 2) dMinus * Si)
    have h2 : ‖lp.diagonalCLM (p := 2) dPlus * S‖ ≤ Real.exp η - 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [lp.norm_diagonalCLM]
      exact (mul_le_mul (norm_expDiffSeq_le φ η hη 1 _) hS_le (norm_nonneg S)
        (by linarith [Real.one_le_exp hη.le])).trans_eq (mul_one _)
    have h3 : ‖lp.diagonalCLM (p := 2) dMinus * Si‖ ≤ Real.exp η - 1 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [lp.norm_diagonalCLM]
      exact (mul_le_mul (norm_expDiffSeq_le φ η hη (-1) _) hSi_le (norm_nonneg Si)
        (by linarith [Real.one_le_exp hη.le])).trans_eq (mul_one _)
    have h2e : 2 * (Real.exp η - 1) = (2 * K)⁻¹ := by
      rw [hexpη, show (4 * K : ℝ) = 2 * (2 * K) by ring, mul_inv]; ring
    linarith
  have hconj_norm := conj_resolvent_bound hK hRx_le hRxA hARx hDDi hDiD rfl hP_le
  have hDi_single : Di (basisVec m) = basisVec m := by
    simp only [Di, basisVec, lp.diagonalCLM_single]
    congr 1; change (Real.exp (-(η * φ m)) : ℂ) * 1 = 1
    rw [hφ_m, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  have hstep : ‖(D (Rx (basisVec m))) n‖ ≤ 2 * K := by
    have h1 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (D (Rx (basisVec m))) n
    have h2 : D (Rx (basisVec m)) = (D * Rx * Di) (basisVec m) := by
      simp only [mul_apply_eq_comp, hDi_single]
    have h3 := (D * Rx * Di).le_opNorm (basisVec m)
    rw [← h2, show ‖basisVec m‖ = 1 by simp [basisVec], mul_one] at h3
    exact h1.trans (h3.trans hconj_norm)
  have hD_eval :
      ‖(D (Rx (basisVec m))) n‖ = Real.exp (η * |(n - m : ℝ)|) * ‖(Rx (basisVec m)) n‖ := by
    simp only [D, lp.diagonalCLM_apply]
    change ‖(Real.exp (η * φ n) : ℂ) * (Rx (basisVec m)) n‖ = _
    rw [hφ_n, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hD_eval] at hstep
  have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-η * |(n - m : ℝ)|)).le
  have hcancel : Real.exp (η * |(n - m : ℝ)|) * ‖(Rx (basisVec m)) n‖ *
      Real.exp (-η * |(n - m : ℝ)|) = ‖(Rx (basisVec m)) n‖ := by
    have hexp0 : Real.exp (η * |(n - m : ℝ)|) * Real.exp (-η * |(n - m : ℝ)|) = 1 := by
      rw [← Real.exp_add, show η * |(n - m : ℝ)| + -η * |(n - m : ℝ)| = 0 by ring,
        Real.exp_zero]
    linear_combination ‖(Rx (basisVec m)) n‖ * hexp0
  rwa [hcancel] at hmul

/-- **Combes–Thomas resolvent exponential decay**: for any bounded real potential
$V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ and real energy
$E \notin \mathrm{Spec}_{\mathbb{R}}(H_V)$, there exist $C > 0$ and $\eta > 0$ such that
$\|((H_V - E I)^{-1}\delta_m)_n\| \le C e^{-\eta |n - m|}$ for all $m, n \in \mathbb{Z}$. -/
theorem exists_combesThomas_bound_discreteSchrodinger
    (V : lp (fun _ : ℤ ↦ ℝ) ⊤) {E : ℝ} (hE : E ∉ spectrum ℝ (discreteSchrodinger V)) :
    ∃ C > 0, ∃ η > 0, ∀ m n : ℤ,
      ‖(Ring.inverse (discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ)
        (lp.single 2 m 1)) n‖ ≤ C * Real.exp (-η * |(n - m : ℝ)|) := by
  let Aop := discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
  have hAop_eq : Aop = -(algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - discreteSchrodinger V) := by
    simp only [Aop, algebraMap_real_eq_smul_id, neg_sub]
  have hunit : IsUnit Aop := hAop_eq ▸ (spectrum.notMem_iff.mp hE).neg
  let K : ℝ := max 1 ‖Ring.inverse Aop‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * K, by positivity, Real.log (1 + (4 * K)⁻¹),
    Real.log_pos (by linarith [inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) hK)]),
    fun m n ↦ combes_thomas_pointwise V E hK hunit (le_max_right _ _) m n⟩

/-! ### Periodic Double-Block Spectral Inclusion -/

private lemma int_two_step_induction_at (k₀ : ℤ) {P : ℤ → Prop}
    (h0 : P k₀) (h1 : P (k₀ + 1))
    (hfwd : ∀ n : ℤ, P (n - 1) → P n → P (n + 1))
    (hbwd : ∀ n : ℤ, P n → P (n + 1) → P (n - 1)) (n : ℤ) : P n := by
  let Q : ℤ → Prop := fun m ↦ P (k₀ + m)
  have hQ0 : Q 0 := by simpa [Q] using h0
  have hQ1 : Q 1 := by simpa [Q] using h1
  have hQnat : ∀ k : ℕ, Q k ∧ Q ((k : ℤ) + 1) := fun k ↦ by
    induction k with
    | zero => simpa using ⟨hQ0, hQ1⟩
    | succ k ih =>
      refine ⟨by simpa [Q, Nat.cast_add, Nat.cast_one] using ih.2, ?_⟩
      have hstep := hfwd (k₀ + (k : ℤ) + 1)
        (by simpa [Q, add_sub_cancel_right] using ih.1)
        (by simpa [Q, add_assoc] using ih.2)
      simpa [Q, Nat.cast_add, Nat.cast_one, add_assoc] using hstep
  have hQneg : ∀ k : ℕ, Q (-(k : ℤ)) ∧ Q (1 - (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => simpa using ⟨hQ0, hQ1⟩
    | succ k ih =>
      refine ⟨?_, by simpa [Q, Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm,
        add_left_comm, add_assoc] using ih.1⟩
      have h1' : P (k₀ - (k : ℤ) + 1) := by convert ih.2 using 1; ring
      have hstep := hbwd (k₀ - (k : ℤ)) (by simpa [Q, sub_eq_add_neg] using ih.1) h1'
      simpa [Q, Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        using hstep
  have hQn : Q (n - k₀) := by
    rcases Int.eq_nat_or_neg (n - k₀) with ⟨k, hk | hk⟩ <;> rw [hk]
    · exact (hQnat k).1
    · exact (hQneg k).1
  simpa [Q, add_sub_cancel] using hQn

private lemma eq_zero_of_formalDiff_eq_of_pair_zero {b : ℤ → ℝ} {u : ℤ → ℂ} {E : ℂ}
    (hsol : ∀ n : ℤ, formalDiff 1 b u n = E * u n) {k₀ : ℤ}
    (h0 : u k₀ = 0) (h1 : u (k₀ + 1) = 0) (n : ℤ) : u n = 0 :=
  int_two_step_induction_at k₀ (P := fun m ↦ u m = 0) h0 h1
    (fun m hmm1 hm ↦ by
      have h := hsol m
      rw [formalDiff_apply] at h
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at h
      rw [hmm1, hm, mul_zero, add_zero, mul_zero, add_zero] at h
      exact h)
    (fun m hm hmp1 ↦ by
      have h := hsol m
      rw [formalDiff_apply] at h
      simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at h
      rw [hm, hmp1, mul_zero, zero_add, zero_add, mul_zero] at h
      exact h) n

/-- Nonvanishing at any consecutive site pair for a nonzero formal solution of
$\tau_{1, b} u = E u$: if $u \ne 0$, then $u_{k_0} \ne 0$ or $u_{k_0 + 1} \ne 0$ for every
$k_0 \in \mathbb{Z}$. -/
theorem pair_ne_zero_of_formalDiff_eq {b : ℤ → ℝ} {u : ℤ → ℂ} {E : ℂ}
    (hsol : ∀ n : ℤ, formalDiff 1 b u n = E * u n) (hne : u ≠ 0) (k₀ : ℤ) :
    u k₀ ≠ 0 ∨ u (k₀ + 1) ≠ 0 := by
  by_contra h0
  push Not at h0
  exact hne (funext (eq_zero_of_formalDiff_eq_of_pair_zero hsol h0.1 h0.2))

private lemma transferProd_real_det_one (b : ℤ → ℝ) (E : ℝ) :
    ∀ N : ℕ, (transferProd 1 b (E : ℂ) N).det = 1 ∧
      ∀ i j : Fin 2, (transferProd 1 b (E : ℂ) N i j).im = 0
  | 0 => ⟨by simp, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  | N + 1 => by
    obtain ⟨hdetN, himN⟩ := transferProd_real_det_one b E N
    rw [transferProd_succ, Matrix.det_mul, det_transferStep b one_ne_zero (E : ℂ), one_mul, hdetN]
    refine ⟨rfl, fun i j ↦ ?_⟩
    have himStep : ∀ r s : Fin 2, (transferStep 1 b (E : ℂ) (N : ℤ) r s).im = 0 := fun r s ↦ by
      fin_cases r <;> fin_cases s <;> simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im,
      himStep, himN, mul_zero, zero_mul, add_zero]

private lemma exists_unit_eigenvector_of_sl2_real_trace {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det = 1) (him : ∀ i j : Fin 2, (M i j).im = 0) (htr : ‖M.trace‖ ≤ 2) :
    ∃ (μ : ℂ) (v : Fin 2 → ℂ), ‖μ‖ = 1 ∧ v ≠ 0 ∧ M.mulVec v = μ • v := by
  have htr_im : M.trace.im = 0 := by
    rw [Matrix.trace_fin_two, Complex.add_im, him 0 0, him 1 1, add_zero]
  let t : ℝ := M.trace.re
  have htr_eq : M.trace = (t : ℂ) := Complex.ext rfl htr_im
  have ht_abs : |t| ≤ 2 := by
    rwa [htr_eq, Complex.norm_real, Real.norm_eq_abs] at htr
  have h4t : 0 ≤ 4 - t ^ 2 := by nlinarith [abs_le.mp ht_abs]
  let s : ℝ := Real.sqrt (4 - t ^ 2)
  let μ : ℂ := ((t / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I
  have hμ_norm : ‖μ‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq μ = 1 by
      rw [Complex.normSq_apply, show μ.re = t / 2 by simp [μ], show μ.im = s / 2 by simp [μ]]
      nlinarith [Real.mul_self_sqrt h4t], Real.sqrt_one]
  have hroot : μ ^ 2 - M.trace * μ + 1 = 0 := by
    rw [htr_eq]
    have hsq : (s : ℂ) ^ 2 = 4 - (t : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt h4t
    calc μ ^ 2 - (t : ℂ) * μ + 1
        = ((4 - (t : ℂ) ^ 2 - (s : ℂ) ^ 2) / 4 : ℂ) := by
            dsimp [μ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := by rw [hsq]; ring
  let N : Matrix (Fin 2) (Fin 2) ℂ := M - μ • 1
  have hNdet : N.det = 0 := by
    rw [Matrix.det_fin_two] at hdet ⊢; rw [Matrix.trace_fin_two] at hroot
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero,
      one_ne_zero]
    linear_combination hroot + hdet
  have hvec : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ N.mulVec v = 0 := by
    by_cases h0 : N 0 0 = 0 ∧ N 0 1 = 0
    · by_cases h1 : N 1 0 = 0 ∧ N 1 1 = 0
      · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
      · refine ⟨![N 1 1, -N 1 0], fun h ↦ h1 ⟨?_, ?_⟩, ?_⟩
        · simpa using congrFun h 1
        · simpa using congrFun h 0
        · ext i; fin_cases i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ⟨![N 0 1, -N 0 0], fun h ↦ h0 ⟨?_, ?_⟩, ?_⟩
      · simpa using congrFun h 1
      · simpa using congrFun h 0
      · rw [Matrix.det_fin_two] at hNdet
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · ring
        · linear_combination -hNdet
  obtain ⟨v, hv_ne, hNv⟩ := hvec
  refine ⟨μ, v, hμ_norm, hv_ne, ?_⟩
  ext i
  have hi := congrFun hNv i
  simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
  exact hi

private lemma exists_floquet_solution_of_eigenvector (V_per : ℤ → ℝ) {L : ℕ}
    (hper : Function.Periodic V_per L) (E : ℝ) (hL : 1 ≤ L) (μ : ℂ) (hμ : ‖μ‖ = 1)
    (v : Fin 2 → ℂ) (hv_ne : v ≠ 0)
    (hMv : (transferProd 1 V_per (E : ℂ) L).mulVec v = μ • v) :
    ∃ u : ℤ → ℂ, u ≠ 0 ∧ (∀ n : ℤ, formalDiff 1 V_per u n = (E : ℂ) * u n) ∧
      (∀ n : ℤ, ‖u (n + (L : ℤ))‖ = ‖u n‖) := by
  let fwd : ℕ → Fin 2 → ℂ := Nat.rec v fun k w ↦
    (transferStep 1 V_per (E : ℂ) (k : ℤ)).mulVec w
  let bwd : ℕ → Fin 2 → ℂ := Nat.rec v fun k w ↦
    ![w 1, ((E : ℂ) - (V_per (-(k : ℤ) - 1) : ℂ)) * w 1 - w 0]
  let u : ℤ → ℂ := fun n ↦ if 0 ≤ n then fwd n.toNat 0 else bwd (-n).toNat 0
  have hfwd_prod : ∀ k : ℕ, fwd k = (transferProd 1 V_per (E : ℂ) k).mulVec v := fun k ↦ by
    induction k with
    | zero => simp [fwd]
    | succ k ih =>
      change (transferStep 1 V_per (E : ℂ) (k : ℤ)).mulVec (fwd k) = _
      rw [ih, transferProd_succ, Matrix.mulVec_mulVec]
  have hfwd_one : ∀ k : ℕ, fwd (k + 1) 1 = fwd k 0 := fun k ↦ by
    change (transferStep 1 V_per (E : ℂ) (k : ℤ)).mulVec (fwd k) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfwd_zero : ∀ k : ℕ,
      fwd (k + 1) 0 = ((E : ℂ) - (V_per (k : ℤ) : ℂ)) * fwd k 0 - fwd k 1 := fun k ↦ by
    change (transferStep 1 V_per (E : ℂ) (k : ℤ)).mulVec (fwd k) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hu_nat : ∀ k : ℕ, u (k : ℤ) = fwd k 0 := fun k ↦ by simp [u]
  have hu_neg : ∀ k : ℕ, u (-(k : ℤ)) = bwd k 0 := fun k ↦ by
    cases k with
    | zero => simp [u, fwd, bwd]
    | succ k =>
      dsimp only [u]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, neg_neg, Int.toNat_natCast]
  have hu_neg_sub_one : ∀ k : ℕ, u (-(k : ℤ) - 1) = bwd k 1 := fun k ↦ by
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, hu_neg (k + 1)]
    rfl
  have hu_zero_eq : u 0 = v 0 := by simpa [fwd] using hu_nat 0
  have hu_m1_eq : u (-1) = v 1 := by simpa [bwd] using hu_neg_sub_one 0
  have hu_sol : ∀ n : ℤ, formalDiff 1 V_per u n = (E : ℂ) * u n := fun n ↦ by
    rw [formalDiff_apply]
    simp only [Pi.one_apply, Complex.ofReal_one, one_mul]
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · let k : ℕ := (-n - 1).toNat
      have hn_eq : n = -(k : ℤ) - 1 := by dsimp [k]; omega
      rw [hn_eq]
      have hp : u (-(k : ℤ) - 1 + 1) = bwd k 0 := by
        rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega, hu_neg k]
      have hm : u (-(k : ℤ) - 1 - 1) = bwd (k + 1) 1 := by
        rw [show -(k : ℤ) - 1 - 1 = -((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
          hu_neg_sub_one (k + 1)]
      rw [hp, hu_neg_sub_one k, hm]
      change bwd k 0 + (V_per (-(k : ℤ) - 1) : ℂ) * bwd k 1 +
        (((E : ℂ) - (V_per (-(k : ℤ) - 1) : ℂ)) * bwd k 1 - bwd k 0) = (E : ℂ) * bwd k 1
      ring
    · have h1 : u 1 = fwd 1 0 := hu_nat 1
      have hf0 := hfwd_zero 0
      change fwd 1 0 = _ at hf0
      rw [zero_add, zero_sub, h1, hu_zero_eq, hu_m1_eq, hf0]
      change ((E : ℂ) - (V_per 0 : ℂ)) * v 0 - v 1 + (V_per 0 : ℂ) * v 0 + v 1 = (E : ℂ) * v 0
      ring
    · let k : ℕ := (n - 1).toNat
      have hn_eq : n = ((k + 1 : ℕ) : ℤ) := by dsimp [k]; omega
      rw [hn_eq]
      have hp : u (((k + 1 : ℕ) : ℤ) + 1) = fwd (k + 2) 0 := by exact_mod_cast hu_nat (k + 2)
      have h0 : u (k + 1 : ℕ) = fwd (k + 1) 0 := hu_nat (k + 1)
      have hm : u (((k + 1 : ℕ) : ℤ) - 1) = fwd k 0 := by
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, hu_nat]
      rw [hp, h0, hm, hfwd_zero (k + 1), hfwd_one k]
      push_cast; ring
  have hu_ne : u ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by
    fin_cases i
    · change v 0 = 0; rw [← hu_zero_eq]; exact congrFun h0 0
    · change v 1 = 0; rw [← hu_m1_eq]; exact congrFun h0 (-1))
  have hshift_sol : ∀ n : ℤ, formalDiff 1 V_per (fun m ↦ u (m + (L : ℤ)) - μ * u m) n =
      (E : ℂ) * (u (n + (L : ℤ)) - μ * u n) := fun n ↦ by
    have h1 := hu_sol (n + (L : ℤ))
    have h2 := hu_sol n
    simp only [formalDiff_apply, Pi.one_apply, Complex.ofReal_one, one_mul] at h1 h2 ⊢
    rw [show n + (L : ℤ) + 1 = n + 1 + (L : ℤ) by omega,
      show n + (L : ℤ) - 1 = n - 1 + (L : ℤ) by omega, hper n] at h1
    linear_combination h1 - μ * h2
  have hw_m1 : u (-1 + (L : ℤ)) - μ * u (-1) = 0 := by
    have hLm1 : (-1 : ℤ) + (L : ℤ) = ((L - 1 : ℕ) : ℤ) := by omega
    rw [hLm1, hu_nat (L - 1), ← hfwd_one (L - 1), show L - 1 + 1 = L by omega, hfwd_prod L, hMv,
      Pi.smul_apply, smul_eq_mul, hu_m1_eq, sub_self]
  have hw_0 : u (0 + (L : ℤ)) - μ * u 0 = 0 := by
    rw [zero_add, hu_nat L, hfwd_prod L, hMv, Pi.smul_apply, smul_eq_mul, hu_zero_eq, sub_self]
  have hfloq : ∀ n : ℤ, u (n + (L : ℤ)) = μ * u n := fun n ↦
    sub_eq_zero.mp (eq_zero_of_formalDiff_eq_of_pair_zero hshift_sol hw_m1 (by simpa using hw_0) n)
  refine ⟨u, hu_ne, hu_sol, fun n ↦ ?_⟩
  rw [hfloq n, norm_mul, hμ, one_mul]

private lemma periodic_norm_zpow {u : ℤ → ℂ} {L : ℕ}
    (hper : ∀ n : ℤ, ‖u (n + (L : ℤ))‖ = ‖u n‖) (m n : ℤ) :
    ‖u (n + m * (L : ℤ))‖ = ‖u n‖ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show n + ((k : ℤ) + 1) * (L : ℤ) = (n + (k : ℤ) * (L : ℤ)) + (L : ℤ) by ring, hper, ih]
  | pred k ih =>
    have h := hper (n + (-(k : ℤ) - 1) * (L : ℤ))
    rw [show n + (-(k : ℤ) - 1) * (L : ℤ) + (L : ℤ) = n + -(k : ℤ) * (L : ℤ) by ring, ih] at h
    exact h.symm

private lemma exists_normalized_floquet_solution (V_per : ℤ → ℝ) {L : ℕ}
    (hper : Function.Periodic V_per L) (E : ℝ) (a : ℤ) (hL4 : 4 ≤ L)
    (htr : ‖(transferProd 1 V_per (E : ℂ) L).trace‖ ≤ 2) :
    ∃ (u : ℤ → ℂ) (r₀ : ℤ),
      r₀ ∈ Finset.Ico (a - (L : ℤ) + ((L / 2 : ℕ) : ℤ)) (a + ((L / 2 : ℕ) : ℤ)) ∧
      ‖u r₀‖ = 1 ∧ (∀ k : ℤ, ‖u k‖ ≤ 1) ∧
      (∀ n : ℤ, formalDiff 1 V_per u n = (E : ℂ) * u n) := by
  obtain ⟨hdet, him⟩ := transferProd_real_det_one V_per E L
  obtain ⟨μ, v, hμ, hv_ne, hMv⟩ := exists_unit_eigenvector_of_sl2_real_trace hdet him htr
  obtain ⟨u, hu_ne, hu_sol, hu_norm_per⟩ :=
    exists_floquet_solution_of_eigenvector V_per hper E (by omega) μ hμ v hv_ne hMv
  let c : ℤ := a - (L : ℤ) + ((L / 2 : ℕ) : ℤ)
  let I_mid : Finset ℤ := Finset.Ico c (c + (L : ℤ))
  have hI_mid_eq : I_mid = Finset.Ico (a - (L : ℤ) + ((L / 2 : ℕ) : ℤ)) (a + ((L / 2 : ℕ) : ℤ)) :=
    by dsimp only [I_mid, c]; congr 1; ring
  have hI_ne : I_mid.Nonempty := ⟨c, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := I_mid.exists_mem_eq_sup' hI_ne (fun k ↦ ‖u k‖)
  let M_norm : ℝ := ‖u r₀‖
  have hI_le : ∀ k ∈ I_mid, ‖u k‖ ≤ M_norm := fun k hk ↦
    (I_mid.le_sup' (fun j ↦ ‖u j‖) hk).trans_eq hr₀_max
  have hM_pos : 0 < M_norm := by
    by_contra hM_le
    have hM0 : M_norm = 0 := le_antisymm (not_lt.mp hM_le) (norm_nonneg _)
    have hc0 : u c = 0 := norm_eq_zero.mp <|
      le_antisymm ((hI_le c (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).trans_eq hM0) (norm_nonneg _)
    have hc1 : u (c + 1) = 0 := norm_eq_zero.mp <|
      le_antisymm ((hI_le (c + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans_eq hM0)
        (norm_nonneg _)
    exact hu_ne (funext fun n ↦ eq_zero_of_formalDiff_eq_of_pair_zero hu_sol hc0 hc1 n)
  let u_norm : ℤ → ℂ := fun k ↦ ((M_norm⁻¹ : ℝ) : ℂ) * u k
  refine ⟨u_norm, r₀, hI_mid_eq ▸ hr₀_mem, ?_, fun k ↦ ?_, fun n ↦ ?_⟩
  · simp only [u_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM_pos)]
    exact inv_mul_cancel₀ hM_pos.ne'
  · let q : ℤ := (k - c) / (L : ℤ)
    let r : ℤ := c + (k - c) % (L : ℤ)
    have hL_pos : (0 : ℤ) < (L : ℤ) := by omega
    have hr_mem : r ∈ I_mid := Finset.mem_Ico.mpr
      ⟨by linarith [Int.emod_nonneg (k - c) hL_pos.ne'],
       by linarith [Int.emod_lt_of_pos (k - c) hL_pos]⟩
    have hk_eq : k = r + q * (L : ℤ) := by
      dsimp only [r, q]
      have hdiv := Int.emod_add_mul_ediv (k - c) (L : ℤ)
      linarith [show (k - c) % (L : ℤ) + (L : ℤ) * ((k - c) / (L : ℤ)) = k - c from hdiv]
    have hper_norm : ‖u k‖ = ‖u r‖ := by
      rw [hk_eq]
      exact periodic_norm_zpow hu_norm_per q r
    simp only [u_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM_pos), hper_norm]
    exact (mul_le_mul_of_nonneg_left (hI_le r hr_mem) (inv_pos.mpr hM_pos).le).trans_eq
      (inv_mul_cancel₀ hM_pos.ne')
  · have h := hu_sol n
    simp only [formalDiff_apply, Pi.one_apply, Complex.ofReal_one, one_mul, u_norm] at h ⊢
    linear_combination ((M_norm⁻¹ : ℝ) : ℂ) * h

private lemma boundary_diff_eq (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (V_per : ℤ → ℝ) {E : ℝ} {a : ℤ} {L : ℕ}
    (hL : 4 ≤ L) (hV : ∀ k : ℤ, a - (L : ℤ) ≤ k → k < a + (L : ℤ) → V k = V_per k)
    {u : ℤ → ℂ} (hu : ∀ n : ℤ, formalDiff 1 V_per u n = (E : ℂ) * u n) :
    let ψ : ℓ²ℤ := ∑ k ∈ Finset.Ico (a - (L : ℤ)) (a + (L : ℤ)), lp.single 2 k (u k)
    (∀ k : ℤ, ψ k = if a - (L : ℤ) ≤ k ∧ k < a + (L : ℤ) then u k else 0) ∧
    (discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ) ψ =
      u (a - (L : ℤ)) • basisVec (a - (L : ℤ) - 1) -
      u (a - (L : ℤ) - 1) • basisVec (a - (L : ℤ)) -
      u (a + (L : ℤ)) • basisVec (a + (L : ℤ) - 1) +
      u (a + (L : ℤ) - 1) • basisVec (a + (L : ℤ)) := by
  intro ψ
  have hψ_apply : ∀ k : ℤ, ψ k = if a - (L : ℤ) ≤ k ∧ k < a + (L : ℤ) then u k else 0 := by
    intro k
    have hsum : ∀ s : Finset ℤ, (∑ j ∈ s, lp.single 2 j (u j)) k = if k ∈ s then u k else 0 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b s hb ih =>
        rw [Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih, lp.single_apply, Pi.single_apply]
        by_cases hkb : k = b <;> simp [hkb, hb]
    simpa [ψ, Finset.mem_Ico] using hsum (Finset.Ico (a - (L : ℤ)) (a + (L : ℤ)))
  refine ⟨hψ_apply, ?_⟩
  ext k
  have hu' : ∀ m : ℤ, u (m + 1) + (V_per m : ℂ) * u m + u (m - 1) = (E : ℂ) * u m := fun m ↦ by
    simpa [formalDiff_apply] using hu m
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, lp.coeFn_add,
    lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    discreteSchrodinger_apply, hψ_apply, basisVec, lp.single_apply, Pi.single_apply]
  by_cases h1 : k = a - (L : ℤ) - 1
  · subst h1
    rw [show a - (L : ℤ) - 1 + 1 = a - (L : ℤ) by omega]
    have ha : a - (L : ℤ) ≤ a - (L : ℤ) ∧ a - (L : ℤ) < a + (L : ℤ) := by omega
    have hb : ¬ (a - (L : ℤ) ≤ a - (L : ℤ) - 1 ∧ a - (L : ℤ) - 1 < a + (L : ℤ)) := by omega
    have hc : ¬ (a - (L : ℤ) ≤ a - (L : ℤ) - 1 - 1 ∧ a - (L : ℤ) - 1 - 1 < a + (L : ℤ)) := by
      omega
    have hne2 : a - (L : ℤ) - 1 ≠ a - (L : ℤ) := by omega
    have hne3 : a - (L : ℤ) - 1 ≠ a + (L : ℤ) - 1 := by omega
    have hne4 : a - (L : ℤ) - 1 ≠ a + (L : ℤ) := by omega
    simp only [eq_true ha, eq_false hb, eq_false hc, eq_self, eq_false hne2, eq_false hne3,
      eq_false hne4, ↓reduceIte]
    ring
  · by_cases h2 : k = a - (L : ℤ)
    · subst h2
      have ha : a - (L : ℤ) ≤ a - (L : ℤ) + 1 ∧ a - (L : ℤ) + 1 < a + (L : ℤ) := by omega
      have hb : a - (L : ℤ) ≤ a - (L : ℤ) ∧ a - (L : ℤ) < a + (L : ℤ) := by omega
      have hc : ¬ (a - (L : ℤ) ≤ a - (L : ℤ) - 1 ∧ a - (L : ℤ) - 1 < a + (L : ℤ)) := by omega
      have hne3 : a - (L : ℤ) ≠ a + (L : ℤ) - 1 := by omega
      have hne4 : a - (L : ℤ) ≠ a + (L : ℤ) := by omega
      have hVk : V (a - (L : ℤ)) = V_per (a - (L : ℤ)) := hV _ le_rfl (by omega)
      simp only [eq_true ha, eq_true hb, eq_false hc, eq_false h1, eq_self, eq_false hne3,
        eq_false hne4, ↓reduceIte, hVk]
      linear_combination hu' (a - (L : ℤ))
    · by_cases h3 : k = a + (L : ℤ) - 1
      · subst h3
        rw [show a + (L : ℤ) - 1 + 1 = a + (L : ℤ) by omega]
        have ha : ¬ (a - (L : ℤ) ≤ a + (L : ℤ) ∧ a + (L : ℤ) < a + (L : ℤ)) := by omega
        have hb : a - (L : ℤ) ≤ a + (L : ℤ) - 1 ∧ a + (L : ℤ) - 1 < a + (L : ℤ) := by omega
        have hc : a - (L : ℤ) ≤ a + (L : ℤ) - 1 - 1 ∧ a + (L : ℤ) - 1 - 1 < a + (L : ℤ) := by
          omega
        have hne4 : a + (L : ℤ) - 1 ≠ a + (L : ℤ) := by omega
        have hVk : V (a + (L : ℤ) - 1) = V_per (a + (L : ℤ) - 1) := hV _ (by omega) (by omega)
        have hup := hu' (a + (L : ℤ) - 1)
        rw [show a + (L : ℤ) - 1 + 1 = a + (L : ℤ) by omega] at hup
        simp only [eq_false ha, eq_true hb, eq_true hc, eq_false h1, eq_false h2, eq_self,
          eq_false hne4, ↓reduceIte, hVk]
        linear_combination hup
      · by_cases h4 : k = a + (L : ℤ)
        · subst h4
          have ha : ¬ (a - (L : ℤ) ≤ a + (L : ℤ) + 1 ∧ a + (L : ℤ) + 1 < a + (L : ℤ)) := by
            omega
          have hb : ¬ (a - (L : ℤ) ≤ a + (L : ℤ) ∧ a + (L : ℤ) < a + (L : ℤ)) := by omega
          have hc : a - (L : ℤ) ≤ a + (L : ℤ) - 1 ∧ a + (L : ℤ) - 1 < a + (L : ℤ) := by omega
          simp only [eq_false ha, eq_false hb, eq_true hc, eq_false h1, eq_false h2, eq_false h3,
            eq_self, ↓reduceIte]
          ring
        · by_cases hin : a - (L : ℤ) ≤ k ∧ k < a + (L : ℤ)
          · have ha : a - (L : ℤ) ≤ k + 1 ∧ k + 1 < a + (L : ℤ) := by omega
            have hc : a - (L : ℤ) ≤ k - 1 ∧ k - 1 < a + (L : ℤ) := by omega
            have hVk : V k = V_per k := hV k hin.1 hin.2
            simp only [eq_true ha, eq_true hin, eq_true hc, eq_false h1, eq_false h2, eq_false h3,
              eq_false h4, ↓reduceIte, hVk]
            linear_combination hu' k
          · have ha : ¬ (a - (L : ℤ) ≤ k + 1 ∧ k + 1 < a + (L : ℤ)) := by omega
            have hc : ¬ (a - (L : ℤ) ≤ k - 1 ∧ k - 1 < a + (L : ℤ)) := by omega
            simp only [eq_false ha, eq_false hin, eq_false hc, eq_false h1, eq_false h2,
              eq_false h3, eq_false h4, ↓reduceIte]
            ring

/-- **Periodic double-block spectral inclusion**: if for arbitrarily large periods $L \ge 1$ the
potential $V$ agrees on $[a - L, a + L)$ with an $L$-periodic potential $V_{\mathrm{per}}$ whose
$L$-step transfer matrix at real energy $E$ satisfies
$|\mathrm{tr}\, M^{(L)}(E; 1, V_{\mathrm{per}})| \le 2$, then
$E \in \mathrm{Spec}_{\mathbb{R}}(H_V)$. -/
theorem mem_spectrum_discreteSchrodinger_of_periodicBlocks
    (V : lp (fun _ : ℤ ↦ ℝ) ⊤) (E : ℝ)
    (hblocks : ∀ L₀ : ℕ, ∃ L ≥ L₀, 1 ≤ L ∧ ∃ (V_per : ℤ → ℝ) (a : ℤ),
      Function.Periodic V_per L ∧
      ‖(transferProd 1 V_per (E : ℂ) L).trace‖ ≤ 2 ∧
      ∀ k : ℤ, a - L ≤ k → k < a + L → V k = V_per k) :
    E ∈ spectrum ℝ (discreteSchrodinger V) := by
  by_contra hE
  obtain ⟨C, hC, η, hη, hCT⟩ := exists_combesThomas_bound_discreteSchrodinger V hE
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.log (4 * C) / η)
  have hN₀_exp : 4 * C * Real.exp (-η * (N₀ : ℝ)) < 1 := by
    have hmul : Real.log (4 * C) < η * (N₀ : ℝ) := by
      rw [mul_comm η (N₀ : ℝ)]; exact (div_lt_iff₀ hη).mp hN₀
    have h4C : 4 * C < Real.exp (η * (N₀ : ℝ)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * C)]
      exact Real.exp_lt_exp.mpr hmul
    calc 4 * C * Real.exp (-η * (N₀ : ℝ))
        < Real.exp (η * (N₀ : ℝ)) * Real.exp (-η * (N₀ : ℝ)) :=
          mul_lt_mul_of_pos_right h4C (Real.exp_pos _)
      _ = 1 := by
          rw [← Real.exp_add, show η * (N₀ : ℝ) + -η * (N₀ : ℝ) = 0 by ring, Real.exp_zero]
  obtain ⟨L, hL_ge, _, V_per, a, hper, htr, hV⟩ := hblocks (max 4 (2 * N₀))
  have hL4 : 4 ≤ L := (le_max_left 4 (2 * N₀)).trans hL_ge
  have hN₀_le : N₀ ≤ L / 2 := by
    have h2N : 2 * N₀ ≤ L := (le_max_right 4 (2 * N₀)).trans hL_ge
    omega
  obtain ⟨u, r₀, hr₀_mem, hu_r₀, hu_le, hu_sol⟩ :=
    exists_normalized_floquet_solution V_per hper E a hL4 htr
  let Aop := discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ
  have hAop_eq : Aop = -(algebraMap ℝ (ℓ²ℤ →L[ℂ] ℓ²ℤ) E - discreteSchrodinger V) := by
    simp only [Aop, algebraMap_real_eq_smul_id, neg_sub]
  have hunit : IsUnit Aop := hAop_eq ▸ (spectrum.notMem_iff.mp hE).neg
  let Rx := Ring.inverse Aop
  have hRxA : Rx * Aop = 1 := Ring.inverse_mul_cancel Aop hunit
  let ψ : ℓ²ℤ := ∑ k ∈ Finset.Ico (a - (L : ℤ)) (a + (L : ℤ)), lp.single 2 k (u k)
  obtain ⟨hψ_apply, hAψ⟩ := boundary_diff_eq V V_per hL4 hV hu_sol
  have hψ_eq : ψ =
      u (a - (L : ℤ)) • Rx (basisVec (a - (L : ℤ) - 1)) -
      u (a - (L : ℤ) - 1) • Rx (basisVec (a - (L : ℤ))) -
      u (a + (L : ℤ)) • Rx (basisVec (a + (L : ℤ) - 1)) +
      u (a + (L : ℤ) - 1) • Rx (basisVec (a + (L : ℤ))) := by
    have h1 : Rx (Aop ψ) = ψ := by
      simpa [mul_apply_eq_comp] using congrArg (fun T : ℓ²ℤ →L[ℂ] ℓ²ℤ ↦ T ψ) hRxA
    rw [← h1]
    change Rx ((discreteSchrodinger V - (E : ℂ) • ContinuousLinearMap.id ℂ ℓ²ℤ) ψ) = _
    rw [hAψ]
    simp only [map_add, map_sub, map_smul]
  have hψ_r₀ : ‖ψ r₀‖ = 1 := by
    rw [Finset.mem_Ico] at hr₀_mem
    have hr₀_in : a - (L : ℤ) ≤ r₀ ∧ r₀ < a + (L : ℤ) := by omega
    rw [hψ_apply r₀, ite_eq_left_iff.mpr (fun h ↦ absurd hr₀_in h), hu_r₀]
  have hr₀_dist : ∀ m : ℤ,
      m ∈ ({a - (L : ℤ) - 1, a - (L : ℤ), a + (L : ℤ) - 1, a + (L : ℤ)} : Set ℤ) →
      (N₀ : ℝ) ≤ |(r₀ - m : ℝ)| := fun m hm ↦ by
    rw [Finset.mem_Ico] at hr₀_mem
    have hhalf_ge : (N₀ : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hN₀_le
    have hZ_to_R : ∀ d : ℤ, ((L / 2 : ℕ) : ℤ) ≤ d → ((L / 2 : ℕ) : ℝ) ≤ (d : ℝ) := fun d hd ↦ by
      rw [← Int.cast_natCast (L / 2)]
      exact Int.cast_le.mpr hd
    rcases hm with rfl | rfl | rfl | rfl
    · have hd := hZ_to_R (r₀ - (a - (L : ℤ) - 1)) (by omega)
      rw [Int.cast_sub] at hd; exact hhalf_ge.trans (hd.trans (le_abs_self _))
    · have hd := hZ_to_R (r₀ - (a - (L : ℤ))) (by omega)
      rw [Int.cast_sub] at hd; exact hhalf_ge.trans (hd.trans (le_abs_self _))
    · have hd := hZ_to_R (a + (L : ℤ) - 1 - r₀) (by omega)
      rw [Int.cast_sub] at hd
      exact hhalf_ge.trans (hd.trans (by rw [abs_sub_comm]; exact le_abs_self _))
    · have hd := hZ_to_R (a + (L : ℤ) - r₀) (by omega)
      rw [Int.cast_sub] at hd
      exact hhalf_ge.trans (hd.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  have hterm_le : ∀ p m : ℤ,
      m ∈ ({a - (L : ℤ) - 1, a - (L : ℤ), a + (L : ℤ) - 1, a + (L : ℤ)} : Set ℤ) →
      ‖u p * (Rx (basisVec m)) r₀‖ ≤ C * Real.exp (-η * (N₀ : ℝ)) := fun p m hm ↦ by
    have h2 : ‖(Rx (basisVec m)) r₀‖ ≤ C * Real.exp (-η * (N₀ : ℝ)) :=
      (hCT m r₀).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hr₀_dist m hm])) hC.le)
    rw [norm_mul]
    exact (mul_le_mul (hu_le p) h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have heval := congrArg (fun f : ℓ²ℤ ↦ f r₀) hψ_eq
  simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at heval
  have hbound : ‖ψ r₀‖ ≤ 4 * C * Real.exp (-η * (N₀ : ℝ)) := by
    rw [heval]
    have htri := norm_add_le
      (u (a - (L : ℤ)) * (Rx (basisVec (a - (L : ℤ) - 1))) r₀ -
        u (a - (L : ℤ) - 1) * (Rx (basisVec (a - (L : ℤ)))) r₀ -
        u (a + (L : ℤ)) * (Rx (basisVec (a + (L : ℤ) - 1))) r₀)
      (u (a + (L : ℤ) - 1) * (Rx (basisVec (a + (L : ℤ)))) r₀)
    have htri2 := norm_sub_le
      (u (a - (L : ℤ)) * (Rx (basisVec (a - (L : ℤ) - 1))) r₀ -
        u (a - (L : ℤ) - 1) * (Rx (basisVec (a - (L : ℤ)))) r₀)
      (u (a + (L : ℤ)) * (Rx (basisVec (a + (L : ℤ) - 1))) r₀)
    have htri3 := norm_sub_le
      (u (a - (L : ℤ)) * (Rx (basisVec (a - (L : ℤ) - 1))) r₀)
      (u (a - (L : ℤ) - 1) * (Rx (basisVec (a - (L : ℤ)))) r₀)
    have ht1 := hterm_le (a - (L : ℤ)) (a - (L : ℤ) - 1) (by simp)
    have ht2 := hterm_le (a - (L : ℤ) - 1) (a - (L : ℤ)) (by simp)
    have ht3 := hterm_le (a + (L : ℤ)) (a + (L : ℤ) - 1) (by simp)
    have ht4 := hterm_le (a + (L : ℤ) - 1) (a + (L : ℤ)) (by simp)
    linarith
  linarith

/-- $0$ lies in the real spectrum of the free discrete Laplacian `discreteSchrodinger 0`,
established via $4$-periodic blocks of zero potential. -/
theorem zero_mem_spectrum_discreteSchrodinger_zero :
    (0 : ℝ) ∈ spectrum ℝ (discreteSchrodinger 0) := by
  refine mem_spectrum_discreteSchrodinger_of_periodicBlocks 0 0 fun L₀ ↦ ?_
  refine ⟨4 * (L₀ + 1), by omega, by omega, 0, 0, fun _ ↦ rfl, ?_, fun _ _ _ ↦ rfl⟩
  have hstep4 : ∀ k : ℕ, transferProd 1 (0 : ℤ → ℝ) (0 : ℂ) (4 * k) = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, transferProd_succ, transferProd_succ,
        transferProd_succ, transferProd_succ, ih, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, transferStep_apply_zero_zero,
          transferStep_apply_zero_one, transferStep_apply_one_zero, transferStep_apply_one_one]
  rw [Complex.ofReal_zero, hstep4 (L₀ + 1), Matrix.trace_one, Fintype.card_fin]
  norm_num

end JacobiOperator
