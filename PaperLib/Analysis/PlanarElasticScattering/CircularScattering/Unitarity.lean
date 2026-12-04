module

public import PaperLib.Analysis.PlanarElasticScattering.CircularScattering.Basic

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian

/-!
# Modal Wronskian Identities, Determinant Nonvanishing, and S-Matrix Unitarity

Parity conjugation, regular–outgoing/incoming decompositions, modal Betti–Wronskian symplectic
identities, unconditional nonvanishing of rigid and cavity circular scattering determinants for all
`n ∈ ℤ`, unique exterior modal solvability, unitarity and parity-reciprocity symmetry of the
`2 × 2` modal elastic scattering matrices, and the modal optical theorem.

## Main declarations

- `Elasticity.modalDispIn_eq_parity_star`, `Elasticity.modalTractionIn_eq_parity_star`,
  `Elasticity.modalDispReg_eq_half_add`, `Elasticity.modalTractionReg_eq_half_add`,
  `Elasticity.conjTranspose_modalDispOut_mul_modalTractionOut_sub`,
  `Elasticity.conjTranspose_modalDispIn_mul_modalTractionIn_sub`,
  `Elasticity.conjTranspose_modalDispIn_mul_modalTractionOut_sub`: parity conjugation, regular
  decomposition, and modal Betti–Wronskian symplectic identities.
- `Elasticity.isUnit_modalDispOut`, `Elasticity.det_modalDispOut_ne_zero`,
  `Elasticity.isUnit_modalTractionOut`, `Elasticity.det_modalTractionOut_ne_zero`,
  `Elasticity.rigid_modal_scattered_spec`, `Elasticity.existsUnique_rigid_modal_scattered`,
  `Elasticity.cavity_modal_scattered_spec`, `Elasticity.existsUnique_cavity_modal_scattered`:
  unconditional determinant nonvanishing and unique exterior modal solvability.
- `Elasticity.rigidModalTransitionMatrix_eq_half_sub_one`,
  `Elasticity.cavityModalTransitionMatrix_eq_half_sub_one`,
  `Elasticity.conjTranspose_mul_rigidModalSMatrix`,
  `Elasticity.rigidModalSMatrix_mul_conjTranspose`,
  `Elasticity.conjTranspose_mul_cavityModalSMatrix`,
  `Elasticity.cavityModalSMatrix_mul_conjTranspose`,
  `Elasticity.parity_star_mul_rigidModalSMatrix`, `Elasticity.transpose_rigidModalSMatrix`,
  `Elasticity.parity_star_mul_cavityModalSMatrix`, `Elasticity.transpose_cavityModalSMatrix`,
  `Elasticity.conjTranspose_mul_rigidModalTransitionMatrix`,
  `Elasticity.conjTranspose_mul_cavityModalTransitionMatrix`: S-matrix unitarity, parity
  reciprocity, and modal optical theorems.
-/

public section

namespace Elasticity

open Filter Matrix

/-! ### Parity Conjugation and Modal Betti–Wronskian Symplectic Flux Identities -/

section ModalWronskianIdentities

private lemma deriv_ofReal_besselJ_int (n : ℤ) (x : ℝ) :
    deriv (fun r : ℝ ↦ (Real.besselJ n r : ℂ)) x = ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((Real.contDiff_besselJ_int n).contDiffAt.differentiableAt (by norm_num)).hasDerivAt))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma deriv_hankelH1Int_add_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (Complex.hankelH1Int n) x + deriv (Complex.hankelH2Int n) x =
      2 * deriv (fun r : ℝ ↦ (Real.besselJ n r : ℂ)) x := by
  rw [Complex.deriv_hankelH1Int_eq_add n hx, Complex.deriv_hankelH2Int_eq_sub n hx,
    deriv_ofReal_besselJ_int]; ring

private lemma star_hankelH1Int_mul_deriv_sub (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (starRingEnd ℂ) (Complex.hankelH1Int n x) * deriv (Complex.hankelH1Int n) x -
      (starRingEnd ℂ) (deriv (Complex.hankelH1Int n) x) * Complex.hankelH1Int n x =
      (4 : ℂ) * Complex.I / ((Real.pi : ℂ) * (x : ℂ)) := by
  change star (Complex.hankelH1Int n x) * deriv (Complex.hankelH1Int n) x -
      star (deriv (Complex.hankelH1Int n) x) * Complex.hankelH1Int n x = _
  rw [Complex.star_hankelH1Int, ← Complex.deriv_hankelH2Int_eq_star n hx]
  linear_combination -(Complex.wronskian_hankelH1Int_hankelH2Int n hx)

/-- Parity conjugation `D_n^{in} = Σ_3 (D_n^{out}.map star) Σ_3` between modal displacement
matrices. -/
theorem modalDispIn_eq_parity_star {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    modalDispIn lam mu rho omega a n =
      parityDiagMat * (modalDispOut lam mu rho omega a n).map star * parityDiagMat := by
  have halpha := mul_pos (pWaveNumber_pos hrho homega hell.2) ha
  have hbeta := mul_pos (sWaveNumber_pos hrho homega hell.1) ha
  ext i j; rw [modalDispIn_def, modalDispOut_def, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← Complex.star_hankelH1Int, Complex.deriv_hankelH2Int_eq_star _ halpha,
      Complex.deriv_hankelH2Int_eq_star _ hbeta, Complex.conj_ofReal]

/-- Parity conjugation `T_n^{in} = Σ_3 (T_n^{out}.map star) Σ_3` between modal traction matrices. -/
theorem modalTractionIn_eq_parity_star {lam mu rho omega a : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    modalTractionIn lam mu rho omega a n =
      parityDiagMat * (modalTractionOut lam mu rho omega a n).map star * parityDiagMat := by
  have halpha := mul_pos (pWaveNumber_pos hrho homega hell.2) ha
  have hbeta := mul_pos (sWaveNumber_pos hrho homega hell.1) ha
  ext i j; rw [modalTractionIn_def, modalTractionOut_def, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ← Complex.star_hankelH1Int, Complex.deriv_hankelH2Int_eq_star _ halpha,
      Complex.deriv_hankelH2Int_eq_star _ hbeta, Complex.conj_ofReal, map_ofNat]

/-- Regular–outgoing/incoming decomposition `D_n^{reg} = 2⁻¹ • (D_n^{out} + D_n^{in})`. -/
theorem modalDispReg_eq_half_add {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    modalDispReg lam mu rho omega a n =
      (2 : ℂ)⁻¹ • (modalDispOut lam mu rho omega a n + modalDispIn lam mu rho omega a n) := by
  have hJp := (Complex.hankelH1Int_add_hankelH2Int n (pWaveNumber lam mu rho omega * a)).symm
  have hJs := (Complex.hankelH1Int_add_hankelH2Int n (sWaveNumber mu rho omega * a)).symm
  have hdJp := (deriv_hankelH1Int_add_hankelH2Int n
    (mul_pos (pWaveNumber_pos hrho homega hell.2) ha)).symm
  have hdJs := (deriv_hankelH1Int_add_hankelH2Int n
    (mul_pos (sWaveNumber_pos hrho homega hell.1) ha)).symm
  ext i j; rw [modalDispReg_def, modalDispOut_def, modalDispIn_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, modalDispMatrix_zero_zero,
    modalDispMatrix_zero_one, modalDispMatrix_one_zero, modalDispMatrix_one_one]
  · linear_combination (2 : ℂ)⁻¹ * (a : ℂ)⁻¹ * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) * hdJp
  · linear_combination (2 : ℂ)⁻¹ * (a : ℂ)⁻¹ * Complex.I * (n : ℂ) * hJs
  · linear_combination (2 : ℂ)⁻¹ * (a : ℂ)⁻¹ * Complex.I * (n : ℂ) * hJp
  · linear_combination -(2 : ℂ)⁻¹ * (a : ℂ)⁻¹ * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) * hdJs

/-- Regular–outgoing/incoming decomposition `T_n^{reg} = 2⁻¹ • (T_n^{out} + T_n^{in})`. -/
theorem modalTractionReg_eq_half_add {lam mu rho omega a : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    modalTractionReg lam mu rho omega a n =
      (2 : ℂ)⁻¹ •
        (modalTractionOut lam mu rho omega a n + modalTractionIn lam mu rho omega a n) := by
  have hJp := (Complex.hankelH1Int_add_hankelH2Int n (pWaveNumber lam mu rho omega * a)).symm
  have hJs := (Complex.hankelH1Int_add_hankelH2Int n (sWaveNumber mu rho omega * a)).symm
  have hdJp := (deriv_hankelH1Int_add_hankelH2Int n
    (mul_pos (pWaveNumber_pos hrho homega hell.2) ha)).symm
  have hdJs := (deriv_hankelH1Int_add_hankelH2Int n
    (mul_pos (sWaveNumber_pos hrho homega hell.1) ha)).symm
  ext i j; rw [modalTractionReg_def, modalTractionOut_def, modalTractionIn_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, modalTractionMatrix_zero_zero,
    modalTractionMatrix_zero_one, modalTractionMatrix_one_zero, modalTractionMatrix_one_one]
  · linear_combination (2 : ℂ)⁻¹ * ((mu / a ^ 2 : ℝ) : ℂ) *
      (((2 * (n : ℝ) ^ 2 - (sWaveNumber mu rho omega * a) ^ 2 : ℝ) : ℂ) * hJp -
        2 * ((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) * hdJp)
  · linear_combination (2 : ℂ)⁻¹ * ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ)) *
      (((sWaveNumber mu rho omega * a : ℝ) : ℂ) * hdJs - hJs)
  · linear_combination (2 : ℂ)⁻¹ * ((mu / a ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (n : ℂ)) *
      (((pWaveNumber lam mu rho omega * a : ℝ) : ℂ) * hdJp - hJp)
  · linear_combination (2 : ℂ)⁻¹ * ((mu / a ^ 2 : ℝ) : ℂ) *
      ((((sWaveNumber mu rho omega * a) ^ 2 - 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) * hJs +
        2 * ((sWaveNumber mu rho omega * a : ℝ) : ℂ) * hdJs)

/-- Outgoing modal Betti–Wronskian symplectic identity:
`(D_n^{out})ᴴ T_n^{out} - (T_n^{out})ᴴ D_n^{out} = (4 ρ ω^2 / (π a)) i I_2`. -/
theorem conjTranspose_modalDispOut_mul_modalTractionOut_sub
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (modalDispOut lam mu rho omega a n).conjTranspose * modalTractionOut lam mu rho omega a n -
      (modalTractionOut lam mu rho omega a n).conjTranspose * modalDispOut lam mu rho omega a n =
      ((4 * rho * omega ^ 2 / (Real.pi * a) : ℝ) : ℂ) •
        Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hkpC : (pWaveNumber lam mu rho omega : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pWaveNumber_pos hrho homega hell.2).ne'
  have hksC : (sWaveNumber mu rho omega : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sWaveNumber_pos hrho homega hell.1).ne'
  have hwp := star_hankelH1Int_mul_deriv_sub n (mul_pos (pWaveNumber_pos hrho homega hell.2) ha)
  have hws := star_hankelH1Int_mul_deriv_sub n (mul_pos (sWaveNumber_pos hrho homega hell.1) ha)
  rw [Complex.ofReal_mul] at hwp hws
  have hks : (mu : ℂ) * (sWaveNumber mu rho omega : ℂ) ^ 2 = (rho : ℂ) * (omega : ℂ) ^ 2 := by
    exact_mod_cast mul_sWaveNumber_sq hrho.le hell.1 omega
  ext i j
  rw [modalDispOut_def, modalTractionOut_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), modalDispMatrix_zero_zero,
      modalDispMatrix_zero_one, modalDispMatrix_one_zero, modalDispMatrix_one_one,
      modalTractionMatrix_zero_zero, modalTractionMatrix_zero_one, modalTractionMatrix_one_zero,
      modalTractionMatrix_one_one, smul_eq_mul, mul_one, mul_zero, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast, star_mul', star_div₀, star_pow, star_neg, star_inv₀, star_add,
      star_sub, Complex.star_def, map_ofNat, map_intCast, Complex.conj_I, Complex.conj_ofReal]
  · have h1 : (a : ℂ)⁻¹ * ((pWaveNumber lam mu rho omega : ℂ) * (a : ℂ)) *
        ((mu : ℂ) / (a : ℂ) ^ 2) * ((sWaveNumber mu rho omega : ℂ) * (a : ℂ)) ^ 2 *
        ((starRingEnd ℂ) (Complex.hankelH1Int n (pWaveNumber lam mu rho omega * a)) *
          deriv (Complex.hankelH1Int n) (pWaveNumber lam mu rho omega * a) -
         (starRingEnd ℂ) (deriv (Complex.hankelH1Int n) (pWaveNumber lam mu rho omega * a)) *
          Complex.hankelH1Int n (pWaveNumber lam mu rho omega * a)) =
        4 * (rho : ℂ) * (omega : ℂ) ^ 2 / ((Real.pi : ℂ) * (a : ℂ)) * Complex.I := by
      rw [hwp]; field_simp [haC, hpiC, hkpC]; linear_combination hks
    ring_nf; rw [Complex.I_sq]; linear_combination h1
  · ring
  · ring
  · have h2 : (a : ℂ)⁻¹ * ((sWaveNumber mu rho omega : ℂ) * (a : ℂ)) * ((mu : ℂ) / (a : ℂ) ^ 2) *
        ((sWaveNumber mu rho omega : ℂ) * (a : ℂ)) ^ 2 *
        ((starRingEnd ℂ) (Complex.hankelH1Int n (sWaveNumber mu rho omega * a)) *
          deriv (Complex.hankelH1Int n) (sWaveNumber mu rho omega * a) -
         (starRingEnd ℂ) (deriv (Complex.hankelH1Int n) (sWaveNumber mu rho omega * a)) *
          Complex.hankelH1Int n (sWaveNumber mu rho omega * a)) =
        4 * (rho : ℂ) * (omega : ℂ) ^ 2 / ((Real.pi : ℂ) * (a : ℂ)) * Complex.I := by
      rw [hws]; field_simp [haC, hpiC, hksC]; linear_combination hks
    ring_nf; rw [Complex.I_sq]; linear_combination h2

/-- Incoming modal Betti–Wronskian symplectic identity:
`(D_n^{in})ᴴ T_n^{in} - (T_n^{in})ᴴ D_n^{in} = -(4 ρ ω^2 / (π a)) i I_2`. -/
theorem conjTranspose_modalDispIn_mul_modalTractionIn_sub
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (modalDispIn lam mu rho omega a n).conjTranspose * modalTractionIn lam mu rho omega a n -
      (modalTractionIn lam mu rho omega a n).conjTranspose * modalDispIn lam mu rho omega a n =
      -(((4 * rho * omega ^ 2 / (Real.pi * a) : ℝ) : ℂ) •
        Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hconj_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (A.map star).conjTranspose * B.map star = (A.conjTranspose * B).map star := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hp_assoc : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (parityDiagMat * M * parityDiagMat).conjTranspose =
        parityDiagMat * M.conjTranspose * parityDiagMat := fun M ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_parityDiagMat,
      Matrix.mul_assoc]
  have hmid : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (parityDiagMat * A * parityDiagMat) * (parityDiagMat * B * parityDiagMat) =
        parityDiagMat * (A * B) * parityDiagMat := fun A B ↦ by
    calc (parityDiagMat * A * parityDiagMat) * (parityDiagMat * B * parityDiagMat)
        = parityDiagMat * (A * ((parityDiagMat * parityDiagMat) * B)) * parityDiagMat := by
          simp only [Matrix.mul_assoc]
      _ = parityDiagMat * (A * B) * parityDiagMat := by rw [parityDiagMat_mul_self, Matrix.one_mul]
  have hsub_map : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      parityDiagMat * A.map star * parityDiagMat - parityDiagMat * B.map star * parityDiagMat =
        parityDiagMat * (A - B).map star * parityDiagMat := fun A B ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  rw [modalDispIn_eq_parity_star hrho homega hell ha n,
    modalTractionIn_eq_parity_star hrho homega hell ha n, hp_assoc, hp_assoc, hmid, hmid,
    hconj_mul, hconj_mul, hsub_map,
    conjTranspose_modalDispOut_mul_modalTractionOut_sub hrho homega hell ha n]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Complex.conj_ofReal, map_ofNat]

/-- Bilinear Betti reciprocity between incoming and outgoing modal matrices:
`(D_n^{in})ᴴ T_n^{out} - (T_n^{in})ᴴ D_n^{out} = 0`. -/
theorem conjTranspose_modalDispIn_mul_modalTractionOut_sub
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (modalDispIn lam mu rho omega a n).conjTranspose * modalTractionOut lam mu rho omega a n -
      (modalTractionIn lam mu rho omega a n).conjTranspose * modalDispOut lam mu rho omega a n =
      0 := by
  have halpha := mul_pos (pWaveNumber_pos hrho homega hell.2) ha
  have hbeta := mul_pos (sWaveNumber_pos hrho homega hell.1) ha
  ext i j
  rw [modalDispIn_def, modalTractionIn_def, modalDispOut_def, modalTractionOut_def,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.conjTranspose_apply, Matrix.zero_apply,
      modalDispMatrix_zero_zero, modalDispMatrix_zero_one, modalDispMatrix_one_zero,
      modalDispMatrix_one_one, modalTractionMatrix_zero_zero, modalTractionMatrix_zero_one,
      modalTractionMatrix_one_zero, modalTractionMatrix_one_one,
      Complex.deriv_hankelH2Int_eq_star _ halpha, Complex.deriv_hankelH2Int_eq_star _ hbeta,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast, star_mul', star_div₀, star_pow, star_neg,
      star_inv₀, star_add, star_sub, Complex.star_hankelH2Int, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, map_ofNat, map_intCast, Complex.conj_I,
      Complex.conj_ofReal] <;>
    ring

end ModalWronskianIdentities

/-! ### Unconditional Determinant Nonvanishing and Unique Modal Exterior Solvability -/

section DeterminantNonvanishingAndSolvability

private lemma isUnit_of_conjTranspose_skew_pairing {D T : Matrix (Fin 2) (Fin 2) ℂ} {gamma : ℝ}
    (hgamma : gamma ≠ 0) (hskew : D.conjTranspose * T - T.conjTranspose * D =
      (gamma : ℂ) • Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) : IsUnit D := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  have hDc : D.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  set c := u - v
  have hquad : dotProduct (star c) ((D.conjTranspose * T - T.conjTranspose * D).mulVec c) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDc,
      Matrix.mulVec_zero, dotProduct_zero, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star, hDc, star_zero, zero_dotProduct, sub_self]
  rw [hskew, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    dotProduct_smul] at hquad
  have hgi_ne := mul_ne_zero (Complex.ofReal_ne_zero.mpr hgamma) Complex.I_ne_zero
  have hsc : star (c 0) * c 0 + star (c 1) * c 1 = 0 := by
    have hmul : ((gamma : ℂ) * Complex.I) * dotProduct (star c) c = 0 := by
      simpa [smul_eq_mul, mul_assoc] using hquad
    simpa [dotProduct, Fin.sum_univ_two] using (mul_eq_zero.mp hmul).resolve_left hgi_ne
  have hnorm : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 = 0 := by
    have hre := congr_arg Complex.re hsc
    have hz : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [show star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
        simpa [Complex.normSq_eq_norm_sq] using Complex.conj_mul' z, Complex.ofReal_re]
    rwa [Complex.add_re, hz, hz, Complex.zero_re] at hre
  have hn0 := sq_nonneg ‖c 0‖; have hn1 := sq_nonneg ‖c 1‖
  have hc0 : c 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hc1 : c 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  ext k; exact sub_eq_zero.mp (by fin_cases k <;> assumption : c k = 0)

private lemma four_mul_rho_omega_sq_div_ne_zero {rho omega a : ℝ}
    (hrho : 0 < rho) (homega : 0 < omega) (ha : 0 < a) :
    4 * rho * omega ^ 2 / (Real.pi * a) ≠ 0 :=
  (div_pos (mul_pos (by linarith) (sq_pos_of_pos homega)) (mul_pos Real.pi_pos ha)).ne'

private lemma conjTranspose_swap_sub_eq_neg {A B : Matrix (Fin 2) (Fin 2) ℂ} :
    B.conjTranspose * A - A.conjTranspose * B = -(A.conjTranspose * B - B.conjTranspose * A) := by
  abel

/-- `modalDispOut` is unconditionally invertible in `M_2(ℂ)` for all `n ∈ ℤ`. -/
theorem isUnit_modalDispOut {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    IsUnit (modalDispOut lam mu rho omega a n) :=
  isUnit_of_conjTranspose_skew_pairing (four_mul_rho_omega_sq_div_ne_zero hrho homega ha)
    (conjTranspose_modalDispOut_mul_modalTractionOut_sub hrho homega hell ha n)

/-- Unconditional nonvanishing `det (D_n^{out}) ≠ 0` of the rigid circular determinant. -/
theorem det_modalDispOut_ne_zero {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (modalDispOut lam mu rho omega a n).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modalDispOut hrho homega hell ha n)).ne_zero

/-- `modalTractionOut` is unconditionally invertible in `M_2(ℂ)` for all `n ∈ ℤ`. -/
theorem isUnit_modalTractionOut {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    IsUnit (modalTractionOut lam mu rho omega a n) := by
  refine isUnit_of_conjTranspose_skew_pairing (T := modalDispOut lam mu rho omega a n)
    (neg_ne_zero.mpr (four_mul_rho_omega_sq_div_ne_zero hrho homega ha)) ?_
  rw [conjTranspose_swap_sub_eq_neg,
    conjTranspose_modalDispOut_mul_modalTractionOut_sub hrho homega hell ha n]
  ext i j; simp

/-- Unconditional nonvanishing `det (T_n^{out}) ≠ 0` of the cavity circular determinant. -/
theorem det_modalTractionOut_ne_zero {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (modalTractionOut lam mu rho omega a n).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modalTractionOut hrho homega hell ha n)).ne_zero

/-- Explicit scattered-amplitude solution `c^{sc} = M_n^{rig} c^{inc}` of
`D_n^{out} c^{sc} = -D_n^{reg} c^{inc}`. -/
theorem rigid_modal_scattered_spec {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) (cInc : Fin 2 → ℂ) :
    (modalDispOut lam mu rho omega a n).mulVec
      ((rigidModalTransitionMatrix lam mu rho omega a n).mulVec cInc) =
      -((modalDispReg lam mu rho omega a n).mulVec cInc) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modalDispOut hrho homega hell ha n)
  rw [rigidModalTransitionMatrix_def, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.neg_mulVec]

/-- Unique solvability of the rigid modal system `D_n^{out} c^{sc} = -D_n^{reg} c^{inc}`. -/
theorem existsUnique_rigid_modal_scattered {lam mu rho omega a : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ)
    (cInc : Fin 2 → ℂ) :
    ∃! cSc : Fin 2 → ℂ, (modalDispOut lam mu rho omega a n).mulVec cSc =
      -((modalDispReg lam mu rho omega a n).mulVec cInc) :=
  ⟨(rigidModalTransitionMatrix lam mu rho omega a n).mulVec cInc,
    rigid_modal_scattered_spec hrho homega hell ha n cInc, fun _ hy ↦
      (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_modalDispOut hrho homega hell ha n))
        (hy.trans (rigid_modal_scattered_spec hrho homega hell ha n cInc).symm)⟩

/-- Explicit scattered-amplitude solution `c^{sc} = M_n^{cav} c^{inc}` of
`T_n^{out} c^{sc} = -T_n^{reg} c^{inc}`. -/
theorem cavity_modal_scattered_spec {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) (cInc : Fin 2 → ℂ) :
    (modalTractionOut lam mu rho omega a n).mulVec
      ((cavityModalTransitionMatrix lam mu rho omega a n).mulVec cInc) =
      -((modalTractionReg lam mu rho omega a n).mulVec cInc) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modalTractionOut hrho homega hell ha n)
  rw [cavityModalTransitionMatrix_def, Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.neg_mulVec]

/-- Unique solvability of the cavity modal system `T_n^{out} c^{sc} = -T_n^{reg} c^{inc}`. -/
theorem existsUnique_cavity_modal_scattered {lam mu rho omega a : ℝ} (hrho : 0 < rho)
    (homega : 0 < omega) (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ)
    (cInc : Fin 2 → ℂ) :
    ∃! cSc : Fin 2 → ℂ, (modalTractionOut lam mu rho omega a n).mulVec cSc =
      -((modalTractionReg lam mu rho omega a n).mulVec cInc) :=
  ⟨(cavityModalTransitionMatrix lam mu rho omega a n).mulVec cInc,
    cavity_modal_scattered_spec hrho homega hell ha n cInc, fun _ hy ↦
      (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_modalTractionOut hrho homega hell ha n))
        (hy.trans (cavity_modal_scattered_spec hrho homega hell ha n cInc).symm)⟩

end DeterminantNonvanishingAndSolvability

/-! ### S-Matrix Unitarity, Parity-Reciprocity Symmetry, and Modal Optical Theorem -/

section SMatrixUnitarityAndOpticalTheorem

private lemma conjTranspose_mul_smatrix_eq_one
    {Aplus Aminus Bplus Bminus : Matrix (Fin 2) (Fin 2) ℂ}
    {gamma : ℝ} (hunit : IsUnit Aplus) (hgamma : gamma ≠ 0)
    (hw_plus : Aplus.conjTranspose * Bplus - Bplus.conjTranspose * Aplus =
      (gamma : ℂ) • Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hw_minus : Aminus.conjTranspose * Bminus - Bminus.conjTranspose * Aminus =
      -((gamma : ℂ) • Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (hw_cross : Aminus.conjTranspose * Bplus - Bminus.conjTranspose * Aplus = 0) :
    ((-Aplus⁻¹ * Aminus).conjTranspose) * (-Aplus⁻¹ * Aminus) = 1 := by
  set S := -Aplus⁻¹ * Aminus
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have htot : Aplus * S + Aminus = 0 := by
    dsimp only [S]; rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, neg_add_cancel]
  have hpair : (Aplus * S + Aminus).conjTranspose * (Bplus * S + Bminus) -
      (Bplus * S + Bminus).conjTranspose * (Aplus * S + Aminus) = 0 := by
    rw [htot, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_self]
  have hw_cross_adj : Aplus.conjTranspose * Bminus - Bplus.conjTranspose * Aminus = 0 := by
    have hadj := congr_arg Matrix.conjTranspose hw_cross
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at hadj
    exact neg_eq_zero.mp (by rwa [← neg_sub] at hadj)
  have hexp : (Aplus * S + Aminus).conjTranspose * (Bplus * S + Bminus) -
      (Bplus * S + Bminus).conjTranspose * (Aplus * S + Aminus) =
      S.conjTranspose * (Aplus.conjTranspose * Bplus - Bplus.conjTranspose * Aplus) * S +
      S.conjTranspose * (Aplus.conjTranspose * Bminus - Bplus.conjTranspose * Aminus) +
      (Aminus.conjTranspose * Bplus - Bminus.conjTranspose * Aplus) * S +
      (Aminus.conjTranspose * Bminus - Bminus.conjTranspose * Aminus) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hexp, hw_plus, hw_minus, hw_cross, hw_cross_adj, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, add_zero] at hpair
  have hgi_ne := mul_ne_zero (Complex.ofReal_ne_zero.mpr hgamma) Complex.I_ne_zero
  ext i j
  have hij := congr_fun (congr_fun hpair i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hgi_ne (by linear_combination hij)

private lemma parity_star_smatrix {Aplus Aminus : Matrix (Fin 2) (Fin 2) ℂ}
    (hunit : IsUnit Aplus) (hpar : Aminus = parityDiagMat * Aplus.map star * parityDiagMat) :
    parityDiagMat * (-Aplus⁻¹ * Aminus).map star * parityDiagMat * (-Aplus⁻¹ * Aminus) = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmap_mul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (X * Y).map star = X.map star * Y.map star :=
    fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
  have hmap_neg : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (-X).map star = -(X.map star) := fun X ↦ by
    ext i j; simp
  have hinv_star : Aplus⁻¹.map star * Aplus.map star = 1 := by
    rw [← hmap_mul, Matrix.nonsing_inv_mul _ hdet]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAminus_star : Aminus.map star = parityDiagMat * Aplus * parityDiagMat := by
    rw [hpar, hmap_mul, hmap_mul, map_star_parityDiagMat]
    rw [show (Aplus.map star).map star = Aplus by ext i j; simp]
  rw [hmap_mul, hmap_neg, hAminus_star, hpar]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hp2 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, parityDiagMat * (parityDiagMat * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, parityDiagMat_mul_self, Matrix.one_mul]
  have hA_cancel : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, Aplus * (Aplus⁻¹ * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hAs_cancel : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      Aplus⁻¹.map star * (Aplus.map star * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hinv_star, Matrix.one_mul]
  simp only [Matrix.mul_assoc]; rw [hp2, hA_cancel, hp2, hAs_cancel, parityDiagMat_mul_self]

private lemma transpose_smatrix_of_unitary_and_parity {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hunitary : S.conjTranspose * S = 1)
    (hpar : parityDiagMat * S.map star * parityDiagMat * S = 1) :
    S.transpose = parityDiagMat * S * parityDiagMat := by
  have hmap := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.map star)
    (Matrix.left_inv_eq_left_inv hpar hunitary).symm
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (X * Y).map star = X.map star * Y.map star :=
    fun X Y ↦ by ext i j; simp [Matrix.mul_apply]
  rwa [show (S.conjTranspose).map star = S.transpose by ext i j; simp, hmul, hmul,
    map_star_parityDiagMat, show (S.map star).map star = S by ext i j; simp] at hmap

private lemma optical_theorem_of_unitary {S M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M = (2 : ℂ)⁻¹ • (S - 1)) (hunitary : S.conjTranspose * S = 1) :
    M.conjTranspose * M = -(2 : ℂ)⁻¹ • (M + M.conjTranspose) := by
  have hS : S = 1 + (2 : ℂ) • M := by rw [hM, smul_smul]; norm_num
  rw [hS, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    star_ofNat, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hunitary
  ext i j; have hij := congr_fun (congr_fun hunitary i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination (4 : ℂ)⁻¹ * hij

/-- Transition-to-scattering matrix relation `M_n^{rig} = 2⁻¹ • (S_n^{rig} - 1)`. -/
theorem rigidModalTransitionMatrix_eq_half_sub_one
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    rigidModalTransitionMatrix lam mu rho omega a n =
      (2 : ℂ)⁻¹ • (rigidModalSMatrix lam mu rho omega a n - 1) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modalDispOut hrho homega hell ha n)
  rw [rigidModalTransitionMatrix_def, rigidModalSMatrix_def,
    modalDispReg_eq_half_add hrho homega hell ha n,
    Matrix.mul_smul, Matrix.mul_add, Matrix.neg_mul, Matrix.nonsing_inv_mul _ hdet]
  ext i j; simp [sub_eq_add_neg]; ring

/-- Transition-to-scattering matrix relation `M_n^{cav} = 2⁻¹ • (S_n^{cav} - 1)`. -/
theorem cavityModalTransitionMatrix_eq_half_sub_one
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    cavityModalTransitionMatrix lam mu rho omega a n =
      (2 : ℂ)⁻¹ • (cavityModalSMatrix lam mu rho omega a n - 1) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modalTractionOut hrho homega hell ha n)
  rw [cavityModalTransitionMatrix_def, cavityModalSMatrix_def,
    modalTractionReg_eq_half_add hrho homega hell ha n,
    Matrix.mul_smul, Matrix.mul_add, Matrix.neg_mul, Matrix.nonsing_inv_mul _ hdet]
  ext i j; simp [sub_eq_add_neg]; ring

/-- Unitarity `(S_n^{rig})ᴴ S_n^{rig} = 1` of the rigid modal elastic scattering matrix. -/
theorem conjTranspose_mul_rigidModalSMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (rigidModalSMatrix lam mu rho omega a n).conjTranspose *
      rigidModalSMatrix lam mu rho omega a n = 1 := by
  rw [rigidModalSMatrix_def]
  exact conjTranspose_mul_smatrix_eq_one (isUnit_modalDispOut hrho homega hell ha n)
    (four_mul_rho_omega_sq_div_ne_zero hrho homega ha)
    (conjTranspose_modalDispOut_mul_modalTractionOut_sub hrho homega hell ha n)
    (conjTranspose_modalDispIn_mul_modalTractionIn_sub hrho homega hell ha n)
    (conjTranspose_modalDispIn_mul_modalTractionOut_sub hrho homega hell ha n)

/-- Right unitarity `S_n^{rig} (S_n^{rig})ᴴ = 1` of the rigid modal scattering matrix. -/
theorem rigidModalSMatrix_mul_conjTranspose
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    rigidModalSMatrix lam mu rho omega a n *
      (rigidModalSMatrix lam mu rho omega a n).conjTranspose = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_rigidModalSMatrix hrho homega hell ha n)

/-- Unitarity `(S_n^{cav})ᴴ S_n^{cav} = 1` of the cavity modal elastic scattering matrix. -/
theorem conjTranspose_mul_cavityModalSMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (cavityModalSMatrix lam mu rho omega a n).conjTranspose *
      cavityModalSMatrix lam mu rho omega a n = 1 := by
  set g0 : ℝ := -(4 * rho * omega ^ 2 / (Real.pi * a))
  have hw_plus : (modalTractionOut lam mu rho omega a n).conjTranspose *
      modalDispOut lam mu rho omega a n -
      (modalDispOut lam mu rho omega a n).conjTranspose *
      modalTractionOut lam mu rho omega a n =
      (g0 : ℂ) • Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [conjTranspose_swap_sub_eq_neg,
      conjTranspose_modalDispOut_mul_modalTractionOut_sub hrho homega hell ha n]
    ext i j; simp [g0]
  have hw_minus : (modalTractionIn lam mu rho omega a n).conjTranspose *
      modalDispIn lam mu rho omega a n -
      (modalDispIn lam mu rho omega a n).conjTranspose *
      modalTractionIn lam mu rho omega a n =
      -((g0 : ℂ) • Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [conjTranspose_swap_sub_eq_neg,
      conjTranspose_modalDispIn_mul_modalTractionIn_sub hrho homega hell ha n]
    ext i j; simp [g0]
  have hw_cross : (modalTractionIn lam mu rho omega a n).conjTranspose *
      modalDispOut lam mu rho omega a n -
      (modalDispIn lam mu rho omega a n).conjTranspose *
      modalTractionOut lam mu rho omega a n = 0 := by
    rw [← neg_sub,
      conjTranspose_modalDispIn_mul_modalTractionOut_sub hrho homega hell ha n, neg_zero]
  rw [cavityModalSMatrix_def]
  exact conjTranspose_mul_smatrix_eq_one (isUnit_modalTractionOut hrho homega hell ha n)
    (neg_ne_zero.mpr (four_mul_rho_omega_sq_div_ne_zero hrho homega ha)) hw_plus hw_minus hw_cross

/-- Right unitarity `S_n^{cav} (S_n^{cav})ᴴ = 1` of the cavity modal scattering matrix. -/
theorem cavityModalSMatrix_mul_conjTranspose
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    cavityModalSMatrix lam mu rho omega a n *
      (cavityModalSMatrix lam mu rho omega a n).conjTranspose = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_cavityModalSMatrix hrho homega hell ha n)

/-- Time-reversal parity inversion `Σ_3 (S_n^{rig}.map star) Σ_3 S_n^{rig} = 1`. -/
theorem parity_star_mul_rigidModalSMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    parityDiagMat * (rigidModalSMatrix lam mu rho omega a n).map star * parityDiagMat *
      rigidModalSMatrix lam mu rho omega a n = 1 := by
  rw [rigidModalSMatrix_def]
  exact parity_star_smatrix (isUnit_modalDispOut hrho homega hell ha n)
    (modalDispIn_eq_parity_star hrho homega hell ha n)

/-- Parity-symmetric reciprocity `(S_n^{rig})ᵀ = Σ_3 S_n^{rig} Σ_3`. -/
theorem transpose_rigidModalSMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (rigidModalSMatrix lam mu rho omega a n).transpose =
      parityDiagMat * rigidModalSMatrix lam mu rho omega a n * parityDiagMat :=
  transpose_smatrix_of_unitary_and_parity
    (conjTranspose_mul_rigidModalSMatrix hrho homega hell ha n)
    (parity_star_mul_rigidModalSMatrix hrho homega hell ha n)

/-- Time-reversal parity inversion `Σ_3 (S_n^{cav}.map star) Σ_3 S_n^{cav} = 1`. -/
theorem parity_star_mul_cavityModalSMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    parityDiagMat * (cavityModalSMatrix lam mu rho omega a n).map star * parityDiagMat *
      cavityModalSMatrix lam mu rho omega a n = 1 := by
  rw [cavityModalSMatrix_def]
  exact parity_star_smatrix (isUnit_modalTractionOut hrho homega hell ha n)
    (modalTractionIn_eq_parity_star hrho homega hell ha n)

/-- Parity-symmetric reciprocity `(S_n^{cav})ᵀ = Σ_3 S_n^{cav} Σ_3`. -/
theorem transpose_cavityModalSMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (cavityModalSMatrix lam mu rho omega a n).transpose =
      parityDiagMat * cavityModalSMatrix lam mu rho omega a n * parityDiagMat :=
  transpose_smatrix_of_unitary_and_parity
    (conjTranspose_mul_cavityModalSMatrix hrho homega hell ha n)
    (parity_star_mul_cavityModalSMatrix hrho homega hell ha n)

/-- Exact modal optical theorem `(M_n^{rig})ᴴ M_n^{rig} = -2⁻¹ • (M_n^{rig} + (M_n^{rig})ᴴ)`. -/
theorem conjTranspose_mul_rigidModalTransitionMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (rigidModalTransitionMatrix lam mu rho omega a n).conjTranspose *
      rigidModalTransitionMatrix lam mu rho omega a n =
      -(2 : ℂ)⁻¹ • (rigidModalTransitionMatrix lam mu rho omega a n +
        (rigidModalTransitionMatrix lam mu rho omega a n).conjTranspose) :=
  optical_theorem_of_unitary (rigidModalTransitionMatrix_eq_half_sub_one hrho homega hell ha n)
    (conjTranspose_mul_rigidModalSMatrix hrho homega hell ha n)

/-- Exact modal optical theorem `(M_n^{cav})ᴴ M_n^{cav} = -2⁻¹ • (M_n^{cav} + (M_n^{cav})ᴴ)`. -/
theorem conjTranspose_mul_cavityModalTransitionMatrix
    {lam mu rho omega a : ℝ} (hrho : 0 < rho) (homega : 0 < omega)
    (hell : IsPlanarStronglyElliptic lam mu) (ha : 0 < a) (n : ℤ) :
    (cavityModalTransitionMatrix lam mu rho omega a n).conjTranspose *
      cavityModalTransitionMatrix lam mu rho omega a n =
      -(2 : ℂ)⁻¹ • (cavityModalTransitionMatrix lam mu rho omega a n +
        (cavityModalTransitionMatrix lam mu rho omega a n).conjTranspose) :=
  optical_theorem_of_unitary (cavityModalTransitionMatrix_eq_half_sub_one hrho homega hell ha n)
    (conjTranspose_mul_cavityModalSMatrix hrho homega hell ha n)

end SMatrixUnitarityAndOpticalTheorem

end Elasticity
