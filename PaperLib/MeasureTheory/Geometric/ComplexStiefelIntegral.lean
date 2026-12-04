module

public import PaperLib.MeasureTheory.Geometric.ComplexStiefelPolar

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius

/-!
# Complex Stiefel Polar Decomposition and Gram Pushforward Integration

This module establishes the normalizing constant `Matrix.polarIntegralConst`, the Gram matrix
pushforward integration formula `Matrix.lintegral_gram_complexGL`, and the polar decomposition
integration formula `Matrix.lintegral_complexGL_polar` on full-column-rank complex `n × k`
matrices under standard Lean axioms.

## Main declarations

* `Matrix.polarIntegralConst`, `Matrix.polarIntegralConst_def`, `Matrix.polarIntegralConst_zero`,
  `Matrix.polarIntegralConst_pos`, `Matrix.polarIntegralConst_one`,
  `Matrix.polarIntegralConst_one_one`, `Matrix.polarIntegralConst_succ`,
  `Matrix.polarIntegralConst_one_eq_mul_volume_ball`: normalizing constant and basic identities.
* `Matrix.lintegral_gram_complexGL`: Gram matrix pushforward integration formula on
  `Matrix.complexGLSet k n`.
* `Matrix.lintegral_complexGL_polar`: polar decomposition integration formula factoring Lebesgue
  integrals on `Matrix.complexGLSet k n` into `Matrix.complexStiefelHaarMeasure k n hkn` and
  weighted `Matrix.hermitianLebesgue k`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal NNReal MatrixOrder

namespace Matrix

section PolarIntegral

/-- The normalizing constant `π^{nk - k(k-1)/2} / ∏_{j=1}^k (n - j)!` in the complex Stiefel polar
decomposition and Gram pushforward integration formulas. -/
noncomputable def polarIntegralConst (k n : ℕ) : ℝ :=
  Real.pi ^ (n * k) /
    (Real.pi ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 1 k, ((n - j).factorial : ℝ))

/-- Definitional unfolding of `Matrix.polarIntegralConst`. -/
theorem polarIntegralConst_def (k n : ℕ) :
    polarIntegralConst k n = Real.pi ^ (n * k) /
      (Real.pi ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 1 k, ((n - j).factorial : ℝ)) := by rfl

/-- Base value `Matrix.polarIntegralConst 0 n = 1`. -/
@[simp] theorem polarIntegralConst_zero (n : ℕ) : polarIntegralConst 0 n = 1 := by
  simp [polarIntegralConst_def]

/-- Positivity of `Matrix.polarIntegralConst`. -/
theorem polarIntegralConst_pos (k n : ℕ) : 0 < polarIntegralConst k n := by
  rw [polarIntegralConst_def]
  exact div_pos (pow_pos Real.pi_pos _) (mul_pos (pow_pos Real.pi_pos _)
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))

/-- Value of `Matrix.polarIntegralConst` for `k = 1`. -/
theorem polarIntegralConst_one (n : ℕ) :
    polarIntegralConst 1 n = Real.pi ^ n / ((n - 1).factorial : ℝ) := by
  simp [polarIntegralConst_def]

/-- Sanity check `Matrix.polarIntegralConst 1 1 = Real.pi`. -/
theorem polarIntegralConst_one_one : polarIntegralConst 1 1 = Real.pi := by
  simp [polarIntegralConst_one]

/-- Inductive recurrence for `Matrix.polarIntegralConst (k + 1) n` when `k + 1 ≤ n`. -/
theorem polarIntegralConst_succ {k n : ℕ} (hk : k + 1 ≤ n) :
    polarIntegralConst (k + 1) n =
      polarIntegralConst k n * (Real.pi ^ (n - k) / ((n - k - 1).factorial : ℝ)) := by
  rw [polarIntegralConst_def, polarIntegralConst_def]
  have hprod_ne : (∏ j ∈ Finset.Icc 1 k, ((n - j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_ne : ((n - k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : ∏ j ∈ Finset.Icc 1 (k + 1), ((n - j).factorial : ℝ) =
      ((n - k - 1).factorial : ℝ) * ∏ j ∈ Finset.Icc 1 k, ((n - j).factorial : ℝ) := by
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.prod_insert (by simp),
      Nat.sub_sub]
  have hexp : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have hsub : n * (k + 1) = n * k + (n - k) + k := by
    have : (n - k) + k = n := by omega
    linarith [show n * (k + 1) = n * k + n by ring]
  rw [Nat.add_sub_cancel, hprod, hexp, hsub, pow_add, pow_add, pow_add]
  field_simp [Real.pi_ne_zero, hprod_ne, hfac_ne]

/-- Relation between `Matrix.polarIntegralConst 1 n` and the volume of the unit ball in
`EuclideanSpace ℂ (Fin n)`. -/
theorem polarIntegralConst_one_eq_mul_volume_ball {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (polarIntegralConst 1 n) =
      (n : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
      Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [InnerProductSpace.volume_ball_of_dim_even hdim (0 : EuclideanSpace ℂ (Fin n)) 1,
    polarIntegralConst_one, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]; congr 1
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
  rw [hfac]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

section Helpers

private def sigmaSwapEquiv (α β : Type*) : ((_ : α) × β) ≃ ((_ : β) × α) :=
  (Equiv.sigmaEquivProd α β).trans ((Equiv.prodComm α β).trans (Equiv.sigmaEquivProd β α).symm)

private noncomputable def matrixColsEquiv (k n : ℕ) :
    Matrix (Fin n) (Fin k) ℂ ≃ᵐ (Fin k → Fin n → ℂ) :=
  (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℂ).symm.trans <|
    (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin k) ↦ ℂ)).symm.trans <|
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (sigmaSwapEquiv (Fin n) (Fin k))).trans <|
        MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin n) ↦ ℂ)

private theorem volume_preserving_matrixColsEquiv (k n : ℕ) :
    MeasurePreserving (matrixColsEquiv k n) volume volume :=
  (TauCeti.measurePreserving_piCurry (fun _ _ ↦ (volume : Measure ℂ))).comp <|
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℂ))
      (sigmaSwapEquiv (Fin n) (Fin k))).comp <|
      (TauCeti.measurePreserving_piCurry (fun _ _ ↦ (volume : Measure ℂ))).symm.comp
        (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℂ).symm

private noncomputable def matrixSplitLastCol (k n : ℕ) :
    Matrix (Fin n) (Fin (k + 1)) ℂ ≃ᵐ Matrix (Fin n) (Fin k) ℂ × (Fin n → ℂ) :=
  (matrixColsEquiv (k + 1) n).trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin n → ℂ) (Fin.last k)).trans <|
      (MeasurableEquiv.prodComm).trans <|
        MeasurableEquiv.prodCongr (matrixColsEquiv k n).symm (MeasurableEquiv.refl _)

private theorem matrixSplitLastCol_apply (k n : ℕ) (T : Matrix (Fin n) (Fin (k + 1)) ℂ) :
    matrixSplitLastCol k n T =
      (Matrix.of fun i j ↦ T i j.castSucc, fun i ↦ T i (Fin.last k)) := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ rfl)
  change matrixColsEquiv (k + 1) n T (Fin.succAbove (Fin.last k) j) i = T i j.castSucc
  rw [Fin.succAbove_last]; rfl

private theorem matrixSplitLastCol_symm_apply_castSucc (k n : ℕ)
    (T₁ : Matrix (Fin n) (Fin k) ℂ) (v : Fin n → ℂ) (i : Fin n) (j : Fin k) :
    (matrixSplitLastCol k n).symm (T₁, v) i j.castSucc = T₁ i j := by
  have h :=
    congr_arg Prod.fst (matrixSplitLastCol_apply k n ((matrixSplitLastCol k n).symm (T₁, v)))
  rw [MeasurableEquiv.apply_symm_apply] at h; exact congr_fun (congr_fun h.symm i) j

private theorem matrixSplitLastCol_symm_apply_last (k n : ℕ)
    (T₁ : Matrix (Fin n) (Fin k) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (matrixSplitLastCol k n).symm (T₁, v) i (Fin.last k) = v i := by
  have h :=
    congr_arg Prod.snd (matrixSplitLastCol_apply k n ((matrixSplitLastCol k n).symm (T₁, v)))
  rw [MeasurableEquiv.apply_symm_apply] at h; exact congr_fun h.symm i

private theorem volume_preserving_matrixSplitLastCol (k n : ℕ) :
    MeasurePreserving (matrixSplitLastCol k n) volume volume :=
  ((volume_preserving_matrixColsEquiv k n).symm.prod (MeasurePreserving.id _)).comp <|
    Measure.measurePreserving_swap.comp <|
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin n → ℂ)
        (Fin.last k)).comp (volume_preserving_matrixColsEquiv (k + 1) n)

private theorem isHermitian_im_star_dotProduct_mulVec {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsHermitian) (x : Fin k → ℂ) : (star x ⬝ᵥ A *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
    conv_lhs => rw [star_dotProduct, star_star, Matrix.star_mulVec, hA.eq,
      ← Matrix.dotProduct_mulVec]
  have := congr_arg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private theorem posDef_cfc_sqrt {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.PosDef) :
    (CFC.sqrt Q).PosDef := by
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hpsd : (CFC.sqrt Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hdet_ne : (CFC.sqrt Q).det ≠ 0 := fun h0 ↦
    hQ.det_pos.ne' (by rw [← hsq, Matrix.det_mul, h0, zero_mul])
  exact hpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit)

private theorem piCongrLeft_const_apply {α β γ : Type*} [MeasurableSpace γ] (e : α ≃ β)
    (f : α → γ) (b : β) : MeasurableEquiv.piCongrLeft (fun _ ↦ γ) e f b = f (e.symm b) := by
  change Equiv.piCongrLeft (fun _ ↦ γ) e f b = f (e.symm b)
  simpa using Equiv.piCongrLeft_apply_apply (fun _ ↦ γ) e f (e.symm b)

private theorem lintegral_comp_mulVec_complex {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.det ≠ 0) {f : (Fin k → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin k → ℂ, f (A *ᵥ x) ∂volume =
      ENNReal.ofReal (Complex.normSq A.det)⁻¹ * ∫⁻ y : Fin k → ℂ, f y ∂volume := by
  let L : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) := A.mulVecLin.restrictScalars ℝ
  have hL_det : L.det = Complex.normSq A.det := by
    rw [LinearMap.det_restrictScalars_eq_normSq]
    exact congr_arg Complex.normSq (LinearMap.det_toLin' A)
  rw [show (fun x ↦ f (A *ᵥ x)) = fun x ↦ f (L x) from rfl,
    ← lintegral_map hf (LinearMap.continuous_of_finiteDimensional L).measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin k → ℂ))
      (by rw [hL_det]; exact (Complex.normSq_pos.mpr hA).ne'),
    abs_inv, hL_det, abs_of_nonneg (Complex.normSq_nonneg _), lintegral_smul_measure, smul_eq_mul]

private theorem measurePreserving_mulVec_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun v : Fin n → ℂ ↦ (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) volume volume := by
  let L : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    (U : Matrix (Fin n) (Fin n) ℂ).mulVecLin.restrictScalars ℝ
  have hdet_norm : Complex.normSq (U : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    have hd := congr_arg Matrix.det (Unitary.star_mul_self_of_mem U.2)
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_one] at hd
    rw [Complex.normSq_apply]; simpa [mul_comm] using congr_arg Complex.re hd
  have hL_det : L.det = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq]
    exact (congr_arg Complex.normSq (LinearMap.det_toLin' (U : Matrix (Fin n) (Fin n) ℂ))).trans
      hdet_norm
  refine ⟨(LinearMap.continuous_of_finiteDimensional L).measurable, ?_⟩
  rw [show (fun v : Fin n → ℂ ↦ (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) = ⇑L from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hL_det]; exact one_ne_zero),
    hL_det]; simp

private theorem measurePreserving_leftMul_unitary {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun T : Matrix (Fin n) (Fin k) ℂ ↦ (U : Matrix (Fin n) (Fin n) ℂ) * T)
      volume volume := by
  have hcomp : (fun T : Matrix (Fin n) (Fin k) ℂ ↦ (U : Matrix (Fin n) (Fin n) ℂ) * T) =
      (matrixColsEquiv k n).symm ∘
        (fun M : Fin k → Fin n → ℂ ↦ fun j ↦ (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ M j) ∘
        matrixColsEquiv k n := by
    ext T i j; change ((U : Matrix (Fin n) (Fin n) ℂ) * T) i j =
      ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ (fun r ↦ T r j)) i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcomp]; exact (volume_preserving_matrixColsEquiv k n).symm.comp
    ((MeasureTheory.volume_preserving_pi fun _ : Fin k ↦ measurePreserving_mulVec_unitary U).comp
      (volume_preserving_matrixColsEquiv k n))

private theorem lintegral_complex_norm_sq {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : ℂ, F (‖z‖ ^ 2) ∂volume =
      ENNReal.ofReal Real.pi * ∫⁻ s in Set.Ioi (0 : ℝ), F s ∂volume := by
  have hm_z : Measurable (fun z : ℂ ↦ F (‖z‖ ^ 2)) := hF.comp (continuous_norm.pow 2).measurable
  have hm_2 : Measurable (fun r : ℝ ↦ F (2 * r)) := hF.comp (measurable_const.mul measurable_id)
  have h1 : ∫⁻ z : ℂ, F (‖z‖ ^ 2) ∂volume =
      ∫⁻ x : ℝ × ℝ, F (2 * ((x.1 ^ 2 + x.2 ^ 2) / 2)) ∂volume := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hm_z]
    refine lintegral_congr fun x ↦ ?_
    rw [← Complex.normSq_eq_norm_sq]; simp only [Complex.normSq_apply, sq]; congr 1; simp; ring
  rw [h1, ← lintegral_map hm_2 (by fun_prop : Measurable (fun x : ℝ × ℝ ↦ (x.1 ^ 2 + x.2 ^ 2) / 2)),
    TauCeti.map_volume_half_sq_add_sq, lintegral_smul_measure, smul_eq_mul,
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  let L : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id; have hL_det : L.det = 2 := by simp [L]
  have hscale : ∫⁻ r in Set.Ioi (0 : ℝ), F (2 * r) ∂volume =
      ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ), F s ∂volume := by
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℝ)
      (by rw [hL_det]; norm_num)
    rw [← lintegral_indicator measurableSet_Ioi,
      show (∫⁻ r : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun r ↦ F (2 * r)) r ∂volume) =
        ∫⁻ r : ℝ, (Set.Ioi (0 : ℝ)).indicator F (L r) ∂volume by
        refine lintegral_congr fun r ↦ ?_; by_cases hr : 0 < r
        · simp [L, hr, show (0 : ℝ) < 2 * r by linarith]
        · simp [L, hr, show ¬ (0 : ℝ) < 2 * r by linarith],
      ← lintegral_map (hF.indicator measurableSet_Ioi)
        (LinearMap.continuous_of_finiteDimensional L).measurable,
      hmap, abs_inv, hL_det, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_Ioi]
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  congr 2; ring

private theorem lintegral_fin_complex_radial {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ b : Fin m → ℂ, F (∑ i, ‖b i‖ ^ 2) ∂volume =
      ENNReal.ofReal (Real.pi ^ m / ((m - 1).factorial : ℝ)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (m - 1)) * F s ∂volume := by
  induction m generalizing F with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hm_z : Measurable (fun z : ℂ ↦ F (‖z‖ ^ 2)) := hF.comp (continuous_norm.pow 2).measurable
      have h0 : ∫⁻ b : Fin 1 → ℂ, F (∑ i, ‖b i‖ ^ 2) ∂volume =
          ∫⁻ b : Fin 1 → ℂ, F (‖MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℂ) b‖ ^ 2) ∂volume := by
        simp [MeasurableEquiv.piUnique_apply]
      rw [h0, (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℂ)).lintegral_comp hm_z]
      simpa using lintegral_complex_norm_sq hF
    | succ m' =>
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (m' + 2) ↦ ℂ) (Fin.last (m' + 1))
      have hsum_m : ∀ k, Measurable (fun b : Fin k → ℂ ↦ ∑ i, ‖b i‖ ^ 2) := fun _ ↦
        Finset.measurable_sum _ fun i _ ↦ (continuous_norm.pow 2).measurable.comp
          (measurable_pi_apply i)
      have hm_b : Measurable (fun b : Fin (m' + 2) → ℂ ↦ F (∑ i, ‖b i‖ ^ 2)) := hF.comp (hsum_m _)
      have hsplit : ∫⁻ b : Fin (m' + 2) → ℂ, F (∑ i, ‖b i‖ ^ 2) ∂volume =
          ∫⁻ p : ℂ × (Fin (m' + 1) → ℂ), F (‖p.1‖ ^ 2 + ∑ i, ‖p.2 i‖ ^ 2) ∂volume := by
        rw [← hmp.symm.lintegral_comp hm_b]
        refine lintegral_congr fun p ↦ ?_; congr 1; rw [Fin.sum_univ_castSucc]; simp [add_comm]
      have hmeas_p : Measurable (fun p : ℂ × (Fin (m' + 1) → ℂ) ↦
          F (‖p.1‖ ^ 2 + ∑ i, ‖p.2 i‖ ^ 2)) := hF.comp
        (((continuous_norm.pow 2).measurable.comp measurable_fst).add
          ((hsum_m _).comp measurable_snd))
      have hinner : ∀ b : Fin (m' + 1) → ℂ, ∫⁻ z : ℂ, F (‖z‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) ∂volume =
          ENNReal.ofReal Real.pi * ∫⁻ t in Set.Ioi (0 : ℝ), F (t + ∑ i, ‖b i‖ ^ 2) ∂volume :=
        fun b ↦ lintegral_complex_norm_sq (hF.comp (measurable_id.add measurable_const))
      let G : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ t in Set.Ioi (0 : ℝ), F (t + s) ∂volume
      have hG : Measurable G := (hF.comp (measurable_snd.add measurable_fst)).lintegral_prod_right'
      have hG_comp : Measurable (fun y : Fin (m' + 1) → ℂ ↦ G (∑ i, ‖y i‖ ^ 2)) :=
        hG.comp (hsum_m _)
      rw [hsplit, Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_p.aemeasurable]
      simp_rw [hinner]
      rw [show (fun y : Fin (m' + 1) → ℂ ↦ ENNReal.ofReal Real.pi *
            ∫⁻ t in Set.Ioi (0 : ℝ), F (t + ∑ i, ‖y i‖ ^ 2) ∂volume) =
          fun y ↦ ENNReal.ofReal Real.pi * G (∑ i, ‖y i‖ ^ 2) from rfl,
        lintegral_const_mul _ hG_comp, ih (Nat.succ_le_succ (Nat.zero_le m')) hG]
      have hshift : ∀ s : ℝ, G s = ∫⁻ u in Set.Ioi s, F u ∂volume := fun s ↦ by
        simp only [G]; rw [← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioi, ← (measurePreserving_add_right
            (volume : Measure ℝ) s).lintegral_comp (hF.indicator measurableSet_Ioi)]
        refine lintegral_congr fun t ↦ ?_; by_cases ht : 0 < t
        · simp [ht, show s < t + s by linarith]
        · simp [ht, show ¬ s < t + s by linarith]
      simp_rw [hshift]
      have hmeas_um : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (m' + 1)) * F u) :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hF
      have hswap : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ m') *
            ∫⁻ u in Set.Ioi s, F u ∂volume ∂volume = ENNReal.ofReal ((m' + 1 : ℝ)⁻¹) *
            ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (m' + 1)) * F u ∂volume := by
        let K : ℝ → ℝ → ℝ≥0∞ := fun s u ↦ if s < u then ENNReal.ofReal (s ^ m') * F u else 0
        have h1_ae : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ m') *
              ∫⁻ u in Set.Ioi s, F u ∂volume ∂volume =
            ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ), K s u ∂volume ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [← lintegral_const_mul _ hF, ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun u ↦ ?_
          by_cases hsu : s < u
          · simp [K, hsu, lt_trans hs hsu]
          · by_cases hu : 0 < u <;> simp [K, hsu, hu]
        rw [h1_ae, lintegral_lintegral_swap (Measurable.ite
          (isOpen_lt continuous_fst continuous_snd).measurableSet
          ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const m')).mul
            (hF.comp measurable_snd)) measurable_const).aemeasurable,
          ← lintegral_const_mul (ENNReal.ofReal ((m' + 1 : ℝ)⁻¹)) hmeas_um]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hmeas_sm : Measurable (fun s : ℝ ↦ ENNReal.ofReal (s ^ m')) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const m')
        have h_int : ∫⁻ s in Set.Ioi (0 : ℝ), K s u ∂volume =
            (∫⁻ s in Set.Ioo (0 : ℝ) u, ENNReal.ofReal (s ^ m') ∂volume) * F u := by
          rw [← lintegral_mul_const _ hmeas_sm, ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator measurableSet_Ioo]; refine lintegral_congr fun s ↦ ?_
          by_cases hs0 : 0 < s <;> by_cases hsu : s < u <;> simp [K, hs0, hsu]
        rw [h_int, ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_pow m').continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ pow_nonneg hs.1.le m'),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.le,
          integral_pow, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (m' + 1 : ℝ)⁻¹)]
        congr 2; simp [div_eq_inv_mul]
      simp only [Nat.add_sub_cancel] at hswap ⊢
      rw [hswap, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1 : (m' : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac, hm1]; ring

private def finVecLeftEquiv {k n : ℕ} (hkn : k ≤ n) : {i : Fin n // i.1 < k} ≃ Fin k :=
  ⟨fun i ↦ ⟨i.1.1, i.2⟩, fun i ↦ ⟨Fin.castLE hkn i, i.2⟩, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

private def finVecRightEquiv {k n : ℕ} (hkn : k ≤ n) :
    {i : Fin n // ¬ i.1 < k} ≃ Fin (n - k) :=
  ⟨fun i ↦ ⟨i.1.1 - k, by omega⟩, fun j ↦ ⟨⟨k + j.1, by omega⟩, by simp⟩,
    fun i ↦ by ext; simp; omega, fun j ↦ by ext; simp⟩

private noncomputable def finVecSplit {k n : ℕ} (hkn : k ≤ n) :
    (Fin n → ℂ) ≃ᵐ (Fin k → ℂ) × (Fin (n - k) → ℂ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (fun i ↦ i.1 < k)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finVecLeftEquiv hkn))
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finVecRightEquiv hkn)))

private theorem volume_preserving_finVecSplit {k n : ℕ} (hkn : k ≤ n) :
    MeasurePreserving (finVecSplit hkn) volume volume :=
  ((MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℂ)) _).prod
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℂ)) _)).comp
    (MeasureTheory.volume_preserving_piEquivPiSubtypeProd _ _)

private theorem finVecSplit_symm_castLE {k n : ℕ} (hkn : k ≤ n) (a : Fin k → ℂ)
    (b : Fin (n - k) → ℂ) (i : Fin k) : (finVecSplit hkn).symm (a, b) (Fin.castLE hkn i) = a i := by
  have h := congr_fun (congr_arg Prod.fst ((finVecSplit hkn).apply_symm_apply (a, b))) i
  change MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finVecLeftEquiv hkn) _ i = a i at h
  rw [piCongrLeft_const_apply] at h; exact h

private theorem finVecSplit_symm_norm_sq {k n : ℕ} (hkn : k ≤ n) (a : Fin k → ℂ)
    (b : Fin (n - k) → ℂ) :
    (star ((finVecSplit hkn).symm (a, b)) ⬝ᵥ (finVecSplit hkn).symm (a, b)).re =
      (star a ⬝ᵥ a).re + ∑ j : Fin (n - k), ‖b j‖ ^ 2 := by
  let w := (finVecSplit hkn).symm (a, b)
  have hwR : ∀ j : Fin (n - k), w ⟨k + j.1, by omega⟩ = b j := fun j ↦ by
    have h := congr_fun (congr_arg Prod.snd ((finVecSplit hkn).apply_symm_apply (a, b))) j
    change MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finVecRightEquiv hkn) _ j = b j at h
    rw [piCongrLeft_const_apply] at h; exact h
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  have hdot : star w ⬝ᵥ w = ∑ x : Fin k ⊕ Fin (n - k), star (w (e x)) * w (e x) :=
    (Equiv.sum_comp e _).symm
  have heL : ∀ x : Fin k, e (Sum.inl x) = Fin.castLE hkn x := fun _ ↦ Fin.ext rfl
  have heR : ∀ j : Fin (n - k), e (Sum.inr j) = ⟨k + j.1, by omega⟩ := fun j ↦ by
    ext; simp [e, finSumFinEquiv]
  rw [hdot, Fintype.sum_sum_type, Complex.add_re]
  refine congrArg₂ (· + ·) ?_ (by simp [heR, hwR, Complex.conj_mul', ← Complex.ofReal_pow])
  dsimp only [w]
  simp_rw [heL, finVecSplit_symm_castLE hkn a b]
  simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]

private def upperTriLastEquiv (k : ℕ) :
    {p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} // p.1.2 = Fin.last k} ≃ Fin k :=
  ⟨fun p ↦ ⟨p.1.1.1.1, by have h := p.1.2; rw [p.2] at h; exact h⟩,
    fun i ↦ ⟨⟨(i.castSucc, Fin.last k), Fin.castSucc_lt_last i⟩, rfl⟩,
    fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl p.2.symm)), fun _ ↦ rfl⟩

private def upperTriInitEquiv (k : ℕ) :
    {p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} // p.1.2 ≠ Fin.last k} ≃
      {p : Fin k × Fin k // p.1 < p.2} :=
  ⟨fun p ↦ have h2 : p.1.1.2.1 < k :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.1.1.2.2) (fun h ↦ p.2 (Fin.ext h))
    ⟨(⟨p.1.1.1.1, lt_trans p.1.2 h2⟩, ⟨p.1.1.2.1, h2⟩), p.1.2⟩,
    fun p ↦ ⟨⟨(p.1.1.castSucc, p.1.2.castSucc), p.2⟩, Fin.castSucc_ne_last p.1.2⟩,
    fun _ ↦ by ext <;> rfl, fun _ ↦ by ext <;> rfl⟩

private noncomputable def hermitianSplitLast (k : ℕ) :
    HermitianSpace (k + 1) ≃ᵐ HermitianSpace k × ((Fin k → ℂ) × ℝ) where
  toFun Q :=
    (⟨Matrix.of fun i j ↦ Q.1 i.castSucc j.castSucc, by
        change IsSelfAdjoint _; ext i j
        have hH := congr_fun (congr_fun
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2) i.castSucc) j.castSucc
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hH⟩,
     (fun i ↦ Q.1 i.castSucc (Fin.last k), (Q.1 (Fin.last k) (Fin.last k)).re))
  invFun p :=
    ⟨Matrix.of fun r c ↦
        Fin.lastCases (Fin.lastCases (p.2.2 : ℂ) (fun j ↦ star (p.2.1 j)) c)
          (fun i ↦ Fin.lastCases (p.2.1 i) (fun j ↦ p.1.1 i j) c) r, by
      change IsSelfAdjoint _; ext r c
      refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
      all_goals simp
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
        congr_fun (congr_fun (Matrix.isHermitian_iff_isSelfAdjoint.mpr p.1.2) i) j⟩
  left_inv Q := by
    have hH : Q.1.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2
    ext r c; refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simpa using congr_fun (Matrix.IsHermitian.coe_re_diag hH) (Fin.last k)
    · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH (Fin.last k)) j.castSucc
    all_goals simp
  right_inv p := Prod.ext (by ext i j; simp) (Prod.ext (by ext i; simp) (by simp))
  measurable_toFun := Measurable.prodMk
    (Measurable.subtype_mk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.castSucc).comp ((measurable_pi_apply i.castSucc).comp
        measurable_subtype_coe)))
    (Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (Fin.last k)).comp
        ((measurable_pi_apply i.castSucc).comp measurable_subtype_coe))
      (Complex.continuous_re.measurable.comp ((measurable_pi_apply (Fin.last k)).comp
        ((measurable_pi_apply (Fin.last k)).comp measurable_subtype_coe))))
  measurable_invFun := Measurable.subtype_mk
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
      · simp only [Matrix.of_apply, Fin.lastCases_last]
        exact Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_snd)
      · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact continuous_star.measurable.comp
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
      · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      · simp only [Matrix.of_apply, Fin.lastCases_castSucc]
        exact (measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)))

private theorem hsl_cc {k : ℕ} (Q₁ : HermitianSpace k) (q : Fin k → ℂ) (t : ℝ) (i j : Fin k) :
    ((hermitianSplitLast k).symm (Q₁, (q, t))).1 i.castSucc j.castSucc = Q₁.1 i j := by
  simp [hermitianSplitLast]

private theorem hsl_cl {k : ℕ} (Q₁ : HermitianSpace k) (q : Fin k → ℂ) (t : ℝ) (i : Fin k) :
    ((hermitianSplitLast k).symm (Q₁, (q, t))).1 i.castSucc (Fin.last k) = q i := by
  simp [hermitianSplitLast]

private theorem hsl_lc {k : ℕ} (Q₁ : HermitianSpace k) (q : Fin k → ℂ) (t : ℝ) (j : Fin k) :
    ((hermitianSplitLast k).symm (Q₁, (q, t))).1 (Fin.last k) j.castSucc = star (q j) := by
  simp [hermitianSplitLast]

private theorem hsl_ll {k : ℕ} (Q₁ : HermitianSpace k) (q : Fin k → ℂ) (t : ℝ) :
    ((hermitianSplitLast k).symm (Q₁, (q, t))).1 (Fin.last k) (Fin.last k) = (t : ℂ) := by
  simp [hermitianSplitLast]

private theorem measurePreserving_prod_rearrange {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    {ρ : Measure γ} {σ : Measure δ} [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.2, p.2.2), (p.2.1, p.1.1)))
      ((μ.prod ν).prod (ρ.prod σ)) ((ν.prod σ).prod (ρ.prod μ)) :=
  ((MeasureTheory.measurePreserving_prodAssoc ν σ (ρ.prod μ)).symm.comp
    (((MeasurePreserving.id ν).prod
      (((MeasurePreserving.id σ).prod (Measure.measurePreserving_swap (μ := μ) (ν := ρ))).comp
        ((MeasureTheory.measurePreserving_prodAssoc σ μ ρ).comp
          (((Measure.measurePreserving_swap (μ := μ) (ν := σ)).prod (MeasurePreserving.id ρ)).comp
            (MeasureTheory.measurePreserving_prodAssoc μ σ ρ).symm)))).comp
      (MeasureTheory.measurePreserving_prodAssoc ν μ (σ.prod ρ)))).comp
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod
      (Measure.measurePreserving_swap (μ := ρ) (ν := σ)))

private theorem measurePreserving_hermitianSplitLast (k : ℕ) :
    MeasurePreserving (hermitianSplitLast k) (hermitianLebesgue (k + 1))
      ((hermitianLebesgue k).prod (volume.prod volume)) := by
  let eH1 : HermitianSpace (k + 1) ≃ᵐ
      (Fin (k + 1) → ℝ) × ({p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} → ℂ) :=
    ⟨(hermitianCoordEquiv (k + 1)).toEquiv, measurable_hermitianCoordEquiv (k + 1),
      measurable_hermitianCoordEquiv_symm (k + 1)⟩
  let eH0 : (Fin k → ℝ) × ({p : Fin k × Fin k // p.1 < p.2} → ℂ) ≃ᵐ HermitianSpace k :=
    ⟨(hermitianCoordEquiv k).symm.toEquiv, measurable_hermitianCoordEquiv_symm k,
      measurable_hermitianCoordEquiv k⟩
  have hH1 : MeasurePreserving eH1 (hermitianLebesgue (k + 1)) volume := ⟨eH1.measurable, by
    rw [hermitianLebesgue_def,
      Measure.map_map eH1.measurable (measurable_hermitianCoordEquiv_symm _),
      show (⇑eH1 ∘ ⇑(hermitianCoordEquiv (k + 1)).symm) = id by ext x <;> simp [eH1],
      Measure.map_id]⟩
  have hH0 : MeasurePreserving eH0 (volume.prod volume) (hermitianLebesgue k) :=
    ⟨eH0.measurable, by rw [hermitianLebesgue_def, ← Measure.volume_eq_prod]; rfl⟩
  have hDiag := MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hUp := ((MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℂ))
      (upperTriLastEquiv k)).prod (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ ↦ (volume : Measure ℂ)) (upperTriInitEquiv k))).comp
    (MeasureTheory.volume_preserving_piEquivPiSubtypeProd
      (fun _ : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ↦ ℂ) (fun p ↦ p.1.2 = Fin.last k))
  have hcomp := (hH0.prod (MeasurePreserving.id _)).comp
    ((measurePreserving_prod_rearrange (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin k → ℝ))) (ρ := (volume : Measure (Fin k → ℂ)))
      (σ := (volume : Measure ({p : Fin k × Fin k // p.1 < p.2} → ℂ)))).comp
      ((hDiag.prod hUp).comp hH1))
  convert hcomp using 1; funext Q
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
  · ext i j
    dsimp only [hermitianSplitLast, Function.comp_apply, Prod.map_apply, eH0, eH1,
      MeasurableEquiv.coe_mk, LinearEquiv.coe_toEquiv]
    by_cases hij : i = j
    · subst hij; rw [hermitianCoordEquiv_symm_apply_diag]
      simpa [Fin.init_def] using (congr_fun (Matrix.IsHermitian.coe_re_diag
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2)) i.castSucc).symm
    · by_cases hlt : i < j
      · rw [hermitianCoordEquiv_symm_apply_lt _ hlt]
        simp [piCongrLeft_const_apply, upperTriInitEquiv]
      · rw [hermitianCoordEquiv_symm_apply_gt _ (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij))]
        simpa [piCongrLeft_const_apply, upperTriInitEquiv, Matrix.conjTranspose_apply] using
          (congr_fun (congr_fun (Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2) i.castSucc)
            j.castSucc).symm
  · simp [hermitianSplitLast, eH1, piCongrLeft_const_apply, upperTriLastEquiv]
  · simp [hermitianSplitLast, eH1]

private theorem hermitianSplitLast_quadForm {k : ℕ} (Q₁ : HermitianSpace k) (hQ₁ : Q₁.1.PosDef)
    (q : Fin k → ℂ) (t : ℝ) (x : Fin (k + 1) → ℂ) :
    let Q := (hermitianSplitLast k).symm (Q₁, (q, t))
    let y : Fin k → ℂ := (fun i ↦ x i.castSucc) + x (Fin.last k) • (Q₁.1⁻¹ *ᵥ q)
    star x ⬝ᵥ Q.1 *ᵥ x = star y ⬝ᵥ Q₁.1 *ᵥ y +
      (star (x (Fin.last k)) * x (Fin.last k)) * ((t : ℂ) - star q ⬝ᵥ Q₁.1⁻¹ *ᵥ q) := by
  intro Q y; let x₁ : Fin k → ℂ := fun i ↦ x i.castSucc; let c : ℂ := x (Fin.last k)
  have hu : Q₁.1 *ᵥ (Q₁.1⁻¹ *ᵥ q) = q := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ₁.isUnit), Matrix.one_mulVec]
  have hstar_u : ∀ z : Fin k → ℂ, star (Q₁.1⁻¹ *ᵥ q) ⬝ᵥ Q₁.1 *ᵥ z = star q ⬝ᵥ z := fun z ↦ by
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => rw [← hQ₁.isHermitian.eq, ← Matrix.star_mulVec, hQ₁.isHermitian.eq, hu]
  have hqq : star (Q₁.1⁻¹ *ᵥ q) ⬝ᵥ q = star q ⬝ᵥ Q₁.1⁻¹ *ᵥ q := by
    rw [Matrix.star_mulVec, hQ₁.inv.isHermitian.eq, ← Matrix.dotProduct_mulVec]
  have hLHS : star x ⬝ᵥ Q.1 *ᵥ x = star x₁ ⬝ᵥ Q₁.1 *ᵥ x₁ + c * (star x₁ ⬝ᵥ q) +
      star c * (star q ⬝ᵥ x₁) + star c * c * (t : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Pi.star_apply, hsl_cc, hsl_cl,
      hsl_lc, hsl_ll, x₁, c, Q, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin k, star (x i.castSucc) * (q i * x (Fin.last k)) =
        x (Fin.last k) * ∑ i : Fin k, star (x i.castSucc) * q i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, Finset.mul_sum, Finset.mul_sum]; ring
  have hRHS : star y ⬝ᵥ Q₁.1 *ᵥ y = star x₁ ⬝ᵥ Q₁.1 *ᵥ x₁ + c * (star x₁ ⬝ᵥ q) +
      star c * (star q ⬝ᵥ x₁) + star c * c * (star q ⬝ᵥ Q₁.1⁻¹ *ᵥ q) := by
    simp only [y, x₁, c, star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hu,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hstar_u, hqq]
    ring
  rw [hLHS, hRHS]; ring

private theorem hermitianSplitLast_symm_posDef_iff {k : ℕ} (Q₁ : HermitianSpace k)
    (q : Fin k → ℂ) (t : ℝ) :
    ((hermitianSplitLast k).symm (Q₁, (q, t))).1.PosDef ↔
      Q₁.1.PosDef ∧ 0 < t - (star q ⬝ᵥ Q₁.1⁻¹ *ᵥ q).re := by
  let Q := (hermitianSplitLast k).symm (Q₁, (q, t))
  have hQH : Q.1.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2
  constructor
  · intro hQ
    have hQ₁ : Q₁.1.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr Q₁.2, fun x hx ↦ ?_⟩
      let x' : Fin (k + 1) → ℂ := Fin.snoc x 0
      have hx' : x' ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa [x'] using congr_fun h0 i.castSucc)
      have hEq : star x' ⬝ᵥ Q.1 *ᵥ x' = star x ⬝ᵥ Q₁.1 *ᵥ x := by
        simp [x', Q, dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, hsl_cc]
      rw [← hEq]; exact (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx'
    refine ⟨hQ₁, ?_⟩; let x' : Fin (k + 1) → ℂ := Fin.snoc (-(Q₁.1⁻¹ *ᵥ q)) 1
    have hx' : x' ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [x'] using congr_fun h0 (Fin.last k))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hx'
    have hquad := hermitianSplitLast_quadForm Q₁ hQ₁ q t x'; dsimp only at hquad
    have hy : (fun i : Fin k ↦ x' i.castSucc) + x' (Fin.last k) • (Q₁.1⁻¹ *ᵥ q) = 0 := by
      ext i; simp [x']
    rw [hy, show x' (Fin.last k) = 1 by simp [x'], star_zero, zero_dotProduct, zero_add,
      star_one, one_mul, one_mul] at hquad
    rw [hquad, Complex.pos_iff] at hpos; simpa using hpos.1
  · rintro ⟨hQ₁, hschur⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hQH, fun x hx ↦ ?_⟩
    rw [Complex.pos_iff]; refine ⟨?_, (isHermitian_im_star_dotProduct_mulVec hQH x).symm⟩
    rw [hermitianSplitLast_quadForm Q₁ hQ₁ q t x]
    let y : Fin k → ℂ := (fun i ↦ x i.castSucc) + x (Fin.last k) • (Q₁.1⁻¹ *ᵥ q)
    let c : ℂ := x (Fin.last k)
    have hcc : star c * c = (‖c‖ ^ 2 : ℝ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [Complex.add_re, hcc, Complex.re_ofReal_mul]; simp only [Complex.sub_re, Complex.ofReal_re]
    by_cases hc0 : c = 0
    · have hy0 : y ≠ 0 := fun hy0 ↦ hx (funext (Fin.lastCases hc0 fun i ↦ by
        simpa [y, c, hc0] using congr_fun hy0 i))
      simpa [y, c, hc0] using
        (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hQ₁).2 hy0)).1
    · have h1 : 0 ≤ (star y ⬝ᵥ Q₁.1 *ᵥ y).re := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · exact (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hQ₁).2 hy0)).1.le
      linarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc0)) hschur]

private theorem hermitianSplitLast_symm_det_re {k : ℕ} (Q₁ : HermitianSpace k) (hQ₁ : Q₁.1.PosDef)
    (q : Fin k → ℂ) (t : ℝ) :
    ((hermitianSplitLast k).symm (Q₁, (q, t))).1.det.re =
      Q₁.1.det.re * (t - (star q ⬝ᵥ Q₁.1⁻¹ *ᵥ q).re) := by
  let Q := (hermitianSplitLast k).symm (Q₁, (q, t))
  let B : Matrix (Fin k) (Fin 1) ℂ := Matrix.of fun i _ ↦ q i
  let C : Matrix (Fin 1) (Fin k) ℂ := Matrix.of fun _ j ↦ star (q j)
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (t : ℂ)
  have hL : ∀ i : Fin k, finSumFinEquiv (Sum.inl i) = i.castSucc := fun _ ↦ rfl
  have hR : ∀ i : Fin 1, finSumFinEquiv (Sum.inr i) = Fin.last k := fun i ↦
    Fin.ext (by simp [finSumFinEquiv, Fin.eq_zero i])
  have hblk : Q.1.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks Q₁.1 B C D := by
    ext a b; cases a <;> cases b <;> simp [Q, B, C, D, hL, hR, hsl_cc, hsl_cl, hsl_lc, hsl_ll]
  have : Invertible Q₁.1 := hQ₁.isUnit.invertible
  have hdet : Q.1.det = Q₁.1.det * ((t : ℂ) - star q ⬝ᵥ Q₁.1⁻¹ *ᵥ q) := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv Q.1, hblk,
      Matrix.det_fromBlocks₁₁, Matrix.det_unique (n := Fin 1)]
    congr 1; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, B, C, D,
      Matrix.of_apply, invOf_eq_nonsing_inv, Finset.mul_sum, Finset.sum_mul, mul_assoc,
      Pi.star_apply]; congr 1; exact Finset.sum_comm
  have him₁ : Q₁.1.det.im = 0 := by
    have := congr_arg Complex.im (show star Q₁.1.det = Q₁.1.det by
      rw [← Matrix.det_conjTranspose, hQ₁.isHermitian.eq])
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  rw [hdet, Complex.mul_re, him₁]
  simp [isHermitian_im_star_dotProduct_mulVec hQ₁.inv.isHermitian q]

private theorem measurable_matrix_mul_pair {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m k l : ℕ} {A : α → Matrix (Fin m) (Fin k) ℂ} {B : β → Matrix (Fin k) (Fin l) ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun p : α × β ↦ A p.1 * B p.2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun r _ ↦
      ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp (hA.comp measurable_fst))).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp (hB.comp measurable_snd)))

end Helpers

/-- Gram matrix pushforward integration formula on full-column-rank complex `n × k` matrices
(`k ≤ n`): integrating a measurable function of `Tᴴ * T` against Lebesgue measure on
`Matrix.complexGLSet k n` reduces to integrating against `Matrix.hermitianLebesgue k` on
`Matrix.hermitianPosDefSet k` with weight `(det Q)^(n - k)`. -/
theorem lintegral_gram_complexGL {k n : ℕ} (hkn : k ≤ n) {g : HermitianSpace k → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ T in complexGLSet k n,
        g ⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩ ∂volume =
      ENNReal.ofReal (polarIntegralConst k n) *
        ∫⁻ Q in hermitianPosDefSet k,
          ENNReal.ofReal (Q.1.det.re ^ (n - k)) * g Q ∂hermitianLebesgue k := by
  induction k with
  | zero =>
    have hGL : complexGLSet 0 n = Set.univ := by
      ext T; simp only [mem_complexGLSet_iff, Set.mem_univ, iff_true]
      exact fun x y _ ↦ Subsingleton.elim x y
    have hPD : hermitianPosDefSet 0 = Set.univ := by
      ext Q; simp only [mem_hermitianPosDefSet_iff, Set.mem_univ, iff_true,
        Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2,
        fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
    have hvolT : volume (Set.univ : Set (Matrix (Fin n) (Fin 0) ℂ)) = 1 := by
      rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin 0) ℂ).measure_preimage
        MeasurableSet.univ.nullMeasurableSet]; simp [MeasureTheory.volume_pi, Measure.pi_univ]
    have hvolH : hermitianLebesgue 0 Set.univ = 1 := by
      rw [hermitianLebesgue_def, Measure.map_apply (measurable_hermitianCoordEquiv_symm 0)
        MeasurableSet.univ, Set.preimage_univ, Measure.volume_eq_prod, ← Set.univ_prod_univ,
        Measure.prod_prod]; simp [MeasureTheory.volume_pi]
    have hEqT : (fun T : Matrix (Fin n) (Fin 0) ℂ ↦
        g ⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩) = fun _ ↦ g 0 :=
      funext fun _ ↦ congr_arg g (Subsingleton.elim _ _)
    have hEqQ : (fun Q : HermitianSpace 0 ↦ ENNReal.ofReal (Q.1.det.re ^ (n - 0)) * g Q) =
        fun _ ↦ g 0 := funext fun Q ↦ by rw [Matrix.det_isEmpty]; simp [Subsingleton.elim Q 0]
    rw [hGL, hPD, Measure.restrict_univ, Measure.restrict_univ, hEqT, hEqQ,
      lintegral_const, lintegral_const, hvolT, hvolH, polarIntegralConst_zero]; simp
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn; have hmk : 1 ≤ n - k := by omega
    let fsplit := (hermitianSplitLast k).symm; let msplit := (matrixSplitLastCol k n).symm
    let Ψ : HermitianSpace (k + 1) → ℝ≥0∞ := (hermitianPosDefSet (k + 1)).indicator
      (fun Q ↦ ENNReal.ofReal (Q.1.det.re ^ (n - (k + 1))) * g Q)
    let Φ : Matrix (Fin n) (Fin (k + 1)) ℂ → ℝ≥0∞ := (complexGLSet (k + 1) n).indicator
      (fun T ↦ g ⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩)
    let H : HermitianSpace k → ℝ≥0∞ := fun Q₁ ↦
      ENNReal.ofReal (Q₁.1.det.re ^ (n - k))⁻¹ * ∫⁻ p : (Fin k → ℂ) × ℝ, Ψ (fsplit (Q₁, p)) ∂volume
    have hdet_m : ∀ m : ℕ, Measurable (fun Q : HermitianSpace m ↦ Q.1.det.re) := fun _ ↦
      (Complex.continuous_re.comp continuous_subtype_val.matrix_det).measurable
    have hΨ : Measurable Ψ := ((ENNReal.measurable_ofReal.comp
      ((hdet_m (k + 1)).pow_const _)).mul hg).indicator (measurableSet_hermitianPosDefSet (k + 1))
    have hH : Measurable H := (ENNReal.measurable_ofReal.comp
      (((hdet_m k).pow_const _).inv)).mul ((hΨ.comp fsplit.measurable).lintegral_prod_right')
    have hΦ : Measurable Φ := (hg.comp (Continuous.subtype_mk
      ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) _).measurable).indicator
      (measurableSet_complexGLSet (k + 1) n)
    have hsplit_lhs : ∫⁻ T in complexGLSet (k + 1) n,
          g ⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩ ∂volume =
        ∫⁻ T₁ in complexGLSet k n, ∫⁻ v : Fin n → ℂ, Φ (msplit (T₁, v)) ∂volume ∂volume := by
      have hΦs : Measurable (fun p : Matrix (Fin n) (Fin k) ℂ × (Fin n → ℂ) ↦ Φ (msplit p)) :=
        hΦ.comp msplit.measurable
      rw [← lintegral_indicator (measurableSet_complexGLSet (k + 1) n),
        ← (volume_preserving_matrixSplitLastCol k n).symm.lintegral_comp hΦ,
        Measure.volume_eq_prod, lintegral_prod _ hΦs.aemeasurable]
      symm; rw [← lintegral_indicator (measurableSet_complexGLSet k n)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr (volume_complexGLSet_compl hk_le)] with T₁ hT₁; simp [hT₁]
    have hfiber : ∀ T₁ ∈ complexGLSet k n, ∫⁻ v : Fin n → ℂ, Φ (msplit (T₁, v)) ∂volume =
          ENNReal.ofReal (Real.pi ^ (n - k) / ((n - k - 1).factorial : ℝ)) *
            H ⟨T₁ᴴ * T₁, conjTranspose_mul_self_mem_hermitianSpace T₁⟩ := by
      intro T₁ hT₁
      let Q₁ : HermitianSpace k := ⟨T₁ᴴ * T₁, conjTranspose_mul_self_mem_hermitianSpace T₁⟩
      have hQ₁ : Q₁.1.PosDef := (mem_complexGLSet_iff_posDef T₁).mp hT₁
      let S₁ : Matrix (Fin k) (Fin k) ℂ := CFC.sqrt Q₁.1; have hS₁ := posDef_cfc_sqrt hQ₁
      have hS₁_sq : S₁ * S₁ = Q₁.1 := CFC.sqrt_mul_sqrt_self Q₁.1 hQ₁.posSemidef.nonneg
      have hS₁_det : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hS₁.isUnit
      have hS₁H : S₁ᴴ = S₁ := hS₁.isHermitian.eq
      let W₁ : ComplexStiefel k n := ((polarDecompHomeomorph k n).symm ⟨T₁, hT₁⟩).1
      have hT₁_eq : T₁ = W₁.1 * S₁ := by
        have h := congr_arg Subtype.val ((polarDecompHomeomorph k n).apply_symm_apply ⟨T₁, hT₁⟩)
        rw [polarDecompHomeomorph_apply, polarDecompHomeomorph_symm_snd] at h
        exact h.symm
      obtain ⟨U, hU⟩ := exists_unitary_mul_eq_of_mem_complexStiefel hk_le W₁
      let Umat : Matrix (Fin n) (Fin n) ℂ := U
      have hUU : Umatᴴ * Umat = 1 := Unitary.star_mul_self_of_mem U.2
      have hU_mul : ∀ w : Fin n → ℂ, T₁ᴴ *ᵥ (Umat *ᵥ w) =
          S₁ *ᵥ (fun j : Fin k ↦ w (Fin.castLE hk_le j)) := fun w ↦ by
        have hW₁_U : W₁.1ᴴ * Umat =
            Matrix.of fun j i ↦ if i = Fin.castLE hk_le j then 1 else 0 := by
          ext j i; have := congr_fun (congr_fun hUU (Fin.castLE hk_le j)) i
          rw [← hU]; simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using this
        calc T₁ᴴ *ᵥ (Umat *ᵥ w) = S₁ *ᵥ ((W₁.1ᴴ * Umat) *ᵥ w) := by
                rw [hT₁_eq, Matrix.conjTranspose_mul, hS₁H, Matrix.mulVec_mulVec,
                  Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = S₁ *ᵥ (fun j : Fin k ↦ w (Fin.castLE hk_le j)) := by
                congr 1; ext j; simp [hW₁_U, Matrix.mulVec, dotProduct]
      have hgram_eq : ∀ (a : Fin k → ℂ) (b : Fin (n - k) → ℂ),
          let v : Fin n → ℂ := Umat *ᵥ (finVecSplit hk_le).symm (a, b); let T := msplit (T₁, v)
          (⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩ : HermitianSpace (k + 1)) =
            fsplit (Q₁, (S₁ *ᵥ a, (star a ⬝ᵥ a).re + ∑ j : Fin (n - k), ‖b j‖ ^ 2)) := by
        intro a b v T; ext r c; dsimp only [fsplit, msplit]
        refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
        · rw [hsl_ll]
          have hv : star v ⬝ᵥ v =
              star ((finVecSplit hk_le).symm (a, b)) ⬝ᵥ (finVecSplit hk_le).symm (a, b) := by
            simp only [v]; rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
          rw [show (Tᴴ * T) (Fin.last k) (Fin.last k) = star v ⬝ᵥ v by
            simp [T, msplit, Matrix.mul_apply, dotProduct, matrixSplitLastCol_symm_apply_last],
            Complex.ext_iff]
          exact ⟨by rw [hv, finVecSplit_symm_norm_sq hk_le a b]; simp [-Complex.ofReal_pow],
            by simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]⟩
        · rw [hsl_lc, show (Tᴴ * T) (Fin.last k) j.castSucc = star ((T₁ᴴ *ᵥ v) j) by
            simp [T, msplit, Matrix.mul_apply, Matrix.mulVec, dotProduct,
              matrixSplitLastCol_symm_apply_castSucc, matrixSplitLastCol_symm_apply_last, mul_comm],
            hU_mul]; congr 2; ext l; exact finVecSplit_symm_castLE hk_le a b l
        · rw [hsl_cl, show (Tᴴ * T) i.castSucc (Fin.last k) = (T₁ᴴ *ᵥ v) i by
            simp [T, msplit, Matrix.mul_apply, Matrix.mulVec, dotProduct,
              matrixSplitLastCol_symm_apply_castSucc, matrixSplitLastCol_symm_apply_last],
            hU_mul]; congr 2; ext l; exact finVecSplit_symm_castLE hk_le a b l
        · rw [hsl_cc]
          simp [T, msplit, Q₁, Matrix.mul_apply, matrixSplitLastCol_symm_apply_castSucc]
      have hquad_a : ∀ a : Fin k → ℂ,
          (star (S₁ *ᵥ a) ⬝ᵥ Q₁.1⁻¹ *ᵥ (S₁ *ᵥ a)).re = (star a ⬝ᵥ a).re := fun a ↦ by
        have h1 : S₁ * Q₁.1⁻¹ * S₁ = 1 := by
          rw [show Q₁.1⁻¹ = S₁⁻¹ * S₁⁻¹ by rw [← hS₁_sq, Matrix.mul_inv_rev], ← Matrix.mul_assoc S₁,
            Matrix.mul_nonsing_inv _ hS₁_det, Matrix.one_mul, Matrix.nonsing_inv_mul _ hS₁_det]
        rw [Matrix.star_mulVec, hS₁H, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      have hmp_v : MeasurePreserving (fun p : (Fin k → ℂ) × (Fin (n - k) → ℂ) ↦
          Umat *ᵥ (finVecSplit hk_le).symm p) volume volume :=
        (measurePreserving_mulVec_unitary U).comp (volume_preserving_finVecSplit hk_le).symm
      have hmeas_v : Measurable (fun v : Fin n → ℂ ↦ Φ (msplit (T₁, v))) :=
        hΦ.comp (msplit.measurable.comp (measurable_const.prodMk measurable_id))
      have hmeas_vp : Measurable (fun p : (Fin k → ℂ) × (Fin (n - k) → ℂ) ↦
          Φ (msplit (T₁, Umat *ᵥ (finVecSplit hk_le).symm p))) := hmeas_v.comp hmp_v.measurable
      rw [← hmp_v.lintegral_comp hmeas_v, Measure.volume_eq_prod,
        lintegral_prod _ hmeas_vp.aemeasurable]
      have hinner_a : ∀ a : Fin k → ℂ,
          ∫⁻ b : Fin (n - k) → ℂ, Φ (msplit (T₁, Umat *ᵥ (finVecSplit hk_le).symm (a, b))) ∂volume =
          ENNReal.ofReal (Real.pi ^ (n - k) / ((n - k - 1).factorial : ℝ)) *
            ENNReal.ofReal (Q₁.1.det.re ^ (n - (k + 1)))⁻¹ *
              ∫⁻ t : ℝ, Ψ (fsplit (Q₁, (S₁ *ᵥ a, t))) ∂volume := by
        intro a; let r : ℝ := (star a ⬝ᵥ a).re
        let F : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator (fun s ↦ g (fsplit (Q₁, (S₁ *ᵥ a, r + s))))
        have hF : Measurable F := (hg.comp (fsplit.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk (measurable_const.add measurable_id))))).indicator
          measurableSet_Ioi
        have hcongr_b : ∫⁻ b : Fin (n - k) → ℂ,
              Φ (msplit (T₁, Umat *ᵥ (finVecSplit hk_le).symm (a, b))) ∂volume =
            ∫⁻ b : Fin (n - k) → ℂ, F (∑ j : Fin (n - k), ‖b j‖ ^ 2) ∂volume := by
          refine lintegral_congr fun b ↦ ?_; have hgr := hgram_eq a b
          have hmem : msplit (T₁, Umat *ᵥ (finVecSplit hk_le).symm (a, b)) ∈
              complexGLSet (k + 1) n ↔ 0 < ∑ j : Fin (n - k), ‖b j‖ ^ 2 := by
            rw [mem_complexGLSet_iff_posDef]
            have hpd := congr_arg (fun M : HermitianSpace (k + 1) ↦ M.1.PosDef) hgr
            simp only [eq_iff_iff] at hpd
            rw [hpd, hermitianSplitLast_symm_posDef_iff, hquad_a a]; simp [hQ₁]
          by_cases hs : 0 < ∑ j : Fin (n - k), ‖b j‖ ^ 2
          · simp [Φ, F, hs, hmem.mpr hs, hgr, r]
          · simp [Φ, F, hs, mt hmem.mp hs]
        rw [hcongr_b, lintegral_fin_complex_radial hmk hF, mul_assoc]; congr 1
        have hmeas_t : Measurable (fun t : ℝ ↦ Ψ (fsplit (Q₁, (S₁ *ᵥ a, t)))) :=
          hΨ.comp (fsplit.measurable.comp (measurable_const.prodMk
            (measurable_const.prodMk measurable_id)))
        have hmeas_ts : Measurable (fun s : ℝ ↦ Ψ (fsplit (Q₁, (S₁ *ᵥ a, r + s)))) :=
          hmeas_t.comp (measurable_const.add measurable_id)
        rw [← (measurePreserving_add_left (volume : Measure ℝ) r).lintegral_comp hmeas_t,
          ← lintegral_const_mul _ hmeas_ts, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        have hQ₁_det_pos : 0 < Q₁.1.det.re := (Complex.pos_iff.mp hQ₁.det_pos).1
        by_cases hs : 0 < s
        · have hmem : fsplit (Q₁, (S₁ *ᵥ a, r + s)) ∈ hermitianPosDefSet (k + 1) := by
            rw [mem_hermitianPosDefSet_iff, hermitianSplitLast_symm_posDef_iff, hquad_a a]
            exact ⟨hQ₁, by linarith⟩
          have hdet' : (fsplit (Q₁, (S₁ *ᵥ a, r + s))).1.det.re = Q₁.1.det.re * s := by
            have := hermitianSplitLast_symm_det_re Q₁ hQ₁ (S₁ *ᵥ a) (r + s)
            rw [hquad_a a] at this; simpa [r] using this
          simp only [Ψ, F, Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
            Set.indicator_of_mem hmem, hdet']
          rw [← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Q₁.1.det.re ^ (n - (k + 1)))⁻¹)]
          congr 2; rw [Nat.sub_sub, mul_pow]; field_simp [pow_ne_zero (n - (k + 1)) hQ₁_det_pos.ne']
        · have hnot : fsplit (Q₁, (S₁ *ᵥ a, r + s)) ∉ hermitianPosDefSet (k + 1) := by
            rw [mem_hermitianPosDefSet_iff, hermitianSplitLast_symm_posDef_iff, hquad_a a]
            exact fun ⟨_, hlt⟩ ↦ hs (by linarith)
          simp [Ψ, hs, hnot]
      simp_rw [hinner_a]
      let J : (Fin k → ℂ) → ℝ≥0∞ := fun q ↦ ∫⁻ t : ℝ, Ψ (fsplit (Q₁, (q, t))) ∂volume
      have hmeas_Qp : Measurable (fun p : (Fin k → ℂ) × ℝ ↦ Ψ (fsplit (Q₁, p))) :=
        hΨ.comp (fsplit.measurable.comp (measurable_const.prodMk measurable_id))
      have hJ : Measurable J := hmeas_Qp.lintegral_prod_right'
      have hJS₁ : Measurable (fun x : Fin k → ℂ ↦ J (S₁ *ᵥ x)) :=
        hJ.comp (LinearMap.continuous_of_finiteDimensional
          (S₁.mulVecLin.restrictScalars ℝ)).measurable
      rw [lintegral_const_mul _ hJS₁, lintegral_comp_mulVec_complex hS₁_det.ne_zero hJ]
      have hnormSq_S₁ : Complex.normSq S₁.det = Q₁.1.det.re := by
        have hd : S₁.det * star S₁.det = Q₁.1.det := by
          rw [← Matrix.det_conjTranspose, hS₁H, ← Matrix.det_mul, hS₁_sq]
        rw [Complex.normSq_apply]; simpa [mul_comm] using congr_arg Complex.re hd
      rw [hnormSq_S₁, show ∫⁻ q : Fin k → ℂ, J q ∂volume =
        ∫⁻ p : (Fin k → ℂ) × ℝ, Ψ (fsplit (Q₁, p)) ∂volume by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_Qp.aemeasurable]]
      have hQ₁_det_pos : 0 < Q₁.1.det.re := (Complex.pos_iff.mp hQ₁.det_pos).1
      simp only [H, Q₁]
      rw [mul_assoc (ENNReal.ofReal (Real.pi ^ (n - k) / ((n - k - 1).factorial : ℝ))),
        ← mul_assoc (ENNReal.ofReal (((T₁ᴴ * T₁).det.re ^ (n - (k + 1)))⁻¹)),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((T₁ᴴ * T₁).det.re ^ (n - (k + 1)))⁻¹)]
      congr 3; rw [show n - k = n - (k + 1) + 1 by omega, pow_succ, mul_inv]
    have hH_comp : Measurable (fun T₁ : Matrix (Fin n) (Fin k) ℂ ↦
        H ⟨T₁ᴴ * T₁, conjTranspose_mul_self_mem_hermitianSpace T₁⟩) :=
      hH.comp (Continuous.subtype_mk
        ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) _).measurable
    rw [hsplit_lhs, setLIntegral_congr_fun (measurableSet_complexGLSet k n) hfiber,
      lintegral_const_mul _ hH_comp, ih hk_le hH, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity :
        (0 : ℝ) ≤ Real.pi ^ (n - k) / ((n - k - 1).factorial : ℝ)),
      mul_comm (Real.pi ^ (n - k) / ((n - k - 1).factorial : ℝ)), ← polarIntegralConst_succ hkn]
    congr 1
    have hcancel : ∫⁻ Q₁ in hermitianPosDefSet k,
          ENNReal.ofReal (Q₁.1.det.re ^ (n - k)) * H Q₁ ∂hermitianLebesgue k =
        ∫⁻ Q₁ : HermitianSpace k, ∫⁻ p : (Fin k → ℂ) × ℝ,
          Ψ (fsplit (Q₁, p)) ∂volume ∂hermitianLebesgue k := by
      rw [← lintegral_indicator (measurableSet_hermitianPosDefSet k)]
      refine lintegral_congr fun Q₁ ↦ ?_; by_cases hQ₁ : Q₁ ∈ hermitianPosDefSet k
      · have hpos : 0 < Q₁.1.det.re :=
          (Complex.pos_iff.mp ((mem_hermitianPosDefSet_iff Q₁).mp hQ₁).det_pos).1
        simp only [Set.indicator_of_mem hQ₁, H, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hpos.le _)]
        rw [mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), ENNReal.ofReal_one, one_mul]
      · simp only [Set.indicator_of_notMem hQ₁]; symm
        have hzero : ∀ p : (Fin k → ℂ) × ℝ, Ψ (fsplit (Q₁, p)) = 0 := fun p ↦ by
          have hnot : fsplit (Q₁, p) ∉ hermitianPosDefSet (k + 1) := by
            rw [mem_hermitianPosDefSet_iff, hermitianSplitLast_symm_posDef_iff,
              ← mem_hermitianPosDefSet_iff]
            exact fun h ↦ hQ₁ h.1
          simp [Ψ, hnot]
        simp [hzero]
    rw [hcancel]
    have : SigmaFinite (hermitianLebesgue k) := by
      rw [hermitianLebesgue_def]
      exact (MeasurableEquiv.mk (hermitianCoordEquiv k).symm.toEquiv
        (measurable_hermitianCoordEquiv_symm k) (measurable_hermitianCoordEquiv k)).sigmaFinite_map
    have hmeas_split : Measurable (fun p : HermitianSpace k × ((Fin k → ℂ) × ℝ) ↦ Ψ (fsplit p)) :=
      hΨ.comp fsplit.measurable
    rw [← lintegral_prod _ hmeas_split.aemeasurable, Measure.volume_eq_prod,
      (measurePreserving_hermitianSplitLast k).symm.lintegral_comp hΨ,
      lintegral_indicator (measurableSet_hermitianPosDefSet (k + 1))]

/-- Polar decomposition integration formula on full-column-rank complex `n × k` matrices
(`k ≤ n`): integrating a measurable function `f : Matrix (Fin n) (Fin k) ℂ → ℝ≥0∞` over
`Matrix.complexGLSet k n` factors into the normalized Haar integral over `Matrix.ComplexStiefel k n`
and the weighted Hermitian Lebesgue integral over `Matrix.hermitianPosDefSet k`. -/
theorem lintegral_complexGL_polar {k n : ℕ} (hkn : k ≤ n)
    {f : Matrix (Fin n) (Fin k) ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T in complexGLSet k n, f T ∂volume =
      ENNReal.ofReal (polarIntegralConst k n) *
        ∫⁻ Q in hermitianPosDefSet k,
          ENNReal.ofReal (Q.1.det.re ^ (n - k)) *
            (∫⁻ V, f (V.1 * CFC.sqrt Q.1) ∂complexStiefelHaarMeasure k n hkn)
          ∂hermitianLebesgue k := by
  have hmeas_sqrt : Measurable (fun Q : HermitianSpace k ↦ CFC.sqrt Q.1) := by
    open scoped Matrix.Norms.L2Operator in
    exact (CFC.measurable_sqrt (A := Matrix (Fin k) (Fin k) ℂ)).comp
      continuous_subtype_val.measurable
  let g : HermitianSpace k → ℝ≥0∞ :=
    fun Q ↦ ∫⁻ V, f (V.1 * CFC.sqrt Q.1) ∂complexStiefelHaarMeasure k n hkn
  have hg : Measurable g :=
    (hf.comp (measurable_matrix_mul_pair measurable_subtype_coe hmeas_sqrt)).lintegral_prod_left'
  have hleft_inv : ∀ U : Matrix.unitaryGroup (Fin n) ℂ,
      ∫⁻ T in complexGLSet k n, f T ∂volume =
        ∫⁻ T in complexGLSet k n, f ((U : Matrix (Fin n) (Fin n) ℂ) * T) ∂volume := fun U ↦ by
    rw [← lintegral_indicator (measurableSet_complexGLSet k n),
      ← lintegral_indicator (measurableSet_complexGLSet k n),
      ← (measurePreserving_leftMul_unitary (k := k) U).lintegral_comp
        (hf.indicator (measurableSet_complexGLSet k n))]
    refine lintegral_congr fun T ↦ ?_
    have hmem : (U : Matrix (Fin n) (Fin n) ℂ) * T ∈ complexGLSet k n ↔ T ∈ complexGLSet k n := by
      rw [mem_complexGLSet_iff_posDef, mem_complexGLSet_iff_posDef, Matrix.conjTranspose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ,
        ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2, Matrix.one_mul]
    by_cases hT : T ∈ complexGLSet k n <;> simp [hT, hmem]
  have hmeas_UT : Measurable (fun p : Matrix.unitaryGroup (Fin n) ℂ × Matrix (Fin n) (Fin k) ℂ ↦
      f ((p.1 : Matrix (Fin n) (Fin n) ℂ) * p.2)) :=
    hf.comp (measurable_matrix_mul_pair measurable_subtype_coe measurable_id)
  have havg : ∫⁻ T in complexGLSet k n, f T ∂volume =
      ∫⁻ T in complexGLSet k n,
        g ⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩ ∂volume := by
    calc ∫⁻ T in complexGLSet k n, f T ∂volume
        = ∫⁻ U : Matrix.unitaryGroup (Fin n) ℂ,
            (∫⁻ T in complexGLSet k n, f T ∂volume) ∂unitaryHaarMeasure (Fin n) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ U : Matrix.unitaryGroup (Fin n) ℂ, (∫⁻ T in complexGLSet k n,
              f ((U : Matrix (Fin n) (Fin n) ℂ) * T) ∂volume) ∂unitaryHaarMeasure (Fin n) :=
            lintegral_congr hleft_inv
      _ = ∫⁻ T in complexGLSet k n, (∫⁻ U : Matrix.unitaryGroup (Fin n) ℂ,
              f ((U : Matrix (Fin n) (Fin n) ℂ) * T) ∂unitaryHaarMeasure (Fin n)) ∂volume :=
            lintegral_lintegral_swap hmeas_UT.aemeasurable
      _ = ∫⁻ T in complexGLSet k n,
            g ⟨Tᴴ * T, conjTranspose_mul_self_mem_hermitianSpace T⟩ ∂volume := by
            refine setLIntegral_congr_fun (measurableSet_complexGLSet k n) fun T hT ↦ ?_
            let V : ComplexStiefel k n := ((polarDecompHomeomorph k n).symm ⟨T, hT⟩).1
            have hT_eq : T = V.1 * CFC.sqrt (Tᴴ * T) := by
              have h := congr_arg Subtype.val ((polarDecompHomeomorph k n).apply_symm_apply ⟨T, hT⟩)
              rw [polarDecompHomeomorph_apply, polarDecompHomeomorph_symm_snd] at h
              exact h.symm
            have hmeas_V : Measurable (fun W : ComplexStiefel k n ↦ f (W.1 * CFC.sqrt (Tᴴ * T))) :=
              hf.comp (continuous_subtype_val.matrix_mul continuous_const).measurable
            have hstep : (fun U : Matrix.unitaryGroup (Fin n) ℂ ↦
                f ((U : Matrix (Fin n) (Fin n) ℂ) * T)) =
                fun U ↦ f ((complexStiefelLeftMul U V).1 * CFC.sqrt (Tᴴ * T)) := by
              ext U; (conv_lhs => rw [hT_eq]); rw [coe_complexStiefelLeftMul, Matrix.mul_assoc]
            rw [hstep, lintegral_unitaryHaar_comp_leftMul hkn V hmeas_V]
  rw [havg, lintegral_gram_complexGL hkn hg]

end PolarIntegral

end Matrix
