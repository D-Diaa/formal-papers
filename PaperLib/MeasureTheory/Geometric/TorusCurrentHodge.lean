module

public import PaperLib.MeasureTheory.Geometric.TorusCurrent

import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Fourier Analysis and Hodge Left-Exactness for Torus Currents

Fourier-analytic theory of smooth real `k`-currents on the unit `n`-torus
`UnitAddTorus (Fin n) = (ℝ / ℤ)^n`, extending `PaperLib.MeasureTheory.Geometric.TorusCurrent`.

All results are proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.TorusCurrent.fourierReForm`, `MeasureTheory.TorusCurrent.fourierImForm`,
  `MeasureTheory.TorusCurrent.fourierBasisForm`, `MeasureTheory.TorusCurrent.fourierCoeff`
- `MeasureTheory.TorusCurrent.form_eq_sum_smulForm_basisForm`,
  `MeasureTheory.TorusCurrent.eq_zero_of_fourierCoeff_eq_zero`,
  `MeasureTheory.TorusCurrent.eq_of_fourierCoeff_eq`,
  `MeasureTheory.TorusCurrent.fourierCoeff_fnCurrent`,
  `MeasureTheory.TorusCurrent.ae_eq_zero_of_fnCurrent_eq_zero`
- `MeasureTheory.TorusCurrent.mfderiv_matrixMap_apply`,
  `MeasureTheory.TorusCurrent.fourierCoeff_scalarPushforward`,
  `MeasureTheory.TorusCurrent.fourierCoeff_zero_of_mem_traceFixed`,
  `MeasureTheory.TorusCurrent.mextDerivₗ_smulForm_basisForm_apply`,
  `MeasureTheory.TorusCurrent.fourierCoeff_extDeriv`
- `MeasureTheory.TorusCurrent.extDeriv_zero_injective_on_traceFixed`,
  `MeasureTheory.TorusCurrent.exists_unique_traceFixed_extDeriv_eq_of_closed_dim2`
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Matrix

namespace MeasureTheory

namespace TorusCurrent

/-! ### Part 1: Fourier basis forms, Fourier coefficients, and uniqueness of currents -/

private abbrev toTorus {n : ℕ} (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i ↦ (x i : UnitAddCircle)

private theorem contMDiff_toTorus {n : ℕ} :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (torusModel n) ∞ (toTorus (n := n)) :=
  contMDiff_pi_iff.2 fun i ↦
    (AddCircle.contMDiff_coe 1 ∞).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contMDiff

private theorem mfderiv_toTorus {n : ℕ} (x : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) (torusModel n) toTorus x =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
  (AddCircle.hasMFDerivAt_coe_pi 1 x).mfderiv

private theorem contMDiff_mFourier_re {n : ℕ} (m : Fin n → ℤ) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞
      (fun x : UnitAddTorus (Fin n) ↦ (UnitAddTorus.mFourier m x).re) :=
  contMDiff_iff_contDiff_lift.2 <| Complex.reCLM.contDiff.comp <|
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m)

private theorem contMDiff_mFourier_im {n : ℕ} (m : Fin n → ℤ) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞
      (fun x : UnitAddTorus (Fin n) ↦ (UnitAddTorus.mFourier m x).im) :=
  contMDiff_iff_contDiff_lift.2 <| Complex.imCLM.contDiff.comp <|
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m)

/-- The real part `Re(e_m) · dz_σ` of the Fourier basis `k`-form on `UnitAddTorus (Fin n)`. -/
def fourierReForm {n k : ℕ} (σ : Fin k → Fin n) (m : Fin n → ℤ) : TorusForm n k :=
  smulForm (fun x ↦ (UnitAddTorus.mFourier m x).re) (contMDiff_mFourier_re m) (basisForm σ)

/-- The imaginary part `Im(e_m) · dz_σ` of the Fourier basis `k`-form on `UnitAddTorus (Fin n)`. -/
def fourierImForm {n k : ℕ} (σ : Fin k → Fin n) (m : Fin n → ℤ) : TorusForm n k :=
  smulForm (fun x ↦ (UnitAddTorus.mFourier m x).im) (contMDiff_mFourier_im m) (basisForm σ)

@[simp]
theorem fourierReForm_apply {n k : ℕ} (σ : Fin k → Fin n) (m : Fin n → ℤ)
    (x : UnitAddTorus (Fin n)) (v : Fin k → TangentSpace (torusModel n) x) :
    (fourierReForm σ m).1 x v = (UnitAddTorus.mFourier m x).re * (basisForm σ).1 x v := by
  rw [fourierReForm, smulForm_apply]

@[simp]
theorem fourierImForm_apply {n k : ℕ} (σ : Fin k → Fin n) (m : Fin n → ℤ)
    (x : UnitAddTorus (Fin n)) (v : Fin k → TangentSpace (torusModel n) x) :
    (fourierImForm σ m).1 x v = (UnitAddTorus.mFourier m x).im * (basisForm σ).1 x v := by
  rw [fourierImForm, smulForm_apply]

/-- The pair `(Re(e_m) · dz_σ, Im(e_m) · dz_σ)` of real smooth `k`-forms representing the
complex Fourier test form `e_m · dz_σ` on `UnitAddTorus (Fin n)`. -/
def fourierBasisForm (n k : ℕ) (σ : Fin k → Fin n) (m : Fin n → ℤ) :
    TorusForm n k × TorusForm n k :=
  (fourierReForm σ m, fourierImForm σ m)

@[simp]
theorem fourierBasisForm_fst (n k : ℕ) (σ : Fin k → Fin n) (m : Fin n → ℤ) :
    (fourierBasisForm n k σ m).1 = fourierReForm σ m := (rfl)

@[simp]
theorem fourierBasisForm_snd (n k : ℕ) (σ : Fin k → Fin n) (m : Fin n → ℤ) :
    (fourierBasisForm n k σ m).2 = fourierImForm σ m := (rfl)

/-- The complex Fourier coefficient `c(e_m · dz_σ) = c(Re(e_m) dz_σ) + i · c(Im(e_m) dz_σ)`
of a smooth `k`-current `c` on `UnitAddTorus (Fin n)` along multi-index `σ` and frequency `m`. -/
def fourierCoeff {n k : ℕ} (c : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) : ℂ :=
  (c (fourierBasisForm n (n - k) σ m).1 : ℂ) +
    Complex.I * (c (fourierBasisForm n (n - k) σ m).2 : ℂ)

theorem fourierCoeff_def {n k : ℕ} (c : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) :
    fourierCoeff c σ m =
      (c (fourierReForm σ m) : ℂ) + Complex.I * (c (fourierImForm σ m) : ℂ) := (rfl)

@[simp]
theorem fourierCoeff_zero {n k : ℕ} (σ : Fin (n - k) → Fin n) (m : Fin n → ℤ) :
    fourierCoeff (0 : TorusCurrent n k) σ m = 0 := by
  simp [fourierCoeff_def]

@[simp]
theorem fourierCoeff_add {n k : ℕ} (c₁ c₂ : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) :
    fourierCoeff (c₁ + c₂) σ m = fourierCoeff c₁ σ m + fourierCoeff c₂ σ m := by
  simp only [fourierCoeff_def, add_apply, Complex.ofReal_add]
  ring

@[simp]
theorem fourierCoeff_neg {n k : ℕ} (c : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) :
    fourierCoeff (-c) σ m = -fourierCoeff c σ m := by
  simp only [fourierCoeff_def, neg_apply, Complex.ofReal_neg]
  ring

@[simp]
theorem fourierCoeff_sub {n k : ℕ} (c₁ c₂ : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) :
    fourierCoeff (c₁ - c₂) σ m = fourierCoeff c₁ σ m - fourierCoeff c₂ σ m := by
  simp only [fourierCoeff_def, sub_apply, Complex.ofReal_sub]
  ring

@[simp]
theorem fourierCoeff_smul {n k : ℕ} (r : ℝ) (c : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) :
    fourierCoeff (r • c) σ m = (r : ℂ) * fourierCoeff c σ m := by
  simp only [fourierCoeff_def, smul_apply, Complex.ofReal_mul]
  ring

theorem fourierCoeff_neg_freq {n k : ℕ} (c : TorusCurrent n k) (σ : Fin (n - k) → Fin n)
    (m : Fin n → ℤ) :
    fourierCoeff c σ (-m) = starRingEnd ℂ (fourierCoeff c σ m) := by
  have hre : fourierReForm σ (-m) = fourierReForm σ m := by
    refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
    simp [fourierReForm_apply, UnitAddTorus.mFourier_neg]
  have him : fourierImForm σ (-m) = -fourierImForm σ m := by
    refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
    simp [fourierImForm_apply, UnitAddTorus.mFourier_neg]
  rw [fourierCoeff_def, fourierCoeff_def, hre, him, map_neg, Complex.ofReal_neg]
  simp [mul_neg]

private theorem abs_det_single_le {n k : ℕ} (σ τ : Fin k → Fin n) :
    |(Matrix.of fun i j : Fin k ↦ (Pi.single (τ j) (1 : ℝ) : Fin n → ℝ) (σ i)).det| ≤
      (k.factorial : ℝ) := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ρ : Equiv.Perm (Fin k), (1 : ℝ) := Finset.sum_le_sum fun ρ _ ↦ by
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hs : |(Equiv.Perm.sign ρ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
        rw [hs, one_mul, Finset.abs_prod]
        have hfac : ∀ i : Fin k,
            |(Matrix.of fun r s : Fin k ↦
              (Pi.single (τ s) (1 : ℝ) : Fin n → ℝ) (σ r)) (ρ i) i| ≤ 1 := fun i ↦ by
          simp only [Matrix.of_apply, Pi.single_apply]
          split_ifs <;> simp
        exact (Finset.prod_induction
          (fun i : Fin k ↦ |(Matrix.of fun r s : Fin k ↦
            (Pi.single (τ s) (1 : ℝ) : Fin n → ℝ) (σ r)) (ρ i) i|)
          (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
            (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by linarith)⟩)
          ⟨zero_le_one, le_rfl⟩ (fun i _ ↦ ⟨abs_nonneg _, hfac i⟩)).2
    _ = (k.factorial : ℝ) := by simp [Fintype.card_perm]

private theorem sum_torusForm_apply {ι : Type*} {n m : ℕ} (s : Finset ι)
    (F : ι → TorusForm n m) (x : UnitAddTorus (Fin n)) (v : Fin m → TangentSpace (torusModel n) x) :
    (∑ i ∈ s, F i).1 x v = ∑ i ∈ s, (F i).1 x v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((F a).1 x v + ·) ih

private theorem derivBound_clm_comp {n N : ℕ} {M : ℝ} (L : ℂ →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N M (fun x ↦ L (f x)) := by
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have hcomp :
      iteratedFDeriv ℝ j (fun y : Fin n → ℝ ↦ L (f (toTorus y))) x =
        L.compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fun y : Fin n → ℝ ↦ f (toTorus y)) x) :=
    L.iteratedFDeriv_comp_left (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).contDiffAt (by simp)
  change ‖iteratedFDeriv ℝ j (fun y : Fin n → ℝ ↦ L (f (toTorus y))) x‖ ≤ M
  rw [hcomp]
  exact (L.norm_compContinuousMultilinearMap_le _).trans <|
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans <|
      by simpa using hM.norm_iteratedFDeriv_le hj x

private theorem derivBound_re {n N : ℕ} {M : ℝ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N M (fun x ↦ ((f x).re : ℂ)) :=
  derivBound_clm_comp (Complex.ofRealCLM.comp Complex.reCLM)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Complex.norm_real] using Complex.abs_re_le_norm z) hf hM

private theorem derivBound_im {n N : ℕ} {M : ℝ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hM : TauCeti.UnitAddTorus.DerivBound N M f) :
    TauCeti.UnitAddTorus.DerivBound N M (fun x ↦ ((f x).im : ℂ)) :=
  derivBound_clm_comp (Complex.ofRealCLM.comp Complex.imCLM)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Complex.norm_real] using Complex.abs_im_le_norm z) hf hM

private theorem formComponent_smulForm_basisForm_id {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ)
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) (x : UnitAddTorus (Fin n)) :
    formComponent (smulForm f hf (basisForm (id : Fin n → Fin n))) id x = f x := by
  have hM : (Matrix.of fun i j : Fin n ↦ (Pi.single j (1 : ℝ) : Fin n → ℝ) i) = 1 := by
    ext i j; simp [Matrix.one_apply, Pi.single_apply]
  rw [formComponent_apply]
  have hs := smulForm_apply f hf (basisForm (id : Fin n → Fin n)) x
    (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) x))
  have hb := basisForm_apply (id : Fin n → Fin n) x
    (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) x))
  exact hs.trans (by rw [hb]; change _ * (Matrix.of fun i j : Fin n ↦
    (Pi.single j (1 : ℝ) : Fin n → ℝ) i).det = _; rw [hM, Matrix.det_one, mul_one])

private theorem formDerivBound_smulForm_basisForm {n k N : ℕ} {M : ℝ}
    {f : UnitAddTorus (Fin n) → ℝ} (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f)
    (hM : TauCeti.UnitAddTorus.DerivBound N M (fun x ↦ (f x : ℂ))) (σ : Fin k → Fin n) :
    FormDerivBound N ((k.factorial : ℝ) * M) (smulForm f hf (basisForm σ)) := by
  rw [formDerivBound_iff]
  intro τ
  let c : ℝ := (Matrix.of fun i j : Fin k ↦ (Pi.single (τ j) (1 : ℝ) : Fin n → ℝ) (σ i)).det
  have hcomp : formComponentℂ (smulForm f hf (basisForm σ)) τ = (c : ℂ) • (fun x ↦ (f x : ℂ)) := by
    ext x
    rw [formComponentℂ_apply, formComponent_apply]
    have hs := smulForm_apply f hf (basisForm σ) x
      (fun i ↦ (Pi.single (τ i) (1 : ℝ) : TangentSpace (torusModel n) x))
    have hb := basisForm_apply σ x
      (fun i ↦ (Pi.single (τ i) (1 : ℝ) : TangentSpace (torusModel n) x))
    have heq : (smulForm f hf (basisForm σ)).1 x (fun i ↦ Pi.single (τ i) 1) = f x * c :=
      hs.trans (by rw [hb])
    simp [heq, mul_comm]
  have hcd : ContDiff ℝ N (fun x : Fin n → ℝ ↦ (f (toTorus x) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff_lift.1 hf)).of_le (mod_cast le_top)
  rw [hcomp]
  refine (hM.const_smul hcd (c : ℂ)).mono ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_det_single_le σ τ) hM.nonneg

/-- Every smooth `m`-form on `UnitAddTorus (Fin n)` expands in the coordinate basis forms
`basisForm σ` as `(m!)⁻¹ • ∑ σ, formComponent φ σ · dz_σ`. -/
theorem form_eq_sum_smulForm_basisForm {n m : ℕ} (φ : TorusForm n m) :
    φ = ((m.factorial : ℝ)⁻¹) • ∑ σ : Fin m → Fin n,
      smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ) := by
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  suffices h : (m.factorial : ℝ) * φ.1 x v =
      (∑ σ : Fin m → Fin n,
        smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ)).1 x v by
    change _ = (m.factorial : ℝ)⁻¹ * (∑ σ : Fin m → Fin n,
      smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ)).1 x v
    rw [← h, inv_mul_cancel_left₀ hm0]
  rw [sum_torusForm_apply]
  simp_rw [smulForm_apply]
  have hv : (v : Fin m → Fin n → ℝ) =
      fun j ↦ ∑ r : Fin n, v j r • (Pi.single r (1 : ℝ) : Fin n → ℝ) :=
    funext fun j ↦ funext fun r ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single r] <;> simp +contextual [eq_comm]
  let A : (Fin n → ℝ) [⋀^Fin m]→L[ℝ] ℝ := φ.1 x
  have hφ_exp : φ.1 x v =
      ∑ τ : Fin m → Fin n, (∏ j : Fin m, v j (τ j)) * formComponent φ τ x := by
    change A.toMultilinearMap v = _
    conv_lhs => rw [hv]
    rw [A.toMultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl fun τ _ ↦ by
      rw [MultilinearMap.map_smul_univ, smul_eq_mul, formComponent_apply]; rfl
  have hrhs :
      ∑ σ : Fin m → Fin n, formComponent φ σ x * (basisForm σ).1 x v =
      ∑ π : Equiv.Perm (Fin m), ∑ σ : Fin m → Fin n,
        formComponent φ σ x * (Equiv.Perm.sign π : ℝ) * ∏ i : Fin m, v i (σ (π i)) := by
    simp_rw [basisForm_apply, Matrix.det_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [hrhs]
  have hterm : ∀ π : Equiv.Perm (Fin m),
      ∑ σ : Fin m → Fin n, formComponent φ σ x *
          (Equiv.Perm.sign π : ℝ) * ∏ i : Fin m, v i (σ (π i)) = φ.1 x v := fun π ↦ by
    rw [hφ_exp]
    refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Fin n))) _ _ fun σ ↦ ?_
    have hcomp_perm : formComponent φ (σ ∘ π) x =
        (Equiv.Perm.sign π : ℝ) * formComponent φ σ x := by
      have hp := A.map_perm (fun i ↦ (Pi.single (σ i) (1 : ℝ) : Fin n → ℝ)) π
      rw [Units.smul_def, zsmul_eq_mul] at hp
      rw [formComponent_apply, formComponent_apply]; exact hp
    change formComponent φ σ x * (Equiv.Perm.sign π : ℝ) * ∏ i : Fin m, v i (σ (π i)) =
      (∏ j : Fin m, v j (σ (π j))) * formComponent φ (σ ∘ π) x
    rw [hcomp_perm]; ring
  rw [Finset.sum_congr rfl fun π _ ↦ hterm π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem contMDiff_smooth_re {n : ℕ} (u : TauCeti.UnitAddTorus.smoothFunctions (Fin n)) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ (u.1 x).re) :=
  contMDiff_iff_contDiff_lift.2
    (Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.1 u.2))

private theorem contMDiff_smooth_im {n : ℕ} (u : TauCeti.UnitAddTorus.smoothFunctions (Fin n)) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ (fun x ↦ (u.1 x).im) :=
  contMDiff_iff_contDiff_lift.2
    (Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.mem_smoothFunctions.1 u.2))

/-- A smooth `k`-current on `UnitAddTorus (Fin n)` vanishes if all of its Fourier coefficients
vanish. -/
theorem eq_zero_of_fourierCoeff_eq_zero {n k : ℕ} {c : TorusCurrent n k}
    (h : ∀ (σ : Fin (n - k) → Fin n) (m : Fin n → ℤ), fourierCoeff c σ m = 0) :
    c = 0 := by
  have hcomp_zero : ∀ (σ : Fin (n - k) → Fin n)
      (u : TauCeti.UnitAddTorus.smoothFunctions (Fin n)),
      (c (smulForm (fun x ↦ (u.1 x).re) (contMDiff_smooth_re u) (basisForm σ)) : ℂ) +
      Complex.I * (c (smulForm (fun x ↦ (u.1 x).im) (contMDiff_smooth_im u) (basisForm σ)) : ℂ) =
      0 := fun σ ↦ by
    let T : TauCeti.UnitAddTorus.smoothFunctions (Fin n) →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦
          (c (smulForm (fun x ↦ (u.1 x).re) (contMDiff_smooth_re u) (basisForm σ)) : ℂ) +
          Complex.I * (c (smulForm (fun x ↦ (u.1 x).im) (contMDiff_smooth_im u) (basisForm σ)) : ℂ)
        map_add' := fun u v ↦ by
          have hre : smulForm (fun x ↦ ((u + v).1 x).re) (contMDiff_smooth_re (u + v))
                (basisForm σ) =
              smulForm (fun x ↦ (u.1 x).re) (contMDiff_smooth_re u) (basisForm σ) +
              smulForm (fun x ↦ (v.1 x).re) (contMDiff_smooth_re v) (basisForm σ) :=
            TauCeti.SmoothBundleForm.ext fun x w ↦ by
              change _ = (smulForm _ _ _).1 x w + (smulForm _ _ _).1 x w
              simp [smulForm_apply, add_mul]
          have him : smulForm (fun x ↦ ((u + v).1 x).im) (contMDiff_smooth_im (u + v))
                (basisForm σ) =
              smulForm (fun x ↦ (u.1 x).im) (contMDiff_smooth_im u) (basisForm σ) +
              smulForm (fun x ↦ (v.1 x).im) (contMDiff_smooth_im v) (basisForm σ) :=
            TauCeti.SmoothBundleForm.ext fun x w ↦ by
              change _ = (smulForm _ _ _).1 x w + (smulForm _ _ _).1 x w
              simp [smulForm_apply, add_mul]
          rw [hre, him, map_add, map_add, Complex.ofReal_add, Complex.ofReal_add]; ring
        map_smul' := fun z u ↦ by
          have hre : smulForm (fun x ↦ ((z • u).1 x).re) (contMDiff_smooth_re (z • u))
                (basisForm σ) =
              z.re • smulForm (fun x ↦ (u.1 x).re) (contMDiff_smooth_re u) (basisForm σ) -
              z.im • smulForm (fun x ↦ (u.1 x).im) (contMDiff_smooth_im u) (basisForm σ) :=
            TauCeti.SmoothBundleForm.ext fun x w ↦ by
              change _ = z.re * (smulForm _ _ _).1 x w - z.im * (smulForm _ _ _).1 x w
              simp only [smulForm_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                Complex.mul_re]; ring
          have him : smulForm (fun x ↦ ((z • u).1 x).im) (contMDiff_smooth_im (z • u))
                (basisForm σ) =
              z.re • smulForm (fun x ↦ (u.1 x).im) (contMDiff_smooth_im u) (basisForm σ) +
              z.im • smulForm (fun x ↦ (u.1 x).re) (contMDiff_smooth_re u) (basisForm σ) :=
            TauCeti.SmoothBundleForm.ext fun x w ↦ by
              change _ = z.re * (smulForm _ _ _).1 x w + z.im * (smulForm _ _ _).1 x w
              simp only [smulForm_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                Complex.mul_im]; ring
          rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
          simp only [RingHom.id_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add,
            Complex.ofReal_mul]
          conv_rhs => rw [← Complex.re_add_im z]
          ring_nf; rw [Complex.I_sq]; ring }
    have hTbd : ∃ (C : ℝ) (N : ℕ), ∀ (u : TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (M : ℝ),
        TauCeti.UnitAddTorus.DerivBound N M (u : UnitAddTorus (Fin n) → ℂ) → ‖T u‖ ≤ C * M := by
      rcases c.exists_bound with ⟨N, C, hC, hc⟩
      refine ⟨2 * C * ((n - k).factorial : ℝ), N, fun u M hM ↦ ?_⟩
      have h1 := hc _ _ (formDerivBound_smulForm_basisForm (contMDiff_smooth_re u)
        (derivBound_re u.2 hM) σ)
      have h2 := hc _ _ (formDerivBound_smulForm_basisForm (contMDiff_smooth_im u)
        (derivBound_im u.2 hM) σ)
      calc
        ‖T u‖ ≤ ‖(c (smulForm _ (contMDiff_smooth_re u) (basisForm σ)) : ℂ)‖ +
            ‖Complex.I * (c (smulForm _ (contMDiff_smooth_im u) (basisForm σ)) : ℂ)‖ :=
            norm_add_le _ _
        _ = |c (smulForm _ (contMDiff_smooth_re u) (basisForm σ))| +
            |c (smulForm _ (contMDiff_smooth_im u) (basisForm σ))| := by simp [Complex.norm_real]
        _ ≤ 2 * C * ((n - k).factorial : ℝ) * M :=
            (add_le_add h1 h2).trans (le_of_eq (by ring))
    have hTeq : T = 0 :=
      TauCeti.UnitAddTorus.linearMap_eq_of_apply_mFourierSmooth_eq hTbd
        ⟨0, 0, fun _ _ _ ↦ by simp⟩ fun m ↦ by
          simpa [T, fourierCoeff_def, fourierReForm, fourierImForm] using h σ m
    exact fun u ↦ LinearMap.congr_fun hTeq u
  ext φ
  rw [zero_apply, form_eq_sum_smulForm_basisForm φ, map_smul, map_sum, smul_eq_mul]
  suffices hsum : ∑ σ : Fin (n - k) → Fin n,
      c (smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ)) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  set u : TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    ⟨formComponentℂ φ σ, formComponentℂ_mem_smoothFunctions φ σ⟩
  have hu := hcomp_zero σ u
  have him0 : smulForm (fun x ↦ (u.1 x).im) (contMDiff_smooth_im u) (basisForm σ) = 0 :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by simp [u, smulForm_apply]
  have hre_eq : smulForm (fun x ↦ (u.1 x).re) (contMDiff_smooth_re u) (basisForm σ) =
      smulForm (formComponent φ σ) (contMDiff_formComponent φ σ) (basisForm σ) :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by simp [u, smulForm_apply]
  rw [him0, hre_eq, map_zero, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.ofReal_eq_zero] at hu
  exact hu

/-- Two smooth `k`-currents on `UnitAddTorus (Fin n)` with the same Fourier coefficients are
equal. -/
theorem eq_of_fourierCoeff_eq {n k : ℕ} {c₁ c₂ : TorusCurrent n k}
    (h : ∀ (σ : Fin (n - k) → Fin n) (m : Fin n → ℤ),
      fourierCoeff c₁ σ m = fourierCoeff c₂ σ m) :
    c₁ = c₂ :=
  sub_eq_zero.1 <| eq_zero_of_fourierCoeff_eq_zero fun σ m ↦ by
    rw [fourierCoeff_sub, h σ m, sub_self]

/-- The Fourier coefficient of `fnCurrent n f hf` along `id` at frequency `-m` equals the
`m`-th multi-dimensional Fourier coefficient of `f` viewed as a complex-valued function. -/
theorem fourierCoeff_fnCurrent {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ) (hf : Integrable f)
    (m : Fin n → ℤ) :
    fourierCoeff (fnCurrent n f hf) id (-m) =
      UnitAddTorus.mFourierCoeff (fun x ↦ (f x : ℂ)) m := by
  rw [fourierCoeff_def, fnCurrent_apply, fnCurrent_apply,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have htop_re : ∀ x, topComponent (fourierReForm id (-m)) x =
      (UnitAddTorus.mFourier (-m) x).re := fun x ↦ by
    rw [topComponent_apply, fourierReForm, formComponent_smulForm_basisForm_id]
  have htop_im : ∀ x, topComponent (fourierImForm id (-m)) x =
      (UnitAddTorus.mFourier (-m) x).im := fun x ↦ by
    rw [topComponent_apply, fourierImForm, formComponent_smulForm_basisForm_id]
  simp_rw [htop_re, htop_im]
  have hnorm_le : ∀ x, ‖UnitAddTorus.mFourier (-m) x‖ ≤ 1 := fun x ↦
    (ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier (-m)) x).trans
      (by rw [UnitAddTorus.mFourier_norm])
  have hint_part : ∀ (g : UnitAddTorus (Fin n) → ℝ), Continuous g → (∀ x, |g x| ≤ 1) →
      Integrable (fun x ↦ f x * g x) := fun g hg hgb ↦
    (hf.bdd_mul (c := 1) hg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hgb x)).congr
      (ae_of_all _ fun x ↦ by simp [mul_comm])
  have hint_re_r := hint_part _ (contMDiff_mFourier_re (-m)).continuous fun x ↦
    (Complex.abs_re_le_norm _).trans (hnorm_le x)
  have hint_im_r := hint_part _ (contMDiff_mFourier_im (-m)).continuous fun x ↦
    (Complex.abs_im_le_norm _).trans (hnorm_le x)
  have hint_re : Integrable (fun x ↦ ((f x * (UnitAddTorus.mFourier (-m) x).re : ℝ) : ℂ)) :=
    hint_re_r.ofReal
  have hint_im : Integrable (fun x ↦
      Complex.I * ((f x * (UnitAddTorus.mFourier (-m) x).im : ℝ) : ℂ)) :=
    hint_im_r.ofReal.const_mul Complex.I
  have hre_int := (Complex.ofRealCLM.integral_comp_comm hint_re_r).symm
  have him_int := (Complex.ofRealCLM.integral_comp_comm hint_im_r).symm
  simp only [Complex.ofRealCLM_apply] at hre_int him_int
  rw [hre_int, him_int, ← integral_const_mul, ← integral_add hint_re hint_im]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul, Complex.ofReal_mul]
  conv_rhs => rw [← Complex.re_add_im (UnitAddTorus.mFourier (-m) x)]
  ring

/-- If an integrable real function `f` on `UnitAddTorus (Fin n)` defines the zero `0`-current,
then `f = 0` almost everywhere with respect to Haar measure. -/
theorem ae_eq_zero_of_fnCurrent_eq_zero {n : ℕ} {f : UnitAddTorus (Fin n) → ℝ}
    (hf : Integrable f) (h0 : fnCurrent n f hf = 0) :
    f =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_contMDiff_smul_eq_zero (I := torusModel n) hf.locallyIntegrable
    fun g hg _ ↦ by
      have hval : fnCurrent n f hf (smulForm g hg (topCoordForm n)) = 0 := by rw [h0, zero_apply]
      rw [fnCurrent_apply] at hval
      have htop : ∀ x, topComponent (smulForm g hg (topCoordForm n)) x = g x := fun x ↦ by
        rw [topComponent_apply, formComponent_apply]
        have hs := smulForm_apply g hg (topCoordForm n) x
          (fun i ↦ (Pi.single i (1 : ℝ) : TangentSpace (torusModel n) x))
        exact hs.trans (by rw [topCoordForm_apply_single n x, mul_one])
      simp_rw [htop] at hval
      simpa [smul_eq_mul, mul_comm] using hval

/-! ### Part 2: Fourier formulas for scalar pushforward and exterior derivative -/

private theorem matrixMap_coe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (t : Fin n → ℝ) :
    matrixMap A (toTorus t) = toTorus (A.map ((↑) : ℤ → ℝ) *ᵥ t) := by
  funext i
  simp only [matrixMap_apply, toTorus, Matrix.mulVec, dotProduct, Matrix.map_apply,
    ← zsmul_eq_mul, QuotientAddGroup.mk_sum, AddCircle.coe_zsmul]

private theorem hasMFDerivAt_matrixMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) :
    HasMFDerivAt (torusModel n) (torusModel n) (matrixMap A) x
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map ((↑) : ℤ → ℝ)))) := by
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map ((↑) : ℤ → ℝ)))
  obtain ⟨t, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  have hcomp : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (torusModel n) (matrixMap A ∘ toTorus) t L := by
    rw [show matrixMap A ∘ toTorus = toTorus ∘ L from funext (matrixMap_coe A)]
    exact ((AddCircle.hasMFDerivAt_coe_pi 1 (L t)).comp t L.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp L)
  have hd : MDifferentiableAt (torusModel n) (torusModel n) (matrixMap A) (toTorus t) :=
    (contMDiff_matrixMap A).mdifferentiable (by simp) _
  have h := mfderiv_comp t hd (AddCircle.hasMFDerivAt_coe_pi 1 t).mdifferentiableAt
  rw [hcomp.mfderiv, mfderiv_toTorus] at h
  exact hd.hasMFDerivAt.congr_mfderiv h.symm

/-- The manifold derivative of the integer-matrix torus endomorphism `matrixMap A` at any point
is multiplication by the real matrix `A`. -/
theorem mfderiv_matrixMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) (v : Fin n → ℝ) :
    mfderiv (torusModel n) (torusModel n) (matrixMap A) x v = A.map ((↑) : ℤ → ℝ) *ᵥ v := by
  rw [(hasMFDerivAt_matrixMap A x).mfderiv]; exact Matrix.toLin'_apply _ v

private theorem matrixMap_smul_one {n : ℕ} (a : ℕ) (x : UnitAddTorus (Fin n)) :
    matrixMap ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) x = a • x := by
  funext i
  simp only [matrixMap_apply, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, natCast_zsmul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · simp

private theorem mFourier_nsmul {n : ℕ} (a : ℕ) (m : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier m (a • x) = UnitAddTorus.mFourier (a • m) x := by
  obtain ⟨t, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  have hax : a • (fun i : Fin n ↦ (t i : UnitAddCircle)) =
      fun i : Fin n ↦ (((a : ℝ) * t i : ℝ) : UnitAddCircle) := by
    funext i; simp
  rw [hax]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Pi.smul_apply,
    nsmul_eq_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; push_cast; ring

/-- The Fourier coefficients of `scalarPushforward a c` scale by `a^(n - k)` and dilate frequency
by `a`. -/
theorem fourierCoeff_scalarPushforward {n k : ℕ} (a : ℕ) (c : TorusCurrent n k)
    (σ : Fin (n - k) → Fin n) (m : Fin n → ℤ) :
    fourierCoeff (scalarPushforward a c) σ m =
      (a : ℂ) ^ (n - k) * fourierCoeff c σ (a • m) := by
  set A : Matrix (Fin n) (Fin n) ℤ := (a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hmf : ∀ (x : UnitAddTorus (Fin n)) (v : Fin n → ℝ),
      mfderiv (torusModel n) (torusModel n) (matrixMap A) x v = (a : ℝ) • v := fun x v ↦ by
    rw [mfderiv_matrixMap_apply]
    funext i
    simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_natCast,
      Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.smul_apply]
  have hdet : ∀ (x : UnitAddTorus (Fin n)) (v : Fin (n - k) → TangentSpace (torusModel n) x),
      (basisForm σ).1 (matrixMap A x)
        (fun j ↦ mfderiv (torusModel n) (torusModel n) (matrixMap A) x (v j)) =
      (a : ℝ) ^ (n - k) * (basisForm σ).1 x v := fun x v ↦ by
    rw [basisForm_apply, basisForm_apply]
    have hM : (Matrix.of fun i j : Fin (n - k) ↦
        (mfderiv (torusModel n) (torusModel n) (matrixMap A) x (v j)) (σ i)) =
        (a : ℝ) • Matrix.of fun i j : Fin (n - k) ↦ v j (σ i) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact congrFun (hmf x (v j)) (σ i)
    rw [hM, Matrix.det_smul, Fintype.card_fin]
  have hpb_re :
      TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) (fourierReForm σ m) =
        ((a : ℝ) ^ (n - k)) • fourierReForm σ (a • m) := by
    refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
    rw [TauCeti.SmoothForm.mpullback_apply, fourierReForm_apply, hdet, matrixMap_smul_one,
      mFourier_nsmul]
    change _ = (a : ℝ) ^ (n - k) * (fourierReForm σ (a • m)).1 x v
    rw [fourierReForm_apply]; ring
  have hpb_im :
      TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) (fourierImForm σ m) =
        ((a : ℝ) ^ (n - k)) • fourierImForm σ (a • m) := by
    refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
    rw [TauCeti.SmoothForm.mpullback_apply, fourierImForm_apply, hdet, matrixMap_smul_one,
      mFourier_nsmul]
    change _ = (a : ℝ) ^ (n - k) * (fourierImForm σ (a • m)).1 x v
    rw [fourierImForm_apply]; ring
  rw [fourierCoeff_def, fourierCoeff_def, scalarPushforward_def, matrixPushforward_apply,
    matrixPushforward_apply, hpb_re, hpb_im, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- Every trace-fixed `k`-current with `k < n` has vanishing zeroth Fourier coefficient. -/
theorem fourierCoeff_zero_of_mem_traceFixed {n k : ℕ} (hk : k < n) {c : TorusCurrent n k}
    (hc : c ∈ traceFixed n k) (σ : Fin (n - k) → Fin n) :
    fourierCoeff c σ 0 = 0 := by
  have h2 := congrArg (fun d ↦ fourierCoeff d σ 0) ((mem_traceFixed.1 hc) 2 (by norm_num))
  rw [fourierCoeff_scalarPushforward, smul_zero] at h2
  have hne : (2 : ℂ) ^ (n - k) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (n - k) := one_lt_pow₀ (by norm_num) (by omega)
    intro heq
    have hre : ((2 : ℂ) ^ (n - k) - 1).re = (2 : ℝ) ^ (n - k) - 1 := by
      rw [Complex.sub_re, Complex.one_re, show ((2 : ℂ) ^ (n - k)) = (((2 : ℝ) ^ (n - k) : ℝ) : ℂ)
        by push_cast; rfl, Complex.ofReal_re]
    rw [heq, Complex.zero_re] at hre
    linarith
  have hmul : ((2 : ℂ) ^ (n - k) - 1) * fourierCoeff c σ 0 = 0 := by linear_combination h2
  exact (mul_eq_zero.1 hmul).resolve_left hne

private theorem lineDeriv_mFourier {n : ℕ} (m : Fin n → ℤ) (j : Fin n) :
    UnitAddTorus.lineDeriv (UnitAddTorus.mFourier m) (Pi.single j 1) =
      (2 * Real.pi * Complex.I * (m j : ℂ)) • UnitAddTorus.mFourier m := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (UnitAddTorus.lineDeriv_mem_smoothFunctions
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m) _)
    ((TauCeti.UnitAddTorus.smoothFunctions (Fin n)).smul_mem _
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m)) fun l ↦ ?_
  rw [UnitAddTorus.mFourierCoeff_lineDeriv (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m),
    UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  have hsum :
      ∑ i : Fin n, (l i : ℂ) * ((Pi.single j (1 : ℝ) : Fin n → ℝ) i : ℂ) = (l j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  rw [hsum]
  by_cases h : l = m
  · subst h; simp [smul_eq_mul]
  · simp [Pi.single_eq_of_ne h]

/-- Coordinate formula for the exterior derivative of a smooth scalar multiple of a basis form
`smulForm f hf (basisForm σ)` evaluated at a lifted point `fun i ↦ (x i : UnitAddCircle)`. -/
theorem mextDerivₗ_smulForm_basisForm_apply {n q : ℕ}
    (f : UnitAddTorus (Fin n) → ℝ) (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f)
    (σ : Fin q → Fin n) (x : Fin n → ℝ)
    (v : Fin (q + 1) → TangentSpace (torusModel n) (fun i ↦ (x i : UnitAddCircle))) :
    (TauCeti.mextDerivₗ (torusModel n) q (smulForm f hf (basisForm σ))).1
        (fun i ↦ (x i : UnitAddCircle)) v =
      ∑ j : Fin n,
        fderiv ℝ (fun y : Fin n → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) x (Pi.single j 1) *
          (basisForm (Fin.cons j σ)).1 (fun i ↦ (x i : UnitAddCircle)) v := by
  let ψ := TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus
    (smulForm f hf (basisForm σ))
  let ψ₀ : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin q]→L[ℝ] ℝ := ψ.1
  have hψcd : ContDiff ℝ ∞ ψ₀ := TauCeti.isSmoothForm_modelSpace_iff.1 ψ.isSmoothForm
  have hpb := TauCeti.SmoothForm.mextDerivₗ_mpullback (toTorus (n := n)) contMDiff_toTorus q
    (smulForm f hf (basisForm σ))
  let v' : Fin (q + 1) → Fin n → ℝ := v
  have hlhs : (TauCeti.mextDerivₗ (torusModel n) q (smulForm f hf (basisForm σ))).1 (toTorus x) v =
      _root_.extDeriv ψ₀ x v' := by
    have h1 := TauCeti.SmoothForm.mpullback_apply (toTorus (n := n)) contMDiff_toTorus
      (TauCeti.mextDerivₗ (torusModel n) q (smulForm f hf (basisForm σ))) x v'
    rw [mfderiv_toTorus] at h1
    have h2 : (TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus
        (TauCeti.mextDerivₗ (torusModel n) q (smulForm f hf (basisForm σ)))).1 x v' =
        _root_.extDeriv ψ₀ x v' := by
      rw [← hpb, TauCeti.mextDerivₗ_apply, TauCeti.mextDeriv_eq_extDeriv]; rfl
    exact h1.symm.trans h2
  rw [hlhs, _root_.extDeriv_apply (hψcd.differentiable (by simp) x)]
  have hdiff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ f (toTorus y)) x :=
    (contMDiff_iff_contDiff_lift.1 hf).differentiable (by simp) x
  have hterm : ∀ i : Fin (q + 1),
      fderiv ℝ (fun y : Fin n → ℝ ↦ ψ₀ y (i.removeNth v')) x (v' i) =
      (fderiv ℝ (fun y : Fin n → ℝ ↦ f (toTorus y)) x (v' i)) *
        (basisForm σ).1 (toTorus x) (i.removeNth v) := fun i ↦ by
    let c : ℝ := (basisForm σ).1 (toTorus x) (i.removeNth v)
    have hfun : (fun y : Fin n → ℝ ↦ ψ₀ y (i.removeNth v')) =
        c • (fun y : Fin n → ℝ ↦ f (toTorus y)) := by
      funext y
      have h1 := TauCeti.SmoothForm.mpullback_apply (toTorus (n := n)) contMDiff_toTorus
        (smulForm f hf (basisForm σ)) y (i.removeNth v')
      rw [mfderiv_toTorus] at h1
      have hs := smulForm_apply f hf (basisForm σ) (toTorus y)
        (fun r ↦ (i.removeNth v' r : TangentSpace (torusModel n) (toTorus y)))
      have hb := basisForm_apply σ (toTorus y)
        (fun r ↦ (i.removeNth v' r : TangentSpace (torusModel n) (toTorus y)))
      have hc : c = (Matrix.of fun r s : Fin q ↦ i.removeNth v' s (σ r)).det := by
        simp only [c, basisForm_apply, v']; rfl
      have h3 : ψ₀ y (i.removeNth v') = f (toTorus y) * c :=
        h1.trans (hs.trans (by rw [hb, hc]))
      rw [h3, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun, fderiv_const_smul hdiff, _root_.smul_apply, smul_eq_mul, mul_comm]
  simp_rw [hterm]
  have hfv : ∀ i : Fin (q + 1),
      fderiv ℝ (fun y : Fin n → ℝ ↦ f (toTorus y)) x (v' i) =
      ∑ j : Fin n, v' i j * fderiv ℝ (fun y : Fin n → ℝ ↦ f (toTorus y)) x (Pi.single j 1) :=
    fun i ↦ by
      have hv : v' i = ∑ j : Fin n, v' i j • (Pi.single j (1 : ℝ) : Fin n → ℝ) :=
        funext fun r ↦ by simp [Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  simp_rw [hfv, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [basisForm_apply, Matrix.det_succ_row_zero]
  simp only [Fin.cons_zero, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisForm_apply, zsmul_eq_mul]
  have hsub :
      (Matrix.of fun r s : Fin (q + 1) ↦
        v s ((Fin.cons j σ : Fin (q + 1) → Fin n) r)).submatrix Fin.succ i.succAbove =
      (Matrix.of fun r s : Fin q ↦ i.removeNth v s (σ r)) := by
    ext r s; simp [Matrix.submatrix_apply, Fin.removeNth]
  rw [hsub]
  simp only [v', Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- The Fourier coefficients of the exterior derivative `extDeriv n k c` for `k < n`. -/
theorem fourierCoeff_extDeriv {n k : ℕ} (hk : k < n) (c : TorusCurrent n k)
    (σ : Fin (n - (k + 1)) → Fin n) (m : Fin n → ℤ) :
    fourierCoeff (extDeriv n k c) σ m =
      (-1 : ℂ) ^ k * ∑ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) *
        fourierCoeff c (Fin.cons j σ ∘ Fin.cast (by omega)) m := by
  have hq : n - (k + 1) + 1 = n - k := by omega
  have hdiff : ∀ x : Fin n → ℝ,
      DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ UnitAddTorus.mFourier m (toTorus y)) x := fun x ↦
    (TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m)).differentiable (by simp) x
  have hmf : ∀ (x : Fin n → ℝ) (j : Fin n),
      fderiv ℝ (fun y : Fin n → ℝ ↦ UnitAddTorus.mFourier m (toTorus y)) x (Pi.single j 1) =
        (2 * Real.pi * Complex.I * (m j : ℂ)) * UnitAddTorus.mFourier m (toTorus x) := fun x j ↦ by
    have h := congrFun (lineDeriv_mFourier m j) (toTorus x)
    rwa [UnitAddTorus.lineDeriv_coe x (Pi.single j 1) (hdiff x)] at h
  have hfderiv_re : ∀ (x : Fin n → ℝ) (j : Fin n),
      fderiv ℝ (fun y : Fin n → ℝ ↦ (UnitAddTorus.mFourier m (toTorus y)).re) x (Pi.single j 1) =
        -(2 * Real.pi * (m j : ℝ)) * (UnitAddTorus.mFourier m (toTorus x)).im := fun x j ↦ by
    have hcomp : fderiv ℝ (fun y : Fin n → ℝ ↦ (UnitAddTorus.mFourier m (toTorus y)).re) x =
        Complex.reCLM.comp (fderiv ℝ (fun y : Fin n → ℝ ↦ UnitAddTorus.mFourier m (toTorus y)) x) :=
      (Complex.reCLM.hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hmf]
    simp [Complex.mul_re]
  have hfderiv_im : ∀ (x : Fin n → ℝ) (j : Fin n),
      fderiv ℝ (fun y : Fin n → ℝ ↦ (UnitAddTorus.mFourier m (toTorus y)).im) x (Pi.single j 1) =
        (2 * Real.pi * (m j : ℝ)) * (UnitAddTorus.mFourier m (toTorus x)).re := fun x j ↦ by
    have hcomp : fderiv ℝ (fun y : Fin n → ℝ ↦ (UnitAddTorus.mFourier m (toTorus y)).im) x =
        Complex.imCLM.comp (fderiv ℝ (fun y : Fin n → ℝ ↦ UnitAddTorus.mFourier m (toTorus y)) x) :=
      (Complex.imCLM.hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, hmf]
    simp [Complex.mul_im]
  have hdet_cast : ∀ (j : Fin n) (x : UnitAddTorus (Fin n))
      (v : Fin (n - k) → TangentSpace (torusModel n) x),
      (basisForm (Fin.cons j σ)).1 x (v ∘ Fin.cast hq) =
        (basisForm (Fin.cons j σ ∘ Fin.cast hq.symm)).1 x v := fun j x v ↦ by
    rw [basisForm_apply, basisForm_apply]
    have heq := Matrix.det_reindex_self (finCongr hq)
      (Matrix.of fun r s : Fin (n - (k + 1) + 1) ↦
        (v ∘ Fin.cast hq) s ((Fin.cons j σ : Fin (n - (k + 1) + 1) → Fin n) r))
    rw [← heq]; congr 1
  have hd_re : LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq
      (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) (fourierReForm σ m)) =
      ∑ j : Fin n, (-(2 * Real.pi * (m j : ℝ))) •
        fourierImForm (Fin.cons j σ ∘ Fin.cast hq.symm) m := by
    refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    change (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq _).1 (toTorus x) v = _
    rw [TauCeti.SmoothForm.cast_apply, fourierReForm, mextDerivₗ_smulForm_basisForm_apply,
      sum_torusForm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = (-(2 * Real.pi * (m j : ℝ))) * (fourierImForm _ m).1 (toTorus x) v
    rw [hfderiv_re, fourierImForm_apply, hdet_cast]; ring
  have hd_im : LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq
      (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) (fourierImForm σ m)) =
      ∑ j : Fin n, (2 * Real.pi * (m j : ℝ)) •
        fourierReForm (Fin.cons j σ ∘ Fin.cast hq.symm) m := by
    refine TauCeti.SmoothBundleForm.ext fun z v ↦ ?_
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    change (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hq _).1 (toTorus x) v = _
    rw [TauCeti.SmoothForm.cast_apply, fourierImForm, mextDerivₗ_smulForm_basisForm_apply,
      sum_torusForm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = (2 * Real.pi * (m j : ℝ)) * (fourierReForm _ m).1 (toTorus x) v
    rw [hfderiv_im, fourierReForm_apply, hdet_cast]; ring
  rw [fourierCoeff_def, extDeriv_apply hk, extDeriv_apply hk, hd_re, hd_im, map_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul, fourierCoeff_def]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf; rw [Complex.I_sq]; ring

/-! ### Part 3: Left-exactness of the trace-fixed complex -/

private theorem basisForm_eq_zero_of_not_injective {n q : ℕ} {σ : Fin q → Fin n}
    (h : ¬ Function.Injective σ) : basisForm σ = 0 := by
  have ⟨a, b, heq, hne⟩ : ∃ a b, σ a = σ b ∧ a ≠ b := by
    by_contra h1; push Not at h1; exact h fun a b hab ↦ h1 a b hab
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  rw [basisForm_apply]
  exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [heq])

private theorem fourierCoeff_eq_zero_of_not_injective {n k : ℕ} (c : TorusCurrent n k)
    {σ : Fin (n - k) → Fin n} (h : ¬ Function.Injective σ) (m : Fin n → ℤ) :
    fourierCoeff c σ m = 0 := by
  have hb := basisForm_eq_zero_of_not_injective h
  have hre : fourierReForm σ m = 0 :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by rw [fourierReForm_apply, hb]; simp
  have him : fourierImForm σ m = 0 :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by rw [fourierImForm_apply, hb]; simp
  rw [fourierCoeff_def, hre, him]; simp

private theorem basisForm_comp_perm {n q : ℕ} (σ : Fin q → Fin n) (π : Equiv.Perm (Fin q)) :
    basisForm (σ ∘ π) = (Equiv.Perm.sign π : ℝ) • basisForm σ := by
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  change (basisForm (σ ∘ π)).1 x v = (Equiv.Perm.sign π : ℝ) * (basisForm σ).1 x v
  rw [basisForm_apply, basisForm_apply]
  have hM : (Matrix.of fun i j : Fin q ↦ v j ((σ ∘ π) i)) =
      (Matrix.of fun i j : Fin q ↦ v j (σ i)).submatrix π id := by ext i j; rfl
  rw [hM, Matrix.det_permute]

private theorem fourierCoeff_comp_perm {n k : ℕ} (c : TorusCurrent n k)
    (σ : Fin (n - k) → Fin n) (π : Equiv.Perm (Fin (n - k))) (m : Fin n → ℤ) :
    fourierCoeff c (σ ∘ π) m = (Equiv.Perm.sign π : ℂ) * fourierCoeff c σ m := by
  have hre : fourierReForm (σ ∘ π) m = (Equiv.Perm.sign π : ℝ) • fourierReForm σ m :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by
      change (fourierReForm (σ ∘ π) m).1 x v = (Equiv.Perm.sign π : ℝ) * (fourierReForm σ m).1 x v
      rw [fourierReForm_apply, fourierReForm_apply, basisForm_comp_perm]
      change _ * ((Equiv.Perm.sign π : ℝ) * (basisForm σ).1 x v) = _; ring
  have him : fourierImForm (σ ∘ π) m = (Equiv.Perm.sign π : ℝ) • fourierImForm σ m :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by
      change (fourierImForm (σ ∘ π) m).1 x v = (Equiv.Perm.sign π : ℝ) * (fourierImForm σ m).1 x v
      rw [fourierImForm_apply, fourierImForm_apply, basisForm_comp_perm]
      change _ * ((Equiv.Perm.sign π : ℝ) * (basisForm σ).1 x v) = _; ring
  rw [fourierCoeff_def, fourierCoeff_def, hre, him, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- The degree-`0` exterior derivative is injective on trace-fixed `0`-currents on
`UnitAddTorus (Fin n)` for `1 ≤ n`. -/
theorem extDeriv_zero_injective_on_traceFixed {n : ℕ} (hn : 1 ≤ n) {c : TorusCurrent n 0}
    (hc : c ∈ traceFixed n 0) (hd : extDeriv n 0 c = 0) :
    c = 0 := by
  refine eq_zero_of_fourierCoeff_eq_zero fun σ m ↦ ?_
  by_cases hm : m = 0
  · subst hm; exact fourierCoeff_zero_of_mem_traceFixed (by omega) hc σ
  by_cases hσ : Function.Injective σ
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, m j₀ ≠ 0 := by
      by_contra h1; push Not at h1; exact hm (funext h1)
    have hsurj : Function.Surjective σ := Finite.surjective_of_injective hσ
    obtain ⟨i₀, hi₀⟩ := hsurj j₀
    have hq : n - (0 + 1) + 1 = n - 0 := by omega
    let i₀' : Fin (n - (0 + 1) + 1) := Fin.cast hq.symm i₀
    let τ : Fin (n - (0 + 1)) → Fin n := i₀'.removeNth (σ ∘ Fin.cast hq)
    have hfd := fourierCoeff_extDeriv (k := 0) (by omega) c τ m
    rw [hd, fourierCoeff_zero, pow_zero, one_mul] at hfd
    have hsum : ∑ j : Fin n, (2 * Real.pi * Complex.I * (m j : ℂ)) *
          fourierCoeff c (Fin.cons j τ ∘ Fin.cast hq.symm) m =
        (2 * Real.pi * Complex.I * (m j₀ : ℂ)) *
          fourierCoeff c (Fin.cons j₀ τ ∘ Fin.cast hq.symm) m := by
      refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (by simp)
      suffices hnot : ¬ Function.Injective (Fin.cons j τ ∘ Fin.cast hq.symm) by
        rw [fourierCoeff_eq_zero_of_not_injective c hnot m, mul_zero]
      obtain ⟨i₁, hi₁⟩ := hsurj j
      have hne1 : Fin.cast hq.symm i₁ ≠ i₀' := fun h ↦
        hj (by rw [← hi₁, ← hi₀, show i₁ = i₀ from (Fin.cast_inj _).1 h])
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne1
      intro hinj
      have heq : (Fin.cons j τ ∘ Fin.cast hq.symm) (Fin.cast hq 0) =
          (Fin.cons j τ ∘ Fin.cast hq.symm) (Fin.cast hq r.succ) := by
        simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.cons_zero,
          Fin.cons_succ, τ, Fin.removeNth, hr, hi₁]
      exact (Fin.succ_ne_zero r) ((Fin.cast_inj hq).1 (hinj heq)).symm
    rw [hsum] at hfd
    have hbij : Function.Bijective (Fin.cons j₀ τ ∘ Fin.cast hq.symm) := by
      refine (Finite.injective_iff_bijective).1 fun a b hab ↦ ?_
      have hval : ∀ x : Fin (n - (0 + 1) + 1),
          (Fin.cons j₀ τ : Fin (n - (0 + 1) + 1) → Fin n) x =
            σ (Fin.cast hq (Fin.cases i₀' i₀'.succAbove x)) := fun x ↦
        Fin.cases (by simp [i₀', hi₀]) (fun r ↦ by simp [τ, Fin.removeNth]) x
      have h1 : (Fin.cons j₀ τ : Fin (n - (0 + 1) + 1) → Fin n) (Fin.cast hq.symm a) =
          (Fin.cons j₀ τ : Fin (n - (0 + 1) + 1) → Fin n) (Fin.cast hq.symm b) := hab
      rw [hval, hval] at h1
      have h2 := (Fin.cast_inj hq).1 (hσ h1)
      have hca : Function.Injective (Fin.cases i₀' i₀'.succAbove :
          Fin (n - (0 + 1) + 1) → Fin (n - (0 + 1) + 1)) := fun u v huv ↦ by
        refine Fin.cases
          (Fin.cases (fun _ ↦ rfl) (fun r h ↦ (Fin.succAbove_ne i₀' r h.symm).elim) v)
          (fun r ↦ Fin.cases (fun h ↦ (Fin.succAbove_ne i₀' r h).elim)
            (fun s h ↦ congrArg Fin.succ (Fin.succAbove_right_injective h)) v) u huv
      exact (Fin.cast_inj hq.symm).1 (hca h2)
    let e₁ : Fin (n - 0) ≃ Fin n := Equiv.ofBijective σ ⟨hσ, hsurj⟩
    let e₂ : Fin (n - 0) ≃ Fin n := Equiv.ofBijective _ hbij
    let π : Equiv.Perm (Fin (n - 0)) := e₂.trans e₁.symm
    have hcomp : Fin.cons j₀ τ ∘ Fin.cast hq.symm = σ ∘ π :=
      funext fun x ↦ (e₁.apply_symm_apply (e₂ x)).symm
    rw [hcomp, fourierCoeff_comp_perm] at hfd
    have hne_coeff : (2 * Real.pi * Complex.I * (m j₀ : ℂ)) * (Equiv.Perm.sign π : ℂ) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero) (Int.cast_ne_zero.2 hj₀)
      · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
    have hfd' : ((2 * Real.pi * Complex.I * (m j₀ : ℂ)) * (Equiv.Perm.sign π : ℂ)) *
        fourierCoeff c σ m = 0 := by linear_combination -hfd
    exact (mul_eq_zero.1 hfd').resolve_left hne_coeff
  · exact fourierCoeff_eq_zero_of_not_injective c hσ m

private theorem norm_fourierCoeff_le {n k N : ℕ} {C : ℝ} (hC : 0 ≤ C) (c : TorusCurrent n k)
    (hc : ∀ (φ : TorusForm n (n - k)) (M : ℝ), FormDerivBound N M φ → |c φ| ≤ C * M)
    (σ : Fin (n - k) → Fin n) (m : Fin n → ℤ) :
    ‖fourierCoeff c σ m‖ ≤
      2 * C * ((n - k).factorial : ℝ) * (1 + 2 * Real.pi * (n : ℝ)) ^ N * (1 + ‖m‖) ^ N := by
  have hmf : TauCeti.UnitAddTorus.DerivBound N ((1 + 2 * Real.pi * (n : ℝ) * ‖m‖) ^ N)
      (UnitAddTorus.mFourier m) := by
    simpa [Fintype.card_fin] using TauCeti.UnitAddTorus.derivBound_mFourier m N
  have h1 : |c (fourierReForm σ m)| ≤
      C * (((n - k).factorial : ℝ) * (1 + 2 * Real.pi * (n : ℝ) * ‖m‖) ^ N) :=
    hc _ _ (formDerivBound_smulForm_basisForm (contMDiff_mFourier_re m)
      (derivBound_re (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m) hmf) σ)
  have h2 : |c (fourierImForm σ m)| ≤
      C * (((n - k).factorial : ℝ) * (1 + 2 * Real.pi * (n : ℝ) * ‖m‖) ^ N) :=
    hc _ _ (formDerivBound_smulForm_basisForm (contMDiff_mFourier_im m)
      (derivBound_im (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions m) hmf) σ)
  have hpow : (1 + 2 * Real.pi * (n : ℝ) * ‖m‖) ^ N ≤
      (1 + 2 * Real.pi * (n : ℝ)) ^ N * (1 + ‖m‖) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (by nlinarith [show (0 : ℝ) ≤ 2 * Real.pi * n by positivity, norm_nonneg m]) N
  calc
    ‖fourierCoeff c σ m‖
      ≤ ‖(c (fourierReForm σ m) : ℂ)‖ + ‖Complex.I * (c (fourierImForm σ m) : ℂ)‖ := by
        rw [fourierCoeff_def]; exact norm_add_le _ _
    _ = |c (fourierReForm σ m)| + |c (fourierImForm σ m)| := by simp [Complex.norm_real]
    _ ≤ 2 * C * ((n - k).factorial : ℝ) * (1 + 2 * Real.pi * (n : ℝ) * ‖m‖) ^ N := by linarith
    _ ≤ 2 * C * ((n - k).factorial : ℝ) * ((1 + 2 * Real.pi * (n : ℝ)) ^ N * (1 + ‖m‖) ^ N) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * C * ((n - k).factorial : ℝ) * (1 + 2 * Real.pi * (n : ℝ)) ^ N * (1 + ‖m‖) ^ N := by
        ring

/-- Left-exactness of the trace-fixed complex at degree `1` on the 2-torus `UnitAddTorus (Fin 2)`:
every closed trace-fixed `1`-current is the exterior derivative of a unique trace-fixed
`0`-current. -/
theorem exists_unique_traceFixed_extDeriv_eq_of_closed_dim2 {c : TorusCurrent 2 1}
    (hc : c ∈ traceFixed 2 1) (hd : extDeriv 2 1 c = 0) :
    ∃! p : TorusCurrent 2 0, p ∈ traceFixed 2 0 ∧ extDeriv 2 0 p = c := by
  let c₀ : (Fin 2 → ℤ) → ℂ := fun m ↦ fourierCoeff c ![0] m
  let c₁ : (Fin 2 → ℤ) → ℂ := fun m ↦ fourierCoeff c ![1] m
  have hpi0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hclosed : ∀ m : Fin 2 → ℤ, (m 0 : ℂ) * c₀ m + (m 1 : ℂ) * c₁ m = 0 := fun m ↦ by
    have h := fourierCoeff_extDeriv (n := 2) (k := 1) (by omega) c Fin.elim0 m
    rw [hd, fourierCoeff_zero, pow_one, neg_one_mul, Fin.sum_univ_two] at h
    have h0 : (Fin.cons (0 : Fin 2) Fin.elim0 ∘ Fin.cast (by omega : 2 - 1 = 2 - (1 + 1) + 1)) =
        ![0] := funext fun i ↦ by fin_cases i; rfl
    have h1 : (Fin.cons (1 : Fin 2) Fin.elim0 ∘ Fin.cast (by omega : 2 - 1 = 2 - (1 + 1) + 1)) =
        ![1] := funext fun i ↦ by fin_cases i; rfl
    rw [h0, h1] at h
    change (0 : ℂ) = -(2 * Real.pi * Complex.I * (m 0 : ℂ) * c₀ m +
      2 * Real.pi * Complex.I * (m 1 : ℂ) * c₁ m) at h
    exact (mul_eq_zero.1 (show (2 * Real.pi * Complex.I) * ((m 0 : ℂ) * c₀ m + (m 1 : ℂ) * c₁ m) =
      0 by linear_combination h)).resolve_left hpi0
  let pCoeff : (Fin 2 → ℤ) → ℂ := fun m ↦
    if m = 0 then 0 else
      ((m 0 : ℂ) * c₁ m - (m 1 : ℂ) * c₀ m) /
        (2 * Real.pi * Complex.I * ((m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2))
  have hden_ne : ∀ {m : Fin 2 → ℤ}, m ≠ 0 → (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 ≠ 0 := fun {m} hm h0 ↦ by
    have hm0 : (m 0 : ℝ) = 0 := by nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ)]
    have hm1 : (m 1 : ℝ) = 0 := by nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ)]
    exact hm (funext fun i ↦ by
      fin_cases i
      · exact_mod_cast hm0
      · exact_mod_cast hm1)
  have hp_conj : ∀ m : Fin 2 → ℤ, pCoeff (-m) = starRingEnd ℂ (pCoeff m) := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [pCoeff]
    have hnm : -m ≠ 0 := neg_ne_zero.2 hm
    simp only [pCoeff, hm, hnm, ↓reduceIte, Pi.neg_apply, Int.cast_neg, c₀, c₁,
      fourierCoeff_neg_freq, map_div₀, map_sub, map_mul, map_add, map_pow, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat, map_intCast]
    have hden0 : (m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne hm
    have hd1 : 2 * Real.pi * Complex.I * ((m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero hpi0 hden0
    have hd2 : 2 * Real.pi * -Complex.I * ((m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2) ≠ 0 := fun h ↦
      hd1 (by linear_combination -h)
    field_simp [hd1, hd2]; ring
  rcases c.exists_bound with ⟨N, C, hC, hc_bd⟩
  let K : ℝ := 4 * C * (1 + 2 * Real.pi * 2) ^ N
  have hK0 : 0 ≤ K := by positivity
  have hp_bd : ∀ m : Fin 2 → ℤ, ‖pCoeff m‖ ≤ K * (1 + ‖m‖) ^ N := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp only [pCoeff, ↓reduceIte, norm_zero]; positivity
    have hnorm0 : ‖c₀ m‖ ≤ 2 * C * (1 + 2 * Real.pi * 2) ^ N * (1 + ‖m‖) ^ N := by
      simpa [c₀] using norm_fourierCoeff_le hC c hc_bd ![0] m
    have hnorm1 : ‖c₁ m‖ ≤ 2 * C * (1 + 2 * Real.pi * 2) ^ N * (1 + ‖m‖) ^ N := by
      simpa [c₁] using norm_fourierCoeff_le hC c hc_bd ![1] m
    have hsum_pos : 0 < (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm (hden_ne hm))
    have habs_sq : ∀ z : ℤ, |(z : ℝ)| ≤ (z : ℝ) ^ 2 := fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
        nlinarith [sq_abs (z : ℝ)]
    have hden_norm : ‖(2 * Real.pi * Complex.I * ((m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2))‖ =
        2 * Real.pi * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) := by
      rw [show ((m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2) = (((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 : ℝ) : ℂ) by
          push_cast; rfl,
        norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hsum_pos.le]
    have hnum_le : ‖(m 0 : ℂ) * c₁ m - (m 1 : ℂ) * c₀ m‖ ≤
        ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) * (‖c₁ m‖ + ‖c₀ m‖) :=
      (norm_sub_le _ _).trans <| by
        simp only [norm_mul, Complex.norm_intCast]
        nlinarith [habs_sq (m 0), habs_sq (m 1), sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ),
          norm_nonneg (c₀ m), norm_nonneg (c₁ m)]
    simp only [pCoeff, hm, ↓reduceIte, norm_div, hden_norm]
    have hle1 : ‖(m 0 : ℂ) * c₁ m - (m 1 : ℂ) * c₀ m‖ /
        (2 * Real.pi * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2)) ≤ ‖c₁ m‖ + ‖c₀ m‖ := by
      rw [div_le_iff₀ (by positivity)]
      have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hmul : (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 ≤
          2 * Real.pi * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) := by nlinarith
      nlinarith [norm_nonneg (c₁ m), norm_nonneg (c₀ m)]
    exact hle1.trans (by linarith)
  have hterm_le : ∀ (φ : TorusForm 2 2) (M : ℝ), FormDerivBound (N + 3) M φ → ∀ m : Fin 2 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (formComponentℂ φ id) m * pCoeff m‖ ≤
        (K * 2 ^ (N + 4) * M) * ((1 + ‖m‖) ^ 3)⁻¹ := fun φ M hM m ↦ by
    have hcd : ContDiff ℝ ((N : ℕ) + (Fintype.card (Fin 2) : ℕ) + 1)
        (fun x : Fin 2 → ℝ ↦ formComponentℂ φ id (toTorus x)) :=
      (TauCeti.UnitAddTorus.mem_smoothFunctions.1
        (formComponentℂ_mem_smoothFunctions φ id)).of_le (by simp)
    have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le_mul_inv hcd
      (by simpa [Fintype.card_fin] using (formDerivBound_iff.1 hM) id) m
    simp only [Fintype.card_fin] at hdec
    rw [norm_mul]
    calc
      ‖UnitAddTorus.mFourierCoeff (formComponentℂ φ id) m‖ * ‖pCoeff m‖
        ≤ ‖UnitAddTorus.mFourierCoeff (formComponentℂ φ id) m‖ * (K * (1 + ‖m‖) ^ N) :=
          mul_le_mul_of_nonneg_left (hp_bd m) (norm_nonneg _)
      _ = K * ((1 + ‖m‖) ^ N * ‖UnitAddTorus.mFourierCoeff (formComponentℂ φ id) m‖) := by ring
      _ ≤ K * (2 ^ (N + 2 + 2) * M * ((1 + ‖m‖) ^ 3)⁻¹) := mul_le_mul_of_nonneg_left hdec hK0
      _ = (K * 2 ^ (N + 4) * M) * ((1 + ‖m‖) ^ 3)⁻¹ := by ring
  have hsum_inv : Summable (fun m : Fin 2 → ℤ ↦ ((1 + ‖m‖) ^ 3)⁻¹) := by
    simpa [Fintype.card_fin] using (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin 2))
  have hsummable : ∀ φ : TorusForm 2 2,
      Summable (fun m : Fin 2 → ℤ ↦
        UnitAddTorus.mFourierCoeff (formComponentℂ φ id) m * pCoeff m) := fun φ ↦ by
    obtain ⟨M, -, hM⟩ := exists_formDerivBound φ (N + 3)
    exact Summable.of_norm_bounded (hsum_inv.mul_left (K * 2 ^ (N + 4) * M)) (hterm_le φ M hM)
  let S : ℝ := ∑' m : Fin 2 → ℤ, ((1 + ‖m‖) ^ 3)⁻¹
  let p : TorusCurrent 2 0 :=
    { toLinearMap :=
        { toFun := fun φ ↦ (∑' m : Fin 2 → ℤ,
            UnitAddTorus.mFourierCoeff (formComponentℂ φ id) m * pCoeff m).re
          map_add' := fun φ₁ φ₂ ↦ by
            have hint : ∀ ψ : TorusForm 2 2, Integrable (formComponentℂ ψ id) := fun ψ ↦
              (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions
                (formComponentℂ_mem_smoothFunctions ψ id)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            simp_rw [formComponentℂ_add, UnitAddTorus.mFourierCoeff_add (hint φ₁) (hint φ₂),
              add_mul]
            rw [Summable.tsum_add (hsummable φ₁) (hsummable φ₂), Complex.add_re]
          map_smul' := fun r φ ↦ by
            simp_rw [formComponentℂ_smul, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul, mul_assoc]
            rw [tsum_mul_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero]; rfl }
      exists_bound := ⟨N + 3, K * 2 ^ (N + 4) * S,
        mul_nonneg (by positivity) (tsum_nonneg fun m ↦ by positivity), fun φ M hM ↦
          (Complex.abs_re_le_norm _).trans <|
            (norm_tsum_le_tsum_norm (hsummable φ).norm).trans <|
              (Summable.tsum_le_tsum (hterm_le φ M hM) (hsummable φ).norm
                (hsum_inv.mul_left _)).trans (by rw [tsum_mul_left]; exact le_of_eq (by ring))⟩ }
  have hp_fc : ∀ l : Fin 2 → ℤ, fourierCoeff p id l = pCoeff l := fun l ↦ by
    have hlin : ∀ (α β : ℂ),
        ∑' m : Fin 2 → ℤ, UnitAddTorus.mFourierCoeff
          (α • ⇑(UnitAddTorus.mFourier l) + β • ⇑(UnitAddTorus.mFourier (-l))) m * pCoeff m =
        α * pCoeff l + β * pCoeff (-l) := fun α β ↦ by
      have hint : ∀ k : Fin 2 → ℤ, Integrable (⇑(UnitAddTorus.mFourier k)) := fun k ↦
        (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [UnitAddTorus.mFourierCoeff_add ((hint l).smul α) ((hint (-l)).smul β),
        UnitAddTorus.mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
        smul_eq_mul, add_mul, mul_assoc]
      rw [Summable.tsum_add (summable_of_ne_finset_zero (s := {l}) fun m hm ↦ by
            simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hm)])
          (summable_of_ne_finset_zero (s := {-l}) fun m hm ↦ by
            simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hm)]),
        tsum_mul_left, tsum_mul_left,
        tsum_eq_single l (fun m hm ↦ by simp [Pi.single_eq_of_ne hm]),
        tsum_eq_single (-l) (fun m hm ↦ by simp [Pi.single_eq_of_ne hm])]
      simp
    have hfc_re : formComponentℂ (fourierReForm id l) id =
        ((2 : ℂ)⁻¹) • ⇑(UnitAddTorus.mFourier l) + ((2 : ℂ)⁻¹) • ⇑(UnitAddTorus.mFourier (-l)) := by
      ext x
      rw [formComponentℂ_apply, fourierReForm, formComponent_smulForm_basisForm_id, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, smul_eq_mul,
        ← mul_add, Complex.add_conj]
      push_cast; ring
    have hfc_im : formComponentℂ (fourierImForm id l) id =
        (-Complex.I / 2) • ⇑(UnitAddTorus.mFourier l) +
        (Complex.I / 2) • ⇑(UnitAddTorus.mFourier (-l)) := by
      ext x
      rw [formComponentℂ_apply, fourierImForm, formComponent_smulForm_basisForm_id, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, smul_eq_mul]
      calc
        (((UnitAddTorus.mFourier l x).im : ℝ) : ℂ)
          = (-Complex.I / 2) * (↑(2 * (UnitAddTorus.mFourier l x).im) * Complex.I) := by
              push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = (-Complex.I / 2) * (UnitAddTorus.mFourier l x -
              (starRingEnd ℂ) (UnitAddTorus.mFourier l x)) := by rw [← Complex.sub_conj]
        _ = _ := by ring
    have hre_val : p (fourierReForm id l) = (pCoeff l).re := by
      change (∑' m, UnitAddTorus.mFourierCoeff (formComponentℂ (fourierReForm id l) id) m *
        pCoeff m).re = _
      rw [hfc_re, hlin, hp_conj, ← mul_add, Complex.add_conj,
        show (2 : ℂ)⁻¹ * ↑(2 * (pCoeff l).re) = ((pCoeff l).re : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have him_val : p (fourierImForm id l) = (pCoeff l).im := by
      change (∑' m, UnitAddTorus.mFourierCoeff (formComponentℂ (fourierImForm id l) id) m *
        pCoeff m).re = _
      rw [hfc_im, hlin, hp_conj]
      have hsimp : -Complex.I / 2 * pCoeff l + Complex.I / 2 * (starRingEnd ℂ) (pCoeff l) =
          ((pCoeff l).im : ℂ) := by
        calc
          _ = (-Complex.I / 2) * (pCoeff l - (starRingEnd ℂ) (pCoeff l)) := by ring
          _ = (-Complex.I / 2) * (↑(2 * (pCoeff l).im) * Complex.I) := by rw [Complex.sub_conj]
          _ = ((pCoeff l).im : ℂ) := by push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hsimp, Complex.ofReal_re]
    rw [fourierCoeff_def, hre_val, him_val, mul_comm Complex.I, Complex.re_add_im]
  have hp_swap : ∀ l : Fin 2 → ℤ, fourierCoeff p ![1, 0] l = -pCoeff l := fun l ↦ by
    have hsw : (![1, 0] : Fin 2 → Fin 2) = id ∘ Equiv.swap (0 : Fin 2) 1 :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hsw, fourierCoeff_comp_perm, hp_fc, Equiv.Perm.sign_swap (by decide)]; simp
  have hp_tf : p ∈ traceFixed 2 0 := by
    rw [mem_traceFixed]
    intro a ha
    refine eq_of_fourierCoeff_eq fun σ m ↦ ?_
    rw [fourierCoeff_scalarPushforward]
    have ha2 : (a : ℂ) ^ 2 * pCoeff (a • m) = pCoeff m := by
      by_cases hm : m = 0
      · subst hm; simp [pCoeff]
      have ham : a • m ≠ 0 := fun h ↦ hm (funext fun i ↦
        (by simpa using congrFun h i : a = 0 ∨ m i = 0).resolve_left (Nat.ne_of_gt ha))
      have hc0 : (a : ℂ) * c₀ (a • m) = c₀ m := by
        simpa [fourierCoeff_scalarPushforward, c₀] using
          congrArg (fun d ↦ fourierCoeff d ![0] m) ((mem_traceFixed.1 hc) a ha)
      have hc1 : (a : ℂ) * c₁ (a • m) = c₁ m := by
        simpa [fourierCoeff_scalarPushforward, c₁] using
          congrArg (fun d ↦ fourierCoeff d ![1] m) ((mem_traceFixed.1 hc) a ha)
      simp only [pCoeff, hm, ham, ↓reduceIte]
      have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt ha)
      have hden0 : (m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne hm
      rw [show ((a • m) 0 : ℂ) = (a : ℂ) * (m 0 : ℂ) by simp [Pi.smul_apply],
        show ((a • m) 1 : ℂ) = (a : ℂ) * (m 1 : ℂ) by simp [Pi.smul_apply],
        show (a : ℂ) * (m 0 : ℂ) * c₁ (a • m) - (a : ℂ) * (m 1 : ℂ) * c₀ (a • m) =
          (m 0 : ℂ) * c₁ m - (m 1 : ℂ) * c₀ m by
          linear_combination (m 0 : ℂ) * hc1 - (m 1 : ℂ) * hc0]
      field_simp [ha0, hden0, hpi0]
    by_cases hσ : Function.Injective σ
    · have hcase : σ = id ∨ σ = ![1, 0] := by
        have h01 : σ 0 ≠ σ 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hσ h)
        match h0 : σ 0, h1 : σ 1 with
        | 0, 0 => exact (h01 (h0.trans h1.symm)).elim
        | 0, 1 => left; funext i; fin_cases i <;> simp [h0, h1]
        | 1, 0 => right; funext i; fin_cases i <;> simp [h0, h1]
        | 1, 1 => exact (h01 (h0.trans h1.symm)).elim
      rcases hcase with rfl | rfl
      · simpa [hp_fc] using ha2
      · simp only [hp_swap]; linear_combination -ha2
    · simp [fourierCoeff_eq_zero_of_not_injective _ hσ]
  have hp_d : extDeriv 2 0 p = c := by
    refine eq_of_fourierCoeff_eq fun σ m ↦ ?_
    rw [fourierCoeff_extDeriv (by omega), pow_zero, one_mul, Fin.sum_univ_two]
    have hcase : σ = ![0] ∨ σ = ![1] := by
      match h0 : σ 0 with
      | 0 => left; funext i; fin_cases i; exact h0
      | 1 => right; funext i; fin_cases i; exact h0
    rcases hcase with rfl | rfl
    · have h00 : ¬ Function.Injective
          (Fin.cons (0 : Fin 2) ![0] ∘ Fin.cast (by omega : 2 - 0 = 2 - (0 + 1) + 1)) := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (h rfl)
      have h10 : (Fin.cons (1 : Fin 2) ![0] ∘ Fin.cast (by omega : 2 - 0 = 2 - (0 + 1) + 1)) =
          ![1, 0] := funext fun i ↦ by fin_cases i <;> rfl
      rw [fourierCoeff_eq_zero_of_not_injective p h00 m, mul_zero, zero_add, h10, hp_swap]
      by_cases hm : m = 0
      · subst hm; simp [fourierCoeff_zero_of_mem_traceFixed (by omega) hc]
      have hden0 : (m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne hm
      change 2 * Real.pi * Complex.I * (m 1 : ℂ) * -pCoeff m = c₀ m
      simp only [pCoeff, hm, ↓reduceIte]; field_simp [hden0, hpi0]
      linear_combination -(m 0 : ℂ) * hclosed m
    · have h11 : ¬ Function.Injective
          (Fin.cons (1 : Fin 2) ![1] ∘ Fin.cast (by omega : 2 - 0 = 2 - (0 + 1) + 1)) := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (h rfl)
      have h01 : (Fin.cons (0 : Fin 2) ![1] ∘ Fin.cast (by omega : 2 - 0 = 2 - (0 + 1) + 1)) =
          id := funext fun i ↦ by fin_cases i <;> rfl
      rw [fourierCoeff_eq_zero_of_not_injective p h11 m, mul_zero, add_zero, h01, hp_fc]
      by_cases hm : m = 0
      · subst hm; simp [fourierCoeff_zero_of_mem_traceFixed (by omega) hc]
      have hden0 : (m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_ne hm
      change 2 * Real.pi * Complex.I * (m 0 : ℂ) * pCoeff m = c₁ m
      simp only [pCoeff, hm, ↓reduceIte]; field_simp [hden0, hpi0]
      linear_combination -(m 1 : ℂ) * hclosed m
  exact ⟨p, ⟨hp_tf, hp_d⟩, fun q ⟨hq_tf, hq_d⟩ ↦
    sub_eq_zero.1 <| extDeriv_zero_injective_on_traceFixed (by omega)
      ((traceFixed 2 0).sub_mem hq_tf hp_tf) (by rw [map_sub, hq_d, hp_d, sub_self])⟩

end TorusCurrent

end MeasureTheory

end
