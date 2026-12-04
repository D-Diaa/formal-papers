/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.FlatDiffQuot
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Half-Space and Flat-Box Quantitative `H² × H¹` Regularity for Flattened Stokes

Building on the tangential difference-quotient estimates in `HalfSpaceDiffQuot`, this module
completes the normal algebraic elimination and flat-box `H² × H¹` regularity theorem for the
flattened inhomogeneous Stokes system:

1. **Normal momentum combination `Z_j = α ∂₂ uH_j + s_j pH`**:
   Testing the weak momentum equation with smooth compactly supported test functions yields
   `∂₂ Z_j ∈ L²(upperHalfSpace3)` from the already-established tangential derivatives.
2. **Exact algebraic normal elimination**:
   Using `α = 1 + g₀² + g₁² ≥ 1` and the divergence constraint,
   `-g₀ Z₀ - g₁ Z₁ + Z₂ = α (hH - ∂₀ uH₀ - ∂₁ uH₁ - pH)`, yielding `∂₂ pH ∈ L²(H)` and
   `∂₂² uH_j ∈ L²(H)` without inverting any singular matrix.
3. **Global half-space and flat-box `H² × H¹` regularity**:
   Assembling all second derivatives via `exists_wkp2_norm_le_of_forall_hasWeakLineDerivOn` and
   combining with `FlatStokesCutoff.exists_flattened_stokes_cutoff_halfSpace` proves
   `exists_flattened_stokes_h2_flatBox`, independent of `‖p‖_{L²}`.
-/

public section

noncomputable section

open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology
open Filter MeasureTheory Set TopologicalSpace Metric

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior

/-! ## Section 1: Exact Algebraic Normal Elimination on `upperHalfSpace3` -/

section HalfSpaceNormalElimination

private lemma fderiv_apply_basis_two_eq_zero_of_const_add {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ 1 φ)
    (hinv : ∀ (x : Euclid3) (t : ℝ), φ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2) = φ x)
    (x : Euclid3) :
    fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ φ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2))
      (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ 2)) 0 := by
    have hd : HasFDerivAt φ (fderiv ℝ φ x)
        (x + (0 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
      simpa [zero_smul, add_zero] using (hφ.differentiable one_ne_zero x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2)
        (EuclideanSpace.basisFun (Fin 3) ℝ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)).const_add x
    exact hd.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ ↦ φ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2)) 0 0 := by
    simpa only [hinv x] using hasDerivAt_const (0 : ℝ) (φ x)
  exact h1.unique h2

private lemma hasWeakLineDerivOn_mul_of_deriv_two_zero
    {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinv : ∀ (x : Euclid3) (t : ℝ), φ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2) = φ x)
    {B : ℝ} (hB : 0 ≤ B) (hφB : ∀ x, |φ x| ≤ B)
    {u : Euclid3 → ℝ} {u' : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hu : HasWeakLineDerivOn volume upperHalfSpace3 u u' (EuclideanSpace.basisFun (Fin 3) ℝ 2)) :
    HasWeakLineDerivOn volume upperHalfSpace3 (fun x ↦ φ x * u x)
      (mulBoundedLpL (Ω := upperHalfSpace3) φ hφ.continuous hB (fun x _ ↦ hφB x) u')
      (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  have h1 := hu.contDiffOn_smul_of_ne_zero hφ.contDiffOn one_ne_zero
  refine h1.congr_ae_deriv ?_
  filter_upwards [mulBoundedLpL_apply_ae (Ω := upperHalfSpace3) hφ.continuous hB
    (fun x _ ↦ hφB x) u'] with x hx
  rw [hx, fderiv_apply_basis_two_eq_zero_of_const_add hφ hinv x, smul_eq_mul, zero_smul, add_zero]

private lemma hasWeakLineDerivOn_mul_flatSlope {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (k : Fin 2) (i : Fin 3)
    {u u' : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hu : HasWeakLineDerivOn volume upperHalfSpace3 u u' (EuclideanSpace.basisFun (Fin 3) ℝ i)) :
    ∃ G : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖G‖ ≤ M * (‖u'‖ + ‖u‖) ∧
      HasWeakLineDerivOn volume upperHalfSpace3
        (fun x ↦ flatSlope ψ k x * (u : Euclid3 → ℝ) x) G
        (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hg1 : ContDiff ℝ 1 (flatSlope ψ k) :=
    (hψ.contDiff_flatSlope (by norm_num) k).of_le (by norm_num)
  let d_gk : Euclid3 → ℝ := fun x ↦ fderiv ℝ (flatSlope ψ k) x (b i)
  have hd_cont : Continuous d_gk :=
    (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd_bound : ∀ x, |d_gk x| ≤ M := fun x ↦ by
    have h1 : d_gk x = ⟪∇ (flatSlope ψ k) x, b i⟫_ℝ :=
      (inner_gradient_left (𝕜 := ℝ) (f := flatSlope ψ k) (x := x) (y := b i)).symm
    rw [h1]
    have h2 := abs_real_inner_le_norm (∇ (flatSlope ψ k) x) (b i)
    rw [b.orthonormal.1 i, mul_one] at h2
    exact h2.trans (hψ.norm_gradient_flatSlope_le (by norm_num) k x)
  let G1 := mulBoundedLpL (Ω := upperHalfSpace3) (flatSlope ψ k) hg1.continuous
    hψ.pos.le (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) k x) u'
  let G2 := mulBoundedLpL (Ω := upperHalfSpace3) d_gk hd_cont hψ.pos.le (fun x _ ↦ hd_bound x) u
  refine ⟨G1 + G2, ?_, ?_⟩
  · calc ‖G1 + G2‖ ≤ ‖G1‖ + ‖G2‖ := norm_add_le _ _
      _ ≤ M * ‖u'‖ + M * ‖u‖ := add_le_add
          (norm_mulBoundedLpL_apply_le (Ω := upperHalfSpace3) hg1.continuous hψ.pos.le
            (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) k x) u')
          (norm_mulBoundedLpL_apply_le (Ω := upperHalfSpace3) hd_cont hψ.pos.le
            (fun x _ ↦ hd_bound x) u)
      _ = M * (‖u'‖ + ‖u‖) := by ring
  · have h1 := hu.contDiffOn_smul_of_ne_zero hg1.contDiffOn one_ne_zero
    refine h1.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_add G1 G2,
      mulBoundedLpL_apply_ae (Ω := upperHalfSpace3) hg1.continuous hψ.pos.le
        (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) k x) u',
      mulBoundedLpL_apply_ae (Ω := upperHalfSpace3) hd_cont hψ.pos.le
        (fun x _ ↦ hd_bound x) u] with x ha hG1 hG2
    rw [ha, Pi.add_apply, hG1, hG2, smul_eq_mul, smul_eq_mul]

/-- The diagonal normal weight `α(x) = 1 + g₀(x)² + g₁(x)² ≥ 1` of `flatPrincipal ψ`. -/
private def flatAlpha (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) : ℝ :=
  1 + flatSlope ψ 0 x ^ 2 + flatSlope ψ 1 x ^ 2

private lemma one_le_flatAlpha (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    1 ≤ flatAlpha ψ x := by
  dsimp only [flatAlpha]; nlinarith [sq_nonneg (flatSlope ψ 0 x), sq_nonneg (flatSlope ψ 1 x)]

private lemma contDiff_flatAlpha_inv {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) :
    ContDiff ℝ 1 (fun x ↦ (flatAlpha ψ x)⁻¹) := by
  have h0 : ContDiff ℝ 1 (flatSlope ψ 0) :=
    (hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num)
  have h1 : ContDiff ℝ 1 (flatSlope ψ 1) :=
    (hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num)
  exact ((contDiff_const.add (h0.pow 2)).add (h1.pow 2)).inv fun x ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_flatAlpha ψ x))

private lemma flatAlpha_inv_add_basis_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Euclid3) (t : ℝ) :
    (flatAlpha ψ (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2))⁻¹ = (flatAlpha ψ x)⁻¹ := by
  have he2 : EuclideanSpace.basisFun (Fin 3) ℝ 2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ 2
  rw [he2]
  simp only [flatAlpha, flatSlope_add_single_two]

private lemma abs_flatAlpha_inv_le_one (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    |(flatAlpha ψ x)⁻¹| ≤ 1 := by
  have h1 := one_le_flatAlpha ψ x
  rw [abs_of_pos (inv_pos.2 (lt_of_lt_of_le zero_lt_one h1))]
  exact inv_le_one_of_one_le₀ h1

/-- The normal pressure coefficient `s j x`: `g₀`, `g₁`, or `-1`. -/
private def flatPressCoeff (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 3) (x : Euclid3) : ℝ :=
  match j with
  | ⟨0, _⟩ => flatSlope ψ 0 x
  | ⟨1, _⟩ => flatSlope ψ 1 x
  | ⟨2, _⟩ => -1

private lemma contDiff_flatPressCoeff {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) : ContDiff ℝ 1 (flatPressCoeff ψ j) := by
  fin_cases j
  · exact (hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num)
  · exact (hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num)
  · exact contDiff_const

private lemma flatPressCoeff_add_basis_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (j : Fin 3) (x : Euclid3) (t : ℝ) :
    flatPressCoeff ψ j (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2) = flatPressCoeff ψ j x := by
  have he2 : EuclideanSpace.basisFun (Fin 3) ℝ 2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin 3) ℝ 2
  rw [he2]
  fin_cases j
  · exact flatSlope_add_single_two ψ 0 x t
  · exact flatSlope_add_single_two ψ 1 x t
  · rfl

private lemma abs_flatPressCoeff_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (x : Euclid3) :
    |flatPressCoeff ψ j x| ≤ 1 + M := by
  fin_cases j <;> dsimp only [flatPressCoeff]
  · linarith [hψ.abs_flatSlope_le (by norm_num) 0 x]
  · linarith [hψ.abs_flatSlope_le (by norm_num) 1 x]
  · simp; linarith [hψ.pos]

/-- Algebraic expansion of the weak flattened Stokes momentum integrand for a test function `φ`. -/
private lemma flattened_momentum_integrand_eq {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (x : Euclid3) (gφ gu : Euclid3) (px : ℝ) :
    matrixBilinearForm (flatPrincipal ψ x) gφ gu -
      px * (⟪gφ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
        flatSlope3 ψ j x * ⟪gφ, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ) =
    gφ 0 * (gu 0 - flatSlope ψ 0 x * gu 2 - (if j = 0 then px else 0)) +
    gφ 1 * (gu 1 - flatSlope ψ 1 x * gu 2 - (if j = 1 then px else 0)) +
    gφ 2 * (-flatSlope ψ 0 x * gu 0 - flatSlope ψ 1 x * gu 1 +
      flatAlpha ψ x * gu 2 + flatPressCoeff ψ j x * px) := by
  have hψd : Differentiable ℝ ψ := hψ.contDiff.differentiable (by simp)
  have hB : matrixBilinearForm (flatPrincipal ψ x) gφ gu =
      ∑ r : Fin 3, ∑ c : Fin 3, gφ r * (flatPrincipal ψ x r c * gu c) := by
    simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hB]
  simp only [Fin.sum_univ_three, flatPrincipal_entry_00 hψd, flatPrincipal_entry_01 hψd,
    flatPrincipal_entry_02 hψd, flatPrincipal_entry_10 hψd, flatPrincipal_entry_11 hψd,
    flatPrincipal_entry_12 hψd, flatPrincipal_entry_20 hψd, flatPrincipal_entry_21 hψd,
    flatPrincipal_entry_22 hψd, EuclideanSpace.inner_single_right, one_mul]
  fin_cases j
  · simp [flatAlpha, flatPressCoeff, flatSlope3_zero]; ring
  · simp [flatAlpha, flatPressCoeff, flatSlope3_one]; ring
  · simp [flatAlpha, flatPressCoeff, flatSlope3_two]; ring

/-- Extract the weak `∂₂`-derivative of `Z_j = α ∂₂ uH_j + s_j pH` from the momentum equation and
already-established tangential derivatives. -/
private lemma exists_normal_deriv_Z {M C_t C_p : ℝ} (hC_p : 0 ≤ C_p)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2} {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH uH pH)
    (htan_u : ∀ (j : Fin 3) (k : Fin 2) (m : Fin 3),
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_t ∧
        HasWeakLineDerivOn volume upperHalfSpace3
          (fun x ↦ ⟪W1p.gradient (uH j) x, EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ) g
          (tangentialUnit k))
    (htan_p : ∀ k : Fin 2,
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_p ∧ HasWeakLineDerivOn volume upperHalfSpace3 pH g (tangentialUnit k))
    (j : Fin 3) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    ∃ DZ : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖DZ‖ ≤ ‖fH j‖ + (2 + 4 * M) * C_t + C_p + 2 * M * ‖W1p.gradient (uH j)‖ ∧
      HasWeakLineDerivOn volume upperHalfSpace3
        (fun x ↦ flatAlpha ψ x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ +
          flatPressCoeff ψ j x * (pH : Euclid3 → ℝ) x)
        DZ (b 2) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H : Opens Euclid3 := upperHalfSpace3
  have hMpos : 0 < M := hψ.pos
  have hmomH := ((isWeakFlattenedStokesOn_iff hψ).1 hsH).2
  have hu_ae : ∀ (m : Fin 3),
      (w1pPartialDerivL (Ω := H) m (uH j) : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
        fun x ↦ ⟪W1p.gradient (uH j) x, b m⟫_ℝ := fun m ↦ by
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := H) m (uH j)] with x hx
    rw [hx, EuclideanSpace.basisFun_apply (Fin 3) ℝ m]
  obtain ⟨u00, hu00_n, hu00_w⟩ := htan_u j 0 0
  obtain ⟨u02, hu02_n, hu02_w⟩ := htan_u j 0 2
  obtain ⟨u11, hu11_n, hu11_w⟩ := htan_u j 1 1
  obtain ⟨u12, hu12_n, hu12_w⟩ := htan_u j 1 2
  obtain ⟨p0, hp0_n, hp0_w⟩ := htan_p 0
  obtain ⟨p1, hp1_n, hp1_w⟩ := htan_p 1
  rw [tangentialUnit_zero] at hu00_w hu02_w hp0_w
  rw [tangentialUnit_one] at hu11_w hu12_w hp1_w
  have hu02_lp : HasWeakLineDerivOn volume upperHalfSpace3
      (w1pPartialDerivL (Ω := H) 2 (uH j)) u02 (b 0) :=
    hu02_w.congr_ae (hu_ae 2).symm
  have hu12_lp : HasWeakLineDerivOn volume upperHalfSpace3
      (w1pPartialDerivL (Ω := H) 2 (uH j)) u12 (b 1) :=
    hu12_w.congr_ae (hu_ae 2).symm
  obtain ⟨G02, hG02_n, hG02_w⟩ := hasWeakLineDerivOn_mul_flatSlope hψ 0 0 hu02_lp
  obtain ⟨G12, hG12_n, hG12_w⟩ := hasWeakLineDerivOn_mul_flatSlope hψ 1 1 hu12_lp
  let T0 : Euclid3 → ℝ := fun x ↦
    ⟪W1p.gradient (uH j) x, b 0⟫_ℝ - flatSlope ψ 0 x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ -
      if j = 0 then (pH : Euclid3 → ℝ) x else 0
  let T1 : Euclid3 → ℝ := fun x ↦
    ⟪W1p.gradient (uH j) x, b 1⟫_ℝ - flatSlope ψ 1 x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ -
      if j = 1 then (pH : Euclid3 → ℝ) x else 0
  let DT0 : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) :=
    u00 - G02 - if j = 0 then p0 else 0
  let DT1 : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) :=
    u11 - G12 - if j = 1 then p1 else 0
  have hDT0_w : HasWeakLineDerivOn volume H T0 DT0 (b 0) := by
    have h1 : HasWeakLineDerivOn volume H
        (fun x ↦ flatSlope ψ 0 x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ) G02 (b 0) :=
      hG02_w.congr_ae ((hu_ae 2).mono fun x hx ↦ by dsimp only; rw [hx])
    have hp_if : HasWeakLineDerivOn volume H
        (fun x ↦ if j = 0 then (pH : Euclid3 → ℝ) x else 0)
        (if j = 0 then p0 else 0 : Lp ℝ 2 (volume.restrict (H : Set Euclid3))) (b 0) := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]; exact hp0_w
      · simp only [hj, ↓reduceIte]
        exact (hasWeakLineDerivOn_const (0 : ℝ)).congr_ae_deriv
          (Lp.coeFn_zero ℝ 2 (volume.restrict (H : Set Euclid3))).symm
    have hsub := (hu00_w.sub h1).sub hp_if
    refine hsub.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_sub (u00 - G02) (if j = 0 then p0 else 0),
      Lp.coeFn_sub u00 G02] with x h1 h2
    simp only [DT0, Pi.sub_apply] at h1 h2 ⊢
    rw [h1, h2]
  have hDT1_w : HasWeakLineDerivOn volume H T1 DT1 (b 1) := by
    have h1 : HasWeakLineDerivOn volume H
        (fun x ↦ flatSlope ψ 1 x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ) G12 (b 1) :=
      hG12_w.congr_ae ((hu_ae 2).mono fun x hx ↦ by dsimp only; rw [hx])
    have hp_if : HasWeakLineDerivOn volume H
        (fun x ↦ if j = 1 then (pH : Euclid3 → ℝ) x else 0)
        (if j = 1 then p1 else 0 : Lp ℝ 2 (volume.restrict (H : Set Euclid3))) (b 1) := by
      by_cases hj : j = 1
      · simp only [hj, ↓reduceIte]; exact hp1_w
      · simp only [hj, ↓reduceIte]
        exact (hasWeakLineDerivOn_const (0 : ℝ)).congr_ae_deriv
          (Lp.coeFn_zero ℝ 2 (volume.restrict (H : Set Euclid3))).symm
    have hsub := (hu11_w.sub h1).sub hp_if
    refine hsub.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_sub (u11 - G12) (if j = 1 then p1 else 0),
      Lp.coeFn_sub u11 G12] with x h1 h2
    simp only [DT1, Pi.sub_apply] at h1 h2 ⊢
    rw [h1, h2]
  let W_fn : Euclid3 → ℝ := fun x ↦
    -flatSlope ψ 0 x * ⟪W1p.gradient (uH j) x, b 0⟫_ℝ -
    flatSlope ψ 1 x * ⟪W1p.gradient (uH j) x, b 1⟫_ℝ +
    flatAlpha ψ x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ +
    flatPressCoeff ψ j x * (pH : Euclid3 → ℝ) x
  let G_W : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) := -(fH j + DT0 + DT1)
  have hW_loc : LocallyIntegrableOn W_fn (H : Set Euclid3) volume := by
    have hΩ : IsLocallyClosed (H : Set Euclid3) := H.isOpen.isLocallyClosed
    have hgi : ∀ m : Fin 3, LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient (uH j) x, b m⟫_ℝ)
        (H : Set Euclid3) volume := fun m ↦ by
      simpa using ((W1p.hasWeakFDerivOn (uH j)).hasWeakLineDerivOn (b m)).locallyIntegrableOn_deriv
    have hga : ContinuousOn (flatAlpha ψ) (H : Set Euclid3) :=
      ((contDiff_const.add ((hψ.contDiff_flatSlope (by norm_num) 0).pow 2)).add
        ((hψ.contDiff_flatSlope (by norm_num) 1).pow 2)).continuous.continuousOn
    have hgs0 : ContinuousOn (fun x ↦ -flatSlope ψ 0 x) (H : Set Euclid3) :=
      (hψ.contDiff_flatSlope (by norm_num) 0).continuous.neg.continuousOn
    have hgs1 : ContinuousOn (flatSlope ψ 1) (H : Set Euclid3) :=
      (hψ.contDiff_flatSlope (by norm_num) 1).continuous.continuousOn
    have hgp : ContinuousOn (flatPressCoeff ψ j) (H : Set Euclid3) :=
      (contDiff_flatPressCoeff hψ j).continuous.continuousOn
    have h1 := (hgi 0).continuousOn_smul hΩ hgs0
    have h2 := (hgi 1).continuousOn_smul hΩ hgs1
    have h3 := (hgi 2).continuousOn_smul hΩ hga
    have h4 := (Lp.locallyIntegrableOn pH one_le_two).continuousOn_smul hΩ hgp
    have heq : ((((fun x ↦ -flatSlope ψ 0 x • ⟪W1p.gradient (uH j) x, b 0⟫_ℝ) -
          (fun x ↦ flatSlope ψ 1 x • ⟪W1p.gradient (uH j) x, b 1⟫_ℝ)) +
          (fun x ↦ flatAlpha ψ x • ⟪W1p.gradient (uH j) x, b 2⟫_ℝ)) +
          (fun x ↦ flatPressCoeff ψ j x • (pH : Euclid3 → ℝ) x)) = W_fn :=
      funext fun x ↦ by simp only [W_fn, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    exact heq ▸ ((h1.sub h2).add h3).add h4
  have hW_weak : HasWeakLineDerivOn volume H W_fn G_W (b 2) := by
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hW_loc, Lp.locallyIntegrableOn G_W one_le_two, fun φ ↦ ?_⟩
    have hφd : Differentiable ℝ (φ : Euclid3 → ℝ) := φ.contDiff.differentiable (by simp)
    have hmom := hmomH j
      ⟨W1p.ofTestFunctionₗ volume H 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hI0 := integrable_lineDeriv_smul_of_locallyIntegrableOn hDT0_w.locallyIntegrableOn φ (b 0)
    have hI1 := integrable_lineDeriv_smul_of_locallyIntegrableOn hDT1_w.locallyIntegrableOn φ (b 1)
    have hI2 := integrable_lineDeriv_smul_of_locallyIntegrableOn hW_loc φ (b 2)
    have hLhs : energyFormH1 (flatPrincipal ψ) 0 0 (uH j) (W1p.ofTestFunctionₗ volume H 2 φ) -
        ⟪pH, flatDerivL hψ H j (W1p.ofTestFunctionₗ volume H 2 φ)⟫_ℝ =
        (∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 0) • T0 x) +
        (∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 1) • T1 x) +
        (∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 2) • W_fn x) := by
      rw [energyFormH1_zero_zero_eq_setIntegral, inner_lp_eq_setIntegral_real]
      have hint1 : Integrable (fun x ↦ matrixBilinearForm (flatPrincipal ψ x)
            (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x) (W1p.gradient (uH j) x))
          (volume.restrict (H : Set Euclid3)) := by
        have hdom : Integrable (fun x ↦ (1 + M) ^ 5 *
              ‖W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x‖ * ‖W1p.gradient (uH j) x‖)
            (volume.restrict (H : Set Euclid3)) :=
          ((Lp.memLp (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ))).norm.const_mul
            ((1 + M) ^ 5)).integrable_mul (Lp.memLp (W1p.gradient (uH j))).norm
        refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
        · exact aestronglyMeasurable_matrixBilinearForm_apply
            (hψ.lipschitzWith_matrixBilinearForm_flatPrincipal
              (by norm_num)).continuous.aestronglyMeasurable
            (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        · calc ‖matrixBilinearForm (flatPrincipal ψ x)
                (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x) (W1p.gradient (uH j) x)‖
              ≤ ‖matrixBilinearForm (flatPrincipal ψ x)
                  (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x)‖ *
                  ‖W1p.gradient (uH j) x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖matrixBilinearForm (flatPrincipal ψ x)‖ *
                  ‖W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x‖) *
                  ‖W1p.gradient (uH j) x‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ (1 + M) ^ 5 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x‖ *
                  ‖W1p.gradient (uH j) x‖ := by
                gcongr; exact hψ.norm_matrixBilinearForm_flatPrincipal_le (by norm_num) x
      have hint2 : Integrable (fun x ↦ (pH : Euclid3 → ℝ) x *
            (flatDerivL hψ H j (W1p.ofTestFunctionₗ volume H 2 φ) : Euclid3 → ℝ) x)
          (volume.restrict (H : Set Euclid3)) :=
        (Lp.memLp pH).integrable_mul (Lp.memLp _)
      rw [← integral_sub hint1 hint2]
      have hcongr : ∫ x in (H : Set Euclid3),
            (matrixBilinearForm (flatPrincipal ψ x)
              (W1p.gradient (W1p.ofTestFunctionₗ volume H 2 φ) x) (W1p.gradient (uH j) x) -
            (pH : Euclid3 → ℝ) x *
              (flatDerivL hψ H j (W1p.ofTestFunctionₗ volume H 2 φ) : Euclid3 → ℝ) x) =
          ∫ x in (H : Set Euclid3),
            (lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 0) • T0 x +
              lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 1) • T1 x +
              lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 2) • W_fn x) := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
          flatDerivL_apply_ae hψ j (W1p.ofTestFunctionₗ volume H 2 φ)] with x hgf hflat
        rw [hflat, W1p.gradient_ofTestFunctionₗ, hgf]
        have hlin : ∀ m : Fin 3, lineDeriv ℝ (φ : Euclid3 → ℝ) x (b m) =
            (∇ (φ : Euclid3 → ℝ) x) m := fun m ↦ by
          rw [(hφd x).lineDeriv_eq_fderiv, ← inner_gradient_left,
            EuclideanSpace.basisFun_apply (Fin 3) ℝ m, EuclideanSpace.inner_single_right,
            conj_trivial, one_mul]
        have hgu : ∀ m : Fin 3, ⟪W1p.gradient (uH j) x, b m⟫_ℝ = (W1p.gradient (uH j) x) m :=
          fun m ↦ by
            rw [EuclideanSpace.basisFun_apply (Fin 3) ℝ m, EuclideanSpace.inner_single_right,
              conj_trivial, one_mul]
        simpa only [T0, T1, W_fn, smul_eq_mul, hlin, hgu] using
          flattened_momentum_integrand_eq hψ j x (∇ (φ : Euclid3 → ℝ) x)
            (W1p.gradient (uH j) x) ((pH : Euclid3 → ℝ) x)
      have hI01 : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 0) • T0 x +
            lineDeriv ℝ (φ : Euclid3 → ℝ) x (b 1) • T1 x) (H : Set Euclid3) volume :=
        hI0.integrableOn.add hI1.integrableOn
      rw [hcongr, integral_add hI01 hI2.integrableOn,
        integral_add hI0.integrableOn hI1.integrableOn,
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b 0),
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b 1),
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b 2)]
    have hRhs : ⟪fH j, W1p.value (W1p.ofTestFunctionₗ volume H 2 φ)⟫_ℝ =
        ∫ x, (φ : Euclid3 → ℝ) x • (fH j : Euclid3 → ℝ) x := by
      rw [inner_lp_eq_setIntegral_real]
      have h1 : ∫ x in (H : Set Euclid3), (fH j : Euclid3 → ℝ) x *
            W1p.value (W1p.ofTestFunctionₗ volume H 2 φ) x =
          ∫ x in (H : Set Euclid3), (φ : Euclid3 → ℝ) x • (fH j : Euclid3 → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.value_ofTestFunctionₗ, hx, smul_eq_mul, mul_comm]
      rw [h1]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxH ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ hxH (φ.tsupport_subset hx)), zero_smul]
    have hGw_int : ∫ x, (φ : Euclid3 → ℝ) x • (G_W : Euclid3 → ℝ) x =
        -((∫ x, (φ : Euclid3 → ℝ) x • (fH j : Euclid3 → ℝ) x) +
          (∫ x, (φ : Euclid3 → ℝ) x • (DT0 : Euclid3 → ℝ) x) +
          (∫ x, (φ : Euclid3 → ℝ) x • (DT1 : Euclid3 → ℝ) x)) := by
      have hIf := φ.integrable_smul (Lp.locallyIntegrableOn (fH j) one_le_two)
      have hId0 := φ.integrable_smul (Lp.locallyIntegrableOn DT0 one_le_two)
      have hId1 := φ.integrable_smul (Lp.locallyIntegrableOn DT1 one_le_two)
      have hae : (fun x ↦ (φ : Euclid3 → ℝ) x • (G_W : Euclid3 → ℝ) x) =ᵐ[volume]
          fun x ↦ -((φ : Euclid3 → ℝ) x • (fH j : Euclid3 → ℝ) x +
            (φ : Euclid3 → ℝ) x • (DT0 : Euclid3 → ℝ) x +
            (φ : Euclid3 → ℝ) x • (DT1 : Euclid3 → ℝ) x) := by
        have hG_ae : (G_W : Euclid3 → ℝ) =ᵐ[volume.restrict (H : Set Euclid3)]
            fun x ↦ -((fH j : Euclid3 → ℝ) x + (DT0 : Euclid3 → ℝ) x +
              (DT1 : Euclid3 → ℝ) x) := by
          filter_upwards [Lp.coeFn_neg (fH j + DT0 + DT1), Lp.coeFn_add (fH j + DT0) DT1,
            Lp.coeFn_add (fH j) DT0] with x h1 h2 h3
          simp only [G_W, Pi.neg_apply, Pi.add_apply] at h1 h2 h3 ⊢
          rw [h1, h2, h3]
        filter_upwards [(ae_restrict_iff' H.isOpen.measurableSet).1 hG_ae] with x hx
        by_cases hxH : x ∈ (H : Set Euclid3)
        · rw [hx hxH]; simp [smul_eq_mul]; ring
        · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hxH (φ.tsupport_subset h))]
          simp
      have hIf0 : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x • (fH j : Euclid3 → ℝ) x +
            (φ : Euclid3 → ℝ) x • (DT0 : Euclid3 → ℝ) x) volume := hIf.add hId0
      rw [integral_congr_ae hae, integral_neg, integral_add hIf0 hId1, integral_add hIf hId0]
    have h0 := hDT0_w.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h1 := hDT1_w.integral_lineDeriv_smul_eq_neg_integral_smul φ
    linarith
  have h20 : HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient (uH j) x, b 0⟫_ℝ) u02 (b 2) :=
    W1p.hasWeakLineDerivOn_inner_gradient_comm hu02_w
  have h21 : HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient (uH j) x, b 1⟫_ℝ) u12 (b 2) :=
    W1p.hasWeakLineDerivOn_inner_gradient_comm hu12_w
  have hinv_g : ∀ k : Fin 2, ∀ (x : Euclid3) (t : ℝ),
      flatSlope ψ k (x + t • b 2) = flatSlope ψ k x := fun k x t ↦ by
    have he2 : b 2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
      EuclideanSpace.basisFun_apply (Fin 3) ℝ 2
    rw [he2]
    exact flatSlope_add_single_two ψ k x t
  have hg0_cd : ContDiff ℝ 1 (flatSlope ψ 0) :=
    (hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num)
  have hg1_cd : ContDiff ℝ 1 (flatSlope ψ 1) :=
    (hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num)
  let M0 := mulBoundedLpL (Ω := H) (flatSlope ψ 0) hg0_cd.continuous hMpos.le
    (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 x) u02
  let M1 := mulBoundedLpL (Ω := H) (flatSlope ψ 1) hg1_cd.continuous hMpos.le
    (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 x) u12
  have hM0_w := hasWeakLineDerivOn_mul_of_deriv_two_zero hg0_cd (hinv_g 0) hMpos.le
    (hψ.abs_flatSlope_le (by norm_num) 0) h20
  have hM1_w := hasWeakLineDerivOn_mul_of_deriv_two_zero hg1_cd (hinv_g 1) hMpos.le
    (hψ.abs_flatSlope_le (by norm_num) 1) h21
  let DZ : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) := G_W + M0 + M1
  refine ⟨DZ, ?_, ?_⟩
  · have hDT0_n : ‖DT0‖ ≤ C_t + M * (C_t + ‖W1p.gradient (uH j)‖) +
        (if j = 0 then C_p else 0) := by
      have hgu2 : ‖w1pPartialDerivL (Ω := H) 2 (uH j)‖ ≤ ‖W1p.gradient (uH j)‖ :=
        norm_w1pPartialDerivL_le 2 (uH j)
      have hG02' : ‖G02‖ ≤ M * (C_t + ‖W1p.gradient (uH j)‖) :=
        hG02_n.trans (mul_le_mul_of_nonneg_left (add_le_add hu02_n hgu2) hMpos.le)
      have hp_if : ‖(if j = 0 then p0 else 0 : Lp ℝ 2 (volume.restrict (H : Set Euclid3)))‖ ≤
          if j = 0 then C_p else 0 := by
        split_ifs <;> [exact hp0_n; simp]
      calc ‖DT0‖ ≤ ‖u00 - G02‖ + ‖(if j = 0 then p0 else 0 :
              Lp ℝ 2 (volume.restrict (H : Set Euclid3)))‖ := norm_sub_le _ _
        _ ≤ (‖u00‖ + ‖G02‖) + (if j = 0 then C_p else 0) :=
            add_le_add (norm_sub_le _ _) hp_if
        _ ≤ C_t + M * (C_t + ‖W1p.gradient (uH j)‖) + (if j = 0 then C_p else 0) := by linarith
    have hDT1_n : ‖DT1‖ ≤ C_t + M * (C_t + ‖W1p.gradient (uH j)‖) +
        (if j = 1 then C_p else 0) := by
      have hgu2 : ‖w1pPartialDerivL (Ω := H) 2 (uH j)‖ ≤ ‖W1p.gradient (uH j)‖ :=
        norm_w1pPartialDerivL_le 2 (uH j)
      have hG12' : ‖G12‖ ≤ M * (C_t + ‖W1p.gradient (uH j)‖) :=
        hG12_n.trans (mul_le_mul_of_nonneg_left (add_le_add hu12_n hgu2) hMpos.le)
      have hp_if : ‖(if j = 1 then p1 else 0 : Lp ℝ 2 (volume.restrict (H : Set Euclid3)))‖ ≤
          if j = 1 then C_p else 0 := by
        split_ifs <;> [exact hp1_n; simp]
      calc ‖DT1‖ ≤ ‖u11 - G12‖ + ‖(if j = 1 then p1 else 0 :
              Lp ℝ 2 (volume.restrict (H : Set Euclid3)))‖ := norm_sub_le _ _
        _ ≤ (‖u11‖ + ‖G12‖) + (if j = 1 then C_p else 0) :=
            add_le_add (norm_sub_le _ _) hp_if
        _ ≤ C_t + M * (C_t + ‖W1p.gradient (uH j)‖) + (if j = 1 then C_p else 0) := by linarith
    have hp_sum : (if j = 0 then C_p else 0) + (if j = 1 then C_p else 0) ≤ C_p := by
      fin_cases j <;> simp [hC_p]
    have hM0_n : ‖M0‖ ≤ M * C_t :=
      (norm_mulBoundedLpL_apply_le (Ω := H) hg0_cd.continuous hMpos.le
        (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 x) u02).trans
        (mul_le_mul_of_nonneg_left hu02_n hMpos.le)
    have hM1_n : ‖M1‖ ≤ M * C_t :=
      (norm_mulBoundedLpL_apply_le (Ω := H) hg1_cd.continuous hMpos.le
        (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 x) u12).trans
        (mul_le_mul_of_nonneg_left hu12_n hMpos.le)
    have hGW_n : ‖G_W‖ ≤ ‖fH j‖ + ‖DT0‖ + ‖DT1‖ := by
      rw [norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖DZ‖ ≤ ‖G_W‖ + ‖M0‖ + ‖M1‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖fH j‖ + (2 + 4 * M) * C_t + C_p + 2 * M * ‖W1p.gradient (uH j)‖ := by linarith
  · have hadd := (hW_weak.add hM0_w).add hM1_w
    refine (hadd.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv ?_
    · simp only [W_fn, Pi.add_apply]; ring
    · filter_upwards [Lp.coeFn_add (G_W + M0) M1, Lp.coeFn_add G_W M0] with x h1 h2
      simp only [DZ, Pi.add_apply] at h1 h2 ⊢
      rw [h1, h2]

/-- Algebraic elimination of `∂₂ pH` and `∂₂² uH_j` on `upperHalfSpace3`. -/
private lemma exists_normal_derivs_p_and_u {M C_t C_p : ℝ} (hC_p : 0 ≤ C_p)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2} {uH : Fin 3 → W1p volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH uH pH)
    (htan_u : ∀ (j : Fin 3) (k : Fin 2) (m : Fin 3),
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_t ∧
        HasWeakLineDerivOn volume upperHalfSpace3
          (fun x ↦ ⟪W1p.gradient (uH j) x, EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ) g
          (tangentialUnit k))
    (htan_p : ∀ k : Fin 2,
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_p ∧ HasWeakLineDerivOn volume upperHalfSpace3 pH g (tangentialUnit k)) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let E_H : ℝ := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖uH j‖ + ‖pH‖
    let C_Z : ℝ := (1 + 2 * M) * E_H + (2 + 4 * M) * C_t + C_p
    let C_p2 : ℝ := E_H + 2 * C_t + (2 * M + 1) * C_Z
    (∃ gp2 : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖gp2‖ ≤ C_p2 ∧ HasWeakLineDerivOn volume upperHalfSpace3 pH gp2 (b 2)) ∧
    (∀ j : Fin 3, ∃ gu22 : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖gu22‖ ≤ C_Z + (1 + M) * C_p2 ∧
      HasWeakLineDerivOn volume upperHalfSpace3
        (fun x ↦ ⟪W1p.gradient (uH j) x, b 2⟫_ℝ) gu22 (b 2)) := by
  intro b E_H C_Z C_p2
  let H : Opens Euclid3 := upperHalfSpace3
  have hMpos : 0 < M := hψ.pos
  have hdivH := ((isWeakFlattenedStokesOn_iff hψ).1 hsH).1
  have hf_nn : 0 ≤ ∑ l : Fin 3, ‖fH l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu_nn : 0 ≤ ∑ l : Fin 3, ‖uH l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE_nn : 0 ≤ E_H := by dsimp only [E_H]; linarith [norm_nonneg hH, norm_nonneg pH]
  choose DZ hDZ_n hDZ_w using exists_normal_deriv_Z hC_p hψ hsH htan_u htan_p
  have hDZ_le : ∀ j : Fin 3, ‖DZ j‖ ≤ C_Z := fun j ↦ by
    have hfj : ‖fH j‖ ≤ E_H := by
      have h1 := Finset.single_le_sum (fun l _ ↦ norm_nonneg (fH l)) (Finset.mem_univ j)
      dsimp only [E_H]; linarith [norm_nonneg hH, norm_nonneg pH]
    have huj : ‖W1p.gradient (uH j)‖ ≤ E_H := by
      have h1 := W1p.norm_gradient_le (uH j)
      have h2 := Finset.single_le_sum (fun l _ ↦ norm_nonneg (uH l)) (Finset.mem_univ j)
      dsimp only [E_H]; linarith [norm_nonneg hH, norm_nonneg pH]
    exact (hDZ_n j).trans (by dsimp only [C_Z]; nlinarith)
  have hinv_g : ∀ k : Fin 2, ∀ (x : Euclid3) (t : ℝ),
      flatSlope ψ k (x + t • b 2) = flatSlope ψ k x := fun k x t ↦ by
    have he2 : b 2 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
      EuclideanSpace.basisFun_apply (Fin 3) ℝ 2
    rw [he2]; exact flatSlope_add_single_two ψ k x t
  have hg0_cd : ContDiff ℝ 1 (flatSlope ψ 0) :=
    (hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num)
  have hg1_cd : ContDiff ℝ 1 (flatSlope ψ 1) :=
    (hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num)
  have hai_cd : ContDiff ℝ 1 (fun x ↦ (flatAlpha ψ x)⁻¹) := contDiff_flatAlpha_inv hψ
  let S0 := mulBoundedLpL (Ω := H) (flatSlope ψ 0) hg0_cd.continuous hMpos.le
    (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 x) (DZ 0)
  let S1 := mulBoundedLpL (Ω := H) (flatSlope ψ 1) hg1_cd.continuous hMpos.le
    (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 x) (DZ 1)
  have hS0_w := hasWeakLineDerivOn_mul_of_deriv_two_zero hg0_cd (hinv_g 0) hMpos.le
    (hψ.abs_flatSlope_le (by norm_num) 0) (hDZ_w 0)
  have hS1_w := hasWeakLineDerivOn_mul_of_deriv_two_zero hg1_cd (hinv_g 1) hMpos.le
    (hψ.abs_flatSlope_le (by norm_num) 1) (hDZ_w 1)
  let combD : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) := -S0 - S1 + DZ 2
  have hcomb_w : HasWeakLineDerivOn volume H
      (fun x ↦ flatAlpha ψ x * (W1p.value hH x -
        ⟪W1p.gradient (uH 0) x, b 0⟫_ℝ - ⟪W1p.gradient (uH 1) x, b 1⟫_ℝ -
        (pH : Euclid3 → ℝ) x)) combD (b 2) := by
    have h1 := ((hS0_w.neg).sub hS1_w).add (hDZ_w 2)
    have hdiv_ae : ∀ᵐ x ∂volume.restrict (H : Set Euclid3),
        -flatSlope ψ 0 x * ⟪W1p.gradient (uH 0) x, b 2⟫_ℝ -
        flatSlope ψ 1 x * ⟪W1p.gradient (uH 1) x, b 2⟫_ℝ +
        ⟪W1p.gradient (uH 2) x, b 2⟫_ℝ =
        W1p.value hH x - ⟪W1p.gradient (uH 0) x, b 0⟫_ℝ -
        ⟪W1p.gradient (uH 1) x, b 1⟫_ℝ := by
      have hsum := Lp.coeFn_fun_finsetSum Finset.univ
        (fun j : Fin 3 ↦ flatDerivL hψ H j (uH j))
      rw [hdivH] at hsum
      filter_upwards [hsum, flatDerivL_apply_ae hψ 0 (uH 0), flatDerivL_apply_ae hψ 1 (uH 1),
        flatDerivL_apply_ae hψ 2 (uH 2)] with x hs h0 h1 h2
      simp only [Fin.sum_univ_three] at hs
      rw [h0, h1, h2] at hs
      have hb_eq : ∀ m : Fin 3, EuclideanSpace.single m (1 : ℝ) = b m := fun m ↦
        (EuclideanSpace.basisFun_apply (Fin 3) ℝ m).symm
      simp only [flatSlope3_zero, flatSlope3_one, flatSlope3_two, zero_mul, sub_zero, hb_eq] at hs
      linarith
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hdiv_ae] with x hd
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      have halg : -(flatSlope ψ 0 x * (flatAlpha ψ x * ⟪W1p.gradient (uH 0) x, b 2⟫_ℝ +
            flatPressCoeff ψ 0 x * (pH : Euclid3 → ℝ) x)) -
          flatSlope ψ 1 x * (flatAlpha ψ x * ⟪W1p.gradient (uH 1) x, b 2⟫_ℝ +
            flatPressCoeff ψ 1 x * (pH : Euclid3 → ℝ) x) +
          (flatAlpha ψ x * ⟪W1p.gradient (uH 2) x, b 2⟫_ℝ +
            flatPressCoeff ψ 2 x * (pH : Euclid3 → ℝ) x) =
          flatAlpha ψ x * (-flatSlope ψ 0 x * ⟪W1p.gradient (uH 0) x, b 2⟫_ℝ -
            flatSlope ψ 1 x * ⟪W1p.gradient (uH 1) x, b 2⟫_ℝ +
            ⟪W1p.gradient (uH 2) x, b 2⟫_ℝ - (pH : Euclid3 → ℝ) x) := by
        dsimp only [flatAlpha, flatPressCoeff]; ring
      rw [halg, hd]
    · filter_upwards [Lp.coeFn_add (-S0 - S1) (DZ 2), Lp.coeFn_sub (-S0) S1,
        Lp.coeFn_neg S0] with x ha hs hn
      simp only [combD, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at ha hs hn ⊢
      rw [ha, hs, hn]
  let Q_comb := mulBoundedLpL (Ω := H) (fun x ↦ (flatAlpha ψ x)⁻¹) hai_cd.continuous
    zero_le_one (fun x _ ↦ abs_flatAlpha_inv_le_one ψ x) combD
  have hQ_w := hasWeakLineDerivOn_mul_of_deriv_two_zero hai_cd (flatAlpha_inv_add_basis_two ψ)
    zero_le_one (abs_flatAlpha_inv_le_one ψ) hcomb_w
  obtain ⟨u0_20, hu0_n, hu0_w⟩ := htan_u 0 0 2
  obtain ⟨u1_21, hu1_n, hu1_w⟩ := htan_u 1 1 2
  rw [tangentialUnit_zero] at hu0_w
  rw [tangentialUnit_one] at hu1_w
  have hu0_20_w : HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient (uH 0) x, b 0⟫_ℝ)
      u0_20 (b 2) := W1p.hasWeakLineDerivOn_inner_gradient_comm hu0_w
  have hu1_21_w : HasWeakLineDerivOn volume H (fun x ↦ ⟪W1p.gradient (uH 1) x, b 1⟫_ℝ)
      u1_21 (b 2) := W1p.hasWeakLineDerivOn_inner_gradient_comm hu1_w
  have hh2_w : HasWeakLineDerivOn volume H (W1p.value hH)
      (w1pPartialDerivL (Ω := H) 2 hH) (b 2) := by
    have h0 := (W1p.hasWeakFDerivOn hH).hasWeakLineDerivOn (b 2)
    refine h0.congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := H) 2 hH] with x hx
    rw [hx, innerSL_apply_apply, EuclideanSpace.basisFun_apply (Fin 3) ℝ 2]
  let gp2 : Lp ℝ 2 (volume.restrict (H : Set Euclid3)) :=
    w1pPartialDerivL (Ω := H) 2 hH - u0_20 - u1_21 - Q_comb
  have hgp2_w : HasWeakLineDerivOn volume H pH gp2 (b 2) := by
    have h1 := ((hh2_w.sub hu0_20_w).sub hu1_21_w).sub hQ_w
    refine (h1.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv ?_
    · simp only [Pi.sub_apply]
      have hne : flatAlpha ψ x ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_flatAlpha ψ x))
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      ring
    · filter_upwards [Lp.coeFn_sub (w1pPartialDerivL (Ω := H) 2 hH - u0_20 - u1_21) Q_comb,
        Lp.coeFn_sub (w1pPartialDerivL (Ω := H) 2 hH - u0_20) u1_21,
        Lp.coeFn_sub (w1pPartialDerivL (Ω := H) 2 hH) u0_20] with x h1 h2 h3
      simp only [gp2, Pi.sub_apply] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
  have hgp2_n : ‖gp2‖ ≤ C_p2 := by
    have hQ_n : ‖Q_comb‖ ≤ (2 * M + 1) * C_Z := by
      have h1 := norm_mulBoundedLpL_apply_le (Ω := H) hai_cd.continuous zero_le_one
        (fun x _ ↦ abs_flatAlpha_inv_le_one ψ x) combD
      have hS0_n : ‖S0‖ ≤ M * C_Z :=
        (norm_mulBoundedLpL_apply_le (Ω := H) hg0_cd.continuous hMpos.le
          (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 x) (DZ 0)).trans
          (mul_le_mul_of_nonneg_left (hDZ_le 0) hMpos.le)
      have hS1_n : ‖S1‖ ≤ M * C_Z :=
        (norm_mulBoundedLpL_apply_le (Ω := H) hg1_cd.continuous hMpos.le
          (fun x _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 x) (DZ 1)).trans
          (mul_le_mul_of_nonneg_left (hDZ_le 1) hMpos.le)
      have hcd : ‖combD‖ ≤ ‖S0‖ + ‖S1‖ + ‖DZ 2‖ := by
        calc ‖combD‖ ≤ ‖-S0 - S1‖ + ‖DZ 2‖ := norm_add_le _ _
          _ ≤ (‖-S0‖ + ‖S1‖) + ‖DZ 2‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = ‖S0‖ + ‖S1‖ + ‖DZ 2‖ := by rw [norm_neg]
      have hDZ2 := hDZ_le 2
      linarith
    have hh2_n : ‖w1pPartialDerivL (Ω := H) 2 hH‖ ≤ E_H := by
      have h1 := (norm_w1pPartialDerivL_le 2 hH).trans (W1p.norm_gradient_le hH)
      dsimp only [E_H]; linarith [norm_nonneg pH]
    calc ‖gp2‖ ≤ ‖w1pPartialDerivL (Ω := H) 2 hH - u0_20 - u1_21‖ + ‖Q_comb‖ := norm_sub_le _ _
      _ ≤ (‖w1pPartialDerivL (Ω := H) 2 hH - u0_20‖ + ‖u1_21‖) + ‖Q_comb‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖w1pPartialDerivL (Ω := H) 2 hH‖ + ‖u0_20‖ + ‖u1_21‖) + ‖Q_comb‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ C_p2 := by dsimp only [C_p2]; linarith
  refine ⟨⟨gp2, hgp2_n, hgp2_w⟩, fun j ↦ ?_⟩
  let sp := mulBoundedLpL (Ω := H) (flatPressCoeff ψ j) (contDiff_flatPressCoeff hψ j).continuous
    (by linarith) (fun x _ ↦ abs_flatPressCoeff_le hψ j x) gp2
  have hsp_w := hasWeakLineDerivOn_mul_of_deriv_two_zero (contDiff_flatPressCoeff hψ j)
    (flatPressCoeff_add_basis_two ψ j) (by linarith) (abs_flatPressCoeff_le hψ j) hgp2_w
  let gu22 := mulBoundedLpL (Ω := H) (fun x ↦ (flatAlpha ψ x)⁻¹) hai_cd.continuous
    zero_le_one (fun x _ ↦ abs_flatAlpha_inv_le_one ψ x) (DZ j - sp)
  have hsub_w : HasWeakLineDerivOn volume upperHalfSpace3
      (fun x ↦ flatAlpha ψ x * ⟪W1p.gradient (uH j) x, b 2⟫_ℝ)
      (DZ j - sp : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))) (b 2) := by
    have h1 := (hDZ_w j).sub hsp_w
    refine (h1.congr_ae (Eventually.of_forall fun x ↦ by
      simp only [Pi.sub_apply]; ring)).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_sub (DZ j) sp] with x hx
    simpa only [Pi.sub_apply] using hx.symm
  have hgu22_w : HasWeakLineDerivOn volume upperHalfSpace3
      (fun x ↦ ⟪W1p.gradient (uH j) x, b 2⟫_ℝ) gu22 (b 2) := by
    have h1 := hasWeakLineDerivOn_mul_of_deriv_two_zero hai_cd (flatAlpha_inv_add_basis_two ψ)
      zero_le_one (abs_flatAlpha_inv_le_one ψ) hsub_w
    refine h1.congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hne : flatAlpha ψ x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_flatAlpha ψ x))
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hgu22_n : ‖gu22‖ ≤ C_Z + (1 + M) * C_p2 := by
    have h1 := norm_mulBoundedLpL_apply_le (Ω := H) hai_cd.continuous zero_le_one
      (fun x _ ↦ abs_flatAlpha_inv_le_one ψ x) (DZ j - sp)
    have hsp_n : ‖sp‖ ≤ (1 + M) * C_p2 :=
      (norm_mulBoundedLpL_apply_le (Ω := H) (contDiff_flatPressCoeff hψ j).continuous
        (by linarith) (fun x _ ↦ abs_flatPressCoeff_le hψ j x) gp2).trans
        (mul_le_mul_of_nonneg_left hgp2_n (by linarith))
    have hDZj := hDZ_le j
    have hsub_n : ‖DZ j - sp‖ ≤ ‖DZ j‖ + ‖sp‖ := norm_sub_le _ _
    linarith
  exact ⟨gu22, hgu22_n, hgu22_w⟩

/-! ## Section 2: Half-Space and Flat-Box `H² × H¹` Assembly -/

private lemma assemble_halfSpace_velocity_h2 {C_tan C_22 : ℝ}
    (u : W1p volume upperHalfSpace3 2)
    (htan : ∀ (k : Fin 2) (m : Fin 3),
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_tan ∧
        HasWeakLineDerivOn volume upperHalfSpace3
          (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ) g
          (tangentialUnit k))
    (h22 : ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖g‖ ≤ C_22 ∧
      HasWeakLineDerivOn volume upperHalfSpace3
        (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ) g
        (EuclideanSpace.basisFun (Fin 3) ℝ 2)) :
    ∃ W : Wkp volume upperHalfSpace3 2 2,
      Wkp.lowerOrder 1 W = u ∧ ‖Wkp.iteratedGradient 1 W‖ ≤ 8 * C_tan + C_22 := by
  let Cmat : Fin 3 → Fin 3 → ℝ := fun i m ↦
    match i, m with
    | ⟨2, _⟩, ⟨2, _⟩ => C_22
    | _, _ => C_tan
  have hall : ∀ i m : Fin 3,
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ Cmat i m ∧
        HasWeakLineDerivOn volume upperHalfSpace3
          (fun x ↦ ⟪W1p.gradient u x, EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ) g
          (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun i m ↦ by
    fin_cases i
    · obtain ⟨g, hgn, hgw⟩ := htan 0 m
      rw [tangentialUnit_zero] at hgw
      exact ⟨g, hgn, hgw⟩
    · obtain ⟨g, hgn, hgw⟩ := htan 1 m
      rw [tangentialUnit_one] at hgw
      exact ⟨g, hgn, hgw⟩
    · fin_cases m
      · obtain ⟨g, hgn, hgw⟩ := htan 0 2
        rw [tangentialUnit_zero] at hgw
        exact ⟨g, hgn, W1p.hasWeakLineDerivOn_inner_gradient_comm hgw⟩
      · obtain ⟨g, hgn, hgw⟩ := htan 1 2
        rw [tangentialUnit_one] at hgw
        exact ⟨g, hgn, W1p.hasWeakLineDerivOn_inner_gradient_comm hgw⟩
      · obtain ⟨g, hgn, hgw⟩ := h22
        exact ⟨g, hgn, hgw⟩
  obtain ⟨W, hW_lo, hW_n⟩ := exists_wkp2_norm_le_of_forall_hasWeakLineDerivOn u hall
  have hsum : ∑ i : Fin 3, ∑ m : Fin 3, Cmat i m = 8 * C_tan + C_22 := by
    simp only [Fin.sum_univ_three]
    change C_tan + C_tan + C_tan + (C_tan + C_tan + C_tan) + (C_tan + C_tan + C_22) =
      8 * C_tan + C_22
    ring
  exact ⟨W, hW_lo, hW_n.trans hsum.le⟩

private lemma assemble_halfSpace_pressure_h1 {C_tan C_2 : ℝ}
    (pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))
    (htan_p : ∀ k : Fin 2,
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_tan ∧ HasWeakLineDerivOn volume upperHalfSpace3 pH g (tangentialUnit k))
    (hp2 : ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      ‖g‖ ≤ C_2 ∧
      HasWeakLineDerivOn volume upperHalfSpace3 pH g (EuclideanSpace.basisFun (Fin 3) ℝ 2)) :
    ∃ P : W1p volume upperHalfSpace3 2,
      W1p.value P = pH ∧ ‖W1p.gradient P‖ ≤ 2 * C_tan + C_2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨gp0, hgp0_n, hgp0_w⟩ := htan_p 0
  obtain ⟨gp1, hgp1_n, hgp1_w⟩ := htan_p 1
  obtain ⟨gp2, hgp2_n, hgp2_w⟩ := hp2
  rw [tangentialUnit_zero] at hgp0_w
  rw [tangentialUnit_one] at hgp1_w
  let gp : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
    fun i ↦ match i with | ⟨0, _⟩ => gp0 | ⟨1, _⟩ => gp1 | ⟨2, _⟩ => gp2
  have hgp_w : ∀ i : Fin 3, HasWeakLineDerivOn volume upperHalfSpace3 pH (gp i) (b i) :=
    fun i ↦ by
      fin_cases i
      · exact hgp0_w
      · exact hgp1_w
      · exact hgp2_w
  obtain ⟨P, hP⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b pH 0 fun i ↦
    ⟨gp i, by simpa only [Wkp.value_zero] using hgp_w i⟩
  have hPval : W1p.value P = pH := (Wkp.value_one P).symm.trans hP
  refine ⟨P, hPval, (norm_gradient_le_sum_partialDeriv P).trans ?_⟩
  have hPi : ∀ i : Fin 3, w1pPartialDerivL (Ω := upperHalfSpace3) i P = gp i := fun i ↦ by
    apply Lp.ext
    have h1 : HasWeakLineDerivOn volume upperHalfSpace3 pH
        (w1pPartialDerivL (Ω := upperHalfSpace3) i P) (b i) := by
      have h0 := (W1p.hasWeakFDerivOn P).hasWeakLineDerivOn (b i)
      rw [hPval] at h0
      refine h0.congr_ae_deriv ?_
      filter_upwards [w1pPartialDerivL_apply_ae (Ω := upperHalfSpace3) i P] with x hx
      rw [hx, innerSL_apply_apply]
      exact congrArg (inner ℝ (W1p.gradient P x)) (EuclideanSpace.basisFun_apply (Fin 3) ℝ i)
    exact h1.ae_eq (hgp_w i)
  simp_rw [hPi, Fin.sum_univ_three]
  change ‖gp0‖ + ‖gp1‖ + ‖gp2‖ ≤ 2 * C_tan + C_2
  linarith

private lemma exists_halfSpace_flattened_stokes_h2_step
    {M r₀ C_w : ℝ} (hr₀ : 0 < r₀) (hC_w : 0 ≤ C_w)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (hBog : ∀ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
      (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
        x ∉ flatBox (2 * r₀) → (g : Euclid3 → ℝ) x = 0) →
      (∫ x in flatBox (2 * r₀), (g : Euclid3 → ℝ) x = 0) →
      ∃ v : Fin 3 → W1p0 volume upperHalfSpace3 2,
        (∑ j : Fin 3, flatDerivL hψ upperHalfSpace3 j (v j : W1p volume upperHalfSpace3 2) = g) ∧
        (∀ j : Fin 3, ‖(v j : W1p volume upperHalfSpace3 2)‖ ≤ C_w * ‖g‖))
    {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    {hH : W1p volume upperHalfSpace3 2}
    {uH : Fin 3 → W1p0 volume upperHalfSpace3 2}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hsH : IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
      (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH)
    (huH_supp : ∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
        W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
        W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0)
    (hpH_supp : ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
      x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0) :
    let K : ℝ := (flatPrincipalLipConst M hψ.pos.le : ℝ)
    let a : ℝ := 1 / (3 * (1 + M) ^ 2)
    let b_v : ℝ := K + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)
    let c_v : ℝ := 3 * (K + 1 + M) * C_w * (1 + M)
    let C_v : ℝ := b_v / a + c_v / a + 1
    let C_p_tan : ℝ := C_w * (1 + (1 + M) ^ 5 * C_v + K + 3 * M)
    let C_Z : ℝ := (1 + 2 * M) + (2 + 4 * M) * C_v + C_p_tan
    let C_p2 : ℝ := 1 + 2 * C_v + (2 * M + 1) * C_Z
    let C_u22 : ℝ := C_Z + (1 + M) * C_p2
    let C_all : ℝ := max (8 * C_v + C_u22) (2 * C_p_tan + C_p2) + 1
    let E_H := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
      ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖
    (∀ j : Fin 3, ∃ W : Wkp volume upperHalfSpace3 2 2,
      Wkp.lowerOrder 1 W = (uH j : W1p volume upperHalfSpace3 2) ∧
      ‖Wkp.iteratedGradient 1 W‖ ≤ C_all * E_H) ∧
    (∃ P : W1p volume upperHalfSpace3 2,
      W1p.value P = pH ∧ ‖W1p.gradient P‖ ≤ C_all * E_H) := by
  intro K a b_v c_v C_v C_p_tan C_Z C_p2 C_u22 C_all E_H
  have hMpos : 0 < M := hψ.pos
  have hK_nn : 0 ≤ K := (flatPrincipalLipConst M hψ.pos.le).2
  have h1M5 : 0 ≤ (1 + M) ^ 5 := pow_nonneg (by linarith) 5
  have ha_pos : 0 < a := div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
  have hbv_nn : 0 ≤ b_v :=
    add_nonneg (by linarith) (mul_nonneg (mul_nonneg h1M5 hC_w) (by linarith))
  have hcv_nn : 0 ≤ c_v :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_w) (by linarith)
  have hC_v : 0 ≤ C_v := by
    have h1 := div_nonneg hbv_nn ha_pos.le
    have h2 := div_nonneg hcv_nn ha_pos.le
    dsimp only [C_v]; linarith
  have hC_p_tan : 0 ≤ C_p_tan :=
    mul_nonneg hC_w (by nlinarith)
  have hf_nn : 0 ≤ ∑ j : Fin 3, ‖fH j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu_nn : 0 ≤ ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE_nn : 0 ≤ E_H := by dsimp only [E_H]; linarith [norm_nonneg hH, norm_nonneg pH]
  have hδ : 0 < r₀ / 4 := by linarith
  have hvel_dq : ∀ (k : Fin 2) {t : ℝ}, |t| < r₀ / 4 →
      ∑ j : Fin 3, ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
        (mapsTo_tangential k t) (uH j : W1p volume upperHalfSpace3 2))‖ ≤ C_v * E_H :=
    fun k {t} ht ↦
      norm_gradient_differenceQuotient_velocity_bound hr₀ hC_w hψ hsH huH_supp hBog k ht
  have htan_u : ∀ (j : Fin 3) (k : Fin 2) (m : Fin 3),
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_v * E_H ∧
        HasWeakLineDerivOn volume upperHalfSpace3
          (fun x ↦ ⟪W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x,
            EuclideanSpace.basisFun (Fin 3) ℝ m⟫_ℝ) g (tangentialUnit k) := fun j k m ↦
    exists_tangential_second_derivs_of_dq_bound hδ (mul_nonneg hC_v hE_nn)
      (uH j : W1p volume upperHalfSpace3 2) k (fun {t} ht ↦
        have hsingle : ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
              (mapsTo_tangential k t) (uH j : W1p volume upperHalfSpace3 2))‖ ≤
            ∑ l : Fin 3, ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
              (mapsTo_tangential k t) (uH l : W1p volume upperHalfSpace3 2))‖ :=
          Finset.single_le_sum
            (f := fun l : Fin 3 ↦ ‖W1p.gradient (W1p.differenceQuotient le_rfl (tangentialUnit k) t
              (mapsTo_tangential k t) (uH l : W1p volume upperHalfSpace3 2))‖)
            (fun l _ ↦ norm_nonneg _) (Finset.mem_univ j)
        hsingle.trans (hvel_dq k ht)) m
  have htan_p : ∀ k : Fin 2,
      ∃ g : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)),
        ‖g‖ ≤ C_p_tan * E_H ∧ HasWeakLineDerivOn volume upperHalfSpace3 pH g (tangentialUnit k) :=
    fun k ↦ exists_tangential_pressure_deriv_of_dq_bound hδ (mul_nonneg hC_p_tan hE_nn) pH k
      fun {t} ht ↦
        norm_lpDiffQuot_pressure_bound hr₀ hC_w hC_v hψ hsH hpH_supp hBog k ht (hvel_dq k ht)
  obtain ⟨⟨gp2, hgp2_n, hgp2_w⟩, hgu22⟩ := exists_normal_derivs_p_and_u
    (mul_nonneg hC_p_tan hE_nn) hψ hsH htan_u htan_p
  have hC_Z_eq : (1 + 2 * M) * E_H + (2 + 4 * M) * (C_v * E_H) + C_p_tan * E_H = C_Z * E_H := by
    dsimp only [C_Z]; ring
  have hC_p2_eq : E_H + 2 * (C_v * E_H) + (2 * M + 1) * (C_Z * E_H) = C_p2 * E_H := by
    dsimp only [C_p2]; ring
  have hC_u22_eq : C_Z * E_H + (1 + M) * (C_p2 * E_H) = C_u22 * E_H := by
    dsimp only [C_u22]; ring
  rw [hC_Z_eq, hC_p2_eq] at hgp2_n
  refine ⟨fun j ↦ ?_, ?_⟩
  · obtain ⟨g22, hg22_n, hg22_w⟩ := hgu22 j
    rw [hC_Z_eq, hC_p2_eq, hC_u22_eq] at hg22_n
    obtain ⟨W, hW_lo, hW_n⟩ := assemble_halfSpace_velocity_h2
      (uH j : W1p volume upperHalfSpace3 2) (htan_u j) ⟨g22, hg22_n, hg22_w⟩
    have hle : 8 * C_v + C_u22 ≤ C_all := by
      dsimp only [C_all]; linarith [le_max_left (8 * C_v + C_u22) (2 * C_p_tan + C_p2)]
    exact ⟨W, hW_lo, hW_n.trans (by
      calc 8 * (C_v * E_H) + C_u22 * E_H = (8 * C_v + C_u22) * E_H := by ring
        _ ≤ C_all * E_H := mul_le_mul_of_nonneg_right hle hE_nn)⟩
  · obtain ⟨P, hP_val, hP_n⟩ := assemble_halfSpace_pressure_h1 pH htan_p ⟨gp2, hgp2_n, hgp2_w⟩
    have hle : 2 * C_p_tan + C_p2 ≤ C_all := by
      dsimp only [C_all]; linarith [le_max_right (8 * C_v + C_u22) (2 * C_p_tan + C_p2)]
    exact ⟨P, hP_val, hP_n.trans (by
      calc 2 * (C_p_tan * E_H) + C_p2 * E_H = (2 * C_p_tan + C_p2) * E_H := by ring
        _ ≤ C_all * E_H := mul_le_mul_of_nonneg_right hle hE_nn)⟩

private lemma halfSpace_h2_const_pos {M C_w : ℝ} (hM : 0 < M) (hC_w : 0 ≤ C_w) :
    let K : ℝ := (flatPrincipalLipConst M hM.le : ℝ)
    let a : ℝ := 1 / (3 * (1 + M) ^ 2)
    let b_v : ℝ := K + 1 + M + (1 + M) ^ 5 * C_w * (1 + M)
    let c_v : ℝ := 3 * (K + 1 + M) * C_w * (1 + M)
    let C_v : ℝ := b_v / a + c_v / a + 1
    let C_p_tan : ℝ := C_w * (1 + (1 + M) ^ 5 * C_v + K + 3 * M)
    let C_Z : ℝ := (1 + 2 * M) + (2 + 4 * M) * C_v + C_p_tan
    let C_p2 : ℝ := 1 + 2 * C_v + (2 * M + 1) * C_Z
    let C_u22 : ℝ := C_Z + (1 + M) * C_p2
    0 < max (8 * C_v + C_u22) (2 * C_p_tan + C_p2) + 1 := by
  intro K a b_v c_v C_v C_p_tan C_Z C_p2 C_u22
  have hK_nn : 0 ≤ K := (flatPrincipalLipConst M hM.le).2
  have h1M5 : 0 ≤ (1 + M) ^ 5 := pow_nonneg (by linarith) 5
  have ha_pos : 0 < a := div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
  have hbv_nn : 0 ≤ b_v :=
    add_nonneg (by linarith) (mul_nonneg (mul_nonneg h1M5 hC_w) (by linarith))
  have hcv_nn : 0 ≤ c_v :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC_w) (by linarith)
  have hC_v : 0 ≤ C_v := by
    have h1 := div_nonneg hbv_nn ha_pos.le
    have h2 := div_nonneg hcv_nn ha_pos.le
    dsimp only [C_v]; linarith
  have hC_p_tan : 0 ≤ C_p_tan := mul_nonneg hC_w (by nlinarith)
  have hC_Z : 0 ≤ C_Z := by dsimp only [C_Z]; nlinarith
  have hC_p2 : 0 ≤ C_p2 := by dsimp only [C_p2]; nlinarith
  have h2 : 0 ≤ 2 * C_p_tan + C_p2 := by linarith
  linarith [le_max_right (8 * C_v + C_u22) (2 * C_p_tan + C_p2)]

/-- Global `H² × H¹` assembly on `upperHalfSpace3` for compactly supported half-space flattened
Stokes solutions. -/
theorem exists_halfSpace_flattened_stokes_h2
    {M r₀ : ℝ} (hr₀ : 0 < r₀) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
        {hH : W1p volume upperHalfSpace3 2}
        {uH : Fin 3 → W1p0 volume upperHalfSpace3 2}
        {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))},
        IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
          (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH →
        (∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
            W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
            W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0) →
        (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0) →
        let E_H := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
          ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖
        (∀ j : Fin 3, ∃ W : Wkp volume upperHalfSpace3 2 2,
          Wkp.lowerOrder 1 W = (uH j : W1p volume upperHalfSpace3 2) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C * E_H) ∧
        (∃ P : W1p volume upperHalfSpace3 2,
          W1p.value P = pH ∧ ‖W1p.gradient P‖ ≤ C * E_H) :=
  (exists_halfSpace_piola_bogovskii hr₀ hψ).elim fun _ hCw ↦
    ⟨_, halfSpace_h2_const_pos hψ.pos hCw.1, fun hsH huH hpH ↦
      exists_halfSpace_flattened_stokes_h2_step hr₀ hCw.1 hψ hCw.2 hsH huH hpH⟩

private lemma norm_iteratedGradient_restrictL_le {U V : Opens Euclid3}
    (hUV : U ≤ V) (W : Wkp volume V 2 2) :
    ‖Wkp.iteratedGradient 1 (Wkp.restrictL hUV 2 W)‖ ≤ ‖Wkp.iteratedGradient 1 W‖ := by
  rw [Wkp.iteratedGradient_restrictL hUV 1 W]
  have hle : volume.restrict (U : Set Euclid3) ≤
      (1 : ℝ≥0∞) • volume.restrict (V : Set Euclid3) := by
    simpa only [one_smul] using Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hUV)
  have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (E := IteratedGradient Euclid3 1)
    (p := 2) (c := 1) (by simp) hle
  rw [ENNReal.toReal_one, Real.one_rpow] at hop
  simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _ hop _

private lemma restore_pressure_const_flatBox_aux {r₀ : ℝ} (hr₀ : 0 < r₀) (c : ℝ)
    [IsFiniteMeasure (volume.restrict (flatBoxOpen (r₀ / 4) : Set Euclid3))]
    {p : Lp ℝ 2 (volume.restrict (flatBox r₀))}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hpH_eq : ∀ᵐ x ∂volume.restrict (flatBox (r₀ / 4)),
      (pH : Euclid3 → ℝ) x = (p : Euclid3 → ℝ) x - c)
    (P_H : W1p volume upperHalfSpace3 2) (hP_H_val : W1p.value P_H = pH) :
    let Q₄ := flatBoxOpen (r₀ / 4)
    let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
    ∃ P : W1p volume Q₄ 2,
      W1p.value P = Wkp.restrictL hQ₄ 0 p ∧
      ‖W1p.gradient P‖ ≤ ‖W1p.gradient P_H‖ := by
  dsimp only
  let hQ₄ : flatBoxOpen (r₀ / 4) ≤ flatBoxOpen r₀ :=
    flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
  let hQ₄H : flatBoxOpen (r₀ / 4) ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (r₀ / 4)
  let P0 : W1p volume (flatBoxOpen (r₀ / 4)) 2 := W1p.restrictL hQ₄H P_H
  have hrest_p : ((Wkp.restrictL hQ₄ 0 p :
        Lp ℝ 2 (volume.restrict (flatBoxOpen (r₀ / 4) : Set Euclid3))) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (flatBoxOpen (r₀ / 4) : Set Euclid3)] (p : Euclid3 → ℝ) := by
    let p0 : Wkp volume (flatBoxOpen r₀) 2 0 := p
    have h1 := Wkp.value_restrictL_ae hQ₄ 0 p0
    have h2 : Wkp.value 0 (Wkp.restrictL hQ₄ 0 p0) = Wkp.restrictL hQ₄ 0 p0 := Wkp.value_zero _
    have h3 : Wkp.value 0 p0 = p0 := Wkp.value_zero _
    rw [h2, h3] at h1
    exact h1
  refine ⟨P0 + W1p.const c, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [W1p.value_add_const_ae P0 c,
      W1p.value_restrictL_ae hQ₄H P_H, hrest_p, hpH_eq] with x h1 h2 h3 h4
    rw [h1, h2, hP_H_val, h4, h3, sub_add_cancel]
  · rw [W1p.gradient_add_const P0 c, Lp.norm_def, Lp.norm_def]
    gcongr
    · exact (Lp.memLp (W1p.gradient P_H)).eLpNorm_lt_top.ne
    · rw [eLpNorm_congr_ae (W1p.gradient_restrictL_ae hQ₄H P_H)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hQ₄H) le_rfl)

private lemma restore_pressure_const_flatBox {r₀ : ℝ} (hr₀ : 0 < r₀) (c : ℝ)
    {p : Lp ℝ 2 (volume.restrict (flatBox r₀))}
    {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
    (hpH_eq : ∀ᵐ x ∂volume.restrict (flatBox (r₀ / 4)),
      (pH : Euclid3 → ℝ) x = (p : Euclid3 → ℝ) x - c)
    (P_H : W1p volume upperHalfSpace3 2) (hP_H_val : W1p.value P_H = pH) :
    let Q₄ := flatBoxOpen (r₀ / 4)
    let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
    ∃ P : W1p volume Q₄ 2,
      W1p.value P = Wkp.restrictL hQ₄ 0 p ∧
      ‖W1p.gradient P‖ ≤ ‖W1p.gradient P_H‖ :=
  @restore_pressure_const_flatBox_aux r₀ hr₀ c
    (by
      rw [coe_flatBoxOpen]
      exact isFiniteMeasure_restrict.2 (isBounded_flatBox (r₀ / 4)).measure_lt_top.ne)
    p pH hpH_eq P_H hP_H_val

private lemma exists_flattened_stokes_h2_flatBox_step
    {M r₀ C_loc C_h2 : ℝ} (hr₀ : 0 < r₀) (hC_h2 : 0 < C_h2)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r₀))}
    {h : W1p volume (flatBoxOpen r₀) 2} {u : Fin 3 → W1p volume (flatBoxOpen r₀) 2}
    {p : Lp ℝ 2 (volume.restrict (flatBox r₀))}
    (hloc : ∃ (c : ℝ)
        (fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)))
        (hH : W1p volume upperHalfSpace3 2)
        (uH : Fin 3 → W1p0 volume upperHalfSpace3 2)
        (pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))),
        IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
          (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH ∧
        (∀ j : Fin 3,
          W1p.restrictL (flatBoxOpen_le_upperHalfSpace3 (r₀ / 4))
            (uH j : W1p volume upperHalfSpace3 2) =
          W1p.restrictL (flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])) (u j)) ∧
        (∀ᵐ x ∂volume.restrict (flatBox (r₀ / 4)),
          (pH : Euclid3 → ℝ) x = (p : Euclid3 → ℝ) x - c) ∧
        (∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
            W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
            W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0) ∧
        (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0) ∧
        (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ + ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ +
          ‖pH‖ ≤ C_loc * (∑ j : Fin 3, ‖f j‖ + ‖h‖ + ∑ j : Fin 3, ‖u j‖)))
    (hh2 : ∀ {fH : Fin 3 → Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))}
        {hH : W1p volume upperHalfSpace3 2}
        {uH : Fin 3 → W1p0 volume upperHalfSpace3 2}
        {pH : Lp ℝ 2 (volume.restrict (upperHalfSpace3 : Set Euclid3))},
        IsWeakFlattenedStokesOn hψ upperHalfSpace3 fH hH
          (fun j ↦ (uH j : W1p volume upperHalfSpace3 2)) pH →
        (∀ j : Fin 3, ∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ ball (0 : Euclid3) (3 * r₀ / 4) →
            W1p.value (uH j : W1p volume upperHalfSpace3 2) x = 0 ∧
            W1p.gradient (uH j : W1p volume upperHalfSpace3 2) x = 0) →
        (∀ᵐ x ∂volume.restrict (upperHalfSpace3 : Set Euclid3),
          x ∉ ball (0 : Euclid3) (3 * r₀ / 4) → (pH : Euclid3 → ℝ) x = 0) →
        let E_H := ∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
          ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖
        (∀ j : Fin 3, ∃ W : Wkp volume upperHalfSpace3 2 2,
          Wkp.lowerOrder 1 W = (uH j : W1p volume upperHalfSpace3 2) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C_h2 * E_H) ∧
        (∃ P : W1p volume upperHalfSpace3 2,
          W1p.value P = pH ∧ ‖W1p.gradient P‖ ≤ C_h2 * E_H)) :
    let Q₄ := flatBoxOpen (r₀ / 4)
    let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
    (∀ j : Fin 3, ∃ W : Wkp volume Q₄ 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL hQ₄ (u j) ∧
      ‖Wkp.iteratedGradient 1 W‖ ≤
        (C_h2 * C_loc + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
    (∃ P : W1p volume Q₄ 2,
      W1p.value P = Wkp.restrictL hQ₄ 0 p ∧
      ‖W1p.gradient P‖ ≤
        (C_h2 * C_loc + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) := by
  dsimp only
  let Q₄ := flatBoxOpen (r₀ / 4)
  let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
  let hQ₄H : Q₄ ≤ upperHalfSpace3 := flatBoxOpen_le_upperHalfSpace3 (r₀ / 4)
  rcases hloc with ⟨c, fH, hH, uH, pH, hsH, huH_eq, hpH_eq, huH_supp, hpH_supp, hE_bound⟩
  rcases hh2 hsH huH_supp hpH_supp with ⟨hWH, P_H, hP_H_val, hP_H_n⟩
  have hf_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hu_nn : 0 ≤ ∑ l : Fin 3, ‖u l‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE_nn : 0 ≤ ∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖ := by linarith [norm_nonneg h]
  have hC_bound : C_h2 * (∑ j : Fin 3, ‖fH j‖ + ‖hH‖ +
        ∑ j : Fin 3, ‖(uH j : W1p volume upperHalfSpace3 2)‖ + ‖pH‖) ≤
      (C_h2 * C_loc + 1) * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖) := by
    have h1 := mul_le_mul_of_nonneg_left hE_bound hC_h2.le
    nlinarith
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases hWH j with ⟨WH, hWH_lo, hWH_n⟩
    refine ⟨Wkp.restrictL hQ₄H 2 WH, ?_, ?_⟩
    · have hlo : Wkp.lowerOrder 1 (Wkp.restrictL hQ₄H 2 WH) =
          W1p.restrictL hQ₄H (Wkp.lowerOrder 1 WH) := by
        refine W1p.ext_value (Lp.ext ?_)
        have h1 := Wkp.value_restrictL_ae hQ₄H 2 WH
        have h2 := W1p.value_restrictL_ae hQ₄H (Wkp.lowerOrder 1 WH)
        rw [Wkp.value_succ 1 (Wkp.restrictL hQ₄H 2 WH), Wkp.value_succ 1 WH,
          Wkp.value_one, Wkp.value_one] at h1
        exact h1.trans h2.symm
      rw [hlo, hWH_lo, huH_eq j]
    · exact (norm_iteratedGradient_restrictL_le hQ₄H WH).trans (hWH_n.trans hC_bound)
  · rcases restore_pressure_const_flatBox hr₀ c hpH_eq P_H hP_H_val with ⟨P, hP_val, hP_grad⟩
    exact ⟨P, hP_val, hP_grad.trans (hP_H_n.trans hC_bound)⟩

/-- **Quantitative Flattened Stokes `H² × H¹` Regularity on a Flat Box**:
every weak flattened Stokes solution `(u, p)` on `flatBoxOpen r₀` vanishing on the flat bottom
boundary `{y₂ = 0}` belongs to `H²(flatBoxOpen (r₀ / 4))³ × H¹(flatBoxOpen (r₀ / 4))` with a
quantitative bound independent of `‖p‖_{L²}`. -/
theorem exists_flattened_stokes_h2_flatBox
    {M r₀ : ℝ} (hr₀ : 0 < r₀) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r₀))}
        {h : W1p volume (flatBoxOpen r₀) 2} {u : Fin 3 → W1p volume (flatBoxOpen r₀) 2}
        {p : Lp ℝ 2 (volume.restrict (flatBox r₀))},
        IsWeakFlattenedStokesOn hψ (flatBoxOpen r₀) f h u p →
        (∀ (η : Euclid3 → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ ball (0 : Euclid3) r₀ →
          ∀ j : Fin 3, ∃ v : W1p0 volume (flatBoxOpen r₀) 2,
            W1p.value (v : W1p volume (flatBoxOpen r₀) 2) =ᵐ[volume.restrict (flatBox r₀)]
              fun x ↦ η x * W1p.value (u j) x) →
        let Q₄ := flatBoxOpen (r₀ / 4)
        let hQ₄ : Q₄ ≤ flatBoxOpen r₀ := flatBoxOpen_mono (show r₀ / 4 ≤ r₀ by linarith only [hr₀])
        (∀ j : Fin 3, ∃ W : Wkp volume Q₄ 2 2,
          Wkp.lowerOrder 1 W = W1p.restrictL hQ₄ (u j) ∧
          ‖Wkp.iteratedGradient 1 W‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) ∧
        (∃ P : W1p volume Q₄ 2,
          W1p.value P = Wkp.restrictL hQ₄ 0 p ∧
          ‖W1p.gradient P‖ ≤ C * (∑ l : Fin 3, ‖f l‖ + ‖h‖ + ∑ l : Fin 3, ‖u l‖)) :=
  (exists_flattened_stokes_cutoff_halfSpace hr₀ hψ).elim fun C_loc hCloc ↦
  (exists_halfSpace_flattened_stokes_h2 hr₀ hψ).elim fun C_h2 hCh2 ↦
  ⟨C_h2 * C_loc + 1, by linarith [mul_nonneg hCh2.1.le hCloc.1], fun hs hu0 ↦
    exists_flattened_stokes_h2_flatBox_step hr₀ hCh2.1 hψ
      (hCloc.2 _ _ _ _ hs hu0) (fun hsH huH hpH ↦ hCh2.2 hsH huH hpH)⟩

end HalfSpaceNormalElimination

end TauCeti.PDE
