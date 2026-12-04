module

public import PaperLib.Analysis.Fourier.CircleDistribution.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mean-Free Projections and Unified Distributional Fourier Coefficients on the Circle

This module introduces `[RCLike 𝕜]`-uniform real/complex smooth test-function bridges on
`AddCircle.SmoothMap T 𝕜`, the zero-mode and mean-free projections `AddCircle.zeroModeProj` and
`AddCircle.meanFreeProj` on `AddCircle.Distribution T 𝕜`, and the unified distributional Fourier
coefficient map `AddCircle.distribFourierCoeffRCLike` under standard Lean axioms.

## Main declarations

* `AddCircle.SmoothMap.ofRealRCLike`, `AddCircle.SmoothMap.reRCLike`,
  `AddCircle.SmoothMap.imRCLike`, `AddCircle.SmoothMap.continuous_ofRealRCLike`: smooth `ℝ ↔ 𝕜`
  test-function embeddings, real/imaginary projections, and Fréchet continuity.
* `AddCircle.zeroModeProj`, `AddCircle.meanFreeProj`: zero-mode and mean-free projections on
  `AddCircle.Distribution T 𝕜`, with linearity, idempotence, and constant annihilation.
* `AddCircle.distribFourierCoeffRCLike`, `AddCircle.distribFourierCoeffRCLike_injective`,
  `AddCircle.cos_sin_eval_of_distribFourierCoeffRCLike`: `[RCLike 𝕜]`-uniform distributional
  Fourier coefficients, agreement with `AddCircle.distribFourierCoeff` and
  `AddCircle.distribFourierCoeffℂ`, calculus/integrable identities, and Fourier uniqueness.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace AddCircle

/-! ### Private `RCLike.map` and `SmoothMap` sum helpers -/

private theorem rclikeMap_mul {𝕜 : Type*} [RCLike 𝕜] (x y : 𝕜) :
    RCLike.map 𝕜 ℂ (x * y) = RCLike.map 𝕜 ℂ x * RCLike.map 𝕜 ℂ y := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · have him : ∀ z : 𝕜, RCLike.im z = 0 := RCLike.im_eq_zero h0
    have hre : RCLike.re (x * y) = RCLike.re x * RCLike.re y :=
      (RCLike.realRingEquiv h0).map_mul x y
    simp [RCLike.map_apply, him, hre]
  · exact (RCLike.complexRingEquiv h1).map_mul x y

private theorem rclikeMap_injective {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (RCLike.map 𝕜 ℂ) := fun x y hxy ↦ by
  have hre : RCLike.re x = RCLike.re y := by
    simpa [RCLike.map_apply] using congr_arg Complex.re hxy
  have him : RCLike.im x = RCLike.im y := by
    simpa [RCLike.map_apply] using congr_arg Complex.im hxy
  exact RCLike.ext hre him

private theorem rclikeMap_algebraMap {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    RCLike.map 𝕜 ℂ (algebraMap ℝ 𝕜 r) = (r : ℂ) := by
  rw [RCLike.map_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re, RCLike.ofReal_im]
  simp

private theorem norm_rclikeMap {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖RCLike.map 𝕜 ℂ z‖ = ‖z‖ := by
  rw [RCLike.map_apply]; exact RCLike.norm_to_complex z

private theorem smoothMap_finset_sum_apply {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (f : ι → SmoothMap T 𝕜) (x : AddCircle T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum
    ({ toFun := fun φ : SmoothMap T 𝕜 ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      SmoothMap T 𝕜 →+ 𝕜) f s

/-! ### Smooth `ℝ ↔ 𝕜` test-function bridges -/

namespace SmoothMap

section RCLikeBridges
variable {T : ℝ}

/-- Embed a real smooth map `φ : SmoothMap T ℝ` into `SmoothMap T 𝕜` via `algebraMap ℝ 𝕜`. -/
def ofRealRCLike (𝕜 : Type*) [RCLike 𝕜] (φ : SmoothMap T ℝ) : SmoothMap T 𝕜 :=
  ⟨fun x ↦ algebraMap ℝ 𝕜 (φ x), (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp φ.contDiff_lift⟩

@[simp] theorem ofRealRCLike_apply (𝕜 : Type*) [RCLike 𝕜] (φ : SmoothMap T ℝ) (x : AddCircle T) :
    ofRealRCLike 𝕜 φ x = algebraMap ℝ 𝕜 (φ x) := by rfl

/-- Real part `x ↦ RCLike.re (φ x)` of `φ : SmoothMap T 𝕜`. -/
def reRCLike {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) : SmoothMap T ℝ :=
  ⟨fun x ↦ RCLike.re (φ x), (RCLike.reCLM (K := 𝕜)).contDiff.comp φ.contDiff_lift⟩

@[simp] theorem reRCLike_apply {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) (x : AddCircle T) :
    φ.reRCLike x = RCLike.re (φ x) := by rfl

/-- Imaginary part `x ↦ RCLike.im (φ x)` of `φ : SmoothMap T 𝕜`. -/
def imRCLike {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) : SmoothMap T ℝ :=
  ⟨fun x ↦ RCLike.im (φ x), (RCLike.imCLM (K := 𝕜)).contDiff.comp φ.contDiff_lift⟩

@[simp] theorem imRCLike_apply {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) (x : AddCircle T) :
    φ.imRCLike x = RCLike.im (φ x) := by rfl

@[simp] theorem ofRealRCLike_real (φ : SmoothMap T ℝ) : ofRealRCLike ℝ φ = φ :=
  ext fun _ ↦ by simp

@[simp] theorem ofRealRCLike_complex (φ : SmoothMap T ℝ) : ofRealRCLike ℂ φ = φ.ofReal :=
  ext fun _ ↦ by simp

@[simp] theorem ofRealRCLike_one (𝕜 : Type*) [RCLike 𝕜] :
    ofRealRCLike 𝕜 (1 : SmoothMap T ℝ) = 1 :=
  ext fun _ ↦ by simp

@[simp] theorem ofRealRCLike_const (𝕜 : Type*) [RCLike 𝕜] (r : ℝ) :
    ofRealRCLike 𝕜 (const T r) = const T (algebraMap ℝ 𝕜 r) :=
  ext fun _ ↦ by simp [ofRealRCLike_apply, const_apply]

@[simp] theorem ofRealRCLike_zero (𝕜 : Type*) [RCLike 𝕜] :
    ofRealRCLike 𝕜 (0 : SmoothMap T ℝ) = 0 :=
  ext fun _ ↦ by simp

theorem ofRealRCLike_re_add_I_im {𝕜 : Type*} [RCLike 𝕜] (φ : SmoothMap T 𝕜) :
    ofRealRCLike 𝕜 φ.reRCLike + (RCLike.I : 𝕜) • ofRealRCLike 𝕜 φ.imRCLike = φ := by
  ext x; simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, ofRealRCLike_apply,
    reRCLike_apply, imRCLike_apply, RCLike.algebraMap_eq_ofReal, smul_eq_mul,
    mul_comm (RCLike.I : 𝕜)]
  exact RCLike.re_add_im (φ x)

theorem iteratedDeriv_ofRealRCLike (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) (φ : SmoothMap T ℝ) :
    (ofRealRCLike 𝕜 φ).iteratedDeriv k = ofRealRCLike 𝕜 (φ.iteratedDeriv k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ext_coe fun x ↦ ?_
    rw [iteratedDeriv_succ, ih, deriv_coe, ofRealRCLike_apply, iteratedDeriv_succ, deriv_coe]
    have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
    exact ((RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x hd).deriv

theorem smoothSeminorm_ofRealRCLike_le (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)] (k : ℕ)
    (φ : SmoothMap T ℝ) :
    smoothSeminorm T 𝕜 k (ofRealRCLike 𝕜 φ) ≤ smoothSeminorm T ℝ k φ := by
  rw [show smoothSeminorm T 𝕜 k (ofRealRCLike 𝕜 φ) =
      smoothSeminorm T 𝕜 0 ((ofRealRCLike 𝕜 φ).iteratedDeriv k) by
        rw [smoothSeminorm_iteratedDeriv, zero_add], iteratedDeriv_ofRealRCLike]
  refine (smoothSeminorm_le_iff (apply_nonneg _ _)).mpr fun x ↦ ?_
  rw [_root_.iteratedDeriv_zero, ofRealRCLike_apply, RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal, ← Real.norm_eq_abs]
  exact (norm_apply_le_smoothSeminorm_zero (φ.iteratedDeriv k) (x : AddCircle T)).trans_eq
    (by rw [smoothSeminorm_iteratedDeriv, zero_add])

theorem smoothSeminorm_reRCLike_le {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] (k : ℕ)
    (φ : SmoothMap T 𝕜) : smoothSeminorm T ℝ k φ.reRCLike ≤ smoothSeminorm T 𝕜 k φ := by
  have hiter : φ.reRCLike.iteratedDeriv k = (φ.iteratedDeriv k).reRCLike := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ext_coe fun x ↦ ?_
      rw [iteratedDeriv_succ, ih, deriv_coe, reRCLike_apply, iteratedDeriv_succ, deriv_coe]
      have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
      exact ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x hd).deriv
  rw [show smoothSeminorm T ℝ k φ.reRCLike = smoothSeminorm T ℝ 0 (φ.reRCLike.iteratedDeriv k)
      by rw [smoothSeminorm_iteratedDeriv, zero_add], hiter]
  refine (smoothSeminorm_le_iff (apply_nonneg _ _)).mpr fun x ↦ ?_
  rw [_root_.iteratedDeriv_zero, reRCLike_apply, Real.norm_eq_abs]
  exact (RCLike.abs_re_le_norm _).trans (by
    simpa [smoothSeminorm_iteratedDeriv] using
      norm_apply_le_smoothSeminorm_zero (φ.iteratedDeriv k) (x : AddCircle T))

theorem smoothSeminorm_imRCLike_le {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] (k : ℕ)
    (φ : SmoothMap T 𝕜) : smoothSeminorm T ℝ k φ.imRCLike ≤ smoothSeminorm T 𝕜 k φ := by
  have hiter : φ.imRCLike.iteratedDeriv k = (φ.iteratedDeriv k).imRCLike := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ext_coe fun x ↦ ?_
      rw [iteratedDeriv_succ, ih, deriv_coe, imRCLike_apply, iteratedDeriv_succ, deriv_coe]
      have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
      exact ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x hd).deriv
  rw [show smoothSeminorm T ℝ k φ.imRCLike = smoothSeminorm T ℝ 0 (φ.imRCLike.iteratedDeriv k)
      by rw [smoothSeminorm_iteratedDeriv, zero_add], hiter]
  refine (smoothSeminorm_le_iff (apply_nonneg _ _)).mpr fun x ↦ ?_
  rw [_root_.iteratedDeriv_zero, imRCLike_apply, Real.norm_eq_abs]
  exact (RCLike.abs_im_le_norm _).trans (by
    simpa [smoothSeminorm_iteratedDeriv] using
      norm_apply_le_smoothSeminorm_zero (φ.iteratedDeriv k) (x : AddCircle T))

/-- Continuity of `ofRealRCLike 𝕜 : SmoothMap T ℝ → SmoothMap T 𝕜` in the Fréchet topologies. -/
theorem continuous_ofRealRCLike (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)] :
    Continuous (ofRealRCLike (T := T) 𝕜) := by
  let L : SmoothMap T ℝ →ₛₗ[algebraMap ℝ 𝕜] SmoothMap T 𝕜 :=
    { toFun := ofRealRCLike 𝕜
      map_add' := fun η₁ η₂ ↦ by ext x; simp
      map_smul' := fun r η ↦ by
        ext x; simp [RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul] }
  let : RingHomIsometric (algebraMap ℝ 𝕜) :=
    ⟨fun {r} ↦ by rw [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs]⟩
  exact WithSeminorms.continuous_of_isBounded (withSeminorms_smoothSeminorm T ℝ)
    (withSeminorms_smoothSeminorm T 𝕜) L
    (Seminorm.IsBounded.of_real fun j ↦ ⟨{j}, 1, fun η ↦ by
      simp only [Finset.sup_singleton, one_mul, L, LinearMap.coe_mk, AddHom.coe_mk]
      exact smoothSeminorm_ofRealRCLike_le 𝕜 j η⟩)

end RCLikeBridges
end SmoothMap

/-! ### Zero-mode projection, mean-free projection, and `[RCLike 𝕜]` Fourier coefficients -/

section ProjectionsAndCoeffs
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

variable (T) in
/-- Zero-mode projection $\mathbb{P}_{=0} u = T_{u(1)}$ on `Distribution T 𝕜`. -/
def zeroModeProj (u : Distribution T 𝕜) : Distribution T 𝕜 := constDistribution T (u 1)

theorem zeroModeProj_def (u : Distribution T 𝕜) :
    zeroModeProj T u = constDistribution T (u 1) := by rfl

@[simp] theorem zeroModeProj_apply (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) :
    zeroModeProj T u φ = u 1 * ∫ x, φ x ∂haarAddCircle := by
  simp [zeroModeProj]

variable (T) in
/-- Mean-free projection $\mathbb{P}_{\neq 0} u = u - T_{u(1)}$ on `Distribution T 𝕜`. -/
def meanFreeProj (u : Distribution T 𝕜) : Distribution T 𝕜 := u - zeroModeProj T u

theorem meanFreeProj_def (u : Distribution T 𝕜) :
    meanFreeProj T u = u - zeroModeProj T u := by rfl

@[simp] theorem meanFreeProj_apply (u : Distribution T 𝕜) (φ : SmoothMap T 𝕜) :
    meanFreeProj T u φ = u φ - u 1 * ∫ x, φ x ∂haarAddCircle := by
  rw [meanFreeProj_def, Distribution.sub_apply, zeroModeProj_apply]

theorem meanFreeProj_apply_one (u : Distribution T 𝕜) : meanFreeProj T u 1 = 0 := by
  simp

@[simp] theorem zeroModeProj_zero : zeroModeProj T (0 : Distribution T 𝕜) = 0 :=
  Distribution.ext fun φ ↦ by simp [zeroModeProj_apply, Distribution.zero_apply]

@[simp] theorem meanFreeProj_zero : meanFreeProj T (0 : Distribution T 𝕜) = 0 :=
  Distribution.ext fun φ ↦ by simp [meanFreeProj_apply, Distribution.zero_apply]

theorem meanFreeProj_add (u v : Distribution T 𝕜) :
    meanFreeProj T (u + v) = meanFreeProj T u + meanFreeProj T v :=
  Distribution.ext fun φ ↦ by simp [Distribution.add_apply]; ring

theorem meanFreeProj_neg (u : Distribution T 𝕜) :
    meanFreeProj T (-u) = -meanFreeProj T u :=
  Distribution.ext fun φ ↦ by simp [Distribution.neg_apply]; ring

theorem meanFreeProj_sub (u v : Distribution T 𝕜) :
    meanFreeProj T (u - v) = meanFreeProj T u - meanFreeProj T v :=
  Distribution.ext fun φ ↦ by simp [Distribution.sub_apply]; ring

theorem meanFreeProj_smul (c : 𝕜) (u : Distribution T 𝕜) :
    meanFreeProj T (c • u) = c • meanFreeProj T u :=
  Distribution.ext fun φ ↦ by simp [Distribution.smul_apply]; ring

@[simp] theorem meanFreeProj_constDistribution (c : 𝕜) :
    meanFreeProj T (constDistribution T c) = 0 :=
  Distribution.ext fun φ ↦ by simp [Distribution.zero_apply]

@[simp] theorem meanFreeProj_idem (u : Distribution T 𝕜) :
    meanFreeProj T (meanFreeProj T u) = meanFreeProj T u :=
  Distribution.ext fun φ ↦ by simp

theorem continuous_zeroModeProj :
    Continuous (zeroModeProj T : Distribution T 𝕜 → Distribution T 𝕜) := by
  refine WeakDual.continuous_of_continuous_eval fun φ ↦ ?_
  have h : (fun u : Distribution T 𝕜 ↦ zeroModeProj T u φ) =
      fun u ↦ u 1 * ∫ x, φ x ∂haarAddCircle := funext fun u ↦ zeroModeProj_apply u φ
  rw [h]; exact (WeakDual.eval_continuous (1 : SmoothMap T 𝕜)).mul continuous_const

theorem continuous_meanFreeProj :
    Continuous (meanFreeProj T : Distribution T 𝕜 → Distribution T 𝕜) := by
  have h : (meanFreeProj T : Distribution T 𝕜 → Distribution T 𝕜) = fun u ↦ u - zeroModeProj T u :=
    funext meanFreeProj_def
  rw [h]; exact continuous_id.sub continuous_zeroModeProj

/-- `[RCLike 𝕜]`-uniform distributional Fourier coefficient $\widehat{u}(n) \in \mathbb{C}$ of
`u : Distribution T 𝕜`, specializing to `distribFourierCoeff` for `ℝ` and `distribFourierCoeffℂ`
for `ℂ`. -/
def distribFourierCoeffRCLike (u : Distribution T 𝕜) (n : ℤ) : ℂ :=
  RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n))) -
    Complex.I * RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n)))

theorem distribFourierCoeffRCLike_def (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike u n =
      RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n))) -
        Complex.I * RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n))) := by
  rfl

@[simp] theorem distribFourierCoeffRCLike_real (u : Distribution T ℝ) (n : ℤ) :
    distribFourierCoeffRCLike u n = distribFourierCoeff u n := by
  simp [distribFourierCoeffRCLike_def, distribFourierCoeff_def]

@[simp] theorem distribFourierCoeffRCLike_complex (u : Distribution T ℂ) (n : ℤ) :
    distribFourierCoeffRCLike u n = distribFourierCoeffℂ u n := by
  simp only [distribFourierCoeffRCLike_def, SmoothMap.ofRealRCLike_complex,
    RCLike.map_same_eq_id, ContinuousLinearMap.id_apply, distribFourierCoeffℂ_def]
  rw [← SmoothMap.ofReal_cosChar_sub_I_sinChar T n, map_sub, map_smul, smul_eq_mul]

@[simp] theorem distribFourierCoeffRCLike_zero_dist (n : ℤ) :
    distribFourierCoeffRCLike (0 : Distribution T 𝕜) n = 0 := by
  simp [distribFourierCoeffRCLike_def, Distribution.zero_apply]

theorem distribFourierCoeffRCLike_add (u v : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (u + v) n =
      distribFourierCoeffRCLike u n + distribFourierCoeffRCLike v n := by
  simp only [distribFourierCoeffRCLike_def, Distribution.add_apply, map_add]; ring

theorem distribFourierCoeffRCLike_neg_dist (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (-u) n = -distribFourierCoeffRCLike u n := by
  simp only [distribFourierCoeffRCLike_def, Distribution.neg_apply, map_neg]; ring

theorem distribFourierCoeffRCLike_sub (u v : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (u - v) n =
      distribFourierCoeffRCLike u n - distribFourierCoeffRCLike v n := by
  simp only [distribFourierCoeffRCLike_def, Distribution.sub_apply, map_sub]; ring

theorem distribFourierCoeffRCLike_smul (c : 𝕜) (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (c • u) n = RCLike.map 𝕜 ℂ c * distribFourierCoeffRCLike u n := by
  simp only [distribFourierCoeffRCLike_def, Distribution.smul_apply, rclikeMap_mul]; ring

@[simp] theorem distribFourierCoeffRCLike_zero_mode (u : Distribution T 𝕜) :
    distribFourierCoeffRCLike u 0 = RCLike.map 𝕜 ℂ (u 1) := by
  have hc0 : SmoothMap.cosChar T 0 = 1 := SmoothMap.ext_coe fun _ ↦ by simp
  have hs0 : SmoothMap.sinChar T 0 = 0 := SmoothMap.ext_coe fun _ ↦ by simp
  simp [distribFourierCoeffRCLike_def, hc0, hs0]

private theorem integral_cosChar_sinChar_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ x, SmoothMap.cosChar T n x ∂haarAddCircle = 0) ∧
      (∫ x, SmoothMap.sinChar T n x ∂haarAddCircle = 0) := by
  have h0 := congr_fun (fourierCoeff_const (T := T) (1 : ℂ)) (-n)
  rw [Pi.single_eq_of_ne (neg_ne_zero.mpr hn)] at h0
  have hfc : fourierCoeff (fun _ : AddCircle T ↦ (1 : ℂ)) (-n) =
      ∫ x : AddCircle T, fourier n x ∂haarAddCircle := by
    simp [fourierCoeff]
  have hint : ∫ x : AddCircle T, fourier n x ∂haarAddCircle = 0 := hfc.symm.trans h0
  have hre : (∫ x : AddCircle T, fourier n x ∂haarAddCircle).re = 0 := by
    rw [hint, Complex.zero_re]
  have him : (∫ x : AddCircle T, fourier n x ∂haarAddCircle).im = 0 := by
    rw [hint, Complex.zero_im]
  have hf_int : Integrable (fourier n : AddCircle T → ℂ) haarAddCircle :=
    (fourier n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre_eq : ∫ x, SmoothMap.cosChar T n x ∂haarAddCircle =
      ∫ x : AddCircle T, (fourier n x).re ∂haarAddCircle := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    dsimp only; rw [SmoothMap.cosChar_coe, fourier_coe_apply,
      show 2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑T =
        ((2 * Real.pi * n * x / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him_eq : ∫ x, SmoothMap.sinChar T n x ∂haarAddCircle =
      ∫ x : AddCircle T, (fourier n x).im ∂haarAddCircle := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    dsimp only; rw [SmoothMap.sinChar_coe, fourier_coe_apply,
      show 2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑T =
        ((2 * Real.pi * n * x / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hc_re : ∫ x : AddCircle T, (fourier n x).re ∂haarAddCircle =
      (∫ x : AddCircle T, fourier n x ∂haarAddCircle).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hf_int
  have hc_im : ∫ x : AddCircle T, (fourier n x).im ∂haarAddCircle =
      (∫ x : AddCircle T, fourier n x ∂haarAddCircle).im := by
    simpa only [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm hf_int
  exact ⟨hre_eq.trans (hc_re.trans hre), him_eq.trans (hc_im.trans him)⟩

@[simp] theorem distribFourierCoeffRCLike_constDistribution (c : 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (constDistribution T c) n =
      if n = 0 then RCLike.map 𝕜 ℂ c else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [distribFourierCoeffRCLike_zero_mode]
  · simp only [hn, ↓reduceIte, distribFourierCoeffRCLike_def, constDistribution_apply]
    have hc : (fun x : AddCircle T ↦
        SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) x) =
        fun x ↦ RCLike.ofRealCLM (SmoothMap.cosChar T n x) :=
      funext fun _ ↦ by simp [RCLike.algebraMap_eq_ofReal]
    have hs : (fun x : AddCircle T ↦
        SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) x) =
        fun x ↦ RCLike.ofRealCLM (SmoothMap.sinChar T n x) :=
      funext fun _ ↦ by simp [RCLike.algebraMap_eq_ofReal]
    rw [hc, hs, (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (SmoothMap.cosChar T n).integrable,
      (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (SmoothMap.sinChar T n).integrable,
      (integral_cosChar_sinChar_eq_zero hn).1, (integral_cosChar_sinChar_eq_zero hn).2]
    simp

@[simp] theorem distribFourierCoeffRCLike_zeroModeProj (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (zeroModeProj T u) n =
      if n = 0 then distribFourierCoeffRCLike u 0 else 0 := by
  simp [zeroModeProj_def]

@[simp] theorem distribFourierCoeffRCLike_meanFreeProj (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (meanFreeProj T u) n =
      if n = 0 then 0 else distribFourierCoeffRCLike u n := by
  rw [meanFreeProj_def, distribFourierCoeffRCLike_sub, distribFourierCoeffRCLike_zeroModeProj]
  split_ifs with hξ
  · simp [hξ]
  · simp

@[simp] theorem distribFourierCoeffRCLike_distribDeriv (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (distribDeriv u) n =
      (2 * Real.pi * Complex.I * n / T) * distribFourierCoeffRCLike u n := by
  have hc_deriv : (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n)).deriv =
      (-(2 * Real.pi * n / T) : ℝ) • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) := by
    refine SmoothMap.ext_coe fun x ↦ ?_
    rw [SmoothMap.deriv_coe, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply]
    have hfun : (fun y : ℝ ↦ SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) (y : AddCircle T)) =
        fun y : ℝ ↦ RCLike.ofRealCLM (Real.cos (2 * Real.pi * n * y / T)) :=
      funext fun _ ↦ by simp [RCLike.algebraMap_eq_ofReal]
    rw [hfun]
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * n * y / T) (2 * Real.pi * n * 1 / T) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi * n)).div_const T
    have hderiv : _root_.deriv (fun y : ℝ ↦ RCLike.ofRealCLM (K := 𝕜)
        (Real.cos (2 * Real.pi * n * y / T))) x =
        (RCLike.ofRealCLM (K := 𝕜))
          (-Real.sin (2 * Real.pi * n * x / T) * (2 * Real.pi * n * 1 / T)) :=
      ((RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x
        ((Real.hasDerivAt_cos _).comp x hlin)).deriv
    rw [hderiv, RCLike.ofRealCLM_apply, RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]
    simp only [SmoothMap.sinChar_coe, mul_one]; push_cast; ring
  have hs_deriv : (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n)).deriv =
      (2 * Real.pi * n / T : ℝ) • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) := by
    refine SmoothMap.ext_coe fun x ↦ ?_
    rw [SmoothMap.deriv_coe, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply]
    have hfun : (fun y : ℝ ↦ SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) (y : AddCircle T)) =
        fun y : ℝ ↦ RCLike.ofRealCLM (Real.sin (2 * Real.pi * n * y / T)) :=
      funext fun _ ↦ by simp [RCLike.algebraMap_eq_ofReal]
    rw [hfun]
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * n * y / T) (2 * Real.pi * n * 1 / T) x :=
      ((hasDerivAt_id x).const_mul (2 * Real.pi * n)).div_const T
    have hderiv : _root_.deriv (fun y : ℝ ↦ RCLike.ofRealCLM (K := 𝕜)
        (Real.sin (2 * Real.pi * n * y / T))) x =
        (RCLike.ofRealCLM (K := 𝕜))
          (Real.cos (2 * Real.pi * n * x / T) * (2 * Real.pi * n * 1 / T)) :=
      ((RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt x
        ((Real.hasDerivAt_sin _).comp x hlin)).deriv
    rw [hderiv, RCLike.ofRealCLM_apply, RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]
    simp only [SmoothMap.cosChar_coe, mul_one]; push_cast; ring
  rw [distribFourierCoeffRCLike_def, distribDeriv_apply, distribDeriv_apply, hc_deriv, hs_deriv,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
    map_smul, map_neg, map_neg, smul_eq_mul, smul_eq_mul,
    rclikeMap_mul, rclikeMap_mul, rclikeMap_algebraMap, rclikeMap_algebraMap,
    distribFourierCoeffRCLike_def]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

@[simp] theorem distribFourierCoeffRCLike_distribIteratedDeriv (k : ℕ) (u : Distribution T 𝕜)
    (n : ℤ) :
    distribFourierCoeffRCLike (distribIteratedDeriv k u) n =
      (2 * Real.pi * Complex.I * n / T) ^ k * distribFourierCoeffRCLike u n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [distribIteratedDeriv_succ, distribFourierCoeffRCLike_distribDeriv, ih, pow_succ']; ring

@[simp] theorem distribFourierCoeffRCLike_ofIntegrable {f : AddCircle T → 𝕜}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    distribFourierCoeffRCLike (ofIntegrable f hf) n =
      fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (f x)) n := by
  rw [distribFourierCoeffRCLike_def, ofIntegrable_apply, ofIntegrable_apply]
  have heq : (fun x : AddCircle T ↦ fourier (-n) x • RCLike.map 𝕜 ℂ (f x)) =
      fun x ↦ RCLike.map 𝕜 ℂ (f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) x) -
        Complex.I * RCLike.map 𝕜 ℂ (f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) x) := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [smul_eq_mul, fourier_coe_apply]
    have hexp : fourier (-n) (y : AddCircle T) =
        (SmoothMap.cosChar T n (y : AddCircle T) : ℂ) -
          Complex.I * (SmoothMap.sinChar T n (y : AddCircle T) : ℂ) := by
      simpa [SmoothMap.ofReal_apply, SmoothMap.fourierChar_apply] using
        (congr_arg (· (y : AddCircle T)) (SmoothMap.ofReal_cosChar_sub_I_sinChar T n)).symm
    rw [fourier_coe_apply] at hexp
    rw [hexp, rclikeMap_mul, rclikeMap_mul, SmoothMap.ofRealRCLike_apply,
      SmoothMap.ofRealRCLike_apply, rclikeMap_algebraMap, rclikeMap_algebraMap]
    ring
  have hf_cos : Integrable
      (fun x : AddCircle T ↦ f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) x)
      haarAddCircle := by
    have hcomm : (fun x ↦ f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) x) =
        fun x ↦ SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) x * f x :=
      funext fun _ ↦ mul_comm _ _
    rw [hcomm]; exact hf.bdd_mul
      (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n)).continuous.aestronglyMeasurable
      (Eventually.of_forall (norm_apply_le_smoothSeminorm_zero _))
  have hf_sin : Integrable
      (fun x : AddCircle T ↦ f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) x)
      haarAddCircle := by
    have hcomm : (fun x ↦ f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) x) =
        fun x ↦ SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) x * f x :=
      funext fun _ ↦ mul_comm _ _
    rw [hcomm]; exact hf.bdd_mul
      (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n)).continuous.aestronglyMeasurable
      (Eventually.of_forall (norm_apply_le_smoothSeminorm_zero _))
  have hc_int : Integrable (fun x : AddCircle T ↦
      RCLike.map 𝕜 ℂ (f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n) x))
      haarAddCircle := (RCLike.map 𝕜 ℂ).integrable_comp hf_cos
  have hs_int : Integrable (fun x : AddCircle T ↦
      Complex.I * RCLike.map 𝕜 ℂ (f x * SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) x))
      haarAddCircle := ((RCLike.map 𝕜 ℂ).integrable_comp hf_sin).const_mul Complex.I
  change _ = ∫ x, fourier (-n) x • RCLike.map 𝕜 ℂ (f x) ∂haarAddCircle
  simp_rw [heq]
  rw [integral_sub hc_int hs_int, integral_const_mul,
    ← (RCLike.map 𝕜 ℂ).integral_comp_comm hf_cos, ← (RCLike.map 𝕜 ℂ).integral_comp_comm hf_sin]

@[simp] theorem distribFourierCoeffRCLike_ofSmoothMap (ψ : SmoothMap T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike (ofSmoothMap ψ) n =
      fourierCoeff (fun x ↦ RCLike.map 𝕜 ℂ (ψ x)) n := by
  rw [ofSmoothMap_def, distribFourierCoeffRCLike_ofIntegrable]

/-- Recover evaluations of `u : Distribution T 𝕜` on `cosChar T n` and `sinChar T n` from
`distribFourierCoeffRCLike u (±n)`. -/
theorem cos_sin_eval_of_distribFourierCoeffRCLike (u : Distribution T 𝕜) (n : ℤ) :
    RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n))) =
        (distribFourierCoeffRCLike u n + distribFourierCoeffRCLike u (-n)) / 2 ∧
      RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n))) =
        (distribFourierCoeffRCLike u (-n) - distribFourierCoeffRCLike u n) / (2 * Complex.I) := by
  have hcos : SmoothMap.cosChar T (-n) = SmoothMap.cosChar T n := SmoothMap.ext_coe fun x ↦ by
    simp only [SmoothMap.cosChar_coe, Int.cast_neg]
    rw [show 2 * Real.pi * -(n : ℝ) * x / T = -(2 * Real.pi * n * x / T) by ring, Real.cos_neg]
  have hsin : SmoothMap.sinChar T (-n) = -SmoothMap.sinChar T n := SmoothMap.ext_coe fun x ↦ by
    simp only [SmoothMap.sinChar_coe, IsNegApply.neg_apply, Int.cast_neg]
    rw [show 2 * Real.pi * -(n : ℝ) * x / T = -(2 * Real.pi * n * x / T) by ring, Real.sin_neg]
  have hofneg : SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T (-n)) =
      -SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) := by
    rw [hsin]; ext x; simp
  have hu_pos : distribFourierCoeffRCLike u n =
      RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n))) -
        Complex.I * RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n))) := rfl
  have hu_neg : distribFourierCoeffRCLike u (-n) =
      RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n))) +
        Complex.I * RCLike.map 𝕜 ℂ (u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n))) := by
    rw [distribFourierCoeffRCLike_def, hcos, hofneg, map_neg, map_neg]; ring
  rw [hu_pos, hu_neg]
  constructor
  · ring
  · have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]; ring

/-- Conjugate symmetry $\widehat{u}(-n) = \overline{\widehat{u}(n)}$ whenever `(RCLike.I : 𝕜) = 0`
(covering `𝕜 = ℝ`). -/
theorem distribFourierCoeffRCLike_neg_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0)
    (u : Distribution T 𝕜) (n : ℤ) :
    distribFourierCoeffRCLike u (-n) = starRingEnd ℂ (distribFourierCoeffRCLike u n) := by
  have him : ∀ z : 𝕜, RCLike.im z = 0 := RCLike.im_eq_zero hI
  have hcos : SmoothMap.cosChar T (-n) = SmoothMap.cosChar T n := SmoothMap.ext_coe fun x ↦ by
    simp only [SmoothMap.cosChar_coe, Int.cast_neg]
    rw [show 2 * Real.pi * -(n : ℝ) * x / T = -(2 * Real.pi * n * x / T) by ring, Real.cos_neg]
  have hsin : SmoothMap.sinChar T (-n) = -SmoothMap.sinChar T n := SmoothMap.ext_coe fun x ↦ by
    simp only [SmoothMap.sinChar_coe, IsNegApply.neg_apply, Int.cast_neg]
    rw [show 2 * Real.pi * -(n : ℝ) * x / T = -(2 * Real.pi * n * x / T) by ring, Real.sin_neg]
  have hofneg : SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T (-n)) =
      -SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n) := by
    rw [hsin]; ext x; simp
  have hmap_real : ∀ z : 𝕜, RCLike.map 𝕜 ℂ z = (RCLike.re z : ℂ) := fun z ↦ by
    rw [RCLike.map_apply, him z]; simp
  rw [distribFourierCoeffRCLike_def, hcos, hofneg, map_neg, map_neg, distribFourierCoeffRCLike_def]
  simp_rw [hmap_real]
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Injectivity of `distribFourierCoeffRCLike` on `Distribution T 𝕜`. -/
theorem distribFourierCoeffRCLike_injective :
    Function.Injective (distribFourierCoeffRCLike (T := T) (𝕜 := 𝕜)) := by
  intro u v h
  refine Distribution.ext fun φ ↦ ?_
  have hreal : ∀ ψ : SmoothMap T ℝ,
      u (SmoothMap.ofRealRCLike 𝕜 ψ) = v (SmoothMap.ofRealRCLike 𝕜 ψ) := by
    intro ψ
    have h0 : u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T 1)) =
        v (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T 1)) := by
      have h1 := congr_fun h 0
      simp only [distribFourierCoeffRCLike_zero_mode] at h1
      have heq1 : SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T (1 : ℝ)) = 1 := by ext x; simp
      rw [heq1]; exact rclikeMap_injective h1
    have hcos_eq : ∀ n : ℤ,
        u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n)) =
          v (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T n)) := fun n ↦ by
      apply rclikeMap_injective
      rw [(cos_sin_eval_of_distribFourierCoeffRCLike u n).1,
        (cos_sin_eval_of_distribFourierCoeffRCLike v n).1, congr_fun h n, congr_fun h (-n)]
    have hsin_eq : ∀ n : ℤ,
        u (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n)) =
          v (SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T n)) := fun n ↦ by
      apply rclikeMap_injective
      rw [(cos_sin_eval_of_distribFourierCoeffRCLike u n).2,
        (cos_sin_eval_of_distribFourierCoeffRCLike v n).2, congr_fun h n, congr_fun h (-n)]
    have hpart : ∀ N : ℕ, u (SmoothMap.ofRealRCLike 𝕜 (ψ.realPartialSum N)) =
        v (SmoothMap.ofRealRCLike 𝕜 (ψ.realPartialSum N)) := fun N ↦ by
      rw [SmoothMap.realPartialSum_eq_cosChar_sinChar]
      have hlin : SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T (fourierCoeff (⇑ψ.ofReal) 0).re +
          ∑ m ∈ Finset.Icc 1 N,
            ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) • SmoothMap.cosChar T m -
              (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) • SmoothMap.sinChar T m)) =
          (fourierCoeff (⇑ψ.ofReal) 0).re • SmoothMap.ofRealRCLike 𝕜 (SmoothMap.const T 1) +
            ∑ m ∈ Finset.Icc 1 N,
              ((2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).re) •
                  SmoothMap.ofRealRCLike 𝕜 (SmoothMap.cosChar T m) -
                (2 * (fourierCoeff (⇑ψ.ofReal) (m : ℤ)).im) •
                  SmoothMap.ofRealRCLike 𝕜 (SmoothMap.sinChar T m)) := by
        ext x
        simp only [IsAddApply.add_apply, SmoothMap.ofRealRCLike_apply, SmoothMap.const_apply,
          IsSMulApply.smul_apply, RCLike.real_smul_eq_coe_mul]
        rw [smoothMap_finset_sum_apply, smoothMap_finset_sum_apply]
        simp only [IsSubApply.sub_apply, IsSMulApply.smul_apply, SmoothMap.ofRealRCLike_apply,
          smul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal, map_add, map_sum,
          map_sub, map_mul, map_ofNat, map_one, mul_one]
      rw [hlin, map_add, map_add]
      congr 1
      · rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smul, h0]
      · rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_sub, map_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_smul, map_smul, map_smul,
          hcos_eq m, hsin_eq m]
    have hcont := SmoothMap.continuous_ofRealRCLike (T := T) 𝕜
    have hlim_u := ((map_continuous u).tendsto _).comp
      ((hcont.tendsto ψ).comp ψ.tendsto_realPartialSum)
    have hlim_v := ((map_continuous v).tendsto _).comp
      ((hcont.tendsto ψ).comp ψ.tendsto_realPartialSum)
    exact tendsto_nhds_unique hlim_u (hlim_v.congr fun N ↦ (hpart N).symm)
  conv_lhs => rw [← SmoothMap.ofRealRCLike_re_add_I_im φ]
  conv_rhs => rw [← SmoothMap.ofRealRCLike_re_add_I_im φ]
  rw [map_add, map_add, map_smul, map_smul, hreal φ.reRCLike, hreal φ.imRCLike]

end ProjectionsAndCoeffs

end AddCircle
end
