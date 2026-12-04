/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

/-!
# Archimedean Characters, Power Paths, and Multiplicative Directional Derivatives

This module provides the archimedean algebraic and differential foundations for multiplicative
directional derivatives on the infinite adele ring `mixedSpace K` of a number field `K`, proved
under standard Lean axioms:

## Main definitions

* `PaperLib.NumberField.AdelicTheta.standardArchTrace`: the standard `ℝ`-linear archimedean
  trace functional `Λ(u) = ∑_{w real} u_w + ∑_{w complex} 2 Re(u_w)` on `mixedSpace K`.
* `PaperLib.NumberField.AdelicTheta.archAddChar` and
  `PaperLib.NumberField.AdelicTheta.standardArchChar`: unitary additive characters
  `u ↦ exp (2πi Λ(u))` on `mixedSpace K`.
* `PaperLib.NumberField.AdelicTheta.mulLeftCLM`,
  `PaperLib.NumberField.AdelicTheta.mulBilinCLM`, and
  `PaperLib.NumberField.AdelicTheta.mulLeftCLE`: continuous `ℝ`-linear and `ℝ`-bilinear
  multiplication operators on `mixedSpace K`.
* `PaperLib.NumberField.AdelicTheta.archPowerPath`,
  `PaperLib.NumberField.AdelicTheta.archPowerPathDerivAtOne`, and
  `PaperLib.NumberField.AdelicTheta.archPowerPathExponent`: coordinatewise power paths
  `t ↦ (t ^ c_w)_{w ∣ ∞}`, their tangent vectors at `t = 1`, and logarithmic norm exponents
  `∑_w m_w c_w`.
* `PaperLib.NumberField.AdelicTheta.archDirectionalDerivRCLM` and
  `PaperLib.NumberField.AdelicTheta.archDirectionalDerivCLM`: the multiplicative directional
  derivative `f ↦ (y ↦ fderiv ℝ f y (v * y))` on `𝓢(mixedSpace K, ℂ)`.

## Main results

* `PaperLib.NumberField.AdelicTheta.standardArchTrace_mixedEmbedding`: on `mixedEmbedding K x`,
  `standardArchTrace K` recovers the field trace `Algebra.trace ℚ K x`.
* `PaperLib.NumberField.AdelicTheta.norm_archAddChar` and
  `PaperLib.NumberField.AdelicTheta.continuous_archAddChar`: unitarity and continuity of
  archimedean additive characters.
* `PaperLib.NumberField.AdelicTheta.norm_mul_le_mixedSpace` and
  `PaperLib.NumberField.AdelicTheta.opNorm_mulLeftCLM_le`: submultiplicativity of the sup norm on
  `mixedSpace K` and the resulting operator norm bound.
* `PaperLib.NumberField.AdelicTheta.mixedEmbedding_norm_archPowerPath`,
  `PaperLib.NumberField.AdelicTheta.coe_ideleNorm_ofInfinite_archPowerPath`,
  `PaperLib.NumberField.AdelicTheta.hasDerivAt_archPowerPath`, and
  `PaperLib.NumberField.AdelicTheta.archPowerPathExponent_const_one`: norm formulas, idele-norm
  compatibility, and `C^1` differentiability of coordinatewise power paths.
* `PaperLib.NumberField.AdelicTheta.hasDerivAt_schwartz_comp_path_one` and
  `PaperLib.NumberField.AdelicTheta.hasDerivAt_schwartz_comp_path`: chain rules relating
  differentiable paths in `mixedSpace K` to `archDirectionalDerivCLM`.

## References

* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics, vol. 186, Springer, New York, 1999. DOI: `10.1007/978-1-4757-3085-2`.
* A. Weil, *Basic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 144,
  Springer-Verlag, Berlin, 1967. DOI: `10.1007/978-1-4612-9834-2`.
* J. T. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in *Algebraic Number
  Theory* (J. W. S. Cassels and A. Fröhlich, eds.), Academic Press, 1967, pp. 305–347.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. **127** (2005), 519–595. DOI: `10.1215/s0012-7094-04-12734-4`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Measure NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Topology
open scoped NNReal Real SchwartzMap

namespace PaperLib.NumberField.AdelicTheta

/-- Classical `Fintype` instance on real infinite places of `K`. -/
noncomputable local instance instFintypeIsRealArch {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsReal w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `K`. -/
noncomputable local instance instFintypeIsComplexArch {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // IsComplex w} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

variable {K : Type*} [Field K] [NumberField K]

/-! ### Archimedean Trace Functional and Additive Character -/

section ArchimedeanCharacter

variable (K)

/-- The standard `ℝ`-linear archimedean trace functional on `mixedSpace K`:
`Λ(u) = ∑_{w real} u_w + ∑_{w complex} 2 Re(u_w)`.
On the image of `x ∈ K` under `mixedEmbedding K`, this equals `Algebra.trace ℚ K x`. -/
@[expose] def standardArchTrace : mixedSpace K →L[ℝ] ℝ :=
  (∑ w : {w : InfinitePlace K // IsReal w},
      ContinuousLinearMap.proj (R := ℝ) w ∘L ContinuousLinearMap.fst ℝ _ _) +
  (∑ w : {w : InfinitePlace K // IsComplex w},
      (2 : ℝ) • (Complex.reCLM ∘L ContinuousLinearMap.proj (R := ℝ) w ∘L
        ContinuousLinearMap.snd ℝ _ _))

/-- Evaluation of `standardArchTrace K` in coordinates. -/
theorem standardArchTrace_apply (u : mixedSpace K) :
    standardArchTrace K u =
      (∑ w : {w : InfinitePlace K // IsReal w}, u.fst w) +
      ∑ w : {w : InfinitePlace K // IsComplex w}, 2 * (u.snd w).re := by
  simp [standardArchTrace, sum_apply]

/-- On the diagonal image of `x ∈ K`, `standardArchTrace K` recovers the global trace
`Algebra.trace ℚ K x`. -/
theorem standardArchTrace_mixedEmbedding (x : K) :
    standardArchTrace K (mixedEmbedding K x) = (Algebra.trace ℚ K x : ℝ) := by
  have h := TauCeti.NumberField.mixedEmbedding.mixedInner_mixedEmbedding_traceToEuclidean x 1
  rw [mul_one] at h
  rw [← h, TauCeti.NumberField.mixedEmbedding.mixedInner_def, standardArchTrace_apply]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [mul_comm]

variable {K}

/-- The unitary additive character `ψ_Λ(u) = exp (2πi Λ(u))` associated to any continuous
`ℝ`-linear functional `Λ : mixedSpace K →L[ℝ] ℝ`. -/
def archAddChar (Λ : mixedSpace K →L[ℝ] ℝ) : AddChar (mixedSpace K) ℂ where
  toFun u := Complex.exp (2 * Real.pi * Complex.I * (Λ u : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, Complex.ofReal_add, mul_add, Complex.exp_add]

omit [NumberField K] in
/-- Definitional formula for `archAddChar`. -/
theorem archAddChar_def (Λ : mixedSpace K →L[ℝ] ℝ) (u : mixedSpace K) :
    archAddChar Λ u = Complex.exp (2 * Real.pi * Complex.I * (Λ u : ℂ)) := by
  simp only [archAddChar]
  rfl

omit [NumberField K] in
/-- Evaluating `archAddChar Λ` at `u` gives `exp (2πi Λ(u))`. -/
theorem archAddChar_apply (Λ : mixedSpace K →L[ℝ] ℝ) (u : mixedSpace K) :
    archAddChar Λ u = Complex.exp (2 * Real.pi * Complex.I * (Λ u : ℂ)) := by
  rw [archAddChar_def]

omit [NumberField K] in
/-- The archimedean character `archAddChar Λ` takes values on the unit circle. -/
@[simp, grind =]
theorem norm_archAddChar (Λ : mixedSpace K →L[ℝ] ℝ) (u : mixedSpace K) :
    ‖archAddChar Λ u‖ = 1 := by
  rw [archAddChar_apply]
  have h :
      (2 * Real.pi * Complex.I * (Λ u : ℂ)) = ((2 * Real.pi * Λ u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

omit [NumberField K] in
/-- The archimedean character `archAddChar Λ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archAddChar (Λ : mixedSpace K →L[ℝ] ℝ) : Continuous (archAddChar Λ) := by
  change Continuous (fun u : mixedSpace K ↦ Complex.exp (2 * Real.pi * Complex.I * (Λ u : ℂ)))
  fun_prop

variable (K) in
/-- The standard archimedean additive character `ψ_∞(u) = exp (2πi Λ_∞(u))` on `mixedSpace K`. -/
@[expose] def standardArchChar : AddChar (mixedSpace K) ℂ :=
  archAddChar (standardArchTrace K)

/-- Evaluating `standardArchChar K` at `u` gives `exp (2πi Λ_∞(u))`. -/
theorem standardArchChar_apply (u : mixedSpace K) :
    standardArchChar K u =
      Complex.exp (2 * Real.pi * Complex.I * (standardArchTrace K u : ℂ)) := by
  rw [standardArchChar, archAddChar_apply]

/-- The standard archimedean character `standardArchChar K` takes values on the unit circle. -/
@[simp, grind =]
theorem norm_standardArchChar (u : mixedSpace K) : ‖standardArchChar K u‖ = 1 :=
  norm_archAddChar (standardArchTrace K) u

end ArchimedeanCharacter

/-! ### Multiplicative Norm Bounds and Continuous Bilinear Multiplication -/

section MixedSpaceAlgebra

/-- Multiplication on `mixedSpace K` is submultiplicative for the product sup norm:
`‖x * y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_mul_le_mixedSpace (x y : mixedSpace K) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_eq_sup'_normAtPlace]
  refine Finset.sup'_le _ _ fun w _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul
    (by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun v ↦ normAtPlace v x) (Finset.mem_univ w))
    (by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun v ↦ normAtPlace v y) (Finset.mem_univ w))
    (normAtPlace_nonneg w y) (norm_nonneg x)

/-- Left multiplication by `a : mixedSpace K` as a continuous `ℝ`-linear map. -/
def mulLeftCLM (a : mixedSpace K) : mixedSpace K →L[ℝ] mixedSpace K :=
  (Algebra.lmul ℝ (mixedSpace K) a).mkContinuous ‖a‖ (norm_mul_le_mixedSpace a)

/-- Pointwise evaluation of `mulLeftCLM a`. -/
@[simp, grind =]
theorem mulLeftCLM_apply (a x : mixedSpace K) : mulLeftCLM a x = a * x := by
  rw [mulLeftCLM]
  rfl

/-- The operator norm of `mulLeftCLM a` is bounded by `‖a‖`. -/
theorem opNorm_mulLeftCLM_le (a : mixedSpace K) : ‖mulLeftCLM a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_mul_le_mixedSpace a)

/-- The bilinear multiplication map `(x, y) ↦ x * y` on `mixedSpace K` as a continuous
`ℝ`-bilinear map. -/
def mulBilinCLM : mixedSpace K →L[ℝ] mixedSpace K →L[ℝ] mixedSpace K :=
  (Algebra.lmul ℝ (mixedSpace K)).toLinearMap.mkContinuous₂ 1 fun x y ↦ by
    simpa [one_mul] using norm_mul_le_mixedSpace x y

/-- Pointwise evaluation of `mulBilinCLM`. -/
@[simp, grind =]
theorem mulBilinCLM_apply (x y : mixedSpace K) : mulBilinCLM x y = x * y := by
  rw [mulBilinCLM]
  rfl

/-- Left multiplication by a unit `u : (mixedSpace K)ˣ` as a continuous `ℝ`-linear
equivalence. -/
def mulLeftCLE (u : (mixedSpace K)ˣ) : mixedSpace K ≃L[ℝ] mixedSpace K :=
  (u.mulLeftLinearEquiv ℝ (mixedSpace K)).toContinuousLinearEquiv

/-- Forward evaluation of `mulLeftCLE u`. -/
@[simp, grind =]
theorem mulLeftCLE_apply (u : (mixedSpace K)ˣ) (x : mixedSpace K) :
    mulLeftCLE u x = (u : mixedSpace K) * x := by
  rw [mulLeftCLE]
  rfl

/-- Inverse evaluation of `mulLeftCLE u`. -/
@[simp, grind =]
theorem mulLeftCLE_symm_apply (u : (mixedSpace K)ˣ) (x : mixedSpace K) :
    (mulLeftCLE u).symm x = ((u⁻¹ : (mixedSpace K)ˣ) : mixedSpace K) * x := by
  rw [mulLeftCLE]
  rfl

end MixedSpaceAlgebra

/-! ### Concrete One-Parameter Archimedean Idele Paths -/

section PowerPaths

/-- The coordinatewise power path `γ_c(t) = (t ^ c_w)_{w ∣ ∞}` in `mixedSpace K`,
defined for `t : ℝ` (with positive real values for `t > 0`). -/
@[expose] def archPowerPath (c : InfinitePlace K → ℝ) (t : ℝ) : mixedSpace K :=
  (fun w : {w : InfinitePlace K // IsReal w} ↦ t ^ c w.val,
   fun w : {w : InfinitePlace K // IsComplex w} ↦ ((t ^ c w.val : ℝ) : ℂ))

omit [NumberField K] in
/-- Definitional formula for `archPowerPath`. -/
theorem archPowerPath_def (c : InfinitePlace K → ℝ) (t : ℝ) :
    archPowerPath c t =
      (fun w : {w : InfinitePlace K // IsReal w} ↦ t ^ c w.val,
       fun w : {w : InfinitePlace K // IsComplex w} ↦ ((t ^ c w.val : ℝ) : ℂ)) := rfl

omit [NumberField K] in
/-- Value of `archPowerPath c` at `t = 1`. -/
@[simp, grind =]
theorem archPowerPath_one (c : InfinitePlace K → ℝ) : archPowerPath c 1 = 1 := by
  ext w <;> simp [archPowerPath]

omit [NumberField K] in
/-- Multiplicativity of `archPowerPath c` on `(0, ∞)`. -/
theorem archPowerPath_mul (c : InfinitePlace K → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    archPowerPath c (s * t) = archPowerPath c s * archPowerPath c t := by
  ext w
  · simp [archPowerPath, Real.mul_rpow hs.le ht.le]
  · simp [archPowerPath, Real.mul_rpow hs.le ht.le]

omit [NumberField K] in
/-- Inversion law for `archPowerPath c` on `(0, ∞)`. -/
theorem archPowerPath_inv (c : InfinitePlace K → ℝ) {t : ℝ} (ht : 0 < t) :
    archPowerPath c t * archPowerPath c t⁻¹ = 1 := by
  rw [← archPowerPath_mul c ht (inv_pos.mpr ht), mul_inv_cancel₀ ht.ne', archPowerPath_one]

/-- The tangent vector of `archPowerPath c` at `t = 1` in `mixedSpace K`. -/
@[expose] def archPowerPathDerivAtOne (c : InfinitePlace K → ℝ) : mixedSpace K :=
  (fun w : {w : InfinitePlace K // IsReal w} ↦ c w.val,
   fun w : {w : InfinitePlace K // IsComplex w} ↦ (c w.val : ℂ))

omit [NumberField K] in
/-- Real-place coordinates of `archPowerPathDerivAtOne c`. -/
@[simp, grind =]
theorem archPowerPathDerivAtOne_fst (c : InfinitePlace K → ℝ)
    (w : {w : InfinitePlace K // IsReal w}) :
    (archPowerPathDerivAtOne c).fst w = c w.val := rfl

omit [NumberField K] in
/-- Complex-place coordinates of `archPowerPathDerivAtOne c`. -/
@[simp, grind =]
theorem archPowerPathDerivAtOne_snd (c : InfinitePlace K → ℝ)
    (w : {w : InfinitePlace K // IsComplex w}) :
    (archPowerPathDerivAtOne c).snd w = (c w.val : ℂ) := rfl

/-- The logarithmic norm exponent `α_c = ∑_{w ∣ ∞} m_w * c_w` of `archPowerPath c`. -/
@[expose] def archPowerPathExponent (c : InfinitePlace K → ℝ) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * c w

/-- Definitional formula for `archPowerPathExponent`. -/
theorem archPowerPathExponent_def (c : InfinitePlace K → ℝ) :
    archPowerPathExponent c = ∑ w : InfinitePlace K, (w.mult : ℝ) * c w := rfl

/-- For `t > 0`, `archPowerPath c t` has mixed norm `t ^ (∑_{w ∣ ∞} m_w * c_w)`. -/
theorem mixedEmbedding_norm_archPowerPath (c : InfinitePlace K → ℝ) {t : ℝ} (ht : 0 < t) :
    mixedEmbedding.norm (archPowerPath c t) = t ^ archPowerPathExponent c := by
  rw [mixedEmbedding.norm_apply, archPowerPathExponent]
  have hterm : ∀ w : InfinitePlace K,
      normAtPlace w (archPowerPath c t) ^ w.mult = t ^ ((w.mult : ℝ) * c w) := by
    intro w
    rcases isReal_or_isComplex w with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]
      simp only [archPowerPath, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm]
    · rw [normAtPlace_apply_of_isComplex hw]
      simp only [archPowerPath, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos ht _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm]
  simp_rw [hterm]
  rw [Real.rpow_sum_of_pos ht]

/-- Derivative of `archPowerPath c` at any `t > 0`. -/
theorem hasDerivAt_archPowerPath (c : InfinitePlace K → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (archPowerPath c)
      (fun w : {w : InfinitePlace K // IsReal w} ↦ c w.val * t ^ (c w.val - 1),
       fun w : {w : InfinitePlace K // IsComplex w} ↦
         ((c w.val * t ^ (c w.val - 1) : ℝ) : ℂ)) t := by
  refine HasDerivAt.prodMk ?_ ?_
  · rw [hasDerivAt_pi]
    intro w
    exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  · rw [hasDerivAt_pi]
    intro w
    exact (Real.hasDerivAt_rpow_const (p := c w.val) (Or.inl ht.ne')).ofReal_comp

/-- At `t = 1`, the derivative of `archPowerPath c` is `archPowerPathDerivAtOne c`. -/
theorem hasDerivAt_archPowerPath_one (c : InfinitePlace K → ℝ) :
    HasDerivAt (archPowerPath c) (archPowerPathDerivAtOne c) 1 := by
  have h := hasDerivAt_archPowerPath c zero_lt_one
  convert h using 1
  ext w <;> simp

omit [NumberField K] in
/-- The derivative of `archPowerPath c` is continuous on `(0, ∞)`. -/
theorem continuousOn_archPowerPath_deriv (c : InfinitePlace K → ℝ) :
    ContinuousOn
      (fun t : ℝ ↦
        (fun w : {w : InfinitePlace K // IsReal w} ↦ c w.val * t ^ (c w.val - 1),
         fun w : {w : InfinitePlace K // IsComplex w} ↦
           ((c w.val * t ^ (c w.val - 1) : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  refine ContinuousOn.prodMk ?_ ?_
  · refine continuousOn_pi.mpr fun w ↦ ContinuousOn.mul continuousOn_const ?_
    exact fun t ht ↦
      (Real.continuousAt_rpow_const t (c w.val - 1) (Or.inl (ne_of_gt ht))).continuousWithinAt
  · refine continuousOn_pi.mpr fun w ↦ Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact fun t ht ↦
      (Real.continuousAt_rpow_const t (c w.val - 1) (Or.inl (ne_of_gt ht))).continuousWithinAt

/-- The idele norm of an idele whose finite part is trivial and whose infinite part corresponds
to `archPowerPath c t` equals the mixed norm `t ^ (∑_{w ∣ ∞} m_w * c_w)`. -/
theorem coe_ideleNorm_ofInfinite_archPowerPath (c : InfinitePlace K → ℝ) {t : ℝ} (ht : 0 < t) :
    let u : (InfiniteAdeleRing K)ˣ :=
      Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMonoidHom
        { val := archPowerPath c t
          inv := archPowerPath c t⁻¹
          val_inv := archPowerPath_inv c ht
          inv_val := by rw [mul_comm]; exact archPowerPath_inv c ht }
    ((TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K u) : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (archPowerPath c t) := by
  intro u
  have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofInfiniteIdele (𝓞 K) K u) ∈
      IsDedekindDomain.FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [IdeleGroup.toFiniteIdele_ofInfiniteIdele]
    exact one_mem _
  have h := TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm (K := K) hfin
  rw [← h]
  congr 1
  have hu : ((IdeleGroup.ofInfiniteIdele (𝓞 K) K u : AdeleRing (𝓞 K) K).1) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (archPowerPath c t) := by
    rw [IdeleGroup.coe_ofInfiniteIdele]
    rfl
  rw [hu, RingEquiv.apply_symm_apply]

variable (K) in
/-- For the uniform dilation path `c ≡ 1`, the logarithmic norm exponent is
`Module.finrank ℚ K`. -/
theorem archPowerPathExponent_const_one :
    archPowerPathExponent (fun _ : InfinitePlace K ↦ (1 : ℝ)) = (Module.finrank ℚ K : ℝ) := by
  rw [archPowerPathExponent]
  simp only [mul_one, ← Nat.cast_sum]
  exact_mod_cast (NumberField.InfinitePlace.sum_mult_eq (K := K))

end PowerPaths

/-! ### Multiplicative Directional Derivative on Archimedean Schwartz Space -/

section ArchimedeanDirectionalDeriv

/-- The multiplicative directional derivative operator `(∂_v f)(y) = D f(y)(v * y)`
as a continuous `ℝ`-linear endomorphism of `𝓢(mixedSpace K, ℂ)`. -/
def archDirectionalDerivRCLM (v : mixedSpace K) :
    𝓢(mixedSpace K, ℂ) →L[ℝ] 𝓢(mixedSpace K, ℂ) :=
  (SchwartzMap.bilinLeftCLM (𝕜 := ℝ) (ContinuousLinearMap.id ℝ (mixedSpace K →L[ℝ] ℂ))
    (mulLeftCLM v).hasTemperateGrowth) ∘L (SchwartzMap.fderivCLM ℝ (mixedSpace K) ℂ)

/-- Pointwise evaluation of `archDirectionalDerivRCLM v f y = fderiv ℝ f y (v * y)`. -/
theorem archDirectionalDerivRCLM_apply (v : mixedSpace K) (f : 𝓢(mixedSpace K, ℂ))
    (y : mixedSpace K) :
    archDirectionalDerivRCLM v f y = fderiv ℝ (f : mixedSpace K → ℂ) y (v * y) := by
  simp only [archDirectionalDerivRCLM, ContinuousLinearMap.comp_apply,
    SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.id_apply, SchwartzMap.fderivCLM_apply,
    mulLeftCLM_apply]

/-- The multiplicative directional derivative operator `(∂_v f)(y) = D f(y)(v * y)`
as a continuous `ℂ`-linear endomorphism of `𝓢(mixedSpace K, ℂ)`. -/
def archDirectionalDerivCLM (v : mixedSpace K) :
    𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) where
  toFun f := archDirectionalDerivRCLM v f
  map_add' f g := (archDirectionalDerivRCLM v).map_add f g
  map_smul' c f := by
    ext y
    simp only [RingHom.id_apply, _root_.smul_apply, smul_eq_mul, archDirectionalDerivRCLM_apply]
    have h := (f.differentiableAt (x := y)).hasFDerivAt.const_smul c
    have hfun : (⇑(c • f) : mixedSpace K → ℂ) = c • (⇑f : mixedSpace K → ℂ) := rfl
    rw [hfun, h.fderiv]
    simp [smul_eq_mul]
  cont := (archDirectionalDerivRCLM v).continuous

/-- Pointwise evaluation of `archDirectionalDerivCLM v f y = fderiv ℝ f y (v * y)`. -/
@[simp, grind =]
theorem archDirectionalDerivCLM_apply (v : mixedSpace K) (f : 𝓢(mixedSpace K, ℂ))
    (y : mixedSpace K) :
    archDirectionalDerivCLM v f y = fderiv ℝ (f : mixedSpace K → ℂ) y (v * y) := by
  simp only [archDirectionalDerivCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, archDirectionalDerivRCLM_apply]

/-- At the origin `y = 0`, the multiplicative directional derivative vanishes:
`(∂_v f)(0) = 0`. -/
theorem archDirectionalDerivCLM_apply_zero (v : mixedSpace K) (f : 𝓢(mixedSpace K, ℂ)) :
    archDirectionalDerivCLM v f 0 = 0 := by
  simp [archDirectionalDerivCLM_apply]

/-- For any differentiable path `γ : ℝ → mixedSpace K` with `γ 1 = 1` and `γ' 1 = v`, the
derivative at `t = 1` of `t ↦ f (γ t * y)` equals `archDirectionalDerivCLM v f y`. -/
theorem hasDerivAt_schwartz_comp_path_one {γ : ℝ → mixedSpace K} {v : mixedSpace K}
    (hγ1 : γ 1 = 1) (hγ' : HasDerivAt γ v 1) (f : 𝓢(mixedSpace K, ℂ)) (y : mixedSpace K) :
    HasDerivAt (fun t : ℝ ↦ f (γ t * y)) (archDirectionalDerivCLM v f y) 1 := by
  have hmul : HasDerivAt (fun t : ℝ ↦ γ t * y) (v * y) 1 := by
    have hlin : HasFDerivAt (fun z : mixedSpace K ↦ z * y) (mulBilinCLM.flip y) (γ 1) :=
      (mulBilinCLM.flip y).hasFDerivAt
    have hcomp := hlin.comp_hasDerivAt 1 hγ'
    simpa [Function.comp_def, mulBilinCLM_apply] using hcomp
  have hf :
      HasFDerivAt (f : mixedSpace K → ℂ) (fderiv ℝ (f : mixedSpace K → ℂ) y) (γ 1 * y) := by
    rw [hγ1, one_mul]
    exact (f.differentiableAt (x := y)).hasFDerivAt
  have h := hf.comp_hasDerivAt 1 hmul
  simpa [Function.comp_def, archDirectionalDerivCLM_apply] using h

/-- For any `t` where `γ` has derivative `v`, the derivative of `s ↦ f (γ s * y)` at `t` is
`fderiv ℝ f (γ t * y) (v * y)`. -/
theorem hasDerivAt_schwartz_comp_path {γ : ℝ → mixedSpace K} {t : ℝ} {v : mixedSpace K}
    (hγ' : HasDerivAt γ v t) (f : 𝓢(mixedSpace K, ℂ)) (y : mixedSpace K) :
    HasDerivAt (fun s : ℝ ↦ f (γ s * y))
      (fderiv ℝ (f : mixedSpace K → ℂ) (γ t * y) (v * y)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ γ s * y) (v * y) t := by
    have hlin : HasFDerivAt (fun z : mixedSpace K ↦ z * y) (mulBilinCLM.flip y) (γ t) :=
      (mulBilinCLM.flip y).hasFDerivAt
    have hcomp := hlin.comp_hasDerivAt t hγ'
    simpa [Function.comp_def, mulBilinCLM_apply] using hcomp
  exact (f.differentiableAt (x := γ t * y)).hasFDerivAt.comp_hasDerivAt t hmul

end ArchimedeanDirectionalDeriv

end PaperLib.NumberField.AdelicTheta
