module

public import PaperLib.Analysis.SidonSet.SubgaussianTail

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Gaussian-to-Steinhaus Randomization Contraction on the Unit Torus

This module defines the Steinhaus random Sidon property on `UnitAddTorus d` and proves the
contraction step connecting Pisier's Gaussian random Sidon inequality to Steinhaus random Fourier
series:

1. **Steinhaus coordinates and random Sidon predicate**: for finite `F ⊆ (d → ℤ)` and
   `t : UnitAddTorus F`, `UnitAddTorus.steinhausCoord F t ξ` equals the unit-modulus Steinhaus phase
   `e^{2π i t_ξ}` for `ξ ∈ F` and `0` otherwise. A set `S` satisfies
   `UnitAddTorus.IsSteinhausRandomSidonWith S B` if every finite `S`-polynomial satisfies
   $\sum_{\xi \in F} \|c_\xi\| \le B\,\mathbb{E}_t\bigl\|\sum_{\xi \in F}
   \omega_\xi(t)\,c_\xi\,e_\xi\bigr\|_\infty$.
2. **Coordinatewise rotation invariance and Gaussian truncation**: rotating each 2D Gaussian pair
   `(g (ξ, 0), g (ξ, 1))` by `steinhausCoord F t ξ` defines a linear isometry equivalence of
   `EuclideanSpace ℝ (F × Fin 2)` preserving `stdGaussian`. Truncating the complex Gaussian weights
   at height `M = 16 * gaussianSidonConst C` leaves an `L²` tail contributing at most
   `(1 / 8) * ∑ ξ ∈ F, ‖c ξ‖`.
3. **Convexity contraction to extreme Steinhaus phases**: representing any complex multiplier
   `|b_ξ| ≤ 1` as the midpoint of two unit-modulus circle points and shifting `t` along Haar measure
   `haarMeasure F` proves by induction over `F` that bounded multipliers contract under Steinhaus
   expectation, yielding `UnitAddTorus.HasSubgaussianLambdaWith.steinhaus_random_sidon`.

## Main declarations

* `UnitAddTorus.steinhausCoord`, `UnitAddTorus.steinhausCoord_def`
* `UnitAddTorus.IsSteinhausRandomSidonWith`, `UnitAddTorus.IsSteinhausRandomSidon`
* `UnitAddTorus.steinhausSidonConst`, `UnitAddTorus.steinhausSidonConst_pos`
* `UnitAddTorus.HasSubgaussianLambdaWith.steinhaus_random_sidon`
* `UnitAddTorus.HasSubgaussianLambda.steinhaus_random_sidon`
-/

public section

open scoped BigOperators ComplexConjugate ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UnitAddTorus

section SteinhausDefs

/-- Coordinatewise Steinhaus phase `(AddCircle.toCircle (t ⟨η, h⟩) : ℂ)` for `η ∈ F` and `0`
outside `F`. -/
@[expose] noncomputable def steinhausCoord {d : Type*} (F : Finset (d → ℤ))
    (t : UnitAddTorus F) (η : d → ℤ) : ℂ := by
  classical
  exact if h : η ∈ F then ((AddCircle.toCircle (t ⟨η, h⟩) : Circle) : ℂ) else 0

/-- Definitional unfolding of `UnitAddTorus.steinhausCoord`. -/
theorem steinhausCoord_def {d : Type*} (F : Finset (d → ℤ)) (t : UnitAddTorus F)
    (η : d → ℤ) [Decidable (η ∈ F)] :
    steinhausCoord F t η =
      if h : η ∈ F then ((AddCircle.toCircle (t ⟨η, h⟩) : Circle) : ℂ) else 0 := by
  rw [steinhausCoord]
  convert rfl

/-- Evaluation of `UnitAddTorus.steinhausCoord` at a frequency `η ∈ F`. -/
theorem steinhausCoord_of_mem {d : Type*} {F : Finset (d → ℤ)} (t : UnitAddTorus F)
    {η : d → ℤ} (hη : η ∈ F) :
    steinhausCoord F t η = ((AddCircle.toCircle (t ⟨η, hη⟩) : Circle) : ℂ) := by
  classical
  rw [steinhausCoord_def, dite_eq_left hη]

/-- Vanishing of `UnitAddTorus.steinhausCoord` outside `F`. -/
@[simp, grind =]
theorem steinhausCoord_apply_of_notMem {d : Type*} {F : Finset (d → ℤ)} (t : UnitAddTorus F)
    {η : d → ℤ} (hη : η ∉ F) : steinhausCoord F t η = 0 := by
  classical
  rw [steinhausCoord_def, dite_eq_right hη]

/-- Every Steinhaus coordinate on `F` has unit modulus. -/
@[simp, grind =]
theorem norm_steinhausCoord_of_mem {d : Type*} {F : Finset (d → ℤ)} (t : UnitAddTorus F)
    {η : d → ℤ} (hη : η ∈ F) : ‖steinhausCoord F t η‖ = 1 := by
  rw [steinhausCoord_of_mem t hη, Circle.norm_coe]

/-- Multiplicativity of `UnitAddTorus.steinhausCoord` under addition in `UnitAddTorus F`. -/
theorem steinhausCoord_add {d : Type*} (F : Finset (d → ℤ)) (t₁ t₂ : UnitAddTorus F)
    (η : d → ℤ) :
    steinhausCoord F (t₁ + t₂) η = steinhausCoord F t₁ η * steinhausCoord F t₂ η := by
  by_cases hη : η ∈ F
  · simp only [steinhausCoord_of_mem _ hη, Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
  · simp only [steinhausCoord_apply_of_notMem _ hη, mul_zero]

/-- Continuity of `t ↦ steinhausCoord F t η` on `UnitAddTorus F`. -/
theorem continuous_steinhausCoord {d : Type*} (F : Finset (d → ℤ)) (η : d → ℤ) :
    Continuous (fun t : UnitAddTorus F ↦ steinhausCoord F t η) := by
  by_cases hη : η ∈ F
  · have hfun : (fun t : UnitAddTorus F ↦ steinhausCoord F t η) =
        fun t ↦ ((AddCircle.toCircle (t ⟨η, hη⟩) : Circle) : ℂ) := by
      ext t; exact steinhausCoord_of_mem t hη
    rw [hfun]
    exact continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_apply (⟨η, hη⟩ : F)))
  · have hfun : (fun t : UnitAddTorus F ↦ steinhausCoord F t η) = fun _ ↦ 0 := by
      ext t; exact steinhausCoord_apply_of_notMem t hη
    rw [hfun]
    exact continuous_const

/-- A subset `S ⊆ (d → ℤ)` is a Steinhaus random Sidon set with constant `B` if for every finite
subset `F ⊆ S` and coefficient family `c`,
$\sum_{\xi \in F} \|c_\xi\| \le B\,\mathbb{E}_t\bigl\|\sum_{\xi \in F}
\omega_\xi(t)\,c_\xi\,e_\xi\bigr\|_\infty$. -/
@[expose] def IsSteinhausRandomSidonWith {d : Type*} [Fintype d] (S : Set (d → ℤ)) (B : ℝ) :
    Prop :=
  ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S → ∀ c : (d → ℤ) → ℂ,
    ∑ ξ ∈ F, ‖c ξ‖ ≤ B *
      ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖ ∂haarMeasure F

/-- Definitional unfolding of `UnitAddTorus.IsSteinhausRandomSidonWith`. -/
theorem isSteinhausRandomSidonWith_def {d : Type*} [Fintype d] (S : Set (d → ℤ)) (B : ℝ) :
    IsSteinhausRandomSidonWith S B = (∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ c : (d → ℤ) → ℂ, ∑ ξ ∈ F, ‖c ξ‖ ≤ B *
        ∫ t : UnitAddTorus F,
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖ ∂haarMeasure F) := rfl

/-- Characterization of `UnitAddTorus.IsSteinhausRandomSidonWith`. -/
@[simp, grind =]
theorem isSteinhausRandomSidonWith_iff {d : Type*} [Fintype d] {S : Set (d → ℤ)} {B : ℝ} :
    IsSteinhausRandomSidonWith S B ↔ ∀ (F : Finset (d → ℤ)), (F : Set (d → ℤ)) ⊆ S →
      ∀ c : (d → ℤ) → ℂ, ∑ ξ ∈ F, ‖c ξ‖ ≤ B *
        ∫ t : UnitAddTorus F,
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖ ∂haarMeasure F := Iff.rfl

/-- A subset `S ⊆ (d → ℤ)` is a Steinhaus random Sidon set if it satisfies
`UnitAddTorus.IsSteinhausRandomSidonWith S B` for some `B ≥ 0`. -/
@[expose] def IsSteinhausRandomSidon {d : Type*} [Fintype d] (S : Set (d → ℤ)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ IsSteinhausRandomSidonWith S B

/-- Definitional unfolding of `UnitAddTorus.IsSteinhausRandomSidon`. -/
theorem isSteinhausRandomSidon_def {d : Type*} [Fintype d] (S : Set (d → ℤ)) :
    IsSteinhausRandomSidon S = (∃ B : ℝ, 0 ≤ B ∧ IsSteinhausRandomSidonWith S B) := rfl

/-- Characterization of `UnitAddTorus.IsSteinhausRandomSidon`. -/
@[simp, grind =]
theorem isSteinhausRandomSidon_iff {d : Type*} [Fintype d] {S : Set (d → ℤ)} :
    IsSteinhausRandomSidon S ↔ ∃ B : ℝ, 0 ≤ B ∧ IsSteinhausRandomSidonWith S B := Iff.rfl

/-- Constant monotonicity for `UnitAddTorus.IsSteinhausRandomSidonWith`. -/
theorem IsSteinhausRandomSidonWith.mono_const {d : Type*} [Fintype d] {S : Set (d → ℤ)}
    {B₁ B₂ : ℝ} (h : IsSteinhausRandomSidonWith S B₁) (hB : B₁ ≤ B₂) :
    IsSteinhausRandomSidonWith S B₂ :=
  fun F hF c ↦ (h F hF c).trans (mul_le_mul_of_nonneg_right hB
    (integral_nonneg fun _ ↦ norm_nonneg _))

/-- Subset monotonicity for `UnitAddTorus.IsSteinhausRandomSidonWith`. -/
theorem IsSteinhausRandomSidonWith.mono_subset {d : Type*} [Fintype d] {S₁ S₂ : Set (d → ℤ)}
    {B : ℝ} (h : IsSteinhausRandomSidonWith S₂ B) (hsub : S₁ ⊆ S₂) :
    IsSteinhausRandomSidonWith S₁ B := fun F hF c ↦ h F (hF.trans hsub) c

/-- Subset monotonicity for `UnitAddTorus.IsSteinhausRandomSidon`. -/
theorem IsSteinhausRandomSidon.mono_subset {d : Type*} [Fintype d] {S₁ S₂ : Set (d → ℤ)}
    (h : IsSteinhausRandomSidon S₂) (hsub : S₁ ⊆ S₂) :
    IsSteinhausRandomSidon S₁ :=
  let ⟨B, hB0, hB⟩ := h; ⟨B, hB0, hB.mono_subset hsub⟩

/-- Explicit positive constant `32 * gaussianSidonConst C ^ 2` in the Steinhaus random Sidon
contraction theorem. -/
@[expose] noncomputable def steinhausSidonConst (C : ℝ) : ℝ :=
  32 * gaussianSidonConst C ^ 2

/-- Definitional unfolding of `UnitAddTorus.steinhausSidonConst`. -/
theorem steinhausSidonConst_def (C : ℝ) :
    steinhausSidonConst C = 32 * gaussianSidonConst C ^ 2 := rfl

/-- `UnitAddTorus.steinhausSidonConst C` is strictly positive for all `C : ℝ`. -/
theorem steinhausSidonConst_pos (C : ℝ) : 0 < steinhausSidonConst C := by
  rw [steinhausSidonConst_def]
  have hK : 0 < gaussianSidonConst C := gaussianSidonConst_pos C
  positivity

end SteinhausDefs

section RotationAndTruncation

private lemma circle_coe_toCircle_neg (x : UnitAddCircle) :
    ((AddCircle.toCircle (-x) : Circle) : ℂ) =
      starRingEnd ℂ ((AddCircle.toCircle x : Circle) : ℂ) := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private noncomputable def rotLinearMap {d : Type*} (F : Finset (d → ℤ)) (t : UnitAddTorus F) :
    EuclideanSpace ℝ (F × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (F × Fin 2) where
  toFun g := WithLp.toLp 2 fun p : F × Fin 2 ↦
    let w : ℂ := ((AddCircle.toCircle (t p.1) : Circle) : ℂ)
    if p.2 = 0 then w.re * g (p.1, 0) - w.im * g (p.1, 1)
    else w.im * g (p.1, 0) + w.re * g (p.1, 1)
  map_add' x y := by
    ext p
    rcases p with ⟨ξ, j⟩
    have h01 : ((1 : Fin 2) = 0) = False := by decide
    by_cases hj : j = 0
    · subst hj
      simp only [PiLp.add_apply, ↓reduceIte]; ring
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      simp only [PiLp.add_apply, h01, ↓reduceIte]; ring
  map_smul' r x := by
    ext p
    rcases p with ⟨ξ, j⟩
    have h01 : ((1 : Fin 2) = 0) = False := by decide
    by_cases hj : j = 0
    · subst hj
      simp only [PiLp.smul_apply, ↓reduceIte, smul_eq_mul, RingHom.id_apply]; ring
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      simp only [PiLp.smul_apply, h01, ↓reduceIte, smul_eq_mul, RingHom.id_apply]; ring

private lemma rotLinearMap_comp_neg {d : Type*} (F : Finset (d → ℤ)) (t : UnitAddTorus F) :
    (rotLinearMap F t).comp (rotLinearMap F (-t)) = LinearMap.id := by
  ext1 g
  ext p
  rcases p with ⟨ξ, j⟩
  have h01 : ((1 : Fin 2) = 0) = False := by decide
  have hw_sq : ((AddCircle.toCircle (t ξ) : Circle) : ℂ).re ^ 2 +
      ((AddCircle.toCircle (t ξ) : Circle) : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hw_neg : ((AddCircle.toCircle ((-t) ξ) : Circle) : ℂ) =
      starRingEnd ℂ ((AddCircle.toCircle (t ξ) : Circle) : ℂ) :=
    circle_coe_toCircle_neg (t ξ)
  by_cases hj : j = 0
  · subst hj
    simp only [LinearMap.comp_apply, LinearMap.id_apply, rotLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceIte, h01, hw_neg, Complex.conj_re, Complex.conj_im]
    linear_combination (g (ξ, 0)) * hw_sq
  · have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1
    simp only [LinearMap.comp_apply, LinearMap.id_apply, rotLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, ↓reduceIte, h01, hw_neg, Complex.conj_re, Complex.conj_im]
    linear_combination (g (ξ, 1)) * hw_sq

private noncomputable def rotIso {d : Type*} (F : Finset (d → ℤ)) (t : UnitAddTorus F) :
    EuclideanSpace ℝ (F × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (F × Fin 2) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (rotLinearMap F t) (rotLinearMap F (-t))
      (rotLinearMap_comp_neg F t) (by simpa [neg_neg] using rotLinearMap_comp_neg F (-t))
  norm_map' g := by
    change ‖rotLinearMap F t g‖ = ‖g‖
    have hsq : ‖rotLinearMap F t g‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have h01 : ((1 : Fin 2) = 0) = False := by decide
      have hw_sq : ((AddCircle.toCircle (t ξ) : Circle) : ℂ).re ^ 2 +
          ((AddCircle.toCircle (t ξ) : Circle) : ℂ).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
      simp only [rotLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, h01]
      linear_combination ((g (ξ, 0)) ^ 2 + (g (ξ, 1)) ^ 2) * hw_sq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

variable {d : Type*} [Fintype d]

private lemma complexGaussCoeff_rotIso (F : Finset (d → ℤ)) (t : UnitAddTorus F)
    (g : EuclideanSpace ℝ (F × Fin 2)) (η : d → ℤ) :
    complexGaussCoeff F (rotIso F t g) η = steinhausCoord F t η * complexGaussCoeff F g η := by
  classical
  by_cases hη : η ∈ F
  · have hrot : ∀ p : F × Fin 2, (rotIso F t g) p = (rotLinearMap F t g) p := fun _ ↦ rfl
    have h01 : ((1 : Fin 2) = 0) = False := by decide
    rw [complexGaussCoeff_def, dite_eq_left hη, complexGaussCoeff_def, dite_eq_left hη,
      steinhausCoord_of_mem t hη, hrot, hrot]
    simp only [rotLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, h01]
    apply Complex.ext
    · simp
    · simp; ring
  · simp only [complexGaussCoeff_apply_of_notMem _ hη, steinhausCoord_apply_of_notMem _ hη,
      mul_zero]

private lemma continuous_trigPolyMap_steinhaus_gauss (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    Continuous (fun p : UnitAddTorus F × EuclideanSpace ℝ (F × Fin 2) ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F p.1 ξ * c ξ * complexGaussCoeff F p.2 ξ)‖) := by
  simp_rw [trigPolyMap_def]
  refine continuous_norm.comp (continuous_finsetSum F fun ξ hξ ↦ ?_)
  have hst : Continuous (fun p : UnitAddTorus F × EuclideanSpace ℝ (F × Fin 2) ↦
      steinhausCoord F p.1 ξ) := (continuous_steinhausCoord F ξ).comp continuous_fst
  have hgc : Continuous (fun p : UnitAddTorus F × EuclideanSpace ℝ (F × Fin 2) ↦
      complexGaussCoeff F p.2 ξ) := by
    have hfun : (fun p : UnitAddTorus F × EuclideanSpace ℝ (F × Fin 2) ↦
        complexGaussCoeff F p.2 ξ) =
        fun p ↦ (p.2 (⟨ξ, hξ⟩, 0) : ℂ) + Complex.I * (p.2 (⟨ξ, hξ⟩, 1) : ℂ) := by
      classical
      ext p; rw [complexGaussCoeff_def, dite_eq_left hξ]
    rw [hfun]
    have hc0 : Continuous (fun p : UnitAddTorus F × EuclideanSpace ℝ (F × Fin 2) ↦
        p.2 (⟨ξ, hξ⟩, 0)) :=
      (PiLp.continuous_apply 2 (fun _ : F × Fin 2 ↦ ℝ) (⟨ξ, hξ⟩, 0)).comp continuous_snd
    have hc1 : Continuous (fun p : UnitAddTorus F × EuclideanSpace ℝ (F × Fin 2) ↦
        p.2 (⟨ξ, hξ⟩, 1)) :=
      (PiLp.continuous_apply 2 (fun _ : F × Fin 2 ↦ ℝ) (⟨ξ, hξ⟩, 1)).comp continuous_snd
    exact (Complex.continuous_ofReal.comp hc0).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hc1))
  exact (((hst.mul continuous_const).mul hgc).smul continuous_const)

private lemma integrable_trigPolyMap_steinhaus_prod (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    Integrable (Function.uncurry fun (t : UnitAddTorus F) (g : EuclideanSpace ℝ (F × Fin 2)) ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖)
      ((haarMeasure F).prod (stdGaussian (EuclideanSpace ℝ (F × Fin 2)))) := by
  classical
  let E := EuclideanSpace ℝ (F × Fin 2)
  let dom : E → ℝ := fun g ↦ ∑ ξ : F, ‖c ξ.1‖ * (|g (ξ, 0)| + |g (ξ, 1)|)
  have hinner_int (p : F × Fin 2) :
      Integrable (fun g : E ↦ ⟪EuclideanSpace.single p (1 : ℝ), g⟫) (stdGaussian E) :=
    IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ (EuclideanSpace.single p (1 : ℝ)))
  have hdom : Integrable dom (stdGaussian E) := by
    refine integrable_finsetSum Finset.univ fun ξ _ ↦ Integrable.const_mul ?_ _
    have h0 : Integrable (fun g : E ↦ |g (ξ, 0)|) (stdGaussian E) := by
      simpa [EuclideanSpace.inner_single_left] using (hinner_int (ξ, 0)).abs
    have h1 : Integrable (fun g : E ↦ |g (ξ, 1)|) (stdGaussian E) := by
      simpa [EuclideanSpace.inner_single_left] using (hinner_int (ξ, 1)).abs
    exact (h0.add h1).congr (ae_of_all _ fun _ ↦ rfl)
  have hdom_prod : Integrable (fun p : UnitAddTorus F × E ↦ dom p.2)
      ((haarMeasure F).prod (stdGaussian E)) :=
    (MeasureTheory.measurePreserving_snd (μ := haarMeasure F)).integrable_comp_of_integrable hdom
  refine hdom_prod.mono' (continuous_trigPolyMap_steinhaus_gauss F c).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr fun y ↦ ?_
  rw [trigPolyMap_apply, ← Finset.sum_coe_sort F]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_steinhausCoord_of_mem p.1 ξ.2, one_mul,
    norm_mFourier_apply, mul_one, complexGaussCoeff_def, dite_eq_left ξ.2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖(p.2 (ξ, 0) : ℂ) + Complex.I * (p.2 (ξ, 1) : ℂ)‖
      ≤ ‖(p.2 (ξ, 0) : ℂ)‖ + ‖Complex.I * (p.2 (ξ, 1) : ℂ)‖ := norm_add_le _ _
    _ = |p.2 (ξ, 0)| + |p.2 (ξ, 1)| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]

private lemma integrable_norm_trigPolyMap_steinhaus_coeff (F : Finset (d → ℤ))
    (a : (d → ℤ) → ℂ) :
    Integrable (fun t : UnitAddTorus F ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ)‖) (haarMeasure F) := by
  have hcont : Continuous (fun t : UnitAddTorus F ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ)‖) := by
    simp_rw [trigPolyMap_def]
    exact continuous_norm.comp (continuous_finsetSum F fun ξ _ ↦
      ((continuous_steinhausCoord F ξ).mul continuous_const).smul continuous_const)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end RotationAndTruncation

section Contraction

variable {d : Type*} [Fintype d]

private lemma exists_unitAddCircle_toCircle_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ θ : UnitAddCircle, ((AddCircle.toCircle θ : Circle) : ℂ) = w := by
  refine ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
  rw [← fourier_one, fourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) *
      ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
      (Complex.arg w : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [harg]
  simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

private lemma exists_unitCircle_midpoint {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ θ₁ θ₂ : UnitAddCircle,
      ((AddCircle.toCircle θ₁ : Circle) : ℂ) + ((AddCircle.toCircle θ₂ : Circle) : ℂ) = 2 * z := by
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  let u : ℂ := if z = 0 then 1 else z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases hz0 : z = 0
    · simp [u, hz0]
    · simp only [u, hz0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0, r]
      exact div_self (norm_ne_zero_iff.mpr hz0)
  have hru : (r : ℂ) * u = z := by
    by_cases hz0 : z = 0
    · simp [u, hz0, r]
    · simp only [u, hz0, ↓reduceIte]
      exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
  let v : ℝ := Real.sqrt (1 - r ^ 2)
  have hv_sq : r ^ 2 + v ^ 2 = 1 := by
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
    rw [show v ^ 2 = 1 - r ^ 2 from Real.sq_sqrt h1r]
    ring
  let w₁ : ℂ := ((r : ℂ) + Complex.I * (v : ℂ)) * u
  let w₂ : ℂ := ((r : ℂ) - Complex.I * (v : ℂ)) * u
  have hw₁ : ‖w₁‖ = 1 := by
    rw [norm_mul, hu_norm, mul_one]
    have hsq : ‖(r : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      nlinarith [hv_sq]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg ((r : ℂ) + Complex.I * (v : ℂ))])
  have hw₂ : ‖w₂‖ = 1 := by
    rw [norm_mul, hu_norm, mul_one]
    have hsq : ‖(r : ℂ) - Complex.I * (v : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
      nlinarith [hv_sq]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg ((r : ℂ) - Complex.I * (v : ℂ))])
  obtain ⟨θ₁, hθ₁⟩ := exists_unitAddCircle_toCircle_eq hw₁
  obtain ⟨θ₂, hθ₂⟩ := exists_unitAddCircle_toCircle_eq hw₂
  refine ⟨θ₁, θ₂, ?_⟩
  rw [hθ₁, hθ₂]
  dsimp [w₁, w₂]
  calc ((r : ℂ) + Complex.I * (v : ℂ)) * u + ((r : ℂ) - Complex.I * (v : ℂ)) * u
      = 2 * ((r : ℂ) * u) := by ring
    _ = 2 * z := by rw [hru]

private lemma integral_steinhaus_contraction_aux (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (K : Finset (d → ℤ)) (hKF : K ⊆ F) (a : (d → ℤ) → ℂ) (ha : ∀ ξ ∈ K, ‖a ξ‖ ≤ 1) :
    ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ)‖ ∂haarMeasure F ≤
      ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * (if ξ ∈ K then 1 else a ξ) * c ξ)‖
        ∂haarMeasure F := by
  classical
  induction K using Finset.induction_on generalizing a with
  | empty => simp
  | @insert ξ₀ K hξ₀ ih =>
    have hξ₀F : ξ₀ ∈ F := hKF (Finset.mem_insert_self _ _)
    have hKsubF : K ⊆ F := fun ξ hξ ↦ hKF (Finset.mem_insert_of_mem hξ)
    let ξ₀F : F := ⟨ξ₀, hξ₀F⟩
    obtain ⟨θ₁, θ₂, hθ⟩ := exists_unitCircle_midpoint (ha ξ₀ (Finset.mem_insert_self _ _))
    let e₁ : UnitAddTorus F := Function.update (0 : UnitAddTorus F) ξ₀F θ₁
    let e₂ : UnitAddTorus F := Function.update (0 : UnitAddTorus F) ξ₀F θ₂
    let a' : (d → ℤ) → ℂ := fun ξ ↦ if ξ = ξ₀ then 1 else a ξ
    have hsplit : ∀ t : UnitAddTorus F,
        trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ) =
          (1 / 2 : ℂ) • (trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₁) ξ * a' ξ * c ξ) +
            trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₂) ξ * a' ξ * c ξ)) := fun t ↦ by
      rw [← trigPolyMap_add, ← trigPolyMap_smul]
      refine trigPolyMap_congr fun ξ hξ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, steinhausCoord_add]
      by_cases hξeq : ξ = ξ₀
      · subst hξeq
        have h1 : steinhausCoord F e₁ ξ = ((AddCircle.toCircle θ₁ : Circle) : ℂ) := by
          rw [steinhausCoord_of_mem e₁ hξ]; simp [e₁, ξ₀F]
        have h2 : steinhausCoord F e₂ ξ = ((AddCircle.toCircle θ₂ : Circle) : ℂ) := by
          rw [steinhausCoord_of_mem e₂ hξ]; simp [e₂, ξ₀F]
        simp only [a', ↓reduceIte, mul_one]
        rw [h1, h2]
        calc steinhausCoord F t ξ * a ξ * c ξ
            = (1 / 2 : ℂ) * steinhausCoord F t ξ * (2 * a ξ) * c ξ := by ring
          _ = (1 / 2 : ℂ) * steinhausCoord F t ξ *
                (((AddCircle.toCircle θ₁ : Circle) : ℂ) +
                  ((AddCircle.toCircle θ₂ : Circle) : ℂ)) * c ξ := by rw [← hθ]
          _ = (1 / 2 : ℂ) * (steinhausCoord F t ξ * ((AddCircle.toCircle θ₁ : Circle) : ℂ) * c ξ +
                steinhausCoord F t ξ * ((AddCircle.toCircle θ₂ : Circle) : ℂ) * c ξ) := by ring
      · have hne : (⟨ξ, hξ⟩ : F) ≠ ξ₀F := fun heq ↦ hξeq (congrArg Subtype.val heq)
        have h1 : steinhausCoord F e₁ ξ = 1 := by
          rw [steinhausCoord_of_mem e₁ hξ]
          simp [e₁, hne]
        have h2 : steinhausCoord F e₂ ξ = 1 := by
          rw [steinhausCoord_of_mem e₂ hξ]
          simp [e₂, hne]
        simp only [a', ite_eq_right hξeq, h1, h2, mul_one]
        ring
    have hpt : ∀ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ)‖ ≤
          (1 / 2 : ℝ) *
            (‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₁) ξ * a' ξ * c ξ)‖ +
              ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₂) ξ * a' ξ * c ξ)‖) := fun t ↦ by
      rw [hsplit t, norm_smul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    have hint0 := integrable_norm_trigPolyMap_steinhaus_coeff F (fun ξ ↦ a ξ * c ξ)
    have hint1 : Integrable (fun t : UnitAddTorus F ↦
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₁) ξ * a' ξ * c ξ)‖) (haarMeasure F) := by
      have := (integrable_norm_trigPolyMap_steinhaus_coeff F
        (fun ξ ↦ a' ξ * c ξ)).comp_add_right e₁
      simpa only [Function.comp_def, mul_assoc] using this
    have hint2 : Integrable (fun t : UnitAddTorus F ↦
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₂) ξ * a' ξ * c ξ)‖) (haarMeasure F) := by
      have := (integrable_norm_trigPolyMap_steinhaus_coeff F
        (fun ξ ↦ a' ξ * c ξ)).comp_add_right e₂
      simpa only [Function.comp_def, mul_assoc] using this
    have hstep : ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ)‖ ∂haarMeasure F ≤
        ∫ t : UnitAddTorus F,
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ * c ξ)‖ ∂haarMeasure F := by
      calc ∫ t : UnitAddTorus F,
            ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ)‖ ∂haarMeasure F
          ≤ ∫ t : UnitAddTorus F, (1 / 2 : ℝ) *
              (‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₁) ξ * a' ξ * c ξ)‖ +
                ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₂) ξ * a' ξ * c ξ)‖)
              ∂haarMeasure F := by
            refine integral_mono ?_ ((hint1.add hint2).const_mul (1 / 2 : ℝ)) hpt
            simpa only [mul_assoc] using hint0
        _ = (1 / 2 : ℝ) *
              ((∫ t : UnitAddTorus F,
                  ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₁) ξ * a' ξ * c ξ)‖
                  ∂haarMeasure F) +
                (∫ t : UnitAddTorus F,
                  ‖trigPolyMap F (fun ξ ↦ steinhausCoord F (t + e₂) ξ * a' ξ * c ξ)‖
                  ∂haarMeasure F)) := by
            rw [integral_const_mul, integral_add hint1 hint2]
        _ = ∫ t : UnitAddTorus F,
              ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ * c ξ)‖ ∂haarMeasure F := by
            let g : UnitAddTorus F → ℝ := fun t ↦
              ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a' ξ * c ξ)‖
            have he1 : ∫ t : UnitAddTorus F, g (t + e₁) ∂haarMeasure F =
                ∫ t : UnitAddTorus F, g t ∂haarMeasure F :=
              integral_add_right_eq_self g e₁
            have he2 : ∫ t : UnitAddTorus F, g (t + e₂) ∂haarMeasure F =
                ∫ t : UnitAddTorus F, g t ∂haarMeasure F :=
              integral_add_right_eq_self g e₂
            change (1 / 2 : ℝ) * ((∫ t, g (t + e₁) ∂haarMeasure F) +
              ∫ t, g (t + e₂) ∂haarMeasure F) = ∫ t, g t ∂haarMeasure F
            rw [he1, he2]; ring
    have ha' : ∀ ξ ∈ K, ‖a' ξ‖ ≤ 1 := fun ξ hξ ↦ by
      have hne : ξ ≠ ξ₀ := fun h ↦ hξ₀ (h ▸ hξ)
      simp only [a', ite_eq_right hne]
      exact ha ξ (Finset.mem_insert_of_mem hξ)
    have hih := ih hKsubF a' ha'
    refine hstep.trans (hih.trans_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun t ↦ congrArg norm (trigPolyMap_congr fun ξ _ ↦
      congrArg (fun z ↦ steinhausCoord F t ξ * z * c ξ) ?_))
    dsimp [a']
    by_cases hmemK : ξ ∈ K
    · have hmemIns : ξ ∈ insert ξ₀ K := Finset.mem_insert_of_mem hmemK
      simp only [hmemK, hmemIns, ↓reduceIte]
    · by_cases heq : ξ = ξ₀
      · subst heq
        simp only [hmemK, Finset.mem_insert_self, ↓reduceIte]
      · have hmemIns : ξ ∉ insert ξ₀ K := fun h ↦ (Finset.mem_insert.mp h).elim heq hmemK
        simp only [hmemK, hmemIns, heq, ↓reduceIte]

private lemma integral_steinhaus_contraction (F : Finset (d → ℤ)) (c b : (d → ℤ) → ℂ)
    {M : ℝ} (hM : 0 < M) (hb : ∀ ξ ∈ F, ‖b ξ‖ ≤ M) :
    ∫ t : UnitAddTorus F, ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * b ξ * c ξ)‖
        ∂haarMeasure F ≤
      M * ∫ t : UnitAddTorus F, ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖
        ∂haarMeasure F := by
  let a : (d → ℤ) → ℂ := fun ξ ↦ ((M⁻¹ : ℝ) : ℂ) * b ξ
  have ha : ∀ ξ ∈ F, ‖a ξ‖ ≤ 1 := fun ξ hξ ↦ by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hM).le]
    exact (mul_le_mul_of_nonneg_left (hb ξ hξ) (inv_pos.mpr hM).le).trans_eq
      (inv_mul_cancel₀ hM.ne')
  have haux := integral_steinhaus_contraction_aux F c F Finset.Subset.rfl a ha
  have hcongr1 : (fun t : UnitAddTorus F ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ)‖) =
      fun t ↦ M⁻¹ * ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * b ξ)‖ := by
    ext t
    have heq : trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * a ξ * c ξ) =
        ((M⁻¹ : ℝ) : ℂ) • trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * b ξ) := by
      rw [← trigPolyMap_smul]
      refine trigPolyMap_congr fun ξ _ ↦ ?_
      dsimp [a]; ring
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hM).le]
  have hcongr2 : (fun t : UnitAddTorus F ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * (if ξ ∈ F then 1 else a ξ) * c ξ)‖) =
      fun t ↦ ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖ := by
    ext t
    congr 1
    refine trigPolyMap_congr fun ξ hξ ↦ ?_
    simp only [hξ, ↓reduceIte, mul_one]
  have hcomm : (fun t : UnitAddTorus F ↦
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * b ξ * c ξ)‖) =
      fun t ↦ ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * b ξ)‖ := by
    ext t; congr 1; exact trigPolyMap_congr fun ξ _ ↦ by ring
  rw [hcongr1, hcongr2, integral_const_mul] at haux
  rw [hcomm]
  calc ∫ t : UnitAddTorus F, ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * b ξ)‖
          ∂haarMeasure F
      = M * (M⁻¹ * ∫ t : UnitAddTorus F,
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * b ξ)‖ ∂haarMeasure F) := by
        field_simp [hM.ne']
    _ ≤ M * ∫ t : UnitAddTorus F, ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖
          ∂haarMeasure F :=
        mul_le_mul_of_nonneg_left haux hM.le

/-- **Pisier's Steinhaus random Sidon theorem (1978)**: if `S ⊆ (d → ℤ)` satisfies `0 ∉ S` and
`HasSubgaussianLambdaWith S C`, then `S` satisfies the Steinhaus random Sidon inequality with
constant `UnitAddTorus.steinhausSidonConst C`. -/
theorem HasSubgaussianLambdaWith.steinhaus_random_sidon {S : Set (d → ℤ)} {C : ℝ}
    (hS : HasSubgaussianLambdaWith S C) (h0 : (0 : d → ℤ) ∉ S) :
    IsSteinhausRandomSidonWith S (steinhausSidonConst C) := by
  classical
  intro F hF c
  by_cases hsum0 : ∑ ξ ∈ F, ‖c ξ‖ = 0
  · rw [hsum0]
    exact mul_nonneg (steinhausSidonConst_pos C).le (integral_nonneg fun _ ↦ norm_nonneg _)
  let K : ℝ := gaussianSidonConst C
  have hK : 0 < K := gaussianSidonConst_pos C
  let M : ℝ := 16 * K
  have hM : 0 < M := by positivity
  let E := EuclideanSpace ℝ (F × Fin 2)
  have hgauss := hS.gaussian_sidon h0 F hF c
  have hrot_eq : ∀ t : UnitAddTorus F,
      ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E =
        ∫ g : E, ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
          ∂stdGaussian E := fun t ↦ by
    have hmap : ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E =
        ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F (rotIso F t g) ξ)‖
          ∂stdGaussian E := by
      have hcont : Continuous (fun g : E ↦
          ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖) := by
        have hcomp : (fun g : E ↦
            ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖) =
            (fun p : UnitAddTorus F × E ↦
              ‖trigPolyMap F (fun ξ ↦ steinhausCoord F p.1 ξ * c ξ * complexGaussCoeff F p.2 ξ)‖)
            ∘ fun g ↦ (0, g) := by
          ext g
          congr 1
          refine trigPolyMap_congr fun ξ hξ ↦ ?_
          have hst0 : steinhausCoord F (0 : UnitAddTorus F) ξ = 1 := by
            rw [steinhausCoord_of_mem _ hξ]
            simp
          rw [hst0, one_mul]
        rw [hcomp]
        exact (continuous_trigPolyMap_steinhaus_gauss F c).comp
          (continuous_const.prodMk continuous_id)
      calc ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E
          = ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖
              ∂((stdGaussian E).map (rotIso F t)) := by
            rw [ProbabilityTheory.stdGaussian_map (rotIso F t)]
        _ = ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F (rotIso F t g) ξ)‖
              ∂stdGaussian E :=
            integral_map (rotIso F t).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
    have hfun : (fun g : E ↦ ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F (rotIso F t g) ξ)‖) =
        fun g : E ↦
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖ := by
      ext g
      congr 1
      exact trigPolyMap_congr fun ξ _ ↦ by rw [complexGaussCoeff_rotIso]; ring
    rw [hmap, hfun]
  have hswap : ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E =
      ∫ g : E, ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
        ∂haarMeasure F ∂stdGaussian E := by
    calc ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E
        = ∫ _t : UnitAddTorus F,
            ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E
            ∂haarMeasure F := by simp
      _ = ∫ t : UnitAddTorus F, ∫ g : E,
            ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
            ∂stdGaussian E ∂haarMeasure F := by
          refine integral_congr_ae (ae_of_all _ fun t ↦ hrot_eq t)
      _ = ∫ g : E, ∫ t : UnitAddTorus F,
            ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
            ∂haarMeasure F ∂stdGaussian E :=
          integral_integral_swap (integrable_trigPolyMap_steinhaus_prod F c)
  let bddCoeff (g : E) (η : d → ℤ) : ℂ :=
    if ‖complexGaussCoeff F g η‖ ≤ M then complexGaussCoeff F g η else 0
  let tailCoeff (g : E) (η : d → ℤ) : ℂ :=
    if M < ‖complexGaussCoeff F g η‖ then complexGaussCoeff F g η else 0
  have hbdd_le (g : E) (ξ : d → ℤ) (_ : ξ ∈ F) : ‖bddCoeff g ξ‖ ≤ M := by
    dsimp [bddCoeff]
    split_ifs with h
    · exact h
    · simpa using hM.le
  have htail_le (g : E) (ξ : F) :
      ‖tailCoeff g ξ.1‖ ≤ (g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M := by
    dsimp [tailCoeff]
    split_ifs with h
    · have hnormsq : ‖complexGaussCoeff F g ξ.1‖ ^ 2 = g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2 := by
        rw [complexGaussCoeff_def, dite_eq_left ξ.2, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        ring
      rw [← hnormsq]
      exact (le_div_iff₀ hM).mpr (by nlinarith [norm_nonneg (complexGaussCoeff F g ξ.1)])
    · rw [norm_zero]; positivity
  let Istein : ℝ := ∫ t : UnitAddTorus F,
    ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ)‖ ∂haarMeasure F
  have hinner_pt (g : E) :
      ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
        ∂haarMeasure F ≤
      M * Istein + ∑ ξ : F, ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M) := by
    have hsplit_t (t : UnitAddTorus F) :
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖ ≤
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * bddCoeff g ξ * c ξ)‖ +
            ∑ ξ : F, ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M) := by
      have heq : trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ) =
          trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * bddCoeff g ξ * c ξ) +
            trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * tailCoeff g ξ) := by
        rw [← trigPolyMap_add]
        refine trigPolyMap_congr fun ξ _ ↦ ?_
        dsimp [bddCoeff, tailCoeff]
        by_cases hle : ‖complexGaussCoeff F g ξ‖ ≤ M
        · simp only [hle, not_lt_of_ge hle, ↓reduceIte]; ring
        · simp only [hle, lt_of_not_ge hle, ↓reduceIte]; ring
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _)
          (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hM.le))).mpr fun x ↦ ?_
      rw [trigPolyMap_apply, ← Finset.sum_coe_sort F]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_steinhausCoord_of_mem t ξ.2, one_mul,
        norm_mFourier_apply, mul_one]
      exact mul_le_mul_of_nonneg_left (htail_le g ξ) (norm_nonneg _)
    have hint_bdd : Integrable (fun t : UnitAddTorus F ↦
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * bddCoeff g ξ * c ξ)‖) (haarMeasure F) := by
      simpa only [mul_assoc] using
        integrable_norm_trigPolyMap_steinhaus_coeff F (fun ξ ↦ bddCoeff g ξ * c ξ)
    have hpt_int : ∫ t : UnitAddTorus F,
        ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
        ∂haarMeasure F ≤
        ∫ t : UnitAddTorus F,
          (‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * bddCoeff g ξ * c ξ)‖ +
            ∑ ξ : F, ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M)) ∂haarMeasure F := by
      refine integral_mono ?_ (hint_bdd.add (integrable_const _)) hsplit_t
      have : Integrable (fun t : UnitAddTorus F ↦
          ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * (c ξ * complexGaussCoeff F g ξ))‖)
          (haarMeasure F) :=
        integrable_norm_trigPolyMap_steinhaus_coeff F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)
      simpa only [mul_assoc] using this
    rw [integral_add hint_bdd (integrable_const _), integral_const, probReal_univ,
      one_smul] at hpt_int
    exact hpt_int.trans (add_le_add (integral_steinhaus_contraction F c (bddCoeff g) hM
      (hbdd_le g)) le_rfl)
  have hint_sq (p : F × Fin 2) :
      Integrable (fun g : E ↦ g p ^ 2) (stdGaussian E) := by
    have h2 := (TauCeti.Probability.memLp_inner_stdGaussian
      (EuclideanSpace.single p (1 : ℝ)) 2 (by simp)).integrable_norm_pow (by norm_num)
    simpa [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs] using h2
  have hint_term (ξ : F) :
      Integrable (fun g : E ↦ ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M)) (stdGaussian E) :=
    ((((hint_sq (ξ, 0)).add (hint_sq (ξ, 1))).div_const M).const_mul _).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hint_tail_sum : Integrable (fun g : E ↦
      ∑ ξ : F, ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M)) (stdGaussian E) :=
    integrable_finsetSum Finset.univ fun ξ _ ↦ hint_term ξ
  have hint_outer_lhs : Integrable (fun g : E ↦ ∫ t : UnitAddTorus F,
      ‖trigPolyMap F (fun ξ ↦ steinhausCoord F t ξ * c ξ * complexGaussCoeff F g ξ)‖
      ∂haarMeasure F) (stdGaussian E) :=
    (integrable_trigPolyMap_steinhaus_prod F c).integral_prod_right
  have hint_outer_rhs : Integrable (fun g : E ↦
      M * Istein + ∑ ξ : F, ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M)) (stdGaussian E) :=
    (integrable_const _).add hint_tail_sum
  have hint_sq_val (p : F × Fin 2) : ∫ g : E, g p ^ 2 ∂stdGaussian E = 1 := by
    have hval := TauCeti.Probability.integral_sq_inner_stdGaussian (EuclideanSpace.single p (1 : ℝ))
    simpa [EuclideanSpace.inner_single_left, PiLp.norm_single] using hval
  have hint_tail_val : ∫ g : E,
      (M * Istein + ∑ ξ : F, ‖c ξ.1‖ * ((g (ξ, 0) ^ 2 + g (ξ, 1) ^ 2) / M)) ∂stdGaussian E =
      M * Istein + (2 / M) * ∑ ξ ∈ F, ‖c ξ‖ := by
    rw [integral_add (integrable_const _) hint_tail_sum, integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ (fun ξ _ ↦ hint_term ξ)]
    congr 1
    rw [← Finset.sum_coe_sort F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [integral_const_mul, integral_div, integral_add (hint_sq (ξ, 0)) (hint_sq (ξ, 1)),
      hint_sq_val (ξ, 0), hint_sq_val (ξ, 1)]
    ring
  have hbound : ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E ≤
      M * Istein + (2 / M) * ∑ ξ ∈ F, ‖c ξ‖ := by
    rw [hswap, ← hint_tail_val]
    exact integral_mono hint_outer_lhs hint_outer_rhs hinner_pt
  have hcomb : ∑ ξ ∈ F, ‖c ξ‖ ≤ K * (M * Istein + (2 / M) * ∑ ξ ∈ F, ‖c ξ‖) :=
    hgauss.trans (mul_le_mul_of_nonneg_left hbound hK.le)
  have hKmul : K * (2 / M) = 1 / 8 := by dsimp [M]; field_simp [hK.ne']; norm_num
  have hKM : K * M = 16 * K ^ 2 := by dsimp [M]; ring
  have h78 : (7 / 8 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ ≤ 16 * K ^ 2 * Istein := by
    have hcomb' : ∑ ξ ∈ F, ‖c ξ‖ ≤ K * M * Istein + (K * (2 / M)) * ∑ ξ ∈ F, ‖c ξ‖ := by
      linarith
    rw [hKmul, hKM] at hcomb'
    linarith
  have hIstein : 0 ≤ Istein := integral_nonneg fun _ ↦ norm_nonneg _
  calc ∑ ξ ∈ F, ‖c ξ‖ = (8 / 7 : ℝ) * ((7 / 8 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖) := by ring
    _ ≤ (8 / 7 : ℝ) * (16 * K ^ 2 * Istein) :=
        mul_le_mul_of_nonneg_left h78 (by norm_num)
    _ ≤ 32 * K ^ 2 * Istein := by
        have : (8 / 7 : ℝ) * (16 * K ^ 2) ≤ 32 * K ^ 2 := by nlinarith [sq_nonneg K]
        nlinarith [hIstein]
    _ = steinhausSidonConst C * Istein := by rfl

/-- Existential form of Pisier's Steinhaus random Sidon theorem (`0 ∉ S`). -/
theorem HasSubgaussianLambda.steinhaus_random_sidon {S : Set (d → ℤ)}
    (hS : HasSubgaussianLambda S) (h0 : (0 : d → ℤ) ∉ S) :
    IsSteinhausRandomSidon S :=
  let ⟨C, _, hSC⟩ := hS
  ⟨steinhausSidonConst C, (steinhausSidonConst_pos C).le, hSC.steinhaus_random_sidon h0⟩

end Contraction

end UnitAddTorus
