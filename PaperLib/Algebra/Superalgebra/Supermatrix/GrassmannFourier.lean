module

public import PaperLib.Algebra.Superalgebra.Supermatrix.GrassmannSuperfunction
public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Physics-Convention Bosonic Fourier Transform and Grassmann Dirac Kernel

Physics-convention bosonic Fourier transforms on scalar Schwartz functions and Grassmann-valued
`SchwartzSuperfunction`s, Gaussian Fourier evaluation, and the Grassmann Fourier-Dirac kernel
identity on `ComplexGrassmannAlgebra K` under standard Lean axioms.

## Main declarations

- `PaperLib.Superalgebra.physFourier`, `PaperLib.Superalgebra.physFourierInv`,
  `PaperLib.Superalgebra.physFourierInv_physFourier`,
  `PaperLib.Superalgebra.physFourier_physFourierInv`,
  `PaperLib.Superalgebra.physFourier_gaussian`: physics-convention bosonic Fourier transform,
  inverse, inversion identities, and complex Gaussian evaluation on `𝓢(E, ℂ)`.
- `PaperLib.Superalgebra.physFourierSuper`, `PaperLib.Superalgebra.physFourierInvSuper`,
  `PaperLib.Superalgebra.physFourierInvSuper_physFourierSuper`,
  `PaperLib.Superalgebra.physFourierSuper_physFourierInvSuper`: coordinatewise Fourier transforms
  on `SchwartzSuperfunction E K`.
- `PaperLib.Superalgebra.grassmannDiracPair`, `PaperLib.Superalgebra.grassmannDiracKernel`,
  `PaperLib.Superalgebra.berezinIntegral_grassmannDiracKernel_tau`,
  `PaperLib.Superalgebra.berezinIntegral_grassmannDiracKernel`,
  `PaperLib.Superalgebra.berezinIntegral_grassmannDiracKernel_inv`,
  `PaperLib.Superalgebra.berezinIntegral_grassmannDiracKernel_self`: Grassmann Fourier-Dirac
  kernel and iterated Berezin reproducing identities.
-/

public section

open scoped ExteriorAlgebra SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory Filter Topology
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### 1. Physics-convention Fourier transform on Schwartz spaces -/

section PhysFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Physics-convention bosonic Fourier transform
`(physFourier f) ξ = ∫ x, exp (-i ⟪x, ξ⟫) f x`. -/
noncomputable def physFourier (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')).symm (𝓕 f)

/-- Definitional unfolding of `physFourier`. -/
theorem physFourier_def (f : 𝓢(E, ℂ)) :
    physFourier f = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')).symm
      (𝓕 f) := by
  rw [physFourier]

/-- Integral representation of `physFourier`. -/
theorem physFourier_apply (f : 𝓢(E, ℂ)) (ξ : E) :
    physFourier f ξ = ∫ x : E, Complex.exp (-Complex.I * (⟪x, ξ⟫ : ℂ)) * f x := by
  rw [physFourier_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hinner : -2 * Real.pi *
      ⟪x, (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
        (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')).symm ξ⟫ = -⟪x, ξ⟫ := by
    change -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • ξ⟫ = -⟪x, ξ⟫
    rw [real_inner_smul_right]; field_simp [Real.two_pi_pos.ne']
  dsimp only; rw [hinner, smul_eq_mul]; congr 2; push_cast; ring

/-- Physics-convention inverse bosonic Fourier transform
`(physFourierInv f) x = (2π)⁻¹ ^ finrank ℝ E * ∫ ξ, exp (i ⟪x, ξ⟫) f ξ`. -/
noncomputable def physFourierInv (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')) f)

/-- Definitional unfolding of `physFourierInv`. -/
theorem physFourierInv_def (f : 𝓢(E, ℂ)) :
    physFourierInv f = 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')) f) := by
  rw [physFourierInv]

/-- Integral representation of `physFourierInv`. -/
theorem physFourierInv_apply (f : 𝓢(E, ℂ)) (x : E) :
    physFourierInv f x = ((2 * Real.pi : ℂ)⁻¹ ^ Module.finrank ℝ E) *
      ∫ ξ : E, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * f ξ := by
  rw [physFourierInv_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  let H : E → ℂ := fun w ↦
    Complex.exp (↑(2 * Real.pi * ⟪w, x⟫) * Complex.I) • f ((2 * Real.pi) • w)
  have hcomp := MeasureTheory.Measure.integral_comp_smul volume H (2 * Real.pi)⁻¹
  rw [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg Real.two_pi_pos.le _)] at hcomp
  have hinv : ∫ w : E, H w =
      ((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E) • ∫ ξ : E, H ((2 * Real.pi)⁻¹ • ξ) := by
    rw [hcomp, smul_smul, ← mul_pow, inv_mul_cancel₀ Real.two_pi_pos.ne', one_pow, one_smul]
  change ∫ w : E, H w = _
  rw [hinv, Complex.real_smul]; push_cast; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp [H]; rw [smul_inv_smul₀ Real.two_pi_pos.ne', real_inner_smul_left,
    mul_inv_cancel_left₀ Real.two_pi_pos.ne', real_inner_comm]
  congr 2; ring

/-- Physics-convention Fourier inversion on Schwartz space: `physFourierInv (physFourier f) = f`. -/
@[simp]
theorem physFourierInv_physFourier (f : 𝓢(E, ℂ)) :
    physFourierInv (physFourier f) = f := by
  have hcomp : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne'))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')).symm
        (𝓕 f)) = 𝓕 f := by ext y; simp
  rw [physFourierInv_def, physFourier_def, hcomp, FourierPair.fourierInv_fourier_eq]

/-- Pointwise physics-convention Fourier inversion formula. -/
theorem physFourierInv_physFourier_apply (f : 𝓢(E, ℂ)) (x : E) :
    ((2 * Real.pi : ℂ)⁻¹ ^ Module.finrank ℝ E) *
      ∫ ξ : E, Complex.exp (Complex.I * (⟪x, ξ⟫ : ℂ)) * physFourier f ξ = f x := by
  rw [← physFourierInv_apply, physFourierInv_physFourier]

/-- Forward-after-inverse physics Fourier identity: `physFourier (physFourierInv f) = f`. -/
@[simp]
theorem physFourier_physFourierInv (f : 𝓢(E, ℂ)) :
    physFourier (physFourierInv f) = f := by
  rw [physFourier_def, physFourierInv_def, FourierInvPair.fourier_fourierInv_eq]; ext y; simp

/-- Physics-convention Fourier transform of a complex Gaussian `x ↦ exp (-b ‖x‖^2)` (`Re b > 0`). -/
theorem physFourier_gaussian {b : ℂ} (hb : 0 < b.re) (ξ : E) :
    physFourier (SchwartzMap.gaussian hb) ξ =
      (Real.pi / b) ^ (Module.finrank ℝ E / 2 : ℂ) * Complex.exp (-‖ξ‖ ^ 2 / (4 * b)) := by
  rw [physFourier_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb]
  congr 2
  change -↑Real.pi ^ 2 * ↑‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2 / b = -↑‖ξ‖ ^ 2 / (4 * b)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  push_cast; field_simp [Real.pi_ne_zero]; ring

/-- Coordinatewise physics-convention Fourier transform on `SchwartzSuperfunction E K`. -/
noncomputable def physFourierSuper {K : ℕ} (F : SchwartzSuperfunction E K) :
    SchwartzSuperfunction E K where
  coeff S := physFourier (F.coeff S)

/-- Definitional unfolding of `physFourierSuper`. -/
theorem physFourierSuper_coeff {K : ℕ} (F : SchwartzSuperfunction E K)
    (S : Finset (Fin (2 * K))) :
    (physFourierSuper F).coeff S = physFourier (F.coeff S) := by
  rw [physFourierSuper]

/-- Coordinatewise physics-convention inverse Fourier transform on `SchwartzSuperfunction E K`. -/
noncomputable def physFourierInvSuper {K : ℕ} (F : SchwartzSuperfunction E K) :
    SchwartzSuperfunction E K where
  coeff S := physFourierInv (F.coeff S)

/-- Definitional unfolding of `physFourierInvSuper`. -/
theorem physFourierInvSuper_coeff {K : ℕ} (F : SchwartzSuperfunction E K)
    (S : Finset (Fin (2 * K))) :
    (physFourierInvSuper F).coeff S = physFourierInv (F.coeff S) := by
  rw [physFourierInvSuper]

@[simp]
theorem physFourierInvSuper_physFourierSuper {K : ℕ} (F : SchwartzSuperfunction E K) :
    physFourierInvSuper (physFourierSuper F) = F := by
  ext S : 2; exact physFourierInv_physFourier (F.coeff S)

@[simp]
theorem physFourierSuper_physFourierInvSuper {K : ℕ} (F : SchwartzSuperfunction E K) :
    physFourierSuper (physFourierInvSuper F) = F := by
  ext S : 2; exact physFourier_physFourierInv (F.coeff S)

end PhysFourier

/-! ### 2. Grassmann Fourier-Dirac kernel and reproducing identity -/

section GrassmannDiracKernel

open scoped TensorProduct

private lemma basis_mem_exteriorPower_local (K : ℕ) (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra S ∈ ⋀[ℂ]^S.card (Fin K ⊕ Fin K → ℂ) := by
  let s : Set.powersetCard (Fin (2 * K)) S.card := Set.powersetCard.ofCard rfl
  have hs : (s : Finset (Fin (2 * K))) = S := rfl
  rw [← hs, ExteriorAlgebra.basis_eq_coe_basis]
  exact ((grassmannBasis K).exteriorPower S.card s).prop

private lemma ι_mul_ι_swap {X : Type*} [AddCommGroup X] [Module ℂ X] (x y : X) :
    ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y =
      -(ExteriorAlgebra.ι ℂ y * ExteriorAlgebra.ι ℂ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

private lemma ι_mul_ι_mul_ι_eq_zero {X : Type*} [AddCommGroup X] [Module ℂ X] (x y : X) :
    ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y * ExteriorAlgebra.ι ℂ x = 0 := by
  rw [mul_assoc, ι_mul_ι_swap y x, mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
    neg_zero]

private lemma commute_of_commute_ι {X : Type*} [AddCommGroup X] [Module ℂ X]
    {c : ExteriorAlgebra ℂ X} (hc : ∀ z : X, Commute c (ExteriorAlgebra.ι ℂ z))
    (w : ExteriorAlgebra ℂ X) : Commute c w := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commute_algebraMap_right r c
  | ι z => exact hc z
  | mul a b iha ihb => exact iha.mul_right ihb
  | add a b iha ihb => exact iha.add_right ihb

private lemma commute_ι_mul_ι {X : Type*} [AddCommGroup X] [Module ℂ X] (x y : X)
    (w : ExteriorAlgebra ℂ X) :
    Commute (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) w := by
  refine commute_of_commute_ι (fun z ↦ ?_) w
  change (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) * ExteriorAlgebra.ι ℂ z =
    ExteriorAlgebra.ι ℂ z * (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y)
  rw [mul_assoc, ι_mul_ι_swap y z, mul_neg, ← mul_assoc, ι_mul_ι_swap x z, neg_mul, neg_neg,
    mul_assoc]

private lemma prod_linearMap_ext {M N P : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {Φ₁ Φ₂ : ExteriorAlgebra ℂ (M × N) →ₗ[ℂ] P}
    (h : ∀ (α : ExteriorAlgebra ℂ M) (β : ExteriorAlgebra ℂ N),
      Φ₁ (ExteriorAlgebra.map (LinearMap.inl ℂ M N) α *
        ExteriorAlgebra.map (LinearMap.inr ℂ M N) β) =
      Φ₂ (ExteriorAlgebra.map (LinearMap.inl ℂ M N) α *
        ExteriorAlgebra.map (LinearMap.inr ℂ M N) β)) :
    Φ₁ = Φ₂ := by
  let e : ExteriorAlgebra ℂ M ⊗[ℂ] ExteriorAlgebra ℂ N ≃ₗ[ℂ] ExteriorAlgebra ℂ (M × N) :=
    (GradedTensorProduct.of ℂ (fun i : ℕ ↦ ⋀[ℂ]^i M) (fun i : ℕ ↦ ⋀[ℂ]^i N)).trans
      (ExteriorAlgebra.prodEquivTensor ℂ M N).symm.toLinearEquiv
  have hcomp : Φ₁ ∘ₗ e.toLinearMap = Φ₂ ∘ₗ e.toLinearMap := TensorProduct.ext' h
  exact LinearMap.ext fun z ↦ (congrArg Φ₁ (e.apply_symm_apply z)).symm.trans
    ((LinearMap.congr_fun hcomp (e.symm z)).trans (congrArg Φ₂ (e.apply_symm_apply z)))

private lemma list_ι_prod_mem_exteriorPower {X : Type*} [AddCommGroup X] [Module ℂ X]
    (L : List X) : (L.map (ExteriorAlgebra.ι ℂ)).prod ∈ ⋀[ℂ]^L.length X := by
  induction L with
  | nil => exact SetLike.one_mem_graded (fun d ↦ ⋀[ℂ]^d X)
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one a) ih

private noncomputable def degLeInl (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (m : ℕ) : Submodule ℂ (ExteriorAlgebra ℂ (V × W)) :=
  Submodule.span ℂ
    { z | ∃ (L : List V) (_ : L.length ≤ m) (w : ExteriorAlgebra ℂ W),
      z = ExteriorAlgebra.map (LinearMap.inl ℂ V W) (L.map (ExteriorAlgebra.ι ℂ)).prod *
        ExteriorAlgebra.map (LinearMap.inr ℂ V W) w }

private lemma mul_inl_ι_mem_degLeInl {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (v : V) {m : ℕ} {z : ExteriorAlgebra ℂ (V × W)}
    (hz : z ∈ degLeInl V W m) :
    ExteriorAlgebra.map (LinearMap.inl ℂ V W) (ExteriorAlgebra.ι ℂ v) * z ∈
      degLeInl V W (m + 1) := by
  have hle : degLeInl V W m ≤ (degLeInl V W (m + 1)).comap
      (LinearMap.mulLeft ℂ
        (ExteriorAlgebra.map (LinearMap.inl ℂ V W) (ExteriorAlgebra.ι ℂ v))) := by
    rw [degLeInl, Submodule.span_le]
    rintro _ ⟨L, hL, w, rfl⟩
    exact Submodule.subset_span
      ⟨v :: L, by simp; omega, w, by simp [LinearMap.mulLeft_apply, mul_assoc]⟩
  exact hle hz

private lemma inr_ι_mul_inl_list {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (w₀ : W) (L : List V) :
    ExteriorAlgebra.map (LinearMap.inr ℂ V W) (ExteriorAlgebra.ι ℂ w₀) *
      ExteriorAlgebra.map (LinearMap.inl ℂ V W) (L.map (ExteriorAlgebra.ι ℂ)).prod =
    ((-1 : ℂ) ^ L.length) •
      (ExteriorAlgebra.map (LinearMap.inl ℂ V W) (L.map (ExteriorAlgebra.ι ℂ)).prod *
        ExteriorAlgebra.map (LinearMap.inr ℂ V W) (ExteriorAlgebra.ι ℂ w₀)) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ExteriorAlgebra.map_apply_ι,
      List.length_cons, pow_succ']
    rw [← mul_assoc, ι_mul_ι_swap (LinearMap.inr ℂ V W w₀) (LinearMap.inl ℂ V W v), neg_mul,
      mul_assoc, ← ExteriorAlgebra.map_apply_ι (LinearMap.inr ℂ V W) w₀, ih, mul_smul_comm,
      ← neg_smul, neg_one_mul, ← mul_assoc]

private lemma mul_inr_ι_mem_degLeInl {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (w₀ : W) {m : ℕ} {z : ExteriorAlgebra ℂ (V × W)}
    (hz : z ∈ degLeInl V W m) :
    ExteriorAlgebra.map (LinearMap.inr ℂ V W) (ExteriorAlgebra.ι ℂ w₀) * z ∈ degLeInl V W m := by
  have hle : degLeInl V W m ≤ (degLeInl V W m).comap
      (LinearMap.mulLeft ℂ
        (ExteriorAlgebra.map (LinearMap.inr ℂ V W) (ExteriorAlgebra.ι ℂ w₀))) := by
    rw [degLeInl, Submodule.span_le]
    rintro _ ⟨L, hL, w, rfl⟩
    change _ * (_ * _) ∈ degLeInl V W m
    rw [← mul_assoc, inr_ι_mul_inl_list, smul_mul_assoc, mul_assoc, ← map_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, hL, _, rfl⟩)
  exact hle hz

private lemma prodFiberIntegral_berezin_eq_zero_of_mem_degLeInl {K m : ℕ}
    {W : Type*} [AddCommGroup W] [Module ℂ W] (hm : m < 2 * K)
    {z : ExteriorAlgebra ℂ ((Fin K ⊕ Fin K → ℂ) × W)}
    (hz : z ∈ degLeInl (Fin K ⊕ Fin K → ℂ) W m) :
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K) z = 0 := by
  have hle : degLeInl (Fin K ⊕ Fin K → ℂ) W m ≤
      LinearMap.ker (ExteriorAlgebra.prodFiberIntegral (berezinIntegral K) :
        ExteriorAlgebra ℂ ((Fin K ⊕ Fin K → ℂ) × W) →ₗ[ℂ] ExteriorAlgebra ℂ W) := by
    rw [degLeInl, Submodule.span_le]
    rintro _ ⟨L, hL, w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr,
      berezinIntegral_eq_zero_of_mem_exteriorPower_lt (list_ι_prod_mem_exteriorPower L)
        (lt_of_le_of_lt hL hm), zero_smul]
  exact LinearMap.mem_ker.mp (hle hz)

private lemma prodFiberIntegral_berezin_comp_shear_top {K : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℂ W] (g : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] W)
    (β : ExteriorAlgebra ℂ W) :
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
      (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id LinearMap.id +
        (LinearMap.inr ℂ _ W) ∘ₗ g ∘ₗ (LinearMap.fst ℂ _ W))
        (ExteriorAlgebra.map (LinearMap.inl ℂ _ W)
          (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod *
          ExteriorAlgebra.map (LinearMap.inr ℂ _ W) β)) =
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
      (ExteriorAlgebra.map (LinearMap.inl ℂ _ W)
        (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod *
        ExteriorAlgebra.map (LinearMap.inr ℂ _ W) β) := by
  let V := Fin K ⊕ Fin K → ℂ
  let ιL := ExteriorAlgebra.map (LinearMap.inl ℂ V W)
  let ιR := ExteriorAlgebra.map (LinearMap.inr ℂ V W)
  let P : ExteriorAlgebra ℂ (V × W) →ₗ[ℂ] ExteriorAlgebra ℂ W :=
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
  let Ψ : V × W →ₗ[ℂ] V × W :=
    LinearMap.prodMap LinearMap.id LinearMap.id +
      (LinearMap.inr ℂ V W) ∘ₗ g ∘ₗ (LinearMap.fst ℂ V W)
  let Ω : ComplexGrassmannAlgebra K :=
    (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod
  have hΨ_inr : ExteriorAlgebra.map Ψ (ιR β) = ιR β := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; congr 1; ext w; simp [ιR, Ψ]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · change P (ExteriorAlgebra.map Ψ (ιL Ω * ιR β)) = P (ιL Ω * ιR β)
    have hΩ0 : Ω = 1 := by simp [Ω]
    rw [hΩ0, map_one, one_mul, hΨ_inr]
  · let S_L (L : List V) := ιL (L.map (ExteriorAlgebra.ι ℂ)).prod
    have hmono : ∀ {a b : ℕ}, a ≤ b → degLeInl V W a ≤ degLeInl V W b := fun hab ↦
      Submodule.span_mono fun _ h ↦ by
        rcases h with ⟨L', hL', w, hw⟩; exact ⟨L', hL'.trans hab, w, hw⟩
    have hlist : ∀ L : List V, ExteriorAlgebra.map Ψ (S_L L) ∈ degLeInl V W L.length ∧
        ∀ m : ℕ, L.length ≤ m + 1 → ExteriorAlgebra.map Ψ (S_L L) - S_L L ∈ degLeInl V W m := by
      intro L; induction L with
      | nil =>
        refine ⟨Submodule.subset_span ⟨[], le_rfl, 1, by simp [S_L, ιL]⟩, fun m _ ↦ ?_⟩
        simp [S_L, ιL]
      | cons v L ih =>
        have hι : ExteriorAlgebra.map Ψ (ιL (ExteriorAlgebra.ι ℂ v)) =
            ιL (ExteriorAlgebra.ι ℂ v) + ιR (ExteriorAlgebra.ι ℂ (g v)) := by
          simp [ιL, ιR, Ψ, ← map_add]
        have hSL : S_L (v :: L) = ιL (ExteriorAlgebra.ι ℂ v) * S_L L := by simp [S_L, ιL]
        have hstep : ExteriorAlgebra.map Ψ (S_L (v :: L)) =
            (ιL (ExteriorAlgebra.ι ℂ v) + ιR (ExteriorAlgebra.ι ℂ (g v))) *
              ExteriorAlgebra.map Ψ (S_L L) := by rw [hSL, map_mul, hι]
        refine ⟨?_, fun m hm ↦ ?_⟩
        · rw [hstep, add_mul, List.length_cons]
          exact add_mem (mul_inl_ι_mem_degLeInl v ih.1)
            (hmono (Nat.le_succ _) (mul_inr_ι_mem_degLeInl (g v) ih.1))
        · have hdiff : ExteriorAlgebra.map Ψ (S_L (v :: L)) - S_L (v :: L) =
              ιL (ExteriorAlgebra.ι ℂ v) * (ExteriorAlgebra.map Ψ (S_L L) - S_L L) +
              ιR (ExteriorAlgebra.ι ℂ (g v)) * ExteriorAlgebra.map Ψ (S_L L) := by
            rw [hstep, hSL, add_mul, mul_sub]; exact add_sub_right_comm _ _ _
          rw [hdiff]
          have hLle : L.length ≤ m := Nat.succ_le_succ_iff.mp hm
          have hterm2 := hmono hLle (mul_inr_ι_mem_degLeInl (g v) ih.1)
          rcases m with _ | m'
          · have hL0 : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLle)
            subst hL0
            simpa only [S_L, List.map_nil, List.prod_nil, map_one, sub_self, mul_zero,
              zero_add] using hterm2
          · exact add_mem (mul_inl_ι_mem_degLeInl v (ih.2 m' hLle)) hterm2
    let L : List V := List.flatten
      (List.ofFn fun p : Fin K ↦ [Pi.single (Sum.inr p) 1, Pi.single (Sum.inl p) 1])
    have hLprod : S_L L = ιL Ω := by
      simp [S_L, L, Ω, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def,
        grassmannConjGen_def, grassmannGen_def]
    have hLlen : L.length = 2 * K := by
      simp [L, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]
    have hdiff := (hlist L).2 (2 * K - 1) (by omega)
    rw [hLprod] at hdiff
    have hmul : (ExteriorAlgebra.map Ψ (ιL Ω) - ιL Ω) * ιR β ∈ degLeInl V W (2 * K - 1) := by
      have hle : degLeInl V W (2 * K - 1) ≤
          (degLeInl V W (2 * K - 1)).comap (LinearMap.mulRight ℂ (ιR β)) := by
        rw [degLeInl, Submodule.span_le]
        rintro _ ⟨L', hL', w, rfl⟩
        change (_ * _) * _ ∈ degLeInl V W (2 * K - 1)
        rw [mul_assoc, ← map_mul]; exact Submodule.subset_span ⟨L', hL', w * β, rfl⟩
      exact hle hdiff
    change P (ExteriorAlgebra.map Ψ (ιL Ω * ιR β)) = P (ιL Ω * ιR β)
    rw [map_mul, hΨ_inr]
    have hker := prodFiberIntegral_berezin_eq_zero_of_mem_degLeInl (K := K) (by omega) hmul
    rw [sub_mul, map_sub, sub_eq_zero] at hker; exact hker

private lemma sum_pow_two_mul_of_cube_eq_zero {R : Type*} [Ring R] [Algebra ℂ R] :
    ∀ (n : ℕ) (Y : Fin n → R), (∀ p q, Commute (Y p) (Y q)) → (∀ p, Y p ^ 3 = 0) →
      (∑ p : Fin n, Y p) ^ (2 * n + 1) = 0 ∧
      (∑ p : Fin n, Y p) ^ (2 * n) =
        ((2 * n).factorial : ℂ) • (List.ofFn fun p : Fin n ↦ (2 : ℂ)⁻¹ • (Y p ^ 2)).prod
  | 0, _, _, _ => by simp
  | m + 1, Y, hcomm, hcube => by
    let T : R := ∑ j : Fin m, Y j.succ
    have ih := sum_pow_two_mul_of_cube_eq_zero m (fun j ↦ Y j.succ)
      (fun j₁ j₂ ↦ hcomm j₁.succ j₂.succ) (fun j ↦ hcube j.succ)
    have hsum : (∑ p : Fin (m + 1), Y p) = Y 0 + T := Fin.sum_univ_succ Y
    have hcomm0 : Commute (Y 0) T := Commute.sum_right _ _ _ fun j _ ↦ hcomm 0 j.succ
    have hzero : ∀ d : ℕ, 2 * m + 2 ≤ d → ∀ i ∈ Finset.range (d + 1), i ≠ 2 →
        (Y 0 ^ i * T ^ (d - i)) * (d.choose i : R) = 0 := fun d hd i hi hi2 ↦ by
      have hi' : i < d + 1 := Finset.mem_range.mp hi
      by_cases hi3 : 3 ≤ i
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi3
        rw [pow_add, hcube 0, zero_mul, zero_mul, zero_mul]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 2 * m + 1 ≤ d - i)
        rw [hk, pow_add, ih.1, zero_mul, mul_zero, zero_mul]
    refine ⟨?_, ?_⟩
    · rw [hsum, show 2 * (m + 1) + 1 = 2 * m + 3 by omega, hcomm0.add_pow]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      by_cases hi2 : i = 2
      · subst hi2; rw [show 2 * m + 3 - 2 = 2 * m + 1 by omega, ih.1, mul_zero, zero_mul]
      · exact hzero _ (by omega) i hi hi2
    · rw [hsum, show 2 * (m + 1) = 2 * m + 2 by omega, hcomm0.add_pow, Finset.sum_eq_single 2]
      · dsimp only [T]
        rw [show 2 * m + 2 - 2 = 2 * m by omega, ih.2, List.ofFn_succ, List.prod_cons,
          Algebra.mul_smul_comm, ← map_natCast (algebraMap ℂ R),
          Algebra.algebraMap_eq_smul_one (A := R) (((2 * m + 2).choose 2 : ℕ) : ℂ),
          Algebra.mul_smul_comm, mul_one, smul_smul, Algebra.smul_mul_assoc, smul_smul]
        congr 1
        have hnat : ((2 * m).factorial : ℂ) * ((2 * m + 2).choose 2 : ℂ) * (2 : ℂ) =
            ((2 * m + 2).factorial : ℂ) := by
          exact_mod_cast (by
            have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ 2 * m + 2)
            simpa [Nat.factorial_two, mul_comm, mul_left_comm, mul_assoc] using h)
        linear_combination (2 : ℂ)⁻¹ * hnat
      · intro i hi hne; exact hzero _ le_rfl i hi hne
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma list_ofFn_mul_prod_of_commute {A : Type*} [Monoid A] :
    ∀ (n : ℕ) (u v : Fin n → A), (∀ p q, Commute (u p) (v q)) →
      (List.ofFn fun p : Fin n ↦ u p * v p).prod = (List.ofFn u).prod * (List.ofFn v).prod
  | 0, _, _, _ => by simp
  | m + 1, u, v, hcomm => by
    have ih := list_ofFn_mul_prod_of_commute m (fun p ↦ u p.succ) (fun p ↦ v p.succ)
      (fun p q ↦ hcomm p.succ q.succ)
    have hc : Commute (v 0) (List.ofFn fun p ↦ u p.succ).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hx; exact (hcomm q.succ 0).symm
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, mul_assoc (u 0), ← mul_assoc (v 0), hc.eq, mul_assoc, mul_assoc]

/-- Quadratic Grassmann Fourier pairing `∑ p, (τ_p^* θ_p + τ_p θ_p^*)` on
`(Fin K ⊕ Fin K → ℂ) × (Fin K ⊕ Fin K → ℂ)`. -/
noncomputable def grassmannDiracPair (K : ℕ) :
    ExteriorAlgebra ℂ ((Fin K ⊕ Fin K → ℂ) × (Fin K ⊕ Fin K → ℂ)) :=
  ∑ p : Fin K,
    (ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ _ _ (Pi.single (Sum.inr p) 1)) *
      ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ _ _ (Pi.single (Sum.inl p) 1)) +
     ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ _ _ (Pi.single (Sum.inl p) 1)) *
      ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ _ _ (Pi.single (Sum.inr p) 1)))

/-- Definitional unfolding of `grassmannDiracPair`. -/
theorem grassmannDiracPair_def (K : ℕ) :
    grassmannDiracPair K =
      ∑ p : Fin K,
        (ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ _ _ (Pi.single (Sum.inr p) 1)) *
          ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ _ _ (Pi.single (Sum.inl p) 1)) +
         ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ _ _ (Pi.single (Sum.inl p) 1)) *
          ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ _ _ (Pi.single (Sum.inr p) 1))) := by
  rw [grassmannDiracPair]

/-- Grassmann Fourier-Dirac exponential kernel `exp(a ∑_p (τ_p^* θ_p + τ_p θ_p^*))` on
`(Fin K ⊕ Fin K → ℂ) × (Fin K ⊕ Fin K → ℂ)`. -/
noncomputable def grassmannDiracKernel (K : ℕ) (a : ℂ) :
    ExteriorAlgebra ℂ ((Fin K ⊕ Fin K → ℂ) × (Fin K ⊕ Fin K → ℂ)) :=
  ∑ k ∈ Finset.range (2 * K + 1), (k.factorial : ℂ)⁻¹ • (a • grassmannDiracPair K) ^ k

/-- Definitional unfolding of `grassmannDiracKernel`. -/
theorem grassmannDiracKernel_def (K : ℕ) (a : ℂ) :
    grassmannDiracKernel K a =
      ∑ k ∈ Finset.range (2 * K + 1), (k.factorial : ℂ)⁻¹ • (a • grassmannDiracPair K) ^ k := by
  rw [grassmannDiracKernel]

/-- Inclusion of the integration variable `θ'` into `(τ, (θ', η))`. -/
noncomputable def grassmannDiracThetaIncl (K : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ]
      (Fin K ⊕ Fin K → ℂ) × ((Fin K ⊕ Fin K → ℂ) × W) :=
  (LinearMap.inr ℂ (Fin K ⊕ Fin K → ℂ) ((Fin K ⊕ Fin K → ℂ) × W)) ∘ₗ
    (LinearMap.inl ℂ (Fin K ⊕ Fin K → ℂ) W)

/-- Difference embedding `(τ, θ') ↦ (τ, (θ', -ηMap θ'))` into `(τ, (θ', η))`. -/
noncomputable def grassmannDiracDiffIncl (K : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ηMap : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] W) :
    (Fin K ⊕ Fin K → ℂ) × (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ]
      (Fin K ⊕ Fin K → ℂ) × ((Fin K ⊕ Fin K → ℂ) × W) :=
  LinearMap.prodMap LinearMap.id
    (LinearMap.inl ℂ (Fin K ⊕ Fin K → ℂ) W -
      (LinearMap.inr ℂ (Fin K ⊕ Fin K → ℂ) W) ∘ₗ ηMap)

/-- Integrating `grassmannDiracKernel K a` over `τ` yields
`a ^ (2 * K) • ∏_p θ_p^* θ_p`. -/
theorem berezinIntegral_grassmannDiracKernel_tau (K : ℕ) (a : ℂ) :
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K) (grassmannDiracKernel K a) =
      (a ^ (2 * K)) •
        (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod := by
  let V := Fin K ⊕ Fin K → ℂ
  let ιL := ExteriorAlgebra.map (LinearMap.inl ℂ V V)
  let ιR := ExteriorAlgebra.map (LinearMap.inr ℂ V V)
  let Y : Fin K → ExteriorAlgebra ℂ (V × V) := fun p ↦
    ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ V V (Pi.single (Sum.inr p) 1)) *
      ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ V V (Pi.single (Sum.inl p) 1)) +
    ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ V V (Pi.single (Sum.inl p) 1)) *
      ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ V V (Pi.single (Sum.inr p) 1))
  have hY_sq : ∀ p : Fin K, Y p ^ 2 = (2 : ℂ) •
      (ιL (grassmannConjGen K p * grassmannGen K p) *
        ιR (grassmannConjGen K p * grassmannGen K p)) := fun p ↦ by
    let v₁ := LinearMap.inl ℂ V V (Pi.single (Sum.inr p) 1)
    let w₁ := LinearMap.inr ℂ V V (Pi.single (Sum.inl p) 1)
    let v₂ := LinearMap.inl ℂ V V (Pi.single (Sum.inl p) 1)
    let w₂ := LinearMap.inr ℂ V V (Pi.single (Sum.inr p) 1)
    let a₁ := ExteriorAlgebra.ι ℂ v₁; let b₁ := ExteriorAlgebra.ι ℂ w₁
    let a₂ := ExteriorAlgebra.ι ℂ v₂; let b₂ := ExteriorAlgebra.ι ℂ w₂
    have h11 : (a₁ * b₁) * (a₁ * b₁) = 0 := by rw [← mul_assoc, ι_mul_ι_mul_ι_eq_zero, zero_mul]
    have h22 : (a₂ * b₂) * (a₂ * b₂) = 0 := by rw [← mul_assoc, ι_mul_ι_mul_ι_eq_zero, zero_mul]
    have h12 : (a₁ * b₁) * (a₂ * b₂) = (a₁ * a₂) * (b₂ * b₁) := by
      rw [mul_assoc a₁, ← mul_assoc b₁, ι_mul_ι_swap w₁ v₂, neg_mul, mul_neg, mul_assoc a₁,
        mul_assoc a₂, ι_mul_ι_swap w₁ w₂, mul_neg, mul_neg, neg_neg]
    have h21 : (a₂ * b₂) * (a₁ * b₁) = (a₁ * a₂) * (b₂ * b₁) := by
      rw [mul_assoc a₂, ← mul_assoc b₂, ι_mul_ι_swap w₂ v₁, neg_mul, mul_neg, ← mul_assoc a₂,
        ← mul_assoc a₂, ι_mul_ι_swap v₂ v₁, neg_mul, neg_mul, neg_neg, mul_assoc]
    change (a₁ * b₁ + a₂ * b₂) ^ 2 = _
    rw [sq, add_mul, mul_add, mul_add, h11, h22, h12, h21, zero_add, add_zero, ← two_smul ℂ]
    simp [ιL, ιR, a₁, b₁, a₂, b₂, v₁, w₁, v₂, w₂, grassmannConjGen_def, grassmannGen_def]
  have hY_cube : ∀ p : Fin K, Y p ^ 3 = 0 := fun p ↦ by
    rw [show 3 = 2 + 1 from rfl, pow_add, pow_one, hY_sq p, smul_mul_assoc]
    have hpair : ιR (grassmannConjGen K p * grassmannGen K p) =
        ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ V V (Pi.single (Sum.inr p) 1)) *
          ExteriorAlgebra.ι ℂ (LinearMap.inr ℂ V V (Pi.single (Sum.inl p) 1)) := by
      simp [ιR, grassmannConjGen_def, grassmannGen_def]
    have hleft : ιL (grassmannConjGen K p * grassmannGen K p) * Y p = 0 := by
      simp only [ιL, Y, grassmannConjGen_def, grassmannGen_def, map_mul,
        ExteriorAlgebra.map_apply_ι, mul_add, ← mul_assoc]
      have hzb : ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ V V (Pi.single (Sum.inr p) 1)) *
          ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ V V (Pi.single (Sum.inl p) 1)) *
          ExteriorAlgebra.ι ℂ (LinearMap.inl ℂ V V (Pi.single (Sum.inl p) 1)) = 0 := by
        rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
      rw [ι_mul_ι_mul_ι_eq_zero, zero_mul, hzb, zero_mul, add_zero]
    rw [hpair, mul_assoc, (commute_ι_mul_ι _ _ (Y p)).eq, ← mul_assoc, hleft, zero_mul, smul_zero]
  have hdeg : ∀ k : ℕ, (a • grassmannDiracPair K) ^ k ∈ degLeInl V V k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero]; exact Submodule.subset_span ⟨[], le_rfl, 1, by simp⟩
    | succ k ih =>
      rw [pow_succ', smul_mul_assoc]; refine Submodule.smul_mem _ _ ?_
      change (∑ p : Fin K, Y p) * _ ∈ degLeInl V V (k + 1)
      rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun p _ ↦ ?_
      change (_ * _ + _ * _) * _ ∈ degLeInl V V (k + 1)
      simp only [← ExteriorAlgebra.map_apply_ι, add_mul, mul_assoc]
      exact add_mem (mul_inl_ι_mem_degLeInl _ (mul_inr_ι_mem_degLeInl _ ih))
        (mul_inl_ι_mem_degLeInl _ (mul_inr_ι_mem_degLeInl _ ih))
  rw [grassmannDiracKernel_def, map_sum, Finset.sum_eq_single (2 * K)]
  · rw [show grassmannDiracPair K = ∑ p : Fin K, Y p from rfl, map_smul, smul_pow, map_smul,
      (sum_pow_two_mul_of_cube_eq_zero K Y
        (fun p q ↦ (commute_ι_mul_ι _ _ (Y q)).add_left (commute_ι_mul_ι _ _ (Y q)))
        hY_cube).2, map_smul]
    have hprod_eq : (List.ofFn fun p : Fin K ↦ (2 : ℂ)⁻¹ • (Y p ^ 2)).prod =
        ιL (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod *
          ιR (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod := by
      have hterm : ∀ p : Fin K, (2 : ℂ)⁻¹ • (Y p ^ 2) =
          ιL (grassmannConjGen K p * grassmannGen K p) *
            ιR (grassmannConjGen K p * grassmannGen K p) :=
        fun p ↦ by rw [hY_sq p, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      simp_rw [hterm, map_list_prod, List.map_ofFn]
      exact list_ofFn_mul_prod_of_commute K
        (fun p ↦ ιL (grassmannConjGen K p * grassmannGen K p))
        (fun p ↦ ιR (grassmannConjGen K p * grassmannGen K p)) fun p q ↦ by
          simpa [ιR, grassmannConjGen_def, grassmannGen_def] using
            (commute_ι_mul_ι (LinearMap.inr ℂ V V (Pi.single (Sum.inr q) 1))
              (LinearMap.inr ℂ V V (Pi.single (Sum.inl q) 1)) _).symm
    rw [hprod_eq, ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr,
      berezinIntegral_prod_conjGen_mul_gen, one_smul, smul_smul, smul_smul]
    congr 1
    have hfac : ((2 * K).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * K)
    field_simp [hfac]
  · intro k hk hne
    have hlt : k < 2 * K := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
    rw [map_smul, prodFiberIntegral_berezin_eq_zero_of_mem_degLeInl hlt (hdeg k), smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (2 * K))) h

/-- Grassmann Fourier-Dirac delta identity: integrating `(θ' ↦ f(θ')) * grassmannDiracKernel K a`
against `berezinIntegral K` over `τ` and then `θ'` yields `(a ^ (2 * K)) • ηMap(f)`. -/
theorem berezinIntegral_grassmannDiracKernel {K : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] (ηMap : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] W)
    (f : ComplexGrassmannAlgebra K) (a : ℂ) :
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
      (ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
        (ExteriorAlgebra.map (grassmannDiracThetaIncl K W) f *
          ExteriorAlgebra.map (grassmannDiracDiffIncl K ηMap) (grassmannDiracKernel K a))) =
      (a ^ (2 * K)) • ExteriorAlgebra.map ηMap f := by
  let V := Fin K ⊕ Fin K → ℂ
  let ιL := ExteriorAlgebra.map (LinearMap.inl ℂ V W)
  let ιR := ExteriorAlgebra.map (LinearMap.inr ℂ V W)
  let ιL₂ := ExteriorAlgebra.map (LinearMap.inl ℂ V (V × W))
  let ιR₂ := ExteriorAlgebra.map (LinearMap.inr ℂ V (V × W))
  let P : ExteriorAlgebra ℂ (V × (V × W)) →ₗ[ℂ] ExteriorAlgebra ℂ (V × W) :=
    ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
  let φ : V →ₗ[ℂ] V × W := LinearMap.inl ℂ V W - (LinearMap.inr ℂ V W) ∘ₗ ηMap
  have hθ_eq : ExteriorAlgebra.map (grassmannDiracThetaIncl K W) f = ιR₂ (ιL f) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]; rfl
  have hmul_ι : ∀ (w₀ : V × W) (Z : ExteriorAlgebra ℂ (V × (V × W))),
      P (ιR₂ (ExteriorAlgebra.ι ℂ w₀) * Z) = ExteriorAlgebra.ι ℂ w₀ * P Z := fun w₀ Z ↦ by
    refine LinearMap.congr_fun (prod_linearMap_ext
      (Φ₁ := P ∘ₗ LinearMap.mulLeft ℂ (ιR₂ (ExteriorAlgebra.ι ℂ w₀)))
      (Φ₂ := (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ w₀)) ∘ₗ P)
      fun α β ↦ ?_) Z
    dsimp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    let ΦL : ComplexGrassmannAlgebra K →ₗ[ℂ] ExteriorAlgebra ℂ (V × W) :=
      P ∘ₗ (LinearMap.mulLeft ℂ (ιR₂ (ExteriorAlgebra.ι ℂ w₀))) ∘ₗ
        (LinearMap.mulRight ℂ (ιR₂ β)) ∘ₗ ιL₂.toLinearMap
    let ΦR : ComplexGrassmannAlgebra K →ₗ[ℂ] ExteriorAlgebra ℂ (V × W) :=
      (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ w₀)) ∘ₗ P ∘ₗ
        (LinearMap.mulRight ℂ (ιR₂ β)) ∘ₗ ιL₂.toLinearMap
    suffices h : ΦL = ΦR from LinearMap.congr_fun h α
    refine (grassmannBasis K).ExteriorAlgebra.ext fun S ↦ ?_
    simp only [ΦL, ΦR, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply]
    have hSmem := basis_mem_exteriorPower_local K S
    have hanti := ExteriorAlgebra.map_inl_inr_anticomm ℂ S.card 1
      ⟨(grassmannBasis K).ExteriorAlgebra S, hSmem⟩
      ⟨ExteriorAlgebra.ι ℂ w₀, TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one w₀⟩
    dsimp only [ιL₂, ιR₂, P] at hanti ⊢
    have hswap : ExteriorAlgebra.map (LinearMap.inr ℂ V (V × W)) (ExteriorAlgebra.ι ℂ w₀) *
        ExteriorAlgebra.map (LinearMap.inl ℂ V (V × W)) ((grassmannBasis K).ExteriorAlgebra S) =
        ((-1 : ℤ) ^ S.card) •
          (ExteriorAlgebra.map (LinearMap.inl ℂ V (V × W)) ((grassmannBasis K).ExteriorAlgebra S) *
            ExteriorAlgebra.map (LinearMap.inr ℂ V (V × W)) (ExteriorAlgebra.ι ℂ w₀)) := by
      rw [hanti, one_mul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    rw [← mul_assoc, hswap, ← Int.cast_smul_eq_zsmul ℂ, smul_mul_assoc, mul_assoc, ← map_mul,
      map_smul, ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr,
      ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr, mul_smul_comm]
    by_cases hS : S = Finset.univ
    · subst hS; simp [pow_mul]
    · have hlt : S.card < 2 * K := lt_of_le_of_ne (by simpa using Finset.card_le_univ S)
        fun h ↦ hS (Finset.eq_univ_of_card S (by simpa using h))
      rw [berezinIntegral_eq_zero_of_mem_exteriorPower_lt hSmem hlt, zero_smul, smul_zero]
  have hmul_inr : ∀ (g : ExteriorAlgebra ℂ (V × W)) (Z : ExteriorAlgebra ℂ (V × (V × W))),
      P (ιR₂ g * Z) = g * P Z := fun g ↦ by
    induction g using ExteriorAlgebra.induction with
    | algebraMap r => intro Z; rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]
    | ι w₀ => exact hmul_ι w₀
    | mul a b iha ihb => intro Z; rw [_root_.map_mul ιR₂, mul_assoc, iha, ihb, ← mul_assoc]
    | add a b iha ihb => intro Z; rw [map_add, add_mul, map_add, iha, ihb, add_mul]
  have hnat : ∀ Z : ExteriorAlgebra ℂ (V × V),
      ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
        (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id φ) Z) =
      ExteriorAlgebra.map φ (ExteriorAlgebra.prodFiberIntegral (berezinIntegral K) Z) := by
    have heq : (ExteriorAlgebra.prodFiberIntegral (berezinIntegral K) :
          ExteriorAlgebra ℂ (V × (V × W)) →ₗ[ℂ] _) ∘ₗ
          (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id φ)).toLinearMap =
        (ExteriorAlgebra.map φ).toLinearMap ∘ₗ
          ExteriorAlgebra.prodFiberIntegral (berezinIntegral K) := by
      refine prod_linearMap_ext fun α β ↦ ?_
      have h1 : LinearMap.prodMap (LinearMap.id : V →ₗ[ℂ] V) φ ∘ₗ LinearMap.inl ℂ V V =
          LinearMap.inl ℂ V (V × W) := LinearMap.ext fun _ ↦ by simp
      have h2 : LinearMap.prodMap (LinearMap.id : V →ₗ[ℂ] V) φ ∘ₗ LinearMap.inr ℂ V V =
          LinearMap.inr ℂ V (V × W) ∘ₗ φ := LinearMap.ext fun _ ↦ by simp
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h1, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map, h2, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
        ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr,
        ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr, map_smul]
    exact fun Z ↦ LinearMap.congr_fun heq Z
  let Ω : ComplexGrassmannAlgebra K :=
    (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod
  have hΩ_mem : Ω ∈ ⋀[ℂ]^(2 * K) V := by
    have hL : ∀ L : List (V × V),
        (L.map fun p ↦ ExteriorAlgebra.ι ℂ p.1 * ExteriorAlgebra.ι ℂ p.2).prod ∈
          ⋀[ℂ]^(2 * L.length) V := fun L ↦ by
      induction L with
      | nil => exact SetLike.one_mem_graded (fun d ↦ ⋀[ℂ]^d V)
      | cons p L ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, add_comm]
        exact SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
            (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)) ih
    simpa [Ω, List.map_ofFn, Function.comp_def, grassmannConjGen_def, grassmannGen_def] using
      hL (List.ofFn fun p : Fin K ↦ (Pi.single (Sum.inr p) 1, Pi.single (Sum.inl p) 1))
  have hΩ_top : ∀ x : V, ExteriorAlgebra.ι ℂ x * Ω = 0 := fun x ↦ by
    have hmem : ExteriorAlgebra.ι ℂ x * Ω ∈ ⋀[ℂ]^(2 * K + 1) V := by
      rw [add_comm]
      exact SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one x) hΩ_mem
    have hbot : ⋀[ℂ]^(2 * K + 1) V = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro y hy
      exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt (2 * K + 1)
        (by simp [V, two_mul]) ⟨y, hy⟩)
    exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem)
  have hΩ_comm : ∀ w : W, ιR (ExteriorAlgebra.ι ℂ w) * ιL Ω = ιL Ω * ιR (ExteriorAlgebra.ι ℂ w) :=
    fun w ↦ by
      dsimp [ιL, ιR, Ω]; rw [map_list_prod, List.map_ofFn]
      exact Commute.list_prod_right _ _ fun x hx ↦ by
        obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hx
        simpa [grassmannConjGen_def, grassmannGen_def] using
          (commute_ι_mul_ι (LinearMap.inl ℂ V W (Pi.single (Sum.inr p) 1))
            (LinearMap.inl ℂ V W (Pi.single (Sum.inl p) 1)) _).symm
  let Ψ : V × W →ₗ[ℂ] V × W :=
    LinearMap.prodMap LinearMap.id LinearMap.id +
      (LinearMap.inr ℂ V W) ∘ₗ (-ηMap) ∘ₗ (LinearMap.fst ℂ V W)
  let Ψinv : V × W →ₗ[ℂ] V × W :=
    LinearMap.prodMap LinearMap.id LinearMap.id +
      (LinearMap.inr ℂ V W) ∘ₗ ηMap ∘ₗ (LinearMap.fst ℂ V W)
  have hΨ_φ : Ψ ∘ₗ (LinearMap.inl ℂ V W) = φ :=
    LinearMap.ext fun v ↦ by simp [Ψ, φ, sub_eq_add_neg]
  have hΨ_inv : Ψ ∘ₗ Ψinv = LinearMap.id :=
    LinearMap.ext fun ⟨v, w⟩ ↦ Prod.ext (by simp [Ψ, Ψinv]) (by simp [Ψ, Ψinv])
  have hcomm_f : ∀ g : ComplexGrassmannAlgebra K,
      ExteriorAlgebra.map Ψinv (ιL g) * ιL Ω = ιL Ω * ιR (ExteriorAlgebra.map ηMap g) := by
    intro g; induction g using ExteriorAlgebra.induction with
    | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm]
    | ι x =>
      have hΨinv_ι : ExteriorAlgebra.map Ψinv (ιL (ExteriorAlgebra.ι ℂ x)) =
          ιL (ExteriorAlgebra.ι ℂ x) + ιR (ExteriorAlgebra.ι ℂ (ηMap x)) := by
        simp [ιL, ιR, Ψinv, ← map_add]
      rw [hΨinv_ι, add_mul, ← map_mul, hΩ_top x, map_zero, zero_add, hΩ_comm (ηMap x),
        ← ExteriorAlgebra.map_apply_ι ηMap x]
    | mul a b iha ihb =>
      rw [map_mul, map_mul, mul_assoc, ihb, ← mul_assoc, iha, mul_assoc, ← map_mul, ← map_mul]
    | add a b iha ihb => rw [map_add, map_add, add_mul, iha, ihb, map_add, map_add, mul_add]
  have hcore : ιL f * ExteriorAlgebra.map φ Ω =
      ExteriorAlgebra.map Ψ (ιL Ω * ιR (ExteriorAlgebra.map ηMap f)) := by
    have h1 : ιL f = ExteriorAlgebra.map Ψ (ExteriorAlgebra.map Ψinv (ιL f)) := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hΨ_inv, ExteriorAlgebra.map_id,
        AlgHom.id_apply]
    have h2 : ExteriorAlgebra.map φ Ω = ExteriorAlgebra.map Ψ (ιL Ω) := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hΨ_φ]
    rw [h1, h2, ← map_mul, hcomm_f f]
  change ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
    (P (ExteriorAlgebra.map (grassmannDiracThetaIncl K W) f *
      ExteriorAlgebra.map (grassmannDiracDiffIncl K ηMap) (grassmannDiracKernel K a))) = _
  dsimp only [grassmannDiracDiffIncl]
  rw [hθ_eq, hmul_inr, hnat, berezinIntegral_grassmannDiracKernel_tau, map_smul, mul_smul_comm,
    map_smul, hcore]
  dsimp only [ιL, ιR]
  rw [prodFiberIntegral_berezin_comp_shear_top (-ηMap),
    ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr,
    berezinIntegral_prod_conjGen_mul_gen, one_smul]

/-- Normalized Grassmann Fourier-Dirac delta identity for `a ≠ 0`. -/
theorem berezinIntegral_grassmannDiracKernel_inv {K : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] (ηMap : (Fin K ⊕ Fin K → ℂ) →ₗ[ℂ] W)
    (f : ComplexGrassmannAlgebra K) {a : ℂ} (ha : a ≠ 0) :
    (a⁻¹ ^ (2 * K)) •
      ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
        (ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
          (ExteriorAlgebra.map (grassmannDiracThetaIncl K W) f *
            ExteriorAlgebra.map (grassmannDiracDiffIncl K ηMap) (grassmannDiracKernel K a))) =
      ExteriorAlgebra.map ηMap f := by
  rw [berezinIntegral_grassmannDiracKernel ηMap f a, smul_smul, ← mul_pow,
    inv_mul_cancel₀ ha, one_pow, one_smul]

/-- Self-space Grassmann Fourier-Dirac delta identity (`W = Fin K ⊕ Fin K → ℂ`,
`ηMap = LinearMap.id`). -/
theorem berezinIntegral_grassmannDiracKernel_self {K : ℕ}
    (f : ComplexGrassmannAlgebra K) {a : ℂ} (ha : a ≠ 0) :
    (a⁻¹ ^ (2 * K)) •
      ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
        (ExteriorAlgebra.prodFiberIntegral (berezinIntegral K)
          (ExteriorAlgebra.map (grassmannDiracThetaIncl K (Fin K ⊕ Fin K → ℂ)) f *
            ExteriorAlgebra.map (grassmannDiracDiffIncl K LinearMap.id)
              (grassmannDiracKernel K a))) = f := by
  simpa using berezinIntegral_grassmannDiracKernel_inv LinearMap.id f ha

end GrassmannDiracKernel

end PaperLib.Superalgebra
