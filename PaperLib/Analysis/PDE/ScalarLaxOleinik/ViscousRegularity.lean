module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousMildSolution
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Classical `C^{1,2}` Regularity Bootstrap for 1D Viscous Conservation Laws

This module establishes the parabolic Duhamel regularity bootstrap for global mild solutions of
the unit-viscosity one-dimensional scalar conservation law
`∂_t u + ∂_x (g (u)) = ∂_{xx} u`, `u(0, ·) = u₀`.

## Main results

* `PaperLib.ConservationLaw.laplacian_real_eq_deriv_deriv`: identification of the Euclidean
  Laplacian on `ℝ`
  with the iterated 1D derivative `deriv (deriv h)`.
* `PaperLib.ConservationLaw.heatDerivConv_eq_heatConv_deriv`: integration-by-parts identity
  `∂_x G_t ⋆ h = G_t ⋆ h'` for bounded `C^1` functions with bounded derivative.
* `PaperLib.ConservationLaw.holderWith_half_duhamel_heatDerivConv`: uniform spatial `1/2`-Hölder
  smoothing
  for the singular Duhamel operator `∫_a^t (∂_x G_{t-s} ⋆ F(s, ·)) ds`.
* `PaperLib.ConservationLaw.contDiff_one_duhamel_heatDerivConv_of_holderWith`: `C^1` regularity,
  Laplacian
  integral representation, uniform bound, and joint continuity of the derivative of the singular
  Duhamel operator under spatial `1/2`-Hölder forcing.
* `PaperLib.ConservationLaw.isMildViscousSol_holderWith_half`: uniform spatial `1/2`-Hölder
  regularity of
  mild solutions on compact positive-time strips `[a, T]`.
* `PaperLib.ConservationLaw.isMildViscousSol_contDiff_one_and_duhamel`: `C^1` spatial regularity,
  joint
  continuity, uniform bound, uniform `1/2`-Hölder regularity of `∂_x u`, and the non-singular
  Duhamel representation with forcing `-(g'(u) ∂_x u)`.
* `PaperLib.ConservationLaw.isMildViscousSol_classical_pde`: `C^2` spatial regularity, joint
  continuity,
  uniform bound and `1/2`-Hölder regularity of `∂_{xx} u`, and the pointwise classical PDE
  `∂_t u = ∂_{xx} u - ∂_x (g (u))` on `(0, ∞) × ℝ`.
* `PaperLib.ConservationLaw.isMildViscousSol_deriv_continuousOn_Icc_of_smooth`: `C^1` spatial
  regularity
  and joint continuity of `∂_x u` up to `t = 0` for `C^2_b` initial data.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped Convolution NNReal ENNReal

namespace PaperLib.ConservationLaw

/-! ### Reusable 1D bridge lemmas -/

/-- On `ℝ`, the Euclidean Laplacian coincides unconditionally with `deriv (deriv h)`. -/
theorem laplacian_real_eq_deriv_deriv (h : ℝ → ℝ) (x : ℝ) :
    Laplacian.laplacian h x = deriv (deriv h) x := by
  have hlap : Laplacian.laplacian h x = fderiv ℝ (fderiv ℝ h) x 1 1 := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    let i0 : Fin (Module.finrank ℝ ℝ) := ⟨0, by omega⟩
    have huniq : (Finset.univ : Finset (Fin (Module.finrank ℝ ℝ))) = {i0} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]; omega
    rw [huniq, Finset.sum_singleton]
    set e : ℝ := stdOrthonormalBasis ℝ ℝ i0
    have he_norm : ‖e‖ = 1 := (stdOrthonormalBasis ℝ ℝ).orthonormal.1 i0
    have he_sq : e * e = 1 := by
      rw [Real.norm_eq_abs] at he_norm
      have hsq : |e| ^ 2 = 1 := by rw [he_norm]; norm_num
      rw [sq_abs] at hsq; linarith [sq e]
    have h1 : fderiv ℝ (fderiv ℝ h) x e e = e * (e * fderiv ℝ (fderiv ℝ h) x 1 1) := by
      have harg : fderiv ℝ (fderiv ℝ h) x e e =
          fderiv ℝ (fderiv ℝ h) x (e • (1 : ℝ)) (e • (1 : ℝ)) := by simp
      rw [harg, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [h1, ← mul_assoc, he_sq, one_mul]
  rw [hlap]
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let mk : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hderiv_eq : deriv h = ev ∘ fderiv ℝ h := by ext y; simp [ev]
  have hfderiv_eq : fderiv ℝ h = mk ∘ deriv h := by
    ext y; change fderiv ℝ h y 1 = (mk (deriv h y)) 1; simp [mk, fderiv_eq_smul_deriv]
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ h) x
  · have hcomp : HasFDerivAt (ev ∘ fderiv ℝ h) (ev.comp (fderiv ℝ (fderiv ℝ h) x)) x :=
      ev.hasFDerivAt.comp x hd.hasFDerivAt
    have h1 : deriv (deriv h) x = fderiv ℝ (deriv h) x 1 := by simp
    rw [h1, hderiv_eq, hcomp.fderiv]; simp [ev]
  · have hnd : ¬ DifferentiableAt ℝ (deriv h) x := fun hd' ↦
      hd (by rw [hfderiv_eq]; exact mk.differentiableAt.comp x hd')
    rw [fderiv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]; simp

private lemma deriv_heatCauchyPotential_eq {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {B₁ : ℝ} (hB₁ : ∀ y, |deriv h y| ≤ B₁) (t x : ℝ) :
    deriv (TauCeti.heatCauchyPotential h t) x = TauCeti.heatCauchyPotential (deriv h) t x := by
  have hf_bd : ∀ y, ‖fderiv ℝ h y‖ ≤ B₁ := fun y ↦ by
    rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]; exact hB₁ y
  have hfd := congrFun (TauCeti.fderiv_heatCauchyPotential hh hf_bd t) x
  have h1 : deriv (TauCeti.heatCauchyPotential h t) x =
      TauCeti.heatCauchyPotential (fderiv ℝ h) t x 1 := by rw [← hfd]; simp
  rw [h1, TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def]
  have hint : Integrable (fun y : ℝ ↦ TauCeti.heatKernel 1 y • fderiv ℝ h (x - √t • y)) :=
    TauCeti.integrable_heatKernel_one_smul_sub_smul_of_norm_le
      (hh.continuous_fderiv one_ne_zero) hf_bd x (√t)
  rw [ContinuousLinearMap.integral_apply hint]
  simp [smul_eq_mul, fderiv_eq_smul_deriv]

/-- Integration by parts for 1D heat-kernel differentiation: `∂_x G_t ⋆ h = G_t ⋆ h'` for any
bounded `C^1` function `h` with bounded derivative. -/
theorem heatDerivConv_eq_heatConv_deriv {t : ℝ} (ht : 0 < t) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {B₀ B₁ : ℝ} (hB₀ : ∀ y, |h y| ≤ B₀) (hB₁ : ∀ y, |deriv h y| ≤ B₁) (x : ℝ) :
    heatDerivConv t h x = (TauCeti.heatKernel t ⋆ deriv h) x := by
  rw [← heatDerivConv_eq_deriv_heatConv ht hh.continuous.aestronglyMeasurable
      (Eventually.of_forall hB₀) x,
    ← TauCeti.heatCauchyPotential_eq_convolution_fun h ht,
    ← TauCeti.heatCauchyPotential_eq_convolution (deriv h) ht x]
  exact deriv_heatCauchyPotential_eq hh hB₁ t x

/-! ### Private Hölder, derivative, measurability, and heat-kernel helpers -/

private lemma abs_deriv_deriv_le_norm_iteratedFDeriv_two (f : ℝ → ℝ) (x : ℝ) :
    |deriv (deriv f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← laplacian_real_eq_deriv_deriv, TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  let i0 : Fin (Module.finrank ℝ ℝ) := ⟨0, by omega⟩
  have huniq : (Finset.univ : Finset (Fin (Module.finrank ℝ ℝ))) = {i0} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]; omega
  rw [huniq, Finset.sum_singleton, ContinuousMultilinearMap.apply_apply, ← Real.norm_eq_abs]
  have hle := (iteratedFDeriv ℝ 2 f x).le_opNorm
    ![stdOrthonormalBasis ℝ ℝ i0, stdOrthonormalBasis ℝ ℝ i0]
  have he : ‖stdOrthonormalBasis ℝ ℝ i0‖ = 1 := (stdOrthonormalBasis ℝ ℝ).orthonormal.1 i0
  have hprod : (∏ j : Fin 2, ‖(![stdOrthonormalBasis ℝ ℝ i0, stdOrthonormalBasis ℝ ℝ i0] :
      Fin 2 → ℝ) j‖) = 1 := by rw [Fin.prod_univ_two]; simp [he]
  rwa [hprod, mul_one] at hle

private lemma abs_deriv_deriv_sub_le_norm_iteratedFDeriv_two (f : ℝ → ℝ) (x y : ℝ) :
    |deriv (deriv f) x - deriv (deriv f) y| ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ := by
  rw [← laplacian_real_eq_deriv_deriv, ← laplacian_real_eq_deriv_deriv,
    TauCeti.laplacian_eq_traceL_iteratedFDeriv, TauCeti.laplacian_eq_traceL_iteratedFDeriv]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  let i0 : Fin (Module.finrank ℝ ℝ) := ⟨0, by omega⟩
  have huniq : (Finset.univ : Finset (Fin (Module.finrank ℝ ℝ))) = {i0} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]; omega
  rw [huniq, Finset.sum_singleton, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.apply_apply, ← sub_apply, ← Real.norm_eq_abs]
  have hle := (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y).le_opNorm
    ![stdOrthonormalBasis ℝ ℝ i0, stdOrthonormalBasis ℝ ℝ i0]
  have he : ‖stdOrthonormalBasis ℝ ℝ i0‖ = 1 := (stdOrthonormalBasis ℝ ℝ).orthonormal.1 i0
  have hprod : (∏ j : Fin 2, ‖(![stdOrthonormalBasis ℝ ℝ i0, stdOrthonormalBasis ℝ ℝ i0] :
      Fin 2 → ℝ) j‖) = 1 := by rw [Fin.prod_univ_two]; simp [he]
  rwa [hprod, mul_one] at hle

private lemma exists_abs_deriv_deriv_heatKernel_conv_le :
    ∃ C ≥ 0, ∀ {h : ℝ → ℝ} {B t : ℝ}, (∀ᵐ y, |h y| ≤ B) → 0 < t → ∀ x : ℝ,
      |deriv (deriv (TauCeti.heatKernel t ⋆ h)) x| ≤ C * B * t ^ (-1 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 2
  refine ⟨max C₀ 0, le_max_right _ _, fun {h B t} hB ht x ↦ ?_⟩
  have hB0 : 0 ≤ B := by obtain ⟨y, hy⟩ := hB.exists; exact (abs_nonneg _).trans hy
  have hnorm : ∀ᵐ y, ‖h y‖ ≤ B := hB.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have h2 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) ht hnorm 2 x
  have hint := (hC₀ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  rw [show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num] at hint
  exact (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ x).trans
    (h2.trans ((mul_le_mul_of_nonneg_right hint hB0).trans_eq (by ring)))

private lemma exists_abs_deriv_deriv_deriv_heatKernel_conv_le :
    ∃ C ≥ 0, ∀ {h : ℝ → ℝ} {B t : ℝ}, (∀ᵐ y, |h y| ≤ B) → 0 < t → ∀ x : ℝ,
      |deriv (deriv (deriv (TauCeti.heatKernel t ⋆ h))) x| ≤ C * B * t ^ (-(3 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) 3
  refine ⟨max C₀ 0, le_max_right _ _, fun {h B t} hB ht x ↦ ?_⟩
  have hB0 : 0 ≤ B := by obtain ⟨y, hy⟩ := hB.exists; exact (abs_nonneg _).trans hy
  have hnorm : ∀ᵐ y, ‖h y‖ ≤ B := hB.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hiter : deriv (deriv (deriv (TauCeti.heatKernel t ⋆ h))) x =
      iteratedFDeriv ℝ 3 (TauCeti.heatKernel t ⋆ h) x (fun _ ↦ (1 : ℝ)) := by
    rw [← iteratedDeriv_eq_iteratedFDeriv]; simp [iteratedDeriv_succ]
  have h3_le : |deriv (deriv (deriv (TauCeti.heatKernel t ⋆ h))) x| ≤
      ‖iteratedFDeriv ℝ 3 (TauCeti.heatKernel t ⋆ h) x‖ := by
    rw [hiter, ← Real.norm_eq_abs]
    simpa using (iteratedFDeriv ℝ 3 (TauCeti.heatKernel t ⋆ h) x).le_opNorm
      (fun _ : Fin 3 ↦ (1 : ℝ))
  have h3 := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) ht hnorm 3 x
  have hint := (hC₀ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  rw [show -((3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num] at hint
  exact h3_le.trans (h3.trans ((mul_le_mul_of_nonneg_right hint hB0).trans_eq (by ring)))

private lemma holderWith_of_dist_le {C r : ℝ≥0} {f : ℝ → ℝ}
    (h : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ (r : ℝ)) :
    HolderWith C r f := by
  rw [← holderOnWith_univ]
  exact HolderOnWith.of_dist_le fun x _ y _ ↦ by simpa only [Real.dist_eq] using h x y

private lemma holderWith_half_of_bound_of_lipschitz {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hfM : ∀ x, |f x| ≤ M) (hfL : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    HolderWith (√(2 * M * L)).toNNReal (1 / 2 : ℝ≥0) f := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have h1 : |f x - f y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hfM x, hfM y])
  have hsq : |f x - f y| ^ 2 ≤ (2 * M * L) * |x - y| := by
    calc |f x - f y| ^ 2 = |f x - f y| * |f x - f y| := sq _
      _ ≤ (2 * M) * (L * |x - y|) := mul_le_mul h1 (hfL x y) (abs_nonneg _) (by positivity)
      _ = (2 * M * L) * |x - y| := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow |x - y|]
    at hsqrt
  exact hsqrt

private lemma holderWith_half_of_contDiff_one {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfM : ∀ x, |f x| ≤ M) (hfL : ∀ x, |deriv f x| ≤ L) :
    HolderWith (√(2 * M * L)).toNNReal (1 / 2 : ℝ≥0) f := by
  refine holderWith_half_of_bound_of_lipschitz hM hL hfM fun x y ↦ ?_
  have hlip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hf.differentiable one_ne_zero z)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hfL z) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hlip

private lemma holderWith_sub {C₁ C₂ r : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (h₁ : HolderWith C₁ r f₁) (h₂ : HolderWith C₂ r f₂) :
    HolderWith (C₁ + C₂) r (fun x ↦ f₁ x - f₂ x) := by
  rw [← holderOnWith_univ] at h₁ h₂ ⊢; exact h₁.sub h₂

private lemma holderWith_add {C₁ C₂ r : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (h₁ : HolderWith C₁ r f₁) (h₂ : HolderWith C₂ r f₂) :
    HolderWith (C₁ + C₂) r (fun x ↦ f₁ x + f₂ x) := by
  rw [← holderOnWith_univ] at h₁ h₂ ⊢; exact h₁.add h₂

private lemma holderWith_neg {C r : ℝ≥0} {f : ℝ → ℝ} (hf : HolderWith C r f) :
    HolderWith C r (fun x ↦ -f x) :=
  holderWith_of_dist_le fun x y ↦ by
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le x y

private lemma holderWith_comp_lipschitz {L : ℝ} (hL : 0 ≤ L) {H r : ℝ≥0} {φ f : ℝ → ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) (hf : HolderWith H r f) :
    HolderWith (L.toNNReal * H) r (fun x ↦ φ (f x)) := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hL, mul_assoc]
  have h := hf.dist_le x y; rw [Real.dist_eq, Real.dist_eq] at h
  exact (hφ (f x) (f y)).trans (mul_le_mul_of_nonneg_left h hL)

private lemma holderWith_mul_of_bound {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {H₁ H₂ r : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (hb₁ : ∀ x, |f₁ x| ≤ M₁) (hb₂ : ∀ x, |f₂ x| ≤ M₂)
    (hh₁ : HolderWith H₁ r f₁) (hh₂ : HolderWith H₂ r f₂) :
    HolderWith (M₁.toNNReal * H₂ + M₂.toNNReal * H₁) r (fun x ↦ f₁ x * f₂ x) := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  have h1 := hh₁.dist_le x y; have h2 := hh₂.dist_le x y
  rw [Real.dist_eq, Real.dist_eq] at h1 h2
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ hM₁, Real.coe_toNNReal _ hM₂, add_mul]
  calc |f₁ x * f₂ x - f₁ y * f₂ y|
      = |f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y| := by congr 1; ring
    _ ≤ |f₁ x| * |f₂ x - f₂ y| + |f₂ y| * |f₁ x - f₁ y| := by
        simpa only [abs_mul, mul_comm |f₁ x - f₁ y|] using
          abs_add_le (f₁ x * (f₂ x - f₂ y)) ((f₁ x - f₁ y) * f₂ y)
    _ ≤ M₁ * (H₂ * |x - y| ^ (r : ℝ)) + M₂ * (H₁ * |x - y| ^ (r : ℝ)) :=
        add_le_add (mul_le_mul (hb₁ x) h2 (abs_nonneg _) hM₁)
          (mul_le_mul (hb₂ y) h1 (abs_nonneg _) hM₂)
    _ = M₁ * H₂ * |x - y| ^ (r : ℝ) + M₂ * H₁ * |x - y| ^ (r : ℝ) := by ring

private lemma stronglyMeasurable_uncurry_ite_Ioo {a T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Ioo a T ×ˢ Set.univ)) :
    StronglyMeasurable (Function.uncurry fun s y ↦ if s ∈ Set.Ioo a T then F s y else 0) := by
  classical
  set s : Set (ℝ × ℝ) := Set.Ioo a T ×ˢ Set.univ
  have hs : MeasurableSet s := measurableSet_Ioo.prod MeasurableSet.univ
  have heq : (Function.uncurry fun t y ↦ if t ∈ Set.Ioo a T then F t y else 0) =
      s.indicator (Function.uncurry F) := by
    ext ⟨t, y⟩
    by_cases ht : t ∈ Set.Ioo a T
    · rw [Function.uncurry_apply_pair, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        Set.indicator_of_mem (show (t, y) ∈ s from ⟨ht, trivial⟩), Function.uncurry_apply_pair]
    · rw [Function.uncurry_apply_pair, ite_eq_right_iff.mpr fun h ↦ absurd h ht,
        Set.indicator_of_notMem (show (t, y) ∉ s from fun h ↦ ht h.1)]
  rw [heq]
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU ↦ ?_)
  have hpre : s.indicator (Function.uncurry F) ⁻¹' U =
      (s ∩ Function.uncurry F ⁻¹' U) ∪ (sᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
    ext p; by_cases hp : p ∈ s <;> simp [hp]
  rw [hpre]
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.mp hF U hU
  have h1 : MeasurableSet (s ∩ Function.uncurry F ⁻¹' U) := by
    rw [Set.inter_comm, hVeq]; exact hV.measurableSet.inter hs
  have h2 : MeasurableSet (sᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) := by
    split_ifs <;> simp [hs.compl]
  exact h1.union h2

private lemma heatKernel_le_of_mem_Ioo_ball {t₀ t x₀ x y : ℝ}
    (ht₀ : 0 < t₀) (ht1 : t₀ / 2 < t) (ht2 : t < 2 * t₀) (hx : |x - x₀| ≤ 1) :
    TauCeti.heatKernel t (x - y) ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
      TauCeti.heatKernel (4 * t₀) (x₀ - y) := by
  have ht : 0 < t := by linarith
  have hstep1 : TauCeti.heatKernel t (x - y) ≤ 2 * TauCeti.heatKernel (2 * t₀) (x - y) := by
    have h := TauCeti.heatKernel_le_mul_heatKernel ht ht2.le (x - y)
    simp only [Module.finrank_self, Nat.cast_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (TauCeti.heatKernel_pos (by linarith) _).le)
    have hdiv : 2 * t₀ / t ≤ 4 := by rw [div_le_iff₀ ht]; linarith
    calc (2 * t₀ / t) ^ ((1 : ℝ) / 2) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hstep2 : TauCeti.heatKernel (2 * t₀) (x - y) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
        TauCeti.heatKernel (4 * t₀) (x₀ - y) := by
    have h := TauCeti.heatKernel_add_le (by linarith : 0 < 2 * t₀) (x₀ - y) (x - x₀)
    rw [show x₀ - y + (x - x₀) = x - y by ring, show 2 * (2 * t₀) = 4 * t₀ by ring,
      show 4 * (2 * t₀) = 8 * t₀ by ring] at h
    simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at h
    have hsq : |x - x₀| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x - x₀)]
    have hk0 : 0 ≤ TauCeti.heatKernel (4 * t₀) (x₀ - y) :=
      (TauCeti.heatKernel_pos (by linarith) _).le
    exact h.trans (by gcongr)
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 (by norm_num)).trans_eq (by ring))

private lemma deriv_deriv_heatKernel_eq {t : ℝ} (x : ℝ) :
    deriv (deriv (TauCeti.heatKernel t : ℝ → ℝ)) x =
      (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t x := by
  rw [← laplacian_real_eq_deriv_deriv, TauCeti.laplacian_heatKernel]; simp [Module.finrank_self]

private lemma continuousOn_deriv_heatKernel_conv {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h volume) {M : ℝ} (hh_bd : ∀ᵐ y, |h y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (TauCeti.heatKernel p.1 ⋆ h) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hM : 0 ≤ M := by obtain ⟨y, hy⟩ := hh_bd.exists; exact (abs_nonneg _).trans hy
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  have ht₀' : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have hU : Set.Ioo (t₀ / 2) (2 * t₀) ×ˢ Metric.ball x₀ 1 ∈ 𝓝 (t₀, x₀) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds x₀ one_pos)
  have heq : (fun p : ℝ × ℝ ↦ deriv (TauCeti.heatKernel p.1 ⋆ h) p.2) =ᶠ[𝓝 (t₀, x₀)]
      fun p : ℝ × ℝ ↦ ∫ y : ℝ, deriv (TauCeti.heatKernel p.1 : ℝ → ℝ) (p.2 - y) * h y := by
    filter_upwards [hU] with ⟨t, x⟩ ⟨⟨ht1, _⟩, _⟩
    dsimp only; rw [heatDerivConv_eq_deriv_heatConv (by linarith) hh_meas hh_bd x,
      heatDerivConv_apply]
  rw [continuousAt_congr heq]
  obtain ⟨K₁, hK₁, hK₁_bd⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) (by linarith : 0 < 4 * t₀) 1
  set C₀ : ℝ := (1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) * K₁ * M
  set bound : ℝ → ℝ := fun y ↦ C₀ * TauCeti.heatKernel (8 * t₀) (x₀ - y)
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · refine Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦ ?_
    have ht : 0 < t := by linarith
    have hcont : Continuous (deriv (TauCeti.heatKernel t : ℝ → ℝ)) := by
      rw [show deriv (TauCeti.heatKernel t : ℝ → ℝ) =
          fun y ↦ -(y / (2 * t)) * TauCeti.heatKernel t y from funext (deriv_heatKernel_eq ht)]
      exact ((continuous_id.div_const (2 * t)).neg).mul
        (TauCeti.contDiff_heatKernel t (k := (0 : WithTop ℕ∞))).continuous
    exact (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh_meas
  · refine Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, ht2⟩, hx⟩ ↦ ?_
    have ht : 0 < t := by linarith
    have hx1 : |x - x₀| ≤ 1 := by rw [← Real.dist_eq]; exact le_of_lt hx
    filter_upwards [hh_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, deriv_heatKernel_eq ht, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * t), abs_of_pos (TauCeti.heatKernel_pos ht (x - y))]
    have hinv : (2 * t)⁻¹ ≤ 1 / t₀ := by rw [one_div]; exact inv_anti₀ ht₀' (by linarith)
    have hxy : |x - y| ≤ 1 + ‖x₀ - y‖ := by
      rw [Real.norm_eq_abs, show x - y = (x - x₀) + (x₀ - y) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hstep3 : (1 + ‖x₀ - y‖) * TauCeti.heatKernel (4 * t₀) (x₀ - y) ≤
        K₁ * TauCeti.heatKernel (8 * t₀) (x₀ - y) := by
      simpa [pow_one, show 2 * (4 * t₀) = 8 * t₀ by ring] using hK₁_bd (x₀ - y)
    have hker := heatKernel_le_of_mem_Ioo_ball ht₀' ht1 ht2 hx1 (y := y)
    have hk_le : |x - y| / (2 * t) * TauCeti.heatKernel t (x - y) ≤
        (1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) * K₁ *
          TauCeti.heatKernel (8 * t₀) (x₀ - y) := by
      rw [div_eq_mul_inv]
      have hk_pos : 0 ≤ TauCeti.heatKernel t (x - y) := (TauCeti.heatKernel_pos ht _).le
      calc |x - y| * (2 * t)⁻¹ * TauCeti.heatKernel t (x - y)
          ≤ (1 + ‖x₀ - y‖) * (1 / t₀) * (2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
              TauCeti.heatKernel (4 * t₀) (x₀ - y)) := by gcongr
        _ = (1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
              ((1 + ‖x₀ - y‖) * TauCeti.heatKernel (4 * t₀) (x₀ - y)) := by ring
        _ ≤ (1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
              (K₁ * TauCeti.heatKernel (8 * t₀) (x₀ - y)) := by gcongr
        _ = _ := by ring
    have hrhs_nn : 0 ≤ (1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) * K₁ *
        TauCeti.heatKernel (8 * t₀) (x₀ - y) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos (by linarith) _).le
    exact (mul_le_mul hk_le hy (abs_nonneg _) hrhs_nn).trans_eq (by simp only [bound, C₀]; ring)
  · exact ((TauCeti.integrable_heatKernel (by linarith : 0 < 8 * t₀)).comp_sub_left x₀).const_mul C₀
  · refine Eventually.of_forall fun y ↦ ?_
    have hc_fn : ContinuousAt (fun p : ℝ × ℝ ↦
        -((p.2 - y) / (2 * p.1)) * ((4 * π * p.1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-((p.2 - y) ^ 2) / (4 * p.1))) * h y) (t₀, x₀) := by
      have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ -((p.2 - y) / (2 * p.1))) (t₀, x₀) :=
        ((continuousAt_snd.sub continuousAt_const).div (continuousAt_const.mul continuousAt_fst)
          (by change (2 : ℝ) * t₀ ≠ 0; positivity)).neg
      have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ (4 * π * p.1) ^ (-(1 : ℝ) / 2)) (t₀, x₀) :=
        (continuousAt_const.mul continuousAt_fst).rpow_const
          (Or.inl (by change (4 : ℝ) * π * t₀ ≠ 0; positivity))
      have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-((p.2 - y) ^ 2) / (4 * p.1))) (t₀, x₀) :=
        Real.continuous_exp.continuousAt.comp
          ((((continuousAt_snd.sub continuousAt_const).pow 2).neg).div
            (continuousAt_const.mul continuousAt_fst) (by change (4 : ℝ) * t₀ ≠ 0; positivity))
      exact (h1.mul (h2.mul h3)).mul continuousAt_const
    refine hc_fn.congr (Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦ ?_)
    have ht : 0 < t := by linarith
    change -((x - y) / (2 * t)) * ((4 * π * t) ^ (-(1 : ℝ) / 2) *
        Real.exp (-((x - y) ^ 2) / (4 * t))) * h y =
      deriv (TauCeti.heatKernel t : ℝ → ℝ) (x - y) * h y
    rw [deriv_heatKernel_eq ht, TauCeti.heatKernel_apply]; simp [Module.finrank_self]

private lemma continuousOn_deriv_deriv_heatKernel_conv {h : ℝ → ℝ}
    (hh_meas : AEStronglyMeasurable h volume) {M : ℝ} (hh_bd : ∀ᵐ y, |h y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatKernel p.1 ⋆ h)) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hM : 0 ≤ M := by obtain ⟨y, hy⟩ := hh_bd.exists; exact (abs_nonneg _).trans hy
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  have ht₀' : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  have hU : Set.Ioo (t₀ / 2) (2 * t₀) ×ˢ Metric.ball x₀ 1 ∈ 𝓝 (t₀, x₀) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds x₀ one_pos)
  have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatKernel p.1 ⋆ h)) p.2) =ᶠ[𝓝 (t₀, x₀)]
      fun p : ℝ × ℝ ↦ ∫ y : ℝ, deriv (deriv (TauCeti.heatKernel p.1 : ℝ → ℝ)) (p.2 - y) * h y := by
    filter_upwards [hU] with ⟨t, x⟩ ⟨⟨ht1, _⟩, _⟩
    have ht : 0 < t := by linarith
    dsimp only
    rw [← laplacian_real_eq_deriv_deriv,
      TauCeti.laplacian_heatKernel_convolution ht hh_meas
        (by simpa only [Real.norm_eq_abs] using hh_bd) x]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ Laplacian.laplacian (TauCeti.heatKernel t : ℝ → ℝ) y * h (x - y)) volume x]
    simp only [sub_sub_cancel]; congr 1; ext y; rw [laplacian_real_eq_deriv_deriv]
  rw [continuousAt_congr heq]
  obtain ⟨K₂, hK₂, hK₂_bd⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) (by linarith : 0 < 4 * t₀) 2
  set C₀ : ℝ := (1 / t₀ ^ 2 + 1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) *
    Real.exp (1 / (8 * t₀)) * K₂ * M
  set bound : ℝ → ℝ := fun y ↦ C₀ * TauCeti.heatKernel (8 * t₀) (x₀ - y)
  refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · refine Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦ ?_
    have hcont : Continuous (deriv (deriv (TauCeti.heatKernel t : ℝ → ℝ))) := by
      rw [show deriv (deriv (TauCeti.heatKernel t : ℝ → ℝ)) =
          fun y ↦ (y ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t y from
        funext (deriv_deriv_heatKernel_eq (t := t))]
      exact (((continuous_id.pow 2).div_const (4 * t ^ 2)).sub continuous_const).mul
        (TauCeti.contDiff_heatKernel t (k := (0 : WithTop ℕ∞))).continuous
    exact (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh_meas
  · refine Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, ht2⟩, hx⟩ ↦ ?_
    have ht : 0 < t := by linarith
    have hx1 : |x - x₀| ≤ 1 := by rw [← Real.dist_eq]; exact le_of_lt hx
    filter_upwards [hh_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, deriv_deriv_heatKernel_eq, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht (x - y))]
    have hxy : |x - y| ≤ 1 + ‖x₀ - y‖ := by
      rw [Real.norm_eq_abs, show x - y = (x - x₀) + (x₀ - y) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hpoly : |(x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤
        (1 / t₀ ^ 2 + 1 / t₀) * (1 + ‖x₀ - y‖) ^ 2 := by
      have h1 : |(x - y) ^ 2 / (4 * t ^ 2)| ≤ (1 / t₀ ^ 2) * (1 + ‖x₀ - y‖) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hsq : (x - y) ^ 2 ≤ (1 + ‖x₀ - y‖) ^ 2 := by
          rw [← sq_abs (x - y)]; exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
        have hinv : (4 * t ^ 2)⁻¹ ≤ (t₀ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
        rw [div_eq_mul_inv, one_div]
        exact (mul_le_mul hsq hinv (by positivity) (by positivity)).trans_eq (mul_comm _ _)
      have h2 : |1 / (2 * t)| ≤ (1 / t₀) * (1 + ‖x₀ - y‖) ^ 2 := by
        rw [abs_of_pos (by positivity)]
        have h1le : (1 : ℝ) ≤ (1 + ‖x₀ - y‖) ^ 2 := by nlinarith [norm_nonneg (x₀ - y)]
        have hinv : 1 / (2 * t) ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀' (by linarith)
        nlinarith [show (0 : ℝ) < 1 / t₀ by positivity]
      exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hstep3 : (1 + ‖x₀ - y‖) ^ 2 * TauCeti.heatKernel (4 * t₀) (x₀ - y) ≤
        K₂ * TauCeti.heatKernel (8 * t₀) (x₀ - y) := by
      simpa [show 2 * (4 * t₀) = 8 * t₀ by ring] using hK₂_bd (x₀ - y)
    have hker := heatKernel_le_of_mem_Ioo_ball ht₀' ht1 ht2 hx1 (y := y)
    have hk_le : |(x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * TauCeti.heatKernel t (x - y) ≤
        (1 / t₀ ^ 2 + 1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) * K₂ *
          TauCeti.heatKernel (8 * t₀) (x₀ - y) := by
      have hk_pos : 0 ≤ TauCeti.heatKernel t (x - y) := (TauCeti.heatKernel_pos ht _).le
      calc |(x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * TauCeti.heatKernel t (x - y)
          ≤ ((1 / t₀ ^ 2 + 1 / t₀) * (1 + ‖x₀ - y‖) ^ 2) *
              (2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
                TauCeti.heatKernel (4 * t₀) (x₀ - y)) := by gcongr
        _ = (1 / t₀ ^ 2 + 1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
              ((1 + ‖x₀ - y‖) ^ 2 * TauCeti.heatKernel (4 * t₀) (x₀ - y)) := by ring
        _ ≤ (1 / t₀ ^ 2 + 1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.exp (1 / (8 * t₀)) *
              (K₂ * TauCeti.heatKernel (8 * t₀) (x₀ - y)) := by gcongr
        _ = _ := by ring
    have hrhs_nn : 0 ≤ (1 / t₀ ^ 2 + 1 / t₀) * 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) *
        Real.exp (1 / (8 * t₀)) * K₂ * TauCeti.heatKernel (8 * t₀) (x₀ - y) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos (by linarith) _).le
    exact (mul_le_mul hk_le hy (abs_nonneg _) hrhs_nn).trans_eq (by simp only [bound, C₀]; ring)
  · exact ((TauCeti.integrable_heatKernel (by linarith : 0 < 8 * t₀)).comp_sub_left x₀).const_mul C₀
  · refine Eventually.of_forall fun y ↦ ?_
    have hc_fn : ContinuousAt (fun p : ℝ × ℝ ↦
        ((p.2 - y) ^ 2 / (4 * p.1 ^ 2) - 1 / (2 * p.1)) *
          ((4 * π * p.1) ^ (-(1 : ℝ) / 2) * Real.exp (-((p.2 - y) ^ 2) / (4 * p.1))) * h y)
        (t₀, x₀) := by
      have h1a : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2 - y) ^ 2 / (4 * p.1 ^ 2)) (t₀, x₀) :=
        ((continuousAt_snd.sub continuousAt_const).pow 2).div
          (continuousAt_const.mul (continuousAt_fst.pow 2))
          (by change (4 : ℝ) * t₀ ^ 2 ≠ 0; positivity)
      have h1b : ContinuousAt (fun p : ℝ × ℝ ↦ 1 / (2 * p.1)) (t₀, x₀) :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
          (by change (2 : ℝ) * t₀ ≠ 0; positivity)
      have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ (4 * π * p.1) ^ (-(1 : ℝ) / 2)) (t₀, x₀) :=
        (continuousAt_const.mul continuousAt_fst).rpow_const
          (Or.inl (by change (4 : ℝ) * π * t₀ ≠ 0; positivity))
      have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.exp (-((p.2 - y) ^ 2) / (4 * p.1))) (t₀, x₀) :=
        Real.continuous_exp.continuousAt.comp
          ((((continuousAt_snd.sub continuousAt_const).pow 2).neg).div
            (continuousAt_const.mul continuousAt_fst) (by change (4 : ℝ) * t₀ ≠ 0; positivity))
      exact ((h1a.sub h1b).mul (h2.mul h3)).mul continuousAt_const
    refine hc_fn.congr (Filter.mem_of_superset hU fun ⟨t, x⟩ ⟨⟨ht1, _⟩, _⟩ ↦ ?_)
    change ((x - y) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) *
        ((4 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-((x - y) ^ 2) / (4 * t))) * h y =
      deriv (deriv (TauCeti.heatKernel t : ℝ → ℝ)) (x - y) * h y
    rw [deriv_deriv_heatKernel_eq, TauCeti.heatKernel_apply]; simp [Module.finrank_self]

private lemma continuousOn_deriv_deriv_heatDuhamelPotential_shift {a T₀ T B₀ : ℝ} {H : ℝ≥0}
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 T₀), ∀ᵐ y, ‖f σ y‖ ≤ B₀)
    (hf_hol : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 T₀), HolderWith H (1 / 2 : ℝ≥0) (f σ))
    {a₁ : ℝ} (ha₁ : a ≤ a₁) (hT : T - a ≤ T₀) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatDuhamelPotential f (p.1 - a))) p.2)
      (Set.Icc a₁ T ×ˢ Set.univ) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential_slab
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  have hslab := (hC hf_meas hf_bd hf_hol).continuous (by norm_num)
  let tr : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
      ![stdOrthonormalBasis ℝ ℝ i, stdOrthonormalBasis ℝ ℝ i]
  have hcont_slab : Continuous (fun p : TauCeti.ParabolicSpaceTime.slab (E := ℝ) 0 T₀ ↦
      Laplacian.laplacian
        (TauCeti.heatDuhamelPotential f (p : TauCeti.ParabolicSpaceTime ℝ).time)
        (p : TauCeti.ParabolicSpaceTime ℝ).space) := by
    have h := tr.continuous.comp hslab
    convert h using 1; ext p; exact TauCeti.laplacian_eq_traceL_iteratedFDeriv _ _
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : (Set.Icc a₁ T ×ˢ (Set.univ : Set ℝ)) ↦
      TauCeti.ParabolicSpaceTime.slabMk (a := 0) (b := T₀) p.1.2
        ⟨p.1.1 - a, ⟨by linarith [p.2.1.1], by linarith [p.2.1.2]⟩⟩) :=
    TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp continuous_subtype_val).sub continuous_const).subtype_mk _))
  refine (hcont_slab.comp hmap).congr fun ⟨⟨t, x⟩, ⟨ht, _⟩⟩ ↦ ?_
  simp only [Function.comp_apply, Set.domRestrict_apply,
    TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk]
  exact laplacian_real_eq_deriv_deriv _ _

/-! ### Singular Duhamel operator smoothing lemmas -/

private lemma duhamel_heatDerivConv_eq_deriv_heatDuhamelPotential {a T B₀ : ℝ}
    {F : ℝ → ℝ → ℝ} (hF_meas : StronglyMeasurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Set.Ioo a T, ∀ y, |F s y| ≤ B₀) {t : ℝ} (ht : t ∈ Set.Icc a T) (x : ℝ) :
    (∫ s in a..t, heatDerivConv (t - s) (F s) x) =
      deriv (TauCeti.heatDuhamelPotential (fun σ y ↦ F (a + σ) y) (t - a)) x := by
  set G : ℝ → ℝ → ℝ := fun σ y ↦ F (a + σ) y
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp [TauCeti.heatDuhamelPotential_zero]
  have hτ : 0 < t - a := sub_pos.mpr hat
  have hG_meas : StronglyMeasurable (Function.uncurry G) :=
    hF_meas.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hG_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (t - a)), ∀ᵐ y, ‖G σ y‖ ≤ B₀ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, ht.2]⟩ y
  have hiter := congrFun (TauCeti.iteratedFDeriv_heatDuhamelPotential hG_meas hG_bd hτ le_rfl) x
  have hint := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution hG_meas hG_bd hτ
    (k := 1) le_rfl x
  let ev1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ (1 : ℝ))
  have hev1_eq : ∀ f : ℝ → ℝ, ev1 (iteratedFDeriv ℝ 1 f x) = deriv f x := fun f ↦ by
    simp [ev1, iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]
  have hderiv : deriv (TauCeti.heatDuhamelPotential G (t - a)) x =
      ∫ σ in (0 : ℝ)..(t - a), deriv (TauCeti.heatKernel (t - a - σ) ⋆ G σ) x := by
    rw [← hev1_eq, hiter, ← ContinuousLinearMap.intervalIntegral_comp_comm ev1 hint]
    congr 1; ext σ; exact hev1_eq _
  rw [hderiv]
  have hsub : ∫ s in a..t, heatDerivConv (t - s) (F s) x =
      ∫ σ in (0 : ℝ)..(t - a), heatDerivConv (t - a - σ) (G σ) x := by
    have h := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ heatDerivConv (t - s) (F s) x) a (a := 0) (b := t - a)
    simp only [add_zero, add_sub_cancel] at h
    rw [← h]; congr 1; ext σ; congr 1; ring
  rw [hsub]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hτ.le]
  filter_upwards [show ∀ᵐ σ : ℝ, σ ≠ t - a by rw [ae_iff]; simp] with σ hσne hσ
  have hσ_lt : σ < t - a := lt_of_le_of_ne hσ.2 hσne
  have hGσ_meas : AEStronglyMeasurable (G σ) volume :=
    (hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact (heatDerivConv_eq_deriv_heatConv (sub_pos.mpr hσ_lt) hGσ_meas
    (Eventually.of_forall fun y ↦ hF_bd (a + σ) ⟨by linarith [hσ.1], by linarith [hσ_lt, ht.2]⟩ y)
    x).symm

/-- Uniform spatial `1/2`-Hölder smoothing of the singular Duhamel operator
`x ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) x` for bounded measurable forcing `F`. -/
theorem holderWith_half_duhamel_heatDerivConv {a T B₀ : ℝ} (haT : a < T)
    {F : ℝ → ℝ → ℝ} (hF_meas : StronglyMeasurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Set.Ioo a T, ∀ y, |F s y| ≤ B₀) :
    ∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T,
      HolderWith H (1 / 2 : ℝ≥0) (fun x ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) x) := by
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hF_bd ((a + T) / 2) ⟨by linarith, by linarith⟩ 0)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_abs_deriv_heatKernel_le
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_abs_deriv_deriv_heatKernel_conv_le
  set K : ℝ := 4 * √(2 * C₁ * C₂) * B₀ * (T - a) ^ ((1 : ℝ) / 4)
  refine ⟨K.toNNReal, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · refine holderWith_of_dist_le fun x y ↦ ?_
    simp only [intervalIntegral.integral_same, sub_self, abs_zero]; positivity
  have hτ : 0 < t - a := sub_pos.mpr hat
  set G : ℝ → ℝ → ℝ := fun σ y ↦ F (a + σ) y
  have hG_meas : StronglyMeasurable (Function.uncurry G) :=
    hF_meas.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hG_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (t - a)), ∀ᵐ y, ‖G σ y‖ ≤ B₀ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, ht.2]⟩ y
  have hint_fn : ∀ z, IntervalIntegrable (fun s ↦ heatDerivConv (t - s) (F s) z) volume a t := by
    intro z
    have hint1 := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution
      hG_meas hG_bd hτ (k := 1) le_rfl z
    let ev1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ (1 : ℝ))
    have hint2 : IntervalIntegrable
        (fun σ ↦ deriv (TauCeti.heatKernel (t - a - σ) ⋆ G σ) z) volume 0 (t - a) := by
      have h : IntervalIntegrable
          (fun σ ↦ ev1 (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (t - a - σ) ⋆ G σ) z))
          volume 0 (t - a) := ⟨ev1.integrable_comp hint1.1, ev1.integrable_comp hint1.2⟩
      refine h.congr_ae (Eventually.of_forall fun σ ↦ ?_)
      simp [ev1, iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]
    have hint3 : IntervalIntegrable
        (fun σ ↦ heatDerivConv (t - a - σ) (G σ) z) volume 0 (t - a) := by
      refine hint2.congr_ae ?_
      rw [Set.uIoc_of_le hτ.le]
      change ∀ᵐ σ ∂volume.restrict (Set.Ioc 0 (t - a)),
        deriv (TauCeti.heatKernel (t - a - σ) ⋆ G σ) z = heatDerivConv (t - a - σ) (G σ) z
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [show ∀ᵐ σ : ℝ, σ ≠ t - a by rw [ae_iff]; simp] with σ hσne hσ
      have hσ_lt : σ < t - a := lt_of_le_of_ne hσ.2 hσne
      have hGσ_meas : AEStronglyMeasurable (G σ) volume :=
        (hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact heatDerivConv_eq_deriv_heatConv (sub_pos.mpr hσ_lt) hGσ_meas
        (Eventually.of_forall fun y ↦
          hF_bd (a + σ) ⟨by linarith [hσ.1], by linarith [hσ_lt, ht.2]⟩ y) z
    have hshift := hint3.comp_sub_right a
    rw [zero_add, sub_add_cancel] at hshift
    exact hshift.congr_ae (Eventually.of_forall fun s ↦ by
      change heatDerivConv (t - a - (s - a)) (F (a + (s - a))) z = heatDerivConv (t - s) (F s) z
      rw [show t - a - (s - a) = t - s by ring, add_sub_cancel])
  refine holderWith_of_dist_le fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ← intervalIntegral.integral_sub (hint_fn x) (hint_fn y)]
  have hdom : IntervalIntegrable
      (fun s : ℝ ↦ √(2 * C₁ * C₂) * B₀ * |x - y| ^ ((1 : ℝ) / 2) *
        (t - s) ^ (-(3 : ℝ) / 4)) volume a t := by
    have hr := intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := t - a) (by norm_num : (-1 : ℝ) < -(3 : ℝ) / 4)
    have hr' : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(3 : ℝ) / 4)) volume a t := by
      simpa [sub_self, sub_sub_cancel] using (hr.comp_sub_left t).symm
    exact hr'.const_mul _
  have hpt : ∀ s ∈ Set.Ioo a t,
      |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| ≤
        √(2 * C₁ * C₂) * B₀ * |x - y| ^ ((1 : ℝ) / 2) * (t - s) ^ (-(3 : ℝ) / 4) := by
    intro s hs
    have hr : 0 < t - s := sub_pos.mpr hs.2
    have hFs_meas : AEStronglyMeasurable (F s) volume :=
      (hF_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hFs_bd : ∀ᵐ z, |F s z| ≤ B₀ := Eventually.of_forall (hF_bd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hbd1 : |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| ≤
        2 * C₁ * B₀ * (t - s) ^ (-(1 / 2 : ℝ)) := by
      have hx := (abs_heatDerivConv_le hr hFs_bd x).trans
        (mul_le_mul_of_nonneg_right (hC₁ (t - s) hr) hB₀)
      have hy := (abs_heatDerivConv_le hr hFs_bd y).trans
        (mul_le_mul_of_nonneg_right (hC₁ (t - s) hr) hB₀)
      exact ((abs_sub _ _).trans (add_le_add hx hy)).trans_eq (by ring)
    have hbd2 : |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| ≤
        C₂ * B₀ * |x - y| * (t - s) ^ (-1 : ℝ) := by
      rw [show heatDerivConv (t - s) (F s) = deriv (TauCeti.heatKernel (t - s) ⋆ F s) from
        funext fun z ↦ (heatDerivConv_eq_deriv_heatConv hr hFs_meas hFs_bd z).symm]
      have hsm : ContDiff ℝ (1 + 1 : WithTop ℕ∞) (TauCeti.heatKernel (t - s) ⋆ F s) :=
        (TauCeti.contDiff_heatKernel_convolution hr
          (hFs_bd.mono fun z hz ↦ by rwa [Real.norm_eq_abs])).of_le (by norm_num)
      have hlip := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (C := C₂ * B₀ * (t - s) ^ (-1 : ℝ)) (fun z _ ↦ hsm.deriv'.differentiable one_ne_zero z)
        (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hC₂ hFs_bd hr z)
        (Set.mem_univ y) (Set.mem_univ x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip; linarith
    have hsq : |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| ^ 2 ≤
        (2 * C₁ * C₂) * B₀ ^ 2 * |x - y| * (t - s) ^ (-(3 : ℝ) / 2) := by
      have hr_mul : (t - s) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-1 : ℝ) =
          (t - s) ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_add hr]; norm_num
      calc |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| ^ 2
          = |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| *
              |heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y| := sq _
        _ ≤ (2 * C₁ * B₀ * (t - s) ^ (-(1 / 2 : ℝ))) *
              (C₂ * B₀ * |x - y| * (t - s) ^ (-1 : ℝ)) :=
            mul_le_mul hbd1 hbd2 (abs_nonneg _) (by positivity)
        _ = (2 * C₁ * C₂) * B₀ ^ 2 * |x - y| *
              ((t - s) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-1 : ℝ)) := by ring
        _ = (2 * C₁ * C₂) * B₀ ^ 2 * |x - y| * (t - s) ^ (-(3 : ℝ) / 2) := by rw [hr_mul]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hB₀, Real.sqrt_eq_rpow |x - y|,
      Real.sqrt_eq_rpow ((t - s) ^ (-(3 : ℝ) / 2)), ← Real.rpow_mul hr.le] at hsqrt
    simpa only [show -(3 : ℝ) / 2 * (1 / 2) = -(3 : ℝ) / 4 by norm_num] using hsqrt
  calc |∫ s in a..t, (heatDerivConv (t - s) (F s) x - heatDerivConv (t - s) (F s) y)|
      ≤ ∫ s in a..t, √(2 * C₁ * C₂) * B₀ * |x - y| ^ ((1 : ℝ) / 2) *
          (t - s) ^ (-(3 : ℝ) / 4) := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hat.le ?_ hdom
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hsne hsIoc
        exact hpt s ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsne⟩
    _ = √(2 * C₁ * C₂) * B₀ * |x - y| ^ ((1 : ℝ) / 2) *
          ∫ s in a..t, (t - s) ^ (-(3 : ℝ) / 4) := intervalIntegral.integral_const_mul _ _
    _ = 4 * √(2 * C₁ * C₂) * B₀ * (t - a) ^ ((1 : ℝ) / 4) * |x - y| ^ ((1 : ℝ) / 2) := by
        rw [intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-(3 : ℝ) / 4)) t,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 : ℝ) / 4)), sub_self,
          show -(3 : ℝ) / 4 + 1 = 1 / 4 by norm_num,
          Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0), sub_zero]; ring
    _ ≤ K * |x - y| ^ ((1 : ℝ) / 2) := by
        have hrpow : (t - a) ^ ((1 : ℝ) / 4) ≤ (T - a) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hτ.le (by linarith [ht.2]) (by norm_num)
        dsimp only [K]; gcongr

private lemma holderWith_half_deriv_duhamel_heatDerivConv {a T B₀ : ℝ} {H : ℝ≥0}
    {F : ℝ → ℝ → ℝ} (hF_meas : StronglyMeasurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Set.Ioo a T, ∀ y, |F s y| ≤ B₀)
    (hF_hol : ∀ s ∈ Set.Ioo a T, HolderWith H (1 / 2 : ℝ≥0) (F s)) :
    ∃ H' : ℝ≥0, ∀ t ∈ Set.Icc a T,
      HolderWith H' (1 / 2 : ℝ≥0)
        (deriv (fun y ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) y)) := by
  set G : ℝ → ℝ → ℝ := fun σ y ↦ F (a + σ) y
  have hG_meas : StronglyMeasurable (Function.uncurry G) :=
    hF_meas.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd)
  obtain ⟨C, hC⟩ := TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  refine ⟨C * H, fun t ht ↦ ?_⟩
  rw [show (fun y ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) y) =
      deriv (TauCeti.heatDuhamelPotential G (t - a)) from
    funext (duhamel_heatDerivConv_eq_deriv_heatDuhamelPotential hF_meas hF_bd ht)]
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · refine holderWith_of_dist_le fun x y ↦ ?_
    simp only [sub_self, TauCeti.heatDuhamelPotential_zero,
      show deriv (0 : ℝ → ℝ) = 0 from deriv_const' 0, Pi.zero_apply, sub_self, abs_zero]
    positivity
  have hτ : 0 < t - a := sub_pos.mpr hat
  have hG_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (t - a)), ∀ᵐ y, ‖G σ y‖ ≤ B₀ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, ht.2]⟩ y
  have hG_hol : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (t - a)), HolderWith H (1 / 2 : ℝ≥0) (G σ) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦
      hF_hol (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, ht.2]⟩
  have hhol := hC hG_meas hG_bd hG_hol hτ
  refine holderWith_of_dist_le fun x y ↦ ?_
  have hd := hhol.dist_le x y; rw [dist_eq_norm, Real.dist_eq] at hd
  exact (abs_deriv_deriv_sub_le_norm_iteratedFDeriv_two _ x y).trans hd

/-- `C^1` regularity, Laplacian integral formula, uniform bound, and joint continuity of the
spatial derivative of the singular Duhamel operator for spatially `1/2`-Hölder forcing. -/
theorem contDiff_one_duhamel_heatDerivConv_of_holderWith {a T B₀ : ℝ} {H : ℝ≥0} (haT : a < T)
    {F : ℝ → ℝ → ℝ} (hF_meas : StronglyMeasurable (Function.uncurry F))
    (hF_bd : ∀ s ∈ Set.Ioo a T, ∀ y, |F s y| ≤ B₀)
    (hF_hol : ∀ s ∈ Set.Ioo a T, HolderWith H (1 / 2 : ℝ≥0) (F s)) :
    (∀ t ∈ Set.Icc a T, ContDiff ℝ 1 (fun x ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) x)) ∧
    (∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (fun y ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) y) x =
        ∫ s in a..t, Laplacian.laplacian (TauCeti.heatKernel (t - s) ⋆ F s) x) ∧
    (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      |deriv (fun y ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) y) x| ≤ B) ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ∫ s in a..p.1, heatDerivConv (p.1 - s) (F s) y) p.2)
      (Set.Icc a T ×ˢ Set.univ) := by
  set G : ℝ → ℝ → ℝ := fun σ y ↦ F (a + σ) y
  have hG_meas : StronglyMeasurable (Function.uncurry G) :=
    hF_meas.comp_measurable ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hG_bd_full : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (T - a)), ∀ᵐ y, ‖G σ y‖ ≤ B₀ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hF_bd (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y
  have hG_hol_full : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (T - a)),
      HolderWith H (1 / 2 : ℝ≥0) (G σ) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦
      hF_hol (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hrep : ∀ t ∈ Set.Icc a T,
      (fun x ↦ ∫ s in a..t, heatDerivConv (t - s) (F s) x) =
        deriv (TauCeti.heatDuhamelPotential G (t - a)) := fun t ht ↦
    funext (duhamel_heatDerivConv_eq_deriv_heatDuhamelPotential hF_meas hF_bd ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; rw [hrep t ht]
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · rw [sub_self, TauCeti.heatDuhamelPotential_zero, show deriv (0 : ℝ →
      ℝ) = 0 from deriv_const' 0]
      exact contDiff_const
    have hbd := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)) hG_bd_full
    have hhol := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)) hG_hol_full
    exact ((TauCeti.contDiff_heatDuhamelPotential_of_holderWith hG_meas hbd hhol
      (by norm_num) (sub_pos.mpr hat)).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  · intro t ht x; rw [hrep t ht, ← laplacian_real_eq_deriv_deriv]
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · rw [sub_self, TauCeti.heatDuhamelPotential_zero, intervalIntegral.integral_same,
        laplacian_real_eq_deriv_deriv, show deriv (0 : ℝ → ℝ) = 0 from deriv_const' 0]
      exact congrFun (deriv_const' (0 : ℝ)) x
    have hbd := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)) hG_bd_full
    have hhol := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)) hG_hol_full
    rw [TauCeti.laplacian_heatDuhamelPotential_of_holderWith hG_meas hbd hhol
      (by norm_num) (sub_pos.mpr hat) x]
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun s ↦ Laplacian.laplacian (TauCeti.heatKernel (t - s) ⋆ F s) x)
      a (a := 0) (b := t - a)
    simp only [add_zero, add_sub_cancel] at hshift
    rw [← hshift]; congr 1; ext σ; dsimp only [G]; rw [show t - a - σ = t - (a + σ) by ring]
  · obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
      (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num)
    refine ⟨max C 0 * H * (T - a) ^ ((1 : ℝ) / 4), fun t ht x ↦ ?_⟩
    rw [hrep t ht]
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · rw [sub_self, TauCeti.heatDuhamelPotential_zero,
        show deriv (0 : ℝ → ℝ) = 0 from deriv_const' 0,
        show deriv (0 : ℝ → ℝ) = 0 from deriv_const' 0, Pi.zero_apply, abs_zero]
      have hTa : 0 < T - a := sub_pos.mpr haT; positivity
    have hτ : 0 < t - a := sub_pos.mpr hat
    have hbd := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)) hG_bd_full
    have hhol := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (sub_le_sub_right ht.2 a)) hG_hol_full
    have h2 := hC hG_meas hbd hhol hτ x
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      show ((1 : ℝ) / 2) / 2 = 1 / 4 by norm_num] at h2
    have hle1 : C * H * (t - a) ^ ((1 : ℝ) / 4) ≤ max C 0 * H * (t - a) ^ ((1 : ℝ) / 4) := by
      gcongr; exact le_max_left _ _
    have hle2 : (t - a) ^ ((1 : ℝ) / 4) ≤ (T - a) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hτ.le (sub_le_sub_right ht.2 a) (by norm_num)
    exact (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ x).trans
      (h2.trans (hle1.trans (by gcongr)))
  · exact (continuousOn_deriv_deriv_heatDuhamelPotential_shift hG_meas hG_bd_full hG_hol_full
      le_rfl le_rfl).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by rw [hrep t ht]

/-! ### Private helpers for integration by parts and `C^{1,2}` Duhamel sums -/

private lemma neg_integral_heatDerivConv_eq_heatDuhamelPotential {g : ℝ → ℝ} {B₀ B₁ B_du τ : ℝ}
    (hτ : 0 < τ) (hg : ContDiff ℝ 1 g) (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁)
    {v : ℝ → ℝ → ℝ} (hv_c1 : ∀ σ ∈ Set.Ioo 0 τ, ContDiff ℝ 1 (v σ))
    (hv_bd : ∀ σ ∈ Set.Ioo 0 τ, ∀ y : ℝ, |deriv (v σ) y| ≤ B_du) (x : ℝ) :
    -(∫ σ in (0 : ℝ)..τ, heatDerivConv (τ - σ) (fun y ↦ g (v σ y)) x) =
      TauCeti.heatDuhamelPotential (fun σ y ↦ -(deriv g (v σ y) * deriv (v σ) y)) τ x := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2
  rw [TauCeti.heatDuhamelPotential_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le hτ.le]
  filter_upwards [show ∀ᵐ σ : ℝ, σ ≠ τ by rw [ae_iff]; simp] with σ hσne hσ
  have hσ_mem : σ ∈ Set.Ioo 0 τ := ⟨hσ.1, lt_of_le_of_ne hσ.2 hσne⟩
  have hcomp_c1 : ContDiff ℝ 1 (fun y ↦ g (v σ y)) := hg.comp (hv_c1 σ hσ_mem)
  have hcomp_deriv : deriv (fun y ↦ g (v σ y)) = fun y ↦ deriv g (v σ y) * deriv (v σ) y :=
    funext fun y ↦ deriv_comp y (hg.differentiable one_ne_zero _)
      ((hv_c1 σ hσ_mem).differentiable one_ne_zero _)
  have hcomp_bd : ∀ y, |deriv (fun z ↦ g (v σ z)) y| ≤ B₁ * B_du := fun y ↦ by
    rw [hcomp_deriv, abs_mul]
    exact mul_le_mul (hg_bd _).2 (hv_bd σ hσ_mem y) (abs_nonneg _) hB₁
  rw [heatDerivConv_eq_heatConv_deriv (sub_pos.mpr hσ_mem.2) hcomp_c1 (fun y ↦ (hg_bd _).1)
    hcomp_bd x, hcomp_deriv]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_neg, integral_neg]

private lemma heat_add_duhamel_contDiff_two_and_dd {a₀ a T T₁ B_u B_f : ℝ} {H_f : ℝ≥0}
    (ha₀a : a₀ < a) (hTT₁ : T < T₁)
    {v : ℝ → ℝ} (hv_meas : AEStronglyMeasurable v volume) (hv_bd : ∀ᵐ y, |v y| ≤ B_u)
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B_f)
    (hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), HolderWith H_f (1 / 2 : ℝ≥0) (f s))
    {u : ℝ → ℝ → ℝ}
    (hrep : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
      u (a₀ + τ) x = (TauCeti.heatKernel τ ⋆ v) x + TauCeti.heatDuhamelPotential f τ x) :
    (∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (u t)) ∧
    (∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (deriv (u t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
    (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (deriv (u t)) x| ≤ B) := by
  have hB_u_nn : 0 ≤ B_u := by obtain ⟨y, hy⟩ := hv_bd.exists; exact (abs_nonneg _).trans hy
  have hv_norm : ∀ᵐ y, ‖v y‖ ≤ B_u := hv_bd.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hτ_mem : ∀ t ∈ Set.Icc a T, t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := fun t ht ↦
    ⟨sub_pos.mpr (ha₀a.trans_le ht.1), by linarith [ht.2]⟩
  have hc2_heat : ∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (TauCeti.heatKernel (t - a₀) ⋆ v) :=
    fun t ht ↦ (TauCeti.contDiff_heatKernel_convolution (hτ_mem t ht).1 hv_norm).of_le (by norm_num)
  have hc2_duh : ∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (TauCeti.heatDuhamelPotential f (t - a₀)) :=
    fun t ht ↦ TauCeti.contDiff_heatDuhamelPotential_of_holderWith hf_meas
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_bd)
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_hol)
      (by norm_num) (hτ_mem t ht).1
  have hu_eq : ∀ t ∈ Set.Icc a T,
      u t = fun x ↦ (TauCeti.heatKernel (t - a₀) ⋆ v) x +
        TauCeti.heatDuhamelPotential f (t - a₀) x := fun t ht ↦
    funext fun x ↦ by have h := hrep (t - a₀) (hτ_mem t ht) x; rwa [add_sub_cancel] at h
  have hc2 : ∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (u t) := fun t ht ↦ by
    rw [hu_eq t ht]; exact (hc2_heat t ht).add (hc2_duh t ht)
  have hdd_split : ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (deriv (u t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x := fun t ht x ↦ by
    rw [hu_eq t ht,
      show deriv (fun y ↦ (TauCeti.heatKernel (t - a₀) ⋆ v) y +
          TauCeti.heatDuhamelPotential f (t - a₀) y) =
        fun y ↦ deriv (TauCeti.heatKernel (t - a₀) ⋆ v) y +
          deriv (TauCeti.heatDuhamelPotential f (t - a₀)) y from funext fun y ↦
        deriv_add ((hc2_heat t ht).differentiable (by norm_num) y)
          ((hc2_duh t ht).differentiable (by norm_num) y)]
    exact deriv_add
      (((hc2_heat t ht).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'.differentiable
        one_ne_zero x)
      (((hc2_duh t ht).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'.differentiable
        one_ne_zero x)
  have hcont_dd : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2)
      (Set.Icc a T ×ˢ Set.univ) := by
    have hshift : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - a₀, p.2)) (Set.Icc a T ×ˢ Set.univ) :=
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
    have h1 := (continuousOn_deriv_deriv_heatKernel_conv hv_meas hv_bd).comp hshift
      (fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨(hτ_mem t ht).1, trivial⟩)
    have h2 := continuousOn_deriv_deriv_heatDuhamelPotential_shift (T := T) hf_meas hf_bd hf_hol
      ha₀a.le (by linarith)
    exact (h1.add h2).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hdd_split t ht x
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_abs_deriv_deriv_heatKernel_conv_le
  obtain ⟨C_d2, hC_d2⟩ := TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num)
  set B₂_heat : ℝ := C₂ * B_u * (a - a₀) ^ (-1 : ℝ)
  set B₂_duh : ℝ := max C_d2 0 * H_f * (T₁ - a₀) ^ ((1 : ℝ) / 4)
  refine ⟨hc2, hdd_split, hcont_dd, B₂_heat + B₂_duh, fun t ht x ↦ ?_⟩
  have hta₀ : 0 < t - a₀ := (hτ_mem t ht).1
  have h1 : |deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x| ≤ B₂_heat := by
    have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
      (sub_le_sub_right ht.1 a₀) (by norm_num : (-1 : ℝ) ≤ 0)
    exact (hC₂ hv_bd hta₀ x).trans (by dsimp only [B₂_heat]; gcongr)
  have h2 : |deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x| ≤ B₂_duh := by
    have hτ0 : 0 ≤ t - a₀ := hta₀.le
    have hbd := hC_d2 hf_meas
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_bd)
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_hol)
      hta₀ x
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      show ((1 : ℝ) / 2) / 2 = 1 / 4 by norm_num] at hbd
    have hle1 : C_d2 * H_f * (t - a₀) ^ ((1 : ℝ) / 4) ≤
        max C_d2 0 * H_f * (t - a₀) ^ ((1 : ℝ) / 4) := by gcongr; exact le_max_left _ _
    have hle2 : (t - a₀) ^ ((1 : ℝ) / 4) ≤ (T₁ - a₀) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hτ0 (hτ_mem t ht).2.le (by norm_num)
    exact (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ x).trans
      (hbd.trans (hle1.trans (by dsimp only [B₂_duh]; gcongr)))
  rw [hdd_split t ht x]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma heat_add_duhamel_holderWith_half_dd {a₀ a T T₁ B_u B_f : ℝ} {H_f : ℝ≥0}
    (ha₀a : a₀ < a) (hTT₁ : T < T₁)
    {v : ℝ → ℝ} (hv_bd : ∀ᵐ y, |v y| ≤ B_u)
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B_f)
    (hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), HolderWith H_f (1 / 2 : ℝ≥0) (f s))
    {u : ℝ → ℝ → ℝ}
    (hdd_split : ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (deriv (u t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x) :
    ∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (deriv (deriv (u t))) := by
  have hB_u_nn : 0 ≤ B_u := by obtain ⟨y, hy⟩ := hv_bd.exists; exact (abs_nonneg _).trans hy
  have hv_norm : ∀ᵐ y, ‖v y‖ ≤ B_u := hv_bd.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_abs_deriv_deriv_heatKernel_conv_le
  obtain ⟨C₃, hC₃_nn, hC₃⟩ := exists_abs_deriv_deriv_deriv_heatKernel_conv_le
  obtain ⟨C_hol, hC_hol⟩ := TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  set B₂_heat : ℝ := C₂ * B_u * (a - a₀) ^ (-1 : ℝ)
  set L₂_heat : ℝ := C₃ * B_u * (a - a₀) ^ (-(3 : ℝ) / 2)
  refine ⟨(√(2 * B₂_heat * L₂_heat)).toNNReal + C_hol * H_f, fun t ht ↦ ?_⟩
  have hta₀ : 0 < t - a₀ := sub_pos.mpr (ha₀a.trans_le ht.1)
  have hta₀_lt : t - a₀ < T₁ - a₀ := by linarith [ht.2]
  rw [show deriv (deriv (u t)) = fun x ↦
      deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x from funext (hdd_split t ht)]
  refine holderWith_add ?_ ?_
  · have hsm : ContDiff ℝ 1 (deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v))) :=
      (((TauCeti.contDiff_heatKernel_convolution hta₀ hv_norm).of_le
        (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'.of_le
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
    refine holderWith_half_of_contDiff_one
      (by have : 0 < a - a₀ := sub_pos.mpr ha₀a; positivity)
      (by have : 0 < a - a₀ := sub_pos.mpr ha₀a; positivity) hsm
      (fun x ↦ (hC₂ hv_bd hta₀ x).trans (by
        have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
          (sub_le_sub_right ht.1 a₀) (by norm_num : (-1 : ℝ) ≤ 0)
        dsimp only [B₂_heat]; gcongr))
      (fun x ↦ (hC₃ hv_bd hta₀ x).trans (by
        have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
          (sub_le_sub_right ht.1 a₀) (by norm_num : -(3 : ℝ) / 2 ≤ 0)
        dsimp only [L₂_heat]; gcongr))
  · have hhol := hC_hol hf_meas
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hta₀_lt.le) hf_bd)
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hta₀_lt.le) hf_hol) hta₀
    refine holderWith_of_dist_le fun x y ↦ ?_
    have hd := hhol.dist_le x y; rw [dist_eq_norm, Real.dist_eq] at hd
    exact (abs_deriv_deriv_sub_le_norm_iteratedFDeriv_two _ x y).trans hd

private lemma heat_add_duhamel_hasDerivAt {a₀ T₁ B_u B_f : ℝ} {H_f : ℝ≥0}
    {v : ℝ → ℝ} (hv_bd : ∀ᵐ y, |v y| ≤ B_u)
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B_f)
    (hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), HolderWith H_f (1 / 2 : ℝ≥0) (f s))
    {u : ℝ → ℝ → ℝ}
    (hrep : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
      u (a₀ + τ) x = (TauCeti.heatKernel τ ⋆ v) x + TauCeti.heatDuhamelPotential f τ x)
    {t : ℝ} (ht : t ∈ Set.Ioo a₀ T₁) {x : ℝ}
    (hfx : ContinuousAt (fun σ ↦ f σ x) (t - a₀))
    (hdd : deriv (deriv (u t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
      deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x) :
    HasDerivAt (fun s ↦ u s x) (deriv (deriv (u t)) x + f (t - a₀) x) t := by
  have hv_norm : ∀ᵐ y, ‖v y‖ ≤ B_u := hv_bd.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hτ : t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 a₀⟩
  have hd_heat := TauCeti.hasDerivAt_heatKernel_convolution (g := v) hτ.1 hv_norm x
  have hd_duh := TauCeti.hasDerivAt_heatDuhamelPotential hf_meas hf_bd hf_hol
    (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) hτ hfx
  have hd_sum := (hd_heat.add hd_duh).comp t ((hasDerivAt_id t).sub_const a₀)
  rw [mul_one] at hd_sum
  have hev : (fun s ↦ u s x) =ᶠ[𝓝 t]
      fun s ↦ (TauCeti.heatKernel (s - a₀) ⋆ v) x + TauCeti.heatDuhamelPotential f (s - a₀) x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have h := hrep (s - a₀) ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 a₀⟩ x
    rwa [add_sub_cancel] at h
  have hval : Laplacian.laplacian (TauCeti.heatKernel (t - a₀) ⋆ v) x +
      (Laplacian.laplacian (TauCeti.heatDuhamelPotential f (t - a₀)) x + f (t - a₀) x) =
      deriv (deriv (u t)) x + f (t - a₀) x := by
    rw [laplacian_real_eq_deriv_deriv, laplacian_real_eq_deriv_deriv, hdd]; ring
  rw [← hval]
  exact hd_sum.congr_of_eventuallyEq hev

/-! ### Main regularity bootstrap theorems -/

/-- Uniform spatial `1/2`-Hölder regularity of a mild viscous solution on any compact positive-time
strip `[a, T]`. -/
theorem isMildViscousSol_holderWith_half {g u₀ : ℝ → ℝ} {B₀ M : ℝ}
    (hg_cont : Continuous g) (hg_bd : ∀ s, |g s| ≤ B₀)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u)
    {a T : ℝ} (ha : 0 < a) (haT : a < T) :
    ∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (u t) := by
  obtain ⟨_, hu_reg, hu_mild⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  have hT : 0 < T := ha.trans haT
  have hM : 0 ≤ M := by obtain ⟨x, hx⟩ := hu₀_bd.exists; exact (abs_nonneg _).trans hx
  have hu₀_norm : ∀ᵐ x, ‖u₀ x‖ ≤ M := hu₀_bd.mono fun x hx ↦ by rwa [Real.norm_eq_abs]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_abs_deriv_heatKernel_le
  set L₁ : ℝ := C₁ * M * a ^ (-(1 / 2 : ℝ))
  set F : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 T then g (u s y) else 0
  have hF_meas : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_uncurry_ite_Ioo
      (hg_cont.comp_continuousOn ((hu_reg T hT).1.mono
        (Set.prod_mono_left Set.Ioo_subset_Ioc_self)))
  obtain ⟨H₂, hH₂⟩ := holderWith_half_duhamel_heatDerivConv hT hF_meas
    (fun s hs y ↦ by dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]; exact hg_bd _)
  refine ⟨(√(2 * M * L₁)).toNNReal + H₂, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ha.trans_le ht.1
  have hu_eq : u t = fun x ↦ (TauCeti.heatKernel t ⋆ u₀) x -
      ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (F s) x := funext fun x ↦ by
    rw [hu_mild t ht_pos x]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ht_pos.le]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hsne hs
    have hs_mem : s ∈ Set.Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans_le ht.2⟩
    have hFs : F s = fun y ↦ g (u s y) := funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h
    rw [hFs]
  rw [hu_eq]
  refine holderWith_sub ?_ (hH₂ t ⟨ht_pos.le, ht.2⟩)
  refine holderWith_half_of_contDiff_one hM (by positivity)
    ((TauCeti.contDiff_heatKernel_convolution ht_pos hu₀_norm).of_le (by norm_num))
    (fun x ↦ by
      rw [← Real.norm_eq_abs]; exact TauCeti.norm_heatKernel_convolution_le ht_pos hu₀_norm x)
    (fun x ↦ ?_)
  rw [heatDerivConv_eq_deriv_heatConv ht_pos hu₀_meas hu₀_bd x]
  have hr := Real.rpow_le_rpow_of_nonpos ha ht.1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  calc |heatDerivConv t u₀ x|
      ≤ (∫ z : ℝ, |deriv (TauCeti.heatKernel t : ℝ → ℝ) z|) * M :=
        abs_heatDerivConv_le ht_pos hu₀_bd x
    _ ≤ (C₁ * t ^ (-(1 / 2 : ℝ))) * M := mul_le_mul_of_nonneg_right (hC₁ t ht_pos) hM
    _ ≤ (C₁ * a ^ (-(1 / 2 : ℝ))) * M := by gcongr
    _ = L₁ := by ring

/-- `C^1` spatial regularity, joint continuity, uniform bound, uniform `1/2`-Hölder regularity of
`∂_x u`, and the non-singular Duhamel representation on any positive-time strip `[a, T]`. -/
theorem isMildViscousSol_contDiff_one_and_duhamel {g u₀ : ℝ → ℝ} {B₀ B₁ M : ℝ}
    (hg : ContDiff ℝ 1 g) (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u)
    {a T : ℝ} (ha : 0 < a) (haT : a < T) :
    (∀ t ∈ Set.Icc a T, ContDiff ℝ 1 (u t)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
    (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (u t) x| ≤ B) ∧
    (∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (deriv (u t))) ∧
    (∀ τ ∈ Set.Ioo 0 (T - a), ∀ x : ℝ,
      u (a + τ) x = (TauCeti.heatKernel τ ⋆ u a) x +
        TauCeti.heatDuhamelPotential
          (fun s y ↦ -(deriv g (u (a + s) y) * deriv (u (a + s)) y)) τ x) := by
  obtain ⟨_, hu_reg, _⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2
  set a₀ : ℝ := a / 2
  have ha₀ : 0 < a₀ := by positivity
  have ha₀a : a₀ < a := by dsimp only [a₀]; linarith
  have ha₀T : a₀ < T := ha₀a.trans haT
  obtain ⟨H_u, hH_u⟩ := isMildViscousSol_holderWith_half hg.continuous (fun s ↦ (hg_bd s).1)
    hu₀_meas hu₀_bd hu ha₀ ha₀T
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ B₁ * |x - y| := fun x y ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hg.differentiable one_ne_zero z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using (hg_bd z).2) (Set.mem_univ y)
        (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  set F : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo a₀ T then g (u s y) else 0
  have hF_meas : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_uncurry_ite_Ioo
      (hg.continuous.comp_continuousOn ((hu_reg T (ha.trans haT)).1.mono
        (Set.prod_mono_left fun s hs ↦ ⟨ha₀.trans hs.1, hs.2.le⟩)))
  have hF_bd : ∀ s ∈ Set.Ioo a₀ T, ∀ y, |F s y| ≤ B₀ := fun s hs y ↦ by
    dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]; exact (hg_bd _).1
  have hF_hol : ∀ s ∈ Set.Ioo a₀ T, HolderWith (B₁.toNNReal * H_u) (1 / 2 : ℝ≥0) (F s) :=
    fun s hs ↦ by
      rw [show F s = fun y ↦ g (u s y) from funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      exact holderWith_comp_lipschitz hB₁ hg_lip (hH_u s ⟨hs.1.le, hs.2.le⟩)
  obtain ⟨hD_c1, _, ⟨B_D, hD_bd⟩, hD_cont⟩ :=
    contDiff_one_duhamel_heatDerivConv_of_holderWith ha₀T hF_meas hF_bd hF_hol
  obtain ⟨H_D, hH_D⟩ := holderWith_half_deriv_duhamel_heatDerivConv hF_meas hF_bd hF_hol
  have hua₀_cont : Continuous (u a₀) :=
    (hu_reg a₀ ha₀).1.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨⟨ha₀, le_rfl⟩, trivial⟩)
  obtain ⟨B_u, hB_u⟩ := (hu_reg a₀ ha₀).2
  have hB_u_nn : 0 ≤ B_u := (abs_nonneg _).trans (hB_u a₀ ⟨ha₀, le_rfl⟩ 0)
  have hua₀_bd : ∀ᵐ y, |u a₀ y| ≤ B_u := Eventually.of_forall fun y ↦ hB_u a₀ ⟨ha₀, le_rfl⟩ y
  have hua₀_norm : ∀ᵐ y, ‖u a₀ y‖ ≤ B_u := hua₀_bd.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hsplit : ∀ t ∈ Set.Icc a T, u t = fun x ↦ (TauCeti.heatKernel (t - a₀) ⋆ u a₀) x -
      ∫ s in a₀..t, heatDerivConv (t - s) (F s) x := fun t ht ↦ funext fun x ↦ by
    have ha₀t : a₀ < t := ha₀a.trans_le ht.1
    rw [isMildViscousSol_restart hg.continuous (fun s ↦ (hg_bd s).1) hu₀_meas hu₀_bd hu ha₀ ha₀t x]
    congr 1; refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le ha₀t.le]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hsne hs
    have hs_mem : s ∈ Set.Ioo a₀ T := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans_le ht.2⟩
    have hFs : F s = fun y ↦ g (u s y) := funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h
    rw [hFs]
  have hsub_c1 : ∀ t ∈ Set.Icc a T, ContDiff ℝ 1 (u t) := fun t ht ↦ by
    rw [hsplit t ht]
    exact ((TauCeti.contDiff_heatKernel_convolution (sub_pos.mpr (ha₀a.trans_le ht.1))
      hua₀_norm).of_le (by norm_num)).sub (hD_c1 t ⟨ha₀a.le.trans ht.1, ht.2⟩)
  have hderiv_split : ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (u t) x = deriv (TauCeti.heatKernel (t - a₀) ⋆ u a₀) x -
        deriv (fun y ↦ ∫ s in a₀..t, heatDerivConv (t - s) (F s) y) x := fun t ht x ↦ by
    rw [hsplit t ht]
    exact deriv_sub
      (((TauCeti.contDiff_heatKernel_convolution (sub_pos.mpr (ha₀a.trans_le ht.1))
        hua₀_norm).of_le (by norm_num)).differentiable one_ne_zero x)
      ((hD_c1 t ⟨ha₀a.le.trans ht.1, ht.2⟩).differentiable one_ne_zero x)
  have hcont_deriv : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2)
      (Set.Icc a T ×ˢ Set.univ) := by
    have hshift : Continuous (fun p : ℝ × ℝ ↦ (p.1 - a₀, p.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (TauCeti.heatKernel (p.1 - a₀) ⋆ u a₀) p.2)
        (Set.Icc a T ×ˢ Set.univ) :=
      (continuousOn_deriv_heatKernel_conv hua₀_cont.aestronglyMeasurable hua₀_bd).comp
        hshift.continuousOn (fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨sub_pos.mpr (ha₀a.trans_le ht.1), trivial⟩)
    exact (h1.sub (hD_cont.mono (Set.prod_mono_left (Set.Icc_subset_Icc_left ha₀a.le)))).congr
      fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hderiv_split t ht x
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_abs_deriv_heatKernel_le
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_abs_deriv_deriv_heatKernel_conv_le
  set B₁_heat : ℝ := C₁ * B_u * (a - a₀) ^ (-(1 / 2 : ℝ))
  set L₁_heat : ℝ := C₂ * B_u * (a - a₀) ^ (-1 : ℝ)
  have hheat_bd : ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      |deriv (TauCeti.heatKernel (t - a₀) ⋆ u a₀) x| ≤ B₁_heat := fun t ht x ↦ by
    have hta₀ : 0 < t - a₀ := sub_pos.mpr (ha₀a.trans_le ht.1)
    rw [heatDerivConv_eq_deriv_heatConv hta₀ hua₀_cont.aestronglyMeasurable hua₀_bd x]
    have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
      (sub_le_sub_right ht.1 a₀) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    calc |heatDerivConv (t - a₀) (u a₀) x|
        ≤ (∫ z : ℝ, |deriv (TauCeti.heatKernel (t - a₀) : ℝ → ℝ) z|) * B_u :=
          abs_heatDerivConv_le hta₀ hua₀_bd x
      _ ≤ (C₁ * (t - a₀) ^ (-(1 / 2 : ℝ))) * B_u :=
          mul_le_mul_of_nonneg_right (hC₁ (t - a₀) hta₀) hB_u_nn
      _ ≤ (C₁ * (a - a₀) ^ (-(1 / 2 : ℝ))) * B_u := by gcongr
      _ = B₁_heat := by ring
  have hbd_deriv : ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (u t) x| ≤ B₁_heat + B_D := fun t ht x ↦ by
    rw [hderiv_split t ht x]
    exact (abs_sub _ _).trans (add_le_add (hheat_bd t ht x) (hD_bd t ⟨ha₀a.le.trans ht.1, ht.2⟩ x))
  have hhol_deriv : ∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (deriv (u t)) := by
    refine ⟨(√(2 * B₁_heat * L₁_heat)).toNNReal + H_D, fun t ht ↦ ?_⟩
    have hta₀ : 0 < t - a₀ := sub_pos.mpr (ha₀a.trans_le ht.1)
    rw [show deriv (u t) = fun x ↦ deriv (TauCeti.heatKernel (t - a₀) ⋆ u a₀) x -
        deriv (fun y ↦ ∫ s in a₀..t, heatDerivConv (t - s) (F s) y) x from
      funext (hderiv_split t ht)]
    refine holderWith_sub ?_ (hH_D t ⟨ha₀a.le.trans ht.1, ht.2⟩)
    have hsm : ContDiff ℝ 1 (deriv (TauCeti.heatKernel (t - a₀) ⋆ u a₀)) :=
      ((TauCeti.contDiff_heatKernel_convolution hta₀ hua₀_norm).of_le
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
    refine holderWith_half_of_contDiff_one
      (by have : 0 < a - a₀ := sub_pos.mpr ha₀a; positivity)
      (by have : 0 < a - a₀ := sub_pos.mpr ha₀a; positivity) hsm (hheat_bd t ht) (fun x ↦ ?_)
    have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
      (sub_le_sub_right ht.1 a₀) (by norm_num : (-1 : ℝ) ≤ 0)
    exact (hC₂ hua₀_bd hta₀ x).trans (by dsimp only [L₁_heat]; gcongr)
  refine ⟨hsub_c1, hcont_deriv, ⟨B₁_heat + B_D, hbd_deriv⟩, hhol_deriv, fun τ hτ x ↦ ?_⟩
  rw [isMildViscousSol_restart hg.continuous (fun s ↦ (hg_bd s).1) hu₀_meas hu₀_bd hu ha
    (by linarith [hτ.1]) x, add_sub_cancel_left, sub_eq_add_neg]
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s ↦ heatDerivConv (a + τ - s) (fun y ↦ g (u s y)) x) a (a := 0) (b := τ)
  simp only [add_zero] at hshift
  rw [← hshift, show (∫ σ in (0 : ℝ)..τ, heatDerivConv (a + τ - (a + σ)) (fun y ↦ g (u (a +
    σ) y)) x)
      = ∫ σ in (0 : ℝ)..τ, heatDerivConv (τ - σ) (fun y ↦ g (u (a + σ) y)) x from by
    congr 1; ext σ; congr 1; ring]
  congr 1
  exact neg_integral_heatDerivConv_eq_heatDuhamelPotential hτ.1 hg hg_bd
    (v := fun σ y ↦ u (a + σ) y)
    (fun σ hσ ↦ hsub_c1 (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, hτ.2]⟩)
    (fun σ hσ y ↦ hbd_deriv (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2, hτ.2]⟩ y) x

/-- Classical `C^{1,2}` regularity and pointwise PDE satisfaction for global mild viscous solutions
with `C^2_b` flux. -/
theorem isMildViscousSol_classical_pde {g u₀ : ℝ → ℝ} {B₀ B₁ B₂ M : ℝ}
    (hg : ContDiff ℝ 2 g)
    (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    (∀ t > 0, ContDiff ℝ 2 (u t)) ∧
    (∀ a T : ℝ, 0 < a → a < T →
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
      (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (deriv (u t)) x| ≤ B) ∧
      (∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (deriv (deriv (u t))))) ∧
    (∀ t > 0, ∀ x : ℝ,
      HasDerivAt (fun s ↦ u s x) (deriv (deriv (u t)) x - deriv (fun y ↦ g (u t y)) x) t) := by
  obtain ⟨_, hu_reg, _⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg'1 : ContDiff ℝ 1 (deriv g) :=
    (hg.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2.1
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans (hg_bd 0).2.2
  have hg'_lip : ∀ x y : ℝ, |deriv g x - deriv g y| ≤ B₂ * |x - y| := fun x y ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hg'1.differentiable one_ne_zero z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using (hg_bd z).2.2) (Set.mem_univ y)
        (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  have hstrip : ∀ a T : ℝ, 0 < a → a < T →
      (∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (u t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
      (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (deriv (u t)) x| ≤ B) ∧
      (∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (deriv (deriv (u t)))) ∧
      (∀ t ∈ Set.Icc a T, ∀ x : ℝ,
        HasDerivAt (fun s ↦ u s x) (deriv (deriv (u t)) x - deriv (fun y ↦ g (u t y)) x) t) := by
    intro a T ha haT
    set a₀ : ℝ := a / 2; set T₁ : ℝ := T + 1
    have ha₀ : 0 < a₀ := by positivity
    have ha₀a : a₀ < a := by dsimp only [a₀]; linarith
    have ha₀T₁ : a₀ < T₁ := by dsimp only [a₀, T₁]; linarith
    have hTT₁ : T < T₁ := by dsimp only [T₁]; linarith
    obtain ⟨H_u, hH_u⟩ := isMildViscousSol_holderWith_half hg1.continuous (fun s ↦ (hg_bd s).1)
      hu₀_meas hu₀_bd hu ha₀ ha₀T₁
    obtain ⟨_, hcont_du, ⟨B_du, hbd_du⟩, ⟨H_du, hH_du⟩, hduhamel⟩ :=
      isMildViscousSol_contDiff_one_and_duhamel hg1 (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1⟩)
        hu₀_meas hu₀_bd hu ha₀ ha₀T₁
    have hB_du_nn : 0 ≤ B_du := (abs_nonneg _).trans (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩ 0)
    set f₀ : ℝ → ℝ → ℝ := fun s y ↦ -(deriv g (u (a₀ + s) y) * deriv (u (a₀ + s)) y)
    set f : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 (T₁ - a₀) then f₀ s y else 0
    have hf₀_cont : ContinuousOn (Function.uncurry f₀) (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) := by
      have hshift_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2))
          (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) (Set.Icc a₀ T₁ ×ˢ Set.univ) :=
        fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩
      have hshift_cont : Continuous (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2)) :=
        (continuous_const.add continuous_fst).prodMk continuous_snd
      have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc a₀ T₁ ×ˢ Set.univ) :=
        (hu_reg T₁ (ha₀.trans ha₀T₁)).1.mono
          (Set.prod_mono_left fun s hs ↦ ⟨ha₀.trans_le hs.1, hs.2⟩)
      exact ((hg'1.continuous.comp_continuousOn
        (hu_cont.comp hshift_cont.continuousOn hshift_maps)).mul
        (hcont_du.comp hshift_cont.continuousOn hshift_maps)).neg
    have hf_meas : StronglyMeasurable (Function.uncurry f) :=
      stronglyMeasurable_uncurry_ite_Ioo
        (hf₀_cont.mono (Set.prod_mono_left Set.Ioo_subset_Icc_self))
    have hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B₁ * B_du :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ Eventually.of_forall fun y ↦ by
        rw [show f s y = f₀ s y from ite_eq_left_iff.mpr fun h ↦ absurd hs h,
          Real.norm_eq_abs, abs_neg, abs_mul]
        exact mul_le_mul (hg_bd _).2.1
          (hbd_du (a₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y) (abs_nonneg _) hB₁
    set H_f : ℝ≥0 := B₁.toNNReal * H_du + B_du.toNNReal * (B₂.toNNReal * H_u)
    have hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)),
        HolderWith H_f (1 / 2 : ℝ≥0) (f s) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [show f s = f₀ s from funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        have has_mem : a₀ + s ∈ Set.Icc a₀ T₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact holderWith_neg (holderWith_mul_of_bound hB₁ hB_du_nn
          (fun y ↦ (hg_bd _).2.1) (hbd_du (a₀ + s) has_mem)
          (holderWith_comp_lipschitz hB₂ hg'_lip (hH_u (a₀ + s) has_mem))
          (hH_du (a₀ + s) has_mem))
    have hrep : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
        u (a₀ + τ) x = (TauCeti.heatKernel τ ⋆ u a₀) x + TauCeti.heatDuhamelPotential f τ x := by
      intro τ hτ x
      rw [hduhamel τ hτ x, TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hτ.1.le]
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ by rw [ae_iff]; simp] with s hsne hs
      have hs_mem : s ∈ Set.Ioo 0 (T₁ - a₀) := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans hτ.2⟩
      rw [show f s = f₀ s from funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h]
    have hua₀_cont : Continuous (u a₀) :=
      (hu_reg a₀ ha₀).1.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ ⟨⟨ha₀, le_rfl⟩, trivial⟩)
    obtain ⟨B_u, hB_u⟩ := (hu_reg a₀ ha₀).2
    have hua₀_bd : ∀ᵐ y, |u a₀ y| ≤ B_u := Eventually.of_forall fun y ↦ hB_u a₀ ⟨ha₀, le_rfl⟩ y
    obtain ⟨hc2, hdd_split, hcont_dd, hbd_dd⟩ :=
      heat_add_duhamel_contDiff_two_and_dd ha₀a hTT₁ hua₀_cont.aestronglyMeasurable hua₀_bd
        hf_meas hf_bd hf_hol hrep
    have hhol_dd := heat_add_duhamel_holderWith_half_dd ha₀a hTT₁ hua₀_bd hf_meas hf_bd hf_hol
      hdd_split
    refine ⟨hc2, hcont_dd, hbd_dd, hhol_dd, fun t ht x ↦ ?_⟩
    have ht_open : t ∈ Set.Ioo a₀ T₁ := ⟨ha₀a.trans_le ht.1, ht.2.trans_lt hTT₁⟩
    have hτ : t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := ⟨sub_pos.mpr ht_open.1, sub_lt_sub_right ht_open.2 a₀⟩
    have hfx : ContinuousAt (fun σ ↦ f σ x) (t - a₀) := by
      have hcont0 : ContinuousAt (fun σ ↦ f₀ σ x) (t - a₀) :=
        (hf₀_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun σ hσ ↦ ⟨hσ, trivial⟩)).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
      exact hcont0.congr (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2) fun σ hσ ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd hσ h).symm)
    have hd := heat_add_duhamel_hasDerivAt hua₀_bd hf_meas hf_bd hf_hol hrep ht_open hfx
      (hdd_split t ht x)
    have hfval : f (t - a₀) x = -deriv (fun y ↦ g (u t y)) x := by
      rw [show f (t - a₀) x = f₀ (t - a₀) x from ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
      simp only [f₀, add_sub_cancel]
      congr 1
      exact (deriv_comp x (hg1.differentiable one_ne_zero _)
        ((hc2 t ht).differentiable (by norm_num) x)).symm
    rwa [hfval, ← sub_eq_add_neg] at hd
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (hstrip (t / 2) (t + 1) (by positivity) (by linarith)).1 t ⟨by linarith, by linarith⟩
  · intro a T ha haT
    obtain ⟨_, hcont, hbd, hhol, _⟩ := hstrip a T ha haT
    exact ⟨hcont, hbd, hhol⟩
  · intro t ht x
    exact (hstrip (t / 2) (t + 1) (by positivity) (by linarith)).2.2.2.2 t
      ⟨by linarith, by linarith⟩ x

/-- `C^1` spatial regularity, joint continuity, uniform bound, `1/2`-Hölder regularity of `∂_x u`,
and the non-singular Duhamel representation up to `t = 0` for `C^2_b` initial data `u₀`. -/
theorem isMildViscousSol_deriv_continuousOn_Icc_of_smooth {g u₀ : ℝ → ℝ}
    {B₀ B₁ M₀ M₁ M₂ : ℝ} (hg : ContDiff ℝ 1 g) (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁)
    (hu₀ : ContDiff ℝ 2 u₀)
    (hu₀_bd : ∀ x, |u₀ x| ≤ M₀ ∧ |deriv u₀ x| ≤ M₁ ∧ |deriv (deriv u₀) x| ≤ M₂)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (u t)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (u t) x| ≤ B) ∧
    (∃ H : ℝ≥0, ∀ t ∈ Set.Icc 0 T, HolderWith H (1 / 2 : ℝ≥0) (deriv (u t))) ∧
    (∀ τ ∈ Set.Ioo 0 T, ∀ x : ℝ,
      u τ x = (TauCeti.heatKernel τ ⋆ u₀) x +
        TauCeti.heatDuhamelPotential (fun s y ↦ -(deriv g (u s y) * deriv (u s) y)) τ x) := by
  obtain ⟨hu_zero, hu_reg, hu_mild⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_bd 0).1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hu₀_bd 0).2.1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hu₀_bd 0).2.2
  have hu₀_c1 : ContDiff ℝ 1 u₀ := hu₀.of_le (by norm_num)
  have hdu₀_c1 : ContDiff ℝ 1 (deriv u₀) :=
    (hu₀.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have hu₀_hol : HolderWith (√(2 * M₀ * M₁)).toNNReal (1 / 2 : ℝ≥0) u₀ :=
    holderWith_half_of_contDiff_one hM₀ hM₁ hu₀_c1 (fun x ↦ (hu₀_bd x).1) (fun x ↦ (hu₀_bd x).2.1)
  have hdu₀_hol : HolderWith (√(2 * M₁ * M₂)).toNNReal (1 / 2 : ℝ≥0) (deriv u₀) :=
    holderWith_half_of_contDiff_one hM₁ hM₂ hdu₀_c1
      (fun x ↦ (hu₀_bd x).2.1) (fun x ↦ (hu₀_bd x).2.2)
  set F : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 T then g (u s y) else 0
  have hF_meas : StronglyMeasurable (Function.uncurry F) :=
    stronglyMeasurable_uncurry_ite_Ioo
      (hg.continuous.comp_continuousOn ((hu_reg T hT).1.mono
        (Set.prod_mono_left Set.Ioo_subset_Ioc_self)))
  have hF_bd : ∀ s ∈ Set.Ioo 0 T, ∀ y, |F s y| ≤ B₀ := fun s hs y ↦ by
    dsimp only [F]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]; exact (hg_bd _).1
  obtain ⟨H_du0, hH_du0⟩ := holderWith_half_duhamel_heatDerivConv hT hF_meas hF_bd
  have hu_eq : ∀ t ∈ Set.Icc 0 T, u t = fun x ↦ TauCeti.heatCauchyPotential u₀ t x -
      ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (F s) x := fun t ht ↦ funext fun x ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hu_zero, TauCeti.heatCauchyPotential_zero]
    · rw [TauCeti.heatCauchyPotential_eq_convolution u₀ ht_pos x, hu_mild t ht_pos x]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le ht_pos.le]
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ t by rw [ae_iff]; simp] with s hsne hs
      have hs_mem : s ∈ Set.Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans_le ht.2⟩
      have hFs : F s = fun y ↦ g (u s y) :=
        funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h
      rw [hFs]
  have hu_hol : ∀ t ∈ Set.Icc 0 T,
      HolderWith ((√(2 * M₀ * M₁)).toNNReal + H_du0) (1 / 2 : ℝ≥0) (u t) := fun t ht ↦ by
    rw [hu_eq t ht]; exact holderWith_sub (hu₀_hol.heatCauchyPotential hu₀.continuous t)
      (hH_du0 t ht)
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ B₁ * |x - y| := fun x y ↦ by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hg.differentiable one_ne_zero z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using (hg_bd z).2) (Set.mem_univ y)
        (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  have hF_hol : ∀ s ∈ Set.Ioo 0 T,
      HolderWith (B₁.toNNReal * ((√(2 * M₀ * M₁)).toNNReal + H_du0)) (1 / 2 : ℝ≥0) (F s) :=
    fun s hs ↦ by
      rw [show F s = fun y ↦ g (u s y) from funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      exact holderWith_comp_lipschitz hB₁ hg_lip (hu_hol s ⟨hs.1.le, hs.2.le⟩)
  obtain ⟨hD_c1, _, ⟨B_D, hD_bd⟩, hD_cont⟩ :=
    contDiff_one_duhamel_heatDerivConv_of_holderWith hT hF_meas hF_bd hF_hol
  obtain ⟨H_D, hH_D⟩ := holderWith_half_deriv_duhamel_heatDerivConv hF_meas hF_bd hF_hol
  have hcp_c1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (TauCeti.heatCauchyPotential u₀ t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [TauCeti.heatCauchyPotential_zero]; exact hu₀_c1
    · rw [TauCeti.heatCauchyPotential_eq_convolution_fun u₀ ht_pos]
      exact (TauCeti.contDiff_heatKernel_convolution ht_pos
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact (hu₀_bd y).1)).of_le
        (by norm_num)
  have hu_c1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (u t) := fun t ht ↦ by
    rw [hu_eq t ht]; exact (hcp_c1 t ht).sub (hD_c1 t ht)
  have hderiv_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (u t) x = TauCeti.heatCauchyPotential (deriv u₀) t x -
        deriv (fun y ↦ ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (F s) y) x := fun t ht x ↦ by
    rw [hu_eq t ht, ← deriv_heatCauchyPotential_eq hu₀_c1 (fun y ↦ (hu₀_bd y).2.1) t x]
    exact deriv_sub ((hcp_c1 t ht).differentiable one_ne_zero x)
      ((hD_c1 t ht).differentiable one_ne_zero x)
  have hdu₀_norm : ∀ y, ‖deriv u₀ y‖ ≤ M₁ := fun y ↦ by rw [Real.norm_eq_abs]; exact (hu₀_bd y).2.1
  have hcont_du : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((TauCeti.continuous_heatCauchyPotential hdu₀_c1.continuous hdu₀_norm).continuousOn.sub
      hD_cont).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hderiv_eq t ht x
  have hbd_du : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (u t) x| ≤ M₁ + B_D := fun t ht x ↦ by
    rw [hderiv_eq t ht x]
    have h1 : |TauCeti.heatCauchyPotential (deriv u₀) t x| ≤ M₁ := by
      rw [← Real.norm_eq_abs]; exact TauCeti.norm_heatCauchyPotential_le hdu₀_norm t x
    exact (abs_sub _ _).trans (add_le_add h1 (hD_bd t ht x))
  have hhol_du : ∃ H : ℝ≥0, ∀ t ∈ Set.Icc 0 T, HolderWith H (1 / 2 : ℝ≥0) (deriv (u t)) := by
    refine ⟨(√(2 * M₁ * M₂)).toNNReal + H_D, fun t ht ↦ ?_⟩
    rw [show deriv (u t) = fun x ↦ TauCeti.heatCauchyPotential (deriv u₀) t x -
        deriv (fun y ↦ ∫ s in (0 : ℝ)..t, heatDerivConv (t - s) (F s) y) x from
      funext (hderiv_eq t ht)]
    exact holderWith_sub (hdu₀_hol.heatCauchyPotential hdu₀_c1.continuous t) (hH_D t ht)
  refine ⟨hu_c1, hcont_du, ⟨M₁ + B_D, hbd_du⟩, hhol_du, fun τ hτ x ↦ ?_⟩
  rw [hu_mild τ hτ.1 x, sub_eq_add_neg, neg_integral_heatDerivConv_eq_heatDuhamelPotential hτ.1 hg
    hg_bd (fun s hs ↦ hu_c1 s ⟨hs.1.le, hs.2.le.trans hτ.2.le⟩)
    (fun s hs y ↦ hbd_du s ⟨hs.1.le, hs.2.le.trans hτ.2.le⟩ y) x]

end PaperLib.ConservationLaw

end
