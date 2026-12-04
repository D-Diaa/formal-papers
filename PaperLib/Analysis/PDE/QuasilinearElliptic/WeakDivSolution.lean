/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.QuasilinearElliptic.CaratheodoryOperator
public import PaperLib.Analysis.PDE.QuasilinearElliptic.LocalSobolev
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Weak Divergence Sub- and Supersolutions for Quasilinear `p`-Elliptic Inequalities

This module formalizes weak divergence-form subsolutions (`div A(x, ∇v) ≥ a(x)`) and
supersolutions (`-div A(x, ∇u) ≥ a(x)`) in `W^{1,p}_{\mathrm{loc}}(Ω)` for Carathéodory
`p`-elliptic vector fields `A : ℝⁿ × ℝⁿ → ℝⁿ` (`1 < p`), together with structural closure
properties, `C¹_c(Ω)` test-function approximation, bounded `W^{1,p}_0`-composition testing
(`η * (G ∘ u)`), and concrete non-constant `p`-Laplace witnesses.

## Main declarations

* `PDE.IsWeakDivSubsol`, `PDE.IsWeakDivSupersol`: weak divergence sub- and supersolution
  predicates in `W^{1,p}_{\mathrm{loc}}(Ω)`.
* `PDE.isWeakDivSubsol_iff_neg_supersol`, `PDE.isWeakDivSupersol_iff_neg_subsol`: duality
  between subsolutions and supersolutions via sign reflection.
* `PDE.IsWeakDivSupersol.mono`, `.mono_source`, `.congr_ae`, `.add_const`, `.const_sub`,
  and `PDE.IsWeakDivSubsol.mono`, `.mono_source`, `.congr_ae`, `.add_const`, `.const_sub`:
  domain restriction, source monotonicity, a.e. invariance, and constant shifts.
* `PDE.IsWeakDivSupersol.test_contDiff_nonneg`, `PDE.IsWeakDivSubsol.test_contDiff_nonneg`:
  extending nonnegative testing from `C_c^∞(Ω)` to `C_c¹(Ω)`.
* `PDE.IsWeakDivSupersol.test_mul_comp`, `PDE.IsWeakDivSubsol.test_mul_comp`: testing with
  nonnegative bounded compositions `η * (G ∘ u)` (`G ∈ C¹`, `|G| ≤ M₀`, `|G'| ≤ M₁`).
* `PDE.isWeakDivSupersol_const`, `PDE.isWeakDivSupersol_pLaplace_radial`: canonical constant
  and non-constant `p`-Laplace supersolution witnesses.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise
  Topology

namespace PDE

section WeakDivDefs

/-- Weak divergence subsolution `div A(x, ∇v) ≥ a(x)` on an open domain `Ω ⊆ ℝⁿ`: `A` is
Carathéodory `p`-elliptic, `(v, gradV) ∈ W^{1,p}_{\mathrm{loc}}(Ω)`, `a ∈ L¹_{\mathrm{loc}}(Ω)`,
and `-∫_Ω ⟪A(x, gradV(x)), ∇φ(x)⟫ dx ≥ ∫_Ω a(x) φ(x) dx` for all `0 ≤ φ ∈ C_c^∞(Ω)`. -/
structure IsWeakDivSubsol {n : ℕ} (p C₁ C₂ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- The vector field `A` is Carathéodory `p`-elliptic. -/
  elliptic : IsCaratheodoryPElliptic p C₁ C₂ A
  /-- The function and its weak gradient belong to `W^{1,p}_{\mathrm{loc}}(Ω)`. -/
  w1pLoc : HasWeakW1pLoc p Ω v gradV
  /-- The source term is locally integrable on `Ω`. -/
  source_locInt : LocallyIntegrableOn a (Ω : Set (EuclideanSpace ℝ (Fin n))) volume
  /-- Distributional subsolution inequality against nonnegative smooth test functions. -/
  weak_ineq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) → (∀ x, 0 ≤ φ x) →
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume) ≤
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradV x), ∇ φ x⟫_ℝ ∂volume)

/-- Weak divergence supersolution `-div A(x, ∇u) ≥ a(x)` on an open domain `Ω ⊆ ℝⁿ`: `A` is
Carathéodory `p`-elliptic, `(u, gradU) ∈ W^{1,p}_{\mathrm{loc}}(Ω)`, `a ∈ L¹_{\mathrm{loc}}(Ω)`,
and `∫_Ω ⟪A(x, gradU(x)), ∇φ(x)⟫ dx ≥ ∫_Ω a(x) φ(x) dx` for all `0 ≤ φ ∈ C_c^∞(Ω)`. -/
structure IsWeakDivSupersol {n : ℕ} (p C₁ C₂ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- The vector field `A` is Carathéodory `p`-elliptic. -/
  elliptic : IsCaratheodoryPElliptic p C₁ C₂ A
  /-- The function and its weak gradient belong to `W^{1,p}_{\mathrm{loc}}(Ω)`. -/
  w1pLoc : HasWeakW1pLoc p Ω u gradU
  /-- The source term is locally integrable on `Ω`. -/
  source_locInt : LocallyIntegrableOn a (Ω : Set (EuclideanSpace ℝ (Fin n))) volume
  /-- Distributional supersolution inequality against nonnegative smooth test functions. -/
  weak_ineq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) → (∀ x, 0 ≤ φ x) →
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradU x), ∇ φ x⟫_ℝ ∂volume

variable {n : ℕ} {p C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradU gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a b : EuclideanSpace ℝ (Fin n) → ℝ}

/-- On the empty domain `⊥`, `IsWeakDivSubsol` reduces to `IsCaratheodoryPElliptic`. -/
@[simp]
theorem isWeakDivSubsol_bot_iff :
    IsWeakDivSubsol p C₁ C₂ A ⊥ v gradV a ↔ IsCaratheodoryPElliptic p C₁ C₂ A := by
  refine ⟨fun h ↦ h.elliptic, fun hA ↦ ?_⟩
  refine ⟨hA, hasWeakW1pLoc_bot p v gradV,
    (continuousOn_empty _).locallyIntegrableOn MeasurableSet.empty, ?_⟩
  intro φ _ _ hsub _
  have hφ : φ = 0 := funext fun x ↦
    image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa using hsub hx
  simp [hφ]

/-- On the empty domain `⊥`, `IsWeakDivSupersol` reduces to `IsCaratheodoryPElliptic`. -/
@[simp]
theorem isWeakDivSupersol_bot_iff :
    IsWeakDivSupersol p C₁ C₂ A ⊥ u gradU a ↔ IsCaratheodoryPElliptic p C₁ C₂ A := by
  refine ⟨fun h ↦ h.elliptic, fun hA ↦ ?_⟩
  refine ⟨hA, hasWeakW1pLoc_bot p u gradU,
    (continuousOn_empty _).locallyIntegrableOn MeasurableSet.empty, ?_⟩
  intro φ _ _ hsub _
  have hφ : φ = 0 := funext fun x ↦
    image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa using hsub hx
  simp [hφ]

/-- Duality between subsolutions and supersolutions via `(Ã(x, ξ), -v) := (-A(x, -ξ), -v)`. -/
theorem isWeakDivSubsol_iff_neg_supersol :
    IsWeakDivSubsol p C₁ C₂ A Ω v gradV a ↔
      IsWeakDivSupersol p C₁ C₂ (fun x ξ ↦ -A x (-ξ)) Ω (-v) (-gradV) a := by
  constructor
  · intro hv
    refine ⟨hv.elliptic.neg, hv.w1pLoc.neg, hv.source_locInt, ?_⟩
    intro φ hφ hφc hφΩ hφ0
    have h := hv.weak_ineq φ hφ hφc hφΩ hφ0
    simpa [inner_neg_left, integral_neg] using h
  · intro hv
    have hA : IsCaratheodoryPElliptic p C₁ C₂ A := by
      simpa using hv.elliptic.neg
    have hw : HasWeakW1pLoc p Ω v gradV := by
      simpa using hv.w1pLoc.neg
    refine ⟨hA, hw, hv.source_locInt, ?_⟩
    intro φ hφ hφc hφΩ hφ0
    have h := hv.weak_ineq φ hφ hφc hφΩ hφ0
    simpa [inner_neg_left, integral_neg] using h

/-- Duality between supersolutions and subsolutions via `(Ã(x, ξ), -u) := (-A(x, -ξ), -u)`. -/
theorem isWeakDivSupersol_iff_neg_subsol :
    IsWeakDivSupersol p C₁ C₂ A Ω u gradU a ↔
      IsWeakDivSubsol p C₁ C₂ (fun x ξ ↦ -A x (-ξ)) Ω (-u) (-gradU) a := by
  constructor
  · intro hu
    refine ⟨hu.elliptic.neg, hu.w1pLoc.neg, hu.source_locInt, ?_⟩
    intro φ hφ hφc hφΩ hφ0
    have h := hu.weak_ineq φ hφ hφc hφΩ hφ0
    simpa [inner_neg_left, integral_neg] using h
  · intro hu
    have hA : IsCaratheodoryPElliptic p C₁ C₂ A := by
      simpa using hu.elliptic.neg
    have hw : HasWeakW1pLoc p Ω u gradU := by
      simpa using hu.w1pLoc.neg
    refine ⟨hA, hw, hu.source_locInt, ?_⟩
    intro φ hφ hφc hφΩ hφ0
    have h := hu.weak_ineq φ hφ hφc hφΩ hφ0
    simpa [inner_neg_left, integral_neg] using h

end WeakDivDefs

section IntegrabilityHelpers

variable {n : ℕ} {p C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradU gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a b : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma setIntegral_eq_setIntegral_of_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∀ x, x ∉ S₁ → f x = 0) :
    ∫ x in S₂, f x ∂volume = ∫ x in S₁, f x ∂volume := by
  rw [← integral_indicator hS₂, ← integral_indicator hS₁]
  congr 1
  ext x
  by_cases hx₁ : x ∈ S₁
  · simp [indicator_of_mem hx₁, indicator_of_mem (hsub hx₁)]
  · simp [indicator_of_notMem hx₁, hf x hx₁]

private lemma integrableOn_iff_of_subset {F : Type*} [NormedAddCommGroup F]
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : ∀ x, x ∉ S₁ → f x = 0) :
    IntegrableOn f S₂ volume ↔ IntegrableOn f S₁ volume := by
  rw [← integrable_indicator_iff hS₂, ← integrable_indicator_iff hS₁]
  have heq : S₂.indicator f = S₁.indicator f := by
    ext x
    by_cases hx₁ : x ∈ S₁
    · simp [indicator_of_mem hx₁, indicator_of_mem (hsub hx₁)]
    · simp [indicator_of_notMem hx₁, hf x hx₁]
  rw [heq]

/-- For `a ∈ L¹_{\mathrm{loc}}(Ω)` and a compactly supported continuous `φ` with `tsupport φ ⊆ Ω`,
the product `x ↦ a x * φ x` is integrable on `Ω` and its integral reduces to any measurable
superset `S ⊇ tsupport φ` contained in `Ω`. -/
theorem integrableOn_source_mul_of_hasCompactSupport
    (ha : LocallyIntegrableOn a (Ω : Set (EuclideanSpace ℝ (Fin n))) volume)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ a x * φ x) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  let K := tsupport φ
  have hK_meas : MeasurableSet K := hφ_cpt.isCompact.measurableSet
  have haK : IntegrableOn a K volume := ha.integrableOn_compact_subset hφΩ hφ_cpt.isCompact
  obtain ⟨M, hM⟩ := hφ_cont.norm.bddAbove_range_of_hasCompactSupport hφ_cpt.norm
  have hK_int : IntegrableOn (fun x ↦ a x * φ x) K volume := by
    refine ((haK.norm.const_mul M).mono' ?_ (ae_of_all _ fun x ↦ ?_))
    · exact haK.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, mul_comm M, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM ⟨x, rfl⟩)
        (abs_nonneg _)
  exact (integrableOn_iff_of_subset hK_meas Ω.isOpen.measurableSet hφΩ fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]).2 hK_int

/-- For a Carathéodory `p`-elliptic `A`, `(u, gradU) ∈ W^{1,p}_{\mathrm{loc}}(Ω)`, and
`ψ ∈ C_c¹(Ω)`, the pairing `x ↦ ⟪A x (gradU x), ∇ ψ x⟫_ℝ` is integrable on `Ω`. -/
theorem integrableOn_inner_grad_of_hasCompactSupport
    (hA : IsCaratheodoryPElliptic p C₁ C₂ A) (hu : HasWeakW1pLoc p Ω u gradU)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ ⟪A x (gradU x), ∇ ψ x⟫_ℝ)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume := by
  let K := tsupport ψ
  have hK_meas : MeasurableSet K := hψ_cpt.isCompact.measurableSet
  have hgK : MemLp gradU (ENNReal.ofReal p) (volume.restrict K) :=
    (hu.memLp_of_isCompact hψ_cpt.isCompact hψΩ).2
  have hgrad_cont : Continuous (∇ ψ) := hψ.continuous_gradient one_ne_zero
  have hgradK : MemLp (∇ ψ) (ENNReal.ofReal p) (volume.restrict K) :=
    hgrad_cont.continuousOn.memLp_restrict_of_subset_isCompact hψ_cpt.isCompact hK_meas
      Subset.rfl _
  have hK_int : IntegrableOn (fun x ↦ ⟪A x (gradU x), ∇ ψ x⟫_ℝ) K volume :=
    hA.integrableOn_inner hgK hgradK
  exact (integrableOn_iff_of_subset hK_meas Ω.isOpen.measurableSet hψΩ fun x hx ↦ by
    simp [gradient_of_notMem_tsupport hx]).2 hK_int

end IntegrabilityHelpers

section Structural

variable {n : ℕ} {p C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradU gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a b : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Restricting a weak supersolution to a smaller open domain `Ω' ≤ Ω`. -/
theorem IsWeakDivSupersol.mono (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    {Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω' ≤ Ω) :
    IsWeakDivSupersol p C₁ C₂ A Ω' u gradU a := by
  refine ⟨hu.elliptic, hu.w1pLoc.mono hΩ, hu.source_locInt.mono_set hΩ, ?_⟩
  intro φ hφ hφc hφΩ' hφ0
  have hφΩ : tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hφΩ'.trans hΩ
  have hL : ∫ x in (Ω' : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume := by
    rw [setIntegral_eq_setIntegral_of_subset hφc.isCompact.measurableSet
      Ω'.isOpen.measurableSet hφΩ' fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]]
    exact (setIntegral_eq_setIntegral_of_subset hφc.isCompact.measurableSet
      Ω.isOpen.measurableSet hφΩ fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]).symm
  have hR : ∫ x in (Ω' : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradU x), ∇ φ x⟫_ℝ ∂volume =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradU x), ∇ φ x⟫_ℝ ∂volume := by
    rw [setIntegral_eq_setIntegral_of_subset hφc.isCompact.measurableSet
      Ω'.isOpen.measurableSet hφΩ' fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]]
    exact (setIntegral_eq_setIntegral_of_subset hφc.isCompact.measurableSet
      Ω.isOpen.measurableSet hφΩ fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]).symm
  rw [hL, hR]
  exact hu.weak_ineq φ hφ hφc hφΩ hφ0

/-- Restricting a weak subsolution to a smaller open domain `Ω' ≤ Ω`. -/
theorem IsWeakDivSubsol.mono (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a)
    {Ω' : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : Ω' ≤ Ω) :
    IsWeakDivSubsol p C₁ C₂ A Ω' v gradV a :=
  isWeakDivSubsol_iff_neg_supersol.2 ((isWeakDivSubsol_iff_neg_supersol.1 hv).mono hΩ)

/-- Decreasing the right-hand source term preserves weak divergence supersolutions. -/
theorem IsWeakDivSupersol.mono_source (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    (hb_loc : LocallyIntegrableOn b (Ω : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hba : b ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a) :
    IsWeakDivSupersol p C₁ C₂ A Ω u gradU b := by
  refine ⟨hu.elliptic, hu.w1pLoc, hb_loc, fun φ hφ hφc hφΩ hφ0 ↦ ?_⟩
  have hint_b := integrableOn_source_mul_of_hasCompactSupport hb_loc hφ.continuous hφc hφΩ
  have hint_a := integrableOn_source_mul_of_hasCompactSupport hu.source_locInt hφ.continuous hφc hφΩ
  have hle : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), b x * φ x ∂volume) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume :=
    integral_mono_ae hint_b hint_a (hba.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (hφ0 x))
  exact hle.trans (hu.weak_ineq φ hφ hφc hφΩ hφ0)

/-- Decreasing the right-hand source term preserves weak divergence subsolutions. -/
theorem IsWeakDivSubsol.mono_source (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a)
    (hb_loc : LocallyIntegrableOn b (Ω : Set (EuclideanSpace ℝ (Fin n))) volume)
    (hba : b ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a) :
    IsWeakDivSubsol p C₁ C₂ A Ω v gradV b :=
  isWeakDivSubsol_iff_neg_supersol.2
    ((isWeakDivSubsol_iff_neg_supersol.1 hv).mono_source hb_loc hba)

/-- Almost-everywhere congruence on `Ω` preserves weak divergence supersolutions. -/
theorem IsWeakDivSupersol.congr_ae (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradU' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_eq : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u')
    (hg_eq : gradU =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gradU')
    (ha_eq : a =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a') :
    IsWeakDivSupersol p C₁ C₂ A Ω u' gradU' a' := by
  refine ⟨hu.elliptic, hu.w1pLoc.congr_ae hu_eq hg_eq, ?_, ?_⟩
  · refine (MeasureTheory.locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK_cpt ↦ ?_
    exact (hu.source_locInt.integrableOn_compact_subset hKΩ hK_cpt).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset hKΩ ha_eq)
  · intro φ hφ hφc hφΩ hφ0
    have hL : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a' x * φ x ∂volume) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * φ x ∂volume :=
      setIntegral_congr_ae Ω.isOpen.measurableSet
        (((ae_restrict_iff' Ω.isOpen.measurableSet).1 ha_eq.symm).mono fun x hx hxΩ ↦ by
          simp only [hx hxΩ])
    have hR : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradU' x), ∇ φ x⟫_ℝ ∂volume) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradU x), ∇ φ x⟫_ℝ ∂volume :=
      setIntegral_congr_ae Ω.isOpen.measurableSet
        (((ae_restrict_iff' Ω.isOpen.measurableSet).1 hg_eq.symm).mono fun x hx hxΩ ↦ by
          simp only [hx hxΩ])
    rw [hL, hR]
    exact hu.weak_ineq φ hφ hφc hφΩ hφ0

/-- Almost-everywhere congruence on `Ω` preserves weak divergence subsolutions. -/
theorem IsWeakDivSubsol.congr_ae (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a)
    {v' : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradV' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_eq : v =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v')
    (hg_eq : gradV =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] gradV')
    (ha_eq : a =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] a') :
    IsWeakDivSubsol p C₁ C₂ A Ω v' gradV' a' :=
  isWeakDivSubsol_iff_neg_supersol.2
    ((isWeakDivSubsol_iff_neg_supersol.1 hv).congr_ae hv_eq.neg hg_eq.neg ha_eq)

/-- Adding a constant preserves weak divergence supersolutions. -/
theorem IsWeakDivSupersol.add_const (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a) (c : ℝ) :
    IsWeakDivSupersol p C₁ C₂ A Ω (fun x ↦ u x + c) gradU a :=
  ⟨hu.elliptic, hu.w1pLoc.add_const c, hu.source_locInt, hu.weak_ineq⟩

/-- Adding a constant preserves weak divergence subsolutions. -/
theorem IsWeakDivSubsol.add_const (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a) (c : ℝ) :
    IsWeakDivSubsol p C₁ C₂ A Ω (fun x ↦ v x + c) gradV a :=
  ⟨hv.elliptic, hv.w1pLoc.add_const c, hv.source_locInt, hv.weak_ineq⟩

/-- Subtracting a supersolution `u` from a constant `c` produces a weak subsolution `c - u` for the
reflected operator `(x, ξ) ↦ -A x (-ξ)`. -/
theorem IsWeakDivSupersol.const_sub (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a) (c : ℝ) :
    IsWeakDivSubsol p C₁ C₂ (fun x ξ ↦ -A x (-ξ)) Ω (fun x ↦ c - u x) (-gradU) a :=
  (isWeakDivSupersol_iff_neg_subsol.1 hu).add_const c |>.congr_ae
    (ae_of_all _ fun x ↦ by simp [sub_eq_neg_add]) (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun _ ↦ rfl)

/-- Subtracting a subsolution `v` from a constant `c` produces a weak supersolution `c - v` for the
reflected operator `(x, ξ) ↦ -A x (-ξ)`. -/
theorem IsWeakDivSubsol.const_sub (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a) (c : ℝ) :
    IsWeakDivSupersol p C₁ C₂ (fun x ξ ↦ -A x (-ξ)) Ω (fun x ↦ c - v x) (-gradV) a :=
  (isWeakDivSubsol_iff_neg_supersol.1 hv).add_const c |>.congr_ae
    (ae_of_all _ fun x ↦ by simp [sub_eq_neg_add]) (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun _ ↦ rfl)

end Structural

section TestApproximation

variable {n : ℕ} {p C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradU gradV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {a : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma norm_gradient_sub_le_norm_iteratedFDeriv_one_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f g : E → ℝ) (x : E) :
    ‖∇ f x - ∇ g x‖ ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  calc ‖(fderiv ℝ f x - fderiv ℝ g x) v‖
      = ‖(iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x) (fun _ : Fin 1 ↦ v)‖ := by
        simp [iteratedFDeriv_one_apply]
    _ ≤ ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ * ∏ _i : Fin 1, ‖v‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ * ‖v‖ := by
        simp

/-- Weak divergence supersolutions extend by density to arbitrary nonnegative `C_c¹(Ω)` test
functions. -/
theorem IsWeakDivSupersol.test_contDiff_nonneg
    (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hη0 : ∀ x, 0 ≤ η x) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * η x ∂volume) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := tsupport η
  obtain ⟨δ, hδ, hδΩ⟩ := hηc.isCompact.exists_cthickening_subset_open Ω.isOpen hηΩ
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  let L : Set E := Metric.closedBall (0 : E) δ + K
  have hL_cpt : IsCompact L := (isCompact_closedBall _ _).add hηc.isCompact
  have hL_meas : MeasurableSet L := hL_cpt.measurableSet
  have hLΩ : L ⊆ (Ω : Set E) := by
    simpa only [L, K, hηc.isCompact.closedBall_add hδ.le, zero_vadd] using hδΩ
  have hKL : K ⊆ L := by
    intro x hx
    exact ⟨0, Metric.mem_closedBall_self hδ.le, x, hx, zero_add x⟩
  let Φ : ℕ → E → ℝ := fun j ↦ (ρ j).normed volume ⋆[lsmul ℝ ℝ, volume] η
  have hΦ_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Φ j) := fun j ↦
    (ρ j).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ j).contDiff_normed hη.continuous.locallyIntegrable
  have hΦ_cpt : ∀ j, HasCompactSupport (Φ j) := fun j ↦
    (ρ j).hasCompactSupport_normed.convolution _ hηc
  have hΦ_tsuppL : ∀ j, tsupport (Φ j) ⊆ L := fun j ↦ by
    have hρδ : (ρ j).rOut ≤ δ := by
      simpa only [ρ, ContDiffBump.rOut_shrinking] using
        div_le_self hδ.le (by norm_num : (1 : ℝ) ≤ (j : ℝ) + 1)
    exact (ρ j).tsupport_normed_convolution_subset.trans
      (add_subset_add (Metric.closedBall_subset_closedBall hρδ) Subset.rfl)
  have hΦ_tsuppΩ : ∀ j, tsupport (Φ j) ⊆ (Ω : Set E) := fun j ↦ (hΦ_tsuppL j).trans hLΩ
  have hΦ_nn : ∀ j x, 0 ≤ Φ j x := fun j x ↦ by
    change 0 ≤ ∫ y, (ρ j).normed volume y * η (x - y) ∂volume
    exact integral_nonneg fun y ↦ mul_nonneg ((ρ j).nonneg_normed y) (hη0 _)
  have hΦ_ineq : ∀ j,
      (∫ x in L, a x * Φ j x ∂volume) ≤
        ∫ x in L, ⟪A x (gradU x), ∇ (Φ j) x⟫_ℝ ∂volume := fun j ↦ by
    have hL1 := setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ
      (f := fun x ↦ a x * Φ j x) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hΦ_tsuppL j h))]
    have hR1 := setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ
      (f := fun x ↦ ⟪A x (gradU x), ∇ (Φ j) x⟫_ℝ) fun x hx ↦ by
        simp [gradient_of_notMem_tsupport (fun h ↦ hx (hΦ_tsuppL j h))]
    rw [← hL1, ← hR1]
    exact hu.weak_ineq (Φ j) (hΦ_smooth j) (hΦ_cpt j) (hΦ_tsuppΩ j) (hΦ_nn j)
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hηc.norm
  have hΦ_bdd : ∀ j x, ‖Φ j x‖ ≤ Mη := fun j x ↦
    (ρ j).norm_normed_convolution_le (fun y ↦ hMη ⟨y, rfl⟩) x
  have hΦ_unif : TendstoUniformly Φ η atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking hδ)
      (hηc.uniformContinuous_of_continuous hη.continuous)
  have hΦ_unif1 : TendstoUniformly (fun j ↦ iteratedFDeriv ℝ 1 (Φ j))
      (iteratedFDeriv ℝ 1 η) atTop :=
    hηc.tendstoUniformly_iteratedFDeriv_normed_convolution (μ := volume) hη
      (ContDiffBump.tendsto_rOut_shrinking hδ) (k := 1) le_rfl
  have hΦ_grad_unif : TendstoUniformly (fun j ↦ ∇ (Φ j)) (∇ η) atTop := by
    rw [Metric.tendstoUniformly_iff] at hΦ_unif1 ⊢
    intro ε hε
    filter_upwards [hΦ_unif1 ε hε] with j hj x
    have hjx := hj x
    rw [dist_eq_norm] at hjx ⊢
    exact (norm_gradient_sub_le_norm_iteratedFDeriv_one_sub η (Φ j) x).trans_lt hjx
  have haL : IntegrableOn a L volume := hu.source_locInt.integrableOn_compact_subset hLΩ hL_cpt
  have htend_L : Tendsto (fun j ↦ ∫ x in L, a x * Φ j x ∂volume) atTop
      (nhds (∫ x in L, a x * η x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Mη * ‖a x‖) ?_
      (haL.norm.const_mul Mη) ?_ ?_
    · intro j
      exact haL.aestronglyMeasurable.mul
        ((hΦ_smooth j).continuous.aestronglyMeasurable)
    · intro j
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mη]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hΦ_bdd j x)
        (norm_nonneg (a x))
    · refine ae_of_all _ fun x ↦ ?_
      exact tendsto_const_nhds.mul (hΦ_unif.tendsto_at x)
  have hp_pos : 0 < p := zero_lt_one.trans hu.elliptic.one_lt_p
  have hpE_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hgL : MemLp gradU (ENNReal.ofReal p) (volume.restrict L) :=
    (hu.w1pLoc.memLp_of_isCompact hL_cpt hLΩ).2
  have hgradΦ_mem : ∀ j, MemLp (∇ (Φ j)) (ENNReal.ofReal p) (volume.restrict L) := fun j ↦
    ((hΦ_smooth j).continuous_gradient (by simp)).continuousOn.memLp_restrict_of_subset_isCompact
      hL_cpt hL_meas Subset.rfl _
  have hgradη_mem : MemLp (∇ η) (ENNReal.ofReal p) (volume.restrict L) :=
    (hη.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact
      hL_cpt hL_meas Subset.rfl _
  have htend_eLp : Tendsto
      (fun j ↦ eLpNorm (fun x ↦ ∇ (Φ j) x - ∇ η x) (ENNReal.ofReal p) (volume.restrict L))
      atTop (nhds 0) := by
    rw [Metric.tendstoUniformly_iff] at hΦ_grad_unif
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hL_lt : volume L < ⊤ := hL_cpt.measure_lt_top
    obtain ⟨δ', hδ'_pos, hδ'_mul⟩ : ∃ δ' : ℝ, 0 < δ' ∧
        ENNReal.ofReal δ' * volume L ^ (1 / p) ≤ ε := by
      rcases eq_or_ne (volume L) 0 with hL0 | hL0
      · exact ⟨1, zero_lt_one, by simp [hL0, inv_pos.2 hp_pos]⟩
      · have hvol_pos : 0 < volume L ^ (1 / p) := ENNReal.rpow_pos (pos_iff_ne_zero.2 hL0) hL_lt.ne
        have hvol_top : volume L ^ (1 / p) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp_pos).le hL_lt.ne
        rcases eq_or_ne ε ⊤ with rfl | hε_top
        · exact ⟨1, zero_lt_one, le_top⟩
        · let ε_r : ℝ := (ε / volume L ^ (1 / p)).toReal
          have hpos_r : 0 < ε_r := ENNReal.toReal_pos
            (ENNReal.div_ne_zero.2 ⟨hε.ne', hvol_top⟩)
            (ENNReal.div_lt_top hε_top hvol_pos.ne').ne
          refine ⟨ε_r, hpos_r, ?_⟩
          rw [ENNReal.ofReal_toReal (ENNReal.div_lt_top hε_top hvol_pos.ne').ne,
            ENNReal.div_mul_cancel hvol_pos.ne' hvol_top]
    filter_upwards [hΦ_grad_unif δ' hδ'_pos] with j hj
    have hnorm_le : ∀ x ∈ L, ‖∇ (Φ j) x - ∇ η x‖ ≤ δ' := fun x _ ↦ by
      have h := hj x
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
    have hsm : AEStronglyMeasurable (fun x ↦ ∇ (Φ j) x - ∇ η x) (volume.restrict L) :=
      ((hgradΦ_mem j).sub hgradη_mem).aestronglyMeasurable
    calc eLpNorm (fun x ↦ ∇ (Φ j) x - ∇ η x) (ENNReal.ofReal p) (volume.restrict L)
        ≤ (volume.restrict L) Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ * ENNReal.ofReal δ' :=
          eLpNorm_le_of_ae_bound hsm (ae_restrict_of_forall_mem hL_meas hnorm_le)
      _ = ENNReal.ofReal δ' * volume L ^ (1 / p) := by
          rw [Measure.restrict_apply_univ, mul_comm, ENNReal.toReal_ofReal hp_pos.le, one_div]
      _ ≤ ε := hδ'_mul
  have htend_R := hu.elliptic.tendsto_setIntegral_inner_of_tendsto_eLpNorm hgL
    hgradΦ_mem hgradη_mem htend_eLp
  have hlim : (∫ x in L, a x * η x ∂volume) ≤
      ∫ x in L, ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume :=
    le_of_tendsto_of_tendsto htend_L htend_R (Eventually.of_forall hΦ_ineq)
  have hL_eq : (∫ x in (Ω : Set E), a x * η x ∂volume) = ∫ x in L, a x * η x ∂volume :=
    setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hKL h))]
  have hR_eq : (∫ x in (Ω : Set E), ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume) =
      ∫ x in L, ⟪A x (gradU x), ∇ η x⟫_ℝ ∂volume :=
    setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ fun x hx ↦ by
      simp [gradient_of_notMem_tsupport (fun h ↦ hx (hKL h))]
  rwa [hL_eq, hR_eq]

/-- Weak divergence subsolutions extend by density to arbitrary nonnegative `C_c¹(Ω)` test
functions. -/
theorem IsWeakDivSubsol.test_contDiff_nonneg
    (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hη0 : ∀ x, 0 ≤ η x) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * η x ∂volume) ≤
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪A x (gradV x), ∇ η x⟫_ℝ ∂volume) := by
  have h := (isWeakDivSubsol_iff_neg_supersol.1 hv).test_contDiff_nonneg hη hηc hηΩ hη0
  simpa [inner_neg_left, integral_neg] using h

/-- Weak divergence supersolutions can be tested against nonnegative bounded compositions
`η * (G ∘ u)` (`η ∈ C_c^∞(Ω)`, `η ≥ 0`, `G ∈ C¹`, `|G| ≤ M₀`, `|G'| ≤ M₁`, `0 ≤ᵐ G ∘ u` on `Ω`). -/
theorem IsWeakDivSupersol.test_mul_comp
    (hu : IsWeakDivSupersol p C₁ C₂ A Ω u gradU a)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hη0 : ∀ x, 0 ≤ η x) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {M₀ M₁ : ℝ}
    (hG_bdd : ∀ t, |G t| ≤ M₀) (hG'_bdd : ∀ t, |deriv G t| ≤ M₁)
    (hG_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ G (u x)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * (η x * G (u x)) ∂volume) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪A x (gradU x), (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x⟫_ℝ ∂volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := tsupport η
  obtain ⟨δ₀, hδ₀, hδ₀Ω⟩ := hηc.isCompact.exists_cthickening_subset_open Ω.isOpen hηΩ
  let δ : ℝ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  let W : Opens E := ⟨Metric.thickening δ K, Metric.isOpen_thickening⟩
  have hKW : K ⊆ (W : Set E) := Metric.self_subset_thickening hδ K
  have hW_bdd : Bornology.IsBounded (W : Set E) :=
    (hηc.isCompact.isBounded.cthickening).subset (Metric.thickening_subset_cthickening δ K)
  have hW_cl : closure (W : Set E) ⊆ (Ω : Set E) := by
    have h1 : closure (W : Set E) ⊆ Metric.cthickening δ K :=
      closure_minimal (Metric.thickening_subset_cthickening δ K) Metric.isClosed_cthickening
    have hδ_le : δ ≤ δ₀ := div_le_self hδ₀.le (by norm_num)
    exact h1.trans ((Metric.cthickening_mono hδ_le K).trans hδ₀Ω)
  let L : Set E := Metric.closedBall (0 : E) δ + K
  have hL_cpt : IsCompact L := (isCompact_closedBall _ _).add hηc.isCompact
  have hL_meas : MeasurableSet L := hL_cpt.measurableSet
  have hLΩ : L ⊆ (Ω : Set E) := by
    have hL_ct : L ⊆ Metric.cthickening δ₀ K := by
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hδ_le : δ ≤ δ₀ := div_le_self hδ₀.le (by norm_num)
      refine Metric.mem_cthickening_of_dist_le (x + y) y δ₀ K hy ?_
      rw [dist_eq_norm, add_sub_cancel_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact hx.trans hδ_le
    exact hL_ct.trans hδ₀Ω
  have hKL : K ⊆ L := fun x hx ↦ ⟨0, Metric.mem_closedBall_self hδ.le, x, hx, zero_add x⟩
  have hp1 : 1 ≤ p := hu.elliptic.one_lt_p.le
  have hp_pos : 0 < p := zero_lt_one.trans hu.elliptic.one_lt_p
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpE_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  obtain ⟨u_W, hu_val, hu_grad⟩ := hu.w1pLoc.exists_w1p_of_isBounded hp1 hW_bdd hW_cl
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hG_bdd 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hG'_bdd 0)
  let N : ℝ≥0 := ⟨M₁, hM₁_nn⟩
  have hN : ∀ t, ‖deriv G t‖₊ ≤ N := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact hG'_bdd t
  let η_W : 𝓓(W, ℝ) := ⟨η, hη, hηc, hKW⟩
  let w_W : W1p volume W (ENNReal.ofReal p) := W1p.testFunctionSMulComp hpE_top η_W hG hN u_W
  have hw_zero_K : ∀ᵐ x ∂volume.restrict (W : Set E), x ∉ K → W1p.value w_W x = 0 := by
    filter_upwards [W1p.value_testFunctionSMulComp_ae hpE_top η_W hG hN u_W] with x hx hxK
    rw [hx, TestFunction.coe_mk, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hgrad_zero_K :
      ∀ᵐ x ∂volume.restrict (W : Set E), x ∉ K → innerSL ℝ (W1p.gradient w_W x) = 0 := by
    have hgrad_zero := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed
      hηc.isCompact.isClosed hw_zero_K
    filter_upwards [hgrad_zero] with x hx hxK
    rw [hx hxK, map_zero]
  have hW_meas : MeasurableSet (W : Set E) := W.isOpen.measurableSet
  have hW_null : NullMeasurableSet (W : Set E) volume := hW_meas.nullMeasurableSet
  have hW_top : (W : Set E) ⊆ ((⊤ : Opens E) : Set E) := fun _ _ ↦ trivial
  have hweak_top : HasWeakFDerivOn volume ⊤
      (extendByZeroLpₗᵢ ℝ volume hW_null hW_top (W1p.value w_W) : E → ℝ)
      (fun x ↦ innerSL ℝ (extendByZeroLpₗᵢ ℝ volume hW_null hW_top (W1p.gradient w_W) x)) := by
    refine (((W1p.hasWeakFDerivOn w_W).indicator_of_isCompact hηc.isCompact hKW hw_zero_K
      hgrad_zero_K).congr_ae
      (coeFn_extendByZeroLpₗᵢ ℝ hW_null hW_top (W1p.value w_W)).symm).congr_ae_deriv ?_
    filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ hW_null hW_top (W1p.gradient w_W)] with x hx
    rw [hx]
    by_cases hxW : x ∈ (W : Set E) <;> simp [hxW]
  let w_top : W1p volume (⊤ : Opens E) (ENNReal.ofReal p) :=
    W1p.mk (extendByZeroLpₗᵢ ℝ volume hW_null hW_top (W1p.value w_W))
      (extendByZeroLpₗᵢ ℝ volume hW_null hW_top (W1p.gradient w_W)) hweak_top
  let f : E → ℝ := fun x ↦ η x * G (u x)
  let g : E → E := fun x ↦ (η x * deriv G (u x)) • gradU x + G (u x) • ∇ η x
  have hμ_eq : volume.restrict ((⊤ : Opens E) : Set E) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hf_ae : (W1p.value w_top : E → ℝ) =ᵐ[volume] f := by
    have h1 := (coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) hW_null hW_top (W1p.value w_W)).filter_mono
      (le_of_eq (congrArg ae hμ_eq).symm)
    have h2 : (W1p.value w_W : E → ℝ) =ᵐ[volume.restrict (W : Set E)] f := by
      filter_upwards [W1p.value_testFunctionSMulComp_ae hpE_top η_W hG hN u_W, hu_val] with x hx hux
      simp only [η_W, TestFunction.coe_mk, f] at hx ⊢
      rw [hx, hux]
    have h3 : (W : Set E).indicator (W1p.value w_W : E → ℝ) =ᵐ[volume] (W : Set E).indicator f := by
      rw [EventuallyEq, ae_restrict_iff' hW_meas] at h2
      filter_upwards [h2] with x hx
      by_cases hxW : x ∈ (W : Set E)
      · simp [indicator_of_mem hxW, hx hxW]
      · simp [indicator_of_notMem hxW]
    have h4 : (W : Set E).indicator f = f := by
      ext x
      by_cases hxW : x ∈ (W : Set E)
      · simp [indicator_of_mem hxW]
      · have hxK : x ∉ K := fun h ↦ hxW (hKW h)
        simp [indicator_of_notMem hxW, f, image_eq_zero_of_notMem_tsupport hxK]
    filter_upwards [h1, h3] with x hx1 hx3
    rw [W1p.value_mk, hx1, hx3, h4]
  have hg_ae : (W1p.gradient w_top : E → E) =ᵐ[volume] g := by
    have h1 := (coeFn_extendByZeroLpₗᵢ ℝ (μ := volume) hW_null hW_top
      (W1p.gradient w_W)).filter_mono (le_of_eq (congrArg ae hμ_eq).symm)
    have h2 : (W1p.gradient w_W : E → E) =ᵐ[volume.restrict (W : Set E)] g := by
      filter_upwards [W1p.gradient_testFunctionSMulComp_ae hpE_top η_W hG hN u_W,
        hu_val, hu_grad] with x hx hux hgx
      simp only [η_W, TestFunction.coe_mk, g] at hx ⊢
      rw [hx, hux, hgx]
    have h3 : (W : Set E).indicator (W1p.gradient w_W : E → E) =ᵐ[volume]
        (W : Set E).indicator g := by
      rw [EventuallyEq, ae_restrict_iff' hW_meas] at h2
      filter_upwards [h2] with x hx
      by_cases hxW : x ∈ (W : Set E)
      · simp [indicator_of_mem hxW, hx hxW]
      · simp [indicator_of_notMem hxW]
    have h4 : (W : Set E).indicator g = g := by
      ext x
      by_cases hxW : x ∈ (W : Set E)
      · simp [indicator_of_mem hxW]
      · have hxK : x ∉ K := fun h ↦ hxW (hKW h)
        simp [indicator_of_notMem hxW, g, image_eq_zero_of_notMem_tsupport hxK,
          gradient_of_notMem_tsupport hxK]
    filter_upwards [h1, h3] with x hx1 hx3
    rw [W1p.gradient_mk, hx1, hx3, h4]
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hηc.norm
  have hMη_nn : 0 ≤ Mη := (norm_nonneg _).trans (hMη ⟨0, rfl⟩)
  let Mf : ℝ := Mη * M₀
  have hMf_nn : 0 ≤ Mf := mul_nonneg hMη_nn hM₀_nn
  let f_c : E → ℝ := fun x ↦ max 0 (min (f x) Mf)
  have hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hG_nn
    filter_upwards [hG_nn] with x hx
    by_cases hxK : x ∈ K
    · exact mul_nonneg (hη0 x) (hx (hηΩ hxK))
    · simp [f, image_eq_zero_of_notMem_tsupport hxK]
  have hf_le : ∀ x, f x ≤ Mf := fun x ↦ by
    calc f x ≤ |η x| * |G (u x)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ Mη * M₀ := mul_le_mul (by simpa [Real.norm_eq_abs] using hMη ⟨x, rfl⟩)
          (hG_bdd _) (abs_nonneg _) hMη_nn
  have hfc_ae : f_c =ᵐ[volume] f := by
    filter_upwards [hf_nn] with x hx
    simp only [f_c, min_eq_left (hf_le x), max_eq_right hx]
  have hfc_tsupp : tsupport f_c ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hηc.isCompact.isClosed
    by_contra hxK
    apply hx
    simp [f_c, f, image_eq_zero_of_notMem_tsupport hxK, min_eq_left hMf_nn]
  have hfc_cpt : HasCompactSupport f_c :=
    HasCompactSupport.intro hηc.isCompact fun x hx ↦ by
      simp [f_c, f, image_eq_zero_of_notMem_tsupport hx, min_eq_left hMf_nn]
  have hfc_mem : MemLp f_c (ENNReal.ofReal p) volume := by
    have hw_top_mem : MemLp (W1p.value w_top : E → ℝ) (ENNReal.ofReal p) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value w_top)
    exact hw_top_mem.ae_eq (hf_ae.trans hfc_ae.symm)
  have hg_mem : MemLp g (ENNReal.ofReal p) volume := by
    have hw_top_mem : MemLp (W1p.gradient w_top : E → E) (ENNReal.ofReal p) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient w_top)
    exact hw_top_mem.ae_eq hg_ae
  have hfc_loc : LocallyIntegrable f_c volume :=
    hfc_mem.locallyIntegrable (ENNReal.one_le_ofReal.2 hp1)
  have hg_loc : LocallyIntegrable g volume := hg_mem.locallyIntegrable (ENNReal.one_le_ofReal.2 hp1)
  have hweak_fc : HasWeakFDerivOn volume ⊤ f_c (fun x ↦ innerSL ℝ (g x)) := by
    have hw_fderiv := (W1p.hasWeakFDerivOn w_top).congr_ae (by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae.trans hfc_ae.symm)
    refine hw_fderiv.congr_ae_deriv ?_
    exact (ae_restrict_of_ae hg_ae).mono fun _ hx ↦ by dsimp only; rw [hx]
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  let Φ : ℕ → E → ℝ := fun j ↦ (ρ j).normed volume ⋆[lsmul ℝ ℝ, volume] f_c
  have hΦ_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Φ j) := fun j ↦
    (ρ j).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ j).contDiff_normed hfc_loc
  have hΦ_cpt : ∀ j, HasCompactSupport (Φ j) := fun j ↦
    (ρ j).hasCompactSupport_normed.convolution _ hfc_cpt
  have hΦ_tsuppL : ∀ j, tsupport (Φ j) ⊆ L := fun j ↦ by
    have hρδ : (ρ j).rOut ≤ δ := by
      simpa only [ρ, ContDiffBump.rOut_shrinking] using
        div_le_self hδ.le (by norm_num : (1 : ℝ) ≤ (j : ℝ) + 1)
    exact (ρ j).tsupport_normed_convolution_subset.trans
      (add_subset_add (Metric.closedBall_subset_closedBall hρδ) hfc_tsupp)
  have hΦ_tsuppΩ : ∀ j, tsupport (Φ j) ⊆ (Ω : Set E) := fun j ↦ (hΦ_tsuppL j).trans hLΩ
  have hΦ_Icc : ∀ j x, Φ j x ∈ Set.Icc 0 Mf := fun j x ↦
    (ρ j).normed_convolution_mem_Icc hfc_loc
      (fun y ↦ ⟨le_max_left _ _, max_le hMf_nn (min_le_right _ _)⟩) x
  have hΦ_ineq : ∀ j,
      (∫ x in L, a x * Φ j x ∂volume) ≤
        ∫ x in L, ⟪A x (gradU x), ∇ (Φ j) x⟫_ℝ ∂volume := fun j ↦ by
    have hL1 := setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ
      (f := fun x ↦ a x * Φ j x) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hΦ_tsuppL j h))]
    have hR1 := setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ
      (f := fun x ↦ ⟪A x (gradU x), ∇ (Φ j) x⟫_ℝ) fun x hx ↦ by
        simp [gradient_of_notMem_tsupport (fun h ↦ hx (hΦ_tsuppL j h))]
    rw [← hL1, ← hR1]
    exact hu.weak_ineq (Φ j) (hΦ_smooth j) (hΦ_cpt j) (hΦ_tsuppΩ j) fun x ↦ (hΦ_Icc j x).1
  have hgradΦ_eq : ∀ j, ∇ (Φ j) = (ρ j).normed volume ⋆[lsmul ℝ ℝ, volume] g := fun j ↦ by
    have hinner_loc : LocallyIntegrable (fun x ↦ innerSL ℝ (g x)) volume := by
      rw [locallyIntegrable_iff]
      intro K' hK'
      have hgK := hg_loc.integrableOn_isCompact hK'
      refine hgK.norm.mono'
        (((innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable hgK.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ ?_)
      simp
    ext1 x
    refine ext_inner_right ℝ fun v ↦ ?_
    have hfderiv := hweak_fc.fderiv_convolution_right hfc_loc hinner_loc
      ((ρ j).normed volume) ((ρ j).contDiff_normed) (ρ j).hasCompactSupport_normed x
      fun _ _ ↦ trivial
    have hconv_flip : (f_c ⋆[(lsmul ℝ ℝ).flip, volume] (ρ j).normed volume) = Φ j :=
      convolution_flip (lsmul ℝ ℝ)
    have hInt : Integrable (fun y ↦ (ρ j).normed volume y • innerSL ℝ (g (x - y))) volume :=
      ((ρ j).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        (ρ j).continuous_normed hinner_loc x).integrable
    have hInt_g : Integrable (fun y ↦ (ρ j).normed volume y • g (x - y)) volume :=
      ((ρ j).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        (ρ j).continuous_normed hg_loc x).integrable
    rw [gradient, InnerProductSpace.toDual_symm_apply, ← hconv_flip, hfderiv, convolution_flip,
      convolution_def]
    simp only [lsmul_apply]
    rw [ContinuousLinearMap.integral_apply hInt, convolution_def]
    simp only [lsmul_apply]
    rw [real_inner_comm v, ← (by simpa only [innerSL_apply_apply] using
      (innerSL ℝ v).integral_comp_comm hInt_g :
      ∫ y : E, ⟪v, (ρ j).normed volume y • g (x - y)⟫_ℝ =
        ⟪v, ∫ t : E, (ρ j).normed volume t • g (x - t)⟫_ℝ)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_right]
    rw [real_inner_comm v]
  have hΦ_lp : Tendsto
      (fun j ↦ eLpNorm (Φ j - f_c) (ENNReal.ofReal p) (volume.restrict L)) atTop (nhds 0) := by
    have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) hpE_top
      (ContDiffBump.tendsto_rOut_shrinking hδ) hfc_mem
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun j ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hpE0 hΦ_lp).exists_seq_tendsto_ae
  have haL : IntegrableOn a L volume := hu.source_locInt.integrableOn_compact_subset hLΩ hL_cpt
  have htend_L : Tendsto (fun k ↦ ∫ x in L, a x * Φ (ns k) x ∂volume) atTop
      (nhds (∫ x in L, a x * f x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Mf * ‖a x‖) ?_
      (haL.norm.const_mul Mf) ?_ ?_
    · intro k
      exact haL.aestronglyMeasurable.mul ((hΦ_smooth (ns k)).continuous.aestronglyMeasurable)
    · intro k
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm Mf,
        abs_of_nonneg (hΦ_Icc (ns k) x).1]
      exact mul_le_mul_of_nonneg_left (hΦ_Icc (ns k) x).2 (abs_nonneg _)
    · have hfc_L : f_c =ᵐ[volume.restrict L] f := ae_restrict_of_ae hfc_ae
      filter_upwards [hns_ae, hfc_L] with x hx hfx
      rw [← hfx]
      exact tendsto_const_nhds.mul hx
  have hgradΦ_lp : Tendsto
      (fun k ↦ eLpNorm (fun x ↦ ∇ (Φ (ns k)) x - g x) (ENNReal.ofReal p) (volume.restrict L))
      atTop (nhds 0) := by
    have h0 := (TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) hpE_top
      (ContDiffBump.tendsto_rOut_shrinking hδ) hg_mem).comp hns_mono.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun k ↦ ?_
    calc eLpNorm (fun x ↦ ∇ (Φ (ns k)) x - g x) (ENNReal.ofReal p) (volume.restrict L)
        = eLpNorm ((ρ (ns k)).normed volume ⋆[lsmul ℝ ℝ, volume] g - g) (ENNReal.ofReal p)
            (volume.restrict L) := by
          rw [← hgradΦ_eq (ns k)]; rfl
      _ ≤ eLpNorm ((ρ (ns k)).normed volume ⋆[lsmul ℝ ℝ, volume] g - g) (ENNReal.ofReal p)
            volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  have hgL : MemLp gradU (ENNReal.ofReal p) (volume.restrict L) :=
    (hu.w1pLoc.memLp_of_isCompact hL_cpt hLΩ).2
  have hgradΦL : ∀ k, MemLp (∇ (Φ (ns k))) (ENNReal.ofReal p) (volume.restrict L) := fun k ↦
    ((hΦ_smooth (ns k)).continuous_gradient
      (by simp)).continuousOn.memLp_restrict_of_subset_isCompact hL_cpt hL_meas Subset.rfl _
  have hgL_mem : MemLp g (ENNReal.ofReal p) (volume.restrict L) :=
    hg_mem.mono_measure Measure.restrict_le_self
  have htend_R := hu.elliptic.tendsto_setIntegral_inner_of_tendsto_eLpNorm hgL
    hgradΦL hgL_mem hgradΦ_lp
  have hlim : (∫ x in L, a x * f x ∂volume) ≤
      ∫ x in L, ⟪A x (gradU x), g x⟫_ℝ ∂volume :=
    le_of_tendsto_of_tendsto htend_L htend_R (Eventually.of_forall fun k ↦ hΦ_ineq (ns k))
  have hL_eq : (∫ x in (Ω : Set E), a x * f x ∂volume) = ∫ x in L, a x * f x ∂volume :=
    setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ fun x hx ↦ by
      have hxK : x ∉ K := fun h ↦ hx (hKL h)
      simp [f, image_eq_zero_of_notMem_tsupport hxK]
  have hR_eq : (∫ x in (Ω : Set E), ⟪A x (gradU x), g x⟫_ℝ ∂volume) =
      ∫ x in L, ⟪A x (gradU x), g x⟫_ℝ ∂volume :=
    setIntegral_eq_setIntegral_of_subset hL_meas Ω.isOpen.measurableSet hLΩ fun x hx ↦ by
      have hxK : x ∉ K := fun h ↦ hx (hKL h)
      simp [g, image_eq_zero_of_notMem_tsupport hxK, gradient_of_notMem_tsupport hxK]
  rwa [hL_eq, hR_eq]

/-- Weak divergence subsolutions can be tested against nonnegative bounded compositions
`η * (G ∘ v)` (`η ∈ C_c^∞(Ω)`, `η ≥ 0`, `G ∈ C¹`, `|G| ≤ M₀`, `|G'| ≤ M₁`, `0 ≤ᵐ G ∘ v` on `Ω`). -/
theorem IsWeakDivSubsol.test_mul_comp
    (hv : IsWeakDivSubsol p C₁ C₂ A Ω v gradV a)
    {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hη0 : ∀ x, 0 ≤ η x) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {M₀ M₁ : ℝ}
    (hG_bdd : ∀ t, |G t| ≤ M₀) (hG'_bdd : ∀ t, |deriv G t| ≤ M₁)
    (hG_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ G (v x)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), a x * (η x * G (v x)) ∂volume) ≤
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪A x (gradV x), (η x * deriv G (v x)) • gradV x + G (v x) • ∇ η x⟫_ℝ ∂volume) := by
  let G_neg : ℝ → ℝ := fun t ↦ G (-t)
  have hG_neg : ContDiff ℝ 1 G_neg := hG.comp contDiff_neg
  have hG_neg_deriv : ∀ t, deriv G_neg t = -deriv G (-t) := fun t ↦ by
    have hd := (hG.differentiable one_ne_zero (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
    exact hd.deriv.trans (mul_neg_one _)
  have hG_neg_bdd : ∀ t, |G_neg t| ≤ M₀ := fun t ↦ hG_bdd (-t)
  have hG_neg'_bdd : ∀ t, |deriv G_neg t| ≤ M₁ := fun t ↦ by
    rw [hG_neg_deriv, abs_neg]
    exact hG'_bdd (-t)
  have hG_neg_nn :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ G_neg ((-v) x) := by
    filter_upwards [hG_nn] with x hx
    simpa [G_neg] using hx
  have hsup := (isWeakDivSubsol_iff_neg_supersol.1 hv).test_mul_comp hη hηc hηΩ hη0 hG_neg
    hG_neg_bdd hG_neg'_bdd hG_neg_nn
  simpa [G_neg, hG_neg_deriv, inner_neg_left, integral_neg, smul_neg, neg_smul, neg_neg] using hsup

end TestApproximation

section Witnesses

variable {n : ℕ} {p C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Every constant function is a weak divergence supersolution of `-div A(x, 0) ≥ 0` on every
open domain `Ω`. -/
theorem isWeakDivSupersol_const (hA : IsCaratheodoryPElliptic p C₁ C₂ A)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c : ℝ) :
    IsWeakDivSupersol p C₁ C₂ A Ω (fun _ ↦ c) 0 0 := by
  refine ⟨hA, ?_, ?_, ?_⟩
  · have hc : HasWeakW1pLoc p Ω (fun _ ↦ c) (∇ (fun _ ↦ c)) :=
      hasWeakW1pLoc_of_contDiffOn contDiffOn_const
    exact hc.congr_ae (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ by simp)
  · exact locallyIntegrable_zero.locallyIntegrableOn _
  · intro φ _ _ _ _
    have hL : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (0 : EuclideanSpace ℝ (Fin n) → ℝ) x * φ x ∂volume) = 0 := by
      simp only [Pi.zero_apply, zero_mul, integral_zero]
    have hR : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪A x ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x), ∇ φ x⟫_ℝ ∂volume) =
        0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hA.ae_map_zero] with x hx
      simp [hx]
    rw [hL, hR]

/-- Concrete non-constant weak `p`-Laplace supersolution with strictly positive source `n` on
any open domain `Ω ⊆ ℝⁿ` for every `1 < p`:
`u(x) = -((p - 1) / p) * ‖x‖ ^ (p / (p - 1))` satisfies `-Δ_p u = n`. -/
theorem isWeakDivSupersol_pLaplace_radial {n : ℕ} {p : ℝ} (hp : 1 < p)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    let q : ℝ := p / (p - 1)
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -((p - 1) / p) * ‖x‖ ^ q
    IsWeakDivSupersol p 1 1 (fun _ (ξ : EuclideanSpace ℝ (Fin n)) ↦ ‖ξ‖ ^ (p - 2) • ξ)
      Ω u (∇ u) (fun _ ↦ (n : ℝ)) := by
  intro q u
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp
  have hq : 1 < q := by
    rw [one_lt_div hp1_pos]
    linarith
  have hu_c1 : ContDiff ℝ 1 u := (contDiff_norm_rpow (E := EuclideanSpace ℝ (Fin n)) hq).const_smul
    (-((p - 1) / p))
  have hgrad_val : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖∇ u x‖ ^ (p - 2) • ∇ u x = -x := by
    intro x
    have hf : fderiv ℝ u x = (-1 : ℝ) • (‖x‖ ^ (q - 2) • innerSL ℝ x) := by
      have hfd := ((contDiff_norm_rpow (E := EuclideanSpace ℝ (Fin n)) hq).differentiable
        one_ne_zero x).hasFDerivAt.const_mul (-((p - 1) / p))
      rw [fderiv_norm_rpow x hq] at hfd
      rw [hfd.fderiv]
      ext v
      have hqp : -((p - 1) / p) * q = -1 := by
        dsimp only [q]
        field_simp [hp_pos.ne', hp1_pos.ne']
      simp only [smul_apply, smul_eq_mul]
      calc -((p - 1) / p) * ((q * ‖x‖ ^ (q - 2)) * inner ℝ x v)
          = (-((p - 1) / p) * q) * (‖x‖ ^ (q - 2) * inner ℝ x v) := by ring
        _ = (-1 : ℝ) * (‖x‖ ^ (q - 2) * inner ℝ x v) := by rw [hqp]
    have hgu : ∇ u x = -(‖x‖ ^ (q - 2) • x) := by
      apply ext_inner_right ℝ
      intro v
      rw [gradient, InnerProductSpace.toDual_symm_apply, hf]
      simp [inner_neg_left, real_inner_smul_left]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hgu]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hnorm : ‖∇ u x‖ = ‖x‖ ^ (q - 1) := by
        rw [hgu, norm_neg, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hnx.le _),
          ← Real.rpow_add_one hnx.ne']
        congr 1
        ring
      rw [hnorm, hgu, smul_neg, smul_smul, ← Real.rpow_mul hnx.le, ← Real.rpow_add hnx]
      have hexp : (q - 1) * (p - 2) + (q - 2) = 0 := by
        dsimp only [q]
        field_simp [hp1_pos.ne']
        ring
      rw [hexp, Real.rpow_zero, one_smul]
  refine ⟨isCaratheodoryPElliptic_pLaplace hp, hasWeakW1pLoc_of_contDiffOn hu_c1.contDiffOn,
    locallyIntegrableOn_const _, ?_⟩
  intro φ hφ hφc hφΩ _
  have hRHS_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ⟪‖∇ u x‖ ^ (p - 2) • ∇ u x, ∇ φ x⟫_ℝ ∂volume) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪-x, ∇ φ x⟫_ℝ ∂volume := by
    congr 1; ext x; rw [hgrad_val x]
  rw [hRHS_eq]
  have h_ibp : ∀ i : Fin n,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), φ x ∂volume) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          -(x i * ⟪EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ) ∂volume := by
    intro i
    let e := EuclideanSpace.basisFun (Fin n) ℝ i
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x i * φ x
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      ((EuclideanSpace.proj i).contDiff.smul hφ)
    have hψ_cpt : HasCompactSupport ψ := hφc.mul_left
    have hψ_tsupp : tsupport ψ ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := fun _ _ ↦ trivial
    have hweak_one :=
      (hasWeakLineDerivOn_const (μ := volume) (Ω := ⊤) (1 : ℝ)
        (v := e)).integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨ψ, hψ_smooth, hψ_cpt, hψ_tsupp⟩
    have hline : ∀ x : EuclideanSpace ℝ (Fin n),
        lineDeriv ℝ ψ x e = φ x + x i * ⟪e, ∇ φ x⟫_ℝ := by
      intro x
      have hfd := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
        (x := x)).mul ((hφ.differentiable (by simp) x).hasFDerivAt)
      have hφ_e : ⟪e, ∇ φ x⟫_ℝ = (fderiv ℝ φ x) e := by
        rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      have hx_e : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e = 1 := by
        simp [e, EuclideanSpace.basisFun_apply]
      change lineDeriv ℝ ((fun y : EuclideanSpace ℝ (Fin n) ↦ y i) * φ) x e =
        φ x + x i * ⟪e, ∇ φ x⟫_ℝ
      simpa [hφ_e, hx_e, add_comm] using (hfd.hasLineDerivAt e).lineDeriv
    simp only [TestFunction.coe_mk, smul_eq_mul, mul_one, mul_zero, integral_zero, neg_zero]
      at hweak_one
    have hsum : ∫ x, (φ x + x i * ⟪e, ∇ φ x⟫_ℝ) ∂volume = 0 := by
      simpa only [hline] using hweak_one
    have hφ_int : Integrable φ volume :=
      hφ.continuous.integrable_of_hasCompactSupport hφc
    have hterm_int : Integrable (fun x ↦ x i * ⟪e, ∇ φ x⟫_ℝ) volume := by
      refine ((EuclideanSpace.proj i).continuous.mul
        (continuous_const.inner (hφ.continuous_gradient (by simp)))).integrable_of_hasCompactSupport
        ?_
      exact HasCompactSupport.intro hφc.isCompact fun x hx ↦ by
        simp [fderiv_of_notMem_tsupport ℝ hx]
    rw [integral_add hφ_int hterm_int, add_eq_zero_iff_eq_neg] at hsum
    have hL1 := setIntegral_eq_setIntegral_of_subset Ω.isOpen.measurableSet MeasurableSet.univ
      (subset_univ _) (f := φ) fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφΩ h)
    have hR1 := setIntegral_eq_setIntegral_of_subset Ω.isOpen.measurableSet MeasurableSet.univ
      (subset_univ _) (f := fun x ↦ -(x i * ⟪e, ∇ φ x⟫_ℝ)) fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun h ↦ hx (hφΩ h)]
    rw [Measure.restrict_univ] at hL1 hR1
    exact hL1.symm.trans (hsum.trans (by rw [← integral_neg]; exact hR1))
  have hsum_coord :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ⟪-x, ∇ φ x⟫_ℝ ∂volume) =
        ∑ i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          -(x i * ⟪EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ) ∂volume := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
        ⟪-x, ∇ φ x⟫_ℝ =
          ∑ i : Fin n, -(x i * ⟪EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ) := by
      intro x
      have hx_inner : ⟪x, ∇ φ x⟫_ℝ =
          ∑ i : Fin n, x i * ⟪EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ := by
        rw [show ⟪x, ∇ φ x⟫_ℝ =
            ⟪∑ i : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, x⟫_ℝ •
              EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ from
          congrArg (⟪·, ∇ φ x⟫_ℝ) ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' x).symm]
        simp only [sum_inner, real_inner_smul_left, EuclideanSpace.basisFun_inner]
      rw [inner_neg_left, hx_inner, Finset.sum_neg_distrib]
    simp_rw [hpt]
    refine MeasureTheory.integral_finsetSum _ fun i _ ↦ ?_
    have hint_cont : Continuous
        (fun x ↦ -(x i * ⟪EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ)) :=
      ((EuclideanSpace.proj i).continuous.mul
        (continuous_const.inner (hφ.continuous_gradient (by simp)))).neg
    have hint : Integrable
        (fun x ↦ -(x i * ⟪EuclideanSpace.basisFun (Fin n) ℝ i, ∇ φ x⟫_ℝ)) volume :=
      hint_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.intro hφc.isCompact fun x hx ↦ by
          simp [fderiv_of_notMem_tsupport ℝ hx])
    exact hint.integrableOn
  have hLHS : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (n : ℝ) * φ x ∂volume) =
      ∑ _i : Fin n, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), φ x ∂volume := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, integral_const_mul]
  rw [hLHS, hsum_coord]
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ h_ibp i)

end Witnesses

end PDE
