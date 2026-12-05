/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Probability.Distributions.CameronMartinShift
public import PaperLib.Probability.Distributions.FeldmanHajek
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# General Nonzero-Mean Feldman–Hájek Theorem and Square-Root Range Equivalence

This module establishes the general nonzero-mean Feldman–Hájek theorem on separable real Hilbert
spaces together with the specialization of Douglas's range-inclusion lemma to injective positive
covariance operators:

1. **Douglas square-root range equivalence and Hilbert–Schmidt bridge**:
   kernel/dense range of `CFC.sqrt C`, `douglas_sqrt_range_le_tfae`, `douglas_sqrt_range_eq_tfae`,
   `eq_sqrtRatio_comp_adjoint_sub_one_of_eq`, and `hilbertSchmidt_sqrtRatio_tfae`.
2. **Symmetrization singularity and Cameron–Martin dichotomy**:
   `mutuallySingular_of_prod_mutuallySingular`, `mutuallySingular_hilbertGaussian_of_centered`, and
   `measureEquiv_or_mutuallySingular_hilbertGaussian_same_cov`.
3. **General nonzero-mean Feldman–Hájek theorem and `ℓ²(ℕ, ℝ)` witnesses**:
   `isGaussian_measureEquiv_or_mutuallySingular_general`,
   `isGaussian_measureEquiv_iff_douglas_hilbertSchmidt`,
   `isGaussian_measureEquiv_iff_centered_and_mem_range`,
   `isGaussian_centered_measureEquiv_iff_douglas_hilbertSchmidt`, their `hilbertGaussian` forms,
   and three non-degenerate `ℓ²(ℕ, ℝ)` witnesses.

## References

- J. Feldman, *Equivalence and perpendicularity of Gaussian processes*, Pacific J. Math. 8 (1958),
  699–708, doi:10.2140/pjm.1958.8.699.
- R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. 17 (1966), 413–415, doi:10.1090/s0002-9939-1966-0203464-1.
- R. H. Cameron and W. T. Martin, *Transformations of Wiener integrals under a general class of
  linear transformations*, Trans. Amer. Math. Soc. 58 (1945), 184–219,
  doi:10.1090/s0002-9947-1945-0013240-1.
- V. I. Bogachev, *Gaussian Measures*, Amer. Math. Soc. (1998), doi:10.1090/surv/062.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  Univ. Press (2014), doi:10.1017/cbo9781107295513.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Real
open ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Douglas Range-Inclusion and Invertible Square-Root Ratios -/

section DouglasSqrt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isSelfAdjoint_cfcSqrt (C : H →L[ℝ] H) : IsSelfAdjoint (CFC.sqrt C) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg C)).isSelfAdjoint

private lemma adjoint_cfcSqrt (C : H →L[ℝ] H) : (CFC.sqrt C).adjoint = CFC.sqrt C :=
  ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_cfcSqrt C)

private lemma cfcSqrt_comp_self {C : H →L[ℝ] H} (hC : C.IsPositive) :
    CFC.sqrt C ∘L CFC.sqrt C = C :=
  CFC.sqrt_mul_sqrt_self C (ContinuousLinearMap.nonneg_iff_isPositive.2 hC)

private lemma cfcSqrt_comp_adjoint {C : H →L[ℝ] H} (hC : C.IsPositive) :
    CFC.sqrt C ∘L (CFC.sqrt C).adjoint = C := by
  rw [adjoint_cfcSqrt, cfcSqrt_comp_self hC]

private lemma clm_le_iff {A B : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ x : H, ⟪A x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', and_iff_right (hB.sub hA)]
  refine forall_congr' fun x ↦ ?_
  simp [ContinuousLinearMap.reApplyInnerSelf, inner_sub_left, RCLike.re_to_real]

private lemma isSelfAdjoint_smul_real {A : H →L[ℝ] H} (c : ℝ) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (c • A) :=
  ContinuousLinearMap.isSelfAdjoint_iff'.2 <| by
    rw [map_smul, ContinuousLinearMap.isSelfAdjoint_iff'.1 hA]

/-- **Kernel of a positive square root (`lem:gfh-sqrt-kernel-dense` (i)).** For any positive
operator `C : H →L[ℝ] H` on a complete real Hilbert space `H`, `ker (CFC.sqrt C) = ker C`. -/
theorem ker_cfcSqrt_eq_ker {C : H →L[ℝ] H} (hC : C.IsPositive) :
    LinearMap.ker (CFC.sqrt C).toLinearMap = LinearMap.ker (C : H →ₗ[ℝ] H) :=
  ker_sqrt_eq_ker_of_isPositive hC

/-- **Injectivity of an injective positive square root (`lem:gfh-sqrt-kernel-dense` (ii)).** -/
theorem injective_cfcSqrt_of_ker_eq_bot {C : H →L[ℝ] H} (hC : C.IsPositive)
    (hker : LinearMap.ker (C : H →ₗ[ℝ] H) = ⊥) :
    Function.Injective (CFC.sqrt C : H →L[ℝ] H) := by
  change Function.Injective (CFC.sqrt C).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  exact (ker_cfcSqrt_eq_ker hC).trans hker

/-- **Dense range of an injective positive square root (`lem:gfh-sqrt-kernel-dense` (ii)).** -/
theorem denseRange_cfcSqrt_of_ker_eq_bot {C : H →L[ℝ] H} (hC : C.IsPositive)
    (hker : LinearMap.ker (C : H →ₗ[ℝ] H) = ⊥) : DenseRange (CFC.sqrt C : H →L[ℝ] H) := by
  rw [denseRange_iff_closure_range]
  have hS_symm : (CFC.sqrt C).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_cfcSqrt C)
  have hS_ker : LinearMap.ker (CFC.sqrt C).toLinearMap = ⊥ := (ker_cfcSqrt_eq_ker hC).trans hker
  have hcl : Submodule.topologicalClosure (LinearMap.range (CFC.sqrt C).toLinearMap) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro y hy
    have hSy : CFC.sqrt C y = 0 := ext_inner_left ℝ fun x ↦ by
      rw [inner_zero_right]
      exact (hS_symm x y).symm.trans ((Submodule.mem_orthogonal _ y).1 hy (CFC.sqrt C x)
        (Submodule.le_topologicalClosure _ (LinearMap.mem_range.2 ⟨x, rfl⟩)))
    exact (Submodule.eq_bot_iff _).1 hS_ker y (LinearMap.mem_ker.2 hSy)
  ext x; simp only [Set.mem_univ, iff_true]
  have hx : x ∈ (⊤ : Submodule ℝ H) := Submodule.mem_top
  rwa [← hcl] at hx

/-- **Douglas range-inclusion equivalence for positive square roots
(`prop:gfh-douglas-range-sqrt` (i)).** For injective positive operators `C₁, C₂ : H →L[ℝ] H`,
range inclusion of `CFC.sqrt C₂` in `CFC.sqrt C₁`, norm majorization, Loewner majorization
`C₂ ≤ c ^ 2 • C₁`, and bounded right factorization `CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂` are
equivalent. -/
theorem douglas_sqrt_range_le_tfae {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hC₂ : C₂.IsPositive) :
    [LinearMap.range (CFC.sqrt C₂).toLinearMap ≤ LinearMap.range (CFC.sqrt C₁).toLinearMap,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z : H, ‖CFC.sqrt C₂ z‖ ≤ c * ‖CFC.sqrt C₁ z‖,
      ∃ c : ℝ, 0 ≤ c ∧ C₂ ≤ (c ^ 2) • C₁,
      ∃ Γ : H →L[ℝ] H, CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂].TFAE := by
  have ht := ContinuousLinearMap.douglas_range_tfae (CFC.sqrt C₂) (CFC.sqrt C₁)
  have h12 := ht.out 1 2
  have h14 := ht.out 1 4
  have h15 := ht.out 1 5
  simp only [adjoint_cfcSqrt, cfcSqrt_comp_self hC₁, cfcSqrt_comp_self hC₂] at h12 h14 h15
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h14
  tfae_have 1 ↔ 4 := h15
  tfae_finish

/-- **Uniqueness of the Douglas square-root ratio (`prop:gfh-douglas-range-sqrt` (i)).** -/
theorem existsUnique_comp_cfcSqrt_eq {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (_hC₂ : C₂.IsPositive) (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hrange : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
      LinearMap.range (CFC.sqrt C₁).toLinearMap) :
    ∃! Γ : H →L[ℝ] H, CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂ := by
  refine ⟨(CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁),
    ContinuousLinearMap.comp_rightFactorThru hrange, fun Γ hΓ ↦ ?_⟩
  rw [ContinuousLinearMap.eq_rightFactorThru_iff hrange]
  refine ⟨hΓ, ?_⟩
  have hS₁_ker : (CFC.sqrt C₁).ker = ⊥ := (ker_cfcSqrt_eq_ker hC₁).trans hker₁
  simp [hS₁_ker]

/-- **Identification of `Γ` with the reduced right Douglas factor
(`prop:gfh-douglas-range-sqrt` (i)).** -/
theorem eq_rightFactorThru_cfcSqrt_iff {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hrange : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
      LinearMap.range (CFC.sqrt C₁).toLinearMap)
    (Γ : H →L[ℝ] H) :
    CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂ ↔ Γ = (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁) := by
  rw [ContinuousLinearMap.eq_rightFactorThru_iff hrange]
  have hS₁_ker : (CFC.sqrt C₁).ker = ⊥ := (ker_cfcSqrt_eq_ker hC₁).trans hker₁
  simp [hS₁_ker]

/-- **Injectivity of the square-root ratio `Γ = C₁⁻¹/² C₂¹/²` (`prop:gfh-douglas-range-sqrt` (i)).**
-/
theorem injective_rightFactorThru_cfcSqrt {C₁ C₂ : H →L[ℝ] H} (hC₂ : C₂.IsPositive)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥)
    (hrange : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
      LinearMap.range (CFC.sqrt C₁).toLinearMap) :
    Function.Injective ((CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)) := by
  change Function.Injective ((CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  change ((CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)).ker = ⊥
  rw [ContinuousLinearMap.ker_rightFactorThru hrange]
  exact (ker_cfcSqrt_eq_ker hC₂).trans hker₂

/-- **Exact operator-norm infimum formula for `Γ` (`prop:gfh-douglas-range-sqrt` (i)).** -/
theorem opNorm_rightFactorThru_cfcSqrt_eq_sInf {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hrange : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
      LinearMap.range (CFC.sqrt C₁).toLinearMap) :
    ‖(CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)‖ =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ z : H, ‖CFC.sqrt C₂ z‖ ≤ c * ‖CFC.sqrt C₁ z‖} := by
  set Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
  have hset : {c : ℝ | 0 ≤ c ∧ ∀ z : H, ‖CFC.sqrt C₂ z‖ ≤ c * ‖CFC.sqrt C₁ z‖} = Set.Ici ‖Γ‖ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hc, hle⟩
      have hex : ∃ D : H →L[ℝ] H, CFC.sqrt C₁ ∘L D = CFC.sqrt C₂ ∧ ‖D‖ ≤ c := by
        have ht := (ContinuousLinearMap.douglas_range_le_tfae
          (CFC.sqrt C₂) (CFC.sqrt C₁) hc).out 1 3
        rw [adjoint_cfcSqrt, adjoint_cfcSqrt] at ht
        exact ht.mp hle
      obtain ⟨D, hD, hDle⟩ := hex
      rwa [show Γ = D from ((eq_rightFactorThru_cfcSqrt_iff hC₁ hker₁ hrange D).mp hD).symm]
    · intro hle
      have hc : 0 ≤ c := (norm_nonneg Γ).trans hle
      refine ⟨hc, ?_⟩
      have hex : ∃ D : H →L[ℝ] H, CFC.sqrt C₁ ∘L D = CFC.sqrt C₂ ∧ ‖D‖ ≤ c :=
        ⟨Γ, ContinuousLinearMap.comp_rightFactorThru hrange, hle⟩
      have ht := (ContinuousLinearMap.douglas_range_le_tfae (CFC.sqrt C₂) (CFC.sqrt C₁) hc).out 1 3
      rw [adjoint_cfcSqrt, adjoint_cfcSqrt] at ht
      exact ht.mpr hex
  rw [hset, csInf_Ici]

/-- **Invertibility of the Douglas square-root ratios under range equality
(`prop:gfh-douglas-range-sqrt` (ii)).** -/
theorem rightFactorThru_cfcSqrt_comp_symm {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hC₂ : C₂.IsPositive) (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥)
    (hrange : LinearMap.range (CFC.sqrt C₁).toLinearMap =
      LinearMap.range (CFC.sqrt C₂).toLinearMap) :
    ((CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)) ∘L
        ((CFC.sqrt C₁).rightFactorThru (CFC.sqrt C₂)) = 1 ∧
      ((CFC.sqrt C₁).rightFactorThru (CFC.sqrt C₂)) ∘L
        ((CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)) = 1 := by
  set Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
  set Λ := (CFC.sqrt C₁).rightFactorThru (CFC.sqrt C₂)
  have h12 : CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂ :=
    ContinuousLinearMap.comp_rightFactorThru hrange.symm.le
  have h21 : CFC.sqrt C₂ ∘L Λ = CFC.sqrt C₁ :=
    ContinuousLinearMap.comp_rightFactorThru hrange.le
  have hinj₁ := injective_cfcSqrt_of_ker_eq_bot hC₁ hker₁
  have hinj₂ := injective_cfcSqrt_of_ker_eq_bot hC₂ hker₂
  constructor
  · ext x
    apply hinj₁
    calc CFC.sqrt C₁ ((Γ ∘L Λ) x) = ((CFC.sqrt C₁ ∘L Γ) ∘L Λ) x := rfl
      _ = CFC.sqrt C₁ ((1 : H →L[ℝ] H) x) := by rw [h12, h21]; rfl
  · ext x
    apply hinj₂
    calc CFC.sqrt C₂ ((Λ ∘L Γ) x) = ((CFC.sqrt C₂ ∘L Λ) ∘L Γ) x := rfl
      _ = CFC.sqrt C₂ ((1 : H →L[ℝ] H) x) := by rw [h21, h12]; rfl

/-- **Range equality and bounded invertibility of `C₁⁻¹/² C₂¹/²`
(`prop:gfh-douglas-range-sqrt` (ii)).** -/
theorem douglas_sqrt_range_eq_tfae {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hC₂ : C₂.IsPositive) (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥) :
    [LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap,
      ∃ Γ : H ≃L[ℝ] H, CFC.sqrt C₁ ∘L (Γ : H →L[ℝ] H) = CFC.sqrt C₂,
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ c₁ • C₁ ≤ C₂ ∧ C₂ ≤ c₂ • C₁].TFAE := by
  tfae_have 1 → 2 := by
    intro hrange
    obtain ⟨hΓΛ, hΛΓ⟩ := rightFactorThru_cfcSqrt_comp_symm hC₁ hC₂ hker₁ hker₂ hrange
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    let Λ := (CFC.sqrt C₁).rightFactorThru (CFC.sqrt C₂)
    refine ⟨ContinuousLinearEquiv.equivOfInverse Γ Λ
      (fun x ↦ congrArg (fun T : H →L[ℝ] H ↦ T x) hΛΓ)
      (fun x ↦ congrArg (fun T : H →L[ℝ] H ↦ T x) hΓΛ), ?_⟩
    exact ContinuousLinearMap.comp_rightFactorThru hrange.symm.le
  tfae_have 2 → 1 := by
    rintro ⟨Γ, hΓ⟩
    have h21 : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
        LinearMap.range (CFC.sqrt C₁).toLinearMap :=
      ((douglas_sqrt_range_le_tfae hC₁ hC₂).out 1 4).mpr
        (show ∃ D : H →L[ℝ] H, CFC.sqrt C₁ ∘L D = CFC.sqrt C₂ from ⟨(Γ : H →L[ℝ] H), hΓ⟩)
    have hΓsymm : CFC.sqrt C₂ ∘L (Γ.symm : H →L[ℝ] H) = CFC.sqrt C₁ := by
      ext x
      have hx := congrArg (fun T : H →L[ℝ] H ↦ T (Γ.symm x)) hΓ
      simpa using hx.symm
    have h12 : LinearMap.range (CFC.sqrt C₁).toLinearMap ≤
        LinearMap.range (CFC.sqrt C₂).toLinearMap :=
      ((douglas_sqrt_range_le_tfae hC₂ hC₁).out 1 4).mpr
        (show ∃ D : H →L[ℝ] H, CFC.sqrt C₂ ∘L D = CFC.sqrt C₁ from
          ⟨(Γ.symm : H →L[ℝ] H), hΓsymm⟩)
    exact le_antisymm h12 h21
  have hsmul_mono {A B : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hB : B.IsPositive)
      {a b : ℝ} (hab : a ≤ b) (hle : A ≤ a • B) : A ≤ b • B := by
    rw [clm_le_iff hA (isSelfAdjoint_smul_real b hB.isSelfAdjoint)]
    rw [clm_le_iff hA (isSelfAdjoint_smul_real a hB.isSelfAdjoint)] at hle
    intro x
    have hx : 0 ≤ ⟪B x, x⟫_ℝ := by simpa using hB.re_inner_nonneg_left x
    have hdiff : 0 ≤ (b - a) * ⟪B x, x⟫_ℝ := mul_nonneg (sub_nonneg.2 hab) hx
    have hle_x : ⟪A x, x⟫_ℝ ≤ a * ⟪B x, x⟫_ℝ := by simpa [inner_smul_left] using hle x
    simpa [inner_smul_left] using hle_x.trans (by linarith)
  have hinv_le {A B : H →L[ℝ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
      {a : ℝ} (ha : 0 < a) (hle : a • A ≤ B) : A ≤ a⁻¹ • B := by
    rw [clm_le_iff hA (isSelfAdjoint_smul_real a⁻¹ hB)]
    rw [clm_le_iff (isSelfAdjoint_smul_real a hA) hB] at hle
    intro x
    have h1 : a * ⟪A x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ := by simpa [inner_smul_left] using hle x
    simpa [inner_smul_left] using (le_inv_mul_iff₀ ha).2 h1
  tfae_have 1 → 3 := by
    intro hrange
    obtain ⟨b, hb_nn, hb⟩ := ((douglas_sqrt_range_le_tfae hC₁ hC₂).out 1 3).mp hrange.symm.le
    obtain ⟨a, ha_nn, ha⟩ := ((douglas_sqrt_range_le_tfae hC₂ hC₁).out 1 3).mp hrange.le
    set bt := max b 1
    set at_ := max a 1
    have hb_le : C₂ ≤ bt ^ 2 • C₁ :=
      hsmul_mono hC₂.isSelfAdjoint hC₁ (pow_le_pow_left₀ hb_nn (le_max_left _ _) 2) hb
    have ha_le : C₁ ≤ at_ ^ 2 • C₂ :=
      hsmul_mono hC₁.isSelfAdjoint hC₂ (pow_le_pow_left₀ ha_nn (le_max_left _ _) 2) ha
    refine ⟨(at_ ^ 2)⁻¹, bt ^ 2, by positivity, ?_, ?_, hb_le⟩
    · exact (inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_right _ _))).trans
        (one_le_pow₀ (le_max_right _ _))
    · rw [clm_le_iff (isSelfAdjoint_smul_real _ hC₁.isSelfAdjoint) hC₂.isSelfAdjoint]
      rw [clm_le_iff hC₁.isSelfAdjoint (isSelfAdjoint_smul_real _ hC₂.isSelfAdjoint)] at ha_le
      intro x
      have hat_pos : 0 < at_ ^ 2 := by positivity
      have h1 : ⟪C₁ x, x⟫_ℝ ≤ at_ ^ 2 * ⟪C₂ x, x⟫_ℝ := by
        simpa [inner_smul_left] using ha_le x
      simpa [inner_smul_left] using (inv_mul_le_iff₀ hat_pos).2 h1
  tfae_have 3 → 1 := by
    rintro ⟨c₁, c₂, hc₁, hc₁₂, hlo, hhi⟩
    have h21 : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
        LinearMap.range (CFC.sqrt C₁).toLinearMap :=
      ((douglas_sqrt_range_le_tfae hC₁ hC₂).out 1 3).mpr
        (show ∃ c : ℝ, 0 ≤ c ∧ C₂ ≤ c ^ 2 • C₁ from
          ⟨√c₂, Real.sqrt_nonneg _, by rwa [Real.sq_sqrt (hc₁.le.trans hc₁₂)]⟩)
    have h12 : LinearMap.range (CFC.sqrt C₁).toLinearMap ≤
        LinearMap.range (CFC.sqrt C₂).toLinearMap :=
      ((douglas_sqrt_range_le_tfae hC₂ hC₁).out 1 3).mpr
        (show ∃ c : ℝ, 0 ≤ c ∧ C₁ ≤ c ^ 2 • C₂ from ⟨√c₁⁻¹, Real.sqrt_nonneg _, by
          rw [Real.sq_sqrt (inv_nonneg.2 hc₁.le)]
          exact hinv_le hC₁.isSelfAdjoint hC₂.isSelfAdjoint hc₁ hlo⟩)
    exact le_antisymm h12 h21
  tfae_finish

/-- **Uniqueness of `D` in the covariance factorization (`prop:gfh-hs-bridge`).** -/
theorem eq_sqrtRatio_comp_adjoint_sub_one_of_eq {C₁ C₂ D : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hC₂ : C₂.IsPositive) (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hrange : LinearMap.range (CFC.sqrt C₂).toLinearMap ≤
      LinearMap.range (CFC.sqrt C₁).toLinearMap)
    (hcov_eq : C₂ = CFC.sqrt C₁ ∘L (1 + D) ∘L CFC.sqrt C₁) :
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    D = Γ ∘L Γ.adjoint - 1 := by
  intro Γ
  have hS₁_Γ : CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂ := ContinuousLinearMap.comp_rightFactorThru hrange
  have hΓ'_S₁ : Γ.adjoint ∘L CFC.sqrt C₁ = CFC.sqrt C₂ := by
    simpa [ContinuousLinearMap.adjoint_comp, adjoint_cfcSqrt] using
      congrArg ContinuousLinearMap.adjoint hS₁_Γ
  have hcomp : CFC.sqrt C₁ ∘L (Γ ∘L Γ.adjoint) ∘L CFC.sqrt C₁ =
      CFC.sqrt C₁ ∘L (1 + D) ∘L CFC.sqrt C₁ := by
    calc CFC.sqrt C₁ ∘L (Γ ∘L Γ.adjoint) ∘L CFC.sqrt C₁
        = (CFC.sqrt C₁ ∘L Γ) ∘L (Γ.adjoint ∘L CFC.sqrt C₁) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = CFC.sqrt C₂ ∘L CFC.sqrt C₂ := by rw [hS₁_Γ, hΓ'_S₁]
      _ = C₂ := cfcSqrt_comp_self hC₂
      _ = CFC.sqrt C₁ ∘L (1 + D) ∘L CFC.sqrt C₁ := hcov_eq
  have hinj := injective_cfcSqrt_of_ker_eq_bot hC₁ hker₁
  have hS₁_dense := denseRange_cfcSqrt_of_ker_eq_bot hC₁ hker₁
  have hGG : Γ ∘L Γ.adjoint = 1 + D := by
    ext x
    refine hS₁_dense.induction_on x (isClosed_eq (Γ ∘L Γ.adjoint).continuous (1 + D).continuous)
      fun z ↦ ?_
    apply hinj
    exact congrArg (fun T : H →L[ℝ] H ↦ T z) hcomp
  rw [hGG]; abel

private lemma hs_ratio_equiv {Γ Λ : H →L[ℝ] H} (hΓΛ : Γ ∘L Λ = 1) (hΛΓ : Λ ∘L Γ = 1) :
    ((Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt ↔ (Γ.adjoint ∘L Γ - 1).IsHilbertSchmidt) ∧
      ((Γ.adjoint ∘L Γ - 1).IsHilbertSchmidt ↔ (Λ ∘L Λ.adjoint - 1).IsHilbertSchmidt) := by
  have hΛ'_Γ' : Λ.adjoint ∘L Γ.adjoint = 1 := by
    simpa [adjoint_comp, adjoint_one] using congrArg adjoint hΓΛ
  have hΓ'_Λ' : Γ.adjoint ∘L Λ.adjoint = 1 := by
    simpa [adjoint_comp, adjoint_one] using congrArg adjoint hΛΓ
  have hleft : (Λ ∘L Λ.adjoint) ∘L (Γ.adjoint ∘L Γ) = 1 := by
    simp only [← ContinuousLinearMap.mul_def]
    calc (Λ * Λ.adjoint) * (Γ.adjoint * Γ) = Λ * (Λ.adjoint * Γ.adjoint) * Γ := by noncomm_ring
      _ = 1 := by rw [show Λ.adjoint * Γ.adjoint = 1 from hΛ'_Γ', mul_one, show Λ * Γ = 1 from hΛΓ]
  have hright : (Γ.adjoint ∘L Γ) ∘L (Λ ∘L Λ.adjoint) = 1 := by
    simp only [← ContinuousLinearMap.mul_def]
    calc (Γ.adjoint * Γ) * (Λ * Λ.adjoint) = Γ.adjoint * (Γ * Λ) * Λ.adjoint := by noncomm_ring
      _ = 1 := by rw [show Γ * Λ = 1 from hΓΛ, mul_one, show Γ.adjoint * Λ.adjoint = 1 from hΓ'_Λ']
  refine ⟨⟨fun hHS ↦ ?_, fun hHS ↦ ?_⟩, ⟨fun hHS ↦ ?_, fun hHS ↦ ?_⟩⟩
  · rw [show Γ.adjoint ∘L Γ - 1 = Γ.adjoint ∘L (Γ ∘L Γ.adjoint - 1) ∘L Λ.adjoint by
      simp only [← ContinuousLinearMap.mul_def]
      calc Γ.adjoint * Γ - 1
          = Γ.adjoint * Γ * (Γ.adjoint * Λ.adjoint) - Γ.adjoint * Λ.adjoint := by
              rw [show Γ.adjoint * Λ.adjoint = 1 from hΓ'_Λ', mul_one]
        _ = Γ.adjoint * (Γ * Γ.adjoint - 1) * Λ.adjoint := by noncomm_ring]
    exact (hHS.comp_left Γ.adjoint).comp_right Λ.adjoint
  · rw [show Γ ∘L Γ.adjoint - 1 = Λ.adjoint ∘L (Γ.adjoint ∘L Γ - 1) ∘L Γ.adjoint by
      simp only [← ContinuousLinearMap.mul_def]
      calc Γ * Γ.adjoint - 1
          = (Λ.adjoint * Γ.adjoint) * Γ * Γ.adjoint - Λ.adjoint * Γ.adjoint := by
              rw [show Λ.adjoint * Γ.adjoint = 1 from hΛ'_Γ', one_mul]
        _ = Λ.adjoint * (Γ.adjoint * Γ - 1) * Γ.adjoint := by noncomm_ring]
    exact (hHS.comp_left Λ.adjoint).comp_right Γ.adjoint
  · rw [show Λ ∘L Λ.adjoint - 1 = -((Λ ∘L Λ.adjoint) ∘L (Γ.adjoint ∘L Γ - 1)) by
      simp only [← ContinuousLinearMap.mul_def]
      calc Λ * Λ.adjoint - 1
          = Λ * Λ.adjoint - (Λ * Λ.adjoint) * (Γ.adjoint * Γ) := by
              rw [show (Λ * Λ.adjoint) * (Γ.adjoint * Γ) = 1 from hleft]
        _ = -((Λ * Λ.adjoint) * (Γ.adjoint * Γ - 1)) := by noncomm_ring]
    exact (hHS.comp_left (Λ ∘L Λ.adjoint)).neg
  · rw [show Γ.adjoint ∘L Γ - 1 = -((Γ.adjoint ∘L Γ) ∘L (Λ ∘L Λ.adjoint - 1)) by
      simp only [← ContinuousLinearMap.mul_def]
      calc Γ.adjoint * Γ - 1
          = Γ.adjoint * Γ - (Γ.adjoint * Γ) * (Λ * Λ.adjoint) := by
              rw [show (Γ.adjoint * Γ) * (Λ * Λ.adjoint) = 1 from hright]
        _ = -((Γ.adjoint * Γ) * (Λ * Λ.adjoint - 1)) := by noncomm_ring]
    exact (hHS.comp_left (Γ.adjoint ∘L Γ)).neg

/-- **Hilbert–Schmidt bridge between square-root ratios and centered covariance factorization
(`prop:gfh-hs-bridge`).** -/
theorem hilbertSchmidt_sqrtRatio_tfae {C₁ C₂ : H →L[ℝ] H} (hC₁ : C₁.IsPositive)
    (hC₂ : C₂.IsPositive) (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥) :
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    let Λ := (CFC.sqrt C₁).rightFactorThru (CFC.sqrt C₂)
    [LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt,
      ∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
        LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
        C₂ = CFC.sqrt C₁ ∘L (1 + D) ∘L CFC.sqrt C₁,
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ.adjoint ∘L Γ - 1).IsHilbertSchmidt,
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Λ ∘L Λ.adjoint - 1).IsHilbertSchmidt].TFAE := by
  intro Γ Λ
  have h12 : LinearMap.range (CFC.sqrt C₁).toLinearMap =
      LinearMap.range (CFC.sqrt C₂).toLinearMap ∧ (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt →
      ∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
        LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
        C₂ = CFC.sqrt C₁ ∘L (1 + D) ∘L CFC.sqrt C₁ := by
    rintro ⟨hrange, hHS⟩
    refine ⟨Γ ∘L Γ.adjoint - 1, ?_, hHS, ?_, ?_⟩
    · have hsa_prod : IsSelfAdjoint (Γ ∘L Γ.adjoint) := by
        rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint]
      exact hsa_prod.sub (ContinuousLinearMap.isSelfAdjoint_iff'.2
        ContinuousLinearMap.adjoint_one)
    · obtain ⟨hΓΛ, hΛΓ⟩ := rightFactorThru_cfcSqrt_comp_symm hC₁ hC₂ hker₁ hker₂ hrange
      have h1D : (1 : H →L[ℝ] H) + (Γ ∘L Γ.adjoint - 1) = Γ ∘L Γ.adjoint := by abel
      rw [h1D, LinearMap.ker_eq_bot]
      intro x y hxy
      change (Γ ∘L Γ.adjoint) x = (Γ ∘L Γ.adjoint) y at hxy
      have h2 (z : H) : (Λ.adjoint ∘L Λ) ((Γ ∘L Γ.adjoint) z) = z := by
        calc (Λ.adjoint ∘L Λ) ((Γ ∘L Γ.adjoint) z)
            = Λ.adjoint ((Λ ∘L Γ) (Γ.adjoint z)) := rfl
          _ = (Γ ∘L Λ).adjoint z := by
              rw [hΛΓ, ContinuousLinearMap.adjoint_comp]; rfl
          _ = z := by rw [hΓΛ, ContinuousLinearMap.adjoint_one]; rfl
      have hxy' := congrArg (Λ.adjoint ∘L Λ) hxy
      rwa [h2 x, h2 y] at hxy'
    · have hS₁_Γ : CFC.sqrt C₁ ∘L Γ = CFC.sqrt C₂ :=
        ContinuousLinearMap.comp_rightFactorThru hrange.symm.le
      have hΓ'_S₁ : Γ.adjoint ∘L CFC.sqrt C₁ = CFC.sqrt C₂ := by
        simpa [ContinuousLinearMap.adjoint_comp, adjoint_cfcSqrt] using
          congrArg ContinuousLinearMap.adjoint hS₁_Γ
      have h1D : (1 : H →L[ℝ] H) + (Γ ∘L Γ.adjoint - 1) = Γ ∘L Γ.adjoint := by abel
      rw [h1D]
      calc C₂ = CFC.sqrt C₂ ∘L CFC.sqrt C₂ := (cfcSqrt_comp_self hC₂).symm
        _ = (CFC.sqrt C₁ ∘L Γ) ∘L (Γ.adjoint ∘L CFC.sqrt C₁) := by rw [hS₁_Γ, hΓ'_S₁]
        _ = CFC.sqrt C₁ ∘L (Γ ∘L Γ.adjoint) ∘L CFC.sqrt C₁ := by
            simp only [ContinuousLinearMap.comp_assoc]
  have h21 : (∃ D : H →L[ℝ] H, IsSelfAdjoint D ∧ D.IsHilbertSchmidt ∧
        LinearMap.ker ((1 + D : H →L[ℝ] H) : H →ₗ[ℝ] H) = ⊥ ∧
        C₂ = CFC.sqrt C₁ ∘L (1 + D) ∘L CFC.sqrt C₁) →
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
    rintro ⟨D, hD_sa, hD_hs, hID_ker, hcov_eq⟩
    have hS₁_symm : (CFC.sqrt C₁).toLinearMap.IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_cfcSqrt C₁)
    have hS₁_s (u v : H) : ⟪CFC.sqrt C₁ u, v⟫_ℝ = ⟪u, CFC.sqrt C₁ v⟫_ℝ := hS₁_symm u v
    have hS₁_dense : DenseRange (CFC.sqrt C₁ : H →L[ℝ] H) :=
      denseRange_cfcSqrt_of_ker_eq_bot hC₁ hker₁
    have hID_nonneg (y : H) : 0 ≤ ⟪(1 + D) y, y⟫_ℝ := by
      refine hS₁_dense.induction_on y
        (isClosed_le continuous_const ((1 + D).continuous.inner continuous_id)) fun x ↦ ?_
      have hx := hC₂.re_inner_nonneg_left x
      rw [RCLike.re_to_real] at hx
      have hcov_x : C₂ x = CFC.sqrt C₁ ((1 + D) (CFC.sqrt C₁ x)) :=
        congrArg (fun T : H →L[ℝ] H ↦ T x) hcov_eq
      rwa [hcov_x, hS₁_s ((1 + D) (CFC.sqrt C₁ x)) x] at hx
    obtain ⟨ι₀, b₀, _⟩ := exists_hilbertBasis ℝ H
    obtain ⟨s, b, δ, hδ_eq, hδ_eig⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
      (D.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (hD_hs.hilbertSchmidtEnergy_ne_top b₀))
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hD_sa)
    have hD_apply (i : s) : D (b i) = δ i • b i := congrFun hδ_eq i ▸ (hδ_eig i).apply_eq_smul
    have hδ_sum : Summable fun i : s ↦ δ i ^ 2 := (hD_hs.summable_norm_sq_apply b).congr fun i ↦ by
      rw [hD_apply i, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, sq_abs]
    have h1δ_pos (i : s) : 0 < 1 + δ i := by
      have hbi : (1 + D) (b i) = (1 + δ i) • b i := by
        change b i + D (b i) = _; rw [hD_apply i, add_smul, one_smul]
      have hge : 0 ≤ 1 + δ i := by
        have h0 := hID_nonneg (b i)
        rwa [hbi, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i, one_pow, mul_one] at h0
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      have hbi0 : (1 + D) (b i) = 0 := by rw [hbi, ← heq, zero_smul]
      have hbi_eq0 := (Submodule.eq_bot_iff _).1 hID_ker (b i) (LinearMap.mem_ker.2 hbi0)
      have hn1 := b.orthonormal.1 i
      rw [hbi_eq0, norm_zero] at hn1; norm_num at hn1
    have hF_fin : ({i : s | δ i ≤ -(1 / 2 : ℝ)}).Finite := by
      have hsub : {i : s | δ i ≤ -(1 / 2 : ℝ)} ⊆ {i : s | (1 / 4 : ℝ) ≤ δ i ^ 2} := fun i hi ↦ by
        simp only [Set.mem_ofPred_eq] at hi ⊢; nlinarith
      refine Set.Finite.subset ?_ hsub
      have hev : ∀ᶠ i : s in cofinite, δ i ^ 2 < 1 / 4 :=
        hδ_sum.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num))
      simpa only [Filter.eventually_cofinite, not_lt] using hev
    let F : Finset s := hF_fin.toFinset
    let Svals : Finset ℝ := insert (1 / 2 : ℝ) (F.image fun i ↦ 1 + δ i)
    let c : ℝ := Svals.min' (Finset.insert_nonempty _ _)
    have hc_pos : 0 < c := by
      rw [Finset.lt_min'_iff]; rintro r hr
      rcases Finset.mem_insert.1 hr with rfl | hrF
      · norm_num
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hrF; exact h1δ_pos i
    have hc_le (i : s) : c ≤ 1 + δ i := by
      by_cases hi : i ∈ F
      · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
      · have hnot : ¬ δ i ≤ -(1 / 2 : ℝ) := by simpa [F] using hi
        exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (by linarith)
    have hID_sa : IsSelfAdjoint (1 + D) :=
      (ContinuousLinearMap.isSelfAdjoint_iff'.2 ContinuousLinearMap.adjoint_one).add hD_sa
    have hID_s (u v : H) : ⟪(1 + D) u, v⟫_ℝ = ⟪u, (1 + D) v⟫_ℝ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hID_sa) u v
    have hlow (y : H) : c * ‖y‖ ^ 2 ≤ ⟪(1 + D) y, y⟫_ℝ := by
      have hy_sq : HasSum (fun i : s ↦ ⟪b i, y⟫_ℝ ^ 2) (‖y‖ ^ 2) := by
        have hr := (innerSL ℝ y).hasSum (b.hasSum_repr y)
        simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply,
          real_inner_self_eq_norm_sq] at hr
        exact hr.congr_fun fun i ↦ by rw [real_inner_comm y (b i), sq]
      have hy_ID : HasSum (fun i : s ↦ (1 + δ i) * ⟪b i, y⟫_ℝ ^ 2) ⟪(1 + D) y, y⟫_ℝ := by
        have hr := (innerSL ℝ ((1 + D) y)).hasSum (b.hasSum_repr y)
        simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply] at hr
        refine hr.congr_fun fun i ↦ ?_
        have hbi : (1 + D) (b i) = (1 + δ i) • b i := by
          change b i + D (b i) = _; rw [hD_apply i, add_smul, one_smul]
        have hinner : ⟪(1 + D) y, b i⟫_ℝ = (1 + δ i) * ⟪b i, y⟫_ℝ := by
          calc ⟪(1 + D) y, b i⟫_ℝ = ⟪y, (1 + D) (b i)⟫_ℝ := hID_s y (b i)
            _ = (1 + δ i) * ⟪b i, y⟫_ℝ := by rw [hbi, inner_smul_right, real_inner_comm]
        rw [hinner]; ring
      have hmul : HasSum (fun i : s ↦ c * ⟪b i, y⟫_ℝ ^ 2) (c * ‖y‖ ^ 2) := hy_sq.mul_left c
      exact hmul.tsum_eq ▸ hy_ID.tsum_eq ▸ hmul.summable.tsum_le_tsum
        (fun i ↦ mul_le_mul_of_nonneg_right (hc_le i) (sq_nonneg _)) hy_ID.summable
    have hhi (y : H) : ⟪(1 + D) y, y⟫_ℝ ≤ ‖1 + D‖ * ‖y‖ ^ 2 := by
      calc ⟪(1 + D) y, y⟫_ℝ ≤ ‖(1 + D) y‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ (‖1 + D‖ * ‖y‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((1 + D).le_opNorm y) (norm_nonneg _)
        _ = ‖1 + D‖ * ‖y‖ ^ 2 := by ring
    let c₂ : ℝ := max ‖1 + D‖ c
    have hC₁z (z : H) : ‖CFC.sqrt C₁ z‖ ^ 2 = ⟪C₁ z, z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← hS₁_s (CFC.sqrt C₁ z) z,
        ← ContinuousLinearMap.comp_apply, cfcSqrt_comp_self hC₁]
    have hC₂z (z : H) : ⟪(1 + D) (CFC.sqrt C₁ z), CFC.sqrt C₁ z⟫_ℝ = ⟪C₂ z, z⟫_ℝ := by
      have hcov_z : C₂ z = CFC.sqrt C₁ ((1 + D) (CFC.sqrt C₁ z)) :=
        congrArg (fun T : H →L[ℝ] H ↦ T z) hcov_eq
      rw [hcov_z, hS₁_s ((1 + D) (CFC.sqrt C₁ z)) z]
    have hc_lo_C : c • C₁ ≤ C₂ := by
      rw [clm_le_iff (isSelfAdjoint_smul_real c hC₁.isSelfAdjoint) hC₂.isSelfAdjoint]
      intro z
      have hz := hlow (CFC.sqrt C₁ z)
      rw [hC₁z z, hC₂z z] at hz; simpa [inner_smul_left] using hz
    have hc_hi_C : C₂ ≤ c₂ • C₁ := by
      rw [clm_le_iff hC₂.isSelfAdjoint (isSelfAdjoint_smul_real c₂ hC₁.isSelfAdjoint)]
      intro z
      have hz := hhi (CFC.sqrt C₁ z)
      rw [hC₁z z, hC₂z z] at hz
      have hC₁z_nn : 0 ≤ ⟪C₁ z, z⟫_ℝ := by rw [← hC₁z z]; positivity
      simpa [inner_smul_left] using hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₁z_nn)
    have hrange : LinearMap.range (CFC.sqrt C₁).toLinearMap =
        LinearMap.range (CFC.sqrt C₂).toLinearMap :=
      ((douglas_sqrt_range_eq_tfae hC₁ hC₂ hker₁ hker₂).out 1 3).mpr
        (show ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ a • C₁ ≤ C₂ ∧ C₂ ≤ b • C₁ from
          ⟨c, c₂, hc_pos, le_max_right _ _, hc_lo_C, hc_hi_C⟩)
    have hD_eq := eq_sqrtRatio_comp_adjoint_sub_one_of_eq hC₁ hC₂ hker₁ hrange.symm.le hcov_eq
    exact ⟨hrange, hD_eq ▸ hD_hs⟩
  have h13 : LinearMap.range (CFC.sqrt C₁).toLinearMap =
      LinearMap.range (CFC.sqrt C₂).toLinearMap ∧ (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ.adjoint ∘L Γ - 1).IsHilbertSchmidt :=
    and_congr_right fun hrange ↦
      let ⟨hΓΛ, hΛΓ⟩ := rightFactorThru_cfcSqrt_comp_symm hC₁ hC₂ hker₁ hker₂ hrange
      (hs_ratio_equiv hΓΛ hΛΓ).1
  have h34 : LinearMap.range (CFC.sqrt C₁).toLinearMap =
      LinearMap.range (CFC.sqrt C₂).toLinearMap ∧ (Γ.adjoint ∘L Γ - 1).IsHilbertSchmidt ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Λ ∘L Λ.adjoint - 1).IsHilbertSchmidt :=
    and_congr_right fun hrange ↦
      let ⟨hΓΛ, hΛΓ⟩ := rightFactorThru_cfcSqrt_comp_symm hC₁ hC₂ hker₁ hker₂ hrange
      (hs_ratio_equiv hΓΛ hΛΓ).2
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 ↔ 3 := h13
  tfae_have 3 ↔ 4 := h34
  tfae_finish

end DouglasSqrt

/-! ### 2. Symmetrization Singularity and the Cameron–Martin Dichotomy -/

section SymmetrizationSingularity

private lemma prod_withDensity_apply {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [SFinite ν] {p : Ω → ℝ≥0∞} (hp : Measurable p) [SFinite (ν.withDensity p)]
    {S : Set (Ω × Ω)} (hS : MeasurableSet S) :
    ((ν.withDensity p).prod (ν.withDensity p)) S =
      ∫⁻ z in S, p z.1 * p z.2 ∂(ν.prod ν) := by
  rw [Measure.prod_apply hS]
  have hmeas_int : Measurable (fun x : Ω ↦ (ν.withDensity p) (Prod.mk x ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  rw [lintegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable hmeas_int.aemeasurable]
  have hrow (x : Ω) :
      p x * (ν.withDensity p) (Prod.mk x ⁻¹' S) =
        ∫⁻ y, S.indicator (fun z : Ω × Ω ↦ p z.1 * p z.2) (x, y) ∂ν := by
    rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
      ← lintegral_indicator (hS.preimage measurable_prodMk_left),
      ← lintegral_const_mul _ (hp.indicator (hS.preimage measurable_prodMk_left))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : (x, y) ∈ S <;> simp [hy]
  simp only [Pi.mul_apply, hrow]
  have hind_meas : Measurable (S.indicator fun z : Ω × Ω ↦ p z.1 * p z.2) :=
    ((hp.comp measurable_fst).mul (hp.comp measurable_snd)).indicator hS
  rw [← lintegral_prod _ hind_meas.aemeasurable, lintegral_indicator hS]

/-- **Product-measure singularity descent (`lem:gfh-symmetrization-singularity` (i)).** Let
`μ₁, μ₂` be finite measures on `(Ω, ℱ)`. If `(μ₁.prod μ₁) ⟂ₘ (μ₂.prod μ₂)`, then `μ₁ ⟂ₘ μ₂`. -/
theorem mutuallySingular_of_prod_mutuallySingular {Ω : Type*} [MeasurableSpace Ω]
    {μ₁ μ₂ : Measure Ω} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hperp : (μ₁.prod μ₁) ⟂ₘ (μ₂.prod μ₂)) : μ₁ ⟂ₘ μ₂ := by
  let lam : Measure Ω := μ₁ + μ₂
  have h1 : μ₁ ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have h2 : μ₂ ≪ lam := fun _ hs ↦ by
    simp only [lam, FunLike.coe_add, Pi.add_apply, add_eq_zero] at hs; exact hs.2
  let p₁ : Ω → ℝ≥0∞ := μ₁.rnDeriv lam
  let p₂ : Ω → ℝ≥0∞ := μ₂.rnDeriv lam
  have hp₁_meas : Measurable p₁ := Measure.measurable_rnDeriv μ₁ lam
  have hp₂_meas : Measurable p₂ := Measure.measurable_rnDeriv μ₂ lam
  have hwd₁ : lam.withDensity p₁ = μ₁ := Measure.withDensity_rnDeriv_eq μ₁ lam h1
  have hwd₂ : lam.withDensity p₂ = μ₂ := Measure.withDensity_rnDeriv_eq μ₂ lam h2
  let E : Set Ω := {x : Ω | 0 < p₁ x ∧ 0 < p₂ x}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const hp₁_meas).inter
      (measurableSet_lt measurable_const hp₂_meas)
  by_cases hlamE : lam E = 0
  · let A : Set Ω := {x : Ω | 0 < p₁ x}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hp₁_meas
    refine ⟨Aᶜ, hA_meas.compl, ?_, ?_⟩
    · rw [← hwd₁, withDensity_apply _ hA_meas.compl]
      refine setLIntegral_eq_zero hA_meas.compl fun x hx ↦ ?_
      have hx0 : ¬ 0 < p₁ x := by simpa [A] using hx
      exact nonpos_iff_eq_zero.1 (not_lt.1 hx0)
    · rw [compl_compl, ← hwd₂, withDensity_apply _ hA_meas,
        setLIntegral_eq_zero_iff' hA_meas hp₂_meas.aemeasurable]
      have hsub : {x : Ω | ¬ (x ∈ A → p₂ x = 0)} ⊆ E := fun x hx ↦ by
        push Not at hx; exact ⟨hx.1, pos_iff_ne_zero.2 hx.2⟩
      exact ae_iff.2 (measure_mono_null hsub hlamE)
  · exfalso
    obtain ⟨B, hB_meas, hB₁, hB₂⟩ := hperp
    have hprod_inter_null (S : Set (Ω × Ω)) (hS : MeasurableSet S) (p : Ω → ℝ≥0∞)
        (hp : Measurable p) [SFinite (lam.withDensity p)]
        (hS0 : ((lam.withDensity p).prod (lam.withDensity p)) S = 0)
        (hpos_on : S ∩ (E ×ˢ E) ⊆ {z : Ω × Ω | p z.1 * p z.2 ≠ 0}) :
        (lam.prod lam) (S ∩ (E ×ˢ E)) = 0 := by
      have hint0 : ∫⁻ z in S ∩ (E ×ˢ E), p z.1 * p z.2 ∂(lam.prod lam) = 0 :=
        nonpos_iff_eq_zero.1 <|
          (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl).trans_eq <|
            by rw [← prod_withDensity_apply lam hp hS, hS0]
      have hprod_meas : Measurable (fun z : Ω × Ω ↦ p z.1 * p z.2) :=
        (hp.comp measurable_fst).mul (hp.comp measurable_snd)
      have hnull := (setLIntegral_eq_zero_iff' (hS.inter (hE_meas.prod hE_meas))
        hprod_meas.aemeasurable).1 hint0
      have hsub : S ∩ (E ×ˢ E) ⊆ {z : Ω × Ω | ¬ (z ∈ S ∩ (E ×ˢ E) → p z.1 * p z.2 = 0)} :=
        fun z hz hmem ↦ hpos_on hz (hmem hz)
      exact measure_mono_null hsub (ae_iff.1 hnull)
    have : SFinite (lam.withDensity p₁) := hwd₁.symm ▸ inferInstance
    have : SFinite (lam.withDensity p₂) := hwd₂.symm ▸ inferInstance
    have hB_E : (lam.prod lam) (B ∩ (E ×ˢ E)) = 0 :=
      hprod_inter_null B hB_meas p₁ hp₁_meas (hwd₁.symm ▸ hB₁)
        fun ⟨x, y⟩ ⟨_, hxE, hyE⟩ ↦ (ENNReal.mul_pos hxE.1.ne' hyE.1.ne').ne'
    have hBc_E : (lam.prod lam) (Bᶜ ∩ (E ×ˢ E)) = 0 :=
      hprod_inter_null Bᶜ hB_meas.compl p₂ hp₂_meas (hwd₂.symm ▸ hB₂)
        fun ⟨x, y⟩ ⟨_, hxE, hyE⟩ ↦ (ENNReal.mul_pos hxE.2.ne' hyE.2.ne').ne'
    have hEE_zero : (lam.prod lam) (E ×ˢ E) = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc (lam.prod lam) (E ×ˢ E)
          ≤ (lam.prod lam) (B ∩ (E ×ˢ E) ∪ Bᶜ ∩ (E ×ˢ E)) := measure_mono fun z hz ↦ by
              by_cases hzB : z ∈ B
              · exact Or.inl ⟨hzB, hz⟩
              · exact Or.inr ⟨hzB, hz⟩
        _ ≤ (lam.prod lam) (B ∩ (E ×ˢ E)) + (lam.prod lam) (Bᶜ ∩ (E ×ˢ E)) :=
            measure_union_le _ _
        _ = 0 := by rw [hB_E, hBc_E, add_zero]
    rw [Measure.prod_prod] at hEE_zero
    exact hlamE ((mul_self_eq_zero.1 hEE_zero))

/-- **Gaussian symmetrization singularity (`lem:gfh-symmetrization-singularity` (ii)).** On a
separable complete real Hilbert space `H`, if `hilbertGaussian 0 C₁ ⟂ₘ hilbertGaussian 0 C₂`, then
`hilbertGaussian m₁ C₁ ⟂ₘ hilbertGaussian m₂ C₂` for arbitrary means `m₁, m₂ : H`. -/
theorem mutuallySingular_hilbertGaussian_of_centered {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H]
    [BorelSpace H] (m₁ m₂ : H) {C₁ C₂ : H →L[ℝ] H} (hC₁_pos : C₁.IsPositive)
    (hC₁_tc : C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hC₂_pos : C₂.IsPositive)
    (hC₂_tc : C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hperp : hilbertGaussian 0 C₁ ⟂ₘ hilbertGaussian 0 C₂) :
    hilbertGaussian m₁ C₁ ⟂ₘ hilbertGaussian m₂ C₂ := by
  let f : H × H → H := fun p ↦ (√2)⁻¹ • (p.1 - p.2)
  have hf_cont : Continuous f := by fun_prop
  have hf_meas : Measurable f := hf_cont.measurable
  have hsymm_eq (m : H) {C : H →L[ℝ] H} (hpos : C.IsPositive)
      (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
      ((hilbertGaussian m C).prod (hilbertGaussian m C)).map f = hilbertGaussian 0 C := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hmap : charFun (((hilbertGaussian m C).prod (hilbertGaussian m C)).map f) t =
        ∫ p : H × H, Complex.exp ((⟪t, f p⟫_ℝ : ℂ) * Complex.I)
          ∂((hilbertGaussian m C).prod (hilbertGaussian m C)) := by
      rw [charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; rw [real_inner_comm])
    let s : ℝ := (√2)⁻¹
    let g₁ : H → ℂ := fun x ↦ Complex.exp ((⟪s • t, x⟫_ℝ : ℂ) * Complex.I)
    let g₂ : H → ℂ := fun y ↦ Complex.exp ((⟪(-s) • t, y⟫_ℝ : ℂ) * Complex.I)
    have hsplit (p : H × H) : Complex.exp ((⟪t, f p⟫_ℝ : ℂ) * Complex.I) = g₁ p.1 * g₂ p.2 := by
      rw [← Complex.exp_add]
      congr 1
      have hinner : ⟪t, f p⟫_ℝ = ⟪s • t, p.1⟫_ℝ + ⟪(-s) • t, p.2⟫_ℝ := by
        dsimp only [f, s]
        rw [inner_smul_right, inner_sub_right, inner_smul_left, inner_smul_left]
        simp; ring
      rw [hinner, Complex.ofReal_add, add_mul]
    rw [hmap]
    simp_rw [hsplit]
    rw [integral_prod_mul g₁ g₂]
    have hcf₁ : ∫ x, g₁ x ∂(hilbertGaussian m C) = charFun (hilbertGaussian m C) (s • t) := by
      rw [charFun_apply]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [g₁]; rw [real_inner_comm])
    have hcf₂ : ∫ y, g₂ y ∂(hilbertGaussian m C) = charFun (hilbertGaussian m C) ((-s) • t) := by
      rw [charFun_apply]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [g₂]; rw [real_inner_comm])
    rw [hcf₁, hcf₂, charFun_hilbertGaussian m hpos htc, charFun_hilbertGaussian m hpos htc,
      charFun_hilbertGaussian 0 hpos htc, ← Complex.exp_add]
    congr 1
    have hs2 : s * s = 1 / 2 := by
      dsimp only [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h1 : ⟪s • t, m⟫_ℝ + ⟪(-s) • t, m⟫_ℝ = 0 := by rw [inner_smul_left, inner_smul_left]; simp
    have h2 : ⟪C (s • t), s • t⟫_ℝ + ⟪C ((-s) • t), (-s) • t⟫_ℝ = ⟪C t, t⟫_ℝ := by
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right]
      simp only [RCLike.conj_to_real]
      linear_combination 2 * ⟪C t, t⟫_ℝ * hs2
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [show ((⟪s • t, m⟫_ℝ : ℂ) * Complex.I - (⟪C (s • t), s • t⟫_ℝ : ℂ) / 2) +
          ((⟪(-s) • t, m⟫_ℝ : ℂ) * Complex.I - (⟪C ((-s) • t), (-s) • t⟫_ℝ : ℂ) / 2) =
        ((⟪s • t, m⟫_ℝ + ⟪(-s) • t, m⟫_ℝ : ℝ) : ℂ) * Complex.I -
          ((⟪C (s • t), s • t⟫_ℝ + ⟪C ((-s) • t), (-s) • t⟫_ℝ : ℝ) : ℂ) / 2 by
      push_cast; ring, h1, h2]
    simp
  have hprod_perp : ((hilbertGaussian m₁ C₁).prod (hilbertGaussian m₁ C₁)) ⟂ₘ
      ((hilbertGaussian m₂ C₂).prod (hilbertGaussian m₂ C₂)) := by
    rw [← hsymm_eq m₁ hC₁_pos hC₁_tc, ← hsymm_eq m₂ hC₂_pos hC₂_tc] at hperp
    obtain ⟨A, hA_meas, hA₁, hA₂⟩ := hperp
    refine ⟨f ⁻¹' A, hf_meas hA_meas, ?_, ?_⟩
    · rwa [← Measure.map_apply hf_meas hA_meas]
    · exact (Measure.map_apply hf_meas hA_meas.compl).symm.trans hA₂
  exact mutuallySingular_of_prod_mutuallySingular hprod_perp

end SymmetrizationSingularity

section CameronMartinDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Cameron–Martin equivalence (`thm:gfh-cameron-martin-dichotomy` (i)).** If `C` is positive
and trace-class and `m₁ - m₂ ∈ range (CFC.sqrt C)`, then
`MeasureEquiv (hilbertGaussian m₁ C) (hilbertGaussian m₂ C)`. -/
theorem measureEquiv_hilbertGaussian_of_sub_mem_range {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {m₁ m₂ : H} (hmem : m₁ - m₂ ∈ LinearMap.range (CFC.sqrt C).toLinearMap) :
    MeasureEquiv (hilbertGaussian m₁ C) (hilbertGaussian m₂ C) := by
  have hmem₁ : m₁ - m₂ ∈ cameronMartinSubmodule C := hmem
  have hmem₂ : m₂ - m₁ ∈ cameronMartinSubmodule C := by
    rw [show m₂ - m₁ = -(m₁ - m₂) by abel]
    exact (cameronMartinSubmodule C).neg_mem hmem₁
  exact ⟨absolutelyContinuous_hilbertGaussian hpos htc hmem₁,
    absolutelyContinuous_hilbertGaussian hpos htc hmem₂⟩

private lemma mutuallySingular_map_add {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSub E] [MeasurableSpace E] [BorelSpace E] {μ₁ μ₂ : Measure E}
    (hperp : μ₁ ⟂ₘ μ₂) (a : E) : μ₁.map (· + a) ⟂ₘ μ₂.map (· + a) := by
  obtain ⟨S, hS_meas, hS₁, hS₂⟩ := hperp
  have hsub_meas : Measurable (fun x : E ↦ x - a) := (continuous_id.sub continuous_const).measurable
  have hadd_meas : Measurable (fun x : E ↦ x + a) := (continuous_id.add continuous_const).measurable
  refine ⟨(fun x : E ↦ x - a) ⁻¹' S, hsub_meas hS_meas, ?_, ?_⟩
  · rw [Measure.map_apply hadd_meas (hsub_meas hS_meas)]
    simpa [Set.preimage_preimage] using hS₁
  · have hcomp : ((fun x : E ↦ x - a) ⁻¹' S)ᶜ = (fun x : E ↦ x - a) ⁻¹' Sᶜ := rfl
    rw [hcomp, Measure.map_apply hadd_meas (hsub_meas hS_meas.compl)]
    simpa [Set.preimage_preimage] using hS₂

/-- **Cameron–Martin singularity (`thm:gfh-cameron-martin-dichotomy` (ii)).** If `C` is positive
and trace-class and `m₁ - m₂ ∉ range (CFC.sqrt C)`, then
`hilbertGaussian m₁ C ⟂ₘ hilbertGaussian m₂ C`. -/
theorem mutuallySingular_hilbertGaussian_of_sub_notMem_range {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {m₁ m₂ : H} (hnmem : m₁ - m₂ ∉ LinearMap.range (CFC.sqrt C).toLinearMap) :
    hilbertGaussian m₁ C ⟂ₘ hilbertGaussian m₂ C := by
  set h : H := m₁ - m₂
  have hperp0 : hilbertGaussian h C ⟂ₘ hilbertGaussian 0 C := by
    let μ₀ := hilbertGaussian 0 C
    let μh := hilbertGaussian h C
    have hμh_eq : μh = μ₀.map (· + h) := by
      simpa [μ₀, μh] using (hilbertGaussian_map_add (0 : H) h C).symm
    have hcov₀ : centeredCovarianceOperator μ₀ = C :=
      centeredCovarianceOperator_hilbertGaussian 0 hpos htc
    have hmean₀ : μ₀[id] = 0 := integral_id_hilbertGaussian 0 C
    have hfin : C.nuclearENorm < ∞ := by
      rwa [← TauCeti.OperatorIdealFamily.gauge_traceClass,
        ← TauCeti.OperatorIdealFamily.operatorGauge_apply,
        ← TauCeti.OperatorGauge.mem_finiteSubmodule]
    obtain ⟨s, b, lam, hlam_eq, hlam_eig⟩ :=
      ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
        (C.isCompactOperator_of_nuclearENorm_ne_top hfin.ne) hpos.isSymmetric
    have hC_apply (i : s) : C (b i) = lam i • b i :=
      congrFun hlam_eq i ▸ (hlam_eig i).apply_eq_smul
    have hlam_nn (i : s) : 0 ≤ lam i := by
      have hi := hpos.re_inner_nonneg_right (b i)
      rw [RCLike.re_to_real, hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i] at hi
      linarith
    have hnot : ¬ ((∀ i : s, lam i = 0 → ⟪h, b i⟫_ℝ = 0) ∧
        Summable fun i : s ↦ ⟪h, b i⟫_ℝ ^ 2 / lam i) := by
      rwa [← mem_cameronMartinSubmodule_iff_summable_of_eigenbasis hpos b hC_apply h]
    rw [not_and_or] at hnot
    have hmem2 : MemLp id 2 μ₀ := IsGaussian.memLp_two_id
    have hlin_mean (v : H) : ∫ x : H, ⟪v, x⟫_ℝ ∂μ₀ = 0 := by
      have h1 := (innerSL ℝ v).integral_comp_comm (hmem2.integrable one_le_two)
      simp only [innerSL_apply_apply] at h1
      change ∫ x : H, ⟪v, id x⟫_ℝ ∂μ₀ = 0
      rw [h1, hmean₀, inner_zero_right]
    have hlin_sq (v : H) : ∫ x : H, ⟪v, x⟫_ℝ ^ 2 ∂μ₀ = ⟪C v, v⟫_ℝ := by
      have hcov_v : Var[fun x : H ↦ ⟪v, x⟫_ℝ; μ₀] = ⟪C v, v⟫_ℝ := by
        rw [← hcov₀, inner_centeredCovarianceOperator, covarianceBilin_self hmem2 v]
      have hL2 : MemLp (fun x : H ↦ ⟪v, x⟫_ℝ) 2 μ₀ := (innerSL ℝ v).comp_memLp' hmem2
      rw [← hcov_v, variance_eq_integral hL2.aemeasurable, hlin_mean v]
      simp
    rcases hnot with hzero | hnsum
    · push Not at hzero
      obtain ⟨i₀, hlam0, hinner_ne⟩ := hzero
      have hvar0 : ∫ x : H, ⟪b i₀, x⟫_ℝ ^ 2 ∂μ₀ = 0 := by
        rw [hlin_sq (b i₀), hC_apply i₀, hlam0, zero_smul, inner_zero_left]
      have hae0 : ∀ᵐ x ∂μ₀, ⟪b i₀, x⟫_ℝ = 0 := by
        have hint_sq : Integrable (fun x : H ↦ ⟪b i₀, x⟫_ℝ ^ 2) μ₀ :=
          ((innerSL ℝ (b i₀)).comp_memLp' hmem2).integrable_sq
        have hpos_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).1 hvar0
        filter_upwards [hpos_ae] with x hx
        exact sq_eq_zero_iff.1 hx
      let A : Set H := {x : H | ⟪b i₀, x⟫_ℝ = 0}
      have hA_meas : MeasurableSet A :=
        (continuous_const.inner continuous_id).measurable (measurableSet_singleton 0)
      have hadd : Measurable (fun x : H ↦ x + h) := by fun_prop
      refine ⟨A, hA_meas, ?_, ae_iff.1 hae0⟩
      rw [show hilbertGaussian h C = μ₀.map (· + h) from hμh_eq, Measure.map_apply hadd hA_meas,
        show (fun x : H ↦ x + h) ⁻¹' A = {y : H | ¬ (⟪b i₀, y + h⟫_ℝ ≠ 0)} by ext y; simp [A],
        ← ae_iff]
      filter_upwards [hae0] with y hy
      rw [inner_add_right, hy, zero_add, real_inner_comm]
      exact hinner_ne
    · have hex (k : ℕ) : ∃ F : Finset s, (∀ i ∈ F, 0 < lam i) ∧
          (4 : ℝ) ^ (k + 1) ≤ ∑ i ∈ F, ⟪h, b i⟫_ℝ ^ 2 / lam i := by
        have hnot_bdd : ¬ ∃ M : ℝ, ∀ G : Finset s, ∑ i ∈ G, ⟪h, b i⟫_ℝ ^ 2 / lam i ≤ M := by
          rintro ⟨M, hM⟩
          exact hnsum (summable_of_sum_le (fun i ↦ div_nonneg (sq_nonneg _) (hlam_nn i)) hM)
        push Not at hnot_bdd
        obtain ⟨G, hG⟩ := hnot_bdd ((4 : ℝ) ^ (k + 1))
        refine ⟨G.filter (fun i ↦ 0 < lam i), fun i hi ↦ (Finset.mem_filter.1 hi).2, ?_⟩
        have hsum_eq : ∑ i ∈ G.filter (fun i ↦ 0 < lam i), ⟪h, b i⟫_ℝ ^ 2 / lam i =
            ∑ i ∈ G, ⟪h, b i⟫_ℝ ^ 2 / lam i :=
          Finset.sum_filter_of_ne fun i _ hi ↦ by
            by_contra hnot
            have hl0 : lam i = 0 := le_antisymm (not_lt.1 hnot) (hlam_nn i)
            simp [hl0] at hi
        rw [hsum_eq]; exact hG.le
      choose F hF_pos hF_ge using hex
      let S : ℕ → ℝ := fun k ↦ ∑ i ∈ F k, ⟪h, b i⟫_ℝ ^ 2 / lam i
      let v : ℕ → H := fun k ↦ (S k)⁻¹ • ∑ i ∈ F k, (⟪h, b i⟫_ℝ / lam i) • b i
      let E : ℕ → Set H := fun k ↦ {x : H | (1 / 2 : ℝ) ≤ |⟪v k, x⟫_ℝ|}
      have hS_pos (k : ℕ) : 0 < S k := lt_of_lt_of_le (by positivity) (hF_ge k)
      have hv_h (k : ℕ) : ⟪v k, h⟫_ℝ = 1 := by
        dsimp only [v]
        rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
        have hterm : ∑ i ∈ F k, ⟪(⟪h, b i⟫_ℝ / lam i) • b i, h⟫_ℝ = S k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (b i) h]; ring
        rw [hterm, inv_mul_cancel₀ (hS_pos k).ne']
      have hCv_v (k : ℕ) : ⟪C (v k), v k⟫_ℝ = (S k)⁻¹ := by
        dsimp only [v]
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, map_sum, sum_inner]
        have hterm (i : s) (hi : i ∈ F k) :
            ⟪C ((⟪h, b i⟫_ℝ / lam i) • b i),
                ∑ j ∈ F k, (⟪h, b j⟫_ℝ / lam j) • b j⟫_ℝ =
              ⟪h, b i⟫_ℝ ^ 2 / lam i := by
          rw [map_smul, hC_apply i, inner_smul_left, inner_smul_left, inner_sum]
          simp only [RCLike.conj_to_real]
          have hsum_j : ∑ j ∈ F k, ⟪b i, (⟪h, b j⟫_ℝ / lam j) • b j⟫_ℝ =
              ⟪h, b i⟫_ℝ / lam i := by
            rw [Finset.sum_eq_single i]
            · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
            · intro j _ hji; rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
            · intro hni; exact (hni hi).elim
          rw [hsum_j]
          have hlam_ne : lam i ≠ 0 := (hF_pos k i hi).ne'
          field_simp
        rw [Finset.sum_congr rfl hterm]
        change (S k)⁻¹ * ((S k)⁻¹ * S k) = (S k)⁻¹
        rw [inv_mul_cancel₀ (hS_pos k).ne', mul_one]
      have hE_meas (k : ℕ) : MeasurableSet (E k) :=
        (isClosed_le continuous_const ((continuous_const.inner continuous_id).abs)).measurableSet
      have hμ₀_E (k : ℕ) : μ₀ (E k) ≤ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k) := by
        have hf_meas : Measurable (fun x : H ↦ ENNReal.ofReal (⟪v k, x⟫_ℝ ^ 2)) := by fun_prop
        have hmarkov := mul_meas_ge_le_lintegral₀ (hf_meas.aemeasurable (μ := μ₀))
          (ENNReal.ofReal (1 / 4 : ℝ))
        have hset : {x : H | ENNReal.ofReal (1 / 4 : ℝ) ≤ ENNReal.ofReal (⟪v k, x⟫_ℝ ^ 2)} =
            E k := by
          ext x
          simp only [E, Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num)]
        have hint_sq : Integrable (fun x : H ↦ ⟪v k, x⟫_ℝ ^ 2) μ₀ :=
          ((innerSL ℝ (v k)).comp_memLp' hmem2).integrable_sq
        rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
          hlin_sq (v k), hCv_v k] at hmarkov
        have hle_pow : (S k)⁻¹ ≤ ((4 : ℝ)⁻¹) ^ (k + 1) := by
          calc (S k)⁻¹ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) (hF_ge k)
            _ = ((4 : ℝ)⁻¹) ^ (k + 1) := (inv_pow (4 : ℝ) (k + 1)).symm
        have hmarkov' : ENNReal.ofReal (1 / 4 : ℝ) * μ₀ (E k) ≤
            ENNReal.ofReal ((1 / 4 : ℝ) * ((4 : ℝ)⁻¹) ^ k) := by
          refine hmarkov.trans (ENNReal.ofReal_le_ofReal (hle_pow.trans_eq ?_))
          rw [pow_succ']; norm_num
        rw [ENNReal.ofReal_mul (by norm_num)] at hmarkov'
        exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          ENNReal.ofReal_ne_top).1 hmarkov'
      have hμh_Ec (k : ℕ) : μh (E k)ᶜ ≤ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ k) := by
        have hsub : (fun y : H ↦ y + h) ⁻¹' (E k)ᶜ ⊆ E k := fun y hy ↦ by
          simp only [E, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
          have htri : 1 - |⟪v k, y⟫_ℝ| ≤ |⟪v k, y + h⟫_ℝ| := by
            rw [inner_add_right, hv_h k]
            have h1 := abs_sub_abs_le_abs_sub (1 : ℝ) (-⟪v k, y⟫_ℝ)
            rw [abs_one, abs_neg, sub_neg_eq_add, add_comm] at h1
            exact h1
          linarith
        have hadd : Measurable (fun x : H ↦ x + h) := by fun_prop
        rw [show μh = μ₀.map (· + h) from hμh_eq, Measure.map_apply hadd (hE_meas k).compl]
        exact (measure_mono hsub).trans (hμ₀_E k)
      let B : Set H := ⋂ N : ℕ, ⋃ k : ℕ, E (N + k)
      have hB_meas : MeasurableSet B :=
        MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦ hE_meas (N + k)
      have hμ₀_B : μ₀ B = 0 := by
        have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ N))
            atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (4 / 3 : ℝ)
        refine nonpos_iff_eq_zero.1 <| le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun N ↦ ?_
        have hsum_k : Summable fun k : ℕ ↦ ((4 : ℝ)⁻¹) ^ (N + k) :=
          ((summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num)
            (by norm_num)).mul_left (((4 : ℝ)⁻¹) ^ N)).congr fun k ↦ by ring
        have htsum : (∑' k : ℕ, ((4 : ℝ)⁻¹) ^ (N + k)) = (4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ N := by
          simp_rw [pow_add]
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
        refine (measure_mono (Set.iInter_subset _ N)).trans ((measure_iUnion_le _).trans ?_)
        exact (tsum_le_tsum fun k ↦ hμ₀_E (N + k)).trans_eq <| by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_k, htsum]
      have hμh_Bc : μh Bᶜ = 0 := by
        rw [show Bᶜ = ⋃ N : ℕ, ⋂ k : ℕ, (E (N + k))ᶜ by
          simp [B, Set.compl_iInter, Set.compl_iUnion]]
        refine measure_iUnion_null fun N ↦ nonpos_iff_eq_zero.1 ?_
        have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (((4 : ℝ)⁻¹) ^ (N + k))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
          simp_rw [pow_add]
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul (((4 : ℝ)⁻¹) ^ N)
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦
          (measure_mono (Set.iInter_subset _ k)).trans (hμh_Ec (N + k))
      exact ⟨Bᶜ, hB_meas.compl, hμh_Bc, by rwa [compl_compl]⟩
  have hmap₁ : hilbertGaussian m₁ C = (hilbertGaussian h C).map (· + m₂) := by
    rw [hilbertGaussian_map_add, sub_add_cancel]
  have hmap₂ : hilbertGaussian m₂ C = (hilbertGaussian 0 C).map (· + m₂) := by
    rw [hilbertGaussian_map_add, zero_add]
  rw [hmap₁, hmap₂]
  exact mutuallySingular_map_add hperp0 m₂

/-- **Cameron–Martin dichotomy for shifted Hilbert-space Gaussians
(`thm:gfh-cameron-martin-dichotomy`).** -/
theorem measureEquiv_or_mutuallySingular_hilbertGaussian_same_cov {C : H →L[ℝ] H}
    (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (m₁ m₂ : H) :
    MeasureEquiv (hilbertGaussian m₁ C) (hilbertGaussian m₂ C) ∨
      hilbertGaussian m₁ C ⟂ₘ hilbertGaussian m₂ C := by
  by_cases hmem : m₁ - m₂ ∈ LinearMap.range (CFC.sqrt C).toLinearMap
  · exact Or.inl (measureEquiv_hilbertGaussian_of_sub_mem_range hpos htc hmem)
  · exact Or.inr (mutuallySingular_hilbertGaussian_of_sub_notMem_range hpos htc hmem)

end CameronMartinDichotomy

/-! ### 3. The General Nonzero-Mean Feldman–Hájek Theorem -/

section GeneralFeldmanHajek

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private lemma eq_hilbertGaussian_of_isGaussian (μ : Measure H) [IsGaussian μ] :
    μ = hilbertGaussian (μ[id]) (centeredCovarianceOperator μ) := by
  have hpos : (centeredCovarianceOperator μ).IsPositive :=
    isPositive_centeredCovarianceOperator μ
  have htc : centeredCovarianceOperator μ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    centeredCovarianceOperator_mem_traceClass IsGaussian.memLp_two_id
  exact IsGaussian.ext_centeredCovarianceOperator
    (integral_id_hilbertGaussian (μ[id]) (centeredCovarianceOperator μ)).symm
    (centeredCovarianceOperator_hilbertGaussian (μ[id]) hpos htc).symm

private lemma isGaussian_cov_spec (μ : Measure H) [IsGaussian μ] :
    (centeredCovarianceOperator μ).IsPositive ∧
      centeredCovarianceOperator μ ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule ∧
      centeredCovarianceOperator (hilbertGaussian 0 (centeredCovarianceOperator μ)) =
        centeredCovarianceOperator μ :=
  let hpos := isPositive_centeredCovarianceOperator μ
  let htc := centeredCovarianceOperator_mem_traceClass (μ := μ) IsGaussian.memLp_two_id
  ⟨hpos, htc, centeredCovarianceOperator_hilbertGaussian 0 hpos htc⟩

private lemma measureEquiv_hilbertGaussian_shift (m : H) {C₁ C₂ : H →L[ℝ] H}
    (h : MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂)) :
    MeasureEquiv (hilbertGaussian m C₁) (hilbertGaussian m C₂) := by
  have hm : Measurable (fun x : H ↦ x + m) := by fun_prop
  simpa only [hilbertGaussian_map_add, zero_add] using h.map hm

private lemma hilbertGaussian_cov_spec (m : H) {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker : LinearMap.ker (C : H →ₗ[ℝ] H) = ⊥) :
    centeredCovarianceOperator (hilbertGaussian m C) = C ∧
      LinearMap.ker (centeredCovarianceOperator (hilbertGaussian m C) : H →ₗ[ℝ] H) = ⊥ :=
  have hcov := centeredCovarianceOperator_hilbertGaussian m hpos htc
  ⟨hcov, by rwa [hcov]⟩

/-- **General nonzero-mean Feldman–Hájek equivalence criterion (`thm:gfh-general-feldman-hajek`
(ii), (iii)).** Let `μ₁, μ₂` be Gaussian Borel probability measures on a separable complete real
Hilbert space `H` with injective centered covariance operators `C₁ = centeredCovarianceOperator μ₁`
and `C₂ = centeredCovarianceOperator μ₂`. Then `MeasureEquiv μ₁ μ₂` holds if and only if
`MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂)` and
`μ₁[id] - μ₂[id] ∈ range (CFC.sqrt C₁)`. -/
theorem isGaussian_measureEquiv_iff_centered_and_mem_range {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂]
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥) :
    MeasureEquiv μ₁ μ₂ ↔
      MeasureEquiv (hilbertGaussian 0 (centeredCovarianceOperator μ₁))
          (hilbertGaussian 0 (centeredCovarianceOperator μ₂)) ∧
        μ₁[id] - μ₂[id] ∈
          LinearMap.range (CFC.sqrt (centeredCovarianceOperator μ₁)).toLinearMap := by
  set C₁ := centeredCovarianceOperator μ₁; set C₂ := centeredCovarianceOperator μ₂
  set m₁ := μ₁[id]; set m₂ := μ₂[id]
  obtain ⟨hpos₁, htc₁, hcov₁⟩ := isGaussian_cov_spec μ₁
  obtain ⟨hpos₂, htc₂, hcov₂⟩ := isGaussian_cov_spec μ₂
  have hμ₁_eq : μ₁ = hilbertGaussian m₁ C₁ := eq_hilbertGaussian_of_isGaussian μ₁
  have hμ₂_eq : μ₂ = hilbertGaussian m₂ C₂ := eq_hilbertGaussian_of_isGaussian μ₂
  have hdich := isGaussian_measureEquiv_or_mutuallySingular (integral_id_hilbertGaussian 0 C₁)
    (integral_id_hilbertGaussian 0 C₂) (by rw [hcov₁]; exact hker₁)
    (by rw [hcov₂]; exact hker₂)
  constructor
  · intro heq
    rcases hdich with hceq | hcperp
    · refine ⟨hceq, ?_⟩
      by_contra hnmem
      have hmem₂_eq := measureEquiv_hilbertGaussian_shift m₂ hceq
      obtain ⟨A, hA_meas, hA₁, hA₂⟩ :=
        mutuallySingular_hilbertGaussian_of_sub_notMem_range hpos₁ htc₁ hnmem
      have hperp₁₂ : μ₁ ⟂ₘ μ₂ := by
        rw [hμ₁_eq, hμ₂_eq]; exact ⟨A, hA_meas, hA₁, hmem₂_eq.2 hA₂⟩
      exact heq.not_mutuallySingular (IsProbabilityMeasure.ne_zero μ₁) hperp₁₂
    · have hperp₁₂ : μ₁ ⟂ₘ μ₂ := by
        rw [hμ₁_eq, hμ₂_eq]
        exact mutuallySingular_hilbertGaussian_of_centered m₁ m₂ hpos₁ htc₁ hpos₂ htc₂ hcperp
      exact (heq.not_mutuallySingular (IsProbabilityMeasure.ne_zero μ₁) hperp₁₂).elim
  · rintro ⟨hceq, hmem⟩
    rw [hμ₁_eq, hμ₂_eq]
    exact (measureEquiv_hilbertGaussian_of_sub_mem_range hpos₁ htc₁ hmem).trans
      (measureEquiv_hilbertGaussian_shift m₂ hceq)

/-- **General nonzero-mean Feldman–Hájek dichotomy (`thm:gfh-general-feldman-hajek` (i)).** Any
two Gaussian Borel probability measures `μ₁, μ₂` on a separable complete real Hilbert space `H` with
injective centered covariance operators satisfy `MeasureEquiv μ₁ μ₂ ∨ μ₁ ⟂ₘ μ₂`. -/
theorem isGaussian_measureEquiv_or_mutuallySingular_general {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂]
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥) :
    MeasureEquiv μ₁ μ₂ ∨ μ₁ ⟂ₘ μ₂ := by
  set C₁ := centeredCovarianceOperator μ₁; set C₂ := centeredCovarianceOperator μ₂
  set m₁ := μ₁[id]; set m₂ := μ₂[id]
  obtain ⟨hpos₁, htc₁, hcov₁⟩ := isGaussian_cov_spec μ₁
  obtain ⟨hpos₂, htc₂, hcov₂⟩ := isGaussian_cov_spec μ₂
  rcases isGaussian_measureEquiv_or_mutuallySingular (integral_id_hilbertGaussian 0 C₁)
    (integral_id_hilbertGaussian 0 C₂) (by rw [hcov₁]; exact hker₁)
    (by rw [hcov₂]; exact hker₂) with hceq | hcperp
  · by_cases hmem : m₁ - m₂ ∈ LinearMap.range (CFC.sqrt C₁).toLinearMap
    · exact Or.inl
        ((isGaussian_measureEquiv_iff_centered_and_mem_range hker₁ hker₂).mpr ⟨hceq, hmem⟩)
    · right
      have hmap := measureEquiv_hilbertGaussian_shift m₂ hceq
      obtain ⟨A, hA_meas, hA₁, hA₂⟩ :=
        mutuallySingular_hilbertGaussian_of_sub_notMem_range hpos₁ htc₁ hmem
      rw [eq_hilbertGaussian_of_isGaussian μ₁, eq_hilbertGaussian_of_isGaussian μ₂]
      exact ⟨A, hA_meas, hA₁, hmap.2 hA₂⟩
  · right
    rw [eq_hilbertGaussian_of_isGaussian μ₁, eq_hilbertGaussian_of_isGaussian μ₂]
    exact mutuallySingular_hilbertGaussian_of_centered m₁ m₂ hpos₁ htc₁ hpos₂ htc₂ hcperp

/-- **General nonzero-mean Feldman–Hájek equivalence criterion in Douglas–Hilbert–Schmidt form
(`thm:gfh-general-feldman-hajek` (ii)).** -/
theorem isGaussian_measureEquiv_iff_douglas_hilbertSchmidt {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂]
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥) :
    let C₁ := centeredCovarianceOperator μ₁
    let C₂ := centeredCovarianceOperator μ₂
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    MeasureEquiv μ₁ μ₂ ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        μ₁[id] - μ₂[id] ∈ LinearMap.range (CFC.sqrt C₁).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
  intro C₁ C₂ Γ
  obtain ⟨hpos₁, _, hcov₁⟩ := isGaussian_cov_spec μ₁
  obtain ⟨hpos₂, _, hcov₂⟩ := isGaussian_cov_spec μ₂
  have hcentered : MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
    rw [show MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) ↔
        MeasureEquiv (hilbertGaussian 0 C₂) (hilbertGaussian 0 C₁) from
        ⟨MeasureEquiv.symm, MeasureEquiv.symm⟩,
      isGaussian_measureEquiv_iff_hilbertSchmidt (integral_id_hilbertGaussian 0 C₂)
        (integral_id_hilbertGaussian 0 C₁) (by rw [hcov₂]; exact hker₂)
        (by rw [hcov₁]; exact hker₁), hcov₁, hcov₂]
    exact ((hilbertSchmidt_sqrtRatio_tfae hpos₁ hpos₂ hker₁ hker₂).out 1 2).symm
  rw [isGaussian_measureEquiv_iff_centered_and_mem_range hker₁ hker₂, hcentered]; tauto

/-- **General nonzero-mean Feldman–Hájek equivalence criterion for `hilbertGaussian`
(`thm:gfh-general-feldman-hajek` (ii)).** -/
theorem hilbertGaussian_measureEquiv_iff_douglas_hilbertSchmidt (m₁ m₂ : H) {C₁ C₂ : H →L[ℝ] H}
    (hpos₁ : C₁.IsPositive)
    (htc₁ : C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥) (hpos₂ : C₂.IsPositive)
    (htc₂ : C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥) :
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    MeasureEquiv (hilbertGaussian m₁ C₁) (hilbertGaussian m₂ C₂) ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        m₁ - m₂ ∈ LinearMap.range (CFC.sqrt C₁).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
  obtain ⟨hcov₁, hker₁'⟩ := hilbertGaussian_cov_spec m₁ hpos₁ htc₁ hker₁
  obtain ⟨hcov₂, hker₂'⟩ := hilbertGaussian_cov_spec m₂ hpos₂ htc₂ hker₂
  simpa only [integral_id_hilbertGaussian, hcov₁, hcov₂] using
    isGaussian_measureEquiv_iff_douglas_hilbertSchmidt (μ₁ := hilbertGaussian m₁ C₁)
      (μ₂ := hilbertGaussian m₂ C₂) hker₁' hker₂'

/-- **General nonzero-mean Feldman–Hájek dichotomy for `hilbertGaussian`
(`thm:gfh-general-feldman-hajek` (i)).** -/
theorem hilbertGaussian_measureEquiv_or_mutuallySingular (m₁ m₂ : H) {C₁ C₂ : H →L[ℝ] H}
    (hpos₁ : C₁.IsPositive)
    (htc₁ : C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥) (hpos₂ : C₂.IsPositive)
    (htc₂ : C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥) :
    MeasureEquiv (hilbertGaussian m₁ C₁) (hilbertGaussian m₂ C₂) ∨
      hilbertGaussian m₁ C₁ ⟂ₘ hilbertGaussian m₂ C₂ := by
  obtain ⟨_, hker₁'⟩ := hilbertGaussian_cov_spec m₁ hpos₁ htc₁ hker₁
  obtain ⟨_, hker₂'⟩ := hilbertGaussian_cov_spec m₂ hpos₂ htc₂ hker₂
  exact isGaussian_measureEquiv_or_mutuallySingular_general hker₁' hker₂'

/-- **Separation of mean and covariance for `hilbertGaussian`
(`thm:gfh-general-feldman-hajek` (iii)).** -/
theorem hilbertGaussian_measureEquiv_iff_centered_and_mem_range (m₁ m₂ : H) {C₁ C₂ : H →L[ℝ] H}
    (hpos₁ : C₁.IsPositive)
    (htc₁ : C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥) (hpos₂ : C₂.IsPositive)
    (htc₂ : C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥) :
    MeasureEquiv (hilbertGaussian m₁ C₁) (hilbertGaussian m₂ C₂) ↔
      MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) ∧
        m₁ - m₂ ∈ LinearMap.range (CFC.sqrt C₁).toLinearMap := by
  obtain ⟨hcov₁, hker₁'⟩ := hilbertGaussian_cov_spec m₁ hpos₁ htc₁ hker₁
  obtain ⟨hcov₂, hker₂'⟩ := hilbertGaussian_cov_spec m₂ hpos₂ htc₂ hker₂
  simpa only [integral_id_hilbertGaussian, hcov₁, hcov₂] using
    isGaussian_measureEquiv_iff_centered_and_mem_range (μ₁ := hilbertGaussian m₁ C₁)
      (μ₂ := hilbertGaussian m₂ C₂) hker₁' hker₂'

/-- **Douglas–Hilbert–Schmidt form of the centered Feldman–Hájek criterion
(`cor:gfh-centered-douglas`).** -/
theorem isGaussian_centered_measureEquiv_iff_douglas_hilbertSchmidt {μ₁ μ₂ : Measure H}
    [IsGaussian μ₁] [IsGaussian μ₂] (hmean₁ : μ₁[id] = 0) (hmean₂ : μ₂[id] = 0)
    (hker₁ : LinearMap.ker (centeredCovarianceOperator μ₁ : H →ₗ[ℝ] H) = ⊥)
    (hker₂ : LinearMap.ker (centeredCovarianceOperator μ₂ : H →ₗ[ℝ] H) = ⊥) :
    let C₁ := centeredCovarianceOperator μ₁
    let C₂ := centeredCovarianceOperator μ₂
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    MeasureEquiv μ₁ μ₂ ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
  intro C₁ C₂ Γ
  dsimp only [C₁, C₂, Γ]
  have hiff := isGaussian_measureEquiv_iff_douglas_hilbertSchmidt hker₁ hker₂
  dsimp only at hiff
  rw [hiff, hmean₁, hmean₂, sub_self]
  simp only [Submodule.zero_mem, true_and]

/-- **Douglas–Hilbert–Schmidt form of the centered Feldman–Hájek criterion for `hilbertGaussian`
(`cor:gfh-centered-douglas`).** -/
theorem hilbertGaussian_zero_measureEquiv_iff_douglas_hilbertSchmidt {C₁ C₂ : H →L[ℝ] H}
    (hpos₁ : C₁.IsPositive)
    (htc₁ : C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₁ : LinearMap.ker (C₁ : H →ₗ[ℝ] H) = ⊥) (hpos₂ : C₂.IsPositive)
    (htc₂ : C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker₂ : LinearMap.ker (C₂ : H →ₗ[ℝ] H) = ⊥) :
    let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
    MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) ↔
      LinearMap.range (CFC.sqrt C₁).toLinearMap = LinearMap.range (CFC.sqrt C₂).toLinearMap ∧
        (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
  obtain ⟨hcov₁, hker₁'⟩ := hilbertGaussian_cov_spec 0 hpos₁ htc₁ hker₁
  obtain ⟨hcov₂, hker₂'⟩ := hilbertGaussian_cov_spec 0 hpos₂ htc₂ hker₂
  simpa only [hcov₁, hcov₂] using
    isGaussian_centered_measureEquiv_iff_douglas_hilbertSchmidt
      (integral_id_hilbertGaussian 0 C₁) (integral_id_hilbertGaussian 0 C₂) hker₁' hker₂'

end GeneralFeldmanHajek

/-! ### 4. Non-Degenerate Witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

private noncomputable def l2NatBasis : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))

private lemma memℓp_infty_of_summable {ι : Type*} {f : ι → ℝ} (hf : Summable fun i ↦ |f i|) :
    Memℓp f ∞ := ⟨∑' i, |f i|, by
  rintro _ ⟨i, rfl⟩
  simpa [Real.norm_eq_abs] using hf.le_tsum i fun _ _ ↦ abs_nonneg _⟩

private lemma l2Nat_clm_eq_of_basis {A B : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)}
    (h : ∀ j, A (l2NatBasis j) = B (l2NatBasis j)) : A = B :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 l2NatBasis.dense_span)
    (by rintro _ ⟨j, rfl⟩; exact h j)

private lemma l2Nat_diag_spec (w : ℕ → ℝ) (hw_pos : ∀ n, 0 < w n)
    (hw_sum : Summable fun n ↦ |w n|) :
    let C := hilbertBasisDiagCLM l2NatBasis w
    C.IsPositive ∧ C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      ∀ n, C (l2NatBasis n) = w n • l2NatBasis n :=
  ⟨isPositive_hilbertBasisDiagCLM l2NatBasis fun n ↦ (hw_pos n).le,
    hilbertBasisDiagCLM_mem_traceClass l2NatBasis hw_sum,
    (ker_hilbertBasisDiagCLM_eq_bot_iff l2NatBasis (memℓp_infty_of_summable hw_sum)).2
      fun n ↦ (hw_pos n).ne',
    hilbertBasisDiagCLM_apply_basis l2NatBasis (memℓp_infty_of_summable hw_sum)⟩

private lemma l2Nat_halfPow_summable : Summable fun n : ℕ ↦ |((2 : ℝ)⁻¹) ^ (n + 1)| :=
  ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹).congr
    fun n ↦ by rw [abs_of_pos (by positivity)]; ring

private lemma l2Nat_quarterPow_summable : Summable fun n ↦ ((4 : ℝ)⁻¹) ^ (n + 1) :=
  ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (4 : ℝ)⁻¹ < 1)).mul_left (4 : ℝ)⁻¹).congr fun n ↦ by ring

private lemma l2Nat_reprSymm_ne_zero {w : ℕ → ℝ} (hw : Memℓp w 2) (h0 : w 0 ≠ 0) :
    l2NatBasis.repr.symm ⟨w, hw⟩ ≠ 0 := fun hzero ↦ h0 <| by
  have h := congrArg (fun x : ℓ^2(ℕ, ℝ) ↦ l2NatBasis.repr x 0) hzero
  simpa using h

private lemma not_summable_one : ¬ Summable fun _ : ℕ ↦ (1 : ℝ) :=
  fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- **Nonzero-mean equivalent pair with distinct means and distinct covariances on `ℓ²(ℕ, ℝ)`
(`ex:gfh-l2-witnesses` (i)).** -/
theorem exists_hilbertGaussian_nonzeroMean_measureEquiv_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
    ∃ (m₁ : ℓ^2(ℕ, ℝ)) (C₁ C₂ : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)),
      m₁ ≠ 0 ∧ C₁ ≠ C₂ ∧
      C₁.IsPositive ∧ C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₁ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      C₂.IsPositive ∧ C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₂ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      MeasureEquiv (hilbertGaussian m₁ C₁) (hilbertGaussian 0 C₂) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  let lam₂ : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  let lam₁ : ℕ → ℝ := fun n ↦ (1 + lam₂ n) * lam₂ n
  have hsum₁ : Summable fun n ↦ |lam₁ n| := (l2Nat_halfPow_summable.mul_left 2).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun n ↦ by
      have hle : ((2 : ℝ)⁻¹) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only [lam₁, lam₂]; rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hpos₁, htc₁, hker₁, heig₁⟩ := l2Nat_diag_spec lam₁ (fun _ ↦ by positivity) hsum₁
  obtain ⟨hpos₂, htc₂, hker₂, heig₂⟩ :=
    l2Nat_diag_spec lam₂ (fun _ ↦ by positivity) l2Nat_halfPow_summable
  let C₁ := hilbertBasisDiagCLM l2NatBasis lam₁
  let C₂ := hilbertBasisDiagCLM l2NatBasis lam₂
  have hm₁_mem : Memℓp lam₂ 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact l2Nat_quarterPow_summable.congr fun n ↦ by
      dsimp only [lam₂]
      rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul,
        mul_comm (n + 1) 2, pow_mul]; norm_num
  let m₁ : ℓ^2(ℕ, ℝ) := l2NatBasis.repr.symm ⟨lam₂, hm₁_mem⟩
  have hm₁_ne : m₁ ≠ 0 := l2Nat_reprSymm_ne_zero hm₁_mem (by dsimp [lam₂]; positivity)
  have hne : C₁ ≠ C₂ := fun h ↦ by
    have h0 := congrArg (fun T : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) ↦ ⟪l2NatBasis 0, T (l2NatBasis 0)⟫_ℝ) h
    simp only [C₁, C₂, heig₁ 0, heig₂ 0, inner_smul_right, real_inner_self_eq_norm_sq,
      l2NatBasis.orthonormal.1 0, one_pow, mul_one] at h0
    dsimp [lam₁, lam₂] at h0; norm_num at h0
  have hmem_cm : m₁ - 0 ∈ cameronMartinSubmodule C₁ := by
    rw [sub_zero, mem_cameronMartinSubmodule_iff_summable_of_eigenbasis hpos₁ l2NatBasis heig₁ m₁]
    refine ⟨fun n hn ↦ absurd hn (by dsimp [lam₁, lam₂]; positivity), ?_⟩
    refine l2Nat_halfPow_summable.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
      fun n ↦ ?_
    have hcoord : ⟪m₁, l2NatBasis n⟫_ℝ = lam₂ n := by
      rw [real_inner_comm, ← l2NatBasis.repr_apply_apply]; simp [m₁]
    rw [hcoord, abs_of_pos (by positivity)]
    dsimp only [lam₁, lam₂]
    have h1 : 0 < ((2 : ℝ)⁻¹) ^ (n + 1) := by positivity
    rw [sq, mul_div_mul_right _ _ h1.ne']
    exact div_le_self h1.le (by linarith)
  have hsum_sq : Summable fun n : ℕ ↦ (lam₁ n / lam₂ n - 1) ^ 2 :=
    l2Nat_quarterPow_summable.congr fun n ↦ by
      rw [show lam₁ n / lam₂ n - 1 = lam₂ n by
        dsimp [lam₁]; rw [mul_div_cancel_right₀ _ (by dsimp [lam₂]; positivity),
          add_sub_cancel_left]]
      dsimp [lam₂]; rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
  have hcov₁ := centeredCovarianceOperator_hilbertGaussian 0 hpos₁ htc₁
  have hcov₂ := centeredCovarianceOperator_hilbertGaussian 0 hpos₂ htc₂
  have hcentered_eq : MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) :=
    isGaussian_measureEquiv_of_hilbertBasisDiag (integral_id_hilbertGaussian 0 C₁)
      (integral_id_hilbertGaussian 0 C₂) l2NatBasis (fun _ ↦ by positivity)
      (fun _ ↦ by positivity) (fun n ↦ hcov₁ ▸ heig₁ n) (fun n ↦ hcov₂ ▸ heig₂ n) hsum_sq
  exact ⟨m₁, C₁, C₂, hm₁_ne, hne, hpos₁, htc₁, hker₁, hpos₂, htc₂, hker₂,
    (hilbertGaussian_measureEquiv_iff_centered_and_mem_range m₁ 0 hpos₁ htc₁ hker₁ hpos₂ htc₂
      hker₂).mpr ⟨hcentered_eq, hmem_cm⟩⟩

/-- **Singularity from mean shift outside the Cameron–Martin space on `ℓ²(ℕ, ℝ)`
(`ex:gfh-l2-witnesses` (ii)).** -/
theorem exists_hilbertGaussian_cameronMartin_mutuallySingular_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
    ∃ (m₁ : ℓ^2(ℕ, ℝ)) (C₂ : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)),
      m₁ ≠ 0 ∧
      C₂.IsPositive ∧ C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₂ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      m₁ ∉ cameronMartinSubmodule C₂ ∧
      ¬ MeasureEquiv (hilbertGaussian m₁ C₂) (hilbertGaussian 0 C₂) ∧
      hilbertGaussian m₁ C₂ ⟂ₘ hilbertGaussian 0 C₂ := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  let lam₂ : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  obtain ⟨hpos₂, htc₂, hker₂, heig₂⟩ :=
    l2Nat_diag_spec lam₂ (fun _ ↦ by positivity) l2Nat_halfPow_summable
  let C₂ := hilbertBasisDiagCLM l2NatBasis lam₂
  let w : ℕ → ℝ := fun n ↦ √(lam₂ n)
  have hw_mem : Memℓp w 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact l2Nat_halfPow_summable.congr fun n ↦ by
      dsimp only [w, lam₂]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two,
        Real.sq_sqrt (by positivity), abs_of_pos (by positivity)]
  let m₁ : ℓ^2(ℕ, ℝ) := l2NatBasis.repr.symm ⟨w, hw_mem⟩
  have hm₁_ne : m₁ ≠ 0 := l2Nat_reprSymm_ne_zero hw_mem (Real.sqrt_pos.2 (by positivity)).ne'
  have hnmem : m₁ ∉ cameronMartinSubmodule C₂ := by
    rw [mem_cameronMartinSubmodule_iff_summable_of_eigenbasis hpos₂ l2NatBasis heig₂ m₁]
    rintro ⟨_, hsum⟩
    exact not_summable_one <| hsum.congr fun n ↦ by
      have hcoord : ⟪m₁, l2NatBasis n⟫_ℝ = w n := by
        rw [real_inner_comm, ← l2NatBasis.repr_apply_apply]; simp [m₁]
      rw [hcoord]
      dsimp only [w]
      rw [Real.sq_sqrt (by dsimp [lam₂]; positivity), div_self (by dsimp [lam₂]; positivity)]
  have hperp : hilbertGaussian m₁ C₂ ⟂ₘ hilbertGaussian 0 C₂ :=
    mutuallySingular_hilbertGaussian_of_sub_notMem_range hpos₂ htc₂
      (by simpa [sub_zero] using hnmem)
  exact ⟨m₁, C₂, hm₁_ne, hpos₂, htc₂, hker₂, hnmem,
    fun heq ↦ heq.not_mutuallySingular (IsProbabilityMeasure.ne_zero _) hperp, hperp⟩

/-- **Singularity from covariance mismatch despite Cameron–Martin mean shift on `ℓ²(ℕ, ℝ)`
(`ex:gfh-l2-witnesses` (iii)).** -/
theorem exists_hilbertGaussian_covMismatch_mutuallySingular_l2Nat :
    let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
    ∃ (m₁ : ℓ^2(ℕ, ℝ)) (C₁ C₂ : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)),
      m₁ ≠ 0 ∧
      C₁.IsPositive ∧ C₁ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₁ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      C₂.IsPositive ∧ C₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        ℓ^2(ℕ, ℝ) ℓ^2(ℕ, ℝ)).finiteSubmodule ∧
      LinearMap.ker (C₂ : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) = ⊥ ∧
      cameronMartinSubmodule C₁ = cameronMartinSubmodule C₂ ∧
      m₁ - 0 ∈ cameronMartinSubmodule C₁ ∧
      C₁ = (2 : ℝ) • C₂ ∧
      ¬ MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) ∧
      ¬ MeasureEquiv (hilbertGaussian m₁ C₁) (hilbertGaussian 0 C₂) ∧
      hilbertGaussian m₁ C₁ ⟂ₘ hilbertGaussian 0 C₂ := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel _; let _ : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  let _ : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let _ : SecondCountableTopology ℓ^2(ℕ, ℝ) := UniformSpace.secondCountable_of_separable _
  let lam₂ : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
  let lam₁ : ℕ → ℝ := fun n ↦ 2 * lam₂ n
  have hsum₁ : Summable fun n ↦ |lam₁ n| := (l2Nat_halfPow_summable.mul_left 2).congr fun n ↦ by
    dsimp only [lam₁, lam₂]; rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
  obtain ⟨hpos₁, htc₁, hker₁, heig₁⟩ := l2Nat_diag_spec lam₁ (fun _ ↦ by positivity) hsum₁
  obtain ⟨hpos₂, htc₂, hker₂, heig₂⟩ :=
    l2Nat_diag_spec lam₂ (fun _ ↦ by positivity) l2Nat_halfPow_summable
  let C₁ := hilbertBasisDiagCLM l2NatBasis lam₁
  let C₂ := hilbertBasisDiagCLM l2NatBasis lam₂
  let m₁ : ℓ^2(ℕ, ℝ) := l2NatBasis 0
  have hm₁_ne : m₁ ≠ 0 := fun h0 ↦ by
    have hn := l2NatBasis.orthonormal.1 0
    rw [show l2NatBasis 0 = 0 from h0, norm_zero] at hn; norm_num at hn
  have hC₁_eq : C₁ = (2 : ℝ) • C₂ := l2Nat_clm_eq_of_basis fun n ↦ by
    rw [smul_apply, heig₁ n, heig₂ n, smul_smul]
  have hrange : cameronMartinSubmodule C₁ = cameronMartinSubmodule C₂ :=
    ((douglas_sqrt_range_eq_tfae hpos₁ hpos₂ hker₁ hker₂).out 1 3).mpr
      (show ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ a • C₁ ≤ C₂ ∧ C₂ ≤ b • C₁ from
        ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by rw [hC₁_eq, smul_smul]; norm_num,
          by rw [hC₁_eq, smul_smul]; norm_num⟩)
  have hm₁_mem : m₁ - 0 ∈ cameronMartinSubmodule C₁ := by
    rw [sub_zero, mem_cameronMartinSubmodule_iff_summable_of_eigenbasis hpos₁ l2NatBasis heig₁ m₁]
    refine ⟨fun n hn ↦ absurd hn (by dsimp [lam₁, lam₂]; positivity), ?_⟩
    rw [show (fun n : ℕ ↦ ⟪m₁, l2NatBasis n⟫_ℝ ^ 2 / lam₁ n) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 by
      ext n; by_cases hn : n = 0
      · subst hn; simp [m₁, l2NatBasis.orthonormal.1 0, lam₁, lam₂]
      · simp [m₁, l2NatBasis.orthonormal.2 (Ne.symm hn), hn]]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  let Γ := (CFC.sqrt C₂).rightFactorThru (CFC.sqrt C₁)
  have hsqrt₁_eq : CFC.sqrt C₁ = √2 • CFC.sqrt C₂ := CFC.sqrt_unique (by
    rw [smul_mul_smul_comm, Real.mul_self_sqrt (by norm_num),
      ContinuousLinearMap.mul_def, cfcSqrt_comp_self hpos₂, hC₁_eq])
    (smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg C₂))
  have hΓ_eq : Γ = (√2 : ℝ)⁻¹ • 1 := by
    dsimp only [Γ]; symm
    rw [← eq_rightFactorThru_cfcSqrt_iff hpos₁ hker₁ hrange.symm.le ((√2 : ℝ)⁻¹ • 1),
      hsqrt₁_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num)), one_smul,
      ← ContinuousLinearMap.mul_def, mul_one]
  have hnot_hs : ¬ (Γ ∘L Γ.adjoint - 1).IsHilbertSchmidt := by
    have hGG : Γ ∘L Γ.adjoint - 1 = (-(1 / 2 : ℝ)) • 1 := by
      rw [hΓ_eq, map_smul, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.mul_def, mul_one, smul_smul,
        ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      ext x; simp only [sub_apply, smul_apply, one_apply_eq_self]
      rw [show (-(1 / 2 : ℝ)) = (2 : ℝ)⁻¹ - 1 by norm_num, sub_smul, one_smul]
    rw [hGG]
    intro hHS
    have h1_hs : (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)).IsHilbertSchmidt := by
      simpa using hHS.smul (-2 : ℝ)
    exact not_summable_one <| (h1_hs.summable_norm_sq_apply l2NatBasis).congr fun n ↦ by
      simp [l2NatBasis.orthonormal.1 n]
  have hnot_centered : ¬ MeasureEquiv (hilbertGaussian 0 C₁) (hilbertGaussian 0 C₂) := by
    have hiff := hilbertGaussian_zero_measureEquiv_iff_douglas_hilbertSchmidt hpos₁ htc₁ hker₁
      hpos₂ htc₂ hker₂
    dsimp only at hiff; rw [hiff]; rintro ⟨_, hHS⟩; exact hnot_hs hHS
  have hnot_equiv : ¬ MeasureEquiv (hilbertGaussian m₁ C₁) (hilbertGaussian 0 C₂) := by
    have hiff := hilbertGaussian_measureEquiv_iff_centered_and_mem_range m₁ 0 hpos₁ htc₁ hker₁
      hpos₂ htc₂ hker₂
    rw [hiff]; rintro ⟨hc, _⟩; exact hnot_centered hc
  have hperp : hilbertGaussian m₁ C₁ ⟂ₘ hilbertGaussian 0 C₂ :=
    (hilbertGaussian_measureEquiv_or_mutuallySingular m₁ 0 hpos₁ htc₁ hker₁ hpos₂ htc₂
      hker₂).resolve_left hnot_equiv
  exact ⟨m₁, C₁, C₂, hm₁_ne, hpos₁, htc₁, hker₁, hpos₂, htc₂, hker₂, hrange, hm₁_mem, hC₁_eq,
    hnot_centered, hnot_equiv, hperp⟩

end Witnesses

end PaperLib.ProbabilityTheory
