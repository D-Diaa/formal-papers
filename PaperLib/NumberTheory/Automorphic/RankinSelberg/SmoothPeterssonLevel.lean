/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothRightDeriv
import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspForm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Petersson Square-Integrability, Nonvanishing Transfer, and Level Independence
-/

public noncomputable section

open AutomorphicForm

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set
open TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix
open scoped MatrixGroups NNReal NumberField nonZeroDivisors Pointwise RestrictedProduct Topology

namespace PaperLib

namespace AutomorphicForm.RankinSelberg

section PeterssonAndLevelIndep
/-- Central-automorphic `(GL_n(F), ω)`-equivariance predicate. -/
@[expose] def IsCentralAutomorphic {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (ω : HeckeCharacter F) (f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) : Prop :=
  (∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom (𝓞 F) F n γ * g) = f g) ∧
    (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
        (ω (QuotientGroup.mk z) : ℂ) * f g)

private lemma isCentralAutomorphic_shift {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ω : HeckeCharacter F} {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hf : IsCentralAutomorphic ω f) (e : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    IsCentralAutomorphic ω (fun g ↦ f (g * e)) :=
  ⟨fun γ g ↦ by
      dsimp only
      rw [mul_assoc, hf.1 γ (g * e)],
    fun z g ↦ by
      dsimp only
      rw [mul_assoc, hf.2 z (g * e)]⟩

/-- Closure of `IsCentralAutomorphic` under subtraction. -/
theorem isCentralAutomorphic_sub {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ω : HeckeCharacter F} {f₁ f₂ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hf₁ : IsCentralAutomorphic ω f₁) (hf₂ : IsCentralAutomorphic ω f₂) :
    IsCentralAutomorphic ω (fun g ↦ f₁ g - f₂ g) :=
  ⟨fun γ g ↦ by
      dsimp only
      rw [hf₁.1 γ g, hf₂.1 γ g],
    fun z g ↦ by
      dsimp only
      rw [hf₁.2 z g, hf₂.2 z g, mul_sub]⟩

/-- Every `smoothCuspForm` satisfies `IsCentralAutomorphic`. -/
theorem isCentralAutomorphic_smoothCuspForm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (x : H) :
    IsCentralAutomorphic ω (smoothCuspForm ω π ψ Kf x) :=
  ⟨smoothCuspForm_rationalGL_mul hπ hψ hKf x, smoothCuspForm_scalar_mul hπ hψ hKf x⟩

/-- Left `projectiveAutomorphicSubgroup`-invariance of `f₁ g * star (f₂ g)` for unitary `ω`. -/
theorem isLeftSubgroupInvariant_mul_star_of_central {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {f₁ f₂ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hf₁ : IsCentralAutomorphic ω f₁) (hf₂ : IsCentralAutomorphic ω f₂) :
    IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
      (fun g ↦ f₁ g * star (f₂ g)) := by
  rw [projectiveAutomorphicSubgroup_def]
  refine IsLeftSubgroupInvariant.sup ?_ ?_
  · rintro _ ⟨z, rfl⟩ g
    dsimp only
    rw [hf₁.2 z g, hf₂.2 z g, star_mul]
    have hnorm1 : ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
      rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero]
    have hunit_z : (ω (QuotientGroup.mk z) : ℂ) * star (ω (QuotientGroup.mk z) : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
        Complex.ofReal_one]
    calc ((ω (QuotientGroup.mk z) : ℂ) * f₁ g) *
          (star (f₂ g) * star (ω (QuotientGroup.mk z) : ℂ))
        = ((ω (QuotientGroup.mk z) : ℂ) * star (ω (QuotientGroup.mk z) : ℂ)) *
            (f₁ g * star (f₂ g)) := by ring
      _ = f₁ g * star (f₂ g) := by rw [hunit_z, one_mul]
  · rintro _ ⟨γ, rfl⟩ g
    dsimp only
    rw [hf₁.1 γ g, hf₂.1 γ g]

/-- Left `projectiveAutomorphicSubgroup`-invariance of `‖f g‖^2` for unitary `ω`. -/
theorem isLeftSubgroupInvariant_norm_sq_of_central {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hf : IsCentralAutomorphic ω f) :
    IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
      (fun g ↦ (‖f g‖ ^ 2 : ℝ)) :=
  isLeftSubgroupInvariant_normSq_of_equivariant hω hf.1 hf.2

lemma continuous_leftCosetEval_of_inv {G β : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace β] [Zero β] {P : Subgroup G} {φ : G → β}
    (hinv : IsLeftSubgroupInvariant P φ) (hcont : Continuous φ) :
    Continuous (leftCosetEval P φ) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    (hcont.congr fun x ↦ (leftCosetEval_mk hinv x).symm)

lemma integrable_mul_and_sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    refine Integrable.mono' ((hf2.add hg2).div_const 2) (hf_m.mul hg_m)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (hg_nn x))]
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hfg_int, ?_⟩
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, g x ^ 2 ∂μ
  let M : ℝ := ∫ x, f x * g x ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hM_nn : 0 ≤ M := integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * M + B := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x - g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2 := by
      funext x
      ring
    have hd1 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg_int.const_mul (2 * t))
    rw [hexp, integral_add hd1 hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  change M ^ 2 ≤ A * B
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_mul]
    have hM0 : M ≤ 0 := by
      by_contra! hM_pos
      have hq := hquad ((B + 1) / (2 * M))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hmul : 2 * ((B + 1) / (2 * M)) * M = B + 1 := by
        field_simp [hM_pos.ne']
      linarith
    have hMeq : M = 0 := le_antisymm hM0 hM_nn
    rw [hMeq]
    norm_num
  · have hq := mul_nonneg hA_pos.le (hquad (M / A))
    have hsimp : A * ((M / A) ^ 2 * A - 2 * (M / A) * M + B) = A * B - M ^ 2 := by
      field_simp [hA_pos.ne']
      ring
    linarith

private lemma complex_polarize_mul_star (a b : ℂ) :
    (((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) -
        ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ))) / 4 = a * star b := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hsq, hsq, hsq, hsq]
  apply Complex.ext
  · simp only [Complex.star_def, add_re, add_im, sub_re, sub_im, mul_re, mul_im, div_ofNat_re,
      ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
    ring
  · simp only [Complex.star_def, add_re, add_im, sub_re, sub_im, mul_re, mul_im, div_ofNat_im,
      ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
    ring

private lemma hilbert_polarize_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) :
    (((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (((‖u + Complex.I • v‖ ^ 2 : ℝ) : ℂ) -
        ((‖u - Complex.I • v‖ ^ 2 : ℝ) : ℂ))) / 4 = ⟪v, u⟫_ℂ := by
  have hsq : ∀ w : H, ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := fun w ↦ by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
  rw [hsq, hsq, hsq, hsq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hlin : ((⟪u, u⟫_ℂ + ⟪v, u⟫_ℂ + (⟪u, v⟫_ℂ + ⟪v, v⟫_ℂ) -
        (⟪u, u⟫_ℂ - ⟪v, u⟫_ℂ - (⟪u, v⟫_ℂ - ⟪v, v⟫_ℂ)) +
      Complex.I * ((⟪u, u⟫_ℂ + -Complex.I * ⟪v, u⟫_ℂ +
          Complex.I * (⟪u, v⟫_ℂ + -Complex.I * ⟪v, v⟫_ℂ)) -
        (⟪u, u⟫_ℂ - -Complex.I * ⟪v, u⟫_ℂ -
          Complex.I * (⟪u, v⟫_ℂ - -Complex.I * ⟪v, v⟫_ℂ)))) / 4) =
      (2 * ⟪v, u⟫_ℂ + 2 * ⟪u, v⟫_ℂ +
        2 * (Complex.I * Complex.I) * (⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ)) / 4 := by ring
  rw [hlin, hI]
  ring

/-- Continuity, inner-product formula, and compact-fixed integral reduction for the smoothing
operator $T_{\psi, K_f}$. -/
theorem archCompactSmoothOp_inner_and_fixed {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf) :
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    Continuous (archCompactSmoothOp π ψ Kf) ∧
    (∀ (v x : H),
      ⟪v, archCompactSmoothOp π ψ Kf x⟫_ℂ =
        ∫ A in tsupport ψ, ψ A * (∫ kf, ⟪v, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
          glOfFiniteAdele F n kf) x⟫_ℂ ∂openCompactProbMeasure Kf)
          ∂(Measure.addHaar : Measure (ArchMixedMat F n))) ∧
    (∀ x : H, (∀ k ∈ Kf, π (glOfFiniteAdele F n k) x = x) →
      archCompactSmoothOp π ψ Kf x =
        ∫ A, ψ A • π (glOfInfiniteAdele F n (archMixedToInfGL A)) x
          ∂(Measure.addHaar : Measure (ArchMixedMat F n))) := by
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_scf F n
  have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
    ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  rcases hπ with ⟨_, _, hunit, hsc, _, _, _, _⟩
  have hu := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  obtain ⟨hψ_cd, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hψ_loc' : tsupport ψ ⊆ archGLLocus F n :=
    fun A hA ↦ mem_archGLLocus_iff.mpr (hψ_loc A hA)
  let νK := openCompactProbMeasure Kf
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  have hint_fin : ∀ (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) (x : H),
      Integrable (fun kf : G_fin ↦ π (g₀ * glOfFiniteAdele F n kf) x) νK := by
    intro g₀ x
    have hc : Continuous (fun kf : G_fin ↦ π (g₀ * glOfFiniteAdele F n kf) x) :=
      (hsc x).comp (continuous_const.mul (continuous_glOfFiniteAdele F n))
    exact Integrable.mono' (integrable_const ‖x‖) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun kf ↦ (hu.norm_map _ x).le)
  let vK : H → H := fun x ↦ ∫ kf : G_fin, π (glOfFiniteAdele F n kf) x ∂νK
  have hvK_eq : ∀ (A : ArchMixedMat F n) (x : H),
      (∫ kf : G_fin, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
        glOfFiniteAdele F n kf) x ∂νK) =
      π (glOfInfiniteAdele F n (archMixedToInfGL A)) (vK x) := by
    intro A x
    have hf1 : (fun kf : G_fin ↦ π (glOfInfiniteAdele F n (archMixedToInfGL A) *
        glOfFiniteAdele F n kf) x) =
        fun kf ↦ (π (glOfInfiniteAdele F n (archMixedToInfGL A)))
          (π (glOfFiniteAdele F n kf) x) := by
      funext kf
      rw [map_mul]
      rfl
    have hint1 : Integrable (fun kf : G_fin ↦ π (glOfFiniteAdele F n kf) x) νK := by
      simpa only [one_mul] using hint_fin 1 x
    rw [hf1, (π (glOfInfiniteAdele F n (archMixedToInfGL A))).integral_comp_comm hint1]
  have hvK_norm : ∀ x : H, ‖vK x‖ ≤ ‖x‖ := by
    intro x
    calc ‖∫ kf : G_fin, π (glOfFiniteAdele F n kf) x ∂νK‖
        ≤ ∫ kf : G_fin, ‖π (glOfFiniteAdele F n kf) x‖ ∂νK := norm_integral_le_integral_norm _
      _ = ∫ _ : G_fin, ‖x‖ ∂νK :=
          integral_congr_ae (Filter.Eventually.of_forall fun kf ↦ hu.norm_map _ x)
      _ = ‖x‖ := by
          rw [integral_const, Measure.real, openCompactProbMeasure_univ_eq_one hKf,
            ENNReal.toReal_one, one_smul]
  have hint_vK : ∀ v : H, Integrable
      (fun A : ArchMixedMat F n ↦ ψ A • π (glOfInfiniteAdele F n (archMixedToInfGL A)) v) μinf :=
    fun v ↦ (continuous_smul_of_tsupport_subset_open (isOpen_archGLLocus F n) hψ_cont hψ_loc'
      ((hsc v).continuousOn.comp ((continuous_glOfInfiniteAdele F n).continuousOn.comp
        continuousOn_archMixedToInfGL (mapsTo_univ _ _)) (mapsTo_univ _ _))
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψ_supp fun A hA ↦
          subset_tsupport ψ fun h0 ↦ hA (by simp [h0])))
  have hint_arch : ∀ x : H,
      Integrable (fun A : ArchMixedMat F n ↦
        ψ A • (∫ kf : G_fin, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
          glOfFiniteAdele F n kf) x ∂νK)) μinf := fun x ↦
    (funext fun A ↦ congrArg (ψ A • ·) (hvK_eq A x)) ▸ hint_vK (vK x)
  have hψ_norm_int : Integrable (fun A : ArchMixedMat F n ↦ ‖ψ A‖) μinf :=
    (continuous_norm.comp hψ_cont).integrable_of_hasCompactSupport hψ_supp.norm
  let M_op : ℝ := ∫ A, ‖ψ A‖ ∂μinf
  have hT_vK : ∀ x : H, archCompactSmoothOp π ψ Kf x =
      ∫ A, ψ A • π (glOfInfiniteAdele F n (archMixedToInfGL A)) (vK x) ∂μinf := fun x ↦ by
    rw [archCompactSmoothOp_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun A ↦ congrArg (ψ A • ·) (hvK_eq A x))
  have hvK_add : ∀ x y : H, vK (x + y) = vK x + vK y := fun x y ↦ by
    dsimp only [vK]
    simp_rw [map_add]
    exact integral_add (by simpa only [one_mul] using hint_fin 1 x)
      (by simpa only [one_mul] using hint_fin 1 y)
  have hT_add : ∀ x y : H, archCompactSmoothOp π ψ Kf (x + y) =
      archCompactSmoothOp π ψ Kf x + archCompactSmoothOp π ψ Kf y := fun x y ↦ by
    rw [hT_vK, hT_vK, hT_vK, hvK_add, ← integral_add (hint_vK (vK x)) (hint_vK (vK y))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun A ↦ by simp [smul_add])
  have hT_smul : ∀ (c : ℂ) (x : H),
      archCompactSmoothOp π ψ Kf (c • x) = c • archCompactSmoothOp π ψ Kf x := fun c x ↦ by
    have hvK_sm : vK (c • x) = c • vK x := by
      dsimp only [vK]
      simp_rw [ContinuousLinearMap.map_smul]
      exact integral_smul c _
    rw [hT_vK, hT_vK, hvK_sm, ← integral_smul c (fun A ↦
      ψ A • π (glOfInfiniteAdele F n (archMixedToInfGL A)) (vK x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    exact (congrArg (fun w : H ↦ ψ A • w)
      (map_smul (π (glOfInfiniteAdele F n (archMixedToInfGL A))) c (vK x))).trans
      (smul_comm (ψ A) c _)
  have hT_bound : ∀ x : H, ‖archCompactSmoothOp π ψ Kf x‖ ≤ M_op * ‖x‖ := by
    intro x
    rw [archCompactSmoothOp_def]
    calc ‖∫ A, ψ A • (∫ kf : G_fin, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf) x ∂νK) ∂μinf‖
        ≤ ∫ A, ‖ψ A • (∫ kf : G_fin, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf) x ∂νK)‖ ∂μinf := norm_integral_le_integral_norm _
      _ ≤ ∫ A, (‖ψ A‖ * ‖x‖) ∂μinf := by
          refine integral_mono (hint_arch x).norm (hψ_norm_int.mul_const ‖x‖) fun A ↦ ?_
          rw [hvK_eq A x, norm_smul, hu.norm_map]
          exact mul_le_mul_of_nonneg_left (hvK_norm x) (norm_nonneg (ψ A))
      _ = M_op * ‖x‖ := integral_mul_const ‖x‖ _
  let T_clm : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := archCompactSmoothOp π ψ Kf
        map_add' := hT_add
        map_smul' := hT_smul }
      M_op hT_bound
  refine ⟨T_clm.continuous, fun v x ↦ ?_, fun x hx_fix ↦ ?_⟩
  · let Lv : H →L[ℂ] ℂ := InnerProductSpace.toDualMap ℂ H v
    change Lv (archCompactSmoothOp π ψ Kf x) = _
    rw [archCompactSmoothOp_def, ← Lv.integral_comp_comm (hint_arch x)]
    have hsupp : (∫ A, Lv (ψ A • (∫ kf : G_fin,
          π (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf) x ∂νK)) ∂μinf) =
        ∫ A in tsupport ψ, Lv (ψ A • (∫ kf : G_fin,
          π (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf) x ∂νK)) ∂μinf := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport hA, zero_smul, map_zero]
    rw [hsupp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only
    rw [Lv.map_smul, smul_eq_mul, ← Lv.integral_comp_comm (hint_fin _ x)]
    rfl
  · rw [archCompactSmoothOp_def]
    have hae_K : ∀ᵐ kf ∂νK, kf ∈ (Kf : Set G_fin) := by
      rw [ae_iff]
      exact openCompactProbMeasure_compl_eq_zero hKf
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only
    congr 1
    calc (∫ kf : G_fin, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf) x ∂νK)
        = ∫ _ : G_fin, π (glOfInfiniteAdele F n (archMixedToInfGL A)) x ∂νK := by
          refine integral_congr_ae (hae_K.mono fun kf hkf ↦ ?_)
          dsimp only
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx_fix kf hkf]
      _ = π (glOfInfiniteAdele F n (archMixedToInfGL A)) x := by
          rw [integral_const, Measure.real, openCompactProbMeasure_univ_eq_one hKf,
            ENNReal.toReal_one, one_smul]

/-- Dense automorphic model realization $(W_0, \iota_0, \mu_{Q_0}, C_0)$ equipped with Fatou $L^2$
approximation bounds for `smoothCuspForm` against model vectors and across distinct smoothing
data. -/
theorem exists_model_petersson_bounds_smoothCuspForm {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    ∃ (μQ₀ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
          (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
      (W₀ : Submodule ℂ H)
      (ι₀ : W₀ →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
      (C₀ : ℝ),
      let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
        borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      0 < C₀ ∧
      Measure.IsOpenPosMeasure μQ₀ ∧
      IsFiniteMeasure μQ₀ ∧
      IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F n) μQ₀ ∧
      Dense (W₀ : Set H) ∧
      (∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W₀), π g w.1 ∈ W₀) ∧
      (∀ (w : W₀) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W₀),
        ι₀ ⟨π h w.1, hw'⟩ g = ι₀ w (g * h)) ∧
      (∀ w : W₀, Continuous (ι₀ w) ∧
        (∀ γ : GL (Fin n) F, ∀ g, ι₀ w (rationalGLHom (𝓞 F) F n γ * g) = ι₀ w g) ∧
        (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
          ι₀ w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
            (ω (QuotientGroup.mk z) : ℂ) * ι₀ w g) ∧
        Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
          (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ))) μQ₀ ∧
        (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
          (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z ∂μQ₀) = C₀ * ‖w.1‖ ^ 2) ∧
      (∀ {ψ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ψ →
        ∀ {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}, IsOpenCompactSubgroup Kf →
        ∀ (x : H) (v : W₀),
          Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
            (fun g ↦ (‖smoothCuspForm ω π ψ Kf x g - ι₀ v g‖ ^ 2 : ℝ))) μQ₀ ∧
          (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
            (fun g ↦ (‖smoothCuspForm ω π ψ Kf x g - ι₀ v g‖ ^ 2 : ℝ)) z ∂μQ₀) ≤
            C₀ * ‖archCompactSmoothOp π ψ Kf x - v.1‖ ^ 2) ∧
      (∀ {ψ₁ ψ₂ : ArchMixedMat F n → ℂ},
        IsAdmissibleArchBump ψ₁ → IsAdmissibleArchBump ψ₂ →
        ∀ {Kf₁ Kf₂ : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))},
          IsOpenCompactSubgroup Kf₁ → IsOpenCompactSubgroup Kf₂ →
        ∀ x : H,
          Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
            (fun g ↦ (‖smoothCuspForm ω π ψ₁ Kf₁ x g -
              smoothCuspForm ω π ψ₂ Kf₂ x g‖ ^ 2 : ℝ))) μQ₀ ∧
          (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
            (fun g ↦ (‖smoothCuspForm ω π ψ₁ Kf₁ x g -
              smoothCuspForm ω π ψ₂ Kf₂ x g‖ ^ 2 : ℝ)) z ∂μQ₀) ≤
            C₀ * ‖archCompactSmoothOp π ψ₁ Kf₁ x - archCompactSmoothOp π ψ₂ Kf₂ x‖ ^ 2) := by
  have hω : ω.shift = 0 := hπ.2.1
  obtain ⟨μQ₀, W₀, ι₀, C₀, hC₀, hposQ, hfinQ, hinvQ, hdense, hW_inv, hι_rt, hι_props, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  have _ : SecondCountableTopology ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_scf F n
  have hι_cent : ∀ w : W₀, IsCentralAutomorphic ω (ι₀ w) :=
    fun w ↦ ⟨(hι_props w).2.1, (hι_props w).2.2.1⟩
  have hopen_Q : IsOpenMap (Quotient.mk (QuotientGroup.rightRel H_proj)) := by
    intro U hU
    rw [isOpen_coinduced]
    have hpre : Quotient.mk (QuotientGroup.rightRel H_proj) ⁻¹'
        (Quotient.mk (QuotientGroup.rightRel H_proj) '' U) =
        ⋃ p : H_proj, (p.1 * ·) '' U := by
      ext g₀
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      exact ⟨fun ⟨v₀, hvU, hrel⟩ ↦
        ⟨⟨g₀ * v₀⁻¹, (QuotientGroup.rightRel_apply).mp (Quotient.exact hrel)⟩,
          v₀, hvU, inv_mul_cancel_right g₀ v₀⟩,
        fun ⟨p, v₀, hvU, hpg⟩ ↦ hpg ▸ ⟨v₀, hvU, Quotient.sound <| by
          change QuotientGroup.rightRel H_proj v₀ (p.1 * v₀)
          rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
          exact p.2⟩⟩
    change IsOpen (Quotient.mk (QuotientGroup.rightRel H_proj) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel H_proj) '' U))
    rw [hpre]
    exact isOpen_iUnion fun p ↦ (Homeomorph.mulLeft p.1).isOpenMap U hU
  have hae_rhs_supp : ∀ (ψ : ArchMixedMat F n → ℂ) {Kf : Subgroup G_fin},
      IsOpenCompactSubgroup Kf →
      ∀ᵐ r ∂((Measure.addHaar.restrict (tsupport ψ)).prod (openCompactProbMeasure Kf)),
        r ∈ tsupport ψ ×ˢ (Kf : Set G_fin) := by
    intro ψ Kf hKf
    have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
      ⟨openCompactProbMeasure_univ_eq_one hKf⟩
    rw [ae_iff]
    refine measure_mono_null
      (t := ((tsupport ψ)ᶜ ×ˢ (Set.univ : Set G_fin)) ∪
        ((Set.univ : Set (ArchMixedMat F n)) ×ˢ (Kf : Set G_fin)ᶜ))
      (fun r hr ↦ by
        by_cases h1 : r.1 ∈ tsupport ψ
        · exact Or.inr ⟨trivial, fun h2 ↦ hr ⟨h1, h2⟩⟩
        · exact Or.inl ⟨h1, trivial⟩)
      (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod,
        Measure.restrict_apply (isClosed_tsupport ψ).isOpen_compl.measurableSet,
        Set.compl_inter_self, measure_empty, zero_mul]
    · rw [Measure.prod_prod, openCompactProbMeasure_compl_eq_zero hKf, mul_zero]
  have hpair_W₀ : ∀ u v : W₀,
      Integrable (leftCosetEval H_proj (fun g ↦ ι₀ u g * star (ι₀ v g))) μQ₀ ∧
      (∫ z, leftCosetEval H_proj (fun g ↦ ι₀ u g * star (ι₀ v g)) z ∂μQ₀) =
        (C₀ : ℂ) * ⟪v.1, u.1⟫_ℂ := by
    intro u v
    have hinv_uv := isLeftSubgroupInvariant_mul_star_of_central hω (hι_cent u) (hι_cent v)
    have hc_uv : Continuous (leftCosetEval H_proj (fun g ↦ ι₀ u g * star (ι₀ v g))) :=
      continuous_leftCosetEval_of_inv hinv_uv
        ((hι_props u).1.mul (continuous_star.comp (hι_props v).1))
    have hint_uv : Integrable (leftCosetEval H_proj (fun g ↦ ι₀ u g * star (ι₀ v g))) μQ₀ := by
      refine Integrable.mono' (((hι_props u).2.2.2.2.1.add (hι_props v).2.2.2.2.1).div_const 2)
        hc_uv.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
      refine Quotient.inductionOn z fun g ↦ ?_
      dsimp only [Pi.add_apply]
      rw [leftCosetEval_mk hinv_uv g,
        leftCosetEval_mk (hι_props u).2.2.2.1 g, leftCosetEval_mk (hι_props v).2.2.2.1 g,
        norm_mul, norm_star]
      nlinarith [sq_nonneg (‖ι₀ u g‖ - ‖ι₀ v g‖)]
    refine ⟨hint_uv, ?_⟩
    have hc_ofReal : ∀ w : W₀,
        Integrable (fun z : Q ↦
          ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z : ℝ) : ℂ)) μQ₀ ∧
        (∫ z : Q, ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) ∂μQ₀) =
          (C₀ : ℂ) * ((‖w.1‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      refine ⟨Complex.ofRealCLM.integrable_comp (hι_props w).2.2.2.2.1, ?_⟩
      change (∫ z : Q, Complex.ofRealCLM
        (leftCosetEval H_proj (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z) ∂μQ₀) = _
      rw [Complex.ofRealCLM.integral_comp_comm (hι_props w).2.2.2.2.1]
      change ((∫ z, leftCosetEval H_proj (fun g ↦ (‖ι₀ w g‖ ^ 2 : ℝ)) z ∂μQ₀ : ℝ) : ℂ) = _
      rw [(hι_props w).2.2.2.2.2, Complex.ofReal_mul]
    let w₁ : W₀ := u + v
    let w₂ : W₀ := u - v
    let w₃ : W₀ := u + Complex.I • v
    let w₄ : W₀ := u - Complex.I • v
    have hpt : leftCosetEval H_proj (fun g ↦ ι₀ u g * star (ι₀ v g)) =
        fun z : Q ↦
          (((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₁ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) -
            ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₂ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) +
            Complex.I * (((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₃ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) -
              ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₄ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ))) / 4 := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      rw [leftCosetEval_mk hinv_uv g,
        leftCosetEval_mk (hι_props w₁).2.2.2.1 g, leftCosetEval_mk (hι_props w₂).2.2.2.1 g,
        leftCosetEval_mk (hι_props w₃).2.2.2.1 g, leftCosetEval_mk (hι_props w₄).2.2.2.1 g]
      have hw₁ : ι₀ w₁ g = ι₀ u g + ι₀ v g := by simp [w₁]
      have hw₂ : ι₀ w₂ g = ι₀ u g - ι₀ v g := by simp [w₂]
      have hw₃ : ι₀ w₃ g = ι₀ u g + Complex.I * ι₀ v g := by simp [w₃]
      have hw₄ : ι₀ w₄ g = ι₀ u g - Complex.I * ι₀ v g := by simp [w₄]
      rw [hw₁, hw₂, hw₃, hw₄, complex_polarize_mul_star]
    have hd12 : Integrable (fun z : Q ↦
        ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₁ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) -
          ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₂ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ)) μQ₀ :=
      (hc_ofReal w₁).1.sub (hc_ofReal w₂).1
    have hd34 : Integrable (fun z : Q ↦
        ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₃ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ) -
          ((leftCosetEval H_proj (fun g ↦ (‖ι₀ w₄ g‖ ^ 2 : ℝ)) z : ℝ) : ℂ)) μQ₀ :=
      (hc_ofReal w₃).1.sub (hc_ofReal w₄).1
    rw [hpt, integral_div 4,
      integral_add hd12 (hd34.const_mul Complex.I),
      integral_sub (hc_ofReal w₁).1 (hc_ofReal w₂).1,
      integral_const_mul Complex.I,
      integral_sub (hc_ofReal w₃).1 (hc_ofReal w₄).1,
      (hc_ofReal w₁).2, (hc_ofReal w₂).2, (hc_ofReal w₃).2, (hc_ofReal w₄).2]
    have hlin : (((C₀ : ℂ) * ((‖w₁.1‖ ^ 2 : ℝ) : ℂ) - (C₀ : ℂ) * ((‖w₂.1‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((C₀ : ℂ) * ((‖w₃.1‖ ^ 2 : ℝ) : ℂ) -
          (C₀ : ℂ) * ((‖w₄.1‖ ^ 2 : ℝ) : ℂ))) / 4) =
        (C₀ : ℂ) * ((((‖u.1 + v.1‖ ^ 2 : ℝ) : ℂ) - ((‖u.1 - v.1‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * (((‖u.1 + Complex.I • v.1‖ ^ 2 : ℝ) : ℂ) -
            ((‖u.1 - Complex.I • v.1‖ ^ 2 : ℝ) : ℂ))) / 4) := by
      simp only [w₁, w₂, w₃, w₄, Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul]
      ring
    rw [hlin, hilbert_polarize_inner]
  have hshift_norm : ∀ (u : W₀) (e : G),
      Integrable (leftCosetEval H_proj (fun g ↦ (‖ι₀ u (g * e)‖ ^ 2 : ℝ))) μQ₀ ∧
      (∫ z, leftCosetEval H_proj (fun g ↦ (‖ι₀ u (g * e)‖ ^ 2 : ℝ)) z ∂μQ₀) = C₀ * ‖u.1‖ ^ 2 := by
    intro u e
    let ue : W₀ := ⟨π e u.1, hW_inv e u⟩
    have hue_eq : (fun g ↦ (‖ι₀ u (g * e)‖ ^ 2 : ℝ)) = fun g ↦ (‖ι₀ ue g‖ ^ 2 : ℝ) := by
      funext g
      rw [← hι_rt u e g (hW_inv e u)]
    have hu_unit := ((ContRepresentation.isUnitary_iff_mem_unitary π).mpr hπ.2.2.1).norm_map e u.1
    rw [hue_eq]
    refine ⟨(hι_props ue).2.2.2.2.1, ?_⟩
    rw [(hι_props ue).2.2.2.2.2]
    dsimp only [ue]
    rw [hu_unit]
  have hfub_swap : ∀ {ψ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ψ →
      ∀ {Kf : Subgroup G_fin}, IsOpenCompactSubgroup Kf →
      ∀ (u : W₀) (Φ : G → ℂ), Continuous Φ → IsCentralAutomorphic ω Φ →
        Integrable (leftCosetEval H_proj (fun g ↦ (‖Φ g‖ ^ 2 : ℝ))) μQ₀ →
        Integrable (leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (Φ g))) μQ₀ ∧
        (∫ z, leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (Φ g)) z ∂μQ₀) =
          ∫ A in tsupport ψ, ψ A * (∫ kf,
            (∫ z, leftCosetEval H_proj (fun g ↦
              ι₀ u (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
                glOfFiniteAdele F n kf)) * star (Φ g)) z ∂μQ₀)
            ∂openCompactProbMeasure Kf)
            ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := by
    intro ψ hψ Kf hKf u Φ hΦ_cont hΦ_cent hΦ_int2
    obtain ⟨hψ_cd, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
    have hψ_cont : Continuous ψ := hψ_cd.continuous
    have hψ_loc' : tsupport ψ ⊆ archGLLocus F n :=
      fun A hA ↦ mem_archGLLocus_iff.mpr (hψ_loc A hA)
    have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
      ⟨openCompactProbMeasure_univ_eq_one hKf⟩
    let μK_arch : Measure (ArchMixedMat F n) := Measure.addHaar.restrict (tsupport ψ)
    have _ : IsFiniteMeasure μK_arch :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact hψ_supp.measure_lt_top⟩
    let μ_rhs : Measure (ArchMixedMat F n × G_fin) := μK_arch.prod (openCompactProbMeasure Kf)
    let e_el : ArchMixedMat F n × G_fin → G := fun r ↦
      glOfInfiniteAdele F n (archMixedToInfGL r.1) * glOfFiniteAdele F n r.2
    have hinv_FΦ := isLeftSubgroupInvariant_mul_star_of_central hω
      (isCentralAutomorphic_smoothCuspForm hπ hψ hKf u.1) hΦ_cent
    have hc_FΦ : Continuous (leftCosetEval H_proj
        (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (Φ g))) :=
      continuous_leftCosetEval_of_inv hinv_FΦ
        ((continuous_smoothCuspForm hπ hψ hKf u.1).mul (continuous_star.comp hΦ_cont))
    let K_all : Q × (ArchMixedMat F n × G_fin) → ℂ := fun p ↦
      ψ p.2.1 * leftCosetEval H_proj (fun g ↦ ι₀ u (g * e_el p.2) * star (Φ g)) p.1
    have hK_cont : Continuous K_all := by
      let qMap : G × (ArchMixedMat F n × G_fin) → Q × (ArchMixedMat F n × G_fin) :=
        Prod.map (Quotient.mk (QuotientGroup.rightRel H_proj)) id
      have hq_open : IsOpenMap qMap := hopen_Q.prodMap IsOpenMap.id
      have hq_surj : Function.Surjective qMap :=
        Quotient.mk_surjective.prodMap Function.surjective_id
      rw [hq_open.isQuotientMap (continuous_quot_mk.prodMap continuous_id) hq_surj
        |>.continuous_iff]
      have hcomp_eq : K_all ∘ qMap = fun p : G × (ArchMixedMat F n × G_fin) ↦
          ψ p.2.1 • (ι₀ u (p.1 * e_el p.2) * star (Φ p.1)) := by
        funext ⟨g₀, r₀⟩
        dsimp only [Function.comp_apply, K_all, qMap, Prod.map_apply, id_eq, smul_eq_mul]
        rw [leftCosetEval_mk
          (isLeftSubgroupInvariant_mul_star_of_central hω
            (isCentralAutomorphic_shift (hι_cent u) (e_el r₀)) hΦ_cent) g₀]
      rw [hcomp_eq]
      let U_gl : Set (G × (ArchMixedMat F n × G_fin)) :=
        Set.univ ×ˢ (archGLLocus F n ×ˢ Set.univ)
      have hU_open : IsOpen U_gl :=
        isOpen_univ.prod ((isOpen_archGLLocus F n).prod isOpen_univ)
      have hsupp_sub : tsupport (fun p : G × (ArchMixedMat F n × G_fin) ↦ ψ p.2.1) ⊆ U_gl := by
        refine (tsupport_comp_subset_preimage ψ
          (f := fun p : G × (ArchMixedMat F n × G_fin) ↦ p.2.1)
          (continuous_fst.comp continuous_snd)).trans ?_
        intro p hp
        exact ⟨trivial, hψ_loc' hp, trivial⟩
      have hcOn : ContinuousOn
          (fun p : G × (ArchMixedMat F n × G_fin) ↦ ι₀ u (p.1 * e_el p.2) * star (Φ p.1)) U_gl :=
        ((hι_props u).1.continuousOn.comp
          (continuous_fst.continuousOn.mul (ContinuousOn.mul
            ((continuous_glOfInfiniteAdele F n).continuousOn.comp
              (continuousOn_archMixedToInfGL.comp
                (continuous_fst.comp continuous_snd).continuousOn
                fun _ hq ↦ (Set.mem_prod.mp (Set.mem_prod.mp hq).2).1)
              (mapsTo_univ _ _))
            ((continuous_glOfFiniteAdele F n).comp
              (continuous_snd.comp continuous_snd)).continuousOn))
          (mapsTo_univ _ _)).mul ((continuous_star.comp hΦ_cont).comp continuous_fst).continuousOn
      exact continuous_smul_of_tsupport_subset_open hU_open
        (hψ_cont.comp (continuous_fst.comp continuous_snd)) hsupp_sub hcOn
    obtain ⟨M₀, hM₀⟩ := hψ_supp.bddAbove_image (continuous_norm.comp hψ_cont).continuousOn
    let M_ψ : ℝ := max M₀ 0
    have hψ_le : ∀ A : ArchMixedMat F n, ‖ψ A‖ ≤ M_ψ := by
      intro A
      by_cases hA : A ∈ tsupport ψ
      · exact (hM₀ ⟨A, hA, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hA, norm_zero]
        exact le_max_right _ _
    let B_Φ : ℝ := ∫ z, leftCosetEval H_proj (fun g ↦ (‖Φ g‖ ^ 2 : ℝ)) z ∂μQ₀
    have hslice_Q : ∀ r : ArchMixedMat F n × G_fin,
        Integrable (fun z : Q ↦ K_all (z, r)) μQ₀ ∧
        (∫ z : Q, ‖K_all (z, r)‖ ∂μQ₀) ≤ M_ψ * ((C₀ * ‖u.1‖ ^ 2 + B_Φ) / 2) := by
      intro r
      have hinv_r := isLeftSubgroupInvariant_mul_star_of_central hω
        (isCentralAutomorphic_shift (hι_cent u) (e_el r)) hΦ_cent
      have hinv_Φ2 := isLeftSubgroupInvariant_norm_sq_of_central hω hΦ_cent
      have hinv_ur2 := isLeftSubgroupInvariant_norm_sq_of_central hω
        (isCentralAutomorphic_shift (hι_cent u) (e_el r))
      let dom_r : Q → ℝ := fun z ↦
        M_ψ * ((leftCosetEval H_proj (fun g ↦ (‖ι₀ u (g * e_el r)‖ ^ 2 : ℝ)) z +
          leftCosetEval H_proj (fun g ↦ (‖Φ g‖ ^ 2 : ℝ)) z) / 2)
      have hdom_int : Integrable dom_r μQ₀ :=
        (((hshift_norm u (e_el r)).1.add hΦ_int2).div_const 2).const_mul M_ψ
      have hpt_le : ∀ z : Q, ‖K_all (z, r)‖ ≤ dom_r z := by
        intro z
        refine Quotient.inductionOn z fun g ↦ ?_
        dsimp only [K_all, dom_r]
        rw [leftCosetEval_mk hinv_r g, leftCosetEval_mk hinv_ur2 g, leftCosetEval_mk hinv_Φ2 g,
          norm_mul, norm_mul, norm_star]
        have h1 : ‖ι₀ u (g * e_el r)‖ * ‖Φ g‖ ≤
            (‖ι₀ u (g * e_el r)‖ ^ 2 + ‖Φ g‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖ι₀ u (g * e_el r)‖ - ‖Φ g‖)]
        have h2 : 0 ≤ ‖ι₀ u (g * e_el r)‖ * ‖Φ g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc ‖ψ r.1‖ * (‖ι₀ u (g * e_el r)‖ * ‖Φ g‖)
            ≤ M_ψ * (‖ι₀ u (g * e_el r)‖ * ‖Φ g‖) := mul_le_mul_of_nonneg_right (hψ_le r.1) h2
          _ ≤ M_ψ * ((‖ι₀ u (g * e_el r)‖ ^ 2 + ‖Φ g‖ ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      have hint_z : Integrable (fun z : Q ↦ K_all (z, r)) μQ₀ :=
        Integrable.mono' hdom_int
          (hK_cont.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
          (Filter.Eventually.of_forall hpt_le)
      refine ⟨hint_z, ?_⟩
      calc (∫ z : Q, ‖K_all (z, r)‖ ∂μQ₀)
          ≤ ∫ z : Q, dom_r z ∂μQ₀ := integral_mono hint_z.norm hdom_int hpt_le
        _ = M_ψ * ((C₀ * ‖u.1‖ ^ 2 + B_Φ) / 2) := by
            dsimp only [dom_r]
            rw [integral_const_mul, integral_div 2,
              integral_add (hshift_norm u (e_el r)).1 hΦ_int2, (hshift_norm u (e_el r)).2]
    have hK_meas : AEStronglyMeasurable K_all (μQ₀.prod μ_rhs) :=
      hK_cont.measurable.aestronglyMeasurable
    have hK_int : Integrable K_all (μQ₀.prod μ_rhs) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨Filter.Eventually.of_forall fun r ↦ (hslice_Q r).1, ?_⟩
      refine Integrable.mono'
        (integrable_const (M_ψ * ((C₀ * ‖u.1‖ ^ 2 + B_Φ) / 2)))
        hK_meas.prod_swap.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ norm_nonneg (K_all (z, r)))]
      exact (hslice_Q r).2
    have hpt_z : ∀ z : Q,
        Integrable (fun r ↦ K_all (z, r)) μ_rhs ∧
        leftCosetEval H_proj (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (Φ g)) z =
          ∫ r, K_all (z, r) ∂μ_rhs := by
      intro z
      obtain ⟨g, rfl⟩ := Quotient.exists_rep z
      have hK_g : ∀ r : ArchMixedMat F n × G_fin,
          K_all (Quotient.mk (QuotientGroup.rightRel H_proj) g, r) =
            ψ r.1 * (ι₀ u (g * e_el r) * star (Φ g)) := by
        intro r
        dsimp only [K_all]
        rw [leftCosetEval_mk
          (isLeftSubgroupInvariant_mul_star_of_central hω
            (isCentralAutomorphic_shift (hι_cent u) (e_el r)) hΦ_cent) g]
      have hc_r : Continuous (fun r ↦ K_all (Quotient.mk (QuotientGroup.rightRel H_proj) g, r)) :=
        hK_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨_, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
      obtain ⟨M_g, hM_g⟩ := (hψ_supp.prod hKf_comp).bddAbove_image
        (continuous_norm.comp hc_r).continuousOn
      have hint_r : Integrable
          (fun r ↦ K_all (Quotient.mk (QuotientGroup.rightRel H_proj) g, r)) μ_rhs :=
        Integrable.mono' (integrable_const (max M_g 0)) hc_r.measurable.aestronglyMeasurable
          ((hae_rhs_supp ψ hKf).mono fun r hr ↦ (hM_g ⟨r, hr, rfl⟩).trans (le_max_left _ _))
      refine ⟨hint_r, ?_⟩
      change leftCosetEval H_proj (fun x ↦ smoothCuspForm ω π ψ Kf u.1 x * star (Φ x)) ⟦g⟧ =
        ∫ r, K_all (Quotient.mk (QuotientGroup.rightRel H_proj) g, r)
          ∂(μK_arch.prod (openCompactProbMeasure Kf))
      dsimp only [μ_rhs] at hint_r
      rw [leftCosetEval_mk hinv_FΦ g, (hmodel hψ hKf).2 u g,
        MeasureTheory.integral_prod _ hint_r]
      simp_rw [hK_g]
      dsimp only [μK_arch, e_el]
      have hsupp_g : (∫ A, ψ A * (∫ kf, ι₀ u (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf)) ∂openCompactProbMeasure Kf)
            ∂(Measure.addHaar : Measure (ArchMixedMat F n))) =
          ∫ A in tsupport ψ, ψ A * (∫ kf, ι₀ u (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf)) ∂openCompactProbMeasure Kf)
            ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport hA, zero_mul]
      rw [hsupp_g, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
      dsimp only
      rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
    have hint_lhs : Integrable (leftCosetEval H_proj
        (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (Φ g))) μQ₀ := by
      refine Integrable.mono' hK_int.integral_norm_prod_left
        hc_FΦ.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [(hpt_z z).2]
      exact norm_integral_le_integral_norm _
    refine ⟨hint_lhs, ?_⟩
    have hlhs_eq : (∫ z, leftCosetEval H_proj
        (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (Φ g)) z ∂μQ₀) =
        ∫ z, (∫ r, K_all (z, r) ∂μ_rhs) ∂μQ₀ :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (hpt_z z).2)
    rw [hlhs_eq, MeasureTheory.integral_integral_swap hK_int]
    have houter_int : Integrable (fun r ↦ ∫ z, K_all (z, r) ∂μQ₀)
        (μK_arch.prod (openCompactProbMeasure Kf)) :=
      Integrable.mono' hK_int.integral_norm_prod_right
        hK_meas.prod_swap.integral_prod_right'
        (Filter.Eventually.of_forall fun r ↦ norm_integral_le_integral_norm _)
    dsimp only [μ_rhs]
    rw [MeasureTheory.integral_prod _ houter_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only [K_all, e_el]
    rw [← integral_const_mul]
    congr 1
    funext kf
    exact integral_const_mul (ψ A) _
  have hconv_l2_W₀ : ∀ {ψ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ψ →
      ∀ {Kf : Subgroup G_fin}, IsOpenCompactSubgroup Kf →
      ∀ u : W₀,
        Integrable (leftCosetEval H_proj
          (fun g ↦ (‖smoothCuspForm ω π ψ Kf u.1 g‖ ^ 2 : ℝ))) μQ₀ := by
    intro ψ hψ Kf hKf u
    obtain ⟨hψ_cd, hψ_supp, hψ_loc⟩ := isAdmissibleArchBump_iff.mp hψ
    have hψ_cont : Continuous ψ := hψ_cd.continuous
    have hψ_loc' : tsupport ψ ⊆ archGLLocus F n :=
      fun A hA ↦ mem_archGLLocus_iff.mpr (hψ_loc A hA)
    have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
      ⟨openCompactProbMeasure_univ_eq_one hKf⟩
    let μK_arch : Measure (ArchMixedMat F n) := Measure.addHaar.restrict (tsupport ψ)
    have _ : IsFiniteMeasure μK_arch :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact hψ_supp.measure_lt_top⟩
    let μ_rhs : Measure (ArchMixedMat F n × G_fin) := μK_arch.prod (openCompactProbMeasure Kf)
    obtain ⟨M₀, hM₀⟩ := hψ_supp.bddAbove_image (continuous_norm.comp hψ_cont).continuousOn
    let M_ψ : ℝ := max M₀ 0
    have hψ_le : ∀ A : ArchMixedMat F n, ‖ψ A‖ ≤ M_ψ := by
      intro A
      by_cases hA : A ∈ tsupport ψ
      · exact (hM₀ ⟨A, hA, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hA, norm_zero]
        exact le_max_right _ _
    let e_el : ArchMixedMat F n × G_fin → G := fun r ↦
      glOfInfiniteAdele F n (archMixedToInfGL r.1) * glOfFiniteAdele F n r.2
    have hinv_sq := isLeftSubgroupInvariant_norm_sq_of_central hω
      (isCentralAutomorphic_smoothCuspForm hπ hψ hKf u.1)
    have hc_sq : Continuous (leftCosetEval H_proj
        (fun g ↦ (‖smoothCuspForm ω π ψ Kf u.1 g‖ ^ 2 : ℝ))) :=
      continuous_leftCosetEval_of_inv hinv_sq
        (((continuous_smoothCuspForm hπ hψ hKf u.1).norm).pow 2)
    let K_sq : Q × (ArchMixedMat F n × G_fin) → ℝ := fun p ↦
      ‖ψ p.2.1‖ ^ 2 * leftCosetEval H_proj (fun g ↦ (‖ι₀ u (g * e_el p.2)‖ ^ 2 : ℝ)) p.1
    have hK_sq_cont : Continuous K_sq := by
      let qMap : G × (ArchMixedMat F n × G_fin) → Q × (ArchMixedMat F n × G_fin) :=
        Prod.map (Quotient.mk (QuotientGroup.rightRel H_proj)) id
      rw [(hopen_Q.prodMap IsOpenMap.id).isQuotientMap (continuous_quot_mk.prodMap continuous_id)
        (Quotient.mk_surjective.prodMap Function.surjective_id) |>.continuous_iff]
      have hcomp_eq : K_sq ∘ qMap = fun p : G × (ArchMixedMat F n × G_fin) ↦
          Complex.reCLM (ψ p.2.1 • (star (ψ p.2.1) *
            ((‖ι₀ u (p.1 * e_el p.2)‖ ^ 2 : ℝ) : ℂ))) := by
        funext ⟨g₀, r₀⟩
        dsimp only [Function.comp_apply, K_sq, qMap, Prod.map_apply, id_eq, smul_eq_mul]
        rw [leftCosetEval_mk
          (isLeftSubgroupInvariant_norm_sq_of_central hω
            (isCentralAutomorphic_shift (hι_cent u) (e_el r₀))) g₀]
        have hz_mul : ψ r₀.1 * (star (ψ r₀.1) * ((‖ι₀ u (g₀ * e_el r₀)‖ ^ 2 : ℝ) : ℂ)) =
            ((‖ψ r₀.1‖ ^ 2 * ‖ι₀ u (g₀ * e_el r₀)‖ ^ 2 : ℝ) : ℂ) := by
          rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_mul]
        rw [hz_mul]
        rfl
      rw [hcomp_eq]
      let U_gl : Set (G × (ArchMixedMat F n × G_fin)) :=
        Set.univ ×ˢ (archGLLocus F n ×ˢ Set.univ)
      have hsupp_sub : tsupport (fun p : G × (ArchMixedMat F n × G_fin) ↦ ψ p.2.1) ⊆ U_gl :=
        (tsupport_comp_subset_preimage ψ
          (f := fun p : G × (ArchMixedMat F n × G_fin) ↦ p.2.1)
          (continuous_fst.comp continuous_snd)).trans fun _ hp ↦ ⟨trivial, hψ_loc' hp, trivial⟩
      have hcOn : ContinuousOn (fun p : G × (ArchMixedMat F n × G_fin) ↦
          star (ψ p.2.1) * ((‖ι₀ u (p.1 * e_el p.2)‖ ^ 2 : ℝ) : ℂ)) U_gl :=
        ((continuous_star.comp
          (hψ_cont.comp (continuous_fst.comp continuous_snd))).continuousOn).mul
          (Complex.continuous_ofReal.continuousOn.comp
            ((((hι_props u).1.continuousOn.comp
              (continuous_fst.continuousOn.mul (ContinuousOn.mul
                ((continuous_glOfInfiniteAdele F n).continuousOn.comp
                  (continuousOn_archMixedToInfGL.comp
                    (continuous_fst.comp continuous_snd).continuousOn
                    fun _ hq ↦ (Set.mem_prod.mp (Set.mem_prod.mp hq).2).1)
                  (mapsTo_univ _ _))
                ((continuous_glOfFiniteAdele F n).comp
                  (continuous_snd.comp continuous_snd)).continuousOn))
              (mapsTo_univ _ _)).norm).pow 2)
            (mapsTo_univ _ _))
      exact Complex.reCLM.continuous.comp
        (continuous_smul_of_tsupport_subset_open
          (isOpen_univ.prod ((isOpen_archGLLocus F n).prod isOpen_univ))
          (hψ_cont.comp (continuous_fst.comp continuous_snd)) hsupp_sub hcOn)
    have hK_sq_meas : AEStronglyMeasurable K_sq (μQ₀.prod μ_rhs) :=
      hK_sq_cont.measurable.aestronglyMeasurable
    have hK_sq_int : Integrable K_sq (μQ₀.prod μ_rhs) := by
      rw [integrable_prod_iff' hK_sq_meas]
      refine ⟨Filter.Eventually.of_forall fun r ↦
        (hshift_norm u (e_el r)).1.const_mul (‖ψ r.1‖ ^ 2), ?_⟩
      refine Integrable.mono' (integrable_const (M_ψ ^ 2 * (C₀ * ‖u.1‖ ^ 2)))
        hK_sq_meas.prod_swap.norm.integral_prod_right'
        (Filter.Eventually.of_forall fun r ↦ ?_)
      have hnn_z : ∀ z : Q, 0 ≤ K_sq (z, r) := fun z ↦ Quotient.inductionOn z fun g ↦ by
        dsimp only [K_sq]
        rw [leftCosetEval_mk (isLeftSubgroupInvariant_norm_sq_of_central hω
          (isCentralAutomorphic_shift (hι_cent u) (e_el r))) g]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hnrm_eq : (∫ z, ‖K_sq (z, r)‖ ∂μQ₀) = ‖ψ r.1‖ ^ 2 * (C₀ * ‖u.1‖ ^ 2) := by
        rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ Real.norm_of_nonneg (hnn_z z))]
        dsimp only [K_sq]
        rw [integral_const_mul, (hshift_norm u (e_el r)).2]
      rw [hnrm_eq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hC₀.le (sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hψ_le r.1) 2)
        (mul_nonneg hC₀.le (sq_nonneg _))
    refine Integrable.mono'
      (hK_sq_int.integral_norm_prod_left.const_mul (μ_rhs.real Set.univ))
      hc_sq.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    obtain ⟨g, rfl⟩ := Quotient.exists_rep z
    rw [leftCosetEval_mk hinv_sq g, Real.norm_of_nonneg (sq_nonneg _), (hmodel hψ hKf).2 u g]
    have hsupp_g : (∫ A, ψ A * (∫ kf, ι₀ u (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
          glOfFiniteAdele F n kf)) ∂openCompactProbMeasure Kf)
          ∂(Measure.addHaar : Measure (ArchMixedMat F n))) =
        ∫ A in tsupport ψ, ψ A * (∫ kf, ι₀ u (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
          glOfFiniteAdele F n kf)) ∂openCompactProbMeasure Kf)
          ∂(Measure.addHaar : Measure (ArchMixedMat F n)) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A hA ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport hA, zero_mul]
    rw [hsupp_g]
    obtain ⟨_, hKf_comp⟩ := isOpenCompactSubgroup_iff.mp hKf
    have hc_ψu : Continuous (fun r : ArchMixedMat F n × G_fin ↦ ψ r.1 • ι₀ u (g * e_el r)) := by
      refine continuous_smul_of_tsupport_subset_open
        ((isOpen_archGLLocus F n).prod isOpen_univ)
        (hψ_cont.comp continuous_fst)
        ((tsupport_comp_subset_preimage ψ (f := Prod.fst) continuous_fst).trans
          fun _ hr ↦ ⟨hψ_loc' hr, trivial⟩) ?_
      exact (hι_props u).1.continuousOn.comp
        (continuousOn_const.mul (ContinuousOn.mul
          ((continuous_glOfInfiniteAdele F n).continuousOn.comp
            (continuousOn_archMixedToInfGL.comp continuous_fst.continuousOn
              fun _ hq ↦ (Set.mem_prod.mp hq).1)
            (mapsTo_univ _ _))
          ((continuous_glOfFiniteAdele F n).comp continuous_snd).continuousOn))
        (mapsTo_univ _ _)
    obtain ⟨M_p, hM_p⟩ := (hψ_supp.prod hKf_comp).bddAbove_image
      (continuous_norm.comp hc_ψu).continuousOn
    have hint_ψu : Integrable (fun r ↦ ψ r.1 * ι₀ u (g * e_el r)) μ_rhs :=
      Integrable.mono' (integrable_const (max M_p 0)) hc_ψu.measurable.aestronglyMeasurable
        ((hae_rhs_supp ψ hKf).mono fun r hr ↦ (hM_p ⟨r, hr, rfl⟩).trans (le_max_left _ _))
    have hint_ψu2 : Integrable (fun r ↦ ‖ψ r.1 * ι₀ u (g * e_el r)‖ ^ 2) μ_rhs :=
      Integrable.mono' (integrable_const ((max M_p 0) ^ 2))
        ((hc_ψu.norm.pow 2).measurable.aestronglyMeasurable)
        ((hae_rhs_supp ψ hKf).mono fun r hr ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((hM_p ⟨r, hr, rfl⟩).trans (le_max_left _ _)) 2)
    have hprod_eq : (∫ A in tsupport ψ, ψ A * (∫ kf, ι₀ u
          (g * (glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf))
          ∂openCompactProbMeasure Kf) ∂(Measure.addHaar : Measure (ArchMixedMat F n))) =
        ∫ r, ψ r.1 * ι₀ u (g * e_el r) ∂μ_rhs := by
      dsimp only [μ_rhs, μK_arch, e_el] at hint_ψu ⊢
      rw [MeasureTheory.integral_prod _ hint_ψu]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
    rw [hprod_eq]
    have hcs := (integrable_mul_and_sq_integral_le aestronglyMeasurable_const
      (hc_ψu.norm.measurable.aestronglyMeasurable) (fun _ ↦ zero_le_one)
      (fun _ ↦ norm_nonneg _) (integrable_const _) hint_ψu2).2
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
    have heq_K : (∫ r, ‖ψ r.1 * ι₀ u (g * e_el r)‖ ^ 2 ∂μ_rhs) =
        ∫ r, ‖K_sq (Quotient.mk (QuotientGroup.rightRel H_proj) g, r)‖ ∂μ_rhs := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      dsimp only [K_sq]
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_norm_sq_of_central hω
          (isCentralAutomorphic_shift (hι_cent u) (e_el r))) g,
        norm_mul, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc ‖∫ r, ψ r.1 * ι₀ u (g * e_el r) ∂μ_rhs‖ ^ 2
        ≤ (∫ r, ‖ψ r.1 * ι₀ u (g * e_el r)‖ ∂μ_rhs) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
      _ ≤ μ_rhs.real Set.univ * ∫ r, ‖ψ r.1 * ι₀ u (g * e_el r)‖ ^ 2 ∂μ_rhs := hcs
      _ = μ_rhs.real Set.univ *
            ∫ r, ‖K_sq (Quotient.mk (QuotientGroup.rightRel H_proj) g, r)‖ ∂μ_rhs := by
          rw [heq_K]
  have hpair_conv_model : ∀ {ψ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ψ →
      ∀ {Kf : Subgroup G_fin}, IsOpenCompactSubgroup Kf →
      ∀ (u v : W₀),
        Integrable (leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (ι₀ v g))) μQ₀ ∧
        (∫ z, leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ Kf u.1 g * star (ι₀ v g)) z ∂μQ₀) =
          (C₀ : ℂ) * ⟪v.1, archCompactSmoothOp π ψ Kf u.1⟫_ℂ := by
    intro ψ hψ Kf hKf u v
    have hsw := hfub_swap hψ hKf u (ι₀ v) (hι_props v).1 (hι_cent v) (hι_props v).2.2.2.2.1
    refine ⟨hsw.1, ?_⟩
    rw [hsw.2, (archCompactSmoothOp_inner_and_fixed hπ hψ hKf).2.1 v.1 u.1]
    have hin : ∀ (A : ArchMixedMat F n) (kf : G_fin),
        (∫ z, leftCosetEval H_proj (fun g ↦
          ι₀ u (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf)) * star (ι₀ v g)) z ∂μQ₀) =
          (C₀ : ℂ) * ⟪v.1, π (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf) u.1⟫_ℂ := by
      intro A kf
      let e₀ := glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf
      let ue : W₀ := ⟨π e₀ u.1, hW_inv e₀ u⟩
      have heq : (fun g ↦ ι₀ u (g * e₀) * star (ι₀ v g)) =
          fun g ↦ ι₀ ue g * star (ι₀ v g) := by
        funext g
        rw [← hι_rt u e₀ g (hW_inv e₀ u)]
      rw [heq, (hpair_W₀ ue v).2]
    simp_rw [hin, integral_const_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only
    ring
  have hpair_conv_conv : ∀ {ψ₁ ψ₂ : ArchMixedMat F n → ℂ},
      IsAdmissibleArchBump ψ₁ → IsAdmissibleArchBump ψ₂ →
      ∀ {Kf₁ Kf₂ : Subgroup G_fin}, IsOpenCompactSubgroup Kf₁ → IsOpenCompactSubgroup Kf₂ →
      ∀ (u₁ u₂ : W₀),
        Integrable (leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ₁ Kf₁ u₁.1 g *
            star (smoothCuspForm ω π ψ₂ Kf₂ u₂.1 g))) μQ₀ ∧
        (∫ z, leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ₁ Kf₁ u₁.1 g *
            star (smoothCuspForm ω π ψ₂ Kf₂ u₂.1 g)) z ∂μQ₀) =
          (C₀ : ℂ) * ⟪archCompactSmoothOp π ψ₂ Kf₂ u₂.1,
            archCompactSmoothOp π ψ₁ Kf₁ u₁.1⟫_ℂ := by
    intro ψ₁ ψ₂ hψ₁ hψ₂ Kf₁ Kf₂ hKf₁ hKf₂ u₁ u₂
    have hsw := hfub_swap hψ₁ hKf₁ u₁ (smoothCuspForm ω π ψ₂ Kf₂ u₂.1)
      (continuous_smoothCuspForm hπ hψ₂ hKf₂ u₂.1)
      (isCentralAutomorphic_smoothCuspForm hπ hψ₂ hKf₂ u₂.1)
      (hconv_l2_W₀ hψ₂ hKf₂ u₂)
    refine ⟨hsw.1, ?_⟩
    rw [hsw.2, (archCompactSmoothOp_inner_and_fixed hπ hψ₁ hKf₁).2.1
      (archCompactSmoothOp π ψ₂ Kf₂ u₂.1) u₁.1]
    have hin : ∀ (A : ArchMixedMat F n) (kf : G_fin),
        (∫ z, leftCosetEval H_proj (fun g ↦
          ι₀ u₁ (g * (glOfInfiniteAdele F n (archMixedToInfGL A) *
            glOfFiniteAdele F n kf)) * star (smoothCuspForm ω π ψ₂ Kf₂ u₂.1 g)) z ∂μQ₀) =
          (C₀ : ℂ) * ⟪archCompactSmoothOp π ψ₂ Kf₂ u₂.1,
            π (glOfInfiniteAdele F n (archMixedToInfGL A) *
              glOfFiniteAdele F n kf) u₁.1⟫_ℂ := by
      intro A kf
      let e₀ := glOfInfiniteAdele F n (archMixedToInfGL A) * glOfFiniteAdele F n kf
      let u₁e : W₀ := ⟨π e₀ u₁.1, hW_inv e₀ u₁⟩
      have hconj_fn : leftCosetEval H_proj
          (fun g ↦ ι₀ u₁ (g * e₀) * star (smoothCuspForm ω π ψ₂ Kf₂ u₂.1 g)) =
          fun z ↦ (starRingEnd ℂ) (leftCosetEval H_proj
            (fun g ↦ smoothCuspForm ω π ψ₂ Kf₂ u₂.1 g * star (ι₀ u₁e g)) z) := by
        funext z
        refine Quotient.inductionOn z fun g ↦ ?_
        rw [leftCosetEval_mk
            (isLeftSubgroupInvariant_mul_star_of_central hω
              (isCentralAutomorphic_shift (hι_cent u₁) e₀)
              (isCentralAutomorphic_smoothCuspForm hπ hψ₂ hKf₂ u₂.1)) g,
          leftCosetEval_mk
            (isLeftSubgroupInvariant_mul_star_of_central hω
              (isCentralAutomorphic_smoothCuspForm hπ hψ₂ hKf₂ u₂.1)
              (hι_cent u₁e)) g,
          ← hι_rt u₁ e₀ g (hW_inv e₀ u₁)]
        change _ = star (_ * star _)
        rw [star_mul, star_star, mul_comm]
      rw [hconj_fn, integral_conj, (hpair_conv_model hψ₂ hKf₂ u₂ u₁e).2, map_mul,
        Complex.conj_ofReal, inner_conj_symm]
    simp_rw [hin, integral_const_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only
    ring
  have hfatou_q : ∀ (f_seq : ℕ → Q → ℝ) (f_lim : Q → ℝ) (b_seq : ℕ → ℝ) (B : ℝ),
      Continuous f_lim → (∀ z, 0 ≤ f_lim z) →
      (∀ m, Continuous (f_seq m) ∧ (∀ z, 0 ≤ f_seq m z) ∧
        Integrable (f_seq m) μQ₀ ∧ (∫ z, f_seq m z ∂μQ₀) ≤ b_seq m) →
      (∀ z, Tendsto (fun m ↦ f_seq m z) atTop (𝓝 (f_lim z))) →
      Tendsto b_seq atTop (𝓝 B) → 0 ≤ B →
      Integrable f_lim μQ₀ ∧ (∫ z, f_lim z ∂μQ₀) ≤ B := by
    intro f_seq f_lim b_seq B hf_cont hf_nn hseq hpt_lim hb_lim hB_nn
    have hpt_enn : ∀ z : Q,
        ENNReal.ofReal (f_lim z) = liminf (fun m ↦ ENNReal.ofReal (f_seq m z)) atTop :=
      fun z ↦ (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpt_lim z)).liminf_eq.symm
    have hmeas_m : ∀ m, Measurable (fun z : Q ↦ ENNReal.ofReal (f_seq m z)) :=
      fun m ↦ ENNReal.measurable_ofReal.comp (hseq m).1.measurable
    have hl_le : (∫⁻ z, ENNReal.ofReal (f_lim z) ∂μQ₀) ≤ ENNReal.ofReal B := by
      calc (∫⁻ z, ENNReal.ofReal (f_lim z) ∂μQ₀)
          = ∫⁻ z, liminf (fun m ↦ ENNReal.ofReal (f_seq m z)) atTop ∂μQ₀ :=
            lintegral_congr hpt_enn
        _ ≤ liminf (fun m ↦ ∫⁻ z, ENNReal.ofReal (f_seq m z) ∂μQ₀) atTop :=
            lintegral_liminf_le hmeas_m
        _ ≤ liminf (fun m ↦ ENNReal.ofReal (b_seq m)) atTop := by
            refine liminf_le_liminf (Filter.Eventually.of_forall fun m ↦ ?_)
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hseq m).2.2.1
              (Filter.Eventually.of_forall (hseq m).2.1)]
            exact ENNReal.ofReal_le_ofReal (hseq m).2.2.2
        _ = ENNReal.ofReal B :=
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb_lim).liminf_eq
    have hf_meas : AEStronglyMeasurable f_lim μQ₀ := hf_cont.measurable.aestronglyMeasurable
    have hf_int : Integrable f_lim μQ₀ :=
      ⟨hf_meas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn)).mpr
        (hl_le.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hf_int, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nn) hf_meas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl_le).trans_eq (ENNReal.toReal_ofReal hB_nn)
  have hex_seq : ∀ x : H, ∃ u_seq : ℕ → W₀, Tendsto (fun m ↦ (u_seq m).1) atTop (𝓝 x) := by
    intro x
    have hex_m : ∀ m : ℕ, ∃ u : W₀, dist u.1 x < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨y, hyW, hyd⟩ := Metric.mem_closure_iff.mp (hdense x)
        (1 / ((m : ℝ) + 1)) (by positivity)
      rw [dist_comm] at hyd
      exact ⟨⟨y, hyW⟩, hyd⟩
    choose u_seq hu_seq using hex_m
    refine ⟨u_seq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm ↦ (hu_seq m).trans ?_⟩
    have hm1 : 1 / ε < (m : ℝ) + 1 := by
      calc 1 / ε < (N : ℝ) := hN
        _ ≤ (m : ℝ) := Nat.cast_le.mpr hm
        _ < (m : ℝ) + 1 := lt_add_one _
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hm1 |>.trans_eq (mul_comm _ _))
  have hnorm_sub_int : ∀ (f₁ f₂ : G → ℂ) (hf₁_cent : IsCentralAutomorphic ω f₁)
      (hf₂_cent : IsCentralAutomorphic ω f₂)
      (h11 : Integrable (leftCosetEval H_proj (fun g ↦ f₁ g * star (f₁ g))) μQ₀)
      (h12 : Integrable (leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g))) μQ₀)
      (h21 : Integrable (leftCosetEval H_proj (fun g ↦ f₂ g * star (f₁ g))) μQ₀)
      (h22 : Integrable (leftCosetEval H_proj (fun g ↦ f₂ g * star (f₂ g))) μQ₀),
      Integrable (leftCosetEval H_proj (fun g ↦ (‖f₁ g - f₂ g‖ ^ 2 : ℝ))) μQ₀ ∧
      (∫ z, leftCosetEval H_proj (fun g ↦ (‖f₁ g - f₂ g‖ ^ 2 : ℝ)) z ∂μQ₀) =
        RCLike.re (∫ z, leftCosetEval H_proj (fun g ↦ f₁ g * star (f₁ g)) z ∂μQ₀) -
          RCLike.re (∫ z, leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g)) z ∂μQ₀) -
          RCLike.re (∫ z, leftCosetEval H_proj (fun g ↦ f₂ g * star (f₁ g)) z ∂μQ₀) +
          RCLike.re (∫ z, leftCosetEval H_proj (fun g ↦ f₂ g * star (f₂ g)) z ∂μQ₀) := by
    intro f₁ f₂ hf₁_cent hf₂_cent h11 h12 h21 h22
    have hinv_sub := isLeftSubgroupInvariant_norm_sq_of_central hω
      (isCentralAutomorphic_sub hf₁_cent hf₂_cent)
    let r11 : Q → ℝ := fun z ↦ Complex.reCLM (leftCosetEval H_proj (fun g ↦ f₁ g * star (f₁ g)) z)
    let r12 : Q → ℝ := fun z ↦ Complex.reCLM (leftCosetEval H_proj (fun g ↦ f₁ g * star (f₂ g)) z)
    let r21 : Q → ℝ := fun z ↦ Complex.reCLM (leftCosetEval H_proj (fun g ↦ f₂ g * star (f₁ g)) z)
    let r22 : Q → ℝ := fun z ↦ Complex.reCLM (leftCosetEval H_proj (fun g ↦ f₂ g * star (f₂ g)) z)
    have hr11 : Integrable r11 μQ₀ := Complex.reCLM.integrable_comp h11
    have hr12 : Integrable r12 μQ₀ := Complex.reCLM.integrable_comp h12
    have hr21 : Integrable r21 μQ₀ := Complex.reCLM.integrable_comp h21
    have hr22 : Integrable r22 μQ₀ := Complex.reCLM.integrable_comp h22
    have hpt : leftCosetEval H_proj (fun g ↦ (‖f₁ g - f₂ g‖ ^ 2 : ℝ)) =
        fun z ↦ (r11 z - r12 z) - r21 z + r22 z := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      dsimp only [r11, r12, r21, r22]
      rw [leftCosetEval_mk hinv_sub g,
        leftCosetEval_mk (isLeftSubgroupInvariant_mul_star_of_central hω hf₁_cent hf₁_cent) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_mul_star_of_central hω hf₁_cent hf₂_cent) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_mul_star_of_central hω hf₂_cent hf₁_cent) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_mul_star_of_central hω hf₂_cent hf₂_cent) g]
      have hsq : (‖f₁ g - f₂ g‖ ^ 2 : ℝ) =
          Complex.reCLM ((f₁ g - f₂ g) * star (f₁ g - f₂ g)) := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
        rfl
      rw [hsq]
      simp only [star_sub, sub_mul, mul_sub, map_sub]
      ring
    have hd_a : Integrable (fun z ↦ r11 z - r12 z) μQ₀ := hr11.sub hr12
    have hd_b : Integrable (fun z ↦ (r11 z - r12 z) - r21 z) μQ₀ := hd_a.sub hr21
    rw [hpt]
    refine ⟨hd_b.add hr22, ?_⟩
    rw [integral_add hd_b hr22, integral_sub hd_a hr21, integral_sub hr11 hr12,
      Complex.reCLM.integral_comp_comm h11, Complex.reCLM.integral_comp_comm h12,
      Complex.reCLM.integral_comp_comm h21, Complex.reCLM.integral_comp_comm h22]
    rfl
  have hre_norm_sub : ∀ a b : H,
      RCLike.re ((C₀ : ℂ) * ⟪a, a⟫_ℂ) - RCLike.re ((C₀ : ℂ) * ⟪b, a⟫_ℂ) -
        RCLike.re ((C₀ : ℂ) * ⟪a, b⟫_ℂ) + RCLike.re ((C₀ : ℂ) * ⟪b, b⟫_ℂ) =
        C₀ * ‖a - b‖ ^ 2 := by
    intro a b
    have hsub_sq : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = ⟪a, a⟫_ℂ - ⟪a, b⟫_ℂ - ⟪b, a⟫_ℂ + ⟪b, b⟫_ℂ := by
      have hn : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = ⟪a - b, a - b⟫_ℂ := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a - b)).symm
      rw [hn, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have hmul_re := congrArg RCLike.re (congrArg ((C₀ : ℂ) * ·) hsub_sq)
    simp only [mul_add, mul_sub, map_add, map_sub] at hmul_re
    have hc0 : RCLike.re ((C₀ : ℂ) * ((‖a - b‖ ^ 2 : ℝ) : ℂ)) = C₀ * ‖a - b‖ ^ 2 := by
      rw [← Complex.ofReal_mul]
      rfl
    linarith
  have hfatou_sub : ∀ (g_seq h_seq : ℕ → G → ℂ) (g_lim h_lim : G → ℂ)
      (a_seq b_seq : ℕ → H) (a_lim b_lim : H),
      Continuous g_lim → Continuous h_lim →
      IsCentralAutomorphic ω g_lim → IsCentralAutomorphic ω h_lim →
      (∀ m, Continuous (g_seq m) ∧ Continuous (h_seq m) ∧
        IsCentralAutomorphic ω (g_seq m) ∧ IsCentralAutomorphic ω (h_seq m) ∧
        Integrable (leftCosetEval H_proj
          (fun g ↦ (‖g_seq m g - h_seq m g‖ ^ 2 : ℝ))) μQ₀ ∧
        (∫ z, leftCosetEval H_proj
          (fun g ↦ (‖g_seq m g - h_seq m g‖ ^ 2 : ℝ)) z ∂μQ₀) ≤
          C₀ * ‖a_seq m - b_seq m‖ ^ 2) →
      (∀ g, Tendsto (fun m ↦ g_seq m g) atTop (𝓝 (g_lim g))) →
      (∀ g, Tendsto (fun m ↦ h_seq m g) atTop (𝓝 (h_lim g))) →
      Tendsto a_seq atTop (𝓝 a_lim) → Tendsto b_seq atTop (𝓝 b_lim) →
      Integrable (leftCosetEval H_proj (fun g ↦ (‖g_lim g - h_lim g‖ ^ 2 : ℝ))) μQ₀ ∧
      (∫ z, leftCosetEval H_proj (fun g ↦ (‖g_lim g - h_lim g‖ ^ 2 : ℝ)) z ∂μQ₀) ≤
        C₀ * ‖a_lim - b_lim‖ ^ 2 := by
    intro g_seq h_seq g_lim h_lim a_seq b_seq a_lim b_lim hgc hhc hgce hhce hseq hgl hhl hal hbl
    have hinv_lim := isLeftSubgroupInvariant_norm_sq_of_central hω
      (isCentralAutomorphic_sub hgce hhce)
    refine hfatou_q
      (fun m ↦ leftCosetEval H_proj (fun g ↦ (‖g_seq m g - h_seq m g‖ ^ 2 : ℝ)))
      (leftCosetEval H_proj (fun g ↦ (‖g_lim g - h_lim g‖ ^ 2 : ℝ)))
      (fun m ↦ C₀ * ‖a_seq m - b_seq m‖ ^ 2) (C₀ * ‖a_lim - b_lim‖ ^ 2)
      (continuous_leftCosetEval_of_inv hinv_lim (((hgc.sub hhc).norm).pow 2))
      (fun z ↦ Quotient.inductionOn z fun g ↦ by
        rw [leftCosetEval_mk hinv_lim g]
        exact sq_nonneg _)
      (fun m ↦ by
        have hinv_m := isLeftSubgroupInvariant_norm_sq_of_central hω
          (isCentralAutomorphic_sub (hseq m).2.2.1 (hseq m).2.2.2.1)
        exact ⟨continuous_leftCosetEval_of_inv hinv_m
            ((((hseq m).1.sub (hseq m).2.1).norm).pow 2),
          fun z ↦ Quotient.inductionOn z fun g ↦ by
            rw [leftCosetEval_mk hinv_m g]
            exact sq_nonneg _,
          (hseq m).2.2.2.2.1, (hseq m).2.2.2.2.2⟩)
      (fun z ↦ Quotient.inductionOn z fun g ↦ by
        have heq_m : (fun m ↦ leftCosetEval H_proj
            (fun g₀ ↦ (‖g_seq m g₀ - h_seq m g₀‖ ^ 2 : ℝ)) ⟦g⟧) =
            fun m ↦ ‖g_seq m g - h_seq m g‖ ^ 2 :=
          funext fun m ↦ leftCosetEval_mk
            (isLeftSubgroupInvariant_norm_sq_of_central hω
              (isCentralAutomorphic_sub (hseq m).2.2.1 (hseq m).2.2.2.1)) g
        rw [heq_m, leftCosetEval_mk hinv_lim g]
        exact (((hgl g).sub (hhl g)).norm).pow 2)
      (tendsto_const_nhds.mul (((hal.sub hbl).norm).pow 2))
      (mul_nonneg hC₀.le (sq_nonneg _))
  refine ⟨μQ₀, W₀, ι₀, C₀, hC₀, hposQ, hfinQ, hinvQ, hdense, hW_inv, hι_rt,
    fun w ↦ ⟨(hι_props w).1, (hι_props w).2.1, (hι_props w).2.2.1,
      (hι_props w).2.2.2.2.1, (hι_props w).2.2.2.2.2⟩,
    fun {ψ} hψ {Kf} hKf x v ↦ ?_,
    fun {ψ₁ ψ₂} hψ₁ hψ₂ {Kf₁ Kf₂} hKf₁ hKf₂ x ↦ ?_⟩
  · obtain ⟨u_seq, hu_lim⟩ := hex_seq x
    refine hfatou_sub (fun m ↦ smoothCuspForm ω π ψ Kf (u_seq m).1) (fun _ ↦ ι₀ v)
      (smoothCuspForm ω π ψ Kf x) (ι₀ v)
      (fun m ↦ archCompactSmoothOp π ψ Kf (u_seq m).1) (fun _ ↦ v.1)
      (archCompactSmoothOp π ψ Kf x) v.1
      (continuous_smoothCuspForm hπ hψ hKf x) (hι_props v).1
      (isCentralAutomorphic_smoothCuspForm hπ hψ hKf x) (hι_cent v)
      (fun m ↦ ?_)
      (fun g ↦ ((hmodel hψ hKf).1 g).tendsto x |>.comp hu_lim)
      (fun _ ↦ tendsto_const_nhds)
      (((archCompactSmoothOp_inner_and_fixed hπ hψ hKf).1.tendsto x).comp hu_lim)
      tendsto_const_nhds
    have h21_eq : leftCosetEval H_proj
        (fun g ↦ ι₀ v g * star (smoothCuspForm ω π ψ Kf (u_seq m).1 g)) =
        fun z ↦ (starRingEnd ℂ) (leftCosetEval H_proj
          (fun g ↦ smoothCuspForm ω π ψ Kf (u_seq m).1 g * star (ι₀ v g)) z) := by
      funext z
      refine Quotient.inductionOn z fun g ↦ ?_
      rw [leftCosetEval_mk
          (isLeftSubgroupInvariant_mul_star_of_central hω (hι_cent v)
            (isCentralAutomorphic_smoothCuspForm hπ hψ hKf (u_seq m).1)) g,
        leftCosetEval_mk
          (isLeftSubgroupInvariant_mul_star_of_central hω
            (isCentralAutomorphic_smoothCuspForm hπ hψ hKf (u_seq m).1) (hι_cent v)) g]
      change _ = star (_ * star _)
      rw [star_mul, star_star, mul_comm]
    have h21_int : Integrable (leftCosetEval H_proj
        (fun g ↦ ι₀ v g * star (smoothCuspForm ω π ψ Kf (u_seq m).1 g))) μQ₀ :=
      h21_eq ▸ Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (hpair_conv_model hψ hKf (u_seq m) v).1
    have hexp := hnorm_sub_int (smoothCuspForm ω π ψ Kf (u_seq m).1) (ι₀ v)
      (isCentralAutomorphic_smoothCuspForm hπ hψ hKf (u_seq m).1) (hι_cent v)
      (hpair_conv_conv hψ hψ hKf hKf (u_seq m) (u_seq m)).1
      (hpair_conv_model hψ hKf (u_seq m) v).1 h21_int (hpair_W₀ v v).1
    refine ⟨continuous_smoothCuspForm hπ hψ hKf (u_seq m).1, (hι_props v).1,
      isCentralAutomorphic_smoothCuspForm hπ hψ hKf (u_seq m).1, hι_cent v, hexp.1, ?_⟩
    have h21_val : (∫ z, leftCosetEval H_proj
        (fun g ↦ ι₀ v g * star (smoothCuspForm ω π ψ Kf (u_seq m).1 g)) z ∂μQ₀) =
        (C₀ : ℂ) * ⟪archCompactSmoothOp π ψ Kf (u_seq m).1, v.1⟫_ℂ := by
      rw [h21_eq, integral_conj, (hpair_conv_model hψ hKf (u_seq m) v).2, map_mul,
        Complex.conj_ofReal, inner_conj_symm]
    rw [hexp.2, (hpair_conv_conv hψ hψ hKf hKf (u_seq m) (u_seq m)).2,
      (hpair_conv_model hψ hKf (u_seq m) v).2, h21_val, (hpair_W₀ v v).2, hre_norm_sub]
  · obtain ⟨u_seq, hu_lim⟩ := hex_seq x
    refine hfatou_sub
      (fun m ↦ smoothCuspForm ω π ψ₁ Kf₁ (u_seq m).1)
      (fun m ↦ smoothCuspForm ω π ψ₂ Kf₂ (u_seq m).1)
      (smoothCuspForm ω π ψ₁ Kf₁ x) (smoothCuspForm ω π ψ₂ Kf₂ x)
      (fun m ↦ archCompactSmoothOp π ψ₁ Kf₁ (u_seq m).1)
      (fun m ↦ archCompactSmoothOp π ψ₂ Kf₂ (u_seq m).1)
      (archCompactSmoothOp π ψ₁ Kf₁ x) (archCompactSmoothOp π ψ₂ Kf₂ x)
      (continuous_smoothCuspForm hπ hψ₁ hKf₁ x) (continuous_smoothCuspForm hπ hψ₂ hKf₂ x)
      (isCentralAutomorphic_smoothCuspForm hπ hψ₁ hKf₁ x)
      (isCentralAutomorphic_smoothCuspForm hπ hψ₂ hKf₂ x)
      (fun m ↦ ?_)
      (fun g ↦ ((hmodel hψ₁ hKf₁).1 g).tendsto x |>.comp hu_lim)
      (fun g ↦ ((hmodel hψ₂ hKf₂).1 g).tendsto x |>.comp hu_lim)
      (((archCompactSmoothOp_inner_and_fixed hπ hψ₁ hKf₁).1.tendsto x).comp hu_lim)
      (((archCompactSmoothOp_inner_and_fixed hπ hψ₂ hKf₂).1.tendsto x).comp hu_lim)
    have hexp := hnorm_sub_int
      (smoothCuspForm ω π ψ₁ Kf₁ (u_seq m).1) (smoothCuspForm ω π ψ₂ Kf₂ (u_seq m).1)
      (isCentralAutomorphic_smoothCuspForm hπ hψ₁ hKf₁ (u_seq m).1)
      (isCentralAutomorphic_smoothCuspForm hπ hψ₂ hKf₂ (u_seq m).1)
      (hpair_conv_conv hψ₁ hψ₁ hKf₁ hKf₁ (u_seq m) (u_seq m)).1
      (hpair_conv_conv hψ₁ hψ₂ hKf₁ hKf₂ (u_seq m) (u_seq m)).1
      (hpair_conv_conv hψ₂ hψ₁ hKf₂ hKf₁ (u_seq m) (u_seq m)).1
      (hpair_conv_conv hψ₂ hψ₂ hKf₂ hKf₂ (u_seq m) (u_seq m)).1
    refine ⟨continuous_smoothCuspForm hπ hψ₁ hKf₁ (u_seq m).1,
      continuous_smoothCuspForm hπ hψ₂ hKf₂ (u_seq m).1,
      isCentralAutomorphic_smoothCuspForm hπ hψ₁ hKf₁ (u_seq m).1,
      isCentralAutomorphic_smoothCuspForm hπ hψ₂ hKf₂ (u_seq m).1, hexp.1, ?_⟩
    rw [hexp.2,
      (hpair_conv_conv hψ₁ hψ₁ hKf₁ hKf₁ (u_seq m) (u_seq m)).2,
      (hpair_conv_conv hψ₁ hψ₂ hKf₁ hKf₂ (u_seq m) (u_seq m)).2,
      (hpair_conv_conv hψ₂ hψ₁ hKf₂ hKf₁ (u_seq m) (u_seq m)).2,
      (hpair_conv_conv hψ₂ hψ₂ hKf₂ hKf₂ (u_seq m) (u_seq m)).2,
      hre_norm_sub]

/-- Projective automorphic left-invariance and $L^2$-integrability of smoothed cusp forms
$F_{\psi, K_f}(x)$ on $Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem smoothCuspForm_l2_integrable {F : Type*} [Field F] [NumberField F] {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (μQ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
    (hposQ : @Measure.IsOpenPosMeasure _ _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (hfinQ : @IsFiniteMeasure _
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (hinvQ : @IsRightInvariantCosetMeasure _ _ (projectiveAutomorphicSubgroup F n)
      (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))) μQ)
    (x : H) :
    let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
      (fun g ↦ (‖smoothCuspForm ω π ψ Kf x g‖ ^ 2 : ℝ)) ∧
    Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
      (fun g ↦ (‖smoothCuspForm ω π ψ Kf x g‖ ^ 2 : ℝ))) μQ := by
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace Q := borel Q
  obtain ⟨μQ₀, _, ι₀, _, _, hpos₀, hfin₀, hinv₀, _, _, _, _, hfatou₁, _⟩ :=
    exists_model_petersson_bounds_smoothCuspForm hπ
  obtain ⟨c, _, hμ_eq⟩ :=
    projectiveAutomorphicMeasure_eq_smul n μQ μQ₀ hposQ hfinQ hinvQ hpos₀ hfin₀ hinv₀
  have hinv := isLeftSubgroupInvariant_norm_sq_of_central hπ.2.1
    (isCentralAutomorphic_smoothCuspForm hπ hψ hKf x)
  refine ⟨hinv, ?_⟩
  have h0 : (fun g ↦ (‖smoothCuspForm ω π ψ Kf x g - ι₀ 0 g‖ ^ 2 : ℝ)) =
      fun g ↦ (‖smoothCuspForm ω π ψ Kf x g‖ ^ 2 : ℝ) := by
    funext g
    rw [map_zero, Pi.zero_apply, sub_zero]
  have hint₀ := (hfatou₁ hψ hKf x 0).1
  rw [h0] at hint₀
  rw [hμ_eq]
  exact hint₀.smul_measure ENNReal.ofReal_ne_top

/-- Nonvanishing transfer from the smoothing operator $T_{\psi, K_f}(x) \neq 0$ to the smoothed
cusp form $F_{\psi, K_f}(x) \neq 0$. -/
theorem smoothCuspForm_ne_zero_of_smoothOp_ne_zero {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {x : H} (hne : archCompactSmoothOp π ψ Kf x ≠ 0) :
    smoothCuspForm ω π ψ Kf x ≠ 0 := by
  intro hF0
  obtain ⟨μQ₀, W₀, ι₀, C₀, hC₀, _, _, _, hdense, _, _, hι_p, hfatou₁, _⟩ :=
    exists_model_petersson_bounds_smoothCuspForm hπ
  let T_x := archCompactSmoothOp π ψ Kf x
  have hTx_pos : 0 < ‖T_x‖ := norm_pos_iff.mpr hne
  obtain ⟨y, hyW, hy_dist⟩ := Metric.mem_closure_iff.mp (hdense T_x) (‖T_x‖ / 3) (by linarith)
  let v : W₀ := ⟨y, hyW⟩
  have hbound := (hfatou₁ hψ hKf x v).2
  have heq_fn : (fun g ↦ (‖smoothCuspForm ω π ψ Kf x g - ι₀ v g‖ ^ 2 : ℝ)) =
      fun g ↦ (‖ι₀ v g‖ ^ 2 : ℝ) := by
    funext g
    rw [hF0, Pi.zero_apply, zero_sub, norm_neg]
  rw [heq_fn, (hι_p v).2.2.2.2] at hbound
  have hv_sq_le : ‖v.1‖ ^ 2 ≤ ‖T_x - v.1‖ ^ 2 := by nlinarith
  have hv_le : ‖v.1‖ ≤ ‖T_x - v.1‖ := by nlinarith [norm_nonneg v.1, norm_nonneg (T_x - v.1)]
  have htri : ‖T_x‖ ≤ ‖T_x - v.1‖ + ‖v.1‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T_x - v.1) v.1
  rw [dist_eq_norm] at hy_dist
  linarith

/-- Compact level independence: if $K_f' \le K_f$ are open compact subgroups of
$\mathrm{GL}_n(\mathbb{A}_{F, f})$ and $x \in H$ is fixed by $K_f$, then
$F_{\psi, K_f'}(x) = F_{\psi, K_f}(x)$. -/
theorem smoothCuspForm_level_indep {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf' Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}
    (hKf' : IsOpenCompactSubgroup Kf') (hKf : IsOpenCompactSubgroup Kf)
    {x : H} (hx_fix : ∀ k ∈ Kf, π (glOfFiniteAdele F n k) x = x)
    (hle : Kf' ≤ Kf) :
    smoothCuspForm ω π ψ Kf' x = smoothCuspForm ω π ψ Kf x := by
  obtain ⟨μQ₀, _, _, _, _, hpos₀, hfin₀, _, _, _, _, _, _, hfatou₂⟩ :=
    exists_model_petersson_bounds_smoothCuspForm hπ
  let H_proj := projectiveAutomorphicSubgroup F n
  let Q := RightCosetQuotient H_proj
  let _ : MeasurableSpace Q := borel Q
  have _ : BorelSpace Q := ⟨rfl⟩
  have hT_eq : archCompactSmoothOp π ψ Kf' x = archCompactSmoothOp π ψ Kf x := by
    rw [(archCompactSmoothOp_inner_and_fixed hπ hψ hKf').2.2 x (fun k hk ↦ hx_fix k (hle hk)),
      (archCompactSmoothOp_inner_and_fixed hπ hψ hKf).2.2 x hx_fix]
  obtain ⟨hint_D, hle_D⟩ := hfatou₂ hψ hψ hKf' hKf x
  rw [hT_eq, sub_self, norm_zero, sq, mul_zero, mul_zero] at hle_D
  ext g₀
  by_contra hne
  let D_fn : Q → ℝ := leftCosetEval H_proj
    (fun g ↦ (‖smoothCuspForm ω π ψ Kf' x g - smoothCuspForm ω π ψ Kf x g‖ ^ 2 : ℝ))
  have hinv_D := isLeftSubgroupInvariant_norm_sq_of_central hπ.2.1
    (isCentralAutomorphic_sub
      (isCentralAutomorphic_smoothCuspForm hπ hψ hKf' x)
      (isCentralAutomorphic_smoothCuspForm hπ hψ hKf x))
  have hc_D : Continuous D_fn :=
    continuous_leftCosetEval_of_inv hinv_D
      ((((continuous_smoothCuspForm hπ hψ hKf' x).sub
        (continuous_smoothCuspForm hπ hψ hKf x)).norm).pow 2)
  have hD_nn : ∀ z : Q, 0 ≤ D_fn z := fun z ↦ Quotient.inductionOn z fun g ↦ by
    dsimp only [D_fn]
    rw [leftCosetEval_mk hinv_D g]
    exact sq_nonneg _
  let δ : ℝ := ‖smoothCuspForm ω π ψ Kf' x g₀ - smoothCuspForm ω π ψ Kf x g₀‖ ^ 2 / 2
  have hδ_pos : 0 < δ :=
    half_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  let U_pos : Set Q := {z : Q | δ < D_fn z}
  have hU_open : IsOpen U_pos := isOpen_lt continuous_const hc_D
  have hU_ne : U_pos.Nonempty := by
    refine ⟨⟦g₀⟧, ?_⟩
    change δ < D_fn ⟦g₀⟧
    dsimp only [D_fn, δ] at hδ_pos ⊢
    rw [leftCosetEval_mk hinv_D g₀]
    linarith
  have hμU_pos : 0 < μQ₀.real U_pos :=
    ENNReal.toReal_pos (hU_open.measure_pos μQ₀ hU_ne).ne' (measure_ne_top μQ₀ U_pos)
  have hpos_int : 0 < ∫ z, D_fn z ∂μQ₀ := by
    calc 0 < μQ₀.real U_pos * δ := mul_pos hμU_pos hδ_pos
      _ = ∫ _ in U_pos, δ ∂μQ₀ := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in U_pos, D_fn z ∂μQ₀ :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top μQ₀ U_pos))
            hint_D.integrableOn hU_open.measurableSet fun z hz ↦ le_of_lt hz
      _ ≤ ∫ z, D_fn z ∂μQ₀ :=
          setIntegral_le_integral hint_D (Filter.Eventually.of_forall hD_nn)
  exact lt_irrefl (0 : ℝ) (hpos_int.trans_le hle_D)

end PeterssonAndLevelIndep

end AutomorphicForm.RankinSelberg

end PaperLib
