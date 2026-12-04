/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.BottChernPositivity
public import PaperLib.Geometry.Hodge.BottChernSymmetry
public import Mathlib.Geometry.Convex.Cone.Dual
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Real Bott–Chern and Aeppli Cohomologies, Pullback Positivity, and Positive Current Localization

This module develops complex-geometric infrastructure on Bott–Chern/Aeppli cohomology, $(p, p)$-form
positivity, holomorphic pullback rank dichotomy, and compact-support positive current localization.

## Main declarations

- `bottChernCohomology.realSubspace`, `aeppliCohomology.realSubspace`,
  `bottChernCohomology.toAeppliReal`: conjugation-fixed real cohomology and comparison map.
- `injective_restrict_span_iff_linearIndependent_comp`, `sum_smul_notMem_ker_of_sum_ne_zero`:
  span injectivity over semirings and kernel exclusion over rings.
- `integralTopForm_mpullback_eq_zero_of_mem_aeppliExactForms`: Stokes vanishing on Riemann surfaces.
- `IsStrictlyPosPPForm`, `SmoothForm.IsWeaklyPosPPForm`, `SmoothForm.IsStrictlyPosPPFormOn`,
  `SmoothForm.IsBalancedForm`, `SmoothForm.isBalancedForm_two_iff_isKahler`: $(p, p)$-positivity.
- `integralTopForm_mpullback_nonneg_of_isWeaklyPosPPForm`,
  `integralTopForm_mpullback_pos_of_isStrictlyPosPPFormOn`,
  `integralTopForm_mpullback_eq_zero_of_dense_finrank_range_lt`: pullback rank dichotomy.
- `Current`, `positiveCurrentCone`, `positiveCurrent_apply_eq_zero_of_tsupport_subset`,
  `exists_nontrivial_aeppliCurrent_witnesses`: positive current cones, localization, witnesses.
-/

@[expose] public section

noncomputable section

open ContinuousAlternatingMap ContinuousLinearMap Set
open scoped Manifold ContDiff ComplexConjugate InnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### 1. Real Bott–Chern and Aeppli `(p, p)`-cohomology and span injectivity -/

section RealCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- Real Bott–Chern `(p, p)`-cohomology `H^{p, p}_BC(M; ℝ)`, defined as the `ℝ`-subspace of
conjugation-fixed classes in `H^{p, p}_BC(M; ℂ)`. -/
def bottChernCohomology.realSubspace (p : ℕ) : Submodule ℝ (bottChernCohomology E M ℂ p p) :=
  LinearMap.ker ((bottChernCohomology.conjEquiv (E := E) (M := M) p p).toLinearMap - LinearMap.id)

/-- Definitional formula for `bottChernCohomology.realSubspace`. -/
theorem bottChernCohomology.realSubspace_def (p : ℕ) :
    bottChernCohomology.realSubspace E M p = LinearMap.ker
      ((bottChernCohomology.conjEquiv (E := E) (M := M) p p).toLinearMap - LinearMap.id) := rfl

@[simp, grind =]
theorem bottChernCohomology.mem_realSubspace_iff (p : ℕ) (x : bottChernCohomology E M ℂ p p) :
    x ∈ bottChernCohomology.realSubspace E M p ↔
      bottChernCohomology.conjEquiv (E := E) (M := M) p p x = x := by
  rw [realSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply, sub_eq_zero]

variable (E M) in
/-- Real Aeppli `(p, p)`-cohomology `H^{p, p}_A(M; ℝ)`, defined as the `ℝ`-subspace of
conjugation-fixed classes in `H^{p, p}_A(M; ℂ)`. -/
def aeppliCohomology.realSubspace (p : ℕ) : Submodule ℝ (aeppliCohomology E M ℂ p p) :=
  LinearMap.ker ((aeppliCohomology.conjEquiv (E := E) (M := M) p p).toLinearMap - LinearMap.id)

/-- Definitional formula for `aeppliCohomology.realSubspace`. -/
theorem aeppliCohomology.realSubspace_def (p : ℕ) :
    aeppliCohomology.realSubspace E M p = LinearMap.ker
      ((aeppliCohomology.conjEquiv (E := E) (M := M) p p).toLinearMap - LinearMap.id) := rfl

@[simp, grind =]
theorem aeppliCohomology.mem_realSubspace_iff (p : ℕ) (x : aeppliCohomology E M ℂ p p) :
    x ∈ aeppliCohomology.realSubspace E M p ↔
      aeppliCohomology.conjEquiv (E := E) (M := M) p p x = x := by
  rw [realSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.id_apply, sub_eq_zero]

/-- The Bott–Chern-to-Aeppli comparison map intertwines bidegree conjugation. -/
theorem bottChernCohomology.toAeppli_conjEquiv (p q : ℕ) (x : bottChernCohomology E M ℂ p q) :
    bottChernCohomology.toAeppli q p (bottChernCohomology.conjEquiv (E := E) (M := M) p q x) =
      aeppliCohomology.conjEquiv (E := E) (M := M) p q (bottChernCohomology.toAeppli p q x) := by
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective p q x
  rw [bottChernCohomology.conjEquiv_mk, bottChernCohomology.toAeppli_mk,
    bottChernCohomology.toAeppli_mk, aeppliCohomology.conjEquiv_mk]
  congr 1; apply Subtype.ext
  rw [Submodule.coe_inclusion, Aeppli.coe_closedFormsConjEquiv, BottChern.coe_closedFormsConjEquiv,
    Submodule.coe_inclusion]

/-- Restricted `ℝ`-linear comparison homomorphism
`H^{p, p}_BC(M; ℝ) → H^{p, p}_A(M; ℝ)` induced by `bottChernCohomology.toAeppli p p`. -/
def bottChernCohomology.toAeppliReal (p : ℕ) :
    bottChernCohomology.realSubspace E M p →ₗ[ℝ] aeppliCohomology.realSubspace E M p :=
  ((bottChernCohomology.toAeppli (E := E) (M := M) (F := ℂ) p p).restrictScalars ℝ).restrict
    fun x hx ↦ by
      rw [bottChernCohomology.mem_realSubspace_iff] at hx
      rw [aeppliCohomology.mem_realSubspace_iff, LinearMap.coe_restrictScalars,
        ← bottChernCohomology.toAeppli_conjEquiv, hx]

/-- Definitional formula for `bottChernCohomology.toAeppliReal`. -/
theorem bottChernCohomology.toAeppliReal_def (p : ℕ)
    (x : bottChernCohomology.realSubspace E M p) :
    (bottChernCohomology.toAeppliReal p x : aeppliCohomology E M ℂ p p) =
      bottChernCohomology.toAeppli p p x.1 := rfl

@[simp, grind =]
theorem bottChernCohomology.coe_toAeppliReal (p : ℕ)
    (x : bottChernCohomology.realSubspace E M p) :
    (bottChernCohomology.toAeppliReal p x : aeppliCohomology E M ℂ p p) =
      bottChernCohomology.toAeppli p p x.1 := rfl

end RealCohomology

section SpanInjectivity

/-- If `f ∘ v` is `R`-linearly independent, then `f` is injective on `span R (range v)` and `v`
is `R`-linearly independent. -/
theorem injective_restrict_span_of_linearIndependent_comp {R V W ι : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (f : V →ₗ[R] W) {v : ι → V} (hli : LinearIndependent R (f ∘ v)) :
    Function.Injective (f.domRestrict (Submodule.span R (Set.range v))) ∧
      LinearIndependent R v := by
  refine ⟨?_, LinearIndependent.of_comp f hli⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply] at hxy
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have hcd : Finsupp.linearCombination R (f ∘ v) c = Finsupp.linearCombination R (f ∘ v) d := by
    have hsum : f (c.sum fun i a ↦ a • v i) = f (d.sum fun i a ↦ a • v i) := by rwa [hc, hd]
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, _root_.map_sum, map_smul,
      Function.comp_apply] using hsum
  exact Subtype.ext (by change x = y; rw [← hc, ← hd, hli hcd])

/-- `f ∘ v` is `R`-linearly independent iff `v` is `R`-linearly independent and `f` is injective
on `span R (range v)`. -/
theorem injective_restrict_span_iff_linearIndependent_comp {R V W ι : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (f : V →ₗ[R] W) (v : ι → V) :
    (Function.Injective (f.domRestrict (Submodule.span R (Set.range v))) ∧
      LinearIndependent R v) ↔ LinearIndependent R (f ∘ v) := by
  refine ⟨fun ⟨hinj, hv⟩ ↦ ?_, injective_restrict_span_of_linearIndependent_comp f⟩
  intro c d hcd
  have hmem (e : ι →₀ R) :
      Finsupp.linearCombination R v e ∈ Submodule.span R (Set.range v) :=
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨e, rfl⟩
  have hfeq : f.domRestrict (Submodule.span R (Set.range v))
      ⟨Finsupp.linearCombination R v c, hmem c⟩ =
      f.domRestrict (Submodule.span R (Set.range v))
      ⟨Finsupp.linearCombination R v d, hmem d⟩ := by
    simpa only [LinearMap.domRestrict_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      _root_.map_sum, map_smul, Function.comp_apply] using hcd
  exact hv (congrArg Subtype.val (hinj hfeq))

/-- Over a ring `R`, if `f ∘ v` is linearly independent, then no finite combination
`∑ j ∈ s, a j • v j` with `∑ j ∈ s, a j ≠ 0` lies in `ker f`. -/
theorem sum_smul_notMem_ker_of_sum_ne_zero {R V W ι : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) {v : ι → V} (hli : LinearIndependent R (f ∘ v))
    (s : Finset ι) (a : ι → R) (ha_sum_ne : ∑ j ∈ s, a j ≠ 0) :
    ∑ j ∈ s, a j • v j ∉ LinearMap.ker f := by
  intro hker
  rw [LinearMap.mem_ker, _root_.map_sum] at hker
  have hsum : ∑ j ∈ s, a j • (f ∘ v) j = 0 := by
    simpa only [map_smul, Function.comp_apply] using hker
  exact ha_sum_ne (Finset.sum_eq_zero ((linearIndependent_iff'.mp hli) s a hsum))

/-- If `f ∘ v` is linearly independent, then no finite combination `∑ j ∈ s, a j • v j`
with some nonzero coefficient `a j ≠ 0` lies in `ker f`. -/
theorem sum_smul_notMem_ker_of_exists_ne_zero {R V W ι : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) {v : ι → V} (hli : LinearIndependent R (f ∘ v))
    (s : Finset ι) (a : ι → R) (ha_ne : ∃ j ∈ s, a j ≠ 0) :
    ∑ j ∈ s, a j • v j ∉ LinearMap.ker f := by
  intro hker
  rw [LinearMap.mem_ker, _root_.map_sum] at hker
  have hsum : ∑ j ∈ s, a j • (f ∘ v) j = 0 := by
    simpa only [map_smul, Function.comp_apply] using hker
  obtain ⟨j, hj, hne⟩ := ha_ne
  exact hne ((linearIndependent_iff'.mp hli) s a hsum j hj)

end SpanInjectivity

/-! ### 2. Pullback of `(1, 1)` Aeppli-exact forms to compact Riemann surfaces -/

section AeppliExactRiemannSurface

/-- On a complex `1`-manifold modelled on `ℂ`, every smooth complex `(2, 0)`-form vanishes. -/
theorem SmoothForm.IsOfType.eq_zero_of_complexOneManifold_two_zero
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    {k : ℕ} {η : SmoothForm 𝓘(ℝ, ℂ) C ℂ k}
    (hη : η.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold ℂ C) 2 0) :
    η = 0 :=
  hη.eq_zero_of_finrank_lt_left (by simp)

/-- On a complex `1`-manifold modelled on `ℂ`, every smooth complex `(0, 2)`-form vanishes. -/
theorem SmoothForm.IsOfType.eq_zero_of_complexOneManifold_zero_two
    {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    {k : ℕ} {η : SmoothForm 𝓘(ℝ, ℂ) C ℂ k}
    (hη : η.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold ℂ C) 0 2) :
    η = 0 :=
  hη.eq_zero_of_finrank_lt_right (by simp)

/-- On a complex `1`-manifold `C`, the holomorphic pullback of any `(1, 1)` Aeppli-exact smooth
form on `M` is `d`-exact: if `θ = ∂α + ∂bar β`, then `γ^* θ = d(γ^*(α + β))`. -/
theorem mpullback_mem_complexExactForms_of_mem_aeppliExactForms
    {C E M : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {γ : C → M} (hγ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ γ)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) γ)
    {θ : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 1 1}
    (hθ : θ ∈ Aeppli.exactForms E M ℂ 1 1) :
    SmoothForm.mpullback γ hγ θ.1 ∈ complexExactForms 𝓘(ℝ, ℂ) C 2 := by
  rw [Aeppli.exactForms_def, Submodule.mem_sup] at hθ
  obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hsum⟩ := hθ
  rw [Aeppli.mem_delExactForms_succ] at hθ₁
  rw [Aeppli.mem_delBarExactForms_succ] at hθ₂
  obtain ⟨α, rfl⟩ := hθ₁
  obtain ⟨β, rfl⟩ := hθ₂
  let JC := SmoothAlmostComplexStructure.ofComplexManifold ℂ C
  let JM := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hdelBar_α : JC.delBar (SmoothForm.mpullback γ hγ α.1) = 0 :=
    ((((JM.mem_typeForms 0 1 α.1).mp α.2).mpullback
      hγ hJ).delBar).eq_zero_of_complexOneManifold_zero_two
  have hdel_β : JC.del (SmoothForm.mpullback γ hγ β.1) = 0 :=
    ((((JM.mem_typeForms 1 0 β.1).mp β.2).mpullback
      hγ hJ).del).eq_zero_of_complexOneManifold_two_zero
  have hθ_val : θ.1 = JM.del α.1 + JM.delBar β.1 := by
    have hcoe := congrArg Subtype.val hsum
    rw [Submodule.coe_add, SmoothAlmostComplexStructure.coe_delType,
      SmoothAlmostComplexStructure.coe_delBarType] at hcoe
    exact hcoe.symm
  rw [complexExactForms_succ, LinearMap.mem_range]
  refine ⟨SmoothForm.mpullback γ hγ (α.1 + β.1), ?_⟩
  have h1 := (SmoothAlmostComplexStructure.mpullback_del JC hγ hJ α.1).symm
  have h2 := (SmoothAlmostComplexStructure.mpullback_delBar JC hγ hJ β.1).symm
  rw [hθ_val, complexMextDerivₗ_apply,
    SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    map_add, map_add, map_add, map_add, hdelBar_α, hdel_β, add_zero]
  rw [zero_add (JC.delBar (SmoothForm.mpullback γ hγ β.1))]
  exact congrArg₂ (· + ·) h1 h2

/-- **Aeppli-exact vanishing on compact Riemann surfaces (real form version).** Let `C` be a
compact Hausdorff complex `1`-manifold with orientation `o`, let `γ : C → M` be holomorphic, and
let `θ` be a smooth real `2`-form on `M` whose complexification has type `(1, 1)` and lies in
`Aeppli.exactForms E M ℂ 1 1`. Then `∫_C γ^* θ = 0`. -/
theorem integralTopForm_mpullback_eq_zero_of_mem_aeppliExactForms
    {C E M : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [CompactSpace C] [T2Space C]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) C (Fin 2))
    {γ : C → M} (hγ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ γ)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) γ)
    {θ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hθ_type : (SmoothForm.mapCoeff Complex.ofRealCLM θ).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1)
    (hθ_exact : (⟨SmoothForm.mapCoeff Complex.ofRealCLM θ,
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).mem_typeForms 1 1 _).mpr hθ_type⟩ :
        (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 1 1) ∈
      Aeppli.exactForms E M ℂ 1 1) :
    integralTopForm o (SmoothForm.mpullback γ hγ θ).1 = 0 := by
  have hex := mpullback_mem_complexExactForms_of_mem_aeppliExactForms hγ hJ hθ_exact
  have hreal_ex : SmoothForm.mpullback γ hγ θ ∈ exactForms 𝓘(ℝ, ℂ) C 2 := by
    have hre := ((mem_complexExactForms_iff_realPart_imaginaryPart 𝓘(ℝ, ℂ) _).mp hex).1
    have hEq : SmoothForm.mapCoeff Complex.reCLM
        (SmoothForm.mpullback γ hγ (SmoothForm.mapCoeff Complex.ofRealCLM θ)) =
        SmoothForm.mpullback γ hγ θ := by
      rw [SmoothForm.mpullback_mapCoeff, ← LinearMap.comp_apply, ← SmoothForm.mapCoeff_comp]
      have hcomp : Complex.reCLM.comp Complex.ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by
        ext; simp
      rw [hcomp, SmoothForm.mapCoeff_id, LinearMap.id_apply]
    rwa [hEq] at hre
  rw [exactForms_succ, LinearMap.mem_range] at hreal_ex
  obtain ⟨η, hη⟩ := hreal_ex
  rw [← hη, mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (η.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

/-- **Aeppli-exact vanishing on compact Riemann surfaces (complex form version).** For any
`(1, 1)` Aeppli-exact smooth complex form `θ` on `M` and holomorphic `γ : C → M` from a compact
Hausdorff complex `1`-manifold `C`, both the real and imaginary parts of `γ^* θ` integrate to `0`
against any orientation `o` on `C`. -/
theorem integralTopForm_mpullback_re_im_eq_zero_of_mem_aeppliExactForms
    {C E M : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) ∞ C]
    [CompactSpace C] [T2Space C]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) C (Fin 2))
    {γ : C → M} (hγ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ γ)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ C)
      (SmoothAlmostComplexStructure.ofComplexManifold E M) γ)
    {θ : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 1 1}
    (hθ : θ ∈ Aeppli.exactForms E M ℂ 1 1) :
    integralTopForm o
        (SmoothForm.mapCoeff Complex.reCLM (SmoothForm.mpullback γ hγ θ.1)).1 = 0 ∧
      integralTopForm o
        (SmoothForm.mapCoeff Complex.imCLM (SmoothForm.mpullback γ hγ θ.1)).1 = 0 := by
  have hex := (mem_complexExactForms_iff_realPart_imaginaryPart 𝓘(ℝ, ℂ) _).mp
    (mpullback_mem_complexExactForms_of_mem_aeppliExactForms hγ hJ hθ)
  refine ⟨?_, ?_⟩
  · rw [exactForms_succ, LinearMap.mem_range] at hex
    obtain ⟨η, hη⟩ := hex.1
    rw [← hη, mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o (η.isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact
  · rw [exactForms_succ, LinearMap.mem_range] at hex
    obtain ⟨η, hη⟩ := hex.2
    rw [← hη, mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o (η.isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact

end AeppliExactRiemannSurface

/-! ### 3. Pointwise and manifold `(p, p)`-positivity, pullback rank dichotomy, and currents -/

section PointwiseStrictPositivity

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- Pointwise **strict `(p, p)`-positivity** of a complex alternating `2p`-form `φ` for `J`:
`φ` is weakly nonnegative (`IsWeaklyNonnegPPForm J p φ`) and evaluates to a strictly positive real
number on every `ℝ`-linearly independent interleaved tuple
`(v₀, J v₀, …, v_{p-1}, J v_{p-1})`. -/
def IsStrictlyPosPPForm (J : V →L[ℝ] V) (p : ℕ)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) : Prop :=
  IsWeaklyNonnegPPForm J p φ ∧
    ∀ v : Fin p → V, LinearIndependent ℝ (interleaveJ J v) → 0 < (φ (interleaveJ J v)).re

/-- Definitional equality for `TauCeti.IsStrictlyPosPPForm`. -/
theorem isStrictlyPosPPForm_def (J : V →L[ℝ] V) (p : ℕ)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    IsStrictlyPosPPForm J p φ = (IsWeaklyNonnegPPForm J p φ ∧
      ∀ v : Fin p → V,
        LinearIndependent ℝ (interleaveJ J v) → 0 < (φ (interleaveJ J v)).re) := rfl

@[simp, grind =]
theorem isStrictlyPosPPForm_iff (J : V →L[ℝ] V) (p : ℕ)
    (φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ) :
    IsStrictlyPosPPForm J p φ ↔ IsWeaklyNonnegPPForm J p φ ∧
      ∀ v : Fin p → V,
        LinearIndependent ℝ (interleaveJ J v) → 0 < (φ (interleaveJ J v)).re := Iff.rfl

/-- Every strictly positive `(p, p)`-form is weakly nonnegative. -/
theorem IsStrictlyPosPPForm.isWeaklyNonnegPPForm {J : V →L[ℝ] V} {p : ℕ}
    {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : IsStrictlyPosPPForm J p φ) :
    IsWeaklyNonnegPPForm J p φ := hφ.1

/-- Strict `(p, p)`-positivity is closed under addition. -/
theorem IsStrictlyPosPPForm.add {J : V →L[ℝ] V} {p : ℕ}
    {φ η : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrictlyPosPPForm J p φ) (hη : IsStrictlyPosPPForm J p η) :
    IsStrictlyPosPPForm J p (φ + η) :=
  ⟨hφ.1.add hη.1, fun v hv ↦ by simp [add_pos (hφ.2 v hv) (hη.2 v hv)]⟩

/-- Adding a weakly nonnegative `(p, p)`-form to a strictly positive `(p, p)`-form preserves strict
positivity. -/
theorem IsStrictlyPosPPForm.add_weaklyNonneg {J : V →L[ℝ] V} {p : ℕ}
    {φ η : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrictlyPosPPForm J p φ) (hη : IsWeaklyNonnegPPForm J p η) :
    IsStrictlyPosPPForm J p (φ + η) :=
  ⟨hφ.1.add hη, fun v hv ↦ by simp [add_pos_of_pos_of_nonneg (hφ.2 v hv) (hη.2 v).2]⟩

/-- Strict `(p, p)`-positivity is closed under positive real scaling. -/
theorem IsStrictlyPosPPForm.smul_pos {J : V →L[ℝ] V} {p : ℕ}
    {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrictlyPosPPForm J p φ) {c : ℝ} (hc : 0 < c) :
    IsStrictlyPosPPForm J p (c • φ) :=
  ⟨hφ.1.smul_nonneg hc.le, fun v hv ↦ by simp [mul_pos hc (hφ.2 v hv)]⟩

/-- Interleaving commutes with a `J`-intertwining continuous linear map. -/
theorem interleaveJ_comp {K : W →L[ℝ] W} {J : V →L[ℝ] V} {L : W →L[ℝ] V}
    (hL : ∀ w, J (L w) = L (K w)) {p : ℕ} (v : Fin p → W) :
    interleaveJ J (L ∘ v) = L ∘ interleaveJ K v := by
  ext m; simp only [interleaveJ_apply, Function.comp_apply]; split_ifs
  · rfl
  · exact hL _

/-- **Pullback preserves weak `(p, p)`-positivity** along any `J`-intertwining continuous linear
map. -/
theorem IsWeaklyNonnegPPForm.compContinuousLinearMap {K : W →L[ℝ] W} {J : V →L[ℝ] V}
    {L : W →L[ℝ] V} (hL : ∀ w, J (L w) = L (K w)) {p : ℕ}
    {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : IsWeaklyNonnegPPForm J p φ) :
    IsWeaklyNonnegPPForm K p (φ.compContinuousLinearMap L) := by
  refine ⟨hφ.1.compContinuousLinearMap hL, fun v ↦ ?_⟩
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← interleaveJ_comp hL]
  exact hφ.2 (L ∘ v)

/-- **Injective pullback preserves strict `(p, p)`-positivity** along a `J`-intertwining continuous
linear map. -/
theorem IsStrictlyPosPPForm.compContinuousLinearMap_of_injective {K : W →L[ℝ] W}
    {J : V →L[ℝ] V} {L : W →L[ℝ] V} (hL : ∀ w, J (L w) = L (K w))
    (hinj : Function.Injective L) {p : ℕ} {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrictlyPosPPForm J p φ) :
    IsStrictlyPosPPForm K p (φ.compContinuousLinearMap L) := by
  refine ⟨hφ.1.compContinuousLinearMap hL, fun v hv ↦ ?_⟩
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ← interleaveJ_comp hL]
  refine hφ.2 (L ∘ v) ?_
  rw [interleaveJ_comp hL]
  exact hv.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)

end PointwiseStrictPositivity

/-- **Rank-drop vanishing for `(p, q)`-forms.** Let `U` be a finite-dimensional complex normed
space, `V` a complex normed space, and `L : U →L[ℂ] V` a continuous `ℂ`-linear map whose range
has complex dimension `< p`. Then the pullback along `L.restrictScalars ℝ` of any `(p, q)`-form
on `V` vanishes identically. -/
theorem ContinuousAlternatingMap.IsOfType.compContinuousLinearMap_eq_zero_of_finrank_range_lt
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : U →L[ℂ] V} {k p q : ℕ} {φ : V [⋀^Fin k]→L[ℝ] ℂ}
    (hφ : φ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p q)
    (hrank : Module.finrank ℂ (LinearMap.range (L : U →ₗ[ℂ] V)) < p) :
    φ.compContinuousLinearMap (L.restrictScalars ℝ) = 0 := by
  let R : Submodule ℂ V := LinearMap.range (L : U →ₗ[ℂ] V)
  have : FiniteDimensional ℂ R :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (L : U →ₗ[ℂ] V))
  let ιR : R →L[ℝ] V := (R.subtypeL).restrictScalars ℝ
  have hι : ∀ w : R, (Complex.I • ContinuousLinearMap.id ℝ V) (ιR w) =
      ιR ((Complex.I • ContinuousLinearMap.id ℝ R) w) := fun w ↦ by simp [ιR]
  have hR0 : φ.compContinuousLinearMap ιR = 0 :=
    (hφ.compContinuousLinearMap hι).eq_zero_of_finrank_lt_left hrank
  ext v
  have hval := congrArg
    (fun T : R [⋀^Fin k]→L[ℝ] ℂ ↦ T fun i ↦ ⟨L (v i), ⟨v i, rfl⟩⟩) hR0
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ContinuousLinearMap.coe_restrictScalars',
    Submodule.coe_subtypeL, Submodule.coe_subtype, Function.comp_def, ιR] using hval

section ComplexInterleaveBridge

/-- On a complex vector space, `interleaveJ (I • id) v` equals `TauCeti.complexToRealFamily v`. -/
theorem interleaveJ_complex_eq_complexToRealFamily {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
    {p : ℕ} (v : Fin p → E) :
    interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) v = complexToRealFamily v := by
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv p).surjective j
  rw [complexToRealFamily_complexRealIndexEquiv, interleaveJ_apply]
  fin_cases k
  · have hval : (complexRealIndexEquiv p (i, 0)).1 = 2 * i.1 := by simp
    have heven : (complexRealIndexEquiv p (i, 0)).1 % 2 = 0 := by omega
    have hidx : (⟨(complexRealIndexEquiv p (i, 0)).1 / 2, by omega⟩ : Fin p) = i :=
      Fin.ext (by dsimp only; omega)
    change (if (complexRealIndexEquiv p (i, 0)).1 % 2 = 0 then
        v ⟨(complexRealIndexEquiv p (i, 0)).1 / 2, _⟩
      else (Complex.I • ContinuousLinearMap.id ℝ E)
        (v ⟨(complexRealIndexEquiv p (i, 0)).1 / 2, _⟩)) =
      Complex.basisOneI 0 • v i
    simp only [heven, ↓reduceIte, hidx, Complex.coe_basisOneI, Matrix.cons_val_zero, one_smul]
  · have hval : (complexRealIndexEquiv p (i, 1)).1 = 2 * i.1 + 1 := by simp
    have hodd : (complexRealIndexEquiv p (i, 1)).1 % 2 ≠ 0 := by omega
    have hidx : (⟨(complexRealIndexEquiv p (i, 1)).1 / 2, by omega⟩ : Fin p) = i :=
      Fin.ext (by dsimp only; omega)
    change (if (complexRealIndexEquiv p (i, 1)).1 % 2 = 0 then
        v ⟨(complexRealIndexEquiv p (i, 1)).1 / 2, _⟩
      else (Complex.I • ContinuousLinearMap.id ℝ E)
        (v ⟨(complexRealIndexEquiv p (i, 1)).1 / 2, _⟩)) =
      Complex.basisOneI 1 • v i
    simp only [hodd, ↓reduceIte, hidx, Complex.coe_basisOneI, Matrix.cons_val_one,
      Matrix.cons_val_zero, _root_.smul_apply, ContinuousLinearMap.id_apply]

/-- For a complex vector space `E`, `interleaveJ (I • id) v` is `ℝ`-linearly independent iff `v`
is `ℂ`-linearly independent. -/
theorem linearIndependent_interleaveJ_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [ContinuousConstSMul ℂ E]
    {p : ℕ} (v : Fin p → E) :
    LinearIndependent ℝ (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) v) ↔
      LinearIndependent ℂ v := by
  rw [interleaveJ_complex_eq_complexToRealFamily]
  have hsmul (r : ℝ) (x : E) : (r : ℂ) • x = r • x := by
    rw [← algebraMap_smul ℂ r x]; rfl
  constructor
  · intro hli
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    let g : Fin (2 * p) → ℝ := fun j ↦
      let ik := (complexRealIndexEquiv p).symm j
      if ik.2 = 0 then (c ik.1).re else (c ik.1).im
    have hsum : ∑ j : Fin (2 * p), g j • complexToRealFamily v j = 0 := by
      rw [← (complexRealIndexEquiv p).sum_comp]
      simp only [g, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hterm (i : Fin p) :
          ∑ k : Fin 2, (if k = 0 then (c i).re else (c i).im) •
            complexToRealFamily v (complexRealIndexEquiv p (i, k)) = c i • v i := by
        rw [Fin.sum_univ_two]
        simp only [complexToRealFamily_complexRealIndexEquiv, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_smul]
        rw [← hsmul (c i).re, ← hsmul (c i).im, ← mul_smul, ← add_smul, Complex.re_add_im]
      simpa only [hterm] using hc
    have hg0 := hli g hsum
    intro i
    have hre := hg0 (complexRealIndexEquiv p (i, 0))
    have him := hg0 (complexRealIndexEquiv p (i, 1))
    simp only [g, Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one] at hre him
    exact Complex.ext hre him
  · intro hli
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    let c : Fin p → ℂ := fun i ↦
      Complex.ofReal (g (complexRealIndexEquiv p (i, 0))) +
        Complex.ofReal (g (complexRealIndexEquiv p (i, 1))) * Complex.I
    have hsum : ∑ i : Fin p, c i • v i = 0 := by
      rw [← (complexRealIndexEquiv p).sum_comp, Fintype.sum_prod_type] at hg
      have hterm (i : Fin p) :
          c i • v i = ∑ k : Fin 2,
            g (complexRealIndexEquiv p (i, k)) •
              complexToRealFamily v (complexRealIndexEquiv p (i, k)) := by
        rw [Fin.sum_univ_two]
        simp only [c, complexToRealFamily_complexRealIndexEquiv, Complex.coe_basisOneI,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, add_smul, mul_smul, hsmul]
      simpa only [hterm] using hg
    have hc0 := hli c hsum
    intro j
    obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv p).surjective j
    fin_cases k
    · simpa [c] using congrArg Complex.re (hc0 i)
    · simpa [c] using congrArg Complex.im (hc0 i)

/-- Scaling of a `2p`-form on an interleaved tuple under a `ℂ`-linear change of frame: if `u` is
`ℂ`-linearly independent and each `v i ∈ span ℂ (range u)`, then `φ (interleaveJ J v)` is a
nonnegative real multiple (`Complex.normSq (det T)`) of `φ (interleaveJ J u)`, strictly positive
when `v` is `ℂ`-linearly independent. -/
theorem apply_interleaveJ_eq_normSq_det_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℕ} (φ : E [⋀^Fin (2 * p)]→L[ℝ] ℂ)
    {u v : Fin p → E} (hu : LinearIndependent ℂ u)
    (hv_span : ∀ i, v i ∈ Submodule.span ℂ (Set.range u)) :
    ∃ r : ℝ, 0 ≤ r ∧ (LinearIndependent ℂ v → 0 < r) ∧
      φ (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) v) =
        r • φ (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) u) := by
  classical
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range u)
  let bC : Module.Basis (Fin p) ℂ S := Module.Basis.span hu
  let bR : Module.Basis (Fin (2 * p)) ℝ S :=
    bC.complexToReal.reindex (complexRealIndexEquiv p)
  let vS : Fin p → S := fun i ↦ ⟨v i, hv_span i⟩
  let T : S →ₗ[ℂ] S := bC.constr ℂ vS
  have hT_apply (i : Fin p) : T (bC i) = vS i := Module.Basis.constr_basis bC ℂ vS i
  have hTR_apply (j : Fin (2 * p)) :
      (T.restrictScalars ℝ) (bR j) = complexToRealFamily vS j := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv p).surjective j
    change T (bC.complexToReal.reindex (complexRealIndexEquiv p)
      (complexRealIndexEquiv p (i, k))) = _
    rw [bC.coe_complexToReal_reindex_complexRealIndexEquiv,
      complexToRealFamily_complexRealIndexEquiv, complexToRealFamily_complexRealIndexEquiv,
      map_smul, hT_apply]
  let φS : S [⋀^Fin (2 * p)]→ₗ[ℝ] ℂ :=
    φ.toAlternatingMap.compLinearMap (S.subtype.restrictScalars ℝ)
  have hcomp := φS.compLinearMap_eq_det_smul bR (T.restrictScalars ℝ)
  have hdet : LinearMap.det (T.restrictScalars ℝ) = Complex.normSq (LinearMap.det T) :=
    LinearMap.det_restrictScalars_eq_normSq T
  refine ⟨Complex.normSq (LinearMap.det T), Complex.normSq_nonneg _, fun hv_li ↦ ?_, ?_⟩
  · refine Complex.normSq_pos.mpr ?_
    have hT_inj : Function.Injective T := by
      have hli_vS : LinearIndependent ℂ vS :=
        LinearIndependent.of_comp S.subtype (by simpa [Function.comp_def, vS] using hv_li)
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, ← bC.sum_repr x, _root_.map_sum] at hx
      have h0 := (Fintype.linearIndependent_iff.mp hli_vS) _
        (by simpa only [map_smul, hT_apply] using hx)
      rw [← bC.sum_repr x]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_smul]
    have : FiniteDimensional ℂ S := Module.Finite.of_basis bC
    exact (LinearEquiv.ofBijective T
      ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩).isUnit_det'.ne_zero
  · have heval := congrArg (fun A : S [⋀^Fin (2 * p)]→ₗ[ℝ] ℂ ↦ A bR) hcomp
    simp only [AlternatingMap.compLinearMap_apply, _root_.smul_apply, hdet] at heval
    have hLHS : φS (fun j ↦ (T.restrictScalars ℝ) (bR j)) =
        φ (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) v) := by
      rw [interleaveJ_complex_eq_complexToRealFamily]
      change φ (fun j ↦ ((T.restrictScalars ℝ) (bR j) : E)) = _
      congr 1; funext j; rw [hTR_apply j]
      obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv p).surjective j
      simp [complexToRealFamily_complexRealIndexEquiv, vS]
    have hRHS : φS bR = φ (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) u) := by
      rw [interleaveJ_complex_eq_complexToRealFamily]
      change φ (fun j ↦ (bR j : E)) = _
      congr 1; funext j
      obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv p).surjective j
      change (bC.complexToReal.reindex (complexRealIndexEquiv p)
        (complexRealIndexEquiv p (i, k)) : E) = _
      rw [bC.coe_complexToReal_reindex_complexRealIndexEquiv,
        complexToRealFamily_complexRealIndexEquiv, complexToRealFamily_complexRealIndexEquiv,
        Submodule.coe_smul]
      congr 1; exact congrArg Subtype.val (Module.Basis.span_apply hu i)
    rwa [hLHS, hRHS] at heval

end ComplexInterleaveBridge

section ManifoldPositivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E) in
/-- A smooth complex `2p`-form on `M` is **weakly positive** of bidegree `(p, p)` when at every
point `x : M` it satisfies `IsWeaklyNonnegPPForm` for `ofComplexManifold E M`. -/
def SmoothForm.IsWeaklyPosPPForm (p : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) : Prop :=
  ∀ x : M, IsWeaklyNonnegPPForm
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p (φ.1 x)

/-- Definitional characterization of `SmoothForm.IsWeaklyPosPPForm`. -/
theorem SmoothForm.isWeaklyPosPPForm_def (p : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) :
    φ.IsWeaklyPosPPForm E p = ∀ x : M, IsWeaklyNonnegPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p (φ.1 x) := rfl

@[simp, grind =]
theorem SmoothForm.isWeaklyPosPPForm_iff (p : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) :
    φ.IsWeaklyPosPPForm E p ↔ ∀ x : M, IsWeaklyNonnegPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p (φ.1 x) := Iff.rfl

variable (E) in
/-- A smooth complex `2p`-form on `M` is **strictly positive on `U ⊆ M`** of bidegree `(p, p)`
when it is weakly positive on `M` and strictly positive at every `x ∈ U`. -/
def SmoothForm.IsStrictlyPosPPFormOn (p : ℕ) (U : Set M)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) : Prop :=
  φ.IsWeaklyPosPPForm E p ∧ ∀ x ∈ U, IsStrictlyPosPPForm
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p (φ.1 x)

/-- Definitional characterization of `SmoothForm.IsStrictlyPosPPFormOn`. -/
theorem SmoothForm.isStrictlyPosPPFormOn_def (p : ℕ) (U : Set M)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) :
    φ.IsStrictlyPosPPFormOn E p U = (φ.IsWeaklyPosPPForm E p ∧ ∀ x ∈ U, IsStrictlyPosPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p (φ.1 x)) := rfl

@[simp, grind =]
theorem SmoothForm.isStrictlyPosPPFormOn_iff (p : ℕ) (U : Set M)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) :
    φ.IsStrictlyPosPPFormOn E p U ↔ φ.IsWeaklyPosPPForm E p ∧ ∀ x ∈ U, IsStrictlyPosPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p (φ.1 x) := Iff.rfl

variable (E) in
/-- A smooth real `2(n - 1)`-form `Ω` on an `n`-dimensional complex manifold (`n ≥ 2`,
`Module.finrank ℂ E = n`) is a **balanced form** (Michelsohn) when it is `d`-closed and its
complexification is strictly positive of bidegree `(n - 1, n - 1)` everywhere on `M`. -/
def SmoothForm.IsBalancedForm (n : ℕ)
    (Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 1))) : Prop :=
  2 ≤ n ∧ Module.finrank ℂ E = n ∧
    mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1)) Ω = 0 ∧
    (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsStrictlyPosPPFormOn E (n - 1) Set.univ

/-- Definitional characterization of `SmoothForm.IsBalancedForm`. -/
theorem SmoothForm.isBalancedForm_def (n : ℕ)
    (Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 1))) :
    Ω.IsBalancedForm E n = (2 ≤ n ∧ Module.finrank ℂ E = n ∧
      mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1)) Ω = 0 ∧
      (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsStrictlyPosPPFormOn E (n - 1) Set.univ) := rfl

@[simp, grind =]
theorem SmoothForm.isBalancedForm_iff (n : ℕ)
    (Ω : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (n - 1))) :
    Ω.IsBalancedForm E n ↔ 2 ≤ n ∧ Module.finrank ℂ E = n ∧
      mextDerivₗ 𝓘(ℝ, E) (2 * (n - 1)) Ω = 0 ∧
      (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsStrictlyPosPPFormOn E (n - 1) Set.univ := Iff.rfl

/-- Every weakly positive `(p, p)`-form has global bidegree `(p, p)`. -/
theorem SmoothForm.IsWeaklyPosPPForm.isOfType {p : ℕ} {φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)}
    (hφ : φ.IsWeaklyPosPPForm E p) :
    φ.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) p p :=
  SmoothForm.isOfType_iff_forall.mpr ⟨(two_mul p).symm, fun x ↦ (hφ x).1⟩

/-- The zero smooth `2p`-form is weakly positive. -/
theorem SmoothForm.isWeaklyPosPPForm_zero (p : ℕ) :
    (0 : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)).IsWeaklyPosPPForm E p :=
  fun _ ↦ isWeaklyNonnegPPForm_zero _ p

/-- Weak `(p, p)`-positivity on `M` is closed under addition. -/
theorem SmoothForm.IsWeaklyPosPPForm.add {p : ℕ} {φ ψ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)}
    (hφ : φ.IsWeaklyPosPPForm E p) (hψ : ψ.IsWeaklyPosPPForm E p) :
    (φ + ψ).IsWeaklyPosPPForm E p := fun x ↦ (hφ x).add (hψ x)

/-- Weak `(p, p)`-positivity on `M` is closed under nonnegative real scaling. -/
theorem SmoothForm.IsWeaklyPosPPForm.smul_nonneg {p : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)} (hφ : φ.IsWeaklyPosPPForm E p) {c : ℝ}
    (hc : 0 ≤ c) : (c • φ).IsWeaklyPosPPForm E p := fun x ↦ (hφ x).smul_nonneg hc

/-- **Kähler equivalence in bidegree `(1, 1)`**: a smooth real `2`-form `σ` on a complex manifold
`M` is Kähler iff `σ` is `d`-closed and its complexification is strictly positive of bidegree
`(1, 1)` everywhere on `M`. -/
theorem SmoothTwoForm.isKahler_iff_isClosed_and_isStrictlyPosPPFormOn
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsKahler E ↔ σ.IsClosed ∧
      (SmoothForm.mapCoeff Complex.ofRealCLM σ).IsStrictlyPosPPFormOn E 1 Set.univ := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [SmoothTwoForm.isKahler_iff, SmoothForm.isStrictlyPosPPFormOn_iff,
    SmoothForm.isWeaklyPosPPForm_iff]
  have hinter (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, E) x) :
      interleaveJ (J.toEndomorphism x) v = ![v 0, J x (v 0)] := by
    ext m; fin_cases m <;> simp [interleaveJ_apply]
  constructor
  · rintro ⟨hclosed, hcompat⟩
    have htype := (SmoothTwoForm.invariant_iff_isOfType_one_one σ J).mp hcompat.invariant
    have htame := (SmoothTwoForm.tames_iff (form := σ) (J := J)).mp hcompat.tames
    have hweak : ∀ x : M, IsWeaklyNonnegPPForm (J.toEndomorphism x) 1
        ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x) := fun x ↦ ⟨htype.apply x, fun v ↦ by
      rw [hinter x v, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, ?_⟩
      by_cases h0 : v 0 = 0
      · have hJ0 : J x 0 = 0 := (J.toEndomorphism x).map_zero
        rw [h0, hJ0]
        have hzero : (σ.1 x) ![0, 0] = 0 := (σ.1 x).map_coord_zero (0 : Fin 2) rfl
        rw [hzero]
      · rw [← SmoothBundleForm.eval₂_apply]
        exact (htame x (v 0) h0).le⟩
    refine ⟨hclosed, hweak, fun x _ ↦ ⟨hweak x, fun v hv ↦ ?_⟩⟩
    rw [hinter x v, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, ← SmoothBundleForm.eval₂_apply]
    refine htame x (v 0) fun hzero ↦ ?_
    have hne := hv.ne_zero (0 : Fin 2)
    rw [hinter x v] at hne
    exact hne (by simpa using hzero)
  · rintro ⟨hclosed, ⟨hweak, hstrict⟩⟩
    refine ⟨hclosed, ⟨(SmoothTwoForm.invariant_iff_isOfType_one_one σ J).mpr
      (SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ (hweak x).1⟩),
      (SmoothTwoForm.tames_iff (form := σ) (J := J)).mpr fun x v hv ↦ ?_⟩⟩
    have hli : LinearIndependent ℝ (interleaveJ (J.toEndomorphism x) ![v]) := by
      have hJeq : J.toEndomorphism x = Complex.I • ContinuousLinearMap.id ℝ E :=
        SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold x
      rw [hJeq]
      change LinearIndependent ℝ
        (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ E) (![(v : E)] : Fin 1 → E))
      rw [linearIndependent_interleaveJ_iff, Fintype.linearIndependent_iff]
      intro c hc i; fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right hv
    have hpos := (hstrict x (Set.mem_univ x)).2 ![v] hli
    rw [hinter x ![v], SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, ← SmoothBundleForm.eval₂_apply] at hpos
    simpa using hpos

/-- On a complex `2`-manifold (`Module.finrank ℂ E = 2`), a smooth real `2`-form is balanced iff
it is Kähler. -/
theorem SmoothForm.isBalancedForm_two_iff_isKahler
    (hdim : Module.finrank ℂ E = 2) (σ : SmoothTwoForm 𝓘(ℝ, E) M) :
    σ.IsBalancedForm E 2 ↔ σ.IsKahler E := by
  rw [SmoothForm.isBalancedForm_iff, SmoothTwoForm.isKahler_iff_isClosed_and_isStrictlyPosPPFormOn,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨le_rfl, hdim, h1, h2⟩⟩

end ManifoldPositivity

section PullbackIntegralDichotomy

variable {EN N EM M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℂ EN] [FiniteDimensional ℂ EN]
  [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℂ, EN) ∞ N]
  [NormedAddCommGroup EM] [NormedSpace ℂ EM]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℂ, EM) ∞ M]

/-- Helper: on a complex manifold `N` of complex dimension `p`, any positively oriented real
tangent basis `c` at `x` is related to `interleaveJ J b` of a complex basis `b` of `EN` by a
positive determinant factor. -/
private theorem exists_pos_apply_eq_interleaveJ_of_orientationAt
    {p : ℕ} (hp : Module.finrank ℂ EN = p)
    (x : N) (c : Module.Basis (Fin (2 * p)) ℝ (TangentSpace 𝓘(ℝ, EN) x))
    (hc : c.orientation =
      ((complexManifoldOrientation EN N).reindex
        (finCongr (congrArg (2 * ·) hp))).orientationAt x)
    (α : TangentSpace 𝓘(ℝ, EN) x [⋀^Fin (2 * p)]→L[ℝ] ℝ) :
    ∃ (b : Fin p → TangentSpace 𝓘(ℝ, EN) x) (r : ℝ),
      LinearIndependent ℝ
        (interleaveJ ((SmoothAlmostComplexStructure.ofComplexManifold EN N).toEndomorphism x) b) ∧
      0 < r ∧
      α c = r * α (interleaveJ
        ((SmoothAlmostComplexStructure.ofComplexManifold EN N).toEndomorphism x) b) := by
  let bC : Module.Basis (Fin p) ℂ EN := (Module.finBasis ℂ EN).reindex (finCongr hp)
  let bR : Module.Basis (Fin (2 * p)) ℝ (TangentSpace 𝓘(ℝ, EN) x) :=
    bC.complexToReal.reindex (complexRealIndexEquiv p)
  have hbR_ori : bR.orientation =
      ((complexManifoldOrientation EN N).reindex
        (finCongr (congrArg (2 * ·) hp))).orientationAt x := by
    rw [Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    change (bC.complexToReal.reindex (complexRealIndexEquiv p)).orientation = _
    rw [Module.Basis.orientation_reindex]
    exact bC.complexOrientation_eq_reindex hp.symm
  have hdet_pos : 0 < bR.det c := by
    rw [← Module.Basis.orientation_eq_iff_det_pos]; exact hbR_ori.trans hc.symm
  have hval : α c = bR.det c * α bR := by
    have h1 := congrArg
      (fun A : TangentSpace 𝓘(ℝ, EN) x [⋀^Fin (2 * p)]→ₗ[ℝ] ℝ ↦ A c)
      (α.toAlternatingMap.eq_basis_det_smulRight bR)
    simpa [AlternatingMap.smulRight_apply, smul_eq_mul] using h1
  have hbR_eq : (⇑bR : Fin (2 * p) → TangentSpace 𝓘(ℝ, EN) x) =
      interleaveJ ((SmoothAlmostComplexStructure.ofComplexManifold EN N).toEndomorphism x)
        (fun i ↦ bC i) := by
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    change ⇑(bC.complexToReal.reindex (complexRealIndexEquiv p)) =
      interleaveJ (Complex.I • ContinuousLinearMap.id ℝ EN) (fun i ↦ bC i)
    rw [interleaveJ_complex_eq_complexToRealFamily]
    exact bC.coe_complexToReal_reindex_complexRealIndexEquiv
  refine ⟨fun i ↦ bC i, bR.det c, ?_, hdet_pos, ?_⟩
  · rw [← hbR_eq]; exact bR.linearIndependent
  · rw [← hbR_eq]; exact hval

private theorem mpullback_apply_basis_nonneg_of_isWeaklyPosPPForm
    {p : ℕ} (hp : Module.finrank ℂ EN = p)
    {g : N → M} (hg : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EM) ∞ g)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold EN N)
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) g)
    {Ω : SmoothForm 𝓘(ℝ, EM) M ℝ (2 * p)}
    (hΩ : (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsWeaklyPosPPForm EM p)
    (x : N) (c : Module.Basis (Fin (2 * p)) ℝ (TangentSpace 𝓘(ℝ, EN) x))
    (hc : c.orientation =
      ((complexManifoldOrientation EN N).reindex
        (finCongr (congrArg (2 * ·) hp))).orientationAt x) :
    0 ≤ (SmoothForm.mpullback g hg Ω).1 x c := by
  obtain ⟨b, r, -, hr, hval⟩ := exists_pos_apply_eq_interleaveJ_of_orientationAt hp x c hc
    ((SmoothForm.mpullback g hg Ω).1 x)
  rw [hval]
  refine mul_nonneg hr.le ?_
  have hcomm : ∀ w,
      (SmoothAlmostComplexStructure.ofComplexManifold EM M).toEndomorphism (g x)
        (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x w) =
      mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x
        ((SmoothAlmostComplexStructure.ofComplexManifold EN N).toEndomorphism x w) :=
    fun w ↦ ((isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute w).symm
  have hge := (((hΩ (g x)).compContinuousLinearMap hcomm).2 b).2
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at hge
  change (0 : ℝ) ≤ (SmoothForm.mpullback g hg Ω).1 x _
  rw [SmoothForm.mpullback_apply]
  exact hge

/-- **Pullback integral nonnegativity.** Let `N` be a complex `p`-manifold (`1 ≤ p`), `M` a
complex manifold, `g : N → M` holomorphic, and `Ω` a smooth real `2p`-form on `M` whose
complexification is weakly positive everywhere. Then `∫_N g^* Ω ≥ 0`. -/
theorem integralTopForm_mpullback_nonneg_of_isWeaklyPosPPForm
    {p : ℕ} (hp : Module.finrank ℂ EN = p) (hp1 : 1 ≤ p)
    {g : N → M} (hg : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EM) ∞ g)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold EN N)
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) g)
    {Ω : SmoothForm 𝓘(ℝ, EM) M ℝ (2 * p)}
    (hΩ : (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsWeaklyPosPPForm EM p) :
    0 ≤ integralTopForm
      ((complexManifoldOrientation EN N).reindex (finCongr (congrArg (2 * ·) hp)))
      (SmoothForm.mpullback g hg Ω).1 := by
  have : NeZero (2 * p) := ⟨by omega⟩
  exact integralTopForm_nonneg _ (mpullback_apply_basis_nonneg_of_isWeaklyPosPPForm hp hg hJ hΩ)

/-- **Pullback integral strict positivity.** Under the hypotheses of
`integralTopForm_mpullback_nonneg_of_isWeaklyPosPPForm` with `N` compact, if
`(mapCoeff ofReal Ω)` is strictly positive on `U ⊆ M`, and at some `x₀ ∈ N`, `g x₀ ∈ U` and
`mfderiv ℂ g x₀` is injective, then `∫_N g^* Ω > 0`. -/
theorem integralTopForm_mpullback_pos_of_isStrictlyPosPPFormOn
    [CompactSpace N]
    {p : ℕ} (hp : Module.finrank ℂ EN = p) (hp1 : 1 ≤ p)
    {g : N → M} (hg : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EM) ∞ g)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold EN N)
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) g)
    {U : Set M} {Ω : SmoothForm 𝓘(ℝ, EM) M ℝ (2 * p)}
    (hΩ : (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsStrictlyPosPPFormOn EM p U)
    {x₀ : N} (hx₀U : g x₀ ∈ U)
    (hinj : Function.Injective (mfderiv 𝓘(ℂ, EN) 𝓘(ℂ, EM) g x₀)) :
    0 < integralTopForm
      ((complexManifoldOrientation EN N).reindex (finCongr (congrArg (2 * ·) hp)))
      (SmoothForm.mpullback g hg Ω).1 := by
  have : NeZero (2 * p) := ⟨by omega⟩
  set o := (complexManifoldOrientation EN N).reindex (finCongr (congrArg (2 * ·) hp))
  have hinjR : Function.Injective (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x₀) :=
    injective_mfderiv_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ) hinj
  let bC : Module.Basis (Fin p) ℂ EN := (Module.finBasis ℂ EN).reindex (finCongr hp)
  let c₀ : Module.Basis (Fin (2 * p)) ℝ (TangentSpace 𝓘(ℝ, EN) x₀) :=
    bC.complexToReal.reindex (complexRealIndexEquiv p)
  have hc₀ : c₀.orientation = o.orientationAt x₀ := by
    rw [Manifold.Orientation.orientationAt_reindex,
      orientationAt_complexManifoldOrientation_eq_complexOrientation]
    change (bC.complexToReal.reindex (complexRealIndexEquiv p)).orientation = _
    rw [Module.Basis.orientation_reindex]; exact bC.complexOrientation_eq_reindex hp.symm
  have hpos₀ : 0 < (SmoothForm.mpullback g hg Ω).1 x₀ c₀ := by
    have hcomm : ∀ w,
        (SmoothAlmostComplexStructure.ofComplexManifold EM M).toEndomorphism (g x₀)
          (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x₀ w) =
        mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x₀
          ((SmoothAlmostComplexStructure.ofComplexManifold EN N).toEndomorphism x₀ w) :=
      fun w ↦ ((isPseudoholomorphic_iff.mp hJ x₀).mfderiv_apply_commute w).symm
    have hstrict₀ := (hΩ.2 (g x₀) hx₀U).compContinuousLinearMap_of_injective hcomm hinjR
    have hc₀_eq : (⇑c₀ : Fin (2 * p) → TangentSpace 𝓘(ℝ, EN) x₀) =
        interleaveJ ((SmoothAlmostComplexStructure.ofComplexManifold EN N).toEndomorphism x₀)
          (fun i ↦ bC i) := by
      rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
      change ⇑(bC.complexToReal.reindex (complexRealIndexEquiv p)) =
        interleaveJ (Complex.I • ContinuousLinearMap.id ℝ EN) (fun i ↦ bC i)
      rw [interleaveJ_complex_eq_complexToRealFamily]
      exact bC.coe_complexToReal_reindex_complexRealIndexEquiv
    have hgt := hstrict₀.2 (fun i ↦ bC i) (by rw [← hc₀_eq]; exact c₀.linearIndependent)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, Complex.ofReal_re, ← hc₀_eq] at hgt
    change (0 : ℝ) < (SmoothForm.mpullback g hg Ω).1 x₀ c₀
    rw [SmoothForm.mpullback_apply]; exact hgt
  exact integralTopForm_pos o ((SmoothForm.mpullback g hg Ω).isSmoothForm.of_le bot_le)
    (isClosed_tsupport _).isCompact
    (mpullback_apply_basis_nonneg_of_isWeaklyPosPPForm hp hg hJ hΩ.1)
    ⟨x₀, c₀, hc₀, hpos₀⟩

/-- **Pullback vanishing under dense rank drop.** If `g : N → M` is holomorphic, `Ω` is a smooth
real `2p`-form on `M` whose complexification has bidegree `(p, p)`, and on a dense subset `D ⊆ N`
the complex derivative `mfderiv ℂ g x` has complex rank `< p`, then `g^* Ω = 0` everywhere on
`N`. -/
theorem mpullback_eq_zero_of_dense_finrank_range_lt
    {p : ℕ} {g : N → M} (hg : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EM) ∞ g)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold EN N)
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) g)
    {Ω : SmoothForm 𝓘(ℝ, EM) M ℝ (2 * p)}
    (hΩ : (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) p p)
    {D : Set N} (hD : Dense D)
    (hrank : ∀ x ∈ D, Module.finrank ℂ (LinearMap.range
      (mfderiv 𝓘(ℂ, EN) 𝓘(ℂ, EM) g x :
        TangentSpace 𝓘(ℂ, EN) x →ₗ[ℂ] TangentSpace 𝓘(ℂ, EM) (g x))) < p) :
    SmoothForm.mpullback g hg Ω = 0 := by
  have hzero_on : D ⊆ {x : N | (SmoothForm.mpullback g hg Ω).1 x = 0} := by
    intro x hx
    have hmd : MDifferentiableAt 𝓘(ℂ, EN) 𝓘(ℂ, EM) g x :=
      isPseudoholomorphicAt_ofComplexManifold_iff.mp (isPseudoholomorphic_iff.mp hJ x)
    let L : EN →L[ℂ] EM := mfderiv 𝓘(ℂ, EN) 𝓘(ℂ, EM) g x
    have hL_eq : L.restrictScalars ℝ = mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x := by
      ext v; exact (DFunLike.congr_fun (hmd.mfderiv_restrictScalars ℝ) v).symm
    have hφx : ((SmoothForm.mapCoeff Complex.ofRealCLM Ω).1 (g x)).IsOfType
        (Complex.I • ContinuousLinearMap.id ℝ EM) p p := by
      have h := hΩ.apply (g x)
      rwa [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at h
    have hcomp0 :=
      ContinuousAlternatingMap.IsOfType.compContinuousLinearMap_eq_zero_of_finrank_range_lt
        hφx (L := L) (hrank x hx)
    rw [hL_eq] at hcomp0
    ext v
    have hv := congrArg (fun A : EN [⋀^Fin (2 * p)]→L[ℝ] ℂ ↦ A v) hcomp0
    have hv' : ((Ω.1 (g x)
        (fun i ↦ mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x (v i)) : ℝ) : ℂ) = 0 := by
      change ((SmoothForm.mapCoeff Complex.ofRealCLM Ω).1 (g x)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EM) g x) v = 0 at hv
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply] at hv
      exact hv
    change (SmoothForm.mpullback g hg Ω).1 x v = 0
    rw [SmoothForm.mpullback_apply]; exact Complex.ofReal_eq_zero.mp hv'
  have hclosed : IsClosed {x : N | (SmoothForm.mpullback g hg Ω).1 x = 0} :=
    (SmoothForm.mpullback g hg Ω).isSmoothForm.isClosed_zeroSet
  have huniv : {x : N | (SmoothForm.mpullback g hg Ω).1 x = 0} = Set.univ :=
    Set.eq_univ_of_subset (hclosed.closure_subset_iff.mpr hzero_on) hD.closure_eq
  exact Subtype.ext (funext fun x ↦ Set.eq_univ_iff_forall.mp huniv x)

/-- **Pullback integral vanishing under dense rank drop.** If `mfderiv ℂ g` has complex rank `< p`
on a dense subset of `N`, then `∫_N g^* Ω = 0` for every smooth real `2p`-form `Ω` of bidegree
`(p, p)`. -/
theorem integralTopForm_mpullback_eq_zero_of_dense_finrank_range_lt
    {p : ℕ} (hp : Module.finrank ℂ EN = p)
    {g : N → M} (hg : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EM) ∞ g)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold EN N)
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) g)
    {Ω : SmoothForm 𝓘(ℝ, EM) M ℝ (2 * p)}
    (hΩ : (SmoothForm.mapCoeff Complex.ofRealCLM Ω).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold EM M) p p)
    {D : Set N} (hD : Dense D)
    (hrank : ∀ x ∈ D, Module.finrank ℂ (LinearMap.range
      (mfderiv 𝓘(ℂ, EN) 𝓘(ℂ, EM) g x :
        TangentSpace 𝓘(ℂ, EN) x →ₗ[ℂ] TangentSpace 𝓘(ℂ, EM) (g x))) < p) :
    integralTopForm
      ((complexManifoldOrientation EN N).reindex (finCongr (congrArg (2 * ·) hp)))
      (SmoothForm.mpullback g hg Ω).1 = 0 := by
  rw [mpullback_eq_zero_of_dense_finrank_range_lt hg hJ hΩ hD hrank]; exact integralTopForm_zero _

end PullbackIntegralDichotomy

/-! ### 4. Currents, positive current cone, and compact-support localization -/

section CurrentsAndLocalization

/-- An algebraic real **current** on a real test-form vector space `Ω` is an `ℝ`-linear
functional `Ω →ₗ[ℝ] ℝ` (`Module.Dual ℝ Ω`). -/
abbrev Current (Ω : Type*) [AddCommGroup Ω] [Module ℝ Ω] : Type _ := Module.Dual ℝ Ω

/-- The **positive current cone** dual to a set `posForms ⊆ Ω` of nonnegative test forms:
all currents `T : Current Ω` satisfying `0 ≤ T φ` for every `φ ∈ posForms`. -/
def positiveCurrentCone {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    (posForms : Set Ω) : PointedCone ℝ (Current Ω) :=
  PointedCone.dual (Module.Dual.eval ℝ Ω) posForms

/-- Definitional formula for `TauCeti.positiveCurrentCone`. -/
theorem positiveCurrentCone_def {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] (posForms : Set Ω) :
    positiveCurrentCone posForms = PointedCone.dual (Module.Dual.eval ℝ Ω) posForms := rfl

@[simp, grind =]
theorem mem_positiveCurrentCone_iff {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {posForms : Set Ω} {T : Current Ω} :
    T ∈ positiveCurrentCone posForms ↔ ∀ ⦃φ⦄, φ ∈ posForms → 0 ≤ T φ :=
  PointedCone.mem_dual

/-- **Abstract cone-domination localization (one-sided positive test form).** If `T` lies in
`positiveCurrentCone posForms`, `T η = 0`, `ψ ∈ posForms`, and `η - c • ψ ∈ posForms` with
`c > 0`, then `T ψ = 0`. -/
theorem positiveCurrent_apply_eq_zero_of_sub_mem {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {posForms : Set Ω} {T : Current Ω} (hT : T ∈ positiveCurrentCone posForms)
    {η ψ : Ω} (hη : T η = 0) (hψ : ψ ∈ posForms)
    {c : ℝ} (hc : 0 < c) (hdom : η - c • ψ ∈ posForms) : T ψ = 0 := by
  have h1 : 0 ≤ T ψ := mem_positiveCurrentCone_iff.mp hT hψ
  have h2 : 0 ≤ T (η - c • ψ) := mem_positiveCurrentCone_iff.mp hT hdom
  rw [map_sub, map_smul, hη, zero_sub, smul_eq_mul] at h2
  have hmul : c * T ψ = 0 := le_antisymm (by linarith) (mul_nonneg hc.le h1)
  exact (mul_eq_zero.mp hmul).resolve_left hc.ne'

/-- **Abstract cone-domination localization (two-sided signed test form).** If `T` lies in
`positiveCurrentCone posForms`, `T η = 0`, and `η - c • ψ` and `η + c • ψ` lie in `posForms`
with `c > 0`, then `T ψ = 0`. -/
theorem positiveCurrent_apply_eq_zero_of_add_sub_mem {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]
    {posForms : Set Ω} {T : Current Ω} (hT : T ∈ positiveCurrentCone posForms)
    {η ψ : Ω} (hη : T η = 0)
    {c : ℝ} (hc : 0 < c) (hsub : η - c • ψ ∈ posForms) (hadd : η + c • ψ ∈ posForms) :
    T ψ = 0 := by
  have h1 : 0 ≤ T (η - c • ψ) := mem_positiveCurrentCone_iff.mp hT hsub
  have h2 : 0 ≤ T (η + c • ψ) := mem_positiveCurrentCone_iff.mp hT hadd
  rw [map_sub, map_smul, hη, zero_sub, smul_eq_mul] at h1
  rw [map_add, map_smul, hη, zero_add, smul_eq_mul] at h2
  have hmul : c * T ψ = 0 := le_antisymm (by linarith) (by linarith)
  exact (mul_eq_zero.mp hmul).resolve_left hc.ne'

section ManifoldLocalization

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The set of complex orthonormal `p`-frames in `E` is compact. -/
private theorem isCompact_orthonormal_frames (p : ℕ) :
    IsCompact {v : Fin p → E | Orthonormal ℂ v} := by
  have hsub : {v : Fin p → E | Orthonormal ℂ v} ⊆
      Set.univ.pi (fun _ : Fin p ↦ Metric.sphere (0 : E) 1) := fun v hv i _ ↦ by
    simp [hv.1 i]
  have hprod : IsCompact (Set.univ.pi (fun _ : Fin p ↦ Metric.sphere (0 : E) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : E) 1
  have hclosed : IsClosed {v : Fin p → E | Orthonormal ℂ v} := by
    have heq : {v : Fin p → E | Orthonormal ℂ v} =
        (⋂ i : Fin p, {v : Fin p → E | ‖v i‖ = 1}) ∩
          (⋂ (i : Fin p) (j : Fin p) (_ : i ≠ j),
            {v : Fin p → E | ⟪v i, v j⟫_ℂ = 0}) := by
      ext v; simp [Orthonormal, Pairwise]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun i ↦
        isClosed_eq ((continuous_apply i).norm) continuous_const)
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (Continuous.inner (continuous_apply i) (continuous_apply j)) continuous_const)
  exact hprod.of_isClosed_subset hclosed hsub

/-- Local domination on a chart neighborhood around a point `x₀ ∈ M` where `η` is strictly
positive. -/
private theorem exists_nhds_domination_at
    {p : ℕ} {η ψ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)}
    (hη_weak : η.IsWeaklyPosPPForm E p)
    (hψ_type : ψ.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) p p)
    (hψ_im : ∀ (x : M) (v : Fin p → TangentSpace 𝓘(ℝ, E) x),
      (ψ.1 x (interleaveJ
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) v)).im = 0)
    {x₀ : M}
    (hη₀ : IsStrictlyPosPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x₀) p (η.1 x₀)) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ W, ∀ s' : ℝ, |s'| ≤ c →
        IsWeaklyNonnegPPForm
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p
          ((η + s' • ψ).1 x) := by
  let S : Set (Fin p → E) := {v : Fin p → E | Orthonormal ℂ v}
  let J₀ : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  by_cases hS_empty : S.Nonempty
  · let e := extChartAt 𝓘(ℝ, E) x₀
    let ηloc : M → E [⋀^Fin (2 * p)]→L[ℝ] ℂ :=
      fun x ↦ RoughForm.inChartAt η.1 x₀ (e x)
    let ψloc : M → E [⋀^Fin (2 * p)]→L[ℝ] ℂ :=
      fun x ↦ RoughForm.inChartAt ψ.1 x₀ (e x)
    have hη_cont : ContinuousOn ηloc e.source :=
      (η.isSmoothForm.continuousOn_inChartAt x₀).comp (continuousOn_extChartAt x₀) e.mapsTo
    have hψ_cont : ContinuousOn ψloc e.source :=
      (ψ.isSmoothForm.continuousOn_inChartAt x₀).comp (continuousOn_extChartAt x₀) e.mapsTo
    have hηloc_x₀ : ηloc x₀ = η.1 x₀ := by
      ext v
      simp only [ηloc, e, RoughForm.inChartAt_chart_apply η.1 x₀ (mem_extChartAt_source x₀),
        tangentCoordChange_self (mem_extChartAt_source x₀)]
      rfl
    have hinter_cont : Continuous (fun v : Fin p → E ↦ interleaveJ J₀ v) :=
      continuous_pi fun m ↦ by
        simp only [interleaveJ_apply]; split_ifs
        · exact continuous_apply _
        · exact J₀.continuous.comp (continuous_apply _)
    have heval_cont : Continuous
        (fun q : (E [⋀^Fin (2 * p)]→L[ℝ] ℂ) × (Fin (2 * p) → E) ↦ q.1 q.2) := by
      change Continuous ((fun fx : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * p) ↦ E) ℂ ×
          (Fin (2 * p) → E) ↦ fx.1 fx.2) ∘
        Prod.map (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ) id)
      exact continuous_eval.comp
        ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).continuous.prodMap
          continuous_id)
    let fη : M × (Fin p → E) → ℝ := fun xv ↦ (ηloc xv.1 (interleaveJ J₀ xv.2)).re
    let fψ : M × (Fin p → E) → ℝ := fun xv ↦ |(ψloc xv.1 (interleaveJ J₀ xv.2)).re|
    have hfη_cont : ContinuousOn fη (e.source ×ˢ Set.univ) :=
      Complex.continuous_re.comp_continuousOn <| heval_cont.comp_continuousOn <|
        (hη_cont.comp continuousOn_fst (fun _ hq ↦ (Set.mem_prod.mp hq).1)).prodMk
          (hinter_cont.continuousOn.comp continuousOn_snd (fun _ _ ↦ Set.mem_univ _))
    have hfψ_cont : ContinuousOn fψ (e.source ×ˢ Set.univ) :=
      continuous_abs.comp_continuousOn <| Complex.continuous_re.comp_continuousOn <|
        heval_cont.comp_continuousOn <|
          (hψ_cont.comp continuousOn_fst (fun _ hq ↦ (Set.mem_prod.mp hq).1)).prodMk
            (hinter_cont.continuousOn.comp continuousOn_snd (fun _ _ ↦ Set.mem_univ _))
    have hK_cpt : IsCompact S := isCompact_orthonormal_frames p
    have hη_pos_S : ∀ v ∈ S, 0 < fη (x₀, v) := fun v hv ↦ by
      simp only [fη, hηloc_x₀]
      have hJeq : (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x₀ = J₀ :=
        SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold x₀
      have hli : LinearIndependent ℝ
          (interleaveJ ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x₀)
            (v : Fin p → TangentSpace 𝓘(ℝ, E) x₀)) := by
        rw [hJeq]; change LinearIndependent ℝ (interleaveJ J₀ v)
        rw [linearIndependent_interleaveJ_iff]; exact hv.linearIndependent
      have hpos := hη₀.2 v hli
      rw [hJeq] at hpos
      exact hpos
    obtain ⟨v_min, hv_minS, hmin⟩ := hK_cpt.exists_isMinOn hS_empty <|
      hfη_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun v _ ↦ ⟨mem_extChartAt_source x₀, Set.mem_univ v⟩)
    set m : ℝ := fη (x₀, v_min)
    have hm : 0 < m := hη_pos_S v_min hv_minS
    obtain ⟨v_max, _, hmax⟩ := hK_cpt.exists_isMaxOn hS_empty <|
      hfψ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun v _ ↦ ⟨mem_extChartAt_source x₀, Set.mem_univ v⟩)
    set B : ℝ := fψ (x₀, v_max)
    have hB : 0 ≤ B := abs_nonneg _
    have htube : ∀ v ∈ S, ∃ Uv : Set M, ∃ Vv : Set (Fin p → E),
        IsOpen Uv ∧ IsOpen Vv ∧ x₀ ∈ Uv ∧ v ∈ Vv ∧ Uv ⊆ e.source ∧
        ∀ x ∈ Uv, ∀ w ∈ Vv, m / 2 < fη (x, w) ∧ fψ (x, w) < B + 1 := by
      intro v hv
      have hnhds : e.source ×ˢ (Set.univ : Set (Fin p → E)) ∈ 𝓝 (x₀, v) :=
        ((isOpen_extChartAt_source x₀).prod isOpen_univ).mem_nhds
          ⟨mem_extChartAt_source x₀, Set.mem_univ v⟩
      have hle_min : m ≤ fη (x₀, v) := hmin hv
      have hle_max : fψ (x₀, v) ≤ B := hmax hv
      have hmem1 : {q : M × (Fin p → E) | m / 2 < fη q} ∈ 𝓝 (x₀, v) :=
        (hfη_cont.continuousAt hnhds).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds (show m / 2 < fη (x₀, v) by linarith))
      have hmem2 : {q : M × (Fin p → E) | fψ q < B + 1} ∈ 𝓝 (x₀, v) :=
        (hfψ_cont.continuousAt hnhds).preimage_mem_nhds
          (isOpen_Iio.mem_nhds (show fψ (x₀, v) < B + 1 by linarith))
      rw [nhds_prod_eq] at hmem1 hmem2 hnhds
      obtain ⟨Uv, hUv, Vv, hVv, hsub⟩ := Filter.mem_prod_iff.mp
        (Filter.inter_mem (Filter.inter_mem hmem1 hmem2) hnhds)
      obtain ⟨Uv', hUv'sub, hUv'open, hx₀Uv'⟩ := mem_nhds_iff.mp hUv
      obtain ⟨Vv', hVv'sub, hVv'open, hvVv'⟩ := mem_nhds_iff.mp hVv
      refine ⟨Uv', Vv', hUv'open, hVv'open, hx₀Uv', hvVv',
        fun x hx ↦ (hsub (Set.mk_mem_prod (hUv'sub hx) (hVv'sub hvVv'))).2.1,
        fun x hx w hw ↦ (hsub (Set.mk_mem_prod (hUv'sub hx) (hVv'sub hw))).1⟩
    choose Uv Vv hUv_open hVv_open hx₀Uv hvVv _ hbound using htube
    obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun v : S ↦ Vv v.1 v.2)
      (fun v ↦ hVv_open v.1 v.2) (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hvVv v hv⟩)
    let W₀ : Set M := e.source ∩ ⋂ v ∈ s, Uv v.1 v.2
    let c : ℝ := (m / 2) / (B + 1)
    have hc : 0 < c := div_pos (half_pos hm) (by linarith)
    refine ⟨W₀,
      (isOpen_extChartAt_source x₀).inter (isOpen_biInter_finset fun v _ ↦ hUv_open v.1 v.2),
      ⟨mem_extChartAt_source x₀, Set.mem_iInter₂.mpr fun v _ ↦ hx₀Uv v.1 v.2⟩,
      c, hc, fun x hx s' hs' ↦ ?_⟩
    have hxe : x ∈ e.source := hx.1
    have hW_bound : ∀ v ∈ S, m / 2 < fη (x, v) ∧ fψ (x, v) < B + 1 := fun v hv ↦ by
      obtain ⟨u, hus, hvu⟩ := Set.mem_iUnion₂.mp (hs hv)
      exact hbound u.1 u.2 x ((Set.mem_iInter₂.mp hx.2) u hus) v hvu
    have hchart : x ∈ (chartAt E x).source ∩ (chartAt E x₀).source :=
      ⟨mem_chart_source E x, by simpa only [e, extChartAt_source] using hxe⟩
    let Φ : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x₀ x x
    let Φinv : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x x₀ x
    have hΦ_left : ∀ w : E, Φ (Φinv w) = w := fun w ↦ by
      have hmem : x ∈ (extChartAt 𝓘(ℝ, E) x).source ∩
          (extChartAt 𝓘(ℝ, E) x₀).source ∩ (extChartAt 𝓘(ℝ, E) x).source :=
        ⟨⟨mem_extChartAt_source x, hxe⟩, mem_extChartAt_source x⟩
      exact (tangentCoordChange_comp (I := 𝓘(ℝ, E)) hmem (v := w)).trans
        (tangentCoordChange_self (I := 𝓘(ℝ, E)) (mem_extChartAt_source x) (v := w))
    have hΦinv_comm : ∀ w : E, J₀ (Φinv w) = Φinv (J₀ w) := fun w ↦ by
      simp only [J₀, Φinv, _root_.smul_apply, ContinuousLinearMap.id_apply]
      exact (tangentCoordChange_smul ℝ (𝕜' := ℂ) hchart Complex.I w).symm
    have hpull (α : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)) (w : Fin (2 * p) → E) :
        α.1 x w = RoughForm.inChartAt α.1 x₀ (e x) (Φinv ∘ w) := by
      have h2 := RoughForm.inChartAt_chart_apply α.1 x₀ hxe (Φinv ∘ w)
      have heq : (fun i ↦ Φ (Φinv (w i))) = w := funext fun i ↦ hΦ_left (w i)
      simpa only [Function.comp_apply, Φ, heq] using h2.symm
    have hJeq : (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x = J₀ :=
      SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold x
    have htype_comb : ((η + s' • ψ).1 x).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p p := by
      have h2' : (s' • ψ.1 x).IsOfType
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) p p := by
        rw [← Complex.coe_smul]; exact (hψ_type.apply x).smul s'
      exact (hη_weak x).1.add h2'
    refine ⟨htype_comb, fun v ↦ ⟨by simp [((hη_weak x).2 v).1, hψ_im x v], ?_⟩⟩
    rw [hJeq]
    let vE : Fin p → E := v
    change 0 ≤ (η.1 x (interleaveJ J₀ vE) + s' • ψ.1 x (interleaveJ J₀ vE)).re
    rw [hpull η, hpull ψ, ← interleaveJ_comp hΦinv_comm]
    set w : Fin p → E := Φinv ∘ vE
    by_cases hw : LinearIndependent ℂ w
    · let u : Fin p → E := InnerProductSpace.gramSchmidtNormed ℂ w
      have hu_ortho : Orthonormal ℂ u := InnerProductSpace.gramSchmidtNormed_orthonormal hw
      have hw_span : ∀ i, w i ∈ Submodule.span ℂ (Set.range u) := fun i ↦ by
        rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
        exact Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨r₀, hr₀_nn, -, hcomb_scale⟩ := apply_interleaveJ_eq_normSq_det_mul
        (ηloc x + s' • ψloc x) hu_ortho.linearIndependent hw_span
      have hcomb_val : (ηloc x (interleaveJ J₀ w) + s' • ψloc x (interleaveJ J₀ w)).re =
          r₀ * ((ηloc x (interleaveJ J₀ u)).re + s' * (ψloc x (interleaveJ J₀ u)).re) := by
        change ((ηloc x + s' • ψloc x) (interleaveJ J₀ w)).re = _
        rw [hcomb_scale]; simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, Complex.add_re]; rfl
      rw [hcomb_val]
      obtain ⟨hη_gt, hψ_lt⟩ := hW_bound u hu_ortho
      have hterm : 0 ≤ (ηloc x (interleaveJ J₀ u)).re +
          s' * (ψloc x (interleaveJ J₀ u)).re := by
        have habs : |s' * (ψloc x (interleaveJ J₀ u)).re| ≤ m / 2 := by
          rw [abs_mul]
          calc |s'| * |(ψloc x (interleaveJ J₀ u)).re|
              ≤ c * (B + 1) := mul_le_mul hs' hψ_lt.le (abs_nonneg _) hc.le
            _ = m / 2 := div_mul_cancel₀ (m / 2) (by linarith)
        linarith [(abs_le.mp habs).1]
      exact mul_nonneg hr₀_nn hterm
    · have hdepR : ¬ LinearIndependent ℝ (interleaveJ J₀ w) := by
        rwa [linearIndependent_interleaveJ_iff]
      have hη0 : ηloc x (interleaveJ J₀ w) = 0 :=
        (ηloc x).toAlternatingMap.map_linearDependent _ hdepR
      have hψ0 : ψloc x (interleaveJ J₀ w) = 0 :=
        (ψloc x).toAlternatingMap.map_linearDependent _ hdepR
      change 0 ≤ (ηloc x (interleaveJ J₀ w) + s' • ψloc x (interleaveJ J₀ w)).re
      rw [hη0, hψ0, smul_zero, add_zero, Complex.zero_re]
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ x₀, 1, zero_lt_one, fun x _ s' _ ↦ ?_⟩
    have hlt : Module.finrank ℂ E < p := by
      by_contra hge; push Not at hge
      let b := stdOrthonormalBasis ℂ E
      let f : Fin p → E := fun i ↦ b ⟨i.1, lt_of_lt_of_le i.2 hge⟩
      exact hS_empty ⟨f, ⟨fun _ ↦ b.orthonormal.1 _,
        fun i j hij ↦ b.orthonormal.2 fun heq ↦
          hij (Fin.ext (by simpa using congrArg Fin.val heq))⟩⟩
    have hη_zero : η = 0 := hη_weak.isOfType.eq_zero_of_finrank_lt_left hlt
    have hψ_zero : ψ = 0 := hψ_type.eq_zero_of_finrank_lt_left hlt
    have hcomb_zero : (η + s' • ψ).1 x = 0 := by
      rw [hη_zero, hψ_zero, smul_zero, add_zero]; rfl
    rw [hcomb_zero]
    exact isWeaklyNonnegPPForm_zero _ p

/-- **Compact-support domination on finite-dimensional complex manifolds.** Let `M` be a complex
manifold modelled on a finite-dimensional complex inner product space `E`, `A ⊆ M` a subset,
`η` a smooth complex `2p`-form weakly positive on `M` and strictly positive on `Aᶜ`, and `ψ` a
smooth complex `(p, p)`-form with real interleaved values whose compact support satisfies
`tsupport ψ ⊆ Aᶜ`. Then there exists `c > 0` such that `η - c • ψ` and `η + c • ψ` are
weakly positive everywhere on `M`. -/
theorem exists_pos_add_sub_isWeaklyPosPPForm_of_tsupport_subset
    {p : ℕ} {A : Set M} {η ψ : SmoothForm 𝓘(ℝ, E) M ℂ (2 * p)}
    (hη : η.IsStrictlyPosPPFormOn E p Aᶜ)
    (hψ_type : ψ.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) p p)
    (hψ_im : ∀ (x : M) (v : Fin p → TangentSpace 𝓘(ℝ, E) x),
      (ψ.1 x (interleaveJ
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) v)).im = 0)
    (hψ_cpt : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℂ) ψ.1))
    (hψ_supp : _root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℂ) ψ.1 ⊆ Aᶜ) :
    ∃ c : ℝ, 0 < c ∧
      (η - c • ψ).IsWeaklyPosPPForm E p ∧ (η + c • ψ).IsWeaklyPosPPForm E p := by
  let K : Set M := _root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℂ) ψ.1
  have hcover : ∀ x : K, ∃ W : Set M, IsOpen W ∧ x.1 ∈ W ∧ ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ W, ∀ s' : ℝ, |s'| ≤ c →
        IsWeaklyNonnegPPForm
          ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism y) p
          ((η + s' • ψ).1 y) := fun x ↦
    exists_nhds_domination_at hη.1 hψ_type hψ_im (hη.2 x.1 (hψ_supp x.2))
  choose W hW_open hxW cx hcx_pos hW_dom using hcover
  obtain ⟨s, hs⟩ := hψ_cpt.elim_finite_subcover W hW_open
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  by_cases hs_empty : s.Nonempty
  · let c : ℝ := s.inf' hs_empty cx
    have hc_pos : 0 < c := (Finset.lt_inf'_iff hs_empty).mpr fun i _ ↦ hcx_pos i
    have hdom_all (s' : ℝ) (hs' : |s'| ≤ c) : (η + s' • ψ).IsWeaklyPosPPForm E p := by
      intro y
      by_cases hyK : y ∈ K
      · obtain ⟨i, his, hyWi⟩ := Set.mem_iUnion₂.mp (hs hyK)
        exact hW_dom i y hyWi s' (hs'.trans (Finset.inf'_le cx his))
      · have hψy : ψ.1 y = 0 := image_eq_zero_of_notMem_tsupport hyK
        have heq : (η + s' • ψ).1 y = η.1 y := by
          change η.1 y + s' • ψ.1 y = η.1 y; rw [hψy, smul_zero, add_zero]
        rw [heq]; exact hη.1 y
    refine ⟨c, hc_pos, ?_, hdom_all c (by rw [abs_of_pos hc_pos])⟩
    rw [show η - c • ψ = η + (-c) • ψ by rw [neg_smul, sub_eq_add_neg]]
    exact hdom_all (-c) (by rw [abs_neg, abs_of_pos hc_pos])
  · have hψ0 : ψ = 0 := Subtype.ext (funext fun y ↦ image_eq_zero_of_notMem_tsupport
      fun hyK ↦ by
        obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hs hyK)
        exact hs_empty ⟨i, hi⟩)
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · simpa only [hψ0, smul_zero, sub_zero] using hη.1
    · simpa only [hψ0, smul_zero, add_zero] using hη.1

/-- **Positive current localization on complex manifolds.** Let `M` be a complex manifold modelled
on a finite-dimensional complex inner product space `E`, `A ⊆ M`, and `posForms` the set of smooth
real `2p`-forms on `M` whose complexification is weakly positive of bidegree `(p, p)`. If `T` is a
positive current (`T ∈ positiveCurrentCone posForms`), `η` is a smooth real `2p`-form whose
complexification is strictly positive on `Aᶜ`, and `T η = 0`, then `T ψ = 0` for any smooth real
`2p`-form `ψ` of bidegree `(p, p)` with compact support `tsupport ψ ⊆ Aᶜ`. -/
theorem positiveCurrent_apply_eq_zero_of_tsupport_subset
    {p : ℕ} {A : Set M}
    {T : Current (SmoothForm 𝓘(ℝ, E) M ℝ (2 * p))}
    (hT : T ∈ positiveCurrentCone
      {φ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * p) |
        (SmoothForm.mapCoeff Complex.ofRealCLM φ).IsWeaklyPosPPForm E p})
    {η ψ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * p)}
    (hη_strict : (SmoothForm.mapCoeff Complex.ofRealCLM η).IsStrictlyPosPPFormOn E p Aᶜ)
    (hTη : T η = 0)
    (hψ_type : (SmoothForm.mapCoeff Complex.ofRealCLM ψ).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) p p)
    (hψ_cpt : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℝ) ψ.1))
    (hψ_supp : _root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℝ) ψ.1 ⊆ Aᶜ) :
    T ψ = 0 := by
  have htsupp_eq : _root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℂ)
      (SmoothForm.mapCoeff Complex.ofRealCLM ψ).1 =
      _root_.tsupport (α := E [⋀^Fin (2 * p)]→L[ℝ] ℝ) ψ.1 := by
    let ψC : M → E [⋀^Fin (2 * p)]→L[ℝ] ℂ := (SmoothForm.mapCoeff Complex.ofRealCLM ψ).1
    let ψR : M → E [⋀^Fin (2 * p)]→L[ℝ] ℝ := ψ.1
    have hsupp_eq : Function.support ψC = Function.support ψR := by
      ext x
      change ψC x ≠ 0 ↔ ψR x ≠ 0
      refine not_iff_not.mpr ⟨fun hC ↦ ?_, fun hR ↦ ?_⟩
      · ext v
        let vT : Fin (2 * p) → TangentSpace 𝓘(ℝ, E) x := v
        have h0 := congrArg (fun A : E [⋀^Fin (2 * p)]→L[ℝ] ℂ ↦ A v) hC
        change (SmoothForm.mapCoeff Complex.ofRealCLM ψ).1 x vT = 0 at h0
        rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply] at h0
        exact Complex.ofReal_eq_zero.mp h0
      · ext v
        let vT : Fin (2 * p) → TangentSpace 𝓘(ℝ, E) x := v
        change (SmoothForm.mapCoeff Complex.ofRealCLM ψ).1 x vT = 0
        rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
        have hv : ψ.1 x vT = 0 := by rw [show ψ.1 x = 0 from hR]; rfl
        rw [hv, Complex.ofReal_zero]
    exact congrArg closure hsupp_eq
  have hψ_im : ∀ (x : M) (v : Fin p → TangentSpace 𝓘(ℝ, E) x),
      ((SmoothForm.mapCoeff Complex.ofRealCLM ψ).1 x (interleaveJ
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) v)).im = 0 :=
    fun x v ↦ by
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_im]
  obtain ⟨c, hc, hsub, hadd⟩ :=
    exists_pos_add_sub_isWeaklyPosPPForm_of_tsupport_subset hη_strict hψ_type hψ_im
      (htsupp_eq ▸ hψ_cpt) (htsupp_eq ▸ hψ_supp)
  refine positiveCurrent_apply_eq_zero_of_add_sub_mem hT hTη hc ?_ ?_
  · change (SmoothForm.mapCoeff Complex.ofRealCLM (η - c • ψ)).IsWeaklyPosPPForm E p
    rwa [map_sub, map_smul]
  · change (SmoothForm.mapCoeff Complex.ofRealCLM (η + c • ψ)).IsWeaklyPosPPForm E p
    rwa [map_add, map_smul]

end ManifoldLocalization

end CurrentsAndLocalization

/-! ### 5. Nontrivial witnesses on `ℂ` -/

section NontrivialWitnesses

/-- The point-evaluation current on smooth real `2`-forms on `ℂ` at `0 : ℂ` along `(1, i)`. -/
def complexPlaneOriginCurrent : Current (SmoothTwoForm 𝓘(ℝ, ℂ) ℂ) where
  toFun σ := σ.eval₂ (0 : ℂ) ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)
    ((NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I)
  map_add' σ₁ σ₂ := SmoothBundleForm.eval₂_add σ₁ σ₂ _ _ _
  map_smul' r σ := SmoothForm.eval₂_smul r σ _ _ _

/-- Definitional formula for `TauCeti.complexPlaneOriginCurrent`. -/
theorem complexPlaneOriginCurrent_def (σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ) :
    complexPlaneOriginCurrent σ = σ.eval₂ (0 : ℂ)
      ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)
      ((NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I) := rfl

@[simp, grind =]
theorem complexPlaneOriginCurrent_apply (σ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ) :
    complexPlaneOriginCurrent σ = σ.eval₂ (0 : ℂ)
      ((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)
      ((NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I) := rfl

/-- `complexPlaneOriginCurrent` lies in the positive current cone of weakly positive `(1, 1)`-forms
on `ℂ`. -/
theorem complexPlaneOriginCurrent_mem_positiveCurrentCone :
    complexPlaneOriginCurrent ∈ positiveCurrentCone
      {φ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ |
        (SmoothForm.mapCoeff Complex.ofRealCLM φ).IsWeaklyPosPPForm ℂ 1} := by
  rw [mem_positiveCurrentCone_iff]
  intro φ hφ
  have hge := ((hφ (0 : ℂ)).2 ![((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)]).2
  have hv1 : interleaveJ
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).toEndomorphism (0 : ℂ))
      ![((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1)] =
      ![((NormedSpace.fromTangentSpace (0 : ℂ)).symm 1),
        ((NormedSpace.fromTangentSpace (0 : ℂ)).symm Complex.I)] := by
    ext m; fin_cases m
    · simp [interleaveJ_apply]
    · simp only [interleaveJ_apply]
      rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
      change (Complex.I • ContinuousLinearMap.id ℝ ℂ) (1 : ℂ) = Complex.I
      simp
  rw [hv1, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_re] at hge
  rw [complexPlaneOriginCurrent_apply, SmoothBundleForm.eval₂_apply]
  exact hge

/-- **Nontrivial positive and negative witnesses on `ℂ`**: `complexPlaneKahlerForm` is strictly
positive of bidegree `(1, 1)` on `ℂ`, its negation fails weak positivity, and
`complexPlaneOriginCurrent` is a nonzero positive current evaluating to `1` on
`complexPlaneKahlerForm`. -/
theorem exists_nontrivial_aeppliCurrent_witnesses :
    Nontrivial ℂ ∧
      (SmoothForm.mapCoeff Complex.ofRealCLM complexPlaneKahlerForm).IsStrictlyPosPPFormOn
        ℂ 1 Set.univ ∧
      ¬ (SmoothForm.mapCoeff Complex.ofRealCLM (-complexPlaneKahlerForm)).IsWeaklyPosPPForm
        ℂ 1 ∧
      complexPlaneOriginCurrent ∈ positiveCurrentCone
        {φ : SmoothTwoForm 𝓘(ℝ, ℂ) ℂ |
          (SmoothForm.mapCoeff Complex.ofRealCLM φ).IsWeaklyPosPPForm ℂ 1} ∧
      complexPlaneOriginCurrent complexPlaneKahlerForm = 1 := by
  have hstrict :
      (SmoothForm.mapCoeff Complex.ofRealCLM complexPlaneKahlerForm).IsStrictlyPosPPFormOn
        ℂ 1 Set.univ :=
    ((SmoothTwoForm.isKahler_iff_isClosed_and_isStrictlyPosPPFormOn _).mp
      isKahler_complexPlaneKahlerForm).2
  have hval : complexPlaneOriginCurrent complexPlaneKahlerForm = 1 := by
    rw [complexPlaneOriginCurrent_apply, complexPlaneKahlerForm_eval₂,
      (NormedSpace.fromTangentSpace (0 : ℂ)).apply_symm_apply,
      (NormedSpace.fromTangentSpace (0 : ℂ)).apply_symm_apply]
    simp
  have hnot :
      ¬ (SmoothForm.mapCoeff Complex.ofRealCLM (-complexPlaneKahlerForm)).IsWeaklyPosPPForm
        ℂ 1 := fun hweak ↦ by
    have h0 := mem_positiveCurrentCone_iff.mp
      complexPlaneOriginCurrent_mem_positiveCurrentCone hweak
    rw [map_neg, hval] at h0
    linarith
  exact ⟨inferInstance, hstrict, hnot, complexPlaneOriginCurrent_mem_positiveCurrentCone, hval⟩

end NontrivialWitnesses

end TauCeti
