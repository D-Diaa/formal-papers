module

public import PaperLib.Analysis.CStarAlgebra.Groupoid.RegularRep
public import PaperLib.Topology.EtaleGroupoid.Effective

import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.CStarAlgebra.Ideal

/-!
# Renault's Coefficient Map, Bisection Norm Equality, Exel's Lemma, and Ideal Support

This module develops the coefficient-map and ideal-support machinery for the reduced and full
groupoid C⋆-algebras of a locally compact Hausdorff étale topological groupoid
`G = Quiver.Total C`:

* **Renault's injective contractive coefficient map**:
  `CStarAlgebra.GroupoidReducedCStar.jMap : GroupoidReducedCStar C →L[ℂ] C₀(Quiver.Total C, ℂ)`
  extending `f ↦ f.toZeroAtInfty` from `GroupoidConvolution C`, together with its vector-state
  formula (`CStarAlgebra.GroupoidReducedCStar.jMap_apply_eq_inner`), involution symmetry
  (`CStarAlgebra.GroupoidReducedCStar.jMap_star`), compatibility with the conditional expectation
  (`CStarAlgebra.GroupoidReducedCStar.conditionalExpectation_eq_jMap_unit`), injectivity
  (`CStarAlgebra.GroupoidReducedCStar.jMap_eq_zero_iff`), `C₀(G^{(0)})`-bimodule formula
  (`CStarAlgebra.GroupoidReducedCStar.jMap_diagReducedHom_mul_diagReducedHom`), and bisection shift
  identities (`CStarAlgebra.GroupoidConvolution.mul_comp_of_isBisection_left`,
  `CStarAlgebra.GroupoidConvolution.mul_comp_of_isBisection_right`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_toReducedCStar_mul_comp`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_mul_toReducedCStar_comp`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_bisection_sandwich`).
* **Bisection C⋆-norm equality**: on bisection-supported elements of `C_c(G)`, the reduced
  C⋆-norm and full C⋆-norm both coincide with the uniform norm
  (`CStarAlgebra.GroupoidReducedCStar.reducedSeminorm_of_isBisection`,
  `CStarAlgebra.GroupoidReducedCStar.norm_toReducedCStar_of_isBisection`,
  `CStarAlgebra.GroupoidFullCStar.norm_toFullCStar_of_isBisection`).
* **Exel's lemma (`[Exel2017, Lemma 29.4]`)**: `CStarAlgebra.exel_bisection_norm_lt_reduced`
  compresses any open-bisection-supported convolution element moving or avoiding a point `x : C`
  by a cutoff function `h ∈ C_c(C, [0, 1])` equal to `1` near `x` to have norm `< ε` in both
  `C*(G)` and `C*_r(G)`.
* **Ideal support and weak containment**: `CStarAlgebra.GroupoidReducedCStar.idealSupport`, its
  invariance under inversion and groupoid multiplication
  (`CStarAlgebra.GroupoidReducedCStar.idealSupport_inv`,
  `CStarAlgebra.GroupoidReducedCStar.idealSupport_mul_left`,
  `CStarAlgebra.GroupoidReducedCStar.idealSupport_mul_right`), and
  `CStarAlgebra.HasWeakContainment`.

## Main declarations

* `CStarAlgebra.GroupoidConvolution.mul_comp_of_isBisection_left`,
  `CStarAlgebra.GroupoidConvolution.mul_comp_of_isBisection_right`.
* `CStarAlgebra.GroupoidReducedCStar.jMap`, `CStarAlgebra.GroupoidReducedCStar.jMap_def`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_toReducedCStar`,
  `CStarAlgebra.GroupoidReducedCStar.norm_jMap_le`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_apply_eq_inner`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_star`,
  `CStarAlgebra.GroupoidReducedCStar.conditionalExpectation_eq_jMap_unit`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_eq_zero_iff`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_injective`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_diagReducedHom_mul_diagReducedHom`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_toReducedCStar_mul_comp`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_mul_toReducedCStar_comp`,
  `CStarAlgebra.GroupoidReducedCStar.jMap_bisection_sandwich`.
* `CStarAlgebra.GroupoidReducedCStar.reducedSeminorm_of_isBisection`,
  `CStarAlgebra.GroupoidReducedCStar.norm_toReducedCStar_of_isBisection`,
  `CStarAlgebra.GroupoidFullCStar.norm_toFullCStar_of_isBisection`.
* `CStarAlgebra.exel_bisection_norm_lt_reduced`.
* `CStarAlgebra.GroupoidReducedCStar.idealSupport`,
  `CStarAlgebra.GroupoidReducedCStar.idealSupport_def`,
  `CStarAlgebra.GroupoidReducedCStar.mem_idealSupport_iff`,
  `CStarAlgebra.GroupoidReducedCStar.idealSupport_inv`,
  `CStarAlgebra.GroupoidReducedCStar.idealSupport_mul_left`,
  `CStarAlgebra.GroupoidReducedCStar.idealSupport_mul_right`.
* `CStarAlgebra.HasWeakContainment`, `CStarAlgebra.hasWeakContainment_def`,
  `CStarAlgebra.hasWeakContainment_iff`.
-/

public section

open CategoryTheory Filter Set Topology
open scoped CompactlySupported ZeroAtInfty ComplexOrder InnerProductSpace

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

section Helpers

private theorem continuous_eval_zeroAtInfty_total {X : Type*} [TopologicalSpace X] (a : X) :
    Continuous fun f : C₀(X, ℂ) ↦ f a :=
  Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ by
    rw [dist_eq_norm] at hg ⊢
    exact ((g - f).toBCF.norm_coe_le_norm a).trans_lt hg⟩

private theorem exists_cc_one_nhds_tsupport_subset_isOpen {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] {x : X} {V : Set X} (hV : IsOpen V) (hx : x ∈ V) :
    ∃ h : C_c(X, ℝ), (∀ y, h y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ N ∈ 𝓝 x, Set.EqOn h 1 N) ∧ tsupport (h : X → ℝ) ⊆ V := by
  obtain ⟨K, hKx, hKV, hKc⟩ := local_compact_nhds (hV.mem_nhds hx)
  obtain ⟨g, hgK, hgcomp, hgV, hgIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKc hV hKV
  exact ⟨⟨g, hgcomp⟩, hgIcc, ⟨K, hKx, hgK⟩, hgV⟩

private theorem exists_conv_eq_one_of_isOpen {C : Type*} [Quiver C]
    [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)]
    {U : Set (Quiver.Total C)} (hU : IsOpen U) {a : Quiver.Total C} (ha : a ∈ U) :
    ∃ h : GroupoidConvolution C, h a = 1 ∧ tsupport (h : Quiver.Total C → ℂ) ⊆ U := by
  obtain ⟨g, -, ⟨N, hNa, hgN⟩, hgU⟩ := exists_cc_one_nhds_tsupport_subset_isOpen hU ha
  let h : GroupoidConvolution C :=
    ⟨⟨⟨fun b ↦ (g b : ℂ), Complex.continuous_ofReal.comp (map_continuous g)⟩,
      g.hasCompactSupport.comp_left Complex.ofReal_zero⟩⟩
  refine ⟨h, ?_, ?_⟩
  · change (g a : ℂ) = 1
    rw [hgN (mem_of_mem_nhds hNa), Pi.one_apply, Complex.ofReal_one]
  · refine (closure_mono fun b hb ↦ ?_).trans hgU
    rw [Function.mem_support] at hb ⊢
    intro h0
    apply hb
    change (g b : ℂ) = 0
    simp [h0]

end Helpers

/-! ### Bisection shift formulas in `GroupoidConvolution` -/

namespace GroupoidConvolution

section BisectionShift

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- Left convolution by a function supported on a bisection shifts evaluation along left
composition: `(h * f) (γ.comp α _) = h α * f γ`. -/
theorem mul_comp_of_isBisection_left {B₁ : Set (Quiver.Total C)} (hB₁ : IsBisection B₁)
    {h : GroupoidConvolution C} (hh : tsupport (h : Quiver.Total C → ℂ) ⊆ B₁)
    (f : GroupoidConvolution C) {α γ : Quiver.Total C} (hα : α ∈ B₁)
    (hαγ : γ.right = α.left) :
    (h * f) (γ.comp α hαγ) = h α * f γ :=
  mul_apply_comp_of_isBisection hB₁ hh hα hαγ

/-- Right convolution by a function supported on a bisection shifts evaluation along right
composition: `(f * k) (β.comp γ _) = f γ * k β`. -/
theorem mul_comp_of_isBisection_right {B₂ : Set (Quiver.Total C)} (hB₂ : IsBisection B₂)
    (f : GroupoidConvolution C) {k : GroupoidConvolution C}
    (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B₂) {β γ : Quiver.Total C} (hβ : β ∈ B₂)
    (hβγ : β.right = γ.left) :
    (f * k) (β.comp γ hβγ) = f γ * k β := by
  rw [mul_apply_source, finsum_eq_single _
    (⟨β, (Quiver.Total.comp_left β γ hβγ).symm⟩ :
      {δ : Quiver.Total C // δ.left = (β.comp γ hβγ).left}) fun δ hδ ↦ by
    by_contra hne
    rw [mul_eq_zero, not_or] at hne
    exact hδ (Subtype.ext (hB₂.injOn_left (hk (subset_tsupport _ hne.2)) hβ
      (δ.2.trans (Quiver.Total.comp_left β γ hβγ))))]
  congr 2
  exact Quiver.Total.inv_comp_comp β γ hβγ (Quiver.Total.comp_left β γ hβγ).symm

end BisectionShift

end GroupoidConvolution

/-! ### Renault's coefficient map `jMap` and bisection norm equalities -/

namespace GroupoidReducedCStar

section JMap

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

private theorem norm_toZeroAtInfty_le_norm_toReducedCStar (f : GroupoidConvolution C) :
    ‖f.toZeroAtInfty‖ ≤ ‖toReducedCStar C f‖ := by
  rw [norm_toReducedCStar]
  exact norm_toZeroAtInfty_le_reducedSeminorm f

variable (C) in
/-- **Renault's coefficient map** `j : C*_r(G) →L[ℂ] C₀(G)`, extending the canonical inclusion
`C_c(G) ↪ C₀(G)` continuously from the dense subalgebra `GroupoidConvolution C` to
`GroupoidReducedCStar C`. -/
@[expose] noncomputable def jMap : GroupoidReducedCStar C →L[ℂ] C₀(Quiver.Total C, ℂ) :=
  LinearMap.extendOfNorm
    ({ toFun := GroupoidConvolution.toZeroAtInfty
       map_add' := fun _ _ ↦ by ext _; rfl
       map_smul' := fun _ _ ↦ by ext _; rfl } :
      GroupoidConvolution C →ₗ[ℂ] C₀(Quiver.Total C, ℂ))
    (toReducedCStarLinearMap (C := C))

/-- Definitional unfolding of `GroupoidReducedCStar.jMap`. -/
theorem jMap_def :
    jMap C =
      LinearMap.extendOfNorm
        ({ toFun := GroupoidConvolution.toZeroAtInfty
           map_add' := fun _ _ ↦ by ext _; rfl
           map_smul' := fun _ _ ↦ by ext _; rfl } :
          GroupoidConvolution C →ₗ[ℂ] C₀(Quiver.Total C, ℂ))
        (toReducedCStarLinearMap (C := C)) :=
  rfl

/-- On `GroupoidConvolution C`, `jMap C` recovers `f.toZeroAtInfty`. -/
@[simp, grind =] theorem jMap_toReducedCStar (f : GroupoidConvolution C) :
    jMap C (toReducedCStar C f) = f.toZeroAtInfty :=
  LinearMap.extendOfNorm_eq
    (show DenseRange (toReducedCStarLinearMap (C := C)) from denseRange_toReducedCStar)
    ⟨1, fun g ↦ by
      change ‖g.toZeroAtInfty‖ ≤ 1 * ‖toReducedCStar C g‖
      rw [one_mul]
      exact norm_toZeroAtInfty_le_norm_toReducedCStar g⟩ f

/-- `jMap C` is contractive: `‖jMap C a‖ ≤ ‖a‖`. -/
theorem norm_jMap_le (a : GroupoidReducedCStar C) : ‖jMap C a‖ ≤ ‖a‖ :=
  (LinearMap.norm_extendOfNorm_apply_le
    (show DenseRange (toReducedCStarLinearMap (C := C)) from denseRange_toReducedCStar) 1
    (fun g ↦ by
      change ‖g.toZeroAtInfty‖ ≤ 1 * ‖toReducedCStar C g‖
      rw [one_mul]
      exact norm_toZeroAtInfty_le_norm_toReducedCStar g) a).trans_eq (one_mul ‖a‖)

/-- Vector-state formula for Renault's coefficient map:
`jMap C a γ = ⟪δ_γ, λ_{γ.left}(a) δ_{𝟙 γ.left}⟫_ℂ`. -/
theorem jMap_apply_eq_inner (a : GroupoidReducedCStar C) (γ : Quiver.Total C) :
    jMap C a γ =
      ⟪basisVec ⟨γ, rfl⟩,
        leftRegularRepReduced γ.left a (basisVec (unitArrow γ.left))⟫_ℂ :=
  (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((continuous_eval_zeroAtInfty_total γ).comp (jMap C).continuous)
      (continuous_const.inner
        ((ContinuousLinearMap.apply ℂ (SourceFiberL2 C γ.left)
            (basisVec (unitArrow γ.left))).continuous.comp
          (continuous_leftRegularRepReduced γ.left))))
    fun f ↦ by
      rw [jMap_toReducedCStar, GroupoidConvolution.toZeroAtInfty_apply,
        leftRegularRepReduced_toReducedCStar, inner_basisVec_leftRegularRep_unitArrow]

/-- Involution symmetry of Renault's coefficient map:
`jMap C (star a) γ = star (jMap C a γ⁻¹)`. -/
theorem jMap_star (a : GroupoidReducedCStar C) (γ : Quiver.Total C) :
    jMap C (star a) γ = star (jMap C a ⟨γ.right, γ.left, inv γ.hom⟩) :=
  (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((continuous_eval_zeroAtInfty_total γ).comp ((jMap C).continuous.comp continuous_star))
      (continuous_star.comp
        ((continuous_eval_zeroAtInfty_total (⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C)).comp
          (jMap C).continuous)))
    fun f ↦ by
      rw [← StarHomClass.map_star, jMap_toReducedCStar, jMap_toReducedCStar,
        GroupoidConvolution.toZeroAtInfty_apply, GroupoidConvolution.toZeroAtInfty_apply,
        GroupoidConvolution.star_apply]

/-- Renault's conditional expectation equals the restriction of `jMap` to the unit space. -/
theorem conditionalExpectation_eq_jMap_unit (a : GroupoidReducedCStar C) (x : C) :
    conditionalExpectation C a x = jMap C a ⟨x, x, 𝟙 x⟩ := by
  rw [conditionalExpectation_apply_eq_inner, jMap_apply_eq_inner]
  rfl

/-- Injectivity of `jMap C` in zero-kernel form: `jMap C a = 0 ↔ a = 0`. -/
@[simp] theorem jMap_eq_zero_iff (a : GroupoidReducedCStar C) : jMap C a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hunit : ∀ y : C, leftRegularRepReduced y a (basisVec (unitArrow y)) = 0 := fun y ↦ by
    ext α
    rcases α with ⟨γ, hγ⟩
    subst hγ
    have hj : jMap C a γ = 0 := by rw [h]; rfl
    rw [jMap_apply_eq_inner, inner_basisVec_left] at hj
    exact hj
  have hrep : ∀ x : C, leftRegularRepReduced x a = 0 := fun x ↦ clm_ext_basisVec fun α ↦ by
    rcases α with ⟨γ, hγ⟩
    subst hγ
    have hinter := rightTranslationUnitary_intertwines_reduced γ a (basisVec (unitArrow γ.right))
    rw [rightTranslationUnitary_unitArrow, hunit γ.right, map_zero] at hinter
    exact hinter.symm
  have hnorm : ‖a‖ = 0 := by
    rw [norm_eq_iSup_leftRegularRepReduced]
    simp [hrep]
  exact norm_eq_zero.mp hnorm

/-- Renault's coefficient map `jMap C : C*_r(G) →L[ℂ] C₀(G)` is injective. -/
theorem jMap_injective : Function.Injective (jMap C) :=
  (injective_iff_map_eq_zero (jMap C)).mpr fun a ha ↦ (jMap_eq_zero_iff a).mp ha

/-- `C₀(G^{(0)})`-bimodule action under `jMap`:
`jMap C (diagReducedHom C h * a * diagReducedHom C k) γ = h γ.right * jMap C a γ * k γ.left`. -/
theorem jMap_diagReducedHom_mul_diagReducedHom (h k : C₀(C, ℂ))
    (a : GroupoidReducedCStar C) (γ : Quiver.Total C) :
    jMap C (diagReducedHom C h * a * diagReducedHom C k) γ =
      h γ.right * jMap C a γ * k γ.left := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  have hdiag : Continuous (diagReducedHom C) := by
    rw [diagReducedHom_def]
    exact GroupoidFullCStar.continuous_extendDiagHom (toReducedCStar C)
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    h (isClosed_eq
      ((continuous_eval_zeroAtInfty_total γ).comp ((jMap C).continuous.comp
        ((hdiag.mul continuous_const).mul continuous_const)))
      (((continuous_eval_zeroAtInfty_total γ.right).mul continuous_const).mul continuous_const))
    fun g₁ ↦ ?_
  refine (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := C) (E := ℂ)).induction_on
    k (isClosed_eq
      ((continuous_eval_zeroAtInfty_total γ).comp ((jMap C).continuous.comp
        (continuous_const.mul hdiag)))
      (continuous_const.mul (continuous_eval_zeroAtInfty_total γ.left)))
    fun g₂ ↦ ?_
  refine (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((continuous_eval_zeroAtInfty_total γ).comp ((jMap C).continuous.comp
        ((continuous_const.mul continuous_id).mul continuous_const)))
      ((continuous_const.mul ((continuous_eval_zeroAtInfty_total γ).comp (jMap C).continuous)).mul
        continuous_const))
    fun f ↦ ?_
  change jMap C (diagReducedHom C g₁.toZeroAtInfty * toReducedCStar C f *
      diagReducedHom C g₂.toZeroAtInfty) γ =
    g₁ γ.right * jMap C (toReducedCStar C f) γ * g₂ γ.left
  rw [diagReducedHom_toZeroAtInfty, diagReducedHom_toZeroAtInfty, ← map_mul, ← map_mul,
    jMap_toReducedCStar, jMap_toReducedCStar, GroupoidConvolution.toZeroAtInfty_apply,
    GroupoidConvolution.toZeroAtInfty_apply, GroupoidConvolution.mul_diagConvHom_apply,
    GroupoidConvolution.diagConvHom_mul_apply]

/-- Left bisection shift formula for `jMap`:
`jMap C (toReducedCStar C h * a) (γ.comp α _) = h α * jMap C a γ`. -/
theorem jMap_toReducedCStar_mul_comp {B₁ : Set (Quiver.Total C)} (hB₁ : IsBisection B₁)
    {h : GroupoidConvolution C} (hh : tsupport (h : Quiver.Total C → ℂ) ⊆ B₁)
    (a : GroupoidReducedCStar C) {α γ : Quiver.Total C} (hα : α ∈ B₁)
    (hαγ : γ.right = α.left) :
    jMap C (toReducedCStar C h * a) (γ.comp α hαγ) = h α * jMap C a γ :=
  (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((continuous_eval_zeroAtInfty_total (γ.comp α hαγ)).comp
        ((jMap C).continuous.comp (continuous_const.mul continuous_id)))
      (continuous_const.mul ((continuous_eval_zeroAtInfty_total γ).comp (jMap C).continuous)))
    fun f ↦ by
      rw [← map_mul, jMap_toReducedCStar, jMap_toReducedCStar,
        GroupoidConvolution.toZeroAtInfty_apply, GroupoidConvolution.toZeroAtInfty_apply,
        GroupoidConvolution.mul_comp_of_isBisection_left hB₁ hh f hα hαγ]

/-- Right bisection shift formula for `jMap`:
`jMap C (a * toReducedCStar C k) (β.comp γ _) = jMap C a γ * k β`. -/
theorem jMap_mul_toReducedCStar_comp {B₂ : Set (Quiver.Total C)} (hB₂ : IsBisection B₂)
    {k : GroupoidConvolution C} (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B₂)
    (a : GroupoidReducedCStar C) {β γ : Quiver.Total C} (hβ : β ∈ B₂)
    (hβγ : β.right = γ.left) :
    jMap C (a * toReducedCStar C k) (β.comp γ hβγ) = jMap C a γ * k β :=
  (denseRange_toReducedCStar (C := C)).induction_on a
    (isClosed_eq
      ((continuous_eval_zeroAtInfty_total (β.comp γ hβγ)).comp
        ((jMap C).continuous.comp (continuous_id.mul continuous_const)))
      (((continuous_eval_zeroAtInfty_total γ).comp (jMap C).continuous).mul continuous_const))
    fun f ↦ by
      rw [← map_mul, jMap_toReducedCStar, jMap_toReducedCStar,
        GroupoidConvolution.toZeroAtInfty_apply, GroupoidConvolution.toZeroAtInfty_apply,
        GroupoidConvolution.mul_comp_of_isBisection_right hB₂ f hk hβ hβγ]

/-- Two-sided bisection sandwich formula for `jMap`:
`jMap C (toReducedCStar C h * a * toReducedCStar C k) ((β.comp γ _).comp α _) =`
`h α * jMap C a γ * k β`. -/
theorem jMap_bisection_sandwich {B₁ B₂ : Set (Quiver.Total C)}
    (hB₁ : IsBisection B₁) (hB₂ : IsBisection B₂)
    {h k : GroupoidConvolution C}
    (hh : tsupport (h : Quiver.Total C → ℂ) ⊆ B₁)
    (hk : tsupport (k : Quiver.Total C → ℂ) ⊆ B₂)
    (a : GroupoidReducedCStar C) {α β γ : Quiver.Total C}
    (hα : α ∈ B₁) (hβ : β ∈ B₂) (hβγ : β.right = γ.left) (hαγ : γ.right = α.left) :
    jMap C (toReducedCStar C h * a * toReducedCStar C k)
        ((β.comp γ hβγ).comp α ((Quiver.Total.comp_right β γ hβγ).trans hαγ)) =
      h α * jMap C a γ * k β := by
  have hassoc : (β.comp γ hβγ).comp α ((Quiver.Total.comp_right β γ hβγ).trans hαγ) =
      β.comp (γ.comp α hαγ) (hβγ.trans (Quiver.Total.comp_left γ α hαγ).symm) := by
    cases α; cases β; cases γ
    dsimp only at hβγ hαγ
    subst hβγ hαγ
    simp [Quiver.Total.comp_def]
  rw [hassoc, jMap_mul_toReducedCStar_comp hB₂ hk (toReducedCStar C h * a) hβ _,
    jMap_toReducedCStar_mul_comp hB₁ hh a hα hαγ]

end JMap

section BisectionNormReduced

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- On bisection-supported elements, `reducedSeminorm C f` equals the uniform norm `‖f‖_∞`. -/
theorem reducedSeminorm_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    reducedSeminorm C f = ‖f.toZeroAtInfty‖ :=
  le_antisymm
    ((reducedSeminorm_le_iNorm f).trans_eq (GroupoidConvolution.iNorm_of_isBisection hB hfB))
    (norm_toZeroAtInfty_le_reducedSeminorm f)

/-- On bisection-supported elements, the reduced C⋆-norm `‖toReducedCStar C f‖` equals `‖f‖_∞`. -/
theorem norm_toReducedCStar_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    ‖toReducedCStar C f‖ = ‖f.toZeroAtInfty‖ := by
  rw [norm_toReducedCStar, reducedSeminorm_of_isBisection hB hfB]

end BisectionNormReduced

end GroupoidReducedCStar

namespace GroupoidFullCStar

section BisectionNormFull

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- On bisection-supported elements, the full C⋆-norm `‖toFullCStar C f‖` equals `‖f‖_∞`. -/
theorem norm_toFullCStar_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    ‖toFullCStar C f‖ = ‖f.toZeroAtInfty‖ := by
  refine le_antisymm (norm_toFullCStar_le_norm_of_isBisection hB hfB) ?_
  calc
    ‖f.toZeroAtInfty‖ = ‖GroupoidReducedCStar.toReducedCStar C f‖ :=
      (GroupoidReducedCStar.norm_toReducedCStar_of_isBisection hB hfB).symm
    _ = ‖GroupoidReducedCStar.fullToReduced C (toFullCStar C f)‖ := by
      rw [GroupoidReducedCStar.fullToReduced_toFullCStar]
    _ ≤ ‖toFullCStar C f‖ :=
      StarAlgebra.norm_starHom_le_norm (GroupoidReducedCStar.fullToReduced C) (toFullCStar C f)

end BisectionNormFull

end GroupoidFullCStar

/-! ### Exel's bisection compression lemma -/

section ExelLemma

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

private lemma tsupport_diag_sandwich_subset {B : Set (Quiver.Total C)}
    (hc : C_c(C, ℂ)) {f : GroupoidConvolution C}
    (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    tsupport ((GroupoidConvolution.diagConvHom C hc * f *
      GroupoidConvolution.diagConvHom C hc : GroupoidConvolution C) : Quiver.Total C → ℂ) ⊆ B := by
  refine (closure_mono fun a ha ↦ ?_).trans hfB
  rw [Function.mem_support] at ha ⊢
  intro hf0
  apply ha
  rw [GroupoidConvolution.mul_diagConvHom_apply, GroupoidConvolution.diagConvHom_mul_apply, hf0]
  ring

/-- **Exel's lemma** (`[Exel2017, Lemma 29.4]`): given an object `x : C`, an open bisection `B`
with `γ.right ≠ x` whenever `γ ∈ B` has source `x`, a function `f ∈ C_c(G)` supported in `B`, and
`ε > 0`, there is a bump function `h ∈ C_c(C, [0, 1])` equal to `1` on a neighborhood of `x` such
that the compressed element `Δ(h) * f * Δ(h)` has norm `< ε` in both `C*_r(G)` and `C*(G)`. -/
theorem exel_bisection_norm_lt_reduced (x : C) {B : Set (Quiver.Total C)}
    (hB : IsOpenBisection B) (hiso : ∀ γ ∈ B, γ.left = x → γ.right ≠ x)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C_c(C, ℝ), (∀ y, h y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ V ∈ 𝓝 x, Set.EqOn h 1 V) ∧
      (let hc : C_c(C, ℂ) :=
        ⟨⟨fun y ↦ (h y : ℂ), Complex.continuous_ofReal.comp (map_continuous h)⟩,
          h.hasCompactSupport.comp_left Complex.ofReal_zero⟩
       ‖GroupoidReducedCStar.toReducedCStar C
         (GroupoidConvolution.diagConvHom C hc * f * GroupoidConvolution.diagConvHom C hc)‖ < ε ∧
       ‖GroupoidFullCStar.toFullCStar C
         (GroupoidConvolution.diagConvHom C hc * f *
           GroupoidConvolution.diagConvHom C hc)‖ < ε) := by
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  by_cases hxB : x ∈ Quiver.Total.left '' B
  · obtain ⟨γ, hγB, hγl⟩ := hxB
    have hxne : x ≠ γ.right := (hiso γ hγB hγl).symm
    obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hγV₀, hdisj⟩ := t2_separation hxne
    let φ := hB.toOpenPartialHomeomorph
    have hpre_open : IsOpen (φ.source ∩ φ ⁻¹' V₀) :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source hV₀
    let W : Set C := U₀ ∩ (φ.source ∩ φ ⁻¹' V₀)
    have hWo : IsOpen W := hU₀.inter hpre_open
    have hxW : x ∈ W := by
      refine ⟨hxU₀, ⟨γ, hγB, hγl⟩, ?_⟩
      simpa only [Set.mem_preimage, φ, ← hγl, hB.toOpenPartialHomeomorph_apply hγB] using hγV₀
    obtain ⟨h, hhIcc, ⟨V, hVx, hhV⟩, hhW⟩ :=
      exists_cc_one_nhds_tsupport_subset_isOpen hWo hxW
    let hc : C_c(C, ℂ) :=
      ⟨⟨fun y ↦ (h y : ℂ), Complex.continuous_ofReal.comp (map_continuous h)⟩,
        h.hasCompactSupport.comp_left Complex.ofReal_zero⟩
    let g : GroupoidConvolution C :=
      GroupoidConvolution.diagConvHom C hc * f * GroupoidConvolution.diagConvHom C hc
    have hg0 : g = 0 := GroupoidConvolution.ext fun a ↦ by
      by_contra hne
      have ha_prod : hc a.right * f a * hc a.left ≠ 0 := by
        simpa only [g, GroupoidConvolution.mul_diagConvHom_apply,
          GroupoidConvolution.diagConvHom_mul_apply] using
          show g a ≠ (0 : ℂ) from fun h0 ↦ hne h0
      have hfa : f a ≠ 0 := fun h0 ↦ ha_prod (by simp [h0])
      have hhl : h a.left ≠ 0 := fun h0 ↦ ha_prod (by simp [hc, h0])
      have hhr : h a.right ≠ 0 := fun h0 ↦ ha_prod (by simp [hc, h0])
      have haB : a ∈ B := hfB (subset_tsupport _ hfa)
      have haL : a.left ∈ W := hhW (subset_tsupport _ hhl)
      have haR : a.right ∈ W := hhW (subset_tsupport _ hhr)
      have haR_V₀ : a.right ∈ V₀ := by
        simpa only [Set.mem_preimage, φ, hB.toOpenPartialHomeomorph_apply haB] using haL.2.2
      exact Set.disjoint_left.mp hdisj haR.1 haR_V₀
    refine ⟨h, hhIcc, ⟨V, hVx, hhV⟩, ?_, ?_⟩ <;>
      · rw [show GroupoidConvolution.diagConvHom C hc * f * GroupoidConvolution.diagConvHom C hc = g
          from rfl, hg0, map_zero, norm_zero]
        exact hε
  · let K : Set (Quiver.Total C) := {a : Quiver.Total C | ε / 2 ≤ ‖f a‖}
    have hK_closed : IsClosed K := isClosed_le continuous_const f.continuous.norm
    have hK_sub : K ⊆ tsupport (f : Quiver.Total C → ℂ) := fun a ha ↦ subset_tsupport _ fun h0 ↦ by
      have hle : ε / 2 ≤ 0 := by simpa only [K, Set.mem_ofPred_eq, h0, norm_zero] using ha
      linarith
    have hK_comp : IsCompact K := f.hasCompactSupport.of_isClosed_subset hK_closed hK_sub
    let L : Set C := Quiver.Total.left '' K
    have hL_comp : IsCompact L := hK_comp.image IsTopologicalGroupoid.continuous_source
    have hxL : x ∉ L := fun hx ↦ hxB (Set.image_mono (hK_sub.trans hfB) hx)
    obtain ⟨h, hhIcc, ⟨V, hVx, hhV⟩, hhL⟩ :=
      exists_cc_one_nhds_tsupport_subset_isOpen hL_comp.isClosed.isOpen_compl hxL
    let hc : C_c(C, ℂ) :=
      ⟨⟨fun y ↦ (h y : ℂ), Complex.continuous_ofReal.comp (map_continuous h)⟩,
        h.hasCompactSupport.comp_left Complex.ofReal_zero⟩
    let g : GroupoidConvolution C :=
      GroupoidConvolution.diagConvHom C hc * f * GroupoidConvolution.diagConvHom C hc
    have hg_supp : tsupport (g : Quiver.Total C → ℂ) ⊆ B := tsupport_diag_sandwich_subset hc hfB
    have hg_norm : ‖g.toZeroAtInfty‖ ≤ ε / 2 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (half_pos hε).le]
      intro a
      change ‖g a‖ ≤ ε / 2
      rw [show g a = hc a.right * f a * hc a.left by
        simp only [g, GroupoidConvolution.mul_diagConvHom_apply,
          GroupoidConvolution.diagConvHom_mul_apply]]
      by_cases haK : a ∈ K
      · have hal_zero : h a.left = 0 :=
          Function.notMem_support.mp fun hs ↦ hhL (subset_tsupport _ hs) ⟨a, haK, rfl⟩
        have hcl_zero : hc a.left = 0 := by change (h a.left : ℂ) = 0; simp [hal_zero]
        rw [hcl_zero, mul_zero, norm_zero]
        exact (half_pos hε).le
      · have hfa_lt : ‖f a‖ < ε / 2 := not_le.mp haK
        have hhc_le : ∀ y : C, ‖hc y‖ ≤ 1 := fun y ↦ by
          change ‖(h y : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg (hhIcc y).1]
          exact (hhIcc y).2
        calc
          ‖hc a.right * f a * hc a.left‖
              = (‖hc a.right‖ * ‖f a‖) * ‖hc a.left‖ := by rw [norm_mul, norm_mul]
          _ ≤ (1 * (ε / 2)) * 1 :=
            mul_le_mul (mul_le_mul (hhc_le a.right) hfa_lt.le (norm_nonneg _) zero_le_one)
              (hhc_le a.left) (norm_nonneg _) (by positivity)
          _ = ε / 2 := by ring
    refine ⟨h, hhIcc, ⟨V, hVx, hhV⟩, ?_, ?_⟩
    · change ‖GroupoidReducedCStar.toReducedCStar C g‖ < ε
      rw [GroupoidReducedCStar.norm_toReducedCStar_of_isBisection hB.isBisection hg_supp]
      exact hg_norm.trans_lt (half_lt_self hε)
    · change ‖GroupoidFullCStar.toFullCStar C g‖ < ε
      rw [GroupoidFullCStar.norm_toFullCStar_of_isBisection hB.isBisection hg_supp]
      exact hg_norm.trans_lt (half_lt_self hε)

end ExelLemma

/-! ### Ideal support and weak containment -/

namespace GroupoidReducedCStar

section IdealSupport

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

variable (C) in
/-- The open support `supp(I) = {γ ∈ G | ∃ a ∈ I, jMap C a γ ≠ 0}` of a two-sided ideal
`I : TwoSidedIdeal (GroupoidReducedCStar C)`. -/
@[expose] def idealSupport (I : TwoSidedIdeal (GroupoidReducedCStar C)) : Set (Quiver.Total C) :=
  {γ : Quiver.Total C | ∃ a ∈ I, jMap C a γ ≠ 0}

/-- Definitional unfolding of `GroupoidReducedCStar.idealSupport`. -/
theorem idealSupport_def (I : TwoSidedIdeal (GroupoidReducedCStar C)) :
    idealSupport C I = {γ : Quiver.Total C | ∃ a ∈ I, jMap C a γ ≠ 0} :=
  rfl

/-- Membership characterization for `GroupoidReducedCStar.idealSupport`. -/
theorem mem_idealSupport_iff {I : TwoSidedIdeal (GroupoidReducedCStar C)}
    {γ : Quiver.Total C} :
    γ ∈ idealSupport C I ↔ ∃ a ∈ I, jMap C a γ ≠ 0 :=
  Iff.rfl

/-- The support of any two-sided ideal of `C*_r(G)` is open in `Quiver.Total C`. -/
theorem isOpen_idealSupport (I : TwoSidedIdeal (GroupoidReducedCStar C)) :
    IsOpen (idealSupport C I) := by
  rw [isOpen_iff_forall_mem_open]
  intro γ ⟨a, haI, haγ⟩
  have hopen : IsOpen {δ : Quiver.Total C | jMap C a δ ≠ 0} :=
    isOpen_ne.preimage (map_continuous (jMap C a))
  exact ⟨{δ : Quiver.Total C | jMap C a δ ≠ 0}, fun δ hδ ↦ ⟨a, haI, hδ⟩, hopen, haγ⟩

/-- The support of a closed two-sided ideal of `C*_r(G)` is closed under groupoid inversion. -/
theorem idealSupport_inv {I : TwoSidedIdeal (GroupoidReducedCStar C)}
    [IsClosed (I : Set (GroupoidReducedCStar C))] {γ : Quiver.Total C}
    (hγ : γ ∈ idealSupport C I) :
    (⟨γ.right, γ.left, inv γ.hom⟩ : Quiver.Total C) ∈ idealSupport C I := by
  obtain ⟨a, haI, haγ⟩ := hγ
  refine ⟨star a, I.star_mem_of_isClosed haI, ?_⟩
  have hinv : (⟨γ.left, γ.right, inv (inv γ.hom)⟩ : Quiver.Total C) = γ := by cases γ; simp
  rw [jMap_star, hinv, ne_eq, star_eq_zero]
  exact haγ

/-- Left invariance of `idealSupport C I`: if `γ ∈ idealSupport C I`, then `γ.comp α _ ∈
idealSupport C I` for every arrow `α` composable after `γ`. -/
theorem idealSupport_mul_left {I : TwoSidedIdeal (GroupoidReducedCStar C)}
    {α γ : Quiver.Total C} (hγ : γ ∈ idealSupport C I) (hαγ : γ.right = α.left) :
    γ.comp α hαγ ∈ idealSupport C I := by
  obtain ⟨a, haI, haγ⟩ := hγ
  obtain ⟨B, hB, hαB, -⟩ := exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ α)
  obtain ⟨h, hhα, hhB⟩ := exists_conv_eq_one_of_isOpen hB.isOpen hαB
  refine ⟨toReducedCStar C h * a, I.mul_mem_left (toReducedCStar C h) a haI, ?_⟩
  rw [jMap_toReducedCStar_mul_comp hB.isBisection hhB a hαB hαγ, hhα, one_mul]
  exact haγ

/-- Right invariance of `idealSupport C I`: if `γ ∈ idealSupport C I`, then `β.comp γ _ ∈
idealSupport C I` for every arrow `β` composable before `γ`. -/
theorem idealSupport_mul_right {I : TwoSidedIdeal (GroupoidReducedCStar C)}
    {β γ : Quiver.Total C} (hγ : γ ∈ idealSupport C I) (hβγ : β.right = γ.left) :
    β.comp γ hβγ ∈ idealSupport C I := by
  obtain ⟨a, haI, haγ⟩ := hγ
  obtain ⟨B, hB, hβB, -⟩ := exists_isOpenBisection_mem_subset isOpen_univ (Set.mem_univ β)
  obtain ⟨k, hkβ, hkB⟩ := exists_conv_eq_one_of_isOpen hB.isOpen hβB
  refine ⟨a * toReducedCStar C k, I.mul_mem_right a (toReducedCStar C k) haI, ?_⟩
  rw [jMap_mul_toReducedCStar_comp hB.isBisection hkB a hβB hβγ, hkβ, mul_one]
  exact haγ

end IdealSupport

end GroupoidReducedCStar

section WeakContainment

/-- A locally compact Hausdorff étale groupoid `G = Quiver.Total C` has **weak containment**
(i.e. `C*(G) ≅ C*_r(G)`) when the canonical quotient map `fullToReduced C : C*(G) →⋆ₙₐ[ℂ] C*_r(G)`
is injective. -/
@[expose] def HasWeakContainment (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] : Prop :=
  Function.Injective (GroupoidReducedCStar.fullToReduced C)

/-- Definitional unfolding of `CStarAlgebra.HasWeakContainment`. -/
theorem hasWeakContainment_def (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] :
    HasWeakContainment C = Function.Injective (GroupoidReducedCStar.fullToReduced C) :=
  rfl

/-- Logical characterization of `CStarAlgebra.HasWeakContainment`. -/
@[simp, grind =] theorem hasWeakContainment_iff (C : Type*) [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C]
    [T2Space (Quiver.Total C)] [LocallyCompactSpace (Quiver.Total C)] :
    HasWeakContainment C ↔ Function.Injective (GroupoidReducedCStar.fullToReduced C) :=
  Iff.rfl

end WeakContainment

end CStarAlgebra
