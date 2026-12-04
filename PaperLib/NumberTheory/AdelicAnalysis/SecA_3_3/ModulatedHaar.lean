/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_3.PosRealHaar

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Haar measures and Radon product decompositions on modulated LCA groups

Let `G` be a locally compact Hausdorff second-countable abelian topological group equipped with a
continuous homomorphism `N : G →ₜ* ℝ≥0ˣ` (the *modulus* or *norm*) admitting a continuous
homomorphic section `s : ℝ≥0ˣ →ₜ* G` (`Function.RightInverse s N`).

For any such section `s`, the multiplication map
`θ_s : ℝ≥0ˣ × N.ker ≃ₜ* G`, `(t, g₀) ↦ s t * g₀`,
is an isomorphism of Hausdorff locally compact abelian groups (`sectionProdEquiv`). Changing the
section from `s₁` to `s₂` conjugates `θ_{s₁}` to `θ_{s₂}` by the shear
`(t, g₀) ↦ (t, s₁(t)⁻¹ * s₂(t) * g₀)`, which preserves every product measure `posRealMulHaar × μ₁`
with left-invariant `μ₁` on `N.ker` (`measurePreserving_sectionTransitionEquiv`). Consequently:

1. **Section independence (`map_sectionProdEquiv_eq_of_sections`)**: the pushforward of
   `(dt / t) ⊗ μ₁` under `θ_s` is completely independent of the choice of continuous homomorphic
   section `s`.
2. **Induced norm-one Haar measure (`inducedNormOneHaar`)**: every Haar measure `μ` on `G` induces
   a unique Haar measure `μ₁` on `N.ker` such that `(posRealMulHaar.prod μ₁).map θ_s = μ` for
   **every** continuous homomorphic section `s`.
3. **Cylinder / shell measure formula (`measure_section_Icc_mul`)**: for any `T : ℝ≥0ˣ` and any
   measurable `A ⊆ N.ker`,
   `μ ((s '' Set.Icc 1 T) * ((↑) '' A)) = ENNReal.ofReal (Real.log T) * μ₁ A`.
4. **Discrete quotients inside `N.ker`**: given a countable discrete closed subgroup `Γ ≤ G`
   contained in `N.ker` and a fundamental domain `E₁ ⊆ N.ker` for the action of `Γ₁ = Γ ∩ N.ker`,
   `θ_s` lifts `E₁` to a fundamental domain `(s '' Set.univ) * E₁` of `Γ` in `G`, the product
   decomposition descends compatibly to the quotient `G ⧸ Γ ≃ₜ* ℝ≥0ˣ × (N.ker ⧸ Γ₁)`, and
   `μ ((s '' Set.Icc 1 T) * ((↑) '' E₁)) = ENNReal.ofReal (Real.log T) * μ̄₁ Set.univ`.

## Main definitions

* `MeasureTheory.ModulatedHaar.sectionProdEquiv`: topological group isomorphism
  `ℝ≥0ˣ × N.ker ≃ₜ* G`.
* `MeasureTheory.ModulatedHaar.sectionTransitionEquiv`: the shear automorphism of `ℝ≥0ˣ × N.ker`
  relating two continuous sections.
* `MeasureTheory.ModulatedHaar.inducedNormOneHaar`: the Haar measure on `N.ker` determined by a
  Haar measure on `G` via `μ = (dt / t) ⊗ μ₁`.
* `MeasureTheory.ModulatedHaar.quotientNormHom`: the norm homomorphism descended to `G ⧸ Γ`.
* `MeasureTheory.ModulatedHaar.quotientKerEquiv`: the topological group isomorphism
  `N.ker ⧸ (Γ.subgroupOf N.ker) ≃ₜ* (quotientNormHom N Γ hΓ).ker`.

## Main results

* `MeasureTheory.ModulatedHaar.measurePreserving_sectionTransitionEquiv`: section-change shears
  preserve `posRealMulHaar.prod μ₁`.
* `MeasureTheory.ModulatedHaar.map_sectionProdEquiv_eq_of_sections`: independence of the Radon
  product measure from the choice of section `s`.
* `MeasureTheory.ModulatedHaar.inducedNormOneHaar_spec` and
  `MeasureTheory.ModulatedHaar.inducedNormOneHaar_eq_of_sections`:
  `(posRealMulHaar.prod μ₁).map θ_s = μ` holds simultaneously for all continuous sections `s`.
* `MeasureTheory.ModulatedHaar.measure_section_Icc_mul`: `μ (s [1, T] · A) = log T · μ₁(A)`.
* `MeasureTheory.ModulatedHaar.measure_section_Icc_mul_fundamentalDomain`:
  `μ (s [1, T] · E₁) = log T · μ̄₁(N.ker ⧸ Γ₁)`.
-/

public section
noncomputable section

open MeasureTheory Measure Set
open scoped NNReal ENNReal Pointwise

namespace MeasureTheory.ModulatedHaar

/-! ### Continuous sections, product splittings, and shear invariance -/

section TopologicalSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Continuous group isomorphism swapping the factors of a product. -/
private def swapEquiv (A B : Type*) [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] : A × B ≃ₜ* B × A where
  toMulEquiv := MulEquiv.prodComm
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

@[simp]
private theorem swapEquiv_apply {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] (p : A × B) : swapEquiv A B p = (p.2, p.1) :=
  rfl

@[simp]
private theorem swapEquiv_symm_apply {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] (p : B × A) : (swapEquiv A B).symm p = (p.2, p.1) :=
  rfl

section IsTopologicalGroup

variable [IsTopologicalGroup G]

/-- **Product splitting along a continuous section.** For a continuous homomorphism
`N : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic right inverse `s : ℝ≥0ˣ →ₜ* G`, the map
`(t, g₀) ↦ s t * g₀` is a topological group isomorphism `ℝ≥0ˣ × N.ker ≃ₜ* G`. -/
def sectionProdEquiv (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s N) :
    ℝ≥0ˣ × N.toMonoidHom.ker ≃ₜ* G :=
  (swapEquiv ℝ≥0ˣ N.toMonoidHom.ker).trans
    (ContinuousMulEquiv.kerProdOfRightInverse N s hs (fun _ ↦ MonoidHom.mem_ker)).symm

/-- `sectionProdEquiv N s hs (t, g₀) = s t * g₀`. -/
theorem sectionProdEquiv_apply (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (p : ℝ≥0ˣ × N.toMonoidHom.ker) :
    sectionProdEquiv N s hs p = s p.1 * p.2 := by
  rw [sectionProdEquiv, ContinuousMulEquiv.trans_apply, swapEquiv_apply,
    ContinuousMulEquiv.kerProdOfRightInverse_symm_apply, mul_comm]

/-- The first coordinate of `(sectionProdEquiv N s hs).symm x` is `N x`. -/
theorem sectionProdEquiv_symm_fst (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (x : G) :
    ((sectionProdEquiv N s hs).symm x).1 = N x := by
  rw [sectionProdEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    swapEquiv_symm_apply, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]

/-- The second coordinate of `(sectionProdEquiv N s hs).symm x` is `x * (s (N x))⁻¹`. -/
theorem coe_sectionProdEquiv_symm_snd (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (x : G) :
    (((sectionProdEquiv N s hs).symm x).2 : G) = x * (s (N x))⁻¹ := by
  rw [sectionProdEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    swapEquiv_symm_apply, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]

/-- The continuous kernel-valued ratio `t ↦ s₁(t)⁻¹ * s₂(t)` comparing two continuous sections of
`N : G →ₜ* ℝ≥0ˣ`. -/
def sectionRatio (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N) :
    ℝ≥0ˣ →ₜ* N.toMonoidHom.ker where
  toMonoidHom :=
    MonoidHom.codRestrict
      { toFun := fun t ↦ (s₁ t)⁻¹ * s₂ t
        map_one' := by simp
        map_mul' := fun t₁ t₂ ↦ by
          simp only [map_mul, mul_inv]
          ac_rfl }
      N.toMonoidHom.ker fun t ↦ by
        change N ((s₁ t)⁻¹ * s₂ t) = 1
        rw [map_mul, map_inv, hs₁ t, hs₂ t, inv_mul_cancel]
  continuous_toFun :=
    ((s₁.continuous.inv).mul s₂.continuous).subtype_mk _

/-- Evaluation of `sectionRatio`. -/
theorem coe_sectionRatio_apply (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N) (t : ℝ≥0ˣ) :
    (sectionRatio N s₁ s₂ hs₁ hs₂ t : G) = (s₁ t)⁻¹ * s₂ t := by
  rw [sectionRatio]
  rfl

/-- **The section-transition shear** `(t, g₀) ↦ (t, s₁(t)⁻¹ * s₂(t) * g₀)` relating the product
splittings of two continuous homomorphic sections `s₁, s₂` of `N`. -/
def sectionTransitionEquiv (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N) :
    ℝ≥0ˣ × N.toMonoidHom.ker ≃ₜ* ℝ≥0ˣ × N.toMonoidHom.ker :=
  (sectionProdEquiv N s₂ hs₂).trans (sectionProdEquiv N s₁ hs₁).symm

/-- Explicit shear formula for `sectionTransitionEquiv`. -/
theorem sectionTransitionEquiv_apply (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N)
    (p : ℝ≥0ˣ × N.toMonoidHom.ker) :
    sectionTransitionEquiv N s₁ s₂ hs₁ hs₂ p =
      (p.1, sectionRatio N s₁ s₂ hs₁ hs₂ p.1 * p.2) := by
  have hp2 : N p.2 = 1 := MonoidHom.mem_ker.mp p.2.2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [sectionTransitionEquiv, ContinuousMulEquiv.trans_apply, sectionProdEquiv_symm_fst,
      sectionProdEquiv_apply, map_mul, hs₂ p.1, hp2, mul_one]
  · rw [sectionTransitionEquiv, ContinuousMulEquiv.trans_apply, coe_sectionProdEquiv_symm_snd,
      sectionProdEquiv_apply, map_mul, hs₂ p.1, hp2, mul_one, Subgroup.coe_mul,
      coe_sectionRatio_apply]
    ac_rfl

/-- Composition of `sectionProdEquiv N s₁` with `sectionTransitionEquiv` gives
`sectionProdEquiv N s₂`. -/
theorem sectionProdEquiv_comp_sectionTransitionEquiv (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N) :
    (sectionProdEquiv N s₁ hs₁ : ℝ≥0ˣ × N.toMonoidHom.ker → G) ∘
        sectionTransitionEquiv N s₁ s₂ hs₁ hs₂ =
      sectionProdEquiv N s₂ hs₂ := by
  funext p
  simp [sectionTransitionEquiv]

/-- The image of `I × A` under `sectionProdEquiv N s hs` is `(s '' I) * ((↑) '' A)`. -/
theorem image_sectionProdEquiv_prod (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (I : Set ℝ≥0ˣ) (A : Set N.toMonoidHom.ker) :
    sectionProdEquiv N s hs '' (I ×ˢ A) =
      (s '' I) * ((Subtype.val : N.toMonoidHom.ker → G) '' A) := by
  ext x
  simp only [mem_image, mem_prod, Prod.exists, sectionProdEquiv_apply, mem_mul]
  constructor
  · rintro ⟨t, g, ⟨ht, hg⟩, rfl⟩
    exact ⟨s t, ⟨t, ht, rfl⟩, g, ⟨g, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨t, g, ⟨ht, hg⟩, rfl⟩

end IsTopologicalGroup

/-! ### Quotient norms and kernel identification -/

section QuotientTopology

variable (N : G →ₜ* ℝ≥0ˣ) (Γ : Subgroup G) (hΓ : Γ ≤ N.toMonoidHom.ker)

/-- The continuous norm homomorphism `N` descended to the quotient `G ⧸ Γ` when `Γ ≤ N.ker`. -/
def quotientNormHom : G ⧸ Γ →ₜ* ℝ≥0ˣ where
  toMonoidHom := QuotientGroup.lift Γ N.toMonoidHom fun _ hg ↦ hΓ hg
  continuous_toFun := continuous_quot_lift _ N.continuous

/-- Evaluation of `quotientNormHom` on a coset. -/
@[simp]
theorem quotientNormHom_mk (x : G) : quotientNormHom N Γ hΓ (x : G ⧸ Γ) = N x := by
  rw [quotientNormHom]
  rfl

/-- Push a continuous section `s : ℝ≥0ˣ →ₜ* G` down to `G ⧸ Γ`. -/
def quotientSection (s : ℝ≥0ˣ →ₜ* G) : ℝ≥0ˣ →ₜ* G ⧸ Γ where
  toMonoidHom := (QuotientGroup.mk' Γ).comp s.toMonoidHom
  continuous_toFun := QuotientGroup.continuous_mk.comp s.continuous

/-- Evaluation of `quotientSection`. -/
@[simp]
theorem quotientSection_apply (s : ℝ≥0ˣ →ₜ* G) (t : ℝ≥0ˣ) :
    quotientSection Γ s t = (s t : G ⧸ Γ) := by
  rw [quotientSection]
  rfl

/-- Pushing a section of `N` down to `G ⧸ Γ` yields a section of `quotientNormHom`. -/
theorem quotientNormHom_quotientSection {s : ℝ≥0ˣ →ₜ* G} (hs : Function.RightInverse s N) :
    Function.RightInverse (quotientSection Γ s) (quotientNormHom N Γ hΓ) := fun t ↦ by
  rw [quotientSection_apply, quotientNormHom_mk, hs t]

/-- The subgroup `Γ` viewed inside `N.ker`. -/
abbrev kerSubgroup : Subgroup N.toMonoidHom.ker :=
  Γ.subgroupOf N.toMonoidHom.ker

/-- The canonical continuous homomorphism `N.ker →ₜ* (quotientNormHom N Γ hΓ).ker`. -/
private def kerToQuotientKerHom :
    N.toMonoidHom.ker →ₜ* (quotientNormHom N Γ hΓ).toMonoidHom.ker where
  toMonoidHom :=
    ((QuotientGroup.mk' Γ).comp N.toMonoidHom.ker.subtype).codRestrict
      (quotientNormHom N Γ hΓ).toMonoidHom.ker fun x ↦ by
        change quotientNormHom N Γ hΓ (x.1 : G ⧸ Γ) = 1
        rw [quotientNormHom_mk]
        exact MonoidHom.mem_ker.mp x.2
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

private theorem kerToQuotientKerHom_surjective :
    Function.Surjective (kerToQuotientKerHom N Γ hΓ) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have hx : x ∈ N.toMonoidHom.ker := by
    change N x = 1
    have hc' : quotientNormHom N Γ hΓ (x : G ⧸ Γ) = 1 := hc
    rwa [quotientNormHom_mk] at hc'
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem ker_kerToQuotientKerHom :
    (kerToQuotientKerHom N Γ hΓ).toMonoidHom.ker = kerSubgroup N Γ := by
  ext x
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, OneMemClass.coe_one]
  exact QuotientGroup.eq_one_iff (x : G)

section IsTopGrpQuot

variable [IsTopologicalGroup G]

private theorem kerToQuotientKerHom_isOpenMap :
    IsOpenMap (kerToQuotientKerHom N Γ hΓ) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_induced_iff]
  refine ⟨(QuotientGroup.mk : G → G ⧸ Γ) '' V, QuotientGroup.isOpenMap_coe V hV, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨y, hyV, hyx⟩
    have hy : y ∈ N.toMonoidHom.ker := by
      change N y = 1
      rw [← quotientNormHom_mk N Γ hΓ, hyx]
      exact MonoidHom.mem_ker.mp x.2
    refine ⟨⟨y, hy⟩, ?_, Subtype.ext hyx⟩
    rw [← hVU]
    exact hyV
  · rintro ⟨⟨y, _⟩, hyU, rfl⟩
    refine ⟨y, ?_, rfl⟩
    rw [← hVU] at hyU
    exact hyU

/-- **Topological group isomorphism `N.ker ⧸ (Γ ∩ N.ker) ≃ₜ* (N̄).ker`**. -/
def quotientKerEquiv :
    N.toMonoidHom.ker ⧸ kerSubgroup N Γ ≃ₜ* (quotientNormHom N Γ hΓ).toMonoidHom.ker :=
  ((ContinuousMulEquiv.refl _).quotientCongr (kerSubgroup N Γ)
      (kerToQuotientKerHom N Γ hΓ).toMonoidHom.ker
      (by
        ext x
        change (∃ y ∈ kerSubgroup N Γ, y = x) ↔
          x ∈ (kerToQuotientKerHom N Γ hΓ).toMonoidHom.ker
        rw [exists_eq_right, ker_kerToQuotientKerHom])).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (kerToQuotientKerHom N Γ hΓ).toMonoidHom
      ((kerToQuotientKerHom_isOpenMap N Γ hΓ).isStrictMap (kerToQuotientKerHom N Γ hΓ).continuous)
      (kerToQuotientKerHom_surjective N Γ hΓ)

/-- Evaluation of `quotientKerEquiv` on a coset. -/
theorem coe_quotientKerEquiv_mk (x : N.toMonoidHom.ker) :
    ((quotientKerEquiv N Γ hΓ (x : N.toMonoidHom.ker ⧸ kerSubgroup N Γ) :
        (quotientNormHom N Γ hΓ).toMonoidHom.ker) : G ⧸ Γ) = ((x : G) : G ⧸ Γ) := by
  rw [quotientKerEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, ContinuousMulEquiv.refl_apply]
  rfl

end IsTopGrpQuot

end QuotientTopology

end TopologicalSplitting

/-! ### Shear invariance, section independence, and induced norm-one Haar measure -/

section MeasureTheoryModulated

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

/-- **Shear invariance**: for any `SFinite` measure `ν` on `ℝ≥0ˣ` and any left-invariant `SFinite`
measure `μ₁` on `N.ker`, the section-transition shear preserves `ν.prod μ₁`. -/
theorem measurePreserving_sectionTransitionEquiv (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N)
    (ν : Measure ℝ≥0ˣ) [SFinite ν] (μ₁ : Measure N.toMonoidHom.ker)
    [SFinite μ₁] [μ₁.IsMulLeftInvariant] :
    MeasurePreserving (sectionTransitionEquiv N s₁ s₂ hs₁ hs₂) (ν.prod μ₁) (ν.prod μ₁) := by
  have hfun : (sectionTransitionEquiv N s₁ s₂ hs₁ hs₂ :
      ℝ≥0ˣ × N.toMonoidHom.ker → ℝ≥0ˣ × N.toMonoidHom.ker) =
      fun p ↦ (p.1, sectionRatio N s₁ s₂ hs₁ hs₂ p.1 * p.2) :=
    funext (sectionTransitionEquiv_apply N s₁ s₂ hs₁ hs₂)
  rw [hfun]
  have hgm : Measurable (Function.uncurry fun t (g : N.toMonoidHom.ker) ↦
      sectionRatio N s₁ s₂ hs₁ hs₂ t * g) :=
    (((sectionRatio N s₁ s₂ hs₁ hs₂).continuous.comp continuous_fst).mul continuous_snd).measurable
  exact (MeasurePreserving.id ν).skew_product hgm <| ae_of_all ν fun t ↦
    map_mul_left_eq_self μ₁ (sectionRatio N s₁ s₂ hs₁ hs₂ t)

/-- **Section independence of the Radon product measure**: for any `SFinite` measure `ν` on `ℝ≥0ˣ`
and any left-invariant `SFinite` measure `μ₁` on `N.ker`, the pushforward of `ν × μ₁` along
`sectionProdEquiv N s hs` does not depend on the choice of continuous homomorphic section `s`. -/
theorem map_sectionProdEquiv_eq_of_sections (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N)
    (ν : Measure ℝ≥0ˣ) [SFinite ν] (μ₁ : Measure N.toMonoidHom.ker)
    [SFinite μ₁] [μ₁.IsMulLeftInvariant] :
    (ν.prod μ₁).map (sectionProdEquiv N s₁ hs₁) =
      (ν.prod μ₁).map (sectionProdEquiv N s₂ hs₂) := by
  have hmp := measurePreserving_sectionTransitionEquiv N s₁ s₂ hs₁ hs₂ ν μ₁
  have hm1 : Measurable (sectionProdEquiv N s₁ hs₁ : ℝ≥0ˣ × N.toMonoidHom.ker → G) :=
    (sectionProdEquiv N s₁ hs₁).continuous.measurable
  have hm2 : Measurable (sectionTransitionEquiv N s₁ s₂ hs₁ hs₂ :
      ℝ≥0ˣ × N.toMonoidHom.ker → ℝ≥0ˣ × N.toMonoidHom.ker) :=
    (sectionTransitionEquiv N s₁ s₂ hs₁ hs₂).continuous.measurable
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map hm1 hm2, sectionProdEquiv_comp_sectionTransitionEquiv]

/-- **Universal Radon product decomposition**: if `(posRealMulHaar.prod μ₁).map θ_{s₀} = μ` holds
for one continuous section `s₀`, then `(posRealMulHaar.prod μ₁).map θ_s = μ` holds for **every**
continuous homomorphic section `s`. -/
theorem map_sectionProdEquiv_of_any_section (N : G →ₜ* ℝ≥0ˣ)
    {s₀ s : ℝ≥0ˣ →ₜ* G} (hs₀ : Function.RightInverse s₀ N) (hs : Function.RightInverse s N)
    {μ : Measure G} {μ₁ : Measure N.toMonoidHom.ker} [SFinite μ₁] [μ₁.IsMulLeftInvariant]
    (hprod : (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s₀ hs₀) = μ) :
    (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ := by
  rw [← map_sectionProdEquiv_eq_of_sections N s₀ s hs₀ hs, hprod]

/-- **Product measure of a cylinder `s(I) · A`** under any compatible pair `(μ, μ₁)` and any
continuous homomorphic section `s`. -/
theorem measure_section_image_mul (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) {μ : Measure G} {μ₁ : Measure N.toMonoidHom.ker}
    [SFinite μ₁] (hprod : (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ)
    {I : Set ℝ≥0ˣ} (hI : MeasurableSet I) {A : Set N.toMonoidHom.ker} (hA : MeasurableSet A) :
    μ ((s '' I) * ((Subtype.val : N.toMonoidHom.ker → G) '' A)) = posRealMulHaar I * μ₁ A := by
  have hemb : MeasurableEmbedding (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) :=
    (sectionProdEquiv N s hs).toHomeomorph.measurableEmbedding
  have hset : MeasurableSet ((s '' I) * ((Subtype.val : N.toMonoidHom.ker → G) '' A)) := by
    rw [← image_sectionProdEquiv_prod N s hs]
    exact hemb.measurableSet_image.mpr (hI.prod hA)
  rw [← hprod, Measure.map_apply hemb.measurable hset, ← image_sectionProdEquiv_prod N s hs,
    Set.preimage_image_eq _ (sectionProdEquiv N s hs).injective, Measure.prod_prod]

/-- **Shell volume formula**: for `T : ℝ≥0ˣ`, any continuous homomorphic section `s` of `N`,
and any measurable `A ⊆ N.ker`,
`μ ((s '' Set.Icc 1 T) * ((↑) '' A)) = ENNReal.ofReal (Real.log T) * μ₁ A`. -/
theorem measure_section_Icc_mul (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) {μ : Measure G} {μ₁ : Measure N.toMonoidHom.ker}
    [SFinite μ₁] (hprod : (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ)
    (T : ℝ≥0ˣ) {A : Set N.toMonoidHom.ker} (hA : MeasurableSet A) :
    μ ((s '' Set.Icc 1 T) * ((Subtype.val : N.toMonoidHom.ker → G) '' A)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) * μ₁ A := by
  rw [measure_section_image_mul N s hs hprod (measurableSet_posReal_Icc 1 T) hA,
    posRealMulHaar_Icc_one T]

/-- **The induced measure on `N.ker`** associated to a measure `μ` on `G` and a continuous section
`s`: defined by evaluating `((sectionProdEquiv N s hs).symm)_* μ` on `[1, e] × A`. -/
def inducedNormOneHaar (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s N)
    (μ : Measure G) : Measure N.toMonoidHom.ker :=
  ((μ.map (sectionProdEquiv N s hs).symm).restrict
    (Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ Set.univ)).map Prod.snd

/-- Evaluation of `inducedNormOneHaar` on a measurable subset `A ⊆ N.ker`. -/
theorem inducedNormOneHaar_apply (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (μ : Measure G) {A : Set N.toMonoidHom.ker}
    (hA : MeasurableSet A) :
    inducedNormOneHaar N s hs μ A =
      μ ((s '' Set.Icc 1 expOneUnits) * ((Subtype.val : N.toMonoidHom.ker → G) '' A)) := by
  have hcomp : MeasurableSet (Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ A) :=
    (measurableSet_posReal_Icc 1 expOneUnits).prod hA
  have hpre : Prod.snd ⁻¹' A ∩ (Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ Set.univ) =
      Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ A := by
    ext p
    simp [and_comm]
  have hsymm_meas : Measurable ((sectionProdEquiv N s hs).symm : G → ℝ≥0ˣ × N.toMonoidHom.ker) :=
    (sectionProdEquiv N s hs).symm.continuous.measurable
  have hpre_eq : ((sectionProdEquiv N s hs).symm : G → ℝ≥0ˣ × N.toMonoidHom.ker) ⁻¹'
        (Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ A) =
      (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) ''
        (Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ A) :=
    (Equiv.image_eq_preimage_symm (sectionProdEquiv N s hs).toEquiv _).symm
  rw [inducedNormOneHaar, Measure.map_apply measurable_snd hA,
    Measure.restrict_apply (measurable_snd hA), hpre, Measure.map_apply hsymm_meas hcomp,
    hpre_eq, image_sectionProdEquiv_prod]

section LocallyCompactModulated

variable [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Pushing `posRealMulHaar.prod μ₁` forward along `sectionProdEquiv N s hs` yields a Haar measure
on `G` whenever `μ₁` is a Haar measure on `N.ker`. -/
theorem isHaarMeasure_map_sectionProdEquiv (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (μ₁ : Measure N.toMonoidHom.ker) [IsHaarMeasure μ₁] :
    IsHaarMeasure ((posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs)) := by
  have _ : LocallyCompactSpace N.toMonoidHom.ker :=
    (isClosed_singleton.preimage N.continuous).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : SecondCountableTopology N.toMonoidHom.ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SigmaFinite μ₁ := inferInstance
  have _ : IsHaarMeasure (posRealMulHaar.prod μ₁) :=
    Measure.prod.instIsHaarMeasure posRealMulHaar μ₁
  exact (sectionProdEquiv N s hs).isHaarMeasure_map (posRealMulHaar.prod μ₁)

/-- **Existence and uniqueness of the norm-one Haar factor**: for every Haar measure `μ` on `G`
and every continuous section `s`, there is a unique Haar measure `μ₁` on `N.ker` satisfying
`(posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ`. -/
theorem exists_unique_normOneHaar (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (μ : Measure G) [IsHaarMeasure μ] :
    ∃! μ₁ : Measure N.toMonoidHom.ker,
      IsHaarMeasure μ₁ ∧ (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ := by
  have _ : LocallyCompactSpace N.toMonoidHom.ker :=
    (isClosed_singleton.preimage N.continuous).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : SecondCountableTopology N.toMonoidHom.ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μ₀ : Measure N.toMonoidHom.ker := haar
  let ν : Measure G := (posRealMulHaar.prod μ₀).map (sectionProdEquiv N s hs)
  have _ : IsHaarMeasure ν := isHaarMeasure_map_sectionProdEquiv N s hs μ₀
  let c : ℝ≥0 := haarScalarFactor μ ν
  have hc_pos : 0 < c := haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hμ_eq : (c : ℝ≥0∞) • ν = μ := (isMulLeftInvariant_eq_smul μ ν).symm
  have hm1 : Measurable (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) :=
    (sectionProdEquiv N s hs).continuous.measurable
  have hprod_c : (posRealMulHaar.prod ((c : ℝ≥0∞) • μ₀)).map (sectionProdEquiv N s hs) = μ := by
    rw [Measure.prod_smul_right, Measure.map_smul]
    · exact hμ_eq
    · exact hm1.aemeasurable
  refine ⟨(c : ℝ≥0∞) • μ₀, ⟨IsHaarMeasure.smul μ₀ hc_ne hc_top, hprod_c⟩, ?_⟩
  rintro μ₁ ⟨hμ₁_haar, hμ₁_eq⟩
  have _ : SigmaFinite μ₁ := inferInstance
  have hm2 : Measurable ((sectionProdEquiv N s hs).symm : G → ℝ≥0ˣ × N.toMonoidHom.ker) :=
    (sectionProdEquiv N s hs).symm.continuous.measurable
  have hcomp : ((sectionProdEquiv N s hs).symm : G → ℝ≥0ˣ × N.toMonoidHom.ker) ∘
      (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) = id :=
    funext fun p ↦ (sectionProdEquiv N s hs).symm_apply_apply p
  have hprod_eq : posRealMulHaar.prod μ₁ = posRealMulHaar.prod ((c : ℝ≥0∞) • μ₀) := by
    have h1 := congrArg (Measure.map (sectionProdEquiv N s hs).symm) (hμ₁_eq.trans hprod_c.symm)
    rwa [Measure.map_map hm2 hm1, Measure.map_map hm2 hm1, hcomp, Measure.map_id, Measure.map_id]
      at h1
  ext A hA
  have hA' := congrArg (fun m : Measure (ℝ≥0ˣ × N.toMonoidHom.ker) ↦
    m (Set.Icc (1 : ℝ≥0ˣ) expOneUnits ×ˢ A)) hprod_eq
  simp only [Measure.prod_prod, posRealMulHaar_Icc_one_expOne, one_mul] at hA'
  exact hA'

/-- **Exact Radon product decomposition for `inducedNormOneHaar`**: for every Haar measure `μ` on
`G` and every continuous section `s`, `inducedNormOneHaar N s hs μ` is a Haar measure on `N.ker`
and `(posRealMulHaar.prod (inducedNormOneHaar N s hs μ)).map (sectionProdEquiv N s hs) = μ`. -/
theorem inducedNormOneHaar_spec (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (μ : Measure G) [IsHaarMeasure μ] :
    IsHaarMeasure (inducedNormOneHaar N s hs μ) ∧
      (posRealMulHaar.prod (inducedNormOneHaar N s hs μ)).map (sectionProdEquiv N s hs) = μ := by
  have _ : LocallyCompactSpace N.toMonoidHom.ker :=
    (isClosed_singleton.preimage N.continuous).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : SecondCountableTopology N.toMonoidHom.ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨μ₁, ⟨hμ₁_haar, hμ₁_eq⟩, _⟩ := exists_unique_normOneHaar N s hs μ
  have _ : IsHaarMeasure μ₁ := hμ₁_haar
  have heq : inducedNormOneHaar N s hs μ = μ₁ := by
    ext A hA
    rw [inducedNormOneHaar_apply N s hs μ hA,
      measure_section_image_mul N s hs hμ₁_eq (measurableSet_posReal_Icc 1 expOneUnits) hA,
      posRealMulHaar_Icc_one_expOne, one_mul]
  rw [heq]
  exact ⟨hμ₁_haar, hμ₁_eq⟩

/-- `inducedNormOneHaar N s hs μ` is a Haar measure on `N.ker`. -/
theorem isHaarMeasure_inducedNormOneHaar (N : G →ₜ* ℝ≥0ˣ) (s : ℝ≥0ˣ →ₜ* G)
    (hs : Function.RightInverse s N) (μ : Measure G) [IsHaarMeasure μ] :
    IsHaarMeasure (inducedNormOneHaar N s hs μ) :=
  (inducedNormOneHaar_spec N s hs μ).1

/-- `inducedNormOneHaar` does not depend on the choice of continuous homomorphic section `s`. -/
theorem inducedNormOneHaar_eq_of_sections (N : G →ₜ* ℝ≥0ˣ) (s₁ s₂ : ℝ≥0ˣ →ₜ* G)
    (hs₁ : Function.RightInverse s₁ N) (hs₂ : Function.RightInverse s₂ N)
    (μ : Measure G) [IsHaarMeasure μ] :
    inducedNormOneHaar N s₁ hs₁ μ = inducedNormOneHaar N s₂ hs₂ μ := by
  obtain ⟨h1_haar, h1_eq⟩ := inducedNormOneHaar_spec N s₁ hs₁ μ
  have _ : IsHaarMeasure (inducedNormOneHaar N s₁ hs₁ μ) := h1_haar
  have _ : LocallyCompactSpace N.toMonoidHom.ker :=
    (isClosed_singleton.preimage N.continuous).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : SecondCountableTopology N.toMonoidHom.ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have h12 : (posRealMulHaar.prod (inducedNormOneHaar N s₁ hs₁ μ)).map
      (sectionProdEquiv N s₂ hs₂) = μ :=
    map_sectionProdEquiv_of_any_section N hs₁ hs₂ h1_eq
  obtain ⟨μ₁, _, huniq⟩ := exists_unique_normOneHaar N s₂ hs₂ μ
  exact (huniq _ ⟨h1_haar, h12⟩).trans (huniq _ (inducedNormOneHaar_spec N s₂ hs₂ μ)).symm

end LocallyCompactModulated

/-! ### Discrete subgroups inside `N.ker` and quotient shell formulas -/

section DiscreteQuotientMeasure

variable (N : G →ₜ* ℝ≥0ˣ) (Γ : Subgroup G)

/-- **Lifting a measurable fundamental domain from `N.ker` to `G`**: if `E₁ ⊆ N.ker` is a
measurable fundamental domain for `(kerSubgroup N Γ).op` with respect to `μ₁`, then
`s(ℝ≥0ˣ) · E₁` is a measurable fundamental domain for `Γ.op` in `G` with respect to
`μ = (posRealMulHaar × μ₁) ∘ θ_s⁻¹`. -/
theorem isFundamentalDomain_sectionProd_image (hΓ : Γ ≤ N.toMonoidHom.ker)
    (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s N)
    {μ : Measure G} {μ₁ : Measure N.toMonoidHom.ker} [SFinite μ₁]
    (hprod : (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ)
    {E₁ : Set N.toMonoidHom.ker} (hE₁_meas : MeasurableSet E₁)
    (hE₁ : IsFundamentalDomain (kerSubgroup N Γ).op E₁ μ₁) :
    IsFundamentalDomain Γ.op
      (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁)) μ := by
  have hemb : MeasurableEmbedding (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) :=
    (sectionProdEquiv N s hs).toHomeomorph.measurableEmbedding
  have hset_meas : MeasurableSet (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁)) :=
    hemb.measurableSet_image.mpr (MeasurableSet.univ.prod hE₁_meas)
  refine ⟨hset_meas.nullMeasurableSet, ?_, ?_⟩
  · have hae : ∀ᵐ g₀ : N.toMonoidHom.ker ∂μ₁,
        ∃ γ₁ : (kerSubgroup N Γ).op, γ₁ • g₀ ∈ E₁ := hE₁.ae_covers
    have hnull_E₁ :
        μ₁ {g₀ : N.toMonoidHom.ker | ¬∃ γ₁ : (kerSubgroup N Γ).op, γ₁ • g₀ ∈ E₁} = 0 :=
      ae_iff.mp hae
    have hnull_prod : (posRealMulHaar.prod μ₁)
        (Set.univ ×ˢ {g₀ : N.toMonoidHom.ker | ¬∃ γ₁ : (kerSubgroup N Γ).op, γ₁ • g₀ ∈ E₁}) =
        0 := by
      rw [Measure.prod_prod, hnull_E₁, mul_zero]
    rw [ae_iff, ← hprod, hemb.map_apply]
    refine measure_mono_null (fun p hp ↦ ?_) hnull_prod
    refine ⟨trivial, fun ⟨γ₁, hγ₁⟩ ↦ hp ?_⟩
    let γ : Γ.op := ⟨MulOpposite.op (γ₁.1.unop : G), by
      change (γ₁.1.unop : G) ∈ Γ
      exact γ₁.2⟩
    refine ⟨γ, (p.1, γ₁ • p.2), ⟨trivial, hγ₁⟩, ?_⟩
    simp only [sectionProdEquiv_apply]
    change s p.1 * ((p.2 : G) * (γ₁.1.unop : G)) = s p.1 * (p.2 : G) * (γ₁.1.unop : G)
    rw [mul_assoc]
  · intro γ₁ γ₂ hne
    have hγ₁ : (γ₁.1.unop : G) ∈ N.toMonoidHom.ker := hΓ γ₁.2
    have hγ₂ : (γ₂.1.unop : G) ∈ N.toMonoidHom.ker := hΓ γ₂.2
    let δ₁ : (kerSubgroup N Γ).op := ⟨MulOpposite.op ⟨γ₁.1.unop, hγ₁⟩, γ₁.2⟩
    let δ₂ : (kerSubgroup N Γ).op := ⟨MulOpposite.op ⟨γ₂.1.unop, hγ₂⟩, γ₂.2⟩
    have hδne : δ₁ ≠ δ₂ := by
      intro heq
      apply hne
      have hval : γ₁.1.unop = γ₂.1.unop :=
        congrArg (fun d : (kerSubgroup N Γ).op ↦ (d.1.unop : G)) heq
      exact Subtype.ext (MulOpposite.unop_injective hval)
    have hdisj₁ : μ₁ (δ₁ • E₁ ∩ δ₂ • E₁) = 0 := hE₁.aedisjoint hδne
    have hsmul_img : ∀ (γ : Γ.op) (hγ : (γ.1.unop : G) ∈ N.toMonoidHom.ker),
        γ • (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁)) =
          sectionProdEquiv N s hs ''
            (Set.univ ×ˢ ((⟨MulOpposite.op ⟨γ.1.unop, hγ⟩, γ.2⟩ : (kerSubgroup N Γ).op) • E₁)) := by
      intro γ hγ
      ext x
      simp only [Set.mem_smul_set, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
        Prod.exists, sectionProdEquiv_apply]
      constructor
      · rintro ⟨_, ⟨t, g, hg, rfl⟩, rfl⟩
        refine ⟨t, (⟨MulOpposite.op ⟨γ.1.unop, hγ⟩, γ.2⟩ : (kerSubgroup N Γ).op) • g,
          ⟨g, hg, rfl⟩, ?_⟩
        change s t * ((g : G) * (γ.1.unop : G)) = s t * (g : G) * (γ.1.unop : G)
        rw [mul_assoc]
      · rintro ⟨t, _, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨s t * g, ⟨t, g, hg, rfl⟩, ?_⟩
        change s t * (g : G) * (γ.1.unop : G) = s t * ((g : G) * (γ.1.unop : G))
        rw [mul_assoc]
    change μ (γ₁ • (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁)) ∩
        γ₂ • (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁))) = 0
    rw [hsmul_img γ₁ hγ₁, hsmul_img γ₂ hγ₂,
      ← Set.image_inter (sectionProdEquiv N s hs).injective, Set.prod_inter_prod,
      Set.univ_inter, ← hprod, hemb.map_apply,
      Set.preimage_image_eq _ (sectionProdEquiv N s hs).injective,
      Measure.prod_prod]
    exact mul_eq_zero_of_right _ hdisj₁

/-- **Quotient shell volume formula**: if `μ` and `μ₁` satisfy
`(posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ`, `μbar₁` is the quotient measure on
`N.ker ⧸ (Γ ∩ N.ker)` satisfying `QuotientMeasureEqMeasurePreimage μ₁ μbar₁`, and `E₁ ⊆ N.ker` is
any measurable fundamental domain for `(kerSubgroup N Γ).op`, then for every `T : ℝ≥0ˣ`,
`μ ((s '' Set.Icc 1 T) * ((↑) '' E₁)) = ENNReal.ofReal (Real.log T) * μbar₁ Set.univ`. -/
theorem measure_section_Icc_mul_fundamentalDomain
    (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s N)
    {μ : Measure G} {μ₁ : Measure N.toMonoidHom.ker} [SFinite μ₁]
    (hprod : (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ)
    (μbar₁ : Measure (N.toMonoidHom.ker ⧸ kerSubgroup N Γ))
    [QuotientMeasureEqMeasurePreimage μ₁ μbar₁]
    {E₁ : Set N.toMonoidHom.ker} (hE₁_meas : MeasurableSet E₁)
    (hE₁ : IsFundamentalDomain (kerSubgroup N Γ).op E₁ μ₁)
    (T : ℝ≥0ˣ) :
    μ ((s '' Set.Icc 1 T) * ((Subtype.val : N.toMonoidHom.ker → G) '' E₁)) =
      ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) * μbar₁ Set.univ := by
  rw [measure_section_Icc_mul N s hs hprod T hE₁_meas,
    hE₁.projection_respects_measure_apply μbar₁ MeasurableSet.univ,
    Set.preimage_univ, Set.univ_inter]

/-- **Quotient Radon product decomposition**: if `μ` and `μ₁` satisfy the Radon product
decomposition on `G ≃ₜ* ℝ≥0ˣ × N.ker`, and `μbar`, `μbar₁` are the compatible quotient measures
on `G ⧸ Γ` and `N.ker ⧸ (Γ ∩ N.ker)` with a measurable fundamental domain `E₁ ⊆ N.ker`, then
pushing `posRealMulHaar.prod (μbar₁.map (quotientKerEquiv N Γ hΓ))` forward along the quotient
section equivalence recovers `μbar`. -/
theorem quotient_radon_product_eq [BorelSpace (G ⧸ Γ)]
    [BorelSpace (N.toMonoidHom.ker ⧸ kerSubgroup N Γ)]
    (hΓ : Γ ≤ N.toMonoidHom.ker) (s : ℝ≥0ˣ →ₜ* G) (hs : Function.RightInverse s N)
    {μ : Measure G} {μ₁ : Measure N.toMonoidHom.ker} [SFinite μ₁]
    (hprod : (posRealMulHaar.prod μ₁).map (sectionProdEquiv N s hs) = μ)
    (μbar : Measure (G ⧸ Γ)) (μbar₁ : Measure (N.toMonoidHom.ker ⧸ kerSubgroup N Γ))
    [QuotientMeasureEqMeasurePreimage μ μbar] [QuotientMeasureEqMeasurePreimage μ₁ μbar₁]
    {E₁ : Set N.toMonoidHom.ker} (hE₁_meas : MeasurableSet E₁)
    (hE₁ : IsFundamentalDomain (kerSubgroup N Γ).op E₁ μ₁) :
    (posRealMulHaar.prod (μbar₁.map (quotientKerEquiv N Γ hΓ))).map
        (sectionProdEquiv (quotientNormHom N Γ hΓ) (quotientSection Γ s)
          (quotientNormHom_quotientSection N Γ hΓ hs)) = μbar := by
  have hE := isFundamentalDomain_sectionProd_image N Γ hΓ s hs hprod hE₁_meas hE₁
  have hm_θ : Measurable (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) :=
    (sectionProdEquiv N s hs).continuous.measurable
  have hm_q : Measurable (QuotientGroup.mk : G → G ⧸ Γ) :=
    QuotientGroup.continuous_mk.measurable
  have hm_q₁ : Measurable
      (QuotientGroup.mk : N.toMonoidHom.ker → N.toMonoidHom.ker ⧸ kerSubgroup N Γ) :=
    QuotientGroup.continuous_mk.measurable
  have hm_k : Measurable
      (quotientKerEquiv N Γ hΓ :
        N.toMonoidHom.ker ⧸ kerSubgroup N Γ → (quotientNormHom N Γ hΓ).toMonoidHom.ker) :=
    (quotientKerEquiv N Γ hΓ).continuous.measurable
  have hm_θq : Measurable
      (sectionProdEquiv (quotientNormHom N Γ hΓ) (quotientSection Γ s)
        (quotientNormHom_quotientSection N Γ hΓ hs) :
          ℝ≥0ˣ × (quotientNormHom N Γ hΓ).toMonoidHom.ker → G ⧸ Γ) :=
    (sectionProdEquiv (quotientNormHom N Γ hΓ) (quotientSection Γ s)
      (quotientNormHom_quotientSection N Γ hΓ hs)).continuous.measurable
  have hμbar_eq : μbar = (μ.restrict (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁))).map
      (QuotientGroup.mk : G → G ⧸ Γ) := by
    ext A hA
    rw [Measure.map_apply hm_q hA, Measure.restrict_apply (hm_q hA)]
    exact hE.projection_respects_measure_apply μbar hA
  have hμbar₁_eq : μbar₁ = (μ₁.restrict E₁).map
      (QuotientGroup.mk : N.toMonoidHom.ker → N.toMonoidHom.ker ⧸ kerSubgroup N Γ) := by
    ext A hA
    rw [Measure.map_apply hm_q₁ hA, Measure.restrict_apply (hm_q₁ hA)]
    exact hE₁.projection_respects_measure_apply μbar₁ hA
  have hcomp :
      (sectionProdEquiv (quotientNormHom N Γ hΓ) (quotientSection Γ s)
          (quotientNormHom_quotientSection N Γ hΓ hs) :
            ℝ≥0ˣ × (quotientNormHom N Γ hΓ).toMonoidHom.ker → G ⧸ Γ) ∘
        Prod.map id ((quotientKerEquiv N Γ hΓ :
            N.toMonoidHom.ker ⧸ kerSubgroup N Γ → (quotientNormHom N Γ hΓ).toMonoidHom.ker) ∘
          (QuotientGroup.mk : N.toMonoidHom.ker → N.toMonoidHom.ker ⧸ kerSubgroup N Γ)) =
      (QuotientGroup.mk : G → G ⧸ Γ) ∘
        (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) := by
    ext ⟨t, g⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, sectionProdEquiv_apply,
      quotientSection_apply, coe_quotientKerEquiv_mk]
    exact (QuotientGroup.mk_mul (N := Γ) (s t) (g : G)).symm
  have hemb : MeasurableEmbedding (sectionProdEquiv N s hs : ℝ≥0ˣ × N.toMonoidHom.ker → G) :=
    (sectionProdEquiv N s hs).toHomeomorph.measurableEmbedding
  have hrest_eq : μ.restrict (sectionProdEquiv N s hs '' (Set.univ ×ˢ E₁)) =
      (posRealMulHaar.prod (μ₁.restrict E₁)).map (sectionProdEquiv N s hs) := by
    ext A hA
    rw [Measure.restrict_apply hA, ← hprod, hemb.map_apply, hemb.map_apply,
      Set.preimage_inter, Set.preimage_image_eq _ (sectionProdEquiv N s hs).injective,
      ← Measure.restrict_apply (hm_θ hA), ← Measure.prod_restrict, Measure.restrict_univ]
  have hprod_map : (posRealMulHaar.prod
        (((μ₁.restrict E₁).map (QuotientGroup.mk :
            N.toMonoidHom.ker → N.toMonoidHom.ker ⧸ kerSubgroup N Γ)).map
          (quotientKerEquiv N Γ hΓ))) =
      (posRealMulHaar.prod (μ₁.restrict E₁)).map
        (Prod.map id ((quotientKerEquiv N Γ hΓ :
            N.toMonoidHom.ker ⧸ kerSubgroup N Γ → (quotientNormHom N Γ hΓ).toMonoidHom.ker) ∘
          (QuotientGroup.mk : N.toMonoidHom.ker → N.toMonoidHom.ker ⧸ kerSubgroup N Γ))) := by
    rw [Measure.map_map hm_k hm_q₁,
      ← Measure.map_prod_map posRealMulHaar (μ₁.restrict E₁) measurable_id (hm_k.comp hm_q₁),
      Measure.map_id]
  rw [hμbar_eq, hμbar₁_eq, hprod_map,
    Measure.map_map hm_θq (measurable_id.prodMap (hm_k.comp hm_q₁)), hcomp,
    ← Measure.map_map hm_q hm_θ, ← hrest_eq]

end DiscreteQuotientMeasure

end MeasureTheoryModulated

end MeasureTheory.ModulatedHaar
