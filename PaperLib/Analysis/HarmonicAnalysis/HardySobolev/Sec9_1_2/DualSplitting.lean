/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.DualGroup
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.ModulatedGroup
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Dual Group Splitting, Canonical One-Parameter Subgroup, and Plancherel Measure

This module develops the dual-group structure of an $\mathbb{R}_{>0}$-modulated Hausdorff locally
compact abelian group `G`:

1. **Dual group splitting**: every continuous section `τ : ℝ_{>0} →ₜ* G` of the modulus `|·|_G`
   induces a topological group isomorphism
   `dualSplit : PontryaginDual G ≃ₜ* Multiplicative ℝ × PontryaginDual M.kernel` and a
   homeomorphism `dualRealSplit : PontryaginDual G ≃ₜ ℝ × PontryaginDual M.kernel`.
2. **Canonical one-parameter subgroup and rigidity**: the homomorphism
   `dualOneParam : Multiplicative ℝ →ₜ* PontryaginDual G`,
   `ξ ↦ (g ↦ exp(2π i ξ log |g|_G))`, is independent of any section `τ`, embeds `ℝ` onto the
   identity connected component `connectedComponent (1 : PontryaginDual G)`, and classifies every
   continuous one-parameter subgroup `Multiplicative ℝ →ₜ* PontryaginDual G` and
   `ℝ≥0ˣ →ₜ* PontryaginDual G` up to a unique real rescaling.
3. **Invariant directional derivative and polynomial algebra generators**: differentiating along
   `dualOneParam` yields the canonical directional derivative `dualDeriv`, every one-parameter
   directional derivative `dualOneParamDeriv γ` is a real scalar multiple of `dualDeriv`, and
   `adjoin_singleton_eq_top_iff_linear` characterizes the single-element generators of `ℂ[X]`.
4. **Canonical section-independent Plancherel measure**: transporting
   `volume.prod ((M.fiberHaarMass μ)⁻¹ • Measure.count)` along `(M.dualRealSplit τ).symm` gives
   a Haar measure `plancherelMeasure M μ τ` on `PontryaginDual G` that is independent of the
   choice of section `τ`.

## Main declarations

* `MeasureTheory.ModulatedGroup.dualSplit`, `MeasureTheory.ModulatedGroup.dualRealSplit`:
  topological group and homeomorphic splittings of `PontryaginDual G`.
* `MeasureTheory.ModulatedGroup.dualOneParam`: canonical section-independent one-parameter subgroup
  of `PontryaginDual G`.
* `MeasureTheory.ModulatedGroup.connectedComponent_one_pontryaginDual`,
  `MeasureTheory.ModulatedGroup.existsUnique_continuousMonoidHom_from_multiplicativeReal`,
  `MeasureTheory.ModulatedGroup.existsUnique_continuousMonoidHom_from_posReal`,
  `MeasureTheory.ModulatedGroup.range_continuousMonoidHom_posReal_subset_connectedComponent`:
  identity connected component and classification of continuous one-parameter subgroups.
* `MeasureTheory.ModulatedGroup.dualDeriv`, `MeasureTheory.ModulatedGroup.dualOneParamDeriv`,
  `MeasureTheory.ModulatedGroup.dualOneParamDeriv_eq_smul_dualDeriv`,
  `MeasureTheory.ModulatedGroup.adjoin_singleton_eq_top_iff_linear`: canonical directional
  derivative and polynomial generator characterization.
* `MeasureTheory.ModulatedGroup.dualProductMeasure`,
  `MeasureTheory.ModulatedGroup.plancherelMeasure`,
  `MeasureTheory.ModulatedGroup.plancherelMeasure_eq_of_section`,
  `MeasureTheory.ModulatedGroup.isHaarMeasure_plancherelMeasure`: canonical section-independent
  Plancherel Haar measure on `PontryaginDual G`.

## Source correspondence

* Dual splitting `Ĝ ≃ ℝ × G₁̂`, connected component of `1` in `Ĝ`, invariant differential
  operators, and canonical section-independent Plancherel measure on `Ĝ` for modulated LCA groups.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Polynomial

namespace MeasureTheory.ModulatedGroup

/-! ### Dual Group Splitting -/

section DualSplitting

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

private def prodCongrContinuousMulEquiv {A B C D : Type*} [Monoid A] [Monoid B] [Monoid C]
    [Monoid D] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (e₁ : A ≃ₜ* B) (e₂ : C ≃ₜ* D) : A × C ≃ₜ* B × D where
  toMulEquiv := e₁.toMulEquiv.prodCongr e₂.toMulEquiv
  continuous_toFun := e₁.continuous.prodMap e₂.continuous
  continuous_invFun := e₁.symm.continuous.prodMap e₂.symm.continuous

/-- The topological group splitting
`PontryaginDual G ≃ₜ* Multiplicative ℝ × PontryaginDual M.kernel` induced by a continuous section
`τ` of the modulus `|·|_G`. -/
def dualSplit (M : ModulatedGroup G) (τ : M.Section) :
    PontryaginDual G ≃ₜ* Multiplicative ℝ × PontryaginDual M.kernel :=
  ((PontryaginDual.congr (M.prodSplit τ)).trans PontryaginDual.prodEquiv).trans
    (prodCongrContinuousMulEquiv PontryaginDual.posRealEquiv
      (ContinuousMulEquiv.refl (PontryaginDual M.kernel)))

/-- Unfolding lemma for `ModulatedGroup.dualSplit`. -/
theorem dualSplit_def (M : ModulatedGroup G) (τ : M.Section) (χ : PontryaginDual G) :
    M.dualSplit τ χ =
      (PontryaginDual.posRealEquiv (PontryaginDual.prodEquiv
          (PontryaginDual.congr (M.prodSplit τ) χ)).1,
        (PontryaginDual.prodEquiv (PontryaginDual.congr (M.prodSplit τ) χ)).2) :=
  (rfl)

/-- Explicit evaluation of `(M.dualSplit τ).symm (ξ, ψ)` at `g : G`. -/
theorem dualSplit_symm_apply (M : ModulatedGroup G) (τ : M.Section)
    (ξ : Multiplicative ℝ) (ψ : PontryaginDual M.kernel) (g : G) :
    (M.dualSplit τ).symm (ξ, ψ) g =
      Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Real.log (M.normReal g)) *
        ψ (M.prodSplit τ g).2 := by
  change (PontryaginDual.congr (M.prodSplit τ)).symm
      (PontryaginDual.prodEquiv.symm (PontryaginDual.posRealEquiv.symm ξ, ψ)) g = _
  rw [PontryaginDual.congr_symm_apply, PontryaginDual.prodEquiv_symm_apply,
    PontryaginDual.posRealEquiv_symm_apply, PontryaginDual.posRealChar_apply,
    M.prodSplit_apply_fst, M.normReal_def]

/-- The homeomorphic splitting `PontryaginDual G ≃ₜ ℝ × PontryaginDual M.kernel` induced by a
continuous section `τ`. -/
def dualRealSplit (M : ModulatedGroup G) (τ : M.Section) :
    PontryaginDual G ≃ₜ ℝ × PontryaginDual M.kernel :=
  (M.dualSplit τ).toHomeomorph.trans
    (Homeomorph.ofAdd.symm.prodCongr (Homeomorph.refl (PontryaginDual M.kernel)))

/-- Unfolding lemma for `ModulatedGroup.dualRealSplit`. -/
theorem dualRealSplit_def (M : ModulatedGroup G) (τ : M.Section) :
    M.dualRealSplit τ =
      (M.dualSplit τ).toHomeomorph.trans
        (Homeomorph.ofAdd.symm.prodCongr (Homeomorph.refl (PontryaginDual M.kernel))) :=
  (rfl)

/-- The first coordinate of `M.dualRealSplit τ χ` is `Multiplicative.toAdd (M.dualSplit τ χ).1`. -/
@[simp]
theorem dualRealSplit_apply_fst_eq (M : ModulatedGroup G) (τ : M.Section)
    (χ : PontryaginDual G) :
    (M.dualRealSplit τ χ).1 = Multiplicative.toAdd (M.dualSplit τ χ).1 :=
  (rfl)

/-- The second coordinate of `M.dualRealSplit τ χ` agrees with `(M.dualSplit τ χ).2`. -/
@[simp]
theorem dualRealSplit_apply_snd_eq (M : ModulatedGroup G) (τ : M.Section)
    (χ : PontryaginDual G) :
    (M.dualRealSplit τ χ).2 = (M.dualSplit τ χ).2 :=
  (rfl)

/-- Explicit evaluation of `(M.dualRealSplit τ).symm (ξ, ψ)` at `g : G`. -/
theorem dualRealSplit_symm_apply (M : ModulatedGroup G) (τ : M.Section)
    (ξ : ℝ) (ψ : PontryaginDual M.kernel) (g : G) :
    (M.dualRealSplit τ).symm (ξ, ψ) g =
      Circle.exp (2 * Real.pi * ξ * Real.log (M.normReal g)) * ψ (M.prodSplit τ g).2 := by
  change (M.dualSplit τ).symm (Multiplicative.ofAdd ξ, ψ) g = _
  rw [M.dualSplit_symm_apply, toAdd_ofAdd]

/-- Evaluation of `(M.dualRealSplit τ).symm (ξ, ψ)` at `(M.realSplit τ).symm (x, k)`. -/
theorem dualRealSplit_symm_apply_realSplit_symm (M : ModulatedGroup G) (τ : M.Section)
    (ξ : ℝ) (ψ : PontryaginDual M.kernel) (x : ℝ) (k : M.kernel) :
    (M.dualRealSplit τ).symm (ξ, ψ) ((M.realSplit τ).symm (x, k)) =
      Circle.exp (2 * Real.pi * ξ * x) * ψ k := by
  rw [M.dualRealSplit_symm_apply, M.normReal_realSplit_symm, Real.log_exp]
  congr 2
  apply Subtype.ext
  rw [M.coe_prodSplit_apply_snd, M.realSplit_symm_apply, map_mul, M.normHom_section,
    M.mem_kernel_iff.mp k.2, mul_one, mul_comm (τ.toHom (realToPosReal x)) (k : G),
    mul_inv_cancel_right]

/-- Multiplication in `PontryaginDual G` corresponds to addition in the real coordinate and
multiplication in the discrete dual factor under `dualRealSplit`. -/
theorem dualRealSplit_mul (M : ModulatedGroup G) (τ : M.Section)
    (χ₁ χ₂ : PontryaginDual G) :
    M.dualRealSplit τ (χ₁ * χ₂) =
      ((M.dualRealSplit τ χ₁).1 + (M.dualRealSplit τ χ₂).1,
        (M.dualRealSplit τ χ₁).2 * (M.dualRealSplit τ χ₂).2) := by
  apply Prod.ext
  · rw [M.dualRealSplit_apply_fst_eq, map_mul, Prod.fst_mul, toAdd_mul]
    rfl
  · rw [M.dualRealSplit_apply_snd_eq, map_mul, Prod.snd_mul]
    rfl

/-- `dualRealSplit` sends the trivial character `1` to `(0, 1)`. -/
@[simp]
theorem dualRealSplit_one (M : ModulatedGroup G) (τ : M.Section) :
    M.dualRealSplit τ 1 = (0, 1) := by
  apply Prod.ext
  · rw [M.dualRealSplit_apply_fst_eq, map_one]
    rfl
  · rw [M.dualRealSplit_apply_snd_eq, map_one]
    rfl

/-! ### Canonical One-Parameter Subgroup and Rigidity -/

/-- The canonical section-independent one-parameter subgroup
`Multiplicative ℝ →ₜ* PontryaginDual G`, sending `ξ` to
`g ↦ exp(2π i ξ log |g|_G)`. -/
def dualOneParam (M : ModulatedGroup G) : Multiplicative ℝ →ₜ* PontryaginDual G :=
  (PontryaginDual.map M.normHom).comp
    (ContinuousMonoidHom.toContinuousMonoidHom PontryaginDual.posRealEquiv.symm)

/-- Unfolding lemma for `ModulatedGroup.dualOneParam`. -/
theorem dualOneParam_def (M : ModulatedGroup G) :
    M.dualOneParam =
      (PontryaginDual.map M.normHom).comp
        (ContinuousMonoidHom.toContinuousMonoidHom PontryaginDual.posRealEquiv.symm) :=
  (rfl)

/-- Evaluation of `M.dualOneParam ξ` at `g : G`. -/
@[simp]
theorem dualOneParam_apply (M : ModulatedGroup G) (ξ : Multiplicative ℝ) (g : G) :
    M.dualOneParam ξ g =
      Circle.exp (2 * Real.pi * Multiplicative.toAdd ξ * Real.log (M.normReal g)) := by
  rw [M.dualOneParam_def]
  change PontryaginDual.posRealEquiv.symm ξ (M.normHom g) = _
  rw [PontryaginDual.posRealEquiv_symm_apply, PontryaginDual.posRealChar_apply, M.normReal_def]

/-- `M.dualOneParam` is injective. -/
theorem dualOneParam_injective (M : ModulatedGroup G) : Function.Injective M.dualOneParam := by
  intro ξ₁ ξ₂ h
  apply PontryaginDual.posRealEquiv.symm.injective
  refine PontryaginDual.ext fun t ↦ ?_
  obtain ⟨g, rfl⟩ := M.surjective_normHom t
  have hg := DFunLike.congr_fun h g
  simpa only [M.dualOneParam_apply, PontryaginDual.posRealEquiv_symm_apply,
    PontryaginDual.posRealChar_apply, M.normReal_def] using hg

/-- Under `M.dualRealSplit τ`, the canonical one-parameter subgroup maps `t` to `(t, 1)`. -/
@[simp]
theorem dualRealSplit_dualOneParam (M : ModulatedGroup G) (τ : M.Section) (t : ℝ) :
    M.dualRealSplit τ (M.dualOneParam (Multiplicative.ofAdd t)) = (t, 1) := by
  apply (M.dualRealSplit τ).symm.injective
  rw [Homeomorph.symm_apply_apply]
  refine PontryaginDual.ext fun g ↦ ?_
  rw [M.dualOneParam_apply, toAdd_ofAdd, M.dualRealSplit_symm_apply, PontryaginDual.one_apply,
    mul_one]

/-- Multiplying a character by `M.dualOneParam (Multiplicative.ofAdd t)` translates its real
coordinate by `t` and fixes its discrete coordinate. -/
@[simp]
theorem dualRealSplit_mul_dualOneParam (M : ModulatedGroup G) (τ : M.Section)
    (χ : PontryaginDual G) (t : ℝ) :
    M.dualRealSplit τ (χ * M.dualOneParam (Multiplicative.ofAdd t)) =
      ((M.dualRealSplit τ χ).1 + t, (M.dualRealSplit τ χ).2) := by
  rw [M.dualRealSplit_mul, M.dualRealSplit_dualOneParam, mul_one]

/-- Shifting the real coordinate of `(M.dualRealSplit τ).symm (ξ, ψ)` by `t` multiplies the
character by `M.dualOneParam (Multiplicative.ofAdd t)`. -/
theorem dualRealSplit_symm_add_left (M : ModulatedGroup G) (τ : M.Section)
    (ξ t : ℝ) (ψ : PontryaginDual M.kernel) :
    (M.dualRealSplit τ).symm (ξ + t, ψ) =
      (M.dualRealSplit τ).symm (ξ, ψ) * M.dualOneParam (Multiplicative.ofAdd t) := by
  apply (M.dualRealSplit τ).injective
  rw [Homeomorph.apply_symm_apply, M.dualRealSplit_mul_dualOneParam, Homeomorph.apply_symm_apply]

/-- The connected component of the trivial character `1` in `PontryaginDual G` equals the image
of the canonical one-parameter subgroup `M.dualOneParam`. -/
theorem connectedComponent_one_pontryaginDual (M : ModulatedGroup G) (τ : M.Section) :
    connectedComponent (1 : PontryaginDual G) = Set.range M.dualOneParam := by
  have hcomp : connectedComponent ((0 : ℝ), (1 : PontryaginDual M.kernel)) =
      (Set.univ : Set ℝ) ×ˢ ({1} : Set (PontryaginDual M.kernel)) := by
    rw [connectedComponent_prod, PreconnectedSpace.connectedComponent_eq_univ,
      connectedComponent_eq_singleton]
  have himg : (M.dualRealSplit τ) '' connectedComponent (1 : PontryaginDual G) =
      connectedComponent (M.dualRealSplit τ 1) := by
    refine Set.Subset.antisymm
      ((M.dualRealSplit τ).continuous.image_connectedComponent_subset 1) ?_
    intro p hp
    have hpre := (M.dualRealSplit τ).symm.continuous.image_connectedComponent_subset
      (M.dualRealSplit τ 1) (Set.mem_image_of_mem _ hp)
    rw [Homeomorph.symm_apply_apply] at hpre
    exact ⟨(M.dualRealSplit τ).symm p, hpre, Homeomorph.apply_symm_apply _ p⟩
  ext χ
  constructor
  · intro hχ
    have hmem : M.dualRealSplit τ χ ∈
        (Set.univ : Set ℝ) ×ˢ ({1} : Set (PontryaginDual M.kernel)) := by
      rw [← hcomp, ← M.dualRealSplit_one τ, ← himg]
      exact Set.mem_image_of_mem _ hχ
    rcases hmem with ⟨_, h2⟩
    rw [Set.mem_singleton_iff] at h2
    refine ⟨Multiplicative.ofAdd (M.dualRealSplit τ χ).1, ?_⟩
    apply (M.dualRealSplit τ).injective
    rw [M.dualRealSplit_dualOneParam]
    exact Prod.ext rfl h2.symm
  · rintro ⟨ξ, rfl⟩
    have hmem : M.dualRealSplit τ (M.dualOneParam ξ) ∈
        connectedComponent (M.dualRealSplit τ 1) := by
      rw [M.dualRealSplit_one, hcomp]
      have hξ : M.dualOneParam ξ = M.dualOneParam (Multiplicative.ofAdd (Multiplicative.toAdd ξ)) :=
        rfl
      rw [hξ, M.dualRealSplit_dualOneParam]
      exact ⟨Set.mem_univ _, Set.mem_singleton _⟩
    rw [← himg] at hmem
    rcases hmem with ⟨χ', hχ', heq⟩
    exact (M.dualRealSplit τ).injective heq ▸ hχ'

/-- Every continuous homomorphism `Multiplicative ℝ →ₜ* PontryaginDual G` is a unique real
rescaling of `M.dualOneParam`. -/
theorem existsUnique_continuousMonoidHom_from_multiplicativeReal
    (M : ModulatedGroup G) (τ : M.Section) (γ : Multiplicative ℝ →ₜ* PontryaginDual G) :
    ∃! c : ℝ, ∀ t : ℝ,
      γ (Multiplicative.ofAdd t) = M.dualOneParam (Multiplicative.ofAdd (c * t)) := by
  let splitγ : Multiplicative ℝ →ₜ* Multiplicative ℝ × PontryaginDual M.kernel :=
    (ContinuousMonoidHom.toContinuousMonoidHom (M.dualSplit τ)).comp γ
  let γ₁ : Multiplicative ℝ →ₜ* Multiplicative ℝ :=
    (ContinuousMonoidHom.fst (Multiplicative ℝ) (PontryaginDual M.kernel)).comp splitγ
  let γ₂ : Multiplicative ℝ →ₜ* PontryaginDual M.kernel :=
    (ContinuousMonoidHom.snd (Multiplicative ℝ) (PontryaginDual M.kernel)).comp splitγ
  have hconn : ConnectedSpace (Multiplicative ℝ) :=
    Homeomorph.ofAdd.surjective.connectedSpace Homeomorph.ofAdd.continuous
  have hγ₂ : γ₂ = 1 := ContinuousMonoidHom.eq_one_of_connected_discrete γ₂
  obtain ⟨c, hc, huniq⟩ := ContinuousMonoidHom.existsUnique_multiplicativeReal_eq_smul γ₁
  refine ⟨c, fun t ↦ ?_, fun c' hc' ↦ huniq c' fun t ↦ ?_⟩
  · apply (M.dualRealSplit τ).injective
    rw [M.dualRealSplit_dualOneParam]
    apply Prod.ext
    · rw [M.dualRealSplit_apply_fst_eq]
      exact hc t
    · rw [M.dualRealSplit_apply_snd_eq]
      exact DFunLike.congr_fun hγ₂ (Multiplicative.ofAdd t)
  · have ht := congrArg (fun χ ↦ (M.dualRealSplit τ χ).1) (hc' t)
    change Multiplicative.toAdd (M.dualSplit τ (γ (Multiplicative.ofAdd t))).1 = c' * t
    simpa only [M.dualRealSplit_dualOneParam, M.dualRealSplit_apply_fst_eq] using ht

/-- Every continuous homomorphism `ℝ≥0ˣ →ₜ* PontryaginDual G` factors uniquely through `log` and
`M.dualOneParam`. -/
theorem existsUnique_continuousMonoidHom_from_posReal
    (M : ModulatedGroup G) (τ : M.Section) (γ : ℝ≥0ˣ →ₜ* PontryaginDual G) :
    ∃! c : ℝ, ∀ t : ℝ≥0ˣ,
      γ t = M.dualOneParam (Multiplicative.ofAdd (c * Real.log ((t : ℝ≥0) : ℝ))) := by
  let γ' : Multiplicative ℝ →ₜ* PontryaginDual G :=
    γ.comp (ContinuousMonoidHom.toContinuousMonoidHom posRealExpEquiv)
  obtain ⟨c, hc, huniq⟩ :=
    M.existsUnique_continuousMonoidHom_from_multiplicativeReal τ γ'
  refine ⟨c, fun t ↦ ?_, fun c' hc' ↦ huniq c' fun s ↦ ?_⟩
  · have ht : γ (posRealExpEquiv (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ)))) =
        M.dualOneParam (Multiplicative.ofAdd (c * Real.log ((t : ℝ≥0) : ℝ))) :=
      hc (Real.log ((t : ℝ≥0) : ℝ))
    have hlog : posRealExpEquiv (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))) = t := by
      rw [← posRealExpEquiv_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    rwa [hlog] at ht
  · have hs := hc' (posRealExpEquiv (Multiplicative.ofAdd s))
    change γ (posRealExpEquiv (Multiplicative.ofAdd s)) =
      M.dualOneParam (Multiplicative.ofAdd (c' * s))
    simpa only [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp] using hs

/-- The image of every continuous homomorphism `ℝ≥0ˣ →ₜ* PontryaginDual G` is contained in the
identity connected component of `PontryaginDual G`. -/
theorem range_continuousMonoidHom_posReal_subset_connectedComponent
    (M : ModulatedGroup G) (τ : M.Section) (γ : ℝ≥0ˣ →ₜ* PontryaginDual G) :
    Set.range γ ⊆ connectedComponent (1 : PontryaginDual G) := by
  rw [M.connectedComponent_one_pontryaginDual τ]
  obtain ⟨c, hc, _⟩ := M.existsUnique_continuousMonoidHom_from_posReal τ γ
  rintro _ ⟨t, rfl⟩
  exact ⟨Multiplicative.ofAdd (c * Real.log ((t : ℝ≥0) : ℝ)), (hc t).symm⟩

/-! ### Canonical Directional Derivative and Polynomial Algebra Generators -/

/-- The canonical translation-invariant directional derivative along `M.dualOneParam` on
`PontryaginDual G`. -/
def dualDeriv (M : ModulatedGroup G) (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) : ℂ :=
  deriv (fun t : ℝ ↦ F (χ * M.dualOneParam (Multiplicative.ofAdd t))) 0

/-- Unfolding lemma for `ModulatedGroup.dualDeriv`. -/
theorem dualDeriv_def (M : ModulatedGroup G) (F : PontryaginDual G → ℂ) (χ : PontryaginDual G) :
    M.dualDeriv F χ = deriv (fun t : ℝ ↦ F (χ * M.dualOneParam (Multiplicative.ofAdd t))) 0 :=
  (rfl)

/-- In splitting coordinates `(ξ, ψ)`, `M.dualDeriv` coincides with the ordinary derivative in the
real coordinate `ξ`. -/
theorem dualDeriv_comp_dualRealSplit_symm (M : ModulatedGroup G) (τ : M.Section)
    (F : PontryaginDual G → ℂ) (ξ : ℝ) (ψ : PontryaginDual M.kernel) :
    M.dualDeriv F ((M.dualRealSplit τ).symm (ξ, ψ)) =
      deriv (fun x : ℝ ↦ F ((M.dualRealSplit τ).symm (x, ψ))) ξ := by
  rw [M.dualDeriv_def]
  have hfun : (fun t : ℝ ↦
      F ((M.dualRealSplit τ).symm (ξ, ψ) * M.dualOneParam (Multiplicative.ofAdd t))) =
      fun t : ℝ ↦ F ((M.dualRealSplit τ).symm (t + ξ, ψ)) := by
    ext t
    rw [← M.dualRealSplit_symm_add_left τ ξ t ψ, add_comm]
  rw [hfun, deriv_comp_add_const (fun x : ℝ ↦ F ((M.dualRealSplit τ).symm (x, ψ))) ξ 0, zero_add]

end DualSplitting

section OneParamDeriv

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The directional derivative of `F : PontryaginDual G → ℂ` along a continuous one-parameter
subgroup `γ : ℝ≥0ˣ →ₜ* PontryaginDual G`. -/
def dualOneParamDeriv (γ : ℝ≥0ˣ →ₜ* PontryaginDual G) (F : PontryaginDual G → ℂ)
    (χ : PontryaginDual G) : ℂ :=
  deriv (fun t : ℝ ↦ F (χ * γ (realToPosReal t))) 0

/-- Unfolding lemma for `ModulatedGroup.dualOneParamDeriv`. -/
theorem dualOneParamDeriv_def (γ : ℝ≥0ˣ →ₜ* PontryaginDual G) (F : PontryaginDual G → ℂ)
    (χ : PontryaginDual G) :
    dualOneParamDeriv γ F χ = deriv (fun t : ℝ ↦ F (χ * γ (realToPosReal t))) 0 :=
  (rfl)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- Every directional derivative along a continuous one-parameter subgroup
`γ : ℝ≥0ˣ →ₜ* PontryaginDual G` is a unique real scalar multiple of the canonical derivative
`M.dualDeriv`. -/
theorem dualOneParamDeriv_eq_smul_dualDeriv (M : ModulatedGroup G) (τ : M.Section)
    (γ : ℝ≥0ˣ →ₜ* PontryaginDual G) (F : PontryaginDual G → ℂ) (χ : PontryaginDual G)
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (χ * M.dualOneParam (Multiplicative.ofAdd t))) 0) :
    ∃! c : ℝ,
      (∀ t : ℝ≥0ˣ, γ t = M.dualOneParam (Multiplicative.ofAdd (c * Real.log ((t : ℝ≥0) : ℝ)))) ∧
        dualOneParamDeriv γ F χ = (c : ℂ) * M.dualDeriv F χ := by
  obtain ⟨c, hc, huniq⟩ := M.existsUnique_continuousMonoidHom_from_posReal τ γ
  refine ⟨c, ⟨hc, ?_⟩, fun c' hc' ↦ huniq c' hc'.1⟩
  let g : ℝ → ℂ := fun s ↦ F (χ * M.dualOneParam (Multiplicative.ofAdd s))
  have hcomp : (fun t : ℝ ↦ F (χ * γ (realToPosReal t))) = fun t : ℝ ↦ g (c * t) := by
    ext t
    simp only [g, hc (realToPosReal t), coe_realToPosReal_apply, Real.log_exp]
  rw [dualOneParamDeriv_def, hcomp, M.dualDeriv_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have hgd : HasDerivAt g (deriv g 0) (c * 0) := by
    simpa only [mul_zero] using hF.hasDerivAt
  have hchain : HasDerivAt (fun t : ℝ ↦ g (c * t)) (c • deriv g 0) 0 :=
    hgd.scomp 0 hlin
  simpa only [Complex.real_smul] using hchain.deriv

end OneParamDeriv

/-- A single polynomial `p : ℂ[X]` generates `ℂ[X]` as a `ℂ`-algebra if and only if `p` is a
nonconstant linear polynomial `c X + b` with `c ≠ 0`. -/
theorem adjoin_singleton_eq_top_iff_linear (p : Polynomial ℂ) :
    Algebra.adjoin ℂ ({p} : Set (Polynomial ℂ)) = ⊤ ↔
      ∃ c b : ℂ, c ≠ 0 ∧ p = Polynomial.C c * Polynomial.X + Polynomial.C b := by
  constructor
  · intro htop
    have hX : Polynomial.X ∈ Algebra.adjoin ℂ ({p} : Set (Polynomial ℂ)) := by
      rw [htop]
      exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hX
    obtain ⟨q, hq⟩ := hX
    have hcomp : q.comp p = Polynomial.X := by
      change Polynomial.aeval p q = Polynomial.X
      exact hq
    have hdeg : q.natDegree * p.natDegree = 1 := by
      rw [← Polynomial.natDegree_comp, hcomp, Polynomial.natDegree_X]
    have hpdeg : p.natDegree = 1 := (mul_eq_one.mp hdeg).2
    obtain ⟨c, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hpdeg.le
    refine ⟨c, b, ?_, rfl⟩
    intro hc
    rw [hc, map_zero, zero_mul, zero_add, Polynomial.natDegree_C] at hpdeg
    exact Nat.zero_ne_one hpdeg
  · rintro ⟨c, b, hc, rfl⟩
    rw [eq_top_iff]
    intro f _
    have hp_mem : Polynomial.C c * Polynomial.X + Polynomial.C b ∈
        Algebra.adjoin ℂ
          ({Polynomial.C c * Polynomial.X + Polynomial.C b} : Set (Polynomial ℂ)) :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    have hX_mem : Polynomial.X ∈
        Algebra.adjoin ℂ
          ({Polynomial.C c * Polynomial.X + Polynomial.C b} : Set (Polynomial ℂ)) := by
      have hb_mem : Polynomial.C b ∈
          Algebra.adjoin ℂ
            ({Polynomial.C c * Polynomial.X + Polynomial.C b} : Set (Polynomial ℂ)) :=
        Subalgebra.algebraMap_mem _ b
      have hsub : Polynomial.C c * Polynomial.X ∈
          Algebra.adjoin ℂ
            ({Polynomial.C c * Polynomial.X + Polynomial.C b} : Set (Polynomial ℂ)) := by
        have h := Subalgebra.sub_mem _ hp_mem hb_mem
        rwa [add_sub_cancel_right] at h
      have hmul : Polynomial.C c⁻¹ * (Polynomial.C c * Polynomial.X) ∈
          Algebra.adjoin ℂ
            ({Polynomial.C c * Polynomial.X + Polynomial.C b} : Set (Polynomial ℂ)) :=
        Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c⁻¹) hsub
      have hsimp : Polynomial.C c⁻¹ * (Polynomial.C c * Polynomial.X) = Polynomial.X := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rwa [hsimp] at hmul
    have hX_sub : Algebra.adjoin ℂ ({Polynomial.X} : Set (Polynomial ℂ)) ≤
        Algebra.adjoin ℂ
          ({Polynomial.C c * Polynomial.X + Polynomial.C b} : Set (Polynomial ℂ)) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX_mem)
    refine hX_sub ?_
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨f, ?_⟩
    change f.comp Polynomial.X = f
    exact Polynomial.comp_X

/-! ### Canonical Section-Independent Plancherel Measure -/

section PlancherelMeasureDef

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G]

/-- The product Plancherel measure `volume × (M.fiberHaarMass μ)⁻¹ • Measure.count` on
`ℝ × PontryaginDual M.kernel`. -/
def dualProductMeasure (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] (μ : Measure G) :
    Measure (ℝ × PontryaginDual M.kernel) :=
  volume.prod ((M.fiberHaarMass μ)⁻¹ • Measure.count)

/-- Unfolding lemma for `ModulatedGroup.dualProductMeasure`. -/
theorem dualProductMeasure_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] (μ : Measure G) :
    M.dualProductMeasure μ = volume.prod ((M.fiberHaarMass μ)⁻¹ • Measure.count) :=
  (rfl)

/-- The canonical Plancherel measure on `PontryaginDual G` associated to a Haar measure `μ` on `G`,
constructed by pushing `M.dualProductMeasure μ` forward along `(M.dualRealSplit τ).symm`. -/
def plancherelMeasure (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual G)] [MeasurableSpace (PontryaginDual M.kernel)]
    (μ : Measure G) (τ : M.Section) :
    Measure (PontryaginDual G) :=
  (M.dualProductMeasure μ).map (M.dualRealSplit τ).symm

/-- Unfolding lemma for `ModulatedGroup.plancherelMeasure`. -/
theorem plancherelMeasure_def (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual G)] [MeasurableSpace (PontryaginDual M.kernel)]
    (μ : Measure G) (τ : M.Section) :
    M.plancherelMeasure μ τ = (M.dualProductMeasure μ).map (M.dualRealSplit τ).symm :=
  (rfl)

/-- `(M.dualRealSplit τ).symm` is measure-preserving from `M.dualProductMeasure μ` to
`M.plancherelMeasure μ τ`. -/
theorem measurePreserving_dualRealSplit_symm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) (τ : M.Section) :
    MeasurePreserving (M.dualRealSplit τ).symm
      (M.dualProductMeasure μ) (M.plancherelMeasure μ τ) :=
  ⟨(M.dualRealSplit τ).symm.continuous.measurable, (M.plancherelMeasure_def μ τ).symm⟩

/-- `M.dualRealSplit τ` is measure-preserving from `M.plancherelMeasure μ τ` to
`M.dualProductMeasure μ`. -/
theorem measurePreserving_dualRealSplit (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) (τ : M.Section) :
    MeasurePreserving (M.dualRealSplit τ)
      (M.plancherelMeasure μ τ) (M.dualProductMeasure μ) := by
  have h := (M.measurePreserving_dualRealSplit_symm μ τ).symm
    (M.dualRealSplit τ).symm.toMeasurableEquiv
  simpa only [Homeomorph.toMeasurableEquiv_symm_coe, Homeomorph.symm_symm] using h

end PlancherelMeasureDef

section PlancherelMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [SecondCountableTopology G]

private theorem sigmaFinite_smul_count (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] :
    SigmaFinite ((M.fiberHaarMass μ)⁻¹ • (Measure.count : Measure (PontryaginDual M.kernel))) := by
  have : SecondCountableTopology M.kernel :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : Countable (PontryaginDual M.kernel) :=
    PontryaginDual.countable_of_secondCountable
  have : SigmaFinite (Measure.count : Measure (PontryaginDual M.kernel)) := inferInstance
  have hc : (M.fiberHaarMass μ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (M.fiberHaarMass_ne_zero μ)
  have hcoe : (((M.fiberHaarMass μ)⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = (M.fiberHaarMass μ)⁻¹ :=
    ENNReal.coe_toNNReal hc
  have hsmul : (M.fiberHaarMass μ)⁻¹ • (Measure.count : Measure (PontryaginDual M.kernel)) =
      (M.fiberHaarMass μ)⁻¹.toNNReal • (Measure.count : Measure (PontryaginDual M.kernel)) := by
    ext s _
    rw [smul_apply, smul_apply, Measure.nnreal_smul_coe_apply, hcoe, smul_eq_mul]
  rw [hsmul]
  infer_instance

/-- The product Plancherel measure on `ℝ × PontryaginDual M.kernel` is `σ`-finite. -/
theorem sigmaFinite_dualProductMeasure (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] :
    SigmaFinite (M.dualProductMeasure μ) := by
  have : SigmaFinite ((M.fiberHaarMass μ)⁻¹ •
      (Measure.count : Measure (PontryaginDual M.kernel))) :=
    M.sigmaFinite_smul_count μ
  rw [M.dualProductMeasure_def]
  infer_instance

variable [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- The Plancherel measure on `PontryaginDual G` is `σ`-finite. -/
theorem sigmaFinite_plancherelMeasure (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) :
    SigmaFinite (M.plancherelMeasure μ τ) := by
  have : SigmaFinite (M.dualProductMeasure μ) := M.sigmaFinite_dualProductMeasure μ
  rw [M.plancherelMeasure_def]
  exact (M.dualRealSplit τ).symm.toMeasurableEquiv.sigmaFinite_map

/-- Two continuous sections `τ₁, τ₂` induce the same Plancherel measure on `PontryaginDual G`:
the change-of-coordinates homeomorphism on `ℝ × PontryaginDual M.kernel` is a shear
`(ξ, ψ) ↦ (ξ + c(ψ), ψ)` preserving `volume × ((M.fiberHaarMass μ)⁻¹ • Measure.count)`. -/
theorem plancherelMeasure_eq_of_section (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ₁ τ₂ : M.Section) :
    M.plancherelMeasure μ τ₁ = M.plancherelMeasure μ τ₂ := by
  have hsf_count : SigmaFinite ((M.fiberHaarMass μ)⁻¹ •
      (Measure.count : Measure (PontryaginDual M.kernel))) :=
    M.sigmaFinite_smul_count μ
  let Φ : ℝ × PontryaginDual M.kernel → ℝ × PontryaginDual M.kernel :=
    (M.dualRealSplit τ₂) ∘ (M.dualRealSplit τ₁).symm
  let c : PontryaginDual M.kernel → ℝ := fun ψ ↦ (Φ (0, ψ)).1
  have hΦ_eq : ∀ p : ℝ × PontryaginDual M.kernel, Φ p = (c p.2 + p.1, p.2) := by
    rintro ⟨ξ, ψ⟩
    have hsplit : (M.dualRealSplit τ₁).symm (ξ, ψ) =
        (M.dualRealSplit τ₁).symm (0, ψ) * M.dualOneParam (Multiplicative.ofAdd ξ) := by
      simpa only [zero_add] using M.dualRealSplit_symm_add_left τ₁ 0 ξ ψ
    have h1 : (Φ (ξ, ψ)).1 = c ψ + ξ := by
      change (M.dualRealSplit τ₂ ((M.dualRealSplit τ₁).symm (ξ, ψ))).1 = _
      rw [hsplit, M.dualRealSplit_mul_dualOneParam]
      rfl
    have h2 : (Φ (ξ, ψ)).2 = ψ := by
      change (M.dualRealSplit τ₂ ((M.dualRealSplit τ₁).symm (ξ, ψ))).2 = ψ
      refine PontryaginDual.ext fun k ↦ ?_
      have hψk : (M.dualRealSplit τ₂ ((M.dualRealSplit τ₁).symm (ξ, ψ))).2 k =
          (M.dualRealSplit τ₁).symm (ξ, ψ) (k : G) := by
        rw [M.dualRealSplit_apply_snd_eq, M.dualSplit_def, PontryaginDual.prodEquiv_apply_snd,
          PontryaginDual.congr_apply, M.prodSplit_symm_apply, map_one, one_mul]
      have hk_eq : (M.prodSplit τ₁ (k : G)).2 = k := by
        apply Subtype.ext
        rw [M.coe_prodSplit_apply_snd, M.mem_kernel_iff.mp k.2, map_one, inv_one, mul_one]
      rw [hψk, M.dualRealSplit_symm_apply, M.mem_kernel_iff_normReal.mp k.2, Real.log_one,
        mul_zero, Circle.exp_zero, one_mul, hk_eq]
    exact Prod.ext h1 h2
  have hΦ_mp : MeasurePreserving Φ (M.dualProductMeasure μ) (M.dualProductMeasure μ) := by
    let ν : Measure (PontryaginDual M.kernel) := (M.fiberHaarMass μ)⁻¹ • Measure.count
    have hskew : MeasurePreserving (fun q : PontryaginDual M.kernel × ℝ ↦ (q.1, c q.1 + q.2))
        (ν.prod volume) (ν.prod volume) := by
      have hmeas_g : Measurable (Function.uncurry fun ψ : PontryaginDual M.kernel ↦
          fun x : ℝ ↦ c ψ + x) := by
        have hc_meas : Measurable c :=
          continuous_of_discreteTopology.measurable
        exact (hc_meas.comp measurable_fst).add measurable_snd
      exact (MeasurePreserving.id ν).skew_product hmeas_g
        (Filter.Eventually.of_forall fun ψ ↦ MeasureTheory.map_add_left_eq_self volume (c ψ))
    have hΦ_comp : Φ = Prod.swap ∘ (fun q : PontryaginDual M.kernel × ℝ ↦ (q.1, c q.1 + q.2)) ∘
        Prod.swap := by
      ext ⟨ξ, ψ⟩
      · simp [hΦ_eq]
      · simp [hΦ_eq]
    rw [M.dualProductMeasure_def, hΦ_comp]
    exact (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap
  have hsymm_eq : (M.dualRealSplit τ₁).symm = (M.dualRealSplit τ₂).symm ∘ Φ := by
    ext p
    simp [Φ]
  rw [M.plancherelMeasure_def, M.plancherelMeasure_def, hsymm_eq,
    ← Measure.map_map (M.dualRealSplit τ₂).symm.continuous.measurable hΦ_mp.measurable,
    hΦ_mp.map_eq]

/-- The Plancherel measure `M.plancherelMeasure μ τ` is a Haar measure on `PontryaginDual G`. -/
instance isHaarMeasure_plancherelMeasure (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) :
    (M.plancherelMeasure μ τ).IsHaarMeasure := by
  have hcount_inv : (Measure.count : Measure (PontryaginDual M.kernel)).IsMulLeftInvariant := by
    constructor
    intro ψ
    ext s hs
    rw [Measure.map_apply (measurable_const_mul ψ) hs,
      Measure.count_apply ((measurable_const_mul ψ) hs), Measure.count_apply hs]
    exact congrArg ENat.toENNReal (Set.encard_preimage_of_bijective (Equiv.mulLeft ψ).bijective s)
  have hcount_compact :
      IsFiniteMeasureOnCompacts (Measure.count : Measure (PontryaginDual M.kernel)) := by
    constructor
    intro K hK
    have hfin : K.Finite := hK.finite_of_discrete
    rw [Measure.count_apply_finite K hfin]
    exact ENNReal.natCast_lt_top _
  have hcount_open :
      Measure.IsOpenPosMeasure (Measure.count : Measure (PontryaginDual M.kernel)) := by
    constructor
    intro U _ hUne
    obtain ⟨ψ, hψ⟩ := hUne
    have hpos : (0 : ℝ≥0∞) < Measure.count ({ψ} : Set (PontryaginDual M.kernel)) := by
      simp
    exact (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hψ))).ne'
  have hcount_haar : (Measure.count : Measure (PontryaginDual M.kernel)).IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hcount_compact
      toIsMulLeftInvariant := hcount_inv
      toIsOpenPosMeasure := hcount_open }
  let ν : Measure (PontryaginDual M.kernel) := (M.fiberHaarMass μ)⁻¹ • Measure.count
  have hnu_haar : ν.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr (M.fiberHaarMass_ne_top μ))
      (ENNReal.inv_ne_top.mpr (M.fiberHaarMass_ne_zero μ))
  have hsf_nu : SigmaFinite ν := M.sigmaFinite_smul_count μ
  have hprod_compact : IsFiniteMeasureOnCompacts (M.dualProductMeasure μ) := by
    rw [M.dualProductMeasure_def]
    infer_instance
  have hprod_open : (M.dualProductMeasure μ).IsOpenPosMeasure := by
    rw [M.dualProductMeasure_def]
    infer_instance
  have hinv_left : (M.plancherelMeasure μ τ).IsMulLeftInvariant := by
    constructor
    intro χ
    have hcomp : (χ * ·) ∘ (M.dualRealSplit τ).symm =
        (M.dualRealSplit τ).symm ∘
          Prod.map ((M.dualRealSplit τ χ).1 + ·) ((M.dualRealSplit τ χ).2 * ·) := by
      funext p
      apply (M.dualRealSplit τ).injective
      rw [Function.comp_apply, Function.comp_apply, M.dualRealSplit_mul,
        Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      rfl
    have hmap_prod : MeasurePreserving
        (Prod.map ((M.dualRealSplit τ χ).1 + ·) ((M.dualRealSplit τ χ).2 * ·))
        (M.dualProductMeasure μ) (M.dualProductMeasure μ) := by
      rw [M.dualProductMeasure_def]
      exact (MeasureTheory.measurePreserving_add_left volume (M.dualRealSplit τ χ).1).prod
        (MeasureTheory.measurePreserving_mul_left ν (M.dualRealSplit τ χ).2)
    rw [M.plancherelMeasure_def, Measure.map_map (measurable_const_mul χ)
      (M.dualRealSplit τ).symm.continuous.measurable, hcomp,
      ← Measure.map_map (M.dualRealSplit τ).symm.continuous.measurable hmap_prod.measurable,
      hmap_prod.map_eq]
  have hcompact : IsFiniteMeasureOnCompacts (M.plancherelMeasure μ τ) := by
    constructor
    intro K hK
    rw [M.plancherelMeasure_def, Measure.map_apply (M.dualRealSplit τ).symm.continuous.measurable
      hK.isClosed.measurableSet]
    exact ((M.dualRealSplit τ).symm.isCompact_preimage.mpr hK).measure_lt_top
  have hopen : (M.plancherelMeasure μ τ).IsOpenPosMeasure := by
    rw [M.plancherelMeasure_def]
    exact (M.dualRealSplit τ).symm.continuous.isOpenPosMeasure_map
      (M.dualRealSplit τ).symm.surjective
  exact
    { toIsFiniteMeasureOnCompacts := hcompact
      toIsMulLeftInvariant := hinv_left
      toIsOpenPosMeasure := hopen }

end PlancherelMeasure

end MeasureTheory.ModulatedGroup
