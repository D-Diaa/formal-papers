/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.DirectSum.LinearPart
public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Phase

import PaperLib.LinearAlgebra.Grassmannian.TotallyRealExtension

/-!
# Antilinear Transport, Totally Real Reflections, and Intrinsic Conjugation

This module develops antilinear transport of totally real submodules, `J`-anti-commuting linear
involutions and their `±1`-eigenspaces, canonical algebraic `J`-reflections across maximal totally
real submodules over arbitrary rings and their exact bijection away from characteristic `2`, and
the intrinsic conjugate-linear involution associated to a maximal totally real subspace of a
complex vector space (with antilinear Maslov phase conjugation).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IsAntiCommutingInvolution`: predicate `τ ∘ₗ τ = id ∧ τ ∘ₗ J = -(J ∘ₗ τ)` for
  `J`-anti-commuting linear involutions.
* `PaperLib.negEigenspace`: the `-1`-eigenspace `ker (τ + id)` of an `R`-linear endomorphism `τ`
  (pairing with `LinearMap.fixedSubmodule τ` for the `+1`-eigenspace).
* `PaperLib.IsMaximalTotallyReal.reflection`, `PaperLib.IsMaximalTotallyReal.reflectionEquiv`:
  canonical algebraic `J`-reflection `2 P_L - id` across a maximal totally real submodule `L` over
  an arbitrary ring `R`.
* `PaperLib.maximalTotallyRealEquivReflection`: bijection between maximal totally real submodules
  and `J`-anti-commuting linear involutions when `[Ring R] [Invertible (2 : R)]`.
* `PaperLib.IsMaximalTotallyReal.conjugation`, `PaperLib.IsMaximalTotallyReal.conjugationEquiv`:
  intrinsic presentation-free conjugate-linear involution `σ_L` attached to a maximal totally real
  subspace `L` of a complex vector space.
* `PaperLib.maximalTotallyRealEquivConjugation`: bijection between maximal totally real
  `ℝ`-subspaces of a complex vector space and conjugate-linear involutions.

## Main results

* `PaperLib.IsTotallyReal.map_of_antilinear`, `PaperLib.IsMaximalTotallyReal.map_of_antilinear`,
  `PaperLib.LinearEquiv.isMaximalTotallyReal_map_iff_of_antilinear`: antilinear transport.
* `PaperLib.IsMaximalTotallyReal.isAntiCommutingInvolution_reflection`,
  `PaperLib.IsMaximalTotallyReal.eq_reflection_of_antiComm_of_mem`,
  `PaperLib.IsMaximalTotallyReal.fixedSubmodule_reflection`,
  `PaperLib.IsMaximalTotallyReal.negEigenspace_reflection`,
  `PaperLib.IsAntiCommutingInvolution.isCompl_fixedSubmodule_negEigenspace`,
  `PaperLib.IsAntiCommutingInvolution.isMaximalTotallyReal_fixedSubmodule`: algebraic `J`-reflection
  properties and eigenspace bijection away from characteristic `2`, together with `ℤ × ℤ` and
  `ZMod 2 × ZMod 2` sharpness witnesses.
* `PaperLib.isTotallyReal_realPoints`, `PaperLib.isMaximalTotallyReal_realPoints`,
  `PaperLib.IsMaximalTotallyReal.realPoints_conjugation`,
  `PaperLib.IsMaximalTotallyReal.conjugation_unique`,
  `PaperLib.IsMaximalTotallyReal.map_semilinearEquiv`,
  `PaperLib.IsMaximalTotallyReal.conjugation_map_semilinearEquiv`,
  `PaperLib.IsMaximalTotallyReal.maslovPhase_map_semilinearEquiv`: intrinsic complex conjugation,
  bijection with conjugate-linear involutions, and antilinear Maslov phase conjugation.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511779.001.0001`.
* M. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, 2006,
  `doi:10.1007/3-7643-7575-2`.

## Tags

totally real subspace, reflection, anti-commuting involution, complex conjugation, Maslov phase
-/

public section

open scoped ComplexConjugate

namespace PaperLib

open TauCeti

/-! ### 1. Antilinear Transport -/

section AntilinearTransport

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- An injective `R`-linear map `f : E →ₗ[R] F` satisfying `f ∘ₗ J = -(K ∘ₗ f)` maps any
`J`-totally real submodule `L` to a `K`-totally real submodule `L.map f`. -/
theorem IsTotallyReal.map_of_antilinear {J : E →ₗ[R] E} {K : F →ₗ[R] F}
    {L : _root_.Submodule R E} (hL : IsTotallyReal J L) {f : E →ₗ[R] F}
    (hf : Function.Injective f) (hfJ : f ∘ₗ J = -(K ∘ₗ f)) :
    IsTotallyReal K (L.map f) := by
  have hmap : (L.map f).map K = (L.map J).map f := by
    rw [← _root_.Submodule.map_comp, neg_eq_iff_eq_neg.mp hfJ.symm, _root_.Submodule.map_neg,
      _root_.Submodule.map_comp]
  rw [isTotallyReal_iff, hmap]
  exact _root_.Submodule.disjoint_map hf hL.disjoint

/-- An `R`-linear equivalence `e : E ≃ₗ[R] F` satisfying `K ∘ₗ e = -(e ∘ₗ J)` maps any
`J`-maximal totally real submodule `L` to a `K`-maximal totally real submodule `L.map e`. -/
theorem IsMaximalTotallyReal.map_of_antilinear {J : E →ₗ[R] E} {K : F →ₗ[R] F}
    {L : _root_.Submodule R E} (hL : IsMaximalTotallyReal J L) (e : E ≃ₗ[R] F)
    (he : K ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ J)) :
    IsMaximalTotallyReal K (L.map e.toLinearMap) := by
  rw [isMaximalTotallyReal_iff, ← _root_.Submodule.map_comp, he, _root_.Submodule.map_neg,
    _root_.Submodule.map_comp]
  exact _root_.Submodule.isCompl_map e hL.isCompl

/-- A `(J, K)`-antilinear `R`-linear equivalence `e : E ≃ₗ[R] F` (`K ∘ₗ e = -(e ∘ₗ J)`) preserves
and reflects maximal total reality: `L.map e` is `K`-maximal totally real iff `L` is `J`-maximal
totally real. -/
theorem LinearEquiv.isMaximalTotallyReal_map_iff_of_antilinear
    {J : E →ₗ[R] E} {K : F →ₗ[R] F} {L : _root_.Submodule R E} (e : E ≃ₗ[R] F)
    (he : K ∘ₗ e.toLinearMap = -(e.toLinearMap ∘ₗ J)) :
    IsMaximalTotallyReal K (L.map e.toLinearMap) ↔ IsMaximalTotallyReal J L := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMaximalTotallyReal.map_of_antilinear h e he⟩
  have hsymm : J ∘ₗ e.symm.toLinearMap = -(e.symm.toLinearMap ∘ₗ K) := by
    apply _root_.LinearMap.ext; intro y; apply e.injective
    have hy := _root_.LinearMap.congr_fun he (e.symm y)
    simp only [_root_.LinearMap.comp_apply, _root_.LinearEquiv.coe_coe,
      _root_.LinearEquiv.apply_symm_apply, _root_.LinearMap.neg_apply, map_neg] at hy ⊢
    exact (neg_eq_iff_eq_neg.mpr hy).symm
  simpa only [← _root_.Submodule.map_comp, _root_.LinearEquiv.symm_comp,
    _root_.Submodule.map_id] using IsMaximalTotallyReal.map_of_antilinear h e.symm hsymm

end AntilinearTransport

/-! ### 2. `J`-Anti-Commuting Involutions and Canonical Algebraic `J`-Reflections -/

section ReflectionRing

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- An `R`-linear endomorphism `τ : E →ₗ[R] E` is a `J`-anti-commuting involution if
`τ ∘ₗ τ = LinearMap.id` and `τ ∘ₗ J = -(J ∘ₗ τ)`. -/
def IsAntiCommutingInvolution (J τ : E →ₗ[R] E) : Prop :=
  τ ∘ₗ τ = _root_.LinearMap.id ∧ τ ∘ₗ J = -(J ∘ₗ τ)

/-- Definitional expansion of `PaperLib.IsAntiCommutingInvolution`. -/
theorem isAntiCommutingInvolution_def (J τ : E →ₗ[R] E) :
    IsAntiCommutingInvolution J τ =
      (τ ∘ₗ τ = _root_.LinearMap.id ∧ τ ∘ₗ J = -(J ∘ₗ τ)) := by
  rfl

/-- Logical characterization of `PaperLib.IsAntiCommutingInvolution`. -/
@[simp, grind =] theorem isAntiCommutingInvolution_iff {J τ : E →ₗ[R] E} :
    IsAntiCommutingInvolution J τ ↔
      τ ∘ₗ τ = _root_.LinearMap.id ∧ τ ∘ₗ J = -(J ∘ₗ τ) := Iff.rfl

namespace IsAntiCommutingInvolution

variable {J τ : E →ₗ[R] E}

/-- A `J`-anti-commuting involution squares to the identity linear map. -/
theorem comp_self (hτ : IsAntiCommutingInvolution J τ) : τ ∘ₗ τ = _root_.LinearMap.id := hτ.1

/-- Applying a `J`-anti-commuting involution twice returns the input vector. -/
theorem apply_apply (hτ : IsAntiCommutingInvolution J τ) (v : E) : τ (τ v) = v :=
  _root_.LinearMap.congr_fun hτ.1 v

/-- A `J`-anti-commuting involution is involutive as a function. -/
theorem involutive (hτ : IsAntiCommutingInvolution J τ) : Function.Involutive τ := hτ.apply_apply

/-- A `J`-anti-commuting involution anti-commutes with `J` under composition. -/
theorem comp_eq_neg (hτ : IsAntiCommutingInvolution J τ) : τ ∘ₗ J = -(J ∘ₗ τ) := hτ.2

/-- Pointwise anti-commutation `τ (J v) = -J (τ v)` for a `J`-anti-commuting involution. -/
theorem apply_map (hτ : IsAntiCommutingInvolution J τ) (v : E) : τ (J v) = -J (τ v) :=
  _root_.LinearMap.congr_fun hτ.2 v

/-- Negating a `J`-anti-commuting involution gives a `J`-anti-commuting involution. -/
theorem neg (hτ : IsAntiCommutingInvolution J τ) : IsAntiCommutingInvolution J (-τ) :=
  ⟨by rw [_root_.LinearMap.neg_comp, _root_.LinearMap.comp_neg, neg_neg]; exact hτ.1,
    by rw [_root_.LinearMap.neg_comp, hτ.2, neg_neg, _root_.LinearMap.comp_neg, neg_neg]⟩

/-- Bundled `R`-linear self-equivalence associated to a `J`-anti-commuting involution. -/
def toLinearEquiv (hτ : IsAntiCommutingInvolution J τ) : E ≃ₗ[R] E :=
  _root_.LinearEquiv.ofInvolutive τ hτ.involutive

/-- Pointwise evaluation of `hτ.toLinearEquiv` agrees with `τ`. -/
@[simp, grind =] theorem toLinearEquiv_apply (hτ : IsAntiCommutingInvolution J τ) (v : E) :
    hτ.toLinearEquiv v = τ v := by
  rfl

/-- Because `τ` is involutive, `hτ.toLinearEquiv` is its own inverse. -/
@[simp] theorem toLinearEquiv_symm (hτ : IsAntiCommutingInvolution J τ) :
    hτ.toLinearEquiv.symm = hτ.toLinearEquiv :=
  _root_.LinearEquiv.ext fun _ ↦ rfl

/-- Pointwise evaluation of `hτ.toLinearEquiv.symm` agrees with `τ`. -/
@[grind =] theorem toLinearEquiv_symm_apply (hτ : IsAntiCommutingInvolution J τ) (v : E) :
    hτ.toLinearEquiv.symm v = τ v := by
  rfl

/-- Underlying linear map of `hτ.toLinearEquiv` is `τ`. -/
@[simp] theorem toLinearMap_toLinearEquiv (hτ : IsAntiCommutingInvolution J τ) :
    hτ.toLinearEquiv.toLinearMap = τ := by
  rfl

end IsAntiCommutingInvolution

/-- An endomorphism `-τ` is a `J`-anti-commuting involution if and only if `τ` is. -/
theorem isAntiCommutingInvolution_neg_iff {J τ : E →ₗ[R] E} :
    IsAntiCommutingInvolution J (-τ) ↔ IsAntiCommutingInvolution J τ :=
  ⟨fun h ↦ neg_neg τ ▸ h.neg, IsAntiCommutingInvolution.neg⟩

/-- The `-1`-eigenspace `ker (τ + id)` of an `R`-linear endomorphism `τ : E →ₗ[R] E`. -/
def negEigenspace (τ : E →ₗ[R] E) : _root_.Submodule R E :=
  _root_.LinearMap.ker (τ + _root_.LinearMap.id)

/-- Definitional expansion of `PaperLib.negEigenspace`. -/
theorem negEigenspace_def (τ : E →ₗ[R] E) :
    negEigenspace τ = _root_.LinearMap.ker (τ + _root_.LinearMap.id) := by
  rfl

/-- A vector `v : E` belongs to `negEigenspace τ` if and only if `τ v = -v`. -/
@[simp, grind =] theorem mem_negEigenspace {τ : E →ₗ[R] E} {v : E} :
    v ∈ negEigenspace τ ↔ τ v = -v := by
  rw [negEigenspace_def, _root_.LinearMap.mem_ker, _root_.LinearMap.add_apply,
    _root_.LinearMap.id_apply, add_eq_zero_iff_eq_neg]

/-- The fixed submodule (`+1`-eigenspace) of `-τ` is the `-1`-eigenspace of `τ`. -/
@[simp] theorem fixedSubmodule_neg (τ : E →ₗ[R] E) : (-τ).fixedSubmodule = negEigenspace τ := by
  ext v
  rw [_root_.LinearMap.mem_fixedSubmodule_iff, mem_negEigenspace, _root_.LinearMap.neg_apply,
    neg_eq_iff_eq_neg]

/-- The `-1`-eigenspace of `-τ` is the fixed submodule (`+1`-eigenspace) of `τ`. -/
@[simp] theorem negEigenspace_neg (τ : E →ₗ[R] E) : negEigenspace (-τ) = τ.fixedSubmodule := by
  ext v
  rw [mem_negEigenspace, _root_.LinearMap.mem_fixedSubmodule_iff, _root_.LinearMap.neg_apply,
    neg_inj]

namespace IsMaximalTotallyReal

variable {J : E →ₗ[R] E} {L : _root_.Submodule R E} (hL : IsMaximalTotallyReal J L)
include hL

/-- The canonical algebraic `J`-reflection `τ_L = P_L + P_L - id` across a `J`-maximal totally real
submodule `L` over an arbitrary ring `R`, where `P_L = L.projection (L.map J) hL.isCompl`. -/
noncomputable def reflection : E →ₗ[R] E :=
  L.projection (L.map J) hL.isCompl + L.projection (L.map J) hL.isCompl - _root_.LinearMap.id

/-- Definitional expansion of `reflection hL` as `P_L + P_L - id`. -/
theorem reflection_def :
    reflection hL =
      L.projection (L.map J) hL.isCompl + L.projection (L.map J) hL.isCompl -
        _root_.LinearMap.id := by
  rfl

/-- Pointwise evaluation of `reflection hL` as `P_L v + P_L v - v`. -/
@[grind =] theorem reflection_apply (v : E) :
    reflection hL v =
      L.projection (L.map J) hL.isCompl v + L.projection (L.map J) hL.isCompl v - v := by
  rfl

/-- Without any invertibility assumption on `2 ∈ R`, `reflection hL ∘ₗ reflection hL = id`. -/
@[simp] theorem reflection_comp_self :
    reflection hL ∘ₗ reflection hL = _root_.LinearMap.id := by
  apply _root_.LinearMap.ext; intro v
  have hPP : L.projection (L.map J) hL.isCompl (L.projection (L.map J) hL.isCompl v) =
      L.projection (L.map J) hL.isCompl v :=
    _root_.LinearMap.congr_fun (_root_.Submodule.isIdempotentElem_projection hL.isCompl) v
  simp only [_root_.LinearMap.comp_apply, _root_.LinearMap.id_apply, reflection_apply, map_sub,
    map_add, hPP]
  abel

/-- The canonical `J`-reflection across `L` is involutive on `E`. -/
theorem reflection_involutive : Function.Involutive (reflection hL) :=
  fun v ↦ _root_.LinearMap.congr_fun (reflection_comp_self hL) v

/-- Applying `reflection hL` twice returns any vector `v : E` to itself. -/
@[simp] theorem reflection_reflection (v : E) : reflection hL (reflection hL v) = v :=
  reflection_involutive hL v

/-- The canonical `J`-reflection packaged as an `R`-linear automorphism `E ≃ₗ[R] E`. -/
noncomputable def reflectionEquiv : E ≃ₗ[R] E :=
  _root_.LinearEquiv.ofInvolutive (reflection hL) (reflection_involutive hL)

/-- The underlying linear map of `reflectionEquiv hL` is `reflection hL`. -/
theorem reflectionEquiv_def : (reflectionEquiv hL).toLinearMap = reflection hL := by
  rfl

/-- Pointwise evaluation of `reflectionEquiv hL` agrees with `reflection hL`. -/
@[simp, grind =] theorem reflectionEquiv_apply (v : E) :
    reflectionEquiv hL v = reflection hL v := by
  rfl

/-- Because `reflection hL` is involutive, `reflectionEquiv hL` is its own inverse. -/
@[simp] theorem reflectionEquiv_symm : (reflectionEquiv hL).symm = reflectionEquiv hL :=
  _root_.LinearEquiv.ext fun _ ↦ rfl

/-- Pointwise evaluation of `(reflectionEquiv hL).symm` agrees with `reflection hL`. -/
@[grind =] theorem reflectionEquiv_symm_apply (v : E) :
    (reflectionEquiv hL).symm v = reflection hL v := by
  rfl

/-- Every vector `a ∈ L` is fixed by `reflection hL`. -/
@[simp] theorem reflection_apply_of_mem {a : E} (ha : a ∈ L) : reflection hL a = a := by
  rw [reflection_apply, _root_.Submodule.projection_apply_of_mem_left hL.isCompl ha,
    add_sub_cancel_right]

/-- Coerced elements of `L` are fixed by `reflection hL`. -/
theorem reflection_coe (a : L) : reflection hL a = a := reflection_apply_of_mem hL a.2

/-- Every vector `w ∈ L.map J` is negated by `reflection hL`. -/
@[simp] theorem reflection_apply_of_mem_map {w : E} (hw : w ∈ L.map J) :
    reflection hL w = -w := by
  rw [reflection_apply, _root_.Submodule.projection_apply_of_mem_right hL.isCompl hw, add_zero,
    zero_sub]

/-- For every `b ∈ L`, `reflection hL` negates `J b`. -/
@[simp] theorem reflection_apply_map {b : E} (hb : b ∈ L) : reflection hL (J b) = -J b :=
  reflection_apply_of_mem_map hL (_root_.Submodule.mem_map_of_mem hb)

/-- On any decomposed sum `a + J b` with `a, b ∈ L`, the totally real reflection acts by
`a + J b ↦ a - J b`. -/
theorem reflection_add_map_of_mem {a b : E} (ha : a ∈ L) (hb : b ∈ L) :
    reflection hL (a + J b) = a - J b := by
  rw [map_add, reflection_apply_of_mem hL ha, reflection_apply_map hL hb, sub_eq_add_neg]

/-- Under `J ∘ₗ J = -id`, the totally real reflection satisfies the symmetric projection formula
`reflection hL v = P_{J, L}(v) + J (P_{J, L}(J v))`. -/
theorem reflection_eq_projection_add (hJ : J ∘ₗ J = -_root_.LinearMap.id) (v : E) :
    reflection hL v =
      L.projection (L.map J) hL.isCompl v + J (L.projection (L.map J) hL.isCompl (J v)) := by
  have hsub := (hL.sub_map_projection_map hJ v).symm
  rw [reflection_apply]
  nth_rw 3 [hsub]
  abel

/-- When `J ∘ₗ J = -LinearMap.id`, `reflection hL` anti-commutes with `J`:
`reflection hL ∘ₗ J = -(J ∘ₗ reflection hL)`. -/
theorem reflection_comp_eq_neg_comp (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    reflection hL ∘ₗ J = -(J ∘ₗ reflection hL) := by
  apply _root_.LinearMap.ext; intro v
  set P : E →ₗ[R] E := L.projection (L.map J) hL.isCompl
  have ha : P v ∈ L := _root_.Submodule.projection_apply_mem hL.isCompl v
  obtain ⟨b, hb, hbv⟩ := _root_.Submodule.sub_projection_mem hL.isCompl v
  have hv' : v = P v + J b := by rw [hbv, add_sub_cancel]
  have hJJ : J (J b) = -b := _root_.LinearMap.congr_fun hJ b
  rw [_root_.LinearMap.comp_apply, _root_.LinearMap.neg_apply, _root_.LinearMap.comp_apply, hv',
    map_add, hJJ, map_add, reflection_apply_map hL ha, map_neg, reflection_apply_of_mem hL hb,
    map_add, reflection_apply_of_mem hL ha, reflection_apply_map hL hb, map_add, map_neg, hJJ]
  abel

/-- Pointwise `J`-anti-commutation of `reflection hL` when `J ∘ₗ J = -LinearMap.id`. -/
theorem reflection_apply_map_eq_neg (hJ : J ∘ₗ J = -_root_.LinearMap.id) (v : E) :
    reflection hL (J v) = -J (reflection hL v) :=
  _root_.LinearMap.congr_fun (reflection_comp_eq_neg_comp hL hJ) v

/-- Under `J ∘ₗ J = -id`, `reflection hL` is a `J`-anti-commuting linear involution. -/
theorem isAntiCommutingInvolution_reflection (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    IsAntiCommutingInvolution J (reflection hL) :=
  ⟨reflection_comp_self hL, reflection_comp_eq_neg_comp hL hJ⟩

/-- Uniqueness of the totally real reflection (valid over any ring `R` without assuming `2 ∈ Rˣ`):
any `R`-linear endomorphism `η` that anti-commutes with `J` and fixes `L` pointwise equals
`reflection hL`. -/
theorem eq_reflection_of_antiComm_of_mem {η : E →ₗ[R] E}
    (hηJ : η ∘ₗ J = -(J ∘ₗ η)) (hηL : ∀ x ∈ L, η x = x) : η = reflection hL := by
  ext v
  have hv : v ∈ L ⊔ L.map J := hL.sup_eq_top ▸ _root_.Submodule.mem_top
  obtain ⟨a, ha, y, ⟨b, hb, rfl⟩, rfl⟩ := _root_.Submodule.mem_sup.mp hv
  have hηJb : η (J b) = -J (η b) := _root_.LinearMap.congr_fun hηJ b
  rw [map_add, hηL a ha, hηJb, hηL b hb, ← sub_eq_add_neg, reflection_add_map_of_mem hL ha hb]

/-- Replacing a maximal totally real submodule `L` by its image `J(L)` under `J ∘ₗ J = -id`
negates the totally real reflection. -/
theorem reflection_image (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    reflection (hL.image hJ) = -reflection hL := by
  symm
  refine eq_reflection_of_antiComm_of_mem (hL.image hJ)
    (isAntiCommutingInvolution_reflection hL hJ).neg.comp_eq_neg ?_
  rintro _ ⟨b, hb, rfl⟩
  rw [_root_.LinearMap.neg_apply, reflection_apply_map hL hb, neg_neg]

end IsMaximalTotallyReal

/-- Under `J ∘ₗ J = -LinearMap.id`, any `J`-antilinear endomorphism `τ` (`τ ∘ₗ J = -(J ∘ₗ τ)`) maps
its fixed submodule `τ.fixedSubmodule` onto `negEigenspace τ` under `J`. -/
theorem map_fixedSubmodule_of_antilinear {J : E →ₗ[R] E} (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    {τ : E →ₗ[R] E} (hτJ : τ ∘ₗ J = -(J ∘ₗ τ)) :
    τ.fixedSubmodule.map J = negEigenspace τ := by
  ext y
  rw [_root_.Submodule.mem_map, mem_negEigenspace]
  refine ⟨?_, fun hy ↦ ⟨-J y, ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have hxJ := _root_.LinearMap.congr_fun hτJ x
    simp only [_root_.LinearMap.comp_apply, _root_.LinearMap.neg_apply,
      _root_.LinearMap.mem_fixedSubmodule_iff.mp hx] at hxJ
    exact hxJ
  · rw [_root_.LinearMap.mem_fixedSubmodule_iff, map_neg]
    have hyJ := _root_.LinearMap.congr_fun hτJ y
    simp only [_root_.LinearMap.comp_apply, _root_.LinearMap.neg_apply, hy, map_neg, neg_neg] at hyJ
    rw [hyJ]
  · rw [map_neg, show J (J y) = -y from _root_.LinearMap.congr_fun hJ y, neg_neg]

namespace IsAntiCommutingInvolution

variable {J τ : E →ₗ[R] E}

/-- Under `J ∘ₗ J = -id`, `J` maps the `+1`-eigenspace `τ.fixedSubmodule` of a `J`-anti-commuting
involution onto its `-1`-eigenspace `negEigenspace τ`. -/
theorem map_fixedSubmodule (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) :
    τ.fixedSubmodule.map J = negEigenspace τ :=
  map_fixedSubmodule_of_antilinear hJ hτ.comp_eq_neg

/-- Under `J ∘ₗ J = -id`, `J` maps the `-1`-eigenspace `negEigenspace τ` of a `J`-anti-commuting
involution onto its `+1`-eigenspace `τ.fixedSubmodule`. -/
theorem map_negEigenspace (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) :
    (negEigenspace τ).map J = τ.fixedSubmodule := by
  simpa only [fixedSubmodule_neg, negEigenspace_neg] using hτ.neg.map_fixedSubmodule hJ

end IsAntiCommutingInvolution

end ReflectionRing

/-! ### 3. Algebraic `J`-Reflection Bijection Away from Characteristic `2` -/

section BijectionInvertibleTwo

variable {R E : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup E] [Module R E]
  {J : E →ₗ[R] E} {L : _root_.Submodule R E}

namespace IsMaximalTotallyReal

variable (hL : IsMaximalTotallyReal J L)
include hL

/-- When `2` is invertible in `R`, a vector `v : E` is fixed by `reflection hL` if and only if
`v ∈ L`. -/
theorem reflection_eq_self_iff (v : E) : reflection hL v = v ↔ v ∈ L := by
  refine ⟨fun hv ↦ ?_, reflection_apply_of_mem hL⟩
  have h2 : (2 : R) • (L.projection (L.map J) hL.isCompl v - v) = 0 := by
    have hv' : L.projection (L.map J) hL.isCompl v +
        L.projection (L.map J) hL.isCompl v - v = v := hv
    rw [two_smul]; nth_rw 4 [← hv']; abel
  have hPv : L.projection (L.map J) hL.isCompl v = v := sub_eq_zero.mp (by
    simpa only [invOf_smul_smul, smul_zero] using congrArg ((⅟(2 : R)) • ·) h2)
  exact hPv ▸ _root_.Submodule.projection_apply_mem hL.isCompl v

/-- When `2` is invertible in `R`, a vector `v : E` is negated by `reflection hL` if and only if
`v ∈ L.map J`. -/
theorem reflection_eq_neg_self_iff (v : E) : reflection hL v = -v ↔ v ∈ L.map J := by
  refine ⟨fun hv ↦ ?_, reflection_apply_of_mem_map hL⟩
  have h2 : (2 : R) • L.projection (L.map J) hL.isCompl v = 0 := by
    rw [two_smul]; exact sub_eq_neg_self.mp hv
  have hPv : L.projection (L.map J) hL.isCompl v = 0 := by
    simpa only [invOf_smul_smul, smul_zero] using congrArg ((⅟(2 : R)) • ·) h2
  exact (_root_.Submodule.projection_apply_eq_zero_iff hL.isCompl).mp hPv

/-- When `2` is invertible in `R`, the `+1`-eigenspace `(reflection hL).fixedSubmodule` equals
`L`. -/
@[simp] theorem fixedSubmodule_reflection : (reflection hL).fixedSubmodule = L := by
  ext v; rw [_root_.LinearMap.mem_fixedSubmodule_iff, reflection_eq_self_iff hL]

/-- When `2` is invertible in `R`, the `-1`-eigenspace `negEigenspace (reflection hL)` equals
`J(L)`. -/
@[simp] theorem negEigenspace_reflection : negEigenspace (reflection hL) = L.map J := by
  ext v; rw [mem_negEigenspace, reflection_eq_neg_self_iff hL]

end IsMaximalTotallyReal

namespace IsAntiCommutingInvolution

variable {τ : E →ₗ[R] E}

/-- When `2` is invertible in `R`, any `J`-anti-commuting involution splits `E` as the internal
direct sum of its `+1`-eigenspace `τ.fixedSubmodule` and `-1`-eigenspace `negEigenspace τ`. -/
theorem isCompl_fixedSubmodule_negEigenspace (hτ : IsAntiCommutingInvolution J τ) :
    IsCompl τ.fixedSubmodule (negEigenspace τ) := by
  constructor
  · rw [_root_.Submodule.disjoint_def]
    intro v hv1 hv2
    have h2 : (2 : R) • v = 0 := by
      rw [two_smul]
      nth_rw 2 [← _root_.LinearMap.mem_fixedSubmodule_iff.mp hv1]
      rw [mem_negEigenspace.mp hv2, add_neg_cancel]
    simpa only [invOf_smul_smul, smul_zero] using congrArg (⅟(2 : R) • ·) h2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    refine _root_.Submodule.mem_sup.mpr ⟨⅟(2 : R) • (v + τ v), ?_, ⅟(2 : R) • (v - τ v), ?_, ?_⟩
    · rw [_root_.LinearMap.mem_fixedSubmodule_iff, map_smul, map_add, hτ.apply_apply, add_comm]
    · rw [mem_negEigenspace, map_smul, map_sub, hτ.apply_apply, ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul R v, invOf_smul_smul]

/-- Under `J ∘ₗ J = -id` and `Invertible (2 : R)`, the `+1`-eigenspace `τ.fixedSubmodule` of a
`J`-anti-commuting involution is maximal totally real for `J`. -/
theorem isMaximalTotallyReal_fixedSubmodule (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) : IsMaximalTotallyReal J τ.fixedSubmodule := by
  rw [isMaximalTotallyReal_iff, hτ.map_fixedSubmodule hJ]
  exact hτ.isCompl_fixedSubmodule_negEigenspace

/-- Under `J ∘ₗ J = -id` and `Invertible (2 : R)`, the `-1`-eigenspace `negEigenspace τ` of a
`J`-anti-commuting involution is maximal totally real for `J`. -/
theorem isMaximalTotallyReal_negEigenspace (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) : IsMaximalTotallyReal J (negEigenspace τ) := by
  rw [← fixedSubmodule_neg]
  exact hτ.neg.isMaximalTotallyReal_fixedSubmodule hJ

/-- Under `J ∘ₗ J = -id` and `Invertible (2 : R)`, the linear projection onto `τ.fixedSubmodule`
along `J(τ.fixedSubmodule)` is `⅟(2 : R) • (id + τ)` (expressed via `Submonoid.center R` so it
applies over noncommutative rings as well). -/
theorem projection_fixedSubmodule (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) :
    τ.fixedSubmodule.projection (τ.fixedSubmodule.map J)
        (hτ.isMaximalTotallyReal_fixedSubmodule hJ).isCompl =
      (⟨⅟(2 : R), Set.invOf_mem_center (Set.ofNat_mem_center R 2)⟩ : Submonoid.center R) •
        (_root_.LinearMap.id + τ) := by
  ext v
  set vPos : E := ⅟(2 : R) • (v + τ v)
  set vNeg : E := ⅟(2 : R) • (v - τ v)
  have hpos : vPos ∈ τ.fixedSubmodule := by
    rw [_root_.LinearMap.mem_fixedSubmodule_iff, map_smul, map_add, hτ.apply_apply, add_comm]
  have hneg : vNeg ∈ τ.fixedSubmodule.map J := by
    rw [hτ.map_fixedSubmodule hJ, mem_negEigenspace, map_smul, map_sub, hτ.apply_apply,
      ← smul_neg, neg_sub]
  have hv : v = vPos + vNeg := by
    dsimp only [vPos, vNeg]
    rw [← smul_add, add_add_sub_cancel, ← two_smul R v, invOf_smul_smul]
  conv_lhs => rw [hv]
  rw [map_add, _root_.Submodule.projection_apply_of_mem_left _ hpos,
    _root_.Submodule.projection_apply_of_mem_right _ hneg, add_zero]
  rfl

/-- Pointwise formula `P_{J, E^+(τ)}(v) = ⅟(2 : R) • (v + τ v)` for the projection onto
`τ.fixedSubmodule` along `J(τ.fixedSubmodule)`. -/
theorem projection_fixedSubmodule_apply (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) (v : E) :
    τ.fixedSubmodule.projection (τ.fixedSubmodule.map J)
        (hτ.isMaximalTotallyReal_fixedSubmodule hJ).isCompl v =
      ⅟(2 : R) • (v + τ v) :=
  _root_.LinearMap.congr_fun (hτ.projection_fixedSubmodule hJ) v

/-- Under `J ∘ₗ J = -id` and `Invertible (2 : R)`, the totally real reflection attached to
`τ.fixedSubmodule` recovers `τ`. -/
theorem reflection_fixedSubmodule (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (hτ : IsAntiCommutingInvolution J τ) :
    IsMaximalTotallyReal.reflection (hτ.isMaximalTotallyReal_fixedSubmodule hJ) = τ := by
  ext v
  rw [IsMaximalTotallyReal.reflection_apply, hτ.projection_fixedSubmodule_apply hJ,
    invOf_two_smul_add_invOf_two_smul, add_sub_cancel_left]

end IsAntiCommutingInvolution

/-- Exact bijection `L ↦ τ_L` and `τ ↦ τ.fixedSubmodule` between maximal totally real submodules of
`(E, J)` and `J`-anti-commuting `R`-linear involutions on `E` when `J ∘ₗ J = -LinearMap.id` and
`Invertible (2 : R)`. -/
noncomputable def maximalTotallyRealEquivReflection (hJ : J ∘ₗ J = -_root_.LinearMap.id) :
    {L : _root_.Submodule R E // IsMaximalTotallyReal J L} ≃
      {τ : E →ₗ[R] E // IsAntiCommutingInvolution J τ} where
  toFun L :=
    ⟨IsMaximalTotallyReal.reflection L.2,
      IsMaximalTotallyReal.isAntiCommutingInvolution_reflection L.2 hJ⟩
  invFun τ := ⟨τ.1.fixedSubmodule, τ.2.isMaximalTotallyReal_fixedSubmodule hJ⟩
  left_inv L := Subtype.ext (IsMaximalTotallyReal.fixedSubmodule_reflection L.2)
  right_inv τ := Subtype.ext (τ.2.reflection_fixedSubmodule hJ)

/-- Underlying endomorphism of `maximalTotallyRealEquivReflection hJ L` is
`IsMaximalTotallyReal.reflection L.2`. -/
@[simp, grind =] theorem maximalTotallyRealEquivReflection_apply
    (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (L : {L : _root_.Submodule R E // IsMaximalTotallyReal J L}) :
    (maximalTotallyRealEquivReflection hJ L).1 = IsMaximalTotallyReal.reflection L.2 := by
  rfl

/-- Underlying submodule of `(maximalTotallyRealEquivReflection hJ).symm τ` is
`τ.1.fixedSubmodule`. -/
@[simp, grind =] theorem maximalTotallyRealEquivReflection_symm_apply
    (hJ : J ∘ₗ J = -_root_.LinearMap.id)
    (τ : {τ : E →ₗ[R] E // IsAntiCommutingInvolution J τ}) :
    ((maximalTotallyRealEquivReflection hJ).symm τ).1 = τ.1.fixedSubmodule := by
  rfl

end BijectionInvertibleTwo

section Witnesses

/-- Positive and negative witnesses for `PaperLib.IsAntiCommutingInvolution` on `ℤ × ℤ` equipped
with the standard doubled complex structure `J = skewSwap ℤ ℤ ℤ`: the totally real reflection
`(x, y) ↦ (x, -y)` across `⊤ × ⊥` is a `J`-anti-commuting involution, whereas `LinearMap.id` is an
involution that fails to anti-commute with `J`. -/
theorem exists_isAntiCommutingInvolution_and_not_skewSwap_int :
    let J := (_root_.LinearEquiv.skewSwap ℤ ℤ ℤ).toLinearMap
    (∃ τ : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ), IsAntiCommutingInvolution J τ) ∧
      (∃ η : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ),
        η ∘ₗ η = _root_.LinearMap.id ∧ ¬ IsAntiCommutingInvolution J η) := by
  intro J
  refine ⟨⟨IsMaximalTotallyReal.reflection
      TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap,
    IsMaximalTotallyReal.isAntiCommutingInvolution_reflection
      TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
      PaperLib.LinearEquiv.skewSwap_toLinearMap_comp_self⟩,
    ⟨_root_.LinearMap.id, _root_.LinearMap.id_comp _root_.LinearMap.id, fun h ↦ ?_⟩⟩
  have h1 := congrArg Prod.snd (h.apply_map (1, 0))
  simp [J] at h1

/-- Characteristic-`2` counterexample: on `ZMod 2 × ZMod 2` equipped with the skew-swap complex
structure `J(x, y) = (y, x)`, the maximal totally real horizontal axis `L = ⊤ × ⊥` has canonical
reflection `reflection hL = LinearMap.id`. -/
theorem reflection_prod_top_bot_skewSwap_zmod_two :
    IsMaximalTotallyReal.reflection
      (TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
        (R := ZMod 2) (E := ZMod 2)) = _root_.LinearMap.id := by
  set hL := TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
    (R := ZMod 2) (E := ZMod 2)
  set P := ((⊤ : _root_.Submodule (ZMod 2) (ZMod 2)).prod
    (⊥ : _root_.Submodule (ZMod 2) (ZMod 2))).projection _ hL.isCompl
  apply _root_.LinearMap.ext; intro v
  rw [IsMaximalTotallyReal.reflection_apply, CharTwo.add_self_eq_zero (P v), zero_sub,
    CharTwo.neg_eq, _root_.LinearMap.id_apply]

/-- Characteristic-`2` failure of fixed-submodule recovery: on `ZMod 2 × ZMod 2` with `J = skewSwap`
and `L = ⊤ × ⊥`, `(reflection hL).fixedSubmodule = ⊤ ≠ L`, demonstrating that `Invertible (2 : R)`
in `maximalTotallyRealEquivReflection` cannot be omitted. -/
theorem fixedSubmodule_reflection_prod_top_bot_skewSwap_zmod_two_ne :
    (IsMaximalTotallyReal.reflection
      (TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
        (R := ZMod 2) (E := ZMod 2))).fixedSubmodule ≠
      (⊤ : _root_.Submodule (ZMod 2) (ZMod 2)).prod (⊥ : _root_.Submodule (ZMod 2) (ZMod 2)) := by
  rw [reflection_prod_top_bot_skewSwap_zmod_two, _root_.LinearMap.fixedSubmodule_eq_top_iff.mpr rfl]
  intro h
  have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ (⊤ : _root_.Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :=
    _root_.Submodule.mem_top
  rw [h] at hmem
  exact one_ne_zero ((_root_.Submodule.mem_bot (R := ZMod 2)).mp hmem.2)

/-- Positive characteristic-`0` witness: on `ℚ × ℚ` with `J = skewSwap`, the canonical reflection
across `⊤ × ⊥` recovers `⊤ × ⊥` as its fixed submodule. -/
theorem fixedSubmodule_reflection_prod_top_bot_skewSwap_rat :
    (IsMaximalTotallyReal.reflection
      (TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap
        (R := ℚ) (E := ℚ))).fixedSubmodule =
      (⊤ : _root_.Submodule ℚ ℚ).prod (⊥ : _root_.Submodule ℚ ℚ) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact IsMaximalTotallyReal.fixedSubmodule_reflection
    (TauCeti.Submodule.isMaximalTotallyReal_prod_top_bot_skewSwap (R := ℚ) (E := ℚ))

end Witnesses

/-! ### 4. Intrinsic Complex Conjugation and Antilinear Maslov Phase Conjugation -/

section RealPoints

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- For every conjugate-linear map `K : E →ₛₗ[starRingEnd ℂ] E` (without assuming involutivity), its
real fixed locus `TauCeti.realPoints K` is totally real with respect to multiplication by `i`. -/
theorem isTotallyReal_realPoints (K : E →ₛₗ[starRingEnd ℂ] E) :
    IsTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) (realPoints K) := by
  rw [isTotallyReal_iff, _root_.Submodule.disjoint_def]
  rintro v hv ⟨w, hw, rfl⟩
  have hv' : K (Complex.I • w) = Complex.I • w := mem_realPoints.mp hv
  rw [map_smulₛₗ, Complex.conj_I, mem_realPoints.mp hw, neg_smul] at hv'
  have h2 : (2 : ℝ) • (Complex.I • w) = 0 := by
    rw [two_smul]; nth_rw 1 [← hv']; exact neg_add_cancel _
  simpa using h2

/-- When `K : E →ₛₗ[starRingEnd ℂ] E` is involutive, its real fixed locus `TauCeti.realPoints K` is
maximal totally real with respect to multiplication by `i`. -/
theorem isMaximalTotallyReal_realPoints {K : E →ₛₗ[starRingEnd ℂ] E}
    (hK : Function.Involutive K) :
    IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (realPoints K) := by
  rw [isMaximalTotallyReal_iff]
  refine ⟨(isTotallyReal_realPoints K).disjoint, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
  exact _root_.Submodule.mem_sup.mpr ⟨conjRealPart K v, conjRealPart_mem hK v,
    Complex.I • conjImaginaryPart K v, ⟨conjImaginaryPart K v, conjImaginaryPart_mem hK v, rfl⟩,
    conjRealPart_add_I_smul_conjImaginaryPart v⟩

/-- Non-involutive witness: the zero conjugate-linear endomorphism on `ℂ` has `realPoints 0 = ⊥`,
which is totally real (`isTotallyReal_realPoints 0`) but not maximal totally real in `ℂ`. -/
theorem not_isMaximalTotallyReal_realPoints_zero :
    ¬ IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ)
        (realPoints (0 : ℂ →ₛₗ[starRingEnd ℂ] ℂ)) := by
  have hbot : realPoints (0 : ℂ →ₛₗ[starRingEnd ℂ] ℂ) = ⊥ := by
    ext z; simp [mem_realPoints, eq_comm]
  rw [hbot, isMaximalTotallyReal_iff, _root_.Submodule.map_bot]
  intro h
  have htop := h.sup_eq_top
  rw [bot_sup_eq] at htop
  exact one_ne_zero ((_root_.Submodule.mem_bot (R := ℝ)).mp (htop ▸ _root_.Submodule.mem_top))

end RealPoints

section ConjugationSingle

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L : _root_.Submodule ℝ E}
  (hL : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)

namespace IsMaximalTotallyReal

include hL

/-- The intrinsic, presentation-free conjugate-linear involution `σ_L : E →ₛₗ[starRingEnd ℂ] E`
associated to a maximal totally real `ℝ`-subspace `L ⊆ E`: its underlying `ℝ`-linear map is the
totally real reflection `reflection hL`. -/
noncomputable def conjugation : E →ₛₗ[starRingEnd ℂ] E where
  toFun := reflection hL
  map_add' := (reflection hL).map_add
  map_smul' z v := by
    have hI : reflection hL (Complex.I • v) = -(Complex.I • reflection hL v) :=
      reflection_apply_map_eq_neg hL (lsmul_I_comp_lsmul_I E) v
    rw [← Complex.re_smul_add_im_smul z v, map_add, (reflection hL).map_smul,
      (reflection hL).map_smul, hI, smul_neg,
      ← Complex.re_smul_add_im_smul (starRingEnd ℂ z) (reflection hL v)]
    simp

/-- Pointwise agreement of `conjugation hL` with the underlying totally real reflection
`reflection hL = 2 P_L - id`. -/
theorem conjugation_apply_eq_reflection (v : E) : conjugation hL v = reflection hL v := by
  rfl

/-- Function-level identification of `conjugation hL` with `reflection hL`. -/
theorem coe_conjugation : (conjugation hL : E → E) = reflection hL := by
  rfl

/-- Viewing `conjugation hL` as an `ℝ`-linear map via `PaperLib.LinearMap.toRealLinearMap`
recovers `reflection hL`. -/
@[simp] theorem toRealLinearMap_conjugation :
    PaperLib.LinearMap.toRealLinearMap (conjugation hL) = reflection hL := by
  ext v; rw [PaperLib.LinearMap.toRealLinearMap_apply, conjugation_apply_eq_reflection]

/-- Applying `conjugation hL` twice returns any vector `v : E` to itself. -/
@[simp] theorem conjugation_conjugation (v : E) : conjugation hL (conjugation hL v) = v :=
  reflection_reflection hL v

/-- The intrinsic conjugation `conjugation hL` is involutive. -/
theorem conjugation_involutive : Function.Involutive (conjugation hL) :=
  conjugation_conjugation hL

/-- Bundled `starRingEnd ℂ`-semilinear self-equivalence associated to `conjugation hL`. -/
noncomputable def conjugationEquiv : E ≃ₛₗ[starRingEnd ℂ] E :=
  _root_.LinearEquiv.ofInvolutive (conjugation hL) (conjugation_involutive hL)

/-- Pointwise evaluation of `conjugationEquiv hL` agrees with `conjugation hL`. -/
@[simp, grind =] theorem conjugationEquiv_apply (v : E) :
    conjugationEquiv hL v = conjugation hL v := by
  rfl

/-- Because `conjugation hL` is involutive, `conjugationEquiv hL` is its own inverse. -/
@[simp] theorem conjugationEquiv_symm : (conjugationEquiv hL).symm = conjugationEquiv hL :=
  _root_.LinearEquiv.ext fun _ ↦ rfl

/-- Pointwise evaluation of `(conjugationEquiv hL).symm` agrees with `conjugation hL`. -/
@[grind =] theorem conjugationEquiv_symm_apply (v : E) :
    (conjugationEquiv hL).symm v = conjugation hL v := by
  rfl

/-- The underlying semilinear map of `conjugationEquiv hL` is `conjugation hL`. -/
@[simp] theorem toLinearMap_conjugationEquiv :
    (conjugationEquiv hL).toLinearMap = conjugation hL := by
  rfl

/-- Viewing `conjugationEquiv hL` as an `ℝ`-linear equivalence agrees pointwise with
`reflection hL`. -/
theorem toRealLinearEquiv_conjugationEquiv_apply (v : E) :
    (conjugationEquiv hL).restrictScalarsₛₗ ℝ v = reflection hL v := by
  simp [conjugation_apply_eq_reflection]

/-- A vector `v : E` is fixed by `conjugation hL` if and only if `v ∈ L`. -/
@[simp] theorem conjugation_eq_self_iff (v : E) : conjugation hL v = v ↔ v ∈ L :=
  reflection_eq_self_iff hL v

/-- Every vector `v ∈ L` is fixed by `conjugation hL`. -/
@[simp] theorem conjugation_apply_of_mem {v : E} (hv : v ∈ L) : conjugation hL v = v :=
  reflection_apply_of_mem hL hv

/-- Coerced elements of `L` are fixed by `conjugation hL`. -/
theorem conjugation_coe (a : L) : conjugation hL a = a := conjugation_apply_of_mem hL a.2

/-- The intrinsic conjugation `conjugation hL` commutes with compatible real scalar actions. -/
theorem conjugation_smul_real (r : ℝ) (v : E) :
    conjugation hL (r • v) = r • conjugation hL v :=
  (reflection hL).map_smul r v

/-- A vector `v : E` satisfies `conjugation hL v = -v` if and only if `v ∈ i L`. -/
@[simp] theorem conjugation_eq_neg_self_iff (v : E) :
    conjugation hL v = -v ↔
      v ∈ L.map ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
  reflection_eq_neg_self_iff hL v

/-- For `b ∈ L`, `conjugation hL` negates `Complex.I • b`. -/
theorem conjugation_apply_I_smul_of_mem {b : E} (hb : b ∈ L) :
    conjugation hL (Complex.I • b) = -(Complex.I • b) :=
  reflection_apply_map hL hb

/-- On `a + Complex.I • b` with `a, b ∈ L`, `conjugation hL` acts as `a - Complex.I • b`. -/
theorem conjugation_add_I_smul_of_mem {a b : E} (ha : a ∈ L) (hb : b ∈ L) :
    conjugation hL (a + Complex.I • b) = a - Complex.I • b :=
  reflection_add_map_of_mem hL ha hb

/-- Uniqueness of intrinsic conjugation: any `starRingEnd ℂ`-semilinear endomorphism fixing `L`
pointwise equals `conjugation hL`. -/
theorem conjugation_unique (K : E →ₛₗ[starRingEnd ℂ] E) (hfix : ∀ v ∈ L, K v = v) :
    K = conjugation hL := by
  have hKAnti : PaperLib.LinearMap.toRealLinearMap K ∘ₗ
      (_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ =
      -((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ ∘ₗ
        PaperLib.LinearMap.toRealLinearMap K) := by
    ext v; simp [PaperLib.LinearMap.toRealLinearMap_apply, map_smulₛₗ, Complex.conj_I]
  have hfix' : ∀ x ∈ L, PaperLib.LinearMap.toRealLinearMap K x = x := fun x hx ↦ by
    rw [PaperLib.LinearMap.toRealLinearMap_apply]; exact hfix x hx
  exact _root_.LinearMap.ext fun v ↦ by
    rw [conjugation_apply_eq_reflection, ← PaperLib.LinearMap.toRealLinearMap_apply]
    exact _root_.LinearMap.congr_fun (eq_reflection_of_antiComm_of_mem hL hKAnti hfix') v

/-- Bridge between presentation-free `conjugation hL` and presentation-based
`LinearMap.conjugationOfMaximalTotallyReal`: for any injective `f : W →ₗ[ℝ] E` with `f.range = L`,
the two conjugate-linear involutions coincide. -/
theorem conjugationOfMaximalTotallyReal_eq_conjugation {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : W →ₗ[ℝ] E) (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      f.range)
    (hrange : f.range = L) :
    f.conjugationOfMaximalTotallyReal hf hmax = conjugation hL := by
  symm
  refine f.conjugationOfMaximalTotallyReal_unique hf hmax (conjugation hL) fun w ↦
    conjugation_apply_of_mem hL (hrange ▸ ⟨w, rfl⟩)

/-- Rotating a maximal totally real subspace `L` to `i • L` negates its intrinsic conjugation. -/
theorem conjugation_image_I :
    conjugation (hL.image (lsmul_I_comp_lsmul_I E)) = -conjugation hL := by
  symm; apply conjugation_unique (hL.image (lsmul_I_comp_lsmul_I E))
  rintro _ ⟨w, hw, rfl⟩
  rw [_root_.LinearMap.neg_apply, _root_.LinearMap.restrictScalars_apply,
    _root_.LinearMap.lsmul_apply, map_smulₛₗ, Complex.conj_I, conjugation_apply_of_mem hL hw,
    neg_smul, neg_neg]

end IsMaximalTotallyReal

/-- Every involutive `starRingEnd ℂ`-semilinear self-map on `E` is an anti-commuting `ℝ`-linear
involution with respect to multiplication by `Complex.I`. -/
theorem isAntiCommutingInvolution_toRealLinearMap {σ : E →ₛₗ[starRingEnd ℂ] E}
    (hσ : Function.Involutive σ) :
    IsAntiCommutingInvolution ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (PaperLib.LinearMap.toRealLinearMap σ) := by
  refine ⟨_root_.LinearMap.ext fun v ↦ by simp [hσ v], _root_.LinearMap.ext fun v ↦ ?_⟩
  simp [map_smulₛₗ, Complex.conj_I]

/-- Bijection `L ↦ σ_L` and `K ↦ {v | K v = v}` between maximal totally real `ℝ`-subspaces of a
complex vector space `E` (with a compatible `ℝ`-module structure) and conjugate-linear involutions
on `E`. -/
noncomputable def maximalTotallyRealEquivConjugation :
    {L : _root_.Submodule ℝ E //
      IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L} ≃
      {K : E →ₛₗ[starRingEnd ℂ] E // Function.Involutive K} where
  toFun L := ⟨IsMaximalTotallyReal.conjugation L.2, IsMaximalTotallyReal.conjugation_involutive L.2⟩
  invFun K :=
    ⟨(PaperLib.LinearMap.toRealLinearMap K.1).fixedSubmodule,
      (isAntiCommutingInvolution_toRealLinearMap K.2).isMaximalTotallyReal_fixedSubmodule
        (lsmul_I_comp_lsmul_I E)⟩
  left_inv L := by
    ext v
    exact _root_.LinearMap.mem_fixedSubmodule_iff.trans <| by
      rw [PaperLib.LinearMap.toRealLinearMap_apply,
        IsMaximalTotallyReal.conjugation_eq_self_iff L.2]
  right_inv K := Subtype.ext <|
    (IsMaximalTotallyReal.conjugation_unique _ K.1 fun _ hv ↦ by
      simpa only [PaperLib.LinearMap.toRealLinearMap_apply] using
        _root_.LinearMap.mem_fixedSubmodule_iff.mp hv).symm

/-- Underlying conjugate-linear involution of `maximalTotallyRealEquivConjugation L` is
`IsMaximalTotallyReal.conjugation L.2`. -/
@[simp, grind =] theorem maximalTotallyRealEquivConjugation_apply
    (L : {L : _root_.Submodule ℝ E //
      IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L}) :
    (maximalTotallyRealEquivConjugation L).1 = IsMaximalTotallyReal.conjugation L.2 := by
  rfl

/-- Membership characterization of `(maximalTotallyRealEquivConjugation.symm K).1`: a vector `v`
lies in the recovered subspace if and only if `K.1 v = v`. -/
@[simp] theorem maximalTotallyRealEquivConjugation_symm_apply_mem
    (K : {K : E →ₛₗ[starRingEnd ℂ] E // Function.Involutive K}) (v : E) :
    v ∈ ((maximalTotallyRealEquivConjugation (E := E)).symm K).1 ↔ K.1 v = v :=
  _root_.LinearMap.mem_fixedSubmodule_iff.trans <| by rw [PaperLib.LinearMap.toRealLinearMap_apply]

end ConjugationSingle

section RealPointsEquiv

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : _root_.Submodule ℝ V}

/-- The real fixed points of `IsMaximalTotallyReal.conjugation hL` recover `L`. -/
@[simp] theorem IsMaximalTotallyReal.realPoints_conjugation
    (hL : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ) L) :
    realPoints (IsMaximalTotallyReal.conjugation hL) = L := by
  ext v; rw [mem_realPoints, IsMaximalTotallyReal.conjugation_eq_self_iff hL]

/-- For any conjugate-linear involution `K : V →ₛₗ[starRingEnd ℂ] V`, the intrinsic conjugation of
its maximal totally real subspace `TauCeti.realPoints K` recovers `K`. -/
@[simp] theorem conjugation_realPoints {K : V →ₛₗ[starRingEnd ℂ] V} (hK : Function.Involutive K) :
    IsMaximalTotallyReal.conjugation (isMaximalTotallyReal_realPoints hK) = K :=
  (IsMaximalTotallyReal.conjugation_unique (isMaximalTotallyReal_realPoints hK) K fun _ hv ↦
    mem_realPoints.mp hv).symm

/-- Underlying real subspace of `(maximalTotallyRealEquivConjugation.symm K).1` is
`TauCeti.realPoints K.1`. -/
@[simp] theorem maximalTotallyRealEquivConjugation_symm_apply
    (K : {K : V →ₛₗ[starRingEnd ℂ] V // Function.Involutive K}) :
    ((maximalTotallyRealEquivConjugation (E := V)).symm K).1 = realPoints K.1 := by
  ext v; rw [maximalTotallyRealEquivConjugation_symm_apply_mem, mem_realPoints]

end RealPointsEquiv

section ConjugationTransport

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
  {L L₀ L₁ : _root_.Submodule ℝ E}

namespace IsMaximalTotallyReal

/-- A conjugate-linear isomorphism `f : E ≃ₛₗ[starRingEnd ℂ] F` maps a maximal totally real
subspace `L ⊆ E` to a maximal totally real subspace `L.map (f.restrictScalarsₛₗ ℝ) ⊆ F`. -/
theorem map_semilinearEquiv
    (hL : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (f : E ≃ₛₗ[starRingEnd ℂ] F) :
    IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ F Complex.I).restrictScalars ℝ)
      (L.map (f.restrictScalarsₛₗ ℝ).toLinearMap) :=
  map_of_antilinear hL (f.restrictScalarsₛₗ ℝ) <| _root_.LinearMap.ext fun v ↦ by
    simp [map_smulₛₗ, Complex.conj_I, neg_smul]

/-- Under `f : E ≃ₛₗ[starRingEnd ℂ] F`, the intrinsic conjugation of `f(L)` is `f ∘ σ_L ∘ f⁻¹`. -/
theorem conjugation_map_semilinearEquiv
    (hL : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (f : E ≃ₛₗ[starRingEnd ℂ] F) :
    conjugation (map_semilinearEquiv hL f) =
      f.toLinearMap ∘ₛₗ (conjugation hL ∘ₛₗ f.symm.toLinearMap) := by
  symm; apply conjugation_unique (map_semilinearEquiv hL f); rintro _ ⟨v, hv, rfl⟩
  simp [conjugation_apply_of_mem hL hv]

private theorem det_conj_semilinearEquiv [FiniteDimensional ℂ E]
    (hL : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (f : E ≃ₛₗ[starRingEnd ℂ] F) (A : E →ₗ[ℂ] E) :
    _root_.LinearMap.det (f.toLinearMap ∘ₛₗ (A ∘ₛₗ f.symm.toLinearMap)) =
      conj (_root_.LinearMap.det A) := by
  classical
  have : FiniteDimensional ℝ E := _root_.Module.Finite.trans ℂ E
  let b := _root_.Module.Free.chooseBasis ℝ L
  let _ : Fintype (_root_.Module.Free.ChooseBasisIndex ℝ L) := Fintype.ofFinite _
  let bE := hL.complexBasis b
  let bF :=
    (map_semilinearEquiv hL f).complexBasis (b.map ((f.restrictScalarsₛₗ ℝ).submoduleMap L))
  have hbF (i : _root_.Module.Free.ChooseBasisIndex ℝ L) : bF i = f (bE i) := by simp [bF, bE]
  rw [← _root_.LinearMap.det_toMatrix bF, ← _root_.LinearMap.det_toMatrix bE,
    (starRingEnd ℂ).map_det (_root_.LinearMap.toMatrix bE bE A)]
  congr 1; ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, _root_.LinearMap.toMatrix_apply,
    _root_.LinearMap.toMatrix_apply, hbF j]
  simp only [_root_.LinearMap.coe_comp, Function.comp_apply, _root_.LinearEquiv.coe_toLinearMap,
    f.symm_apply_apply]
  have hfv : f (A (bE j)) = ∑ c, conj (bE.repr (A (bE j)) c) • bF c := by
    conv_lhs => rw [← bE.sum_repr (A (bE j))]
    simp only [map_sum, map_smulₛₗ, ← hbF]
  rw [hfv]
  exact congrFun (bF.repr_sum_self fun c ↦ conj (bE.repr (A (bE j)) c)) i

/-- A conjugate-linear isomorphism `f : E ≃ₛₗ[starRingEnd ℂ] F` conjugates the Maslov phase:
`ρ_F(f(L₀), f(L₁)) = conj (ρ_E(L₀, L₁))`. -/
theorem maslovPhase_map_semilinearEquiv [FiniteDimensional ℂ E]
    (hL₀ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (hL₁ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (f : E ≃ₛₗ[starRingEnd ℂ] F) :
    (map_semilinearEquiv hL₀ f).maslovPhase (map_semilinearEquiv hL₁ f) =
      conj (hL₀.maslovPhase hL₁) := by
  obtain ⟨A, rfl⟩ := hL₀.exists_linearEquiv_map_eq hL₁
  let B : F ≃ₗ[ℂ] F :=
    ⟨f.toLinearMap ∘ₛₗ (A.toLinearMap ∘ₛₗ f.symm.toLinearMap),
      f.toLinearMap ∘ₛₗ (A.symm.toLinearMap ∘ₛₗ f.symm.toLinearMap),
      fun y ↦ by simp, fun y ↦ by simp⟩
  have hmap :
      (L₀.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ)).map (f.restrictScalarsₛₗ ℝ).toLinearMap =
      (L₀.map (f.restrictScalarsₛₗ ℝ).toLinearMap).map ((B : F →ₗ[ℂ] F).restrictScalars ℝ) := by
    rw [← _root_.Submodule.map_comp, ← _root_.Submodule.map_comp]; congr 1; ext x; simp [B]
  rw [(map_semilinearEquiv hL₀ f).maslovPhase_congr (map_semilinearEquiv hL₁ f)
      ((map_semilinearEquiv hL₀ f).map_linearEquiv B) hmap,
    (map_semilinearEquiv hL₀ f).maslovPhase_map, hL₀.maslovPhase_map,
    det_conj_semilinearEquiv hL₀ f A.toLinearMap, map_div₀, Complex.conj_conj]

/-- Since the Maslov phase lies on the unit circle, a conjugate-linear isomorphism `f` inverts it:
`ρ_F(f(L₀), f(L₁)) = (ρ_E(L₀, L₁))⁻¹`. -/
theorem maslovPhase_map_semilinearEquiv_eq_inv [FiniteDimensional ℂ E]
    (hL₀ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (hL₁ : IsMaximalTotallyReal ((_root_.LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (f : E ≃ₛₗ[starRingEnd ℂ] F) :
    (map_semilinearEquiv hL₀ f).maslovPhase (map_semilinearEquiv hL₁ f) =
      (hL₀.maslovPhase hL₁)⁻¹ := by
  rw [maslovPhase_map_semilinearEquiv hL₀ hL₁ f]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm, Complex.mul_conj', hL₀.norm_maslovPhase hL₁]; norm_num

end IsMaximalTotallyReal

end ConjugationTransport

end PaperLib
