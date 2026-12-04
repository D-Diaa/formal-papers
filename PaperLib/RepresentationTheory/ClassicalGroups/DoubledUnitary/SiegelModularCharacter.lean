/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.SiegelLeviDet
public import PaperLib.Topology.Algebra.SemidirectProduct
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import PaperLib.MeasureTheory.Group.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Group.LocalFieldScaling
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Topological Siegel Parabolic and Modular Character

This module develops the topological semidirect product model of the unitary Siegel parabolic
over locally compact normed fields and computes its modular character from the Levi adjoint
determinant (`PaperLib.DoubledUnitary.det_siegelLeviActionLinearEquiv`), importing
`PaperLib.MeasureTheory.Group.SemidirectProduct`.

## Main definitions

* `PaperLib.DoubledUnitary.siegelLeviContinuousAction`: twisting action
  $\mathrm{GL}_n(E) \to^* \mathrm{MulAut}(\mathrm{Multiplicative}(\mathrm{Fin}(n^2) \to F))$
  along an $F$-basis of `skewAdjointSubmodule B`.

## Main results

* `PaperLib.DoubledUnitary.locallyCompactSpace_eqLocusField`,
  `PaperLib.DoubledUnitary.locallyCompactSpace_gl`: locally compact Hausdorff topologies on $F$
  and $\mathrm{GL}_n(E)$.
* `PaperLib.DoubledUnitary.siegelLeviContinuousAction_apply`,
  `PaperLib.DoubledUnitary.continuousAction_siegelLeviContinuousAction`: compatibility with
  `siegelLeviActionLinearEquiv` and joint continuity.
* `PaperLib.DoubledUnitary.modularCharacter_siegelParabolic_levi`,
  `PaperLib.DoubledUnitary.modularCharacter_siegelParabolic_levi_nonarchimedean`: exact Siegel
  modular character $\Delta_P(\mathrm{inr}\,g) = \delta_F(N_{E/F}(\det g))^n$, and its
  nonarchimedean specialization $\lvert N_{E/F}(\det g) \rvert_F^n$.

## Implementation notes

The nonarchimedean scaling lemma `distribHaarChar_eq_normalizedAbsoluteValueLocal` is kept private
here directly on `TauCeti.normalizedAbsoluteValue`.

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* M. Lapid, S. Rallis, *On the local factors of representations of classical groups*, Automorphic
  Representations, $L$-Functions and Applications, de Gruyter, 2005, 309–359.
-/

public section

namespace PaperLib

open Filter MeasureTheory Measure Set Topology PaperLib
open scoped Matrix NNReal ENNReal Pointwise

namespace DoubledUnitary

section ModularCharacterHelpers

section LocalFieldScalingHelpers
open ValuativeRel

private lemma distribHaarChar_eq_normalizedAbsoluteValueLocal {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (u : Kˣ) :
    distribHaarChar K u = (TauCeti.normalizedAbsoluteValue K u : ℝ≥0) := by
  borelize K; let μ : Measure K := addHaar
  have hO0 : μ (𝒪[K] : Set K) ≠ 0 := Valuation.isOpen_integer.measure_ne_zero μ ⟨0, zero_mem _⟩
  have hOtop : μ (𝒪[K] : Set K) ≠ ∞ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨v, n, hv, rfl⟩ := TauCeti.exists_eq_mul_zpow_of_irreducible hϖ u
  set π : Kˣ := Units.mk0 (ϖ : K) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
  have hv1 : TauCeti.normalizedAbsoluteValue K (v : K) = 1 :=
    (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr hv
  have hv_char : distribHaarChar K v = 1 := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) hO0 hOtop ?_
    have hv1_inv : TauCeti.normalizedAbsoluteValue K ((v⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hv1, inv_one]
    have hstab : v • (𝒪[K] : Set K) = (𝒪[K] : Set K) := by
      ext x
      simp only [Set.mem_smul_set, SetLike.mem_coe,
        TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
      refine ⟨?_, fun hx ↦ ⟨((v⁻¹ : Kˣ) : K) * x, ?_, by simp [Units.smul_def]⟩⟩
      · rintro ⟨y, hy, rfl⟩; rwa [Units.smul_def, smul_eq_mul, map_mul, hv1, one_mul]
      · rwa [map_mul, hv1_inv, one_mul]
    rw [hstab, ENNReal.coe_one, one_mul]
  have hπ_char : distribHaarChar K π = (Nat.card 𝓀[K] : ℝ≥0)⁻¹ := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) hO0 hOtop ?_
    change μ ((ϖ : K) • (𝒪[K] : Set K)) = _
    let _ : MeasurableSpace (Fin 1 → K) := borel (Fin 1 → K)
    have _ : BorelSpace (Fin 1 → K) := ⟨rfl⟩
    let e : K ≃L[K] (Fin 1 → K) := (ContinuousLinearEquiv.funUnique (Fin 1) K K).symm
    have he_map (S : Set (Fin 1 → K)) : μ.map e S = μ (e.symm '' S) := by
      change μ.map e.toHomeomorph S = μ (e.toHomeomorph.symm '' S)
      rw [← e.toHomeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
        e.toHomeomorph.toMeasurableEquiv_coe, ← e.toHomeomorph.image_symm]
    let A : Matrix (Fin 1) (Fin 1) 𝒪[K] := Matrix.diagonal fun _ ↦ ϖ
    have hscale := addHaar_image_mulVec (μ.map e) hϖ (A := A) (k := 1) (by simp [A]) (e '' 𝒪[K])
    rw [he_map, he_map, pow_one, one_div] at hscale
    have himg1 : e.symm '' (e '' (𝒪[K] : Set K)) = (𝒪[K] : Set K) := by ext x; simp [e]
    have himg2 : e.symm '' ((A.map (algebraMap 𝒪[K] K)).mulVec '' (e '' (𝒪[K] : Set K))) =
        (ϖ : K) • (𝒪[K] : Set K) := by
      have hmul (y : K) : e.symm ((A.map (algebraMap 𝒪[K] K)).mulVec (e y)) = (ϖ : K) * y := by
        change ((Matrix.diagonal fun _ : Fin 1 ↦ algebraMap 𝒪[K] K ϖ)).mulVec (fun _ ↦ y) 0 = _
        rw [Matrix.mulVec_diagonal]; rfl
      ext x; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      exact ⟨by rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, (hmul y).symm⟩,
        by rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hmul y⟩⟩
    rw [himg1, himg2] at hscale
    rw [hscale, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), ENNReal.coe_natCast]
  rw [map_mul, map_zpow, hv_char, one_mul, hπ_char, Units.val_mul, map_mul, hv1, one_mul,
    Units.val_zpow_eq_zpow_val, map_zpow₀,
    show TauCeti.normalizedAbsoluteValue K (π : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ from
      TauCeti.normalizedAbsoluteValue_irreducible hϖ,
    NNRat.cast_zpow, NNRat.cast_inv, NNRat.cast_natCast]

end LocalFieldScalingHelpers

end ModularCharacterHelpers

/-! ### 1. Topological Semidirect Product Model and Modular Character of the Siegel Parabolic -/

section SiegelParabolicModulus

private noncomputable def glToLinearEquiv {E : Type*} [CommRing E] {n : ℕ} :
    GL (Fin n) E →* ((Fin n → E) ≃ₗ[E] (Fin n → E)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv E (Fin n → E)).toMonoidHom.comp
    Matrix.GeneralLinearGroup.toLin.toMonoidHom

private lemma glToLinearEquiv_apply {E : Type*} [CommRing E] {n : ℕ} (g : GL (Fin n) E)
    (v : Fin n → E) : glToLinearEquiv g v = g.val.mulVec v :=
  Matrix.GeneralLinearGroup.toLin_apply g v

private lemma det_glToLinearEquiv {E : Type*} [CommRing E] {n : ℕ} (g : GL (Fin n) E) :
    (LinearEquiv.det (glToLinearEquiv g) : E) = Matrix.GeneralLinearGroup.det g := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun E (Fin n))]
  have hmat : LinearMap.toMatrix (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n))
      (glToLinearEquiv g).toLinearMap = g.val := by
    ext i j
    simp [glToLinearEquiv_apply, Matrix.mulVec_single]
  rw [hmat]
  rfl

/-- Locally compact topology on the fixed subfield `σ.eqLocusField (RingHom.id E)` whenever `σ`
is continuous and `E` is locally compact Hausdorff. -/
theorem locallyCompactSpace_eqLocusField {E : Type*} [NormedField E] [LocallyCompactSpace E]
    {σ : E →+* E} (hσ_cont : Continuous σ) :
    LocallyCompactSpace (σ.eqLocusField (RingHom.id E)) :=
  (isClosed_eq hσ_cont continuous_id).locallyCompactSpace

/-- Locally compact topology on `GL (Fin n) E` over any locally compact normed field `E`. -/
theorem locallyCompactSpace_gl {E : Type*} [NormedField E] [LocallyCompactSpace E] (n : ℕ) :
    LocallyCompactSpace (GL (Fin n) E) :=
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → E))
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) E)ᵐᵒᵖ :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → E)ᵐᵒᵖ)
  (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) E)).locallyCompactSpace

private noncomputable def siegelLeviMatrixEquiv {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B))
    (g : GL (Fin n) E) :
    (Fin (n * n) → (starRingEnd E).eqLocusField (RingHom.id E)) ≃ₗ[
        (starRingEnd E).eqLocusField (RingHom.id E)]
      (Fin (n * n) → (starRingEnd E).eqLocusField (RingHom.id E)) :=
  b.equivFun.symm.trans
    ((siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g)).trans b.equivFun)

private lemma siegelLeviMatrixEquiv_one {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B)) :
    siegelLeviMatrixEquiv hsep hB hε b 1 = LinearEquiv.refl _ _ := by
  apply LinearEquiv.ext
  intro v
  have h1 : siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv (1 : GL (Fin n) E)) =
      LinearEquiv.refl _ _ := by
    apply LinearEquiv.ext
    intro T
    apply Subtype.ext
    rw [siegelLeviActionLinearEquiv_apply, map_one, sesqRightAdjointEquiv_one]
    change (1 : Module.End E (Fin n → E)) * T.1 * 1 = T.1
    rw [one_mul, mul_one]
  change b.equivFun (siegelLeviActionLinearEquiv hsep hB hε
    (glToLinearEquiv (1 : GL (Fin n) E)) (b.equivFun.symm v)) = v
  rw [h1]
  exact b.equivFun.apply_symm_apply v

private lemma siegelLeviMatrixEquiv_mul {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B))
    (g₁ g₂ : GL (Fin n) E) :
    siegelLeviMatrixEquiv hsep hB hε b (g₁ * g₂) =
      siegelLeviMatrixEquiv hsep hB hε b g₁ * siegelLeviMatrixEquiv hsep hB hε b g₂ := by
  apply LinearEquiv.ext
  intro v
  change b.equivFun (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv (g₁ * g₂))
      (b.equivFun.symm v)) =
    b.equivFun (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g₁)
      (b.equivFun.symm (b.equivFun (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g₂)
        (b.equivFun.symm v)))))
  rw [map_mul, siegelLeviActionLinearEquiv_mul, LinearEquiv.symm_apply_apply]
  rfl

/-- The Siegel Levi twisting action `GL_n(E) →* MulAut (Multiplicative (Fin (n * n) → F))`
expressed in an `F`-basis `b` of `skewAdjointSubmodule B`. -/
noncomputable def siegelLeviContinuousAction {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B)) :
    GL (Fin n) E →*
      MulAut (Multiplicative (Fin (n * n) → (starRingEnd E).eqLocusField (RingHom.id E))) where
  toFun g := (siegelLeviMatrixEquiv hsep hB hε b g).toAddEquiv.toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro v
    change Multiplicative.ofAdd
        (siegelLeviMatrixEquiv hsep hB hε b 1 (Multiplicative.toAdd v)) = v
    rw [siegelLeviMatrixEquiv_one]
    rfl
  map_mul' g₁ g₂ := by
    apply MulEquiv.ext
    intro v
    change Multiplicative.ofAdd
        (siegelLeviMatrixEquiv hsep hB hε b (g₁ * g₂) (Multiplicative.toAdd v)) =
      Multiplicative.ofAdd (siegelLeviMatrixEquiv hsep hB hε b g₁
        (siegelLeviMatrixEquiv hsep hB hε b g₂ (Multiplicative.toAdd v)))
    rw [siegelLeviMatrixEquiv_mul]
    rfl

/-- Compatibility of `DoubledUnitary.siegelLeviContinuousAction` with
`DoubledUnitary.siegelLeviActionLinearEquiv` along the basis `b`. -/
theorem siegelLeviContinuousAction_apply {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B))
    (g : GL (Fin n) E)
    (v : Multiplicative (Fin (n * n) → (starRingEnd E).eqLocusField (RingHom.id E))) :
    b.equivFun.symm (Multiplicative.toAdd (siegelLeviContinuousAction hsep hB hε b g v)) =
      siegelLeviActionLinearEquiv hsep hB hε
        (LinearMap.GeneralLinearGroup.generalLinearEquiv E (Fin n → E)
          (Matrix.GeneralLinearGroup.toLin g))
        (b.equivFun.symm (Multiplicative.toAdd v)) := by
  change b.equivFun.symm (b.equivFun
    (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g)
      (b.equivFun.symm (Multiplicative.toAdd v)))) = _
  exact b.equivFun.symm_apply_apply _

private lemma continuous_linearMap_matrix_to_eqLocusField {E : Type*} [NormedField E]
    {σ : E →+* E} (hσ : Function.Involutive σ) (hσne : σ ≠ RingHom.id E)
    (hσ_cont : Continuous σ) (n : ℕ)
    (L : Matrix (Fin n) (Fin n) E →ₗ[σ.eqLocusField (RingHom.id E)]
      σ.eqLocusField (RingHom.id E)) :
    Continuous L := by
  let F := σ.eqLocusField (RingHom.id E)
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField hσne
  have hd_ne : θ - σ θ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ (RingHom.mem_eqLocusField.mpr h.symm)
  let π₁ : E → F := fun x ↦ ⟨(x * σ θ - σ x * θ) / (σ θ - θ), by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply, map_div₀, map_sub, map_sub, map_mul, map_mul,
      hσ x, hσ θ, ← neg_sub θ (σ θ), ← neg_sub (σ x * θ) (x * σ θ), neg_div_neg_eq]⟩
  let π₂ : E → F := fun x ↦ ⟨(x - σ x) / (θ - σ θ), by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply, map_div₀, map_sub, map_sub, hσ x, hσ θ,
      ← neg_sub x (σ x), ← neg_sub θ (σ θ), neg_div_neg_eq]⟩
  have hπ₁_cont : Continuous π₁ :=
    Continuous.subtype_mk
      (((continuous_id.mul continuous_const).sub
        (hσ_cont.mul continuous_const)).div_const _) _
  have hπ₂_cont : Continuous π₂ :=
    Continuous.subtype_mk ((continuous_id.sub hσ_cont).div_const _) _
  have hsplit : ∀ x : E, x = (π₁ x : E) * 1 + (π₂ x : E) * θ := fun x ↦ by
    change x = ((x * σ θ - σ x * θ) / (σ θ - θ)) * 1 + ((x - σ x) / (θ - σ θ)) * θ
    have hsd : σ θ - θ ≠ 0 := sub_ne_zero.mpr fun h ↦ hd_ne (by linear_combination -h)
    have hsum : σ θ - θ = -(θ - σ θ) := by ring
    field_simp [hsd, hd_ne]
    ring
  have hL_eq : ∀ M : Matrix (Fin n) (Fin n) E,
      L M = ∑ a : Fin n, ∑ b : Fin n,
        (π₁ (M a b) * L (Matrix.single a b 1) + π₂ (M a b) * L (Matrix.single a b θ)) := fun M ↦ by
    have hM : M = ∑ a : Fin n, ∑ b : Fin n,
        (π₁ (M a b) • Matrix.single a b 1 + π₂ (M a b) • Matrix.single a b θ) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Subfield.smul_def,
        smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single r (fun a _ har ↦ Finset.sum_eq_zero fun b _ ↦ by
          simp [har]) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      rw [Finset.sum_eq_single s (fun b _ hbs ↦ by simp [hbs])
        (fun hs ↦ absurd (Finset.mem_univ s) hs)]
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩]
      exact hsplit (M r s)
    conv_lhs => rw [hM]
    simp only [_root_.map_sum, map_add, map_smul, smul_eq_mul]
  rw [show (L : Matrix (Fin n) (Fin n) E → F) = fun M ↦
      ∑ a : Fin n, ∑ b : Fin n,
        (π₁ (M a b) * L (Matrix.single a b 1) + π₂ (M a b) * L (Matrix.single a b θ))
      from funext hL_eq]
  refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
  exact ((hπ₁_cont.comp (continuous_id.matrix_elem a b)).mul continuous_const).add
    ((hπ₂_cont.comp (continuous_id.matrix_elem a b)).mul continuous_const)

private lemma isUnit_toMatrix₂Local {E : Type*} [Field E] {σ : E →+* E} {n : ℕ}
    {B : (Fin n → E) →ₛₗ[σ] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) :
    IsUnit (LinearMap.toMatrix₂ (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n)) B) := by
  let b0 := Pi.basisFun E (Fin n)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  rw [← sub_eq_zero]
  have hvsub : LinearMap.toMatrix₂ b0 b0 B *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  refine hsep (v₁ - v₂) fun x ↦ ?_
  have hx : x = ∑ i, x i • b0 i := by
    simpa [b0, Pi.basisFun_repr] using (b0.sum_repr x).symm
  have hy : v₁ - v₂ = ∑ j, (v₁ - v₂) j • b0 j := by
    simpa [b0, Pi.basisFun_repr] using (b0.sum_repr (v₁ - v₂)).symm
  rw [hx, _root_.map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  have hi : B (b0 i) (v₁ - v₂) = 0 := by
    conv_lhs => rw [hy]
    rw [_root_.map_sum]
    have hmul : ∑ j, B (b0 i) ((v₁ - v₂) j • b0 j) =
        (LinearMap.toMatrix₂ b0 b0 B *ᵥ (v₁ - v₂)) i := by
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
        LinearMap.toMatrix₂_apply, mul_comm]
    rw [hmul, hvsub, Pi.zero_apply]
  rw [hi, mul_zero]

private lemma toMatrix_sesqRightAdjointEquivLocal {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight)
    (g : GL (Fin n) E) :
    LinearMap.toMatrix (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n))
        (sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap =
      ((isUnit_toMatrix₂Local hsep).unit⁻¹).val * g.valᴴ *
        LinearMap.toMatrix₂ (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n)) B := by
  let b0 := Pi.basisFun E (Fin n)
  let G : Matrix (Fin n) (Fin n) E := LinearMap.toMatrix₂ b0 b0 B
  let Gu := (isUnit_toMatrix₂Local hsep).unit
  have hG_eq : G = Gu.val := (IsUnit.unit_spec _).symm
  have hpair : ∀ x y : Fin n → E, B ((glToLinearEquiv g).toLinearMap x) y =
      B x ((sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap y) := by
    rw [sesqRightAdjointEquiv_toLinearMap]
    exact fun x y ↦ (apply_sesqRightAdjoint hsep _ x y).symm
  have hm_mat : LinearMap.toMatrix b0 b0 (glToLinearEquiv g).toLinearMap = g.val := by
    ext r s
    simp [b0, glToLinearEquiv_apply, Matrix.mulVec_single]
  have hgm : G * LinearMap.toMatrix b0 b0
      (sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap = g.valᴴ * G := by
    ext r s
    simp only [Matrix.mul_apply, G, LinearMap.toMatrix₂_apply, LinearMap.toMatrix_apply,
      ← hm_mat, Matrix.conjTranspose_apply]
    have hL : B (b0 r) ((sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap (b0 s)) =
        ∑ k, B (b0 r) (b0 k) *
          b0.repr ((sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap (b0 s)) k := by
      conv_lhs =>
        rw [← b0.sum_repr ((sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap (b0 s))]
      simp only [_root_.map_sum, map_smul, smul_eq_mul, mul_comm]
    have hR : B ((glToLinearEquiv g).toLinearMap (b0 r)) (b0 s) =
        ∑ k, star (b0.repr ((glToLinearEquiv g).toLinearMap (b0 r)) k) * B (b0 k) (b0 s) := by
      conv_lhs => rw [← b0.sum_repr ((glToLinearEquiv g).toLinearMap (b0 r))]
      simp only [_root_.map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, starRingEnd_apply]
    rw [← hL, ← hR, hpair (b0 r) (b0 s)]
  calc LinearMap.toMatrix b0 b0
        (sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap
      = (Gu⁻¹).val * (Gu.val * LinearMap.toMatrix b0 b0
          (sesqRightAdjointEquiv hsep (glToLinearEquiv g)).toLinearMap) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (Gu⁻¹).val * (g.valᴴ * G) := by rw [← hG_eq, hgm]
    _ = (Gu⁻¹).val * g.valᴴ * G := (Matrix.mul_assoc _ _ _).symm

/-- Joint continuity of `DoubledUnitary.siegelLeviContinuousAction` whenever `starRingEnd E`
is continuous. -/
theorem continuousAction_siegelLeviContinuousAction {E : Type*} [NormedField E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) (hσ_cont : Continuous (starRingEnd E)) {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B)) :
    SemidirectProduct.ContinuousAction (siegelLeviContinuousAction hsep hB hε b) := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [RingHom.finrank_eqLocusField_eq_two hσ hσne]; norm_num)
  have : FiniteDimensional F (Matrix (Fin n) (Fin n) E) :=
    Module.Finite.trans E (Matrix (Fin n) (Fin n) E)
  refine SemidirectProduct.ContinuousAction.mk ?_
  have hfun : (fun p : GL (Fin n) E × Multiplicative (Fin (n * n) → F) ↦
        (siegelLeviContinuousAction hsep hB hε b p.1) p.2) =
      fun p ↦ Multiplicative.ofAdd
        (siegelLeviMatrixEquiv hsep hB hε b p.1 (Multiplicative.toAdd p.2)) := by
    funext p
    simp [siegelLeviContinuousAction]
  rw [hfun]
  refine continuous_ofAdd.comp (continuous_pi fun k ↦ ?_)
  let eEnd : Module.End E (Fin n → E) ≃ₗ[F] Matrix (Fin n) (Fin n) E :=
    (LinearMap.toMatrix (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n))).restrictScalars F
  let Ssub : Submodule F (Matrix (Fin n) (Fin n) E) :=
    (skewAdjointSubmodule B).map eEnd.toLinearMap
  obtain ⟨Scomp, hScomp⟩ := Submodule.exists_isCompl Ssub
  let projS : Matrix (Fin n) (Fin n) E →ₗ[F] Ssub :=
    (LinearMap.fst F Ssub Scomp).comp
      (Submodule.prodEquivOfIsCompl Ssub Scomp hScomp).symm.toLinearMap
  let toSkew : Ssub →ₗ[F] skewAdjointSubmodule B :=
    (eEnd.symm.toLinearMap.comp Ssub.subtype).codRestrict (skewAdjointSubmodule B) fun ⟨M, hM⟩ ↦ by
      rcases hM with ⟨T, hT, rfl⟩
      change eEnd.symm (eEnd T) ∈ skewAdjointSubmodule B
      rw [eEnd.symm_apply_apply]
      exact hT
  let Lk : Matrix (Fin n) (Fin n) E →ₗ[F] F :=
    ((b.coord k).comp toSkew).comp projS
  have hLk_apply : ∀ T : skewAdjointSubmodule B,
      Lk (LinearMap.toMatrix (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n)) T.1) =
        b.repr T k := fun T ↦ by
    have hmem : LinearMap.toMatrix (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n)) T.1 ∈ Ssub :=
      ⟨T, T.2, rfl⟩
    have hp : projS (LinearMap.toMatrix (Pi.basisFun E (Fin n)) (Pi.basisFun E (Fin n)) T.1) =
        ⟨_, hmem⟩ := by
      apply Subtype.ext
      have he1 := congrArg (fun x ↦ (x.1 : Matrix (Fin n) (Fin n) E))
        ((Submodule.prodEquivOfIsCompl Ssub Scomp hScomp).symm_apply_apply (⟨_, hmem⟩, (0 : Scomp)))
      simpa [projS] using he1
    have hts : toSkew ⟨_, hmem⟩ = T := Subtype.ext (by simp [toSkew, eEnd])
    dsimp only [Lk]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hp, hts, Module.Basis.coord_apply]
  have hLk_cont : Continuous Lk := continuous_linearMap_matrix_to_eqLocusField hσ hσne hσ_cont n Lk
  let b0 := Pi.basisFun E (Fin n)
  let G : Matrix (Fin n) (Fin n) E := LinearMap.toMatrix₂ b0 b0 B
  let Gu := (isUnit_toMatrix₂Local hsep).unit
  let matAction : GL (Fin n) E → Fin (n * n) → Matrix (Fin n) (Fin n) E := fun g j ↦
    g.val * LinearMap.toMatrix b0 b0 (b j).1 * ((Gu⁻¹).val * g.valᴴ * G)
  have hmatAction_cont (j : Fin (n * n)) : Continuous (fun g : GL (Fin n) E ↦ matAction g j) := by
    have hg_cont : Continuous (fun g : GL (Fin n) E ↦ g.val) := Units.continuous_val
    have hgs_cont : Continuous (fun g : GL (Fin n) E ↦ g.valᴴ) :=
      Continuous.matrix_transpose (continuous_matrix fun i r ↦
        hσ_cont.comp (hg_cont.matrix_elem i r))
    exact (hg_cont.mul continuous_const).mul ((continuous_const.mul hgs_cont).mul continuous_const)
  have hmatAction_eq (g : GL (Fin n) E) (j : Fin (n * n)) :
      matAction g j = LinearMap.toMatrix b0 b0
        (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g) (b j)).1 := by
    have hm_mat : LinearMap.toMatrix b0 b0 (glToLinearEquiv g).toLinearMap = g.val := by
      ext r s
      simp [b0, glToLinearEquiv_apply, Matrix.mulVec_single]
    rw [siegelLeviActionLinearEquiv_apply, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      hm_mat, toMatrix_sesqRightAdjointEquivLocal hsep g]
  have hval_eq : ∀ (p : GL (Fin n) E × Multiplicative (Fin (n * n) → F)),
      siegelLeviMatrixEquiv hsep hB hε b p.1 (Multiplicative.toAdd p.2) k =
        ∑ j : Fin (n * n), Multiplicative.toAdd p.2 j * Lk (matAction p.1 j) := fun p ↦ by
    have hsum : b.equivFun.symm (Multiplicative.toAdd p.2) =
        ∑ j : Fin (n * n), Multiplicative.toAdd p.2 j • b j := by
      simp [Module.Basis.equivFun_symm_apply]
    change b.repr (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv p.1)
      (b.equivFun.symm (Multiplicative.toAdd p.2))) k = _
    rw [hsum, _root_.map_sum, _root_.map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
      hmatAction_eq p.1 j, hLk_apply]
  simp_rw [hval_eq]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_apply j).comp continuous_snd).mul
    (hLk_cont.comp ((hmatAction_cont j).comp continuous_fst))

private noncomputable def invTransposeGLAut {E : Type*} [CommRing E] [TopologicalSpace E]
    [IsTopologicalRing E] (n : ℕ) : GL (Fin n) E ≃ₜ* GL (Fin n) E where
  toFun g := ⟨(g⁻¹.val)ᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv,
    Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  invFun g := ⟨(g⁻¹.val)ᵀ, g.valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv,
    Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' g₁ g₂ := by
    ext i j
    change (((g₁ * g₂)⁻¹.val)ᵀ) i j = (((g₁⁻¹.val)ᵀ) * ((g₂⁻¹.val)ᵀ)) i j
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  continuous_toFun := Units.continuous_iff.mpr
    ⟨Continuous.matrix_transpose (Units.continuous_val.comp continuous_inv),
     Continuous.matrix_transpose Units.continuous_val⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨Continuous.matrix_transpose (Units.continuous_val.comp continuous_inv),
     Continuous.matrix_transpose Units.continuous_val⟩

private lemma modularCharacter_gl_eq_one {E : Type*} [NormedField E]
    {n : ℕ} [LocallyCompactSpace (GL (Fin n) E)] (g : GL (Fin n) E) :
    Measure.modularCharacter g = 1 := by
  have hdetA : g.val.det ≠ 0 := g.det_ne_zero
  suffices h : ∀ (M : Matrix (Fin n) (Fin n) E) (hM : M.det ≠ 0),
      Measure.modularCharacter (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM) = 1 by
    have hg : Matrix.GeneralLinearGroup.mkOfDetNeZero g.val hdetA = g := by ext i j; rfl
    simpa [hg] using h g.val hdetA
  intro M hM
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun X ↦ ∀ hX : X.det ≠ 0,
      Measure.modularCharacter (Matrix.GeneralLinearGroup.mkOfDetNeZero X hX) = 1)
    M hM ?_ ?_ ?_ hM
  · intro D hD _
    let gD := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hD
    have hψ : invTransposeGLAut (E := E) n gD = gD⁻¹ := by
      ext i j
      change ((gD⁻¹).val)ᵀ i j = (gD⁻¹).val i j
      have hinv : gD⁻¹ = Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.diagonal fun k ↦ (D k)⁻¹) (by
            rw [Matrix.det_diagonal] at hD ⊢
            exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
              inv_ne_zero (Finset.prod_ne_zero_iff.mp hD k hk)) := by
        ext r s
        change (gD⁻¹).val r s = Matrix.diagonal (fun k ↦ (D k)⁻¹) r s
        have hmul : Matrix.diagonal D * Matrix.diagonal (fun k ↦ (D k)⁻¹) = 1 := by
          ext a b
          by_cases hab : a = b
          · subst hab
            have ha0 : D a ≠ 0 := by
              rw [Matrix.det_diagonal] at hD
              exact Finset.prod_ne_zero_iff.mp hD a (Finset.mem_univ a)
            simp [mul_inv_cancel₀ ha0]
          · simp [hab]
        have h1 := congrArg (fun X ↦ ((gD⁻¹).val * X) r s) hmul
        change ((gD⁻¹).val * (gD.val * Matrix.diagonal (fun k ↦ (D k)⁻¹))) r s =
          ((gD⁻¹).val * (1 : Matrix (Fin n) (Fin n) E)) r s at h1
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_one] at h1
        exact h1.symm
      rw [hinv]
      change (Matrix.diagonal (fun k ↦ (D k)⁻¹))ᵀ i j = Matrix.diagonal (fun k ↦ (D k)⁻¹) i j
      rw [Matrix.diagonal_transpose]
    have hmod :=
      modularCharacter_map_continuousMulEquiv (invTransposeGLAut (E := E) n) gD
    rw [hψ, map_inv] at hmod
    have hpos : Measure.modularCharacter gD ≠ 0 := (Measure.modularCharacterFun_pos gD).ne'
    have hsq : Measure.modularCharacter gD * Measure.modularCharacter gD = 1 := by
      calc Measure.modularCharacter gD * Measure.modularCharacter gD
          = Measure.modularCharacter gD * (Measure.modularCharacter gD)⁻¹ :=
            congrArg (Measure.modularCharacter gD * ·) hmod.symm
        _ = 1 := mul_inv_cancel₀ hpos
    have h1 : (Measure.modularCharacter gD : ℝ) ^ 2 = 1 := by
      simpa [sq] using congrArg NNReal.toReal hsq
    rcases sq_eq_one_iff.mp h1 with h | h
    · exact NNReal.coe_injective (by simpa [gD] using h)
    · exact absurd h (by linarith [NNReal.coe_nonneg (Measure.modularCharacter gD)])
  · intro t ht
    let gt := Matrix.GeneralLinearGroup.mkOfDetNeZero t.toMatrix ht
    let σsw := Equiv.swap t.i t.j
    let P : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ if i = σsw j then 1 else 0
    have hP2 : P * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σsw j) (fun k _ hk ↦ by simp [hk])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, mul_one]
      have hiff : i = σsw (σsw j) ↔ i = j := by simp [σsw]
      split_ifs with hi hj <;> tauto
    have hP_conj : P * t.toMatrix * P = t.toMatrixᵀ := by
      ext a b
      rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hP2,
        Matrix.transpose_add, Matrix.transpose_one, Matrix.add_apply]
      congr 1
      change (∑ x, (∑ y, P a y * Matrix.single t.i t.j t.c y x) * P x b) =
        (Matrix.single t.i t.j t.c)ᵀ a b
      have hsum_y (x : Fin n) : (∑ y, P a y * Matrix.single t.i t.j t.c y x) =
          if a = t.j ∧ x = t.j then t.c else 0 := by
        rw [Finset.sum_eq_single t.i (fun y _ hy ↦ by
            rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hy, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [P, Matrix.of_apply, Matrix.single_apply, σsw, Equiv.swap_apply_left, true_and]
        by_cases ha : a = t.j <;> by_cases hx : x = t.j <;> simp [ha, hx, Ne.symm]
      simp_rw [hsum_y]
      rw [Finset.sum_eq_single t.j (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [P, Matrix.of_apply, and_true, σsw, Matrix.transpose_apply, Matrix.single_apply]
      by_cases ha : a = t.j <;> by_cases hb : b = t.i
      · subst ha hb; simp
      · have hne : t.j ≠ Equiv.swap t.i t.j b := fun h ↦ hb (by
          have := congrArg (Equiv.swap t.i t.j) h
          simpa using this.symm)
        simp [ha, Ne.symm hb, hne]
      · simp [ha, Ne.symm ha]
      · simp [ha, Ne.symm ha]
    let gP : GL (Fin n) E := ⟨P, P, hP2, hP2⟩
    have hconj_eq : gP * gt⁻¹ * gP⁻¹ = invTransposeGLAut (E := E) n gt := by
      ext r s
      have h1 : t.toMatrixᵀ * (P * (gt⁻¹).val * P) = 1 := by
        calc t.toMatrixᵀ * (P * (gt⁻¹).val * P)
            = (P * t.toMatrix * P) * (P * (gt⁻¹).val * P) := by rw [hP_conj]
          _ = P * (gt.val * (P * P) * (gt⁻¹).val) * P := by simp only [Matrix.mul_assoc]; rfl
          _ = P * (gt.val * (gt⁻¹).val) * P := by rw [hP2, Matrix.mul_one]
          _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hP2]
      have h2 : ((gt⁻¹).val)ᵀ * t.toMatrixᵀ = 1 := by
        rw [← Matrix.transpose_mul]
        have hm : gt.val * (gt⁻¹).val = 1 := Units.mul_inv gt
        rw [show t.toMatrix * (gt⁻¹).val = gt.val * (gt⁻¹).val from rfl, hm,
          Matrix.transpose_one]
      have hP_inv : P * (gt⁻¹).val * P = ((gt⁻¹).val)ᵀ := by
        calc P * (gt⁻¹).val * P = (((gt⁻¹).val)ᵀ * t.toMatrixᵀ) * (P * (gt⁻¹).val * P) := by
              rw [h2, Matrix.one_mul]
          _ = ((gt⁻¹).val)ᵀ * (t.toMatrixᵀ * (P * (gt⁻¹).val * P)) := Matrix.mul_assoc _ _ _
          _ = ((gt⁻¹).val)ᵀ := by rw [h1, Matrix.mul_one]
      have hgP_inv : gP⁻¹ = gP := Units.ext rfl
      rw [hgP_inv]
      change (P * (gt⁻¹).val * P) r s = ((gt⁻¹).val)ᵀ r s
      rw [hP_inv]
    have hmod :=
      modularCharacter_map_continuousMulEquiv (invTransposeGLAut (E := E) n) gt
    have hgP_pos : Measure.modularCharacter gP ≠ 0 := (Measure.modularCharacterFun_pos gP).ne'
    rw [← hconj_eq, map_mul, map_mul, map_inv, map_inv,
      mul_right_comm (Measure.modularCharacter gP),
      mul_inv_cancel₀ hgP_pos, one_mul] at hmod
    have hpos : Measure.modularCharacter gt ≠ 0 := (Measure.modularCharacterFun_pos gt).ne'
    have hsq : Measure.modularCharacter gt * Measure.modularCharacter gt = 1 := by
      calc Measure.modularCharacter gt * Measure.modularCharacter gt
          = Measure.modularCharacter gt * (Measure.modularCharacter gt)⁻¹ :=
            congrArg (Measure.modularCharacter gt * ·) hmod.symm
        _ = 1 := mul_inv_cancel₀ hpos
    have h1 : (Measure.modularCharacter gt : ℝ) ^ 2 = 1 := by
      simpa [sq] using congrArg NNReal.toReal hsq
    rcases sq_eq_one_iff.mp h1 with h | h
    · exact NNReal.coe_injective (by simpa [gt] using h)
    · exact absurd h (by linarith [NNReal.coe_nonneg (Measure.modularCharacter gt)])
  · intro A B hA hB ihA ihB hAB
    have hmul_eq : Matrix.GeneralLinearGroup.mkOfDetNeZero (A * B) hAB =
        Matrix.GeneralLinearGroup.mkOfDetNeZero A hA *
          Matrix.GeneralLinearGroup.mkOfDetNeZero B hB := by
      ext i j; rfl
    rw [hmul_eq, map_mul, ihA hA, ihB hB, mul_one]

/-- **Modular character of the Siegel parabolic Levi factor**: over any second-countable
locally compact normed field `E` with continuous star involution `starRingEnd E ≠ id_E`,
`Δ_P(inr g) = (distribHaarChar F (N_{E/F}(det g))) ^ n`, where `F = E^{star}`. -/
theorem modularCharacter_siegelParabolic_levi {E : Type*} [NormedField E] [StarRing E]
    [SecondCountableTopology E] (hσne : starRingEnd E ≠ RingHom.id E) {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B))
    [LocallyCompactSpace ((starRingEnd E).eqLocusField (RingHom.id E))]
    [LocallyCompactSpace (GL (Fin n) E)]
    [SemidirectProduct.ContinuousAction (siegelLeviContinuousAction hsep hB hε b)]
    (g : GL (Fin n) E) :
    Measure.modularCharacter (SemidirectProduct.inr g :
      Multiplicative (Fin (n * n) → (starRingEnd E).eqLocusField (RingHom.id E)) ⋊[
        siegelLeviContinuousAction hsep hB hε b] GL (Fin n) E) =
      MeasureTheory.distribHaarChar ((starRingEnd E).eqLocusField (RingHom.id E))
        (Units.map ((starRingEnd E).relNorm star_involutive).toMonoidHom
          (Matrix.GeneralLinearGroup.det g)) ^ n := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  borelize ↥F
  have : BorelSpace (Fin (n * n) → ↥F) := inferInstance
  let : MeasurableSpace (Multiplicative (Fin (n * n) → F)) :=
    TauCeti.instMeasurableSpaceMultiplicative
  have : BorelSpace (Multiplicative (Fin (n * n) → F)) :=
    TauCeti.instBorelSpaceMultiplicative
  have : SecondCountableTopology (Multiplicative (Fin (n * n) → F)) :=
    ({ toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       continuous_toFun := continuous_toAdd,
       continuous_invFun := continuous_ofAdd } : Multiplicative (Fin (n * n) → F) ≃ₜ
      (Fin (n * n) → F)).secondCountableTopology
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → E))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) E)ᵐᵒᵖ :=
    ({ toFun := MulOpposite.unop, invFun := MulOpposite.op,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
       continuous_toFun := MulOpposite.continuous_unop,
       continuous_invFun := MulOpposite.continuous_op } : (Matrix (Fin n) (Fin n) E)ᵐᵒᵖ ≃ₜ
      Matrix (Fin n) (Fin n) E).secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) E) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  rw [SemidirectProduct.modularCharacter_inr, modularCharacter_gl_eq_one g, mul_one]
  let Mg : GL (Fin (n * n)) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (LinearMap.toMatrix (Pi.basisFun F (Fin (n * n))) (Pi.basisFun F (Fin (n * n)))
        (siegelLeviMatrixEquiv hsep hB hε b g).toLinearMap)
      (by
        rw [LinearMap.det_toMatrix, ← LinearEquiv.coe_det]
        exact Units.ne_zero _)
  let φ_add := glMulVecContinuousAddEquiv Mg
  let φ_mul := SemidirectProduct.continuousMulEquivOfContinuousAction
    (siegelLeviContinuousAction hsep hB hε b) g
  let μF : Measure F := Measure.addHaar
  have : SigmaFinite μF := inferInstance
  let μN : Measure (Fin (n * n) → F) := Measure.pi (fun _ : Fin (n * n) ↦ μF)
  have : μN.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : μN.Regular := inferInstance
  let μM : Measure (Multiplicative (Fin (n * n) → F)) := μN
  have : μM.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μN
  have : μM.Regular := (inferInstance : μN.Regular)
  let K₀ : TopologicalSpace.PositiveCompacts (Fin (n * n) → F) := Classical.arbitrary _
  have hK₀_pos : μN (K₀ : Set (Fin (n * n) → F)) ≠ 0 :=
    (measure_pos_of_nonempty_interior μN K₀.interior_nonempty).ne'
  have hK₀_top : μN (K₀ : Set (Fin (n * n) → F)) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have hpre_eq : (φ_mul ⁻¹' (K₀ : Set (Fin (n * n) → F))) = (φ_add ⁻¹' (K₀ : Set _)) := by
    ext v
    change Multiplicative.toAdd (φ_mul v) ∈ (K₀ : Set _) ↔
      φ_add (Multiplicative.toAdd v) ∈ (K₀ : Set _)
    have hact : Multiplicative.toAdd (φ_mul v) = φ_add (Multiplicative.toAdd v) := by
      rw [SemidirectProduct.continuousMulEquivOfContinuousAction_apply,
        glMulVecContinuousAddEquiv_apply]
      have hact0 : Multiplicative.toAdd (siegelLeviContinuousAction hsep hB hε b g v) =
          siegelLeviMatrixEquiv hsep hB hε b g (Multiplicative.toAdd v) := rfl
      rw [hact0]
      have hmulv := LinearMap.toMatrix_mulVec_repr (Pi.basisFun F (Fin (n * n)))
        (Pi.basisFun F (Fin (n * n))) (siegelLeviMatrixEquiv hsep hB hε b g).toLinearMap
        (Multiplicative.toAdd v)
      have hrepr : ∀ x : Fin (n * n) → F,
          ⇑((Pi.basisFun F (Fin (n * n))).repr x) = x := fun x ↦
        funext fun j ↦ Pi.basisFun_repr F (Fin (n * n)) x j
      rw [hrepr, hrepr] at hmulv
      exact hmulv.symm
    rw [hact]
  have h1 := measure_preimage_mulEquiv μM φ_mul (K₀ : Set (Fin (n * n) → F))
  have h2 := measure_preimage_addEquiv μN φ_add (K₀ : Set (Fin (n * n) → F))
  have hsame : (MeasureTheory.mulEquivHaarChar φ_mul)⁻¹ • μN (K₀ : Set (Fin (n * n) → F)) =
      (MeasureTheory.addEquivAddHaarChar φ_add)⁻¹ • μN (K₀ : Set (Fin (n * n) → F)) := by
    rw [← h2, ← hpre_eq]
    dsimp only [μM] at h1
    exact h1.symm
  simp only [ENNReal.smul_def, smul_eq_mul] at hsame
  have hinv_eq : (MeasureTheory.mulEquivHaarChar φ_mul)⁻¹ =
      (MeasureTheory.addEquivAddHaarChar φ_add)⁻¹ :=
    ENNReal.coe_injective ((ENNReal.mul_left_inj hK₀_pos hK₀_top).mp hsame)
  have hchar_eq : MeasureTheory.mulEquivHaarChar φ_mul =
      MeasureTheory.addEquivAddHaarChar φ_add := inv_injective hinv_eq
  rw [hchar_eq, addEquivAddHaarChar_glMulVec_eq_distribHaarChar_det Mg]
  have hdet_eq : Matrix.GeneralLinearGroup.det Mg =
      Units.map ((starRingEnd E).relNorm hσ).toMonoidHom (Matrix.GeneralLinearGroup.det g) ^ n := by
    apply Units.ext
    change ((LinearMap.toMatrix (Pi.basisFun F (Fin (n * n))) (Pi.basisFun F (Fin (n * n)))
        (siegelLeviMatrixEquiv hsep hB hε b g).toLinearMap).det : F) =
      ((starRingEnd E).relNorm hσ (Matrix.GeneralLinearGroup.det g : E)) ^ n
    rw [LinearMap.det_toMatrix, ← LinearEquiv.coe_det]
    have hc := LinearMap.det_conj (A := F)
      (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g)).toLinearMap b.equivFun
    have hmat_det : (LinearEquiv.det (siegelLeviMatrixEquiv hsep hB hε b g) : F) =
        (LinearEquiv.det (siegelLeviActionLinearEquiv hsep hB hε (glToLinearEquiv g)) : F) := by
      rw [LinearEquiv.coe_det, LinearEquiv.coe_det]
      exact hc
    rw [hmat_det, det_siegelLeviActionLinearEquiv hσne hsep hB hε (glToLinearEquiv g),
      det_glToLinearEquiv, RingHom.relNorm_eq_algebraNorm hσ hσne, Module.finrank_fin_fun]
  rw [hdet_eq, map_pow]

/-- Nonarchimedean local-field specialization of
`DoubledUnitary.modularCharacter_siegelParabolic_levi`:
`Δ_P(inr g) = normalizedAbsoluteValue F (N_{E/F}(det g)) ^ n`. -/
theorem modularCharacter_siegelParabolic_levi_nonarchimedean {E : Type*} [NormedField E]
    [StarRing E] [SecondCountableTopology E] (hσne : starRingEnd E ≠ RingHom.id E)
    [ValuativeRel ((starRingEnd E).eqLocusField (RingHom.id E))]
    [IsNonarchimedeanLocalField ((starRingEnd E).eqLocusField (RingHom.id E))] {n : ℕ}
    {B : (Fin n → E) →ₗ⋆[E] (Fin n → E) →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : Fin n → E, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (b : Module.Basis (Fin (n * n)) ((starRingEnd E).eqLocusField (RingHom.id E))
      (skewAdjointSubmodule B))
    [LocallyCompactSpace (GL (Fin n) E)]
    [SemidirectProduct.ContinuousAction (siegelLeviContinuousAction hsep hB hε b)]
    (g : GL (Fin n) E) :
    Measure.modularCharacter (SemidirectProduct.inr g :
      Multiplicative (Fin (n * n) → (starRingEnd E).eqLocusField (RingHom.id E)) ⋊[
        siegelLeviContinuousAction hsep hB hε b] GL (Fin n) E) =
      (TauCeti.normalizedAbsoluteValue ((starRingEnd E).eqLocusField (RingHom.id E))
        (Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E))
          (Matrix.GeneralLinearGroup.det g : E)) : ℝ≥0) ^ n := by
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have hdet : (Units.map ((starRingEnd E).relNorm hσ).toMonoidHom
      (Matrix.GeneralLinearGroup.det g) :
      (starRingEnd E).eqLocusField (RingHom.id E)) =
      Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E))
        (Matrix.GeneralLinearGroup.det g : E) := by
    rw [Units.coe_map]
    exact RingHom.relNorm_eq_algebraNorm hσ hσne _
  rw [modularCharacter_siegelParabolic_levi hσne hsep hB hε b g,
    distribHaarChar_eq_normalizedAbsoluteValueLocal, hdet]

private noncomputable def complexRealEquiv :
    ℝ ≃+* (starRingEnd ℂ).eqLocusField (RingHom.id ℂ) where
  toFun r := ⟨(r : ℂ), Complex.conj_ofReal r⟩
  invFun z := (z : ℂ).re
  left_inv _ := Complex.ofReal_re _
  right_inv z := Subtype.ext <| by
    have hconj : star (z : ℂ) = (z : ℂ) := z.2
    have him : (z : ℂ).im = 0 := by
      have him0 := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him0
      linarith
    exact Complex.ext rfl him.symm
  map_mul' r₁ r₂ := Subtype.ext (Complex.ofReal_mul r₁ r₂)
  map_add' r₁ r₂ := Subtype.ext (Complex.ofReal_add r₁ r₂)

private lemma distribHaarChar_complex_eqLocusField (u : ℝˣ) :
    @MeasureTheory.distribHaarChar _ ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) _ _ _ _ _
      (locallyCompactSpace_eqLocusField Complex.continuous_conj) _
      (Units.map complexRealEquiv.toMonoidHom u) = ‖(u : ℝ)‖₊ := by
  let F := (starRingEnd ℂ).eqLocusField (RingHom.id ℂ)
  have : LocallyCompactSpace F := locallyCompactSpace_eqLocusField Complex.continuous_conj
  borelize ↥F
  let φ : ℝ ≃ₜ+ F :=
    { toAddEquiv := complexRealEquiv.toAddEquiv
      continuous_toFun := Continuous.subtype_mk Complex.continuous_ofReal _
      continuous_invFun := Complex.continuous_re.comp continuous_subtype_val }
  let μR : Measure ℝ := volume
  let μF : Measure F := μR.map φ
  have : μF.IsAddHaarMeasure := φ.isAddHaarMeasure_map μR
  let K₀ : Set ℝ := Set.Ioo (0 : ℝ) 1
  let K₁ : Set F := φ '' K₀
  have hK₀_pos : μR K₀ ≠ 0 := by dsimp only [μR, K₀]; rw [Real.volume_Ioo]; norm_num
  have hK₀_top : μR K₀ ≠ ⊤ := by dsimp only [μR, K₀]; rw [Real.volume_Ioo]; simp
  have hpre : φ ⁻¹' K₁ = K₀ := Set.preimage_image_eq K₀ φ.injective
  have hsmul_pre : φ ⁻¹' ((Units.map complexRealEquiv.toMonoidHom u) • K₁) = u • K₀ := by
    ext r
    simp only [Set.mem_preimage, Set.mem_smul_set, Units.smul_def, smul_eq_mul, K₁, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hEq⟩
      have hEq' : φ ((u : ℝ) * s) = φ r := by
        change (complexRealEquiv (u : ℝ) : F) * complexRealEquiv s = complexRealEquiv r at hEq
        change complexRealEquiv ((u : ℝ) * s) = complexRealEquiv r
        rw [map_mul]
        exact hEq
      exact ⟨s, hs, φ.injective hEq'⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨φ s, ⟨s, hs, rfl⟩, ?_⟩
      change complexRealEquiv (u : ℝ) * complexRealEquiv s = complexRealEquiv ((u : ℝ) * s)
      exact (complexRealEquiv.map_mul _ _).symm
  have hK₁_meas : MeasurableSet K₁ :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr measurableSet_Ioo
  have hK₁_pos : μF K₁ ≠ 0 := by
    dsimp only [μF]
    rw [Measure.map_apply (f := (φ : ℝ → F)) φ.continuous.measurable hK₁_meas, hpre]; exact hK₀_pos
  have hK₁_top : μF K₁ ≠ ⊤ := by
    dsimp only [μF]
    rw [Measure.map_apply (f := (φ : ℝ → F)) φ.continuous.measurable hK₁_meas, hpre]; exact hK₀_top
  have hsmul_meas : MeasurableSet ((Units.map complexRealEquiv.toMonoidHom u) • K₁) :=
    hK₁_meas.const_smul _
  have hscale : μF ((Units.map complexRealEquiv.toMonoidHom u) • K₁) =
      (distribHaarChar ℝ u : ℝ≥0∞) * μF K₁ := by
    dsimp only [μF]
    rw [Measure.map_apply (f := (φ : ℝ → F)) φ.continuous.measurable hsmul_meas, hsmul_pre,
      Measure.map_apply (f := (φ : ℝ → F)) φ.continuous.measurable hK₁_meas, hpre,
      ← distribHaarChar_mul μR u K₀]
  rw [distribHaarChar_eq_of_measure_smul_eq_mul (μ := μF) hK₁_pos hK₁_top hscale,
    distribHaarChar_real]

private lemma exists_complex_siegelModulus_witness :
    ∃ (b : Module.Basis (Fin 1) ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ))
          (skewAdjointSubmodule (matrixSesqForm (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)))),
       let B := matrixSesqForm (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
       let hsep : B.SeparatingRight :=
         ((nondegenerate_matrixSesqForm_iff (σ := starRingEnd ℂ)
           (1 : Matrix (Fin 1) (Fin 1) ℂ)).mpr isUnit_one).2
       let hB : ∀ x y : Fin 1 → ℂ, star (B x y) = (1 : ℂ) * B y x :=
         (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd ℂ) (star_involutive (R := ℂ))
           (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : ℂ)).mpr (by simp)
       let hε : star (1 : ℂ) * (1 : ℂ) = 1 := (by simp)
       let φ := siegelLeviContinuousAction (E := ℂ) (n := 1) hsep hB hε b
       have : LocallyCompactSpace ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) :=
         locallyCompactSpace_eqLocusField Complex.continuous_conj
       have : LocallyCompactSpace (GL (Fin 1) ℂ) := locallyCompactSpace_gl 1
       have : SemidirectProduct.ContinuousAction φ :=
         continuousAction_siegelLeviContinuousAction (E := ℂ) (n := 1)
           (fun h ↦ by
             have him := congrArg Complex.im (RingHom.congr_fun h Complex.I)
             change (star Complex.I).im = Complex.I.im at him
             rw [Complex.star_def, Complex.conj_im, Complex.I_im] at him
             linarith)
           Complex.continuous_conj hsep hB hε b
       let g₂ : GL (Fin 1) ℂ :=
         Matrix.GeneralLinearGroup.mkOfDetNeZero ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (by
           rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]; norm_num)
       Measure.modularCharacter (SemidirectProduct.inr g₂ :
         Multiplicative (Fin (1 * 1) → (starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) ⋊[φ]
           GL (Fin 1) ℂ) = 4 := by
  let σ := starRingEnd ℂ
  let B := matrixSesqForm σ (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hσne : σ ≠ RingHom.id ℂ := fun h ↦ by
    have him := congrArg Complex.im (RingHom.congr_fun h Complex.I)
    simp [σ] at him
    norm_num at him
  have hnd : B.Nondegenerate :=
    (nondegenerate_matrixSesqForm_iff (σ := starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)).mpr
      isUnit_one
  have hsep : B.SeparatingRight := hnd.2
  have hB : ∀ x y : Fin 1 → ℂ, star (B x y) = (1 : ℂ) * B y x :=
    (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd ℂ) (star_involutive (R := ℂ))
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : ℂ)).mpr (by simp)
  have hε : star (1 : ℂ) * (1 : ℂ) = 1 := by simp
  have : FiniteDimensional (σ.eqLocusField (RingHom.id ℂ)) ℂ :=
    FiniteDimensional.of_finrank_pos
      (by rw [RingHom.finrank_eqLocusField_eq_two Complex.conj_conj hσne]; norm_num)
  have : FiniteDimensional (σ.eqLocusField (RingHom.id ℂ)) (Module.End ℂ (Fin 1 → ℂ)) :=
    Module.Finite.trans ℂ _
  have hdim : Module.finrank (σ.eqLocusField (RingHom.id ℂ)) (skewAdjointSubmodule B) = 1 := by
    rw [finrank_skewAdjointEnd hσne hB hε hsep, Module.finrank_fin_fun, one_pow]
  have : Module.Free (σ.eqLocusField (RingHom.id ℂ)) (skewAdjointSubmodule B) := inferInstance
  let b : Module.Basis (Fin 1) (σ.eqLocusField (RingHom.id ℂ)) (skewAdjointSubmodule B) :=
    (Module.finBasis (σ.eqLocusField (RingHom.id ℂ)) (skewAdjointSubmodule B)).reindex
      (finCongr hdim)
  have : LocallyCompactSpace (σ.eqLocusField (RingHom.id ℂ)) :=
    locallyCompactSpace_eqLocusField Complex.continuous_conj
  have : LocallyCompactSpace (GL (Fin 1) ℂ) := locallyCompactSpace_gl 1
  have := continuousAction_siegelLeviContinuousAction hσne Complex.continuous_conj hsep hB hε b
  let g₂ : GL (Fin 1) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (by
      rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]; norm_num)
  refine ⟨b, ?_⟩
  change Measure.modularCharacter (SemidirectProduct.inr g₂ :
    Multiplicative (Fin (1 * 1) → σ.eqLocusField (RingHom.id ℂ)) ⋊[
      siegelLeviContinuousAction hsep hB hε b] GL (Fin 1) ℂ) = 4
  rw [modularCharacter_siegelParabolic_levi hσne hsep hB hε b g₂, pow_one]
  have hdet : (Matrix.GeneralLinearGroup.det g₂ : ℂ) = 2 := by
    change ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det = 2
    rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  have hσ : Function.Involutive (starRingEnd ℂ) := star_involutive
  have hu : Units.map ((starRingEnd ℂ).relNorm hσ).toMonoidHom
      (Matrix.GeneralLinearGroup.det g₂) = Units.map complexRealEquiv.toMonoidHom
      (Units.mk0 (4 : ℝ) (by norm_num)) := by
    apply Units.ext
    rw [Units.coe_map, Units.coe_map]
    change (starRingEnd ℂ).relNorm hσ (Matrix.GeneralLinearGroup.det g₂ : ℂ) =
      complexRealEquiv (4 : ℝ)
    apply Subtype.ext
    rw [RingHom.coe_relNorm_apply (starRingEnd ℂ) hσ, hdet]
    change (2 : ℂ) * (starRingEnd ℂ) 2 = ((4 : ℝ) : ℂ)
    rw [map_ofNat, Complex.ofReal_ofNat]
    norm_num
  rw [hu, distribHaarChar_complex_eqLocusField]
  ext; simp

private lemma exists_qi_siegel_levi_det_witness :
    ∃ (_inst : Fact (¬ IsSquare (-1 : ℚ))),
      let E := QuadraticAlgebra ℚ (-1) 0
      let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
      ∃ (hsep₁ : B₁.SeparatingRight)
        (hB₁ : ∀ x y : Fin 2 → E, star (B₁ x y) = (1 : E) * B₁ y x)
        (m₁ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E)),
        Module.finrank ((starRingEnd E).eqLocusField (RingHom.id E))
          (skewAdjointSubmodule B₁) = 4 ∧
        Units.val (LinearEquiv.det (siegelLeviActionLinearEquiv hsep₁ hB₁ (by simp) m₁)) =
          (16 : (starRingEnd E).eqLocusField (RingHom.id E)) := by
  have instFact : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := instFact
  let E := QuadraticAlgebra ℚ (-1) 0
  let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
  have hnd₁ : B₁.Nondegenerate :=
    (nondegenerate_matrixSesqForm_iff (σ := starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)).mpr
      isUnit_one
  have hsep₁ : B₁.SeparatingRight := hnd₁.2
  have hσne : starRingEnd E ≠ RingHom.id E :=
    starRingEnd_quadraticAlgebra_ne_id (Or.inl two_ne_zero)
  have hB₁ : ∀ x y : Fin 2 → E, star (B₁ x y) = (1 : E) * B₁ y x :=
    (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E) (star_involutive (R := E))
      (1 : Matrix (Fin 2) (Fin 2) E) (1 : E)).mpr (by simp)
  let c : E := ⟨1, 1⟩
  have hc_ne : c ≠ 0 := fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.re h)
  let m₁ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    Matrix.toLinearEquiv (Pi.basisFun E (Fin 2)) (Matrix.diagonal fun _ ↦ c) (by
      rw [Matrix.det_diagonal]
      simp [hc_ne])
  refine ⟨instFact, hsep₁, hB₁, m₁, ?_, ?_⟩
  · rw [finrank_skewAdjointEnd hσne hB₁ (by simp) hsep₁, Module.finrank_fin_fun]
    norm_num
  · refine (det_siegelLeviActionLinearEquiv hσne hsep₁ hB₁ (by simp) m₁).trans ?_
    rw [← RingHom.relNorm_eq_algebraNorm (star_involutive (R := E)) hσne, Module.finrank_fin_fun]
    have hdet : (LinearEquiv.det m₁ : E) = c * c := by
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun E (Fin 2))]
      have hmat : LinearMap.toMatrix (Pi.basisFun E (Fin 2))
          (Pi.basisFun E (Fin 2)) m₁.toLinearMap = Matrix.diagonal fun _ ↦ c :=
        LinearMap.toMatrix_toLin (Pi.basisFun E (Fin 2))
          (Pi.basisFun E (Fin 2)) (Matrix.diagonal fun _ ↦ c)
      rw [hmat, Matrix.det_diagonal]
      simp
      ring
    rw [hdet]
    apply Subtype.ext
    change (((starRingEnd E).relNorm (star_involutive (R := E)) (c * c) : E) ^ 2) = 16
    have hnorm1 : c * starRingEnd E c = (2 : E) := by
      rw [← one_add_one_eq_two]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul, starRingEnd_apply, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]
        simp [c]
      · rw [QuadraticAlgebra.im_mul, starRingEnd_apply, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]
        simp [c]
    rw [RingHom.coe_relNorm_apply, map_mul]
    calc (c * c * (starRingEnd E c * starRingEnd E c)) ^ 2
        = ((c * starRingEnd E c) * (c * starRingEnd E c)) ^ 2 := by ring
      _ = ((2 : E) * 2) ^ 2 := by rw [hnorm1]
      _ = 16 := by norm_num

/-- **Non-vacuity witnesses for Siegel Levi determinant and modular character** over
`ℚ(i)/ℚ` (`dim_ℚ = 4`, `det_ℚ = 16 ≠ 1`) and `ℂ/ℝ` (`Δ_P(inr (2 • 1)) = 4 ≠ 1`). -/
private theorem exists_siegel_levi_modulus_witnesses :
    (∃ (_inst : Fact (¬ IsSquare (-1 : ℚ))),
       let E := QuadraticAlgebra ℚ (-1) 0
       let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
       ∃ (hsep₁ : B₁.SeparatingRight)
         (hB₁ : ∀ x y : Fin 2 → E, star (B₁ x y) = (1 : E) * B₁ y x)
         (m₁ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E)),
         Module.finrank ((starRingEnd E).eqLocusField (RingHom.id E))
           (skewAdjointSubmodule B₁) = 4 ∧
         Units.val (LinearEquiv.det (siegelLeviActionLinearEquiv hsep₁ hB₁ (by simp) m₁)) =
           (16 : (starRingEnd E).eqLocusField (RingHom.id E))) ∧
    (∃ (b : Module.Basis (Fin 1) ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ))
          (skewAdjointSubmodule (matrixSesqForm (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)))),
       let B := matrixSesqForm (starRingEnd ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
       let hsep : B.SeparatingRight :=
         ((nondegenerate_matrixSesqForm_iff (σ := starRingEnd ℂ)
           (1 : Matrix (Fin 1) (Fin 1) ℂ)).mpr isUnit_one).2
       let hB : ∀ x y : Fin 1 → ℂ, star (B x y) = (1 : ℂ) * B y x :=
         (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd ℂ) (star_involutive (R := ℂ))
           (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : ℂ)).mpr (by simp)
       let hε : star (1 : ℂ) * (1 : ℂ) = 1 := (by simp)
       let φ := siegelLeviContinuousAction (E := ℂ) (n := 1) hsep hB hε b
       have : LocallyCompactSpace ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) :=
         locallyCompactSpace_eqLocusField Complex.continuous_conj
       have : LocallyCompactSpace (GL (Fin 1) ℂ) := locallyCompactSpace_gl 1
       have : SemidirectProduct.ContinuousAction φ :=
         continuousAction_siegelLeviContinuousAction (E := ℂ) (n := 1)
           (fun h ↦ by
             have him := congrArg Complex.im (RingHom.congr_fun h Complex.I)
             change (star Complex.I).im = Complex.I.im at him
             rw [Complex.star_def, Complex.conj_im, Complex.I_im] at him
             linarith)
           Complex.continuous_conj hsep hB hε b
       let g₂ : GL (Fin 1) ℂ :=
         Matrix.GeneralLinearGroup.mkOfDetNeZero ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (by
           rw [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]; norm_num)
       Measure.modularCharacter (SemidirectProduct.inr g₂ :
         Multiplicative (Fin (1 * 1) → (starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) ⋊[φ]
           GL (Fin 1) ℂ) = 4) :=
  ⟨exists_qi_siegel_levi_det_witness, exists_complex_siegelModulus_witness⟩

end SiegelParabolicModulus

end DoubledUnitary

end PaperLib
